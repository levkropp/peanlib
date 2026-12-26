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
v n5
s 4
v n7
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n8
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
z
s 24
+ 25 2
v n1
* 25 27
s 28
= 26 29
imp 30 10
all 31
imp 32 10
v n2
* 2 29
+ 35 24
= 34 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 33 41
imp 42 10
v n4
s 44
+ 45 2
v n6
s 47
* 48 27
s 49
= 46 50
imp 51 10
all 52
imp 53 10
* 2 50
+ 55 44
= 34 56
imp 57 10
all 58
imp 59 10
imp 60 10
imp 54 61
imp 62 10
s 27
+ 64 2
= 65 6
imp 66 10
all 67
imp 68 10
s 34
+ 70 2
* 1 44
s 72
= 71 73
imp 74 10
all 75
imp 76 10
* 2 73
+ 78 34
= 4 79
imp 80 10
all 81
imp 82 10
imp 83 10
imp 77 84
imp 85 10
v n16
s 87
+ 88 2
= 89 14
imp 90 10
all 91
imp 92 10
= 2 24
imp 93 94
+ 14 2
= 96 87
imp 97 10
all 98
imp 99 10
v n11
+ 101 0
v n19
= 102 103
s 25
+ 105 2
= 106 29
imp 107 10
all 108
imp 109 10
+ 35 25
= 34 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 110 116
imp 117 10
v n24
= 71 119
imp 120 10
all 121
imp 122 10
* 70 0
s 124
= 65 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 27
= 44 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
* 70 27
s 139
+ 140 2
s 70
* 142 0
s 143
= 141 144
imp 145 10
all 146
imp 147 10
* 2 144
+ 149 139
= 44 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 148 155
imp 156 10
imp 138 157
imp 123 158
all 159
all 160
+ 5 2
v n22
s 163
* 164 27
s 165
= 162 166
imp 167 10
all 168
imp 169 10
* 2 166
+ 171 4
= 34 172
imp 173 10
all 174
imp 175 10
imp 176 10
imp 170 177
imp 178 10
imp 179 10
imp 161 180
imp 181 10
imp 182 10
imp 118 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
= 71 87
imp 192 10
all 193
imp 194 10
imp 195 158
all 196
all 197
v n14
s 199
* 200 27
s 201
= 46 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 44
= 34 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
imp 215 10
imp 198 216
imp 217 10
imp 218 10
imp 118 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 224 10
all 225
imp 226 10
= 71 14
imp 228 10
all 229
imp 230 10
imp 231 158
all 232
all 233
= 3 50
imp 235 10
all 236
imp 237 10
+ 55 0
= 34 239
imp 240 10
all 241
imp 242 10
imp 243 10
imp 238 244
imp 245 10
imp 246 10
imp 234 247
imp 248 10
imp 249 10
imp 118 250
imp 251 10
imp 252 10
all 253
imp 254 10
imp 255 10
all 256
imp 257 10
* 27 2
* 259 44
= 260 34
imp 261 10
imp 258 262
imp 263 10
imp 264 10
imp 227 265
imp 266 10
imp 267 10
imp 191 268
imp 269 10
imp 270 10
imp 104 271
imp 272 10
imp 273 10
all 274
imp 275 10
imp 276 10
all 277
imp 278 10
imp 279 10
all 280
imp 281 10
imp 282 10
all 283
imp 284 10
imp 100 285
imp 286 10
imp 95 287
imp 288 10
+ 2 2
= 14 290
imp 291 10
all 292
imp 293 10
imp 294 10
= 34 2
imp 295 296
= 34 24
imp 294 298
imp 299 10
imp 297 300
imp 301 10
imp 302 10
imp 289 303
imp 304 10
imp 305 10
all 306
imp 307 10
s 6
+ 309 2
= 310 199
imp 311 10
all 312
imp 313 10
imp 314 94
+ 199 2
= 316 6
imp 317 10
all 318
imp 319 10
v n17
+ 321 0
v n10
= 322 323
v n15
= 71 325
imp 326 10
all 327
imp 328 10
imp 329 158
all 330
all 331
v n13
s 333
* 334 27
s 335
= 162 336
imp 337 10
all 338
imp 339 10
* 2 336
+ 341 4
= 34 342
imp 343 10
all 344
imp 345 10
imp 346 10
imp 340 347
imp 348 10
imp 349 10
imp 332 350
imp 351 10
imp 352 10
imp 118 353
imp 354 10
imp 355 10
all 356
imp 357 10
imp 358 10
all 359
imp 360 10
= 71 163
imp 362 10
all 363
imp 364 10
imp 365 158
all 366
all 367
v n20
s 369
* 370 27
s 371
= 46 372
imp 373 10
all 374
imp 375 10
* 2 372
+ 377 44
= 34 378
imp 379 10
all 380
imp 381 10
imp 382 10
imp 376 383
imp 384 10
imp 385 10
imp 368 386
imp 387 10
imp 388 10
imp 118 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 394 10
all 395
imp 396 10
imp 397 265
imp 398 10
imp 399 10
imp 361 400
imp 401 10
imp 402 10
imp 324 403
imp 404 10
imp 405 10
all 406
imp 407 10
imp 408 10
all 409
imp 410 10
imp 411 10
all 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 320 417
imp 418 10
imp 315 419
imp 420 10
= 0 259
imp 422 10
imp 421 423
imp 424 10
imp 425 10
imp 308 426
imp 427 10
imp 428 10
all 429
imp 430 10
imp 431 10
all 432
imp 433 10
v n12
s 435
* 436 199
s 437
= 65 438
imp 439 10
all 440
imp 441 10
* 2 438
+ 443 27
= 325 444
imp 445 10
all 446
imp 447 10
imp 448 10
imp 442 449
imp 450 10
= 34 259
imp 452 10
imp 451 453
imp 454 10
imp 455 10
imp 434 456
imp 457 10
imp 458 10
all 459
imp 460 10
imp 461 10
all 462
imp 463 10
+ 34 27
s 465
+ 466 2
s 1
* 468 44
s 469
= 467 470
imp 471 10
all 472
imp 473 10
* 2 470
+ 475 465
= 4 476
imp 477 10
all 478
imp 479 10
imp 480 10
imp 474 481
imp 482 10
imp 483 10
imp 464 484
imp 485 10
imp 486 10
imp 86 487
imp 488 10
imp 489 10
all 490
imp 491 10
imp 492 10
all 493
imp 494 10
imp 69 495
all 496
imp 497 10
imp 63 498
imp 499 10
imp 500 10
imp 43 501
imp 502 10
imp 503 10
all 504
imp 505 10
imp 506 10
all 507
imp 508 10
+ 200 2
= 510 47
imp 511 10
all 512
imp 513 10
imp 514 94
+ 47 2
= 516 199
imp 517 10
all 518
imp 519 10
v n9
+ 521 0
= 522 321
= 162 372
imp 524 10
all 525
imp 526 10
+ 377 4
= 34 528
imp 529 10
all 530
imp 531 10
imp 532 10
imp 527 533
imp 534 10
imp 535 10
imp 368 536
imp 537 10
imp 538 10
imp 118 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 544 10
all 545
imp 546 10
= 71 199
imp 548 10
all 549
imp 550 10
imp 551 158
all 552
all 553
* 436 27
s 555
= 46 556
imp 557 10
all 558
imp 559 10
* 2 556
+ 561 44
= 34 562
imp 563 10
all 564
imp 565 10
imp 566 10
imp 560 567
imp 568 10
imp 569 10
imp 554 570
imp 571 10
imp 572 10
imp 118 573
imp 574 10
imp 575 10
all 576
imp 577 10
imp 578 10
all 579
imp 580 10
imp 581 265
imp 582 10
imp 583 10
imp 547 584
imp 585 10
imp 586 10
imp 523 587
imp 588 10
imp 589 10
all 590
imp 591 10
imp 592 10
all 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 520 601
imp 602 10
imp 515 603
imp 604 10
= 47 290
imp 606 10
all 607
imp 608 10
imp 609 10
imp 610 296
imp 609 298
imp 612 10
imp 611 613
imp 614 10
imp 615 10
imp 605 616
imp 617 10
imp 618 10
all 619
imp 620 10
= 162 435
imp 622 10
all 623
imp 624 10
imp 625 94
+ 435 2
= 627 4
imp 628 10
all 629
imp 630 10
+ 325 0
= 632 14
= 71 333
imp 634 10
all 635
imp 636 10
imp 637 158
all 638
all 639
s 101
* 641 27
s 642
= 162 643
imp 644 10
all 645
imp 646 10
* 2 643
+ 648 4
= 34 649
imp 650 10
all 651
imp 652 10
imp 653 10
imp 647 654
imp 655 10
imp 656 10
imp 640 657
imp 658 10
imp 659 10
imp 118 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
= 71 369
imp 669 10
all 670
imp 671 10
imp 672 158
all 673
all 674
v n18
s 676
* 677 27
s 678
= 46 679
imp 680 10
all 681
imp 682 10
* 2 679
+ 684 44
= 34 685
imp 686 10
all 687
imp 688 10
imp 689 10
imp 683 690
imp 691 10
imp 692 10
imp 675 693
imp 694 10
imp 695 10
imp 118 696
imp 697 10
imp 698 10
all 699
imp 700 10
imp 701 10
all 702
imp 703 10
imp 704 265
imp 705 10
imp 706 10
imp 668 707
imp 708 10
imp 709 10
imp 633 710
imp 711 10
imp 712 10
all 713
imp 714 10
imp 715 10
all 716
imp 717 10
imp 718 10
all 719
imp 720 10
imp 721 10
all 722
imp 723 10
imp 631 724
imp 725 10
imp 626 726
imp 727 10
imp 728 453
imp 729 10
imp 730 10
imp 621 731
imp 732 10
imp 733 10
all 734
imp 735 10
imp 736 10
all 737
imp 738 10
imp 739 484
imp 740 10
imp 741 10
imp 86 742
imp 743 10
imp 744 10
all 745
imp 746 10
imp 747 10
all 748
imp 749 10
imp 69 750
all 751
imp 752 10
imp 246 753
imp 754 10
imp 755 10
imp 43 756
imp 757 10
imp 758 10
all 759
imp 760 10
imp 761 10
all 762
imp 763 10
* 34 2
= 27 765
imp 764 766
imp 509 767
imp 23 768
all 769
all 770
all 771
all 772
all 773
all 774
all 775
all 776"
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
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
= 372 358
imp 373 89
all 374
imp 375 89
+ 363 112
= 17 377
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
= 7 0
imp 385 89
all 386
imp 387 89
v n13
s 389
+ 390 1
v n8
= 391 392
imp 393 89
all 394
imp 395 89
imp 396 191
+ 392 1
= 398 389
imp 399 89
all 400
imp 401 89
v n11
+ 403 112
v n16
= 404 405
s 51
+ 407 1
= 408 358
imp 409 89
all 410
imp 411 89
+ 363 51
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
v n21
= 169 421
imp 422 89
all 423
imp 424 89
* 168 5
s 426
+ 427 1
s 168
* 429 112
s 430
= 428 431
imp 432 89
all 433
imp 434 89
* 1 431
+ 436 426
= 127 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
imp 307 444
imp 425 445
all 446
all 447
+ 241 1
v n19
s 450
* 451 5
s 452
= 449 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 240
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 466 89
imp 448 467
imp 468 89
imp 469 89
imp 420 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
= 169 405
imp 479 89
all 480
imp 481 89
imp 482 445
all 483
all 484
v n14
s 486
* 487 5
s 488
= 239 489
imp 490 89
all 491
imp 492 89
* 1 489
+ 494 127
= 17 495
imp 496 89
all 497
imp 498 89
imp 499 89
imp 493 500
imp 501 89
imp 502 89
imp 485 503
imp 504 89
imp 505 89
imp 420 506
imp 507 89
imp 508 89
all 509
imp 510 89
imp 511 89
all 512
imp 513 89
= 169 392
imp 515 89
all 516
imp 517 89
imp 518 445
all 519
all 520
v n6
s 522
* 523 5
s 524
= 372 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 112
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 521 539
imp 540 89
imp 541 89
imp 420 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
* 59 127
= 551 17
imp 552 89
imp 550 553
imp 554 89
imp 555 89
imp 514 556
imp 557 89
imp 558 89
imp 478 559
imp 560 89
imp 561 89
imp 406 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 402 576
imp 577 89
imp 397 578
imp 579 89
+ 1 1
= 392 581
imp 582 89
all 583
imp 584 89
imp 585 89
= 17 1
imp 586 587
= 17 0
imp 585 589
imp 590 89
imp 588 591
imp 592 89
imp 593 89
imp 580 594
imp 595 89
imp 596 89
all 597
imp 598 89
v n7
s 600
+ 601 1
= 602 403
imp 603 89
all 604
imp 605 89
imp 606 191
+ 403 1
= 608 600
imp 609 89
all 610
imp 611 89
+ 486 112
v n10
= 613 614
v n15
= 169 616
imp 617 89
all 618
imp 619 89
imp 620 445
all 621
all 622
* 390 5
s 624
= 449 625
imp 626 89
all 627
imp 628 89
* 1 625
+ 630 240
= 17 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
imp 638 89
imp 623 639
imp 640 89
imp 641 89
imp 420 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
= 169 450
imp 651 89
all 652
imp 653 89
imp 654 445
all 655
all 656
v n17
s 658
* 659 5
s 660
= 239 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 127
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
imp 674 89
imp 657 675
imp 676 89
imp 677 89
imp 420 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 556
imp 687 89
imp 688 89
imp 650 689
imp 690 89
imp 691 89
imp 615 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 612 706
imp 707 89
imp 607 708
imp 709 89
= 112 59
imp 711 89
imp 710 712
imp 713 89
imp 714 89
imp 599 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 89
all 721
imp 722 89
v n9
s 724
* 725 403
s 726
= 7 727
imp 728 89
all 729
imp 730 89
v n12
* 1 727
+ 733 5
= 732 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 731 739
imp 740 89
= 17 59
imp 742 89
imp 741 743
imp 744 89
imp 745 89
imp 723 746
imp 747 89
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
s 18
+ 755 1
s 261
* 757 127
s 758
= 756 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 18
= 240 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
imp 772 89
imp 754 773
imp 774 89
imp 775 89
imp 336 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 388 784
all 785
imp 786 89
imp 384 787
imp 788 89
imp 789 89
imp 371 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 191
all 799
all 800
all 801
all 802
all 803
s 403
+ 805 1
= 806 522
imp 807 89
all 808
imp 809 89
imp 810 191
+ 522 1
= 812 403
imp 813 89
all 814
imp 815 89
+ 724 112
= 817 486
= 449 661
imp 819 89
all 820
imp 821 89
+ 666 240
= 17 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 822 828
imp 829 89
imp 830 89
imp 657 831
imp 832 89
imp 833 89
imp 420 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
= 169 486
imp 843 89
all 844
imp 845 89
imp 846 445
all 847
all 848
s 732
* 850 5
s 851
= 239 852
imp 853 89
all 854
imp 855 89
* 1 852
+ 857 127
= 17 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
imp 865 89
imp 849 866
imp 867 89
imp 868 89
imp 420 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 556
imp 878 89
imp 879 89
imp 842 880
imp 881 89
imp 882 89
imp 818 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 816 897
imp 898 89
imp 811 899
imp 900 89
= 522 581
imp 902 89
all 903
imp 904 89
imp 905 89
imp 906 587
imp 905 589
imp 908 89
imp 907 909
imp 910 89
imp 911 89
imp 901 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 449 724
imp 918 89
all 919
imp 920 89
imp 921 191
+ 724 1
= 923 240
imp 924 89
all 925
imp 926 89
+ 732 112
= 928 392
= 169 389
imp 930 89
all 931
imp 932 89
imp 933 445
all 934
all 935
* 805 5
s 937
= 449 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 240
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 89
imp 936 952
imp 953 89
imp 954 89
imp 420 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
= 169 658
imp 964 89
all 965
imp 966 89
imp 967 445
all 968
all 969
s 616
* 971 5
s 972
= 239 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 127
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 970 987
imp 988 89
imp 989 89
imp 420 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 556
imp 999 89
imp 1000 89
imp 963 1001
imp 1002 89
imp 1003 89
imp 929 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 927 1018
imp 1019 89
imp 922 1020
imp 1021 89
imp 1022 743
imp 1023 89
imp 1024 89
imp 917 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 773
imp 1034 89
imp 1035 89
imp 336 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 388 1044
all 1045
imp 1046 89
imp 384 1047
imp 1048 89
imp 1049 89
imp 371 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 191
all 1059
all 1060
all 1061
s 238
* 1063 5
s 1064
= 372 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 112
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
= 7 241
imp 1079 89
all 1080
imp 1081 89
+ 487 1
= 1083 392
imp 1084 89
all 1085
imp 1086 89
imp 1087 191
= 398 486
imp 1089 89
all 1090
imp 1091 89
= 404 658
v n22
= 169 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 445
all 1099
all 1100
v n20
s 1102
* 1103 5
s 1104
= 449 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 240
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1101 1119
imp 1120 89
imp 1121 89
imp 420 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 559
imp 1131 89
imp 1132 89
imp 1093 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1092 1147
imp 1148 89
imp 1088 1149
imp 1150 89
imp 1151 594
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
= 602 732
imp 1157 89
all 1158
imp 1159 89
imp 1160 191
+ 732 1
= 1162 600
imp 1163 89
all 1164
imp 1165 89
+ 616 112
= 1167 614
= 169 1102
imp 1169 89
all 1170
imp 1171 89
imp 1172 445
all 1173
all 1174
v n18
s 1176
* 1177 5
s 1178
= 239 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 127
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1175 1193
imp 1194 89
imp 1195 89
imp 420 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 556
imp 1205 89
imp 1206 89
imp 650 1207
imp 1208 89
imp 1209 89
imp 1168 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1166 1224
imp 1225 89
imp 1161 1226
imp 1227 89
imp 1228 712
imp 1229 89
imp 1230 89
imp 1156 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
s 614
* 1240 732
s 1241
= 7 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 5
= 389 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
imp 1255 743
imp 1256 89
imp 1257 89
imp 1239 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 773
imp 1267 89
imp 1268 89
imp 336 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1082 1277
all 1278
imp 1279 89
imp 1078 1280
imp 1281 89
imp 1282 89
imp 371 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
= 239 525
imp 1292 89
all 1293
imp 1294 89
+ 530 127
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
= 7 600
imp 1304 89
all 1305
imp 1306 89
s 405
+ 1308 1
= 1309 392
imp 1310 89
all 1311
imp 1312 89
imp 1313 191
= 398 405
imp 1315 89
all 1316
imp 1317 89
= 404 450
v n24
= 169 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 445
all 1325
all 1326
s 1094
* 1328 5
s 1329
= 449 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 240
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
imp 1343 89
imp 1327 1344
imp 1345 89
imp 1346 89
imp 420 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 559
imp 1356 89
imp 1357 89
imp 1319 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1318 1372
imp 1373 89
imp 1314 1374
imp 1375 89
imp 1376 594
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
= 602 486
imp 1382 89
all 1383
imp 1384 89
imp 1385 191
+ 486 1
= 1387 600
imp 1388 89
all 1389
imp 1390 89
+ 658 112
= 1392 614
= 239 1105
imp 1394 89
all 1395
imp 1396 89
+ 1110 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
imp 1405 89
imp 1101 1406
imp 1407 89
imp 1408 89
imp 420 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 556
imp 1418 89
imp 1419 89
imp 650 1420
imp 1421 89
imp 1422 89
imp 1393 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1391 1437
imp 1438 89
imp 1386 1439
imp 1440 89
imp 1441 712
imp 1442 89
imp 1443 89
imp 1381 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 850 486
s 1453
= 7 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 5
= 616 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1467 743
imp 1468 89
imp 1469 89
imp 1452 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 773
imp 1479 89
imp 1480 89
imp 336 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1307 1489
all 1490
imp 1491 89
imp 1303 1492
imp 1493 89
imp 1494 89
imp 371 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 806 724
imp 1504 89
all 1505
imp 1506 89
imp 1507 191
= 923 403
imp 1509 89
all 1510
imp 1511 89
= 928 486
imp 842 1001
imp 1514 89
imp 1515 89
imp 1513 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1512 1530
imp 1531 89
imp 1508 1532
imp 1533 89
= 724 581
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1539 587
imp 1538 589
imp 1541 89
imp 1540 1542
imp 1543 89
imp 1544 89
imp 1534 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
s 392
+ 1551 1
= 1552 724
imp 1553 89
all 1554
imp 1555 89
imp 1556 191
= 923 392
imp 1558 89
all 1559
imp 1560 89
= 928 403
= 449 489
imp 1563 89
all 1564
imp 1565 89
+ 494 240
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 89
imp 485 1575
imp 1576 89
imp 1577 89
imp 420 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 1001
imp 1587 89
imp 1588 89
imp 1562 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1561 1603
imp 1604 89
imp 1557 1605
imp 1606 89
imp 1607 712
imp 1608 89
imp 1609 89
imp 1550 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
* 601 724
s 1619
= 7 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 5
= 614 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 743
imp 1634 89
imp 1635 89
imp 1618 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 17 8
imp 1645 89
imp 1644 1646
imp 1647 89
imp 1648 89
imp 1503 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1291 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
+ 850 1
= 1665 522
imp 1666 89
all 1667
imp 1668 89
imp 1669 191
= 812 732
imp 1671 89
all 1672
imp 1673 89
= 817 616
= 449 1179
imp 1676 89
all 1677
imp 1678 89
+ 1184 240
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 1175 1688
imp 1689 89
imp 1690 89
imp 420 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 880
imp 1700 89
imp 1701 89
imp 1675 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1674 1716
imp 1717 89
imp 1670 1718
imp 1719 89
imp 1720 912
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
= 449 614
imp 1726 89
all 1727
imp 1728 89
imp 1729 191
+ 614 1
= 1731 240
imp 1732 89
all 1733
imp 1734 89
+ 389 112
= 1736 392
= 169 1176
imp 1738 89
all 1739
imp 1740 89
imp 1741 445
all 1742
all 1743
* 1308 5
s 1745
= 239 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 127
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1744 1760
imp 1761 89
imp 1762 89
imp 420 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 556
imp 1772 89
imp 1773 89
imp 963 1774
imp 1775 89
imp 1776 89
imp 1737 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1735 1791
imp 1792 89
imp 1730 1793
imp 1794 89
imp 1795 743
imp 1796 89
imp 1797 89
imp 1725 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 773
imp 1807 89
imp 1808 89
imp 336 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1082 1817
all 1818
imp 1819 89
imp 1078 1820
imp 1821 89
imp 1822 89
imp 371 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 1083 522
imp 1832 89
all 1833
imp 1834 89
imp 1835 191
= 812 486
imp 1837 89
all 1838
imp 1839 89
= 817 658
imp 1130 880
imp 1842 89
imp 1843 89
imp 1841 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1840 1858
imp 1859 89
imp 1836 1860
imp 1861 89
imp 1862 912
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
= 449 732
imp 1868 89
all 1869
imp 1870 89
imp 1871 191
= 1162 240
imp 1873 89
all 1874
imp 1875 89
= 1167 392
imp 963 1207
imp 1878 89
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1876 1894
imp 1895 89
imp 1872 1896
imp 1897 89
imp 1898 743
imp 1899 89
imp 1900 89
imp 1867 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 773
imp 1910 89
imp 1911 89
imp 336 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1307 1920
all 1921
imp 1922 89
imp 1303 1923
imp 1924 89
imp 1925 89
imp 371 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
+ 725 1
= 1935 600
imp 1936 89
all 1937
imp 1938 89
imp 1939 191
+ 600 1
= 1941 724
imp 1942 89
all 1943
imp 1944 89
+ 614 112
= 1946 732
= 449 973
imp 1948 89
all 1949
imp 1950 89
+ 978 240
= 17 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1958 89
imp 1959 89
imp 970 1960
imp 1961 89
imp 1962 89
imp 420 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 239 625
imp 1972 89
all 1973
imp 1974 89
+ 630 127
= 17 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1983 89
imp 623 1984
imp 1985 89
imp 1986 89
imp 420 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 556
imp 1996 89
imp 1997 89
imp 1971 1998
imp 1999 89
imp 2000 89
imp 1947 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1945 2015
imp 2016 89
imp 1940 2017
imp 2018 89
= 600 581
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2024 587
imp 2023 589
imp 2026 89
imp 2025 2027
imp 2028 89
imp 2029 89
imp 2019 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
+ 523 1
= 2036 600
imp 2037 89
all 2038
imp 2039 89
imp 2040 191
= 1941 522
imp 2042 89
all 2043
imp 2044 89
= 1946 724
= 449 852
imp 2047 89
all 2048
imp 2049 89
+ 857 240
= 17 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 2058 89
imp 849 2059
imp 2060 89
imp 2061 89
imp 420 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 1998
imp 2071 89
imp 2072 89
imp 2046 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2045 2087
imp 2088 89
imp 2041 2089
imp 2090 89
imp 2091 743
imp 2092 89
imp 2093 89
imp 2035 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 1646
imp 2103 89
imp 2104 89
imp 1934 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1831 2113
all 2114
all 2115
all 2116
all 2117
= 372 127
imp 2119 89
all 2120
imp 2121 89
= 1665 392
imp 2123 89
all 2124
imp 2125 89
imp 2126 191
= 398 732
imp 2128 89
all 2129
imp 2130 89
= 404 616
imp 1699 559
imp 2133 89
imp 2134 89
imp 2132 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2131 2149
imp 2150 89
imp 2127 2151
imp 2152 89
imp 2153 594
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
= 602 614
imp 2159 89
all 2160
imp 2161 89
imp 2162 191
= 1731 600
imp 2164 89
all 2165
imp 2166 89
= 1736 614
imp 650 1774
imp 2169 89
imp 2170 89
imp 2168 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2167 2185
imp 2186 89
imp 2163 2187
imp 2188 89
imp 2189 712
imp 2190 89
imp 2191 89
imp 2158 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
* 1551 614
s 2201
= 7 2202
imp 2203 89
all 2204
imp 2205 89
* 1 2202
+ 2207 5
= 403 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2206 2213
imp 2214 89
imp 2215 712
imp 2216 89
imp 2217 89
imp 2200 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 1240 1
= 2227 522
imp 2228 89
all 2229
imp 2230 89
imp 2231 191
= 812 614
imp 2233 89
all 2234
imp 2235 89
= 817 389
= 449 1746
imp 2238 89
all 2239
imp 2240 89
+ 1751 240
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
imp 2249 89
imp 1744 2250
imp 2251 89
imp 2252 89
imp 420 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 880
imp 2262 89
imp 2263 89
imp 2237 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2236 2278
imp 2279 89
imp 2232 2280
imp 2281 89
imp 2282 912
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 449 392
imp 2288 89
all 2289
imp 2290 89
imp 2291 191
= 398 240
imp 2293 89
all 2294
imp 2295 89
= 404 392
imp 963 559
imp 2298 89
imp 2299 89
imp 2297 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2296 2314
imp 2315 89
imp 2292 2316
imp 2317 89
imp 2318 743
imp 2319 89
imp 2320 89
imp 2287 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
* 127 1
= 5 2330
imp 2329 2331
imp 2226 2332
imp 2122 2333
all 2334
all 2335
all 2336
* 241 5
s 2338
= 239 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 127
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
= 7 522
imp 2353 89
all 2354
imp 2355 89
imp 2356 1489
all 2357
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 371 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
= 372 2339
imp 2371 89
all 2372
imp 2373 89
+ 2344 112
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
imp 2356 1920
all 2383
imp 2384 89
imp 2382 2385
imp 2386 89
imp 2387 89
imp 371 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
* 112 1
= 5 2397
imp 2396 2398
imp 2370 2399
all 2400
all 2401
imp 2337 2402
all 2403
all 2404
all 2405
all 2406
all 2407
all 2408
imp 186 89
imp 2410 204
all 2411
all 2412
= 169 0
imp 2414 89
all 2415
imp 2416 89
imp 2417 445
all 2418
all 2419
imp 420 89
imp 2420 2421
imp 2422 89
imp 2423 89
imp 420 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
= 356 6
imp 2433 89
all 2434
imp 2435 89
all 2436
= 356 17
imp 2438 89
all 2439
imp 2440 89
= 356 5
imp 2442 89
all 2443
imp 2444 89
= 356 69
imp 2446 89
all 2447
imp 2448 89
imp 2445 2449
imp 2441 2450
all 2451
all 2452
= 2397 17
imp 2454 89
all 2455
imp 2456 89
= 2397 69
imp 2458 89
all 2459
imp 2460 89
imp 2457 2461
all 2462
all 2463
all 2464
imp 173 108
all 2466
all 2467
= 25 69
imp 2469 89
all 2470
imp 2471 89
imp 2445 2472
all 2473
all 2474
= 8 112
imp 2476 89
all 2477
imp 2478 89
= 59 17
imp 2480 89
all 2481
imp 2482 89
imp 2479 2483
imp 2445 2484
all 2485
imp 121 89
imp 2486 2487
imp 2488 89
imp 2489 89
imp 2445 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
all 2495
all 2496
= 279 17
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 278 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
all 2507
all 2508
imp 316 307
all 2510
all 2511
all 2512
all 2513
imp 307 89
all 2515
imp 2516 89
all 2517
all 2518
all 2519
imp 2445 197
all 2521
* 5 5
* 5 2523
s 2524
= 58 2525
imp 2526 89
all 2527
imp 2528 89
imp 2445 2529
all 2530
* 112 17
* 2532 59
* 148 70
= 2533 2534
all 2535
all 2536
all 2537
all 2538
= 356 127
imp 2540 89
all 2541
imp 2542 89
= 8 127
imp 2544 89
all 2545
imp 2546 89
= 59 240
imp 2548 89
all 2549
imp 2550 89
imp 2547 2551
imp 2445 2552
all 2553
= 25 112
imp 2555 89
all 2556
imp 2557 89
* 168 240
s 2559
* 2560 5
* 261 240
s 2562
* 2563 1
s 2564
= 2561 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 234 2572
imp 2558 2573
imp 2554 2574
imp 2543 2575
all 2576
all 2577
all 2578
all 2579
s 70
* 5 2581
+ 2582 1
* 17 2583
s 2584
s 69
* 2586 2581
= 2585 2587
all 2588
all 2589
all 2590
= 59 112
imp 2592 89
all 2593
imp 2594 89
imp 204 2595
imp 2445 2596
all 2597
= 7 112
imp 2599 89
all 2600
imp 2601 89
* 6 127
s 2603
* 2604 1
* 323 17
s 2606
= 2605 2607
imp 2608 89
all 2609
imp 2610 89
imp 2602 2611
all 2612
imp 2613 89
all 2614
imp 2615 89
imp 2598 2616
imp 2441 2617
all 2618
all 2619
s 266
+ 2532 5
* 2621 2622
+ 17 2623
* 1 2622
+ 2625 17
* 2626 261
+ 2627 5
= 2624 2628
all 2629
all 2630
all 2631
all 2632
* 323 1
= 2634 5
imp 2635 89
all 2636
imp 2637 89
+ 240 5
= 2639 329
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 327 2644
imp 2645 89
imp 2638 2646
imp 336 2647
all 2648
all 2649
all 2650
all 2651
all 2652
= 356 112
imp 2654 89
all 2655
imp 2656 89
= 59 127
imp 2658 89
all 2659
imp 2660 89
imp 2479 2661
imp 2445 2662
all 2663
= 5 329
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 327 2669
imp 2670 89
= 169 240
imp 2672 89
all 2673
imp 2674 89
* 168 522
s 2676
= 7 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 5
= 600 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
= 112 2683
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2681 2695
imp 2696 89
imp 2690 2697
imp 2675 2698
all 2699
all 2700
imp 2701 89
imp 2671 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2479 2707
imp 2664 2708
imp 2657 2709
all 2710
all 2711
all 2712
all 2713
imp 307 2547
all 2715
all 2716
all 2717
all 2718
= 128 5
imp 2720 89
all 2721
imp 2722 89
* 168 127
s 2724
= 7 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 5
= 112 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2690 2738
imp 2675 2739
all 2740
all 2741
imp 2742 89
all 2743
imp 2744 89
imp 2723 2745
imp 2486 2746
imp 2445 2747
all 2748
all 2749
all 2750
all 2751
s 246
= 372 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 112
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
= 169 522
imp 2767 89
all 2768
imp 2769 89
* 168 600
s 2771
= 7 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 5
= 392 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 307
imp 2770 2786
all 2787
all 2788
imp 2789 89
imp 2766 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
all 2798
all 2799
all 2800
all 2801
* 168 392
s 2803
= 7 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 5
= 724 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
imp 2817 2690
imp 2675 2818
all 2819
all 2820
= 169 112
imp 2822 89
all 2823
imp 2824 89
= 240 2731
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2729 2830
imp 2831 89
imp 2832 2690
imp 2825 2833
imp 2821 2834
all 2835
all 2836
all 2837
all 2838
all 2839
all 2840
all 2841
imp 2770 445
all 2843
all 2844
imp 2766 89
imp 2845 2846
imp 2847 89
imp 2848 89
imp 420 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
= 169 523
imp 2858 89
all 2859
imp 2860 89
imp 2861 445
all 2862
all 2863
* 238 112
s 2865
+ 2866 1
= 2867 1065
imp 2868 89
all 2869
imp 2870 89
+ 1070 2865
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
imp 2879 89
imp 2864 2880
imp 2881 89
imp 2882 89
imp 420 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2857 2891
all 2892
all 2893
imp 2857 89
all 2895
imp 2896 89
all 2897
imp 384 89
imp 2420 2899
imp 2900 89
imp 2901 89
imp 420 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
= 1 51
imp 2910 2911
all 2912
imp 1078 89
imp 2864 2914
imp 2915 89
imp 2916 89
imp 420 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
= 169 600
imp 2926 89
all 2927
imp 2928 89
imp 2929 445
all 2930
all 2931
imp 2382 89
imp 2932 2933
imp 2934 89
imp 2935 89
imp 420 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
* 168 1
= 5 2945
imp 2946 89
imp 2944 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2925 2952
all 2953
all 2954
imp 2857 2445
all 2956
all 2957
imp 2352 89
imp 2932 2959
imp 2960 89
imp 2961 89
imp 420 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2944 104
imp 2970 2971
all 2972
all 2973
all 2974
= 602 522
imp 2976 89
all 2977
imp 2978 89
= 127 0
imp 2979 2980
= 812 600
imp 2982 89
all 2983
imp 2984 89
= 817 614
* 59 392
= 2987 17
imp 2988 89
imp 550 2989
imp 2990 89
imp 2991 89
imp 877 2992
imp 2993 89
imp 2994 89
imp 650 2995
imp 2996 89
imp 2997 89
imp 2986 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 2985 3012
imp 3013 89
imp 2981 3014
imp 3015 89
+ 240 112
= 3017 522
= 169 403
imp 3019 89
all 3020
imp 3021 89
imp 3022 445
all 3023
all 3024
* 725 5
s 3026
= 449 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 240
= 17 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 89
imp 3025 3041
imp 3042 89
imp 3043 89
imp 420 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
= 169 614
imp 3053 89
all 3054
imp 3055 89
imp 3056 445
all 3057
all 3058
* 1551 5
s 3060
= 239 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 127
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 3074 89
imp 3059 3075
imp 3076 89
imp 3077 89
imp 420 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 550 552
imp 3086 3087
imp 3052 3088
imp 3018 3089
imp 3016 3090
all 3091
all 3092
all 3093
all 3094
all 3095
all 3096
all 3097
= 372 17
imp 3099 89
all 3100
imp 3101 89
imp 3102 191
imp 3086 556
imp 3104 89
imp 3105 89
imp 3052 3106
imp 3107 89
imp 3108 89
imp 3018 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 2558 3123
imp 3124 89
imp 3103 3125
imp 3126 89
imp 3127 191
imp 3102 3128
all 3129
all 3130
all 3131
= 239 112
imp 3133 89
all 3134
imp 3135 89
= 5 0
imp 3136 3137
= 113 127
imp 3139 89
all 3140
imp 3141 89
+ 522 112
= 3143 600
= 169 732
imp 3145 89
all 3146
imp 3147 89
imp 3148 445
all 3149
all 3150
* 1240 5
s 3152
= 449 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 240
= 17 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
imp 3166 89
imp 3151 3167
imp 3168 89
imp 3169 89
imp 420 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
= 239 3027
imp 3179 89
all 3180
imp 3181 89
+ 3032 127
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3190 89
imp 3025 3191
imp 3192 89
imp 3193 89
imp 420 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
* 59 240
= 3203 17
imp 3204 89
imp 550 3205
imp 3206 89
imp 3207 89
imp 3202 3208
imp 3209 89
imp 3210 89
imp 3178 3211
imp 3212 89
imp 3213 89
imp 3144 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3142 3228
imp 3229 89
imp 3138 3230
imp 3231 89
imp 3136 191
imp 3202 556
imp 3234 89
imp 3235 89
imp 3178 3236
imp 3237 89
imp 3238 89
imp 3144 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3142 3253
imp 3254 89
imp 3233 3255
imp 3256 89
imp 3257 104
imp 3232 3258
all 3259
all 3260
all 3261
all 3262
= 449 127
imp 3264 89
all 3265
imp 3266 89
imp 3267 191
= 128 240
imp 3269 89
all 3270
imp 3271 89
+ 600 112
= 3273 392
= 239 3153
imp 3275 89
all 3276
imp 3277 89
+ 3158 127
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 3286 89
imp 3151 3287
imp 3288 89
imp 3289 89
imp 420 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 556
imp 3299 89
imp 3300 89
imp 963 3301
imp 3302 89
imp 3303 89
imp 3274 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3272 3318
imp 3319 89
imp 3268 3320
imp 3321 89
= 127 581
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3327 587
imp 3326 589
imp 3329 89
imp 3328 3330
imp 3331 89
imp 3332 89
imp 3322 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3327 104
imp 3326 3137
imp 3340 89
imp 3339 3341
imp 3342 89
imp 3343 89
imp 3322 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 104
imp 3338 3350
all 3351
all 3352
all 3353
all 3354
= 1552 522
imp 3356 89
all 3357
imp 3358 89
imp 3359 191
= 812 392
imp 3361 89
all 3362
imp 3363 89
= 817 403
imp 1586 880
imp 3366 89
imp 3367 89
imp 3365 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3364 3382
imp 3383 89
imp 3360 3384
imp 3385 89
imp 3386 912
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
= 449 522
imp 3392 89
all 3393
imp 3394 89
imp 3395 191
= 812 240
imp 3397 89
all 3398
imp 3399 89
= 817 392
imp 963 880
imp 3402 89
imp 3403 89
imp 3401 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3400 3418
imp 3419 89
imp 3396 3420
imp 3421 89
imp 3422 712
imp 3423 89
imp 3424 89
imp 3391 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3422 743
imp 3434 89
imp 3435 89
imp 3391 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 104
imp 3433 3445
all 3446
all 3447
all 3448
all 3449
all 3450
* 241 600
s 3452
= 372 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 112
= 392 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 1633 712
imp 3467 89
imp 3468 89
imp 1618 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
= 5 70
imp 2102 3478
imp 3477 3479
imp 3466 3480
all 3481
all 3482
all 3483
all 3484
all 3485
all 3486
all 3487
all 3488
imp 538 1923
imp 3490 89
imp 3491 89
imp 371 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
* 601 5
s 3501
= 449 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 240
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
= 7 392
imp 3516 89
all 3517
imp 3518 89
+ 659 1
= 3520 392
imp 3521 89
all 3522
imp 3523 89
imp 3524 191
= 398 658
imp 3526 89
all 3527
imp 3528 89
= 404 1102
v n25
= 169 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 445
all 3536
all 3537
v n23
s 3539
* 3540 5
s 3541
= 449 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 240
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
imp 3555 89
imp 3538 3556
imp 3557 89
imp 3558 89
imp 420 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 559
imp 3568 89
imp 3569 89
imp 3530 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3529 3584
imp 3585 89
imp 3525 3586
imp 3587 89
imp 3588 594
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 602 616
imp 3594 89
all 3595
imp 3596 89
imp 3597 191
+ 616 1
= 3599 600
imp 3600 89
all 3601
imp 3602 89
+ 1176 112
= 3604 614
= 169 3539
imp 3606 89
all 3607
imp 3608 89
imp 3609 445
all 3610
all 3611
s 421
* 3613 5
s 3614
= 239 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 127
= 17 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
imp 3628 89
imp 3612 3629
imp 3630 89
imp 3631 89
imp 420 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 556
imp 3641 89
imp 3642 89
imp 650 3643
imp 3644 89
imp 3645 89
imp 3605 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3603 3660
imp 3661 89
imp 3598 3662
imp 3663 89
imp 3664 712
imp 3665 89
imp 3666 89
imp 3593 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
* 390 616
s 3676
= 7 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 5
= 405 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 743
imp 3691 89
imp 3692 89
imp 3675 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 773
imp 3702 89
imp 3703 89
imp 336 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3519 3712
all 3713
imp 3714 89
imp 3515 3715
imp 3716 89
imp 3717 89
imp 371 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
= 372 3502
imp 3727 89
all 3728
imp 3729 89
+ 3507 112
= 17 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
+ 971 1
= 3739 522
imp 3740 89
all 3741
imp 3742 89
imp 3743 191
= 812 616
imp 3745 89
all 3746
imp 3747 89
= 817 1176
= 449 3615
imp 3750 89
all 3751
imp 3752 89
+ 3620 240
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 3612 3762
imp 3763 89
imp 3764 89
imp 420 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 880
imp 3774 89
imp 3775 89
imp 3749 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3748 3790
imp 3791 89
imp 3744 3792
imp 3793 89
imp 3794 912
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
= 449 389
imp 3800 89
all 3801
imp 3802 89
imp 3803 191
+ 389 1
= 3805 240
imp 3806 89
all 3807
imp 3808 89
+ 405 112
= 3810 392
= 239 453
imp 3812 89
all 3813
imp 3814 89
+ 458 127
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 448 3824
imp 3825 89
imp 3826 89
imp 420 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 556
imp 3836 89
imp 3837 89
imp 963 3838
imp 3839 89
imp 3840 89
imp 3811 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3809 3855
imp 3856 89
imp 3804 3857
imp 3858 89
imp 3859 743
imp 3860 89
imp 3861 89
imp 3799 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 773
imp 3871 89
imp 3872 89
imp 336 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3519 3881
all 3882
imp 3883 89
imp 3738 3884
imp 3885 89
imp 3886 89
imp 371 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 17 2397
imp 3895 3896
imp 3726 3897
= 7 724
imp 3899 89
all 3900
imp 3901 89
+ 1177 1
= 3903 392
imp 3904 89
all 3905
imp 3906 89
imp 3907 191
= 398 1176
imp 3909 89
all 3910
imp 3911 89
= 404 421
v n26
= 169 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 445
all 3919
all 3920
s 1320
* 3922 5
s 3923
= 449 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 240
= 17 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
imp 3937 89
imp 3921 3938
imp 3939 89
imp 3940 89
imp 420 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 559
imp 3950 89
imp 3951 89
imp 3913 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3912 3966
imp 3967 89
imp 3908 3968
imp 3969 89
imp 3970 594
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
= 602 405
imp 3976 89
all 3977
imp 3978 89
imp 3979 191
+ 405 1
= 3981 600
imp 3982 89
all 3983
imp 3984 89
+ 450 112
= 3986 614
= 239 1330
imp 3988 89
all 3989
imp 3990 89
+ 1335 127
= 17 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
imp 3999 89
imp 1327 4000
imp 4001 89
imp 4002 89
imp 420 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 556
imp 4012 89
imp 4013 89
imp 650 4014
imp 4015 89
imp 4016 89
imp 3987 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 3985 4031
imp 4032 89
imp 3980 4033
imp 4034 89
imp 4035 712
imp 4036 89
imp 4037 89
imp 3975 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
* 487 405
s 4047
= 7 4048
imp 4049 89
all 4050
imp 4051 89
* 1 4048
+ 4053 5
= 658 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4052 4059
imp 4060 89
imp 4061 743
imp 4062 89
imp 4063 89
imp 4046 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 773
imp 4073 89
imp 4074 89
imp 336 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 3902 4083
all 4084
imp 4085 89
imp 3074 4086
imp 4087 89
imp 4088 89
imp 371 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
= 372 3061
imp 4098 89
all 4099
imp 4100 89
+ 3066 112
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
= 1309 522
imp 4110 89
all 4111
imp 4112 89
imp 4113 191
= 812 405
imp 4115 89
all 4116
imp 4117 89
= 817 450
imp 1355 880
imp 4120 89
imp 4121 89
imp 4119 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4118 4136
imp 4137 89
imp 4114 4138
imp 4139 89
imp 4140 912
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
= 449 486
imp 4146 89
all 4147
imp 4148 89
imp 4149 191
= 1387 240
imp 4151 89
all 4152
imp 4153 89
= 1392 392
imp 963 1420
imp 4156 89
imp 4157 89
imp 4155 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4154 4172
imp 4173 89
imp 4150 4174
imp 4175 89
imp 4176 743
imp 4177 89
imp 4178 89
imp 4145 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 773
imp 4188 89
imp 4189 89
imp 336 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 3902 4198
all 4199
imp 4200 89
imp 4109 4201
imp 4202 89
imp 4203 89
imp 371 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 2331
imp 4097 4213
all 4214
= 372 600
imp 4216 89
all 4217
imp 4218 89
imp 1255 712
imp 4220 89
imp 4221 89
imp 1239 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
* 240 1
= 5 4231
imp 1806 4232
imp 4230 4233
imp 4219 4234
all 4235
all 4236
all 4237
= 3739 392
imp 4239 89
all 4240
imp 4241 89
imp 4242 191
= 398 616
imp 4244 89
all 4245
imp 4246 89
= 404 1176
imp 3773 559
imp 4249 89
imp 4250 89
imp 4248 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4247 4265
imp 4266 89
imp 4243 4267
imp 4268 89
imp 4269 594
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
= 602 389
imp 4275 89
all 4276
imp 4277 89
imp 4278 191
= 3805 600
imp 4280 89
all 4281
imp 4282 89
= 3810 614
imp 650 3838
imp 4285 89
imp 4286 89
imp 4284 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4283 4301
imp 4302 89
imp 4279 4303
imp 4304 89
imp 4305 712
imp 4306 89
imp 4307 89
imp 4274 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
* 805 389
s 4317
= 7 4318
imp 4319 89
all 4320
imp 4321 89
* 1 4318
+ 4323 5
= 486 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4322 4329
imp 4330 89
imp 4331 712
imp 4332 89
imp 4333 89
imp 4316 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
= 391 522
imp 4343 89
all 4344
imp 4345 89
imp 4346 191
= 812 389
imp 4348 89
all 4349
imp 4350 89
= 817 405
imp 478 880
imp 4353 89
imp 4354 89
imp 4352 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4351 4369
imp 4370 89
imp 4347 4371
imp 4372 89
imp 4373 912
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
= 449 403
imp 4379 89
all 4380
imp 4381 89
imp 4382 191
= 608 240
imp 4384 89
all 4385
imp 4386 89
= 613 392
imp 963 689
imp 4389 89
imp 4390 89
imp 4388 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4387 4405
imp 4406 89
imp 4383 4407
imp 4408 89
imp 4409 743
imp 4410 89
imp 4411 89
imp 4378 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
* 522 1
= 5 4421
imp 4420 4422
imp 4342 4423
imp 2122 4424
all 4425
all 4426
all 4427
+ 451 1
= 4429 392
imp 4430 89
all 4431
imp 4432 89
imp 4433 191
= 398 450
imp 4435 89
all 4436
imp 4437 89
= 404 1094
v n27
= 169 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 445
all 4445
all 4446
s 3531
* 4448 5
s 4449
= 449 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 240
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 89
imp 4447 4464
imp 4465 89
imp 4466 89
imp 420 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 559
imp 4476 89
imp 4477 89
imp 4439 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4438 4492
imp 4493 89
imp 4434 4494
imp 4495 89
imp 4496 594
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
= 602 658
imp 4502 89
all 4503
imp 4504 89
imp 4505 191
+ 658 1
= 4507 600
imp 4508 89
all 4509
imp 4510 89
+ 1102 112
= 4512 614
= 239 3542
imp 4514 89
all 4515
imp 4516 89
+ 3547 127
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
imp 3538 4526
imp 4527 89
imp 4528 89
imp 420 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 556
imp 4538 89
imp 4539 89
imp 650 4540
imp 4541 89
imp 4542 89
imp 4513 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4511 4557
imp 4558 89
imp 4506 4559
imp 4560 89
imp 4561 712
imp 4562 89
imp 4563 89
imp 4501 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
* 971 658
s 4573
= 7 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 5
= 1176 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 4587 743
imp 4588 89
imp 4589 89
imp 4572 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 773
imp 4599 89
imp 4600 89
imp 336 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 2356 4609
all 4610
imp 4611 89
imp 2352 4612
imp 4613 89
imp 4614 89
imp 371 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 3520 522
imp 4624 89
all 4625
imp 4626 89
imp 4627 191
= 812 658
imp 4629 89
all 4630
imp 4631 89
= 817 1102
imp 3567 880
imp 4634 89
imp 4635 89
imp 4633 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4632 4650
imp 4651 89
imp 4628 4652
imp 4653 89
imp 4654 912
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 449 616
imp 4660 89
all 4661
imp 4662 89
imp 4663 191
= 3599 240
imp 4665 89
all 4666
imp 4667 89
= 3604 392
imp 963 3643
imp 4670 89
imp 4671 89
imp 4669 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4668 4686
imp 4687 89
imp 4664 4688
imp 4689 89
imp 4690 743
imp 4691 89
imp 4692 89
imp 4659 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 773
imp 4702 89
imp 4703 89
imp 336 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 2356 4712
all 4713
imp 4714 89
imp 2382 4715
imp 4716 89
imp 4717 89
imp 371 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 4232
imp 4623 4727
all 4728
all 4729
imp 4428 4730
imp 1467 712
imp 4732 89
imp 4733 89
imp 1452 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 1909 2331
imp 4742 4743
imp 2122 4744
all 4745
all 4746
all 4747
+ 1103 1
= 4749 392
imp 4750 89
all 4751
imp 4752 89
imp 4753 191
= 398 1102
imp 4755 89
all 4756
imp 4757 89
= 404 3539
v n28
= 169 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 445
all 4765
all 4766
s 3914
* 4768 5
s 4769
= 449 4770
imp 4771 89
all 4772
imp 4773 89
* 1 4770
+ 4775 240
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4774 4781
imp 4782 89
imp 4783 89
imp 4767 4784
imp 4785 89
imp 4786 89
imp 420 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 559
imp 4796 89
imp 4797 89
imp 4759 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4758 4812
imp 4813 89
imp 4754 4814
imp 4815 89
imp 4816 594
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
= 602 1176
imp 4822 89
all 4823
imp 4824 89
imp 4825 191
+ 1176 1
= 4827 600
imp 4828 89
all 4829
imp 4830 89
+ 421 112
= 4832 614
= 239 3924
imp 4834 89
all 4835
imp 4836 89
+ 3929 127
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 3921 4846
imp 4847 89
imp 4848 89
imp 420 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 556
imp 4858 89
imp 4859 89
imp 650 4860
imp 4861 89
imp 4862 89
imp 4833 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4831 4877
imp 4878 89
imp 4826 4879
imp 4880 89
imp 4881 712
imp 4882 89
imp 4883 89
imp 4821 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
* 1308 1176
s 4893
= 7 4894
imp 4895 89
all 4896
imp 4897 89
* 1 4894
+ 4899 5
= 450 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4898 4905
imp 4906 89
imp 4907 743
imp 4908 89
imp 4909 89
imp 4892 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 773
imp 4919 89
imp 4920 89
imp 336 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 2356 4929
all 4930
imp 4931 89
imp 2352 4932
imp 4933 89
imp 4934 89
imp 371 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 3903 522
imp 4944 89
all 4945
imp 4946 89
imp 4947 191
= 812 1176
imp 4949 89
all 4950
imp 4951 89
= 817 421
imp 3949 880
imp 4954 89
imp 4955 89
imp 4953 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4952 4970
imp 4971 89
imp 4948 4972
imp 4973 89
imp 4974 912
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
= 449 405
imp 4980 89
all 4981
imp 4982 89
imp 4983 191
= 3981 240
imp 4985 89
all 4986
imp 4987 89
= 3986 392
imp 963 4014
imp 4990 89
imp 4991 89
imp 4989 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4988 5006
imp 5007 89
imp 4984 5008
imp 5009 89
imp 5010 743
imp 5011 89
imp 5012 89
imp 4979 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 773
imp 5022 89
imp 5023 89
imp 336 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 2356 5032
all 5033
imp 5034 89
imp 2382 5035
imp 5036 89
imp 5037 89
imp 371 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 2398
imp 4943 5047
all 5048
all 5049
imp 4748 5050
all 5051
imp 3593 2192
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
* 1551 616
s 5061
= 7 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 5
= 405 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
imp 5075 712
imp 5076 89
imp 5077 89
imp 5060 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 3799 2321
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 2331
imp 5086 5095
imp 2122 5096
all 5097
all 5098
all 5099
+ 3613 1
= 5101 392
imp 5102 89
all 5103
imp 5104 89
imp 5105 191
= 398 421
imp 5107 89
all 5108
imp 5109 89
= 404 1320
v n29
= 169 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 445
all 5117
all 5118
s 4440
* 5120 5
s 5121
= 449 5122
imp 5123 89
all 5124
imp 5125 89
* 1 5122
+ 5127 240
= 17 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5126 5133
imp 5134 89
imp 5135 89
imp 5119 5136
imp 5137 89
imp 5138 89
imp 420 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 559
imp 5148 89
imp 5149 89
imp 5111 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5110 5164
imp 5165 89
imp 5106 5166
imp 5167 89
imp 5168 594
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 1444
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
* 850 450
s 5182
= 7 5183
imp 5184 89
all 5185
imp 5186 89
* 1 5183
+ 5188 5
= 1102 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5187 5194
imp 5195 89
imp 5196 743
imp 5197 89
imp 5198 89
imp 5181 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 773
imp 5208 89
imp 5209 89
imp 336 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 2356 5218
all 5219
imp 5220 89
imp 2352 5221
imp 5222 89
imp 5223 89
imp 371 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 4429 522
imp 5233 89
all 5234
imp 5235 89
imp 5236 191
= 812 450
imp 5238 89
all 5239
imp 5240 89
= 817 1094
imp 4475 880
imp 5243 89
imp 5244 89
imp 5242 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5241 5259
imp 5260 89
imp 5237 5261
imp 5262 89
imp 5263 912
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 1901
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 773
imp 5277 89
imp 5278 89
imp 336 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 2356 5287
all 5288
imp 5289 89
imp 2382 5290
imp 5291 89
imp 5292 89
imp 371 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 2398
imp 5232 5302
all 5303
all 5304
imp 5100 5305
all 5306
all 5307
* 1551 405
s 5309
= 7 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 5
= 658 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
imp 5323 712
imp 5324 89
imp 5325 89
imp 2200 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 2332
imp 2122 5335
all 5336
all 5337
all 5338
* 850 1102
s 5340
= 7 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 5
= 421 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 5354 743
imp 5355 89
imp 5356 89
imp 1452 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 773
imp 5366 89
imp 5367 89
imp 336 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 2356 5376
all 5377
imp 5378 89
imp 2352 5379
imp 5380 89
imp 5381 89
imp 371 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 2399
all 5391
all 5392
imp 5339 5393
all 5394
all 5395
all 5396
= 1176 2208
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 2206 5402
imp 5403 89
imp 5404 712
imp 5405 89
imp 5406 89
imp 2200 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 2332
imp 2122 5416
all 5417
all 5418
all 5419
= 1094 1460
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 1458 5425
imp 5426 89
imp 5427 743
imp 5428 89
imp 5429 89
imp 1452 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 773
imp 5439 89
imp 5440 89
imp 336 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 2356 5449
all 5450
imp 5451 89
imp 2352 5452
imp 5453 89
imp 5454 89
imp 371 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 2399
all 5464
all 5465
imp 5420 5466
all 5467
all 5468
all 5469
all 5470
hyp
spec 2408 600 5472
spec 5471 522 5473
spec 5397 240 5474
spec 5308 127 5475
spec 5052 17 5476
spec 4731 112 5477
= 2036 2202
imp 5479 89
all 5480
imp 5481 89
+ 2207 522
= 403 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
= 602 727
imp 5491 89
all 5492
imp 5493 89
+ 733 600
= 732 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
= 3739 724
imp 5503 89
all 5504
imp 5505 89
imp 5506 191
= 923 616
imp 5508 89
all 5509
imp 5510 89
= 928 1176
imp 3773 1001
imp 5513 89
imp 5514 89
imp 5512 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5511 5529
imp 5530 89
imp 5507 5531
imp 5532 89
imp 5533 1545
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
= 1552 389
imp 5539 89
all 5540
imp 5541 89
imp 5542 191
= 3805 392
imp 5544 89
all 5545
imp 5546 89
= 3810 403
imp 1586 3838
imp 5549 89
imp 5550 89
imp 5548 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5547 5565
imp 5566 89
imp 5543 5567
imp 5568 89
imp 5569 712
imp 5570 89
imp 5571 89
imp 5538 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 127 59
imp 5581 89
imp 4331 5582
imp 5583 89
imp 5584 89
imp 5580 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
= 391 600
imp 5594 89
all 5595
imp 5596 89
imp 5597 191
= 1941 389
imp 5599 89
all 5600
imp 5601 89
= 1946 405
imp 478 1998
imp 5604 89
imp 5605 89
imp 5603 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5602 5620
imp 5621 89
imp 5598 5622
imp 5623 89
imp 5624 2030
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
= 2036 403
imp 5630 89
all 5631
imp 5632 89
imp 5633 191
= 608 522
imp 5635 89
all 5636
imp 5637 89
= 613 724
imp 2070 689
imp 5640 89
imp 5641 89
imp 5639 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5638 5656
imp 5657 89
imp 5634 5658
imp 5659 89
imp 5660 743
imp 5661 89
imp 5662 89
imp 5629 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
= 17 4421
imp 5671 5672
imp 5593 5673
imp 5502 5674
= 1552 1242
imp 5676 89
all 5677
imp 5678 89
+ 1247 392
= 389 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
= 1309 614
imp 5688 89
all 5689
imp 5690 89
imp 5691 191
= 1731 405
imp 5693 89
all 5694
imp 5695 89
= 1736 450
imp 1355 1774
imp 5698 89
imp 5699 89
imp 5697 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5696 5714
imp 5715 89
imp 5692 5716
imp 5717 89
= 614 581
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5723 587
imp 5722 589
imp 5725 89
imp 5724 5726
imp 5727 89
imp 5728 89
imp 5718 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
= 1935 486
imp 5735 89
all 5736
imp 5737 89
imp 5738 191
= 1387 724
imp 5740 89
all 5741
imp 5742 89
= 1392 732
imp 1971 1420
imp 5745 89
imp 5746 89
imp 5744 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5743 5761
imp 5762 89
imp 5739 5763
imp 5764 89
imp 5765 712
imp 5766 89
imp 5767 89
imp 5734 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 4734
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 1228 743
imp 5785 89
imp 5786 89
imp 1156 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
* 600 1
= 5 5796
imp 5795 5797
imp 5784 5798
imp 5687 5799
all 5800
= 372 4318
imp 5802 89
all 5803
imp 5804 89
+ 4323 112
= 486 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
= 3520 403
imp 5814 89
all 5815
imp 5816 89
imp 5817 191
= 608 658
imp 5819 89
all 5820
imp 5821 89
= 613 1102
imp 3567 689
imp 5824 89
imp 5825 89
imp 5823 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5822 5840
imp 5841 89
imp 5818 5842
imp 5843 89
= 403 581
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5849 587
imp 5848 589
imp 5851 89
imp 5850 5852
imp 5853 89
imp 5854 89
imp 5844 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
= 2227 616
imp 5861 89
all 5862
imp 5863 89
imp 5864 191
= 3599 614
imp 5866 89
all 5867
imp 5868 89
= 3604 389
imp 2261 3643
imp 5871 89
imp 5872 89
imp 5870 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5869 5887
imp 5888 89
imp 5865 5889
imp 5890 89
imp 5891 712
imp 5892 89
imp 5893 89
imp 5860 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 3690 712
imp 5903 89
imp 5904 89
imp 5902 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5569 743
imp 5914 89
imp 5915 89
imp 5538 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 3478
imp 5913 5925
imp 5813 5926
all 5927
all 5928
= 372 1454
imp 5930 89
all 5931
imp 5932 89
+ 1459 112
= 616 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
= 3903 724
imp 5942 89
all 5943
imp 5944 89
imp 5945 191
= 923 1176
imp 5947 89
all 5948
imp 5949 89
= 928 421
imp 3949 1001
imp 5952 89
imp 5953 89
imp 5951 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5950 5968
imp 5969 89
imp 5946 5970
imp 5971 89
imp 5972 1545
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
= 1552 405
imp 5978 89
all 5979
imp 5980 89
imp 5981 191
= 3981 392
imp 5983 89
all 5984
imp 5985 89
= 3986 403
imp 1586 4014
imp 5988 89
imp 5989 89
imp 5987 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5986 6004
imp 6005 89
imp 5982 6006
imp 6007 89
imp 6008 712
imp 6009 89
imp 6010 89
imp 5977 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 4061 712
imp 6020 89
imp 6021 89
imp 6019 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
= 1309 600
imp 6031 89
all 6032
imp 6033 89
imp 6034 191
= 1941 405
imp 6036 89
all 6037
imp 6038 89
= 1946 450
imp 1355 1998
imp 6041 89
imp 6042 89
imp 6040 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6039 6057
imp 6058 89
imp 6035 6059
imp 6060 89
imp 6061 2030
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
= 2036 486
imp 6067 89
all 6068
imp 6069 89
imp 6070 191
= 1387 522
imp 6072 89
all 6073
imp 6074 89
= 1392 724
imp 2070 1420
imp 6077 89
imp 6078 89
imp 6076 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6075 6093
imp 6094 89
imp 6071 6095
imp 6096 89
imp 6097 743
imp 6098 89
imp 6099 89
imp 6066 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 3478
imp 6030 6109
imp 5941 6110
all 6111
all 6112
all 6113
* 241 616
s 6115
= 372 6116
imp 6117 89
all 6118
imp 6119 89
* 1 6116
+ 6121 112
= 405 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6120 6127
imp 6128 89
= 4429 724
imp 6130 89
all 6131
imp 6132 89
imp 6133 191
= 923 450
imp 6135 89
all 6136
imp 6137 89
= 928 1094
imp 4475 1001
imp 6140 89
imp 6141 89
imp 6139 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6138 6156
imp 6157 89
imp 6134 6158
imp 6159 89
imp 6160 1545
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 1610
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
* 601 658
s 6174
= 7 6175
imp 6176 89
all 6177
imp 6178 89
* 1 6175
+ 6180 5
= 1176 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6179 6186
imp 6187 89
imp 6188 712
imp 6189 89
imp 6190 89
imp 6173 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
= 3520 600
imp 6200 89
all 6201
imp 6202 89
imp 6203 191
= 1941 658
imp 6205 89
all 6206
imp 6207 89
= 1946 1102
imp 3567 1998
imp 6210 89
imp 6211 89
imp 6209 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6208 6226
imp 6227 89
imp 6204 6228
imp 6229 89
imp 6230 2030
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 2094
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 3478
imp 6199 6244
imp 6129 6245
all 6246
all 6247
all 6248
all 6249
* 241 405
s 6251
= 372 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 112
= 658 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
* 601 1176
s 6266
= 7 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 5
= 450 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
imp 6280 712
imp 6281 89
imp 6282 89
imp 1618 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 3479
imp 6265 6292
all 6293
all 6294
all 6295
all 6296
all 6297
= 1176 3459
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 3457 6303
imp 6304 89
= 1102 1626
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 1624 6310
imp 6311 89
imp 6312 712
imp 6313 89
imp 6314 89
imp 1618 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 3479
imp 6305 6324
all 6325
all 6326
all 6327
all 6328
all 6329
all 6330
spec 3488 614 5472
spec 6331 724 6332
spec 6298 392 6333
spec 6250 600 6334
spec 6114 17 6335
spec 5929 240 6336
spec 5801 5 6337
spec 5675 1 6338
mp 5490 6339 5472
mp 4230 6340 5472
mp 1806 6341 5472
intro 6342
intro 6343
intro 6344
gen 6345
gen 6346
gen 6347
mp 4238 5478 6348
spec 4215 5 6349
spec 3898 1 6350
mp 1503 6351 5472
mp 3500 6352 5472
intro 6353
intro 6354
intro 6355
gen 6356
gen 6357
gen 6358
gen 6359
gen 6360
gen 6361
gen 6362
gen 6363
intro 6364
= 17 148
= 112 146
= 127 1
= 69 1
* 17 127
* 240 112
= 1 6371
* 1 240
= 4231 6373
spec 66 127 5472
spec 6374 17 6375
refl 146
law 6377
subst 6372 146 6370 6376 6378
* 112 240
= 64 6380
= 1 17
imp 1607 5582
imp 6383 89
imp 6384 89
imp 1550 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
= 1665 614
imp 6394 89
all 6395
imp 6396 89
imp 6397 191
= 1731 732
imp 6399 89
all 6400
imp 6401 89
= 1736 616
imp 1699 1774
imp 6404 89
imp 6405 89
imp 6403 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6402 6420
imp 6421 89
imp 6398 6422
imp 6423 89
imp 6424 5729
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
= 1935 614
imp 6430 89
all 6431
imp 6432 89
imp 6433 191
= 1731 724
imp 6435 89
all 6436
imp 6437 89
= 1736 732
imp 1971 1774
imp 6440 89
imp 6441 89
imp 6439 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6438 6456
imp 6457 89
imp 6434 6458
imp 6459 89
imp 6460 5582
imp 6461 89
imp 6462 89
imp 6429 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6460 743
imp 6472 89
imp 6473 89
imp 6429 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 587
imp 6471 6483
= 391 403
imp 6485 89
all 6486
imp 6487 89
imp 6488 191
= 608 389
imp 6490 89
all 6491
imp 6492 89
= 613 405
imp 478 689
imp 6495 89
imp 6496 89
imp 6494 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6493 6511
imp 6512 89
imp 6489 6513
imp 6514 89
imp 6515 5855
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
= 2227 403
imp 6521 89
all 6522
imp 6523 89
imp 6524 191
= 608 614
imp 6526 89
all 6527
imp 6528 89
= 613 389
imp 2261 689
imp 6531 89
imp 6532 89
imp 6530 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6529 6547
imp 6548 89
imp 6525 6549
imp 6550 89
imp 6551 712
imp 6552 89
imp 6553 89
imp 6520 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6551 743
imp 6563 89
imp 6564 89
imp 6520 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 104
imp 6562 6574
all 6575
imp 1898 712
imp 6577 89
imp 6578 89
imp 1867 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 1909 104
imp 6587 6588
all 6589
all 6590
imp 3799 3425
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 3799 3436
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 104
imp 6599 6608
all 6609
all 6610
all 6611
spec 3450 600 5472
spec 6612 522 6613
spec 6591 240 6614
spec 6576 5 6615
spec 6484 17 6616
mp 1618 6617 5472
mp 6393 6618 5472
refl 5
law 6620
subst 6382 5 17 6619 6621
= 2397 6380
= 1 5
= 449 1620
imp 6625 89
all 6626
imp 6627 89
+ 1625 240
= 614 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
= 169 2202
imp 6637 89
all 6638
imp 6639 89
+ 2207 17
= 403 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 2215 104
imp 6648 6649
= 169 727
imp 6651 89
all 6652
imp 6653 89
+ 733 17
= 732 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 741 104
imp 6662 6663
all 6664
* 261 732
s 6666
= 169 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 17
= 389 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 7 6667
imp 6681 89
all 6682
imp 6683 89
+ 6672 5
= 389 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 104
imp 6680 6693
all 6694
all 6695
= 486 329
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 327 6701
imp 6702 89
= 486 341
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 340 6708
imp 6709 89
imp 6710 104
imp 6703 6711
all 6712
all 6713
all 6714
spec 354 724 5472
spec 6715 392 6716
spec 6696 522 6717
spec 6665 1 6718
spec 6650 127 6719
mp 1633 6720 5472
mp 6636 6721 5472
refl 1
law 6723
subst 6624 1 127 6722 6724
refl 6370
law 6726
subst 6623 127 1 6725 6727
subst 6381 17 5 6622 6728
subst 6369 6370 146 6379 6729
subst 6368 59 146 6730 5472
intro 6731
mp 711 5472 5472
intro 6733
intro 6734
mp 3467 5472 6735
intro 6736
dne 6737
mp 711 6732 6738
intro 6739
mp 1633 5472 5472
intro 6741
intro 6742
mp 3467 5472 6743
intro 6744
dne 6745
mp 1633 6740 6746
intro 6747
mp 3468 5472 5472
intro 6749
intro 6750
mp 3470 5472 6751
intro 6752
dne 6753
mp 3468 6748 6754
intro 6755
mp 1618 5472 5472
intro 6757
intro 6758
mp 3470 5472 6759
intro 6760
dne 6761
mp 1618 6756 6762
intro 6763
mp 3471 6764 5472
mp 6367 5472 6765
intro 6766
gen 6767
mp 3473 5472 6768
intro 6769
dne 6770
mp 6366 5472 6771
intro 6772
gen 6773
mp 3476 5472 6774
intro 6775
dne 6776
intro 6777
intro 6778
intro 6779
gen 6780
gen 6781
gen 6782
gen 6783
gen 6784
gen 6785
gen 6786
gen 6787
mp 3489 6365 6788
intro 6789
= 112 17
= 2227 392
imp 6792 89
all 6793
imp 6794 89
imp 6795 191
= 398 614
imp 6797 89
all 6798
imp 6799 89
= 404 389
imp 2261 559
imp 6802 89
imp 6803 89
imp 6801 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6800 6818
imp 6819 89
imp 6796 6820
imp 6821 89
imp 6822 594
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
= 602 392
imp 6828 89
all 6829
imp 6830 89
imp 6831 191
= 398 600
imp 6833 89
all 6834
imp 6835 89
= 404 614
imp 650 559
imp 6838 89
imp 6839 89
imp 6837 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6836 6854
imp 6855 89
imp 6832 6856
imp 6857 89
imp 6858 5582
imp 6859 89
imp 6860 89
imp 6827 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
= 127 112
= 240 127
= 522 1
* 127 112
= 6872 1
= 1 240
refl 127
law 6875
subst 6874 127 59 5472 6876
* 1 112
= 6878 69
= 1 127
imp 586 6368
imp 585 2980
imp 6882 89
imp 6881 6883
imp 6884 89
imp 6885 89
imp 6822 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
= 240 1
imp 1539 6892
= 240 0
imp 1538 6894
imp 6895 89
imp 6893 6896
imp 6897 89
imp 6898 89
imp 1534 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 1539 104
imp 1538 3137
imp 6906 89
imp 6905 6907
imp 6908 89
imp 6909 89
imp 1534 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 6368
imp 6904 6916
imp 5723 104
imp 5722 3137
imp 6919 89
imp 6918 6920
imp 6921 89
imp 6922 89
imp 6424 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 104
imp 6429 6929
all 6930
= 391 127
imp 6932 89
all 6933
imp 6934 89
imp 6935 191
= 128 389
imp 6937 89
all 6938
imp 6939 89
= 3273 405
imp 478 3301
imp 6942 89
imp 6943 89
imp 6941 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6940 6958
imp 6959 89
imp 6936 6960
imp 6961 89
imp 6962 3333
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6962 3344
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 104
imp 6967 6973
all 6974
all 6975
spec 3354 392 5472
spec 6976 522 6977
spec 6931 112 6978
spec 6917 5 6979
mp 6891 6980 5472
mp 6827 6981 5472
refl 112
law 6983
subst 6880 112 5 6982 6984
= 70 69
= 1 112
imp 6831 589
* 59 522
= 6989 17
imp 6990 89
imp 550 6991
imp 6992 89
imp 6993 89
imp 514 6994
imp 6995 89
imp 6996 89
imp 650 6997
imp 6998 89
imp 6999 89
imp 6837 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 6836 7014
imp 7015 89
imp 6988 7016
imp 7017 89
= 112 0
imp 1556 7019
* 59 600
= 7021 17
imp 7022 89
imp 550 7023
imp 7024 89
imp 7025 89
imp 998 7026
imp 7027 89
imp 7028 89
imp 1586 7029
imp 7030 89
imp 7031 89
imp 1562 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 1561 7046
imp 7047 89
imp 7020 7048
imp 7049 89
= 112 1
imp 1607 7051
imp 7050 7052
imp 6433 3137
imp 1771 3208
imp 7055 89
imp 7056 89
imp 1971 7057
imp 7058 89
imp 7059 89
imp 6439 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 6438 7074
imp 7075 89
imp 7054 7076
imp 7077 89
imp 6460 104
imp 7078 7079
all 7080
= 2227 112
imp 7082 89
all 7083
imp 7084 89
imp 7085 3137
= 113 614
imp 7087 89
all 7088
imp 7089 89
= 3143 389
imp 2261 3211
imp 7092 89
imp 7093 89
imp 7091 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7090 7108
imp 7109 89
imp 7086 7110
imp 7111 89
imp 7085 191
imp 2261 3236
imp 7114 89
imp 7115 89
imp 7091 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7090 7130
imp 7131 89
imp 7113 7132
imp 7133 89
imp 7134 104
imp 7112 7135
all 7136
all 7137
spec 3262 522 5472
spec 7138 600 7139
spec 7081 17 7140
spec 7053 1 7141
mp 7018 7142 5472
mp 6858 7143 5472
refl 17
law 7145
subst 6987 17 1 7144 7146
refl 59
law 7148
subst 6986 1 17 7147 7149
subst 6879 5 112 6985 7150
subst 6873 59 127 6877 7151
subst 6871 2532 127 7152 5472
intro 7153
mp 5581 5472 5472
intro 7155
intro 7156
mp 6859 5472 7157
intro 7158
dne 7159
mp 5581 7154 7160
intro 7161
mp 6858 5472 5472
intro 7163
intro 7164
mp 6859 5472 7165
intro 7166
dne 7167
mp 6858 7162 7168
intro 7169
mp 6860 5472 5472
intro 7171
intro 7172
mp 6862 5472 7173
intro 7174
dne 7175
mp 6860 7170 7176
intro 7177
mp 6827 5472 5472
intro 7179
intro 7180
mp 6862 5472 7181
intro 7182
dne 7183
mp 6827 7178 7184
intro 7185
mp 6863 7186 5472
mp 6870 5472 7187
intro 7188
gen 7189
mp 6865 5472 7190
intro 7191
dne 7192
mp 6869 5472 7193
intro 7194
gen 7195
mp 6868 5472 7196
intro 7197
dne 7198
intro 7199
mp 3423 5472 6735
intro 7201
dne 7202
mp 711 7200 7203
intro 7204
mp 3422 5472 5472
intro 7206
intro 7207
mp 3423 5472 7208
intro 7209
dne 7210
mp 3422 7205 7211
intro 7212
mp 3424 5472 5472
intro 7214
intro 7215
mp 3426 5472 7216
intro 7217
dne 7218
mp 3424 7213 7219
intro 7220
mp 3391 5472 5472
intro 7222
intro 7223
mp 3426 5472 7224
intro 7225
dne 7226
mp 3391 7221 7227
intro 7228
mp 3427 7229 5472
mp 6791 5472 7230
intro 7231
gen 7232
mp 3429 5472 7233
intro 7234
dne 7235
mp 37 5472 7236
intro 7237
gen 7238
mp 3432 5472 7239
intro 7240
dne 7241
intro 7242
intro 7243
gen 7244
gen 7245
gen 7246
gen 7247
gen 7248
mp 3451 6790 7249
intro 7250
= 2036 240
imp 7252 89
all 7253
imp 7254 89
imp 7255 191
+ 240 1
= 7257 522
imp 7258 89
all 7259
imp 7260 89
+ 392 112
= 7262 724
= 239 938
imp 7264 89
all 7265
imp 7266 89
+ 943 127
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
imp 7275 89
imp 936 7276
imp 7277 89
imp 7278 89
imp 420 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 556
imp 7288 89
imp 7289 89
imp 2070 7290
imp 7291 89
imp 7292 89
imp 7263 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7261 7307
imp 7308 89
imp 7256 7309
imp 7310 89
= 240 581
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7316 587
imp 7315 589
imp 7318 89
imp 7317 7319
imp 7320 89
imp 7321 89
imp 7311 7322
imp 7323 89
imp 7324 89
all 7325
mp 7316 5472 5472
subst 6987 17 1 7327 7146
imp 7255 3137
imp 7287 3208
imp 7330 89
imp 7331 89
imp 2070 7332
imp 7333 89
imp 7334 89
imp 7263 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7261 7349
imp 7350 89
imp 7329 7351
imp 7352 89
imp 2979 589
imp 877 6994
imp 7355 89
imp 7356 89
imp 650 7357
imp 7358 89
imp 7359 89
imp 2986 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 2985 7374
imp 7375 89
imp 7354 7376
imp 7377 89
imp 2979 191
imp 650 880
imp 7380 89
imp 7381 89
imp 2986 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 2985 7396
imp 7397 89
imp 7379 7398
imp 7399 89
imp 7400 587
imp 7378 7401
= 1552 600
imp 7403 89
all 7404
imp 7405 89
imp 7406 3137
= 1941 392
imp 7408 89
all 7409
imp 7410 89
= 1946 403
imp 1995 3208
imp 7413 89
imp 7414 89
imp 1586 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7411 7432
imp 7433 89
imp 7407 7434
imp 7435 89
imp 7406 191
imp 1586 1998
imp 7438 89
imp 7439 89
imp 7412 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7411 7454
imp 7455 89
imp 7437 7456
imp 7457 89
imp 7458 104
imp 7436 7459
all 7460
= 1935 112
imp 7462 89
all 7463
imp 7464 89
imp 7465 3137
= 113 724
imp 7467 89
all 7468
imp 7469 89
= 3143 732
imp 1971 3211
imp 7472 89
imp 7473 89
imp 7471 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7470 7488
imp 7489 89
imp 7466 7490
imp 7491 89
imp 7465 191
imp 1971 3236
imp 7494 89
imp 7495 89
imp 7471 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7470 7510
imp 7511 89
imp 7493 7512
imp 7513 89
imp 7514 104
imp 7492 7515
all 7516
all 7517
spec 3262 240 5472
spec 7518 127 7519
spec 7461 5 7520
spec 7402 1 7521
mp 7353 7522 5472
mp 7311 7523 5472
subst 587 1 17 7328 7524
subst 6368 5 17 7525 7327
mp 6791 5472 7526
intro 7527
mp 7315 5472 5472
subst 6987 17 0 7529 7146
subst 6368 0 17 7530 7529
mp 6791 5472 7531
intro 7532
mp 7316 7528 7533
intro 7534
dne 7535
intro 7536
mp 7318 5472 5472
intro 7538
intro 7539
mp 7320 5472 7540
intro 7541
dne 7542
mp 7318 7537 7543
intro 7544
mp 7317 5472 5472
intro 7546
intro 7547
mp 7320 5472 7548
intro 7549
dne 7550
mp 7317 7545 7551
intro 7552
mp 7321 5472 5472
intro 7554
intro 7555
mp 7323 5472 7556
intro 7557
dne 7558
mp 7321 7553 7559
intro 7560
mp 7311 5472 5472
intro 7562
intro 7563
mp 7323 5472 7564
intro 7565
dne 7566
mp 7311 7561 7567
intro 7568
mp 7324 7569 5472
mp 6791 5472 7570
intro 7571
gen 7572
mp 7326 5472 7573
intro 7574
dne 7575
intro 7576
mp 3329 5472 5472
intro 7578
intro 7579
mp 3331 5472 7580
intro 7581
dne 7582
mp 3329 7577 7583
intro 7584
mp 3328 5472 5472
intro 7586
intro 7587
mp 3331 5472 7588
intro 7589
dne 7590
mp 3328 7585 7591
intro 7592
mp 3332 5472 5472
intro 7594
intro 7595
mp 3334 5472 7596
intro 7597
dne 7598
mp 3332 7593 7599
intro 7600
mp 3322 5472 5472
intro 7602
intro 7603
mp 3334 5472 7604
intro 7605
dne 7606
mp 3322 7601 7607
intro 7608
mp 3335 7609 5472
mp 37 5472 7610
intro 7611
gen 7612
mp 3337 5472 7613
intro 7614
dne 7615
intro 7616
intro 7617
gen 7618
gen 7619
gen 7620
gen 7621
mp 3355 7251 7622
intro 7623
imp 3136 89
= 449 5
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
= 8 240
imp 7631 89
all 7632
imp 7633 89
imp 7630 7634
spec 2412 112 5472
spec 7635 17 7636
mp 7625 7637 5472
imp 4109 89
imp 3059 7639
imp 7640 89
imp 7641 89
imp 420 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
spec 2897 127 5472
imp 550 89
all 7654
spec 2897 17 5472
= 69 193
imp 7657 89
all 7658
= 59 0
imp 7660 89
spec 198 59 5472
= 0 59
= 0 1
imp 7664 89
imp 2445 7665
spec 189 0 5472
spec 7666 59 7667
= 356 148
imp 7669 89
all 7670
imp 7671 89
imp 2445 7672
imp 2657 7673
spec 2452 5 5472
spec 7674 1 7675
= 372 3153
imp 7677 89
all 7678
imp 7679 89
+ 3158 112
= 17 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7680 7686
imp 7687 89
imp 7688 89
imp 3151 7689
imp 7690 89
imp 7691 89
imp 420 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 2445
spec 2957 522 5472
spec 7701 5 7702
mp 3202 7703 5472
mp 2441 7676 7704
= 169 724
imp 7706 89
all 7707
imp 7708 89
imp 7709 445
all 7710
all 7711
imp 3738 89
imp 7712 7713
imp 7714 89
imp 7715 89
imp 420 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 2445
spec 2957 112 5472
spec 7725 1 7726
mp 550 7727 5472
mp 2445 7705 7728
mp 2449 7668 7729
= 1 69
subst 7731 59 0 5472 7149
mp 7663 7730 7732
intro 7733
mp 7661 7662 7734
= 522 240
* 522 193
* 240 193
= 7737 7738
* 600 193
= 7740 7737
= 600 522
imp 7741 7742
* 392 193
= 7744 221
= 392 5
imp 7745 7746
all 7747
spec 229 522 5472
spec 7748 240 7749
spec 7743 1 7750
= 5796 4421
* 600 2532
= 7753 1
* 69 522
* 240 69
* 2532 600
= 7757 1
* 69 240
* 2532 522
= 7760 1
* 17 240
* 5 7762
* 522 2532
= 1 7764
= 7764 1
* 5 17
* 240 7767
* 17 112
* 522 7769
= 7770 1
* 240 17
* 5 7772
* 522 112
* 17 7774
= 7775 70
* 1 522
= 4421 7777
spec 66 240 5472
spec 7778 17 7779
refl 7773
law 7781
subst 7776 7772 7762 7780 7782
* 5 240
* 7784 17
* 17 522
* 7786 1
* 17 4421
= 7787 7788
* 148 1
* 112 59
= 7790 7791
all 7792
spec 86 5 5472
spec 7793 240 7794
spec 7789 17 7795
* 240 5
* 7797 17
* 522 17
* 7799 112
= 7800 6878
spec 7778 5 7779
refl 7798
law 7803
subst 7801 7797 7784 7802 7804
= 1 7800
* 7799 1
* 522 70
= 7807 7808
* 600 5
* 7810 1
* 600 59
= 7811 7812
all 7813
spec 86 240 5472
spec 7814 5 7815
spec 7809 17 7816
subst 7806 7798 7768 7817 7804
subst 7771 7798 7785 7805 7818
subst 7771 7785 7773 7796 7819
subst 7771 7773 7763 7783 7820
= 7764 4421
= 2397 6878
spec 66 17 5472
spec 7823 5 7824
refl 7756
law 7826
subst 7822 69 7767 7825 7827
subst 7766 7768 7763 7821 7828
subst 7765 7756 7763 7829 7827
* 7767 240
* 7769 1
* 17 2397
= 7832 7833
spec 7793 17 7794
spec 7834 240 7835
= 7760 7777
refl 7759
law 7838
subst 7837 69 7767 7825 7839
subst 7761 7831 7763 7836 7840
subst 7761 7763 7756 7830 7841
= 1 7760
= 239 3502
imp 7844 89
all 7845
imp 7846 89
+ 3507 127
= 17 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7847 7853
imp 7854 89
imp 7855 89
imp 7712 7856
imp 7857 89
imp 7858 89
imp 420 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
= 2036 938
imp 7868 89
all 7869
imp 7870 89
+ 943 522
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 936 7880
imp 7881 89
imp 7882 89
imp 420 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
+ 600 127
= 7892 392
= 1935 392
imp 7894 89
all 7895
imp 7896 89
imp 7897 6894
= 398 724
imp 7899 89
all 7900
imp 7901 89
= 404 732
* 59 724
= 7904 17
imp 7905 89
imp 550 7906
imp 7907 89
imp 7908 89
imp 514 7909
imp 7910 89
imp 7911 89
imp 1971 7912
imp 7913 89
imp 7914 89
imp 7903 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7902 7929
imp 7930 89
imp 7898 7931
imp 7932 89
= 2227 724
imp 7934 89
all 7935
imp 7936 89
= 522 0
imp 7937 7938
= 923 614
imp 7940 89
all 7941
imp 7942 89
= 928 389
* 59 614
= 7945 17
imp 7946 89
imp 550 7947
imp 7948 89
imp 7949 89
imp 998 7950
imp 7951 89
imp 7952 89
imp 2261 7953
imp 7954 89
imp 7955 89
imp 7944 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7943 7970
imp 7971 89
imp 7939 7972
imp 7973 89
+ 392 240
= 7975 724
= 602 852
imp 7977 89
all 7978
imp 7979 89
+ 857 600
= 17 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 89
imp 849 7989
imp 7990 89
imp 7991 89
imp 420 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
* 2397 522
= 8001 127
imp 7650 8002
imp 7891 8003
imp 8000 8004
imp 7976 8005
imp 7974 8006
= 806 614
imp 8008 89
all 8009
imp 8010 89
= 600 0
imp 8011 8012
= 1731 403
imp 8014 89
all 8015
imp 8016 89
= 1736 486
* 59 403
= 8019 17
imp 8020 89
imp 550 8021
imp 8022 89
imp 8023 89
imp 1771 8024
imp 8025 89
imp 8026 89
imp 842 8027
imp 8028 89
imp 8029 89
imp 8018 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8017 8044
imp 8045 89
imp 8013 8046
imp 8047 89
+ 724 522
= 8049 614
= 1552 625
imp 8051 89
all 8052
imp 8053 89
+ 630 392
= 17 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 89
imp 623 8063
imp 8064 89
imp 8065 89
imp 420 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
= 372 3027
imp 8075 89
all 8076
imp 8077 89
+ 3032 112
= 17 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8078 8084
imp 8085 89
imp 8086 89
imp 3025 8087
imp 8088 89
imp 8089 89
imp 420 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
= 7021 240
imp 8098 8099
imp 877 8100
imp 8074 8101
imp 8050 8102
imp 8048 8103
all 8104
= 1665 403
imp 8106 89
all 8107
imp 8108 89
= 392 0
imp 8109 8110
= 608 732
imp 8112 89
all 8113
imp 8114 89
= 613 616
* 59 732
= 8117 17
imp 8118 89
imp 550 8119
imp 8120 89
imp 8121 89
imp 686 8122
imp 8123 89
imp 8124 89
imp 1699 8125
imp 8126 89
imp 8127 89
imp 8116 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8115 8142
imp 8143 89
imp 8111 8144
imp 8145 89
+ 614 600
= 8147 403
imp 7700 2988
imp 1995 8149
imp 1586 8150
imp 8148 8151
imp 8146 8152
all 8153
all 8154
= 391 732
imp 8156 89
all 8157
imp 8158 89
= 724 0
imp 8159 8160
= 1162 389
imp 8162 89
all 8163
imp 8164 89
= 1167 405
* 59 389
= 8167 17
imp 8168 89
imp 550 8169
imp 8170 89
imp 8171 89
imp 1204 8172
imp 8173 89
imp 8174 89
imp 478 8175
imp 8176 89
imp 8177 89
imp 8166 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8165 8192
imp 8193 89
imp 8161 8194
imp 8195 89
imp 550 7905
imp 514 8197
imp 1971 8198
imp 7903 8199
imp 8196 8200
all 8201
all 8202
all 8203
= 1083 389
imp 8205 89
all 8206
imp 8207 89
imp 8208 2980
= 3805 486
imp 8210 89
all 8211
imp 8212 89
= 3810 658
imp 3835 2992
imp 8215 89
imp 8216 89
imp 1130 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8213 8234
imp 8235 89
imp 8209 8236
imp 8237 89
imp 998 3087
imp 2261 8239
imp 7944 8240
imp 8238 8241
all 8242
all 8243
all 8244
all 8245
imp 3743 2980
imp 3773 2995
imp 8248 89
imp 8249 89
imp 3749 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 3748 8264
imp 8265 89
imp 8247 8266
imp 8267 89
= 3017 486
imp 842 3088
imp 8269 8270
imp 8268 8271
all 8272
all 8273
all 8274
all 8275
all 8276
spec 3097 392 5472
spec 8277 600 8278
spec 8246 240 8279
spec 8204 127 8280
spec 8155 112 8281
spec 8105 17 8282
spec 8007 5 8283
mp 7933 8284 5472
mp 7893 8285 5472
mp 7891 8286 5472
mp 3178 8287 5472
mp 7867 8288 5472
subst 7843 7759 112 8289 7839
subst 6368 7759 7756 7842 8290
imp 7897 7938
imp 514 7950
imp 8293 89
imp 8294 89
imp 1971 8295
imp 8296 89
imp 8297 89
imp 7903 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 7902 8312
imp 8313 89
imp 8292 8314
imp 8315 89
imp 7937 8012
imp 998 8024
imp 8318 89
imp 8319 89
imp 2261 8320
imp 8321 89
imp 8322 89
imp 7944 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 7943 8337
imp 8338 89
imp 8317 8339
imp 8340 89
* 2397 600
= 8342 127
imp 7650 8343
imp 7891 8344
imp 8000 8345
imp 7976 8346
imp 8341 8347
imp 8011 8110
imp 1771 8122
imp 8350 89
imp 8351 89
imp 842 8352
imp 8353 89
imp 8354 89
imp 8018 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8017 8369
imp 8370 89
imp 8349 8371
imp 8372 89
= 2987 240
imp 8098 8374
imp 877 8375
imp 8074 8376
imp 8050 8377
imp 8373 8378
all 8379
imp 8109 8160
imp 686 8172
imp 8382 89
imp 8383 89
imp 1699 8384
imp 8385 89
imp 8386 89
imp 8116 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8115 8401
imp 8402 89
imp 8381 8403
imp 8404 89
imp 7700 7905
imp 1995 8406
imp 1586 8407
imp 8148 8408
imp 8405 8409
all 8410
all 8411
= 614 0
imp 8159 8413
* 59 486
= 8415 17
imp 8416 89
imp 550 8417
imp 8418 89
imp 8419 89
imp 1204 8420
imp 8421 89
imp 8422 89
imp 478 8423
imp 8424 89
imp 8425 89
imp 8166 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8165 8440
imp 8441 89
imp 8414 8442
imp 8443 89
imp 550 7946
imp 514 8445
imp 1971 8446
imp 7903 8447
imp 8444 8448
all 8449
all 8450
all 8451
spec 8246 522 8279
spec 8452 127 8453
spec 8412 112 8454
spec 8380 17 8455
spec 8348 5 8456
mp 8316 8457 5472
mp 7893 8458 5472
mp 7891 8459 5472
mp 3178 8460 5472
mp 7867 8461 5472
subst 7758 112 7756 8291 8462
* 5 7786
= 1 7757
* 7767 522
spec 7834 522 7835
* 1 600
= 7757 8468
refl 7755
law 8470
subst 8469 69 7767 7825 8471
subst 7758 8466 8464 8467 8472
subst 8465 7755 8464 8473 8471
* 522 7767
* 600 7769
= 8476 1
* 5 7799
* 600 112
* 17 8479
= 8480 70
= 5796 8468
spec 66 522 5472
spec 8482 17 8483
refl 8478
law 8485
subst 8481 7799 7786 8484 8486
* 5 522
* 8488 17
* 17 600
* 8490 1
* 17 5796
= 8491 8492
spec 7793 522 7794
spec 8493 17 8494
* 522 5
* 8496 17
* 600 17
* 8498 112
= 8499 6878
spec 8482 5 8483
refl 8497
law 8502
subst 8500 8496 8488 8501 8503
= 1 8499
* 8498 1
* 600 70
= 8506 8507
* 392 5
* 8509 1
* 392 59
= 8510 8511
all 8512
spec 86 522 5472
spec 8513 5 8514
spec 8508 17 8515
subst 8505 8497 8475 8516 8503
subst 8477 8497 8489 8504 8517
subst 8477 8489 8478 8495 8518
subst 8477 8478 8464 8487 8519
= 7753 5796
* 522 69
refl 8522
law 8523
subst 8521 69 7767 7825 8524
subst 7754 8475 8464 8520 8525
subst 7754 8464 7755 8474 8526
subst 7754 7755 7756 8463 8527
subst 7752 69 193 5472 8528
mp 7739 7751 8529
mp 7736 5472 8530
intro 8531
gen 8532
mp 7659 7735 8533
intro 8534
dne 8535
mp 6870 5472 8536
intro 8537
gen 8538
mp 7655 7656 8539
intro 8540
dne 8541
mp 6869 5472 8542
intro 8543
gen 8544
mp 7652 7653 8545
intro 8546
dne 8547
mp 6791 5472 8548
intro 8549
gen 8550
mp 7652 7653 8551
intro 8552
dne 8553
mp 37 5472 8554
intro 8555
gen 8556
mp 3141 7638 8557
intro 8558
dne 8559
mp 104 5472 8560
intro 8561
imp 3322 191
imp 3267 8563
= 2036 17
imp 8565 89
all 8566
imp 8567 89
imp 8568 191
= 25 522
imp 8570 89
all 8571
imp 8572 89
= 3017 724
imp 2070 3106
imp 8575 89
imp 8576 89
imp 8574 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8573 8591
imp 8592 89
imp 8569 8593
imp 8594 89
imp 8595 191
imp 8568 8596
all 8597
spec 3131 112 5472
spec 8598 17 8599
spec 8564 1 8600
mp 3136 8601 5472
mp 3257 8602 5472
subst 6624 1 0 8603 6724
spec 8564 5 8600
mp 3136 8605 5472
mp 3232 8606 5472
subst 587 0 1 8604 8607
mp 104 5472 8608
intro 8609
mp 7625 8562 8610
intro 8611
dne 8612
intro 8613
intro 8614
gen 8615
gen 8616
gen 8617
gen 8618
mp 3263 7624 8619
intro 8620
mp 3103 5472 5472
intro 8622
intro 8623
mp 3126 5472 8624
intro 8625
dne 8626
mp 3102 8627 5472
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
mp 3132 8621 8633
intro 8634
mp 3013 5472 5472
intro 8636
intro 8637
mp 3015 5472 8638
intro 8639
dne 8640
spec 2983 112 5472
mp 3018 8642 5472
intro 8643
mp 2985 8641 8644
= 7759 112
= 7760 127
* 6872 600
= 8648 240
* 240 127
* 8650 392
= 8651 522
* 522 240
* 8653 724
= 8654 1
= 1 600
= 1935 625
imp 8657 89
all 8658
imp 8659 89
+ 630 724
= 17 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8660 8666
imp 8667 89
imp 8668 89
imp 623 8669
imp 8670 89
imp 8671 89
imp 420 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
= 2227 489
imp 8681 89
all 8682
imp 8683 89
+ 494 614
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8684 8690
imp 8691 89
imp 8692 89
imp 485 8693
imp 8694 89
imp 8695 89
imp 420 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
= 372 489
imp 8705 89
all 8706
imp 8707 89
+ 494 112
= 17 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8708 8714
imp 8715 89
imp 8716 89
imp 485 8717
imp 8718 89
imp 8719 89
imp 420 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
= 600 1
imp 8728 8729
imp 8704 8730
= 372 973
imp 8732 89
all 8733
imp 8734 89
+ 978 112
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 89
imp 970 8744
imp 8745 89
imp 8746 89
imp 420 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 104
imp 998 8756
all 8757
spec 2974 614 5472
spec 8758 522 8759
spec 8731 17 8760
mp 8680 8761 5472
mp 650 8762 5472
refl 522
law 8764
subst 8656 522 17 8763 8765
* 6373 724
= 8767 112
= 1 522
= 1552 852
imp 8770 89
all 8771
imp 8772 89
+ 857 392
= 17 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8773 8779
imp 8780 89
imp 8781 89
imp 849 8782
imp 8783 89
imp 8784 89
imp 420 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
= 372 625
imp 8794 89
all 8795
imp 8796 89
+ 630 112
= 17 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
imp 8805 89
imp 623 8806
imp 8807 89
imp 8808 89
imp 420 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 6871
imp 8680 8818
imp 8728 104
imp 514 8820
all 8821
spec 2974 724 5472
spec 8822 240 8823
spec 8819 5 8824
mp 8793 8825 5472
mp 877 8826 5472
refl 240
law 8828
subst 8769 240 5 8827 8829
* 70 724
= 8831 112
= 602 3153
imp 8833 89
all 8834
imp 8835 89
+ 3158 600
= 17 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 8844 89
imp 3151 8845
imp 8846 89
imp 8847 89
imp 420 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
= 1552 938
imp 8857 89
all 8858
imp 8859 89
+ 943 392
= 17 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8860 8866
imp 8867 89
imp 8868 89
imp 936 8869
imp 8870 89
imp 8871 89
imp 420 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
= 372 938
imp 8881 89
all 8882
imp 8883 89
+ 943 112
= 17 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 8892 89
imp 936 8893
imp 8894 89
imp 8895 89
imp 420 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 6892
imp 8880 8905
= 372 852
imp 8907 89
all 8908
imp 8909 89
+ 857 112
= 17 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8918 89
imp 849 8919
imp 8920 89
imp 8921 89
imp 420 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 104
imp 877 8931
all 8932
spec 2974 600 5472
spec 8933 127 8934
spec 8906 1 8935
mp 8856 8936 5472
imp 2675 445
all 8938
all 8939
* 261 5
s 8941
= 239 8942
imp 8943 89
all 8944
imp 8945 89
* 1 8942
+ 8947 127
= 17 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8946 8953
imp 8954 89
imp 8955 89
imp 8940 8956
imp 8957 89
imp 8958 89
imp 420 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
+ 724 600
= 817 8968
+ 1 127
+ 1 392
= 8970 8971
= 127 392
imp 8972 8973
+ 1 240
= 8975 13
= 240 5
imp 8976 8977
all 8978
spec 46 112 5472
spec 8979 600 8980
spec 8974 724 8981
+ 614 127
= 8983 1
+ 614 392
= 1 8985
refl 8968
law 8987
subst 8986 8968 614 5472 8988
subst 8984 614 8968 8989 5472
mp 8969 8982 8990
subst 8967 112 600 8991 5472
mp 7700 8937 8992
subst 6874 127 1 8993 6876
subst 8832 1 127 8994 5472
subst 8768 5 240 8830 8995
subst 8655 17 522 8766 8996
intro 8997
mp 2988 5472 5472
intro 8999
intro 9000
mp 2990 5472 9001
intro 9002
dne 9003
mp 2988 8998 9004
intro 9005
mp 550 5472 5472
intro 9007
intro 9008
mp 2990 5472 9009
intro 9010
dne 9011
mp 550 9006 9012
intro 9013
mp 2991 5472 5472
intro 9015
intro 9016
mp 2993 5472 9017
intro 9018
dne 9019
mp 2991 9014 9020
intro 9021
mp 877 5472 5472
intro 9023
intro 9024
mp 2993 5472 9025
intro 9026
dne 9027
mp 877 9022 9028
intro 9029
mp 2994 5472 5472
intro 9031
intro 9032
mp 2996 5472 9033
intro 9034
dne 9035
mp 2994 9030 9036
intro 9037
mp 650 5472 5472
intro 9039
intro 9040
mp 2996 5472 9041
intro 9042
dne 9043
mp 650 9038 9044
intro 9045
mp 2997 5472 5472
intro 9047
intro 9048
mp 2999 5472 9049
intro 9050
dne 9051
mp 2997 9046 9052
intro 9053
mp 2986 5472 5472
intro 9055
intro 9056
mp 2999 5472 9057
intro 9058
dne 9059
mp 2986 9054 9060
intro 9061
mp 3000 9062 5472
mp 8652 5472 9063
intro 9064
gen 9065
mp 3002 5472 9066
intro 9067
dne 9068
mp 8649 5472 9069
intro 9070
gen 9071
mp 3005 5472 9072
intro 9073
dne 9074
mp 8647 5472 9075
intro 9076
gen 9077
mp 3008 5472 9078
intro 9079
dne 9080
mp 8646 5472 9081
intro 9082
gen 9083
mp 3011 8645 9084
intro 9085
dne 9086
intro 9087
intro 9088
intro 9089
intro 9090
intro 9091
gen 9092
gen 9093
gen 9094
gen 9095
gen 9096
gen 9097
gen 9098
mp 3098 8635 9099
intro 9100
= 169 601
imp 9102 89
all 9103
imp 9104 89
imp 9105 445
all 9106
all 9107
s 241
* 9109 5
s 9110
= 239 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 127
= 17 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
imp 9124 89
imp 9108 9125
imp 9126 89
imp 9127 89
imp 420 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
= 372 9111
imp 9137 89
all 9138
imp 9139 89
+ 9116 112
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
imp 9148 89
imp 9108 9149
imp 9150 89
imp 9151 89
imp 420 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 104
imp 9136 9161
all 9162
all 9163
imp 2974 9164
all 9165
= 239 358
imp 9167 89
all 9168
imp 9169 89
+ 363 127
= 17 9171
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
imp 9170 9176
imp 9177 89
imp 9178 89
imp 2420 9179
imp 9180 89
imp 9181 89
imp 420 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 2910 104
imp 9190 9191
all 9192
all 9193
ind 2974
spec 2912 1 5472
mp 2910 9196 5472
subst 6624 1 51 9197 6724
spec 2912 5 5472
mp 9190 9199 5472
subst 587 51 1 9198 9200
intro 9201
intro 9202
gen 9203
gen 9204
mp 9194 9195 9205
= 17 266
imp 9207 89
imp 550 9208
imp 9209 89
imp 9210 89
all 9211
= 169 1551
imp 9213 89
all 9214
imp 9215 89
imp 9216 445
all 9217
all 9218
s 523
* 9220 5
s 9221
= 372 9222
imp 9223 89
all 9224
imp 9225 89
* 1 9222
+ 9227 112
= 17 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9226 9233
imp 9234 89
imp 9235 89
imp 9219 9236
imp 9237 89
imp 9238 89
imp 420 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
= 5 249
imp 9248 89
imp 7724 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9247 9254
spec 2954 17 5472
spec 9255 5 9256
mp 9136 9257 5472
= 17 249
imp 9259 89
imp 7724 9260
imp 9261 89
imp 9262 89
all 9263
= 239 9222
imp 9265 89
all 9266
imp 9267 89
+ 9227 127
= 17 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9268 9274
imp 9275 89
imp 9276 89
imp 9219 9277
imp 9278 89
imp 9279 89
imp 420 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
= 169 725
imp 9289 89
all 9290
imp 9291 89
imp 9292 445
all 9293
all 9294
s 601
* 9296 5
s 9297
= 372 9298
imp 9299 89
all 9300
imp 9301 89
* 1 9298
+ 9303 112
= 17 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9302 9309
imp 9310 89
imp 9311 89
imp 9295 9312
imp 9313 89
imp 9314 89
imp 420 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
* 241 1
= 5 9324
imp 9325 89
imp 7650 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9323 9331
spec 2954 112 5472
spec 9332 5 9333
mp 9288 9334 5472
* 241 17
= 9336 1
mp 9259 5472 5472
intro 9338
intro 9339
mp 9261 5472 9340
intro 9341
dne 9342
subst 6987 17 249 9343 7146
= 9336 9324
= 449 3061
imp 9346 89
all 9347
imp 9348 89
+ 3066 240
= 17 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9349 9355
imp 9356 89
imp 9357 89
imp 3059 9358
imp 9359 89
imp 9360 89
imp 420 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 7650 587
imp 9369 9370
imp 8098 104
imp 3202 9372
all 9373
spec 9374 5 5472
spec 9371 1 9375
= 112 246
imp 9377 89
imp 7867 9378
mp 7867 5472 5472
intro 9380
intro 9381
mp 9379 5472 9382
intro 9383
dne 9384
mp 7867 9376 9385
mp 7724 5472 5472
intro 9387
intro 9388
mp 9261 5472 9389
intro 9390
dne 9391
mp 7724 9386 9392
refl 246
law 9394
subst 9345 5 1 9393 9395
subst 9337 249 17 9344 9396
mp 9377 5472 5472
intro 9398
intro 9399
mp 9379 5472 9400
intro 9401
dne 9402
subst 6368 246 17 9397 9403
mp 6791 5472 9404
intro 9405
gen 9406
mp 9264 9335 9407
intro 9408
dne 9409
mp 37 5472 9410
intro 9411
gen 9412
mp 9212 9258 9413
intro 9414
dne 9415
intro 9416
intro 9417
gen 9418
gen 9419
intro 9420
gen 9421
mp 9166 9206 9422
mp 2975 9101 9423
intro 9424
imp 2925 2445
all 9426
imp 2957 9427
all 9428
imp 2910 2445
all 9430
ind 2957
spec 2436 0 5472
subst 2445 51 1 9198 9433
intro 9434
gen 9435
mp 9431 9432 9436
= 5 266
imp 9438 89
imp 550 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9160 9444
spec 2954 5 5472
spec 9445 1 9446
mp 2925 9447 5472
subst 6382 5 2945 5472 6621
= 356 261
imp 9450 89
all 9451
imp 9452 89
= 356 238
imp 9454 89
all 9455
imp 9456 89
= 356 246
imp 9458 89
all 9459
imp 9460 89
imp 2445 9461
imp 9457 9462
spec 2452 168 5472
spec 9463 1 9464
spec 2436 17 5472
mp 9453 9465 9466
imp 550 2445
spec 9468 1 5472
mp 2944 9469 5472
mp 2445 9467 9470
subst 2445 2945 5 9449 9471
intro 9472
mp 2946 5472 5472
intro 9474
intro 9475
mp 2948 5472 9476
intro 9477
dne 9478
mp 2946 9473 9479
intro 9480
mp 2944 5472 5472
intro 9482
intro 9483
mp 2948 5472 9484
intro 9485
dne 9486
mp 2944 9481 9487
intro 9488
mp 2949 9489 5472
mp 2441 5472 9490
intro 9491
gen 9492
mp 2951 9448 9493
intro 9494
dne 9495
intro 9496
gen 9497
intro 9498
gen 9499
mp 9429 9437 9500
mp 2958 9425 9501
intro 9502
imp 9212 89
= 112 249
imp 9505 89
imp 7724 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
s 9336
= 7 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 5
= 112 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
imp 9525 89
all 9526
= 240 300
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 298 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
all 9537
spec 2519 5 5472
spec 9538 1 9539
spec 2517 112 9540
= 127 9324
imp 9542 89
imp 7650 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
spec 9546 1 5472
= 127 413
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 412 9554
imp 9555 89
= 522 300
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 298 9561
imp 9562 89
= 522 437
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 435 9568
imp 9569 89
imp 9563 9570
imp 518 9571
all 9572
all 9573
= 169 525
imp 9575 89
all 9576
imp 9577 89
+ 530 17
= 127 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9578 9584
imp 9585 89
imp 9586 89
imp 9574 9587
imp 9588 89
imp 9589 89
imp 9556 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
spec 7722 17 5472
* 51 17
s 9597
= 408 9598
imp 9599 89
all 9600
imp 9601 89
* 1 9598
+ 9603 51
= 112 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9602 9609
imp 9610 89
* 429 127
s 9612
= 428 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 426
= 240 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
imp 2832 9626
imp 2929 9627
all 9628
all 9629
imp 9630 9526
imp 9631 89
imp 9632 89
imp 9611 9633
imp 9634 89
spec 9593 5 5472
mp 9611 5472 5472
= 372 1551
imp 9638 89
all 9639
imp 9640 89
= 7 2563
imp 9642 89
all 9643
imp 9644 89
* 1 2563
+ 9646 5
= 522 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9645 9652
imp 9653 89
+ 8942 1
* 757 240
s 9656
= 9655 9657
imp 9658 89
all 9659
imp 9660 89
* 1 9657
+ 9662 8941
= 522 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9661 9668
imp 9669 89
imp 9654 9670
imp 9641 9671
* 429 522
s 9673
= 428 9674
imp 9675 89
all 9676
imp 9677 89
* 1 9674
+ 9679 426
= 600 9680
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 9678 9685
imp 9686 89
imp 2690 9687
imp 9292 9688
all 9689
spec 9690 5 5472
spec 9672 1 9691
= 1941 601
imp 9693 89
all 9694
imp 9695 89
= 372 392
imp 9697 89
all 9698
imp 9699 89
= 398 5
imp 9701 89
all 9702
imp 9703 89
= 372 5
imp 9705 89
all 9706
imp 9707 89
imp 9704 9708
imp 9700 9709
= 239 17
imp 9711 89
all 9712
imp 9713 89
= 239 5
imp 9715 89
all 9716
imp 9717 89
imp 108 9718
imp 9714 9719
all 9720
spec 125 6 5472
spec 9721 522 9722
spec 9710 523 9723
mp 2929 9724 5472
spec 102 522 5472
mp 9696 9725 9726
mp 9105 9692 9727
mp 2832 9728 5472
intro 9729
intro 9730
gen 9731
gen 9732
mp 9630 5472 9733
mp 9525 9734 5472
intro 9735
mp 9632 9637 9736
intro 9737
mp 9635 9636 9738
intro 9739
mp 9595 9596 9740
intro 9741
mp 7724 5472 9742
+ 2339 1
* 9109 17
s 9745
= 9744 9746
imp 9747 89
all 9748
imp 9749 89
* 1 9746
+ 9751 2338
= 112 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9750 9757
imp 9758 89
= 239 9746
imp 9760 89
all 9761
imp 9762 89
+ 9751 127
= 112 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
* 9220 112
s 9772
= 449 9773
imp 9774 89
all 9775
imp 9776 89
* 1 9773
+ 9778 240
= 127 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9777 9784
imp 9785 89
= 7 9773
imp 9787 89
all 9788
imp 9789 89
+ 9778 5
= 127 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
imp 9790 9796
imp 9797 89
imp 9798 6368
imp 9786 9799
* 9296 127
s 9801
= 169 9802
imp 9803 89
all 9804
imp 9805 89
* 1 9802
+ 9807 17
= 240 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9806 9813
imp 9814 89
= 7 9802
imp 9816 89
all 9817
imp 9818 89
+ 9807 5
= 240 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9819 9825
imp 9826 89
imp 9827 104
imp 9815 9828
all 9829
= 169 2563
imp 9831 89
all 9832
imp 9833 89
+ 9646 17
= 522 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9834 9840
imp 9841 89
imp 9654 104
imp 9842 9843
all 9844
all 9845
= 600 329
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 327 9851
imp 9852 89
= 600 341
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 340 9858
imp 9859 89
imp 9860 104
imp 9853 9861
all 9862
all 9863
all 9864
spec 354 17 5472
spec 9865 5 9866
spec 9846 238 9867
spec 9830 112 9868
spec 9800 249 9869
mp 9771 9870 5472
= 449 241
imp 9872 89
all 9873
imp 9874 89
= 2036 523
imp 9876 89
all 9877
imp 9878 89
* 523 112
s 9880
= 7 9881
imp 9882 89
all 9883
imp 9884 89
* 1 9881
+ 9886 5
= 127 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 9885 9892
imp 9893 89
+ 525 1
= 9895 9773
imp 9896 89
all 9897
imp 9898 89
+ 9778 524
= 127 9900
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 9899 9905
imp 9906 89
imp 9894 9907
imp 9879 9908
imp 9105 9627
all 9910
spec 9911 127 5472
spec 9909 1 9912
spec 92 238 5472
mp 9875 9913 9914
mp 9525 9915 5472
mp 9759 9871 9916
mp 9505 9743 9917
intro 9918
mp 9508 9549 9919
intro 9920
mp 9548 5472 9921
intro 9922
gen 9923
mp 9527 9541 9924
intro 9925
dne 9926
intro 9927
mp 1078 5472 5472
intro 9929
intro 9930
mp 2915 5472 9931
intro 9932
dne 9933
mp 1078 9928 9934
intro 9935
mp 2864 5472 5472
intro 9937
intro 9938
mp 2915 5472 9939
intro 9940
dne 9941
mp 2864 9936 9942
intro 9943
mp 2916 5472 5472
intro 9945
intro 9946
mp 2918 5472 9947
intro 9948
dne 9949
mp 2916 9944 9950
intro 9951
mp 420 5472 5472
intro 9953
intro 9954
mp 2918 5472 9955
intro 9956
dne 9957
mp 420 9952 9958
intro 9959
mp 2919 9960 5472
mp 9511 5472 9961
intro 9962
gen 9963
mp 2921 5472 9964
intro 9965
dne 9966
mp 9504 5472 9967
intro 9968
gen 9969
mp 2924 5472 9970
intro 9971
dne 9972
intro 9973
gen 9974
gen 9975
mp 2955 9503 9976
intro 9977
= 5 51
= 17 51
= 239 9598
imp 9981 89
all 9982
imp 9983 89
+ 9603 127
= 112 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9984 9990
imp 9991 89
= 7 9598
imp 9993 89
all 9994
imp 9995 89
+ 9603 5
= 112 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9996 10002
imp 10003 89
imp 10004 7051
imp 9992 10005
* 51 112
s 10007
= 169 10008
imp 10009 89
all 10010
imp 10011 89
* 1 10008
+ 10013 17
= 127 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10012 10019
imp 10020 89
= 7 10008
imp 10022 89
all 10023
imp 10024 89
+ 10013 5
= 127 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10025 10031
imp 10032 89
imp 10033 104
imp 10021 10034
all 10035
= 522 329
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 327 10041
imp 10042 89
= 522 341
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 340 10048
imp 10049 89
imp 10050 104
imp 10043 10051
all 10052
all 10053
all 10054
spec 354 5 5472
spec 10055 1 10056
spec 352 0 10057
spec 10036 17 10058
spec 10006 51 10059
mp 384 10060 5472
mp 420 10061 5472
intro 10062
mp 384 5472 5472
intro 10064
intro 10065
mp 2900 5472 10066
intro 10067
dne 10068
mp 384 10063 10069
intro 10070
mp 2420 5472 5472
intro 10072
intro 10073
mp 2900 5472 10074
intro 10075
dne 10076
mp 2420 10071 10077
intro 10078
mp 2901 5472 5472
intro 10080
intro 10081
mp 2903 5472 10082
intro 10083
dne 10084
mp 2901 10079 10085
intro 10086
mp 2903 5472 9955
intro 10088
dne 10089
mp 420 10087 10090
intro 10091
mp 2904 10092 5472
mp 9980 5472 10093
intro 10094
gen 10095
mp 2906 5472 10096
intro 10097
dne 10098
mp 9979 5472 10099
intro 10100
gen 10101
mp 2909 5472 10102
intro 10103
dne 10104
intro 10105
gen 10106
mp 2913 9978 10107
intro 10108
imp 2925 89
all 10110
imp 10111 89
imp 2897 10112
all 10113
imp 2910 89
all 10115
imp 10116 89
ind 2897
spec 10115 51 5472
mp 2432 10119 5472
intro 10120
mp 10117 10118 10121
imp 9160 89
all 10123
imp 10124 89
spec 10123 58 5472
* 241 112
s 10127
+ 10128 1
= 10129 9111
imp 10130 89
all 10131
imp 10132 89
+ 9116 10127
= 17 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
imp 10141 89
imp 9108 10142
imp 10143 89
imp 10144 89
imp 420 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 2944 10153
spec 2893 5 5472
spec 10154 1 10155
mp 2857 10156 5472
mp 2891 10126 10157
intro 10158
mp 10125 5472 10159
intro 10160
gen 10161
mp 2896 5472 10162
intro 10163
dne 10164
intro 10165
gen 10166
mp 10114 10122 10167
mp 2898 10109 10168
intro 10169
* 241 127
s 10171
+ 10172 1
= 10173 9111
imp 10174 89
all 10175
imp 10176 89
+ 9116 10171
= 17 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10177 10183
imp 10184 89
imp 10185 89
imp 9108 10186
imp 10187 89
imp 10188 89
imp 420 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
* 523 240
s 10198
+ 10199 1
= 10200 9222
imp 10201 89
all 10202
imp 10203 89
+ 9227 10198
= 17 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 10204 10210
imp 10211 89
imp 10212 89
imp 9219 10213
imp 10214 89
imp 10215 89
imp 420 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
= 7 2560
imp 10225 89
all 10226
imp 10227 89
* 1 2560
+ 10229 5
= 522 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
imp 10237 307
imp 9216 10238
all 10239
all 10240
imp 10241 89
imp 10212 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 2690 307
imp 9292 10250
all 10251
all 10252
imp 10253 89
imp 9311 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
* 261 17
= 724 2778
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 2776 10268
imp 10269 89
imp 10270 307
imp 2770 10271
all 10272
all 10273
imp 10274 89
imp 2766 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
all 10283
all 10284
spec 2801 5 5472
spec 10285 1 10286
spec 2799 261 10287
spec 10262 10263 10288
* 601 522
s 10290
+ 10291 1
= 10292 9298
imp 10293 89
all 10294
imp 10295 89
+ 9303 10290
= 17 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10296 10302
imp 10303 89
imp 10304 89
imp 9295 10305
imp 10306 89
imp 10307 89
imp 420 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
= 169 1240
imp 10317 89
all 10318
imp 10319 89
imp 10320 445
all 10321
all 10322
* 1551 600
s 10324
+ 10325 1
s 1551
* 10327 5
s 10328
= 10326 10329
imp 10330 89
all 10331
imp 10332 89
* 1 10329
+ 10334 10324
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
imp 10342 89
imp 10323 10343
imp 10344 89
imp 10345 89
imp 420 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
= 112 413
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 412 10359
imp 10360 89
= 240 437
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 435 10366
imp 10367 89
imp 9534 10368
imp 9292 10369
all 10370
all 10371
= 112 10297
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 10296 10377
imp 10378 89
imp 10379 89
imp 10372 10380
imp 10381 89
imp 10382 89
imp 10361 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
spec 10352 5 5472
spec 10386 1 5472
= 408 10008
imp 10391 89
all 10392
imp 10393 89
+ 10013 51
= 127 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10394 10400
imp 10401 89
= 356 523
imp 10403 89
all 10404
imp 10405 89
= 356 601
imp 10407 89
all 10408
imp 10409 89
* 51 127
s 10411
= 7 10412
imp 10413 89
all 10414
imp 10415 89
* 1 10412
+ 10417 5
= 240 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10416 10423
imp 10424 89
imp 10425 10004
imp 10410 10426
spec 10240 0 5472
spec 10427 51 10428
spec 2436 240 5472
mp 10406 10429 10430
mp 10402 10431 5472
mp 420 5472 10432
= 5 600
imp 10434 89
* 429 240
s 10436
= 428 10437
imp 10438 89
all 10439
imp 10440 89
* 1 10437
+ 10442 426
= 522 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 10441 10448
imp 10449 89
+ 429 1
= 10451 1551
imp 10452 89
all 10453
imp 10454 89
+ 757 1
= 10456 725
imp 10457 89
all 10458
imp 10459 89
* 757 522
s 10461
= 7 10462
imp 10463 89
all 10464
imp 10465 89
* 1 10462
+ 10467 5
= 600 10468
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 10466 10473
imp 10474 89
= 7 759
imp 10476 89
all 10477
imp 10478 89
+ 764 5
= 240 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10479 10485
imp 10486 89
imp 10475 10487
imp 10460 10488
imp 2785 10237
imp 10320 10490
all 10491
spec 10492 6 5472
spec 10489 58 10493
= 10456 6
imp 10495 89
all 10496
imp 10497 89
imp 9708 10498
spec 175 6 5472
spec 10499 600 10500
mp 518 10501 5472
mp 10455 10494 10502
= 372 724
imp 10504 89
all 10505
imp 10506 89
* 261 522
s 10508
= 7 10509
imp 10510 89
all 10511
imp 10512 89
* 1 10509
+ 10514 5
= 600 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10513 10520
imp 10521 89
= 9655 10462
imp 10523 89
all 10524
imp 10525 89
+ 10467 8941
= 600 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10526 10532
imp 10533 89
imp 10522 10534
imp 10507 10535
* 429 600
s 10537
= 428 10538
imp 10539 89
all 10540
imp 10541 89
* 1 10538
+ 10543 426
= 392 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10542 10549
imp 10550 89
imp 2785 10551
imp 3056 10552
all 10553
spec 10554 5 5472
spec 10536 1 10555
mp 518 10556 5472
all 10492
= 169 805
imp 10559 89
all 10560
imp 10561 89
imp 10562 2818
all 10563
all 10564
= 372 725
imp 10566 89
all 10567
imp 10568 89
imp 348 10522
imp 10569 10570
imp 10565 10571
= 169 850
imp 10573 89
all 10574
imp 10575 89
* 168 724
s 10577
= 7 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 5
= 614 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
imp 10591 2785
imp 10576 10592
all 10593
all 10594
imp 10237 2785
imp 10320 10596
imp 10595 10597
all 10598
* 168 614
s 10600
= 7 10601
imp 10602 89
all 10603
imp 10604 89
* 1 10601
+ 10606 5
= 403 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10605 10612
imp 10613 89
imp 10614 2817
imp 2675 10615
all 10616
all 10617
imp 2690 2817
imp 2825 10619
imp 10618 10620
all 10621
all 10622
* 168 403
s 10624
= 7 10625
imp 10626 89
all 10627
imp 10628 89
* 1 10625
+ 10630 5
= 732 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10629 10636
imp 10637 89
= 614 2683
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 2681 10643
imp 10644 89
imp 10638 10645
imp 2675 10646
all 10647
all 10648
= 392 2731
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 2729 10654
imp 10655 89
imp 10656 10591
imp 2825 10657
imp 10649 10658
all 10659
all 10660
all 10661
* 168 732
s 10663
= 7 10664
imp 10665 89
all 10666
imp 10667 89
* 1 10664
+ 10669 5
= 389 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10668 10675
imp 10676 89
imp 10677 2690
imp 2675 10678
all 10679
all 10680
imp 2832 10614
imp 2825 10682
imp 10681 10683
all 10684
all 10685
all 10686
all 10687
= 486 2810
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 2808 10693
imp 10694 89
imp 10695 2690
imp 2675 10696
all 10697
all 10698
= 732 2683
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 2681 10704
imp 10705 89
imp 2832 10706
imp 2825 10707
imp 10699 10708
all 10709
all 10710
all 10711
all 10712
all 10713
spec 2841 240 5472
spec 10714 127 10715
spec 10688 112 10716
spec 10662 17 10717
spec 10623 601 10718
spec 10599 5 10719
spec 10572 1 10720
mp 10558 10721 5472
mp 9216 10722 5472
mp 307 10723 5472
mp 10237 10557 10724
mp 10450 10503 10725
intro 10726
= 25 392
imp 10728 89
all 10729
imp 10730 89
imp 587 89
imp 10732 9708
imp 121 10733
spec 210 5 5472
spec 10734 600 10735
= 372 6
imp 10737 89
all 10738
imp 10739 89
imp 10740 121
spec 2467 5 5472
spec 10741 600 10742
mp 9216 10743 5472
mp 10731 10736 10744
mp 10435 10745 5472
mp 518 10727 10746
mp 444 5472 10747
intro 10748
* 6 17
s 10750
+ 10751 1
s 6
* 10753 127
s 10754
= 10752 10755
imp 10756 89
all 10757
imp 10758 89
* 1 10755
+ 10760 10750
= 240 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10759 10766
imp 10767 89
subst 6382 5 600 5472 6621
+ 3027 1
s 725
* 10771 127
s 10772
= 10770 10773
imp 10774 89
all 10775
imp 10776 89
* 1 10773
+ 10778 3026
= 240 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10777 10784
imp 10785 89
* 1551 112
s 10787
= 7 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 5
= 127 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
= 602 10788
imp 10802 89
all 10803
imp 10804 89
+ 10793 600
= 127 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
* 725 127
s 10814
= 1552 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 392
= 240 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
= 7 10815
imp 10829 89
all 10830
imp 10831 89
+ 10820 5
= 240 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
imp 10840 8729
imp 10828 10841
* 1240 240
s 10843
= 169 10844
imp 10845 89
all 10846
imp 10847 89
* 1 10844
+ 10849 17
= 522 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10848 10855
imp 10856 89
= 7 10844
imp 10858 89
all 10859
imp 10860 89
+ 10849 5
= 522 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10861 10867
imp 10868 89
imp 10869 104
imp 10857 10870
all 10871
= 169 10509
imp 10873 89
all 10874
imp 10875 89
+ 10514 17
= 600 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
imp 10876 10882
imp 10883 89
imp 10522 104
imp 10884 10885
all 10886
all 10887
= 392 329
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 327 10893
imp 10894 89
= 392 341
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 340 10900
imp 10901 89
imp 10902 104
imp 10895 10903
all 10904
all 10905
all 10906
spec 354 112 5472
spec 10907 17 10908
spec 10888 600 10909
spec 10872 522 10910
spec 10842 1 10911
* 1551 240
s 10913
= 602 10914
imp 10915 89
all 10916
imp 10917 89
* 1 10914
+ 10919 600
= 522 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 10918 10925
imp 10926 89
= 1552 1551
imp 10928 89
all 10929
imp 10930 89
= 1935 725
imp 10932 89
all 10933
imp 10934 89
* 725 522
s 10936
= 7 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 5
= 600 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
imp 10950 10840
imp 10935 10951
spec 10492 600 5472
spec 10952 522 10953
spec 92 601 5472
mp 10931 10954 10955
mp 10927 10956 5472
mp 10813 10912 10957
= 169 2604
imp 10959 89
all 10960
imp 10961 89
* 1 2604
+ 10963 17
= 240 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10962 10969
imp 10970 89
subst 10971 5 600 5472 5472
mp 10801 10958 10972
subst 10786 522 1 10973 5472
subst 10768 600 5 10769 10974
mp 444 5472 10975
intro 10976
mp 10435 10749 10977
intro 10978
dne 10979
intro 10980
intro 10981
gen 10982
gen 10983
mp 9219 5472 10984
mp 10212 10985 5472
intro 10986
mp 10215 10433 10987
intro 10988
mp 10218 10390 10989
intro 10990
mp 10388 10389 10991
intro 10992
intro 10993
mp 10241 5472 5472
intro 10995
intro 10996
mp 10243 5472 10997
intro 10998
dne 10999
mp 10241 10994 11000
intro 11001
mp 10212 5472 5472
intro 11003
intro 11004
mp 10243 5472 11005
intro 11006
dne 11007
mp 10212 11002 11008
intro 11009
mp 10244 11010 5472
mp 10354 5472 11011
intro 11012
gen 11013
mp 10246 5472 11014
intro 11015
dne 11016
mp 10316 5472 11017
intro 11018
gen 11019
mp 10249 10289 11020
intro 11021
dne 11022
intro 11023
mp 2766 5472 5472
intro 11025
intro 11026
mp 2847 5472 11027
intro 11028
dne 11029
mp 2766 11024 11030
intro 11031
mp 2845 5472 5472
intro 11033
intro 11034
mp 2847 5472 11035
intro 11036
dne 11037
mp 2845 11032 11038
intro 11039
mp 2848 5472 5472
intro 11041
intro 11042
mp 2850 5472 11043
intro 11044
dne 11045
mp 2848 11040 11046
intro 11047
mp 2850 5472 9955
intro 11049
dne 11050
mp 420 11048 11051
intro 11052
mp 2851 11053 5472
mp 10224 5472 11054
intro 11055
gen 11056
mp 2853 5472 11057
intro 11058
dne 11059
mp 10197 5472 11060
intro 11061
gen 11062
mp 2856 5472 11063
intro 11064
dne 11065
intro 11066
gen 11067
gen 11068
mp 2894 10170 11069
intro 11070
* 261 600
s 11072
= 7 11073
imp 11074 89
all 11075
imp 11076 89
* 1 11073
+ 11078 5
= 392 11079
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11077 11084
imp 11085 89
imp 11086 89
all 11087
imp 2817 89
all 11089
imp 11090 89
= 614 300
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 298 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
all 11101
spec 2519 522 5472
spec 11102 240 11103
spec 11091 5 11104
= 169 11073
imp 11106 89
all 11107
imp 11108 89
+ 11078 17
= 392 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11109 11115
imp 11116 89
* 238 392
s 11118
= 7 11119
imp 11120 89
all 11121
imp 11122 89
* 1 11119
+ 11124 5
= 724 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11123 11130
imp 11131 89
* 238 522
s 11133
= 169 11134
imp 11135 89
all 11136
imp 11137 89
* 1 11134
+ 11139 17
= 600 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11138 11145
imp 11146 89
= 7 11134
imp 11148 89
all 11149
imp 11150 89
+ 11139 5
= 600 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11151 11157
imp 11158 89
imp 11159 104
imp 11147 11160
= 169 3453
imp 11162 89
all 11163
imp 11164 89
+ 3458 17
= 392 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11165 11171
imp 11172 89
= 7 3453
imp 11174 89
all 11175
imp 11176 89
+ 3458 5
= 392 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 104
imp 11173 11186
all 11187
* 261 392
s 11189
= 169 11190
imp 11191 89
all 11192
imp 11193 89
* 1 11190
+ 11195 17
= 724 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11194 11201
imp 11202 89
= 7 11190
imp 11204 89
all 11205
imp 11206 89
+ 11195 5
= 724 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11207 11213
imp 11214 89
imp 11215 104
imp 11203 11216
all 11217
all 11218
= 614 329
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 327 11224
imp 11225 89
= 614 341
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 340 11231
imp 11232 89
imp 11233 104
imp 11226 11234
all 11235
all 11236
all 11237
spec 354 240 5472
spec 11238 127 11239
spec 11219 17 11240
spec 11188 1 11241
spec 11161 5 11242
= 239 240
imp 11244 89
all 11245
imp 11246 89
imp 11132 11159
imp 11247 11248
imp 2770 10592
all 11250
spec 11251 17 5472
spec 11249 1 11252
mp 2122 11253 5472
mp 11086 11254 5472
mp 9654 11243 11255
mp 9842 11256 5472
subst 11132 1 5 11257 5472
mp 11117 5472 11258
intro 11259
gen 11260
mp 11088 11105 11261
intro 11262
dne 11263
intro 11264
intro 11265
intro 11266
gen 11267
gen 11268
gen 11269
gen 11270
gen 11271
gen 11272
gen 11273
mp 2842 11071 11274
intro 11275
imp 2547 2483
imp 2445 11277
all 11278
+ 240 17
+ 11280 1
= 11281 5
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11279 11286
imp 11287 89
imp 11288 89
imp 2445 11289
imp 11290 89
imp 11291 89
all 11292
+ 3143 1
= 11294 5
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 2486 11299
imp 11300 89
imp 11301 89
imp 2445 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
spec 2496 113 5472
spec 11307 5 11308
imp 2817 307
imp 2929 11310
all 11311
all 11312
imp 11313 89
imp 2352 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 2785 2738
imp 2770 11323
all 11324
all 11325
imp 11326 89
all 11327
= 7257 5
imp 11329 89
all 11330
imp 11331 89
imp 7634 2483
imp 2445 11333
all 11334
= 812 5
imp 11336 89
all 11337
imp 11338 89
imp 2817 2738
imp 2929 11340
all 11341
all 11342
imp 11343 89
all 11344
imp 11345 89
imp 11339 11346
imp 11335 11347
imp 2445 11348
= 1941 5
imp 11350 89
all 11351
imp 11352 89
imp 10591 2738
imp 2675 11354
all 11355
all 11356
imp 11357 89
all 11358
imp 11359 89
imp 11353 11360
imp 2486 11361
imp 2445 11362
all 11363
= 403 2683
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 2681 11369
imp 11370 89
imp 11371 2738
imp 2675 11372
all 11373
all 11374
imp 11375 89
all 11376
imp 11377 89
imp 9704 11378
imp 2486 11379
imp 2445 11380
all 11381
all 11382
spec 2751 127 5472
spec 11383 112 11384
spec 11364 17 11385
spec 11349 1 11386
mp 2445 11387 5472
mp 11279 11388 5472
= 7257 11280
imp 11390 89
all 11391
imp 11392 89
= 812 3143
imp 11394 89
all 11395
imp 11396 89
imp 11298 11339
imp 11397 11398
= 1941 17
imp 11400 89
all 11401
imp 11402 89
imp 108 11353
imp 11403 11404
all 11405
+ 127 5
spec 125 127 5472
spec 11406 11407 11408
spec 11399 1 11409
= 11407 11407
spec 11391 5 5472
refl 11407
law 11413
mp 11411 11412 11414
intro 11415
mp 11393 11410 11416
mp 11285 11417 5472
mp 11332 11389 11418
= 449 525
imp 11420 89
all 11421
imp 11422 89
+ 530 240
= 17 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11423 11429
imp 11430 89
imp 10591 307
imp 518 11432
all 11433
all 11434
imp 11435 89
imp 11431 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
= 239 10128
imp 11445 89
all 11446
imp 11447 89
* 1 10128
+ 11449 127
= 5 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11448 11455
imp 11456 89
= 127 10230
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 10228 11462
imp 11463 89
= 112 10230
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 10228 11469
imp 11470 89
imp 11464 11471
imp 2929 11472
all 11473
all 11474
imp 11475 89
imp 11457 11476
imp 11477 89
imp 11478 89
all 11479
imp 7634 2595
imp 2445 11481
all 11482
= 8 522
imp 11484 89
all 11485
imp 11486 89
imp 11487 2661
imp 2445 11488
all 11489
* 523 127
s 11491
= 169 11492
imp 11493 89
all 11494
imp 11495 89
* 1 11492
+ 11497 17
= 5 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11496 11503
imp 11504 89
= 240 2683
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 2681 11510
imp 11511 89
imp 11512 2697
imp 518 11513
all 11514
all 11515
imp 11516 89
imp 11505 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 2479 11522
imp 11490 11523
imp 2657 11524
imp 2479 2551
imp 2445 11526
all 11527
= 5 9835
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 9834 11533
imp 11534 89
= 522 2778
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 2776 11540
imp 11541 89
= 112 2778
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 2776 11547
imp 11548 89
imp 11542 11549
imp 2675 11550
all 11551
all 11552
imp 11553 89
imp 11535 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 2547 11559
imp 11528 11560
imp 2543 11561
all 11562
spec 2713 1 5472
spec 2712 5 11564
spec 11563 112 11565
spec 11525 17 11566
mp 2441 11567 5472
mp 11483 11568 5472
= 11294 17
imp 11570 89
all 11571
imp 11572 89
= 113 3143
imp 11574 89
all 11575
imp 11576 89
= 128 7892
imp 11578 89
all 11579
imp 11580 89
+ 7892 1
= 11582 5
imp 11583 89
all 11584
imp 11585 89
imp 11586 2723
imp 11581 11587
= 7257 17
imp 11589 89
all 11590
imp 11591 89
imp 108 11332
imp 11592 11593
all 11594
spec 125 17 5472
spec 11595 11280 11596
spec 11588 5 11597
+ 17 240
= 11599 11280
spec 11575 240 5472
+ 1 112
= 113 11602
spec 15 17 5472
spec 11603 240 11604
mp 11600 11601 11605
intro 11606
mp 11577 11598 11607
mp 11573 11608 5472
mp 117 11569 11609
= 2036 3502
imp 11611 89
all 11612
imp 11613 89
+ 3507 522
= 17 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11614 11620
imp 11621 89
imp 10614 307
imp 7709 11623
all 11624
all 11625
imp 11626 89
imp 11622 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
spec 11633 1 5472
imp 2817 11471
imp 2929 11637
all 11638
all 11639
imp 11640 89
imp 11457 11641
imp 11642 89
spec 11439 17 5472
mp 11457 5472 5472
= 240 10515
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 10513 11650
imp 11651 89
= 127 10515
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 10513 11657
imp 11658 89
imp 11652 11659
imp 9700 11660
= 240 2778
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 2776 11666
imp 11667 89
imp 11542 11668
imp 7709 11669
all 11670
spec 11671 5 5472
spec 11661 1 11672
mp 2929 11673 5472
* 261 724
s 11675
= 7 11676
imp 11677 89
all 11678
imp 11679 89
* 1 11676
+ 11681 5
= 614 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11680 11687
imp 11688 89
imp 11689 11652
imp 9700 11690
imp 10614 11542
imp 7709 11692
all 11693
spec 11694 5 5472
spec 11691 1 11695
mp 2929 11696 5472
mp 2817 11697 5472
mp 11464 11674 11698
intro 11699
intro 11700
gen 11701
gen 11702
mp 11640 11645 11703
intro 11704
mp 11643 11644 11705
intro 11706
mp 11441 11636 11707
intro 11708
intro 11709
mp 11475 5472 5472
intro 11711
intro 11712
mp 11477 5472 11713
intro 11714
dne 11715
mp 11475 11710 11716
intro 11717
intro 11645
intro 11719
mp 11477 5472 11720
intro 11721
dne 11722
mp 11457 11718 11723
intro 11724
mp 11478 11725 5472
mp 11635 5472 11726
intro 11727
gen 11728
mp 11480 11610 11729
intro 11730
dne 11731
mp 11444 5472 11732
intro 11733
gen 11734
mp 11328 11419 11735
intro 11736
dne 11737
intro 11738
mp 11285 5472 5472
intro 11740
intro 11741
mp 11287 5472 11742
intro 11743
dne 11744
mp 11285 11739 11745
intro 11746
mp 11279 5472 5472
intro 11748
intro 11749
mp 11287 5472 11750
intro 11751
dne 11752
mp 11279 11747 11753
intro 11754
mp 11288 5472 5472
intro 11756
intro 11757
mp 11290 5472 11758
intro 11759
dne 11760
mp 11288 11755 11761
intro 11762
mp 2445 5472 5472
intro 11764
intro 11765
mp 11290 5472 11766
intro 11767
dne 11768
mp 2445 11763 11769
intro 11770
mp 11291 11771 5472
mp 11322 5472 11772
intro 11773
gen 11774
mp 11293 11309 11775
intro 11776
dne 11777
gen 11778
gen 11779
gen 11780
gen 11781
mp 2802 11276 11782
intro 11783
= 169 127
imp 11785 89
all 11786
imp 11787 89
imp 2785 11471
imp 11788 11789
all 11790
all 11791
imp 11792 89
all 11793
imp 11794 89
imp 2479 11795
all 11796
= 25 17
imp 11798 89
all 11799
imp 11800 89
spec 11796 5 5472
spec 92 5 5472
mp 11801 11802 11803
intro 11804
= 169 238
imp 11806 89
all 11807
imp 11808 89
imp 11809 11789
all 11810
all 11811
imp 11812 89
all 11813
imp 11814 89
imp 2602 11815
imp 11796 11816
all 11817
= 2 17
imp 11819 89
all 11820
imp 11821 89
imp 2417 2739
all 11823
all 11824
imp 11825 89
all 11826
imp 11827 89
imp 11822 11828
ind 11796
= 0 300
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 298 11835
imp 11836 89
imp 10237 11837
imp 2417 11838
all 11839
all 11840
spec 11826 0 5472
= 169 17
imp 11843 89
all 11844
imp 11845 89
spec 181 5 5472
= 372 0
imp 11848 89
all 11849
imp 11850 89
imp 97 9708
imp 11851 11852
spec 9721 0 9722
spec 11853 5 11854
mp 2417 11855 5472
spec 97 5 5472
mp 11822 11856 11857
mp 11846 11847 11858
intro 11859
dne 11860
intro 11861
intro 11862
gen 11863
gen 11864
mp 11841 11842 11865
intro 11866
intro 11867
mp 11829 11830 11868
mp 2479 5472 5472
= 169 241
imp 11871 89
all 11872
imp 11873 89
imp 2817 2697
imp 11874 11875
all 11876
all 11877
imp 11878 89
all 11879
imp 11880 89
imp 10522 89
all 11882
imp 2785 89
all 11884
imp 11885 89
= 724 300
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 298 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
all 11896
spec 2519 240 5472
spec 11897 127 11898
spec 11886 5 11899
imp 10591 11549
imp 2861 11901
all 11902
all 11903
imp 11904 89
all 11905
imp 11906 89
* 238 240
s 11908
= 169 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 17
= 5 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 11668 11549
imp 2770 11923
all 11924
all 11925
imp 11926 89
imp 11922 11927
imp 11928 89
imp 11929 89
all 11930
= 356 240
imp 11932 89
all 11933
imp 11934 89
= 59 522
imp 11936 89
all 11937
imp 11938 89
imp 7634 11939
imp 2445 11940
all 11941
* 241 522
s 11943
= 169 11944
imp 11945 89
all 11946
imp 11947 89
* 1 11944
+ 11949 17
= 5 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11948 11955
imp 11956 89
= 522 2810
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 2808 11962
imp 11963 89
= 112 2810
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 2808 11969
imp 11970 89
imp 11964 11971
imp 2929 11972
all 11973
all 11974
imp 11975 89
imp 11957 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 7634 11981
imp 11942 11982
imp 11935 11983
= 356 522
imp 11985 89
all 11986
imp 11987 89
= 59 600
imp 11989 89
all 11990
imp 11991 89
imp 2479 11992
imp 2445 11993
all 11994
= 5 11110
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11109 12000
imp 12001 89
= 600 10584
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 10582 12007
imp 12008 89
= 112 10584
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 10582 12014
imp 12015 89
imp 12009 12016
imp 2675 12017
all 12018
all 12019
imp 12020 89
imp 12002 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 11487 12026
imp 11995 12027
imp 11988 12028
all 12029
= 392 2683
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 2681 12035
imp 12036 89
imp 12037 2697
imp 2675 12038
all 12039
all 12040
imp 12041 89
imp 2671 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 2479 12047
imp 2664 12048
imp 2657 12049
all 12050
all 12051
spec 2713 5 5472
spec 12052 112 12053
spec 12030 17 12054
spec 11984 1 12055
mp 2543 12056 5472
= 8 600
imp 12058 89
all 12059
imp 12060 89
imp 12061 11939
imp 2445 12062
spec 12063 1 5472
mp 2445 12064 5472
= 128 522
imp 12066 89
all 12067
imp 12068 89
= 25 240
imp 12070 89
all 12071
imp 12072 89
imp 11332 108
imp 12073 12074
spec 125 1 5472
spec 124 112 12076
spec 12075 240 12077
mp 2547 12078 5472
mp 12069 12079 5472
mp 11487 12065 12080
intro 12081
intro 12082
gen 12083
mp 2554 12057 12084
= 1941 127
imp 12086 89
all 12087
imp 12088 89
imp 9704 108
imp 10731 12090
spec 124 522 12076
spec 12091 112 12092
* 238 600
s 12094
= 7 12095
imp 12096 89
all 12097
imp 12098 89
* 1 12095
+ 12100 5
= 392 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12099 12106
imp 12107 89
= 8 392
imp 12109 89
all 12110
imp 12111 89
imp 12108 12112
= 8 724
imp 12114 89
all 12115
imp 12116 89
imp 2817 12117
all 12118
= 8 614
imp 12120 89
all 12121
imp 12122 89
imp 11098 12123
all 12124
all 12125
spec 2718 522 5472
spec 12126 240 12127
spec 12119 17 12128
spec 12113 1 12129
mp 10522 12130 5472
mp 12061 12093 12131
mp 12089 12132 5472
mp 2547 12085 12133
imp 10614 11971
imp 9105 12135
all 12136
all 12137
imp 12138 89
all 12139
imp 12140 89
spec 12139 1 5472
= 5 240
imp 12143 89
= 522 11208
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 11207 12149
imp 12150 89
= 127 11208
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 11207 12156
imp 12157 89
imp 12151 12158
imp 4219 12159
= 240 10584
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 10582 12165
imp 12166 89
imp 12009 12167
imp 518 12168
all 12169
spec 12170 5 5472
spec 12160 1 12171
mp 2770 12172 5472
* 261 614
s 12174
= 7 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 5
= 403 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
imp 12188 12151
imp 4219 12189
imp 10638 12009
imp 518 12191
all 12192
spec 12193 5 5472
spec 12190 1 12194
mp 2770 12195 5472
mp 10591 12196 5472
mp 11668 12173 12197
intro 12198
spec 10734 240 10735
spec 10741 240 10742
mp 2861 12201 5472
mp 8573 12200 12202
mp 12144 12203 5472
mp 2770 12199 12204
mp 11549 5472 12205
intro 12206
* 6 392
s 12208
= 169 12209
imp 12210 89
all 12211
imp 12212 89
* 1 12209
+ 12214 17
= 127 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
subst 6382 5 240 5472 6621
* 523 724
s 12224
= 7 12225
imp 12226 89
all 12227
imp 12228 89
* 1 12225
+ 12230 5
= 614 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12229 12236
imp 12237 89
* 601 392
s 12239
= 7 12240
imp 12241 89
all 12242
imp 12243 89
* 1 12240
+ 12245 5
= 127 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12244 12251
imp 12252 89
= 239 12225
imp 12254 89
all 12255
imp 12256 89
+ 12230 127
= 614 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12257 12263
imp 12264 89
* 601 614
s 12266
= 449 12267
imp 12268 89
all 12269
imp 12270 89
* 1 12267
+ 12272 240
= 403 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12271 12278
imp 12279 89
= 7 12267
imp 12281 89
all 12282
imp 12283 89
+ 12272 5
= 403 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12284 12290
imp 12291 89
imp 12292 6368
imp 12280 12293
* 1551 403
s 12295
= 169 12296
imp 12297 89
all 12298
imp 12299 89
* 1 12296
+ 12301 17
= 732 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
imp 12300 12307
imp 12308 89
= 7 12296
imp 12310 89
all 12311
imp 12312 89
+ 12301 5
= 732 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 12313 12319
imp 12320 89
imp 12321 104
imp 12309 12322
all 12323
spec 6696 240 6717
spec 12324 112 12325
spec 12294 1 12326
mp 12265 12327 5472
mp 12238 12328 5472
subst 12253 112 1 12329 5472
intro 12330
* 6 614
s 12332
= 169 12333
imp 12334 89
all 12335
imp 12336 89
* 1 12333
+ 12338 17
= 403 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12337 12344
imp 12345 89
subst 8769 240 5 12223 8829
subst 12346 5 240 12347 5472
mp 12238 12331 12348
subst 12222 240 5 12223 12349
mp 11549 5472 12350
intro 12351
mp 12144 12207 12352
intro 12353
dne 12354
intro 12355
intro 12356
gen 12357
gen 12358
mp 11904 12142 12359
intro 12360
intro 12361
mp 11926 5472 5472
intro 12363
intro 12364
mp 11928 5472 12365
intro 12366
dne 12367
mp 11926 12362 12368
intro 12369
mp 11922 5472 5472
intro 12371
intro 12372
mp 11928 5472 12373
intro 12374
dne 12375
mp 11922 12370 12376
intro 12377
mp 11929 12378 5472
mp 12141 5472 12379
intro 12380
gen 12381
mp 11931 12134 12382
intro 12383
dne 12384
mp 11907 5472 12385
intro 12386
gen 12387
mp 11883 11900 12388
intro 12389
dne 12390
mp 11881 5472 12391
intro 12392
gen 12393
mp 11794 11870 12394
intro 12395
dne 12396
intro 12397
= 25 168
imp 12399 89
all 12400
imp 12401 89
imp 186 108
imp 12402 12403
spec 124 193 12076
spec 12404 17 12405
spec 102 1 5472
mp 102 12406 12407
mp 2602 12408 5472
mp 2479 12398 12409
intro 12410
intro 12411
gen 12412
mp 11818 11869 12413
mp 11797 11805 12414
intro 12415
intro 12416
intro 12417
gen 12418
gen 12419
gen 12420
gen 12421
mp 2752 11784 12422
intro 12423
mp 304 5472 5472
intro 12425
intro 12426
mp 306 5472 12427
intro 12428
dne 12429
+ 5 299
= 12431 127
spec 12071 299 5472
* 5 323
+ 17 12434
= 12435 1
subst 6874 127 300 5472 6876
= 25 42
spec 15 5 5472
spec 12438 299 12439
subst 12436 300 127 12437 12440
mp 12432 12433 12441
intro 12442
mp 12073 5472 12443
intro 12444
gen 12445
mp 303 12430 12446
intro 12447
dne 12448
intro 12449
gen 12450
gen 12451
gen 12452
gen 12453
mp 2719 12424 12454
intro 12455
= 7 127
imp 12457 89
all 12458
imp 12459 89
* 6 240
s 12461
* 12462 1
* 11909 17
s 12464
= 12463 12465
imp 12466 89
all 12467
imp 12468 89
imp 12460 12469
all 12470
imp 12471 89
all 12472
imp 204 2551
imp 2445 12474
all 12475
* 6 522
s 12477
* 12478 1
* 10509 17
s 12480
= 12479 12481
imp 12482 89
all 12483
imp 12484 89
imp 2602 12485
all 12486
imp 12487 89
all 12488
imp 12489 89
imp 12476 12490
imp 2543 12491
spec 2619 17 5472
spec 12492 5 12493
mp 2657 12494 5472
mp 2664 12495 5472
= 372 11909
imp 12497 89
all 12498
imp 12499 89
+ 11914 112
= 5 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 2785 11549
imp 2770 12509
all 12510
all 12511
imp 12512 89
imp 12508 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
* 323 5
s 12519
* 322 240
+ 12521 17
* 12520 12522
+ 240 12523
= 12524 329
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 327 12529
imp 12530 89
* 11944 112
s 12532
* 11943 600
+ 12534 127
* 12533 12535
+ 600 12536
= 12537 2683
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 2681 12542
imp 12543 89
imp 2690 12544
imp 2675 12545
all 12546
all 12547
imp 12548 89
imp 12531 12549
imp 12550 89
s 308
* 293 127
+ 12553 5
* 12552 12554
+ 127 12555
spec 12516 12556 5472
= 25 322
imp 12558 89
all 12559
imp 12560 89
imp 121 10740
spec 175 5 5472
spec 12562 293 12563
= 128 322
imp 12565 89
all 12566
imp 12567 89
= 25 127
imp 12569 89
all 12570
imp 12571 89
= 113 240
imp 12573 89
all 12574
imp 12575 89
imp 11332 121
imp 12576 12577
= 128 17
imp 12579 89
all 12580
imp 12581 89
imp 108 2723
imp 12582 12583
all 12584
spec 125 5 5472
spec 12585 112 12586
spec 12578 293 12587
mp 12572 12588 5472
+ 10411 1
= 12590 322
imp 12591 89
all 12592
imp 12593 89
= 128 10411
imp 12595 89
all 12596
imp 12597 89
* 51 240
= 7257 12599
imp 12600 89
all 12601
imp 12602 89
+ 12599 1
= 12604 5
imp 12605 89
all 12606
imp 12607 89
imp 12608 11332
imp 12603 12609
= 812 17
imp 12611 89
all 12612
imp 12613 89
imp 108 11339
imp 12614 12615
all 12616
spec 125 112 5472
spec 12617 10007 12618
spec 12610 293 12619
= 112 10007
imp 6368 11332
spec 110 112 5472
spec 12622 10007 12623
= 1 10411
spec 56 112 5472
refl 10007
law 12627
subst 12625 10007 112 12626 12628
mp 12621 12624 12629
mp 12598 12620 12630
= 128 127
imp 12632 89
all 12633
imp 12634 89
= 12604 246
imp 12636 89
all 12637
imp 12638 89
imp 11332 12639
imp 9457 12640
= 356 241
imp 12642 89
all 12643
imp 12644 89
+ 9597 1
= 12646 2338
imp 12647 89
all 12648
imp 12649 89
imp 108 12650
imp 12645 12651
all 12652
= 12646 148
imp 12654 89
all 12655
imp 12656 89
imp 108 12657
imp 2657 12658
all 12659
all 12660
spec 157 51 5472
spec 12661 168 12662
spec 12653 112 12663
spec 12641 112 12664
mp 9453 12665 9466
spec 92 112 5472
mp 12635 12666 12667
mp 12594 12631 12668
mp 12568 12589 12669
mp 12561 12564 12670
mp 327 5472 12671
* 1 12554
+ 12673 127
* 12674 294
+ 12675 5
= 12556 12676
spec 12526 12674 5472
s 2634
* 12679 12522
+ 240 12680
* 1 12522
+ 12682 240
* 12683 323
+ 12684 17
= 12681 12685
* 11909 1
s 12687
* 11908 522
+ 12689 5
* 12688 12690
+ 522 12691
* 1 12690
+ 12693 522
* 12694 11909
+ 12695 5
= 12692 12696
all 12697
* 11944 1
s 12699
* 11943 17
+ 12701 5
* 12700 12702
+ 17 12703
* 1 12702
+ 12705 17
* 12706 11944
+ 12707 5
= 12704 12708
all 12709
all 12710
spec 2632 293 5472
spec 12711 127 12712
spec 12698 5 12713
spec 12686 1 12714
mp 12677 12678 12715
intro 12716
mp 12528 12672 12717
intro 12718
mp 12531 5472 12719
* 2677 1
= 12721 12536
imp 12722 89
all 12723
imp 12724 89
* 11073 1
= 12726 5
imp 12727 89
all 12728
imp 12729 89
+ 392 5
= 12731 11110
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 11109 12736
imp 12737 89
imp 12730 12738
imp 11117 12739
+ 12689 112
* 12465 12741
= 169 11119
imp 12743 89
all 12744
imp 12745 89
+ 11124 17
= 724 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12746 12752
imp 12753 89
* 11119 1
= 12755 5
imp 12756 89
all 12757
imp 12758 89
+ 724 5
= 12760 12747
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 12746 12765
imp 12766 89
imp 12759 12767
imp 12754 12768
all 12769
= 169 11676
imp 12771 89
all 12772
imp 12773 89
+ 11681 17
= 614 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12774 12780
imp 12781 89
* 11676 1
= 12783 5
imp 12784 89
all 12785
imp 12786 89
+ 614 5
= 12788 12775
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12774 12793
imp 12794 89
imp 12787 12795
imp 12782 12796
all 12797
all 12798
= 403 329
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 327 12804
imp 12805 89
+ 403 5
= 12807 329
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 327 12812
imp 12813 89
imp 2638 12814
imp 12806 12815
all 12816
all 12817
all 12818
spec 2652 522 5472
spec 12819 240 12820
spec 12799 5 12821
spec 12770 1 12822
spec 12740 12742 12823
mp 2690 12824 5472
= 12721 12533
imp 12826 89
all 12827
imp 12828 89
* 523 600
s 12830
* 12831 127
s 12832
= 12726 12833
imp 12834 89
all 12835
imp 12836 89
* 12833 5
= 12726 12838
imp 12839 89
all 12840
imp 12841 89
imp 12837 12842
= 12755 17
imp 12844 89
all 12845
imp 12846 89
= 12755 69
imp 12848 89
all 12849
imp 12850 89
imp 12847 12851
all 12852
spec 2464 12462 5472
spec 12853 12465 12854
spec 12843 12741 12855
* 6 600
s 12857
* 12858 1
= 12859 12833
imp 12860 89
all 12861
imp 12862 89
imp 2356 12863
spec 12864 5 5472
mp 2675 12865 5472
mp 12829 12856 12866
mp 12725 12825 12867
intro 12868
intro 12869
gen 12870
gen 12871
mp 12548 12720 12872
intro 12873
mp 12551 12557 12874
intro 12875
mp 12518 5472 12876
intro 12877
gen 12878
mp 12473 12496 12879
intro 12880
dne 12881
intro 12882
intro 12883
intro 12884
gen 12885
gen 12886
gen 12887
gen 12888
mp 2714 12456 12889
intro 12890
mp 327 5472 5472
intro 12892
intro 12893
mp 335 5472 12894
intro 12895
dne 12896
mp 327 5472 12897
mp 333 5472 5472
intro 12899
intro 12900
mp 335 5472 12901
intro 12902
dne 12903
+ 522 17
= 12905 12501
imp 12906 89
all 12907
imp 12908 89
= 12687 17
imp 12910 89
all 12911
+ 11949 127
= 3273 12913
imp 12914 89
all 12915
imp 12916 89
* 8 11909
+ 12918 112
= 12905 12919
spec 12915 8 5472
* 18 11944
+ 12922 127
= 11602 12923
* 5 11909
+ 12925 112
subst 8656 522 12926 5472 8765
* 17 11944
+ 12928 127
+ 12929 1
= 12930 12923
* 11944 5
= 1 12932
refl 12687
law 12934
subst 12933 12687 17 5472 12935
subst 6987 17 12687 12936 7146
+ 12929 12932
= 12938 1
* 127 240
* 1 12940
* 5 12940
+ 7784 112
+ 12942 12943
+ 5 12944
+ 6373 12945
+ 12941 12946
+ 1 12947
= 1 12923
= 12923 1
+ 12942 7784
+ 5 12951
+ 6373 12952
+ 12941 12953
+ 1 12954
+ 12955 112
* 240 522
* 5 12957
* 17 12957
+ 12959 7786
+ 17 12960
+ 8488 12961
+ 12958 12962
+ 5 12963
+ 12964 127
= 12965 1
+ 12954 112
+ 1 12967
+ 12963 127
+ 5 12969
= 12970 8
= 12969 1
+ 12953 112
+ 12941 12973
+ 12962 127
+ 12958 12975
+ 12958 1
= 12976 12977
= 12975 1
+ 12952 112
+ 6373 12980
+ 12961 127
+ 8488 12982
+ 8488 1
= 12983 12984
= 12982 1
+ 12951 112
+ 5 12987
+ 12960 127
+ 17 12989
= 12990 25
+ 12960 1
+ 7786 1
+ 12959 12993
= 12992 12994
* 522 600
* 112 12996
+ 12997 5
+ 12998 1
+ 12997 8
= 12999 13000
all 13001
spec 23 12942 5472
spec 13002 7784 13003
spec 12995 112 13004
refl 12988
law 13006
subst 12991 12987 12944 13005 13007
+ 12961 1
+ 17 12992
= 13009 13010
+ 112 8
= 159 13012
all 13013
spec 23 5 5472
spec 13014 12951 13015
spec 13011 112 13016
subst 12986 12988 12945 13008 13017
refl 12981
law 13019
subst 12985 12980 12945 13018 13020
+ 12962 1
+ 8488 13009
= 13022 13023
+ 8490 5
+ 13025 1
+ 8490 8
= 13026 13027
all 13028
spec 23 6373 5472
spec 13029 12952 13030
spec 13024 112 13031
subst 12979 12981 12946 13021 13032
refl 12974
law 13034
subst 12978 12973 12946 13033 13035
+ 12963 1
+ 12958 13022
= 13037 13038
* 17 12996
+ 13040 5
+ 13041 1
+ 13040 8
= 13042 13043
all 13044
spec 23 12941 5472
spec 13045 12953 13046
spec 13039 112 13047
subst 12972 12974 12947 13036 13048
refl 12968
law 13050
subst 12971 12967 12947 13049 13051
+ 12964 1
+ 5 13037
= 13053 13054
spec 23 1 5472
spec 22 12954 13056
spec 13055 112 13057
subst 12966 12968 12948 13052 13058
= 12923 8970
= 12922 1
+ 12940 240
+ 51 13062
* 13 13063
+ 5 17
+ 12957 522
+ 51 13066
* 13065 13067
= 13068 1
+ 12941 6373
+ 1 13070
+ 13071 12952
+ 12958 8488
+ 5 13073
+ 13074 12961
= 13075 1
+ 13070 12952
+ 1 13077
+ 13073 12961
+ 5 13079
= 13080 8
+ 13073 1
+ 12958 12984
= 13082 13083
spec 13045 6373 13046
spec 13084 12952 13085
refl 13078
law 13087
subst 13081 13077 12954 13086 13088
+ 13074 1
+ 5 13082
= 13090 13091
spec 22 13070 13056
spec 13092 12952 13093
subst 13076 13078 12955 13089 13094
* 1 13063
* 5 13063
+ 13096 13097
* 5 13067
* 17 13067
+ 13099 13100
= 13101 1
+ 13071 13097
+ 13074 13100
= 13104 13090
= 13100 1
* 5 51
* 5 13062
+ 13107 13108
* 17 51
* 17 13066
+ 13110 13111
= 13112 1
+ 5 13108
+ 17 13111
= 13115 25
+ 12957 1
* 17 13117
+ 12959 70
= 13118 13119
* 112 8
+ 148 2397
= 13121 13122
all 13123
spec 74 5 5472
spec 13124 12940 13125
spec 13120 240 13126
refl 13114
law 13128
subst 13116 13108 12951 13127 13129
+ 1 13111
= 13112 13131
spec 53 5 5472
refl 13109
law 13134
subst 13132 13107 5 13133 13135
subst 13113 13114 12952 13130 13136
* 17 356
+ 13110 70
= 13138 13139
spec 13124 51 13125
spec 13140 13062 13141
subst 13106 13109 12952 13137 13142
refl 13103
law 13144
subst 13105 13097 12952 13143 13145
+ 1 13100
= 13101 13147
= 13099 1
* 1 13062
+ 52 13150
* 5 13066
+ 13107 13152
= 13153 1
+ 1 13150
+ 5 13152
= 13156 8
* 5 13117
+ 12958 59
= 13158 13159
spec 74 1 5472
spec 73 12940 13161
spec 13160 240 13162
refl 13155
law 13164
subst 13157 13150 13070 13163 13165
+ 1 13152
= 13153 13167
spec 53 1 5472
refl 13151
law 13170
subst 13168 52 1 13169 13171
subst 13154 13155 13071 13166 13172
* 5 356
+ 13107 59
= 13174 13175
spec 73 51 13161
spec 13176 13062 13177
subst 13149 13151 13071 13173 13178
refl 13098
law 13180
subst 13148 13096 13071 13179 13181
subst 13102 13103 13072 13146 13182
* 13065 1
+ 59 70
= 13184 13185
spec 80 1 5472
spec 79 5 13187
spec 13186 13063 13188
subst 13069 13098 13072 13183 13189
subst 13069 13072 12955 13095 13190
* 13 11909
* 13065 11944
= 13193 13184
= 11944 1
+ 13062 51
+ 13066 51
= 13197 1
+ 51 240
+ 12940 13199
+ 12957 356
+ 51 13117
= 13201 13202
+ 12996 8
+ 12996 1
+ 5 13205
= 13204 13206
all 13207
spec 34 12940 5472
spec 13208 51 13209
spec 13203 240 13210
+ 240 51
+ 12940 13212
+ 522 51
+ 12957 13214
= 13215 13117
+ 1 522
= 812 13217
spec 15 240 5472
spec 13218 51 13219
refl 13213
law 13221
subst 13216 13212 13199 13220 13222
+ 13066 1
+ 12957 812
= 13224 13225
+ 12996 5
+ 13227 1
= 13228 13204
all 13229
spec 23 12940 5472
spec 13230 240 13231
spec 13226 51 13232
subst 13198 13213 13200 13223 13233
subst 13198 13200 13063 13211 13234
s 13062
= 1 13197
+ 13062 0
s 13238
+ 13066 0
s 13240
= 13241 193
add0 13062
law 13243
refl 13239
law 13245
subst 13242 13238 13062 13244 13246
addS 13062 0
law 13248
subst 13198 13239 13236 13247 13249
refl 13196
law 13251
subst 13237 13196 13236 13250 13252
= 11944 193
= 11943 1
+ 51 127
* 13256 240
* 13199 522
= 13258 1
+ 240 12940
spec 13218 12940 13219
+ 12599 12940
* 51 522
+ 13263 12957
+ 1 12957
= 13264 13265
spec 56 240 5472
refl 13262
law 13268
subst 13266 12599 240 13267 13269
* 13199 1
+ 55 4231
= 13271 13272
+ 51 5
* 13274 1
+ 55 59
= 13275 13276
all 13277
spec 80 51 5472
spec 13278 127 13279
spec 13273 240 13280
subst 13259 13262 13260 13270 13281
subst 13259 13260 13062 13261 13282
= 11943 7777
= 241 1
+ 127 51
= 7257 8975
spec 15 127 5472
spec 13287 51 13288
= 1 13212
= 13212 1
+ 127 0
s 13292
+ 240 0
s 13294
= 13295 193
add0 127
law 13297
refl 13293
law 13299
subst 13296 13292 127 13298 13300
addS 127 0
law 13302
subst 13291 13293 238 13301 13303
refl 13286
law 13305
subst 13290 13286 238 13304 13306
subst 13285 13286 13256 13289 13307
refl 11908
law 13309
subst 13284 238 13256 13308 13310
subst 13255 13257 13062 13283 13311
refl 11909
law 13313
subst 13254 11908 13062 13312 13314
subst 13195 13236 13196 13253 13315
subst 13195 13196 13063 13235 13316
refl 13192
law 13318
subst 13194 11909 13063 13317 13319
= 12922 11949
spec 12438 1 12439
refl 12918
law 13323
subst 13321 8 13 13322 13324
subst 13061 13192 13064 13320 13325
subst 13061 13064 12955 13191 13326
refl 12919
law 13328
subst 13060 12918 12955 13327 13329
subst 12950 12956 12948 13059 13330
subst 12949 12919 12948 13331 13329
+ 12945 13071
+ 7786 127
+ 12959 13334
+ 17 13335
+ 13336 13074
= 13337 1
+ 6373 12944
+ 12941 13339
+ 1 13340
+ 5 13341
+ 8488 13335
+ 12958 13343
+ 5 13344
+ 17 13345
= 13346 1
+ 5 13340
+ 1 13348
+ 17 13344
+ 5 13350
= 13351 8
= 13350 1
+ 5 13339
+ 12941 13354
+ 17 13343
+ 12958 13356
= 13357 12977
+ 17 12984
+ 8488 25
= 13359 13360
+ 5 113
= 13012 13362
all 13363
spec 34 5 5472
spec 13364 6373 13365
spec 13361 12944 13366
refl 13355
law 13368
subst 13358 13354 12946 13367 13369
+ 17 12977
+ 12958 25
= 13371 13372
spec 13364 12941 13365
spec 13373 13339 13374
subst 13353 13355 12947 13370 13375
refl 13349
law 13377
subst 13352 13348 12947 13376 13378
spec 13364 1 13365
spec 32 13340 13380
subst 13347 13349 12948 13379 13381
+ 12944 13071
+ 5 13383
+ 13335 13074
+ 17 13385
= 13386 25
= 13385 1
+ 6373 12943
+ 12941 13389
+ 1 13390
+ 12942 13391
+ 8488 13334
+ 12958 13393
+ 5 13394
+ 12959 13395
= 13396 1
+ 12942 13390
+ 1 13398
+ 12959 13394
+ 5 13400
= 13401 8
= 13400 1
+ 12942 13389
+ 12941 13404
+ 12959 13393
+ 12958 13406
= 13407 12977
+ 12959 12984
+ 12959 1
+ 8488 13410
= 13409 13411
+ 12997 1
+ 5 13413
= 13000 13414
all 13415
spec 34 12942 5472
spec 13416 6373 13417
spec 13412 12943 13418
refl 13405
law 13420
subst 13408 13404 13339 13419 13421
+ 12959 12977
+ 12958 13410
= 13423 13424
spec 13416 12941 13417
spec 13425 13389 13426
subst 13403 13405 13340 13422 13427
refl 13399
law 13429
subst 13402 13398 13340 13428 13430
+ 12959 8
+ 5 13410
= 13432 13433
spec 13416 1 13417
spec 13434 13390 13435
subst 13397 13399 13341 13431 13436
+ 12943 13071
+ 12942 13438
+ 13334 13074
+ 12959 13440
= 13441 13410
= 13440 1
+ 6373 112
+ 12941 13444
+ 1 13445
+ 7784 13446
+ 8488 127
+ 12958 13448
+ 5 13449
+ 7786 13450
= 13451 1
+ 7784 13445
+ 1 13453
+ 7786 13449
+ 5 13455
= 13456 8
= 13455 1
+ 7784 13444
+ 12941 13459
+ 7786 13448
+ 12958 13461
= 13462 12977
+ 7786 12984
+ 8488 12993
= 13464 13465
* 112 600
+ 13467 8
+ 13467 1
+ 5 13469
= 13468 13470
all 13471
spec 34 7784 5472
spec 13472 6373 13473
spec 13466 112 13474
refl 13460
law 13476
subst 13463 13459 13389 13475 13477
+ 7786 12977
+ 12958 12993
= 13479 13480
spec 13472 12941 13473
spec 13481 13444 13482
subst 13458 13460 13390 13478 13483
refl 13454
law 13485
subst 13457 13453 13390 13484 13486
+ 7786 8
+ 5 12993
= 13488 13489
spec 13472 1 13473
spec 13490 13445 13491
subst 13452 13454 13391 13487 13492
+ 112 13071
+ 7784 13494
+ 127 13074
+ 7786 13496
= 13497 12993
= 13496 1
+ 112 13070
+ 1 13500
+ 127 13073
+ 5 13502
= 13503 8
= 13502 1
+ 112 6373
+ 12941 13506
+ 127 8488
+ 12958 13508
= 13509 12977
= 128 8970
spec 15 112 5472
spec 13511 6373 13512
refl 13507
law 13514
subst 13510 13506 13444 13513 13515
+ 127 12977
+ 12958 128
= 13517 13518
+ 240 8
+ 5 7257
= 13520 13521
all 13522
spec 34 112 5472
spec 13523 12941 13524
spec 13519 6373 13525
subst 13505 13507 13445 13516 13526
refl 13501
law 13528
subst 13504 13500 13445 13527 13529
+ 127 8
+ 5 128
= 13531 13532
spec 13523 1 13524
spec 13533 13070 13534
subst 13499 13501 13446 13530 13535
refl 13495
law 13537
subst 13498 13494 13446 13536 13538
+ 13334 1
+ 7786 128
= 13540 13541
+ 13467 5
+ 13543 1
= 13544 13468
all 13545
spec 23 7784 5472
spec 13546 112 13547
spec 13542 13071 13548
subst 13443 13495 13447 13539 13549
subst 13443 13447 13391 13493 13550
refl 13439
law 13552
subst 13442 13438 13391 13551 13553
+ 13335 1
+ 12959 13540
= 13555 13556
spec 13002 12943 13003
spec 13557 13071 13558
subst 13388 13439 13392 13554 13559
subst 13388 13392 13341 13437 13560
refl 13384
law 13562
subst 13387 13383 13341 13561 13563
+ 13336 1
+ 17 13555
= 13565 13566
spec 13014 12944 13015
spec 13567 13071 13568
subst 13338 13384 13342 13564 13569
subst 13338 13342 12948 13382 13570
+ 12945 12687
+ 13336 12932
= 13573 13565
= 12932 1
* 13063 1
* 13067 5
= 13577 1
* 13062 1
+ 55 13579
* 13066 5
+ 357 13581
= 13582 1
+ 1 13579
+ 5 13581
= 13585 8
= 13581 1
* 12940 1
+ 13588 4231
* 12957 5
+ 13590 8496
= 13591 1
+ 12941 4231
+ 12958 8496
= 13594 12977
spec 7778 1 7779
refl 13593
law 13597
subst 13595 4231 6373 13596 13598
+ 1 8496
= 13591 13600
= 13590 1
* 127 6373
* 240 8488
= 13604 1
* 1 127
* 13606 240
* 7784 1
* 5 4231
= 13608 13609
spec 86 1 5472
spec 85 127 13611
spec 13610 240 13612
* 2330 240
* 7797 522
= 13615 7777
spec 6374 1 6375
refl 13614
law 13618
subst 13616 2330 13606 13617 13619
= 1 13615
* 7797 1
* 240 59
= 13622 13623
* 8496 1
* 522 59
= 13625 13626
all 13627
spec 86 127 5472
spec 13628 1 13629
spec 13624 240 13630
subst 13621 13614 13603 13631 13619
subst 13605 13614 13607 13620 13632
subst 13605 13607 12941 13613 13633
* 127 4231
* 240 8496
= 13636 4231
refl 13635
law 13638
subst 13637 4231 6373 13596 13639
* 12957 1
* 240 4421
= 13641 13642
spec 13628 240 13629
spec 13643 1 13644
subst 13602 13635 13603 13640 13645
subst 13602 13603 12941 13634 13646
refl 13589
law 13648
subst 13601 13588 12941 13647 13649
subst 13592 13593 13070 13599 13650
* 13066 1
+ 13641 4421
= 13652 13653
* 13227 1
* 12996 1
+ 13656 59
= 13655 13657
all 13658
spec 80 12940 5472
spec 13659 240 13660
spec 13654 1 13661
subst 13587 13589 13070 13651 13662
refl 13584
law 13664
subst 13586 13579 13070 13663 13665
+ 1 13581
= 13582 13667
spec 56 1 5472
refl 13580
law 13670
subst 13668 55 1 13669 13671
subst 13583 13584 13071 13666 13672
* 13067 1
+ 55 13652
= 13674 13675
spec 13278 13062 13279
spec 13676 1 13677
subst 13578 13580 13071 13673 13678
= 12932 64
subst 13680 11909 13063 13317 12935
subst 13575 13576 13071 13679 13681
refl 13572
law 13683
subst 13574 12687 13071 13682 13684
+ 1 12932
= 12938 13686
= 12929 1
= 12929 8970
= 12928 1
= 12928 70
refl 12925
law 13692
subst 13691 11909 13063 13317 13693
subst 13690 13097 12952 13143 13694
refl 12926
law 13696
subst 13689 12925 12952 13695 13697
subst 13688 12980 12945 13018 13698
+ 12926 12687
refl 13700
law 13701
subst 13687 12926 12945 13699 13702
subst 12939 13572 13333 13685 13703
subst 12939 13333 12948 13571 13704
subst 12939 12948 12919 13332 13705
subst 12931 12687 17 12937 13706
subst 12924 12926 522 12927 13707
mp 12920 12921 13708
intro 13709
mp 12917 5472 13710
intro 13711
gen 13712
mp 12912 5472 13713
intro 13714
dne 13715
mp 12909 5472 13716
intro 13717
gen 13718
mp 332 12904 13719
intro 13720
dne 13721
mp 2643 12898 13722
intro 13723
intro 13724
intro 13725
gen 13726
gen 13727
gen 13728
gen 13729
gen 13730
mp 2653 12891 13731
intro 13732
+ 6872 17
* 2753 13734
+ 112 13735
= 13736 1
* 5 112
* 1 13738
* 1 7769
* 112 112
* 17 13741
* 1 13742
+ 17 7769
+ 5 13744
+ 13743 13745
+ 13740 13746
+ 13739 13747
+ 64 13748
* 5 13734
+ 13750 112
* 13751 238
+ 13752 17
= 1 13753
= 13753 1
+ 13743 13744
+ 13740 13756
+ 13739 13757
+ 64 13758
+ 13759 5
* 5 6370
* 112 127
* 5 13762
* 127 127
* 112 13764
* 5 13765
+ 112 13762
+ 13766 13767
+ 13763 13768
+ 13761 13769
+ 7767 13770
+ 13771 17
= 13772 1
+ 13758 5
+ 64 13774
+ 13770 17
+ 7767 13776
+ 7767 1
= 13777 13778
= 13776 1
+ 13757 5
+ 13739 13781
+ 13769 17
+ 13761 13783
+ 13761 1
= 13784 13785
= 13783 1
+ 13756 5
+ 13740 13788
+ 13768 17
+ 13763 13790
+ 13763 1
= 13791 13792
= 13790 1
+ 13744 5
+ 13743 13795
+ 13767 17
+ 13766 13797
+ 13766 1
= 13798 13799
= 13797 1
+ 5 7769
+ 17 13802
+ 112 25
+ 17 113
= 13804 13805
all 13533
spec 34 17 5472
spec 13807 5 13808
spec 13806 7769 13809
+ 7769 5
+ 17 13811
+ 13762 17
+ 112 13813
= 13814 113
+ 13762 1
+ 1 13762
= 13816 13817
spec 15 7769 5472
spec 13818 5 13819
refl 13812
law 13821
subst 13815 13811 13802 13820 13822
+ 13767 1
+ 112 13816
= 13824 13825
+ 11407 1
= 13827 13531
all 13828
spec 23 17 5472
spec 13829 7769 13830
spec 13826 5 13831
subst 13801 13812 13803 13823 13832
subst 13801 13803 13745 13810 13833
refl 13796
law 13835
subst 13800 13795 13745 13834 13836
+ 13768 1
+ 13766 13824
= 13838 13839
* 240 240
* 127 13841
* 17 13842
+ 13843 5
+ 13844 1
+ 13843 8
= 13845 13846
all 13847
spec 23 13743 5472
spec 13848 13744 13849
spec 13840 5 13850
subst 13794 13796 13746 13837 13851
refl 13789
law 13853
subst 13793 13788 13746 13852 13854
+ 13769 1
+ 13763 13838
= 13856 13857
* 17 12940
+ 13859 5
+ 13860 1
+ 13859 8
= 13861 13862
all 13863
spec 23 13740 5472
spec 13864 13756 13865
spec 13858 5 13866
subst 13787 13789 13747 13855 13867
refl 13782
law 13869
subst 13786 13781 13747 13868 13870
+ 13770 1
+ 13761 13856
= 13872 13873
* 17 6380
+ 13875 5
+ 13876 1
+ 13875 8
= 13877 13878
all 13879
spec 23 13739 5472
spec 13880 13757 13881
spec 13874 5 13882
subst 13780 13782 13748 13871 13883
refl 13775
law 13885
subst 13779 13774 13748 13884 13886
+ 13771 1
+ 7767 13872
= 13888 13889
+ 13811 1
+ 7769 8
= 13891 13892
all 13893
spec 23 64 5472
spec 13894 13758 13895
spec 13890 5 13896
subst 13773 13775 13749 13887 13897
= 13753 42
= 13752 1
+ 13740 17
+ 64 13901
+ 51 112
* 13902 13903
+ 13763 112
+ 7767 13905
* 13906 13256
= 13907 1
+ 64 13739
+ 13909 13757
+ 7767 13761
+ 13911 1
+ 7767 13785
= 13912 13913
spec 13894 13739 13895
spec 13914 13757 13915
* 64 13903
* 13901 13903
+ 13917 13918
* 7767 13256
* 13905 13256
+ 13920 13921
= 13922 1
+ 13909 13918
+ 13911 13921
= 13925 13912
= 13921 1
+ 13740 13743
+ 13928 13744
+ 13763 13766
+ 13930 1
+ 13763 13799
= 13931 13932
spec 13864 13743 13865
spec 13933 13744 13934
* 13740 13903
* 17 13903
+ 13936 13937
* 13763 13256
* 112 13256
+ 13939 13940
= 13941 1
+ 13928 13937
+ 13930 13940
= 13944 13931
= 13940 1
+ 13110 7769
* 112 51
+ 13948 13762
= 13949 13817
spec 53 17 5472
refl 13947
law 13952
subst 13950 13110 17 13951 13953
* 112 356
+ 13948 2397
= 13955 13956
* 127 8
* 127 5
+ 13959 2330
= 13958 13960
all 13961
spec 74 17 5472
spec 13962 51 13963
spec 13957 112 13964
subst 13946 13947 13744 13954 13965
refl 13943
law 13967
subst 13945 13937 13744 13966 13968
+ 1 13940
= 13941 13970
= 13939 1
* 13740 51
* 13740 112
+ 13973 13974
* 13763 51
* 13763 127
+ 13976 13977
= 13978 1
+ 13740 13974
+ 13763 13977
= 13981 13792
= 13977 1
* 7769 112
* 1 13984
* 13762 127
* 5 13986
= 13987 59
* 13762 1
* 112 2330
= 13989 13990
* 13959 1
* 127 59
= 13992 13993
all 13994
spec 86 17 5472
spec 13995 112 13996
spec 13991 112 13997
refl 13985
law 13999
subst 13988 13984 13742 13998 14000
* 13763 1
* 5 13989
= 14002 14003
spec 85 7769 13611
spec 14004 112 14005
subst 13983 13985 13743 14001 14006
refl 13980
law 14008
subst 13982 13974 13743 14007 14009
+ 1 13977
= 13978 14011
spec 53 13740 5472
refl 13975
law 14014
subst 14012 13973 13740 14013 14015
subst 13979 13980 13928 14010 14016
* 13763 356
+ 13976 14002
= 14018 14019
* 13859 8
* 13859 5
* 13859 1
+ 14022 14023
= 14021 14024
all 14025
spec 74 13740 5472
spec 14026 51 14027
spec 14020 112 14028
subst 13972 13975 13928 14017 14029
refl 13938
law 14031
subst 13971 13936 13928 14030 14032
subst 13942 13943 13929 13969 14033
* 13905 1
+ 14002 2397
= 14035 14036
* 13860 1
+ 14023 59
= 14038 14039
all 14040
spec 80 13740 5472
spec 14041 17 14042
spec 14037 13903 14043
subst 13927 13938 13929 14034 14044
subst 13927 13929 13757 13935 14045
refl 13924
law 14047
subst 13926 13918 13757 14046 14048
+ 1 13921
= 13922 14050
= 13920 1
* 64 51
* 64 112
+ 14053 14054
* 7767 51
* 7767 127
+ 14056 14057
= 14058 1
+ 64 14054
+ 7767 14057
= 14061 13778
* 7767 1
* 5 70
= 14063 14064
spec 85 5 13611
spec 14065 112 14066
refl 14060
law 14068
subst 14062 14054 13739 14067 14069
+ 1 14057
= 14058 14071
spec 53 64 5472
refl 14055
law 14074
subst 14072 14053 64 14073 14075
subst 14059 14060 13909 14070 14076
* 7767 356
+ 14056 14063
= 14078 14079
* 7769 8
* 7769 5
+ 14082 7832
= 14081 14083
all 14084
spec 74 64 5472
spec 14085 51 14086
spec 14080 112 14087
subst 14052 14055 13909 14077 14088
refl 13919
law 14090
subst 14051 13917 13909 14089 14091
subst 13923 13924 13910 14049 14092
* 13906 1
+ 14063 14035
= 14094 14095
* 13811 1
+ 7832 59
= 14097 14098
all 14099
spec 80 64 5472
spec 14100 13901 14101
spec 14096 13903 14102
subst 13908 13919 13910 14093 14103
subst 13908 13910 13759 13916 14104
* 13902 261
* 13906 238
= 14107 14094
= 238 1
+ 112 51
spec 13511 51 13512
= 1 13286
= 13286 1
+ 112 0
s 14114
= 13293 193
add0 112
law 14117
refl 14115
law 14119
subst 14116 14114 112 14118 14120
addS 112 0
law 14122
subst 14113 14115 261 14121 14123
refl 14110
law 14125
subst 14112 14110 261 14124 14126
subst 14109 14110 13903 14111 14127
refl 14106
law 14129
subst 14108 261 13903 14128 14130
* 1 238
= 13752 14132
= 13751 1
+ 64 13740
+ 14135 17
+ 7767 13763
+ 14137 1
+ 7767 13792
= 14138 14139
spec 13894 13740 13895
spec 14140 17 14141
= 13751 11602
= 13750 1
* 1 13802
* 5 25
+ 7767 59
= 14146 14147
spec 73 5 13161
spec 14148 7769 14149
= 13750 59
= 13734 1
= 13734 42
= 2330 13606
spec 66 112 5472
spec 14154 17 14155
refl 2622
law 14157
subst 14153 2532 7769 14156 14158
subst 14152 13811 13802 13820 14159
refl 2625
law 14161
subst 14151 2622 13802 14160 14162
subst 14144 14145 14135 14150 14163
refl 2626
law 14165
subst 14143 2625 14135 14164 14166
subst 14134 14136 13902 14142 14167
refl 2627
law 14169
subst 14133 2626 13902 14168 14170
subst 13900 14106 13904 14131 14171
subst 13900 13904 13759 14105 14172
refl 2628
law 14174
subst 13899 2627 13759 14173 14175
subst 13755 13760 13749 13898 14176
subst 13754 2628 13749 14177 14175
+ 13743 13802
+ 13740 14179
+ 13739 14180
+ 64 14181
+ 17 14182
+ 17 13762
+ 13766 14184
+ 13763 14185
+ 13761 14186
+ 7767 14187
+ 112 14188
= 14189 1
+ 17 14181
+ 64 14191
+ 112 14187
+ 7767 14193
= 14194 13778
= 14193 1
+ 17 14180
+ 13739 14197
+ 112 14186
+ 13761 14199
= 14200 13785
= 14199 1
+ 17 14179
+ 13740 14203
+ 112 14185
+ 13763 14205
= 14206 13792
= 14205 1
+ 13743 13803
+ 112 14184
+ 13766 14210
= 14211 13799
refl 14209
law 14213
subst 14212 13803 13745 13810 14214
+ 112 13799
+ 13766 113
= 14216 14217
spec 13807 13743 13808
spec 14218 13802 14219
subst 14208 14209 13746 14215 14220
refl 14204
law 14222
subst 14207 14203 13746 14221 14223
+ 112 13792
+ 13763 113
= 14225 14226
spec 13807 13740 13808
spec 14227 14179 14228
subst 14202 14204 13747 14224 14229
refl 14198
law 14231
subst 14201 14197 13747 14230 14232
+ 112 13785
+ 13761 113
= 14234 14235
spec 13807 13739 13808
spec 14236 14180 14237
subst 14196 14198 13748 14233 14238
refl 14192
law 14240
subst 14195 14191 13748 14239 14241
+ 112 13778
+ 7767 113
= 14243 14244
spec 13807 64 13808
spec 14245 14181 14246
subst 14190 14192 13749 14242 14247
= 13736 113
= 13735 1
+ 1 6878
+ 51 14251
* 14252 13802
* 5 127
+ 5 14254
+ 51 14255
* 14256 14184
= 14257 1
+ 13739 13928
+ 64 14259
+ 13802 14260
+ 13761 13930
+ 7767 14262
+ 14184 14263
= 14264 1
+ 13743 7769
+ 13740 14266
+ 13739 14267
+ 64 14268
+ 5 14269
+ 13766 13762
+ 13763 14271
+ 13761 14272
+ 7767 14273
+ 17 14274
= 14275 1
+ 5 14268
+ 64 14277
+ 17 14273
+ 7767 14279
= 14280 13778
= 14279 1
+ 5 14267
+ 13739 14283
+ 17 14272
+ 13761 14285
= 14286 13785
= 14285 1
+ 5 14266
+ 13740 14289
+ 17 14271
+ 13763 14291
= 14292 13792
+ 17 13799
+ 13766 25
= 14294 14295
spec 13364 13743 13365
spec 14296 7769 14297
refl 14290
law 14299
subst 14293 14289 14179 14298 14300
+ 17 13792
+ 13763 25
= 14302 14303
spec 13364 13740 13365
spec 14304 14266 14305
subst 14288 14290 14180 14301 14306
refl 14284
law 14308
subst 14287 14283 14180 14307 14309
+ 17 13785
+ 13761 25
= 14311 14312
spec 13364 13739 13365
spec 14313 14267 14314
subst 14282 14284 14181 14310 14315
refl 14278
law 14317
subst 14281 14277 14181 14316 14318
+ 17 13778
+ 7767 25
= 14320 14321
spec 13364 64 13365
spec 14322 14268 14323
subst 14276 14278 14182 14319 14324
+ 7769 14260
+ 5 14326
+ 13762 14263
+ 17 14328
= 14329 25
= 14328 1
+ 7769 14259
+ 64 14332
+ 13762 14262
+ 7767 14334
= 14335 13778
= 14334 1
+ 7769 13928
+ 13739 14338
+ 13762 13930
+ 13761 14340
= 14341 13785
= 14340 1
+ 7769 13743
+ 13740 14344
+ 13762 13766
+ 13763 14346
= 14347 13792
spec 13818 13743 13819
refl 14345
law 14350
subst 14348 14344 14266 14349 14351
+ 13762 13792
+ 13763 13816
= 14353 14354
+ 12940 8
+ 12940 1
+ 5 14357
= 14356 14358
all 14359
spec 34 7769 5472
spec 14360 13740 14361
spec 14355 13743 14362
subst 14343 14345 14267 14352 14363
refl 14339
law 14365
subst 14342 14338 14267 14364 14366
+ 13762 13785
+ 13761 13816
= 14368 14369
spec 14360 13739 14361
spec 14370 13928 14371
subst 14337 14339 14268 14367 14372
refl 14333
law 14374
subst 14336 14332 14268 14373 14375
+ 13762 13778
+ 7767 13816
= 14377 14378
spec 14360 64 14361
spec 14379 14259 14380
subst 14331 14333 14269 14376 14381
refl 14327
law 14383
subst 14330 14326 14269 14382 14384
+ 14184 1
+ 17 13816
= 14386 14387
spec 13014 7769 13015
spec 14388 14260 14389
subst 14265 14327 14270 14385 14390
subst 14265 14270 14182 14325 14391
* 51 13802
* 14251 13802
+ 14393 14394
* 51 14184
* 14255 14184
+ 14396 14397
= 14398 1
+ 13802 14394
+ 14184 14397
= 14401 14386
= 14397 1
+ 13739 13743
+ 14135 14404
+ 13761 13766
+ 14137 14406
= 14407 1
+ 13740 14404
+ 64 14409
+ 13763 14406
+ 7767 14411
= 14412 13778
+ 13763 13785
+ 13761 13792
= 14414 14415
+ 13859 1
+ 5 14417
= 13862 14418
all 14419
spec 34 13740 5472
spec 14420 13739 14421
spec 14416 13743 14422
refl 14410
law 14424
subst 14413 14409 14259 14423 14425
spec 14140 14404 14141
subst 14408 14410 14260 14426 14427
* 6878 13802
+ 14145 14429
* 5 14184
* 14254 14184
+ 14431 14432
= 14433 1
+ 14135 14429
+ 14137 14432
= 14436 14138
= 14432 1
* 6878 5
* 6878 7769
+ 14439 14440
* 14254 17
* 14254 13762
+ 14442 14443
= 14444 1
+ 13739 14440
+ 13761 14443
= 14447 13785
= 14443 1
* 112 7769
* 1 14450
* 127 13762
* 5 14452
= 14453 59
= 14452 1
* 2532 112
* 6872 127
= 14457 13606
refl 14456
law 14459
subst 14458 2532 7769 14156 14460
= 1 14457
* 6872 1
* 127 2397
= 14463 14464
all 13624
spec 86 112 5472
spec 14466 17 14467
spec 14465 112 14468
subst 14462 14456 14450 14469 14460
subst 14455 14456 13984 14461 14470
subst 14455 13984 13742 13998 14471
refl 14451
law 14473
subst 14454 14450 13742 14472 14474
* 14254 1
* 5 2330
= 14476 14477
spec 85 112 13611
spec 14478 7769 14479
subst 14449 14451 13743 14475 14480
refl 14446
law 14482
subst 14448 14440 13743 14481 14483
+ 1 14443
= 14444 14485
= 14442 1
* 1 148
* 5 146
= 14489 59
spec 14154 5 14155
refl 14488
law 14492
subst 14490 148 13738 14491 14493
spec 14478 5 14479
subst 14487 14488 13739 14494 14495
refl 14441
law 14497
subst 14486 14439 13739 14496 14498
subst 14445 14446 14404 14484 14499
* 14254 25
+ 14442 14476
= 14501 14502
* 7762 8
* 7762 5
* 7762 1
+ 14505 14506
= 14504 14507
all 14508
spec 74 6878 5472
spec 14509 5 14510
spec 14503 7769 14511
subst 14438 14441 14404 14500 14512
refl 14435
law 14514
subst 14437 14429 14404 14513 14515
+ 1 14432
= 14433 14517
refl 14430
law 14519
subst 14518 14145 14135 14150 14520
subst 14434 14435 14405 14516 14521
* 14255 1
+ 59 14476
= 14523 14524
spec 79 6878 13187
spec 14525 13802 14526
subst 14403 14430 14405 14522 14527
subst 14403 14405 14260 14428 14528
refl 14400
law 14530
subst 14402 14394 14260 14529 14531
+ 1 14397
= 14398 14533
= 14396 1
* 51 7769
+ 357 14536
* 51 13762
+ 9597 14538
= 14539 1
+ 5 14536
+ 17 14538
= 14542 25
spec 56 7769 5472
refl 14541
law 14545
subst 14543 14536 7769 14544 14546
+ 1 14538
= 14539 14548
spec 56 5 5472
refl 14537
law 14551
subst 14549 357 5 14550 14552
subst 14540 14541 13802 14547 14553
* 51 25
+ 9597 55
= 14555 14556
* 51 8
+ 357 55
= 14558 14559
all 14560
spec 74 51 5472
spec 14561 5 14562
spec 14557 7769 14563
subst 14535 14537 13802 14554 14564
refl 14395
law 14566
subst 14534 14393 13802 14565 14567
subst 14399 14400 14261 14532 14568
* 14256 1
+ 55 14523
= 14570 14571
spec 13278 14251 13279
spec 14572 13802 14573
subst 14258 14395 14261 14569 14574
subst 14258 14261 14182 14392 14575
* 14252 2622
* 14256 13734
= 14578 14570
refl 14577
law 14580
subst 14579 2622 13802 14160 14581
* 1 13734
= 13735 14583
= 2753 1
+ 14251 51
+ 14255 51
= 14587 1
+ 51 6878
+ 1 14589
+ 5 356
+ 51 8
= 14591 14592
spec 34 1 5472
spec 33 51 14594
spec 14593 6878 14595
+ 6878 51
+ 1 14597
+ 14254 51
+ 5 14599
= 14600 8
+ 14254 1
+ 1 14254
= 14602 14603
spec 15 6878 5472
spec 14604 51 14605
refl 14598
law 14607
subst 14601 14597 14589 14606 14608
+ 14255 1
+ 5 14602
= 14610 14611
spec 22 6878 13056
spec 14612 51 14613
subst 14588 14598 14590 14609 14614
subst 14588 14590 14252 14596 14615
s 14251
= 1 14587
+ 14251 0
s 14619
+ 14255 0
s 14621
= 14622 193
add0 14251
law 14624
refl 14620
law 14626
subst 14623 14619 14251 14625 14627
addS 14251 0
law 14629
subst 14588 14620 14617 14628 14630
refl 14586
law 14632
subst 14618 14586 14617 14631 14633
= 2753 193
= 246 1
* 13903 1
* 13256 5
= 14638 1
+ 55 2397
+ 357 13959
= 14641 1
+ 1 2397
+ 5 13959
= 14644 8
spec 14154 1 14155
refl 14643
law 14647
subst 14645 2397 6878 14646 14648
+ 1 13959
= 14641 14650
refl 14640
law 14652
subst 14651 55 1 13669 14653
subst 14642 14643 14251 14649 14654
* 13256 1
+ 55 2330
= 14656 14657
spec 13278 112 13279
spec 14658 1 14659
subst 14639 14640 14251 14655 14660
= 246 64
refl 266
law 14663
subst 14662 261 13903 14128 14664
subst 14636 14637 14251 14661 14665
refl 2621
law 14667
subst 14635 266 14251 14666 14668
subst 14585 14617 14586 14634 14669
subst 14585 14586 14252 14616 14670
refl 2623
law 14672
subst 14584 2621 14252 14671 14673
subst 14250 14577 14253 14582 14674
subst 14250 14253 14182 14576 14675
refl 2624
law 14677
subst 14249 2623 14182 14676 14678
subst 13737 14183 13749 14248 14679
subst 13737 13749 2628 14178 14680
gen 14681
gen 14682
gen 14683
gen 14684
mp 2633 13733 14685
intro 14686
imp 2602 12469
all 14688
imp 14689 89
all 14690
imp 14691 89
imp 204 14692
all 14693
spec 14693 1 5472
spec 92 1 5472
mp 92 14695 14696
intro 14697
imp 278 12469
all 14699
imp 14700 89
all 14701
imp 14702 89
imp 234 14703
imp 14693 14704
all 14705
imp 388 2611
all 14707
imp 14708 89
all 14709
imp 14710 89
imp 97 14711
ind 14693
* 6 112
s 14714
* 14715 1
* 294 0
s 14717
= 14716 14718
imp 14719 89
all 14720
imp 14721 89
imp 388 14722
all 14723
spec 14709 0 5472
spec 181 1 5472
imp 97 186
imp 2417 14727
imp 108 9708
imp 3102 14729
all 14730
spec 125 193 5472
spec 14731 0 14732
spec 14728 1 14733
mp 388 14734 5472
spec 97 1 5472
mp 97 14735 14736
mp 180 14726 14737
intro 14738
dne 14739
intro 14740
gen 14741
mp 14724 14725 14742
intro 14743
intro 14744
mp 14712 14713 14745
spec 12404 5 12405
mp 102 14747 12407
mp 234 14748 5472
mp 204 5472 14749
= 7 238
imp 14751 89
all 14752
imp 14753 89
* 11944 17
s 14755
= 12479 14756
imp 14757 89
all 14758
imp 14759 89
imp 14754 14760
all 14761
imp 14762 89
all 14763
imp 14764 89
* 2563 5
= 14766 12688
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
= 113 112
imp 14773 89
all 14774
imp 14775 89
* 2677 5
= 14777 12700
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 12460 14784
imp 12635 14785
imp 11942 14786
imp 11935 14787
imp 11487 11992
imp 2445 14789
all 14790
* 2772 5
s 12726
= 14792 14793
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 234 14800
imp 12073 14801
imp 14791 14802
imp 11988 14803
all 14804
= 356 600
imp 14806 89
all 14807
imp 14808 89
= 59 392
imp 14810 89
all 14811
imp 14812 89
imp 2547 14813
imp 2445 14814
all 14815
* 2804 5
* 11190 1
s 14818
= 14817 14819
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 234 14826
imp 2558 14827
imp 14816 14828
imp 14809 14829
all 14830
all 14831
spec 2579 112 5472
spec 14832 17 14833
spec 14805 17 14834
spec 14788 5 14835
mp 2543 14836 5472
mp 2554 14837 5472
spec 92 17 5472
mp 14776 14838 14839
mp 2825 14840 5472
* 12831 17
s 14842
= 12859 14843
imp 14844 89
all 14845
imp 14846 89
imp 1082 14847
all 14848
imp 14849 89
all 14850
imp 14851 89
= 7 523
imp 14853 89
all 14854
imp 14855 89
* 12209 1
* 12240 17
s 14858
= 14857 14859
imp 14860 89
all 14861
imp 14862 89
imp 14856 14863
all 14864
imp 14865 89
all 14866
imp 14867 89
* 127 14843
+ 14869 17
* 12831 14870
s 14871
= 12859 14872
imp 14873 89
all 14874
imp 14875 89
imp 1082 14876
all 14877
* 17 12688
+ 14879 1
spec 14866 14880 5472
* 2804 1
= 14882 5
imp 14883 89
all 14884
imp 14885 89
s 12932
* 12533 14887
* 112 14887
+ 14889 5
* 11944 14890
s 14891
= 1 14872
* 12831 1
s 14894
* 127 14895
+ 14896 1
* 12831 14897
s 14898
* 12833 14895
= 14899 14900
* 12240 1
s 14902
* 5 14903
+ 14904 1
* 12240 14905
s 14906
* 12240 5
s 14908
* 14909 14903
= 14907 14910
all 14911
spec 2590 11944 5472
spec 14912 112 14913
spec 14901 5 14914
refl 14892
law 14916
subst 14893 14892 14888 14915 14917
imp 6880 89
* 12833 14843
= 12859 14920
imp 14921 89
all 14922
imp 14923 89
* 12240 240
s 14925
= 14882 14926
imp 14927 89
all 14928
imp 14929 89
* 14926 5
= 14882 14931
imp 14932 89
all 14933
imp 14934 89
imp 14930 14935
= 12783 17
imp 14937 89
all 14938
imp 14939 89
= 12783 69
imp 14941 89
all 14942
imp 14943 89
imp 14940 14944
all 14945
* 193 522
s 14947
spec 2464 14948 5472
spec 14946 12533 14949
spec 14936 14887 14950
= 7 240
imp 14952 89
all 14953
imp 14954 89
= 14857 14926
imp 14956 89
all 14957
imp 14958 89
imp 2356 14959
spec 14960 1 5472
spec 210 1 5472
spec 209 127 14962
spec 2467 1 5472
spec 2466 127 14964
mp 1082 14965 5472
mp 7634 14963 14966
mp 14919 14967 5472
mp 14955 14961 14968
mp 12863 14951 14969
mp 14924 5472 14970
intro 14971
* 12240 112
s 14973
* 14926 14974
= 14857 14975
imp 14976 89
all 14977
imp 14978 89
subst 6624 1 127 5472 6724
* 523 392
s 14981
* 14982 1
= 14983 5
imp 14984 89
all 14985
imp 14986 89
* 14887 12533
= 1 14920
* 12833 1
* 1 12833
= 14990 14991
spec 66 12533 5472
spec 14992 14887 14993
refl 14888
law 14995
subst 14989 14888 14988 14994 14996
* 3453 1
= 14998 14843
imp 14999 89
all 15000
imp 15001 89
= 14983 14974
imp 15003 89
all 15004
imp 15005 89
* 14974 5
= 14983 15007
imp 15008 89
all 15009
imp 15010 89
imp 15006 15011
* 1620 1
= 15013 17
imp 15014 89
all 15015
imp 15016 89
= 15013 69
imp 15018 89
all 15019
imp 15020 89
imp 15017 15021
all 15022
spec 2464 11134 5472
spec 15023 14887 15024
spec 15012 12533 15025
* 11134 17
= 15027 14887
spec 15000 17 5472
mp 15028 15029 5472
intro 15030
mp 15002 15026 15031
subst 14987 14988 14888 14997 15032
subst 14979 127 1 14980 15033
mp 14924 5472 15034
intro 15035
mp 14919 14972 15036
intro 15037
dne 15038
subst 14886 14888 14892 14918 15039
intro 15040
gen 15041
mp 14878 14881 15042
intro 15043
mp 14868 5472 15044
intro 15045
gen 15046
mp 14769 5472 15047
intro 15048
dne 15049
mp 14852 5472 15050
intro 15051
gen 15052
mp 14772 14841 15053
intro 15054
dne 15055
mp 14765 5472 15056
intro 15057
gen 15058
mp 14691 14750 15059
intro 15060
dne 15061
intro 15062
intro 15063
gen 15064
mp 14706 14746 15065
mp 14694 14698 15066
intro 15067
intro 15068
gen 15069
gen 15070
mp 2620 14687 15071
intro 15072
s 148
* 17 15074
+ 15075 5
* 112 15076
s 15077
= 15078 1
* 17 17
* 5 15080
* 1 15081
* 1 17
+ 15083 7767
+ 15082 15084
+ 51 15085
s 2532
* 15087 15074
= 1 15088
= 15088 1
+ 51 7767
+ 51 15083
* 15091 15092
+ 51 7769
+ 51 13738
* 15094 15095
= 15096 1
+ 15082 7767
+ 15092 15098
* 5 13742
+ 15100 7769
+ 15095 15101
= 15102 1
+ 15083 15098
+ 51 15104
+ 13738 15101
+ 51 15106
= 15107 356
+ 15100 1
+ 13738 15109
+ 13738 1
+ 15100 15111
= 15110 15112
+ 6370 8
+ 6370 1
+ 5 15115
= 15114 15116
all 15117
spec 34 15083 5472
spec 15118 15082 15119
spec 15113 7767 15120
refl 15105
law 15122
subst 15108 15104 15085 15121 15123
+ 15095 1
+ 51 15111
= 15125 15126
+ 13274 1
= 15128 14592
all 15129
spec 23 51 5472
spec 15130 15083 15131
spec 15127 15098 15132
subst 15103 15105 15086 15124 15133
* 51 15092
* 7767 15092
+ 15135 15136
* 51 15095
* 7769 15095
+ 15138 15139
= 15140 1
+ 15092 15136
+ 15095 15139
= 15143 15125
= 15139 1
+ 7767 15082
+ 7769 1
+ 1 7769
= 15147 15148
spec 15 7767 5472
spec 15149 15082 15150
* 7767 15083
+ 14056 15152
* 7769 51
* 7769 13738
+ 15154 15155
= 15156 1
+ 7767 15152
+ 7769 15155
= 15159 15147
= 15155 1
* 1 15080
* 5 15162
* 5 13741
* 17 15164
= 15165 1
* 64 15080
spec 14065 15080 14066
* 59 15080
* 69 13741
* 1 13741
= 15170 15171
= 70 15083
spec 66 5 5472
spec 15173 1 15174
refl 15169
law 15176
subst 15172 59 64 15175 15177
= 1 15170
spec 7793 1 7794
spec 84 15080 15180
subst 15179 15169 15163 15181 15177
subst 15166 15169 15167 15178 15182
subst 15166 15167 15082 15168 15183
* 17 15083
* 5 15185
* 112 13738
* 17 15187
= 15188 70
= 15187 1
* 15083 17
* 13738 1
* 5 2397
= 15192 15193
spec 85 17 13611
spec 15194 17 15195
* 70 17
* 148 112
= 15198 6878
spec 7823 1 7824
refl 15197
law 15201
subst 15199 70 15083 15200 15202
= 1 15198
spec 13995 1 13996
spec 7792 17 15205
subst 15204 15197 15185 15206 15202
subst 15190 15197 15191 15203 15207
subst 15190 15191 15162 15196 15208
refl 15186
law 15210
subst 15189 15185 15162 15209 15211
spec 7834 15083 7835
subst 15161 15186 15163 15212 15213
subst 15161 15163 15082 15184 15214
refl 15158
law 15216
subst 15160 15152 15082 15215 15217
+ 1 15155
= 15156 15219
spec 53 7767 5472
refl 15153
law 15222
subst 15220 14056 7767 15221 15223
subst 15157 15158 15146 15218 15224
* 7769 356
+ 15154 7832
= 15226 15227
* 13762 8
* 13762 5
+ 15230 13989
= 15229 15231
all 15232
spec 74 7767 5472
spec 15233 51 15234
spec 15228 15083 15235
subst 15145 15153 15146 15225 15236
subst 15145 15146 15098 15151 15237
refl 15142
law 15239
subst 15144 15136 15098 15238 15240
+ 1 15139
= 15140 15242
= 15138 1
* 51 51
* 51 15083
+ 15245 15246
* 51 13738
+ 15245 15248
= 15249 1
+ 51 15246
+ 51 15248
= 15252 356
spec 56 15083 5472
refl 15251
law 15255
subst 15253 15246 15083 15254 15256
+ 1 15248
= 15249 15258
spec 56 51 5472
refl 15247
law 15261
subst 15259 15245 51 15260 15262
subst 15250 15251 15092 15257 15263
* 51 356
+ 15245 55
= 15265 15266
spec 14561 51 14562
spec 15267 15083 15268
subst 15244 15247 15092 15264 15269
refl 15137
law 15271
subst 15243 15135 15092 15270 15272
subst 15141 15142 15099 15241 15273
* 15094 1
+ 55 7832
= 15275 15276
spec 13278 7767 13279
spec 15277 15092 15278
subst 15097 15137 15099 15274 15279
subst 15097 15099 15086 15134 15280
* 15091 2581
* 15094 15074
= 15283 15275
= 15074 1
+ 15083 51
+ 1 13738
= 15111 15287
spec 15 15083 5472
spec 15288 51 15289
s 15083
+ 13738 51
= 1 15292
= 15292 1
+ 15083 0
s 15295
+ 13738 0
s 15297
= 15298 193
add0 15083
law 15300
refl 15296
law 15302
subst 15299 15295 15083 15301 15303
addS 15083 0
law 15305
subst 15294 15296 15291 15304 15306
refl 15286
law 15308
subst 15293 15286 15291 15307 15309
= 15074 193
refl 2581
law 15312
subst 15311 70 15083 15200 15313
subst 15285 15291 15286 15310 15314
subst 15285 15286 15092 15290 15315
refl 15282
law 15317
subst 15284 2581 15092 15316 15318
* 1 15074
= 15088 15320
= 15087 1
+ 7767 51
spec 15149 51 15150
s 7767
+ 7769 51
= 1 15326
= 15326 1
+ 7767 0
s 15329
+ 7769 0
s 15331
= 15332 193
add0 7767
law 15334
refl 15330
law 15336
subst 15333 15329 7767 15335 15337
addS 7767 0
law 15339
subst 15328 15330 15325 15338 15340
refl 15323
law 15342
subst 15327 15323 15325 15341 15343
= 15087 193
refl 2586
law 15346
subst 15345 69 7767 7825 15347
subst 15322 15325 15323 15344 15348
subst 15322 15323 15091 15324 15349
refl 2587
law 15351
subst 15321 2586 15091 15350 15352
subst 15090 15282 15093 15319 15353
subst 15090 15093 15086 15281 15354
subst 15089 2587 15086 15355 15352
+ 15085 51
+ 13738 7769
+ 15100 15358
+ 15359 51
= 15360 1
+ 51 15084
+ 15082 15362
+ 15100 356
+ 51 15109
= 15364 15365
* 17 13765
+ 15367 8
+ 15367 1
+ 5 15369
= 15368 15370
all 15371
spec 34 15082 5472
spec 15372 51 15373
spec 15366 15084 15374
+ 15084 51
+ 15082 15376
+ 15358 51
+ 15100 15378
= 15379 15109
= 15378 1
+ 15083 15091
+ 13738 356
= 15383 15126
spec 15118 51 15119
spec 15384 7767 15385
+ 15083 15323
+ 13738 15326
= 15388 15111
refl 15387
law 15390
subst 15389 15323 15091 15324 15391
+ 15358 1
+ 13738 15147
= 15393 15394
+ 6370 5
+ 15396 1
= 15397 15114
all 15398
spec 23 15083 5472
spec 15399 7767 15400
spec 15395 51 15401
subst 15381 15387 15382 15392 15402
subst 15381 15382 15362 15386 15403
refl 15377
law 15405
subst 15380 15376 15362 15404 15406
+ 15359 1
+ 15100 15393
= 15408 15409
+ 15367 5
+ 15411 1
= 15412 15368
all 15413
spec 23 15082 5472
spec 15414 15084 15415
spec 15410 51 15416
subst 15361 15377 15363 15407 15417
subst 15361 15363 15086 15375 15418
s 15085
= 1 15360
+ 15085 0
s 15422
+ 15359 0
s 15424
= 15425 193
add0 15085
law 15427
refl 15423
law 15429
subst 15426 15422 15085 15428 15430
addS 15085 0
law 15432
subst 15361 15423 15420 15431 15433
refl 15357
law 15435
subst 15421 15357 15420 15434 15436
= 15078 193
= 15077 1
* 1 7767
+ 15440 5
+ 1 15441
* 17 15442
* 5 7769
+ 15444 17
+ 5 15445
* 112 15446
= 15447 1
* 17 15441
+ 70 15449
* 112 15445
+ 148 15451
= 15452 1
+ 15083 15449
+ 13738 15451
= 15455 15111
= 15451 1
* 17 15440
+ 15458 69
* 112 15444
+ 15460 2532
= 15461 1
+ 15082 69
+ 15100 2532
= 15464 15109
refl 15463
law 15466
subst 15465 69 7767 7825 15467
+ 1 2532
= 15461 15469
= 15460 1
* 17 7767
* 1 15472
* 5 14450
= 15474 59
= 14450 1
* 7767 17
spec 7834 17 7835
* 69 17
= 14456 6878
refl 15479
law 15481
subst 15480 69 7767 7825 15482
= 1 14456
* 2532 1
* 112 70
= 15485 15486
spec 13995 5 13996
spec 15487 17 15488
subst 15484 15479 15472 15489 15482
subst 15476 15479 15477 15483 15490
subst 15476 15477 15081 15478 15491
refl 15473
law 15493
subst 15475 15472 15081 15492 15494
* 15083 7767
spec 15194 7767 15195
* 70 7767
* 148 7769
= 15499 13740
refl 15498
law 15501
subst 15500 70 15083 15200 15502
= 1 15499
spec 7792 7767 15205
subst 15504 15498 15458 15505 15502
subst 15471 15498 15496 15503 15506
subst 15471 15496 15473 15497 15507
subst 15471 15473 15082 15495 15508
refl 15459
law 15510
subst 15470 15458 15082 15509 15511
subst 15462 15463 15098 15468 15512
+ 15444 1
* 112 15514
+ 15460 2397
= 15515 15516
spec 13962 15440 13963
spec 15517 5 15518
subst 15457 15459 15098 15513 15519
refl 15454
law 15521
subst 15456 15449 15098 15520 15522
+ 1 15451
= 15452 15524
refl 15450
law 15526
subst 15525 70 15083 15200 15527
subst 15453 15454 15104 15523 15528
spec 13962 1 13963
spec 13123 15441 15530
subst 15448 15450 15104 15529 15531
subst 15448 15104 15085 15121 15532
= 15077 2397
= 15076 1
+ 15441 1
+ 15445 5
= 15537 1
+ 15440 13
+ 15444 8
+ 5 15514
= 15540 15541
* 17 13762
+ 15543 8
+ 15543 1
+ 5 15545
= 15544 15546
all 15547
spec 34 15440 5472
spec 15548 1 15549
spec 15542 5 15550
+ 15440 8
+ 15444 18
= 15553 15514
refl 15552
law 15555
subst 15554 8 13 13322 15556
+ 15445 1
+ 15444 25
= 15558 15559
+ 15543 5
+ 15561 1
= 15562 15544
all 15563
spec 23 15440 5472
spec 15564 5 15565
spec 15560 1 15566
subst 15538 15552 15539 15557 15567
subst 15538 15539 15442 15551 15568
= 15076 13
= 15075 1
* 5 15092
* 17 15095
= 15573 1
+ 5 15440
spec 12438 15440 12439
* 5 15083
+ 13107 15577
* 17 13738
+ 13110 15579
= 15580 1
+ 5 15577
+ 17 15579
= 15583 25
= 15579 1
* 64 17
spec 14065 17 14066
* 59 17
* 69 112
= 15589 6878
refl 15588
law 15591
subst 15590 59 64 15175 15592
= 1 15589
spec 84 17 15180
subst 15594 15588 15577 15595 15592
subst 15585 15588 15586 15593 15596
subst 15585 15586 15440 15587 15597
refl 15582
law 15599
subst 15584 15577 15440 15598 15600
+ 1 15579
= 15580 15602
refl 15578
law 15604
subst 15603 13107 5 13133 15605
subst 15581 15582 15575 15601 15606
spec 13140 15083 13141
subst 15574 15578 15575 15607 15608
subst 15574 15575 15441 15576 15609
= 15075 70
refl 2582
law 15612
subst 15611 2581 15092 15316 15613
subst 15571 15572 15441 15610 15614
refl 2583
law 15616
subst 15570 2582 15441 15615 15617
subst 15535 15536 15442 15569 15618
refl 2584
law 15620
subst 15534 2583 15442 15619 15621
subst 15439 15443 15085 15533 15622
refl 2585
law 15624
subst 15438 2584 15085 15623 15625
subst 15079 15420 15357 15437 15626
subst 15079 15357 15086 15419 15627
subst 15079 15086 2587 15356 15628
gen 15629
gen 15630
gen 15631
mp 2591 15073 15632
intro 15633
* 10509 5
* 11134 1
s 15636
= 15635 15637
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
= 58 240
imp 15645 89
all 15646
spec 11941 193 5472
spec 2436 1 5472
mp 2436 15648 15649
imp 2723 186
imp 11788 15651
spec 14731 17 14732
spec 15652 112 15653
+ 193 5
= 15655 17
spec 2600 5 5472
+ 6 17
= 15658 1
+ 51 13
+ 168 5
= 1 15661
= 15661 1
+ 51 17
+ 15664 5
= 15665 1
+ 51 18
= 15667 356
refl 14592
law 15669
subst 15668 8 13 13322 15670
+ 15664 1
+ 51 25
= 15672 15673
spec 15130 5 15131
spec 15674 1 15675
subst 15666 14592 15660 15671 15676
= 15661 13
= 168 1
+ 5 51
spec 12438 51 12439
+ 17 51
= 1 15682
= 15682 1
+ 5 0
s 15685
+ 17 0
s 15687
= 15688 193
add0 5
law 15690
refl 15686
law 15692
subst 15689 15685 5 15691 15693
addS 5 0
law 15695
subst 15684 15686 6 15694 15696
refl 15680
law 15698
subst 15683 15680 6 15697 15699
subst 15679 15680 13274 15681 15700
refl 7
law 15702
subst 15678 6 13274 15701 15703
subst 15663 15128 15660 15677 15704
subst 15662 7 15660 15705 15703
+ 356 5
spec 15130 1 15131
spec 15129 5 15708
= 15658 42
= 6 1
+ 1 51
spec 15 1 5472
spec 14 51 15713
= 1 15680
= 15680 1
+ 1 0
s 15717
= 15686 193
add0 1
law 15720
refl 15718
law 15722
subst 15719 15717 1 15721 15723
addS 1 0
law 15725
subst 15716 15718 193 15724 15726
refl 15712
law 15728
subst 15715 15712 193 15727 15729
subst 15711 15712 356 15714 15730
refl 15655
law 15732
subst 15710 193 356 15731 15733
subst 15659 15707 15660 15709 15734
subst 15659 15660 7 15706 15735
subst 15659 7 17 5472 15736
mp 15656 15657 15737
intro 15738
mp 2602 15654 15739
mp 3142 15740 5472
mp 12460 15650 15741
* 12095 5
s 14998
= 15743 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
* 10509 1
* 10508 10508
* 10508 15753
s 15754
= 15752 15755
imp 15756 89
all 15757
= 356 10508
imp 15759 89
all 15760
imp 15761 89
spec 2530 2559 5472
spec 9463 240 9464
mp 9453 15764 9466
mp 11988 15765 5472
mp 15762 15763 15766
* 241 392
s 15768
* 15769 5
s 14983
= 15770 15771
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
* 238 17
* 238 12094
* 15779 15780
+ 15781 5
* 12095 15782
= 15783 15744
imp 15784 89
all 15785
imp 15786 89
* 261 10508
* 8941 15788
+ 15789 1
spec 15776 15790 5472
* 10509 15790
* 11134 15789
s 15793
= 15792 15794
spec 15785 15789 5472
= 15783 1
* 10509 15789
+ 15798 15752
* 12095 15781
+ 15800 15743
= 15801 1
+ 15798 15755
* 12094 12094
* 12094 15804
s 15805
+ 15800 15806
= 15807 1
* 2676 15789
s 15809
+ 15798 15810
* 11072 15781
s 15812
+ 15800 15813
= 15814 1
+ 10509 2676
* 15816 15789
s 15817
+ 12095 11072
* 15819 15781
s 15820
* 1 15781
s 15822
= 15821 15823
= 1 3453
= 3453 1
+ 261 168
* 15827 522
s 15828
+ 238 261
* 15830 600
s 15831
= 15832 1
+ 10508 2676
s 15834
= 1 15819
+ 12095 1
+ 12094 1
s 15838
= 15837 15839
spec 11 10508 5472
spec 15840 2676 15841
refl 15816
law 15843
subst 15836 15816 15835 15842 15844
= 15832 193
* 15830 1
+ 249 266
= 15847 15848
+ 241 5
* 15850 1
+ 9324 59
= 15851 15852
all 15853
spec 80 261 5472
spec 15854 168 15855
spec 15849 522 15856
refl 15829
law 15858
subst 15846 15828 15834 15857 15859
subst 15833 15835 15816 15845 15860
s 8468
= 3453 15862
+ 261 17
s 15864
= 1 15830
addS 261 17
law 15867
refl 15827
law 15869
subst 15866 15827 15865 15868 15870
= 241 193
+ 238 112
= 1 15873
refl 15864
law 15875
subst 15874 15864 127 5472 15876
refl 238
law 15878
subst 15872 127 15864 15877 15879
subst 13285 15865 15827 15871 15880
refl 11134
law 15882
subst 15863 238 15827 15881 15883
subst 15826 15829 15816 15861 15884
subst 15825 11134 15816 15885 15883
refl 15818
law 15887
subst 15824 15816 11134 15886 15888
+ 15798 15809
s 15890
+ 15800 15812
s 15892
= 15893 193
= 1 15820
* 15819 1
* 12095 1
* 11072 1
+ 15897 15898
= 15896 15899
+ 15769 5
* 15901 1
* 15769 1
+ 15903 59
= 15902 15904
all 15905
spec 80 10509 5472
spec 15906 2676 15907
spec 15900 15789 15908
refl 15817
law 15910
subst 15895 15817 15890 15909 15911
refl 15891
law 15913
subst 15894 15890 15817 15912 15914
addS 15798 15809
law 15916
subst 15815 15891 15818 15915 15917
subst 15815 15818 15794 15889 15918
+ 15800 193
= 15807 15920
= 1 15812
= 15812 1
* 168 8941
* 522 15788
* 15924 15925
* 600 15780
* 1 15927
= 15928 15805
* 261 15779
= 1 15930
= 15930 1
* 261 426
* 238 10263
= 15934 249
refl 15933
law 15936
subst 15935 426 522 5472 15937
+ 15444 13738
+ 7767 15939
+ 5 15940
= 1 15934
= 15934 1
+ 5 7767
* 13903 15944
* 13256 13744
= 15946 1
+ 15944 15939
+ 13744 1
+ 17 15147
= 15949 15950
spec 13014 7767 13015
spec 15951 15939 15952
* 51 15944
* 112 15944
+ 15954 15955
* 51 13744
* 127 13744
+ 15957 15958
= 15959 1
+ 15944 15955
+ 13744 15958
= 15962 15949
= 15958 1
+ 13738 15444
+ 1 6370
= 15115 15966
spec 15 13738 5472
spec 15967 15444 15968
* 112 7767
+ 148 15970
* 127 7769
+ 146 15972
= 15973 1
+ 13738 15970
+ 6370 15972
= 15976 15115
= 15972 1
* 5 2532
* 17 6872
= 15980 70
refl 15979
law 15982
subst 15981 2532 7769 14156 15983
* 13738 17
* 6370 1
* 17 2330
= 15986 15987
spec 7793 112 7794
spec 15988 17 15989
* 148 17
* 146 112
= 15992 6878
refl 15991
law 15994
subst 15993 148 13738 14491 15995
= 1 15992
* 146 1
* 127 70
= 15998 15999
spec 14466 5 14467
spec 16000 17 16001
subst 15997 15991 15970 16002 15995
subst 15978 15991 15985 15996 16003
subst 15978 15985 15979 15990 16004
subst 15978 15979 15444 15984 16005
refl 15975
law 16007
subst 15977 15970 15444 16006 16008
+ 1 15972
= 15973 16010
refl 15971
law 16012
subst 16011 148 13738 14491 16013
subst 15974 15975 15965 16009 16014
* 127 25
+ 146 2330
= 16016 16017
* 240 8
+ 7797 4231
= 16019 16020
all 16021
spec 74 112 5472
spec 16022 5 16023
spec 16018 7767 16024
subst 15964 15971 15965 16015 16025
subst 15964 15965 15939 15969 16026
refl 15961
law 16028
subst 15963 15955 15939 16027 16029
+ 1 15958
= 15959 16031
= 15957 1
* 51 7767
+ 357 16034
+ 9597 14536
= 16036 1
+ 5 16034
+ 17 14536
= 16039 25
spec 56 7767 5472
refl 16038
law 16042
subst 16040 16034 7767 16041 16043
+ 1 14536
= 16036 16045
refl 16035
law 16047
subst 16046 357 5 14550 16048
subst 16037 16038 15944 16044 16049
spec 14557 7767 14563
subst 16033 16035 15944 16050 16051
refl 15956
law 16053
subst 16032 15954 15944 16052 16054
subst 15960 15961 15948 16030 16055
spec 14658 15944 14659
subst 15947 15956 15948 16056 16057
subst 15947 15948 15941 15953 16058
* 13903 426
* 13256 10263
= 16061 14656
= 10263 1
* 15664 5
* 13903 17
= 16065 1
+ 357 69
+ 9597 2532
= 16068 1
+ 5 69
+ 17 2532
= 16071 25
refl 16070
law 16073
subst 16072 69 7767 7825 16074
= 16068 15469
refl 16067
law 16077
subst 16076 357 5 14550 16078
subst 16069 16070 15944 16075 16079
= 14637 14640
spec 13278 17 13279
spec 16081 5 16082
subst 16066 16067 15944 16080 16083
= 10263 15083
= 261 1
spec 11603 51 11604
= 1 14110
= 14110 1
= 14115 193
add0 17
law 16091
refl 15688
law 16093
subst 16090 15687 17 16092 16094
addS 17 0
law 16096
subst 16089 15688 168 16095 16097
refl 15682
law 16099
subst 16088 15682 168 16098 16100
subst 16086 15682 15664 16087 16101
refl 426
law 16103
subst 16085 168 15664 16102 16104
subst 16063 16064 15944 16084 16105
refl 16060
law 16107
subst 16062 426 15944 16106 16108
* 1 10263
= 15934 16110
subst 16111 261 13903 14128 15937
subst 15943 16060 15945 16109 16112
subst 15943 15945 15941 16059 16113
subst 15942 15933 15941 16114 15937
+ 5 13738
* 15664 16116
+ 17 6370
* 13903 16118
= 16119 1
+ 7767 15444
+ 16116 16121
+ 7769 15543
+ 16118 16123
= 16124 1
+ 13738 16121
+ 5 16126
+ 6370 16123
+ 17 16128
= 16129 25
= 16128 1
+ 7767 15965
+ 6370 15543
+ 7769 16133
= 16134 15147
refl 16132
law 16136
subst 16135 15965 15939 15969 16137
+ 6370 15147
+ 7769 15115
= 16139 16140
+ 6380 8
+ 6380 1
+ 5 16143
= 16142 16144
all 16145
spec 34 13738 5472
spec 16146 7767 16147
spec 16141 15444 16148
subst 16131 16132 15940 16138 16149
refl 16127
law 16151
subst 16130 16126 15940 16150 16152
+ 16118 1
+ 17 15115
= 16154 16155
spec 13014 13738 13015
spec 16156 16121 16157
subst 16125 16127 15941 16153 16158
* 51 16116
* 17 16116
+ 16160 16161
* 51 16118
* 112 16118
+ 16163 16164
= 16165 1
+ 16116 16161
+ 16118 16164
= 16168 16154
= 16164 1
+ 69 15579
* 112 6370
+ 2532 16172
= 16173 1
+ 7767 15579
+ 7769 16172
= 16176 15147
= 16172 1
* 7767 112
spec 7834 112 7835
* 2532 127
= 16181 13606
refl 15589
law 16183
subst 16182 69 7767 7825 16184
= 1 16181
spec 15487 112 15488
subst 16186 15589 15579 16187 16184
subst 16178 15589 16179 16185 16188
subst 16178 16179 15444 16180 16189
refl 16175
law 16191
subst 16177 15579 15444 16190 16192
+ 1 16172
= 16173 16194
refl 16171
law 16196
subst 16195 69 7767 7825 16197
subst 16174 16175 16121 16193 16198
* 112 25
+ 2532 2397
= 16200 16201
spec 13962 5 13963
spec 16202 13738 16203
subst 16170 16171 16121 16199 16204
refl 16167
law 16206
subst 16169 16161 16121 16205 16207
+ 1 16164
= 16165 16209
= 16163 1
+ 357 15248
* 51 6370
+ 9597 16213
= 16214 1
+ 5 15248
+ 17 16213
= 16217 25
spec 56 13738 5472
refl 16216
law 16220
subst 16218 15248 13738 16219 16221
+ 1 16213
= 16214 16223
refl 16212
law 16225
subst 16224 357 5 14550 16226
subst 16215 16216 16116 16222 16227
spec 14557 13738 14563
subst 16211 16212 16116 16228 16229
refl 16162
law 16231
subst 16210 16160 16116 16230 16232
subst 16166 16167 16122 16208 16233
spec 16081 16116 16082
subst 16120 16162 16122 16234 16235
subst 16120 16122 15941 16159 16236
* 15664 8941
* 13903 15779
= 16239 14637
= 15779 1
* 13903 5
* 13256 17
= 16243 1
+ 357 148
+ 9597 146
= 16246 1
+ 5 148
+ 17 146
= 16249 25
refl 16248
law 16251
subst 16250 148 13738 14491 16252
+ 1 146
= 16246 16254
refl 16245
law 16256
subst 16255 357 5 14550 16257
subst 16247 16248 16116 16253 16258
spec 14658 5 14659
subst 16244 16245 16116 16259 16260
= 15779 15083
refl 8941
law 16263
subst 16262 261 13903 14128 16264
subst 16241 16242 16116 16261 16265
refl 16238
law 16267
subst 16240 8941 16116 16266 16268
* 1 15779
= 15930 16270
refl 15924
law 16272
subst 16271 168 15664 16102 16273
subst 15932 16238 16117 16269 16274
subst 15932 16117 15941 16237 16275
subst 15932 15941 15933 16115 16276
subst 15932 15933 10508 15938 16277
subst 15931 15924 10508 16278 16273
* 12094 1
= 16280 15805
= 1 15927
= 15927 1
* 522 261
* 16284 10508
* 600 238
* 16286 12094
* 1 12094
= 16287 16288
spec 8482 261 8483
refl 16285
law 16291
subst 16289 16284 10508 16290 16292
= 1 16287
* 16286 1
* 600 249
= 16295 16296
spec 8513 261 8514
spec 16297 10508 16298
subst 16294 16285 15925 16299 16292
subst 16283 16285 15753 16293 16300
refl 15925
law 16302
subst 16282 15925 15753 16301 16303
refl 15754
law 16305
subst 16281 15753 15925 16304 16306
subst 15929 10508 15924 16279 16307
* 15779 1
* 11072 16309
* 15930 5796
= 16310 16311
* 11118 59
* 392 1
* 246 16314
= 16313 16315
all 16316
* 9336 59
* 2338 70
= 16318 16319
all 16320
all 16321
spec 2538 168 5472
spec 16322 522 16323
spec 16317 8941 16324
spec 16312 15788 16325
subst 15923 15926 15754 16308 16326
refl 15809
law 16328
subst 15922 15809 15754 16327 16329
refl 15803
law 16331
subst 15921 15754 15809 16330 16332
subst 15808 15811 15794 15919 16333
+ 15800 1
= 15801 16335
refl 15799
law 16337
subst 16336 15752 15755 5472 16338
subst 15802 15803 15794 16334 16339
+ 15781 1
* 12095 16341
+ 15800 15897
= 16342 16343
* 15769 8
+ 15770 15903
= 16345 16346
all 16347
spec 74 10509 5472
spec 16348 15789 16349
spec 16344 1 16350
subst 15797 15799 15794 16340 16351
mp 15795 15796 16352
intro 16353
mp 15787 15791 16354
intro 16355
mp 15778 5472 16356
intro 16357
gen 16358
mp 15758 15767 16359
intro 16360
dne 16361
mp 15751 5472 16362
intro 16363
gen 16364
mp 15647 15742 16365
intro 16366
dne 16367
mp 15644 5472 16368
intro 16369
gen 16370
mp 233 5472 16371
intro 16372
dne 16373
intro 16374
intro 16375
intro 16376
intro 16377
gen 16378
gen 16379
gen 16380
gen 16381
mp 2580 15634 16382
intro 16383
* 6872 69
= 16385 1
* 112 83
* 112 69
* 127 16388
= 16389 1
* 112 14064
* 146 148
= 1 16392
spec 16000 70 16001
refl 2534
law 16395
subst 16393 2534 16391 16394 16396
= 16389 2330
= 16388 1
* 17 148
= 1 16400
= 16400 1
= 16400 70
refl 14064
law 16404
subst 16403 70 15083 15200 16405
subst 16402 15577 15440 15598 16406
subst 16401 14064 15440 16407 16405
* 17 64
= 15970 1
* 1 69
= 15979 59
refl 16411
law 16413
subst 16412 69 7767 7825 16414
* 15083 5
spec 15194 5 15195
* 70 5
= 15991 15083
refl 16418
law 16420
subst 16419 70 15083 15200 16421
= 1 15991
spec 7792 5 15205
subst 16423 16418 16409 16424 16421
subst 16410 16418 16416 16422 16425
subst 16410 16416 16411 16417 16426
subst 16410 16411 15440 16415 16427
= 16388 2397
refl 83
law 16430
subst 16429 59 64 15175 16431
subst 16399 16409 15440 16428 16432
subst 16399 15440 14064 16408 16433
refl 16387
law 16435
subst 16398 83 14064 16434 16436
subst 16390 16391 2534 16397 16437
spec 14465 59 14468
subst 16386 16387 2534 16438 16439
gen 16440
gen 16441
gen 16442
gen 16443
mp 2539 16384 16444
intro 16445
spec 2521 1 5472
mp 2445 16447 5472
* 17 15080
s 16449
= 2945 16450
imp 16451 89
all 16452
imp 16453 89
s 59
* 6 16455
= 16456 2525
spec 16452 16455 5472
s 64
* 193 16459
* 1 1
* 1 16461
s 16462
= 16460 16463
subst 6382 5 193 5472 6621
* 6 5
s 16466
* 10753 16467
= 16468 1
+ 16461 16462
+ 16461 16470
+ 16461 16471
+ 1 16472
+ 1 16473
+ 1 16474
+ 51 16475
+ 51 16476
* 193 193
* 193 16478
s 16479
* 6 6
* 6 16481
s 16482
= 1 16483
= 16483 1
+ 16476 51
+ 2523 2524
+ 2523 16487
+ 2523 16488
+ 5 16489
+ 5 16490
+ 5 16491
+ 51 16492
+ 16493 51
= 16494 1
+ 16475 51
+ 51 16496
+ 16492 51
+ 51 16498
= 16499 356
= 16498 1
+ 51 16474
+ 1 16502
spec 14593 16474 14595
+ 16474 51
+ 1 16505
+ 16491 51
+ 5 16507
= 16508 8
= 16507 1
+ 51 16473
+ 1 16511
spec 14593 16473 14595
+ 16473 51
+ 1 16514
+ 16490 51
+ 5 16516
= 16517 8
= 16516 1
+ 51 16472
+ 1 16520
spec 14593 16472 14595
+ 16472 51
+ 1 16523
+ 16489 51
+ 5 16525
= 16526 8
= 16525 1
+ 51 16471
+ 16461 16529
+ 2523 356
+ 2523 1
+ 51 16532
= 16531 16533
+ 15080 8
+ 15080 1
+ 5 16536
= 16535 16537
all 16538
spec 34 16461 5472
spec 16539 51 16540
spec 16534 16471 16541
+ 16471 51
+ 16461 16543
+ 16488 51
+ 2523 16545
= 16546 16532
= 16545 1
+ 51 16470
+ 16461 16549
spec 16534 16470 16541
+ 16470 51
+ 16461 16552
+ 16487 51
+ 2523 16554
= 16555 16532
= 16554 1
+ 51 16462
+ 16461 16558
spec 16534 16462 16541
+ 16462 51
+ 16461 16561
+ 2524 51
+ 2523 16563
= 16564 16532
+ 2524 1
+ 1 2524
= 16566 16567
spec 15 16462 5472
spec 16568 51 16569
refl 16562
law 16571
subst 16565 16561 16558 16570 16572
+ 16487 1
+ 2523 16566
= 16574 16575
+ 15080 5
+ 16577 1
= 16578 16535
all 16579
spec 23 16461 5472
spec 16580 16462 16581
spec 16576 51 16582
subst 16557 16562 16559 16573 16583
subst 16557 16559 16549 16560 16584
refl 16553
law 16586
subst 16556 16552 16549 16585 16587
+ 16488 1
+ 2523 16574
= 16589 16590
spec 16580 16470 16581
spec 16591 51 16592
subst 16548 16553 16550 16588 16593
subst 16548 16550 16529 16551 16594
refl 16544
law 16596
subst 16547 16543 16529 16595 16597
+ 16489 1
+ 2523 16589
= 16599 16600
spec 16580 16471 16581
spec 16601 51 16602
subst 16528 16544 16530 16598 16603
subst 16528 16530 16520 16542 16604
refl 16524
law 16606
subst 16527 16523 16520 16605 16607
+ 16490 1
+ 5 16599
= 16609 16610
spec 22 16472 13056
spec 16611 51 16612
subst 16519 16524 16521 16608 16613
subst 16519 16521 16511 16522 16614
refl 16515
law 16616
subst 16518 16514 16511 16615 16617
+ 16491 1
+ 5 16609
= 16619 16620
spec 22 16473 13056
spec 16621 51 16622
subst 16510 16515 16512 16618 16623
subst 16510 16512 16502 16513 16624
refl 16506
law 16626
subst 16509 16505 16502 16625 16627
+ 16492 1
+ 5 16619
= 16629 16630
spec 22 16474 13056
spec 16631 51 16632
subst 16501 16506 16503 16628 16633
subst 16501 16503 16476 16504 16634
refl 16497
law 16636
subst 16500 16496 16476 16635 16637
+ 16493 1
+ 51 16629
= 16639 16640
spec 15130 16475 15131
spec 16641 51 16642
subst 16495 16497 16477 16638 16643
s 16476
= 1 16494
+ 16476 0
s 16647
+ 16493 0
s 16649
= 16650 193
add0 16476
law 16652
refl 16648
law 16654
subst 16651 16647 16476 16653 16655
addS 16476 0
law 16657
subst 16495 16648 16645 16656 16658
refl 16486
law 16660
subst 16646 16486 16645 16659 16661
= 16483 193
= 16482 1
+ 1 16461
+ 1 16665
+ 51 16666
* 356 16667
+ 5 2523
+ 5 16669
+ 51 16670
* 13274 16671
= 16672 1
+ 1 16471
+ 16667 16674
+ 5 16488
+ 16671 16676
= 16677 1
+ 16666 16674
+ 51 16679
+ 16670 16676
+ 51 16681
= 16682 356
= 16681 1
+ 16665 16674
+ 1 16685
+ 16669 16676
+ 5 16687
= 16688 8
= 16687 1
+ 16461 16674
+ 1 16691
+ 2523 16676
+ 5 16693
= 16694 8
+ 2523 8
+ 5 16532
= 16696 16697
spec 16539 1 16540
spec 16698 16471 16699
refl 16692
law 16701
subst 16695 16691 16473 16700 16702
+ 16669 1
= 16704 16697
spec 22 16461 13056
spec 16705 16674 16706
subst 16690 16692 16474 16703 16707
refl 16686
law 16709
subst 16689 16685 16474 16708 16710
+ 16670 1
+ 5 16704
= 16712 16713
spec 22 16665 13056
spec 16714 16674 16715
subst 16684 16686 16475 16711 16716
refl 16680
law 16718
subst 16683 16679 16475 16717 16719
+ 16671 1
+ 51 16712
= 16721 16722
spec 15130 16666 15131
spec 16723 16674 16724
subst 16678 16680 16476 16720 16725
* 51 16667
* 1 16667
+ 16727 16728
* 51 16671
* 5 16671
+ 16730 16731
= 16732 1
+ 16667 16728
+ 16671 16731
= 16735 16721
= 16731 1
* 1 16666
+ 52 16738
* 5 16670
+ 13107 16740
= 16741 1
+ 1 16738
+ 5 16740
= 16744 8
= 16740 1
* 1 16665
+ 16461 16747
* 5 16669
+ 2523 16749
= 16750 16532
* 5 8
+ 2523 59
= 16752 16753
spec 73 1 13161
spec 16754 16461 16755
refl 16748
law 16757
subst 16751 16747 16470 16756 16758
spec 16754 16665 16755
subst 16746 16748 16471 16759 16760
refl 16743
law 16762
subst 16745 16738 16471 16761 16763
+ 1 16740
= 16741 16765
refl 16739
law 16767
subst 16766 52 1 13169 16768
subst 16742 16743 16674 16764 16769
spec 13176 16666 13177
subst 16737 16739 16674 16770 16771
refl 16734
law 16773
subst 16736 16728 16674 16772 16774
+ 1 16731
= 16732 16776
= 16730 1
* 51 16666
+ 15245 16779
* 51 16670
+ 15245 16781
= 16782 1
+ 51 16779
+ 51 16781
= 16785 356
= 16781 1
* 51 16665
+ 55 16788
* 51 16669
+ 357 16790
= 16791 1
+ 1 16788
+ 5 16790
= 16794 8
= 16790 1
* 51 16461
+ 55 16797
* 51 2523
+ 357 16799
= 16800 1
+ 1 16797
+ 5 16799
= 16803 8
spec 56 16461 5472
refl 16802
law 16806
subst 16804 16797 16461 16805 16807
+ 1 16799
= 16800 16809
refl 16798
law 16811
subst 16810 55 1 13669 16812
subst 16801 16802 16665 16808 16813
spec 14561 1 14562
spec 14560 16461 16815
subst 16796 16798 16665 16814 16816
refl 16793
law 16818
subst 16795 16788 16665 16817 16819
+ 1 16790
= 16791 16821
refl 16789
law 16823
subst 16822 55 1 13669 16824
subst 16792 16793 16666 16820 16825
spec 14560 16665 16815
subst 16787 16789 16666 16826 16827
refl 16784
law 16829
subst 16786 16779 16666 16828 16830
+ 1 16781
= 16782 16832
refl 16780
law 16834
subst 16833 15245 51 15260 16835
subst 16783 16784 16667 16831 16836
spec 15267 16666 15268
subst 16778 16780 16667 16837 16838
refl 16729
law 16840
subst 16777 16727 16667 16839 16841
subst 16733 16734 16675 16775 16842
spec 13278 1 13279
spec 13277 16667 16844
subst 16673 16729 16675 16843 16845
subst 16673 16675 16476 16726 16846
* 356 16478
* 13274 16481
= 16849 13275
= 16481 1
* 356 356
* 13274 13274
= 16853 1
+ 356 16665
spec 15129 16665 15708
* 1 356
+ 15265 16857
* 51 13274
* 5 13274
+ 16859 16860
= 16861 1
+ 356 16857
+ 13274 16860
= 16864 15128
= 16860 1
+ 52 16461
+ 13107 2523
+ 1 2523
= 16868 16869
refl 16867
law 16871
subst 16870 52 1 13169 16872
spec 13176 1 13177
subst 16866 16867 16665 16873 16874
refl 16863
law 16876
subst 16865 16857 16665 16875 16877
+ 1 16860
= 16861 16879
= 16859 1
+ 15245 357
= 16882 1
+ 51 55
+ 51 357
= 16885 356
refl 16884
law 16887
subst 16886 55 1 13669 16888
+ 1 357
= 16882 16890
refl 15266
law 16892
subst 16891 15245 51 15260 16893
subst 16883 16884 356 16889 16894
spec 15267 1 15268
subst 16881 15266 356 16895 16896
refl 16858
law 16898
subst 16880 15265 356 16897 16899
subst 16862 16863 16855 16878 16900
spec 13277 356 16844
subst 16854 16858 16855 16901 16902
subst 16854 16855 16667 16856 16903
* 356 193
* 13274 6
= 16906 13275
refl 16905
law 16908
subst 16907 193 356 15731 16909
* 1 6
= 16481 16911
refl 16478
law 16913
subst 16912 193 356 15731 16914
subst 16851 16905 16852 16910 16915
subst 16851 16852 16667 16904 16916
refl 16848
law 16918
subst 16850 16478 16667 16917 16919
* 1 16481
= 16482 16921
refl 16479
law 16923
subst 16922 193 356 15731 16924
subst 16664 16848 16668 16920 16925
subst 16664 16668 16476 16847 16926
refl 16480
law 16928
subst 16663 16479 16476 16927 16929
subst 16485 16645 16486 16662 16930
subst 16485 16486 16477 16644 16931
subst 16484 16480 16477 16932 16929
+ 51 356
+ 51 16665
* 16934 16935
+ 51 13274
+ 51 16669
* 16937 16938
= 16939 1
+ 1 16674
+ 51 16941
+ 16935 16942
+ 5 16676
+ 51 16944
+ 16938 16945
= 16946 1
+ 16665 16942
+ 51 16948
+ 16669 16945
+ 51 16950
= 16951 356
= 16950 1
+ 16461 16942
+ 1 16954
+ 2523 16945
+ 5 16956
= 16957 8
= 16956 1
+ 16461 16941
+ 51 16960
+ 2523 16944
+ 51 16962
= 16963 356
= 16962 1
spec 16698 16674 16699
subst 16965 16692 16474 16703 16966
refl 16961
law 16968
subst 16964 16960 16474 16967 16969
spec 16534 16941 16541
subst 16959 16961 16502 16970 16971
refl 16955
law 16973
subst 16958 16954 16502 16972 16974
spec 16705 16942 16706
subst 16953 16955 16503 16975 16976
subst 16953 16503 16476 16504 16977
refl 16949
law 16979
subst 16952 16948 16476 16978 16980
+ 16938 1
+ 51 16704
= 16982 16983
spec 15130 16665 15131
spec 16984 16942 16985
subst 16947 16949 16477 16981 16986
* 51 16935
* 356 16935
+ 16988 16989
* 51 16938
* 13274 16938
+ 16991 16992
= 16993 1
+ 16935 16989
+ 16938 16992
= 16996 16982
= 16992 1
+ 1 16470
+ 16935 16999
+ 5 16487
+ 16938 17001
= 17002 1
+ 16665 16999
+ 51 17004
+ 16669 17001
+ 51 17006
= 17007 356
= 17006 1
+ 16461 16999
+ 1 17010
+ 2523 17001
+ 5 17012
= 17013 8
spec 16698 16470 16699
refl 17011
law 17016
subst 17014 17010 16674 17015 17017
spec 16705 16999 16706
subst 17009 17011 16941 17018 17019
refl 17005
law 17021
subst 17008 17004 16941 17020 17022
spec 16984 16999 16985
subst 17003 17005 16942 17023 17024
* 1 16935
+ 16988 17026
* 5 16938
+ 16991 17028
= 17029 1
+ 16935 17026
+ 16938 17028
= 17032 16982
= 17028 1
+ 52 16747
+ 13107 16749
= 17036 1
+ 1 16747
+ 5 16749
= 17039 8
refl 17038
law 17041
subst 17040 16747 16470 16756 17042
+ 1 16749
= 17036 17044
refl 17035
law 17046
subst 17045 52 1 13169 17047
subst 17037 17038 16999 17043 17048
spec 13176 16665 13177
subst 17034 17035 16999 17049 17050
refl 17031
law 17052
subst 17033 17026 16999 17051 17053
+ 1 17028
= 17029 17055
= 16991 1
+ 15245 16788
+ 15245 16790
= 17059 1
+ 51 16788
+ 51 16790
= 17062 356
refl 17061
law 17064
subst 17063 16788 16665 16817 17065
= 17059 16821
refl 17058
law 17068
subst 17067 15245 51 15260 17069
subst 17060 17061 16935 17066 17070
spec 15267 16665 15268
subst 17057 17058 16935 17071 17072
refl 17027
law 17074
subst 17056 16988 16935 17073 17075
subst 17030 17031 17000 17054 17076
spec 13277 16935 16844
subst 16998 17027 17000 17077 17078
subst 16998 17000 16942 17025 17079
refl 16995
law 17081
subst 16997 16989 16942 17080 17082
+ 1 16992
= 16993 17084
refl 16990
law 17086
subst 17085 16988 16935 17073 17087
subst 16994 16995 16943 17083 17088
* 16937 1
+ 55 13275
= 17090 17091
spec 13278 356 13279
spec 17092 16935 17093
subst 16940 16990 16943 17089 17094
subst 16940 16943 16477 16987 17095
* 193 1
s 17097
* 16934 17098
* 16937 16467
= 17100 17090
= 16467 1
+ 16665 51
+ 16669 51
= 17104 1
+ 51 16461
+ 1 17106
spec 14593 16461 14595
+ 16461 51
+ 1 17109
+ 2523 51
+ 5 17111
= 17112 8
= 16532 16869
spec 15 16461 5472
spec 17114 51 17115
refl 17110
law 17117
subst 17113 17109 17106 17116 17118
spec 16705 51 16706
subst 17105 17110 17107 17119 17120
subst 17105 17107 16935 17108 17121
s 16665
= 1 17104
+ 16665 0
s 17125
+ 16669 0
s 17127
= 17128 193
add0 16665
law 17130
refl 17126
law 17132
subst 17129 17125 16665 17131 17133
addS 16665 0
law 17135
subst 17105 17126 17123 17134 17136
refl 17103
law 17138
subst 17124 17103 17123 17137 17139
= 16467 193
= 16466 1
* 356 1
* 13274 5
= 17144 1
+ 55 16461
+ 357 2523
= 17147 16869
refl 17146
law 17149
subst 17148 55 1 13669 17150
spec 13277 1 16844
subst 17145 17146 16665 17151 17152
= 16466 64
refl 17097
law 17155
subst 17154 193 356 15731 17156
subst 17142 17143 16665 17153 17157
refl 17098
law 17159
subst 17141 17097 16665 17158 17160
subst 17102 17123 17103 17140 17161
subst 17102 17103 16935 17122 17162
refl 17099
law 17164
subst 17101 17098 16935 17163 17165
* 1 16467
= 16468 17167
s 193
= 10753 1
+ 356 51
+ 13274 51
= 17172 1
+ 51 15712
+ 51 15680
= 17175 356
refl 17174
law 17177
subst 17176 15712 356 15714 17178
spec 15129 51 15708
subst 17173 17174 16934 17179 17180
s 356
= 1 17172
+ 356 0
s 17184
+ 13274 0
s 17186
= 17187 193
add0 356
law 17189
refl 17185
law 17191
subst 17188 17184 356 17190 17192
addS 356 0
law 17194
subst 17173 17185 17182 17193 17195
refl 17171
law 17197
subst 17183 17171 17182 17196 17198
= 10753 193
refl 17169
law 17201
subst 17200 193 356 15731 17202
subst 17170 17182 17171 17199 17203
subst 17170 17171 16934 17181 17204
* 17169 17098
refl 17206
law 17207
subst 17168 17169 16934 17205 17208
subst 16469 17099 16936 17166 17209
subst 16469 16936 16477 17096 17210
subst 16469 16477 16480 16933 17211
subst 16464 193 5 16465 17212
mp 16457 16458 17213
intro 17214
mp 16454 5472 17215
intro 17216
gen 17217
mp 196 16448 17218
intro 17219
dne 17220
intro 17221
gen 17222
mp 2531 16446 17223
intro 17224
spec 198 1 5472
spec 7666 1 7667
mp 2445 17227 5472
subst 6624 1 0 5472 6724
mp 7664 17228 17229
intro 17230
mp 192 17226 17231
intro 17232
gen 17233
mp 2522 17225 17234
intro 17235
imp 316 89
all 17237
+ 2634 5
= 17239 17
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 340 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
* 193 5
spec 2508 17250 5472
spec 17249 17 17251
imp 348 89
all 17253
imp 17254 89
spec 17253 1 5472
= 17239 240
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 340 17261
imp 17262 89
imp 17263 348
* 2560 1
+ 17265 5
= 17266 522
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 10228 17271
imp 17272 89
imp 17273 10237
all 17274
= 309 600
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 298 17280
imp 17281 89
= 600 300
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
imp 298 17287
imp 17288 89
imp 17282 17289
all 17290
all 17291
spec 2513 112 5472
spec 17292 17 17293
spec 17275 5 17294
spec 17264 1 17295
mp 316 17296 5472
mp 307 17256 17297
intro 17298
mp 17255 5472 17299
intro 17300
gen 17301
mp 17238 17252 17302
intro 17303
dne 17304
gen 17305
gen 17306
gen 17307
mp 2520 17236 17308
intro 17309
mp 298 5472 5472
intro 17311
intro 17312
mp 315 5472 17313
intro 17314
dne 17315
mp 298 5472 17316
mp 313 5472 5472
intro 17318
intro 17319
mp 315 5472 17320
intro 17321
dne 17322
spec 331 1 5472
+ 12519 17
= 17325 42
= 2634 328
spec 66 294 5472
spec 17327 1 17328
refl 309
law 17330
subst 17326 308 299 17329 17331
= 1 17325
subst 17333 309 127 5472 17331
subst 6892 309 300 17332 17334
mp 301 17324 17335
intro 17336
mp 333 5472 17337
intro 17338
gen 17339
mp 312 17323 17340
intro 17341
dne 17342
mp 304 17317 17343
intro 17344
intro 17345
gen 17346
gen 17347
gen 17348
gen 17349
mp 2514 17310 17350
intro 17351
= 279 168
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 278 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 2507 17362
all 17363
= 7 168
imp 17365 89
all 17366
imp 17367 89
+ 2945 5
= 17369 0
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 17368 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
ind 2507
+ 58 0
= 17381 0
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 2436 17386
imp 17387 89
spec 17377 0 5472
mp 2436 5472 15649
* 193 0
+ 17391 0
= 17392 0
spec 17383 0 5472
* 6 0
+ 17395 0
= 17396 1
mul0 193
law 17398
add0 17391
law 17400
subst 17397 17391 0 17399 17401
mp 17393 17394 17402
intro 17403
mp 17385 17390 17404
intro 17405
mp 17388 17389 17406
intro 17407
mp 17379 17380 17408
+ 249 5
= 17410 261
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 14754 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
mp 2501 5472 5472
intro 17421
intro 17422
mp 2503 5472 17423
intro 17424
dne 17425
+ 9324 5
= 17427 238
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 1082 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
= 6 261
imp 17438 89
= 10451 238
imp 17440 89
all 17441
imp 17442 89
+ 249 168
= 17444 261
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
spec 17435 6 5472
imp 15679 89
= 10456 5
imp 17454 89
all 17455
imp 17456 89
imp 17453 17457
imp 9708 17458
spec 210 6 5472
spec 17459 261 17460
mp 11809 17461 5472
mp 17439 17462 5472
mp 17443 5472 17463
+ 266 6
= 17465 168
spec 17446 1 5472
+ 246 168
= 17468 1
s 279
+ 246 17
s 17471
= 17472 193
refl 17470
law 17474
subst 17473 279 17 5472 17475
addS 266 5
law 17477
subst 17469 17470 168 17476 17478
mp 17466 17467 17479
intro 17480
mp 17448 17464 17481
intro 17482
mp 17451 17452 17483
intro 17484
mp 17437 5472 17485
intro 17486
+ 249 0
= 17488 261
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 9457 17493
imp 17494 89
spec 17435 0 5472
spec 2436 112 5472
mp 9457 5472 17497
* 261 193
+ 17499 0
= 17500 168
spec 17490 193 5472
* 238 6
+ 17503 0
= 17504 1
+ 266 261
+ 246 238
= 17507 1
+ 64 1
+ 64 168
= 17509 17510
= 1 238
= 1 168
refl 6
law 17514
subst 17513 6 261 5472 17515
refl 261
law 17517
subst 17512 261 6 17516 17518
+ 58 6
refl 17520
law 17521
subst 17511 6 261 17519 17522
subst 17508 17465 168 17479 17523
mulS 261 1
law 17525
add0 17499
law 17527
subst 17505 17499 17506 17526 17528
subst 17505 17506 168 17524 17529
mp 17501 17502 17530
intro 17531
mp 17492 17498 17532
intro 17533
mp 17495 17496 17534
intro 17535
mp 17437 5472 17536
intro 17537
mp 17439 17487 17538
intro 17539
dne 17540
mp 17437 5472 17541
intro 17542
gen 17543
mp 2500 17426 17544
intro 17545
dne 17546
intro 17547
mp 278 5472 5472
intro 17549
intro 17550
mp 2503 5472 17551
intro 17552
dne 17553
mp 278 17548 17554
mp 17420 5472 17555
intro 17556
gen 17557
mp 2506 5472 17558
intro 17559
dne 17560
intro 17561
gen 17562
mp 17364 17409 17563
gen 17564
mp 2509 17352 17565
intro 17566
= 8 261
imp 17568 89
all 17569
imp 17570 89
imp 17571 2483
imp 2445 17572
all 17573
imp 17574 2487
imp 17575 89
imp 17576 89
imp 2445 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 2495 17582
all 17583
imp 216 89
all 17585
imp 17586 89
imp 17587 2483
imp 2445 17588
all 17589
imp 17590 200
imp 17591 89
imp 17592 89
imp 2445 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
ind 2495
= 59 168
imp 17600 89
all 17601
imp 17602 89
imp 17587 17603
imp 2445 17604
all 17605
imp 102 89
imp 17606 17607
imp 17608 89
imp 17609 89
imp 2436 17610
imp 17611 89
spec 17596 193 5472
= 356 0
imp 17614 89
all 17615
imp 17616 89
spec 181 0 5472
imp 108 2445
imp 2441 17619
all 17620
spec 125 51 5472
spec 17621 1 17622
spec 17620 0 17623
mp 2445 17624 5472
mp 17587 17625 5472
mp 17617 17618 17626
intro 17627
dne 17628
intro 17629
intro 17630
gen 17631
mp 17606 5472 17632
mp 102 17633 12407
intro 17634
mp 17609 17390 17635
intro 17636
mp 17612 17613 17637
intro 17638
mp 17598 17599 17639
= 8 238
imp 17641 89
all 17642
imp 17643 89
imp 17644 2483
imp 2445 17645
all 17646
imp 2723 89
imp 17647 17648
imp 17649 89
imp 17650 89
imp 2445 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
* 5 168
= 356 17657
imp 17658 89
all 17659
imp 17660 89
* 17 261
= 59 17662
imp 17663 89
all 17664
imp 17665 89
imp 17571 17666
imp 2445 17667
all 17668
= 113 17657
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17669 17674
imp 17675 89
imp 17676 89
imp 17661 17677
imp 17678 89
spec 17654 16911 5472
= 356 168
imp 17681 89
all 17682
imp 17683 89
spec 2452 1 5472
spec 2451 6 17685
mp 2445 17686 5472
spec 2436 5 5472
mp 17684 17687 17688
mp 17661 5472 17689
imp 17513 89
= 70 112
imp 17692 89
all 17693
imp 17694 89
= 70 148
imp 17696 89
all 17697
imp 17698 89
imp 17695 17699
spec 2464 1 5472
spec 2463 5 17701
spec 17700 168 17702
imp 2547 2595
imp 2445 17704
spec 17705 1 5472
mp 2445 17706 5472
spec 2466 17 14964
spec 209 168 14962
mp 17571 17709 5472
mp 17691 17710 5472
mp 278 17708 17711
mp 2479 17707 17712
mp 2483 17703 17713
mp 17666 5472 17714
intro 17715
= 64 17657
spec 17664 5 5472
= 15083 17662
subst 6624 1 168 5472 6724
* 1 261
= 266 17721
spec 66 168 5472
spec 17722 5 17723
subst 17719 168 1 17720 17724
mp 17717 17718 17725
intro 17726
mp 17666 5472 17727
intro 17728
mp 17691 17716 17729
intro 17730
dne 17731
intro 17732
intro 17733
gen 17734
mp 17669 5472 17735
= 8 17657
imp 17737 89
all 17738
imp 17739 89
spec 11595 1 11596
spec 12584 16911 17741
mp 121 17742 5472
spec 2474 1 5472
spec 2473 6 17744
mp 17684 17745 17688
mp 17740 17743 17746
mp 17673 17736 17747
intro 17748
mp 17676 17690 17749
intro 17750
mp 17679 17680 17751
intro 17752
intro 17753
mp 121 5472 5472
intro 17755
intro 17756
mp 2488 5472 17757
intro 17758
dne 17759
mp 121 17754 17760
intro 17761
mp 2486 5472 5472
intro 17763
intro 17764
mp 2488 5472 17765
intro 17766
dne 17767
mp 2486 17762 17768
intro 17769
mp 2489 5472 5472
intro 17771
intro 17772
mp 2491 5472 17773
intro 17774
dne 17775
mp 2489 17770 17776
intro 17777
mp 2491 5472 11766
intro 17779
dne 17780
mp 2445 17778 17781
intro 17782
mp 2492 17783 5472
mp 17656 5472 17784
intro 17785
gen 17786
mp 2494 5472 17787
intro 17788
dne 17789
intro 17790
gen 17791
mp 17584 17640 17792
gen 17793
mp 2497 17567 17794
intro 17795
+ 13110 1
= 17797 69
imp 17798 89
all 17799
imp 17800 89
= 25 13110
imp 17802 89
all 17803
imp 17804 89
= 113 13948
imp 17806 89
all 17807
imp 17808 89
+ 13948 1
= 17810 5
imp 17811 89
all 17812
imp 17813 89
imp 17814 121
imp 17809 17815
spec 12585 13107 12586
spec 17816 59 17817
= 5 13107
imp 587 121
spec 110 5 5472
spec 17820 13107 17821
= 1 13110
refl 13107
law 17824
subst 17823 13107 5 13133 17825
mp 17819 17822 17826
mp 17805 17818 17827
= 17810 148
imp 17829 89
all 17830
imp 17831 89
imp 2445 17832
imp 14776 17833
= 147 13959
imp 17835 89
all 17836
imp 17837 89
imp 108 17838
imp 12635 17839
all 17840
= 7257 112
imp 17842 89
all 17843
imp 17844 89
+ 7772 1
= 17846 148
imp 17847 89
all 17848
imp 17849 89
imp 108 17850
imp 17845 17851
all 17852
all 17853
spec 157 5 5472
spec 17854 5 17855
spec 17841 51 17856
spec 17834 1 17857
mp 11801 17858 11803
mp 2445 17859 5472
mp 17801 17828 17860
intro 17861
gen 17862
gen 17863
mp 2475 17796 17864
intro 17865
+ 15682 1
= 17867 15680
imp 17868 89
all 17869
imp 17870 89
= 13827 18
imp 17872 89
all 17873
imp 17874 89
imp 17875 12582
all 17876
spec 166 5 5472
spec 17877 1 17878
spec 164 51 17879
= 169 15680
imp 17881 89
all 17882
imp 17883 89
= 17867 168
imp 17885 89
all 17886
imp 17887 89
+ 14110 1
= 17889 261
imp 17890 89
all 17891
imp 17892 89
= 17889 5
imp 17894 89
all 17895
imp 17896 89
imp 9708 17897
imp 17893 17898
+ 13286 1
= 17900 17
imp 17901 89
all 17902
imp 17903 89
= 17900 5
imp 17905 89
all 17906
imp 17907 89
imp 108 17908
imp 17904 17909
all 17910
spec 125 15680 5472
spec 17911 6 17912
spec 17899 15712 17913
= 15680 6
imp 15684 17897
spec 110 15680 5472
spec 17916 6 17917
subst 17513 6 13274 15701 17515
subst 15684 13274 6 17919 15681
mp 17915 17918 17920
mp 17888 17914 17921
= 7 15680
imp 17923 89
all 17924
imp 17925 89
= 372 168
imp 17927 89
all 17928
imp 17929 89
imp 186 9708
imp 17930 17931
spec 9721 193 9722
spec 17932 15712 17933
mp 173 17934 5472
= 193 15712
imp 15711 186
spec 110 193 5472
spec 17937 15712 17938
subst 15715 15712 356 15714 15729
subst 15711 356 15712 17940 15731
mp 17936 17939 17941
mp 17926 17935 17942
mp 17884 17922 17943
mp 17871 17880 17944
intro 17945
gen 17946
gen 17947
mp 2468 17866 17948
intro 17949
= 2330 2532
imp 17951 89
all 17952
imp 17953 89
* 112 64
= 17955 69
spec 17952 64 5472
* 127 7767
= 17958 1
* 2397 5
* 13959 17
= 17961 15083
refl 17960
law 17963
subst 17962 2397 17 5472 17964
= 1 17961
spec 14466 1 14467
spec 13994 5 17967
subst 17966 17960 17955 17968 17964
subst 17959 17960 69 17965 17969
mp 17956 17957 17970
intro 17971
mp 17954 5472 17972
intro 17973
gen 17974
mp 2456 5472 17975
intro 17976
dne 17977
intro 17978
gen 17979
gen 17980
gen 17981
mp 2465 17950 17982
intro 17983
+ 15245 1
= 17985 69
imp 17986 89
all 17987
imp 17988 89
= 356 15245
imp 17990 89
all 17991
imp 17992 89
= 17985 5
imp 17994 89
all 17995
imp 17996 89
imp 17997 2445
imp 17993 17998
spec 17621 15245 17622
spec 17999 59 18000
= 51 15245
= 51 1
imp 18003 2445
spec 110 51 5472
spec 18004 15245 18005
= 1 15245
refl 15245
law 18008
subst 18007 15245 51 15260 18009
mp 18002 18006 18010
mp 17993 18001 18011
= 17985 148
imp 18013 89
all 18014
imp 18015 89
imp 2445 18016
imp 2657 18017
= 12646 13959
imp 18019 89
all 18020
imp 18021 89
imp 108 18022
imp 2543 18023
all 18024
spec 12661 5 12662
spec 18025 51 18026
spec 18018 1 18027
mp 2441 18028 5472
mp 2445 18029 5472
mp 17989 18012 18030
intro 18031
intro 18032
gen 18033
gen 18034
mp 2453 17984 18035
intro 18036
imp 97 2436
spec 175 0 5472
spec 18038 1 18039
mp 97 18040 14736
gen 18041
mp 2437 18037 18042
intro 18043
= 51 413
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 412 18049
imp 18050 89
= 51 300
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 298 18056
imp 18057 89
= 51 437
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 435 18063
imp 18064 89
imp 18058 18065
imp 2417 18066
all 18067
all 18068
imp 18051 89
imp 18069 18070
imp 18071 89
imp 18072 89
imp 18051 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
spec 2430 51 5472
s 15245
= 408 18080
imp 18081 89
all 18082
imp 18083 89
* 1 18080
+ 18085 51
= 51 18086
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
imp 18084 18091
imp 18092 89
* 168 51
s 18094
= 7 18095
imp 18096 89
all 18097
imp 18098 89
* 1 18095
+ 18100 5
= 51 18101
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 18099 18106
imp 18107 89
* 429 51
s 18109
= 428 18110
imp 18111 89
all 18112
imp 18113 89
* 1 18110
+ 18115 426
= 51 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18114 18121
imp 18122 89
imp 18108 18123
imp 2417 18124
all 18125
all 18126
imp 18093 89
imp 18127 18128
imp 18129 89
imp 18130 89
imp 18093 18131
imp 18132 89
spec 18076 51 5472
+ 407 0
= 18135 18080
spec 18082 0 5472
= 18135 1
+ 51 51
= 1 18080
= 18080 1
= 1 18139
= 18139 1
+ 51 0
s 18144
= 18145 193
add0 51
law 18147
refl 18145
law 18149
subst 18146 18144 51 18148 18150
addS 51 0
law 18152
subst 18143 18145 407 18151 18153
refl 18139
law 18155
subst 18142 18139 407 18154 18156
= 18080 193
refl 18080
law 18159
subst 18158 15245 51 15260 18160
subst 18141 407 18139 18157 18161
subst 18140 18080 18139 18162 18160
+ 18139 0
add0 18139
law 18165
= 18135 15717
refl 18135
law 18168
subst 18167 407 18139 18157 18169
subst 18138 18164 18139 18166 18170
subst 18138 18139 18080 18163 18171
mp 18136 18137 18172
intro 18173
mp 18084 5472 18174
* 0 18080
+ 18176 51
= 51 18177
spec 18088 0 5472
= 1 18177
= 18177 1
+ 0 51
spec 3 51 5472
= 18177 15712
= 18176 1
* 0 18139
spec 49 18139 5472
= 18176 48
refl 18176
law 18189
subst 18188 18080 18139 18162 18190
subst 18185 18186 0 18187 18191
refl 18177
law 18193
subst 18184 18176 0 18192 18194
subst 18181 18182 51 18183 18195
subst 18180 18177 51 18196 18194
mp 18178 18179 18197
intro 18198
mp 18090 18175 18199
intro 18200
mp 18093 5472 18201
mp 18127 5472 11865
mp 18093 18203 18201
intro 18204
mp 18130 18202 18205
intro 18206
mp 18133 18134 18207
intro 18208
mp 18078 18079 18209
intro 18210
mp 2432 18044 18211
intro 18212
imp 204 89
spec 236 1 5472
spec 235 5 18215
mp 18214 18216 5472
mp 186 5472 18217
intro 18218
dne 18219
intro 18220
gen 18221
gen 18222
mp 2413 18213 18223
intro 18224
= 372 238
imp 18226 89
all 18227
imp 18228 89
imp 18229 2333
all 18230
all 18231
all 18232
imp 14856 1489
all 18234
imp 18235 89
imp 9124 18236
imp 18237 89
imp 18238 89
imp 371 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 14856 1920
all 18248
imp 18249 89
imp 9148 18250
imp 18251 89
imp 18252 89
imp 371 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 2398
imp 18247 18262
all 18263
all 18264
imp 18233 18265
imp 2403 18266
all 18267
= 806 392
imp 18269 89
all 18270
imp 18271 89
imp 18272 191
= 398 403
imp 18274 89
all 18275
imp 18276 89
= 404 486
imp 842 559
imp 18279 89
imp 18280 89
imp 18278 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18277 18295
imp 18296 89
imp 18273 18297
imp 18298 89
imp 18299 594
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
= 602 724
imp 18305 89
all 18306
imp 18307 89
imp 18308 191
= 923 600
imp 18310 89
all 18311
imp 18312 89
= 928 614
imp 650 1001
imp 18315 89
imp 18316 89
imp 18314 18317
imp 18318 89
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
imp 18313 18331
imp 18332 89
imp 18309 18333
imp 18334 89
imp 18335 712
imp 18336 89
imp 18337 89
imp 18304 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
imp 18346 3469
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
= 1935 522
imp 18355 89
all 18356
imp 18357 89
imp 18358 191
= 812 724
imp 18360 89
all 18361
imp 18362 89
= 817 732
imp 1971 880
imp 18365 89
imp 18366 89
imp 18364 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18363 18381
imp 18382 89
imp 18359 18383
imp 18384 89
imp 18385 912
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
= 449 600
imp 18391 89
all 18392
imp 18393 89
imp 18394 191
= 1941 240
imp 18396 89
all 18397
imp 18398 89
= 1946 392
imp 963 1998
imp 18401 89
imp 18402 89
imp 18400 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18399 18417
imp 18418 89
imp 18395 18419
imp 18420 89
imp 18421 743
imp 18422 89
imp 18423 89
imp 18390 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 2398
imp 18354 18433
imp 11851 18434
all 18435
all 18436
all 18437
imp 4331 743
imp 18439 89
imp 18440 89
imp 4316 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
imp 18449 773
imp 18450 89
imp 18451 89
imp 336 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 388 18460
all 18461
imp 18462 89
imp 9178 18463
imp 18464 89
imp 18465 89
imp 371 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
imp 4420 773
imp 18475 89
imp 18476 89
imp 336 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 388 18485
all 18486
imp 18487 89
imp 384 18488
imp 18489 89
imp 18490 89
imp 371 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 3478
imp 18474 18500
all 18501
all 18502
imp 18438 18503
ind 2403
= 1 148
imp 388 1489
all 18507
imp 18508 89
imp 384 18509
imp 18510 89
imp 18511 89
imp 371 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18520 191
imp 3593 715
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
* 725 616
s 18530
= 7 18531
imp 18532 89
all 18533
imp 18534 89
* 1 18531
+ 18536 5
= 405 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18535 18542
imp 18543 89
imp 18544 743
imp 18545 89
imp 18546 89
imp 18529 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18555 773
imp 18556 89
imp 18557 89
imp 336 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 388 18566
all 18567
imp 18568 89
imp 384 18569
imp 18570 89
imp 18571 89
imp 371 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
all 18578
imp 18579 89
imp 18580 191
all 18581
* 725 405
s 18583
= 7 18584
imp 18585 89
all 18586
imp 18587 89
* 1 18584
+ 18589 5
= 658 18590
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 18588 18595
imp 18596 89
imp 18597 743
imp 18598 89
imp 18599 89
imp 723 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 18608 773
imp 18609 89
imp 18610 89
imp 336 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 388 18619
all 18620
imp 18621 89
imp 384 18622
imp 18623 89
imp 18624 89
imp 371 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 191
all 18634
all 18635
= 1176 734
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
imp 731 18641
imp 18642 89
imp 18643 743
imp 18644 89
imp 18645 89
imp 723 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 773
imp 18655 89
imp 18656 89
imp 336 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 388 18665
all 18666
imp 18667 89
imp 384 18668
imp 18669 89
imp 18670 89
imp 371 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
imp 18679 191
all 18680
all 18681
all 18682
spec 803 522 5472
spec 18683 240 18684
spec 18636 127 18685
spec 18582 112 18686
spec 18521 5 18687
mp 18474 18688 5472
subst 6382 5 0 18689 6621
= 0 2397
imp 388 1920
all 18692
imp 18693 89
imp 384 18694
imp 18695 89
imp 18696 89
imp 371 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 191
imp 3799 1025
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18714 773
imp 18715 89
imp 18716 89
imp 336 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 388 18725
all 18726
imp 18727 89
imp 384 18728
imp 18729 89
imp 18730 89
imp 371 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 18739 191
all 18740
spec 1061 127 5472
spec 18741 112 18742
spec 18706 1 18743
mp 18499 18744 5472
subst 6624 1 0 18745 6724
* 112 0
= 1 18747
* 17 0
mul0 17
law 18750
refl 18749
law 18752
subst 18748 18749 0 18751 18753
subst 18691 0 1 18746 18754
subst 18506 0 5 18690 18755
intro 18756
intro 18757
gen 18758
gen 18759
intro 18760
mp 18504 18505 18761
imp 3519 4083
all 18763
imp 18764 89
imp 7855 18765
imp 18766 89
imp 18767 89
imp 371 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
= 391 614
imp 18777 89
all 18778
imp 18779 89
imp 18780 191
= 1731 389
imp 18782 89
all 18783
imp 18784 89
= 1736 405
imp 478 1774
imp 18787 89
imp 18788 89
imp 18786 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18785 18803
imp 18804 89
imp 18781 18805
imp 18806 89
imp 18807 5729
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
= 1935 403
imp 18813 89
all 18814
imp 18815 89
imp 18816 191
= 608 724
imp 18818 89
all 18819
imp 18820 89
= 613 732
imp 1971 689
imp 18823 89
imp 18824 89
imp 18822 18825
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18821 18839
imp 18840 89
imp 18817 18841
imp 18842 89
imp 18843 712
imp 18844 89
imp 18845 89
imp 18812 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 746
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
= 112 8
imp 18863 89
imp 18862 18864
imp 18865 89
imp 18866 89
imp 18776 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
= 7 601
imp 18875 89
all 18876
imp 18877 89
imp 18878 3712
all 18879
imp 18880 89
imp 9235 18881
imp 18882 89
imp 18883 89
imp 371 18884
imp 18885 89
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 3902 4609
all 18893
imp 18894 89
imp 3074 18895
imp 18896 89
imp 18897 89
imp 371 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
= 1083 403
imp 18907 89
all 18908
imp 18909 89
imp 18910 191
= 608 486
imp 18912 89
all 18913
imp 18914 89
= 613 658
imp 1130 689
imp 18917 89
imp 18918 89
imp 18916 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 18915 18933
imp 18934 89
imp 18911 18935
imp 18936 89
imp 18937 5855
imp 18938 89
imp 18939 89
all 18940
imp 18941 89
= 2227 732
imp 18943 89
all 18944
imp 18945 89
imp 18946 191
= 1162 614
imp 18948 89
all 18949
imp 18950 89
= 1167 389
imp 2261 1207
imp 18953 89
imp 18954 89
imp 18952 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18951 18969
imp 18970 89
imp 18947 18971
imp 18972 89
imp 18973 712
imp 18974 89
imp 18975 89
imp 18942 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 1258
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 1646
imp 18993 89
imp 18994 89
imp 18906 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 18892 19003
imp 1082 4083
all 19005
imp 19006 89
imp 1078 19007
imp 19008 89
imp 19009 89
imp 371 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 1307 4929
all 19019
imp 19020 89
imp 1303 19021
imp 19022 89
imp 19023 89
imp 371 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 5580 18441
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 1646
imp 19041 89
imp 19042 89
imp 19032 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19018 19051
all 19052
imp 4501 1231
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
* 1240 658
s 19062
= 7 19063
imp 19064 89
all 19065
imp 19066 89
* 1 19063
+ 19068 5
= 1176 19069
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19067 19074
imp 19075 89
imp 19076 743
imp 19077 89
imp 19078 89
imp 19061 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 19087 773
imp 19088 89
imp 19089 89
imp 336 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 1082 19098
all 19099
imp 19100 89
imp 1078 19101
imp 19102 89
imp 19103 89
imp 371 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 1307 5218
all 19113
imp 19114 89
imp 1303 19115
imp 19116 89
imp 19117 89
imp 371 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
= 1309 724
imp 19127 89
all 19128
imp 19129 89
imp 19130 191
= 923 405
imp 19132 89
all 19133
imp 19134 89
= 928 450
imp 1355 1001
imp 19137 89
imp 19138 89
imp 19136 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19135 19153
imp 19154 89
imp 19131 19155
imp 19156 89
imp 19157 1545
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 1610
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
* 601 486
s 19171
= 7 19172
imp 19173 89
all 19174
imp 19175 89
* 1 19172
+ 19177 5
= 616 19178
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19176 19183
imp 19184 89
imp 19185 743
imp 19186 89
imp 19187 89
imp 19170 19188
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 1646
imp 19197 89
imp 19198 89
imp 19126 19199
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19112 19207
all 19208
all 19209
* 1240 1176
s 19211
= 7 19212
imp 19213 89
all 19214
imp 19215 89
* 1 19212
+ 19217 5
= 450 19218
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
imp 19216 19223
imp 19224 89
imp 19225 743
imp 19226 89
imp 19227 89
imp 1239 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 19236 773
imp 19237 89
imp 19238 89
imp 336 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 1082 19247
all 19248
imp 19249 89
imp 1078 19250
imp 19251 89
imp 19252 89
imp 371 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 1307 5376
all 19262
imp 19263 89
imp 1303 19264
imp 19265 89
imp 19266 89
imp 371 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
* 601 616
s 19276
= 7 19277
imp 19278 89
all 19279
imp 19280 89
* 1 19277
+ 19282 5
= 405 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19281 19288
imp 19289 89
imp 19290 743
imp 19291 89
imp 19292 89
imp 1618 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19301 1646
imp 19302 89
imp 19303 89
imp 19275 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19261 19312
all 19313
all 19314
all 19315
= 1102 1248
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
imp 1246 19321
imp 19322 89
imp 19323 743
imp 19324 89
imp 19325 89
imp 1239 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 773
imp 19335 89
imp 19336 89
imp 336 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 1082 19345
all 19346
imp 19347 89
imp 1078 19348
imp 19349 89
imp 19350 89
imp 371 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 1307 5449
all 19360
imp 19361 89
imp 1303 19362
imp 19363 89
imp 19364 89
imp 371 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
= 658 1626
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 1624 19378
imp 19379 89
imp 19380 743
imp 19381 89
imp 19382 89
imp 1618 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 1646
imp 19392 89
imp 19393 89
imp 19373 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
imp 19359 19402
all 19403
all 19404
all 19405
all 19406
spec 1663 600 5472
spec 19407 522 19408
spec 19316 240 19409
spec 19210 127 19410
spec 19053 17 19411
spec 19004 5 19412
mp 18247 19413 5472
= 17 13959
= 112 7772
= 7 614
imp 19417 89
all 19418
imp 19419 89
imp 19420 5032
all 19421
imp 19422 89
imp 3190 19423
imp 19424 89
imp 19425 89
imp 371 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
imp 18843 743
imp 19435 89
imp 19436 89
imp 18812 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
= 127 8
imp 19446 89
imp 19445 19447
imp 19448 89
imp 19449 89
imp 19434 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
= 449 9298
imp 19458 89
all 19459
imp 19460 89
+ 9303 240
= 17 19462
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
imp 19461 19467
imp 19468 89
= 7 1551
imp 19470 89
all 19471
imp 19472 89
imp 19473 4198
all 19474
imp 19475 89
imp 19469 19476
imp 19477 89
imp 19478 89
imp 371 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
= 372 10329
imp 19488 89
all 19489
imp 19490 89
+ 10334 112
= 17 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 19491 19497
imp 19498 89
= 7 725
imp 19500 89
all 19501
imp 19502 89
imp 19503 4712
all 19504
imp 19505 89
imp 19499 19506
imp 19507 89
imp 19508 89
imp 371 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
= 7 403
imp 19518 89
all 19519
imp 19520 89
= 449 658
imp 19522 89
all 19523
imp 19524 89
imp 19525 191
= 4507 240
imp 19527 89
all 19528
imp 19529 89
= 4512 392
imp 963 4540
imp 19532 89
imp 19533 89
imp 19531 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 19545 89
all 19546
imp 19547 89
imp 19530 19548
imp 19549 89
imp 19526 19550
imp 19551 89
imp 19552 743
imp 19553 89
imp 19554 89
imp 5268 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 773
imp 19564 89
imp 19565 89
imp 336 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19521 19574
all 19575
imp 19576 89
imp 3286 19577
imp 19578 89
imp 19579 89
imp 371 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 18973 743
imp 19589 89
imp 19590 89
imp 18942 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 19599 1646
imp 19600 89
imp 19601 89
imp 19588 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19517 19610
imp 1082 5032
all 19612
imp 19613 89
imp 1078 19614
imp 19615 89
imp 19616 89
imp 371 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
= 4749 522
imp 19626 89
all 19627
imp 19628 89
imp 19629 191
= 812 1102
imp 19631 89
all 19632
imp 19633 89
= 817 3539
imp 4795 880
imp 19636 89
imp 19637 89
imp 19635 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19634 19652
imp 19653 89
imp 19630 19654
imp 19655 89
imp 19656 912
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
= 449 1176
imp 19662 89
all 19663
imp 19664 89
imp 19665 191
= 4827 240
imp 19667 89
all 19668
imp 19669 89
= 4832 392
imp 963 4860
imp 19672 89
imp 19673 89
imp 19671 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19670 19688
imp 19689 89
imp 19666 19690
imp 19691 89
imp 19692 743
imp 19693 89
imp 19694 89
imp 19661 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19703 773
imp 19704 89
imp 19705 89
imp 336 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 1307 19714
all 19715
imp 19716 89
imp 1303 19717
imp 19718 89
imp 19719 89
imp 371 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
all 19726
imp 19727 89
= 3739 600
imp 19729 89
all 19730
imp 19731 89
imp 19732 191
= 1941 616
imp 19734 89
all 19735
imp 19736 89
= 1946 1176
imp 3773 1998
imp 19739 89
imp 19740 89
imp 19738 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19737 19755
imp 19756 89
imp 19733 19757
imp 19758 89
imp 19759 2030
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
= 2036 389
imp 19765 89
all 19766
imp 19767 89
imp 19768 191
= 3805 522
imp 19770 89
all 19771
imp 19772 89
= 3810 724
imp 2070 3838
imp 19775 89
imp 19776 89
imp 19774 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19773 19791
imp 19792 89
imp 19769 19793
imp 19794 89
imp 19795 743
imp 19796 89
imp 19797 89
imp 19764 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 19806 1646
imp 19807 89
imp 19808 89
imp 19728 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19625 19817
all 19818
imp 5268 1798
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 19827 773
imp 19828 89
imp 19829 89
imp 336 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 1082 19838
all 19839
imp 19840 89
imp 1078 19841
imp 19842 89
imp 19843 89
imp 371 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
= 5101 522
imp 19853 89
all 19854
imp 19855 89
imp 19856 191
= 812 421
imp 19858 89
all 19859
imp 19860 89
= 817 1320
imp 5147 880
imp 19863 89
imp 19864 89
imp 19862 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19861 19879
imp 19880 89
imp 19857 19881
imp 19882 89
imp 19883 912
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 19888 1901
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 19896 773
imp 19897 89
imp 19898 89
imp 336 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
imp 1307 19907
all 19908
imp 19909 89
imp 1303 19910
imp 19911 89
imp 19912 89
imp 371 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 6066 2094
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 1646
imp 19930 89
imp 19931 89
imp 19921 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 19852 19940
all 19941
all 19942
spec 2117 600 5472
spec 19943 522 19944
spec 19819 127 19945
spec 19611 17 19946
mp 19487 19947 5472
= 127 7774
* 600 127
= 240 19950
= 112 7810
= 17 5796
* 392 240
= 1 19954
+ 112 17
subst 8769 240 19956 5472 8829
+ 127 112
= 19958 16314
subst 6874 127 8 5472 6876
= 19958 1
* 600 8
+ 7810 5796
* 392 17
+ 19964 8509
= 19965 1
* 5 600
+ 8468 19967
* 392 18
= 1 19969
= 19969 1
* 600 13
* 392 13065
= 19973 1
+ 5796 7810
+ 8509 19964
= 19976 1
+ 8468 7810
* 5 392
+ 19979 19964
+ 19979 1
= 19980 19981
* 1 392
= 16314 19983
spec 66 600 5472
spec 19984 5 19985
refl 19978
law 19987
subst 19982 7810 19967 19986 19988
+ 1 19964
= 19976 19990
spec 19984 1 19985
refl 19975
law 19993
subst 19991 5796 8468 19992 19994
subst 19977 19978 19968 19989 19995
* 392 8
+ 8509 16314
= 19997 19998
* 724 8
* 724 5
* 724 1
+ 20001 20002
= 20000 20003
all 20004
spec 74 600 5472
spec 20005 1 20006
spec 19999 5 20007
subst 19974 19975 19968 19996 20008
= 19969 16314
refl 19962
law 20011
subst 20010 8 13 13322 20012
subst 19971 19972 19968 20009 20013
subst 19970 19962 19968 20014 20012
+ 19967 8468
* 17 392
+ 20017 1
+ 1 20017
= 20018 20019
spec 15 19967 5472
spec 20020 8468 20021
+ 19967 5796
+ 20017 8509
= 20024 20018
refl 20023
law 20026
subst 20025 5796 8468 19992 20027
+ 1 8509
= 19965 20029
refl 19963
law 20031
subst 20030 7810 19967 19986 20032
subst 19966 20023 20016 20028 20033
subst 19966 20016 19968 20022 20034
subst 19966 19968 19962 20015 20035
= 11602 19965
subst 6880 112 7810 5472 6984
+ 19964 1
= 20039 19965
subst 6987 17 5796 5472 7146
subst 20040 5796 17 20041 20032
subst 20037 7810 112 20038 20042
subst 19961 19963 19962 20036 20043
refl 19956
law 20045
subst 19961 19956 19962 20044 20046
subst 19959 8 127 19960 20047
subst 19955 19956 240 19957 20048
intro 20049
= 3739 732
imp 20051 89
all 20052
imp 20053 89
imp 20054 191
= 1162 616
imp 20056 89
all 20057
imp 20058 89
= 1167 1176
imp 3773 1207
imp 20061 89
imp 20062 89
imp 20060 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20059 20077
imp 20078 89
imp 20055 20079
imp 20080 89
= 732 581
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20086 587
imp 20085 589
imp 20088 89
imp 20087 20089
imp 20090 89
imp 20091 89
imp 20081 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
= 806 389
imp 20098 89
all 20099
imp 20100 89
imp 20101 191
= 3805 403
imp 20103 89
all 20104
imp 20105 89
= 3810 486
imp 842 3838
imp 20108 89
imp 20109 89
imp 20107 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20106 20124
imp 20125 89
imp 20102 20126
imp 20127 89
imp 20128 712
imp 20129 89
imp 20130 89
imp 20097 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 5585
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
= 602 601
imp 20148 89
all 20149
imp 20150 89
= 1309 389
imp 20152 89
all 20153
imp 20154 89
imp 20155 191
= 3805 405
imp 20157 89
all 20158
imp 20159 89
= 3810 450
imp 1355 3838
imp 20162 89
imp 20163 89
imp 20161 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20160 20178
imp 20179 89
imp 20156 20180
imp 20181 89
= 389 581
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 20187 587
imp 20186 589
imp 20189 89
imp 20188 20190
imp 20191 89
imp 20192 89
imp 20182 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
= 1665 486
imp 20199 89
all 20200
imp 20201 89
imp 20202 191
= 1387 732
imp 20204 89
all 20205
imp 20206 89
= 1392 616
imp 1699 1420
imp 20209 89
imp 20210 89
imp 20208 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20207 20225
imp 20226 89
imp 20203 20227
imp 20228 89
imp 20229 712
imp 20230 89
imp 20231 89
imp 20198 20232
imp 20233 89
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
= 240 59
imp 20241 89
imp 1467 20242
imp 20243 89
imp 20244 89
imp 20240 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
= 112 16314
imp 19599 20254
imp 20253 20255
imp 10931 20256
= 3520 486
imp 20258 89
all 20259
imp 20260 89
imp 20261 191
= 1387 658
imp 20263 89
all 20264
imp 20265 89
= 1392 1102
imp 3567 1420
imp 20268 89
imp 20269 89
imp 20267 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 20266 20284
imp 20285 89
imp 20262 20286
imp 20287 89
= 486 581
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20293 587
imp 20292 589
imp 20295 89
imp 20294 20296
imp 20297 89
imp 20298 89
imp 20288 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
= 391 616
imp 20305 89
all 20306
imp 20307 89
imp 20308 191
= 3599 389
imp 20310 89
all 20311
imp 20312 89
= 3604 405
imp 478 3643
imp 20315 89
imp 20316 89
imp 20314 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
all 20329
imp 20330 89
imp 20313 20331
imp 20332 89
imp 20309 20333
imp 20334 89
imp 20335 712
imp 20336 89
imp 20337 89
imp 20304 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 5905
imp 20347 89
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
imp 20128 743
imp 20355 89
imp 20356 89
imp 20097 20357
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
all 20363
imp 20364 89
= 5 20002
imp 20365 20366
imp 20354 20367
imp 10935 20368
all 20369
= 372 1240
imp 20371 89
all 20372
imp 20373 89
imp 4046 6022
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
* 614 1
= 5 20383
imp 4187 20384
imp 20382 20385
imp 20374 20386
all 20387
all 20388
spec 20389 522 5472
spec 20370 17 20390
spec 20257 1 20391
spec 92 523 5472
mp 20151 20392 20393
mp 20147 20394 5472
mp 19445 20395 5472
mp 19953 20050 20396
intro 20397
= 2036 3027
imp 20399 89
all 20400
imp 20401 89
+ 3032 522
= 17 20403
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
imp 20402 20408
imp 20409 89
imp 19420 4929
all 20411
imp 20412 89
imp 20410 20413
imp 20414 89
imp 20415 89
imp 371 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
= 602 450
imp 20425 89
all 20426
imp 20427 89
imp 20428 191
+ 450 1
= 20430 600
imp 20431 89
all 20432
imp 20433 89
+ 1094 112
= 20435 614
= 239 4450
imp 20437 89
all 20438
imp 20439 89
+ 4455 127
= 17 20441
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
imp 20440 20446
imp 20447 89
imp 20448 89
imp 4447 20449
imp 20450 89
imp 20451 89
imp 420 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 556
imp 20461 89
imp 20462 89
imp 650 20463
imp 20464 89
imp 20465 89
imp 20436 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20434 20480
imp 20481 89
imp 20429 20482
imp 20483 89
imp 20484 712
imp 20485 89
imp 20486 89
imp 5173 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
* 659 450
s 20496
= 7 20497
imp 20498 89
all 20499
imp 20500 89
* 1 20497
+ 20502 5
= 1102 20503
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
imp 20501 20508
imp 20509 89
imp 20510 743
imp 20511 89
imp 20512 89
imp 20495 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 773
imp 20522 89
imp 20523 89
imp 336 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 19521 20532
all 20533
imp 20534 89
imp 8844 20535
imp 20536 89
imp 20537 89
imp 371 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 7688 19577
imp 20547 89
imp 20548 89
imp 371 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
= 127 16314
imp 20557 20558
imp 20546 20559
= 7 732
imp 20561 89
all 20562
imp 20563 89
+ 1328 1
= 20565 392
imp 20566 89
all 20567
imp 20568 89
imp 20569 191
= 398 1094
imp 20571 89
all 20572
imp 20573 89
= 404 3531
v n30
= 169 20576
imp 20577 89
all 20578
imp 20579 89
imp 20580 445
all 20581
all 20582
s 4760
* 20584 5
s 20585
= 449 20586
imp 20587 89
all 20588
imp 20589 89
* 1 20586
+ 20591 240
= 17 20592
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
imp 20590 20597
imp 20598 89
imp 20599 89
imp 20583 20600
imp 20601 89
imp 20602 89
imp 420 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20611 559
imp 20612 89
imp 20613 89
imp 20575 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
imp 20574 20628
imp 20629 89
imp 20570 20630
imp 20631 89
imp 20632 594
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
= 602 1102
imp 20638 89
all 20639
imp 20640 89
imp 20641 191
+ 1102 1
= 20643 600
imp 20644 89
all 20645
imp 20646 89
+ 3539 112
= 20648 614
= 239 4770
imp 20650 89
all 20651
imp 20652 89
+ 4775 127
= 17 20654
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
imp 20653 20659
imp 20660 89
imp 20661 89
imp 4767 20662
imp 20663 89
imp 20664 89
imp 420 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
all 20671
imp 20672 89
imp 20673 556
imp 20674 89
imp 20675 89
imp 650 20676
imp 20677 89
imp 20678 89
imp 20649 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20647 20693
imp 20694 89
imp 20642 20695
imp 20696 89
imp 20697 712
imp 20698 89
imp 20699 89
imp 20637 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
* 1177 1102
s 20709
= 7 20710
imp 20711 89
all 20712
imp 20713 89
* 1 20710
+ 20715 5
= 421 20716
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
imp 20714 20721
imp 20722 89
imp 20723 743
imp 20724 89
imp 20725 89
imp 20708 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 20734 773
imp 20735 89
imp 20736 89
imp 336 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 20564 20745
all 20746
imp 20747 89
imp 7275 20748
imp 20749 89
imp 20750 89
imp 371 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20564 19714
all 20760
imp 20761 89
imp 8892 20762
imp 20763 89
imp 20764 89
imp 371 20765
imp 20766 89
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 20366
imp 20759 20774
all 20775
= 372 614
imp 20777 89
all 20778
imp 20779 89
imp 20780 20386
all 20781
all 20782
all 20783
= 239 805
imp 20785 89
all 20786
imp 20787 89
= 1552 658
imp 20789 89
all 20790
imp 20791 89
imp 20792 191
= 4507 392
imp 20794 89
all 20795
imp 20796 89
= 4512 403
imp 1586 4540
imp 20799 89
imp 20800 89
imp 20798 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20797 20815
imp 20816 89
imp 20793 20817
imp 20818 89
imp 20819 712
imp 20820 89
imp 20821 89
imp 6165 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 4587 5582
imp 20831 89
imp 20832 89
imp 20830 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
= 2036 616
imp 20842 89
all 20843
imp 20844 89
imp 20845 191
= 3599 522
imp 20847 89
all 20848
imp 20849 89
= 3604 724
imp 2070 3643
imp 20852 89
imp 20853 89
imp 20851 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 20850 20868
imp 20869 89
imp 20846 20870
imp 20871 89
imp 20872 743
imp 20873 89
imp 20874 89
imp 6235 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
* 403 1
= 17 20884
imp 20883 20885
imp 20841 20886
imp 20788 20887
= 449 850
imp 20889 89
all 20890
imp 20891 89
= 4749 614
imp 20893 89
all 20894
imp 20895 89
imp 20896 191
= 1731 1102
imp 20898 89
all 20899
imp 20900 89
= 1736 3539
imp 4795 1774
imp 20903 89
imp 20904 89
imp 20902 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 20901 20919
imp 20920 89
imp 20897 20921
imp 20922 89
imp 20923 5729
imp 20924 89
imp 20925 89
all 20926
imp 20927 89
= 1935 1176
imp 20929 89
all 20930
imp 20931 89
imp 20932 191
= 4827 724
imp 20934 89
all 20935
imp 20936 89
= 4832 732
imp 1971 4860
imp 20939 89
imp 20940 89
imp 20938 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
all 20953
imp 20954 89
imp 20937 20955
imp 20956 89
imp 20933 20957
imp 20958 89
imp 20959 712
imp 20960 89
imp 20961 89
imp 20928 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 4907 712
imp 20971 89
imp 20972 89
imp 20970 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
imp 4035 743
imp 20982 89
imp 20983 89
imp 3975 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
* 732 1
= 5 20993
imp 20992 20994
imp 20981 20995
imp 20892 20996
all 20997
= 372 390
imp 20999 89
all 21000
imp 21001 89
imp 20510 712
imp 21003 89
imp 21004 89
imp 20495 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
* 389 1
= 5 21014
imp 19563 21015
imp 21013 21016
imp 21002 21017
all 21018
all 21019
spec 21020 17 5472
spec 20998 5 21021
spec 20888 1 21022
= 1731 1240
imp 21024 89
all 21025
imp 21026 89
= 239 403
imp 21028 89
all 21029
imp 21030 89
= 608 5
imp 21032 89
all 21033
imp 21034 89
imp 21035 9718
imp 21031 21036
= 449 17
imp 21038 89
all 21039
imp 21040 89
imp 108 7629
imp 21041 21042
all 21043
spec 125 168 5472
spec 21044 724 21045
spec 21037 725 21046
mp 20780 21047 5472
spec 102 724 5472
mp 21027 21048 21049
mp 20374 21023 21050
mp 20382 21051 5472
mp 4187 21052 5472
intro 21053
intro 21054
intro 21055
gen 21056
gen 21057
gen 21058
mp 20784 5472 21059
spec 20776 112 21060
spec 20560 5 21061
mp 20424 21062 5472
mp 19434 21063 5472
mp 19952 20398 21064
intro 21065
mp 19446 5472 5472
intro 21067
intro 21068
mp 19448 5472 21069
intro 21070
dne 21071
mp 19446 21066 21072
intro 21073
mp 19445 5472 5472
intro 21075
intro 21076
mp 19448 5472 21077
intro 21078
dne 21079
mp 19445 21074 21080
intro 21081
mp 19449 5472 5472
intro 21083
intro 21084
mp 19451 5472 21085
intro 21086
dne 21087
mp 19449 21082 21088
intro 21089
mp 19434 5472 5472
intro 21091
intro 21092
mp 19451 5472 21093
intro 21094
dne 21095
mp 19434 21090 21096
intro 21097
mp 19452 21098 5472
mp 19951 5472 21099
intro 21100
gen 21101
mp 19454 5472 21102
intro 21103
dne 21104
mp 19949 5472 21105
intro 21106
gen 21107
mp 19457 19948 21108
intro 21109
dne 21110
intro 21111
mp 18863 5472 5472
intro 21113
intro 21114
mp 18865 5472 21115
intro 21116
dne 21117
mp 18863 21112 21118
intro 21119
mp 18862 5472 5472
intro 21121
intro 21122
mp 18865 5472 21123
intro 21124
dne 21125
mp 18862 21120 21126
intro 21127
mp 18866 5472 5472
intro 21129
intro 21130
mp 18868 5472 21131
intro 21132
dne 21133
mp 18866 21128 21134
intro 21135
mp 18776 5472 5472
intro 21137
intro 21138
mp 18868 5472 21139
intro 21140
dne 21141
mp 18776 21136 21142
intro 21143
mp 18869 21144 5472
mp 19416 5472 21145
intro 21146
gen 21147
mp 18871 5472 21148
intro 21149
dne 21150
mp 19415 5472 21151
intro 21152
gen 21153
mp 18874 19414 21154
intro 21155
dne 21156
intro 21157
intro 21158
gen 21159
gen 21160
intro 21161
intro 21162
gen 21163
mp 18268 18762 21164
gen 21165
gen 21166
gen 21167
gen 21168
gen 21169
mp 2409 18225 21170
intro 21171
imp 7855 3884
imp 21173 89
imp 21174 89
imp 371 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 6858 743
imp 21184 89
imp 21185 89
imp 6827 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21194 18864
imp 21195 89
imp 21196 89
imp 21183 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 3074 4201
imp 21206 89
imp 21207 89
imp 371 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 1607 743
imp 21217 89
imp 21218 89
imp 1550 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
imp 21227 19447
imp 21228 89
imp 21229 89
imp 21216 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
= 169 9881
imp 21239 89
all 21240
imp 21241 89
+ 9886 17
= 127 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21242 21248
imp 21249 89
= 756 9773
imp 21251 89
all 21252
imp 21253 89
+ 9778 18
= 127 21255
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
imp 21254 21260
imp 21261 89
imp 21262 89
imp 21227 21263
imp 21264 89
imp 21265 89
imp 21250 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
= 239 238
imp 21274 89
all 21275
imp 21276 89
spec 1818 112 5472
spec 92 261 5472
mp 21277 21278 21279
imp 19420 4712
all 21281
imp 21282 89
imp 3190 21283
imp 21284 89
imp 21285 89
imp 371 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
= 240 8
imp 21295 89
imp 6482 21296
imp 21297 89
imp 21298 89
imp 21294 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
imp 19521 5032
all 21308
imp 21309 89
imp 3286 21310
imp 21311 89
imp 21312 89
imp 371 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
= 522 8
imp 21322 89
imp 6573 21323
imp 21324 89
imp 21325 89
imp 21321 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 3040 21283
imp 21335 89
imp 21336 89
imp 371 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
= 240 25
imp 21346 89
imp 6482 21347
imp 21348 89
imp 21349 89
imp 21345 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
spec 21332 5 5472
spec 21353 1 5472
= 240 364
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 362 21362
imp 21363 89
= 240 3731
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
imp 3730 21369
imp 21370 89
= 392 765
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
imp 763 21376
imp 21377 89
imp 21378 89
imp 3870 21379
imp 21380 89
imp 21381 89
imp 10895 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 3519 21390
all 21391
imp 21392 89
imp 21371 21393
imp 21394 89
imp 21395 89
imp 21364 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
spec 21214 112 5472
= 356 10008
imp 21403 89
all 21404
imp 21405 89
+ 10013 0
= 127 21407
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
imp 21406 21412
imp 21413 89
= 756 10462
imp 21415 89
all 21416
imp 21417 89
+ 10467 18
= 600 21419
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
imp 21418 21424
imp 21425 89
imp 21426 89
imp 1909 21427
imp 21428 89
imp 21429 89
imp 10884 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
imp 1307 21438
all 21439
imp 21440 89
imp 21250 21441
imp 21442 89
imp 21443 89
imp 21414 21444
imp 21445 89
spec 21399 17 5472
mp 21414 5472 5472
mp 21250 5472 5472
* 757 600
s 21450
= 756 21451
imp 21452 89
all 21453
imp 21454 89
* 1 21451
+ 21456 18
= 392 21457
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
imp 21455 21462
imp 21463 89
imp 21464 89
imp 3870 21465
imp 21466 89
imp 21467 89
imp 11117 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 19473 21476
spec 21477 1 5472
imp 9704 186
imp 518 21479
spec 14731 522 14732
spec 21480 523 21481
mp 1307 21482 5472
mp 9696 21483 9726
mp 18878 21478 21484
intro 21485
gen 21486
mp 21440 21449 21487
intro 21488
mp 21443 21448 21489
intro 21490
mp 21446 21447 21491
intro 21492
mp 21401 21402 21493
intro 21494
mp 21216 5472 21495
mp 21227 5472 5472
= 2036 9802
imp 21498 89
all 21499
imp 21500 89
+ 9807 522
= 240 21502
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
imp 21501 21507
imp 21508 89
imp 9827 6892
imp 21509 21510
* 10327 240
s 21512
= 169 21513
imp 21514 89
all 21515
imp 21516 89
* 1 21513
+ 21518 17
= 522 21519
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
imp 21517 21524
imp 21525 89
= 7 21513
imp 21527 89
all 21528
imp 21529 89
+ 21518 5
= 522 21531
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
imp 21530 21536
imp 21537 89
imp 21538 104
imp 21526 21539
all 21540
spec 10888 241 10909
spec 21541 127 21542
spec 21511 8 21543
mp 9786 21544 5472
mp 21262 21545 5472
mp 19446 21497 21546
intro 21547
mp 21229 21496 21548
intro 21549
mp 21232 21357 21550
intro 21551
mp 21355 21356 21552
intro 21553
intro 21554
mp 21262 5472 5472
intro 21556
intro 21557
mp 21264 5472 21558
intro 21559
dne 21560
mp 21262 21555 21561
intro 21562
intro 21497
intro 21564
mp 21264 5472 21565
intro 21566
dne 21567
mp 21227 21563 21568
intro 21569
mp 21265 5472 5472
intro 21571
intro 21572
mp 21267 5472 21573
intro 21574
dne 21575
mp 21265 21570 21576
intro 21577
intro 21449
intro 21579
mp 21267 5472 21580
intro 21581
dne 21582
mp 21250 21578 21583
intro 21584
mp 21268 21585 5472
mp 21334 5472 21586
intro 21587
gen 21588
mp 21270 5472 21589
intro 21590
dne 21591
mp 21307 5472 21592
intro 21593
gen 21594
mp 21273 21280 21595
intro 21596
dne 21597
intro 21598
mp 1819 5472 5472
intro 21600
intro 21601
mp 1821 5472 21602
intro 21603
dne 21604
mp 1819 21599 21605
intro 21606
mp 1821 5472 9931
intro 21608
dne 21609
mp 1078 21607 21610
intro 21611
mp 1822 5472 5472
intro 21613
intro 21614
mp 1824 5472 21615
intro 21616
dne 21617
mp 1822 21612 21618
intro 21619
mp 371 5472 5472
intro 21621
intro 21622
mp 1824 5472 21623
intro 21624
dne 21625
mp 371 21620 21626
intro 21627
mp 1825 21628 5472
mp 21238 5472 21629
intro 21630
gen 21631
mp 1827 5472 21632
intro 21633
dne 21634
mp 21205 5472 21635
intro 21636
gen 21637
mp 1830 5472 21638
intro 21639
dne 21640
intro 21641
gen 21642
gen 21643
gen 21644
gen 21645
mp 2118 21172 21646
intro 21647
imp 7855 3715
imp 21649 89
imp 21650 89
imp 371 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
imp 6460 712
imp 21660 89
imp 21661 89
imp 6429 21662
imp 21663 89
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 2215 743
imp 21671 89
imp 21672 89
imp 21670 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 21681 18864
imp 21682 89
imp 21683 89
imp 21659 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 6562 746
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 21700 19447
imp 21701 89
imp 21702 89
imp 4097 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 21700 21263
imp 21712 89
imp 21713 89
imp 21250 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
all 21720
spec 1278 112 5472
mp 21277 21722 21279
imp 19420 4609
all 21724
imp 21725 89
imp 3190 21726
imp 21727 89
imp 21728 89
imp 371 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
= 1083 732
imp 21738 89
all 21739
imp 21740 89
imp 21741 191
= 1162 486
imp 21743 89
all 21744
imp 21745 89
= 1167 658
imp 1130 1207
imp 21748 89
imp 21749 89
imp 21747 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
imp 21746 21764
imp 21765 89
imp 21742 21766
imp 21767 89
imp 21768 20092
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
= 806 732
imp 21774 89
all 21775
imp 21776 89
imp 21777 191
= 1162 403
imp 21779 89
all 21780
imp 21781 89
= 1167 486
imp 842 1207
imp 21784 89
imp 21785 89
imp 21783 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
imp 21782 21800
imp 21801 89
imp 21778 21802
imp 21803 89
imp 21804 712
imp 21805 89
imp 21806 89
imp 21773 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21815 1258
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 21296
imp 21824 89
imp 21825 89
imp 21737 21826
imp 21827 89
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 19521 4929
all 21835
imp 21836 89
imp 3286 21837
imp 21838 89
imp 21839 89
imp 371 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
= 3739 389
imp 21849 89
all 21850
imp 21851 89
imp 21852 191
= 3805 616
imp 21854 89
all 21855
imp 21856 89
= 3810 1176
imp 3773 3838
imp 21859 89
imp 21860 89
imp 21858 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
all 21873
imp 21874 89
imp 21857 21875
imp 21876 89
imp 21853 21877
imp 21878 89
imp 21879 20193
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
= 1665 389
imp 21885 89
all 21886
imp 21887 89
imp 21888 191
= 3805 732
imp 21890 89
all 21891
imp 21892 89
= 3810 616
imp 1699 3838
imp 21895 89
imp 21896 89
imp 21894 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
imp 21893 21911
imp 21912 89
imp 21889 21913
imp 21914 89
imp 21915 712
imp 21916 89
imp 21917 89
imp 21884 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21926 18441
imp 21927 89
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
all 21932
imp 21933 89
imp 21934 21323
imp 21935 89
imp 21936 89
imp 21848 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 3040 21726
imp 21946 89
imp 21947 89
imp 371 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21823 21347
imp 21957 89
imp 21958 89
imp 21956 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
spec 21943 5 5472
spec 21962 1 5472
imp 3701 21379
imp 21967 89
imp 21968 89
imp 10895 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 3519 21977
all 21978
imp 21979 89
imp 21371 21980
imp 21981 89
imp 21982 89
imp 21364 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
spec 4095 112 5472
imp 1478 21427
imp 21990 89
imp 21991 89
imp 10884 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 1307 22000
all 22001
imp 22002 89
imp 21250 22003
imp 22004 89
imp 22005 89
imp 21414 22006
imp 22007 89
spec 21986 17 5472
imp 3701 21465
imp 22010 89
imp 22011 89
imp 11117 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 19473 22020
spec 22021 1 5472
mp 18878 22022 21484
intro 22023
gen 22024
mp 22002 21449 22025
intro 22026
mp 22005 21448 22027
intro 22028
mp 22008 22009 22029
intro 22030
mp 21988 21989 22031
intro 22032
mp 4097 5472 22033
mp 21700 5472 5472
mp 19446 22035 21546
intro 22036
mp 21702 22034 22037
intro 22038
mp 21705 21966 22039
intro 22040
mp 21964 21965 22041
intro 22042
intro 22043
mp 21712 5472 21558
intro 22045
dne 22046
mp 21262 22044 22047
intro 22048
intro 22035
intro 22050
mp 21712 5472 22051
intro 22052
dne 22053
mp 21700 22049 22054
intro 22055
mp 21713 5472 5472
intro 22057
intro 22058
mp 21715 5472 22059
intro 22060
dne 22061
mp 21713 22056 22062
intro 22063
mp 21715 5472 21580
intro 22065
dne 22066
mp 21250 22064 22067
intro 22068
mp 21716 22069 5472
mp 21945 5472 22070
intro 22071
gen 22072
mp 21718 5472 22073
intro 22074
dne 22075
mp 21834 5472 22076
intro 22077
gen 22078
mp 21721 21723 22079
intro 22080
dne 22081
intro 22082
mp 1279 5472 5472
intro 22084
intro 22085
mp 1281 5472 22086
intro 22087
dne 22088
mp 1279 22083 22089
intro 22090
mp 1281 5472 9931
intro 22092
dne 22093
mp 1078 22091 22094
intro 22095
mp 1282 5472 5472
intro 22097
intro 22098
mp 1284 5472 22099
intro 22100
dne 22101
mp 1282 22096 22102
intro 22103
mp 1284 5472 21623
intro 22105
dne 22106
mp 371 22104 22107
intro 22108
mp 1285 22109 5472
mp 21711 5472 22110
intro 22111
gen 22112
mp 1287 5472 22113
intro 22114
dne 22115
mp 21692 5472 22116
intro 22117
gen 22118
mp 1290 5472 22119
intro 22120
dne 22121
intro 22122
gen 22123
gen 22124
gen 22125
gen 22126
gen 22127
gen 22128
mp 1664 21648 22129
intro 22130
spec 10006 0 10059
mp 384 22132 5472
mp 371 22133 5472
intro 22134
mp 1046 5472 5472
intro 22136
intro 22137
mp 1048 5472 22138
intro 22139
dne 22140
mp 1046 22135 22141
intro 22142
mp 1048 5472 10066
intro 22144
dne 22145
mp 384 22143 22146
intro 22147
mp 1049 5472 5472
intro 22149
intro 22150
mp 1051 5472 22151
intro 22152
dne 22153
mp 1049 22148 22154
intro 22155
mp 1051 5472 21623
intro 22157
dne 22158
mp 371 22156 22159
intro 22160
mp 1052 22161 5472
mp 589 5472 22162
intro 22163
gen 22164
mp 1054 5472 22165
intro 22166
dne 22167
mp 3137 5472 22168
intro 22169
gen 22170
mp 1057 5472 22171
intro 22172
dne 22173
intro 22174
gen 22175
gen 22176
gen 22177
mp 1062 22131 22178
intro 22179
mp 786 5472 5472
intro 22181
intro 22182
mp 788 5472 22183
intro 22184
dne 22185
mp 786 22135 22186
intro 22187
mp 788 5472 10066
intro 22189
dne 22190
mp 384 22188 22191
intro 22192
mp 789 5472 5472
intro 22194
intro 22195
mp 791 5472 22196
intro 22197
dne 22198
mp 789 22193 22199
intro 22200
mp 791 5472 21623
intro 22202
dne 22203
mp 371 22201 22204
intro 22205
mp 792 22206 5472
mp 589 5472 22207
intro 22208
gen 22209
mp 794 5472 22210
intro 22211
dne 22212
mp 3137 5472 22213
intro 22214
gen 22215
mp 797 5472 22216
intro 22217
dne 22218
intro 22219
gen 22220
gen 22221
gen 22222
gen 22223
gen 22224
mp 804 22180 22225
intro 22226
+ 2634 17
= 22228 240
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
imp 327 22233
imp 22234 89
+ 12687 112
= 22236 522
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
imp 12500 22241
imp 22242 89
= 7 11909
imp 22244 89
all 22245
imp 22246 89
+ 12687 5
= 22248 522
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
imp 22247 22253
imp 22254 89
imp 22255 587
imp 22243 22256
+ 12699 17
= 22258 600
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 11948 22263
imp 22264 89
= 7 11944
imp 22266 89
all 22267
imp 22268 89
+ 12699 5
= 22270 600
imp 22271 89
all 22272
imp 22273 89
imp 22274 89
imp 22269 22275
imp 22276 89
imp 22277 104
imp 22265 22278
all 22279
= 267 392
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 265 22285
imp 22286 89
= 279 392
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
imp 278 22292
imp 22293 89
imp 22294 104
imp 22287 22295
all 22296
all 22297
spec 291 127 5472
spec 22298 293 22299
spec 22280 5 22300
spec 22257 1 22301
+ 11914 5
= 522 22303
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 22247 22308
imp 22309 89
imp 22310 22255
+ 12721 5
= 22312 600
imp 22313 89
all 22314
imp 22315 89
imp 22316 89
imp 2681 22317
imp 22318 89
imp 2690 22319
all 22320
= 392 300
imp 22322 89
all 22323
imp 22324 89
imp 22325 89
imp 298 22326
imp 22327 89
= 309 392
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
imp 298 22333
imp 22334 89
imp 22328 22335
all 22336
all 22337
spec 320 127 5472
spec 22338 112 22339
spec 22321 17 22340
spec 22311 5 22341
mp 336 22342 5472
mp 22235 22302 22343
spec 22311 1 22341
mp 348 22345 5472
mp 17263 22344 22346
intro 22347
intro 22348
gen 22349
gen 22350
gen 22351
gen 22352
gen 22353
mp 355 22227 22354
intro 22355
mp 306 5472 17313
intro 22357
dne 22358
mp 298 5472 22359
spec 22230 1 5472
= 17325 1
subst 22362 300 127 12437 17332
mp 310 22361 22363
intro 22364
mp 22232 5472 22365
intro 22366
gen 22367
mp 303 12430 22368
intro 22369
dne 22370
mp 313 22360 22371
intro 22372
intro 22373
gen 22374
gen 22375
gen 22376
gen 22377
mp 321 22356 22378
intro 22379
imp 251 89
all 22381
= 247 17471
= 8970 11602
imp 22384 6869
spec 8979 17 8980
spec 22385 246 22386
+ 9336 127
= 22388 1
+ 9324 112
+ 9336 112
= 22390 22391
imp 2479 587
imp 121 22393
spec 214 5 5472
spec 22394 1 22395
= 372 241
imp 22397 89
all 22398
imp 22399 89
= 239 523
imp 22401 89
all 22402
imp 22403 89
+ 2338 112
= 22405 522
+ 9324 127
= 22407 522
imp 22408 204
imp 22406 22409
imp 22404 22410
= 449 601
imp 22412 89
all 22413
imp 22414 89
+ 524 127
= 22416 600
* 523 1
+ 22418 240
= 22419 600
imp 22420 204
imp 22417 22421
imp 22415 22422
all 22423
= 2036 1551
imp 22425 89
all 22426
imp 22427 89
+ 3501 240
= 22429 392
* 601 1
+ 22431 17
= 22432 392
imp 22433 204
imp 22430 22434
imp 22428 22435
all 22436
all 22437
= 239 725
imp 22439 89
all 22440
imp 22441 89
+ 3060 112
= 22443 724
* 1551 1
+ 22445 17
= 22446 724
imp 22447 204
imp 22444 22448
imp 22442 22449
all 22450
all 22451
all 22452
= 247 614
= 250 614
imp 22455 204
imp 22454 22456
imp 245 22457
all 22458
all 22459
all 22460
all 22461
spec 259 240 5472
spec 22462 127 22463
spec 22453 17 22464
spec 22438 112 22465
spec 22424 1 22466
spec 22411 5 22467
mp 22400 22468 5472
mp 251 22469 5472
mp 248 22470 5472
mp 108 22396 22471
= 449 523
imp 22473 89
all 22474
imp 22475 89
= 22388 522
= 22390 522
imp 22478 2479
imp 22477 22479
imp 22476 22480
= 2036 601
imp 22482 89
all 22483
imp 22484 89
+ 524 240
= 22486 600
+ 22418 127
= 22488 600
imp 22489 204
imp 22487 22490
imp 22485 22491
all 22492
= 602 1551
imp 22494 89
all 22495
imp 22496 89
+ 3501 522
= 22498 392
imp 22499 22434
imp 22497 22500
all 22501
all 22502
spec 22453 112 22464
spec 22503 17 22504
spec 22493 5 22505
spec 22481 1 22506
mp 245 22507 5472
mp 248 22508 5472
mp 251 22509 5472
mp 204 22472 22510
subst 6382 5 1 22511 6621
subst 6624 1 5 22512 6724
refl 17471
law 22514
subst 22392 5 1 22513 22515
= 1 22405
refl 250
law 22518
subst 22517 250 240 5472 22519
subst 6871 250 17471 22516 22520
subst 22389 240 17471 22521 5472
mp 22383 22387 22522
mp 6791 5472 22523
intro 22524
gen 22525
mp 22382 5472 22526
intro 22527
dne 22528
mp 37 5472 22529
intro 22530
gen 22531
mp 270 5472 22532
intro 22533
dne 22534
intro 22535
mp 283 5472 5472
intro 22537
intro 22538
mp 285 5472 22539
intro 22540
dne 22541
mp 283 22536 22542
intro 22543
mp 285 5472 17551
intro 22545
dne 22546
mp 278 22544 22547
intro 22548
mp 286 22549 5472
intro 22550
mp 271 5472 5472
intro 22552
intro 22553
mp 273 5472 22554
intro 22555
dne 22556
mp 271 22551 22557
intro 22558
mp 265 5472 5472
intro 22560
intro 22561
mp 273 5472 22562
intro 22563
dne 22564
mp 265 22559 22565
intro 22566
mp 274 22567 5472
intro 22568
intro 22569
gen 22570
gen 22571
gen 22572
gen 22573
mp 292 22380 22574
intro 22575
s 22388
+ 22577 1
= 22578 22388
imp 22579 89
all 22580
imp 22581 89
spec 181 247 5472
+ 22405 1
= 22584 22388
imp 22585 89
all 22586
imp 22587 89
= 22578 22405
imp 22589 89
all 22590
imp 22591 89
+ 9880 240
s 22593
+ 22594 1
* 523 17
+ 22596 127
= 22595 22597
imp 22598 89
all 22599
imp 22600 89
+ 22597 1
= 22602 5
imp 22603 89
all 22604
imp 22605 89
= 22595 5
imp 22607 89
all 22608
imp 22609 89
imp 22606 22610
imp 22601 22611
* 601 127
+ 22613 522
s 22614
+ 22615 1
= 22616 17
imp 22617 89
all 22618
imp 22619 89
= 22616 5
imp 22621 89
all 22622
imp 22623 89
imp 108 22624
imp 22620 22625
all 22626
s 247
spec 125 22628 5472
spec 22627 250 22629
spec 22612 247 22630
+ 9336 241
+ 22632 1
= 22633 22405
imp 22634 89
all 22635
imp 22636 89
= 22578 22632
imp 22638 89
all 22639
imp 22640 89
+ 9880 523
= 22595 22642
imp 22643 89
all 22644
imp 22645 89
+ 22642 1
= 22647 5
imp 22648 89
all 22649
imp 22650 89
imp 22651 22610
imp 22646 22652
spec 22627 17507 22629
spec 22653 250 22654
+ 9336 238
+ 22656 1
= 22657 22632
imp 22658 89
all 22659
imp 22660 89
= 22578 22656
imp 22662 89
all 22663
imp 22664 89
+ 9880 241
= 22595 22666
imp 22667 89
all 22668
imp 22669 89
+ 22666 1
= 22671 5
imp 22672 89
all 22673
imp 22674 89
imp 22675 22610
imp 22670 22676
+ 246 261
spec 22627 22678 22629
spec 22677 17507 22679
= 22628 22678
= 22577 1
imp 22682 22610
spec 110 22628 5472
spec 22683 22678 22684
= 1 22656
addS 246 112
law 22687
refl 22678
law 22689
subst 22686 22678 22628 22688 22690
mp 22681 22685 22691
mp 22665 22680 22692
+ 9336 1
= 22694 9336
imp 22695 89
all 22696
imp 22697 89
+ 9880 1
= 22699 9880
imp 22700 89
all 22701
imp 22702 89
+ 9880 5
= 22671 22704
imp 22705 89
all 22706
imp 22707 89
imp 7629 22708
imp 22703 22709
+ 22613 1
= 22711 22613
imp 22712 89
all 22713
imp 22714 89
+ 22613 17
+ 22716 1
+ 22613 5
= 22717 22718
imp 22719 89
all 22720
imp 22721 89
imp 108 22722
imp 22715 22723
all 22724
+ 10913 1
= 22726 112
imp 22727 89
all 22728
imp 22729 89
+ 10913 17
+ 22731 1
= 22732 135
imp 22733 89
all 22734
imp 22735 89
imp 108 22736
imp 22730 22737
all 22738
all 22739
spec 144 246 5472
spec 22740 246 22741
spec 22725 261 22742
spec 22710 238 22743
spec 92 246 5472
mp 22698 22744 22745
mp 245 22746 5472
mp 22661 22693 22747
mp 22641 22655 22748
+ 2338 1
= 22750 22405
imp 22751 89
all 22752
imp 22753 89
= 22633 2338
imp 22755 89
all 22756
imp 22757 89
= 22647 22596
imp 22759 89
all 22760
imp 22761 89
+ 22596 1
= 22763 5
imp 22764 89
all 22765
imp 22766 89
imp 22767 22651
imp 22762 22768
+ 22613 601
+ 22770 1
= 22771 17
imp 22772 89
all 22773
imp 22774 89
= 22771 5
imp 22776 89
all 22777
imp 22778 89
imp 108 22779
imp 22775 22780
all 22781
spec 125 17507 5472
spec 22782 249 22783
spec 22769 250 22784
* 241 168
+ 22786 1
= 22787 2338
imp 22788 89
all 22789
imp 22790 89
= 22633 22786
imp 22792 89
all 22793
imp 22794 89
* 523 261
= 22647 22796
imp 22797 89
all 22798
imp 22799 89
+ 22796 1
= 22801 5
imp 22802 89
all 22803
imp 22804 89
imp 22805 22651
imp 22800 22806
spec 22782 17503 22783
spec 22807 249 22808
= 17507 17503
= 22632 1
imp 22811 22651
spec 110 17507 5472
spec 22812 17503 22813
= 1 22786
mulS 238 5
law 22816
refl 17503
law 22818
subst 22815 17503 17507 22817 22819
mp 22810 22814 22820
mp 22795 22809 22821
= 22801 524
imp 22823 89
all 22824
imp 22825 89
imp 9708 22826
imp 9879 22827
* 601 17
+ 22829 1
= 22830 3501
imp 22831 89
all 22832
imp 22833 89
imp 108 22834
imp 20151 22835
all 22836
= 1552 112
imp 22838 89
all 22839
imp 22840 89
* 1551 17
+ 22842 1
= 22843 148
imp 22844 89
all 22845
imp 22846 89
imp 108 22847
imp 22841 22848
all 22849
all 22850
spec 157 238 5472
spec 22851 238 22852
spec 22837 6 22853
spec 22828 1 22854
mp 9875 22855 9914
mp 186 22856 5472
mp 22791 22822 22857
mp 22758 22785 22858
= 250 250
spec 22752 17 5472
mp 22860 22861 22519
intro 22862
mp 22754 22859 22863
mp 22637 22749 22864
mp 22592 22631 22865
= 250 247
= 22405 1
imp 22868 22606
spec 110 250 5472
spec 22869 247 22870
= 1 22388
refl 247
law 22873
subst 22872 247 240 5472 22874
subst 22868 240 247 22875 5472
mp 22867 22871 22876
mp 22588 22866 22877
mp 22582 22583 22878
intro 22879
mp 186 22880 18217
intro 22881
dne 22882
intro 22883
intro 22884
intro 22885
gen 22886
gen 22887
gen 22888
gen 22889
gen 22890
gen 22891
mp 260 22576 22892
intro 22893
imp 6624 89
spec 209 5 14962
imp 2487 2479
spec 206 5 5472
spec 22897 1 22898
mp 200 22899 5472
mp 204 22896 22900
spec 17820 1 17821
subst 6624 1 5 5472 6724
mp 104 22902 22903
mp 108 5472 22904
intro 22905
mp 22895 22901 22906
intro 22907
gen 22908
gen 22909
mp 237 22894 22910
intro 22911
imp 117 89
= 221 220
* 112 193
= 220 22915
= 17 112
imp 22916 22917
imp 3142 22918
= 22915 221
= 112 5
imp 22920 22921
imp 12582 22922
all 22923
spec 226 5 5472
spec 22924 17 22925
spec 22919 1 22926
imp 17648 2547
spec 206 17 5472
spec 22928 5 22929
mp 22913 22930 5472
mp 2558 22927 22931
* 112 6
= 1 22933
refl 220
law 22935
subst 22934 220 221 5472 22936
mp 22914 22932 22937
subst 6382 5 17 22938 6621
mp 37 5472 22939
intro 22940
= 22915 220
imp 22942 6791
imp 132 22943
* 127 193
= 22945 221
= 127 5
imp 22946 22947
imp 11592 22948
all 22949
spec 226 17 5472
spec 22950 5 22951
spec 22944 1 22952
mp 117 22953 5472
mp 222 22954 5472
mp 37 5472 22955
intro 22956
mp 22913 22941 22957
intro 22958
dne 22959
intro 22960
gen 22961
gen 22962
gen 22963
mp 230 22912 22964
intro 22965
= 16911 0
= 127 128
= 1 13292
refl 14114
law 22970
subst 22969 14114 112 14118 22971
subst 22968 0 1 17229 22972
subst 6368 113 17 5472 22973
intro 22974
= 17509 0
= 13778 0
imp 22977 191
spec 218 64 5472
spec 22978 1 22979
+ 7767 5
= 22981 1
= 1 17657
mulS 1 5
law 22984
refl 16911
law 22986
subst 22983 16911 17509 22985 22987
subst 22982 16911 0 5472 22988
mp 22976 22980 22989
mp 191 22975 22990
intro 22991
+ 22933 16911
+ 22933 0
= 22993 22994
+ 1 17657
= 22996 15717
= 17657 0
imp 22997 22998
+ 1 17662
= 23000 13
= 17662 5
imp 23001 23002
all 23003
spec 46 16911 5472
spec 23004 0 23005
spec 22999 22933 23006
* 127 168
+ 23008 17657
= 23009 1
* 113 6
* 11407 168
= 23012 1
* 17 6
* 112 168
= 23015 1
+ 23008 0
= 1 23017
add0 22933
law 23019
refl 22994
law 23021
subst 23018 22994 22933 23020 23022
= 1 23008
refl 22933
law 23025
subst 23024 22933 23014 5472 23026
subst 23016 22933 22994 23023 23027
* 1 168
= 23012 23029
refl 23011
law 23031
subst 23030 113 17 5472 23032
subst 23013 23014 22994 23028 23033
+ 13738 112
+ 64 23035
+ 1 23036
= 1 23012
* 11602 13274
+ 5 127
* 23040 15664
= 23041 1
+ 1 64
+ 23043 23035
+ 15944 1
+ 5 13778
= 23045 23046
spec 22 64 13056
spec 23047 23035 23048
* 1 13274
* 112 13274
+ 23050 23051
* 5 15664
* 127 15664
+ 23053 23054
= 23055 1
+ 23043 23051
+ 15944 23054
= 23058 23045
= 23054 1
+ 112 13738
spec 13511 13738 13512
+ 13948 148
* 127 51
+ 23064 146
= 23065 1
+ 112 148
+ 127 146
= 23068 128
refl 23067
law 23070
subst 23069 148 13738 14491 23071
= 23065 16254
spec 53 112 5472
refl 23063
law 23075
subst 23073 13948 112 23074 23076
subst 23066 23067 23061 23072 23077
* 127 356
+ 23064 2330
= 23079 23080
spec 16022 51 16023
spec 23081 5 23082
subst 23060 23063 23061 23078 23083
subst 23060 23061 23035 23062 23084
refl 23057
law 23086
subst 23059 23051 23035 23085 23087
+ 1 23054
= 23055 23089
= 23053 1
+ 52 64
+ 13107 7767
+ 1 7767
= 23093 23094
refl 23092
law 23096
subst 23095 52 1 13169 23097
spec 13176 5 13177
subst 23091 23092 23043 23098 23099
refl 23052
law 23101
subst 23090 23050 23043 23100 23102
subst 23056 23057 23044 23088 23103
* 23040 1
+ 59 2330
= 23105 23106
spec 79 112 13187
spec 23107 13274 23108
subst 23042 23052 23044 23104 23109
subst 23042 23044 23037 23049 23110
* 11602 6
* 23040 168
= 23113 23105
refl 23112
law 23115
subst 23114 6 13274 15701 23116
spec 13511 1 13512
subst 23030 113 11602 23118 23032
subst 23013 23112 23039 23117 23119
subst 23013 23039 23037 23111 23120
subst 23038 23011 23037 23121 23032
+ 23035 23043
+ 6370 127
+ 23124 15944
= 23125 1
+ 64 112
+ 1 23127
+ 13738 23128
+ 7767 127
+ 5 23130
+ 6370 23131
= 23132 1
+ 13738 23127
+ 1 23134
+ 6370 23130
+ 5 23136
= 23137 8
+ 6370 13778
+ 7767 15115
= 23139 23140
spec 16146 64 16147
spec 23141 112 23142
refl 23135
law 23144
subst 23138 23134 23036 23143 23145
spec 16146 1 16147
spec 15117 23127 23147
subst 23133 23135 23037 23146 23148
+ 112 23043
+ 13738 23150
+ 127 15944
+ 6370 23152
= 23153 15115
= 23152 1
+ 112 64
+ 1 23156
+ 127 7767
+ 5 23158
= 23159 8
spec 13511 64 13512
refl 23157
law 23162
subst 23160 23156 23127 23161 23163
spec 13533 64 13534
subst 23155 23157 23128 23164 23165
refl 23151
law 23167
subst 23154 23150 23128 23166 23168
+ 23124 1
+ 6370 128
= 23170 23171
+ 6380 5
+ 23173 1
= 23174 16142
all 23175
spec 23 13738 5472
spec 23176 112 23177
spec 23172 23043 23178
subst 23126 23151 23129 23169 23179
subst 23126 23129 23037 23149 23180
+ 23035 16911
+ 23124 17657
= 23183 23170
= 17657 1
= 17657 59
subst 23186 6 13274 15701 22987
subst 23185 23050 23043 23100 23187
refl 23182
law 23189
subst 23184 16911 23043 23188 23190
= 23009 22996
= 23008 1
= 23008 2330
subst 23194 6 13274 15701 23026
subst 23193 23051 23035 23085 23195
refl 22993
law 23197
subst 23192 22933 23035 23196 23198
subst 23010 23182 23123 23191 23199
subst 23010 23123 23037 23181 23200
subst 23010 23037 23011 23122 23201
subst 23010 23011 22994 23034 23202
mp 22995 23007 23203
mp 22967 22992 23204
mp 6791 5472 23205
intro 23206
gen 23207
mp 116 5472 23208
intro 23209
dne 23210
intro 23211
intro 23212
gen 23213
gen 23214
gen 23215
mp 227 22966 23216
intro 23217
+ 5 193
= 23219 0
= 193 0
imp 23220 23221
imp 217 23222
all 23223
= 15717 0
= 0 0
imp 23225 23226
ind 217
refl 0
law 23229
intro 23230
mp 23227 23228 23231
= 9 0
nz 8
law 23234
= 755 1
+ 17 6
= 1 23237
addS 5 1
law 23239
refl 23219
law 23241
subst 23238 23219 9 23240 23242
subst 23236 23219 0 5472 23243
mp 23233 23235 23244
intro 23245
dne 23246
intro 23247
intro 23248
gen 23249
mp 23224 23232 23250
gen 23251
mp 219 23218 23252
intro 23253
spec 9721 1 9722
spec 14730 5 23255
spec 10734 1 10735
mp 108 23257 5472
mp 187 23258 5472
mp 186 23256 23259
mp 204 23260 5472
mp 11846 11847 23261
intro 23262
dne 23263
intro 23264
intro 23265
gen 23266
gen 23267
mp 215 23254 23268
intro 23269
mp 192 17226 5472
spec 3134 1 5472
+ 238 5
= 23273 1
= 1 133
refl 135
law 23276
subst 23275 135 17 5472 23277
subst 6987 17 135 23278 7146
= 23273 128
+ 51 11602
+ 112 193
+ 127 6
= 1 23283
= 23283 1
+ 112 356
+ 127 13274
= 23287 1
+ 51 113
+ 51 11407
= 23290 356
refl 23289
law 23292
subst 23291 113 11602 23118 23293
+ 127 356
+ 51 128
= 23295 23296
spec 13523 51 13524
spec 23297 1 23298
subst 23288 23289 23281 23294 23299
= 23283 128
refl 23282
law 23302
subst 23301 193 356 15731 23303
subst 23285 23286 23281 23300 23304
subst 23284 23282 23281 23305 23303
+ 13903 1
+ 13256 5
= 23308 1
+ 13256 1
= 23310 23296
spec 15130 112 15131
spec 23311 1 23312
subst 23309 23289 23281 23294 23313
= 23273 13
refl 372
law 23316
subst 23315 261 13903 14128 23317
subst 23274 23307 23281 23314 23318
subst 23274 23281 23282 23306 23319
subst 23280 193 5 16465 23320
subst 23274 135 17 23279 23321
mp 3099 23272 23322
intro 23323
mp 3136 5472 23324
intro 23325
gen 23326
mp 196 23271 23327
intro 23328
dne 23329
mp 3102 5472 23330
intro 23331
= 112 113
= 1 14114
refl 15687
law 23335
subst 23334 15687 17 16092 23336
subst 23333 0 1 17229 23337
subst 7051 25 5 5472 23338
mp 37 5472 23339
intro 23340
dne 23341
mp 3102 5472 23342
intro 23343
mp 192 23332 23344
intro 23345
dne 23346
mp 3102 5472 23347
intro 23348
gen 23349
mp 107 5472 23350
intro 23351
dne 23352
intro 23353
intro 23354
gen 23355
gen 23356
mp 211 23270 23357
intro 23358
= 8 168
imp 23360 89
all 23361
imp 23362 89
imp 2410 23363
all 23364
imp 206 23365
all 23366
imp 97 89
imp 23368 17587
all 23369
ind 206
mp 97 5472 14736
intro 23372
dne 23373
intro 23374
gen 23375
mp 23370 23371 23376
= 25 261
imp 23378 89
all 23379
imp 23380 89
spec 175 1 5472
spec 174 17 23382
spec 22928 1 5472
= 239 6
imp 23385 89
all 23386
imp 23387 89
imp 2723 23388
spec 175 17 5472
spec 23389 1 23390
mp 121 23391 5472
subst 9718 193 5 16465 23392
mp 3102 5472 23393
intro 23394
mp 2487 23384 23395
mp 2479 23383 23396
subst 17644 193 5 16465 23397
mp 23381 5472 23398
intro 23399
gen 23400
mp 196 23271 23401
intro 23402
dne 23403
mp 23363 5472 23404
intro 23405
spec 97 6 5472
subst 17571 0 1 17229 23407
mp 23363 5472 23408
intro 23409
mp 192 23406 23410
intro 23411
dne 23412
intro 23413
gen 23414
intro 23415
gen 23416
mp 23367 23377 23417
mp 207 23359 23418
intro 23419
imp 23221 89
= 6 193
imp 23422 89
all 23423
imp 23424 89
imp 23421 23425
imp 198 23426
all 23427
imp 23226 89
= 0 193
imp 23430 89
all 23431
imp 23432 89
imp 23429 23433
ind 198
mp 23226 5472 23230
intro 23436
dne 23437
intro 23438
mp 23434 23435 23439
= 193 193
spec 23423 1 5472
refl 193
law 23443
mp 23441 23442 23444
intro 23445
intro 23446
intro 23447
gen 23448
mp 23428 23440 23449
mp 199 23420 23450
intro 23451
mp 186 23256 5472
spec 110 1 5472
spec 109 5 23454
subst 6382 5 1 5472 6621
mp 6624 23455 23456
mp 204 23453 23457
mp 11846 11847 23458
intro 23459
intro 23460
gen 23461
gen 23462
mp 190 23452 23463
intro 23464
nz 1
law 23466
= 23219 15685
+ 1 6
= 23469 15717
= 6 0
imp 23470 23471
+ 1 168
= 23473 13
= 168 5
imp 23474 23475
all 23476
spec 46 193 5472
spec 23477 0 23478
spec 23472 5 23479
= 23237 1
= 1 15687
refl 15685
law 23483
subst 23482 15685 5 15691 23484
subst 15663 5 15685 23485 5472
+ 17 13274
= 23487 1
+ 17 356
= 23489 15673
spec 13364 51 13365
spec 23490 1 23491
subst 23488 14592 15660 15671 23492
= 23237 25
subst 23494 193 356 15731 23242
subst 23481 14591 15660 23493 23495
subst 23481 15660 7 15706 23496
subst 23481 7 15685 23486 23497
mp 23468 23480 23498
mp 23221 23467 23499
mp 89 5472 23500
intro 23501
gen 23502
mp 179 5472 23503
intro 23504
dne 23505
intro 23506
gen 23507
mp 182 23465 23508
intro 23509
spec 17928 1 5472
+ 261 5
= 23512 193
= 1 135
refl 25
law 23515
subst 23514 25 5 5472 23516
subst 6382 5 25 23517 6621
= 23512 1
+ 51 42
s 25
s 135
= 1 23522
= 23522 1
+ 42 51
+ 5 112
+ 23526 51
= 23527 1
+ 1 15664
spec 14593 17 14595
+ 1 15682
+ 5 14110
= 23532 8
refl 23531
law 23534
subst 23533 15682 15664 16087 23535
+ 23526 1
= 23537 13362
spec 22 17 13056
spec 23538 51 23539
subst 23528 23531 23529 23536 23540
subst 23528 23529 23520 23530 23541
s 42
= 1 23527
+ 42 0
s 23545
+ 23526 0
s 23547
= 23548 193
add0 42
law 23550
refl 23546
law 23552
subst 23549 23545 42 23551 23553
addS 42 0
law 23555
subst 23528 23546 23543 23554 23556
refl 23525
law 23558
subst 23544 23525 23543 23557 23559
= 23522 193
spec 11603 1 11604
refl 23521
law 23563
subst 23561 25 42 23562 23564
subst 23524 23543 23525 23560 23565
subst 23524 23525 23520 23542 23566
subst 23523 23521 23520 23567 23564
+ 13903 5
= 23569 1
+ 51 135
= 23571 356
refl 15673
law 23573
subst 23572 25 42 23562 23574
= 23307 23289
spec 15130 17 15131
spec 23576 1 23577
subst 23570 15673 23520 23575 23578
= 23512 13
refl 169
law 23581
subst 23580 168 15664 16102 23582
subst 23519 15672 23520 23579 23583
subst 23519 23520 23521 23568 23584
subst 23513 25 5 23518 23585
mp 170 23511 23586
intro 23587
mp 17930 5472 23588
intro 23589
gen 23590
mp 107 5472 23591
intro 23592
dne 23593
intro 23594
gen 23595
gen 23596
mp 176 23510 23597
intro 23598
spec 130 1 5472
+ 113 5
= 23601 18
= 13827 113
= 11407 112
imp 23603 23604
= 11281 8
= 11280 5
imp 23606 23607
all 23608
spec 40 113 5472
spec 23609 17 23610
spec 23605 5 23611
+ 11407 17
= 23613 1
+ 1 23526
+ 133 5
= 1 23616
= 23616 1
+ 17 127
+ 23619 5
= 23620 1
+ 5 11602
spec 32 112 13380
+ 17 11407
= 23624 25
refl 13362
law 23626
subst 23625 113 11602 23118 23627
+ 23619 1
+ 17 128
= 23629 23630
spec 13014 112 13015
spec 23631 1 23632
subst 23621 13362 23622 23628 23633
subst 23621 23622 23615 23623 23634
= 23616 13
spec 13511 5 13512
refl 159
law 23638
subst 23636 135 23526 23637 23639
subst 23618 23537 23615 23635 23640
subst 23617 159 23615 23641 23639
+ 11602 5
+ 23040 17
= 23644 1
+ 1 135
+ 5 133
= 23647 8
refl 23646
law 23649
subst 23648 135 23526 23637 23650
+ 23040 1
= 23652 13532
spec 22 112 13056
spec 23653 5 23654
subst 23645 23646 23615 23651 23655
= 23613 42
refl 23601
law 23658
subst 23657 113 11602 23118 23659
subst 23614 23643 23615 23656 23660
subst 23614 23615 159 23642 23661
subst 23614 159 18 5472 23662
mp 23602 23612 23663
mp 114 23600 23664
intro 23665
mp 132 5472 23666
intro 23667
gen 23668
mp 162 5472 23669
intro 23670
dne 23671
intro 23672
gen 23673
gen 23674
gen 23675
mp 167 23599 23676
intro 23677
+ 6371 1
= 23679 146
imp 23680 89
all 23681
imp 23682 89
* 522 127
+ 23684 1
= 23685 6371
imp 23686 89
all 23687
imp 23688 89
+ 13738 2330
+ 6371 23690
= 23691 146
spec 23687 23690 5472
+ 6370 64
+ 23684 23694
= 23695 6878
= 1 12905
refl 2639
law 23698
subst 23697 2639 127 5472 23699
subst 6874 127 2639 23700 6876
* 12905 5
+ 6370 23702
+ 23684 23703
* 12905 1
= 23704 23705
= 1 11407
refl 113
law 23708
subst 23707 113 17 5472 23709
subst 6987 17 113 23710 7146
= 23704 1
+ 13738 6380
+ 6373 23713
+ 64 23714
* 2639 113
* 12905 11407
= 1 23717
= 23717 1
+ 5 240
* 23720 11602
+ 17 522
* 23722 23040
= 23723 1
+ 64 13738
+ 6373 6380
+ 23725 23726
+ 7767 6370
* 127 522
+ 8488 23729
+ 23728 23730
= 23731 1
+ 13738 23726
+ 64 23733
+ 6370 23730
+ 7767 23735
= 23736 13778
+ 6370 12984
+ 8488 15115
= 23738 23739
spec 16146 6373 16147
spec 23740 6380 23741
refl 23734
law 23743
subst 23737 23733 23714 23742 23744
+ 23728 1
= 23746 23140
spec 13894 13738 13895
spec 23747 23726 23748
subst 23732 23734 23715 23745 23749
* 5 11602
* 240 11602
+ 23751 23752
* 17 23040
* 522 23040
+ 23754 23755
= 23756 1
+ 23725 23752
+ 23728 23755
= 23759 23746
= 23755 1
+ 4231 6371
+ 8496 23684
= 23763 1
+ 6373 6371
+ 8488 23684
= 23766 12984
spec 7778 112 7779
refl 23765
law 23769
subst 23767 6371 6380 23768 23770
+ 1 23684
= 23763 23772
refl 23762
law 23774
subst 23773 4231 6373 13596 23775
subst 23764 23765 23726 23771 23776
* 522 8
+ 8496 4421
= 23778 23779
= 19962 19963
all 23781
spec 74 240 5472
spec 23782 1 23783
spec 23780 112 23784
subst 23761 23762 23726 23777 23785
refl 23758
law 23787
subst 23760 23752 23726 23786 23788
+ 1 23755
= 23756 23790
= 23754 1
+ 59 13738
+ 69 6370
= 23794 15966
refl 23793
law 23796
subst 23795 59 64 15175 23797
spec 13124 1 13125
spec 72 112 23799
subst 23792 23793 23725 23798 23800
refl 23753
law 23802
subst 23791 23751 23725 23801 23803
subst 23757 23758 23727 23789 23804
* 23722 1
+ 70 4421
= 23806 23807
* 135 1
+ 2397 59
= 23809 23810
all 23811
spec 80 5 5472
spec 23812 240 23813
spec 23808 11602 23814
subst 23724 23753 23727 23805 23815
subst 23724 23727 23715 23750 23816
* 23720 113
* 23722 11407
= 23819 23806
refl 23818
law 23821
subst 23820 113 11602 23118 23822
* 1 11407
= 23717 23824
spec 13218 5 13219
refl 23716
law 23827
subst 23825 2639 23720 23826 23828
subst 23719 23818 23721 23823 23829
subst 23719 23721 23715 23817 23830
subst 23718 23716 23715 23831 23828
+ 6373 13738
+ 64 23833
+ 6380 23834
+ 8488 6370
+ 7767 23836
+ 23729 23837
= 23838 1
+ 6380 23833
+ 64 23840
+ 23729 23836
+ 7767 23842
= 23843 13778
= 23842 1
+ 6380 13738
+ 6373 23846
+ 23729 6370
+ 8488 23848
= 23849 12984
+ 23729 1
+ 1 23729
= 23851 23852
spec 15 6380 5472
spec 23853 13738 23854
refl 23847
law 23856
subst 23850 23846 23713 23855 23857
+ 23729 12984
+ 8488 23851
= 23859 23860
* 240 600
+ 23862 8
+ 23862 1
+ 5 23864
= 23863 23865
all 23866
spec 34 6380 5472
spec 23867 6373 23868
spec 23861 13738 23869
subst 23845 23847 23714 23858 23870
refl 23841
law 23872
subst 23844 23840 23714 23871 23873
+ 23729 13778
+ 7767 23851
= 23875 23876
spec 23867 64 23868
spec 23877 23833 23878
subst 23839 23841 23715 23874 23879
* 2639 1
+ 13738 23881
+ 6380 23882
+ 23729 23703
= 23884 23851
= 23703 1
+ 64 6373
+ 13738 23887
+ 7767 8488
+ 6370 23889
= 23890 1
+ 13738 6373
+ 64 23892
+ 6370 8488
+ 7767 23894
= 23895 13778
spec 15967 6373 15968
refl 23893
law 23898
subst 23896 23892 23833 23897 23899
spec 23141 6373 23142
subst 23891 23893 23834 23900 23901
= 23703 15115
= 23702 1
* 23720 1
* 23722 5
= 23906 1
+ 59 4231
+ 69 8496
= 23909 1
+ 64 4231
+ 7767 8496
= 23912 13778
refl 23911
law 23914
subst 23913 4231 6373 13596 23915
= 23909 13600
refl 23908
law 23918
subst 23917 59 64 15175 23919
subst 23910 23911 23887 23916 23920
spec 23808 1 23814
subst 23907 23908 23887 23921 23922
= 23702 64
refl 23881
law 23925
subst 23924 2639 23720 23826 23926
subst 23904 23905 23887 23923 23927
refl 23882
law 23929
subst 23903 23881 23887 23928 23930
subst 23886 23888 23834 23902 23931
refl 23883
law 23933
subst 23885 23882 23834 23932 23934
+ 1 23703
= 23704 23936
+ 6371 23882
refl 23938
law 23939
subst 23937 6371 6380 23768 23940
subst 23712 23883 23835 23935 23941
subst 23712 23835 23715 23880 23942
subst 23712 23715 23716 23832 23943
subst 23706 113 17 23711 23944
subst 23696 2639 127 23701 23945
mp 23692 23693 23946
intro 23947
mp 23689 5472 23948
intro 23949
gen 23950
mp 116 5472 23951
intro 23952
dne 23953
mp 23683 5472 23954
intro 23955
gen 23956
mp 131 5472 23957
intro 23958
dne 23959
intro 23960
intro 23961
gen 23962
gen 23963
gen 23964
gen 23965
mp 158 23678 23966
intro 23967
+ 3017 1
= 23969 133
imp 23970 89
all 23971
imp 23972 89
+ 522 127
+ 23974 1
= 23975 3017
imp 23976 89
all 23977
imp 23978 89
+ 3017 8
= 23980 133
spec 23977 8 5472
+ 23974 18
= 23983 11602
+ 12905 1
= 23983 23985
= 23983 1
+ 112 240
+ 5 23988
+ 1 23989
+ 2639 113
+ 12905 11407
= 1 23992
= 23992 1
+ 23720 11602
+ 23722 23040
= 23996 1
+ 1 23988
+ 5 23998
spec 32 23988 13380
+ 240 11602
+ 5 24001
+ 522 23040
+ 17 24003
= 24004 25
= 24003 1
+ 1 3017
+ 5 23974
= 24008 8
spec 13218 112 13219
refl 24007
law 24011
subst 24009 3017 23988 24010 24012
+ 522 8
+ 5 812
= 24014 24015
+ 600 8
+ 5 1941
= 24017 24018
all 24019
spec 34 240 5472
spec 24020 1 24021
spec 24016 112 24022
subst 24006 24007 23998 24013 24023
refl 24002
law 24025
subst 24005 24001 23998 24024 24026
+ 23722 1
+ 17 812
= 24028 24029
spec 13014 240 13015
spec 24030 11602 24031
subst 23997 24002 23999 24027 24032
subst 23997 23999 23990 24000 24033
+ 23720 113
+ 23722 11407
= 24036 24028
refl 24035
law 24038
subst 24037 113 11602 23118 24039
+ 1 11407
= 23992 24041
refl 23991
law 24043
subst 24042 2639 23720 23826 24044
subst 23994 24035 23995 24040 24045
subst 23994 23995 23990 24034 24046
subst 23993 23991 23990 24047 24044
+ 23988 13
+ 127 522
+ 24050 13065
= 24051 1
+ 1 23720
+ 112 24053
+ 5 23722
+ 127 24055
= 24056 1
+ 112 23720
+ 1 24058
+ 127 23722
+ 5 24060
= 24061 8
+ 127 25
= 24063 23630
spec 13523 5 13524
spec 24064 240 24065
refl 24059
law 24067
subst 24062 24058 23989 24066 24068
spec 13533 23720 13534
subst 24057 24059 23990 24069 24070
+ 240 13
+ 112 24072
+ 522 13065
+ 127 24074
= 24075 128
= 24074 1
+ 1 2639
+ 5 12905
= 24079 8
refl 24078
law 24081
subst 24080 2639 23720 23826 24082
spec 24016 5 24022
subst 24077 24078 24053 24083 24084
refl 24073
law 24086
subst 24076 24072 24053 24085 24087
+ 24050 1
+ 127 812
= 24089 24090
+ 2639 1
= 24092 13520
all 24093
spec 23 112 5472
spec 24094 240 24095
spec 24091 13 24096
subst 24052 24073 24054 24088 24097
subst 24052 24054 23990 24071 24098
+ 23988 8
+ 24050 18
= 24101 24089
refl 24100
law 24103
subst 24102 8 13 13322 24104
+ 1 18
= 23983 24106
refl 23980
law 24108
subst 24107 3017 23988 24010 24109
subst 23987 24100 24049 24105 24110
subst 23987 24049 23990 24099 24111
subst 23987 23990 23991 24048 24112
subst 23986 113 17 23711 24113
subst 23984 2639 127 23701 24114
mp 23981 23982 24115
intro 24116
mp 23979 5472 24117
intro 24118
gen 24119
mp 116 5472 24120
intro 24121
dne 24122
mp 23973 5472 24123
intro 24124
gen 24125
mp 131 5472 24126
intro 24127
dne 24128
intro 24129
intro 24130
gen 24131
gen 24132
gen 24133
gen 24134
mp 145 23968 24135
intro 24136
= 13531 17
spec 17843 8 5472
+ 240 18
= 24140 1
= 24140 13
= 1 11280
subst 24143 11407 112 5472 11414
subst 6880 112 11407 24144 6984
+ 1 23040
+ 11280 5
= 1 24147
= 24147 1
+ 11599 5
= 24150 1
+ 5 8970
spec 32 127 13380
+ 17 2639
= 24154 25
spec 13287 1 13288
refl 13532
law 24157
subst 24155 128 8970 24156 24158
+ 11599 1
+ 17 7257
= 24160 24161
spec 13014 127 13015
spec 24162 1 24163
subst 24151 13532 24152 24159 24164
subst 24151 24152 24146 24153 24165
= 24147 13
spec 13287 5 13288
refl 13827
law 24169
subst 24167 11407 23040 24168 24170
subst 24149 23652 24146 24166 24171
subst 24148 13827 24146 24172 24170
+ 127 13
+ 240 13065
= 24175 1
+ 5 11280
= 24177 8
refl 24041
law 24179
subst 24178 11407 23040 24168 24180
all 24016
spec 34 127 5472
spec 24182 1 24183
spec 13522 5 24184
subst 24176 24041 24146 24181 24185
= 24140 7257
refl 13531
law 24188
subst 24187 8 13 13322 24189
subst 24141 24174 24146 24186 24190
subst 24141 24146 13827 24173 24191
subst 24142 11407 112 24145 24192
subst 24141 113 17 23711 24193
mp 24138 24139 24194
intro 24195
mp 17845 5472 24196
intro 24197
gen 24198
mp 116 5472 24199
intro 24200
dne 24201
mp 12582 5472 24202
intro 24203
gen 24204
mp 116 5472 24205
intro 24206
dne 24207
intro 24208
intro 24209
gen 24210
gen 24211
gen 24212
mp 126 24137 24213
intro 24214
= 15685 1
spec 106 0 5472
= 15687 1
subst 24218 5 1 5472 15691
mp 24216 24217 24219
intro 24220
intro 24221
gen 24222
gen 24223
mp 111 24215 24224
intro 24225
= 15712 193
spec 100 51 5472
= 1 6
subst 24229 193 356 15731 23444
subst 15716 356 193 24230 15714
mp 24227 24228 24231
intro 24232
gen 24233
mp 103 24226 24234
intro 24235
spec 95 1 5472
spec 3 1 5472
mp 3 24237 24238
intro 24239
gen 24240
mp 98 24236 24241
intro 24242
= 15717 1
spec 90 0 5472
mp 24244 24245 15721
intro 24246
gen 24247
mp 93 24243 24248
intro 24249
* 69 193
* 17 221
= 24251 24252
imp 84 24253
all 24254
* 59 0
* 1 0
* 5 24257
= 24256 24258
ind 84
* 69 0
= 24261 1
* 5 0
= 18749 70
= 1 24263
mul0 1
law 24266
refl 24257
law 24268
subst 24265 24257 0 24267 24269
refl 24263
law 24271
subst 24264 0 24257 24270 24272
= 1 18749
mul0 5
law 24275
subst 24274 24263 0 24276 24272
subst 7664 24263 24258 24273 24277
mul0 59
law 24279
subst 24262 0 24258 24278 24280
mp 24259 24260 24281
* 2532 6
= 24283 1
+ 82 69
* 2532 5
+ 24286 2532
= 24287 1
+ 83 69
+ 16388 2532
= 24290 1
+ 59 5
* 17 24292
+ 69 17
* 112 24294
= 24295 2397
= 1 23014
mulS 5 1
law 24298
refl 221
law 24300
subst 24297 221 24292 24299 24301
refl 24293
law 24303
subst 24296 24292 221 24302 24304
= 1 24295
+ 69 1
* 112 24307
+ 16388 2397
= 24308 24309
spec 13962 59 13963
spec 24310 5 24311
subst 24306 24293 24289 24312 24304
subst 24291 24293 24252 24305 24313
= 24287 15469
refl 24285
law 24316
subst 24315 82 83 5472 24317
subst 24288 24289 24252 24314 24318
mulS 69 1
law 24320
subst 24284 24285 24252 24319 24321
intro 24322
gen 24323
mp 24255 24282 24324
gen 24325
gen 24326
mp 87 24250 24327
intro 24328
* 19956 5
= 24330 1
* 1 18
* 5 19956
= 24333 1
+ 15083 64
+ 13738 7767
= 24336 1
+ 70 64
+ 148 7767
+ 148 1
= 24339 24340
spec 66 1 5472
spec 65 5 24342
refl 24338
law 24344
subst 24341 64 59 24343 24345
= 24336 23094
spec 65 17 24342
refl 24335
law 24349
subst 24347 15083 70 24348 24350
subst 24337 24338 77 24346 24351
* 5 113
+ 13738 59
= 24353 24354
spec 73 17 13161
spec 24355 5 24356
subst 24334 24335 77 24352 24357
* 19956 1
* 1 19956
= 24359 24360
spec 66 18 5472
spec 24361 1 24362
subst 24331 24332 77 24358 24363
gen 24364
gen 24365
gen 24366
mp 81 24329 24367
intro 24368
* 17 23219
+ 69 220
= 24370 24371
imp 72 24372
all 24373
* 5 15717
+ 59 24263
= 24375 24376
ind 72
* 17 15685
= 24379 1
+ 59 0
+ 69 0
= 24382 24307
refl 24381
law 24384
subst 24383 0 24263 24277 24385
= 1 24382
add0 59
law 24388
subst 24387 24381 59 24389 24385
subst 6369 24381 24376 24386 24390
= 24379 70
refl 24375
law 24393
subst 24392 15717 1 15721 24394
subst 24380 59 24376 24391 24395
mp 24377 24378 24396
* 112 23237
= 24398 1
* 17 9
* 112 755
= 24401 1
+ 68 17
* 112 18
+ 24404 112
= 24405 1
+ 71 17
+ 2532 148
+ 24408 112
= 24409 1
+ 70 17
+ 69 24411
+ 148 112
+ 2532 24413
+ 2532 1
= 24414 24415
mulS 17 1
law 24417
subst 22934 220 24411 24418 22936
refl 24412
law 24420
subst 24416 24411 220 24419 24421
+ 24408 1
+ 2532 24340
= 24423 24424
+ 6872 5
+ 24426 1
+ 6872 8
= 24427 24428
all 24429
spec 23 69 5472
spec 24430 70 24431
spec 24425 17 24432
subst 24410 24412 24371 24422 24433
= 24405 11602
refl 24403
law 24436
subst 24435 68 71 5472 24437
subst 24406 24407 24371 24434 24438
mulS 17 8
law 24440
subst 24402 24403 24371 24439 24441
= 24398 2397
refl 24370
law 24444
subst 24443 23219 9 23240 24445
subst 24399 24400 24371 24442 24446
intro 24447
gen 24448
mp 24374 24397 24449
gen 24450
gen 24451
mp 75 24369 24452
intro 24453
= 221 17250
imp 65 24455
all 24456
= 24257 48
ind 65
= 24263 1
* 0 5
= 1 24461
spec 49 1 5472
refl 48
law 24464
subst 24462 48 0 24463 24465
subst 24460 0 48 24466 24267
mp 24458 24459 24467
= 23014 1
= 24294 1
+ 64 5
= 1 10750
spec 62 1 5472
spec 61 5 24473
refl 17250
law 24475
subst 24472 17250 24471 24474 24476
= 24294 42
refl 24292
law 24479
subst 24478 59 64 5472 24480
subst 24470 24471 17250 24477 24481
subst 24469 24292 17250 24482 24299
intro 24483
gen 24484
mp 24457 24468 24485
gen 24486
mp 67 24454 24487
intro 24488
* 6 193
+ 221 193
= 24490 24491
imp 61 24492
all 24493
+ 24257 0
= 17391 24495
ind 61
= 17395 1
+ 24263 0
= 1 24499
add0 24257
law 24501
refl 24495
law 24503
subst 24500 24495 24257 24502 24504
subst 7664 24257 24495 24505 24270
subst 24498 0 24495 24506 17399
mp 24496 24497 24507
* 168 6
= 24509 1
+ 426 168
= 24511 1
+ 60 6
+ 69 5
+ 24514 168
= 24515 1
+ 60 5
s 24517
+ 24514 17
s 24519
= 24520 1
+ 24292 1
s 24522
+ 24294 5
s 24524
= 24525 1
+ 24292 193
+ 24294 6
= 24528 23469
refl 24527
law 24530
subst 24529 24292 221 24302 24531
= 1 24528
addS 24292 1
law 24534
subst 24533 24527 24523 24535 24531
subst 24526 24527 24491 24532 24536
= 24520 193
+ 24514 1
+ 24307 5
= 24539 24540
+ 2622 1
+ 24415 5
= 24542 24543
all 24544
spec 29 59 5472
spec 24545 1 24546
spec 24541 5 24547
refl 24518
law 24549
subst 24538 24517 24522 24548 24550
subst 24521 24523 24491 24537 24551
addS 60 5
law 24553
subst 24516 24518 24491 24552 24554
= 24511 23473
subst 24556 58 60 5472 17522
subst 24512 24513 24491 24555 24557
mulS 6 1
law 24559
subst 24510 17520 24491 24558 24560
intro 24561
gen 24562
mp 24494 24508 24563
gen 24564
mp 63 24489 24565
intro 24566
* 51 193
= 24568 193
imp 56 24569
all 24570
* 51 0
= 24572 0
ind 56
mul0 51
law 24575
mp 24573 24574 24576
* 51 6
= 24578 1
+ 55 51
+ 357 51
= 24581 1
+ 55 0
s 24583
+ 357 0
s 24585
= 24586 1
s 55
= 358 193
refl 24588
law 24590
subst 24589 55 1 5472 24591
= 24586 193
add0 55
law 24594
refl 24584
law 24596
subst 24593 24583 55 24595 24597
subst 24587 24588 193 24592 24598
addS 55 0
law 24600
subst 24582 24584 193 24599 24601
mulS 51 1
law 24603
subst 24579 24580 193 24602 24604
intro 24605
gen 24606
mp 24571 24577 24607
mp 57 24567 24608
intro 24609
= 13107 1
+ 24257 1
+ 24263 5
= 24613 1
= 24613 13
refl 24612
law 24616
subst 24615 24257 0 24267 24617
subst 24614 2 1 24238 24618
mulS 1 0
law 24620
subst 24611 24612 1 24619 24621
gen 24622
mp 54 24610 24623
intro 24624
* 0 193
= 24626 0
imp 49 24627
all 24628
* 0 0
= 24630 0
ind 49
mul0 0
law 24633
mp 24631 24632 24634
* 0 6
= 24636 1
+ 48 0
+ 24461 0
= 24639 1
add0 48
law 24641
subst 24640 48 0 5472 24642
mulS 0 1
law 24644
subst 24637 24638 0 24643 24645
intro 24646
gen 24647
mp 24629 24635 24648
mp 50 24625 24649
intro 24650
= 113 25
imp 24652 6791
= 128 8
imp 24654 22947
all 24655
spec 40 17 5472
spec 24656 5 24657
spec 24653 1 24658
= 135 1
= 23526 1
spec 14 5 15713
subst 24661 13 8 24662 5472
subst 24660 42 8 24663 23562
mp 36 24659 24664
intro 24665
gen 24666
gen 24667
gen 24668
mp 47 24651 24669
intro 24670
+ 17 193
= 24672 23219
imp 24673 37
imp 38 24674
all 24675
= 15685 15717
imp 24677 104
ind 38
subst 24218 15717 1 15721 5472
subst 587 15685 1 24680 23485
intro 24681
mp 24678 24679 24682
= 23521 9
inj 25 8
law 24685
+ 112 6
= 24687 1
subst 24688 23219 9 23240 5472
= 1 24687
addS 17 1
law 24691
refl 24672
law 24693
subst 24690 24672 23521 24692 24694
subst 23524 24672 9 24689 24695
mp 24684 24686 24696
mp 36 5472 24697
intro 24698
intro 24699
gen 24700
mp 24676 24683 24701
gen 24702
gen 24703
mp 41 24671 24704
intro 24705
+ 112 18
= 24707 1
+ 19956 5
= 24709 1
+ 13065 1
+ 17 112
+ 24712 1
= 24713 13805
spec 13014 17 13015
spec 24714 1 24715
= 24709 13
spec 11603 5 11604
refl 19
law 24719
subst 24717 18 13065 24718 24720
subst 24710 24711 31 24716 24721
= 1 24709
+ 19956 1
= 24724 13804
spec 13829 5 13830
spec 24725 1 24726
subst 24723 19 20 24727 24720
subst 24708 19 31 24722 24728
gen 24729
gen 24730
gen 24731
mp 35 24706 24732
intro 24733
+ 17 13
+ 135 17
= 1 24736
spec 13829 1 13830
spec 13013 5 24738
refl 26
law 24740
subst 24737 26 24735 24739 24741
= 24707 113
refl 20
law 24744
subst 24743 8 13 13322 24745
subst 24708 24735 26 24742 24746
subst 24710 20 26 24747 24727
gen 24748
gen 24749
gen 24750
mp 30 24734 24751
intro 24752
+ 18 193
+ 17 23219
= 24754 24755
imp 21 24756
all 24757
+ 8 0
+ 5 15717
= 24759 24760
ind 21
+ 18 0
= 24763 1
= 18 25
= 1 15685
refl 15717
law 24767
subst 24766 15717 1 15721 24768
refl 8
law 24770
subst 24765 1 15717 24769 24771
add0 8
law 24773
subst 24764 8 24760 24772 24774
mp 24761 24762 24775
+ 19956 6
= 24777 1
s 19
s 24709
= 24780 1
s 20
s 24707
= 24783 1
+ 17 9
+ 112 755
= 24786 113
refl 24785
law 24788
subst 24787 9 23219 23243 24789
= 1 24786
addS 17 8
law 24792
subst 24791 24785 24782 24793 24789
subst 24784 24785 24755 24790 24794
= 24780 193
refl 24779
law 24797
subst 24796 19 20 5472 24798
subst 24781 24782 24755 24795 24799
addS 18 1
law 24801
subst 24778 24779 24755 24800 24802
intro 24803
gen 24804
mp 24758 24776 24805
gen 24806
gen 24807
mp 24 24753 24808
intro 24809
= 23219 15655
imp 14 24811
all 24812
= 15717 2
ind 14
+ 0 5
= 1 24816
refl 2
law 24818
subst 24817 2 1 24238 24819
subst 24216 1 2 24820 15721
mp 24814 24815 24821
s 13
= 1 15658
spec 11 1 5472
spec 10 5 24825
subst 24824 15655 24823 24826 15733
= 755 193
refl 9
law 24829
subst 24828 8 13 5472 24830
subst 23236 24823 15655 24827 24831
subst 23481 9 15655 24832 23240
intro 24833
gen 24834
mp 24813 24822 24835
gen 24836
mp 16 24810 24837
intro 24838
+ 6 193
s 23219
= 24840 24841
imp 10 24842
all 24843
+ 193 0
= 24845 15718
ind 10
+ 6 0
= 24848 1
subst 23422 1 15717 24769 23444
add0 193
law 24851
subst 24849 193 15718 24850 24852
mp 24846 24847 24853
+ 168 6
= 24855 1
s 7
s 15661
= 24858 1
s 9
s 755
= 24861 193
refl 24860
law 24863
subst 24862 9 23219 23243 24864
= 24858 193
refl 24857
law 24867
subst 24866 7 9 5472 24868
subst 24859 24860 24841 24865 24869
addS 6 1
law 24871
subst 24856 24857 24841 24870 24872
intro 24873
gen 24874
mp 24844 24854 24875
gen 24876
mp 12 24839 24877
intro 24878
+ 0 193
= 24880 193
imp 3 24881
all 24882
+ 0 0
= 24884 0
ind 3
add0 0
law 24887
mp 24885 24886 24888
+ 0 6
= 24890 1
s 2
s 24816
= 24893 193
refl 24892
law 24895
subst 24894 2 1 5472 24896
addS 0 1
law 24898
subst 24891 24892 193 24897 24899
intro 24900
gen 24901
mp 24883 24889 24902
mp 4 24879 24903"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → False) → (n15 = n17)) → ((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n3) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n3 + n17) = n10) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n3 + n17) = n10) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n3) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n3) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n3) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n3) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, ((((((((∀ n16 : Nat, ((((Nat.succ n2) + n16) = n10) → False)) → False) → (n15 = 0)) → ((((∀ n16 : Nat, (((n10 + n16) = n2) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n10 + n16) = n2) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n2) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ n2) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n2) * n21))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n10) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n10) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n10) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n18 * n19) * n15) = n17) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n16 : Nat, ((n10 = (n16 + n16)) → False)) → False) → False) → (n13 = n15)) → ((((∀ n16 : Nat, ((n10 = (n16 + n16)) → False)) → False) → (n13 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n3) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n3 + n15) = n10) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n3 + n15) = n10) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n10) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n10) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n10) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n3) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n3) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = (n5 * n7))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ ((((∃ n18 : Nat, (n10 = (n18 + n18))) → False) → (n15 = n17)) ∧ ((∃ n18 : Nat, (n10 = (n18 + n18))) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n10) + n17) = n3)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n3 + n17) = n10)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n3 + n17) = n10) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n3)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n3) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n3) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n3) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, ((((∃ n16 : Nat, (((Nat.succ n2) + n16) = n10)) → (n15 = 0)) ∧ ((∃ n16 : Nat, ((n10 + n16) = n2)) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n10 + n16) = n2) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n2)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ n2) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n2) * n21))) + n17)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n10)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n10) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n10) * n21))) + n18)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ (((n18 * n19) * n15) = n17))))))))))) ∧ ((((∃ n16 : Nat, (n10 = (n16 + n16))) → False) → (n13 = n15)) ∧ ((∃ n16 : Nat, (n10 = (n16 + n16))) → (n13 = 0))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n10) + n15) = n3)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n3 + n15) = n10)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n3 + n15) = n10) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n10)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n10) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n10) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n3)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n3) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (n6 = (n5 * n7))))))))))))) :=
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
