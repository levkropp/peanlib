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
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n10
s 68
* 69 4
s 70
= 24 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 22
= 12 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
v n11
= 44 85
imp 86 8
all 87
imp 88 8
v n19
s 90
+ 91 2
v n13
= 92 93
imp 94 8
all 95
imp 96 8
= 2 0
imp 97 98
+ 93 2
= 100 90
imp 101 8
all 102
imp 103 8
v n16
+ 105 22
v n22
= 106 107
s 1
+ 109 2
= 110 6
imp 111 8
all 112
imp 113 8
+ 13 1
= 12 115
imp 116 8
all 117
imp 118 8
imp 119 8
imp 114 120
imp 121 8
v n27
= 52 123
imp 124 8
all 125
imp 126 8
* 51 22
s 128
= 44 129
imp 130 8
all 131
imp 132 8
* 2 129
+ 134 4
= 25 135
imp 136 8
all 137
imp 138 8
imp 139 8
imp 133 140
imp 141 8
* 51 4
s 143
+ 144 2
s 51
* 146 22
s 147
= 145 148
imp 149 8
all 150
imp 151 8
* 2 148
+ 153 143
= 25 154
imp 155 8
all 156
imp 157 8
imp 158 8
imp 152 159
imp 160 8
imp 142 161
imp 127 162
all 163
all 164
+ 46 2
v n25
s 167
* 168 4
s 169
= 166 170
imp 171 8
all 172
imp 173 8
* 2 170
+ 175 45
= 12 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 174 181
imp 182 8
imp 183 8
imp 165 184
imp 185 8
imp 186 8
imp 122 187
imp 188 8
imp 189 8
all 190
imp 191 8
imp 192 8
all 193
imp 194 8
v n21
= 52 196
imp 197 8
all 198
imp 199 8
imp 200 162
all 201
all 202
+ 26 2
* 91 4
s 205
= 204 206
imp 207 8
all 208
imp 209 8
* 2 206
+ 211 25
= 12 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 8
imp 203 220
imp 221 8
imp 222 8
imp 122 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
v n8
= 52 232
imp 233 8
all 234
imp 235 8
imp 236 162
all 237
all 238
v n6
s 240
* 241 4
s 242
= 24 243
imp 244 8
all 245
imp 246 8
* 2 243
+ 248 22
= 12 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
imp 256 8
imp 239 257
imp 258 8
imp 259 8
imp 122 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
* 4 2
* 269 25
= 270 12
imp 271 8
imp 268 272
imp 273 8
imp 274 8
imp 231 275
imp 276 8
imp 277 8
imp 195 278
imp 279 8
imp 280 8
imp 108 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
all 293
imp 294 8
imp 104 295
imp 296 8
imp 99 297
imp 298 8
+ 2 2
= 93 300
imp 301 8
all 302
imp 303 8
imp 304 8
= 12 2
imp 305 306
= 12 0
imp 304 308
imp 309 8
imp 307 310
imp 311 8
imp 312 8
imp 299 313
imp 314 8
imp 315 8
all 316
imp 317 8
v n12
s 319
+ 320 2
v n7
= 321 322
imp 323 8
all 324
imp 325 8
imp 326 98
+ 322 2
= 328 319
imp 329 8
all 330
imp 331 8
+ 68 22
v n15
= 333 334
v n20
= 52 336
imp 337 8
all 338
imp 339 8
imp 340 162
all 341
all 342
v n18
s 344
* 345 4
s 346
= 166 347
imp 348 8
all 349
imp 350 8
* 2 347
+ 352 45
= 12 353
imp 354 8
all 355
imp 356 8
imp 357 8
imp 351 358
imp 359 8
imp 360 8
imp 343 361
imp 362 8
imp 363 8
imp 122 364
imp 365 8
imp 366 8
all 367
imp 368 8
imp 369 8
all 370
imp 371 8
= 52 334
imp 373 8
all 374
imp 375 8
imp 376 162
all 377
all 378
s 93
* 380 4
s 381
= 204 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 25
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 379 396
imp 397 8
imp 398 8
imp 122 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 275
imp 408 8
imp 409 8
imp 372 410
imp 411 8
imp 412 8
imp 335 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 332 427
imp 428 8
imp 327 429
imp 430 8
= 22 269
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 318 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
v n17
* 46 445
s 446
= 44 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 4
= 344 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
= 12 269
imp 461 8
imp 460 462
imp 463 8
imp 464 8
imp 444 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 8
all 471
imp 472 8
+ 12 4
s 474
+ 475 2
s 23
* 477 25
s 478
= 476 479
imp 480 8
all 481
imp 482 8
* 2 479
+ 484 474
= 45 485
imp 486 8
all 487
imp 488 8
imp 489 8
imp 483 490
imp 491 8
imp 492 8
imp 473 493
imp 494 8
imp 495 8
imp 67 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 89 504
all 505
imp 506 8
imp 84 507
imp 508 8
imp 509 8
imp 21 510
imp 511 8
imp 512 8
all 513
imp 514 8
imp 515 8
all 516
imp 517 8
imp 518 493
imp 519 8
imp 520 8
imp 67 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 50 529
all 530
imp 531 8
imp 42 532
imp 533 8
imp 534 8
imp 21 535
imp 536 8
imp 537 8
all 538
imp 539 8
imp 540 8
all 541
imp 542 8
= 204 243
imp 544 8
all 545
imp 546 8
+ 248 25
= 12 548
imp 549 8
all 550
imp 551 8
imp 552 8
imp 547 553
imp 554 8
= 44 322
imp 556 8
all 557
imp 558 8
* 320 4
s 560
= 24 561
imp 562 8
all 563
imp 564 8
* 2 561
+ 566 22
= 12 567
imp 568 8
all 569
imp 570 8
imp 571 8
imp 565 572
imp 573 8
= 44 93
imp 575 8
all 576
imp 577 8
s 196
+ 579 2
= 580 93
imp 581 8
all 582
imp 583 8
imp 584 98
= 100 196
imp 586 8
all 587
imp 588 8
v n24
= 106 590
v n29
= 52 592
imp 593 8
all 594
imp 595 8
imp 596 162
all 597
all 598
s 123
* 600 4
s 601
= 166 602
imp 603 8
all 604
imp 605 8
* 2 602
+ 607 45
= 12 608
imp 609 8
all 610
imp 611 8
imp 612 8
imp 606 613
imp 614 8
imp 615 8
imp 599 616
imp 617 8
imp 618 8
imp 122 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 624 8
all 625
imp 626 8
imp 627 278
imp 628 8
imp 629 8
imp 591 630
imp 631 8
imp 632 8
all 633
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
imp 589 644
imp 645 8
imp 585 646
imp 647 8
imp 648 313
imp 649 8
imp 650 8
all 651
imp 652 8
imp 653 436
imp 654 8
imp 655 8
all 656
imp 657 8
imp 658 8
all 659
imp 660 8
* 46 90
s 662
= 44 663
imp 664 8
all 665
imp 666 8
* 2 663
+ 668 4
= 336 669
imp 670 8
all 671
imp 672 8
imp 673 8
imp 667 674
imp 675 8
imp 676 462
imp 677 8
imp 678 8
imp 661 679
imp 680 8
imp 681 8
all 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 493
imp 688 8
imp 689 8
imp 67 690
imp 691 8
imp 692 8
all 693
imp 694 8
imp 695 8
all 696
imp 697 8
imp 578 698
all 699
imp 700 8
imp 574 701
imp 702 8
imp 703 8
imp 21 704
imp 705 8
imp 706 8
all 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 493
imp 713 8
imp 714 8
imp 67 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 559 723
all 724
imp 725 8
imp 555 726
imp 727 8
imp 728 8
imp 21 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 8
all 735
imp 736 8
s 322
* 738 4
s 739
= 24 740
imp 741 8
all 742
imp 743 8
* 2 740
+ 745 22
= 12 746
imp 747 8
all 748
imp 749 8
imp 750 8
imp 744 751
imp 752 8
= 44 232
imp 754 8
all 755
imp 756 8
s 105
+ 758 2
v n14
= 759 760
imp 761 8
all 762
imp 763 8
imp 764 98
+ 760 2
= 766 105
imp 767 8
all 768
imp 769 8
+ 445 22
= 771 90
= 52 590
imp 773 8
all 774
imp 775 8
imp 776 162
all 777
all 778
s 107
* 780 4
s 781
= 166 782
imp 783 8
all 784
imp 785 8
* 2 782
+ 787 45
= 12 788
imp 789 8
all 790
imp 791 8
imp 792 8
imp 786 793
imp 794 8
imp 795 8
imp 779 796
imp 797 8
imp 798 8
imp 122 799
imp 800 8
imp 801 8
all 802
imp 803 8
imp 804 8
all 805
imp 806 8
= 52 107
imp 808 8
all 809
imp 810 8
imp 811 162
all 812
all 813
s 336
* 815 4
s 816
= 204 817
imp 818 8
all 819
imp 820 8
* 2 817
+ 822 25
= 12 823
imp 824 8
all 825
imp 826 8
imp 827 8
imp 821 828
imp 829 8
imp 830 8
imp 814 831
imp 832 8
imp 833 8
imp 122 834
imp 835 8
imp 836 8
all 837
imp 838 8
imp 839 8
all 840
imp 841 8
imp 842 275
imp 843 8
imp 844 8
imp 807 845
imp 846 8
imp 847 8
imp 772 848
imp 849 8
imp 850 8
all 851
imp 852 8
imp 853 8
all 854
imp 855 8
imp 856 8
all 857
imp 858 8
imp 859 8
all 860
imp 861 8
imp 770 862
imp 863 8
imp 765 864
imp 865 8
= 760 300
imp 867 8
all 868
imp 869 8
imp 870 8
imp 871 306
imp 870 308
imp 873 8
imp 872 874
imp 875 8
imp 876 8
imp 866 877
imp 878 8
imp 879 8
all 880
imp 881 8
+ 380 2
= 883 322
imp 884 8
all 885
imp 886 8
imp 887 98
= 328 93
imp 889 8
all 890
imp 891 8
= 333 105
= 166 206
imp 894 8
all 895
imp 896 8
+ 211 45
= 12 898
imp 899 8
all 900
imp 901 8
imp 902 8
imp 897 903
imp 904 8
imp 905 8
imp 203 906
imp 907 8
imp 908 8
imp 122 909
imp 910 8
imp 911 8
all 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 917 410
imp 918 8
imp 919 8
imp 893 920
imp 921 8
imp 922 8
all 923
imp 924 8
imp 925 8
all 926
imp 927 8
imp 928 8
all 929
imp 930 8
imp 931 8
all 932
imp 933 8
imp 892 934
imp 935 8
imp 888 936
imp 937 8
imp 938 433
imp 939 8
imp 940 8
imp 882 941
imp 942 8
imp 943 8
all 944
imp 945 8
imp 946 8
all 947
imp 948 8
* 46 760
s 950
= 44 951
imp 952 8
all 953
imp 954 8
* 2 951
+ 956 4
= 334 957
imp 958 8
all 959
imp 960 8
imp 961 8
imp 955 962
imp 963 8
imp 964 462
imp 965 8
imp 966 8
imp 949 967
imp 968 8
imp 969 8
all 970
imp 971 8
imp 972 8
all 973
imp 974 8
imp 975 493
imp 976 8
imp 977 8
imp 67 978
imp 979 8
imp 980 8
all 981
imp 982 8
imp 983 8
all 984
imp 985 8
imp 757 986
all 987
imp 988 8
imp 753 989
imp 990 8
imp 991 8
imp 21 992
imp 993 8
imp 994 8
all 995
imp 996 8
imp 997 8
all 998
imp 999 8
+ 4 2
= 12 1001
imp 1002 8
imp 1000 1003
imp 1004 8
imp 1005 8
imp 737 1006
imp 1007 8
imp 1008 8
all 1009
imp 1010 8
imp 1011 8
all 1012
imp 1013 8
imp 543 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
+ 234 1
s 211
* 346 5
s 347
= 345 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 112
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 214
imp 362 89
all 363
imp 364 89
v n10
s 366
* 367 5
s 368
= 345 369
imp 370 89
all 371
imp 372 89
* 1 369
+ 374 112
= 17 375
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
v n11
= 7 383
imp 384 89
all 385
imp 386 89
v n19
s 388
+ 389 1
v n13
= 390 391
imp 392 89
all 393
imp 394 89
imp 395 174
+ 391 1
= 397 388
imp 398 89
all 399
imp 400 89
v n16
+ 402 112
v n22
= 403 404
s 51
+ 406 1
= 407 331
imp 408 89
all 409
imp 410 89
+ 336 51
= 17 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 411 417
imp 418 89
v n27
= 160 420
imp 421 89
all 422
imp 423 89
* 159 5
s 425
+ 426 1
s 159
* 428 112
s 429
= 427 430
imp 431 89
all 432
imp 433 89
* 1 430
+ 435 425
= 127 436
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
imp 280 443
imp 424 444
all 445
all 446
+ 214 1
v n25
s 449
* 450 5
s 451
= 448 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 213
= 17 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
imp 465 89
imp 447 466
imp 467 89
imp 468 89
imp 419 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
v n21
= 160 478
imp 479 89
all 480
imp 481 89
imp 482 444
all 483
all 484
* 389 5
s 486
= 212 487
imp 488 89
all 489
imp 490 89
* 1 487
+ 492 127
= 17 493
imp 494 89
all 495
imp 496 89
imp 497 89
imp 491 498
imp 499 89
imp 500 89
imp 485 501
imp 502 89
imp 503 89
imp 419 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
v n8
= 160 513
imp 514 89
all 515
imp 516 89
imp 517 444
all 518
all 519
v n6
s 521
* 522 5
s 523
= 345 524
imp 525 89
all 526
imp 527 89
* 1 524
+ 529 112
= 17 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
imp 537 89
imp 520 538
imp 539 89
imp 540 89
imp 419 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
* 59 127
= 550 17
imp 551 89
imp 549 552
imp 553 89
imp 554 89
imp 512 555
imp 556 89
imp 557 89
imp 477 558
imp 559 89
imp 560 89
imp 405 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 401 575
imp 576 89
imp 396 577
imp 578 89
+ 1 1
= 391 580
imp 581 89
all 582
imp 583 89
imp 584 89
= 17 1
imp 585 586
= 17 0
imp 584 588
imp 589 89
imp 587 590
imp 591 89
imp 592 89
imp 579 593
imp 594 89
imp 595 89
all 596
imp 597 89
v n12
s 599
+ 600 1
v n7
= 601 602
imp 603 89
all 604
imp 605 89
imp 606 174
+ 602 1
= 608 599
imp 609 89
all 610
imp 611 89
+ 366 112
v n15
= 613 614
v n20
= 160 616
imp 617 89
all 618
imp 619 89
imp 620 444
all 621
all 622
v n18
s 624
* 625 5
s 626
= 448 627
imp 628 89
all 629
imp 630 89
* 1 627
+ 632 213
= 17 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
imp 640 89
imp 623 641
imp 642 89
imp 643 89
imp 419 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
= 160 614
imp 653 89
all 654
imp 655 89
imp 656 444
all 657
all 658
s 391
* 660 5
s 661
= 212 662
imp 663 89
all 664
imp 665 89
* 1 662
+ 667 127
= 17 668
imp 669 89
all 670
imp 671 89
imp 672 89
imp 666 673
imp 674 89
imp 675 89
imp 659 676
imp 677 89
imp 678 89
imp 419 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 555
imp 688 89
imp 689 89
imp 652 690
imp 691 89
imp 692 89
imp 615 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 612 707
imp 708 89
imp 607 709
imp 710 89
= 112 59
imp 712 89
imp 711 713
imp 714 89
imp 715 89
imp 598 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
v n17
* 214 725
s 726
= 7 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 5
= 624 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
= 17 59
imp 741 89
imp 740 742
imp 743 89
imp 744 89
imp 724 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 89
all 751
imp 752 89
s 18
+ 754 1
s 234
* 756 127
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 18
= 213 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 753 772
imp 773 89
imp 774 89
imp 309 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 387 783
all 784
imp 785 89
imp 382 786
imp 787 89
imp 788 89
imp 344 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 772
imp 798 89
imp 799 89
imp 309 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 365 808
all 809
imp 810 89
imp 361 811
imp 812 89
imp 813 89
imp 344 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
hyp
s 602
* 823 5
s 824
= 212 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 127
= 17 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
= 7 513
imp 839 89
all 840
imp 841 89
= 345 662
imp 843 89
all 844
imp 845 89
+ 667 112
= 17 847
imp 848 89
all 849
imp 850 89
imp 851 89
imp 846 852
imp 853 89
v n14
= 7 855
imp 856 89
all 857
imp 858 89
s 404
+ 860 1
= 861 391
imp 862 89
all 863
imp 864 89
imp 865 174
= 397 404
imp 867 89
all 868
imp 869 89
= 403 449
v n30
= 160 872
imp 873 89
all 874
imp 875 89
imp 876 444
all 877
all 878
v n28
s 880
* 881 5
s 882
= 448 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 213
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
imp 896 89
imp 879 897
imp 898 89
imp 899 89
imp 419 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 558
imp 909 89
imp 910 89
imp 871 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 870 925
imp 926 89
imp 866 927
imp 928 89
imp 929 593
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 716
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
* 214 616
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 478 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 742
imp 958 89
imp 959 89
imp 942 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 772
imp 969 89
imp 970 89
imp 309 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 859 979
all 980
imp 981 89
imp 854 982
imp 983 89
imp 984 89
imp 344 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 772
imp 994 89
imp 995 89
imp 309 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 842 1004
all 1005
imp 1006 89
imp 838 1007
imp 1008 89
imp 1009 89
imp 344 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
s 513
* 1019 5
s 1020
= 345 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 112
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
v n9
= 7 1035
imp 1036 89
all 1037
imp 1038 89
s 725
+ 1040 1
= 1041 614
imp 1042 89
all 1043
imp 1044 89
imp 1045 174
+ 614 1
= 1047 725
imp 1048 89
all 1049
imp 1050 89
+ 624 112
= 1052 616
= 160 449
imp 1054 89
all 1055
imp 1056 89
imp 1057 444
all 1058
all 1059
v n23
s 1061
* 1062 5
s 1063
= 448 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 213
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 89
imp 1060 1078
imp 1079 89
imp 1080 89
imp 419 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 160 1061
imp 1090 89
all 1091
imp 1092 89
imp 1093 444
all 1094
all 1095
s 478
* 1097 5
s 1098
= 212 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 127
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1096 1113
imp 1114 89
imp 1115 89
imp 419 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 555
imp 1125 89
imp 1126 89
imp 1089 1127
imp 1128 89
imp 1129 89
imp 1053 1130
imp 1131 89
imp 1132 89
all 1133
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
imp 1051 1144
imp 1145 89
imp 1046 1146
imp 1147 89
= 614 580
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1153 586
imp 1152 588
imp 1155 89
imp 1154 1156
imp 1157 89
imp 1158 89
imp 1148 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
s 855
+ 1165 1
= 1166 602
imp 1167 89
all 1168
imp 1169 89
imp 1170 174
= 608 855
imp 1172 89
all 1173
imp 1174 89
= 613 725
= 160 404
imp 1177 89
all 1178
imp 1179 89
imp 1180 444
all 1181
all 1182
s 616
* 1184 5
s 1185
= 448 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 213
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1183 1200
imp 1201 89
imp 1202 89
imp 419 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 690
imp 1212 89
imp 1213 89
imp 1176 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1175 1228
imp 1229 89
imp 1171 1230
imp 1231 89
imp 1232 713
imp 1233 89
imp 1234 89
imp 1164 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
* 214 614
s 1244
= 7 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 5
= 402 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
imp 1258 742
imp 1259 89
imp 1260 89
imp 1243 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 772
imp 1270 89
imp 1271 89
imp 309 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1039 1280
all 1281
imp 1282 89
imp 1034 1283
imp 1284 89
imp 1285 89
imp 344 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
= 112 8
imp 1295 89
imp 1294 1296
imp 1297 89
imp 1298 89
imp 1018 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
= 212 1021
imp 1308 89
all 1309
imp 1310 89
+ 1026 127
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
* 1165 5
s 1320
= 345 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 112
= 17 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
= 7 614
imp 1335 89
all 1336
imp 1337 89
+ 1062 1
= 1339 391
imp 1340 89
all 1341
imp 1342 89
imp 1343 174
= 397 1061
imp 1345 89
all 1346
imp 1347 89
v n26
= 403 1349
v n31
= 160 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 444
all 1356
all 1357
v n29
s 1359
* 1360 5
s 1361
= 448 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 213
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1358 1376
imp 1377 89
imp 1378 89
imp 419 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 558
imp 1388 89
imp 1389 89
imp 1350 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1348 1404
imp 1405 89
imp 1344 1406
imp 1407 89
imp 1408 593
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 716
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
* 214 478
s 1422
= 7 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 5
= 404 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
imp 1436 742
imp 1437 89
imp 1438 89
imp 1421 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 772
imp 1448 89
imp 1449 89
imp 309 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1338 1458
all 1459
imp 1460 89
imp 1334 1461
imp 1462 89
imp 1463 89
imp 344 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 772
imp 1473 89
imp 1474 89
imp 309 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1039 1483
all 1484
imp 1485 89
imp 1319 1486
imp 1487 89
imp 1488 89
imp 344 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
s 1035
* 1498 5
s 1499
= 345 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 112
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
= 7 366
imp 1514 89
all 1515
imp 1516 89
+ 625 1
= 1518 402
imp 1519 89
all 1520
imp 1521 89
imp 1522 174
+ 402 1
= 1524 624
imp 1525 89
all 1526
imp 1527 89
+ 388 112
= 1529 478
= 160 1349
imp 1531 89
all 1532
imp 1533 89
imp 1534 444
all 1535
all 1536
v n24
s 1538
* 1539 5
s 1540
= 448 1541
imp 1542 89
all 1543
imp 1544 89
* 1 1541
+ 1546 213
= 17 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1545 1552
imp 1553 89
imp 1554 89
imp 1537 1555
imp 1556 89
imp 1557 89
imp 419 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 160 1538
imp 1567 89
all 1568
imp 1569 89
imp 1570 444
all 1571
all 1572
* 860 5
s 1574
= 212 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 127
= 17 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
imp 1588 89
imp 1573 1589
imp 1590 89
imp 1591 89
imp 419 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 555
imp 1601 89
imp 1602 89
imp 1566 1603
imp 1604 89
imp 1605 89
imp 1530 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1528 1620
imp 1621 89
imp 1523 1622
imp 1623 89
= 402 580
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1629 586
imp 1628 588
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
imp 1624 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
s 614
+ 1641 1
= 1642 602
imp 1643 89
all 1644
imp 1645 89
imp 1646 174
= 608 614
imp 1648 89
all 1649
imp 1650 89
= 613 624
= 448 1099
imp 1653 89
all 1654
imp 1655 89
+ 1104 213
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1096 1665
imp 1666 89
imp 1667 89
imp 419 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 690
imp 1677 89
imp 1678 89
imp 1652 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1651 1693
imp 1694 89
imp 1647 1695
imp 1696 89
imp 1697 713
imp 1698 89
imp 1699 89
imp 1640 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
* 214 402
s 1709
= 7 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 5
= 725 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
imp 1723 742
imp 1724 89
imp 1725 89
imp 1708 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 772
imp 1735 89
imp 1736 89
imp 309 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1517 1745
all 1746
imp 1747 89
imp 1513 1748
imp 1749 89
imp 1750 89
imp 344 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
= 127 8
imp 1760 89
imp 1759 1761
imp 1762 89
imp 1763 89
imp 1497 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
* 522 112
s 1773
= 160 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 17
= 127 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
s 522
* 1788 112
s 1789
= 755 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 18
= 127 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
imp 1803 89
imp 1759 1804
imp 1805 89
imp 1806 89
imp 1787 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
= 212 211
imp 1815 89
all 1816
imp 1817 89
spec 809 112 822
spec 92 234 822
mp 1818 1819 1820
= 212 1500
imp 1822 89
all 1823
imp 1824 89
+ 1505 127
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
* 1641 5
s 1834
= 345 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 112
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
= 7 402
imp 1849 89
all 1850
imp 1851 89
+ 1539 1
= 1853 391
imp 1854 89
all 1855
imp 1856 89
imp 1857 174
= 397 1538
imp 1859 89
all 1860
imp 1861 89
= 403 420
v n32
= 160 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 444
all 1869
all 1870
s 872
* 1872 5
s 1873
= 448 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 213
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
imp 1887 89
imp 1871 1888
imp 1889 89
imp 1890 89
imp 419 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 558
imp 1900 89
imp 1901 89
imp 1863 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1862 1916
imp 1917 89
imp 1858 1918
imp 1919 89
imp 1920 593
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 716
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
* 214 404
s 1934
= 7 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 5
= 1061 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 742
imp 1949 89
imp 1950 89
imp 1933 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 772
imp 1960 89
imp 1961 89
imp 309 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1852 1970
all 1971
imp 1972 89
imp 1848 1973
imp 1974 89
imp 1975 89
imp 344 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 772
imp 1985 89
imp 1986 89
imp 309 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1517 1995
all 1996
imp 1997 89
imp 1833 1998
imp 1999 89
imp 2000 89
imp 344 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
= 390 725
imp 2010 89
all 2011
imp 2012 89
imp 2013 174
+ 725 1
= 2015 388
imp 2016 89
all 2017
imp 2018 89
+ 616 112
= 2020 404
= 212 1064
imp 2022 89
all 2023
imp 2024 89
+ 1069 127
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 1060 2034
imp 2035 89
imp 2036 89
imp 419 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 555
imp 2046 89
imp 2047 89
imp 477 2048
imp 2049 89
imp 2050 89
imp 2021 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2019 2065
imp 2066 89
imp 2014 2067
imp 2068 89
= 725 580
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2074 586
imp 2073 588
imp 2076 89
imp 2075 2077
imp 2078 89
imp 2079 89
imp 2069 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
s 402
+ 2086 1
= 2087 602
imp 2088 89
all 2089
imp 2090 89
imp 2091 174
= 608 402
imp 2093 89
all 2094
imp 2095 89
= 613 388
= 448 1575
imp 2098 89
all 2099
imp 2100 89
+ 1580 213
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 2109 89
imp 1573 2110
imp 2111 89
imp 2112 89
imp 419 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 690
imp 2122 89
imp 2123 89
imp 2097 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2096 2138
imp 2139 89
imp 2092 2140
imp 2141 89
imp 2142 713
imp 2143 89
imp 2144 89
imp 2085 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 745
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 772
imp 2162 89
imp 2163 89
imp 309 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 387 2172
all 2173
imp 2174 89
imp 382 2175
imp 2176 89
imp 2177 89
imp 344 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
= 213 8
imp 2187 89
imp 2186 2188
imp 2189 89
imp 2190 89
imp 2009 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
= 212 369
imp 2200 89
all 2201
imp 2202 89
+ 374 127
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
* 2086 5
s 2212
= 345 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 112
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
= 7 725
imp 2227 89
all 2228
imp 2229 89
+ 450 1
= 2231 391
imp 2232 89
all 2233
imp 2234 89
imp 2235 174
= 397 449
imp 2237 89
all 2238
imp 2239 89
= 403 880
v n33
= 160 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 444
all 2247
all 2248
s 1351
* 2250 5
s 2251
= 448 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 213
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2249 2266
imp 2267 89
imp 2268 89
imp 419 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 558
imp 2278 89
imp 2279 89
imp 2241 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2240 2294
imp 2295 89
imp 2236 2296
imp 2297 89
imp 2298 593
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 716
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
* 214 1061
s 2312
= 7 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 5
= 1538 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
imp 2326 742
imp 2327 89
imp 2328 89
imp 2311 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 772
imp 2338 89
imp 2339 89
imp 309 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2230 2348
all 2349
imp 2350 89
imp 2226 2351
imp 2352 89
imp 2353 89
imp 344 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 772
imp 2363 89
imp 2364 89
imp 309 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 387 2373
all 2374
imp 2375 89
imp 2211 2376
imp 2377 89
imp 2378 89
imp 344 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
s 383
* 2388 5
s 2389
= 345 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 112
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
= 7 599
imp 2404 89
all 2405
imp 2406 89
+ 1184 1
= 2408 624
imp 2409 89
all 2410
imp 2411 89
imp 2412 174
+ 624 1
= 2414 616
imp 2415 89
all 2416
imp 2417 89
+ 478 112
= 2419 1061
= 160 880
imp 2421 89
all 2422
imp 2423 89
imp 2424 444
all 2425
all 2426
s 1349
* 2428 5
s 2429
= 448 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 213
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
imp 2443 89
imp 2427 2444
imp 2445 89
imp 2446 89
imp 419 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
= 212 1541
imp 2456 89
all 2457
imp 2458 89
+ 1546 127
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 2467 89
imp 1537 2468
imp 2469 89
imp 2470 89
imp 419 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 555
imp 2480 89
imp 2481 89
imp 2455 2482
imp 2483 89
imp 2484 89
imp 2420 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2418 2499
imp 2500 89
imp 2413 2501
imp 2502 89
= 624 580
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2508 586
imp 2507 588
imp 2510 89
imp 2509 2511
imp 2512 89
imp 2513 89
imp 2503 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
= 1041 602
imp 2520 89
all 2521
imp 2522 89
imp 2523 174
= 608 725
imp 2525 89
all 2526
imp 2527 89
= 613 616
imp 1089 690
imp 2530 89
imp 2531 89
imp 2529 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2528 2546
imp 2547 89
imp 2524 2548
imp 2549 89
imp 2550 713
imp 2551 89
imp 2552 89
imp 2519 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
* 214 624
s 2562
= 7 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 5
= 388 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 742
imp 2577 89
imp 2578 89
imp 2561 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 772
imp 2588 89
imp 2589 89
imp 309 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2407 2598
all 2599
imp 2600 89
imp 2403 2601
imp 2602 89
imp 2603 89
imp 344 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 521 8
imp 2613 89
imp 2612 2614
imp 2615 89
imp 2616 89
imp 2387 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
= 448 1500
imp 2626 89
all 2627
imp 2628 89
+ 1505 213
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2629 2635
imp 2636 89
imp 2637 1998
imp 2638 89
imp 2639 89
imp 344 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
= 213 25
imp 2649 89
imp 2186 2650
imp 2651 89
imp 2652 89
imp 2648 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
spec 2623 5 822
spec 2656 1 822
= 213 337
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 335 2665
imp 2666 89
= 345 825
imp 2668 89
all 2669
imp 2670 89
+ 830 112
= 213 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
= 513 302
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 300 2684
imp 2685 89
= 513 764
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 762 2691
imp 2692 89
imp 2693 89
imp 993 2694
imp 2695 89
imp 2696 89
imp 2686 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 842 2705
all 2706
imp 2707 89
imp 2679 2708
imp 2709 89
imp 2710 89
imp 2667 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
spec 1495 112 822
* 51 112
s 2718
= 329 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 0
= 127 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
= 7 602
imp 2733 89
all 2734
imp 2735 89
* 234 521
s 2737
= 160 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 17
= 602 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
* 600 5
s 2752
= 345 2753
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
= 7 391
imp 2767 89
all 2768
imp 2769 89
+ 1097 1
= 2771 391
imp 2772 89
all 2773
imp 2774 89
imp 2775 174
= 397 478
imp 2777 89
all 2778
imp 2779 89
= 403 1538
= 160 1359
imp 2782 89
all 2783
imp 2784 89
imp 2785 444
all 2786
all 2787
s 420
* 2789 5
s 2790
= 448 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 213
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2804 89
imp 2788 2805
imp 2806 89
imp 2807 89
imp 419 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 558
imp 2817 89
imp 2818 89
imp 2781 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2780 2833
imp 2834 89
imp 2776 2835
imp 2836 89
imp 2837 593
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 716
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
* 214 388
s 2851
= 7 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 5
= 616 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 742
imp 2866 89
imp 2867 89
imp 2850 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 772
imp 2877 89
imp 2878 89
imp 309 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2770 2887
all 2888
imp 2889 89
imp 2766 2890
imp 2891 89
imp 2892 89
imp 344 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
* 756 521
s 2902
= 755 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 18
= 602 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2901 2917
imp 2918 89
imp 2919 89
imp 2751 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2736 2928
all 2929
imp 2930 89
imp 1787 2931
imp 2932 89
imp 2933 89
imp 2732 2934
imp 2935 89
spec 2714 17 822
mp 2732 822 822
mp 1787 822 822
= 7 823
imp 2940 89
all 2941
imp 2942 89
= 7 1019
imp 2944 89
all 2945
imp 2946 89
* 234 602
s 2948
= 160 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 17
= 513 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
* 756 602
s 2963
= 755 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 18
= 513 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
imp 2977 89
imp 993 2978
imp 2979 89
imp 2980 89
imp 2962 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2947 2989
spec 2990 1 822
= 608 823
imp 2992 89
all 2993
imp 2994 89
+ 513 1
= 2996 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 195
imp 517 3001
= 345 17
imp 3003 89
all 3004
imp 3005 89
= 345 5
imp 3007 89
all 3008
imp 3009 89
imp 108 3010
imp 3006 3011
all 3012
spec 125 176 822
spec 3013 521 3014
spec 3002 522 3015
mp 2736 3016 822
spec 102 521 822
mp 2995 3017 3018
mp 2943 2991 3019
intro 3020
gen 3021
mp 2930 2939 3022
intro 3023
mp 2933 2938 3024
intro 3025
mp 2936 2937 3026
intro 3027
mp 2716 2717 3028
intro 3029
mp 1497 822 3030
mp 1759 822 822
= 448 1790
imp 3033 89
all 3034
imp 3035 89
+ 1795 213
= 127 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3036 3042
imp 3043 89
+ 522 1
s 823
* 3046 127
s 3047
= 3045 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 521
= 213 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
= 7 3048
imp 3062 89
all 3063
imp 3064 89
+ 3053 5
= 213 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
= 213 1
imp 3073 3074
imp 3061 3075
s 1019
* 3077 213
s 3078
= 160 3079
imp 3080 89
all 3081
imp 3082 89
* 1 3079
+ 3084 17
= 521 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3083 3090
imp 3091 89
= 7 3079
imp 3093 89
all 3094
imp 3095 89
+ 3084 5
= 521 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
imp 3104 104
imp 3092 3105
all 3106
= 7 2738
imp 3108 89
all 3109
imp 3110 89
+ 2743 5
= 602 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 104
imp 2751 3120
all 3121
all 3122
= 513 314
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 313 3128
imp 3129 89
imp 3130 104
imp 2686 3131
all 3132
all 3133
all 3134
spec 327 112 822
spec 3135 17 3136
spec 3123 214 3137
spec 3107 127 3138
spec 3076 8 3139
mp 3044 3140 822
mp 1803 3141 822
mp 1760 3032 3142
intro 3143
mp 1763 3031 3144
intro 3145
mp 1766 2660 3146
intro 3147
mp 2658 2659 3148
intro 3149
intro 3150
mp 1803 822 822
intro 3152
intro 3153
mp 1805 822 3154
intro 3155
dne 3156
mp 1803 3151 3157
intro 3158
intro 3032
intro 3160
mp 1805 822 3161
intro 3162
dne 3163
mp 1759 3159 3164
intro 3165
mp 1806 822 822
intro 3167
intro 3168
mp 1808 822 3169
intro 3170
dne 3171
mp 1806 3166 3172
intro 3173
intro 2939
intro 3175
mp 1808 822 3176
intro 3177
dne 3178
mp 1787 3174 3179
intro 3180
mp 1809 3181 822
mp 2625 822 3182
intro 3183
gen 3184
mp 1811 822 3185
intro 3186
dne 3187
mp 2199 822 3188
intro 3189
gen 3190
mp 1814 1821 3191
intro 3192
dne 3193
intro 3194
mp 810 822 822
intro 3196
intro 3197
mp 812 822 3198
intro 3199
dne 3200
mp 810 3195 3201
intro 3202
mp 361 822 822
intro 3204
intro 3205
mp 812 822 3206
intro 3207
dne 3208
mp 361 3203 3209
intro 3210
mp 813 822 822
intro 3212
intro 3213
mp 815 822 3214
intro 3215
dne 3216
mp 813 3211 3217
intro 3218
mp 344 822 822
intro 3220
intro 3221
mp 815 822 3222
intro 3223
dne 3224
mp 344 3219 3225
intro 3226
mp 816 3227 822
mp 1772 822 3228
intro 3229
gen 3230
mp 818 822 3231
intro 3232
dne 3233
mp 1307 822 3234
intro 3235
gen 3236
mp 821 822 3237
intro 3238
dne 3239
intro 3240
gen 3241
gen 3242
gen 3243
gen 3244
gen 3245
gen 3246
intro 3247
* 296 1
+ 3249 5
= 3250 213
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 313 3255
imp 3256 89
+ 3249 17
= 3258 213
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 300 3263
imp 3264 89
* 211 213
s 3266
= 345 3267
imp 3268 89
all 3269
imp 3270 89
* 3267 1
+ 3272 112
= 3273 521
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
= 7 3267
imp 3281 89
all 3282
imp 3283 89
+ 3272 5
= 3285 521
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3284 3290
imp 3291 89
imp 3292 586
imp 3280 3293
* 214 521
s 3295
= 160 3296
imp 3297 89
all 3298
imp 3299 89
* 3296 1
+ 3301 17
= 3302 602
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
= 7 3296
imp 3310 89
all 3311
imp 3312 89
+ 3301 5
= 3314 602
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 104
imp 3309 3322
all 3323
= 240 513
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 238 3329
imp 3330 89
= 252 513
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 251 3336
imp 3337 89
imp 3338 104
imp 3331 3339
all 3340
all 3341
spec 264 127 822
spec 3342 266 3343
spec 3324 5 3344
spec 3294 1 3345
* 1 3267
+ 3347 5
= 521 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3284 3353
imp 3354 89
imp 3355 3292
* 159 521
s 3357
= 7 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 5
= 602 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
* 3358 1
+ 3372 5
= 3373 602
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3362 3378
imp 3379 89
imp 3371 3380
all 3381
= 513 273
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 271 3387
imp 3388 89
= 282 513
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 271 3394
imp 3395 89
imp 3389 3396
all 3397
all 3398
spec 293 127 822
spec 3399 112 3400
spec 3382 17 3401
spec 3356 5 3402
mp 309 3403 822
mp 3265 3346 3404
spec 3356 1 3402
mp 321 3406 822
mp 3257 3405 3407
intro 3408
intro 3409
gen 3410
gen 3411
gen 3412
gen 3413
gen 3414
mp 328 3248 3415
intro 3416
mp 271 822 822
intro 3418
intro 3419
mp 279 822 3420
intro 3421
dne 3422
mp 271 822 3423
mp 277 822 822
intro 3425
intro 3426
mp 279 822 3427
intro 3428
dne 3429
spec 3260 1 822
* 296 5
+ 3432 17
= 3433 1
= 1 213
refl 127
law 3436
subst 3435 127 273 822 3437
= 3433 42
= 3249 301
spec 66 267 822
spec 3440 1 3441
refl 282
law 3443
subst 3439 281 272 3442 3444
subst 3434 273 127 3438 3445
mp 283 3431 3446
intro 3447
mp 3262 822 3448
intro 3449
gen 3450
mp 276 3430 3451
intro 3452
dne 3453
mp 286 3424 3454
intro 3455
intro 3456
gen 3457
gen 3458
gen 3459
gen 3460
mp 294 3417 3461
intro 3462
imp 224 89
all 3464
= 112 17
+ 219 17
= 220 3467
+ 1 127
+ 1 112
= 3469 3470
= 127 112
imp 3471 3472
+ 1 213
= 3474 13
= 213 5
imp 3475 3476
all 3477
spec 46 112 822
spec 3478 17 3479
spec 3473 219 3480
* 214 17
+ 3482 127
= 3483 1
= 521 1
* 214 1
+ 3486 112
+ 3482 112
= 3487 3488
= 1 5
= 1 17
= 8 112
imp 3492 89
all 3493
imp 3494 89
imp 3495 586
imp 121 3496
spec 202 5 822
spec 3497 1 3498
= 345 214
imp 3500 89
all 3501
imp 3502 89
= 212 522
imp 3504 89
all 3505
imp 3506 89
* 214 5
+ 3508 112
= 3509 521
+ 3486 127
= 3511 521
imp 3512 187
imp 3510 3513
imp 3507 3514
= 448 823
imp 3516 89
all 3517
imp 3518 89
+ 523 127
= 3520 602
* 522 1
+ 3522 213
= 3523 602
imp 3524 187
imp 3521 3525
imp 3519 3526
all 3527
= 3045 1019
imp 3529 89
all 3530
imp 3531 89
+ 824 213
= 3533 513
* 823 1
+ 3535 17
= 3536 513
imp 3537 187
imp 3534 3538
imp 3532 3539
all 3540
all 3541
= 212 1498
imp 3543 89
all 3544
imp 3545 89
+ 1020 112
= 3547 1035
* 1019 1
+ 3549 17
= 3550 1035
imp 3551 187
imp 3548 3552
imp 3546 3553
all 3554
all 3555
all 3556
= 220 366
= 223 366
imp 3559 187
imp 3558 3560
imp 218 3561
all 3562
all 3563
all 3564
all 3565
spec 232 213 822
spec 3566 127 3567
spec 3557 17 3568
spec 3542 112 3569
spec 3528 1 3570
spec 3515 5 3571
mp 3503 3572 822
mp 224 3573 822
mp 221 3574 822
mp 108 3499 3575
= 448 522
imp 3577 89
all 3578
imp 3579 89
= 3483 521
= 3487 521
imp 3582 3495
imp 3581 3583
imp 3580 3584
= 3045 823
imp 3586 89
all 3587
imp 3588 89
+ 523 213
= 3590 602
+ 3522 127
= 3592 602
imp 3593 187
imp 3591 3594
imp 3589 3595
all 3596
+ 823 1
= 3598 1019
imp 3599 89
all 3600
imp 3601 89
+ 824 521
= 3603 513
imp 3604 3538
imp 3602 3605
all 3606
all 3607
spec 3557 112 3568
spec 3608 17 3609
spec 3597 5 3610
spec 3585 1 3611
mp 218 3612 822
mp 221 3613 822
mp 224 3614 822
mp 187 3576 3615
refl 5
law 3617
subst 3491 5 1 3616 3618
refl 1
law 3620
subst 3490 1 5 3619 3621
refl 3467
law 3623
subst 3489 5 1 3622 3624
= 1 3509
refl 223
law 3627
subst 3626 223 213 822 3628
subst 3485 223 3467 3625 3629
subst 3484 213 3467 3630 822
mp 3468 3481 3631
mp 3466 822 3632
intro 3633
gen 3634
mp 3465 822 3635
intro 3636
dne 3637
mp 37 822 3638
intro 3639
gen 3640
mp 243 822 3641
intro 3642
dne 3643
intro 3644
mp 256 822 822
intro 3646
intro 3647
mp 258 822 3648
intro 3649
dne 3650
mp 256 3645 3651
intro 3652
mp 251 822 822
intro 3654
intro 3655
mp 258 822 3656
intro 3657
dne 3658
mp 251 3653 3659
intro 3660
mp 259 3661 822
intro 3662
mp 244 822 822
intro 3664
intro 3665
mp 246 822 3666
intro 3667
dne 3668
mp 244 3663 3669
intro 3670
mp 238 822 822
intro 3672
intro 3673
mp 246 822 3674
intro 3675
dne 3676
mp 238 3671 3677
intro 3678
mp 247 3679 822
intro 3680
intro 3681
gen 3682
gen 3683
gen 3684
gen 3685
mp 265 3463 3686
intro 3687
s 3483
+ 3689 1
= 3690 3483
imp 3691 89
all 3692
imp 3693 89
spec 172 220 822
+ 3509 1
= 3696 3483
imp 3697 89
all 3698
imp 3699 89
= 3690 3509
imp 3701 89
all 3702
imp 3703 89
+ 1773 213
s 3705
+ 3706 1
* 522 17
+ 3708 127
= 3707 3709
imp 3710 89
all 3711
imp 3712 89
+ 3709 1
= 3714 5
imp 3715 89
all 3716
imp 3717 89
= 3707 5
imp 3719 89
all 3720
imp 3721 89
imp 3718 3722
imp 3713 3723
* 823 127
+ 3725 521
s 3726
+ 3727 1
= 3728 17
imp 3729 89
all 3730
imp 3731 89
= 3728 5
imp 3733 89
all 3734
imp 3735 89
imp 108 3736
imp 3732 3737
all 3738
s 220
spec 125 3740 822
spec 3739 223 3741
spec 3724 220 3742
+ 3482 214
+ 3744 1
= 3745 3509
imp 3746 89
all 3747
imp 3748 89
= 3690 3744
imp 3750 89
all 3751
imp 3752 89
+ 1773 522
= 3707 3754
imp 3755 89
all 3756
imp 3757 89
+ 3754 1
= 3759 5
imp 3760 89
all 3761
imp 3762 89
imp 3763 3722
imp 3758 3764
+ 219 211
spec 3739 3766 3741
spec 3765 223 3767
+ 3482 211
+ 3769 1
= 3770 3744
imp 3771 89
all 3772
imp 3773 89
= 3690 3769
imp 3775 89
all 3776
imp 3777 89
+ 1773 214
= 3707 3779
imp 3780 89
all 3781
imp 3782 89
+ 3779 1
= 3784 5
imp 3785 89
all 3786
imp 3787 89
imp 3788 3722
imp 3783 3789
+ 219 234
spec 3739 3791 3741
spec 3790 3766 3792
= 3740 3791
= 3689 1
imp 3795 3722
spec 110 3740 822
spec 3796 3791 3797
= 1 3769
addS 219 112
law 3800
refl 3791
law 3802
subst 3799 3791 3740 3801 3803
mp 3794 3798 3804
mp 3778 3793 3805
+ 3482 1
= 3807 3482
imp 3808 89
all 3809
imp 3810 89
+ 1773 1
= 3812 1773
imp 3813 89
all 3814
imp 3815 89
= 448 5
imp 3817 89
all 3818
imp 3819 89
+ 1773 5
= 3784 3821
imp 3822 89
all 3823
imp 3824 89
imp 3820 3825
imp 3816 3826
+ 3725 1
= 3828 3725
imp 3829 89
all 3830
imp 3831 89
+ 3725 17
+ 3833 1
+ 3725 5
= 3834 3835
imp 3836 89
all 3837
imp 3838 89
imp 108 3839
imp 3832 3840
all 3841
* 1019 213
+ 3843 1
= 3844 112
imp 3845 89
all 3846
imp 3847 89
+ 3843 17
+ 3849 1
= 3850 135
imp 3851 89
all 3852
imp 3853 89
imp 108 3854
imp 3848 3855
all 3856
all 3857
spec 144 219 822
spec 3858 219 3859
spec 3842 234 3860
spec 3827 211 3861
spec 92 219 822
mp 3811 3862 3863
mp 218 3864 822
mp 3774 3806 3865
mp 3753 3768 3866
+ 3508 1
= 3868 3509
imp 3869 89
all 3870
imp 3871 89
= 3745 3508
imp 3873 89
all 3874
imp 3875 89
= 3759 3708
imp 3877 89
all 3878
imp 3879 89
+ 3708 1
= 3881 5
imp 3882 89
all 3883
imp 3884 89
imp 3885 3763
imp 3880 3886
+ 3725 823
+ 3888 1
= 3889 17
imp 3890 89
all 3891
imp 3892 89
= 3889 5
imp 3894 89
all 3895
imp 3896 89
imp 108 3897
imp 3893 3898
all 3899
spec 125 3766 822
spec 3900 222 3901
spec 3887 223 3902
* 214 159
+ 3904 1
= 3905 3508
imp 3906 89
all 3907
imp 3908 89
= 3745 3904
imp 3910 89
all 3911
imp 3912 89
* 522 234
= 3759 3914
imp 3915 89
all 3916
imp 3917 89
+ 3914 1
= 3919 5
imp 3920 89
all 3921
imp 3922 89
imp 3923 3763
imp 3918 3924
* 211 6
spec 3900 3926 3901
spec 3925 222 3927
= 3766 3926
= 3744 1
imp 3930 3763
spec 110 3766 822
spec 3931 3926 3932
= 1 3904
mulS 211 5
law 3935
refl 3926
law 3937
subst 3934 3926 3766 3936 3938
mp 3929 3933 3939
mp 3913 3928 3940
= 448 214
imp 3942 89
all 3943
imp 3944 89
= 3045 522
imp 3946 89
all 3947
imp 3948 89
= 3919 523
imp 3950 89
all 3951
imp 3952 89
imp 3010 3953
imp 3949 3954
= 3598 823
imp 3956 89
all 3957
imp 3958 89
* 823 17
+ 3960 1
= 3961 824
imp 3962 89
all 3963
imp 3964 89
imp 108 3965
imp 3959 3966
all 3967
+ 1019 1
= 3969 112
imp 3970 89
all 3971
imp 3972 89
* 1019 17
+ 3974 1
= 3975 148
imp 3976 89
all 3977
imp 3978 89
imp 108 3979
imp 3973 3980
all 3981
all 3982
spec 157 211 822
spec 3983 211 3984
spec 3968 6 3985
spec 3955 1 3986
spec 92 211 822
mp 3945 3987 3988
mp 195 3989 822
mp 3909 3941 3990
mp 3876 3903 3991
= 223 223
spec 3870 17 822
mp 3993 3994 3628
intro 3995
mp 3872 3992 3996
mp 3749 3867 3997
mp 3704 3743 3998
= 223 220
= 3509 1
imp 4001 3718
spec 110 223 822
spec 4002 220 4003
= 1 3483
refl 220
law 4006
subst 4005 220 213 822 4007
subst 4001 213 220 4008 822
mp 4000 4004 4009
mp 3700 3999 4010
mp 3694 3695 4011
intro 4012
imp 187 89
spec 209 1 822
spec 208 5 4015
mp 4014 4016 822
mp 195 4013 4017
intro 4018
dne 4019
intro 4020
intro 4021
intro 4022
gen 4023
gen 4024
gen 4025
gen 4026
gen 4027
gen 4028
mp 233 3688 4029
intro 4030
imp 3490 89
spec 198 1 822
spec 197 5 4033
imp 121 89
imp 4035 3495
spec 189 5 822
spec 4036 1 4037
mp 183 4038 822
mp 187 4034 4039
imp 586 121
spec 110 5 822
spec 4041 1 4042
subst 3490 1 5 822 3621
mp 104 4043 4044
mp 108 822 4045
intro 4046
mp 4032 4040 4047
intro 4048
gen 4049
gen 4050
mp 210 4031 4051
intro 4052
= 160 17
imp 4054 89
all 4055
imp 4056 89
spec 172 5 822
= 212 17
imp 4059 89
all 4060
imp 4061 89
= 212 5
imp 4063 89
all 4064
imp 4065 89
imp 108 4066
imp 4062 4067
all 4068
spec 125 6 822
spec 4069 1 4070
spec 3012 5 4071
imp 586 89
imp 4073 3010
imp 121 4074
spec 198 5 822
spec 4075 1 4076
mp 108 4077 822
mp 191 4078 822
mp 195 4072 4079
mp 187 4080 822
mp 4057 4058 4081
intro 4082
dne 4083
intro 4084
intro 4085
gen 4086
gen 4087
mp 203 4053 4088
intro 4089
spec 181 1 822
mp 175 4091 822
= 212 112
imp 4093 89
all 4094
imp 4095 89
spec 4094 1 822
+ 211 5
= 4098 1
= 1 112
= 1 133
refl 135
law 4102
subst 4101 135 17 822 4103
refl 17
law 4105
subst 4100 17 135 4104 4106
= 4098 128
subst 3491 5 176 822 3618
+ 51 3470
+ 112 176
+ 127 6
= 1 4112
= 4112 1
+ 112 329
+ 51 5
+ 127 4116
= 4117 1
+ 51 113
+ 127 5
+ 51 4120
= 4121 329
= 128 3469
spec 15 112 822
spec 4123 1 4124
refl 4119
law 4126
subst 4122 113 3470 4125 4127
+ 127 329
+ 51 128
= 4129 4130
+ 213 8
+ 213 1
+ 5 4133
= 4132 4134
all 4135
spec 34 112 822
spec 4136 51 4137
spec 4131 1 4138
subst 4118 4119 4110 4128 4139
= 4112 128
= 6 1
+ 1 51
spec 15 1 822
spec 14 51 4144
+ 5 51
= 1 4146
= 4146 1
+ 1 0
s 4149
+ 5 0
s 4151
= 4152 176
add0 1
law 4154
refl 4150
law 4156
subst 4153 4149 1 4155 4157
addS 1 0
law 4159
subst 4148 4150 176 4158 4160
refl 4143
law 4162
subst 4147 4143 176 4161 4163
subst 4142 4143 329 4145 4164
refl 4111
law 4166
subst 4141 176 329 4165 4167
subst 4114 4115 4110 4140 4168
subst 4113 4111 4110 4169 4167
+ 51 112
+ 4171 1
+ 51 127
+ 4173 5
= 4174 1
+ 4173 1
= 4176 4130
+ 4116 1
+ 51 8
= 4178 4179
all 4180
spec 23 51 822
spec 4181 112 4182
spec 4177 1 4183
subst 4175 4119 4110 4128 4184
= 4098 13
= 211 1
+ 112 51
spec 4123 51 4124
+ 127 51
= 1 4190
= 4190 1
+ 112 0
s 4193
+ 127 0
s 4195
= 4196 176
add0 112
law 4198
refl 4194
law 4200
subst 4197 4193 112 4199 4201
addS 112 0
law 4203
subst 4192 4194 234 4202 4204
refl 4188
law 4206
subst 4191 4188 234 4205 4207
subst 4187 4188 4171 4189 4208
refl 345
law 4210
subst 4186 234 4171 4209 4211
subst 4099 4172 4110 4185 4212
subst 4099 4110 4111 4170 4213
subst 4108 176 5 4109 4214
subst 4099 135 17 4107 4215
mp 3003 4097 4216
intro 4217
mp 4096 822 4218
intro 4219
gen 4220
mp 179 4092 4221
intro 4222
dne 4223
mp 3006 822 4224
intro 4225
= 112 1
= 112 113
subst 3490 1 0 822 3621
= 1 4193
+ 17 0
add0 17
law 4232
refl 4231
law 4234
subst 4230 4231 17 4233 4235
subst 4228 0 1 4229 4236
subst 4227 25 5 822 4237
mp 37 822 4238
intro 4239
dne 4240
mp 3006 822 4241
intro 4242
mp 175 4226 4243
intro 4244
dne 4245
mp 3006 822 4246
intro 4247
gen 4248
mp 107 822 4249
intro 4250
dne 4251
intro 4252
intro 4253
gen 4254
gen 4255
mp 199 4090 4256
intro 4257
imp 195 89
= 8 159
imp 4260 89
all 4261
imp 4262 89
imp 4259 4263
all 4264
imp 189 4265
all 4266
imp 97 89
= 8 0
imp 4269 89
all 4270
imp 4271 89
imp 4268 4272
all 4273
ind 189
spec 97 1 822
mp 97 822 4276
intro 4277
dne 4278
intro 4279
gen 4280
mp 4274 4275 4281
= 25 234
imp 4283 89
all 4284
imp 4285 89
= 8 211
imp 4287 89
all 4288
imp 4289 89
spec 166 1 822
spec 165 17 4291
= 128 5
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
= 8 127
imp 4298 89
all 4299
imp 4300 89
imp 4297 4301
spec 4302 1 822
= 212 6
imp 4304 89
all 4305
imp 4306 89
imp 4296 4307
spec 166 17 822
spec 4308 1 4309
mp 121 4310 822
subst 4066 176 5 4109 4311
mp 3006 822 4312
intro 4313
mp 4035 4303 4314
mp 3495 4292 4315
subst 4290 176 5 4109 4316
mp 4286 822 4317
intro 4318
gen 4319
mp 179 4092 4320
intro 4321
dne 4322
mp 4263 822 4323
intro 4324
= 8 234
imp 4326 89
all 4327
imp 4328 89
spec 97 6 822
subst 4329 0 1 4229 4330
mp 4263 822 4331
intro 4332
mp 175 4325 4333
intro 4334
dne 4335
intro 4336
gen 4337
intro 4338
gen 4339
mp 4267 4282 4340
mp 190 4258 4341
intro 4342
= 176 0
imp 4344 89
= 6 176
imp 4346 89
all 4347
imp 4348 89
imp 4345 4349
imp 181 4350
all 4351
= 0 0
imp 4353 89
= 0 176
imp 4355 89
all 4356
imp 4357 89
imp 4354 4358
ind 181
refl 0
law 4361
mp 4353 822 4362
intro 4363
dne 4364
intro 4365
mp 4359 4360 4366
= 176 176
spec 4347 1 822
refl 176
law 4370
mp 4368 4369 4371
intro 4372
intro 4373
intro 4374
gen 4375
mp 4352 4367 4376
mp 182 4343 4377
intro 4378
nz 1
law 4380
+ 5 176
= 4382 4151
+ 1 6
= 4384 4149
= 6 0
imp 4385 4386
+ 1 159
= 4388 13
= 159 5
imp 4389 4390
all 4391
spec 46 176 822
spec 4392 0 4393
spec 4387 5 4394
+ 17 6
= 4396 1
+ 159 5
= 4398 1
= 1 4231
add0 5
law 4401
refl 4151
law 4403
subst 4400 4151 5 4402 4404
subst 4399 5 4151 4405 822
+ 51 13
= 1 4398
+ 51 17
+ 4409 5
= 4410 1
+ 51 18
= 4412 329
= 25 42
spec 15 5 822
spec 4414 1 4415
refl 4179
law 4417
subst 4413 8 13 4416 4418
+ 4409 1
+ 51 25
= 4420 4421
spec 4181 5 4182
spec 4422 1 4423
subst 4411 4179 4407 4419 4424
= 4398 13
= 159 1
spec 4414 51 4415
+ 17 51
= 1 4429
= 4429 1
s 4231
= 4432 176
refl 4152
law 4434
subst 4433 4151 5 4402 4435
addS 5 0
law 4437
subst 4431 4152 6 4436 4438
refl 4146
law 4440
subst 4430 4146 6 4439 4441
subst 4427 4146 4116 4428 4442
refl 7
law 4444
subst 4426 6 4116 4443 4445
subst 4399 4178 4407 4425 4446
subst 4408 7 4407 4447 4445
+ 5 329
+ 17 4116
= 4450 1
+ 17 329
= 4452 4421
+ 112 8
+ 5 113
= 4454 4455
all 4456
spec 34 5 822
spec 4457 51 4458
spec 4453 1 4459
subst 4451 4179 4407 4419 4460
= 4396 25
refl 4382
law 4463
subst 4462 176 329 4165 4464
subst 4397 4449 4407 4461 4465
subst 4397 4407 7 4448 4466
subst 4397 7 4151 4406 4467
mp 4383 4395 4468
mp 4344 4381 4469
mp 89 822 4470
intro 4471
gen 4472
mp 170 822 4473
intro 4474
dne 4475
intro 4476
gen 4477
mp 173 4379 4478
intro 4479
= 345 159
imp 4481 89
all 4482
imp 4483 89
spec 4482 1 822
+ 234 5
= 4486 176
= 1 135
refl 25
law 4489
subst 4488 25 5 822 4490
subst 3491 5 25 4491 3618
= 4486 1
+ 51 42
s 25
s 135
= 1 4496
= 4496 1
+ 42 51
+ 5 112
+ 4500 51
= 4501 1
+ 1 4409
= 4449 4179
spec 34 1 822
spec 33 51 4505
spec 4504 17 4506
+ 1 4429
+ 5 4188
= 4509 8
= 113 3470
spec 15 17 822
spec 4511 51 4512
refl 4508
law 4514
subst 4510 4429 4409 4513 4515
+ 4500 1
= 4517 4455
spec 23 1 822
spec 22 17 4519
spec 4518 51 4520
subst 4502 4508 4503 4516 4521
subst 4502 4503 4494 4507 4522
s 42
= 1 4501
+ 42 0
s 4526
+ 4500 0
s 4528
= 4529 176
add0 42
law 4531
refl 4527
law 4533
subst 4530 4526 42 4532 4534
addS 42 0
law 4536
subst 4502 4527 4524 4535 4537
refl 4499
law 4539
subst 4525 4499 4524 4538 4540
= 4496 176
spec 4511 1 4512
refl 4495
law 4544
subst 4542 25 42 4543 4545
subst 4498 4524 4499 4541 4546
subst 4498 4499 4494 4523 4547
subst 4497 4495 4494 4548 4545
+ 4171 5
= 4550 1
+ 51 135
= 4552 329
refl 4421
law 4554
subst 4553 25 42 4543 4555
= 4172 4119
spec 4181 17 4182
spec 4557 1 4558
subst 4551 4421 4494 4556 4559
= 4486 13
= 234 1
= 1 4188
= 4188 1
= 4194 176
refl 4432
law 4566
subst 4565 4231 17 4233 4567
addS 17 0
law 4569
subst 4564 4432 159 4568 4570
refl 4429
law 4572
subst 4563 4429 159 4571 4573
subst 4562 4429 4409 4513 4574
refl 160
law 4576
subst 4561 159 4409 4575 4577
subst 4493 4420 4494 4560 4578
subst 4493 4494 4495 4549 4579
subst 4487 25 5 4492 4580
mp 161 4485 4581
intro 4582
mp 4484 822 4583
intro 4584
gen 4585
mp 107 822 4586
intro 4587
dne 4588
intro 4589
gen 4590
gen 4591
mp 167 4480 4592
intro 4593
* 213 112
+ 4595 1
= 4596 146
imp 4597 89
all 4598
imp 4599 89
* 521 127
+ 4601 1
= 4602 4595
imp 4603 89
all 4604
imp 4605 89
* 5 112
* 127 1
+ 4607 4608
+ 4595 4609
= 4610 146
spec 4604 4609 822
* 17 127
+ 4613 64
+ 4601 4614
* 1 112
= 4615 4616
+ 213 5
+ 521 17
= 1 4619
refl 4618
law 4621
subst 4620 4618 127 822 4622
subst 3435 127 4618 4623 3437
* 4619 5
+ 4613 4625
+ 4601 4626
* 4619 1
= 4627 4628
= 1 4120
refl 113
law 4631
subst 4630 113 17 822 4632
subst 4100 17 113 4633 4106
= 4627 1
* 1 213
* 112 213
+ 4607 4637
+ 4636 4638
+ 64 4639
* 4618 113
* 4619 4120
= 1 4642
= 4642 1
+ 5 213
* 4645 3470
+ 17 521
+ 5 127
* 4647 4648
= 4649 1
+ 64 4607
+ 4636 4637
+ 4651 4652
* 5 17
+ 4654 4613
* 5 521
* 127 521
+ 4656 4657
+ 4655 4658
= 4659 1
+ 4607 4652
+ 64 4661
+ 4613 4658
+ 4654 4663
+ 4654 1
= 4664 4665
+ 4656 1
+ 4613 4667
+ 4613 1
+ 4656 4669
= 4668 4670
+ 4637 8
+ 4637 1
+ 5 4673
= 4672 4674
all 4675
spec 34 4607 822
spec 4676 4636 4677
spec 4671 4637 4678
refl 4662
law 4680
subst 4666 4661 4639 4679 4681
+ 4655 1
+ 4654 4669
= 4683 4684
* 17 112
+ 4686 5
+ 4687 1
+ 4686 8
= 4688 4689
all 4690
spec 23 64 822
spec 4691 4607 4692
spec 4685 4652 4693
subst 4660 4662 4640 4682 4694
* 5 3470
* 213 3470
+ 4696 4697
* 17 4648
* 521 4648
+ 4699 4700
= 4701 1
+ 4651 4697
+ 4655 4700
= 4704 4683
= 4700 1
* 213 1
+ 4707 4595
* 521 5
+ 4709 4601
= 4710 1
+ 4636 4595
+ 4656 4601
= 4713 4667
* 521 1
* 1 521
= 4715 4716
spec 66 213 822
spec 4717 112 4718
refl 4712
law 4720
subst 4714 4595 4637 4719 4721
+ 1 4601
= 4710 4723
spec 4717 1 4718
refl 4708
law 4726
subst 4724 4707 4636 4725 4727
subst 4711 4712 4652 4722 4728
* 521 8
+ 4709 4715
= 4730 4731
* 602 8
* 602 5
* 602 1
+ 4734 4735
= 4733 4736
all 4737
spec 74 213 822
spec 4738 1 4739
spec 4732 112 4740
subst 4706 4708 4652 4729 4741
refl 4703
law 4743
subst 4705 4697 4652 4742 4744
+ 1 4700
= 4701 4746
= 4699 1
+ 59 4607
+ 69 4613
+ 1 4613
= 4750 4751
* 1 17
= 70 4753
spec 66 5 822
spec 4754 1 4755
refl 4749
law 4757
subst 4752 59 64 4756 4758
* 112 8
* 112 1
+ 148 4761
= 4760 4762
all 4763
spec 74 5 822
spec 4764 1 4765
spec 72 112 4766
subst 4748 4749 4651 4759 4767
refl 4698
law 4769
subst 4747 4696 4651 4768 4770
subst 4702 4703 4653 4745 4771
* 4647 1
+ 70 4715
= 4773 4774
* 135 1
+ 4761 59
= 4776 4777
all 4778
spec 80 5 822
spec 4779 213 4780
spec 4775 3470 4781
subst 4650 4698 4653 4772 4782
subst 4650 4653 4640 4695 4783
* 4645 113
* 4647 4120
= 4786 4773
refl 4785
law 4788
subst 4787 113 3470 4125 4789
* 1 4120
= 4642 4791
+ 521 1
+ 1 521
= 4793 4794
spec 15 213 822
spec 4795 5 4796
refl 4641
law 4798
subst 4792 4618 4645 4797 4799
subst 4644 4785 4646 4790 4800
subst 4644 4646 4640 4784 4801
subst 4643 4641 4640 4802 4799
+ 4636 4607
+ 64 4804
+ 4637 4805
+ 4656 4613
+ 4654 4807
+ 4657 4808
= 4809 1
+ 4637 4804
+ 64 4811
+ 4657 4807
+ 4654 4813
= 4814 4665
= 4813 1
+ 4637 4607
+ 4636 4817
+ 4657 4613
+ 4656 4819
= 4820 4667
+ 4657 1
+ 1 4657
= 4822 4823
spec 15 4637 822
spec 4824 4607 4825
refl 4818
law 4827
subst 4821 4817 4638 4826 4828
+ 4657 4667
+ 4656 4822
= 4830 4831
* 213 602
+ 4833 8
+ 4833 1
+ 5 4835
= 4834 4836
all 4837
spec 34 4637 822
spec 4838 4636 4839
spec 4832 4607 4840
subst 4816 4818 4639 4829 4841
refl 4812
law 4843
subst 4815 4811 4639 4842 4844
+ 4657 4665
+ 4654 4822
= 4846 4847
spec 4838 64 4839
spec 4848 4804 4849
subst 4810 4812 4640 4845 4850
* 4618 1
+ 4607 4852
+ 4637 4853
+ 4657 4626
= 4855 4822
= 4626 1
+ 64 4636
+ 4607 4858
+ 4654 4656
+ 4613 4860
= 4861 1
+ 4607 4636
+ 64 4863
+ 4613 4656
+ 4654 4865
= 4866 4665
= 4669 4751
spec 15 4607 822
spec 4868 4636 4869
refl 4864
law 4871
subst 4867 4863 4804 4870 4872
+ 4613 4665
= 4874 4684
spec 4676 64 4677
spec 4875 4636 4876
subst 4862 4864 4805 4873 4877
= 4626 4669
= 4625 1
* 4645 1
* 4647 5
= 4882 1
+ 59 4707
+ 69 4709
= 4885 1
+ 64 4707
+ 4654 4709
= 4888 4665
refl 4887
law 4890
subst 4889 4707 4636 4725 4891
+ 1 4709
= 4885 4893
refl 4884
law 4895
subst 4894 59 64 4756 4896
subst 4886 4887 4858 4892 4897
spec 4775 1 4781
subst 4883 4884 4858 4898 4899
= 4625 64
refl 4852
law 4902
subst 4901 4618 4645 4797 4903
subst 4880 4881 4858 4900 4904
refl 4853
law 4906
subst 4879 4852 4858 4905 4907
subst 4857 4859 4805 4878 4908
refl 4854
law 4910
subst 4856 4853 4805 4909 4911
+ 1 4626
= 4627 4913
+ 4595 4853
refl 4915
law 4916
subst 4914 4595 4637 4719 4917
subst 4635 4854 4806 4912 4918
subst 4635 4806 4640 4851 4919
subst 4635 4640 4641 4803 4920
subst 4629 113 17 4634 4921
subst 4617 4618 127 4624 4922
mp 4611 4612 4923
intro 4924
mp 4606 822 4925
intro 4926
gen 4927
mp 116 822 4928
intro 4929
dne 4930
mp 4600 822 4931
intro 4932
gen 4933
mp 131 822 4934
intro 4935
dne 4936
intro 4937
intro 4938
gen 4939
gen 4940
gen 4941
gen 4942
mp 158 4594 4943
intro 4944
+ 213 112
+ 4946 1
= 4947 133
imp 4948 89
all 4949
imp 4950 89
+ 521 127
+ 4952 1
= 4953 4946
imp 4954 89
all 4955
imp 4956 89
+ 4946 8
= 4958 133
spec 4955 8 822
+ 4952 18
= 4961 3470
+ 4619 1
= 4961 4963
= 4961 1
+ 112 213
+ 5 4966
+ 1 4967
+ 4618 113
+ 4619 4120
= 1 4970
= 4970 1
+ 4645 3470
+ 4647 4648
= 4974 1
+ 1 4966
+ 5 4976
spec 4457 1 4458
spec 32 4966 4978
+ 213 3470
+ 5 4980
+ 521 4648
+ 17 4982
= 4983 25
= 4982 1
+ 1 4946
+ 5 4952
= 4987 8
spec 4795 112 4796
refl 4986
law 4990
subst 4988 4946 4966 4989 4991
+ 521 8
+ 5 4793
= 4993 4994
+ 602 8
+ 5 608
= 4996 4997
all 4998
spec 34 213 822
spec 4999 1 5000
spec 4995 112 5001
subst 4985 4986 4976 4992 5002
refl 4981
law 5004
subst 4984 4980 4976 5003 5005
+ 4647 1
+ 17 4793
= 5007 5008
+ 135 1
= 5010 4454
all 5011
spec 23 5 822
spec 5012 213 5013
spec 5009 3470 5014
subst 4975 4981 4977 5006 5015
subst 4975 4977 4968 4979 5016
+ 4645 113
+ 4647 4120
= 5019 5007
refl 5018
law 5021
subst 5020 113 3470 4125 5022
+ 1 4120
= 4970 5024
refl 4969
law 5026
subst 5025 4618 4645 4797 5027
subst 4972 5018 4973 5023 5028
subst 4972 4973 4968 5017 5029
subst 4971 4969 4968 5030 5027
+ 4966 13
+ 127 521
+ 5 17
+ 5033 5034
= 5035 1
+ 1 4645
+ 112 5037
+ 5 4647
+ 127 5039
= 5040 1
+ 112 4645
+ 1 5042
+ 127 4647
+ 5 5044
= 5045 8
+ 127 25
+ 17 128
= 5047 5048
spec 4136 5 4137
spec 5049 213 5050
refl 5043
law 5052
subst 5046 5042 4967 5051 5053
+ 127 8
+ 5 128
= 5055 5056
spec 4136 1 4137
spec 5057 4645 5058
subst 5041 5043 4968 5054 5059
+ 213 13
+ 112 5061
+ 521 5034
+ 127 5063
= 5064 128
= 5063 1
+ 1 4618
+ 5 4619
= 5068 8
refl 5067
law 5070
subst 5069 4618 4645 4797 5071
spec 4995 5 5001
subst 5066 5067 5037 5072 5073
refl 5062
law 5075
subst 5065 5061 5037 5074 5076
+ 5033 1
+ 127 4793
= 5078 5079
+ 4618 1
= 5081 4132
all 5082
spec 23 112 822
spec 5083 213 5084
spec 5080 13 5085
subst 5036 5062 5038 5077 5086
subst 5036 5038 4968 5060 5087
+ 4966 8
+ 5033 18
= 5090 5078
refl 5089
law 5092
subst 5091 8 13 4416 5093
+ 1 18
= 4961 5095
refl 4958
law 5097
subst 5096 4946 4966 4989 5098
subst 4965 5089 5032 5094 5099
subst 4965 5032 4968 5088 5100
subst 4965 4968 4969 5031 5101
subst 4964 113 17 4634 5102
subst 4962 4618 127 4624 5103
mp 4959 4960 5104
intro 5105
mp 4957 822 5106
intro 5107
gen 5108
mp 116 822 5109
intro 5110
dne 5111
mp 4951 822 5112
intro 5113
gen 5114
mp 131 822 5115
intro 5116
dne 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
mp 145 4945 5124
intro 5125
= 128 17
imp 5127 89
all 5128
imp 5129 89
= 4133 112
imp 5131 89
all 5132
imp 5133 89
= 5055 17
spec 5132 8 822
+ 213 18
= 5137 1
= 5137 13
= 1 127
+ 213 17
= 1 5141
refl 4120
law 5143
subst 5142 4120 112 822 5144
refl 112
law 5146
subst 5140 112 4120 5145 5147
+ 1 4648
+ 4120 1
+ 5141 5
= 1 5151
= 5151 1
+ 4648 1
+ 17 213
+ 5155 5
= 5156 1
+ 5 3469
spec 32 127 4978
+ 17 4618
= 5160 25
= 4133 3474
spec 15 127 822
spec 5162 1 5163
refl 5056
law 5165
subst 5161 128 3469 5164 5166
+ 5155 1
+ 17 4133
= 5168 5169
spec 5012 127 5013
spec 5170 1 5171
subst 5157 5056 5158 5167 5172
subst 5157 5158 5149 5159 5173
= 5151 13
spec 5162 5 5163
refl 5150
law 5177
subst 5175 4120 4648 5176 5178
subst 5153 5154 5149 5174 5179
subst 5152 5150 5149 5180 5178
+ 127 13
+ 213 5034
= 5183 1
+ 5 5141
= 5185 8
refl 5024
law 5187
subst 5186 4120 4648 5176 5188
all 4995
spec 34 127 822
spec 5190 1 5191
spec 4135 5 5192
subst 5184 5024 5149 5189 5193
= 5137 4133
refl 5055
law 5196
subst 5195 8 13 4416 5197
subst 5138 5182 5149 5194 5198
subst 5138 5149 5150 5181 5199
subst 5139 4120 112 5148 5200
subst 5138 113 17 4634 5201
mp 5135 5136 5202
intro 5203
mp 5134 822 5204
intro 5205
gen 5206
mp 116 822 5207
intro 5208
dne 5209
mp 5130 822 5210
intro 5211
gen 5212
mp 116 822 5213
intro 5214
dne 5215
intro 5216
intro 5217
gen 5218
gen 5219
gen 5220
mp 126 5126 5221
intro 5222
= 4151 1
spec 106 0 822
= 4231 1
subst 5226 5 1 822 4402
mp 5224 5225 5227
intro 5228
intro 5229
gen 5230
gen 5231
mp 111 5223 5232
intro 5233
= 4143 176
spec 100 51 822
= 1 6
subst 5237 176 329 4165 4371
subst 4148 329 176 5238 4145
mp 5235 5236 5239
intro 5240
gen 5241
mp 103 5234 5242
intro 5243
spec 95 1 822
spec 3 1 822
mp 3 5245 5246
intro 5247
gen 5248
mp 98 5244 5249
intro 5250
= 4149 1
spec 90 0 822
mp 5252 5253 4155
intro 5254
gen 5255
mp 93 5251 5256
intro 5257
* 69 176
* 5 176
* 17 5260
= 5259 5261
imp 84 5262
all 5263
* 59 0
* 1 0
* 5 5266
= 5265 5267
ind 84
* 69 0
= 5270 1
= 0 1
* 5 0
* 17 0
= 5274 70
= 1 5273
mul0 1
law 5277
refl 5266
law 5279
subst 5276 5266 0 5278 5280
refl 5273
law 5282
subst 5275 0 5266 5281 5283
= 1 5274
mul0 5
law 5286
subst 5285 5273 0 5287 5283
subst 5272 5273 5267 5284 5288
mul0 59
law 5290
subst 5271 0 5267 5289 5291
mp 5268 5269 5292
* 112 17
* 5294 6
= 5295 1
+ 82 69
* 5294 5
+ 5298 5294
= 5299 1
+ 83 69
* 112 69
+ 5302 5294
= 5303 1
+ 59 5
* 17 5305
+ 69 17
* 112 5307
= 5308 4761
* 17 6
= 1 5310
mulS 5 1
law 5312
refl 5260
law 5314
subst 5311 5260 5305 5313 5315
refl 5306
law 5317
subst 5309 5305 5260 5316 5318
= 1 5308
+ 69 1
* 112 5321
+ 5302 4761
= 5322 5323
* 127 8
* 127 5
+ 5326 4608
= 5325 5327
all 5328
spec 74 17 822
spec 5329 59 5330
spec 5324 5 5331
subst 5320 5306 5301 5332 5318
subst 5304 5306 5261 5319 5333
+ 1 5294
= 5299 5335
refl 5297
law 5337
subst 5336 82 83 822 5338
subst 5300 5301 5261 5334 5339
mulS 69 1
law 5341
subst 5296 5297 5261 5340 5342
intro 5343
gen 5344
mp 5264 5293 5345
gen 5346
gen 5347
mp 87 5258 5348
intro 5349
+ 112 17
* 5351 5
= 5352 1
* 1 18
* 5 5351
= 5355 1
+ 4753 64
+ 4607 4654
= 5358 1
+ 70 64
+ 148 4654
+ 148 1
= 5361 5362
spec 66 1 822
spec 65 5 5364
refl 5360
law 5366
subst 5363 64 59 5365 5367
+ 1 4654
= 5358 5369
spec 65 17 5364
refl 5357
law 5372
subst 5370 4753 70 5371 5373
subst 5359 5360 77 5368 5374
* 5 113
+ 4607 59
= 5376 5377
spec 74 1 822
spec 73 17 5379
spec 5378 5 5380
subst 5356 5357 77 5375 5381
* 5351 1
* 1 5351
= 5383 5384
spec 66 18 822
spec 5385 1 5386
subst 5353 5354 77 5382 5387
gen 5388
gen 5389
gen 5390
mp 81 5350 5391
intro 5392
* 17 4382
* 17 176
+ 69 5395
= 5394 5396
imp 72 5397
all 5398
* 5 4149
+ 59 5273
= 5400 5401
ind 72
* 17 4151
= 5404 1
= 69 1
+ 59 0
+ 69 0
= 5408 5321
refl 5407
law 5410
subst 5409 0 5273 5288 5411
= 1 5408
add0 59
law 5414
subst 5413 5407 59 5415 5411
subst 5406 5407 5401 5412 5416
= 5404 70
refl 5400
law 5419
subst 5418 4149 1 4155 5420
subst 5405 59 5401 5417 5421
mp 5402 5403 5422
* 112 4396
= 5424 1
* 17 9
* 112 754
= 5427 1
+ 68 17
* 112 18
+ 5430 112
= 5431 1
+ 71 17
+ 5294 148
+ 5434 112
= 5435 1
+ 70 17
+ 69 5437
+ 148 112
+ 5294 5439
+ 5294 1
= 5440 5441
* 112 6
= 1 5443
mulS 17 1
law 5445
refl 5395
law 5447
subst 5444 5395 5437 5446 5448
refl 5438
law 5450
subst 5442 5437 5395 5449 5451
+ 5434 1
+ 5294 5362
= 5453 5454
* 127 112
+ 5456 5
+ 5457 1
+ 5456 8
= 5458 5459
all 5460
spec 23 69 822
spec 5461 70 5462
spec 5455 17 5463
subst 5436 5438 5396 5452 5464
= 5431 3470
refl 5429
law 5467
subst 5466 68 71 822 5468
subst 5432 5433 5396 5465 5469
mulS 17 8
law 5471
subst 5428 5429 5396 5470 5472
= 5424 4761
addS 5 1
law 5475
refl 5394
law 5477
subst 5474 4382 9 5476 5478
subst 5425 5426 5396 5473 5479
intro 5480
gen 5481
mp 5399 5423 5482
gen 5483
gen 5484
mp 75 5393 5485
intro 5486
* 176 5
= 5260 5488
imp 65 5489
all 5490
= 5266 48
ind 65
= 5273 1
* 0 5
= 1 5495
spec 49 1 822
refl 48
law 5498
subst 5496 48 0 5497 5499
subst 5494 0 48 5500 5278
mp 5492 5493 5501
= 5310 1
= 5307 1
+ 64 5
* 6 17
= 1 5506
spec 62 1 822
spec 61 5 5508
refl 5488
law 5510
subst 5507 5488 5505 5509 5511
= 5307 42
refl 5305
law 5514
subst 5513 59 64 822 5515
subst 5504 5505 5488 5512 5516
subst 5503 5305 5488 5517 5313
intro 5518
gen 5519
mp 5491 5502 5520
gen 5521
mp 67 5487 5522
intro 5523
* 6 176
+ 5260 176
= 5525 5526
imp 61 5527
all 5528
* 176 0
+ 5266 0
= 5530 5531
ind 61
* 6 0
= 5534 1
+ 5273 0
= 1 5536
add0 5266
law 5538
refl 5531
law 5540
subst 5537 5531 5266 5539 5541
subst 5272 5266 5531 5542 5281
mul0 176
law 5544
subst 5535 0 5531 5543 5545
mp 5532 5533 5546
* 159 6
= 5548 1
+ 58 6
+ 425 159
= 5551 1
+ 60 6
+ 69 5
+ 5554 159
= 5555 1
+ 60 5
s 5557
+ 5554 17
s 5559
= 5560 1
+ 5305 1
s 5562
+ 5307 5
s 5564
= 5565 1
+ 5305 176
+ 5307 6
= 5568 4384
refl 5567
law 5570
subst 5569 5305 5260 5316 5571
= 1 5568
addS 5305 1
law 5574
subst 5573 5567 5563 5575 5571
subst 5566 5567 5526 5572 5576
= 5560 176
+ 5554 1
+ 5321 5
= 5579 5580
+ 5294 5
+ 5582 1
+ 5441 5
= 5583 5584
all 5585
spec 29 59 822
spec 5586 1 5587
spec 5581 5 5588
refl 5558
law 5590
subst 5578 5557 5562 5589 5591
subst 5561 5563 5526 5577 5592
addS 60 5
law 5594
subst 5556 5558 5526 5593 5595
= 5551 4388
refl 5550
law 5598
subst 5597 58 60 822 5599
subst 5552 5553 5526 5596 5600
mulS 6 1
law 5602
subst 5549 5550 5526 5601 5603
intro 5604
gen 5605
mp 5529 5547 5606
gen 5607
mp 63 5524 5608
intro 5609
* 51 176
= 5611 176
imp 56 5612
all 5613
* 51 0
= 5615 0
ind 56
mul0 51
law 5618
mp 5616 5617 5619
* 51 6
= 5621 1
+ 55 51
+ 330 51
= 5624 1
+ 55 0
s 5626
+ 330 0
s 5628
= 5629 1
s 55
= 331 176
refl 5631
law 5633
subst 5632 55 1 822 5634
= 5629 176
add0 55
law 5637
refl 5627
law 5639
subst 5636 5626 55 5638 5640
subst 5630 5631 176 5635 5641
addS 55 0
law 5643
subst 5625 5627 176 5642 5644
mulS 51 1
law 5646
subst 5622 5623 176 5645 5647
intro 5648
gen 5649
mp 5614 5620 5650
mp 57 5610 5651
intro 5652
* 5 51
= 5654 1
+ 5266 1
+ 5273 5
= 5657 1
= 5657 13
refl 5656
law 5660
subst 5659 5266 0 5278 5661
subst 5658 2 1 5246 5662
mulS 1 0
law 5664
subst 5655 5656 1 5663 5665
gen 5666
mp 54 5653 5667
intro 5668
* 0 176
= 5670 0
imp 49 5671
all 5672
* 0 0
= 5674 0
ind 49
mul0 0
law 5677
mp 5675 5676 5678
* 0 6
= 5680 1
+ 48 0
+ 5495 0
= 5683 1
add0 48
law 5685
subst 5684 48 0 822 5686
mulS 0 1
law 5688
subst 5681 5682 0 5687 5689
intro 5690
gen 5691
mp 5673 5679 5692
mp 50 5669 5693
intro 5694
= 113 25
imp 5696 3466
= 128 8
= 127 5
imp 5698 5699
all 5700
spec 40 17 822
spec 5701 5 5702
spec 5697 1 5703
= 135 1
= 4500 1
spec 14 5 4144
subst 5706 13 8 5707 822
subst 5705 42 8 5708 4543
mp 36 5704 5709
intro 5710
gen 5711
gen 5712
gen 5713
mp 47 5695 5714
intro 5715
+ 17 176
= 5717 4382
imp 5718 37
imp 38 5719
all 5720
= 4151 4149
imp 5722 104
ind 38
subst 5226 4149 1 4155 822
subst 586 4151 1 5725 4405
intro 5726
mp 5723 5724 5727
= 4495 9
inj 25 8
law 5730
+ 112 6
= 5732 1
subst 5733 4382 9 5476 822
= 1 5732
addS 17 1
law 5736
refl 5717
law 5738
subst 5735 5717 4495 5737 5739
subst 4498 5717 9 5734 5740
mp 5729 5731 5741
mp 36 822 5742
intro 5743
intro 5744
gen 5745
mp 5721 5728 5746
gen 5747
gen 5748
mp 41 5716 5749
intro 5750
+ 112 18
= 5752 1
+ 5351 5
= 5754 1
+ 5034 1
+ 17 112
+ 5757 1
+ 17 113
= 5758 5759
spec 5012 17 5013
spec 5760 1 5761
= 5754 13
spec 4511 5 4512
refl 19
law 5765
subst 5763 18 5034 5764 5766
subst 5755 5756 31 5762 5767
= 1 5754
+ 5351 1
+ 112 25
= 5770 5771
= 5150 5055
all 5773
spec 23 17 822
spec 5774 5 5775
spec 5772 1 5776
subst 5769 19 20 5777 5766
subst 5753 19 31 5768 5778
gen 5779
gen 5780
gen 5781
mp 35 5751 5782
intro 5783
+ 17 13
+ 135 17
= 1 5786
spec 5774 1 5775
spec 5011 5 5788
refl 26
law 5790
subst 5787 26 5785 5789 5791
= 5752 113
refl 20
law 5794
subst 5793 8 13 4416 5795
subst 5753 5785 26 5792 5796
subst 5755 20 26 5797 5777
gen 5798
gen 5799
gen 5800
mp 30 5784 5801
intro 5802
+ 18 176
+ 17 4382
= 5804 5805
imp 21 5806
all 5807
+ 8 0
+ 5 4149
= 5809 5810
ind 21
+ 18 0
= 5813 1
= 18 25
= 1 4151
refl 4149
law 5817
subst 5816 4149 1 4155 5818
refl 8
law 5820
subst 5815 1 4149 5819 5821
add0 8
law 5823
subst 5814 8 5810 5822 5824
mp 5811 5812 5825
+ 5351 6
= 5827 1
s 19
s 5754
= 5830 1
s 20
s 5752
= 5833 1
+ 17 9
+ 112 754
= 5836 113
= 1 4396
subst 5838 4382 9 5476 4464
refl 5835
law 5840
subst 5837 9 4382 5839 5841
= 1 5836
addS 17 8
law 5844
subst 5843 5835 5832 5845 5841
subst 5834 5835 5805 5842 5846
= 5830 176
refl 5829
law 5849
subst 5848 19 20 822 5850
subst 5831 5832 5805 5847 5851
addS 18 1
law 5853
subst 5828 5829 5805 5852 5854
intro 5855
gen 5856
mp 5808 5826 5857
gen 5858
gen 5859
mp 24 5803 5860
intro 5861
+ 176 5
= 4382 5863
imp 14 5864
all 5865
= 4149 2
ind 14
+ 0 5
= 1 5869
refl 2
law 5871
subst 5870 2 1 5246 5872
subst 5224 1 2 5873 4155
mp 5867 5868 5874
= 754 1
s 13
+ 6 17
= 1 5878
spec 11 1 822
spec 10 5 5880
refl 5863
law 5882
subst 5879 5863 5877 5881 5883
= 754 176
refl 9
law 5886
subst 5885 8 13 822 5887
subst 5876 5877 5863 5884 5888
subst 4397 9 5863 5889 5476
intro 5890
gen 5891
mp 5866 5875 5892
gen 5893
mp 16 5862 5894
intro 5895
+ 6 176
s 4382
= 5897 5898
imp 10 5899
all 5900
+ 176 0
= 5902 4150
ind 10
+ 6 0
= 5905 1
subst 4346 1 4149 5819 4371
add0 176
law 5908
subst 5906 176 4150 5907 5909
mp 5903 5904 5910
+ 159 6
= 5912 1
s 7
s 4398
= 5915 1
s 9
s 754
= 5918 176
refl 5917
law 5920
subst 5919 9 4382 5839 5921
= 5915 176
refl 5914
law 5924
subst 5923 7 9 822 5925
subst 5916 5917 5898 5922 5926
addS 6 1
law 5928
subst 5913 5914 5898 5927 5929
intro 5930
gen 5931
mp 5901 5911 5932
gen 5933
mp 12 5896 5934
intro 5935
+ 0 176
= 5937 176
imp 3 5938
all 5939
+ 0 0
= 5941 0
ind 3
add0 0
law 5944
mp 5942 5943 5945
+ 0 6
= 5947 1
s 2
s 5869
= 5950 176
refl 5949
law 5952
subst 5951 2 1 822 5953
addS 0 1
law 5955
subst 5948 5949 176 5954 5956
intro 5957
gen 5958
mp 5940 5946 5959
mp 4 5936 5960"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n4)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, ((((((((∀ n21 : Nat, ((((Nat.succ n2) + n21) = n8) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n8 + n21) = n2) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n8 + n21) = n2) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n2) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n8) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n21 : Nat, ((n8 = (n21 + n21)) → False)) → False) → False) → (n18 = n20)) → ((((∀ n21 : Nat, ((n8 = (n21 + n21)) → False)) → False) → (n18 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n8) + n20) = n13) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n13 + n20) = n8) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n13 + n20) = n8) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n8) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n8) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n8) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n13) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n13) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n13) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n17)) → False)) → False) → False)) → False) → ((n15 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n3) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, ((((((((∀ n23 : Nat, ((((Nat.succ n2) + n23) = n10) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n10 + n23) = n2) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n10 + n23) = n2) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n2) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n10) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n10) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n23 : Nat, ((n10 = (n23 + n23)) → False)) → False) → False) → (n20 = n22)) → ((((∀ n23 : Nat, ((n10 = (n23 + n23)) → False)) → False) → (n20 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n10) + n22) = n15) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n15 + n22) = n10) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n15 + n22) = n10) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n10) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n10) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n10) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n15) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n15) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n15) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n19)) → False)) → False) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n4) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n4 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n4 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n18 : Nat, ((n4 = (n18 + n18)) → False)) → False) → False) → (n15 = n17)) → ((((∀ n18 : Nat, ((n4 = (n18 + n18)) → False)) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = n10) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n4) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n4) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n4))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n3)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, ((((∃ n21 : Nat, (((Nat.succ n2) + n21) = n8)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n8 + n21) = n2)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n8 + n21) = n2) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n2)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n8)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ ((((∃ n21 : Nat, (n8 = (n21 + n21))) → False) → (n18 = n20)) ∧ ((∃ n21 : Nat, (n8 = (n21 + n21))) → (n18 = 0))))) ∧ ((((∃ n20 : Nat, (((Nat.succ n8) + n20) = n13)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n13 + n20) = n8)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n13 + n20) = n8) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n8)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n8) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n8) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n13)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n13) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n13) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n16 = (n18 * n19)))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n17)))) ∧ (n15 = (n16 * n17)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n3)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, ((((∃ n23 : Nat, (((Nat.succ n2) + n23) = n10)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n10 + n23) = n2)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n10 + n23) = n2) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n2)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n10)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n10) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ ((((∃ n23 : Nat, (n10 = (n23 + n23))) → False) → (n20 = n22)) ∧ ((∃ n23 : Nat, (n10 = (n23 + n23))) → (n20 = 0))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n10) + n22) = n15)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n15 + n22) = n10)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n15 + n22) = n10) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n10)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n10) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n10) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n15)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n15) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n15) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n18 = (n20 * n21)))))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n19)))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n4)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n4 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n4 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ ((((∃ n18 : Nat, (n4 = (n18 + n18))) → False) → (n15 = n17)) ∧ ((∃ n18 : Nat, (n4 = (n18 + n18))) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n4) + n17) = n10)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n4)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n4) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) ∧ (n5 = (n6 + n7))))))))))))) :=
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
