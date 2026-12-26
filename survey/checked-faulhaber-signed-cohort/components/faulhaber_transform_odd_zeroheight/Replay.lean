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
= 24 6
imp 66 8
all 67
imp 68 8
+ 13 22
= 12 70
imp 71 8
all 72
imp 73 8
imp 74 8
imp 69 75
imp 76 8
= 43 0
imp 78 8
all 79
imp 80 8
v n18
s 82
+ 83 2
v n8
= 84 85
imp 86 8
all 87
imp 88 8
= 2 0
imp 89 90
+ 85 2
= 92 82
imp 93 8
all 94
imp 95 8
v n11
+ 97 22
v n21
= 98 99
s 1
+ 101 2
= 102 6
imp 103 8
all 104
imp 105 8
+ 13 1
= 12 107
imp 108 8
all 109
imp 110 8
imp 111 8
imp 106 112
imp 113 8
v n26
= 50 115
imp 116 8
all 117
imp 118 8
* 49 22
s 120
= 43 121
imp 122 8
all 123
imp 124 8
* 2 121
+ 126 4
= 25 127
imp 128 8
all 129
imp 130 8
imp 131 8
imp 125 132
imp 133 8
* 49 4
s 135
+ 136 2
s 49
* 138 22
s 139
= 137 140
imp 141 8
all 142
imp 143 8
* 2 140
+ 145 135
= 25 146
imp 147 8
all 148
imp 149 8
imp 150 8
imp 144 151
imp 152 8
imp 134 153
imp 119 154
all 155
all 156
s 44
+ 158 2
v n24
s 160
* 161 4
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 44
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 157 177
imp 178 8
imp 179 8
imp 114 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
v n16
= 50 189
imp 190 8
all 191
imp 192 8
imp 193 154
all 194
all 195
+ 26 2
v n14
s 198
* 199 4
s 200
= 197 201
imp 202 8
all 203
imp 204 8
* 2 201
+ 206 25
= 12 207
imp 208 8
all 209
imp 210 8
imp 211 8
imp 205 212
imp 213 8
imp 214 8
imp 196 215
imp 216 8
imp 217 8
imp 114 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
= 50 85
imp 227 8
all 228
imp 229 8
imp 230 154
all 231
all 232
v n6
s 234
* 235 4
s 236
= 24 237
imp 238 8
all 239
imp 240 8
* 2 237
+ 242 22
= 12 243
imp 244 8
all 245
imp 246 8
imp 247 8
imp 241 248
imp 249 8
imp 250 8
imp 233 251
imp 252 8
imp 253 8
imp 114 254
imp 255 8
imp 256 8
all 257
imp 258 8
imp 259 8
all 260
imp 261 8
* 4 2
* 263 25
= 264 12
imp 265 8
imp 262 266
imp 267 8
imp 268 8
imp 226 269
imp 270 8
imp 271 8
imp 188 272
imp 273 8
imp 274 8
imp 100 275
imp 276 8
imp 277 8
all 278
imp 279 8
imp 280 8
all 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 96 289
imp 290 8
imp 91 291
imp 292 8
+ 2 2
= 85 294
imp 295 8
all 296
imp 297 8
imp 298 8
= 12 2
imp 299 300
= 12 0
imp 298 302
imp 303 8
imp 301 304
imp 305 8
imp 306 8
imp 293 307
imp 308 8
imp 309 8
all 310
imp 311 8
v n7
s 313
+ 314 2
v n12
= 315 316
imp 317 8
all 318
imp 319 8
imp 320 90
+ 316 2
= 322 313
imp 323 8
all 324
imp 325 8
v n15
+ 327 22
v n10
= 328 329
= 50 327
imp 331 8
all 332
imp 333 8
imp 334 154
all 335
all 336
v n13
s 338
* 339 4
s 340
= 159 341
imp 342 8
all 343
imp 344 8
* 2 341
+ 346 44
= 12 347
imp 348 8
all 349
imp 350 8
imp 351 8
imp 345 352
imp 353 8
imp 354 8
imp 337 355
imp 356 8
imp 357 8
imp 114 358
imp 359 8
imp 360 8
all 361
imp 362 8
imp 363 8
all 364
imp 365 8
v n20
= 50 367
imp 368 8
all 369
imp 370 8
imp 371 154
all 372
all 373
* 83 4
s 375
= 197 376
imp 377 8
all 378
imp 379 8
* 2 376
+ 381 25
= 12 382
imp 383 8
all 384
imp 385 8
imp 386 8
imp 380 387
imp 388 8
imp 389 8
imp 374 390
imp 391 8
imp 392 8
imp 114 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 398 8
all 399
imp 400 8
imp 401 269
imp 402 8
imp 403 8
imp 366 404
imp 405 8
imp 406 8
imp 330 407
imp 408 8
imp 409 8
all 410
imp 411 8
imp 412 8
all 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 326 421
imp 422 8
imp 321 423
imp 424 8
= 22 263
imp 426 8
imp 425 427
imp 428 8
imp 429 8
imp 312 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 435 8
all 436
imp 437 8
s 329
* 439 189
s 440
= 43 441
imp 442 8
all 443
imp 444 8
v n17
* 2 441
+ 447 4
= 446 448
imp 449 8
all 450
imp 451 8
imp 452 8
imp 445 453
imp 454 8
= 12 263
imp 456 8
imp 455 457
imp 458 8
imp 459 8
imp 438 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
all 466
imp 467 8
+ 12 4
s 469
+ 470 2
s 23
* 472 25
s 473
= 471 474
imp 475 8
all 476
imp 477 8
* 2 474
+ 479 469
= 44 480
imp 481 8
all 482
imp 483 8
imp 484 8
imp 478 485
imp 486 8
imp 487 8
imp 468 488
imp 489 8
imp 490 8
imp 65 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 81 499
all 500
imp 501 8
imp 77 502
imp 503 8
imp 504 8
imp 21 505
imp 506 8
imp 507 8
all 508
imp 509 8
imp 510 8
all 511
imp 512 8
imp 513 488
imp 514 8
imp 515 8
imp 65 516
imp 517 8
imp 518 8
all 519
imp 520 8
imp 521 8
all 522
imp 523 8
imp 48 524
all 525
imp 526 8
imp 41 527
imp 528 8
imp 529 8
imp 21 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 535 8
all 536
imp 537 8
imp 538 90
all 539
all 540
all 541
all 542
all 543"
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
imp 569 76
= 17 1
imp 570 571
= 17 0
imp 569 573
imp 574 76
imp 572 575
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
s 198
* 814 5
s 815
= 333 816
imp 817 76
all 818
imp 819 76
* 1 816
+ 821 99
= 17 822
imp 823 76
all 824
imp 825 76
imp 826 76
imp 820 827
imp 828 76
= 7 201
imp 830 76
all 831
imp 832 76
* 709 5
s 834
= 333 835
imp 836 76
all 837
imp 838 76
* 1 835
+ 840 99
= 17 841
imp 842 76
all 843
imp 844 76
imp 845 76
imp 839 846
imp 847 76
= 7 386
imp 849 76
all 850
imp 851 76
v n19
s 853
+ 854 1
= 855 375
imp 856 76
all 857
imp 858 76
imp 859 161
= 381 853
imp 861 76
all 862
imp 863 76
v n22
= 387 865
v n27
= 147 867
imp 868 76
all 869
imp 870 76
imp 871 428
all 872
all 873
v n25
s 875
* 876 5
s 877
= 432 878
imp 879 76
all 880
imp 881 76
* 1 878
+ 883 200
= 17 884
imp 885 76
all 886
imp 887 76
imp 888 76
imp 882 889
imp 890 76
imp 891 76
imp 874 892
imp 893 76
imp 894 76
imp 403 895
imp 896 76
imp 897 76
all 898
imp 899 76
imp 900 76
all 901
imp 902 76
imp 903 543
imp 904 76
imp 905 76
imp 866 906
imp 907 76
imp 908 76
all 909
imp 910 76
imp 911 76
all 912
imp 913 76
imp 914 76
all 915
imp 916 76
imp 917 76
all 918
imp 919 76
imp 864 920
imp 921 76
imp 860 922
imp 923 76
imp 924 578
imp 925 76
imp 926 76
all 927
imp 928 76
imp 929 700
imp 930 76
imp 931 76
all 932
imp 933 76
imp 934 76
all 935
imp 936 76
* 709 716
s 938
= 7 939
imp 940 76
all 941
imp 942 76
* 1 939
+ 944 5
= 372 945
imp 946 76
all 947
imp 948 76
imp 949 76
imp 943 950
imp 951 76
imp 952 727
imp 953 76
imp 954 76
imp 937 955
imp 956 76
imp 957 76
all 958
imp 959 76
imp 960 76
all 961
imp 962 76
imp 963 757
imp 964 76
imp 965 76
imp 296 966
imp 967 76
imp 968 76
all 969
imp 970 76
imp 971 76
all 972
imp 973 76
imp 852 974
all 975
imp 976 76
imp 848 977
imp 978 76
imp 979 76
imp 332 980
imp 981 76
imp 982 76
all 983
imp 984 76
imp 985 76
all 986
imp 987 76
imp 988 757
imp 989 76
imp 990 76
imp 296 991
imp 992 76
imp 993 76
all 994
imp 995 76
imp 996 76
all 997
imp 998 76
imp 833 999
all 1000
imp 1001 76
imp 829 1002
imp 1003 76
imp 1004 76
imp 332 1005
imp 1006 76
imp 1007 76
all 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
= 199 509
imp 1014 76
all 1015
imp 1016 76
+ 514 114
= 17 1018
imp 1019 76
all 1020
imp 1021 76
imp 1022 76
imp 1017 1023
imp 1024 76
= 7 584
imp 1026 76
all 1027
imp 1028 76
s 587
* 1030 5
s 1031
= 333 1032
imp 1033 76
all 1034
imp 1035 76
* 1 1032
+ 1037 99
= 17 1038
imp 1039 76
all 1040
imp 1041 76
imp 1042 76
imp 1036 1043
imp 1044 76
= 7 608
imp 1046 76
all 1047
imp 1048 76
s 388
+ 1050 1
= 1051 375
imp 1052 76
all 1053
imp 1054 76
imp 1055 161
= 381 388
imp 1057 76
all 1058
imp 1059 76
= 387 433
v n29
= 147 1062
imp 1063 76
all 1064
imp 1065 76
imp 1066 428
all 1067
all 1068
s 867
* 1070 5
s 1071
= 432 1072
imp 1073 76
all 1074
imp 1075 76
* 1 1072
+ 1077 200
= 17 1078
imp 1079 76
all 1080
imp 1081 76
imp 1082 76
imp 1076 1083
imp 1084 76
imp 1085 76
imp 1069 1086
imp 1087 76
imp 1088 76
imp 403 1089
imp 1090 76
imp 1091 76
all 1092
imp 1093 76
imp 1094 76
all 1095
imp 1096 76
imp 1097 543
imp 1098 76
imp 1099 76
imp 1061 1100
imp 1101 76
imp 1102 76
all 1103
imp 1104 76
imp 1105 76
all 1106
imp 1107 76
imp 1108 76
all 1109
imp 1110 76
imp 1111 76
all 1112
imp 1113 76
imp 1060 1114
imp 1115 76
imp 1056 1116
imp 1117 76
imp 1118 578
imp 1119 76
imp 1120 76
all 1121
imp 1122 76
imp 1123 700
imp 1124 76
imp 1125 76
all 1126
imp 1127 76
imp 1128 76
all 1129
imp 1130 76
* 709 853
s 1132
= 7 1133
imp 1134 76
all 1135
imp 1136 76
* 1 1133
+ 1138 5
= 637 1139
imp 1140 76
all 1141
imp 1142 76
imp 1143 76
imp 1137 1144
imp 1145 76
imp 1146 727
imp 1147 76
imp 1148 76
imp 1131 1149
imp 1150 76
imp 1151 76
all 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1157 757
imp 1158 76
imp 1159 76
imp 296 1160
imp 1161 76
imp 1162 76
all 1163
imp 1164 76
imp 1165 76
all 1166
imp 1167 76
imp 1049 1168
all 1169
imp 1170 76
imp 1045 1171
imp 1172 76
imp 1173 76
imp 332 1174
imp 1175 76
imp 1176 76
all 1177
imp 1178 76
imp 1179 76
all 1180
imp 1181 76
imp 1182 757
imp 1183 76
imp 1184 76
imp 296 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1029 1193
all 1194
imp 1195 76
imp 1025 1196
imp 1197 76
imp 1198 76
imp 332 1199
imp 1200 76
imp 1201 76
all 1202
imp 1203 76
imp 1204 76
all 1205
imp 1206 76
* 585 5
s 1208
= 333 1209
imp 1210 76
all 1211
imp 1212 76
* 1 1209
+ 1214 99
= 17 1215
imp 1216 76
all 1217
imp 1218 76
imp 1219 76
imp 1213 1220
imp 1221 76
= 7 375
imp 1223 76
all 1224
imp 1225 76
s 462
+ 1227 1
= 1228 375
imp 1229 76
all 1230
imp 1231 76
imp 1232 161
= 381 462
imp 1234 76
all 1235
imp 1236 76
= 387 853
= 147 433
imp 1239 76
all 1240
imp 1241 76
imp 1242 428
all 1243
all 1244
s 865
* 1246 5
s 1247
= 432 1248
imp 1249 76
all 1250
imp 1251 76
* 1 1248
+ 1253 200
= 17 1254
imp 1255 76
all 1256
imp 1257 76
imp 1258 76
imp 1252 1259
imp 1260 76
imp 1261 76
imp 1245 1262
imp 1263 76
imp 1264 76
imp 403 1265
imp 1266 76
imp 1267 76
all 1268
imp 1269 76
imp 1270 76
all 1271
imp 1272 76
imp 1273 543
imp 1274 76
imp 1275 76
imp 1238 1276
imp 1277 76
imp 1278 76
all 1279
imp 1280 76
imp 1281 76
all 1282
imp 1283 76
imp 1284 76
all 1285
imp 1286 76
imp 1287 76
all 1288
imp 1289 76
imp 1237 1290
imp 1291 76
imp 1233 1292
imp 1293 76
imp 1294 578
imp 1295 76
imp 1296 76
all 1297
imp 1298 76
= 586 608
imp 1300 76
all 1301
imp 1302 76
imp 1303 161
+ 608 1
= 1305 584
imp 1306 76
all 1307
imp 1308 76
+ 462 99
= 1310 367
= 147 388
imp 1312 76
all 1313
imp 1314 76
imp 1315 428
all 1316
all 1317
* 854 5
s 1319
= 199 1320
imp 1321 76
all 1322
imp 1323 76
* 1 1320
+ 1325 114
= 17 1326
imp 1327 76
all 1328
imp 1329 76
imp 1330 76
imp 1324 1331
imp 1332 76
imp 1333 76
imp 1318 1334
imp 1335 76
imp 1336 76
imp 403 1337
imp 1338 76
imp 1339 76
all 1340
imp 1341 76
imp 1342 76
all 1343
imp 1344 76
imp 1345 540
imp 1346 76
imp 1347 76
imp 636 1348
imp 1349 76
imp 1350 76
imp 1311 1351
imp 1352 76
imp 1353 76
all 1354
imp 1355 76
imp 1356 76
all 1357
imp 1358 76
imp 1359 76
all 1360
imp 1361 76
imp 1362 76
all 1363
imp 1364 76
imp 1309 1365
imp 1366 76
imp 1304 1367
imp 1368 76
imp 1369 697
imp 1370 76
imp 1371 76
imp 1299 1372
imp 1373 76
imp 1374 76
all 1375
imp 1376 76
imp 1377 76
all 1378
imp 1379 76
s 386
* 1381 470
s 1382
= 7 1383
imp 1384 76
all 1385
imp 1386 76
* 1 1383
+ 1388 5
= 598 1389
imp 1390 76
all 1391
imp 1392 76
imp 1393 76
imp 1387 1394
imp 1395 76
imp 1396 727
imp 1397 76
imp 1398 76
imp 1380 1399
imp 1400 76
imp 1401 76
all 1402
imp 1403 76
imp 1404 76
all 1405
imp 1406 76
imp 1407 757
imp 1408 76
imp 1409 76
imp 296 1410
imp 1411 76
imp 1412 76
all 1413
imp 1414 76
imp 1415 76
all 1416
imp 1417 76
imp 1226 1418
all 1419
imp 1420 76
imp 1222 1421
imp 1422 76
imp 1423 76
imp 332 1424
imp 1425 76
imp 1426 76
all 1427
imp 1428 76
imp 1429 76
all 1430
imp 1431 76
= 17 8
imp 1433 76
imp 1432 1434
imp 1435 76
imp 1436 76
imp 1207 1437
imp 1438 76
imp 1439 76
all 1440
imp 1441 76
imp 1442 76
all 1443
imp 1444 76
imp 1013 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
+ 609 1
= 1453 375
imp 1454 76
all 1455
imp 1456 76
imp 1457 161
= 381 608
imp 1459 76
all 1460
imp 1461 76
= 387 462
= 432 1320
imp 1464 76
all 1465
imp 1466 76
+ 1325 200
= 17 1468
imp 1469 76
all 1470
imp 1471 76
imp 1472 76
imp 1467 1473
imp 1474 76
imp 1475 76
imp 1318 1476
imp 1477 76
imp 1478 76
imp 403 1479
imp 1480 76
imp 1481 76
all 1482
imp 1483 76
imp 1484 76
all 1485
imp 1486 76
imp 1487 543
imp 1488 76
imp 1489 76
imp 1463 1490
imp 1491 76
imp 1492 76
all 1493
imp 1494 76
imp 1495 76
all 1496
imp 1497 76
imp 1498 76
all 1499
imp 1500 76
imp 1501 76
all 1502
imp 1503 76
imp 1462 1504
imp 1505 76
imp 1458 1506
imp 1507 76
imp 1508 578
imp 1509 76
imp 1510 76
all 1511
imp 1512 76
= 586 386
imp 1514 76
all 1515
imp 1516 76
imp 1517 161
+ 386 1
= 1519 584
imp 1520 76
all 1521
imp 1522 76
+ 470 99
= 1524 367
= 147 853
imp 1526 76
all 1527
imp 1528 76
imp 1529 428
all 1530
all 1531
s 716
* 1533 5
s 1534
= 199 1535
imp 1536 76
all 1537
imp 1538 76
* 1 1535
+ 1540 114
= 17 1541
imp 1542 76
all 1543
imp 1544 76
imp 1545 76
imp 1539 1546
imp 1547 76
imp 1548 76
imp 1532 1549
imp 1550 76
imp 1551 76
imp 403 1552
imp 1553 76
imp 1554 76
all 1555
imp 1556 76
imp 1557 76
all 1558
imp 1559 76
imp 1560 540
imp 1561 76
imp 1562 76
imp 636 1563
imp 1564 76
imp 1565 76
imp 1525 1566
imp 1567 76
imp 1568 76
all 1569
imp 1570 76
imp 1571 76
all 1572
imp 1573 76
imp 1574 76
all 1575
imp 1576 76
imp 1577 76
all 1578
imp 1579 76
imp 1523 1580
imp 1581 76
imp 1518 1582
imp 1583 76
imp 1584 697
imp 1585 76
imp 1586 76
imp 1513 1587
imp 1588 76
imp 1589 76
all 1590
imp 1591 76
imp 1592 76
all 1593
imp 1594 76
* 351 386
s 1596
= 7 1597
imp 1598 76
all 1599
imp 1600 76
* 1 1597
+ 1602 5
= 587 1603
imp 1604 76
all 1605
imp 1606 76
imp 1607 76
imp 1601 1608
imp 1609 76
imp 1610 727
imp 1611 76
imp 1612 76
imp 1595 1613
imp 1614 76
imp 1615 76
all 1616
imp 1617 76
imp 1618 76
all 1619
imp 1620 76
imp 1621 757
imp 1622 76
imp 1623 76
imp 296 1624
imp 1625 76
imp 1626 76
all 1627
imp 1628 76
imp 1629 76
all 1630
imp 1631 76
imp 349 1632
all 1633
imp 1634 76
imp 345 1635
imp 1636 76
imp 1637 76
imp 332 1638
imp 1639 76
imp 1640 76
all 1641
imp 1642 76
imp 1643 76
all 1644
imp 1645 76
imp 1646 161
all 1647
all 1648
all 1649
all 1650
all 1651
s 206
= 333 1653
imp 1654 76
all 1655
imp 1656 76
* 1 1653
+ 1658 99
= 17 1659
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
imp 1657 1664
imp 1665 76
= 7 200
imp 1667 76
all 1668
imp 1669 76
imp 349 768
all 1671
imp 1672 76
imp 345 1673
imp 1674 76
imp 1675 76
imp 332 1676
imp 1677 76
imp 1678 76
all 1679
imp 1680 76
imp 1681 76
all 1682
imp 1683 76
imp 1684 757
imp 1685 76
imp 1686 76
imp 296 1687
imp 1688 76
imp 1689 76
all 1690
imp 1691 76
imp 1692 76
all 1693
imp 1694 76
imp 1670 1695
all 1696
imp 1697 76
imp 1666 1698
imp 1699 76
imp 1700 76
imp 332 1701
imp 1702 76
imp 1703 76
all 1704
imp 1705 76
imp 1706 76
all 1707
imp 1708 76
imp 1709 161
all 1710
imp 833 1695
all 1712
imp 1713 76
imp 829 1714
imp 1715 76
imp 1716 76
imp 332 1717
imp 1718 76
imp 1719 76
all 1720
imp 1721 76
imp 1722 76
all 1723
imp 1724 76
imp 1725 161
all 1726
imp 1711 1727
all 1728
+ 1533 1
= 1730 375
imp 1731 76
all 1732
imp 1733 76
imp 1734 161
= 381 716
imp 1736 76
all 1737
imp 1738 76
= 387 637
= 147 875
imp 1741 76
all 1742
imp 1743 76
imp 1744 428
all 1745
all 1746
v n23
s 1748
* 1749 5
s 1750
= 432 1751
imp 1752 76
all 1753
imp 1754 76
* 1 1751
+ 1756 200
= 17 1757
imp 1758 76
all 1759
imp 1760 76
imp 1761 76
imp 1755 1762
imp 1763 76
imp 1764 76
imp 1747 1765
imp 1766 76
imp 1767 76
imp 403 1768
imp 1769 76
imp 1770 76
all 1771
imp 1772 76
imp 1773 76
all 1774
imp 1775 76
imp 1776 543
imp 1777 76
imp 1778 76
imp 1740 1779
imp 1780 76
imp 1781 76
all 1782
imp 1783 76
imp 1784 76
all 1785
imp 1786 76
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
all 1791
imp 1792 76
imp 1739 1793
imp 1794 76
imp 1735 1795
imp 1796 76
imp 1797 578
imp 1798 76
imp 1799 76
all 1800
imp 1801 76
imp 1802 700
imp 1803 76
imp 1804 76
all 1805
imp 1806 76
imp 1807 76
all 1808
imp 1809 76
* 709 598
s 1811
= 7 1812
imp 1813 76
all 1814
imp 1815 76
* 1 1812
+ 1817 5
= 462 1818
imp 1819 76
all 1820
imp 1821 76
imp 1822 76
imp 1816 1823
imp 1824 76
imp 1825 727
imp 1826 76
imp 1827 76
imp 1810 1828
imp 1829 76
imp 1830 76
all 1831
imp 1832 76
imp 1833 76
all 1834
imp 1835 76
imp 1836 757
imp 1837 76
imp 1838 76
imp 296 1839
imp 1840 76
imp 1841 76
all 1842
imp 1843 76
imp 1844 76
all 1845
imp 1846 76
imp 349 1847
all 1848
imp 1849 76
imp 345 1850
imp 1851 76
imp 1852 76
imp 332 1853
imp 1854 76
imp 1855 76
all 1856
imp 1857 76
imp 1858 76
all 1859
imp 1860 76
imp 1861 757
imp 1862 76
imp 1863 76
imp 296 1864
imp 1865 76
imp 1866 76
all 1867
imp 1868 76
imp 1869 76
all 1870
imp 1871 76
imp 349 1872
all 1873
imp 1874 76
imp 345 1875
imp 1876 76
imp 1877 76
imp 332 1878
imp 1879 76
imp 1880 76
all 1881
imp 1882 76
imp 1883 76
all 1884
imp 1885 76
imp 1886 161
all 1887
ind 1711
imp 349 1695
all 1890
imp 1891 76
imp 345 1892
imp 1893 76
imp 1894 76
imp 332 1895
imp 1896 76
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
all 1901
imp 1902 76
imp 1903 161
imp 371 974
all 1905
imp 1906 76
imp 366 1907
imp 1908 76
imp 1909 76
imp 332 1910
imp 1911 76
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
all 1916
imp 1917 76
imp 1918 757
imp 1919 76
imp 1920 76
imp 296 1921
imp 1922 76
imp 1923 76
all 1924
imp 1925 76
imp 1926 76
all 1927
imp 1928 76
imp 349 1929
all 1930
imp 1931 76
imp 345 1932
imp 1933 76
imp 1934 76
imp 332 1935
imp 1936 76
imp 1937 76
all 1938
imp 1939 76
imp 1940 76
all 1941
imp 1942 76
imp 1943 161
all 1944
* 709 372
s 1946
= 7 1947
imp 1948 76
all 1949
imp 1950 76
* 1 1947
+ 1952 5
= 853 1953
imp 1954 76
all 1955
imp 1956 76
imp 1957 76
imp 1951 1958
imp 1959 76
imp 1960 727
imp 1961 76
imp 1962 76
imp 708 1963
imp 1964 76
imp 1965 76
all 1966
imp 1967 76
imp 1968 76
all 1969
imp 1970 76
imp 1971 757
imp 1972 76
imp 1973 76
imp 296 1974
imp 1975 76
imp 1976 76
all 1977
imp 1978 76
imp 1979 76
all 1980
imp 1981 76
imp 371 1982
all 1983
imp 1984 76
imp 366 1985
imp 1986 76
imp 1987 76
imp 332 1988
imp 1989 76
imp 1990 76
all 1991
imp 1992 76
imp 1993 76
all 1994
imp 1995 76
imp 1996 757
imp 1997 76
imp 1998 76
imp 296 1999
imp 2000 76
imp 2001 76
all 2002
imp 2003 76
imp 2004 76
all 2005
imp 2006 76
imp 349 2007
all 2008
imp 2009 76
imp 345 2010
imp 2011 76
imp 2012 76
imp 332 2013
imp 2014 76
imp 2015 76
all 2016
imp 2017 76
imp 2018 76
all 2019
imp 2020 76
imp 2021 161
all 2022
all 2023
= 637 718
imp 2025 76
all 2026
imp 2027 76
imp 2028 76
imp 715 2029
imp 2030 76
imp 2031 727
imp 2032 76
imp 2033 76
imp 708 2034
imp 2035 76
imp 2036 76
all 2037
imp 2038 76
imp 2039 76
all 2040
imp 2041 76
imp 2042 757
imp 2043 76
imp 2044 76
imp 296 2045
imp 2046 76
imp 2047 76
all 2048
imp 2049 76
imp 2050 76
all 2051
imp 2052 76
imp 371 2053
all 2054
imp 2055 76
imp 366 2056
imp 2057 76
imp 2058 76
imp 332 2059
imp 2060 76
imp 2061 76
all 2062
imp 2063 76
imp 2064 76
all 2065
imp 2066 76
imp 2067 757
imp 2068 76
imp 2069 76
imp 296 2070
imp 2071 76
imp 2072 76
all 2073
imp 2074 76
imp 2075 76
all 2076
imp 2077 76
imp 349 2078
all 2079
imp 2080 76
imp 345 2081
imp 2082 76
imp 2083 76
imp 332 2084
imp 2085 76
imp 2086 76
all 2087
imp 2088 76
imp 2089 76
all 2090
imp 2091 76
imp 2092 161
all 2093
all 2094
all 2095
hyp
spec 812 99 2097
spec 2096 17 2098
spec 2024 5 2099
spec 1945 0 2100
spec 1904 1 2101
mp 1886 2102 2097
intro 2103
gen 2104
mp 1888 1889 2105
s 637
+ 2107 1
= 2108 375
imp 2109 76
all 2110
imp 2111 76
imp 2112 161
= 381 637
imp 2114 76
all 2115
imp 2116 76
= 387 1748
v n28
= 147 2119
imp 2120 76
all 2121
imp 2122 76
imp 2123 428
all 2124
all 2125
s 404
* 2127 5
s 2128
= 432 2129
imp 2130 76
all 2131
imp 2132 76
* 1 2129
+ 2134 200
= 17 2135
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
imp 2133 2140
imp 2141 76
imp 2142 76
imp 2126 2143
imp 2144 76
imp 2145 76
imp 403 2146
imp 2147 76
imp 2148 76
all 2149
imp 2150 76
imp 2151 76
all 2152
imp 2153 76
imp 2154 543
imp 2155 76
imp 2156 76
imp 2118 2157
imp 2158 76
imp 2159 76
all 2160
imp 2161 76
imp 2162 76
all 2163
imp 2164 76
imp 2165 76
all 2166
imp 2167 76
imp 2168 76
all 2169
imp 2170 76
imp 2117 2171
imp 2172 76
imp 2113 2173
imp 2174 76
imp 2175 578
imp 2176 76
imp 2177 76
all 2178
imp 2179 76
imp 2180 700
imp 2181 76
imp 2182 76
all 2183
imp 2184 76
imp 2185 76
all 2186
imp 2187 76
imp 2188 1963
imp 2189 76
imp 2190 76
all 2191
imp 2192 76
imp 2193 76
all 2194
imp 2195 76
imp 2196 757
imp 2197 76
imp 2198 76
imp 296 2199
imp 2200 76
imp 2201 76
all 2202
imp 2203 76
imp 2204 76
all 2205
imp 2206 76
imp 349 2207
all 2208
imp 2209 76
imp 345 2210
imp 2211 76
imp 2212 76
imp 332 2213
imp 2214 76
imp 2215 76
all 2216
imp 2217 76
imp 2218 76
all 2219
imp 2220 76
imp 2221 757
imp 2222 76
imp 2223 76
imp 296 2224
imp 2225 76
imp 2226 76
all 2227
imp 2228 76
imp 2229 76
all 2230
imp 2231 76
imp 1029 2232
all 2233
imp 2234 76
imp 1025 2235
imp 2236 76
imp 2237 76
imp 332 2238
imp 2239 76
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
all 2244
imp 2245 76
s 598
+ 2247 1
= 2248 375
imp 2249 76
all 2250
imp 2251 76
imp 2252 161
= 381 598
imp 2254 76
all 2255
imp 2256 76
= 387 372
= 147 1748
imp 2259 76
all 2260
imp 2261 76
imp 2262 428
all 2263
all 2264
* 1050 5
s 2266
= 432 2267
imp 2268 76
all 2269
imp 2270 76
* 1 2267
+ 2272 200
= 17 2273
imp 2274 76
all 2275
imp 2276 76
imp 2277 76
imp 2271 2278
imp 2279 76
imp 2280 76
imp 2265 2281
imp 2282 76
imp 2283 76
imp 403 2284
imp 2285 76
imp 2286 76
all 2287
imp 2288 76
imp 2289 76
all 2290
imp 2291 76
imp 2292 543
imp 2293 76
imp 2294 76
imp 2258 2295
imp 2296 76
imp 2297 76
all 2298
imp 2299 76
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
all 2304
imp 2305 76
imp 2306 76
all 2307
imp 2308 76
imp 2257 2309
imp 2310 76
imp 2253 2311
imp 2312 76
imp 2313 578
imp 2314 76
imp 2315 76
all 2316
imp 2317 76
imp 2318 1372
imp 2319 76
imp 2320 76
all 2321
imp 2322 76
imp 2323 76
all 2324
imp 2325 76
* 1381 608
s 2327
= 7 2328
imp 2329 76
all 2330
imp 2331 76
* 1 2328
+ 2333 5
= 470 2334
imp 2335 76
all 2336
imp 2337 76
imp 2338 76
imp 2332 2339
imp 2340 76
imp 2341 727
imp 2342 76
imp 2343 76
imp 2326 2344
imp 2345 76
imp 2346 76
all 2347
imp 2348 76
imp 2349 76
all 2350
imp 2351 76
imp 2352 757
imp 2353 76
imp 2354 76
imp 296 2355
imp 2356 76
imp 2357 76
all 2358
imp 2359 76
imp 2360 76
all 2361
imp 2362 76
imp 349 2363
all 2364
imp 2365 76
imp 345 2366
imp 2367 76
imp 2368 76
imp 332 2369
imp 2370 76
imp 2371 76
all 2372
imp 2373 76
imp 2374 76
all 2375
imp 2376 76
imp 2377 1434
imp 2378 76
imp 2379 76
imp 2246 2380
imp 2381 76
imp 2382 76
all 2383
imp 2384 76
imp 2385 76
all 2386
s 201
* 2388 5
s 2389
= 333 2390
imp 2391 76
all 2392
imp 2393 76
* 1 2390
+ 2395 99
= 17 2396
imp 2397 76
all 2398
imp 2399 76
imp 2400 76
imp 2394 2401
imp 2402 76
= 7 507
imp 2404 76
all 2405
imp 2406 76
imp 349 974
all 2408
imp 2409 76
imp 345 2410
imp 2411 76
imp 2412 76
imp 332 2413
imp 2414 76
imp 2415 76
all 2416
imp 2417 76
imp 2418 76
all 2419
imp 2420 76
imp 2421 757
imp 2422 76
imp 2423 76
imp 296 2424
imp 2425 76
imp 2426 76
all 2427
imp 2428 76
imp 2429 76
all 2430
imp 2431 76
imp 2407 2432
all 2433
imp 2434 76
imp 2403 2435
imp 2436 76
imp 2437 76
imp 332 2438
imp 2439 76
imp 2440 76
all 2441
imp 2442 76
imp 2443 76
all 2444
imp 2445 76
= 199 1209
imp 2447 76
all 2448
imp 2449 76
+ 1214 114
= 17 2451
imp 2452 76
all 2453
imp 2454 76
imp 2455 76
imp 2450 2456
imp 2457 76
imp 349 1168
all 2459
imp 2460 76
imp 345 2461
imp 2462 76
imp 2463 76
imp 332 2464
imp 2465 76
imp 2466 76
all 2467
imp 2468 76
imp 2469 76
all 2470
imp 2471 76
imp 2472 757
imp 2473 76
imp 2474 76
imp 296 2475
imp 2476 76
imp 2477 76
all 2478
imp 2479 76
imp 2480 76
all 2481
imp 2482 76
imp 1226 2483
all 2484
imp 2485 76
imp 2458 2486
imp 2487 76
imp 2488 76
imp 332 2489
imp 2490 76
imp 2491 76
all 2492
imp 2493 76
imp 2494 76
all 2495
imp 2496 76
= 586 470
imp 2498 76
all 2499
imp 2500 76
imp 2501 161
+ 470 1
= 2503 584
imp 2504 76
all 2505
imp 2506 76
+ 716 99
= 2508 367
= 147 865
imp 2510 76
all 2511
imp 2512 76
imp 2513 428
all 2514
all 2515
* 2107 5
s 2517
= 199 2518
imp 2519 76
all 2520
imp 2521 76
* 1 2518
+ 2523 114
= 17 2524
imp 2525 76
all 2526
imp 2527 76
imp 2528 76
imp 2522 2529
imp 2530 76
imp 2531 76
imp 2516 2532
imp 2533 76
imp 2534 76
imp 403 2535
imp 2536 76
imp 2537 76
all 2538
imp 2539 76
imp 2540 76
all 2541
imp 2542 76
imp 2543 540
imp 2544 76
imp 2545 76
imp 636 2546
imp 2547 76
imp 2548 76
imp 2509 2549
imp 2550 76
imp 2551 76
all 2552
imp 2553 76
imp 2554 76
all 2555
imp 2556 76
imp 2557 76
all 2558
imp 2559 76
imp 2560 76
all 2561
imp 2562 76
imp 2507 2563
imp 2564 76
imp 2502 2565
imp 2566 76
imp 2567 697
imp 2568 76
imp 2569 76
imp 1299 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
imp 2575 76
all 2576
imp 2577 76
* 1030 470
s 2579
= 7 2580
imp 2581 76
all 2582
imp 2583 76
* 1 2580
+ 2585 5
= 598 2586
imp 2587 76
all 2588
imp 2589 76
imp 2590 76
imp 2584 2591
imp 2592 76
imp 2593 727
imp 2594 76
imp 2595 76
imp 2578 2596
imp 2597 76
imp 2598 76
all 2599
imp 2600 76
imp 2601 76
all 2602
imp 2603 76
imp 2604 757
imp 2605 76
imp 2606 76
imp 296 2607
imp 2608 76
imp 2609 76
all 2610
imp 2611 76
imp 2612 76
all 2613
imp 2614 76
imp 349 2615
all 2616
imp 2617 76
imp 345 2618
imp 2619 76
imp 2620 76
imp 332 2621
imp 2622 76
imp 2623 76
all 2624
imp 2625 76
imp 2626 76
all 2627
imp 2628 76
imp 2629 1434
imp 2630 76
imp 2631 76
imp 2497 2632
imp 2633 76
imp 2634 76
all 2635
imp 2636 76
imp 2637 76
all 2638
imp 2639 76
imp 2446 2640
imp 833 2232
all 2642
imp 2643 76
imp 829 2644
imp 2645 76
imp 2646 76
imp 332 2647
imp 2648 76
imp 2649 76
all 2650
imp 2651 76
imp 2652 76
all 2653
imp 2654 76
+ 1246 1
= 2656 375
imp 2657 76
all 2658
imp 2659 76
imp 2660 161
= 381 865
imp 2662 76
all 2663
imp 2664 76
= 387 875
v n30
= 147 2667
imp 2668 76
all 2669
imp 2670 76
imp 2671 428
all 2672
all 2673
s 2119
* 2675 5
s 2676
= 432 2677
imp 2678 76
all 2679
imp 2680 76
* 1 2677
+ 2682 200
= 17 2683
imp 2684 76
all 2685
imp 2686 76
imp 2687 76
imp 2681 2688
imp 2689 76
imp 2690 76
imp 2674 2691
imp 2692 76
imp 2693 76
imp 403 2694
imp 2695 76
imp 2696 76
all 2697
imp 2698 76
imp 2699 76
all 2700
imp 2701 76
imp 2702 543
imp 2703 76
imp 2704 76
imp 2666 2705
imp 2706 76
imp 2707 76
all 2708
imp 2709 76
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
all 2714
imp 2715 76
imp 2716 76
all 2717
imp 2718 76
imp 2665 2719
imp 2720 76
imp 2661 2721
imp 2722 76
imp 2723 578
imp 2724 76
imp 2725 76
all 2726
imp 2727 76
imp 2728 700
imp 2729 76
imp 2730 76
all 2731
imp 2732 76
imp 2733 76
all 2734
imp 2735 76
* 709 637
s 2737
= 7 2738
imp 2739 76
all 2740
imp 2741 76
* 1 2738
+ 2743 5
= 388 2744
imp 2745 76
all 2746
imp 2747 76
imp 2748 76
imp 2742 2749
imp 2750 76
imp 2751 727
imp 2752 76
imp 2753 76
imp 2736 2754
imp 2755 76
imp 2756 76
all 2757
imp 2758 76
imp 2759 76
all 2760
imp 2761 76
imp 2762 757
imp 2763 76
imp 2764 76
imp 296 2765
imp 2766 76
imp 2767 76
all 2768
imp 2769 76
imp 2770 76
all 2771
imp 2772 76
imp 349 2773
all 2774
imp 2775 76
imp 345 2776
imp 2777 76
imp 2778 76
imp 332 2779
imp 2780 76
imp 2781 76
all 2782
imp 2783 76
imp 2784 76
all 2785
imp 2786 76
imp 2787 757
imp 2788 76
imp 2789 76
imp 296 2790
imp 2791 76
imp 2792 76
all 2793
imp 2794 76
imp 2795 76
all 2796
imp 2797 76
imp 1029 2798
all 2799
imp 2800 76
imp 1025 2801
imp 2802 76
imp 2803 76
imp 332 2804
imp 2805 76
imp 2806 76
all 2807
imp 2808 76
imp 2809 76
all 2810
imp 2811 76
imp 1802 1372
imp 2813 76
imp 2814 76
all 2815
imp 2816 76
imp 2817 76
all 2818
imp 2819 76
* 1381 598
s 2821
= 7 2822
imp 2823 76
all 2824
imp 2825 76
* 1 2822
+ 2827 5
= 462 2828
imp 2829 76
all 2830
imp 2831 76
imp 2832 76
imp 2826 2833
imp 2834 76
imp 2835 727
imp 2836 76
imp 2837 76
imp 2820 2838
imp 2839 76
imp 2840 76
all 2841
imp 2842 76
imp 2843 76
all 2844
imp 2845 76
imp 2846 757
imp 2847 76
imp 2848 76
imp 296 2849
imp 2850 76
imp 2851 76
all 2852
imp 2853 76
imp 2854 76
all 2855
imp 2856 76
imp 349 2857
all 2858
imp 2859 76
imp 345 2860
imp 2861 76
imp 2862 76
imp 332 2863
imp 2864 76
imp 2865 76
all 2866
imp 2867 76
imp 2868 76
all 2869
imp 2870 76
imp 2871 1434
imp 2872 76
imp 2873 76
imp 2812 2874
imp 2875 76
imp 2876 76
all 2877
imp 2878 76
imp 2879 76
all 2880
imp 2881 76
imp 2655 2882
all 2883
imp 852 1168
all 2885
imp 2886 76
imp 848 2887
imp 2888 76
imp 2889 76
imp 332 2890
imp 2891 76
imp 2892 76
all 2893
imp 2894 76
imp 2895 76
all 2896
imp 2897 76
imp 2898 757
imp 2899 76
imp 2900 76
imp 296 2901
imp 2902 76
imp 2903 76
all 2904
imp 2905 76
imp 2906 76
all 2907
imp 2908 76
imp 833 2909
all 2910
imp 2911 76
imp 829 2912
imp 2913 76
imp 2914 76
imp 332 2915
imp 2916 76
imp 2917 76
all 2918
imp 2919 76
imp 2920 76
all 2921
imp 2922 76
+ 1749 1
= 2924 375
imp 2925 76
all 2926
imp 2927 76
imp 2928 161
= 381 1748
imp 2930 76
all 2931
imp 2932 76
= 387 404
v n31
= 147 2935
imp 2936 76
all 2937
imp 2938 76
imp 2939 428
all 2940
all 2941
s 1062
* 2943 5
s 2944
= 432 2945
imp 2946 76
all 2947
imp 2948 76
* 1 2945
+ 2950 200
= 17 2951
imp 2952 76
all 2953
imp 2954 76
imp 2955 76
imp 2949 2956
imp 2957 76
imp 2958 76
imp 2942 2959
imp 2960 76
imp 2961 76
imp 403 2962
imp 2963 76
imp 2964 76
all 2965
imp 2966 76
imp 2967 76
all 2968
imp 2969 76
imp 2970 543
imp 2971 76
imp 2972 76
imp 2934 2973
imp 2974 76
imp 2975 76
all 2976
imp 2977 76
imp 2978 76
all 2979
imp 2980 76
imp 2981 76
all 2982
imp 2983 76
imp 2984 76
all 2985
imp 2986 76
imp 2933 2987
imp 2988 76
imp 2929 2989
imp 2990 76
imp 2991 578
imp 2992 76
imp 2993 76
all 2994
imp 2995 76
imp 2996 700
imp 2997 76
imp 2998 76
all 2999
imp 3000 76
imp 3001 76
all 3002
imp 3003 76
* 709 388
s 3005
= 7 3006
imp 3007 76
all 3008
imp 3009 76
* 1 3006
+ 3011 5
= 865 3012
imp 3013 76
all 3014
imp 3015 76
imp 3016 76
imp 3010 3017
imp 3018 76
imp 3019 727
imp 3020 76
imp 3021 76
imp 3004 3022
imp 3023 76
imp 3024 76
all 3025
imp 3026 76
imp 3027 76
all 3028
imp 3029 76
imp 3030 757
imp 3031 76
imp 3032 76
imp 296 3033
imp 3034 76
imp 3035 76
all 3036
imp 3037 76
imp 3038 76
all 3039
imp 3040 76
imp 1049 3041
all 3042
imp 3043 76
imp 1045 3044
imp 3045 76
imp 3046 76
imp 332 3047
imp 3048 76
imp 3049 76
all 3050
imp 3051 76
imp 3052 76
all 3053
imp 3054 76
imp 3055 757
imp 3056 76
imp 3057 76
imp 296 3058
imp 3059 76
imp 3060 76
all 3061
imp 3062 76
imp 3063 76
all 3064
imp 3065 76
imp 1029 3066
all 3067
imp 3068 76
imp 1025 3069
imp 3070 76
imp 3071 76
imp 332 3072
imp 3073 76
imp 3074 76
all 3075
imp 3076 76
imp 3077 76
all 3078
imp 3079 76
imp 583 1372
imp 3081 76
imp 3082 76
all 3083
imp 3084 76
imp 3085 76
all 3086
imp 3087 76
* 1381 462
s 3089
= 7 3090
imp 3091 76
all 3092
imp 3093 76
* 1 3090
+ 3095 5
= 716 3096
imp 3097 76
all 3098
imp 3099 76
imp 3100 76
imp 3094 3101
imp 3102 76
imp 3103 727
imp 3104 76
imp 3105 76
imp 3088 3106
imp 3107 76
imp 3108 76
all 3109
imp 3110 76
imp 3111 76
all 3112
imp 3113 76
imp 3114 757
imp 3115 76
imp 3116 76
imp 296 3117
imp 3118 76
imp 3119 76
all 3120
imp 3121 76
imp 3122 76
all 3123
imp 3124 76
imp 1226 3125
all 3126
imp 3127 76
imp 1222 3128
imp 3129 76
imp 3130 76
imp 332 3131
imp 3132 76
imp 3133 76
all 3134
imp 3135 76
imp 3136 76
all 3137
imp 3138 76
imp 3139 1434
imp 3140 76
imp 3141 76
imp 3080 3142
imp 3143 76
imp 3144 76
all 3145
imp 3146 76
imp 3147 76
all 3148
imp 3149 76
imp 2923 3150
all 3151
all 3152
imp 937 2754
imp 3154 76
imp 3155 76
all 3156
imp 3157 76
imp 3158 76
all 3159
imp 3160 76
imp 3161 757
imp 3162 76
imp 3163 76
imp 296 3164
imp 3165 76
imp 3166 76
all 3167
imp 3168 76
imp 3169 76
all 3170
imp 3171 76
imp 852 3172
all 3173
imp 3174 76
imp 848 3175
imp 3176 76
imp 3177 76
imp 332 3178
imp 3179 76
imp 3180 76
all 3181
imp 3182 76
imp 3183 76
all 3184
imp 3185 76
imp 3186 757
imp 3187 76
imp 3188 76
imp 296 3189
imp 3190 76
imp 3191 76
all 3192
imp 3193 76
imp 3194 76
all 3195
imp 3196 76
imp 833 3197
all 3198
imp 3199 76
imp 829 3200
imp 3201 76
imp 3202 76
imp 332 3203
imp 3204 76
imp 3205 76
all 3206
imp 3207 76
imp 3208 76
all 3209
imp 3210 76
* 709 865
s 3212
= 7 3213
imp 3214 76
all 3215
imp 3216 76
* 1 3213
+ 3218 5
= 1748 3219
imp 3220 76
all 3221
imp 3222 76
imp 3223 76
imp 3217 3224
imp 3225 76
imp 3226 727
imp 3227 76
imp 3228 76
imp 1131 3229
imp 3230 76
imp 3231 76
all 3232
imp 3233 76
imp 3234 76
all 3235
imp 3236 76
imp 3237 757
imp 3238 76
imp 3239 76
imp 296 3240
imp 3241 76
imp 3242 76
all 3243
imp 3244 76
imp 3245 76
all 3246
imp 3247 76
imp 1049 3248
all 3249
imp 3250 76
imp 1045 3251
imp 3252 76
imp 3253 76
imp 332 3254
imp 3255 76
imp 3256 76
all 3257
imp 3258 76
imp 3259 76
all 3260
imp 3261 76
imp 3262 757
imp 3263 76
imp 3264 76
imp 296 3265
imp 3266 76
imp 3267 76
all 3268
imp 3269 76
imp 3270 76
all 3271
imp 3272 76
imp 1029 3273
all 3274
imp 3275 76
imp 1025 3276
imp 3277 76
imp 3278 76
imp 332 3279
imp 3280 76
imp 3281 76
all 3282
imp 3283 76
imp 3284 76
all 3285
imp 3286 76
* 1381 716
s 3288
= 7 3289
imp 3290 76
all 3291
imp 3292 76
* 1 3289
+ 3294 5
= 372 3295
imp 3296 76
all 3297
imp 3298 76
imp 3299 76
imp 3293 3300
imp 3301 76
imp 3302 727
imp 3303 76
imp 3304 76
imp 1380 3305
imp 3306 76
imp 3307 76
all 3308
imp 3309 76
imp 3310 76
all 3311
imp 3312 76
imp 3313 757
imp 3314 76
imp 3315 76
imp 296 3316
imp 3317 76
imp 3318 76
all 3319
imp 3320 76
imp 3321 76
all 3322
imp 3323 76
imp 1226 3324
all 3325
imp 3326 76
imp 1222 3327
imp 3328 76
imp 3329 76
imp 332 3330
imp 3331 76
imp 3332 76
all 3333
imp 3334 76
imp 3335 76
all 3336
imp 3337 76
imp 3338 1434
imp 3339 76
imp 3340 76
imp 3287 3341
imp 3342 76
imp 3343 76
all 3344
imp 3345 76
imp 3346 76
all 3347
imp 3348 76
imp 3211 3349
all 3350
all 3351
all 3352
= 865 945
imp 3354 76
all 3355
imp 3356 76
imp 3357 76
imp 943 3358
imp 3359 76
imp 3360 727
imp 3361 76
imp 3362 76
imp 937 3363
imp 3364 76
imp 3365 76
all 3366
imp 3367 76
imp 3368 76
all 3369
imp 3370 76
imp 3371 757
imp 3372 76
imp 3373 76
imp 296 3374
imp 3375 76
imp 3376 76
all 3377
imp 3378 76
imp 3379 76
all 3380
imp 3381 76
imp 852 3382
all 3383
imp 3384 76
imp 848 3385
imp 3386 76
imp 3387 76
imp 332 3388
imp 3389 76
imp 3390 76
all 3391
imp 3392 76
imp 3393 76
all 3394
imp 3395 76
imp 3396 757
imp 3397 76
imp 3398 76
imp 296 3399
imp 3400 76
imp 3401 76
all 3402
imp 3403 76
imp 3404 76
all 3405
imp 3406 76
imp 833 3407
all 3408
imp 3409 76
imp 829 3410
imp 3411 76
imp 3412 76
imp 332 3413
imp 3414 76
imp 3415 76
all 3416
imp 3417 76
imp 3418 76
all 3419
imp 3420 76
= 433 1139
imp 3422 76
all 3423
imp 3424 76
imp 3425 76
imp 1137 3426
imp 3427 76
imp 3428 727
imp 3429 76
imp 3430 76
imp 1131 3431
imp 3432 76
imp 3433 76
all 3434
imp 3435 76
imp 3436 76
all 3437
imp 3438 76
imp 3439 757
imp 3440 76
imp 3441 76
imp 296 3442
imp 3443 76
imp 3444 76
all 3445
imp 3446 76
imp 3447 76
all 3448
imp 3449 76
imp 1049 3450
all 3451
imp 3452 76
imp 1045 3453
imp 3454 76
imp 3455 76
imp 332 3456
imp 3457 76
imp 3458 76
all 3459
imp 3460 76
imp 3461 76
all 3462
imp 3463 76
imp 3464 757
imp 3465 76
imp 3466 76
imp 296 3467
imp 3468 76
imp 3469 76
all 3470
imp 3471 76
imp 3472 76
all 3473
imp 3474 76
imp 1029 3475
all 3476
imp 3477 76
imp 1025 3478
imp 3479 76
imp 3480 76
imp 332 3481
imp 3482 76
imp 3483 76
all 3484
imp 3485 76
imp 3486 76
all 3487
imp 3488 76
= 853 1389
imp 3490 76
all 3491
imp 3492 76
imp 3493 76
imp 1387 3494
imp 3495 76
imp 3496 727
imp 3497 76
imp 3498 76
imp 1380 3499
imp 3500 76
imp 3501 76
all 3502
imp 3503 76
imp 3504 76
all 3505
imp 3506 76
imp 3507 757
imp 3508 76
imp 3509 76
imp 296 3510
imp 3511 76
imp 3512 76
all 3513
imp 3514 76
imp 3515 76
all 3516
imp 3517 76
imp 1226 3518
all 3519
imp 3520 76
imp 1222 3521
imp 3522 76
imp 3523 76
imp 332 3524
imp 3525 76
imp 3526 76
all 3527
imp 3528 76
imp 3529 76
all 3530
imp 3531 76
imp 3532 1434
imp 3533 76
imp 3534 76
imp 3489 3535
imp 3536 76
imp 3537 76
all 3538
imp 3539 76
imp 3540 76
all 3541
imp 3542 76
imp 3421 3543
all 3544
all 3545
all 3546
all 3547
spec 1451 114 2097
spec 3548 99 3549
spec 3353 17 3550
spec 3153 0 3551
spec 2884 5 3552
spec 2641 1 3553
mp 1725 3554 2097
= 5 0
= 99 1
= 13 0
= 1 17
imp 1222 2486
imp 3560 76
imp 3561 76
imp 332 3562
imp 3563 76
imp 3564 76
all 3565
imp 3566 76
imp 3567 76
all 3568
imp 3569 76
imp 3570 161
spec 3571 5 2097
mp 2246 3572 2097
refl 5
law 3574
subst 3559 5 0 3573 3575
= 2 0
= 1 5
imp 2629 161
imp 1802 1587
imp 3580 76
imp 3581 76
all 3582
imp 3583 76
imp 3584 76
all 3585
imp 3586 76
* 351 598
s 3588
= 7 3589
imp 3590 76
all 3591
imp 3592 76
* 1 3589
+ 3594 5
= 462 3595
imp 3596 76
all 3597
imp 3598 76
imp 3599 76
imp 3593 3600
imp 3601 76
imp 3602 727
imp 3603 76
imp 3604 76
imp 3587 3605
imp 3606 76
imp 3607 76
all 3608
imp 3609 76
imp 3610 76
all 3611
imp 3612 76
imp 3613 757
imp 3614 76
imp 3615 76
imp 296 3616
imp 3617 76
imp 3618 76
all 3619
imp 3620 76
imp 3621 76
all 3622
imp 3623 76
imp 349 3624
all 3625
imp 3626 76
imp 345 3627
imp 3628 76
imp 3629 76
imp 332 3630
imp 3631 76
imp 3632 76
all 3633
imp 3634 76
imp 3635 76
all 3636
imp 3637 76
imp 3638 161
all 3639
* 351 462
s 3641
= 7 3642
imp 3643 76
all 3644
imp 3645 76
* 1 3642
+ 3647 5
= 716 3648
imp 3649 76
all 3650
imp 3651 76
imp 3652 76
imp 3646 3653
imp 3654 76
imp 3655 727
imp 3656 76
imp 3657 76
imp 1595 3658
imp 3659 76
imp 3660 76
all 3661
imp 3662 76
imp 3663 76
all 3664
imp 3665 76
imp 3666 757
imp 3667 76
imp 3668 76
imp 296 3669
imp 3670 76
imp 3671 76
all 3672
imp 3673 76
imp 3674 76
all 3675
imp 3676 76
imp 349 3677
all 3678
imp 3679 76
imp 345 3680
imp 3681 76
imp 3682 76
imp 332 3683
imp 3684 76
imp 3685 76
all 3686
imp 3687 76
imp 3688 76
all 3689
imp 3690 76
imp 3691 161
all 3692
all 3693
= 372 1603
imp 3695 76
all 3696
imp 3697 76
imp 3698 76
imp 1601 3699
imp 3700 76
imp 3701 727
imp 3702 76
imp 3703 76
imp 1595 3704
imp 3705 76
imp 3706 76
all 3707
imp 3708 76
imp 3709 76
all 3710
imp 3711 76
imp 3712 757
imp 3713 76
imp 3714 76
imp 296 3715
imp 3716 76
imp 3717 76
all 3718
imp 3719 76
imp 3720 76
all 3721
imp 3722 76
imp 349 3723
all 3724
imp 3725 76
imp 345 3726
imp 3727 76
imp 3728 76
imp 332 3729
imp 3730 76
imp 3731 76
all 3732
imp 3733 76
imp 3734 76
all 3735
imp 3736 76
imp 3737 161
all 3738
all 3739
all 3740
spec 1651 506 2097
spec 3741 200 3742
spec 3694 114 3743
spec 3640 99 3744
spec 3579 1 3745
mp 2377 3746 2097
refl 1
law 3748
subst 3578 1 0 3747 3749
add0 0
law 3751
subst 3577 0 1 3750 3752
subst 3558 0 5 3576 3753
subst 3557 8 0 3754 2097
intro 3755
mp 1433 2097 2097
intro 3757
intro 3758
mp 2378 2097 3759
intro 3760
dne 3761
mp 1433 3756 3762
intro 3763
mp 2377 2097 2097
intro 3765
intro 3766
mp 2378 2097 3767
intro 3768
dne 3769
mp 2377 3764 3770
intro 3771
mp 2379 2097 2097
intro 3773
intro 3774
mp 2381 2097 3775
intro 3776
dne 3777
mp 2379 3772 3778
intro 3779
mp 2246 2097 2097
intro 3781
intro 3782
mp 2381 2097 3783
intro 3784
dne 3785
mp 2246 3780 3786
intro 3787
mp 2382 3788 2097
mp 573 2097 3789
intro 3790
gen 3791
mp 2384 2097 3792
intro 3793
dne 3794
mp 3556 2097 3795
intro 3796
gen 3797
mp 2387 3555 3798
intro 3799
dne 3800
intro 3801
gen 3802
intro 3803
gen 3804
mp 1729 2106 3805
gen 3806
gen 3807
gen 3808
intro 3809
* 316 17
s 3811
= 199 3812
imp 3813 76
all 3814
imp 3815 76
* 1 3812
+ 3817 114
= 99 3818
imp 3819 76
all 3820
imp 3821 76
imp 3822 76
imp 3816 3823
imp 3824 76
= 7 3812
imp 3826 76
all 3827
imp 3828 76
+ 3817 5
= 99 3830
imp 3831 76
all 3832
imp 3833 76
imp 3834 76
imp 3829 3835
imp 3836 76
imp 3837 3557
imp 3825 3838
* 316 99
s 3840
= 147 3841
imp 3842 76
all 3843
imp 3844 76
* 1 3841
+ 3846 17
= 114 3847
imp 3848 76
all 3849
imp 3850 76
imp 3851 76
imp 3845 3852
imp 3853 76
= 7 3841
imp 3855 76
all 3856
imp 3857 76
+ 3846 5
= 114 3859
imp 3860 76
all 3861
imp 3862 76
imp 3863 76
imp 3858 3864
imp 3865 76
imp 3866 91
imp 3854 3867
all 3868
= 506 289
imp 3870 76
all 3871
imp 3872 76
imp 3873 76
imp 287 3874
imp 3875 76
= 506 301
imp 3877 76
all 3878
imp 3879 76
imp 3880 76
imp 300 3881
imp 3882 76
imp 3883 91
imp 3876 3884
all 3885
all 3886
all 3887
spec 314 5 2097
spec 3888 1 3889
spec 312 0 3890
spec 3869 17 3891
spec 3839 0 3892
mp 345 3893 2097
mp 332 3894 2097
intro 3895
mp 1634 2097 2097
intro 3897
intro 3898
mp 1636 2097 3899
intro 3900
dne 3901
mp 1634 3896 3902
intro 3903
mp 345 2097 2097
intro 3905
intro 3906
mp 1636 2097 3907
intro 3908
dne 3909
mp 345 3904 3910
intro 3911
mp 1637 2097 2097
intro 3913
intro 3914
mp 1639 2097 3915
intro 3916
dne 3917
mp 1637 3912 3918
intro 3919
mp 332 2097 2097
intro 3921
intro 3922
mp 1639 2097 3923
intro 3924
dne 3925
mp 332 3920 3926
intro 3927
mp 1640 3928 2097
mp 573 2097 3929
intro 3930
gen 3931
mp 1642 2097 3932
intro 3933
dne 3934
mp 3556 2097 3935
intro 3936
gen 3937
mp 1645 2097 3938
intro 3939
dne 3940
intro 3941
gen 3942
gen 3943
gen 3944
gen 3945
gen 3946
mp 1652 3810 3947
intro 3948
= 333 611
imp 3950 76
all 3951
imp 3952 76
+ 616 99
= 17 3954
imp 3955 76
all 3956
imp 3957 76
imp 3958 76
imp 3953 3959
imp 3960 76
= 7 470
imp 3962 76
all 3963
imp 3964 76
imp 3965 2773
all 3966
imp 3967 76
imp 3961 3968
imp 3969 76
imp 3970 76
imp 332 3971
imp 3972 76
imp 3973 76
all 3974
imp 3975 76
imp 3976 76
all 3977
imp 3978 76
imp 3979 757
imp 3980 76
imp 3981 76
imp 296 3982
imp 3983 76
imp 3984 76
all 3985
imp 3986 76
imp 3987 76
all 3988
imp 3989 76
imp 1226 3990
all 3991
imp 3992 76
imp 2458 3993
imp 3994 76
imp 3995 76
imp 332 3996
imp 3997 76
imp 3998 76
all 3999
imp 4000 76
imp 4001 76
all 4002
imp 4003 76
s 375
* 4005 5
s 4006
= 333 4007
imp 4008 76
all 4009
imp 4010 76
* 1 4007
+ 4012 99
= 17 4013
imp 4014 76
all 4015
imp 4016 76
imp 4017 76
imp 4011 4018
imp 4019 76
= 7 350
imp 4021 76
all 4022
imp 4023 76
imp 1802 2570
imp 4025 76
imp 4026 76
all 4027
imp 4028 76
imp 4029 76
all 4030
imp 4031 76
* 1030 598
s 4033
= 7 4034
imp 4035 76
all 4036
imp 4037 76
* 1 4034
+ 4039 5
= 462 4040
imp 4041 76
all 4042
imp 4043 76
imp 4044 76
imp 4038 4045
imp 4046 76
imp 4047 727
imp 4048 76
imp 4049 76
imp 4032 4050
imp 4051 76
imp 4052 76
all 4053
imp 4054 76
imp 4055 76
all 4056
imp 4057 76
imp 4058 757
imp 4059 76
imp 4060 76
imp 296 4061
imp 4062 76
imp 4063 76
all 4064
imp 4065 76
imp 4066 76
all 4067
imp 4068 76
imp 4024 4069
all 4070
imp 4071 76
imp 4020 4072
imp 4073 76
imp 4074 76
imp 332 4075
imp 4076 76
imp 4077 76
all 4078
imp 4079 76
imp 4080 76
all 4081
imp 4082 76
= 99 8
imp 4084 76
imp 4083 4085
imp 4086 76
imp 4087 76
imp 4004 4088
imp 4089 76
imp 4090 76
all 4091
imp 4092 76
imp 4093 76
all 4094
imp 4095 76
= 199 4007
imp 4097 76
all 4098
imp 4099 76
+ 4012 114
= 17 4101
imp 4102 76
all 4103
imp 4104 76
imp 4105 76
imp 4100 4106
imp 4107 76
= 333 473
imp 4109 76
all 4110
imp 4111 76
+ 478 99
= 17 4113
imp 4114 76
all 4115
imp 4116 76
imp 4117 76
imp 4112 4118
imp 4119 76
= 7 598
imp 4121 76
all 4122
imp 4123 76
imp 4124 3041
all 4125
imp 4126 76
imp 4120 4127
imp 4128 76
imp 4129 76
imp 332 4130
imp 4131 76
imp 4132 76
all 4133
imp 4134 76
imp 4135 76
all 4136
imp 4137 76
imp 4138 757
imp 4139 76
imp 4140 76
imp 296 4141
imp 4142 76
imp 4143 76
all 4144
imp 4145 76
imp 4146 76
all 4147
imp 4148 76
imp 4024 4149
all 4150
imp 4151 76
imp 4108 4152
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
= 586 598
imp 4164 76
all 4165
imp 4166 76
imp 4167 161
+ 598 1
= 4169 584
imp 4170 76
all 4171
imp 4172 76
+ 372 99
= 4174 367
= 199 2267
imp 4176 76
all 4177
imp 4178 76
+ 2272 114
= 17 4180
imp 4181 76
all 4182
imp 4183 76
imp 4184 76
imp 4179 4185
imp 4186 76
imp 4187 76
imp 2265 4188
imp 4189 76
imp 4190 76
imp 403 4191
imp 4192 76
imp 4193 76
all 4194
imp 4195 76
imp 4196 76
all 4197
imp 4198 76
imp 4199 540
imp 4200 76
imp 4201 76
imp 636 4202
imp 4203 76
imp 4204 76
imp 4175 4205
imp 4206 76
imp 4207 76
all 4208
imp 4209 76
imp 4210 76
all 4211
imp 4212 76
imp 4213 76
all 4214
imp 4215 76
imp 4216 76
all 4217
imp 4218 76
imp 4173 4219
imp 4220 76
imp 4168 4221
imp 4222 76
imp 4223 697
imp 4224 76
imp 4225 76
imp 583 4226
imp 4227 76
imp 4228 76
all 4229
imp 4230 76
imp 4231 76
all 4232
imp 4233 76
* 609 462
s 4235
= 7 4236
imp 4237 76
all 4238
imp 4239 76
* 1 4236
+ 4241 5
= 716 4242
imp 4243 76
all 4244
imp 4245 76
imp 4246 76
imp 4240 4247
imp 4248 76
imp 4249 727
imp 4250 76
imp 4251 76
imp 4234 4252
imp 4253 76
imp 4254 76
all 4255
imp 4256 76
imp 4257 76
all 4258
imp 4259 76
imp 4260 757
imp 4261 76
imp 4262 76
imp 296 4263
imp 4264 76
imp 4265 76
all 4266
imp 4267 76
imp 4268 76
all 4269
imp 4270 76
imp 371 4271
all 4272
imp 4273 76
imp 366 4274
imp 4275 76
imp 4276 76
imp 332 4277
imp 4278 76
imp 4279 76
all 4280
imp 4281 76
imp 4282 76
all 4283
imp 4284 76
= 114 8
imp 4286 76
imp 4285 4287
imp 4288 76
imp 4289 76
imp 4163 4290
imp 4291 76
imp 4292 76
all 4293
imp 4294 76
imp 4295 76
all 4296
imp 4297 76
* 507 99
s 4299
= 147 4300
imp 4301 76
all 4302
imp 4303 76
* 1 4300
+ 4305 17
= 114 4306
imp 4307 76
all 4308
imp 4309 76
imp 4310 76
imp 4304 4311
imp 4312 76
s 507
* 4314 99
s 4315
= 740 4316
imp 4317 76
all 4318
imp 4319 76
* 1 4316
+ 4321 18
= 114 4322
imp 4323 76
all 4324
imp 4325 76
imp 4326 76
imp 4320 4327
imp 4328 76
imp 4329 76
imp 4285 4330
imp 4331 76
imp 4332 76
imp 4313 4333
imp 4334 76
imp 4335 76
all 4336
imp 4337 76
imp 4338 76
all 4339
= 199 198
imp 4341 76
all 4342
imp 4343 76
spec 1000 99 2097
spec 79 221 2097
mp 4344 4345 4346
= 199 353
imp 4348 76
all 4349
imp 4350 76
+ 358 114
= 17 4352
imp 4353 76
all 4354
imp 4355 76
imp 4356 76
imp 4351 4357
imp 4358 76
* 2247 5
s 4360
= 333 4361
imp 4362 76
all 4363
imp 4364 76
* 1 4361
+ 4366 99
= 17 4367
imp 4368 76
all 4369
imp 4370 76
imp 4371 76
imp 4365 4372
imp 4373 76
= 7 462
imp 4375 76
all 4376
imp 4377 76
+ 434 1
= 4379 375
imp 4380 76
all 4381
imp 4382 76
imp 4383 161
= 381 433
imp 4385 76
all 4386
imp 4387 76
= 387 867
v n32
= 147 4390
imp 4391 76
all 4392
imp 4393 76
imp 4394 428
all 4395
all 4396
s 2667
* 4398 5
s 4399
= 432 4400
imp 4401 76
all 4402
imp 4403 76
* 1 4400
+ 4405 200
= 17 4406
imp 4407 76
all 4408
imp 4409 76
imp 4410 76
imp 4404 4411
imp 4412 76
imp 4413 76
imp 4397 4414
imp 4415 76
imp 4416 76
imp 403 4417
imp 4418 76
imp 4419 76
all 4420
imp 4421 76
imp 4422 76
all 4423
imp 4424 76
imp 4425 543
imp 4426 76
imp 4427 76
imp 4389 4428
imp 4429 76
imp 4430 76
all 4431
imp 4432 76
imp 4433 76
all 4434
imp 4435 76
imp 4436 76
all 4437
imp 4438 76
imp 4439 76
all 4440
imp 4441 76
imp 4388 4442
imp 4443 76
imp 4384 4444
imp 4445 76
imp 4446 578
imp 4447 76
imp 4448 76
all 4449
imp 4450 76
imp 4451 700
imp 4452 76
imp 4453 76
all 4454
imp 4455 76
imp 4456 76
all 4457
imp 4458 76
imp 4459 3229
imp 4460 76
imp 4461 76
all 4462
imp 4463 76
imp 4464 76
all 4465
imp 4466 76
imp 4467 757
imp 4468 76
imp 4469 76
imp 296 4470
imp 4471 76
imp 4472 76
all 4473
imp 4474 76
imp 4475 76
all 4476
imp 4477 76
imp 4378 4478
all 4479
imp 4480 76
imp 4374 4481
imp 4482 76
imp 4483 76
imp 332 4484
imp 4485 76
imp 4486 76
all 4487
imp 4488 76
imp 4489 76
all 4490
imp 4491 76
imp 4492 757
imp 4493 76
imp 4494 76
imp 296 4495
imp 4496 76
imp 4497 76
all 4498
imp 4499 76
imp 4500 76
all 4501
imp 4502 76
imp 371 4503
all 4504
imp 4505 76
imp 4359 4506
imp 4507 76
imp 4508 76
imp 332 4509
imp 4510 76
imp 4511 76
all 4512
imp 4513 76
imp 4514 76
all 4515
imp 4516 76
= 586 462
imp 4518 76
all 4519
imp 4520 76
imp 4521 161
+ 462 1
= 4523 584
imp 4524 76
all 4525
imp 4526 76
+ 853 99
= 4528 367
= 199 1248
imp 4530 76
all 4531
imp 4532 76
+ 1253 114
= 17 4534
imp 4535 76
all 4536
imp 4537 76
imp 4538 76
imp 4533 4539
imp 4540 76
imp 4541 76
imp 1245 4542
imp 4543 76
imp 4544 76
imp 403 4545
imp 4546 76
imp 4547 76
all 4548
imp 4549 76
imp 4550 76
all 4551
imp 4552 76
imp 4553 540
imp 4554 76
imp 4555 76
imp 636 4556
imp 4557 76
imp 4558 76
imp 4529 4559
imp 4560 76
imp 4561 76
all 4562
imp 4563 76
imp 4564 76
all 4565
imp 4566 76
imp 4567 76
all 4568
imp 4569 76
imp 4570 76
all 4571
imp 4572 76
imp 4527 4573
imp 4574 76
imp 4522 4575
imp 4576 76
imp 4577 697
imp 4578 76
imp 4579 76
imp 929 4580
imp 4581 76
imp 4582 76
all 4583
imp 4584 76
imp 4585 76
all 4586
imp 4587 76
* 471 716
s 4589
= 7 4590
imp 4591 76
all 4592
imp 4593 76
* 1 4590
+ 4595 5
= 372 4596
imp 4597 76
all 4598
imp 4599 76
imp 4600 76
imp 4594 4601
imp 4602 76
imp 4603 727
imp 4604 76
imp 4605 76
imp 4588 4606
imp 4607 76
imp 4608 76
all 4609
imp 4610 76
imp 4611 76
all 4612
imp 4613 76
imp 4614 757
imp 4615 76
imp 4616 76
imp 296 4617
imp 4618 76
imp 4619 76
all 4620
imp 4621 76
imp 4622 76
all 4623
imp 4624 76
imp 852 4625
all 4626
imp 4627 76
imp 848 4628
imp 4629 76
imp 4630 76
imp 332 4631
imp 4632 76
imp 4633 76
all 4634
imp 4635 76
imp 4636 76
all 4637
imp 4638 76
= 200 8
imp 4640 76
imp 4639 4641
imp 4642 76
imp 4643 76
imp 4517 4644
imp 4645 76
imp 4646 76
all 4647
imp 4648 76
imp 4649 76
all 4650
imp 4651 76
= 199 835
imp 4653 76
all 4654
imp 4655 76
+ 840 114
= 17 4657
imp 4658 76
all 4659
imp 4660 76
imp 4661 76
imp 4656 4662
imp 4663 76
* 1227 5
s 4665
= 333 4666
imp 4667 76
all 4668
imp 4669 76
* 1 4666
+ 4671 99
= 17 4672
imp 4673 76
all 4674
imp 4675 76
imp 4676 76
imp 4670 4677
imp 4678 76
= 7 716
imp 4680 76
all 4681
imp 4682 76
+ 876 1
= 4684 375
imp 4685 76
all 4686
imp 4687 76
imp 4688 161
= 381 875
imp 4690 76
all 4691
imp 4692 76
= 387 2119
v n33
= 147 4695
imp 4696 76
all 4697
imp 4698 76
imp 4699 428
all 4700
all 4701
s 2935
* 4703 5
s 4704
= 432 4705
imp 4706 76
all 4707
imp 4708 76
* 1 4705
+ 4710 200
= 17 4711
imp 4712 76
all 4713
imp 4714 76
imp 4715 76
imp 4709 4716
imp 4717 76
imp 4718 76
imp 4702 4719
imp 4720 76
imp 4721 76
imp 403 4722
imp 4723 76
imp 4724 76
all 4725
imp 4726 76
imp 4727 76
all 4728
imp 4729 76
imp 4730 543
imp 4731 76
imp 4732 76
imp 4694 4733
imp 4734 76
imp 4735 76
all 4736
imp 4737 76
imp 4738 76
all 4739
imp 4740 76
imp 4741 76
all 4742
imp 4743 76
imp 4744 76
all 4745
imp 4746 76
imp 4693 4747
imp 4748 76
imp 4689 4749
imp 4750 76
imp 4751 578
imp 4752 76
imp 4753 76
all 4754
imp 4755 76
imp 4756 700
imp 4757 76
imp 4758 76
all 4759
imp 4760 76
imp 4761 76
all 4762
imp 4763 76
* 709 1748
s 4765
= 7 4766
imp 4767 76
all 4768
imp 4769 76
* 1 4766
+ 4771 5
= 433 4772
imp 4773 76
all 4774
imp 4775 76
imp 4776 76
imp 4770 4777
imp 4778 76
imp 4779 727
imp 4780 76
imp 4781 76
imp 4764 4782
imp 4783 76
imp 4784 76
all 4785
imp 4786 76
imp 4787 76
all 4788
imp 4789 76
imp 4790 757
imp 4791 76
imp 4792 76
imp 296 4793
imp 4794 76
imp 4795 76
all 4796
imp 4797 76
imp 4798 76
all 4799
imp 4800 76
imp 4683 4801
all 4802
imp 4803 76
imp 4679 4804
imp 4805 76
imp 4806 76
imp 332 4807
imp 4808 76
imp 4809 76
all 4810
imp 4811 76
imp 4812 76
all 4813
imp 4814 76
imp 4815 757
imp 4816 76
imp 4817 76
imp 296 4818
imp 4819 76
imp 4820 76
all 4821
imp 4822 76
imp 4823 76
all 4824
imp 4825 76
imp 852 4826
all 4827
imp 4828 76
imp 4664 4829
imp 4830 76
imp 4831 76
imp 332 4832
imp 4833 76
imp 4834 76
all 4835
imp 4836 76
imp 4837 76
all 4838
imp 4839 76
* 1381 5
s 4841
= 333 4842
imp 4843 76
all 4844
imp 4845 76
* 1 4842
+ 4847 99
= 17 4848
imp 4849 76
all 4850
imp 4851 76
imp 4852 76
imp 4846 4853
imp 4854 76
= 7 587
imp 4856 76
all 4857
imp 4858 76
= 586 716
imp 4860 76
all 4861
imp 4862 76
imp 4863 161
+ 716 1
= 4865 584
imp 4866 76
all 4867
imp 4868 76
+ 637 99
= 4870 367
= 199 1751
imp 4872 76
all 4873
imp 4874 76
+ 1756 114
= 17 4876
imp 4877 76
all 4878
imp 4879 76
imp 4880 76
imp 4875 4881
imp 4882 76
imp 4883 76
imp 1747 4884
imp 4885 76
imp 4886 76
imp 403 4887
imp 4888 76
imp 4889 76
all 4890
imp 4891 76
imp 4892 76
all 4893
imp 4894 76
imp 4895 540
imp 4896 76
imp 4897 76
imp 636 4898
imp 4899 76
imp 4900 76
imp 4871 4901
imp 4902 76
imp 4903 76
all 4904
imp 4905 76
imp 4906 76
all 4907
imp 4908 76
imp 4909 76
all 4910
imp 4911 76
imp 4912 76
all 4913
imp 4914 76
imp 4869 4915
imp 4916 76
imp 4864 4917
imp 4918 76
imp 4919 697
imp 4920 76
imp 4921 76
imp 2180 4922
imp 4923 76
imp 4924 76
all 4925
imp 4926 76
imp 4927 76
all 4928
imp 4929 76
* 2247 372
s 4931
= 7 4932
imp 4933 76
all 4934
imp 4935 76
* 1 4932
+ 4937 5
= 853 4938
imp 4939 76
all 4940
imp 4941 76
imp 4942 76
imp 4936 4943
imp 4944 76
imp 4945 727
imp 4946 76
imp 4947 76
imp 4930 4948
imp 4949 76
imp 4950 76
all 4951
imp 4952 76
imp 4953 76
all 4954
imp 4955 76
imp 4956 757
imp 4957 76
imp 4958 76
imp 296 4959
imp 4960 76
imp 4961 76
all 4962
imp 4963 76
imp 4964 76
all 4965
imp 4966 76
imp 4859 4967
all 4968
imp 4969 76
imp 4855 4970
imp 4971 76
imp 4972 76
imp 332 4973
imp 4974 76
imp 4975 76
all 4976
imp 4977 76
imp 4978 76
all 4979
imp 4980 76
= 506 8
imp 4982 76
imp 4981 4983
imp 4984 76
imp 4985 76
imp 4840 4986
imp 4987 76
imp 4988 76
all 4989
imp 4990 76
imp 4991 76
all 4992
imp 4993 76
= 432 353
imp 4995 76
all 4996
imp 4997 76
+ 358 200
= 17 4999
imp 5000 76
all 5001
imp 5002 76
imp 5003 76
imp 4998 5004
imp 5005 76
imp 5006 4506
imp 5007 76
imp 5008 76
imp 332 5009
imp 5010 76
imp 5011 76
all 5012
imp 5013 76
imp 5014 76
all 5015
imp 5016 76
= 200 25
imp 5018 76
imp 4639 5019
imp 5020 76
imp 5021 76
imp 5017 5022
imp 5023 76
imp 5024 76
all 5025
imp 5026 76
spec 4992 5 2097
spec 5025 1 2097
= 200 325
imp 5030 76
all 5031
imp 5032 76
imp 5033 76
imp 323 5034
imp 5035 76
= 200 1215
imp 5037 76
all 5038
imp 5039 76
imp 5040 76
imp 1213 5041
imp 5042 76
= 375 289
imp 5044 76
all 5045
imp 5046 76
imp 5047 76
imp 287 5048
imp 5049 76
= 375 749
imp 5051 76
all 5052
imp 5053 76
imp 5054 76
imp 747 5055
imp 5056 76
imp 5057 76
imp 3979 5058
imp 5059 76
imp 5060 76
imp 5050 5061
imp 5062 76
imp 5063 76
all 5064
imp 5065 76
imp 5066 76
all 5067
imp 5068 76
imp 1226 5069
all 5070
imp 5071 76
imp 5043 5072
imp 5073 76
imp 5074 76
imp 5036 5075
imp 5076 76
imp 5077 76
all 5078
imp 5079 76
spec 4161 99 2097
= 317 3841
imp 5082 76
all 5083
imp 5084 76
+ 3846 0
= 114 5086
imp 5087 76
all 5088
imp 5089 76
imp 5090 76
imp 5085 5091
imp 5092 76
* 221 506
s 5094
= 147 5095
imp 5096 76
all 5097
imp 5098 76
* 1 5095
+ 5100 17
= 584 5101
imp 5102 76
all 5103
imp 5104 76
imp 5105 76
imp 5099 5106
imp 5107 76
* 741 506
s 5109
= 740 5110
imp 5111 76
all 5112
imp 5113 76
* 1 5110
+ 5115 18
= 584 5116
imp 5117 76
all 5118
imp 5119 76
imp 5120 76
imp 5114 5121
imp 5122 76
imp 5123 76
imp 1182 5124
imp 5125 76
imp 5126 76
imp 5108 5127
imp 5128 76
imp 5129 76
all 5130
imp 5131 76
imp 5132 76
all 5133
imp 5134 76
imp 1029 5135
all 5136
imp 5137 76
imp 4313 5138
imp 5139 76
imp 5140 76
imp 5093 5141
imp 5142 76
spec 5078 17 2097
mp 5093 2097 2097
mp 4313 2097 2097
= 7 585
imp 5147 76
all 5148
imp 5149 76
= 7 4005
imp 5151 76
all 5152
imp 5153 76
* 221 584
s 5155
= 147 5156
imp 5157 76
all 5158
imp 5159 76
* 1 5156
+ 5161 17
= 375 5162
imp 5163 76
all 5164
imp 5165 76
imp 5166 76
imp 5160 5167
imp 5168 76
* 741 584
s 5170
= 740 5171
imp 5172 76
all 5173
imp 5174 76
* 1 5171
+ 5176 18
= 375 5177
imp 5178 76
all 5179
imp 5180 76
imp 5181 76
imp 5175 5182
imp 5183 76
imp 5184 76
imp 3979 5185
imp 5186 76
imp 5187 76
imp 5169 5188
imp 5189 76
imp 5190 76
all 5191
imp 5192 76
imp 5193 76
all 5194
imp 5195 76
imp 5154 5196
spec 5197 1 2097
+ 584 1
= 5199 585
imp 5200 76
all 5201
imp 5202 76
= 381 5
imp 5204 76
all 5205
imp 5206 76
imp 5207 182
imp 502 5208
= 333 17
imp 5210 76
all 5211
imp 5212 76
= 333 5
imp 5214 76
all 5215
imp 5216 76
imp 95 5217
imp 5213 5218
all 5219
spec 112 163 2097
spec 5220 506 5221
spec 5209 507 5222
mp 1029 5223 2097
spec 89 506 2097
mp 5203 5224 5225
mp 5150 5198 5226
intro 5227
gen 5228
mp 5137 5146 5229
intro 5230
mp 5140 5145 5231
intro 5232
mp 5143 5144 5233
intro 5234
mp 5080 5081 5235
intro 5236
mp 4163 2097 5237
mp 4285 2097 2097
= 432 4316
imp 5240 76
all 5241
imp 5242 76
+ 4321 200
= 114 5244
imp 5245 76
all 5246
imp 5247 76
imp 5248 76
imp 5243 5249
imp 5250 76
+ 507 1
s 585
* 5253 114
s 5254
= 5252 5255
imp 5256 76
all 5257
imp 5258 76
* 1 5255
+ 5260 506
= 200 5261
imp 5262 76
all 5263
imp 5264 76
imp 5265 76
imp 5259 5266
imp 5267 76
= 7 5255
imp 5269 76
all 5270
imp 5271 76
+ 5260 5
= 200 5273
imp 5274 76
all 5275
imp 5276 76
imp 5277 76
imp 5272 5278
imp 5279 76
= 200 1
imp 5280 5281
imp 5268 5282
s 4005
* 5284 200
s 5285
= 147 5286
imp 5287 76
all 5288
imp 5289 76
* 1 5286
+ 5291 17
= 506 5292
imp 5293 76
all 5294
imp 5295 76
imp 5296 76
imp 5290 5297
imp 5298 76
= 7 5286
imp 5300 76
all 5301
imp 5302 76
+ 5291 5
= 506 5304
imp 5305 76
all 5306
imp 5307 76
imp 5308 76
imp 5303 5309
imp 5310 76
imp 5311 91
imp 5299 5312
all 5313
= 7 5095
imp 5315 76
all 5316
imp 5317 76
+ 5100 5
= 584 5319
imp 5320 76
all 5321
imp 5322 76
imp 5323 76
imp 5318 5324
imp 5325 76
imp 5326 91
imp 5108 5327
all 5328
all 5329
= 375 301
imp 5331 76
all 5332
imp 5333 76
imp 5334 76
imp 300 5335
imp 5336 76
imp 5337 91
imp 5050 5338
all 5339
all 5340
all 5341
spec 314 99 2097
spec 5342 17 5343
spec 5330 201 5344
spec 5314 114 5345
spec 5283 8 5346
mp 5251 5347 2097
mp 4329 5348 2097
mp 4286 5239 5349
intro 5350
mp 4289 5238 5351
intro 5352
mp 4292 5029 5353
intro 5354
mp 5027 5028 5355
intro 5356
intro 5357
mp 4329 2097 2097
intro 5359
intro 5360
mp 4331 2097 5361
intro 5362
dne 5363
mp 4329 5358 5364
intro 5365
intro 5239
intro 5367
mp 4331 2097 5368
intro 5369
dne 5370
mp 4285 5366 5371
intro 5372
mp 4332 2097 2097
intro 5374
intro 5375
mp 4334 2097 5376
intro 5377
dne 5378
mp 4332 5373 5379
intro 5380
intro 5146
intro 5382
mp 4334 2097 5383
intro 5384
dne 5385
mp 4313 5381 5386
intro 5387
mp 4335 5388 2097
mp 4994 2097 5389
intro 5390
gen 5391
mp 4337 2097 5392
intro 5393
dne 5394
mp 4652 2097 5395
intro 5396
gen 5397
mp 4340 4347 5398
intro 5399
dne 5400
intro 5401
mp 1001 2097 2097
intro 5403
intro 5404
mp 1003 2097 5405
intro 5406
dne 5407
mp 1001 5402 5408
intro 5409
mp 829 2097 2097
intro 5411
intro 5412
mp 1003 2097 5413
intro 5414
dne 5415
mp 829 5410 5416
intro 5417
mp 1004 2097 2097
intro 5419
intro 5420
mp 1006 2097 5421
intro 5422
dne 5423
mp 1004 5418 5424
intro 5425
mp 1006 2097 3923
intro 5427
dne 5428
mp 332 5426 5429
intro 5430
mp 1007 5431 2097
mp 4298 2097 5432
intro 5433
gen 5434
mp 1009 2097 5435
intro 5436
dne 5437
mp 4096 2097 5438
intro 5439
gen 5440
mp 1012 2097 5441
intro 5442
dne 5443
intro 5444
gen 5445
gen 5446
gen 5447
gen 5448
gen 5449
gen 5450
mp 1452 3949 5451
intro 5452
mp 795 2097 2097
intro 5454
intro 5455
mp 797 2097 5456
intro 5457
dne 5458
mp 795 3896 5459
intro 5460
mp 797 2097 3907
intro 5462
dne 5463
mp 345 5461 5464
intro 5465
mp 798 2097 2097
intro 5467
intro 5468
mp 800 2097 5469
intro 5470
dne 5471
mp 798 5466 5472
intro 5473
mp 800 2097 3923
intro 5475
dne 5476
mp 332 5474 5477
intro 5478
mp 801 5479 2097
mp 573 2097 5480
intro 5481
gen 5482
mp 803 2097 5483
intro 5484
dne 5485
mp 3556 2097 5486
intro 5487
gen 5488
mp 806 2097 5489
intro 5490
dne 5491
intro 5492
gen 5493
gen 5494
gen 5495
gen 5496
gen 5497
mp 813 5453 5498
intro 5499
* 283 1
+ 5501 5
= 5502 200
imp 5503 76
all 5504
imp 5505 76
imp 5506 76
imp 300 5507
imp 5508 76
+ 5501 17
= 5510 200
imp 5511 76
all 5512
imp 5513 76
imp 5514 76
imp 287 5515
imp 5516 76
* 198 200
s 5518
= 333 5519
imp 5520 76
all 5521
imp 5522 76
* 5519 1
+ 5524 99
= 5525 506
imp 5526 76
all 5527
imp 5528 76
imp 5529 76
imp 5523 5530
imp 5531 76
= 7 5519
imp 5533 76
all 5534
imp 5535 76
+ 5524 5
= 5537 506
imp 5538 76
all 5539
imp 5540 76
imp 5541 76
imp 5536 5542
imp 5543 76
imp 5544 571
imp 5532 5545
* 201 506
s 5547
= 147 5548
imp 5549 76
all 5550
imp 5551 76
* 5548 1
+ 5553 17
= 5554 584
imp 5555 76
all 5556
imp 5557 76
imp 5558 76
imp 5552 5559
imp 5560 76
= 7 5548
imp 5562 76
all 5563
imp 5564 76
+ 5553 5
= 5566 584
imp 5567 76
all 5568
imp 5569 76
imp 5570 76
imp 5565 5571
imp 5572 76
imp 5573 91
imp 5561 5574
all 5575
= 227 375
imp 5577 76
all 5578
imp 5579 76
imp 5580 76
imp 225 5581
imp 5582 76
= 239 375
imp 5584 76
all 5585
imp 5586 76
imp 5587 76
imp 238 5588
imp 5589 76
imp 5590 91
imp 5583 5591
all 5592
all 5593
spec 251 114 2097
spec 5594 253 5595
spec 5576 5 5596
spec 5546 1 5597
* 1 5519
+ 5599 5
= 506 5600
imp 5601 76
all 5602
imp 5603 76
imp 5604 76
imp 5536 5605
imp 5606 76
imp 5607 5544
* 146 506
s 5609
= 7 5610
imp 5611 76
all 5612
imp 5613 76
* 1 5610
+ 5615 5
= 584 5616
imp 5617 76
all 5618
imp 5619 76
imp 5620 76
imp 5614 5621
imp 5622 76
* 5610 1
+ 5624 5
= 5625 584
imp 5626 76
all 5627
imp 5628 76
imp 5629 76
imp 5614 5630
imp 5631 76
imp 5623 5632
all 5633
= 375 260
imp 5635 76
all 5636
imp 5637 76
imp 5638 76
imp 258 5639
imp 5640 76
= 269 375
imp 5642 76
all 5643
imp 5644 76
imp 5645 76
imp 258 5646
imp 5647 76
imp 5641 5648
all 5649
all 5650
spec 280 114 2097
spec 5651 99 5652
spec 5634 17 5653
spec 5608 5 5654
mp 296 5655 2097
mp 5517 5598 5656
spec 5608 1 5654
mp 308 5658 2097
mp 5509 5657 5659
intro 5660
intro 5661
gen 5662
gen 5663
gen 5664
gen 5665
gen 5666
mp 315 5500 5667
intro 5668
mp 258 2097 2097
intro 5670
intro 5671
mp 266 2097 5672
intro 5673
dne 5674
mp 258 2097 5675
mp 264 2097 2097
intro 5677
intro 5678
mp 266 2097 5679
intro 5680
dne 5681
spec 5512 1 2097
* 283 5
+ 5684 17
= 5685 1
= 1 200
refl 114
law 5688
subst 5687 114 260 2097 5689
= 5685 42
= 5501 288
spec 59 254 2097
spec 5692 1 5693
refl 269
law 5695
subst 5691 268 259 5694 5696
subst 5686 260 114 5690 5697
mp 270 5683 5698
intro 5699
mp 5514 2097 5700
intro 5701
gen 5702
mp 263 5682 5703
intro 5704
dne 5705
mp 273 5676 5706
intro 5707
intro 5708
gen 5709
gen 5710
gen 5711
gen 5712
mp 281 5669 5713
intro 5714
imp 211 76
all 5716
= 99 17
+ 206 17
= 207 5719
+ 1 114
+ 1 99
= 5721 5722
= 114 99
imp 5723 5724
+ 1 200
= 5726 13
= 200 5
imp 5727 5728
all 5729
spec 46 99 2097
spec 5730 17 5731
spec 5725 206 5732
* 201 17
+ 5734 114
= 5735 1
= 506 1
* 201 1
+ 5738 99
+ 5734 99
= 5739 5740
= 8 99
imp 5742 76
all 5743
imp 5744 76
imp 5745 571
imp 108 5746
spec 189 5 2097
spec 5747 1 5748
= 333 201
imp 5750 76
all 5751
imp 5752 76
= 199 507
imp 5754 76
all 5755
imp 5756 76
* 201 5
+ 5758 99
= 5759 506
+ 5738 114
= 5761 506
imp 5762 174
imp 5760 5763
imp 5757 5764
= 432 585
imp 5766 76
all 5767
imp 5768 76
+ 508 114
= 5770 584
* 507 1
+ 5772 200
= 5773 584
imp 5774 174
imp 5771 5775
imp 5769 5776
all 5777
= 5252 4005
imp 5779 76
all 5780
imp 5781 76
+ 1208 200
= 5783 375
* 585 1
+ 5785 17
= 5786 375
imp 5787 174
imp 5784 5788
imp 5782 5789
all 5790
all 5791
= 199 351
imp 5793 76
all 5794
imp 5795 76
+ 4006 99
= 5797 350
* 4005 1
+ 5799 17
= 5800 350
imp 5801 174
imp 5798 5802
imp 5796 5803
all 5804
all 5805
all 5806
= 207 367
= 210 367
imp 5809 174
imp 5808 5810
imp 205 5811
all 5812
all 5813
all 5814
all 5815
spec 219 200 2097
spec 5816 114 5817
spec 5807 17 5818
spec 5792 99 5819
spec 5778 1 5820
spec 5765 5 5821
mp 5753 5822 2097
mp 211 5823 2097
mp 208 5824 2097
mp 95 5749 5825
= 432 507
imp 5827 76
all 5828
imp 5829 76
= 5735 506
= 5739 506
imp 5832 5745
imp 5831 5833
imp 5830 5834
= 5252 585
imp 5836 76
all 5837
imp 5838 76
+ 508 200
= 5840 584
+ 5772 114
= 5842 584
imp 5843 174
imp 5841 5844
imp 5839 5845
all 5846
= 586 4005
imp 5848 76
all 5849
imp 5850 76
+ 1208 506
= 5852 375
imp 5853 5788
imp 5851 5854
all 5855
all 5856
spec 5807 99 5818
spec 5857 17 5858
spec 5847 5 5859
spec 5835 1 5860
mp 205 5861 2097
mp 208 5862 2097
mp 211 5863 2097
mp 174 5826 5864
subst 3559 5 1 5865 3575
subst 3578 1 5 5866 3749
refl 5719
law 5868
subst 5741 5 1 5867 5869
= 1 5759
refl 210
law 5872
subst 5871 210 200 2097 5873
subst 5737 210 5719 5870 5874
subst 5736 200 5719 5875 2097
mp 5720 5733 5876
mp 5718 2097 5877
intro 5878
gen 5879
mp 5717 2097 5880
intro 5881
dne 5882
mp 37 2097 5883
intro 5884
gen 5885
mp 230 2097 5886
intro 5887
dne 5888
intro 5889
mp 243 2097 2097
intro 5891
intro 5892
mp 245 2097 5893
intro 5894
dne 5895
mp 243 5890 5896
intro 5897
mp 238 2097 2097
intro 5899
intro 5900
mp 245 2097 5901
intro 5902
dne 5903
mp 238 5898 5904
intro 5905
mp 246 5906 2097
intro 5907
mp 231 2097 2097
intro 5909
intro 5910
mp 233 2097 5911
intro 5912
dne 5913
mp 231 5908 5914
intro 5915
mp 225 2097 2097
intro 5917
intro 5918
mp 233 2097 5919
intro 5920
dne 5921
mp 225 5916 5922
intro 5923
mp 234 5924 2097
intro 5925
intro 5926
gen 5927
gen 5928
gen 5929
gen 5930
mp 252 5715 5931
intro 5932
s 5735
+ 5934 1
= 5935 5735
imp 5936 76
all 5937
imp 5938 76
spec 159 207 2097
+ 5759 1
= 5941 5735
imp 5942 76
all 5943
imp 5944 76
= 5935 5759
imp 5946 76
all 5947
imp 5948 76
+ 4299 200
s 5950
+ 5951 1
* 507 17
+ 5953 114
= 5952 5954
imp 5955 76
all 5956
imp 5957 76
+ 5954 1
= 5959 5
imp 5960 76
all 5961
imp 5962 76
= 5952 5
imp 5964 76
all 5965
imp 5966 76
imp 5963 5967
imp 5958 5968
* 585 114
+ 5970 506
s 5971
+ 5972 1
= 5973 17
imp 5974 76
all 5975
imp 5976 76
= 5973 5
imp 5978 76
all 5979
imp 5980 76
imp 95 5981
imp 5977 5982
all 5983
s 207
spec 112 5985 2097
spec 5984 210 5986
spec 5969 207 5987
+ 5734 201
+ 5989 1
= 5990 5759
imp 5991 76
all 5992
imp 5993 76
= 5935 5989
imp 5995 76
all 5996
imp 5997 76
+ 4299 507
= 5952 5999
imp 6000 76
all 6001
imp 6002 76
+ 5999 1
= 6004 5
imp 6005 76
all 6006
imp 6007 76
imp 6008 5967
imp 6003 6009
+ 206 198
spec 5984 6011 5986
spec 6010 210 6012
+ 5734 198
+ 6014 1
= 6015 5989
imp 6016 76
all 6017
imp 6018 76
= 5935 6014
imp 6020 76
all 6021
imp 6022 76
+ 4299 201
= 5952 6024
imp 6025 76
all 6026
imp 6027 76
+ 6024 1
= 6029 5
imp 6030 76
all 6031
imp 6032 76
imp 6033 5967
imp 6028 6034
+ 206 221
spec 5984 6036 5986
spec 6035 6011 6037
= 5985 6036
= 5934 1
imp 6040 5967
spec 97 5985 2097
spec 6041 6036 6042
= 1 6014
addS 206 99
law 6045
refl 6036
law 6047
subst 6044 6036 5985 6046 6048
mp 6039 6043 6049
mp 6023 6038 6050
+ 5734 1
= 6052 5734
imp 6053 76
all 6054
imp 6055 76
+ 4299 1
= 6057 4299
imp 6058 76
all 6059
imp 6060 76
= 432 5
imp 6062 76
all 6063
imp 6064 76
+ 4299 5
= 6029 6066
imp 6067 76
all 6068
imp 6069 76
imp 6065 6070
imp 6061 6071
+ 5970 1
= 6073 5970
imp 6074 76
all 6075
imp 6076 76
+ 5970 17
+ 6078 1
+ 5970 5
= 6079 6080
imp 6081 76
all 6082
imp 6083 76
imp 95 6084
imp 6077 6085
all 6086
* 4005 200
+ 6088 1
= 6089 99
imp 6090 76
all 6091
imp 6092 76
+ 6088 17
+ 6094 1
= 6095 122
imp 6096 76
all 6097
imp 6098 76
imp 95 6099
imp 6093 6100
all 6101
all 6102
spec 131 206 2097
spec 6103 206 6104
spec 6087 221 6105
spec 6072 198 6106
spec 79 206 2097
mp 6056 6107 6108
mp 205 6109 2097
mp 6019 6051 6110
mp 5998 6013 6111
+ 5758 1
= 6113 5759
imp 6114 76
all 6115
imp 6116 76
= 5990 5758
imp 6118 76
all 6119
imp 6120 76
= 6004 5953
imp 6122 76
all 6123
imp 6124 76
+ 5953 1
= 6126 5
imp 6127 76
all 6128
imp 6129 76
imp 6130 6008
imp 6125 6131
+ 5970 585
+ 6133 1
= 6134 17
imp 6135 76
all 6136
imp 6137 76
= 6134 5
imp 6139 76
all 6140
imp 6141 76
imp 95 6142
imp 6138 6143
all 6144
spec 112 6011 2097
spec 6145 209 6146
spec 6132 210 6147
* 201 146
+ 6149 1
= 6150 5758
imp 6151 76
all 6152
imp 6153 76
= 5990 6149
imp 6155 76
all 6156
imp 6157 76
* 507 221
= 6004 6159
imp 6160 76
all 6161
imp 6162 76
+ 6159 1
= 6164 5
imp 6165 76
all 6166
imp 6167 76
imp 6168 6008
imp 6163 6169
* 198 6
spec 6145 6171 6146
spec 6170 209 6172
= 6011 6171
= 5989 1
imp 6175 6008
spec 97 6011 2097
spec 6176 6171 6177
= 1 6149
mulS 198 5
law 6180
refl 6171
law 6182
subst 6179 6171 6011 6181 6183
mp 6174 6178 6184
mp 6158 6173 6185
= 432 201
imp 6187 76
all 6188
imp 6189 76
= 5252 507
imp 6191 76
all 6192
imp 6193 76
= 6164 508
imp 6195 76
all 6196
imp 6197 76
imp 5217 6198
imp 6194 6199
= 586 585
imp 6201 76
all 6202
imp 6203 76
* 585 17
+ 6205 1
= 6206 1208
imp 6207 76
all 6208
imp 6209 76
imp 95 6210
imp 6204 6211
all 6212
+ 4005 1
= 6214 99
imp 6215 76
all 6216
imp 6217 76
* 4005 17
+ 6219 1
= 6220 135
imp 6221 76
all 6222
imp 6223 76
imp 95 6224
imp 6218 6225
all 6226
all 6227
spec 144 198 2097
spec 6228 198 6229
spec 6213 6 6230
spec 6200 1 6231
spec 79 198 2097
mp 6190 6232 6233
mp 182 6234 2097
mp 6154 6186 6235
mp 6121 6148 6236
= 210 210
spec 6115 17 2097
mp 6238 6239 5873
intro 6240
mp 6117 6237 6241
mp 5994 6112 6242
mp 5949 5988 6243
= 210 207
= 5759 1
imp 6246 5963
spec 97 210 2097
spec 6247 207 6248
= 1 5735
refl 207
law 6251
subst 6250 207 200 2097 6252
subst 6246 200 207 6253 2097
mp 6245 6249 6254
mp 5945 6244 6255
mp 5939 5940 6256
intro 6257
imp 174 76
spec 196 1 2097
spec 195 5 6260
mp 6259 6261 2097
mp 182 6258 6262
intro 6263
dne 6264
intro 6265
intro 6266
intro 6267
gen 6268
gen 6269
gen 6270
gen 6271
gen 6272
gen 6273
mp 220 5933 6274
intro 6275
imp 3578 76
spec 185 1 2097
spec 184 5 6278
imp 108 76
imp 6280 5745
spec 176 5 2097
spec 6281 1 6282
mp 170 6283 2097
mp 174 6279 6284
imp 571 108
spec 97 5 2097
spec 6286 1 6287
subst 3578 1 5 2097 3749
mp 91 6288 6289
mp 95 2097 6290
intro 6291
mp 6277 6285 6292
intro 6293
gen 6294
gen 6295
mp 197 6276 6296
intro 6297
= 147 17
imp 6299 76
all 6300
imp 6301 76
spec 159 5 2097
= 199 17
imp 6304 76
all 6305
imp 6306 76
= 199 5
imp 6308 76
all 6309
imp 6310 76
imp 95 6311
imp 6307 6312
all 6313
spec 112 6 2097
spec 6314 1 6315
spec 5219 5 6316
imp 571 76
imp 6318 5217
imp 108 6319
spec 185 5 2097
spec 6320 1 6321
mp 95 6322 2097
mp 178 6323 2097
mp 182 6317 6324
mp 174 6325 2097
mp 6302 6303 6326
intro 6327
dne 6328
intro 6329
intro 6330
gen 6331
gen 6332
mp 190 6298 6333
intro 6334
spec 168 1 2097
mp 162 6336 2097
= 199 99
imp 6338 76
all 6339
imp 6340 76
spec 6339 1 2097
+ 198 5
= 6343 1
= 1 99
= 1 120
refl 122
law 6347
subst 6346 122 17 2097 6348
refl 17
law 6350
subst 6345 17 122 6349 6351
= 6343 115
subst 3559 5 163 2097 3575
+ 316 5722
+ 99 163
+ 114 6
= 1 6357
= 6357 1
+ 99 317
+ 316 5
+ 114 6361
= 6362 1
+ 316 100
+ 114 5
+ 316 6365
= 6366 317
= 115 5721
spec 15 99 2097
spec 6368 1 6369
refl 6364
law 6371
subst 6367 100 5722 6370 6372
+ 114 317
+ 316 115
= 6374 6375
+ 200 8
+ 200 1
+ 5 6378
= 6377 6379
all 6380
spec 34 99 2097
spec 6381 316 6382
spec 6376 1 6383
subst 6363 6364 6355 6373 6384
= 6357 115
= 6 1
+ 1 316
spec 15 1 2097
spec 14 316 6389
+ 5 316
= 1 6391
= 6391 1
+ 1 0
s 6394
+ 5 0
s 6396
= 6397 163
add0 1
law 6399
refl 6395
law 6401
subst 6398 6394 1 6400 6402
addS 1 0
law 6404
subst 6393 6395 163 6403 6405
refl 6388
law 6407
subst 6392 6388 163 6406 6408
subst 6387 6388 317 6390 6409
refl 6356
law 6411
subst 6386 163 317 6410 6412
subst 6359 6360 6355 6385 6413
subst 6358 6356 6355 6414 6412
+ 316 99
+ 6416 1
+ 316 114
+ 6418 5
= 6419 1
+ 6418 1
= 6421 6375
+ 6361 1
+ 316 8
= 6423 6424
all 6425
spec 23 316 2097
spec 6426 99 6427
spec 6422 1 6428
subst 6420 6364 6355 6373 6429
= 6343 13
= 198 1
+ 99 316
spec 6368 316 6369
+ 114 316
= 1 6435
= 6435 1
+ 99 0
s 6438
+ 114 0
s 6440
= 6441 163
add0 99
law 6443
refl 6439
law 6445
subst 6442 6438 99 6444 6446
addS 99 0
law 6448
subst 6437 6439 221 6447 6449
refl 6433
law 6451
subst 6436 6433 221 6450 6452
subst 6432 6433 6416 6434 6453
refl 333
law 6455
subst 6431 221 6416 6454 6456
subst 6344 6417 6355 6430 6457
subst 6344 6355 6356 6415 6458
subst 6353 163 5 6354 6459
subst 6344 122 17 6352 6460
mp 5210 6342 6461
intro 6462
mp 6341 2097 6463
intro 6464
gen 6465
mp 166 6337 6466
intro 6467
dne 6468
mp 5213 2097 6469
intro 6470
= 99 100
subst 3578 1 0 2097 3749
= 1 6438
+ 17 0
add0 17
law 6476
refl 6475
law 6478
subst 6474 6475 17 6477 6479
subst 6472 0 1 6473 6480
subst 3557 25 5 2097 6481
mp 37 2097 6482
intro 6483
dne 6484
mp 5213 2097 6485
intro 6486
mp 162 6471 6487
intro 6488
dne 6489
mp 5213 2097 6490
intro 6491
gen 6492
mp 94 2097 6493
intro 6494
dne 6495
intro 6496
intro 6497
gen 6498
gen 6499
mp 186 6335 6500
intro 6501
imp 182 76
= 8 146
imp 6504 76
all 6505
imp 6506 76
imp 6503 6507
all 6508
imp 176 6509
all 6510
imp 84 76
= 8 0
imp 6513 76
all 6514
imp 6515 76
imp 6512 6516
all 6517
ind 176
spec 84 1 2097
mp 84 2097 6520
intro 6521
dne 6522
intro 6523
gen 6524
mp 6518 6519 6525
= 25 221
imp 6527 76
all 6528
imp 6529 76
= 8 198
imp 6531 76
all 6532
imp 6533 76
spec 153 1 2097
spec 152 17 6535
= 115 5
imp 6537 76
all 6538
imp 6539 76
imp 6540 76
= 8 114
imp 6542 76
all 6543
imp 6544 76
imp 6541 6545
spec 6546 1 2097
= 199 6
imp 6548 76
all 6549
imp 6550 76
imp 6540 6551
spec 153 17 2097
spec 6552 1 6553
mp 108 6554 2097
subst 6311 163 5 6354 6555
mp 5213 2097 6556
intro 6557
mp 6280 6547 6558
mp 5745 6536 6559
subst 6534 163 5 6354 6560
mp 6530 2097 6561
intro 6562
gen 6563
mp 166 6337 6564
intro 6565
dne 6566
mp 6507 2097 6567
intro 6568
= 8 221
imp 6570 76
all 6571
imp 6572 76
spec 84 6 2097
subst 6573 0 1 6473 6574
mp 6507 2097 6575
intro 6576
mp 162 6569 6577
intro 6578
dne 6579
intro 6580
gen 6581
intro 6582
gen 6583
mp 6511 6526 6584
mp 177 6502 6585
intro 6586
= 163 0
imp 6588 76
= 6 163
imp 6590 76
all 6591
imp 6592 76
imp 6589 6593
imp 168 6594
all 6595
= 0 0
imp 6597 76
= 0 163
imp 6599 76
all 6600
imp 6601 76
imp 6598 6602
ind 168
refl 0
law 6605
mp 6597 2097 6606
intro 6607
dne 6608
intro 6609
mp 6603 6604 6610
= 163 163
spec 6591 1 2097
refl 163
law 6614
mp 6612 6613 6615
intro 6616
intro 6617
intro 6618
gen 6619
mp 6596 6611 6620
mp 169 6587 6621
intro 6622
nz 1
law 6624
+ 5 163
= 6626 6396
+ 1 6
= 6628 6394
= 6 0
imp 6629 6630
+ 1 146
= 6632 13
= 146 5
imp 6633 6634
all 6635
spec 46 163 2097
spec 6636 0 6637
spec 6631 5 6638
+ 17 6
= 6640 1
+ 146 5
= 6642 1
= 1 6475
add0 5
law 6645
refl 6396
law 6647
subst 6644 6396 5 6646 6648
subst 6643 5 6396 6649 2097
+ 316 13
= 1 6642
+ 316 17
+ 6653 5
= 6654 1
+ 316 18
= 6656 317
= 25 42
spec 15 5 2097
spec 6658 1 6659
refl 6424
law 6661
subst 6657 8 13 6660 6662
+ 6653 1
+ 316 25
= 6664 6665
spec 6426 5 6427
spec 6666 1 6667
subst 6655 6424 6651 6663 6668
= 6642 13
= 146 1
spec 6658 316 6659
+ 17 316
= 1 6673
= 6673 1
s 6475
= 6676 163
refl 6397
law 6678
subst 6677 6396 5 6646 6679
addS 5 0
law 6681
subst 6675 6397 6 6680 6682
refl 6391
law 6684
subst 6674 6391 6 6683 6685
subst 6671 6391 6361 6672 6686
refl 7
law 6688
subst 6670 6 6361 6687 6689
subst 6643 6423 6651 6669 6690
subst 6652 7 6651 6691 6689
+ 5 317
+ 17 6361
= 6694 1
+ 17 317
= 6696 6665
+ 99 8
+ 5 100
= 6698 6699
all 6700
spec 34 5 2097
spec 6701 316 6702
spec 6697 1 6703
subst 6695 6424 6651 6663 6704
= 6640 25
refl 6626
law 6707
subst 6706 163 317 6410 6708
subst 6641 6693 6651 6705 6709
subst 6641 6651 7 6692 6710
subst 6641 7 6396 6650 6711
mp 6627 6639 6712
mp 6588 6625 6713
mp 76 2097 6714
intro 6715
gen 6716
mp 157 2097 6717
intro 6718
dne 6719
intro 6720
gen 6721
mp 160 6623 6722
intro 6723
= 333 146
imp 6725 76
all 6726
imp 6727 76
spec 6726 1 2097
+ 221 5
= 6730 163
= 1 122
refl 25
law 6733
subst 6732 25 5 2097 6734
subst 3559 5 25 6735 3575
= 6730 1
+ 316 42
s 25
s 122
= 1 6740
= 6740 1
+ 42 316
+ 5 99
+ 6744 316
= 6745 1
+ 1 6653
= 6693 6424
spec 34 1 2097
spec 33 316 6749
spec 6748 17 6750
+ 1 6673
+ 5 6433
= 6753 8
= 100 5722
spec 15 17 2097
spec 6755 316 6756
refl 6752
law 6758
subst 6754 6673 6653 6757 6759
+ 6744 1
= 6761 6699
spec 23 1 2097
spec 22 17 6763
spec 6762 316 6764
subst 6746 6752 6747 6760 6765
subst 6746 6747 6738 6751 6766
s 42
= 1 6745
+ 42 0
s 6770
+ 6744 0
s 6772
= 6773 163
add0 42
law 6775
refl 6771
law 6777
subst 6774 6770 42 6776 6778
addS 42 0
law 6780
subst 6746 6771 6768 6779 6781
refl 6743
law 6783
subst 6769 6743 6768 6782 6784
= 6740 163
spec 6755 1 6756
refl 6739
law 6788
subst 6786 25 42 6787 6789
subst 6742 6768 6743 6785 6790
subst 6742 6743 6738 6767 6791
subst 6741 6739 6738 6792 6789
+ 6416 5
= 6794 1
+ 316 122
= 6796 317
refl 6665
law 6798
subst 6797 25 42 6787 6799
= 6417 6364
spec 6426 17 6427
spec 6801 1 6802
subst 6795 6665 6738 6800 6803
= 6730 13
= 221 1
= 1 6433
= 6433 1
= 6439 163
refl 6676
law 6810
subst 6809 6475 17 6477 6811
addS 17 0
law 6813
subst 6808 6676 146 6812 6814
refl 6673
law 6816
subst 6807 6673 146 6815 6817
subst 6806 6673 6653 6757 6818
refl 147
law 6820
subst 6805 146 6653 6819 6821
subst 6737 6664 6738 6804 6822
subst 6737 6738 6739 6793 6823
subst 6731 25 5 6736 6824
mp 148 6729 6825
intro 6826
mp 6728 2097 6827
intro 6828
gen 6829
mp 94 2097 6830
intro 6831
dne 6832
intro 6833
gen 6834
gen 6835
mp 154 6724 6836
intro 6837
* 200 99
+ 6839 1
= 6840 133
imp 6841 76
all 6842
imp 6843 76
* 506 114
+ 6845 1
= 6846 6839
imp 6847 76
all 6848
imp 6849 76
* 5 99
* 114 1
+ 6851 6852
+ 6839 6853
= 6854 133
spec 6848 6853 2097
* 17 114
+ 6857 57
+ 6845 6858
* 1 99
= 6859 6860
+ 200 5
+ 506 17
= 1 6863
refl 6862
law 6865
subst 6864 6862 114 2097 6866
subst 5687 114 6862 6867 5689
* 6863 5
+ 6857 6869
+ 6845 6870
* 6863 1
= 6871 6872
= 1 6365
refl 100
law 6875
subst 6874 100 17 2097 6876
subst 6345 17 100 6877 6351
= 6871 1
* 1 200
* 99 200
+ 6851 6881
+ 6880 6882
+ 57 6883
* 6862 100
* 6863 6365
= 1 6886
= 6886 1
+ 5 200
* 6889 5722
+ 17 506
+ 5 114
* 6891 6892
= 6893 1
+ 57 6851
+ 6880 6881
+ 6895 6896
* 5 17
+ 6898 6857
* 5 506
* 114 506
+ 6900 6901
+ 6899 6902
= 6903 1
+ 6851 6896
+ 57 6905
+ 6857 6902
+ 6898 6907
+ 6898 1
= 6908 6909
+ 6900 1
+ 6857 6911
+ 6857 1
+ 6900 6913
= 6912 6914
+ 6881 8
+ 6881 1
+ 5 6917
= 6916 6918
all 6919
spec 34 6851 2097
spec 6920 6880 6921
spec 6915 6881 6922
refl 6906
law 6924
subst 6910 6905 6883 6923 6925
+ 6899 1
+ 6898 6913
= 6927 6928
* 17 99
+ 6930 5
+ 6931 1
+ 6930 8
= 6932 6933
all 6934
spec 23 57 2097
spec 6935 6851 6936
spec 6929 6896 6937
subst 6904 6906 6884 6926 6938
* 5 5722
* 200 5722
+ 6940 6941
* 17 6892
* 506 6892
+ 6943 6944
= 6945 1
+ 6895 6941
+ 6899 6944
= 6948 6927
= 6944 1
* 200 1
+ 6951 6839
* 506 5
+ 6953 6845
= 6954 1
+ 6880 6839
+ 6900 6845
= 6957 6911
* 506 1
* 1 506
= 6959 6960
spec 59 200 2097
spec 6961 99 6962
refl 6956
law 6964
subst 6958 6839 6881 6963 6965
+ 1 6845
= 6954 6967
spec 6961 1 6962
refl 6952
law 6970
subst 6968 6951 6880 6969 6971
subst 6955 6956 6896 6966 6972
* 506 8
+ 6953 6959
= 6974 6975
* 584 8
* 584 5
* 584 1
+ 6978 6979
= 6977 6980
all 6981
spec 67 200 2097
spec 6982 1 6983
spec 6976 99 6984
subst 6950 6952 6896 6973 6985
refl 6947
law 6987
subst 6949 6941 6896 6986 6988
+ 1 6944
= 6945 6990
= 6943 1
+ 52 6851
+ 62 6857
+ 1 6857
= 6994 6995
* 1 17
= 63 6997
spec 59 5 2097
spec 6998 1 6999
refl 6993
law 7001
subst 6996 52 57 7000 7002
* 99 8
* 99 1
+ 135 7005
= 7004 7006
all 7007
spec 67 5 2097
spec 7008 1 7009
spec 65 99 7010
subst 6992 6993 6895 7003 7011
refl 6942
law 7013
subst 6991 6940 6895 7012 7014
subst 6946 6947 6897 6989 7015
* 6891 1
+ 63 6959
= 7017 7018
* 122 1
+ 7005 52
= 7020 7021
all 7022
spec 73 5 2097
spec 7023 200 7024
spec 7019 5722 7025
subst 6894 6942 6897 7016 7026
subst 6894 6897 6884 6939 7027
* 6889 100
* 6891 6365
= 7030 7017
refl 7029
law 7032
subst 7031 100 5722 6370 7033
* 1 6365
= 6886 7035
+ 506 1
+ 1 506
= 7037 7038
spec 15 200 2097
spec 7039 5 7040
refl 6885
law 7042
subst 7036 6862 6889 7041 7043
subst 6888 7029 6890 7034 7044
subst 6888 6890 6884 7028 7045
subst 6887 6885 6884 7046 7043
+ 6880 6851
+ 57 7048
+ 6881 7049
+ 6900 6857
+ 6898 7051
+ 6901 7052
= 7053 1
+ 6881 7048
+ 57 7055
+ 6901 7051
+ 6898 7057
= 7058 6909
= 7057 1
+ 6881 6851
+ 6880 7061
+ 6901 6857
+ 6900 7063
= 7064 6911
+ 6901 1
+ 1 6901
= 7066 7067
spec 15 6881 2097
spec 7068 6851 7069
refl 7062
law 7071
subst 7065 7061 6882 7070 7072
+ 6901 6911
+ 6900 7066
= 7074 7075
* 200 584
+ 7077 8
+ 7077 1
+ 5 7079
= 7078 7080
all 7081
spec 34 6881 2097
spec 7082 6880 7083
spec 7076 6851 7084
subst 7060 7062 6883 7073 7085
refl 7056
law 7087
subst 7059 7055 6883 7086 7088
+ 6901 6909
+ 6898 7066
= 7090 7091
spec 7082 57 7083
spec 7092 7048 7093
subst 7054 7056 6884 7089 7094
* 6862 1
+ 6851 7096
+ 6881 7097
+ 6901 6870
= 7099 7066
= 6870 1
+ 57 6880
+ 6851 7102
+ 6898 6900
+ 6857 7104
= 7105 1
+ 6851 6880
+ 57 7107
+ 6857 6900
+ 6898 7109
= 7110 6909
= 6913 6995
spec 15 6851 2097
spec 7112 6880 7113
refl 7108
law 7115
subst 7111 7107 7048 7114 7116
+ 6857 6909
= 7118 6928
spec 6920 57 6921
spec 7119 6880 7120
subst 7106 7108 7049 7117 7121
= 6870 6913
= 6869 1
* 6889 1
* 6891 5
= 7126 1
+ 52 6951
+ 62 6953
= 7129 1
+ 57 6951
+ 6898 6953
= 7132 6909
refl 7131
law 7134
subst 7133 6951 6880 6969 7135
+ 1 6953
= 7129 7137
refl 7128
law 7139
subst 7138 52 57 7000 7140
subst 7130 7131 7102 7136 7141
spec 7019 1 7025
subst 7127 7128 7102 7142 7143
= 6869 57
refl 7096
law 7146
subst 7145 6862 6889 7041 7147
subst 7124 7125 7102 7144 7148
refl 7097
law 7150
subst 7123 7096 7102 7149 7151
subst 7101 7103 7049 7122 7152
refl 7098
law 7154
subst 7100 7097 7049 7153 7155
+ 1 6870
= 6871 7157
+ 6839 7097
refl 7159
law 7160
subst 7158 6839 6881 6963 7161
subst 6879 7098 7050 7156 7162
subst 6879 7050 6884 7095 7163
subst 6879 6884 6885 7047 7164
subst 6873 100 17 6878 7165
subst 6861 6862 114 6868 7166
mp 6855 6856 7167
intro 7168
mp 6850 2097 7169
intro 7170
gen 7171
mp 103 2097 7172
intro 7173
dne 7174
mp 6844 2097 7175
intro 7176
gen 7177
mp 118 2097 7178
intro 7179
dne 7180
intro 7181
intro 7182
gen 7183
gen 7184
gen 7185
gen 7186
mp 145 6838 7187
intro 7188
+ 200 99
+ 7190 1
= 7191 120
imp 7192 76
all 7193
imp 7194 76
+ 506 114
+ 7196 1
= 7197 7190
imp 7198 76
all 7199
imp 7200 76
+ 7190 8
= 7202 120
spec 7199 8 2097
+ 7196 18
= 7205 5722
+ 6863 1
= 7205 7207
= 7205 1
+ 99 200
+ 5 7210
+ 1 7211
+ 6862 100
+ 6863 6365
= 1 7214
= 7214 1
+ 6889 5722
+ 6891 6892
= 7218 1
+ 1 7210
+ 5 7220
spec 6701 1 6702
spec 32 7210 7222
+ 200 5722
+ 5 7224
+ 506 6892
+ 17 7226
= 7227 25
= 7226 1
+ 1 7190
+ 5 7196
= 7231 8
spec 7039 99 7040
refl 7230
law 7234
subst 7232 7190 7210 7233 7235
+ 506 8
+ 5 7037
= 7237 7238
+ 584 8
+ 5 5199
= 7240 7241
all 7242
spec 34 200 2097
spec 7243 1 7244
spec 7239 99 7245
subst 7229 7230 7220 7236 7246
refl 7225
law 7248
subst 7228 7224 7220 7247 7249
+ 6891 1
+ 17 7037
= 7251 7252
+ 122 1
= 7254 6698
all 7255
spec 23 5 2097
spec 7256 200 7257
spec 7253 5722 7258
subst 7219 7225 7221 7250 7259
subst 7219 7221 7212 7223 7260
+ 6889 100
+ 6891 6365
= 7263 7251
refl 7262
law 7265
subst 7264 100 5722 6370 7266
+ 1 6365
= 7214 7268
refl 7213
law 7270
subst 7269 6862 6889 7041 7271
subst 7216 7262 7217 7267 7272
subst 7216 7217 7212 7261 7273
subst 7215 7213 7212 7274 7271
+ 7210 13
+ 114 506
+ 5 17
+ 7277 7278
= 7279 1
+ 1 6889
+ 99 7281
+ 5 6891
+ 114 7283
= 7284 1
+ 99 6889
+ 1 7286
+ 114 6891
+ 5 7288
= 7289 8
+ 114 25
+ 17 115
= 7291 7292
spec 6381 5 6382
spec 7293 200 7294
refl 7287
law 7296
subst 7290 7286 7211 7295 7297
+ 114 8
+ 5 115
= 7299 7300
spec 6381 1 6382
spec 7301 6889 7302
subst 7285 7287 7212 7298 7303
+ 200 13
+ 99 7305
+ 506 7278
+ 114 7307
= 7308 115
= 7307 1
+ 1 6862
+ 5 6863
= 7312 8
refl 7311
law 7314
subst 7313 6862 6889 7041 7315
spec 7239 5 7245
subst 7310 7311 7281 7316 7317
refl 7306
law 7319
subst 7309 7305 7281 7318 7320
+ 7277 1
+ 114 7037
= 7322 7323
+ 6862 1
= 7325 6377
all 7326
spec 23 99 2097
spec 7327 200 7328
spec 7324 13 7329
subst 7280 7306 7282 7321 7330
subst 7280 7282 7212 7304 7331
+ 7210 8
+ 7277 18
= 7334 7322
refl 7333
law 7336
subst 7335 8 13 6660 7337
+ 1 18
= 7205 7339
refl 7202
law 7341
subst 7340 7190 7210 7233 7342
subst 7209 7333 7276 7338 7343
subst 7209 7276 7212 7332 7344
subst 7209 7212 7213 7275 7345
subst 7208 100 17 6878 7346
subst 7206 6862 114 6868 7347
mp 7203 7204 7348
intro 7349
mp 7201 2097 7350
intro 7351
gen 7352
mp 103 2097 7353
intro 7354
dne 7355
mp 7195 2097 7356
intro 7357
gen 7358
mp 118 2097 7359
intro 7360
dne 7361
intro 7362
intro 7363
gen 7364
gen 7365
gen 7366
gen 7367
mp 132 7189 7368
intro 7369
= 115 17
imp 7371 76
all 7372
imp 7373 76
= 6378 99
imp 7375 76
all 7376
imp 7377 76
= 7299 17
spec 7376 8 2097
+ 200 18
= 7381 1
= 7381 13
= 1 114
+ 200 17
= 1 7385
refl 6365
law 7387
subst 7386 6365 99 2097 7388
refl 99
law 7390
subst 7384 99 6365 7389 7391
+ 1 6892
+ 6365 1
+ 7385 5
= 1 7395
= 7395 1
+ 6892 1
+ 17 200
+ 7399 5
= 7400 1
+ 5 5721
spec 32 114 7222
+ 17 6862
= 7404 25
= 6378 5726
spec 15 114 2097
spec 7406 1 7407
refl 7300
law 7409
subst 7405 115 5721 7408 7410
+ 7399 1
+ 17 6378
= 7412 7413
spec 7256 114 7257
spec 7414 1 7415
subst 7401 7300 7402 7411 7416
subst 7401 7402 7393 7403 7417
= 7395 13
spec 7406 5 7407
refl 7394
law 7421
subst 7419 6365 6892 7420 7422
subst 7397 7398 7393 7418 7423
subst 7396 7394 7393 7424 7422
+ 114 13
+ 200 7278
= 7427 1
+ 5 7385
= 7429 8
refl 7268
law 7431
subst 7430 6365 6892 7420 7432
all 7239
spec 34 114 2097
spec 7434 1 7435
spec 6380 5 7436
subst 7428 7268 7393 7433 7437
= 7381 6378
refl 7299
law 7440
subst 7439 8 13 6660 7441
subst 7382 7426 7393 7438 7442
subst 7382 7393 7394 7425 7443
subst 7383 6365 99 7392 7444
subst 7382 100 17 6878 7445
mp 7379 7380 7446
intro 7447
mp 7378 2097 7448
intro 7449
gen 7450
mp 103 2097 7451
intro 7452
dne 7453
mp 7374 2097 7454
intro 7455
gen 7456
mp 103 2097 7457
intro 7458
dne 7459
intro 7460
intro 7461
gen 7462
gen 7463
gen 7464
mp 113 7370 7465
intro 7466
= 6396 1
spec 93 0 2097
= 6475 1
subst 7470 5 1 2097 6646
mp 7468 7469 7471
intro 7472
intro 7473
gen 7474
gen 7475
mp 98 7467 7476
intro 7477
= 6388 163
spec 87 316 2097
= 1 6
subst 7481 163 317 6410 6615
subst 6393 317 163 7482 6390
mp 7479 7480 7483
intro 7484
gen 7485
mp 90 7478 7486
intro 7487
spec 82 1 2097
spec 3 1 2097
mp 3 7489 7490
intro 7491
gen 7492
mp 85 7488 7493
intro 7494
= 6394 1
spec 77 0 2097
mp 7496 7497 6400
intro 7498
gen 7499
mp 80 7495 7500
intro 7501
+ 99 17
* 7503 5
= 7504 1
* 1 18
* 5 7503
= 7507 1
+ 6997 57
+ 6851 6898
= 7510 1
+ 63 57
+ 135 6898
+ 135 1
= 7513 7514
spec 59 1 2097
spec 58 5 7516
refl 7512
law 7518
subst 7515 57 52 7517 7519
+ 1 6898
= 7510 7521
spec 58 17 7516
refl 7509
law 7524
subst 7522 6997 63 7523 7525
subst 7511 7512 70 7520 7526
* 5 100
+ 6851 52
= 7528 7529
spec 67 1 2097
spec 66 17 7531
spec 7530 5 7532
subst 7508 7509 70 7527 7533
* 7503 1
* 1 7503
= 7535 7536
spec 59 18 2097
spec 7537 1 7538
subst 7505 7506 70 7534 7539
gen 7540
gen 7541
gen 7542
mp 74 7502 7543
intro 7544
* 17 6626
* 17 163
+ 62 7547
= 7546 7548
imp 65 7549
all 7550
* 5 6394
* 5 0
+ 52 7553
= 7552 7554
ind 65
* 17 6396
= 7557 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 7561 7562
* 17 0
= 1 7564
mul0 5
law 7566
refl 7553
law 7568
subst 7565 7553 0 7567 7569
refl 7560
law 7571
subst 7563 0 7553 7570 7572
= 1 7561
add0 52
law 7575
subst 7574 7560 52 7576 7572
subst 7559 7560 7554 7573 7577
= 7557 63
refl 7552
law 7580
subst 7579 6394 1 6400 7581
subst 7558 52 7554 7578 7582
mp 7555 7556 7583
* 99 6640
= 7585 1
* 17 9
* 99 739
= 7588 1
+ 61 17
* 99 18
+ 7591 99
= 7592 1
+ 64 17
* 99 17
+ 7595 135
+ 7596 99
= 7597 1
+ 63 17
+ 62 7599
+ 135 99
+ 7595 7601
+ 7595 1
= 7602 7603
* 99 6
= 1 7605
mulS 17 1
law 7607
refl 7547
law 7609
subst 7606 7547 7599 7608 7610
refl 7600
law 7612
subst 7604 7599 7547 7611 7613
+ 7596 1
+ 7595 7514
= 7615 7616
* 114 99
+ 7618 5
+ 7619 1
+ 7618 8
= 7620 7621
all 7622
spec 23 62 2097
spec 7623 63 7624
spec 7617 17 7625
subst 7598 7600 7548 7614 7626
= 7592 5722
refl 7590
law 7629
subst 7628 61 64 2097 7630
subst 7593 7594 7548 7627 7631
mulS 17 8
law 7633
subst 7589 7590 7548 7632 7634
= 7585 7005
addS 5 1
law 7637
refl 7546
law 7639
subst 7636 6626 9 7638 7640
subst 7586 7587 7548 7635 7641
intro 7642
gen 7643
mp 7551 7584 7644
gen 7645
gen 7646
mp 68 7545 7647
intro 7648
* 5 163
* 163 5
= 7650 7651
imp 58 7652
all 7653
* 1 0
= 7655 48
ind 58
= 7553 1
* 0 5
= 1 7659
spec 49 1 2097
refl 48
law 7662
subst 7660 48 0 7661 7663
mul0 1
law 7665
subst 7658 0 48 7664 7666
mp 7656 7657 7667
* 17 6
= 7669 1
+ 52 5
+ 62 17
= 7672 1
+ 57 5
* 6 17
= 1 7675
spec 55 1 2097
spec 54 5 7677
refl 7651
law 7679
subst 7676 7651 7674 7678 7680
= 7672 42
refl 7671
law 7683
subst 7682 52 57 2097 7684
subst 7673 7674 7651 7681 7685
mulS 5 1
law 7687
subst 7670 7671 7651 7686 7688
intro 7689
gen 7690
mp 7654 7668 7691
gen 7692
mp 60 7649 7693
intro 7694
* 6 163
+ 7650 163
= 7696 7697
imp 54 7698
all 7699
* 163 0
+ 7655 0
= 7701 7702
ind 54
* 6 0
= 7705 1
= 0 1
+ 7553 0
= 1 7708
add0 7655
law 7710
refl 7702
law 7712
subst 7709 7702 7655 7711 7713
= 1 7553
refl 7655
law 7716
subst 7715 7655 0 7666 7717
subst 7707 7655 7702 7714 7718
mul0 163
law 7720
subst 7706 0 7702 7719 7721
mp 7703 7704 7722
* 146 6
= 7724 1
+ 51 6
+ 409 146
= 7727 1
+ 53 6
+ 62 5
+ 7730 146
= 7731 1
+ 53 5
s 7733
+ 7730 17
s 7735
= 7736 1
+ 7671 1
s 7738
+ 7672 5
s 7740
= 7741 1
+ 7671 163
+ 7672 6
= 7744 6628
= 1 7669
refl 7650
law 7747
subst 7746 7650 7671 7688 7748
refl 7743
law 7750
subst 7745 7671 7650 7749 7751
= 1 7744
addS 7671 1
law 7754
subst 7753 7743 7739 7755 7751
subst 7742 7743 7697 7752 7756
= 7736 163
+ 7730 1
+ 7562 5
= 7759 7760
+ 7595 5
+ 7762 1
+ 7603 5
= 7763 7764
all 7765
spec 29 52 2097
spec 7766 1 7767
spec 7761 5 7768
refl 7734
law 7770
subst 7758 7733 7738 7769 7771
subst 7737 7739 7697 7757 7772
addS 53 5
law 7774
subst 7732 7734 7697 7773 7775
= 7727 6632
refl 7726
law 7778
subst 7777 51 53 2097 7779
subst 7728 7729 7697 7776 7780
mulS 6 1
law 7782
subst 7725 7726 7697 7781 7783
intro 7784
gen 7785
mp 7700 7723 7786
gen 7787
mp 56 7695 7788
intro 7789
* 0 163
= 7791 0
imp 49 7792
all 7793
* 0 0
= 7795 0
ind 49
mul0 0
law 7798
mp 7796 7797 7799
* 0 6
= 7801 1
+ 48 0
+ 7659 0
= 7804 1
add0 48
law 7806
subst 7805 48 0 2097 7807
mulS 0 1
law 7809
subst 7802 7803 0 7808 7810
intro 7811
gen 7812
mp 7794 7800 7813
mp 50 7790 7814
intro 7815
= 100 25
imp 7817 5718
= 115 8
= 114 5
imp 7819 7820
all 7821
spec 40 17 2097
spec 7822 5 7823
spec 7818 1 7824
= 122 1
= 6744 1
spec 14 5 6389
subst 7827 13 8 7828 2097
subst 7826 42 8 7829 6787
mp 36 7825 7830
intro 7831
gen 7832
gen 7833
gen 7834
mp 47 7816 7835
intro 7836
+ 17 163
= 7838 6626
imp 7839 37
imp 38 7840
all 7841
= 6396 6394
imp 7843 91
ind 38
subst 7470 6394 1 6400 2097
subst 571 6396 1 7846 6649
intro 7847
mp 7844 7845 7848
= 6739 9
inj 25 8
law 7851
+ 99 6
= 7853 1
subst 7854 6626 9 7638 2097
= 1 7853
addS 17 1
law 7857
refl 7838
law 7859
subst 7856 7838 6739 7858 7860
subst 6742 7838 9 7855 7861
mp 7850 7852 7862
mp 36 2097 7863
intro 7864
intro 7865
gen 7866
mp 7842 7849 7867
gen 7868
gen 7869
mp 41 7837 7870
intro 7871
+ 99 18
= 7873 1
+ 7503 5
= 7875 1
+ 7278 1
+ 17 99
+ 7878 1
+ 17 100
= 7879 7880
spec 7256 17 7257
spec 7881 1 7882
= 7875 13
spec 6755 5 6756
refl 19
law 7886
subst 7884 18 7278 7885 7887
subst 7876 7877 31 7883 7888
= 1 7875
+ 7503 1
+ 99 25
= 7891 7892
= 7394 7299
all 7894
spec 23 17 2097
spec 7895 5 7896
spec 7893 1 7897
subst 7890 19 20 7898 7887
subst 7874 19 31 7889 7899
gen 7900
gen 7901
gen 7902
mp 35 7872 7903
intro 7904
+ 17 13
+ 122 17
= 1 7907
spec 7895 1 7896
spec 7255 5 7909
refl 26
law 7911
subst 7908 26 7906 7910 7912
= 7873 100
refl 20
law 7915
subst 7914 8 13 6660 7916
subst 7874 7906 26 7913 7917
subst 7876 20 26 7918 7898
gen 7919
gen 7920
gen 7921
mp 30 7905 7922
intro 7923
+ 18 163
+ 17 6626
= 7925 7926
imp 21 7927
all 7928
+ 8 0
+ 5 6394
= 7930 7931
ind 21
+ 18 0
= 7934 1
= 18 25
= 1 6396
refl 6394
law 7938
subst 7937 6394 1 6400 7939
refl 8
law 7941
subst 7936 1 6394 7940 7942
add0 8
law 7944
subst 7935 8 7931 7943 7945
mp 7932 7933 7946
+ 7503 6
= 7948 1
s 19
s 7875
= 7951 1
s 20
s 7873
= 7954 1
+ 17 9
+ 99 739
= 7957 100
= 1 6640
subst 7959 6626 9 7638 6708
refl 7956
law 7961
subst 7958 9 6626 7960 7962
= 1 7957
addS 17 8
law 7965
subst 7964 7956 7953 7966 7962
subst 7955 7956 7926 7963 7967
= 7951 163
refl 7950
law 7970
subst 7969 19 20 2097 7971
subst 7952 7953 7926 7968 7972
addS 18 1
law 7974
subst 7949 7950 7926 7973 7975
intro 7976
gen 7977
mp 7929 7947 7978
gen 7979
gen 7980
mp 24 7924 7981
intro 7982
+ 163 5
= 6626 7984
imp 14 7985
all 7986
= 6394 2
ind 14
+ 0 5
= 1 7990
refl 2
law 7992
subst 7991 2 1 7490 7993
subst 7468 1 2 7994 6400
mp 7988 7989 7995
= 739 1
s 13
+ 6 17
= 1 7999
spec 11 1 2097
spec 10 5 8001
refl 7984
law 8003
subst 8000 7984 7998 8002 8004
= 739 163
refl 9
law 8007
subst 8006 8 13 2097 8008
subst 7997 7998 7984 8005 8009
subst 6641 9 7984 8010 7638
intro 8011
gen 8012
mp 7987 7996 8013
gen 8014
mp 16 7983 8015
intro 8016
+ 6 163
s 6626
= 8018 8019
imp 10 8020
all 8021
+ 163 0
= 8023 6395
ind 10
+ 6 0
= 8026 1
subst 6590 1 6394 7940 6615
add0 163
law 8029
subst 8027 163 6395 8028 8030
mp 8024 8025 8031
+ 146 6
= 8033 1
s 7
s 6642
= 8036 1
s 9
s 739
= 8039 163
refl 8038
law 8041
subst 8040 9 6626 7960 8042
= 8036 163
refl 8035
law 8045
subst 8044 7 9 2097 8046
subst 8037 8038 8019 8043 8047
addS 6 1
law 8049
subst 8034 8035 8019 8048 8050
intro 8051
gen 8052
mp 8022 8032 8053
gen 8054
mp 12 8017 8055
intro 8056
+ 0 163
= 8058 163
imp 3 8059
all 8060
+ 0 0
= 8062 0
ind 3
mp 8063 8064 3752
+ 0 6
= 8066 1
s 2
s 7990
= 8069 163
refl 8068
law 8071
subst 8070 2 1 2097 8072
addS 0 1
law 8074
subst 8067 8068 163 8073 8075
intro 8076
gen 8077
mp 8061 8065 8078
mp 4 8057 8079"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = 0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, ((((((((∀ n20 : Nat, ((((Nat.succ n2) + n20) = n12) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n12 + n20) = n2) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n12 + n20) = n2) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n2) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n12) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n12) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n12) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n20 : Nat, ((n12 = (n20 + n20)) → False)) → False) → False) → (n17 = n19)) → ((((∀ n20 : Nat, ((n12 = (n20 + n20)) → False)) → False) → (n17 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n12) + n19) = n7) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n7 + n19) = n12) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n7 + n19) = n12) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n12) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n12) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n7) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n7) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)) → False)) → False) → False)) → False) → ((n14 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = 0)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, ((((∃ n20 : Nat, (((Nat.succ n2) + n20) = n12)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n12 + n20) = n2)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n12 + n20) = n2) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n2)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n12)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n12) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n12) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ ((((∃ n20 : Nat, (n12 = (n20 + n20))) → False) → (n17 = n19)) ∧ ((∃ n20 : Nat, (n12 = (n20 + n20))) → (n17 = 0))))) ∧ ((((∃ n19 : Nat, (((Nat.succ n12) + n19) = n7)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n7 + n19) = n12)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n7 + n19) = n12) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n12)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n12) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n12) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n7) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n7) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n15 = (n17 * n18)))))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)))) ∧ (n14 = (n15 * n16)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n4 = 0))))))) :=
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
