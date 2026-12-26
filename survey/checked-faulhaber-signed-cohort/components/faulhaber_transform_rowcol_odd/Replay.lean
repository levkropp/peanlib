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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n8
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
+ 83 22
v n22
= 103 104
s 1
+ 106 2
= 107 6
imp 108 8
all 109
imp 110 8
+ 13 1
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 111 117
imp 118 8
v n27
= 50 120
imp 121 8
all 122
imp 123 8
* 49 22
s 125
= 43 126
imp 127 8
all 128
imp 129 8
* 2 126
+ 131 4
= 25 132
imp 133 8
all 134
imp 135 8
imp 136 8
imp 130 137
imp 138 8
* 49 4
s 140
+ 141 2
s 49
* 143 22
s 144
= 142 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 140
= 25 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
imp 139 158
imp 124 159
all 160
all 161
s 44
+ 163 2
v n25
s 165
* 166 4
s 167
= 164 168
imp 169 8
all 170
imp 171 8
* 2 168
+ 173 44
= 12 174
imp 175 8
all 176
imp 177 8
imp 178 8
imp 172 179
imp 180 8
imp 181 8
imp 162 182
imp 183 8
imp 184 8
imp 119 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
v n16
= 50 194
imp 195 8
all 196
imp 197 8
imp 198 159
all 199
all 200
+ 26 2
v n14
s 203
* 204 4
s 205
= 202 206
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
imp 201 220
imp 221 8
imp 222 8
imp 119 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
= 50 91
imp 232 8
all 233
imp 234 8
imp 235 159
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 119 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 231 274
imp 275 8
imp 276 8
imp 193 277
imp 278 8
imp 279 8
imp 105 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n7
s 318
+ 319 2
v n12
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
v n15
+ 332 22
= 333 66
= 50 332
imp 335 8
all 336
imp 337 8
imp 338 159
all 339
all 340
v n13
s 342
* 343 4
s 344
= 164 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 44
= 12 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
imp 358 8
imp 341 359
imp 360 8
imp 361 8
imp 119 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 367 8
all 368
imp 369 8
v n20
= 50 371
imp 372 8
all 373
imp 374 8
imp 375 159
all 376
all 377
v n18
s 379
* 380 4
s 381
= 202 382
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
imp 378 396
imp 397 8
imp 398 8
imp 119 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 274
imp 408 8
imp 409 8
imp 370 410
imp 411 8
imp 412 8
imp 334 413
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
imp 331 427
imp 428 8
imp 326 429
imp 430 8
= 22 268
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 317 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
v n17
* 67 445
s 446
= 43 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 4
= 379 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
= 12 268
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
= 44 485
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
imp 65 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 87 504
all 505
imp 506 8
imp 82 507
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
imp 65 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 48 529
all 530
imp 531 8
imp 41 532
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
imp 543 8
all 544
imp 545 8
all 546
all 547
all 548
all 549
all 550
imp 306 304
imp 303 307
imp 553 8
imp 552 554
imp 555 8
imp 556 8
imp 298 557
imp 558 8
imp 559 8
all 560
imp 561 8
imp 562 436
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 465
imp 571 8
imp 572 8
all 573
imp 574 8
imp 575 8
all 576
imp 577 8
imp 578 493
imp 579 8
imp 580 8
imp 65 581
imp 582 8
imp 583 8
all 584
imp 585 8
imp 586 8
all 587
imp 588 8
imp 87 589
all 590
imp 591 8
imp 82 592
imp 593 8
imp 594 8
imp 21 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 493
imp 604 8
imp 605 8
imp 65 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 48 614
all 615
imp 616 8
imp 41 617
imp 618 8
imp 619 8
imp 21 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
imp 628 8
all 629
imp 630 8
all 631
all 632
all 633
all 634
all 635
* 163 4
s 637
= 202 638
imp 639 8
all 640
imp 641 8
* 2 638
+ 643 25
= 12 644
imp 645 8
all 646
imp 647 8
imp 648 8
imp 642 649
imp 650 8
= 43 239
imp 652 8
all 653
imp 654 8
s 83
* 656 4
s 657
= 24 658
imp 659 8
all 660
imp 661 8
* 2 658
+ 663 22
= 12 664
imp 665 8
all 666
imp 667 8
imp 668 8
imp 662 669
imp 670 8
= 43 321
imp 672 8
all 673
imp 674 8
s 371
+ 676 2
= 677 342
imp 678 8
all 679
imp 680 8
imp 681 96
+ 342 2
= 683 371
imp 684 8
all 685
imp 686 8
+ 194 22
v n23
= 688 689
v n28
= 50 691
imp 692 8
all 693
imp 694 8
imp 695 159
all 696
all 697
v n26
s 699
* 700 4
s 701
= 164 702
imp 703 8
all 704
imp 705 8
* 2 702
+ 707 44
= 12 708
imp 709 8
all 710
imp 711 8
imp 712 8
imp 706 713
imp 714 8
imp 715 8
imp 698 716
imp 717 8
imp 718 8
imp 119 719
imp 720 8
imp 721 8
all 722
imp 723 8
imp 724 8
all 725
imp 726 8
v n21
= 50 728
imp 729 8
all 730
imp 731 8
imp 732 159
all 733
all 734
* 89 4
s 736
= 202 737
imp 738 8
all 739
imp 740 8
* 2 737
+ 742 25
= 12 743
imp 744 8
all 745
imp 746 8
imp 747 8
imp 741 748
imp 749 8
imp 750 8
imp 735 751
imp 752 8
imp 753 8
imp 119 754
imp 755 8
imp 756 8
all 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 274
imp 763 8
imp 764 8
imp 727 765
imp 766 8
imp 767 8
imp 690 768
imp 769 8
imp 770 8
all 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 687 782
imp 783 8
imp 682 784
imp 785 8
= 342 299
imp 787 8
all 788
imp 789 8
imp 790 304
imp 790 8
imp 792 307
imp 793 8
imp 791 794
imp 795 8
imp 796 8
imp 786 797
imp 798 8
imp 799 8
all 800
imp 801 8
s 321
+ 803 2
= 804 318
imp 805 8
all 806
imp 807 8
imp 808 96
+ 318 2
= 810 321
imp 811 8
all 812
imp 813 8
+ 66 22
= 815 332
= 164 382
imp 817 8
all 818
imp 819 8
+ 387 44
= 12 821
imp 822 8
all 823
imp 824 8
imp 825 8
imp 820 826
imp 827 8
imp 828 8
imp 378 829
imp 830 8
imp 831 8
imp 119 832
imp 833 8
imp 834 8
all 835
imp 836 8
imp 837 8
all 838
imp 839 8
= 202 345
imp 841 8
all 842
imp 843 8
+ 350 25
= 12 845
imp 846 8
all 847
imp 848 8
imp 849 8
imp 844 850
imp 851 8
imp 852 8
imp 341 853
imp 854 8
imp 855 8
imp 119 856
imp 857 8
imp 858 8
all 859
imp 860 8
imp 861 8
all 862
imp 863 8
imp 864 274
imp 865 8
imp 866 8
imp 840 867
imp 868 8
imp 869 8
imp 816 870
imp 871 8
imp 872 8
all 873
imp 874 8
imp 875 8
all 876
imp 877 8
imp 878 8
all 879
imp 880 8
imp 881 8
all 882
imp 883 8
imp 814 884
imp 885 8
imp 809 886
imp 887 8
imp 888 433
imp 889 8
imp 890 8
imp 802 891
imp 892 8
imp 893 8
all 894
imp 895 8
imp 896 8
all 897
imp 898 8
* 163 379
s 900
= 43 901
imp 902 8
all 903
imp 904 8
* 2 901
+ 906 4
= 88 907
imp 908 8
all 909
imp 910 8
imp 911 8
imp 905 912
imp 913 8
imp 914 462
imp 915 8
imp 916 8
imp 899 917
imp 918 8
imp 919 8
all 920
imp 921 8
imp 922 8
all 923
imp 924 8
imp 925 493
imp 926 8
imp 927 8
imp 65 928
imp 929 8
imp 930 8
all 931
imp 932 8
imp 933 8
all 934
imp 935 8
imp 675 936
all 937
imp 938 8
imp 671 939
imp 940 8
imp 941 8
imp 21 942
imp 943 8
imp 944 8
all 945
imp 946 8
imp 947 8
all 948
imp 949 8
imp 950 493
imp 951 8
imp 952 8
imp 65 953
imp 954 8
imp 955 8
all 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 655 961
all 962
imp 963 8
imp 651 964
imp 965 8
imp 966 8
imp 21 967
imp 968 8
imp 969 8
all 970
imp 971 8
imp 972 8
all 973
imp 974 8
= 43 318
imp 976 8
all 977
imp 978 8
= 677 91
imp 980 8
all 981
imp 982 8
imp 983 96
= 98 371
imp 985 8
all 986
imp 987 8
= 103 689
imp 727 277
imp 990 8
imp 991 8
imp 989 992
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
imp 988 1006
imp 1007 8
imp 984 1008
imp 1009 8
imp 1010 312
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 436
imp 1016 8
imp 1017 8
all 1018
imp 1019 8
imp 1020 8
all 1021
imp 1022 8
* 67 379
s 1024
= 43 1025
imp 1026 8
all 1027
imp 1028 8
* 2 1025
+ 1030 4
= 88 1031
imp 1032 8
all 1033
imp 1034 8
imp 1035 8
imp 1029 1036
imp 1037 8
imp 1038 462
imp 1039 8
imp 1040 8
imp 1023 1041
imp 1042 8
imp 1043 8
all 1044
imp 1045 8
imp 1046 8
all 1047
imp 1048 8
imp 1049 493
imp 1050 8
imp 1051 8
imp 65 1052
imp 1053 8
imp 1054 8
all 1055
imp 1056 8
imp 1057 8
all 1058
imp 1059 8
imp 87 1060
all 1061
imp 1062 8
imp 82 1063
imp 1064 8
imp 1065 8
imp 21 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
imp 1074 493
imp 1075 8
imp 1076 8
imp 65 1077
imp 1078 8
imp 1079 8
all 1080
imp 1081 8
imp 1082 8
all 1083
imp 1084 8
imp 979 1085
all 1086
imp 1087 8
imp 255 1088
imp 1089 8
imp 1090 8
imp 21 1091
imp 1092 8
imp 1093 8
all 1094
imp 1095 8
imp 1096 8
all 1097
imp 1098 8
= 4 2
imp 1099 1100
imp 975 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
= 25 299
imp 1110 8
all 1111
imp 1112 8
imp 1113 8
= 164 242
imp 1115 8
all 1116
imp 1117 8
+ 247 44
= 12 1119
imp 1120 8
all 1121
imp 1122 8
imp 1123 8
imp 1118 1124
imp 1125 8
imp 675 504
all 1127
imp 1128 8
imp 671 1129
imp 1130 8
imp 1131 8
imp 21 1132
imp 1133 8
imp 1134 8
all 1135
imp 1136 8
imp 1137 8
all 1138
imp 1139 8
imp 1140 493
imp 1141 8
imp 1142 8
imp 65 1143
imp 1144 8
imp 1145 8
all 1146
imp 1147 8
imp 1148 8
all 1149
imp 1150 8
imp 979 1151
all 1152
imp 1153 8
imp 1126 1154
imp 1155 8
imp 1156 8
imp 21 1157
imp 1158 8
imp 1159 8
all 1160
imp 1161 8
imp 1162 8
all 1163
imp 1164 8
= 202 242
imp 1166 8
all 1167
imp 1168 8
+ 247 25
= 12 1170
imp 1171 8
all 1172
imp 1173 8
imp 1174 8
imp 1169 1175
imp 1176 8
imp 675 589
all 1178
imp 1179 8
imp 671 1180
imp 1181 8
imp 1182 8
imp 21 1183
imp 1184 8
imp 1185 8
all 1186
imp 1187 8
imp 1188 8
all 1189
imp 1190 8
imp 1191 493
imp 1192 8
imp 1193 8
imp 65 1194
imp 1195 8
imp 1196 8
all 1197
imp 1198 8
imp 1199 8
all 1200
imp 1201 8
imp 979 1202
all 1203
imp 1204 8
imp 1177 1205
imp 1206 8
imp 1207 8
imp 21 1208
imp 1209 8
imp 1210 8
all 1211
imp 1212 8
imp 1213 8
all 1214
imp 1215 8
* 163 321
s 1217
= 50 1218
imp 1219 8
all 1220
imp 1221 8
* 2 1218
+ 1223 12
= 342 1224
imp 1225 8
all 1226
imp 1227 8
imp 1228 8
imp 1222 1229
imp 1230 8
+ 656 2
= 1232 44
imp 1233 8
all 1234
imp 1235 8
imp 1236 96
+ 44 2
= 1238 83
imp 1239 8
all 1240
imp 1241 8
+ 91 22
= 1243 203
= 50 88
imp 1245 8
all 1246
imp 1247 8
imp 1248 159
all 1249
all 1250
s 445
* 1252 4
s 1253
= 164 1254
imp 1255 8
all 1256
imp 1257 8
* 2 1254
+ 1259 44
= 12 1260
imp 1261 8
all 1262
imp 1263 8
imp 1264 8
imp 1258 1265
imp 1266 8
imp 1267 8
imp 1251 1268
imp 1269 8
imp 1270 8
imp 119 1271
imp 1272 8
imp 1273 8
all 1274
imp 1275 8
imp 1276 8
all 1277
imp 1278 8
= 50 342
imp 1280 8
all 1281
imp 1282 8
imp 1283 159
all 1284
all 1285
= 202 658
imp 1287 8
all 1288
imp 1289 8
+ 663 25
= 12 1291
imp 1292 8
all 1293
imp 1294 8
imp 1295 8
imp 1290 1296
imp 1297 8
imp 1298 8
imp 1286 1299
imp 1300 8
imp 1301 8
imp 119 1302
imp 1303 8
imp 1304 8
all 1305
imp 1306 8
imp 1307 8
all 1308
imp 1309 8
imp 1310 274
imp 1311 8
imp 1312 8
imp 1279 1313
imp 1314 8
imp 1315 8
imp 1244 1316
imp 1317 8
imp 1318 8
all 1319
imp 1320 8
imp 1321 8
all 1322
imp 1323 8
imp 1324 8
all 1325
imp 1326 8
imp 1327 8
all 1328
imp 1329 8
imp 1242 1330
imp 1331 8
imp 1237 1332
imp 1333 8
imp 1334 462
imp 1335 8
imp 1336 8
imp 1231 1337
imp 1338 8
imp 1339 8
all 1340
imp 1341 8
imp 1342 8
all 1343
imp 1344 8
imp 1345 493
imp 1346 8
imp 1347 8
imp 65 1348
imp 1349 8
imp 1350 8
all 1351
imp 1352 8
imp 1353 8
all 1354
imp 1355 8
imp 979 1356
all 1357
imp 1358 8
imp 255 1359
imp 1360 8
imp 1361 8
imp 21 1362
imp 1363 8
imp 1364 8
all 1365
imp 1366 8
imp 1367 8
all 1368
imp 1369 8
+ 4 2
= 12 1371
imp 1370 1372
imp 1216 1373
imp 1165 1374
imp 1114 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 792 304
imp 790 307
imp 1384 8
imp 1383 1385
imp 1386 8
imp 1387 8
imp 786 1388
imp 1389 8
imp 1390 8
all 1391
imp 1392 8
imp 1393 891
imp 1394 8
imp 1395 8
all 1396
imp 1397 8
imp 1398 8
all 1399
imp 1400 8
imp 1401 917
imp 1402 8
imp 1403 8
all 1404
imp 1405 8
imp 1406 8
all 1407
imp 1408 8
imp 1409 493
imp 1410 8
imp 1411 8
imp 65 1412
imp 1413 8
imp 1414 8
all 1415
imp 1416 8
imp 1417 8
all 1418
imp 1419 8
imp 675 1420
all 1421
imp 1422 8
imp 671 1423
imp 1424 8
imp 1425 8
imp 21 1426
imp 1427 8
imp 1428 8
all 1429
imp 1430 8
imp 1431 8
all 1432
imp 1433 8
imp 1434 493
imp 1435 8
imp 1436 8
imp 65 1437
imp 1438 8
imp 1439 8
all 1440
imp 1441 8
imp 1442 8
all 1443
imp 1444 8
imp 655 1445
all 1446
imp 1447 8
imp 651 1448
imp 1449 8
imp 1450 8
imp 21 1451
imp 1452 8
imp 1453 8
all 1454
imp 1455 8
imp 1456 8
all 1457
imp 1458 8
imp 1010 557
imp 1460 8
imp 1461 8
all 1462
imp 1463 8
imp 1464 436
imp 1465 8
imp 1466 8
all 1467
imp 1468 8
imp 1469 8
all 1470
imp 1471 8
imp 1472 1041
imp 1473 8
imp 1474 8
all 1475
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1480 493
imp 1481 8
imp 1482 8
imp 65 1483
imp 1484 8
imp 1485 8
all 1486
imp 1487 8
imp 1488 8
all 1489
imp 1490 8
imp 87 1491
all 1492
imp 1493 8
imp 82 1494
imp 1495 8
imp 1496 8
imp 21 1497
imp 1498 8
imp 1499 8
all 1500
imp 1501 8
imp 1502 8
all 1503
imp 1504 8
imp 1505 493
imp 1506 8
imp 1507 8
imp 65 1508
imp 1509 8
imp 1510 8
all 1511
imp 1512 8
imp 1513 8
all 1514
imp 1515 8
imp 979 1516
all 1517
imp 1518 8
imp 255 1519
imp 1520 8
imp 1521 8
imp 21 1522
imp 1523 8
imp 1524 8
all 1525
imp 1526 8
imp 1527 8
all 1528
imp 1529 8
imp 1530 1100
imp 1459 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
= 90 342
imp 1540 8
all 1541
imp 1542 8
imp 1543 96
= 683 88
imp 1545 8
all 1546
imp 1547 8
= 688 104
imp 193 765
imp 1550 8
imp 1551 8
imp 1549 1552
imp 1553 8
imp 1554 8
all 1555
imp 1556 8
imp 1557 8
all 1558
imp 1559 8
imp 1560 8
all 1561
imp 1562 8
imp 1563 8
all 1564
imp 1565 8
imp 1548 1566
imp 1567 8
imp 1544 1568
imp 1569 8
imp 1570 797
imp 1571 8
imp 1572 8
all 1573
imp 1574 8
imp 1575 891
imp 1576 8
imp 1577 8
all 1578
imp 1579 8
imp 1580 8
all 1581
imp 1582 8
* 163 445
s 1584
= 43 1585
imp 1586 8
all 1587
imp 1588 8
* 2 1585
+ 1590 4
= 379 1591
imp 1592 8
all 1593
imp 1594 8
imp 1595 8
imp 1589 1596
imp 1597 8
imp 1598 462
imp 1599 8
imp 1600 8
imp 1583 1601
imp 1602 8
imp 1603 8
all 1604
imp 1605 8
imp 1606 8
all 1607
imp 1608 8
imp 1609 493
imp 1610 8
imp 1611 8
imp 65 1612
imp 1613 8
imp 1614 8
all 1615
imp 1616 8
imp 1617 8
all 1618
imp 1619 8
imp 675 1620
all 1621
imp 1622 8
imp 671 1623
imp 1624 8
imp 1625 8
imp 21 1626
imp 1627 8
imp 1628 8
all 1629
imp 1630 8
imp 1631 8
all 1632
imp 1633 8
imp 1634 493
imp 1635 8
imp 1636 8
imp 65 1637
imp 1638 8
imp 1639 8
all 1640
imp 1641 8
imp 1642 8
all 1643
imp 1644 8
imp 979 1645
all 1646
imp 1647 8
imp 1126 1648
imp 1649 8
imp 1650 8
imp 21 1651
imp 1652 8
imp 1653 8
all 1654
imp 1655 8
imp 1656 8
all 1657
imp 1658 8
imp 1570 1388
imp 1660 8
imp 1661 8
all 1662
imp 1663 8
imp 1664 891
imp 1665 8
imp 1666 8
all 1667
imp 1668 8
imp 1669 8
all 1670
imp 1671 8
imp 1672 1601
imp 1673 8
imp 1674 8
all 1675
imp 1676 8
imp 1677 8
all 1678
imp 1679 8
imp 1680 493
imp 1681 8
imp 1682 8
imp 65 1683
imp 1684 8
imp 1685 8
all 1686
imp 1687 8
imp 1688 8
all 1689
imp 1690 8
imp 675 1691
all 1692
imp 1693 8
imp 671 1694
imp 1695 8
imp 1696 8
imp 21 1697
imp 1698 8
imp 1699 8
all 1700
imp 1701 8
imp 1702 8
all 1703
imp 1704 8
imp 1705 493
imp 1706 8
imp 1707 8
imp 65 1708
imp 1709 8
imp 1710 8
all 1711
imp 1712 8
imp 1713 8
all 1714
imp 1715 8
imp 979 1716
all 1717
imp 1718 8
imp 1177 1719
imp 1720 8
imp 1721 8
imp 21 1722
imp 1723 8
imp 1724 8
all 1725
imp 1726 8
imp 1727 8
all 1728
imp 1729 8
imp 1730 1373
imp 1659 1731
imp 1114 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 1539 1739
imp 1382 1740
imp 1109 1741
imp 636 1742
imp 551 1743"
noncomputable def certificate : Peanis.Proof :=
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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n8
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
+ 83 22
v n22
= 103 104
s 1
+ 106 2
= 107 6
imp 108 8
all 109
imp 110 8
+ 13 1
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 111 117
imp 118 8
v n27
= 50 120
imp 121 8
all 122
imp 123 8
* 49 22
s 125
= 43 126
imp 127 8
all 128
imp 129 8
* 2 126
+ 131 4
= 25 132
imp 133 8
all 134
imp 135 8
imp 136 8
imp 130 137
imp 138 8
* 49 4
s 140
+ 141 2
s 49
* 143 22
s 144
= 142 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 140
= 25 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
imp 139 158
imp 124 159
all 160
all 161
s 44
+ 163 2
v n25
s 165
* 166 4
s 167
= 164 168
imp 169 8
all 170
imp 171 8
* 2 168
+ 173 44
= 12 174
imp 175 8
all 176
imp 177 8
imp 178 8
imp 172 179
imp 180 8
imp 181 8
imp 162 182
imp 183 8
imp 184 8
imp 119 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
v n16
= 50 194
imp 195 8
all 196
imp 197 8
imp 198 159
all 199
all 200
+ 26 2
v n14
s 203
* 204 4
s 205
= 202 206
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
imp 201 220
imp 221 8
imp 222 8
imp 119 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
= 50 91
imp 232 8
all 233
imp 234 8
imp 235 159
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 119 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 231 274
imp 275 8
imp 276 8
imp 193 277
imp 278 8
imp 279 8
imp 105 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n7
s 318
+ 319 2
v n12
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
v n15
+ 332 22
= 333 66
= 50 332
imp 335 8
all 336
imp 337 8
imp 338 159
all 339
all 340
v n13
s 342
* 343 4
s 344
= 164 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 44
= 12 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
imp 358 8
imp 341 359
imp 360 8
imp 361 8
imp 119 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 367 8
all 368
imp 369 8
v n20
= 50 371
imp 372 8
all 373
imp 374 8
imp 375 159
all 376
all 377
v n18
s 379
* 380 4
s 381
= 202 382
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
imp 378 396
imp 397 8
imp 398 8
imp 119 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 274
imp 408 8
imp 409 8
imp 370 410
imp 411 8
imp 412 8
imp 334 413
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
imp 331 427
imp 428 8
imp 326 429
imp 430 8
= 22 268
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 317 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
v n17
* 67 445
s 446
= 43 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 4
= 379 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
= 12 268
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
= 44 485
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
imp 65 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 87 504
all 505
imp 506 8
imp 82 507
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
imp 65 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 48 529
all 530
imp 531 8
imp 41 532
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
imp 543 8
all 544
imp 545 8
all 546
all 547
all 548
all 549
all 550
imp 551 551
imp 306 304
imp 303 307
imp 554 8
imp 553 555
imp 556 8
imp 557 8
imp 298 558
imp 559 8
imp 560 8
all 561
imp 562 8
imp 563 436
imp 564 8
imp 565 8
all 566
imp 567 8
imp 568 8
all 569
imp 570 8
imp 571 465
imp 572 8
imp 573 8
all 574
imp 575 8
imp 576 8
all 577
imp 578 8
imp 579 493
imp 580 8
imp 581 8
imp 65 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 8
all 588
imp 589 8
imp 87 590
all 591
imp 592 8
imp 82 593
imp 594 8
imp 595 8
imp 21 596
imp 597 8
imp 598 8
all 599
imp 600 8
imp 601 8
all 602
imp 603 8
imp 604 493
imp 605 8
imp 606 8
imp 65 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 612 8
all 613
imp 614 8
imp 48 615
all 616
imp 617 8
imp 41 618
imp 619 8
imp 620 8
imp 21 621
imp 622 8
imp 623 8
all 624
imp 625 8
imp 626 8
all 627
imp 628 8
imp 629 8
all 630
imp 631 8
all 632
all 633
all 634
all 635
all 636
imp 637 637
* 163 4
s 639
= 202 640
imp 641 8
all 642
imp 643 8
* 2 640
+ 645 25
= 12 646
imp 647 8
all 648
imp 649 8
imp 650 8
imp 644 651
imp 652 8
= 43 239
imp 654 8
all 655
imp 656 8
s 83
* 658 4
s 659
= 24 660
imp 661 8
all 662
imp 663 8
* 2 660
+ 665 22
= 12 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 664 671
imp 672 8
= 43 321
imp 674 8
all 675
imp 676 8
s 371
+ 678 2
= 679 342
imp 680 8
all 681
imp 682 8
imp 683 96
+ 342 2
= 685 371
imp 686 8
all 687
imp 688 8
+ 194 22
v n23
= 690 691
v n28
= 50 693
imp 694 8
all 695
imp 696 8
imp 697 159
all 698
all 699
v n26
s 701
* 702 4
s 703
= 164 704
imp 705 8
all 706
imp 707 8
* 2 704
+ 709 44
= 12 710
imp 711 8
all 712
imp 713 8
imp 714 8
imp 708 715
imp 716 8
imp 717 8
imp 700 718
imp 719 8
imp 720 8
imp 119 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
v n21
= 50 730
imp 731 8
all 732
imp 733 8
imp 734 159
all 735
all 736
* 89 4
s 738
= 202 739
imp 740 8
all 741
imp 742 8
* 2 739
+ 744 25
= 12 745
imp 746 8
all 747
imp 748 8
imp 749 8
imp 743 750
imp 751 8
imp 752 8
imp 737 753
imp 754 8
imp 755 8
imp 119 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 274
imp 765 8
imp 766 8
imp 729 767
imp 768 8
imp 769 8
imp 692 770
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
imp 781 8
all 782
imp 783 8
imp 689 784
imp 785 8
imp 684 786
imp 787 8
= 342 299
imp 789 8
all 790
imp 791 8
imp 792 304
imp 792 8
imp 794 307
imp 795 8
imp 793 796
imp 797 8
imp 798 8
imp 788 799
imp 800 8
imp 801 8
all 802
imp 803 8
s 321
+ 805 2
= 806 318
imp 807 8
all 808
imp 809 8
imp 810 96
+ 318 2
= 812 321
imp 813 8
all 814
imp 815 8
+ 66 22
= 817 332
= 164 382
imp 819 8
all 820
imp 821 8
+ 387 44
= 12 823
imp 824 8
all 825
imp 826 8
imp 827 8
imp 822 828
imp 829 8
imp 830 8
imp 378 831
imp 832 8
imp 833 8
imp 119 834
imp 835 8
imp 836 8
all 837
imp 838 8
imp 839 8
all 840
imp 841 8
= 202 345
imp 843 8
all 844
imp 845 8
+ 350 25
= 12 847
imp 848 8
all 849
imp 850 8
imp 851 8
imp 846 852
imp 853 8
imp 854 8
imp 341 855
imp 856 8
imp 857 8
imp 119 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 274
imp 867 8
imp 868 8
imp 842 869
imp 870 8
imp 871 8
imp 818 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 877 8
all 878
imp 879 8
imp 880 8
all 881
imp 882 8
imp 883 8
all 884
imp 885 8
imp 816 886
imp 887 8
imp 811 888
imp 889 8
imp 890 433
imp 891 8
imp 892 8
imp 804 893
imp 894 8
imp 895 8
all 896
imp 897 8
imp 898 8
all 899
imp 900 8
* 163 379
s 902
= 43 903
imp 904 8
all 905
imp 906 8
* 2 903
+ 908 4
= 88 909
imp 910 8
all 911
imp 912 8
imp 913 8
imp 907 914
imp 915 8
imp 916 462
imp 917 8
imp 918 8
imp 901 919
imp 920 8
imp 921 8
all 922
imp 923 8
imp 924 8
all 925
imp 926 8
imp 927 493
imp 928 8
imp 929 8
imp 65 930
imp 931 8
imp 932 8
all 933
imp 934 8
imp 935 8
all 936
imp 937 8
imp 677 938
all 939
imp 940 8
imp 673 941
imp 942 8
imp 943 8
imp 21 944
imp 945 8
imp 946 8
all 947
imp 948 8
imp 949 8
all 950
imp 951 8
imp 952 493
imp 953 8
imp 954 8
imp 65 955
imp 956 8
imp 957 8
all 958
imp 959 8
imp 960 8
all 961
imp 962 8
imp 657 963
all 964
imp 965 8
imp 653 966
imp 967 8
imp 968 8
imp 21 969
imp 970 8
imp 971 8
all 972
imp 973 8
imp 974 8
all 975
imp 976 8
= 43 318
imp 978 8
all 979
imp 980 8
= 679 91
imp 982 8
all 983
imp 984 8
imp 985 96
= 98 371
imp 987 8
all 988
imp 989 8
= 103 691
imp 729 277
imp 992 8
imp 993 8
imp 991 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
all 1006
imp 1007 8
imp 990 1008
imp 1009 8
imp 986 1010
imp 1011 8
imp 1012 312
imp 1013 8
imp 1014 8
all 1015
imp 1016 8
imp 1017 436
imp 1018 8
imp 1019 8
all 1020
imp 1021 8
imp 1022 8
all 1023
imp 1024 8
* 67 379
s 1026
= 43 1027
imp 1028 8
all 1029
imp 1030 8
* 2 1027
+ 1032 4
= 88 1033
imp 1034 8
all 1035
imp 1036 8
imp 1037 8
imp 1031 1038
imp 1039 8
imp 1040 462
imp 1041 8
imp 1042 8
imp 1025 1043
imp 1044 8
imp 1045 8
all 1046
imp 1047 8
imp 1048 8
all 1049
imp 1050 8
imp 1051 493
imp 1052 8
imp 1053 8
imp 65 1054
imp 1055 8
imp 1056 8
all 1057
imp 1058 8
imp 1059 8
all 1060
imp 1061 8
imp 87 1062
all 1063
imp 1064 8
imp 82 1065
imp 1066 8
imp 1067 8
imp 21 1068
imp 1069 8
imp 1070 8
all 1071
imp 1072 8
imp 1073 8
all 1074
imp 1075 8
imp 1076 493
imp 1077 8
imp 1078 8
imp 65 1079
imp 1080 8
imp 1081 8
all 1082
imp 1083 8
imp 1084 8
all 1085
imp 1086 8
imp 981 1087
all 1088
imp 1089 8
imp 255 1090
imp 1091 8
imp 1092 8
imp 21 1093
imp 1094 8
imp 1095 8
all 1096
imp 1097 8
imp 1098 8
all 1099
imp 1100 8
= 4 2
imp 1101 1102
imp 977 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
imp 1111 1111
= 25 299
imp 1113 8
all 1114
imp 1115 8
imp 1116 8
= 164 242
imp 1118 8
all 1119
imp 1120 8
+ 247 44
= 12 1122
imp 1123 8
all 1124
imp 1125 8
imp 1126 8
imp 1121 1127
imp 1128 8
imp 677 504
all 1130
imp 1131 8
imp 673 1132
imp 1133 8
imp 1134 8
imp 21 1135
imp 1136 8
imp 1137 8
all 1138
imp 1139 8
imp 1140 8
all 1141
imp 1142 8
imp 1143 493
imp 1144 8
imp 1145 8
imp 65 1146
imp 1147 8
imp 1148 8
all 1149
imp 1150 8
imp 1151 8
all 1152
imp 1153 8
imp 981 1154
all 1155
imp 1156 8
imp 1129 1157
imp 1158 8
imp 1159 8
imp 21 1160
imp 1161 8
imp 1162 8
all 1163
imp 1164 8
imp 1165 8
all 1166
imp 1167 8
= 202 242
imp 1169 8
all 1170
imp 1171 8
+ 247 25
= 12 1173
imp 1174 8
all 1175
imp 1176 8
imp 1177 8
imp 1172 1178
imp 1179 8
imp 677 590
all 1181
imp 1182 8
imp 673 1183
imp 1184 8
imp 1185 8
imp 21 1186
imp 1187 8
imp 1188 8
all 1189
imp 1190 8
imp 1191 8
all 1192
imp 1193 8
imp 1194 493
imp 1195 8
imp 1196 8
imp 65 1197
imp 1198 8
imp 1199 8
all 1200
imp 1201 8
imp 1202 8
all 1203
imp 1204 8
imp 981 1205
all 1206
imp 1207 8
imp 1180 1208
imp 1209 8
imp 1210 8
imp 21 1211
imp 1212 8
imp 1213 8
all 1214
imp 1215 8
imp 1216 8
all 1217
imp 1218 8
* 163 321
s 1220
= 50 1221
imp 1222 8
all 1223
imp 1224 8
* 2 1221
+ 1226 12
= 342 1227
imp 1228 8
all 1229
imp 1230 8
imp 1231 8
imp 1225 1232
imp 1233 8
+ 658 2
= 1235 44
imp 1236 8
all 1237
imp 1238 8
imp 1239 96
+ 44 2
= 1241 83
imp 1242 8
all 1243
imp 1244 8
+ 91 22
= 1246 203
= 50 88
imp 1248 8
all 1249
imp 1250 8
imp 1251 159
all 1252
all 1253
s 445
* 1255 4
s 1256
= 164 1257
imp 1258 8
all 1259
imp 1260 8
* 2 1257
+ 1262 44
= 12 1263
imp 1264 8
all 1265
imp 1266 8
imp 1267 8
imp 1261 1268
imp 1269 8
imp 1270 8
imp 1254 1271
imp 1272 8
imp 1273 8
imp 119 1274
imp 1275 8
imp 1276 8
all 1277
imp 1278 8
imp 1279 8
all 1280
imp 1281 8
= 50 342
imp 1283 8
all 1284
imp 1285 8
imp 1286 159
all 1287
all 1288
= 202 660
imp 1290 8
all 1291
imp 1292 8
+ 665 25
= 12 1294
imp 1295 8
all 1296
imp 1297 8
imp 1298 8
imp 1293 1299
imp 1300 8
imp 1301 8
imp 1289 1302
imp 1303 8
imp 1304 8
imp 119 1305
imp 1306 8
imp 1307 8
all 1308
imp 1309 8
imp 1310 8
all 1311
imp 1312 8
imp 1313 274
imp 1314 8
imp 1315 8
imp 1282 1316
imp 1317 8
imp 1318 8
imp 1247 1319
imp 1320 8
imp 1321 8
all 1322
imp 1323 8
imp 1324 8
all 1325
imp 1326 8
imp 1327 8
all 1328
imp 1329 8
imp 1330 8
all 1331
imp 1332 8
imp 1245 1333
imp 1334 8
imp 1240 1335
imp 1336 8
imp 1337 462
imp 1338 8
imp 1339 8
imp 1234 1340
imp 1341 8
imp 1342 8
all 1343
imp 1344 8
imp 1345 8
all 1346
imp 1347 8
imp 1348 493
imp 1349 8
imp 1350 8
imp 65 1351
imp 1352 8
imp 1353 8
all 1354
imp 1355 8
imp 1356 8
all 1357
imp 1358 8
imp 981 1359
all 1360
imp 1361 8
imp 255 1362
imp 1363 8
imp 1364 8
imp 21 1365
imp 1366 8
imp 1367 8
all 1368
imp 1369 8
imp 1370 8
all 1371
imp 1372 8
+ 4 2
= 12 1374
imp 1373 1375
imp 1219 1376
imp 1168 1377
imp 1117 1378
all 1379
all 1380
all 1381
all 1382
all 1383
all 1384
imp 1385 1385
imp 794 304
imp 792 307
imp 1388 8
imp 1387 1389
imp 1390 8
imp 1391 8
imp 788 1392
imp 1393 8
imp 1394 8
all 1395
imp 1396 8
imp 1397 893
imp 1398 8
imp 1399 8
all 1400
imp 1401 8
imp 1402 8
all 1403
imp 1404 8
imp 1405 919
imp 1406 8
imp 1407 8
all 1408
imp 1409 8
imp 1410 8
all 1411
imp 1412 8
imp 1413 493
imp 1414 8
imp 1415 8
imp 65 1416
imp 1417 8
imp 1418 8
all 1419
imp 1420 8
imp 1421 8
all 1422
imp 1423 8
imp 677 1424
all 1425
imp 1426 8
imp 673 1427
imp 1428 8
imp 1429 8
imp 21 1430
imp 1431 8
imp 1432 8
all 1433
imp 1434 8
imp 1435 8
all 1436
imp 1437 8
imp 1438 493
imp 1439 8
imp 1440 8
imp 65 1441
imp 1442 8
imp 1443 8
all 1444
imp 1445 8
imp 1446 8
all 1447
imp 1448 8
imp 657 1449
all 1450
imp 1451 8
imp 653 1452
imp 1453 8
imp 1454 8
imp 21 1455
imp 1456 8
imp 1457 8
all 1458
imp 1459 8
imp 1460 8
all 1461
imp 1462 8
imp 1012 558
imp 1464 8
imp 1465 8
all 1466
imp 1467 8
imp 1468 436
imp 1469 8
imp 1470 8
all 1471
imp 1472 8
imp 1473 8
all 1474
imp 1475 8
imp 1476 1043
imp 1477 8
imp 1478 8
all 1479
imp 1480 8
imp 1481 8
all 1482
imp 1483 8
imp 1484 493
imp 1485 8
imp 1486 8
imp 65 1487
imp 1488 8
imp 1489 8
all 1490
imp 1491 8
imp 1492 8
all 1493
imp 1494 8
imp 87 1495
all 1496
imp 1497 8
imp 82 1498
imp 1499 8
imp 1500 8
imp 21 1501
imp 1502 8
imp 1503 8
all 1504
imp 1505 8
imp 1506 8
all 1507
imp 1508 8
imp 1509 493
imp 1510 8
imp 1511 8
imp 65 1512
imp 1513 8
imp 1514 8
all 1515
imp 1516 8
imp 1517 8
all 1518
imp 1519 8
imp 981 1520
all 1521
imp 1522 8
imp 255 1523
imp 1524 8
imp 1525 8
imp 21 1526
imp 1527 8
imp 1528 8
all 1529
imp 1530 8
imp 1531 8
all 1532
imp 1533 8
imp 1534 1102
imp 1463 1535
all 1536
all 1537
all 1538
all 1539
all 1540
all 1541
all 1542
imp 1543 1543
* 319 4
s 1545
= 24 1546
imp 1547 8
all 1548
imp 1549 8
* 2 1546
+ 1551 22
= 12 1552
imp 1553 8
all 1554
imp 1555 8
imp 1556 8
imp 1550 1557
imp 1558 8
= 43 91
imp 1560 8
all 1561
imp 1562 8
* 805 4
s 1564
= 24 1565
imp 1566 8
all 1567
imp 1568 8
* 2 1565
+ 1570 22
= 12 1571
imp 1572 8
all 1573
imp 1574 8
imp 1575 8
imp 1569 1576
imp 1577 8
= 43 342
imp 1579 8
all 1580
imp 1581 8
imp 1582 1062
all 1583
imp 1584 8
imp 1578 1585
imp 1586 8
imp 1587 8
imp 21 1588
imp 1589 8
imp 1590 8
all 1591
imp 1592 8
imp 1593 8
all 1594
imp 1595 8
imp 1596 493
imp 1597 8
imp 1598 8
imp 65 1599
imp 1600 8
imp 1601 8
all 1602
imp 1603 8
imp 1604 8
all 1605
imp 1606 8
imp 1563 1607
all 1608
imp 1609 8
imp 1559 1610
imp 1611 8
imp 1612 8
imp 21 1613
imp 1614 8
imp 1615 8
all 1616
imp 1617 8
imp 1618 8
all 1619
imp 1620 8
imp 1621 8
all 1622
= 24 345
imp 1624 8
all 1625
imp 1626 8
+ 350 22
= 12 1628
imp 1629 8
all 1630
imp 1631 8
imp 1632 8
imp 1627 1633
imp 1634 8
= 43 203
imp 1636 8
all 1637
imp 1638 8
s 730
+ 1640 2
= 1641 91
imp 1642 8
all 1643
imp 1644 8
imp 1645 96
= 98 730
imp 1647 8
all 1648
imp 1649 8
v n24
= 103 1651
v n29
= 50 1653
imp 1654 8
all 1655
imp 1656 8
imp 1657 159
all 1658
all 1659
s 120
* 1661 4
s 1662
= 164 1663
imp 1664 8
all 1665
imp 1666 8
* 2 1663
+ 1668 44
= 12 1669
imp 1670 8
all 1671
imp 1672 8
imp 1673 8
imp 1667 1674
imp 1675 8
imp 1676 8
imp 1660 1677
imp 1678 8
imp 1679 8
imp 119 1680
imp 1681 8
imp 1682 8
all 1683
imp 1684 8
imp 1685 8
all 1686
imp 1687 8
imp 1688 277
imp 1689 8
imp 1690 8
imp 1652 1691
imp 1692 8
imp 1693 8
all 1694
imp 1695 8
imp 1696 8
all 1697
imp 1698 8
imp 1699 8
all 1700
imp 1701 8
imp 1702 8
all 1703
imp 1704 8
imp 1650 1705
imp 1706 8
imp 1646 1707
imp 1708 8
imp 1709 312
imp 1710 8
imp 1711 8
all 1712
imp 1713 8
imp 1714 436
imp 1715 8
imp 1716 8
all 1717
imp 1718 8
imp 1719 8
all 1720
imp 1721 8
* 67 88
s 1723
= 43 1724
imp 1725 8
all 1726
imp 1727 8
* 2 1724
+ 1729 4
= 371 1730
imp 1731 8
all 1732
imp 1733 8
imp 1734 8
imp 1728 1735
imp 1736 8
imp 1737 462
imp 1738 8
imp 1739 8
imp 1722 1740
imp 1741 8
imp 1742 8
all 1743
imp 1744 8
imp 1745 8
all 1746
imp 1747 8
imp 1748 493
imp 1749 8
imp 1750 8
imp 65 1751
imp 1752 8
imp 1753 8
all 1754
imp 1755 8
imp 1756 8
all 1757
imp 1758 8
imp 1639 1759
all 1760
imp 1761 8
imp 1635 1762
imp 1763 8
imp 1764 8
imp 21 1765
imp 1766 8
imp 1767 8
all 1768
imp 1769 8
imp 1770 8
all 1771
imp 1772 8
imp 1773 493
imp 1774 8
imp 1775 8
imp 65 1776
imp 1777 8
imp 1778 8
all 1779
imp 1780 8
imp 1781 8
all 1782
imp 1783 8
imp 48 1784
all 1785
imp 1786 8
imp 41 1787
imp 1788 8
imp 1789 8
imp 21 1790
imp 1791 8
imp 1792 8
all 1793
imp 1794 8
imp 1795 8
all 1796
imp 1797 8
imp 1798 8
all 1799
imp 1800 8
s 104
+ 1802 2
= 1803 91
imp 1804 8
all 1805
imp 1806 8
imp 1807 96
= 98 104
imp 1809 8
all 1810
imp 1811 8
= 103 165
v n30
= 50 1814
imp 1815 8
all 1816
imp 1817 8
imp 1818 159
all 1819
all 1820
s 693
* 1822 4
s 1823
= 164 1824
imp 1825 8
all 1826
imp 1827 8
* 2 1824
+ 1829 44
= 12 1830
imp 1831 8
all 1832
imp 1833 8
imp 1834 8
imp 1828 1835
imp 1836 8
imp 1837 8
imp 1821 1838
imp 1839 8
imp 1840 8
imp 119 1841
imp 1842 8
imp 1843 8
all 1844
imp 1845 8
imp 1846 8
all 1847
imp 1848 8
imp 1849 277
imp 1850 8
imp 1851 8
imp 1813 1852
imp 1853 8
imp 1854 8
all 1855
imp 1856 8
imp 1857 8
all 1858
imp 1859 8
imp 1860 8
all 1861
imp 1862 8
imp 1863 8
all 1864
imp 1865 8
imp 1812 1866
imp 1867 8
imp 1808 1868
imp 1869 8
imp 1870 312
imp 1871 8
imp 1872 8
all 1873
imp 1874 8
imp 1875 436
imp 1876 8
imp 1877 8
all 1878
imp 1879 8
imp 1880 8
all 1881
imp 1882 8
* 67 371
s 1884
= 43 1885
imp 1886 8
all 1887
imp 1888 8
* 2 1885
+ 1890 4
= 730 1891
imp 1892 8
all 1893
imp 1894 8
imp 1895 8
imp 1889 1896
imp 1897 8
imp 1898 462
imp 1899 8
imp 1900 8
imp 1883 1901
imp 1902 8
imp 1903 8
all 1904
imp 1905 8
imp 1906 8
all 1907
imp 1908 8
imp 1909 493
imp 1910 8
imp 1911 8
imp 65 1912
imp 1913 8
imp 1914 8
all 1915
imp 1916 8
imp 1917 8
all 1918
imp 1919 8
imp 87 1920
all 1921
imp 1922 8
imp 82 1923
imp 1924 8
imp 1925 8
imp 21 1926
imp 1927 8
imp 1928 8
all 1929
imp 1930 8
imp 1931 8
all 1932
imp 1933 8
imp 1934 493
imp 1935 8
imp 1936 8
imp 65 1937
imp 1938 8
imp 1939 8
all 1940
imp 1941 8
imp 1942 8
all 1943
imp 1944 8
imp 48 1945
all 1946
imp 1947 8
imp 41 1948
imp 1949 8
imp 1950 8
imp 21 1951
imp 1952 8
imp 1953 8
all 1954
imp 1955 8
imp 1956 8
all 1957
imp 1958 8
imp 1959 8
all 1960
imp 1961 8
all 1962
* 67 730
s 1964
= 43 1965
imp 1966 8
all 1967
imp 1968 8
* 2 1965
+ 1970 4
= 104 1971
imp 1972 8
all 1973
imp 1974 8
imp 1975 8
imp 1969 1976
imp 1977 8
imp 1978 462
imp 1979 8
imp 1980 8
imp 444 1981
imp 1982 8
imp 1983 8
all 1984
imp 1985 8
imp 1986 8
all 1987
imp 1988 8
imp 1989 493
imp 1990 8
imp 1991 8
imp 65 1992
imp 1993 8
imp 1994 8
all 1995
imp 1996 8
imp 1997 8
all 1998
imp 1999 8
imp 87 2000
all 2001
imp 2002 8
imp 82 2003
imp 2004 8
imp 2005 8
imp 21 2006
imp 2007 8
imp 2008 8
all 2009
imp 2010 8
imp 2011 8
all 2012
imp 2013 8
imp 2014 493
imp 2015 8
imp 2016 8
imp 65 2017
imp 2018 8
imp 2019 8
all 2020
imp 2021 8
imp 2022 8
all 2023
imp 2024 8
imp 48 2025
all 2026
imp 2027 8
imp 41 2028
imp 2029 8
imp 2030 8
imp 21 2031
imp 2032 8
imp 2033 8
all 2034
imp 2035 8
imp 2036 8
all 2037
imp 2038 8
imp 2039 8
all 2040
imp 2041 8
all 2042
all 2043
= 691 453
imp 2045 8
all 2046
imp 2047 8
imp 2048 8
imp 451 2049
imp 2050 8
imp 2051 462
imp 2052 8
imp 2053 8
imp 444 2054
imp 2055 8
imp 2056 8
all 2057
imp 2058 8
imp 2059 8
all 2060
imp 2061 8
imp 2062 493
imp 2063 8
imp 2064 8
imp 65 2065
imp 2066 8
imp 2067 8
all 2068
imp 2069 8
imp 2070 8
all 2071
imp 2072 8
imp 87 2073
all 2074
imp 2075 8
imp 82 2076
imp 2077 8
imp 2078 8
imp 21 2079
imp 2080 8
imp 2081 8
all 2082
imp 2083 8
imp 2084 8
all 2085
imp 2086 8
imp 2087 493
imp 2088 8
imp 2089 8
imp 65 2090
imp 2091 8
imp 2092 8
all 2093
imp 2094 8
imp 2095 8
all 2096
imp 2097 8
imp 48 2098
all 2099
imp 2100 8
imp 41 2101
imp 2102 8
imp 2103 8
imp 21 2104
imp 2105 8
imp 2106 8
all 2107
imp 2108 8
imp 2109 8
all 2110
imp 2111 8
imp 2112 8
all 2113
imp 2114 8
all 2115
all 2116
all 2117
hyp
mp 551 2119 2119
spec 550 44 2120
spec 2118 25 2121
spec 2044 22 2122
spec 1963 22 2123
spec 1801 22 2124
= 22 474
s 91
* 2127 4
s 2128
= 24 2129
imp 2130 8
all 2131
imp 2132 8
* 2 2129
+ 2134 22
= 12 2135
imp 2136 8
all 2137
imp 2138 8
imp 2139 8
imp 2133 2140
imp 2141 8
v n9
= 43 2143
imp 2144 8
all 2145
imp 2146 8
imp 1709 558
imp 2148 8
imp 2149 8
all 2150
imp 2151 8
imp 2152 436
imp 2153 8
imp 2154 8
all 2155
imp 2156 8
imp 2157 8
all 2158
imp 2159 8
imp 2160 1740
imp 2161 8
imp 2162 8
all 2163
imp 2164 8
imp 2165 8
all 2166
imp 2167 8
imp 2168 493
imp 2169 8
imp 2170 8
imp 65 2171
imp 2172 8
imp 2173 8
all 2174
imp 2175 8
imp 2176 8
all 2177
imp 2178 8
imp 1639 2179
all 2180
imp 2181 8
imp 1635 2182
imp 2183 8
imp 2184 8
imp 21 2185
imp 2186 8
imp 2187 8
all 2188
imp 2189 8
imp 2190 8
all 2191
imp 2192 8
imp 2193 493
imp 2194 8
imp 2195 8
imp 65 2196
imp 2197 8
imp 2198 8
all 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2147 2204
all 2205
imp 2206 8
imp 2142 2207
imp 2208 8
imp 2209 8
imp 21 2210
imp 2211 8
imp 2212 8
all 2213
imp 2214 8
imp 2215 8
all 2216
imp 2217 8
imp 2218 8
all 2219
= 24 206
imp 2221 8
all 2222
imp 2223 8
+ 211 22
= 12 2225
imp 2226 8
all 2227
imp 2228 8
imp 2229 8
imp 2224 2230
imp 2231 8
= 43 332
imp 2233 8
all 2234
imp 2235 8
imp 1870 558
imp 2237 8
imp 2238 8
all 2239
imp 2240 8
imp 2241 436
imp 2242 8
imp 2243 8
all 2244
imp 2245 8
imp 2246 8
all 2247
imp 2248 8
imp 2249 1901
imp 2250 8
imp 2251 8
all 2252
imp 2253 8
imp 2254 8
all 2255
imp 2256 8
imp 2257 493
imp 2258 8
imp 2259 8
imp 65 2260
imp 2261 8
imp 2262 8
all 2263
imp 2264 8
imp 2265 8
all 2266
imp 2267 8
imp 2236 2268
all 2269
imp 2270 8
imp 2232 2271
imp 2272 8
imp 2273 8
imp 21 2274
imp 2275 8
imp 2276 8
all 2277
imp 2278 8
imp 2279 8
all 2280
imp 2281 8
imp 2282 493
imp 2283 8
imp 2284 8
imp 65 2285
imp 2286 8
imp 2287 8
all 2288
imp 2289 8
imp 2290 8
all 2291
imp 2292 8
imp 48 2293
all 2294
imp 2295 8
imp 41 2296
imp 2297 8
imp 2298 8
imp 21 2299
imp 2300 8
imp 2301 8
all 2302
imp 2303 8
imp 2304 8
all 2305
imp 2306 8
imp 2307 8
all 2308
imp 2309 8
s 691
+ 2311 2
= 2312 91
imp 2313 8
all 2314
imp 2315 8
imp 2316 96
= 98 691
imp 2318 8
all 2319
imp 2320 8
= 103 701
v n31
= 50 2323
imp 2324 8
all 2325
imp 2326 8
imp 2327 159
all 2328
all 2329
s 1653
* 2331 4
s 2332
= 164 2333
imp 2334 8
all 2335
imp 2336 8
* 2 2333
+ 2338 44
= 12 2339
imp 2340 8
all 2341
imp 2342 8
imp 2343 8
imp 2337 2344
imp 2345 8
imp 2346 8
imp 2330 2347
imp 2348 8
imp 2349 8
imp 119 2350
imp 2351 8
imp 2352 8
all 2353
imp 2354 8
imp 2355 8
all 2356
imp 2357 8
imp 2358 277
imp 2359 8
imp 2360 8
imp 2322 2361
imp 2362 8
imp 2363 8
all 2364
imp 2365 8
imp 2366 8
all 2367
imp 2368 8
imp 2369 8
all 2370
imp 2371 8
imp 2372 8
all 2373
imp 2374 8
imp 2321 2375
imp 2376 8
imp 2317 2377
imp 2378 8
imp 2379 558
imp 2380 8
imp 2381 8
all 2382
imp 2383 8
imp 2384 436
imp 2385 8
imp 2386 8
all 2387
imp 2388 8
imp 2389 8
all 2390
imp 2391 8
imp 2392 1981
imp 2393 8
imp 2394 8
all 2395
imp 2396 8
imp 2397 8
all 2398
imp 2399 8
imp 2400 493
imp 2401 8
imp 2402 8
imp 65 2403
imp 2404 8
imp 2405 8
all 2406
imp 2407 8
imp 2408 8
all 2409
imp 2410 8
imp 87 2411
all 2412
imp 2413 8
imp 82 2414
imp 2415 8
imp 2416 8
imp 21 2417
imp 2418 8
imp 2419 8
all 2420
imp 2421 8
imp 2422 8
all 2423
imp 2424 8
imp 2425 493
imp 2426 8
imp 2427 8
imp 65 2428
imp 2429 8
imp 2430 8
all 2431
imp 2432 8
imp 2433 8
all 2434
imp 2435 8
imp 48 2436
all 2437
imp 2438 8
imp 41 2439
imp 2440 8
imp 2441 8
imp 21 2442
imp 2443 8
imp 2444 8
all 2445
imp 2446 8
imp 2447 8
all 2448
imp 2449 8
imp 2450 8
all 2451
imp 2452 8
all 2453
* 67 104
s 2455
= 43 2456
imp 2457 8
all 2458
imp 2459 8
* 2 2456
+ 2461 4
= 691 2462
imp 2463 8
all 2464
imp 2465 8
imp 2466 8
imp 2460 2467
imp 2468 8
imp 2469 462
imp 2470 8
imp 2471 8
imp 571 2472
imp 2473 8
imp 2474 8
all 2475
imp 2476 8
imp 2477 8
all 2478
imp 2479 8
imp 2480 493
imp 2481 8
imp 2482 8
imp 65 2483
imp 2484 8
imp 2485 8
all 2486
imp 2487 8
imp 2488 8
all 2489
imp 2490 8
imp 87 2491
all 2492
imp 2493 8
imp 82 2494
imp 2495 8
imp 2496 8
imp 21 2497
imp 2498 8
imp 2499 8
all 2500
imp 2501 8
imp 2502 8
all 2503
imp 2504 8
imp 2505 493
imp 2506 8
imp 2507 8
imp 65 2508
imp 2509 8
imp 2510 8
all 2511
imp 2512 8
imp 2513 8
all 2514
imp 2515 8
imp 48 2516
all 2517
imp 2518 8
imp 41 2519
imp 2520 8
imp 2521 8
imp 21 2522
imp 2523 8
imp 2524 8
all 2525
imp 2526 8
imp 2527 8
all 2528
imp 2529 8
imp 2530 8
all 2531
imp 2532 8
all 2533
all 2534
= 1651 453
imp 2536 8
all 2537
imp 2538 8
imp 2539 8
imp 451 2540
imp 2541 8
imp 2542 462
imp 2543 8
imp 2544 8
imp 571 2545
imp 2546 8
imp 2547 8
all 2548
imp 2549 8
imp 2550 8
all 2551
imp 2552 8
imp 2553 493
imp 2554 8
imp 2555 8
imp 65 2556
imp 2557 8
imp 2558 8
all 2559
imp 2560 8
imp 2561 8
all 2562
imp 2563 8
imp 87 2564
all 2565
imp 2566 8
imp 82 2567
imp 2568 8
imp 2569 8
imp 21 2570
imp 2571 8
imp 2572 8
all 2573
imp 2574 8
imp 2575 8
all 2576
imp 2577 8
imp 2578 493
imp 2579 8
imp 2580 8
imp 65 2581
imp 2582 8
imp 2583 8
all 2584
imp 2585 8
imp 2586 8
all 2587
imp 2588 8
imp 48 2589
all 2590
imp 2591 8
imp 41 2592
imp 2593 8
imp 2594 8
imp 21 2595
imp 2596 8
imp 2597 8
all 2598
imp 2599 8
imp 2600 8
all 2601
imp 2602 8
imp 2603 8
all 2604
imp 2605 8
all 2606
all 2607
all 2608
mp 637 2119 2119
spec 636 239 2610
spec 2609 44 2611
spec 2535 25 2612
spec 2454 25 2613
spec 2310 25 2614
+ 22 12
= 25 2616
= 44 2
+ 2 12
+ 2 22
+ 25 22
= 2620 2621
= 2 4
= 2 25
+ 240 2
= 2625 2129
imp 2626 8
all 2627
imp 2628 8
+ 2134 239
= 12 2630
imp 2631 8
all 2632
imp 2633 8
imp 2634 8
imp 2629 2635
imp 2636 8
= 1641 342
imp 2638 8
all 2639
imp 2640 8
imp 2641 96
= 685 730
imp 2643 8
all 2644
imp 2645 8
= 690 1651
imp 1688 767
imp 2648 8
imp 2649 8
imp 2647 2650
imp 2651 8
imp 2652 8
all 2653
imp 2654 8
imp 2655 8
all 2656
imp 2657 8
imp 2658 8
all 2659
imp 2660 8
imp 2661 8
all 2662
imp 2663 8
imp 2646 2664
imp 2665 8
imp 2642 2666
imp 2667 8
imp 2668 1392
imp 2669 8
imp 2670 8
all 2671
imp 2672 8
imp 2673 893
imp 2674 8
imp 2675 8
all 2676
imp 2677 8
imp 2678 8
all 2679
imp 2680 8
* 163 88
s 2682
= 43 2683
imp 2684 8
all 2685
imp 2686 8
* 2 2683
+ 2688 4
= 371 2689
imp 2690 8
all 2691
imp 2692 8
imp 2693 8
imp 2687 2694
imp 2695 8
imp 2696 462
imp 2697 8
imp 2698 8
imp 2681 2699
imp 2700 8
imp 2701 8
all 2702
imp 2703 8
imp 2704 8
all 2705
imp 2706 8
imp 2707 493
imp 2708 8
imp 2709 8
imp 65 2710
imp 2711 8
imp 2712 8
all 2713
imp 2714 8
imp 2715 8
all 2716
imp 2717 8
imp 1639 2718
all 2719
imp 2720 8
imp 1635 2721
imp 2722 8
imp 2723 8
imp 21 2724
imp 2725 8
imp 2726 8
all 2727
imp 2728 8
imp 2729 8
all 2730
imp 2731 8
imp 2732 493
imp 2733 8
imp 2734 8
imp 65 2735
imp 2736 8
imp 2737 8
all 2738
imp 2739 8
imp 2740 8
all 2741
imp 2742 8
imp 2147 2743
all 2744
imp 2745 8
imp 2637 2746
imp 2747 8
imp 2748 8
imp 21 2749
imp 2750 8
imp 2751 8
all 2752
imp 2753 8
imp 2754 8
all 2755
imp 2756 8
s 2143
* 2758 4
s 2759
= 320 2760
imp 2761 8
all 2762
imp 2763 8
* 2 2760
+ 2765 318
= 12 2766
imp 2767 8
all 2768
imp 2769 8
imp 2770 8
imp 2764 2771
imp 2772 8
= 43 66
imp 2774 8
all 2775
imp 2776 8
= 1803 342
imp 2778 8
all 2779
imp 2780 8
imp 2781 96
= 685 104
imp 2783 8
all 2784
imp 2785 8
= 690 165
imp 1849 767
imp 2788 8
imp 2789 8
imp 2787 2790
imp 2791 8
imp 2792 8
all 2793
imp 2794 8
imp 2795 8
all 2796
imp 2797 8
imp 2798 8
all 2799
imp 2800 8
imp 2801 8
all 2802
imp 2803 8
imp 2786 2804
imp 2805 8
imp 2782 2806
imp 2807 8
imp 2808 1392
imp 2809 8
imp 2810 8
all 2811
imp 2812 8
imp 2813 893
imp 2814 8
imp 2815 8
all 2816
imp 2817 8
imp 2818 8
all 2819
imp 2820 8
* 163 371
s 2822
= 43 2823
imp 2824 8
all 2825
imp 2826 8
* 2 2823
+ 2828 4
= 730 2829
imp 2830 8
all 2831
imp 2832 8
imp 2833 8
imp 2827 2834
imp 2835 8
imp 2836 462
imp 2837 8
imp 2838 8
imp 2821 2839
imp 2840 8
imp 2841 8
all 2842
imp 2843 8
imp 2844 8
all 2845
imp 2846 8
imp 2847 493
imp 2848 8
imp 2849 8
imp 65 2850
imp 2851 8
imp 2852 8
all 2853
imp 2854 8
imp 2855 8
all 2856
imp 2857 8
imp 2236 2858
all 2859
imp 2860 8
imp 2232 2861
imp 2862 8
imp 2863 8
imp 21 2864
imp 2865 8
imp 2866 8
all 2867
imp 2868 8
imp 2869 8
all 2870
imp 2871 8
imp 2872 493
imp 2873 8
imp 2874 8
imp 65 2875
imp 2876 8
imp 2877 8
all 2878
imp 2879 8
imp 2880 8
all 2881
imp 2882 8
imp 2777 2883
all 2884
imp 2885 8
imp 2773 2886
imp 2887 8
imp 2888 8
imp 21 2889
imp 2890 8
imp 2891 8
all 2892
imp 2893 8
imp 2894 8
all 2895
imp 2896 8
= 24 2760
imp 2898 8
all 2899
imp 2900 8
+ 2765 22
= 12 2902
imp 2903 8
all 2904
imp 2905 8
imp 2906 8
imp 2901 2907
imp 2908 8
imp 2777 2293
all 2910
imp 2911 8
imp 2909 2912
imp 2913 8
imp 2914 8
imp 21 2915
imp 2916 8
imp 2917 8
all 2918
imp 2919 8
imp 2920 8
all 2921
imp 2922 8
= 25 2
imp 2923 2924
imp 2897 2925
= 202 69
imp 2927 8
all 2928
imp 2929 8
+ 74 25
= 12 2931
imp 2932 8
all 2933
imp 2934 8
imp 2935 8
imp 2930 2936
imp 2937 8
s 332
* 2939 4
s 2940
= 24 2941
imp 2942 8
all 2943
imp 2944 8
* 2 2941
+ 2946 22
= 12 2947
imp 2948 8
all 2949
imp 2950 8
imp 2951 8
imp 2945 2952
imp 2953 8
= 43 194
imp 2955 8
all 2956
imp 2957 8
= 2312 342
imp 2959 8
all 2960
imp 2961 8
imp 2962 96
= 685 691
imp 2964 8
all 2965
imp 2966 8
= 690 701
imp 2358 767
imp 2969 8
imp 2970 8
imp 2968 2971
imp 2972 8
imp 2973 8
all 2974
imp 2975 8
imp 2976 8
all 2977
imp 2978 8
imp 2979 8
all 2980
imp 2981 8
imp 2982 8
all 2983
imp 2984 8
imp 2967 2985
imp 2986 8
imp 2963 2987
imp 2988 8
imp 2989 1392
imp 2990 8
imp 2991 8
all 2992
imp 2993 8
imp 2994 893
imp 2995 8
imp 2996 8
all 2997
imp 2998 8
imp 2999 8
all 3000
imp 3001 8
* 163 730
s 3003
= 43 3004
imp 3005 8
all 3006
imp 3007 8
* 2 3004
+ 3009 4
= 104 3010
imp 3011 8
all 3012
imp 3013 8
imp 3014 8
imp 3008 3015
imp 3016 8
imp 3017 462
imp 3018 8
imp 3019 8
imp 3002 3020
imp 3021 8
imp 3022 8
all 3023
imp 3024 8
imp 3025 8
all 3026
imp 3027 8
imp 3028 493
imp 3029 8
imp 3030 8
imp 65 3031
imp 3032 8
imp 3033 8
all 3034
imp 3035 8
imp 3036 8
all 3037
imp 3038 8
imp 2958 3039
all 3040
imp 3041 8
imp 2954 3042
imp 3043 8
imp 3044 8
imp 21 3045
imp 3046 8
imp 3047 8
all 3048
imp 3049 8
imp 3050 8
all 3051
imp 3052 8
imp 3053 493
imp 3054 8
imp 3055 8
imp 65 3056
imp 3057 8
imp 3058 8
all 3059
imp 3060 8
imp 3061 8
all 3062
imp 3063 8
imp 87 3064
all 3065
imp 3066 8
imp 2938 3067
imp 3068 8
imp 3069 8
imp 21 3070
imp 3071 8
imp 3072 8
all 3073
imp 3074 8
imp 3075 8
all 3076
imp 3077 8
imp 2958 2411
all 3079
imp 3080 8
imp 2954 3081
imp 3082 8
imp 3083 8
imp 21 3084
imp 3085 8
imp 3086 8
all 3087
imp 3088 8
imp 3089 8
all 3090
imp 3091 8
imp 3092 493
imp 3093 8
imp 3094 8
imp 65 3095
imp 3096 8
imp 3097 8
all 3098
imp 3099 8
imp 3100 8
all 3101
imp 3102 8
imp 87 3103
all 3104
imp 3105 8
imp 82 3106
imp 3107 8
imp 3108 8
imp 21 3109
imp 3110 8
imp 3111 8
all 3112
imp 3113 8
imp 3114 8
all 3115
imp 3116 8
imp 3117 1102
imp 3078 3118
all 3119
s 194
* 3121 4
s 3122
= 24 3123
imp 3124 8
all 3125
imp 3126 8
* 2 3123
+ 3128 22
= 12 3129
imp 3130 8
all 3131
imp 3132 8
imp 3133 8
imp 3127 3134
imp 3135 8
= 43 445
imp 3137 8
all 3138
imp 3139 8
s 1651
+ 3141 2
= 3142 342
imp 3143 8
all 3144
imp 3145 8
imp 3146 96
= 685 1651
imp 3148 8
all 3149
imp 3150 8
= 690 120
v n32
= 50 3153
imp 3154 8
all 3155
imp 3156 8
imp 3157 159
all 3158
all 3159
s 1814
* 3161 4
s 3162
= 164 3163
imp 3164 8
all 3165
imp 3166 8
* 2 3163
+ 3168 44
= 12 3169
imp 3170 8
all 3171
imp 3172 8
imp 3173 8
imp 3167 3174
imp 3175 8
imp 3176 8
imp 3160 3177
imp 3178 8
imp 3179 8
imp 119 3180
imp 3181 8
imp 3182 8
all 3183
imp 3184 8
imp 3185 8
all 3186
imp 3187 8
imp 3188 767
imp 3189 8
imp 3190 8
imp 3152 3191
imp 3192 8
imp 3193 8
all 3194
imp 3195 8
imp 3196 8
all 3197
imp 3198 8
imp 3199 8
all 3200
imp 3201 8
imp 3202 8
all 3203
imp 3204 8
imp 3151 3205
imp 3206 8
imp 3147 3207
imp 3208 8
imp 3209 1392
imp 3210 8
imp 3211 8
all 3212
imp 3213 8
imp 3214 893
imp 3215 8
imp 3216 8
all 3217
imp 3218 8
imp 3219 8
all 3220
imp 3221 8
* 163 104
s 3223
= 43 3224
imp 3225 8
all 3226
imp 3227 8
* 2 3224
+ 3229 4
= 691 3230
imp 3231 8
all 3232
imp 3233 8
imp 3234 8
imp 3228 3235
imp 3236 8
imp 3237 462
imp 3238 8
imp 3239 8
imp 3222 3240
imp 3241 8
imp 3242 8
all 3243
imp 3244 8
imp 3245 8
all 3246
imp 3247 8
imp 3248 493
imp 3249 8
imp 3250 8
imp 65 3251
imp 3252 8
imp 3253 8
all 3254
imp 3255 8
imp 3256 8
all 3257
imp 3258 8
imp 3140 3259
all 3260
imp 3261 8
imp 3136 3262
imp 3263 8
imp 3264 8
imp 21 3265
imp 3266 8
imp 3267 8
all 3268
imp 3269 8
imp 3270 8
all 3271
imp 3272 8
imp 3273 493
imp 3274 8
imp 3275 8
imp 65 3276
imp 3277 8
imp 3278 8
all 3279
imp 3280 8
imp 3281 8
all 3282
imp 3283 8
imp 657 3284
all 3285
imp 3286 8
imp 653 3287
imp 3288 8
imp 3289 8
imp 21 3290
imp 3291 8
imp 3292 8
all 3293
imp 3294 8
imp 3295 8
all 3296
imp 3297 8
= 3142 91
imp 3299 8
all 3300
imp 3301 8
imp 3302 96
= 98 1651
imp 3304 8
all 3305
imp 3306 8
= 103 120
imp 3188 277
imp 3309 8
imp 3310 8
imp 3308 3311
imp 3312 8
imp 3313 8
all 3314
imp 3315 8
imp 3316 8
all 3317
imp 3318 8
imp 3319 8
all 3320
imp 3321 8
imp 3322 8
all 3323
imp 3324 8
imp 3307 3325
imp 3326 8
imp 3303 3327
imp 3328 8
imp 3329 558
imp 3330 8
imp 3331 8
all 3332
imp 3333 8
imp 3334 436
imp 3335 8
imp 3336 8
all 3337
imp 3338 8
imp 3339 8
all 3340
imp 3341 8
imp 3342 2472
imp 3343 8
imp 3344 8
all 3345
imp 3346 8
imp 3347 8
all 3348
imp 3349 8
imp 3350 493
imp 3351 8
imp 3352 8
imp 65 3353
imp 3354 8
imp 3355 8
all 3356
imp 3357 8
imp 3358 8
all 3359
imp 3360 8
imp 87 3361
all 3362
imp 3363 8
imp 82 3364
imp 3365 8
imp 3366 8
imp 21 3367
imp 3368 8
imp 3369 8
all 3370
imp 3371 8
imp 3372 8
all 3373
imp 3374 8
imp 3375 493
imp 3376 8
imp 3377 8
imp 65 3378
imp 3379 8
imp 3380 8
all 3381
imp 3382 8
imp 3383 8
all 3384
imp 3385 8
imp 677 3386
all 3387
imp 3388 8
imp 673 3389
imp 3390 8
imp 3391 8
imp 21 3392
imp 3393 8
imp 3394 8
all 3395
imp 3396 8
imp 3397 8
all 3398
imp 3399 8
imp 3400 1102
imp 3298 3401
all 3402
all 3403
+ 166 2
= 3405 342
imp 3406 8
all 3407
imp 3408 8
imp 3409 96
= 685 165
imp 3411 8
all 3412
imp 3413 8
= 690 693
v n33
= 50 3416
imp 3417 8
all 3418
imp 3419 8
imp 3420 159
all 3421
all 3422
s 2323
* 3424 4
s 3425
= 164 3426
imp 3427 8
all 3428
imp 3429 8
* 2 3426
+ 3431 44
= 12 3432
imp 3433 8
all 3434
imp 3435 8
imp 3436 8
imp 3430 3437
imp 3438 8
imp 3439 8
imp 3423 3440
imp 3441 8
imp 3442 8
imp 119 3443
imp 3444 8
imp 3445 8
all 3446
imp 3447 8
imp 3448 8
all 3449
imp 3450 8
imp 3451 767
imp 3452 8
imp 3453 8
imp 3415 3454
imp 3455 8
imp 3456 8
all 3457
imp 3458 8
imp 3459 8
all 3460
imp 3461 8
imp 3462 8
all 3463
imp 3464 8
imp 3465 8
all 3466
imp 3467 8
imp 3414 3468
imp 3469 8
imp 3410 3470
imp 3471 8
imp 3472 1392
imp 3473 8
imp 3474 8
all 3475
imp 3476 8
imp 3477 893
imp 3478 8
imp 3479 8
all 3480
imp 3481 8
imp 3482 8
all 3483
imp 3484 8
* 163 691
s 3486
= 43 3487
imp 3488 8
all 3489
imp 3490 8
* 2 3487
+ 3492 4
= 1651 3493
imp 3494 8
all 3495
imp 3496 8
imp 3497 8
imp 3491 3498
imp 3499 8
imp 3500 462
imp 3501 8
imp 3502 8
imp 3485 3503
imp 3504 8
imp 3505 8
all 3506
imp 3507 8
imp 3508 8
all 3509
imp 3510 8
imp 3511 493
imp 3512 8
imp 3513 8
imp 65 3514
imp 3515 8
imp 3516 8
all 3517
imp 3518 8
imp 3519 8
all 3520
imp 3521 8
imp 677 3522
all 3523
imp 3524 8
imp 673 3525
imp 3526 8
imp 3527 8
imp 21 3528
imp 3529 8
imp 3530 8
all 3531
imp 3532 8
imp 3533 8
all 3534
imp 3535 8
imp 3536 493
imp 3537 8
imp 3538 8
imp 65 3539
imp 3540 8
imp 3541 8
all 3542
imp 3543 8
imp 3544 8
all 3545
imp 3546 8
imp 657 3547
all 3548
imp 3549 8
imp 653 3550
imp 3551 8
imp 3552 8
imp 21 3553
imp 3554 8
imp 3555 8
all 3556
imp 3557 8
imp 3558 8
all 3559
imp 3560 8
= 3405 91
imp 3562 8
all 3563
imp 3564 8
imp 3565 96
= 98 165
imp 3567 8
all 3568
imp 3569 8
= 103 693
imp 3451 277
imp 3572 8
imp 3573 8
imp 3571 3574
imp 3575 8
imp 3576 8
all 3577
imp 3578 8
imp 3579 8
all 3580
imp 3581 8
imp 3582 8
all 3583
imp 3584 8
imp 3585 8
all 3586
imp 3587 8
imp 3570 3588
imp 3589 8
imp 3566 3590
imp 3591 8
imp 3592 558
imp 3593 8
imp 3594 8
all 3595
imp 3596 8
imp 3597 436
imp 3598 8
imp 3599 8
all 3600
imp 3601 8
imp 3602 8
all 3603
imp 3604 8
* 67 691
s 3606
= 43 3607
imp 3608 8
all 3609
imp 3610 8
* 2 3607
+ 3612 4
= 1651 3613
imp 3614 8
all 3615
imp 3616 8
imp 3617 8
imp 3611 3618
imp 3619 8
imp 3620 462
imp 3621 8
imp 3622 8
imp 3605 3623
imp 3624 8
imp 3625 8
all 3626
imp 3627 8
imp 3628 8
all 3629
imp 3630 8
imp 3631 493
imp 3632 8
imp 3633 8
imp 65 3634
imp 3635 8
imp 3636 8
all 3637
imp 3638 8
imp 3639 8
all 3640
imp 3641 8
imp 87 3642
all 3643
imp 3644 8
imp 82 3645
imp 3646 8
imp 3647 8
imp 21 3648
imp 3649 8
imp 3650 8
all 3651
imp 3652 8
imp 3653 8
all 3654
imp 3655 8
imp 3656 493
imp 3657 8
imp 3658 8
imp 65 3659
imp 3660 8
imp 3661 8
all 3662
imp 3663 8
imp 3664 8
all 3665
imp 3666 8
imp 981 3667
all 3668
imp 3669 8
imp 255 3670
imp 3671 8
imp 3672 8
imp 21 3673
imp 3674 8
imp 3675 8
all 3676
imp 3677 8
imp 3678 8
all 3679
imp 3680 8
imp 3681 1102
imp 3561 3682
all 3683
all 3684
all 3685
* 163 1651
s 3687
= 43 3688
imp 3689 8
all 3690
imp 3691 8
* 2 3688
+ 3693 4
= 165 3694
imp 3695 8
all 3696
imp 3697 8
imp 3698 8
imp 3692 3699
imp 3700 8
imp 3701 462
imp 3702 8
imp 3703 8
imp 1405 3704
imp 3705 8
imp 3706 8
all 3707
imp 3708 8
imp 3709 8
all 3710
imp 3711 8
imp 3712 493
imp 3713 8
imp 3714 8
imp 65 3715
imp 3716 8
imp 3717 8
all 3718
imp 3719 8
imp 3720 8
all 3721
imp 3722 8
imp 677 3723
all 3724
imp 3725 8
imp 673 3726
imp 3727 8
imp 3728 8
imp 21 3729
imp 3730 8
imp 3731 8
all 3732
imp 3733 8
imp 3734 8
all 3735
imp 3736 8
imp 3737 493
imp 3738 8
imp 3739 8
imp 65 3740
imp 3741 8
imp 3742 8
all 3743
imp 3744 8
imp 3745 8
all 3746
imp 3747 8
imp 657 3748
all 3749
imp 3750 8
imp 653 3751
imp 3752 8
imp 3753 8
imp 21 3754
imp 3755 8
imp 3756 8
all 3757
imp 3758 8
imp 3759 8
all 3760
imp 3761 8
* 67 1651
s 3763
= 43 3764
imp 3765 8
all 3766
imp 3767 8
* 2 3764
+ 3769 4
= 165 3770
imp 3771 8
all 3772
imp 3773 8
imp 3774 8
imp 3768 3775
imp 3776 8
imp 3777 462
imp 3778 8
imp 3779 8
imp 1476 3780
imp 3781 8
imp 3782 8
all 3783
imp 3784 8
imp 3785 8
all 3786
imp 3787 8
imp 3788 493
imp 3789 8
imp 3790 8
imp 65 3791
imp 3792 8
imp 3793 8
all 3794
imp 3795 8
imp 3796 8
all 3797
imp 3798 8
imp 87 3799
all 3800
imp 3801 8
imp 82 3802
imp 3803 8
imp 3804 8
imp 21 3805
imp 3806 8
imp 3807 8
all 3808
imp 3809 8
imp 3810 8
all 3811
imp 3812 8
imp 3813 493
imp 3814 8
imp 3815 8
imp 65 3816
imp 3817 8
imp 3818 8
all 3819
imp 3820 8
imp 3821 8
all 3822
imp 3823 8
imp 981 3824
all 3825
imp 3826 8
imp 255 3827
imp 3828 8
imp 3829 8
imp 21 3830
imp 3831 8
imp 3832 8
all 3833
imp 3834 8
imp 3835 8
all 3836
imp 3837 8
imp 3838 1102
imp 3762 3839
all 3840
all 3841
all 3842
all 3843
= 701 909
imp 3845 8
all 3846
imp 3847 8
imp 3848 8
imp 907 3849
imp 3850 8
imp 3851 462
imp 3852 8
imp 3853 8
imp 1405 3854
imp 3855 8
imp 3856 8
all 3857
imp 3858 8
imp 3859 8
all 3860
imp 3861 8
imp 3862 493
imp 3863 8
imp 3864 8
imp 65 3865
imp 3866 8
imp 3867 8
all 3868
imp 3869 8
imp 3870 8
all 3871
imp 3872 8
imp 677 3873
all 3874
imp 3875 8
imp 673 3876
imp 3877 8
imp 3878 8
imp 21 3879
imp 3880 8
imp 3881 8
all 3882
imp 3883 8
imp 3884 8
all 3885
imp 3886 8
imp 3887 493
imp 3888 8
imp 3889 8
imp 65 3890
imp 3891 8
imp 3892 8
all 3893
imp 3894 8
imp 3895 8
all 3896
imp 3897 8
imp 657 3898
all 3899
imp 3900 8
imp 653 3901
imp 3902 8
imp 3903 8
imp 21 3904
imp 3905 8
imp 3906 8
all 3907
imp 3908 8
imp 3909 8
all 3910
imp 3911 8
= 701 1033
imp 3913 8
all 3914
imp 3915 8
imp 3916 8
imp 1031 3917
imp 3918 8
imp 3919 462
imp 3920 8
imp 3921 8
imp 1476 3922
imp 3923 8
imp 3924 8
all 3925
imp 3926 8
imp 3927 8
all 3928
imp 3929 8
imp 3930 493
imp 3931 8
imp 3932 8
imp 65 3933
imp 3934 8
imp 3935 8
all 3936
imp 3937 8
imp 3938 8
all 3939
imp 3940 8
imp 87 3941
all 3942
imp 3943 8
imp 82 3944
imp 3945 8
imp 3946 8
imp 21 3947
imp 3948 8
imp 3949 8
all 3950
imp 3951 8
imp 3952 8
all 3953
imp 3954 8
imp 3955 493
imp 3956 8
imp 3957 8
imp 65 3958
imp 3959 8
imp 3960 8
all 3961
imp 3962 8
imp 3963 8
all 3964
imp 3965 8
imp 981 3966
all 3967
imp 3968 8
imp 255 3969
imp 3970 8
imp 3971 8
imp 21 3972
imp 3973 8
imp 3974 8
all 3975
imp 3976 8
imp 3977 8
all 3978
imp 3979 8
imp 3980 1102
imp 3912 3981
all 3982
all 3983
all 3984
all 3985
all 3986
mp 1543 2119 2119
spec 1542 318 3988
spec 3987 239 3989
spec 3844 44 3990
spec 3686 44 3991
spec 3404 44 3992
spec 3120 22 3993
spec 2926 2 3994
mp 2757 3995 2119
mp 2218 3996 2119
refl 22
law 3998
subst 2624 22 2 3997 3999
refl 2
law 4001
subst 2623 2 22 4000 4002
refl 2616
law 4004
subst 2622 22 2 4003 4005
= 164 2129
imp 4007 8
all 4008
imp 4009 8
+ 2134 44
= 12 4011
imp 4012 8
all 4013
imp 4014 8
imp 4015 8
imp 4010 4016
imp 4017 8
* 163 203
s 4019
= 50 4020
imp 4021 8
all 4022
imp 4023 8
* 2 4020
+ 4025 12
= 332 4026
imp 4027 8
all 4028
imp 4029 8
imp 4030 8
imp 4024 4031
imp 4032 8
+ 343 2
= 4034 44
imp 4035 8
all 4036
imp 4037 8
imp 4038 96
= 1241 342
imp 4040 8
all 4041
imp 4042 8
= 1246 194
= 164 739
imp 4045 8
all 4046
imp 4047 8
+ 744 44
= 12 4049
imp 4050 8
all 4051
imp 4052 8
imp 4053 8
imp 4048 4054
imp 4055 8
imp 4056 8
imp 737 4057
imp 4058 8
imp 4059 8
imp 119 4060
imp 4061 8
imp 4062 8
all 4063
imp 4064 8
imp 4065 8
all 4066
imp 4067 8
imp 4068 1316
imp 4069 8
imp 4070 8
imp 4044 4071
imp 4072 8
imp 4073 8
all 4074
imp 4075 8
imp 4076 8
all 4077
imp 4078 8
imp 4079 8
all 4080
imp 4081 8
imp 4082 8
all 4083
imp 4084 8
imp 4043 4085
imp 4086 8
imp 4039 4087
imp 4088 8
imp 4089 462
imp 4090 8
imp 4091 8
imp 4033 4092
imp 4093 8
imp 4094 8
all 4095
imp 4096 8
imp 4097 8
all 4098
imp 4099 8
imp 4100 493
imp 4101 8
imp 4102 8
imp 65 4103
imp 4104 8
imp 4105 8
all 4106
imp 4107 8
imp 4108 8
all 4109
imp 4110 8
imp 2147 4111
all 4112
imp 4113 8
imp 4018 4114
imp 4115 8
imp 4116 8
imp 21 4117
imp 4118 8
imp 4119 8
all 4120
imp 4121 8
imp 4122 8
all 4123
imp 4124 8
= 202 2129
imp 4126 8
all 4127
imp 4128 8
+ 2134 25
= 12 4130
imp 4131 8
all 4132
imp 4133 8
imp 4134 8
imp 4129 4135
imp 4136 8
imp 2147 1784
all 4138
imp 4139 8
imp 4137 4140
imp 4141 8
imp 4142 8
imp 21 4143
imp 4144 8
imp 4145 8
all 4146
imp 4147 8
imp 4148 8
all 4149
imp 4150 8
= 239 299
imp 4152 8
all 4153
imp 4154 8
imp 4155 8
= 318 299
imp 4157 8
all 4158
imp 4159 8
imp 4160 8
= 164 2760
imp 4162 8
all 4163
imp 4164 8
+ 2765 44
= 12 4166
imp 4167 8
all 4168
imp 4169 8
imp 4170 8
imp 4165 4171
imp 4172 8
imp 2236 1920
all 4174
imp 4175 8
imp 2232 4176
imp 4177 8
imp 4178 8
imp 21 4179
imp 4180 8
imp 4181 8
all 4182
imp 4183 8
imp 4184 8
all 4185
imp 4186 8
imp 4187 493
imp 4188 8
imp 4189 8
imp 65 4190
imp 4191 8
imp 4192 8
all 4193
imp 4194 8
imp 4195 8
all 4196
imp 4197 8
imp 2777 4198
all 4199
imp 4200 8
imp 4173 4201
imp 4202 8
imp 4203 8
imp 21 4204
imp 4205 8
imp 4206 8
all 4207
imp 4208 8
imp 4209 8
all 4210
imp 4211 8
= 202 2760
imp 4213 8
all 4214
imp 4215 8
+ 2765 25
= 12 4217
imp 4218 8
all 4219
imp 4220 8
imp 4221 8
imp 4216 4222
imp 4223 8
imp 4224 2912
imp 4225 8
imp 4226 8
imp 21 4227
imp 4228 8
imp 4229 8
all 4230
imp 4231 8
imp 4232 8
all 4233
imp 4234 8
* 163 332
s 4236
= 50 4237
imp 4238 8
all 4239
imp 4240 8
* 2 4237
+ 4242 12
= 194 4243
imp 4244 8
all 4245
imp 4246 8
imp 4247 8
imp 4241 4248
imp 4249 8
+ 204 2
= 4251 44
imp 4252 8
all 4253
imp 4254 8
imp 4255 96
= 1241 203
imp 4257 8
all 4258
imp 4259 8
= 1246 445
= 50 104
imp 4262 8
all 4263
imp 4264 8
imp 4265 159
all 4266
all 4267
* 678 4
s 4269
= 164 4270
imp 4271 8
all 4272
imp 4273 8
* 2 4270
+ 4275 44
= 12 4276
imp 4277 8
all 4278
imp 4279 8
imp 4280 8
imp 4274 4281
imp 4282 8
imp 4283 8
imp 4268 4284
imp 4285 8
imp 4286 8
imp 119 4287
imp 4288 8
imp 4289 8
all 4290
imp 4291 8
imp 4292 8
all 4293
imp 4294 8
imp 4295 1316
imp 4296 8
imp 4297 8
imp 4261 4298
imp 4299 8
imp 4300 8
all 4301
imp 4302 8
imp 4303 8
all 4304
imp 4305 8
imp 4306 8
all 4307
imp 4308 8
imp 4309 8
all 4310
imp 4311 8
imp 4260 4312
imp 4313 8
imp 4256 4314
imp 4315 8
imp 4316 462
imp 4317 8
imp 4318 8
imp 4250 4319
imp 4320 8
imp 4321 8
all 4322
imp 4323 8
imp 4324 8
all 4325
imp 4326 8
imp 4327 493
imp 4328 8
imp 4329 8
imp 65 4330
imp 4331 8
imp 4332 8
all 4333
imp 4334 8
imp 4335 8
all 4336
imp 4337 8
imp 2777 4338
all 4339
imp 4340 8
imp 2909 4341
imp 4342 8
imp 4343 8
imp 21 4344
imp 4345 8
imp 4346 8
all 4347
imp 4348 8
imp 4349 8
all 4350
imp 4351 8
imp 4352 1375
imp 4235 4353
imp 4212 4354
imp 4161 4355
= 2625 69
imp 4357 8
all 4358
imp 4359 8
+ 74 239
= 12 4361
imp 4362 8
all 4363
imp 4364 8
imp 4365 8
imp 4360 4366
imp 4367 8
imp 2379 312
imp 4369 8
imp 4370 8
all 4371
imp 4372 8
imp 4373 436
imp 4374 8
imp 4375 8
all 4376
imp 4377 8
imp 4378 8
all 4379
imp 4380 8
imp 4381 1981
imp 4382 8
imp 4383 8
all 4384
imp 4385 8
imp 4386 8
all 4387
imp 4388 8
imp 4389 493
imp 4390 8
imp 4391 8
imp 65 4392
imp 4393 8
imp 4394 8
all 4395
imp 4396 8
imp 4397 8
all 4398
imp 4399 8
imp 2958 4400
all 4401
imp 4402 8
imp 2954 4403
imp 4404 8
imp 4405 8
imp 21 4406
imp 4407 8
imp 4408 8
all 4409
imp 4410 8
imp 4411 8
all 4412
imp 4413 8
imp 4414 493
imp 4415 8
imp 4416 8
imp 65 4417
imp 4418 8
imp 4419 8
all 4420
imp 4421 8
imp 4422 8
all 4423
imp 4424 8
imp 87 4425
all 4426
imp 4427 8
imp 4368 4428
imp 4429 8
imp 4430 8
imp 21 4431
imp 4432 8
imp 4433 8
all 4434
imp 4435 8
imp 4436 8
all 4437
imp 4438 8
imp 2938 3106
imp 4440 8
imp 4441 8
imp 21 4442
imp 4443 8
imp 4444 8
all 4445
imp 4446 8
imp 4447 8
all 4448
imp 4449 8
* 163 194
s 4451
= 50 4452
imp 4453 8
all 4454
imp 4455 8
* 2 4452
+ 4457 12
= 445 4458
imp 4459 8
all 4460
imp 4461 8
imp 4462 8
imp 4456 4463
imp 4464 8
+ 2939 2
= 4466 44
imp 4467 8
all 4468
imp 4469 8
imp 4470 96
= 1241 332
imp 4472 8
all 4473
imp 4474 8
= 1246 379
= 50 691
imp 4477 8
all 4478
imp 4479 8
imp 4480 159
all 4481
all 4482
* 1640 4
s 4484
= 164 4485
imp 4486 8
all 4487
imp 4488 8
* 2 4485
+ 4490 44
= 12 4491
imp 4492 8
all 4493
imp 4494 8
imp 4495 8
imp 4489 4496
imp 4497 8
imp 4498 8
imp 4483 4499
imp 4500 8
imp 4501 8
imp 119 4502
imp 4503 8
imp 4504 8
all 4505
imp 4506 8
imp 4507 8
all 4508
imp 4509 8
imp 4510 1316
imp 4511 8
imp 4512 8
imp 4476 4513
imp 4514 8
imp 4515 8
all 4516
imp 4517 8
imp 4518 8
all 4519
imp 4520 8
imp 4521 8
all 4522
imp 4523 8
imp 4524 8
all 4525
imp 4526 8
imp 4475 4527
imp 4528 8
imp 4471 4529
imp 4530 8
imp 4531 462
imp 4532 8
imp 4533 8
imp 4465 4534
imp 4535 8
imp 4536 8
all 4537
imp 4538 8
imp 4539 8
all 4540
imp 4541 8
imp 4542 493
imp 4543 8
imp 4544 8
imp 65 4545
imp 4546 8
imp 4547 8
all 4548
imp 4549 8
imp 4550 8
all 4551
imp 4552 8
imp 87 4553
all 4554
imp 4555 8
imp 82 4556
imp 4557 8
imp 4558 8
imp 21 4559
imp 4560 8
imp 4561 8
all 4562
imp 4563 8
imp 4564 8
all 4565
imp 4566 8
= 22 1374
imp 4567 4568
imp 4450 4569
imp 4439 4570
imp 306 4571
all 4572
= 2143 299
imp 4574 8
all 4575
imp 4576 8
imp 4577 8
= 164 660
imp 4579 8
all 4580
imp 4581 8
+ 665 44
= 12 4583
imp 4584 8
all 4585
imp 4586 8
imp 4587 8
imp 4582 4588
imp 4589 8
imp 3329 312
imp 4591 8
imp 4592 8
all 4593
imp 4594 8
imp 4595 436
imp 4596 8
imp 4597 8
all 4598
imp 4599 8
imp 4600 8
all 4601
imp 4602 8
imp 4603 2472
imp 4604 8
imp 4605 8
all 4606
imp 4607 8
imp 4608 8
all 4609
imp 4610 8
imp 4611 493
imp 4612 8
imp 4613 8
imp 65 4614
imp 4615 8
imp 4616 8
all 4617
imp 4618 8
imp 4619 8
all 4620
imp 4621 8
imp 3140 4622
all 4623
imp 4624 8
imp 3136 4625
imp 4626 8
imp 4627 8
imp 21 4628
imp 4629 8
imp 4630 8
all 4631
imp 4632 8
imp 4633 8
all 4634
imp 4635 8
imp 4636 493
imp 4637 8
imp 4638 8
imp 65 4639
imp 4640 8
imp 4641 8
all 4642
imp 4643 8
imp 4644 8
all 4645
imp 4646 8
imp 677 4647
all 4648
imp 4649 8
imp 4590 4650
imp 4651 8
imp 4652 8
imp 21 4653
imp 4654 8
imp 4655 8
all 4656
imp 4657 8
imp 4658 8
all 4659
imp 4660 8
imp 3140 3361
all 4662
imp 4663 8
imp 3136 4664
imp 4665 8
imp 4666 8
imp 21 4667
imp 4668 8
imp 4669 8
all 4670
imp 4671 8
imp 4672 8
all 4673
imp 4674 8
imp 4675 493
imp 4676 8
imp 4677 8
imp 65 4678
imp 4679 8
imp 4680 8
all 4681
imp 4682 8
imp 4683 8
all 4684
imp 4685 8
imp 677 4686
all 4687
imp 4688 8
imp 1301 4689
imp 4690 8
imp 4691 8
imp 21 4692
imp 4693 8
imp 4694 8
all 4695
imp 4696 8
imp 4697 8
all 4698
imp 4699 8
* 163 445
s 4701
= 50 4702
imp 4703 8
all 4704
imp 4705 8
* 2 4702
+ 4707 12
= 379 4708
imp 4709 8
all 4710
imp 4711 8
imp 4712 8
imp 4706 4713
imp 4714 8
+ 3121 2
= 4716 44
imp 4717 8
all 4718
imp 4719 8
imp 4720 96
= 1241 194
imp 4722 8
all 4723
imp 4724 8
= 1246 88
= 50 1651
imp 4727 8
all 4728
imp 4729 8
imp 4730 159
all 4731
all 4732
* 1802 4
s 4734
= 164 4735
imp 4736 8
all 4737
imp 4738 8
* 2 4735
+ 4740 44
= 12 4741
imp 4742 8
all 4743
imp 4744 8
imp 4745 8
imp 4739 4746
imp 4747 8
imp 4748 8
imp 4733 4749
imp 4750 8
imp 4751 8
imp 119 4752
imp 4753 8
imp 4754 8
all 4755
imp 4756 8
imp 4757 8
all 4758
imp 4759 8
imp 4760 1316
imp 4761 8
imp 4762 8
imp 4726 4763
imp 4764 8
imp 4765 8
all 4766
imp 4767 8
imp 4768 8
all 4769
imp 4770 8
imp 4771 8
all 4772
imp 4773 8
imp 4774 8
all 4775
imp 4776 8
imp 4725 4777
imp 4778 8
imp 4721 4779
imp 4780 8
imp 4781 462
imp 4782 8
imp 4783 8
imp 4715 4784
imp 4785 8
imp 4786 8
all 4787
imp 4788 8
imp 4789 8
all 4790
imp 4791 8
imp 4792 493
imp 4793 8
imp 4794 8
imp 65 4795
imp 4796 8
imp 4797 8
all 4798
imp 4799 8
imp 4800 8
all 4801
imp 4802 8
imp 677 4803
all 4804
imp 4805 8
imp 673 4806
imp 4807 8
imp 4808 8
imp 21 4809
imp 4810 8
imp 4811 8
all 4812
imp 4813 8
imp 4814 8
all 4815
imp 4816 8
imp 4817 1375
imp 4700 4818
imp 4661 4819
imp 4578 4820
all 4821
all 4822
imp 444 3623
imp 4824 8
imp 4825 8
all 4826
imp 4827 8
imp 4828 8
all 4829
imp 4830 8
imp 4831 493
imp 4832 8
imp 4833 8
imp 65 4834
imp 4835 8
imp 4836 8
all 4837
imp 4838 8
imp 4839 8
all 4840
imp 4841 8
imp 677 4842
all 4843
imp 4844 8
imp 673 4845
imp 4846 8
imp 4847 8
imp 21 4848
imp 4849 8
imp 4850 8
all 4851
imp 4852 8
imp 4853 8
all 4854
imp 4855 8
imp 4856 493
imp 4857 8
imp 4858 8
imp 65 4859
imp 4860 8
imp 4861 8
all 4862
imp 4863 8
imp 4864 8
all 4865
imp 4866 8
imp 981 4867
all 4868
imp 4869 8
imp 1129 4870
imp 4871 8
imp 4872 8
imp 21 4873
imp 4874 8
imp 4875 8
all 4876
imp 4877 8
imp 4878 8
all 4879
imp 4880 8
imp 571 3623
imp 4882 8
imp 4883 8
all 4884
imp 4885 8
imp 4886 8
all 4887
imp 4888 8
imp 4889 493
imp 4890 8
imp 4891 8
imp 65 4892
imp 4893 8
imp 4894 8
all 4895
imp 4896 8
imp 4897 8
all 4898
imp 4899 8
imp 677 4900
all 4901
imp 4902 8
imp 673 4903
imp 4904 8
imp 4905 8
imp 21 4906
imp 4907 8
imp 4908 8
all 4909
imp 4910 8
imp 4911 8
all 4912
imp 4913 8
imp 4914 493
imp 4915 8
imp 4916 8
imp 65 4917
imp 4918 8
imp 4919 8
all 4920
imp 4921 8
imp 4922 8
all 4923
imp 4924 8
imp 981 4925
all 4926
imp 4927 8
imp 1180 4928
imp 4929 8
imp 4930 8
imp 21 4931
imp 4932 8
imp 4933 8
all 4934
imp 4935 8
imp 4936 8
all 4937
imp 4938 8
= 50 903
imp 4940 8
all 4941
imp 4942 8
+ 908 12
= 88 4944
imp 4945 8
all 4946
imp 4947 8
imp 4948 8
imp 4943 4949
imp 4950 8
imp 4951 1340
imp 4952 8
imp 4953 8
all 4954
imp 4955 8
imp 4956 8
all 4957
imp 4958 8
imp 4959 493
imp 4960 8
imp 4961 8
imp 65 4962
imp 4963 8
imp 4964 8
all 4965
imp 4966 8
imp 4967 8
all 4968
imp 4969 8
imp 981 4970
all 4971
imp 4972 8
imp 255 4973
imp 4974 8
imp 4975 8
imp 21 4976
imp 4977 8
imp 4978 8
all 4979
imp 4980 8
imp 4981 8
all 4982
imp 4983 8
imp 4984 1375
imp 4939 4985
imp 4881 4986
imp 1117 4987
all 4988
all 4989
all 4990
= 165 453
imp 4992 8
all 4993
imp 4994 8
imp 4995 8
imp 451 4996
imp 4997 8
imp 4998 462
imp 4999 8
imp 5000 8
imp 444 5001
imp 5002 8
imp 5003 8
all 5004
imp 5005 8
imp 5006 8
all 5007
imp 5008 8
imp 5009 493
imp 5010 8
imp 5011 8
imp 65 5012
imp 5013 8
imp 5014 8
all 5015
imp 5016 8
imp 5017 8
all 5018
imp 5019 8
imp 677 5020
all 5021
imp 5022 8
imp 673 5023
imp 5024 8
imp 5025 8
imp 21 5026
imp 5027 8
imp 5028 8
all 5029
imp 5030 8
imp 5031 8
all 5032
imp 5033 8
imp 5034 493
imp 5035 8
imp 5036 8
imp 65 5037
imp 5038 8
imp 5039 8
all 5040
imp 5041 8
imp 5042 8
all 5043
imp 5044 8
imp 981 5045
all 5046
imp 5047 8
imp 1129 5048
imp 5049 8
imp 5050 8
imp 21 5051
imp 5052 8
imp 5053 8
all 5054
imp 5055 8
imp 5056 8
all 5057
imp 5058 8
imp 571 5001
imp 5060 8
imp 5061 8
all 5062
imp 5063 8
imp 5064 8
all 5065
imp 5066 8
imp 5067 493
imp 5068 8
imp 5069 8
imp 65 5070
imp 5071 8
imp 5072 8
all 5073
imp 5074 8
imp 5075 8
all 5076
imp 5077 8
imp 677 5078
all 5079
imp 5080 8
imp 673 5081
imp 5082 8
imp 5083 8
imp 21 5084
imp 5085 8
imp 5086 8
all 5087
imp 5088 8
imp 5089 8
all 5090
imp 5091 8
imp 5092 493
imp 5093 8
imp 5094 8
imp 65 5095
imp 5096 8
imp 5097 8
all 5098
imp 5099 8
imp 5100 8
all 5101
imp 5102 8
imp 981 5103
all 5104
imp 5105 8
imp 1180 5106
imp 5107 8
imp 5108 8
imp 21 5109
imp 5110 8
imp 5111 8
all 5112
imp 5113 8
imp 5114 8
all 5115
imp 5116 8
= 371 1227
imp 5118 8
all 5119
imp 5120 8
imp 5121 8
imp 1225 5122
imp 5123 8
imp 5124 1340
imp 5125 8
imp 5126 8
all 5127
imp 5128 8
imp 5129 8
all 5130
imp 5131 8
imp 5132 493
imp 5133 8
imp 5134 8
imp 65 5135
imp 5136 8
imp 5137 8
all 5138
imp 5139 8
imp 5140 8
all 5141
imp 5142 8
imp 981 5143
all 5144
imp 5145 8
imp 255 5146
imp 5147 8
imp 5148 8
imp 21 5149
imp 5150 8
imp 5151 8
all 5152
imp 5153 8
imp 5154 8
all 5155
imp 5156 8
imp 5157 1375
imp 5117 5158
imp 5059 5159
imp 1117 5160
all 5161
all 5162
all 5163
all 5164
mp 1385 2119 2119
spec 1384 318 5166
spec 5165 239 5167
spec 4991 44 5168
spec 4823 4 5169
spec 4573 2 5170
spec 4356 12 5171
mp 4156 5172 2119
mp 4151 5173 2119
mp 2218 5174 2119
mp 4125 5175 2119
subst 304 2619 2616 4006 5176
= 320 2129
imp 5178 8
all 5179
imp 5180 8
+ 2134 318
= 12 5182
imp 5183 8
all 5184
imp 5185 8
imp 5186 8
imp 5181 5187
imp 5188 8
imp 2668 799
imp 5190 8
imp 5191 8
all 5192
imp 5193 8
imp 5194 893
imp 5195 8
imp 5196 8
all 5197
imp 5198 8
imp 5199 8
all 5200
imp 5201 8
imp 5202 2699
imp 5203 8
imp 5204 8
all 5205
imp 5206 8
imp 5207 8
all 5208
imp 5209 8
imp 5210 493
imp 5211 8
imp 5212 8
imp 65 5213
imp 5214 8
imp 5215 8
all 5216
imp 5217 8
imp 5218 8
all 5219
imp 5220 8
imp 1639 5221
all 5222
imp 5223 8
imp 1635 5224
imp 5225 8
imp 5226 8
imp 21 5227
imp 5228 8
imp 5229 8
all 5230
imp 5231 8
imp 5232 8
all 5233
imp 5234 8
imp 5235 493
imp 5236 8
imp 5237 8
imp 65 5238
imp 5239 8
imp 5240 8
all 5241
imp 5242 8
imp 5243 8
all 5244
imp 5245 8
imp 2147 5246
all 5247
imp 5248 8
imp 5189 5249
imp 5250 8
imp 5251 8
imp 21 5252
imp 5253 8
imp 5254 8
all 5255
imp 5256 8
imp 5257 8
all 5258
imp 5259 8
+ 2127 2
= 5261 2760
imp 5262 8
all 5263
imp 5264 8
+ 2765 91
= 12 5266
imp 5267 8
all 5268
imp 5269 8
imp 5270 8
imp 5265 5271
imp 5272 8
imp 2808 799
imp 5274 8
imp 5275 8
all 5276
imp 5277 8
imp 5278 893
imp 5279 8
imp 5280 8
all 5281
imp 5282 8
imp 5283 8
all 5284
imp 5285 8
imp 5286 2839
imp 5287 8
imp 5288 8
all 5289
imp 5290 8
imp 5291 8
all 5292
imp 5293 8
imp 5294 493
imp 5295 8
imp 5296 8
imp 65 5297
imp 5298 8
imp 5299 8
all 5300
imp 5301 8
imp 5302 8
all 5303
imp 5304 8
imp 2236 5305
all 5306
imp 5307 8
imp 2232 5308
imp 5309 8
imp 5310 8
imp 21 5311
imp 5312 8
imp 5313 8
all 5314
imp 5315 8
imp 5316 8
all 5317
imp 5318 8
imp 5319 493
imp 5320 8
imp 5321 8
imp 65 5322
imp 5323 8
imp 5324 8
all 5325
imp 5326 8
imp 5327 8
all 5328
imp 5329 8
imp 2777 5330
all 5331
imp 5332 8
imp 5273 5333
imp 5334 8
imp 5335 8
imp 21 5336
imp 5337 8
imp 5338 8
all 5339
imp 5340 8
imp 5341 8
all 5342
imp 5343 8
imp 2909 4201
imp 5345 8
imp 5346 8
imp 21 5347
imp 5348 8
imp 5349 8
all 5350
imp 5351 8
imp 5352 8
all 5353
imp 5354 8
imp 5355 2618
imp 5344 5356
imp 2989 799
imp 5358 8
imp 5359 8
all 5360
imp 5361 8
imp 5362 893
imp 5363 8
imp 5364 8
all 5365
imp 5366 8
imp 5367 8
all 5368
imp 5369 8
imp 5370 3020
imp 5371 8
imp 5372 8
all 5373
imp 5374 8
imp 5375 8
all 5376
imp 5377 8
imp 5378 493
imp 5379 8
imp 5380 8
imp 65 5381
imp 5382 8
imp 5383 8
all 5384
imp 5385 8
imp 5386 8
all 5387
imp 5388 8
imp 2958 5389
all 5390
imp 5391 8
imp 2954 5392
imp 5393 8
imp 5394 8
imp 21 5395
imp 5396 8
imp 5397 8
all 5398
imp 5399 8
imp 5400 8
all 5401
imp 5402 8
imp 5403 493
imp 5404 8
imp 5405 8
imp 65 5406
imp 5407 8
imp 5408 8
all 5409
imp 5410 8
imp 5411 8
all 5412
imp 5413 8
imp 87 5414
all 5415
imp 5416 8
imp 2938 5417
imp 5418 8
imp 5419 8
imp 21 5420
imp 5421 8
imp 5422 8
all 5423
imp 5424 8
imp 5425 8
all 5426
imp 5427 8
imp 82 4428
imp 5429 8
imp 5430 8
imp 21 5431
imp 5432 8
imp 5433 8
all 5434
imp 5435 8
imp 5436 8
all 5437
imp 5438 8
imp 5439 1102
imp 5428 5440
all 5441
imp 3209 799
imp 5443 8
imp 5444 8
all 5445
imp 5446 8
imp 5447 893
imp 5448 8
imp 5449 8
all 5450
imp 5451 8
imp 5452 8
all 5453
imp 5454 8
imp 5455 3240
imp 5456 8
imp 5457 8
all 5458
imp 5459 8
imp 5460 8
all 5461
imp 5462 8
imp 5463 493
imp 5464 8
imp 5465 8
imp 65 5466
imp 5467 8
imp 5468 8
all 5469
imp 5470 8
imp 5471 8
all 5472
imp 5473 8
imp 3140 5474
all 5475
imp 5476 8
imp 3136 5477
imp 5478 8
imp 5479 8
imp 21 5480
imp 5481 8
imp 5482 8
all 5483
imp 5484 8
imp 5485 8
all 5486
imp 5487 8
imp 5488 493
imp 5489 8
imp 5490 8
imp 65 5491
imp 5492 8
imp 5493 8
all 5494
imp 5495 8
imp 5496 8
all 5497
imp 5498 8
imp 657 5499
all 5500
imp 5501 8
imp 653 5502
imp 5503 8
imp 5504 8
imp 21 5505
imp 5506 8
imp 5507 8
all 5508
imp 5509 8
imp 5510 8
all 5511
imp 5512 8
imp 87 4622
all 5514
imp 5515 8
imp 82 5516
imp 5517 8
imp 5518 8
imp 21 5519
imp 5520 8
imp 5521 8
all 5522
imp 5523 8
imp 5524 8
all 5525
imp 5526 8
imp 5527 493
imp 5528 8
imp 5529 8
imp 65 5530
imp 5531 8
imp 5532 8
all 5533
imp 5534 8
imp 5535 8
all 5536
imp 5537 8
imp 677 5538
all 5539
imp 5540 8
imp 673 5541
imp 5542 8
imp 5543 8
imp 21 5544
imp 5545 8
imp 5546 8
all 5547
imp 5548 8
imp 5549 8
all 5550
imp 5551 8
imp 5552 1102
imp 5513 5553
all 5554
all 5555
imp 3472 799
imp 5557 8
imp 5558 8
all 5559
imp 5560 8
imp 5561 893
imp 5562 8
imp 5563 8
all 5564
imp 5565 8
imp 5566 8
all 5567
imp 5568 8
imp 5569 3503
imp 5570 8
imp 5571 8
all 5572
imp 5573 8
imp 5574 8
all 5575
imp 5576 8
imp 5577 493
imp 5578 8
imp 5579 8
imp 65 5580
imp 5581 8
imp 5582 8
all 5583
imp 5584 8
imp 5585 8
all 5586
imp 5587 8
imp 677 5588
all 5589
imp 5590 8
imp 673 5591
imp 5592 8
imp 5593 8
imp 21 5594
imp 5595 8
imp 5596 8
all 5597
imp 5598 8
imp 5599 8
all 5600
imp 5601 8
imp 5602 493
imp 5603 8
imp 5604 8
imp 65 5605
imp 5606 8
imp 5607 8
all 5608
imp 5609 8
imp 5610 8
all 5611
imp 5612 8
imp 657 5613
all 5614
imp 5615 8
imp 653 5616
imp 5617 8
imp 5618 8
imp 21 5619
imp 5620 8
imp 5621 8
all 5622
imp 5623 8
imp 5624 8
all 5625
imp 5626 8
imp 3592 312
imp 5628 8
imp 5629 8
all 5630
imp 5631 8
imp 5632 436
imp 5633 8
imp 5634 8
all 5635
imp 5636 8
imp 5637 8
all 5638
imp 5639 8
imp 5640 3623
imp 5641 8
imp 5642 8
all 5643
imp 5644 8
imp 5645 8
all 5646
imp 5647 8
imp 5648 493
imp 5649 8
imp 5650 8
imp 65 5651
imp 5652 8
imp 5653 8
all 5654
imp 5655 8
imp 5656 8
all 5657
imp 5658 8
imp 87 5659
all 5660
imp 5661 8
imp 82 5662
imp 5663 8
imp 5664 8
imp 21 5665
imp 5666 8
imp 5667 8
all 5668
imp 5669 8
imp 5670 8
all 5671
imp 5672 8
imp 5673 493
imp 5674 8
imp 5675 8
imp 65 5676
imp 5677 8
imp 5678 8
all 5679
imp 5680 8
imp 5681 8
all 5682
imp 5683 8
imp 981 5684
all 5685
imp 5686 8
imp 255 5687
imp 5688 8
imp 5689 8
imp 21 5690
imp 5691 8
imp 5692 8
all 5693
imp 5694 8
imp 5695 8
all 5696
imp 5697 8
imp 5698 1102
imp 5627 5699
all 5700
all 5701
all 5702
imp 901 3704
imp 5704 8
imp 5705 8
all 5706
imp 5707 8
imp 5708 8
all 5709
imp 5710 8
imp 5711 493
imp 5712 8
imp 5713 8
imp 65 5714
imp 5715 8
imp 5716 8
all 5717
imp 5718 8
imp 5719 8
all 5720
imp 5721 8
imp 677 5722
all 5723
imp 5724 8
imp 673 5725
imp 5726 8
imp 5727 8
imp 21 5728
imp 5729 8
imp 5730 8
all 5731
imp 5732 8
imp 5733 8
all 5734
imp 5735 8
imp 5736 493
imp 5737 8
imp 5738 8
imp 65 5739
imp 5740 8
imp 5741 8
all 5742
imp 5743 8
imp 5744 8
all 5745
imp 5746 8
imp 657 5747
all 5748
imp 5749 8
imp 653 5750
imp 5751 8
imp 5752 8
imp 21 5753
imp 5754 8
imp 5755 8
all 5756
imp 5757 8
imp 5758 8
all 5759
imp 5760 8
imp 1025 3780
imp 5762 8
imp 5763 8
all 5764
imp 5765 8
imp 5766 8
all 5767
imp 5768 8
imp 5769 493
imp 5770 8
imp 5771 8
imp 65 5772
imp 5773 8
imp 5774 8
all 5775
imp 5776 8
imp 5777 8
all 5778
imp 5779 8
imp 87 5780
all 5781
imp 5782 8
imp 82 5783
imp 5784 8
imp 5785 8
imp 21 5786
imp 5787 8
imp 5788 8
all 5789
imp 5790 8
imp 5791 8
all 5792
imp 5793 8
imp 5794 493
imp 5795 8
imp 5796 8
imp 65 5797
imp 5798 8
imp 5799 8
all 5800
imp 5801 8
imp 5802 8
all 5803
imp 5804 8
imp 981 5805
all 5806
imp 5807 8
imp 255 5808
imp 5809 8
imp 5810 8
imp 21 5811
imp 5812 8
imp 5813 8
all 5814
imp 5815 8
imp 5816 8
all 5817
imp 5818 8
imp 5819 1102
imp 5761 5820
all 5821
all 5822
all 5823
all 5824
imp 901 3854
imp 5826 8
imp 5827 8
all 5828
imp 5829 8
imp 5830 8
all 5831
imp 5832 8
imp 5833 493
imp 5834 8
imp 5835 8
imp 65 5836
imp 5837 8
imp 5838 8
all 5839
imp 5840 8
imp 5841 8
all 5842
imp 5843 8
imp 677 5844
all 5845
imp 5846 8
imp 673 5847
imp 5848 8
imp 5849 8
imp 21 5850
imp 5851 8
imp 5852 8
all 5853
imp 5854 8
imp 5855 8
all 5856
imp 5857 8
imp 5858 493
imp 5859 8
imp 5860 8
imp 65 5861
imp 5862 8
imp 5863 8
all 5864
imp 5865 8
imp 5866 8
all 5867
imp 5868 8
imp 657 5869
all 5870
imp 5871 8
imp 653 5872
imp 5873 8
imp 5874 8
imp 21 5875
imp 5876 8
imp 5877 8
all 5878
imp 5879 8
imp 5880 8
all 5881
imp 5882 8
imp 1025 3922
imp 5884 8
imp 5885 8
all 5886
imp 5887 8
imp 5888 8
all 5889
imp 5890 8
imp 5891 493
imp 5892 8
imp 5893 8
imp 65 5894
imp 5895 8
imp 5896 8
all 5897
imp 5898 8
imp 5899 8
all 5900
imp 5901 8
imp 87 5902
all 5903
imp 5904 8
imp 82 5905
imp 5906 8
imp 5907 8
imp 21 5908
imp 5909 8
imp 5910 8
all 5911
imp 5912 8
imp 5913 8
all 5914
imp 5915 8
imp 5916 493
imp 5917 8
imp 5918 8
imp 65 5919
imp 5920 8
imp 5921 8
all 5922
imp 5923 8
imp 5924 8
all 5925
imp 5926 8
imp 981 5927
all 5928
imp 5929 8
imp 255 5930
imp 5931 8
imp 5932 8
imp 21 5933
imp 5934 8
imp 5935 8
all 5936
imp 5937 8
imp 5938 8
all 5939
imp 5940 8
imp 5941 1102
imp 5883 5942
all 5943
all 5944
all 5945
all 5946
all 5947
mp 1111 2119 2119
spec 1110 318 5949
spec 5948 239 5950
spec 5825 44 5951
spec 5703 44 5952
spec 5556 44 5953
spec 5442 25 5954
spec 5357 4 5955
mp 5260 5956 2119
mp 4151 5957 2119
subst 2618 4 2616 5177 5958
mp 2617 2119 5959
intro 5960
gen 5961
mp 2220 2615 5962
intro 5963
dne 5964
mp 2126 2119 5965
intro 5966
gen 5967
mp 1623 2125 5968
intro 5969
dne 5970
intro 5971
intro 5972
intro 5973
intro 5974
gen 5975
gen 5976
gen 5977
gen 5978
gen 5979
gen 5980
intro 5981
intro 5982
intro 5983
intro 5984
intro 5985
intro 5986
intro 2119
mp 1544 5987 5988
intro 5989
mp 1386 5990 5988
intro 5991
mp 1112 5992 5988
intro 5993
mp 638 5994 5988
intro 5995
mp 552 5996 5988"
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
