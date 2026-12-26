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
v n17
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
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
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
s 4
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
= 12 4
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
* 218 30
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
imp 248 480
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
imp 209 500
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
= 12 194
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
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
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
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
all 1434
* 160 30
s 1436
= 3 1437
imp 1438 6
all 1439
imp 1440 6
* 2 1437
+ 1442 0
= 10 1443
imp 1444 6
all 1445
imp 1446 6
imp 1447 6
imp 1441 1448
imp 1449 6
* 115 258
s 1451
= 12 1452
imp 1453 6
all 1454
imp 1455 6
* 2 1452
+ 1457 10
= 326 1458
imp 1459 6
all 1460
imp 1461 6
imp 1462 6
imp 1456 1463
imp 1464 6
imp 1465 1150
imp 1466 6
imp 1467 6
all 1468
imp 1469 6
imp 1470 6
all 1471
imp 1472 6
imp 1473 528
imp 1474 6
imp 1475 6
imp 193 1476
imp 1477 6
imp 1478 6
all 1479
imp 1480 6
imp 1481 6
all 1482
imp 1483 6
imp 746 1484
all 1485
imp 1486 6
imp 1450 1487
imp 1488 6
imp 1489 6
imp 159 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
all 1499
imp 1500 6
all 1501
all 1502
all 1503
all 1504
= 1012 177
imp 1506 6
all 1507
imp 1508 6
* 115 249
s 1510
= 12 1511
imp 1512 6
all 1513
imp 1514 6
* 2 1511
+ 1516 10
= 566 1517
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
imp 1515 1522
imp 1523 6
imp 1524 1150
imp 1525 6
imp 1526 6
all 1527
imp 1528 6
imp 1529 6
all 1530
imp 1531 6
imp 1532 528
imp 1533 6
imp 1534 6
imp 193 1535
imp 1536 6
imp 1537 6
all 1538
imp 1539 6
imp 1540 6
all 1541
imp 1542 6
imp 1035 1543
all 1544
imp 1545 6
imp 1031 1546
imp 1547 6
imp 1548 6
imp 159 1549
imp 1550 6
imp 1551 6
all 1552
imp 1553 6
imp 1554 6
all 1555
imp 1556 6
imp 1035 1484
all 1558
imp 1559 6
imp 1195 1560
imp 1561 6
imp 1562 6
imp 159 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
+ 2 20
= 30 1572
imp 1383 1573
imp 1574 1390
imp 1575 6
imp 1571 1576
imp 1557 1577
imp 1509 1578
all 1579
all 1580
all 1581
imp 1419 1582
all 1583
all 1584
all 1585
all 1586
all 1587
all 1588
= 3 220
imp 1590 6
all 1591
imp 1592 6
imp 1593 641
all 1594
all 1595
all 1596
v n27
= 12 1598
imp 1599 6
all 1600
imp 1601 6
imp 1602 111
all 1603
all 1604
* 332 30
s 1606
= 673 1607
imp 1608 6
all 1609
imp 1610 6
* 2 1607
+ 1612 20
= 10 1613
imp 1614 6
all 1615
imp 1616 6
imp 1617 6
imp 1611 1618
imp 1619 6
imp 1620 6
imp 1605 1621
imp 1622 6
imp 1623 6
imp 70 1624
imp 1625 6
imp 1626 6
all 1627
imp 1628 6
imp 1629 6
all 1630
imp 1631 6
imp 1632 890
imp 1633 6
imp 1634 6
all 1635
imp 1636 6
imp 1637 6
all 1638
imp 1639 6
imp 1640 6
all 1641
imp 1642 6
imp 1643 6
all 1644
imp 1645 6
imp 1646 6
all 1647
imp 1648 6
imp 664 1649
imp 979 1650
all 1651
all 1652
imp 1632 953
imp 1654 6
imp 1655 6
all 1656
imp 1657 6
imp 1658 6
all 1659
imp 1660 6
imp 1661 6
all 1662
imp 1663 6
imp 1664 6
all 1665
imp 1666 6
imp 1667 6
all 1668
imp 1669 6
imp 926 1670
imp 979 1671
all 1672
all 1673
= 12 328
imp 1675 6
all 1676
imp 1677 6
imp 1678 111
all 1679
all 1680
+ 312 2
s 975
* 1683 30
s 1684
= 1682 1685
imp 1686 6
all 1687
imp 1688 6
* 2 1685
+ 1690 4
= 10 1691
imp 1692 6
all 1693
imp 1694 6
imp 1695 6
imp 1689 1696
imp 1697 6
imp 1698 6
imp 1681 1699
imp 1700 6
imp 1701 6
imp 70 1702
imp 1703 6
imp 1704 6
all 1705
imp 1706 6
imp 1707 6
all 1708
imp 1709 6
= 1012 220
imp 1711 6
all 1712
imp 1713 6
* 10 4
+ 2 1715
= 30 1716
imp 1243 1717
imp 1183 1718
imp 1714 1719
all 1720
all 1721
all 1722
imp 1723 6
imp 1710 1724
imp 1725 6
imp 1726 6
imp 1674 1727
imp 1728 6
imp 1729 6
imp 1653 1730
imp 1731 6
imp 1732 6
imp 1597 1733
imp 1734 6
imp 1735 6
all 1736
imp 1737 6
imp 1738 6
all 1739
imp 1740 6
imp 1741 6
all 1742
imp 1743 6
imp 1744 6
all 1745
imp 1746 6
= 12 566
imp 1748 6
all 1749
imp 1750 6
* 11 258
s 1752
= 32 1753
imp 1754 6
all 1755
imp 1756 6
* 2 1753
+ 1758 30
= 326 1759
imp 1760 6
all 1761
imp 1762 6
imp 1763 6
imp 1757 1764
imp 1765 6
imp 1766 1335
imp 1751 1767
all 1768
all 1769
imp 664 1374
imp 1751 1771
all 1772
all 1773
= 1012 377
imp 1775 6
all 1776
imp 1777 6
* 115 220
s 1779
= 12 1780
imp 1781 6
all 1782
imp 1783 6
* 2 1780
+ 1785 10
= 328 1786
imp 1787 6
all 1788
imp 1789 6
imp 1790 6
imp 1784 1791
imp 1792 6
imp 1793 1150
imp 1794 6
imp 1795 6
all 1796
imp 1797 6
imp 1798 6
all 1799
imp 1800 6
imp 1801 528
imp 1802 6
imp 1803 6
imp 193 1804
imp 1805 6
imp 1806 6
all 1807
imp 1808 6
imp 1809 6
all 1810
imp 1811 6
imp 1035 1812
all 1813
imp 1814 6
imp 1031 1815
imp 1816 6
imp 1817 6
imp 159 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
imp 1823 6
all 1824
imp 1825 6
imp 1195 1172
imp 1827 6
imp 1828 6
imp 159 1829
imp 1830 6
imp 1831 6
all 1832
imp 1833 6
imp 1834 6
all 1835
imp 1836 6
+ 2 249
= 30 1838
imp 1383 1839
imp 1840 1390
imp 1841 6
imp 1837 1842
imp 1826 1843
imp 1778 1844
all 1845
all 1846
all 1847
imp 1848 6
imp 1774 1849
imp 1850 6
imp 1851 6
imp 1770 1852
imp 1853 6
imp 1854 6
imp 1747 1855
imp 1856 6
imp 1857 6
all 1858
imp 1859 6
imp 1860 6
all 1861
imp 1862 6
imp 1863 6
all 1864
imp 1865 6
imp 1866 6
all 1867
imp 1868 6
* 72 30
s 1870
= 161 1871
imp 1872 6
all 1873
imp 1874 6
* 2 1871
+ 1876 33
= 10 1877
imp 1878 6
all 1879
imp 1880 6
imp 1881 6
imp 1875 1882
imp 1883 6
= 32 258
imp 1885 6
all 1886
imp 1887 6
* 115 326
s 1889
= 12 1890
imp 1891 6
all 1892
imp 1893 6
* 2 1890
+ 1895 10
= 249 1896
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
imp 1894 1901
imp 1902 6
= 983 40
imp 1904 6
all 1905
imp 1906 6
imp 1907 319
= 1057 377
imp 1909 6
all 1910
imp 1911 6
= 1062 975
= 12 340
imp 1914 6
all 1915
imp 1916 6
imp 1917 111
all 1918
all 1919
s 210
* 1921 30
s 1922
= 116 1923
imp 1924 6
all 1925
imp 1926 6
* 2 1923
+ 1928 40
= 10 1929
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
imp 1927 1934
imp 1935 6
imp 1936 6
imp 1920 1937
imp 1938 6
imp 1939 6
imp 70 1940
imp 1941 6
imp 1942 6
all 1943
imp 1944 6
imp 1945 6
all 1946
imp 1947 6
imp 1948 1124
imp 1949 6
imp 1950 6
imp 1913 1951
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
imp 1912 1965
imp 1966 6
imp 1908 1967
imp 1968 6
imp 1969 1147
imp 1970 6
imp 1971 6
imp 1903 1972
imp 1973 6
imp 1974 6
all 1975
imp 1976 6
imp 1977 6
all 1978
imp 1979 6
imp 1980 528
imp 1981 6
imp 1982 6
imp 193 1983
imp 1984 6
imp 1985 6
all 1986
imp 1987 6
imp 1988 6
all 1989
imp 1990 6
imp 1888 1991
all 1992
imp 1993 6
imp 1884 1994
imp 1995 6
imp 1996 6
imp 159 1997
imp 1998 6
imp 1999 6
all 2000
imp 2001 6
imp 2002 6
all 2003
imp 2004 6
= 3 1871
imp 2006 6
all 2007
imp 2008 6
+ 1876 0
= 10 2010
imp 2011 6
all 2012
imp 2013 6
imp 2014 6
imp 2009 2015
imp 2016 6
* 115 71
s 2018
= 12 2019
imp 2020 6
all 2021
imp 2022 6
* 2 2019
+ 2024 10
= 258 2025
imp 2026 6
all 2027
imp 2028 6
imp 2029 6
imp 2023 2030
imp 2031 6
imp 2032 1972
imp 2033 6
imp 2034 6
all 2035
imp 2036 6
imp 2037 6
all 2038
imp 2039 6
imp 2040 528
imp 2041 6
imp 2042 6
imp 193 2043
imp 2044 6
imp 2045 6
all 2046
imp 2047 6
imp 2048 6
all 2049
imp 2050 6
imp 1888 2051
all 2052
imp 2053 6
imp 2017 2054
imp 2055 6
imp 2056 6
imp 159 2057
imp 2058 6
imp 2059 6
all 2060
imp 2061 6
imp 2062 6
all 2063
imp 2064 6
= 20 53
+ 2 13
= 30 2067
imp 2066 2068
imp 2066 6
imp 2070 1388
imp 2071 6
imp 2069 2072
imp 2073 6
imp 2074 6
imp 2065 2075
imp 2076 6
imp 2077 6
imp 2005 2078
imp 2079 6
imp 2080 6
imp 1869 2081
imp 2082 6
imp 2083 6
all 2084
imp 2085 6
imp 2086 6
all 2087
imp 2088 6
imp 2089 6
all 2090
imp 2091 6
imp 2092 6
all 2093
imp 2094 6
imp 2095 6
all 2096
imp 2097 6
imp 2098 6
all 2099
imp 2100 6
imp 2101 6
all 2102
imp 2103 6
all 2104
imp 1589 2105
imp 1505 2106
imp 1435 2107"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n1
v n0
+ 0 1
= 2 0
bot
imp 3 4
all 5
imp 6 4
all 7
v n3
s 9
+ 10 1
v n17
= 11 12
imp 13 4
all 14
imp 15 4
v n2
s 17
+ 18 1
v n6
* 10 20
s 21
= 19 22
imp 23 4
all 24
imp 25 4
v n7
* 1 22
+ 28 17
= 27 29
imp 30 4
all 31
imp 32 4
imp 33 4
imp 26 34
imp 35 4
s 0
+ 37 1
v n4
* 10 39
s 40
= 38 41
imp 42 4
all 43
imp 44 4
v n5
* 1 41
+ 47 0
= 46 48
imp 49 4
all 50
imp 51 4
imp 52 4
imp 45 53
imp 54 4
* 0 1
z
= 56 57
s 57
s 59
+ 60 1
* 59 0
s 62
= 61 63
imp 64 4
all 65
imp 66 4
* 1 63
+ 68 59
= 17 69
imp 70 4
all 71
imp 72 4
imp 73 4
imp 67 74
imp 75 4
v n10
s 77
= 19 78
imp 79 4
all 80
imp 81 4
* 18 9
s 83
= 38 84
imp 85 4
all 86
imp 87 4
* 1 84
+ 89 0
= 39 90
imp 91 4
all 92
imp 93 4
imp 94 4
imp 88 95
imp 96 4
* 18 0
s 98
+ 99 1
s 18
* 101 9
s 102
= 100 103
imp 104 4
all 105
imp 106 4
* 1 103
+ 108 98
= 39 109
imp 110 4
all 111
imp 112 4
imp 113 4
imp 107 114
imp 115 4
imp 97 116
imp 82 117
all 118
all 119
s 46
+ 121 1
v n8
s 123
s 124
* 125 0
s 126
= 122 127
imp 128 4
all 129
imp 130 4
* 1 127
+ 132 46
= 17 133
imp 134 4
all 135
imp 136 4
imp 137 4
imp 131 138
imp 139 4
imp 140 4
imp 120 141
imp 142 4
imp 143 4
imp 76 144
imp 145 4
imp 146 4
all 147
imp 148 4
imp 149 4
all 150
imp 151 4
+ 59 1
= 153 63
imp 154 4
all 155
imp 156 4
+ 68 57
= 17 158
imp 159 4
all 160
imp 161 4
imp 162 4
imp 157 163
imp 164 4
s 39
+ 166 1
* 124 0
s 168
= 167 169
imp 170 4
all 171
imp 172 4
* 1 169
+ 174 39
= 17 175
imp 176 4
all 177
imp 178 4
imp 179 4
imp 173 180
imp 181 4
v n9
= 38 183
imp 184 4
all 185
imp 186 4
= 19 41
imp 188 4
all 189
imp 190 4
+ 47 17
= 46 192
imp 193 4
all 194
imp 195 4
imp 196 4
imp 191 197
imp 198 4
v n16
* 121 200
s 201
= 19 202
imp 203 4
all 204
imp 205 4
* 1 202
+ 207 17
= 12 208
imp 209 4
all 210
imp 211 4
imp 212 4
imp 206 213
imp 214 4
v n21
= 19 216
imp 217 4
all 218
imp 219 4
imp 220 117
all 221
all 222
s 20
+ 224 1
v n19
s 226
* 227 0
s 228
= 225 229
imp 230 4
all 231
imp 232 4
* 1 229
+ 234 20
= 17 235
imp 236 4
all 237
imp 238 4
imp 239 4
imp 233 240
imp 241 4
imp 242 4
imp 223 243
imp 244 4
imp 245 4
imp 76 246
imp 247 4
imp 248 4
all 249
imp 250 4
imp 251 4
all 252
imp 253 4
v n13
s 255
= 19 256
imp 257 4
all 258
imp 259 4
imp 260 117
all 261
all 262
v n11
s 264
s 265
* 266 0
s 267
= 122 268
imp 269 4
all 270
imp 271 4
* 1 268
+ 273 46
= 17 274
imp 275 4
all 276
imp 277 4
imp 278 4
imp 272 279
imp 280 4
imp 281 4
imp 263 282
imp 283 4
imp 284 4
imp 76 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
= 17 57
= 0 57
imp 294 295
= 153 9
imp 297 4
all 298
imp 299 4
= 38 39
imp 301 4
all 302
imp 303 4
* 9 17
+ 305 1
= 306 39
imp 307 4
imp 304 308
imp 309 4
imp 310 4
all 311
imp 312 4
imp 300 313
imp 314 4
imp 296 315
imp 316 4
s 12
s 318
+ 319 1
= 320 183
imp 321 4
all 322
imp 323 4
= 1 57
imp 324 325
+ 183 1
= 327 318
imp 328 4
all 329
imp 330 4
v n12
+ 332 9
v n20
s 334
= 333 335
v n25
s 337
= 19 338
imp 339 4
all 340
imp 341 4
imp 342 117
all 343
all 344
v n23
s 346
s 347
* 348 0
s 349
= 122 350
imp 351 4
all 352
imp 353 4
* 1 350
+ 355 46
= 17 356
imp 357 4
all 358
imp 359 4
imp 360 4
imp 354 361
imp 362 4
imp 363 4
imp 345 364
imp 365 4
imp 366 4
imp 76 367
imp 368 4
imp 369 4
all 370
imp 371 4
imp 372 4
all 373
imp 374 4
= 19 12
imp 376 4
all 377
imp 378 4
imp 379 117
all 380
all 381
v n15
s 383
* 384 0
s 385
= 167 386
imp 387 4
all 388
imp 389 4
* 1 386
+ 391 39
= 17 392
imp 393 4
all 394
imp 395 4
imp 396 4
imp 390 397
imp 398 4
imp 399 4
imp 382 400
imp 401 4
imp 402 4
imp 76 403
imp 404 4
imp 405 4
all 406
imp 407 4
imp 408 4
all 409
imp 410 4
= 19 123
imp 412 4
all 413
imp 414 4
imp 415 117
all 416
all 417
* 224 0
s 419
= 11 420
imp 421 4
all 422
imp 423 4
* 1 420
+ 425 9
= 17 426
imp 427 4
all 428
imp 429 4
imp 430 4
imp 424 431
imp 432 4
imp 433 4
imp 418 434
imp 435 4
imp 436 4
imp 76 437
imp 438 4
imp 439 4
all 440
imp 441 4
imp 442 4
all 443
imp 444 4
* 56 39
= 446 17
imp 447 4
imp 445 448
imp 449 4
imp 450 4
imp 411 451
imp 452 4
imp 453 4
imp 375 454
imp 455 4
imp 456 4
imp 336 457
imp 458 4
imp 459 4
all 460
imp 461 4
imp 462 4
all 463
imp 464 4
imp 465 4
all 466
imp 467 4
imp 468 4
all 469
imp 470 4
imp 331 471
imp 472 4
imp 326 473
imp 474 4
= 39 56
imp 476 4
imp 475 477
imp 478 4
imp 479 4
imp 317 480
imp 481 4
imp 482 4
imp 293 483
imp 484 4
imp 485 4
imp 254 486
imp 487 4
imp 488 4
all 489
imp 490 4
imp 491 4
all 492
imp 493 4
imp 494 4
all 495
imp 496 4
imp 497 4
all 498
imp 499 4
* 1 0
= 17 501
imp 502 4
imp 500 503
imp 504 4
imp 505 4
imp 215 506
imp 507 4
imp 508 4
all 509
imp 510 4
imp 511 4
all 512
imp 513 4
+ 17 0
s 515
+ 516 1
s 10
* 518 39
s 519
= 517 520
imp 521 4
all 522
imp 523 4
* 1 520
+ 525 515
= 46 526
imp 527 4
all 528
imp 529 4
imp 530 4
imp 524 531
imp 532 4
imp 533 4
imp 514 534
imp 535 4
imp 536 4
imp 199 537
imp 538 4
imp 539 4
all 540
imp 541 4
imp 542 4
all 543
imp 544 4
imp 187 545
all 546
imp 547 4
imp 182 548
imp 549 4
imp 550 4
imp 165 551
imp 552 4
imp 553 4
all 554
imp 555 4
imp 556 4
all 557
imp 558 4
= 11 169
imp 560 4
all 561
imp 562 4
+ 174 9
= 17 564
imp 565 4
all 566
imp 567 4
imp 568 4
imp 563 569
imp 570 4
v n14
* 121 572
s 573
= 19 574
imp 575 4
all 576
imp 577 4
* 1 574
+ 579 17
= 383 580
imp 581 4
all 582
imp 583 4
imp 584 4
imp 578 585
imp 586 4
imp 587 506
imp 588 4
imp 589 4
all 590
imp 591 4
imp 592 4
all 593
imp 594 4
imp 595 534
imp 596 4
imp 597 4
imp 199 598
imp 599 4
imp 600 4
all 601
imp 602 4
imp 603 4
all 604
imp 605 4
imp 187 606
all 607
imp 608 4
imp 571 609
imp 610 4
imp 611 4
imp 165 612
imp 613 4
imp 614 4
all 615
imp 616 4
imp 617 4
all 618
imp 619 4
+ 39 0
+ 17 1
+ 9 622
= 621 623
imp 624 4
imp 620 625
imp 626 4
imp 627 4
imp 559 628
imp 629 4
imp 630 4
imp 152 631
imp 632 4
imp 633 4
all 634
imp 635 4
imp 636 4
all 637
imp 638 4
imp 639 4
all 640
imp 641 4
imp 642 4
imp 58 643
imp 644 4
imp 55 645
imp 36 646
imp 16 647
all 648
all 649
all 650
= 19 200
imp 652 4
all 653
imp 654 4
* 18 183
s 656
= 38 657
imp 658 4
all 659
imp 660 4
* 1 657
+ 662 0
= 77 663
imp 664 4
all 665
imp 666 4
imp 667 4
imp 661 668
imp 669 4
= 19 337
imp 671 4
all 672
imp 673 4
imp 674 117
all 675
all 676
s 27
+ 678 1
* 347 0
s 680
= 679 681
imp 682 4
all 683
imp 684 4
* 1 681
+ 686 27
= 17 687
imp 688 4
all 689
imp 690 4
imp 691 4
imp 685 692
imp 693 4
imp 694 4
imp 677 695
imp 696 4
imp 697 4
imp 76 698
imp 699 4
imp 700 4
all 701
imp 702 4
imp 703 4
all 704
imp 705 4
= 19 265
imp 707 4
all 708
imp 709 4
imp 710 117
all 711
all 712
s 183
s 714
* 715 0
s 716
= 225 717
imp 718 4
all 719
imp 720 4
* 1 717
+ 722 20
= 17 723
imp 724 4
all 725
imp 726 4
imp 727 4
imp 721 728
imp 729 4
imp 730 4
imp 713 731
imp 732 4
imp 733 4
imp 76 734
imp 735 4
imp 736 4
all 737
imp 738 4
imp 739 4
all 740
imp 741 4
= 9 57
imp 743 294
= 153 39
imp 745 4
all 746
imp 747 4
= 38 46
imp 749 4
all 750
imp 751 4
* 39 9
+ 753 1
= 754 46
imp 755 4
imp 752 756
imp 757 4
imp 758 4
all 759
imp 760 4
imp 748 761
imp 762 4
imp 744 763
imp 764 4
= 679 27
imp 766 4
all 767
imp 768 4
imp 769 295
+ 27 1
= 771 27
imp 772 4
all 773
imp 774 4
+ 77 9
= 776 77
= 19 383
imp 778 4
all 779
imp 780 4
imp 781 117
all 782
all 783
* 256 0
s 785
= 122 786
imp 787 4
all 788
imp 789 4
* 1 786
+ 791 46
= 17 792
imp 793 4
all 794
imp 795 4
imp 796 4
imp 790 797
imp 798 4
imp 799 4
imp 784 800
imp 801 4
imp 802 4
imp 76 803
imp 804 4
imp 805 4
all 806
imp 807 4
imp 808 4
all 809
imp 810 4
= 167 786
imp 812 4
all 813
imp 814 4
+ 791 39
= 17 816
imp 817 4
all 818
imp 819 4
imp 820 4
imp 815 821
imp 822 4
imp 823 4
imp 784 824
imp 825 4
imp 826 4
imp 76 827
imp 828 4
imp 829 4
all 830
imp 831 4
imp 832 4
all 833
imp 834 4
* 56 46
= 836 17
imp 837 4
imp 445 838
imp 839 4
imp 840 4
imp 835 841
imp 842 4
imp 843 4
imp 811 844
imp 845 4
imp 846 4
imp 777 847
imp 848 4
imp 849 4
all 850
imp 851 4
imp 852 4
all 853
imp 854 4
imp 855 4
all 856
imp 857 4
imp 858 4
all 859
imp 860 4
imp 775 861
imp 862 4
imp 770 863
imp 864 4
* 678 77
s 866
= 38 867
imp 868 4
all 869
imp 870 4
* 1 867
+ 872 0
= 264 873
imp 874 4
all 875
imp 876 4
imp 877 4
imp 871 878
imp 879 4
* 17 0
* 881 1
= 46 882
imp 883 4
imp 880 884
imp 885 4
imp 886 4
imp 865 887
imp 888 4
imp 889 4
imp 765 890
imp 891 4
imp 892 4
imp 742 893
imp 894 4
imp 895 4
imp 706 896
imp 897 4
imp 898 4
all 899
imp 900 4
imp 901 4
all 902
imp 903 4
imp 904 4
all 905
imp 906 4
imp 907 4
all 908
imp 909 4
imp 910 4
all 911
imp 912 4
imp 670 913
imp 655 914
all 915
all 916
* 18 27
s 918
= 38 919
imp 920 4
all 921
imp 922 4
* 1 919
+ 924 0
= 123 925
imp 926 4
all 927
imp 928 4
imp 929 4
imp 923 930
imp 931 4
* 678 123
s 933
= 38 934
imp 935 4
all 936
imp 937 4
* 1 934
+ 939 0
= 183 940
imp 941 4
all 942
imp 943 4
imp 944 4
imp 938 945
imp 946 4
imp 947 884
imp 948 4
imp 949 4
imp 865 950
imp 951 4
imp 952 4
imp 765 953
imp 954 4
imp 955 4
imp 742 956
imp 957 4
imp 958 4
imp 706 959
imp 960 4
imp 961 4
all 962
imp 963 4
imp 964 4
all 965
imp 966 4
imp 967 4
all 968
imp 969 4
imp 970 4
all 971
imp 972 4
imp 973 4
all 974
imp 975 4
imp 932 976
imp 655 977
all 978
all 979
v n18
= 19 981
imp 982 4
all 983
imp 984 4
imp 985 117
all 986
all 987
+ 384 1
s 200
* 990 0
s 991
= 989 992
imp 993 4
all 994
imp 995 4
* 1 992
+ 997 383
= 17 998
imp 999 4
all 1000
imp 1001 4
imp 1002 4
imp 996 1003
imp 1004 4
imp 1005 4
imp 988 1006
imp 1007 4
imp 1008 4
imp 76 1009
imp 1010 4
imp 1011 4
all 1012
imp 1013 4
imp 1014 4
all 1015
imp 1016 4
+ 9 1
= 1018 12
imp 1019 4
all 1020
imp 1021 4
* 121 0
s 1023
= 167 1024
imp 1025 4
all 1026
imp 1027 4
* 1 1024
+ 1029 39
= 17 1030
imp 1031 4
all 1032
imp 1033 4
imp 1034 4
imp 1028 1035
imp 1036 4
= 38 20
imp 1038 4
all 1039
imp 1040 4
* 121 12
s 1042
= 19 1043
imp 1044 4
all 1045
imp 1046 4
* 1 1043
+ 1048 17
= 981 1049
imp 1050 4
all 1051
imp 1052 4
imp 1053 4
imp 1047 1054
imp 1055 4
+ 78 1
= 1057 46
imp 1058 4
all 1059
imp 1060 4
imp 1061 325
+ 46 1
= 1063 77
imp 1064 4
all 1065
imp 1066 4
+ 123 9
= 1068 255
= 122 992
imp 1070 4
all 1071
imp 1072 4
+ 997 46
= 17 1074
imp 1075 4
all 1076
imp 1077 4
imp 1078 4
imp 1073 1079
imp 1080 4
imp 1081 4
imp 988 1082
imp 1083 4
imp 1084 4
imp 76 1085
imp 1086 4
imp 1087 4
all 1088
imp 1089 4
imp 1090 4
all 1091
imp 1092 4
= 19 255
imp 1094 4
all 1095
imp 1096 4
imp 1097 117
all 1098
all 1099
* 265 0
s 1101
= 167 1102
imp 1103 4
all 1104
imp 1105 4
* 1 1102
+ 1107 39
= 17 1108
imp 1109 4
all 1110
imp 1111 4
imp 1112 4
imp 1106 1113
imp 1114 4
imp 1115 4
imp 1100 1116
imp 1117 4
imp 1118 4
imp 76 1119
imp 1120 4
imp 1121 4
all 1122
imp 1123 4
imp 1124 4
all 1125
imp 1126 4
imp 1127 451
imp 1128 4
imp 1129 4
imp 1093 1130
imp 1131 4
imp 1132 4
imp 1069 1133
imp 1134 4
imp 1135 4
all 1136
imp 1137 4
imp 1138 4
all 1139
imp 1140 4
imp 1141 4
all 1142
imp 1143 4
imp 1144 4
all 1145
imp 1146 4
imp 1067 1147
imp 1148 4
imp 1062 1149
imp 1150 4
= 17 56
imp 1152 4
imp 1151 1153
imp 1154 4
imp 1155 4
imp 1056 1156
imp 1157 4
imp 1158 4
all 1159
imp 1160 4
imp 1161 4
all 1162
imp 1163 4
imp 1164 534
imp 1165 4
imp 1166 4
imp 199 1167
imp 1168 4
imp 1169 4
all 1170
imp 1171 4
imp 1172 4
all 1173
imp 1174 4
imp 1041 1175
all 1176
imp 1177 4
imp 1037 1178
imp 1179 4
imp 1180 4
imp 165 1181
imp 1182 4
imp 1183 4
all 1184
imp 1185 4
imp 1186 4
all 1187
imp 1188 4
= 11 1024
imp 1190 4
all 1191
imp 1192 4
+ 1029 9
= 17 1194
imp 1195 4
all 1196
imp 1197 4
imp 1198 4
imp 1193 1199
imp 1200 4
* 121 383
s 1202
= 19 1203
imp 1204 4
all 1205
imp 1206 4
* 1 1203
+ 1208 17
= 200 1209
imp 1210 4
all 1211
imp 1212 4
imp 1213 4
imp 1207 1214
imp 1215 4
imp 1216 1156
imp 1217 4
imp 1218 4
all 1219
imp 1220 4
imp 1221 4
all 1222
imp 1223 4
imp 1224 534
imp 1225 4
imp 1226 4
imp 199 1227
imp 1228 4
imp 1229 4
all 1230
imp 1231 4
imp 1232 4
all 1233
imp 1234 4
imp 1041 1235
all 1236
imp 1237 4
imp 1201 1238
imp 1239 4
imp 1240 4
imp 165 1241
imp 1242 4
imp 1243 4
all 1244
imp 1245 4
imp 1246 4
all 1247
imp 1248 4
* 17 383
+ 1 1250
= 0 1251
imp 1249 1252
imp 1189 1253
imp 1022 1254
all 1255
all 1256
all 1257
imp 1258 4
imp 1017 1259
imp 1260 4
imp 1261 4
imp 980 1262
imp 1263 4
imp 1264 4
imp 917 1265
imp 1266 4
imp 1267 4
imp 651 1268
imp 1269 4
imp 1270 4
all 1271
imp 1272 4
imp 1273 4
all 1274
imp 1275 4
imp 1276 4
all 1277
imp 1278 4
imp 1279 4
all 1280
imp 1281 4
= 19 332
imp 1283 4
all 1284
imp 1285 4
* 166 27
s 1287
= 19 1288
imp 1289 4
all 1290
imp 1291 4
* 1 1288
+ 1293 17
= 123 1294
imp 1295 4
all 1296
imp 1297 4
imp 1298 4
imp 1292 1299
imp 1300 4
* 166 46
s 1302
= 38 1303
imp 1304 4
all 1305
imp 1306 4
* 1 1303
+ 1308 0
= 20 1309
imp 1310 4
all 1311
imp 1312 4
imp 1313 4
imp 1307 1314
imp 1315 4
+ 1 1
= 39 1317
imp 1318 4
all 1319
imp 1320 4
= 17 0
imp 1321 1322
imp 1321 4
= 17 1
imp 1324 1325
imp 1326 4
imp 1323 1327
imp 1328 4
imp 1329 4
imp 1316 1330
imp 1331 4
imp 1332 4
imp 1301 1333
imp 1334 4
imp 1335 4
all 1336
imp 1337 4
imp 1338 4
all 1339
imp 1340 4
imp 670 1341
imp 1286 1342
all 1343
all 1344
= 19 1303
imp 1346 4
all 1347
imp 1348 4
+ 1308 17
= 20 1350
imp 1351 4
all 1352
imp 1353 4
imp 1354 4
imp 1349 1355
imp 1356 4
= 38 1288
imp 1358 4
all 1359
imp 1360 4
+ 1293 0
= 123 1362
imp 1363 4
all 1364
imp 1365 4
imp 1366 4
imp 1361 1367
imp 1368 4
imp 1369 1330
imp 1370 4
imp 1371 4
imp 1357 1372
imp 1373 4
imp 1374 4
all 1375
imp 1376 4
imp 1377 4
all 1378
imp 1379 4
imp 932 1380
imp 1286 1381
all 1382
all 1383
= 1018 255
imp 1385 4
all 1386
imp 1387 4
= 17 59
+ 1 264
= 0 1390
imp 1389 1391
imp 1389 4
= 0 1
imp 1393 1394
imp 1395 4
imp 1392 1396
imp 1397 4
imp 1249 1398
imp 1189 1399
imp 1388 1400
all 1401
all 1402
all 1403
imp 1404 4
imp 1384 1405
imp 1406 4
imp 1407 4
imp 1345 1408
imp 1409 4
imp 1410 4
imp 1282 1411
imp 1412 4
imp 1413 4
all 1414
imp 1415 4
imp 1416 4
all 1417
imp 1418 4
imp 1419 4
all 1420
imp 1421 4
imp 1422 4
all 1423
imp 1424 4
imp 1425 4
all 1426
imp 1427 4
imp 1428 4
all 1429
imp 1430 4
imp 1431 4
all 1432
imp 1433 4
imp 1434 4
all 1435
imp 1436 4
imp 1437 4
all 1438
imp 1439 4
all 1440
imp 1441 1441
* 166 0
s 1443
= 11 1444
imp 1445 4
all 1446
imp 1447 4
* 1 1444
+ 1449 9
= 17 1450
imp 1451 4
all 1452
imp 1453 4
imp 1454 4
imp 1448 1455
imp 1456 4
* 121 264
s 1458
= 19 1459
imp 1460 4
all 1461
imp 1462 4
* 1 1459
+ 1464 17
= 332 1465
imp 1466 4
all 1467
imp 1468 4
imp 1469 4
imp 1463 1470
imp 1471 4
imp 1472 1156
imp 1473 4
imp 1474 4
all 1475
imp 1476 4
imp 1477 4
all 1478
imp 1479 4
imp 1480 534
imp 1481 4
imp 1482 4
imp 199 1483
imp 1484 4
imp 1485 4
all 1486
imp 1487 4
imp 1488 4
all 1489
imp 1490 4
imp 752 1491
all 1492
imp 1493 4
imp 1457 1494
imp 1495 4
imp 1496 4
imp 165 1497
imp 1498 4
imp 1499 4
all 1500
imp 1501 4
imp 1502 4
all 1503
imp 1504 4
imp 1505 4
all 1506
imp 1507 4
all 1508
all 1509
all 1510
all 1511
imp 1512 1512
= 1018 183
imp 1514 4
all 1515
imp 1516 4
* 121 255
s 1518
= 19 1519
imp 1520 4
all 1521
imp 1522 4
* 1 1519
+ 1524 17
= 572 1525
imp 1526 4
all 1527
imp 1528 4
imp 1529 4
imp 1523 1530
imp 1531 4
imp 1532 1156
imp 1533 4
imp 1534 4
all 1535
imp 1536 4
imp 1537 4
all 1538
imp 1539 4
imp 1540 534
imp 1541 4
imp 1542 4
imp 199 1543
imp 1544 4
imp 1545 4
all 1546
imp 1547 4
imp 1548 4
all 1549
imp 1550 4
imp 1041 1551
all 1552
imp 1553 4
imp 1037 1554
imp 1555 4
imp 1556 4
imp 165 1557
imp 1558 4
imp 1559 4
all 1560
imp 1561 4
imp 1562 4
all 1563
imp 1564 4
imp 1041 1491
all 1566
imp 1567 4
imp 1201 1568
imp 1569 4
imp 1570 4
imp 165 1571
imp 1572 4
imp 1573 4
all 1574
imp 1575 4
imp 1576 4
all 1577
imp 1578 4
+ 1 27
= 0 1580
imp 1389 1581
imp 1582 1396
imp 1583 4
imp 1579 1584
imp 1565 1585
imp 1517 1586
all 1587
all 1588
all 1589
imp 1425 1590
all 1591
all 1592
all 1593
all 1594
all 1595
all 1596
imp 1597 1597
hyp
mp 1441 1599 1599
spec 1440 1 1600
= 11 334
imp 1602 4
all 1603
imp 1604 4
imp 1605 647
all 1606
all 1607
all 1608
= 19 226
imp 1610 4
all 1611
imp 1612 4
v n28
= 19 1614
imp 1615 4
all 1616
imp 1617 4
imp 1618 117
all 1619
all 1620
v n26
s 1622
* 1623 0
s 1624
= 679 1625
imp 1626 4
all 1627
imp 1628 4
* 1 1625
+ 1630 27
= 17 1631
imp 1632 4
all 1633
imp 1634 4
imp 1635 4
imp 1629 1636
imp 1637 4
imp 1638 4
imp 1621 1639
imp 1640 4
imp 1641 4
imp 76 1642
imp 1643 4
imp 1644 4
all 1645
imp 1646 4
imp 1647 4
all 1648
imp 1649 4
imp 1650 896
imp 1651 4
imp 1652 4
all 1653
imp 1654 4
imp 1655 4
all 1656
imp 1657 4
imp 1658 4
all 1659
imp 1660 4
imp 1661 4
all 1662
imp 1663 4
imp 1664 4
all 1665
imp 1666 4
imp 670 1667
imp 1613 1668
all 1669
all 1670
imp 1650 959
imp 1672 4
imp 1673 4
all 1674
imp 1675 4
imp 1676 4
all 1677
imp 1678 4
imp 1679 4
all 1680
imp 1681 4
imp 1682 4
all 1683
imp 1684 4
imp 1685 4
all 1686
imp 1687 4
imp 932 1688
imp 1613 1689
all 1690
all 1691
+ 318 1
= 1693 229
imp 1694 4
all 1695
imp 1696 4
+ 234 12
= 17 1698
imp 1699 4
all 1700
imp 1701 4
imp 1702 4
imp 1697 1703
imp 1704 4
imp 1705 4
imp 223 1706
imp 1707 4
imp 1708 4
imp 76 1709
imp 1710 4
imp 1711 4
all 1712
imp 1713 4
imp 1714 4
all 1715
imp 1716 4
= 1018 334
imp 1718 4
all 1719
imp 1720 4
* 17 12
+ 1 1722
= 0 1723
imp 1249 1724
imp 1189 1725
imp 1721 1726
all 1727
all 1728
all 1729
imp 1730 4
imp 1717 1731
imp 1732 4
imp 1733 4
imp 1692 1734
imp 1735 4
imp 1736 4
imp 1671 1737
imp 1738 4
imp 1739 4
imp 1609 1740
imp 1741 4
imp 1742 4
all 1743
imp 1744 4
imp 1745 4
all 1746
imp 1747 4
imp 1748 4
all 1749
imp 1750 4
imp 1751 4
all 1752
imp 1753 4
* 18 264
s 1755
= 38 1756
imp 1757 4
all 1758
imp 1759 4
* 1 1756
+ 1761 0
= 332 1762
imp 1763 4
all 1764
imp 1765 4
imp 1766 4
imp 1760 1767
imp 1768 4
imp 1769 1341
imp 781 1770
all 1771
all 1772
imp 670 1380
imp 781 1774
all 1775
all 1776
= 1018 200
imp 1778 4
all 1779
imp 1780 4
* 121 226
s 1782
= 19 1783
imp 1784 4
all 1785
imp 1786 4
* 1 1783
+ 1788 17
= 334 1789
imp 1790 4
all 1791
imp 1792 4
imp 1793 4
imp 1787 1794
imp 1795 4
imp 1796 1156
imp 1797 4
imp 1798 4
all 1799
imp 1800 4
imp 1801 4
all 1802
imp 1803 4
imp 1804 534
imp 1805 4
imp 1806 4
imp 199 1807
imp 1808 4
imp 1809 4
all 1810
imp 1811 4
imp 1812 4
all 1813
imp 1814 4
imp 1041 1815
all 1816
imp 1817 4
imp 1037 1818
imp 1819 4
imp 1820 4
imp 165 1821
imp 1822 4
imp 1823 4
all 1824
imp 1825 4
imp 1826 4
all 1827
imp 1828 4
imp 1201 1178
imp 1830 4
imp 1831 4
imp 165 1832
imp 1833 4
imp 1834 4
all 1835
imp 1836 4
imp 1837 4
all 1838
imp 1839 4
+ 1 255
= 0 1841
imp 1389 1842
imp 1843 1396
imp 1844 4
imp 1840 1845
imp 1829 1846
imp 1781 1847
all 1848
all 1849
all 1850
imp 1851 4
imp 1777 1852
imp 1853 4
imp 1854 4
imp 1773 1855
imp 1856 4
imp 1857 4
imp 1754 1858
imp 1859 4
imp 1860 4
all 1861
imp 1862 4
imp 1863 4
all 1864
imp 1865 4
imp 1866 4
all 1867
imp 1868 4
imp 1869 4
all 1870
imp 1871 4
= 38 332
imp 1873 4
all 1874
imp 1875 4
* 121 332
s 1877
= 19 1878
imp 1879 4
all 1880
imp 1881 4
* 1 1878
+ 1883 17
= 255 1884
imp 1885 4
all 1886
imp 1887 4
imp 1888 4
imp 1882 1889
imp 1890 4
+ 990 1
= 1892 46
imp 1893 4
all 1894
imp 1895 4
imp 1896 325
= 1063 200
imp 1898 4
all 1899
imp 1900 4
= 1068 226
v n24
= 19 1903
imp 1904 4
all 1905
imp 1906 4
imp 1907 117
all 1908
all 1909
v n22
s 1911
* 1912 0
s 1913
= 122 1914
imp 1915 4
all 1916
imp 1917 4
* 1 1914
+ 1919 46
= 17 1920
imp 1921 4
all 1922
imp 1923 4
imp 1924 4
imp 1918 1925
imp 1926 4
imp 1927 4
imp 1910 1928
imp 1929 4
imp 1930 4
imp 76 1931
imp 1932 4
imp 1933 4
all 1934
imp 1935 4
imp 1936 4
all 1937
imp 1938 4
imp 1939 1130
imp 1940 4
imp 1941 4
imp 1902 1942
imp 1943 4
imp 1944 4
all 1945
imp 1946 4
imp 1947 4
all 1948
imp 1949 4
imp 1950 4
all 1951
imp 1952 4
imp 1953 4
all 1954
imp 1955 4
imp 1901 1956
imp 1957 4
imp 1897 1958
imp 1959 4
imp 1960 1153
imp 1961 4
imp 1962 4
imp 1891 1963
imp 1964 4
imp 1965 4
all 1966
imp 1967 4
imp 1968 4
all 1969
imp 1970 4
imp 1971 534
imp 1972 4
imp 1973 4
imp 199 1974
imp 1975 4
imp 1976 4
all 1977
imp 1978 4
imp 1979 4
all 1980
imp 1981 4
imp 1876 1982
all 1983
imp 1984 4
imp 1115 1985
imp 1986 4
imp 1987 4
imp 165 1988
imp 1989 4
imp 1990 4
all 1991
imp 1992 4
imp 1993 4
all 1994
imp 1995 4
= 11 1102
imp 1997 4
all 1998
imp 1999 4
+ 1107 9
= 17 2001
imp 2002 4
all 2003
imp 2004 4
imp 2005 4
imp 2000 2006
imp 2007 4
* 121 77
s 2009
= 19 2010
imp 2011 4
all 2012
imp 2013 4
* 1 2010
+ 2015 17
= 264 2016
imp 2017 4
all 2018
imp 2019 4
imp 2020 4
imp 2014 2021
imp 2022 4
imp 2023 1963
imp 2024 4
imp 2025 4
all 2026
imp 2027 4
imp 2028 4
all 2029
imp 2030 4
imp 2031 534
imp 2032 4
imp 2033 4
imp 199 2034
imp 2035 4
imp 2036 4
all 2037
imp 2038 4
imp 2039 4
all 2040
imp 2041 4
imp 1876 2042
all 2043
imp 2044 4
imp 2008 2045
imp 2046 4
imp 2047 4
imp 165 2048
imp 2049 4
imp 2050 4
all 2051
imp 2052 4
imp 2053 4
all 2054
imp 2055 4
= 123 59
+ 1 20
= 0 2058
imp 2057 2059
imp 2057 4
imp 2061 1394
imp 2062 4
imp 2060 2063
imp 2064 4
imp 2065 4
imp 2056 2066
imp 2067 4
imp 2068 4
imp 1996 2069
imp 2070 4
imp 2071 4
imp 1872 2072
imp 2073 4
imp 2074 4
all 2075
imp 2076 4
imp 2077 4
all 2078
imp 2079 4
imp 2080 4
all 2081
imp 2082 4
imp 2083 4
all 2084
imp 2085 4
imp 2086 4
all 2087
imp 2088 4
imp 2089 4
all 2090
imp 2091 4
imp 2092 4
all 2093
imp 2094 4
= 11 216
imp 2096 4
all 2097
imp 2098 4
imp 2099 647
all 2100
all 2101
all 2102
= 19 334
imp 2104 4
all 2105
imp 2106 4
v n29
= 19 2108
imp 2109 4
all 2110
imp 2111 4
imp 2112 117
all 2113
all 2114
v n27
s 2116
* 2117 0
s 2118
= 679 2119
imp 2120 4
all 2121
imp 2122 4
* 1 2119
+ 2124 27
= 17 2125
imp 2126 4
all 2127
imp 2128 4
imp 2129 4
imp 2123 2130
imp 2131 4
imp 2132 4
imp 2115 2133
imp 2134 4
imp 2135 4
imp 76 2136
imp 2137 4
imp 2138 4
all 2139
imp 2140 4
imp 2141 4
all 2142
imp 2143 4
imp 2144 896
imp 2145 4
imp 2146 4
all 2147
imp 2148 4
imp 2149 4
all 2150
imp 2151 4
imp 2152 4
all 2153
imp 2154 4
imp 2155 4
all 2156
imp 2157 4
imp 2158 4
all 2159
imp 2160 4
imp 670 2161
imp 2107 2162
all 2163
all 2164
imp 2144 959
imp 2166 4
imp 2167 4
all 2168
imp 2169 4
imp 2170 4
all 2171
imp 2172 4
imp 2173 4
all 2174
imp 2175 4
imp 2176 4
all 2177
imp 2178 4
imp 2179 4
all 2180
imp 2181 4
imp 932 2182
imp 2107 2183
all 2184
all 2185
= 19 1911
imp 2187 4
all 2188
imp 2189 4
imp 2190 117
all 2191
all 2192
* 335 0
s 2194
= 1693 2195
imp 2196 4
all 2197
imp 2198 4
* 1 2195
+ 2200 12
= 17 2201
imp 2202 4
all 2203
imp 2204 4
imp 2205 4
imp 2199 2206
imp 2207 4
imp 2208 4
imp 2193 2209
imp 2210 4
imp 2211 4
imp 76 2212
imp 2213 4
imp 2214 4
all 2215
imp 2216 4
imp 2217 4
all 2218
imp 2219 4
= 1018 216
imp 2221 4
all 2222
imp 2223 4
imp 2224 1726
all 2225
all 2226
all 2227
imp 2228 4
imp 2220 2229
imp 2230 4
imp 2231 4
imp 2186 2232
imp 2233 4
imp 2234 4
imp 2165 2235
imp 2236 4
imp 2237 4
imp 2103 2238
imp 2239 4
imp 2240 4
all 2241
imp 2242 4
imp 2243 4
all 2244
imp 2245 4
imp 2246 4
all 2247
imp 2248 4
imp 2249 4
all 2250
imp 2251 4
imp 655 1770
all 2253
all 2254
imp 655 1774
all 2256
all 2257
imp 1022 1847
all 2259
all 2260
all 2261
imp 2262 4
imp 2258 2263
imp 2264 4
imp 2265 4
imp 2255 2266
imp 2267 4
imp 2268 4
imp 2252 2269
imp 2270 4
imp 2271 4
all 2272
imp 2273 4
imp 2274 4
all 2275
imp 2276 4
imp 2277 4
all 2278
imp 2279 4
imp 2280 4
all 2281
imp 2282 4
s 332
* 2284 0
s 2285
= 167 2286
imp 2287 4
all 2288
imp 2289 4
* 1 2286
+ 2291 39
= 17 2292
imp 2293 4
all 2294
imp 2295 4
imp 2296 4
imp 2290 2297
imp 2298 4
= 38 255
imp 2300 4
all 2301
imp 2302 4
= 1693 46
imp 2304 4
all 2305
imp 2306 4
imp 2307 325
= 1063 12
imp 2309 4
all 2310
imp 2311 4
= 1068 334
= 122 681
imp 2314 4
all 2315
imp 2316 4
+ 686 46
= 17 2318
imp 2319 4
all 2320
imp 2321 4
imp 2322 4
imp 2317 2323
imp 2324 4
imp 2325 4
imp 677 2326
imp 2327 4
imp 2328 4
imp 76 2329
imp 2330 4
imp 2331 4
all 2332
imp 2333 4
imp 2334 4
all 2335
imp 2336 4
imp 2337 1130
imp 2338 4
imp 2339 4
imp 2313 2340
imp 2341 4
imp 2342 4
all 2343
imp 2344 4
imp 2345 4
all 2346
imp 2347 4
imp 2348 4
all 2349
imp 2350 4
imp 2351 4
all 2352
imp 2353 4
imp 2312 2354
imp 2355 4
imp 2308 2356
imp 2357 4
imp 2358 1153
imp 2359 4
imp 2360 4
imp 1891 2361
imp 2362 4
imp 2363 4
all 2364
imp 2365 4
imp 2366 4
all 2367
imp 2368 4
imp 2369 534
imp 2370 4
imp 2371 4
imp 199 2372
imp 2373 4
imp 2374 4
all 2375
imp 2376 4
imp 2377 4
all 2378
imp 2379 4
imp 2303 2380
all 2381
imp 2382 4
imp 2299 2383
imp 2384 4
imp 2385 4
imp 165 2386
imp 2387 4
imp 2388 4
all 2389
imp 2390 4
imp 2391 4
all 2392
imp 2393 4
= 11 2286
imp 2395 4
all 2396
imp 2397 4
+ 2291 9
= 17 2399
imp 2400 4
all 2401
imp 2402 4
imp 2403 4
imp 2398 2404
imp 2405 4
imp 2023 2361
imp 2407 4
imp 2408 4
all 2409
imp 2410 4
imp 2411 4
all 2412
imp 2413 4
imp 2414 534
imp 2415 4
imp 2416 4
imp 199 2417
imp 2418 4
imp 2419 4
all 2420
imp 2421 4
imp 2422 4
all 2423
imp 2424 4
imp 2303 2425
all 2426
imp 2427 4
imp 2406 2428
imp 2429 4
imp 2430 4
imp 165 2431
imp 2432 4
imp 2433 4
all 2434
imp 2435 4
imp 2436 4
all 2437
imp 2438 4
= 183 59
imp 2440 2059
imp 2440 4
imp 2442 1394
imp 2443 4
imp 2441 2444
imp 2445 4
imp 2446 4
imp 2439 2447
imp 2448 4
imp 2449 4
imp 2394 2450
imp 2451 4
imp 2452 4
imp 2283 2453
imp 2454 4
imp 2455 4
all 2456
imp 2457 4
imp 2458 4
all 2459
imp 2460 4
imp 2461 4
all 2462
imp 2463 4
imp 2464 4
all 2465
imp 2466 4
imp 2467 4
all 2468
imp 2469 4
imp 2470 4
all 2471
imp 2472 4
imp 2473 4
all 2474
imp 2475 4
= 11 1911
imp 2477 4
all 2478
imp 2479 4
imp 2480 647
all 2481
all 2482
all 2483
v n30
= 19 2485
imp 2486 4
all 2487
imp 2488 4
imp 2489 117
all 2490
all 2491
s 1614
* 2493 0
s 2494
= 679 2495
imp 2496 4
all 2497
imp 2498 4
* 1 2495
+ 2500 27
= 17 2501
imp 2502 4
all 2503
imp 2504 4
imp 2505 4
imp 2499 2506
imp 2507 4
imp 2508 4
imp 2492 2509
imp 2510 4
imp 2511 4
imp 76 2512
imp 2513 4
imp 2514 4
all 2515
imp 2516 4
imp 2517 4
all 2518
imp 2519 4
imp 2520 896
imp 2521 4
imp 2522 4
all 2523
imp 2524 4
imp 2525 4
all 2526
imp 2527 4
imp 2528 4
all 2529
imp 2530 4
imp 2531 4
all 2532
imp 2533 4
imp 2534 4
all 2535
imp 2536 4
imp 670 2537
imp 220 2538
all 2539
all 2540
imp 2520 959
imp 2542 4
imp 2543 4
all 2544
imp 2545 4
imp 2546 4
all 2547
imp 2548 4
imp 2549 4
all 2550
imp 2551 4
imp 2552 4
all 2553
imp 2554 4
imp 2555 4
all 2556
imp 2557 4
imp 932 2558
imp 220 2559
all 2560
all 2561
= 19 346
imp 2563 4
all 2564
imp 2565 4
imp 2566 117
all 2567
all 2568
s 216
* 2570 0
s 2571
= 1693 2572
imp 2573 4
all 2574
imp 2575 4
* 1 2572
+ 2577 12
= 17 2578
imp 2579 4
all 2580
imp 2581 4
imp 2582 4
imp 2576 2583
imp 2584 4
imp 2585 4
imp 2569 2586
imp 2587 4
imp 2588 4
imp 76 2589
imp 2590 4
imp 2591 4
all 2592
imp 2593 4
imp 2594 4
all 2595
imp 2596 4
= 1018 1911
imp 2598 4
all 2599
imp 2600 4
imp 2601 1726
all 2602
all 2603
all 2604
imp 2605 4
imp 2597 2606
imp 2607 4
imp 2608 4
imp 2562 2609
imp 2610 4
imp 2611 4
imp 2541 2612
imp 2613 4
imp 2614 4
imp 2484 2615
imp 2616 4
imp 2617 4
all 2618
imp 2619 4
imp 2620 4
all 2621
imp 2622 4
imp 2623 4
all 2624
imp 2625 4
imp 2626 4
all 2627
imp 2628 4
imp 379 1770
all 2630
all 2631
imp 379 1774
all 2633
all 2634
= 1018 981
imp 2636 4
all 2637
imp 2638 4
imp 2639 1847
all 2640
all 2641
all 2642
imp 2643 4
imp 2635 2644
imp 2645 4
imp 2646 4
imp 2632 2647
imp 2648 4
imp 2649 4
imp 2629 2650
imp 2651 4
imp 2652 4
all 2653
imp 2654 4
imp 2655 4
all 2656
imp 2657 4
imp 2658 4
all 2659
imp 2660 4
imp 2661 4
all 2662
imp 2663 4
= 38 572
imp 2665 4
all 2666
imp 2667 4
s 981
+ 2669 1
= 2670 46
imp 2671 4
all 2672
imp 2673 4
imp 2674 325
= 1063 981
imp 2676 4
all 2677
imp 2678 4
= 1068 216
= 19 1622
imp 2681 4
all 2682
imp 2683 4
imp 2684 117
all 2685
all 2686
s 1903
* 2688 0
s 2689
= 122 2690
imp 2691 4
all 2692
imp 2693 4
* 1 2690
+ 2695 46
= 17 2696
imp 2697 4
all 2698
imp 2699 4
imp 2700 4
imp 2694 2701
imp 2702 4
imp 2703 4
imp 2687 2704
imp 2705 4
imp 2706 4
imp 76 2707
imp 2708 4
imp 2709 4
all 2710
imp 2711 4
imp 2712 4
all 2713
imp 2714 4
imp 2715 1130
imp 2716 4
imp 2717 4
imp 2680 2718
imp 2719 4
imp 2720 4
all 2721
imp 2722 4
imp 2723 4
all 2724
imp 2725 4
imp 2726 4
all 2727
imp 2728 4
imp 2729 4
all 2730
imp 2731 4
imp 2679 2732
imp 2733 4
imp 2675 2734
imp 2735 4
imp 2736 1153
imp 2737 4
imp 2738 4
imp 1891 2739
imp 2740 4
imp 2741 4
all 2742
imp 2743 4
imp 2744 4
all 2745
imp 2746 4
imp 2747 534
imp 2748 4
imp 2749 4
imp 199 2750
imp 2751 4
imp 2752 4
all 2753
imp 2754 4
imp 2755 4
all 2756
imp 2757 4
imp 2668 2758
all 2759
imp 2760 4
imp 823 2761
imp 2762 4
imp 2763 4
imp 165 2764
imp 2765 4
imp 2766 4
all 2767
imp 2768 4
imp 2769 4
all 2770
imp 2771 4
= 11 786
imp 2773 4
all 2774
imp 2775 4
+ 791 9
= 17 2777
imp 2778 4
all 2779
imp 2780 4
imp 2781 4
imp 2776 2782
imp 2783 4
imp 2023 2739
imp 2785 4
imp 2786 4
all 2787
imp 2788 4
imp 2789 4
all 2790
imp 2791 4
imp 2792 534
imp 2793 4
imp 2794 4
imp 199 2795
imp 2796 4
imp 2797 4
all 2798
imp 2799 4
imp 2800 4
all 2801
imp 2802 4
imp 2668 2803
all 2804
imp 2805 4
imp 2784 2806
imp 2807 4
imp 2808 4
imp 165 2809
imp 2810 4
imp 2811 4
all 2812
imp 2813 4
imp 2814 4
all 2815
imp 2816 4
= 77 59
imp 2818 2059
imp 2818 4
imp 2820 1394
imp 2821 4
imp 2819 2822
imp 2823 4
imp 2824 4
imp 2817 2825
imp 2826 4
imp 2827 4
imp 2772 2828
imp 2829 4
imp 2830 4
imp 2664 2831
imp 2832 4
imp 2833 4
all 2834
imp 2835 4
imp 2836 4
all 2837
imp 2838 4
imp 2839 4
all 2840
imp 2841 4
imp 2842 4
all 2843
imp 2844 4
imp 2845 4
all 2846
imp 2847 4
imp 2848 4
all 2849
imp 2850 4
imp 2851 4
all 2852
imp 2853 4
= 11 346
imp 2855 4
all 2856
imp 2857 4
imp 2858 647
all 2859
all 2860
all 2861
v n31
= 19 2863
imp 2864 4
all 2865
imp 2866 4
imp 2867 117
all 2868
all 2869
s 2108
* 2871 0
s 2872
= 679 2873
imp 2874 4
all 2875
imp 2876 4
* 1 2873
+ 2878 27
= 17 2879
imp 2880 4
all 2881
imp 2882 4
imp 2883 4
imp 2877 2884
imp 2885 4
imp 2886 4
imp 2870 2887
imp 2888 4
imp 2889 4
imp 76 2890
imp 2891 4
imp 2892 4
all 2893
imp 2894 4
imp 2895 4
all 2896
imp 2897 4
imp 2898 896
imp 2899 4
imp 2900 4
all 2901
imp 2902 4
imp 2903 4
all 2904
imp 2905 4
imp 2906 4
all 2907
imp 2908 4
imp 2909 4
all 2910
imp 2911 4
imp 2912 4
all 2913
imp 2914 4
imp 670 2915
imp 2190 2916
all 2917
all 2918
imp 2898 959
imp 2920 4
imp 2921 4
all 2922
imp 2923 4
imp 2924 4
all 2925
imp 2926 4
imp 2927 4
all 2928
imp 2929 4
imp 2930 4
all 2931
imp 2932 4
imp 2933 4
all 2934
imp 2935 4
imp 932 2936
imp 2190 2937
all 2938
all 2939
= 1693 1914
imp 2941 4
all 2942
imp 2943 4
+ 1919 12
= 17 2945
imp 2946 4
all 2947
imp 2948 4
imp 2949 4
imp 2944 2950
imp 2951 4
imp 2952 4
imp 1910 2953
imp 2954 4
imp 2955 4
imp 76 2956
imp 2957 4
imp 2958 4
all 2959
imp 2960 4
imp 2961 4
all 2962
imp 2963 4
= 1018 346
imp 2965 4
all 2966
imp 2967 4
imp 2968 1726
all 2969
all 2970
all 2971
imp 2972 4
imp 2964 2973
imp 2974 4
imp 2975 4
imp 2940 2976
imp 2977 4
imp 2978 4
imp 2919 2979
imp 2980 4
imp 2981 4
imp 2862 2982
imp 2983 4
imp 2984 4
all 2985
imp 2986 4
imp 2987 4
all 2988
imp 2989 4
imp 2990 4
all 2991
imp 2992 4
imp 2993 4
all 2994
imp 2995 4
imp 985 1770
all 2997
all 2998
imp 985 1774
all 3000
all 3001
= 1018 226
imp 3003 4
all 3004
imp 3005 4
imp 3006 1847
all 3007
all 3008
all 3009
imp 3010 4
imp 3002 3011
imp 3012 4
imp 3013 4
imp 2999 3014
imp 3015 4
imp 3016 4
imp 2996 3017
imp 3018 4
imp 3019 4
all 3020
imp 3021 4
imp 3022 4
all 3023
imp 3024 4
imp 3025 4
all 3026
imp 3027 4
imp 3028 4
all 3029
imp 3030 4
s 572
* 3032 0
s 3033
= 167 3034
imp 3035 4
all 3036
imp 3037 4
* 1 3034
+ 3039 39
= 17 3040
imp 3041 4
all 3042
imp 3043 4
imp 3044 4
imp 3038 3045
imp 3046 4
= 38 383
imp 3048 4
all 3049
imp 3050 4
+ 227 1
= 3052 46
imp 3053 4
all 3054
imp 3055 4
imp 3056 325
= 1063 226
imp 3058 4
all 3059
imp 3060 4
= 1068 1911
= 19 2116
imp 3063 4
all 3064
imp 3065 4
imp 3066 117
all 3067
all 3068
* 338 0
s 3070
= 122 3071
imp 3072 4
all 3073
imp 3074 4
* 1 3071
+ 3076 46
= 17 3077
imp 3078 4
all 3079
imp 3080 4
imp 3081 4
imp 3075 3082
imp 3083 4
imp 3084 4
imp 3069 3085
imp 3086 4
imp 3087 4
imp 76 3088
imp 3089 4
imp 3090 4
all 3091
imp 3092 4
imp 3093 4
all 3094
imp 3095 4
imp 3096 1130
imp 3097 4
imp 3098 4
imp 3062 3099
imp 3100 4
imp 3101 4
all 3102
imp 3103 4
imp 3104 4
all 3105
imp 3106 4
imp 3107 4
all 3108
imp 3109 4
imp 3110 4
all 3111
imp 3112 4
imp 3061 3113
imp 3114 4
imp 3057 3115
imp 3116 4
imp 3117 1153
imp 3118 4
imp 3119 4
imp 1891 3120
imp 3121 4
imp 3122 4
all 3123
imp 3124 4
imp 3125 4
all 3126
imp 3127 4
imp 3128 534
imp 3129 4
imp 3130 4
imp 199 3131
imp 3132 4
imp 3133 4
all 3134
imp 3135 4
imp 3136 4
all 3137
imp 3138 4
imp 3051 3139
all 3140
imp 3141 4
imp 3047 3142
imp 3143 4
imp 3144 4
imp 165 3145
imp 3146 4
imp 3147 4
all 3148
imp 3149 4
imp 3150 4
all 3151
imp 3152 4
= 11 3034
imp 3154 4
all 3155
imp 3156 4
+ 3039 9
= 17 3158
imp 3159 4
all 3160
imp 3161 4
imp 3162 4
imp 3157 3163
imp 3164 4
imp 2023 3120
imp 3166 4
imp 3167 4
all 3168
imp 3169 4
imp 3170 4
all 3171
imp 3172 4
imp 3173 534
imp 3174 4
imp 3175 4
imp 199 3176
imp 3177 4
imp 3178 4
all 3179
imp 3180 4
imp 3181 4
all 3182
imp 3183 4
imp 3051 3184
all 3185
imp 3186 4
imp 3165 3187
imp 3188 4
imp 3189 4
imp 165 3190
imp 3191 4
imp 3192 4
all 3193
imp 3194 4
imp 3195 4
all 3196
imp 3197 4
= 264 59
imp 3199 2059
imp 3199 4
imp 3201 1394
imp 3202 4
imp 3200 3203
imp 3204 4
imp 3205 4
imp 3198 3206
imp 3207 4
imp 3208 4
imp 3153 3209
imp 3210 4
imp 3211 4
imp 3031 3212
imp 3213 4
imp 3214 4
all 3215
imp 3216 4
imp 3217 4
all 3218
imp 3219 4
imp 3220 4
all 3221
imp 3222 4
imp 3223 4
all 3224
imp 3225 4
imp 3226 4
all 3227
imp 3228 4
imp 3229 4
all 3230
imp 3231 4
imp 3232 4
all 3233
imp 3234 4
= 11 1903
imp 3236 4
all 3237
imp 3238 4
imp 3239 647
all 3240
all 3241
all 3242
v n32
= 19 3244
imp 3245 4
all 3246
imp 3247 4
imp 3248 117
all 3249
all 3250
s 2485
* 3252 0
s 3253
= 679 3254
imp 3255 4
all 3256
imp 3257 4
* 1 3254
+ 3259 27
= 17 3260
imp 3261 4
all 3262
imp 3263 4
imp 3264 4
imp 3258 3265
imp 3266 4
imp 3267 4
imp 3251 3268
imp 3269 4
imp 3270 4
imp 76 3271
imp 3272 4
imp 3273 4
all 3274
imp 3275 4
imp 3276 4
all 3277
imp 3278 4
imp 3279 896
imp 3280 4
imp 3281 4
all 3282
imp 3283 4
imp 3284 4
all 3285
imp 3286 4
imp 3287 4
all 3288
imp 3289 4
imp 3290 4
all 3291
imp 3292 4
imp 3293 4
all 3294
imp 3295 4
imp 670 3296
imp 2566 3297
all 3298
all 3299
imp 3279 959
imp 3301 4
imp 3302 4
all 3303
imp 3304 4
imp 3305 4
all 3306
imp 3307 4
imp 3308 4
all 3309
imp 3310 4
imp 3311 4
all 3312
imp 3313 4
imp 3314 4
all 3315
imp 3316 4
imp 932 3317
imp 2566 3318
all 3319
all 3320
= 1693 681
imp 3322 4
all 3323
imp 3324 4
+ 686 12
= 17 3326
imp 3327 4
all 3328
imp 3329 4
imp 3330 4
imp 3325 3331
imp 3332 4
imp 3333 4
imp 677 3334
imp 3335 4
imp 3336 4
imp 76 3337
imp 3338 4
imp 3339 4
all 3340
imp 3341 4
imp 3342 4
all 3343
imp 3344 4
= 1018 1903
imp 3346 4
all 3347
imp 3348 4
imp 3349 1726
all 3350
all 3351
all 3352
imp 3353 4
imp 3345 3354
imp 3355 4
imp 3356 4
imp 3321 3357
imp 3358 4
imp 3359 4
imp 3300 3360
imp 3361 4
imp 3362 4
imp 3243 3363
imp 3364 4
imp 3365 4
all 3366
imp 3367 4
imp 3368 4
all 3369
imp 3370 4
imp 3371 4
all 3372
imp 3373 4
imp 3374 4
all 3375
imp 3376 4
imp 1613 1770
all 3378
all 3379
imp 1613 1774
all 3381
all 3382
imp 1721 1847
all 3384
all 3385
all 3386
imp 3387 4
imp 3383 3388
imp 3389 4
imp 3390 4
imp 3380 3391
imp 3392 4
imp 3393 4
imp 3377 3394
imp 3395 4
imp 3396 4
all 3397
imp 3398 4
imp 3399 4
all 3400
imp 3401 4
imp 3402 4
all 3403
imp 3404 4
imp 3405 4
all 3406
imp 3407 4
= 38 200
imp 3409 4
all 3410
imp 3411 4
+ 335 1
= 3413 46
imp 3414 4
all 3415
imp 3416 4
imp 3417 325
= 1063 334
imp 3419 4
all 3420
imp 3421 4
= 1068 346
= 122 1625
imp 3424 4
all 3425
imp 3426 4
+ 1630 46
= 17 3428
imp 3429 4
all 3430
imp 3431 4
imp 3432 4
imp 3427 3433
imp 3434 4
imp 3435 4
imp 1621 3436
imp 3437 4
imp 3438 4
imp 76 3439
imp 3440 4
imp 3441 4
all 3442
imp 3443 4
imp 3444 4
all 3445
imp 3446 4
imp 3447 1130
imp 3448 4
imp 3449 4
imp 3423 3450
imp 3451 4
imp 3452 4
all 3453
imp 3454 4
imp 3455 4
all 3456
imp 3457 4
imp 3458 4
all 3459
imp 3460 4
imp 3461 4
all 3462
imp 3463 4
imp 3422 3464
imp 3465 4
imp 3418 3466
imp 3467 4
imp 3468 1153
imp 3469 4
imp 3470 4
imp 1891 3471
imp 3472 4
imp 3473 4
all 3474
imp 3475 4
imp 3476 4
all 3477
imp 3478 4
imp 3479 534
imp 3480 4
imp 3481 4
imp 199 3482
imp 3483 4
imp 3484 4
all 3485
imp 3486 4
imp 3487 4
all 3488
imp 3489 4
imp 3412 3490
all 3491
imp 3492 4
imp 399 3493
imp 3494 4
imp 3495 4
imp 165 3496
imp 3497 4
imp 3498 4
all 3499
imp 3500 4
imp 3501 4
all 3502
imp 3503 4
= 11 386
imp 3505 4
all 3506
imp 3507 4
+ 391 9
= 17 3509
imp 3510 4
all 3511
imp 3512 4
imp 3513 4
imp 3508 3514
imp 3515 4
imp 2023 3471
imp 3517 4
imp 3518 4
all 3519
imp 3520 4
imp 3521 4
all 3522
imp 3523 4
imp 3524 534
imp 3525 4
imp 3526 4
imp 199 3527
imp 3528 4
imp 3529 4
all 3530
imp 3531 4
imp 3532 4
all 3533
imp 3534 4
imp 3412 3535
all 3536
imp 3537 4
imp 3516 3538
imp 3539 4
imp 3540 4
imp 165 3541
imp 3542 4
imp 3543 4
all 3544
imp 3545 4
imp 3546 4
all 3547
imp 3548 4
= 332 59
imp 3550 2059
imp 3550 4
imp 3552 1394
imp 3553 4
imp 3551 3554
imp 3555 4
imp 3556 4
imp 3549 3557
imp 3558 4
imp 3559 4
imp 3504 3560
imp 3561 4
imp 3562 4
imp 3408 3563
imp 3564 4
imp 3565 4
all 3566
imp 3567 4
imp 3568 4
all 3569
imp 3570 4
imp 3571 4
all 3572
imp 3573 4
imp 3574 4
all 3575
imp 3576 4
imp 3577 4
all 3578
imp 3579 4
imp 3580 4
all 3581
imp 3582 4
imp 3583 4
all 3584
imp 3585 4
* 714 0
s 3587
= 11 3588
imp 3589 4
all 3590
imp 3591 4
* 1 3588
+ 3593 9
= 17 3594
imp 3595 4
all 3596
imp 3597 4
imp 3598 4
imp 3592 3599
imp 3600 4
= 38 77
imp 3602 4
all 3603
imp 3604 4
+ 3032 1
= 3606 46
imp 3607 4
all 3608
imp 3609 4
imp 3610 325
= 1063 572
imp 3612 4
all 3613
imp 3614 4
= 1068 12
= 122 2195
imp 3617 4
all 3618
imp 3619 4
+ 2200 46
= 17 3621
imp 3622 4
all 3623
imp 3624 4
imp 3625 4
imp 3620 3626
imp 3627 4
imp 3628 4
imp 2193 3629
imp 3630 4
imp 3631 4
imp 76 3632
imp 3633 4
imp 3634 4
all 3635
imp 3636 4
imp 3637 4
all 3638
imp 3639 4
imp 3640 1130
imp 3641 4
imp 3642 4
imp 3616 3643
imp 3644 4
imp 3645 4
all 3646
imp 3647 4
imp 3648 4
all 3649
imp 3650 4
imp 3651 4
all 3652
imp 3653 4
imp 3654 4
all 3655
imp 3656 4
imp 3615 3657
imp 3658 4
imp 3611 3659
imp 3660 4
imp 3661 1153
imp 3662 4
imp 3663 4
imp 1472 3664
imp 3665 4
imp 3666 4
all 3667
imp 3668 4
imp 3669 4
all 3670
imp 3671 4
imp 3672 534
imp 3673 4
imp 3674 4
imp 199 3675
imp 3676 4
imp 3677 4
all 3678
imp 3679 4
imp 3680 4
all 3681
imp 3682 4
imp 3605 3683
all 3684
imp 3685 4
imp 3601 3686
imp 3687 4
imp 3688 4
imp 165 3689
imp 3690 4
imp 3691 4
all 3692
imp 3693 4
imp 3694 4
all 3695
imp 3696 4
imp 3697 4
all 3698
= 989 46
imp 3700 4
all 3701
imp 3702 4
imp 3703 325
= 1063 383
imp 3705 4
all 3706
imp 3707 4
= 1068 981
= 122 2572
imp 3710 4
all 3711
imp 3712 4
+ 2577 46
= 17 3714
imp 3715 4
all 3716
imp 3717 4
imp 3718 4
imp 3713 3719
imp 3720 4
imp 3721 4
imp 2569 3722
imp 3723 4
imp 3724 4
imp 76 3725
imp 3726 4
imp 3727 4
all 3728
imp 3729 4
imp 3730 4
all 3731
imp 3732 4
imp 3733 1130
imp 3734 4
imp 3735 4
imp 3709 3736
imp 3737 4
imp 3738 4
all 3739
imp 3740 4
imp 3741 4
all 3742
imp 3743 4
imp 3744 4
all 3745
imp 3746 4
imp 3747 4
all 3748
imp 3749 4
imp 3708 3750
imp 3751 4
imp 3704 3752
imp 3753 4
imp 3754 1153
imp 3755 4
imp 3756 4
imp 1891 3757
imp 3758 4
imp 3759 4
all 3760
imp 3761 4
imp 3762 4
all 3763
imp 3764 4
imp 3765 534
imp 3766 4
imp 3767 4
imp 199 3768
imp 3769 4
imp 3770 4
all 3771
imp 3772 4
imp 3773 4
all 3774
imp 3775 4
imp 752 3776
all 3777
imp 3778 4
imp 1457 3779
imp 3780 4
imp 3781 4
imp 165 3782
imp 3783 4
imp 3784 4
all 3785
imp 3786 4
imp 3787 4
all 3788
imp 3789 4
imp 3790 4
all 3791
imp 3792 4
imp 752 1551
all 3794
imp 3795 4
imp 1457 3796
imp 3797 4
imp 3798 4
imp 165 3799
imp 3800 4
imp 3801 4
all 3802
imp 3803 4
imp 3804 4
all 3805
imp 3806 4
imp 3807 4
all 3808
imp 3809 4
all 3810
= 383 1465
imp 3812 4
all 3813
imp 3814 4
imp 3815 4
imp 1463 3816
imp 3817 4
imp 3818 1156
imp 3819 4
imp 3820 4
all 3821
imp 3822 4
imp 3823 4
all 3824
imp 3825 4
imp 3826 534
imp 3827 4
imp 3828 4
imp 199 3829
imp 3830 4
imp 3831 4
all 3832
imp 3833 4
imp 3834 4
all 3835
imp 3836 4
imp 752 3837
all 3838
imp 3839 4
imp 1457 3840
imp 3841 4
imp 3842 4
imp 165 3843
imp 3844 4
imp 3845 4
all 3846
imp 3847 4
imp 3848 4
all 3849
imp 3850 4
imp 3851 4
all 3852
imp 3853 4
all 3854
all 3855
mp 1512 1599 1599
spec 1511 9 3857
spec 3856 17 3858
spec 3811 46 3859
spec 3793 46 3860
= 11 337
imp 3862 4
all 3863
imp 3864 4
imp 3865 647
all 3866
all 3867
all 3868
v n33
= 19 3870
imp 3871 4
all 3872
imp 3873 4
imp 3874 117
all 3875
all 3876
s 2863
* 3878 0
s 3879
= 679 3880
imp 3881 4
all 3882
imp 3883 4
* 1 3880
+ 3885 27
= 17 3886
imp 3887 4
all 3888
imp 3889 4
imp 3890 4
imp 3884 3891
imp 3892 4
imp 3893 4
imp 3877 3894
imp 3895 4
imp 3896 4
imp 76 3897
imp 3898 4
imp 3899 4
all 3900
imp 3901 4
imp 3902 4
all 3903
imp 3904 4
imp 3905 896
imp 3906 4
imp 3907 4
all 3908
imp 3909 4
imp 3910 4
all 3911
imp 3912 4
imp 3913 4
all 3914
imp 3915 4
imp 3916 4
all 3917
imp 3918 4
imp 3919 4
all 3920
imp 3921 4
imp 670 3922
imp 1907 3923
all 3924
all 3925
imp 3905 959
imp 3927 4
imp 3928 4
all 3929
imp 3930 4
imp 3931 4
all 3932
imp 3933 4
imp 3934 4
all 3935
imp 3936 4
imp 3937 4
all 3938
imp 3939 4
imp 3940 4
all 3941
imp 3942 4
imp 932 3943
imp 1907 3944
all 3945
all 3946
= 1693 2690
imp 3948 4
all 3949
imp 3950 4
+ 2695 12
= 17 3952
imp 3953 4
all 3954
imp 3955 4
imp 3956 4
imp 3951 3957
imp 3958 4
imp 3959 4
imp 2687 3960
imp 3961 4
imp 3962 4
imp 76 3963
imp 3964 4
imp 3965 4
all 3966
imp 3967 4
imp 3968 4
all 3969
imp 3970 4
= 1018 337
imp 3972 4
all 3973
imp 3974 4
imp 3975 1726
all 3976
all 3977
all 3978
imp 3979 4
imp 3971 3980
imp 3981 4
imp 3982 4
imp 3947 3983
imp 3984 4
imp 3985 4
imp 3926 3986
imp 3987 4
imp 3988 4
imp 3869 3989
imp 3990 4
imp 3991 4
all 3992
imp 3993 4
imp 3994 4
all 3995
imp 3996 4
imp 3997 4
all 3998
imp 3999 4
imp 4000 4
all 4001
imp 4002 4
imp 2107 1770
all 4004
all 4005
imp 2107 1774
all 4007
all 4008
imp 2224 1847
all 4010
all 4011
all 4012
imp 4013 4
imp 4009 4014
imp 4015 4
imp 4016 4
imp 4006 4017
imp 4018 4
imp 4019 4
imp 4003 4020
imp 4021 4
imp 4022 4
all 4023
imp 4024 4
imp 4025 4
all 4026
imp 4027 4
imp 4028 4
all 4029
imp 4030 4
imp 4031 4
all 4032
imp 4033 4
= 167 992
imp 4035 4
all 4036
imp 4037 4
+ 997 39
= 17 4039
imp 4040 4
all 4041
imp 4042 4
imp 4043 4
imp 4038 4044
imp 4045 4
= 38 12
imp 4047 4
all 4048
imp 4049 4
+ 2570 1
= 4051 46
imp 4052 4
all 4053
imp 4054 4
imp 4055 325
= 1063 216
imp 4057 4
all 4058
imp 4059 4
= 1068 1903
= 122 2119
imp 4062 4
all 4063
imp 4064 4
+ 2124 46
= 17 4066
imp 4067 4
all 4068
imp 4069 4
imp 4070 4
imp 4065 4071
imp 4072 4
imp 4073 4
imp 2115 4074
imp 4075 4
imp 4076 4
imp 76 4077
imp 4078 4
imp 4079 4
all 4080
imp 4081 4
imp 4082 4
all 4083
imp 4084 4
imp 4085 1130
imp 4086 4
imp 4087 4
imp 4061 4088
imp 4089 4
imp 4090 4
all 4091
imp 4092 4
imp 4093 4
all 4094
imp 4095 4
imp 4096 4
all 4097
imp 4098 4
imp 4099 4
all 4100
imp 4101 4
imp 4060 4102
imp 4103 4
imp 4056 4104
imp 4105 4
imp 4106 1153
imp 4107 4
imp 4108 4
imp 1891 4109
imp 4110 4
imp 4111 4
all 4112
imp 4113 4
imp 4114 4
all 4115
imp 4116 4
imp 4117 534
imp 4118 4
imp 4119 4
imp 199 4120
imp 4121 4
imp 4122 4
all 4123
imp 4124 4
imp 4125 4
all 4126
imp 4127 4
imp 4050 4128
all 4129
imp 4130 4
imp 4046 4131
imp 4132 4
imp 4133 4
imp 165 4134
imp 4135 4
imp 4136 4
all 4137
imp 4138 4
imp 4139 4
all 4140
imp 4141 4
= 11 992
imp 4143 4
all 4144
imp 4145 4
+ 997 9
= 17 4147
imp 4148 4
all 4149
imp 4150 4
imp 4151 4
imp 4146 4152
imp 4153 4
imp 2023 4109
imp 4155 4
imp 4156 4
all 4157
imp 4158 4
imp 4159 4
all 4160
imp 4161 4
imp 4162 534
imp 4163 4
imp 4164 4
imp 199 4165
imp 4166 4
imp 4167 4
all 4168
imp 4169 4
imp 4170 4
all 4171
imp 4172 4
imp 4050 4173
all 4174
imp 4175 4
imp 4154 4176
imp 4177 4
imp 4178 4
imp 165 4179
imp 4180 4
imp 4181 4
all 4182
imp 4183 4
imp 4184 4
all 4185
imp 4186 4
= 255 59
imp 4188 2059
imp 4188 4
imp 4190 1394
imp 4191 4
imp 4189 4192
imp 4193 4
imp 4194 4
imp 4187 4195
imp 4196 4
imp 4197 4
imp 4142 4198
imp 4199 4
imp 4200 4
imp 4034 4201
imp 4202 4
imp 4203 4
all 4204
imp 4205 4
imp 4206 4
all 4207
imp 4208 4
imp 4209 4
all 4210
imp 4211 4
imp 4212 4
all 4213
imp 4214 4
imp 4215 4
all 4216
imp 4217 4
imp 4218 4
all 4219
imp 4220 4
imp 4221 4
all 4222
imp 4223 4
* 78 0
s 4225
= 11 4226
imp 4227 4
all 4228
imp 4229 4
* 1 4226
+ 4231 9
= 17 4232
imp 4233 4
all 4234
imp 4235 4
imp 4236 4
imp 4230 4237
imp 4238 4
= 38 264
imp 4240 4
all 4241
imp 4242 4
imp 2023 3757
imp 4244 4
imp 4245 4
all 4246
imp 4247 4
imp 4248 4
all 4249
imp 4250 4
imp 4251 534
imp 4252 4
imp 4253 4
imp 199 4254
imp 4255 4
imp 4256 4
all 4257
imp 4258 4
imp 4259 4
all 4260
imp 4261 4
imp 4243 4262
all 4263
imp 4264 4
imp 4239 4265
imp 4266 4
imp 4267 4
imp 165 4268
imp 4269 4
imp 4270 4
all 4271
imp 4272 4
imp 4273 4
all 4274
imp 4275 4
imp 4276 4
all 4277
imp 1472 1963
imp 4279 4
imp 4280 4
all 4281
imp 4282 4
imp 4283 4
all 4284
imp 4285 4
imp 4286 534
imp 4287 4
imp 4288 4
imp 199 4289
imp 4290 4
imp 4291 4
all 4292
imp 4293 4
imp 4294 4
all 4295
imp 4296 4
imp 752 4297
all 4298
imp 4299 4
imp 1457 4300
imp 4301 4
imp 4302 4
imp 165 4303
imp 4304 4
imp 4305 4
all 4306
imp 4307 4
imp 4308 4
all 4309
imp 4310 4
imp 4311 4
all 4312
imp 4313 4
imp 1891 1156
imp 4315 4
imp 4316 4
all 4317
imp 4318 4
imp 4319 4
all 4320
imp 4321 4
imp 4322 534
imp 4323 4
imp 4324 4
imp 199 4325
imp 4326 4
imp 4327 4
all 4328
imp 4329 4
imp 4330 4
all 4331
imp 4332 4
imp 752 4333
all 4334
imp 4335 4
imp 1457 4336
imp 4337 4
imp 4338 4
imp 165 4339
imp 4340 4
imp 4341 4
all 4342
imp 4343 4
imp 4344 4
all 4345
imp 4346 4
imp 4347 4
all 4348
imp 4349 4
all 4350
= 572 1465
imp 4352 4
all 4353
imp 4354 4
imp 4355 4
imp 1463 4356
imp 4357 4
imp 4358 1156
imp 4359 4
imp 4360 4
all 4361
imp 4362 4
imp 4363 4
all 4364
imp 4365 4
imp 4366 534
imp 4367 4
imp 4368 4
imp 199 4369
imp 4370 4
imp 4371 4
all 4372
imp 4373 4
imp 4374 4
all 4375
imp 4376 4
imp 752 4377
all 4378
imp 4379 4
imp 1457 4380
imp 4381 4
imp 4382 4
imp 165 4383
imp 4384 4
imp 4385 4
all 4386
imp 4387 4
imp 4388 4
all 4389
imp 4390 4
imp 4391 4
all 4392
imp 4393 4
all 4394
all 4395
spec 1511 17 3857
spec 4396 0 4397
spec 4351 20 4398
spec 4314 20 4399
= 11 1622
imp 4401 4
all 4402
imp 4403 4
imp 4404 647
all 4405
all 4406
all 4407
v n34
= 19 4409
imp 4410 4
all 4411
imp 4412 4
imp 4413 117
all 4414
all 4415
s 3244
* 4417 0
s 4418
= 679 4419
imp 4420 4
all 4421
imp 4422 4
* 1 4419
+ 4424 27
= 17 4425
imp 4426 4
all 4427
imp 4428 4
imp 4429 4
imp 4423 4430
imp 4431 4
imp 4432 4
imp 4416 4433
imp 4434 4
imp 4435 4
imp 76 4436
imp 4437 4
imp 4438 4
all 4439
imp 4440 4
imp 4441 4
all 4442
imp 4443 4
imp 4444 896
imp 4445 4
imp 4446 4
all 4447
imp 4448 4
imp 4449 4
all 4450
imp 4451 4
imp 4452 4
all 4453
imp 4454 4
imp 4455 4
all 4456
imp 4457 4
imp 4458 4
all 4459
imp 4460 4
imp 670 4461
imp 674 4462
all 4463
all 4464
imp 4444 959
imp 4466 4
imp 4467 4
all 4468
imp 4469 4
imp 4470 4
all 4471
imp 4472 4
imp 4473 4
all 4474
imp 4475 4
imp 4476 4
all 4477
imp 4478 4
imp 4479 4
all 4480
imp 4481 4
imp 932 4482
imp 674 4483
all 4484
all 4485
= 1693 3071
imp 4487 4
all 4488
imp 4489 4
+ 3076 12
= 17 4491
imp 4492 4
all 4493
imp 4494 4
imp 4495 4
imp 4490 4496
imp 4497 4
imp 4498 4
imp 3069 4499
imp 4500 4
imp 4501 4
imp 76 4502
imp 4503 4
imp 4504 4
all 4505
imp 4506 4
imp 4507 4
all 4508
imp 4509 4
= 1018 1622
imp 4511 4
all 4512
imp 4513 4
imp 4514 1726
all 4515
all 4516
all 4517
imp 4518 4
imp 4510 4519
imp 4520 4
imp 4521 4
imp 4486 4522
imp 4523 4
imp 4524 4
imp 4465 4525
imp 4526 4
imp 4527 4
imp 4408 4528
imp 4529 4
imp 4530 4
all 4531
imp 4532 4
imp 4533 4
all 4534
imp 4535 4
imp 4536 4
all 4537
imp 4538 4
imp 4539 4
all 4540
imp 4541 4
imp 220 1770
all 4543
all 4544
imp 220 1774
all 4546
all 4547
imp 2601 1847
all 4549
all 4550
all 4551
imp 4552 4
imp 4548 4553
imp 4554 4
imp 4555 4
imp 4545 4556
imp 4557 4
imp 4558 4
imp 4542 4559
imp 4560 4
imp 4561 4
all 4562
imp 4563 4
imp 4564 4
all 4565
imp 4566 4
imp 4567 4
all 4568
imp 4569 4
imp 4570 4
all 4571
imp 4572 4
* 318 0
s 4574
= 167 4575
imp 4576 4
all 4577
imp 4578 4
* 1 4575
+ 4580 39
= 17 4581
imp 4582 4
all 4583
imp 4584 4
imp 4585 4
imp 4579 4586
imp 4587 4
= 38 981
imp 4589 4
all 4590
imp 4591 4
+ 1912 1
= 4593 46
imp 4594 4
all 4595
imp 4596 4
imp 4597 325
= 1063 1911
imp 4599 4
all 4600
imp 4601 4
= 1068 337
= 122 2495
imp 4604 4
all 4605
imp 4606 4
+ 2500 46
= 17 4608
imp 4609 4
all 4610
imp 4611 4
imp 4612 4
imp 4607 4613
imp 4614 4
imp 4615 4
imp 2492 4616
imp 4617 4
imp 4618 4
imp 76 4619
imp 4620 4
imp 4621 4
all 4622
imp 4623 4
imp 4624 4
all 4625
imp 4626 4
imp 4627 1130
imp 4628 4
imp 4629 4
imp 4603 4630
imp 4631 4
imp 4632 4
all 4633
imp 4634 4
imp 4635 4
all 4636
imp 4637 4
imp 4638 4
all 4639
imp 4640 4
imp 4641 4
all 4642
imp 4643 4
imp 4602 4644
imp 4645 4
imp 4598 4646
imp 4647 4
imp 4648 1153
imp 4649 4
imp 4650 4
imp 1891 4651
imp 4652 4
imp 4653 4
all 4654
imp 4655 4
imp 4656 4
all 4657
imp 4658 4
imp 4659 534
imp 4660 4
imp 4661 4
imp 199 4662
imp 4663 4
imp 4664 4
all 4665
imp 4666 4
imp 4667 4
all 4668
imp 4669 4
imp 4592 4670
all 4671
imp 4672 4
imp 4588 4673
imp 4674 4
imp 4675 4
imp 165 4676
imp 4677 4
imp 4678 4
all 4679
imp 4680 4
imp 4681 4
all 4682
imp 4683 4
= 11 4575
imp 4685 4
all 4686
imp 4687 4
+ 4580 9
= 17 4689
imp 4690 4
all 4691
imp 4692 4
imp 4693 4
imp 4688 4694
imp 4695 4
imp 2023 4651
imp 4697 4
imp 4698 4
all 4699
imp 4700 4
imp 4701 4
all 4702
imp 4703 4
imp 4704 534
imp 4705 4
imp 4706 4
imp 199 4707
imp 4708 4
imp 4709 4
all 4710
imp 4711 4
imp 4712 4
all 4713
imp 4714 4
imp 4592 4715
all 4716
imp 4717 4
imp 4696 4718
imp 4719 4
imp 4720 4
imp 165 4721
imp 4722 4
imp 4723 4
all 4724
imp 4725 4
imp 4726 4
all 4727
imp 4728 4
= 572 59
imp 4730 2059
imp 4730 4
imp 4732 1394
imp 4733 4
imp 4731 4734
imp 4735 4
imp 4736 4
imp 4729 4737
imp 4738 4
imp 4739 4
imp 4684 4740
imp 4741 4
imp 4742 4
imp 4573 4743
imp 4744 4
imp 4745 4
all 4746
imp 4747 4
imp 4748 4
all 4749
imp 4750 4
imp 4751 4
all 4752
imp 4753 4
imp 4754 4
all 4755
imp 4756 4
imp 4757 4
all 4758
imp 4759 4
imp 4760 4
all 4761
imp 4762 4
imp 4763 4
all 4764
imp 4765 4
+ 347 1
= 4767 2690
imp 4768 4
all 4769
imp 4770 4
+ 2695 346
= 17 4772
imp 4773 4
all 4774
imp 4775 4
imp 4776 4
imp 4771 4777
imp 4778 4
imp 4779 4
imp 2687 4780
imp 4781 4
imp 4782 4
imp 76 4783
imp 4784 4
imp 4785 4
all 4786
imp 4787 4
imp 4788 4
all 4789
imp 4790 4
* 17 346
+ 1 4792
= 0 4793
imp 1249 4794
imp 1189 4795
imp 3975 4796
all 4797
all 4798
all 4799
imp 4800 4
imp 4791 4801
imp 4802 4
imp 4803 4
imp 3947 4804
imp 4805 4
imp 4806 4
imp 3926 4807
imp 4808 4
imp 4809 4
imp 3869 4810
imp 4811 4
imp 4812 4
all 4813
imp 4814 4
imp 4815 4
all 4816
imp 4817 4
imp 4818 4
all 4819
imp 4820 4
imp 4821 4
all 4822
imp 4823 4
+ 1 226
= 0 4825
imp 1389 4826
imp 4827 1396
imp 4828 4
imp 1840 4829
imp 1829 4830
imp 2224 4831
all 4832
all 4833
all 4834
imp 4835 4
imp 4009 4836
imp 4837 4
imp 4838 4
imp 4006 4839
imp 4840 4
imp 4841 4
imp 4824 4842
imp 4843 4
imp 4844 4
all 4845
imp 4846 4
imp 4847 4
all 4848
imp 4849 4
imp 4850 4
all 4851
imp 4852 4
imp 4853 4
all 4854
imp 4855 4
+ 1 332
= 0 4857
imp 4188 4858
imp 4859 4192
imp 4860 4
imp 4861 4
imp 4187 4862
imp 4863 4
imp 4864 4
imp 4142 4865
imp 4866 4
imp 4867 4
imp 4856 4868
imp 4869 4
imp 4870 4
all 4871
imp 4872 4
imp 4873 4
all 4874
imp 4875 4
imp 4876 4
all 4877
imp 4878 4
imp 4879 4
all 4880
imp 4881 4
imp 4882 4
all 4883
imp 4884 4
imp 4885 4
all 4886
imp 4887 4
spec 4764 20 1599
= 4593 681
imp 4890 4
all 4891
imp 4892 4
+ 686 1911
= 17 4894
imp 4895 4
all 4896
imp 4897 4
imp 4898 4
imp 4893 4899
imp 4900 4
imp 4901 4
imp 677 4902
imp 4903 4
imp 4904 4
imp 76 4905
imp 4906 4
imp 4907 4
all 4908
imp 4909 4
imp 4910 4
all 4911
imp 4912 4
* 17 1911
+ 1 4914
= 0 4915
imp 1249 4916
imp 1189 4917
imp 3349 4918
all 4919
all 4920
all 4921
imp 4922 4
imp 4913 4923
imp 4924 4
imp 4925 4
imp 3321 4926
imp 4927 4
imp 4928 4
imp 3300 4929
imp 4930 4
imp 4931 4
imp 3243 4932
imp 4933 4
imp 4934 4
all 4935
imp 4936 4
imp 4937 4
all 4938
imp 4939 4
imp 4940 4
all 4941
imp 4942 4
imp 4943 4
all 4944
imp 4945 4
= 12 1762
imp 4947 4
all 4948
imp 4949 4
imp 4950 4
imp 1760 4951
imp 4952 4
imp 4953 1341
imp 1613 4954
all 4955
all 4956
= 337 1789
imp 4958 4
all 4959
imp 4960 4
imp 4961 4
imp 1787 4962
imp 4963 4
imp 4964 1156
imp 4965 4
imp 4966 4
all 4967
imp 4968 4
imp 4969 4
all 4970
imp 4971 4
imp 4972 534
imp 4973 4
imp 4974 4
imp 199 4975
imp 4976 4
imp 4977 4
all 4978
imp 4979 4
imp 4980 4
all 4981
imp 4982 4
imp 1041 4983
all 4984
imp 4985 4
imp 1037 4986
imp 4987 4
imp 4988 4
imp 165 4989
imp 4990 4
imp 4991 4
all 4992
imp 4993 4
imp 4994 4
all 4995
imp 4996 4
+ 1 981
= 0 4998
imp 1389 4999
imp 5000 1396
imp 5001 4
imp 1840 5002
imp 4997 5003
imp 1721 5004
all 5005
all 5006
all 5007
imp 5008 4
imp 3383 5009
imp 5010 4
imp 5011 4
imp 4957 5012
imp 5013 4
imp 5014 4
imp 4946 5015
imp 5016 4
imp 5017 4
all 5018
imp 5019 4
imp 5020 4
all 5021
imp 5022 4
imp 5023 4
all 5024
imp 5025 4
imp 5026 4
all 5027
imp 5028 4
= 981 1884
imp 5030 4
all 5031
imp 5032 4
imp 5033 4
imp 1882 5034
imp 5035 4
imp 5036 3471
imp 5037 4
imp 5038 4
all 5039
imp 5040 4
imp 5041 4
all 5042
imp 5043 4
imp 5044 534
imp 5045 4
imp 5046 4
imp 199 5047
imp 5048 4
imp 5049 4
all 5050
imp 5051 4
imp 5052 4
all 5053
imp 5054 4
imp 3412 5055
all 5056
imp 5057 4
imp 399 5058
imp 5059 4
imp 5060 4
imp 165 5061
imp 5062 4
imp 5063 4
all 5064
imp 5065 4
imp 5066 4
all 5067
imp 5068 4
imp 3550 1391
imp 5070 3554
imp 5071 4
imp 5072 4
imp 3549 5073
imp 5074 4
imp 5075 4
imp 5069 5076
imp 5077 4
imp 5078 4
imp 5029 5079
imp 5080 4
imp 5081 4
all 5082
imp 5083 4
imp 5084 4
all 5085
imp 5086 4
imp 5087 4
all 5088
imp 5089 4
imp 5090 4
all 5091
imp 5092 4
imp 5093 4
all 5094
imp 5095 4
spec 4886 46 1599
= 4051 1914
imp 5098 4
all 5099
imp 5100 4
+ 1919 216
= 17 5102
imp 5103 4
all 5104
imp 5105 4
imp 5106 4
imp 5101 5107
imp 5108 4
imp 5109 4
imp 1910 5110
imp 5111 4
imp 5112 4
imp 76 5113
imp 5114 4
imp 5115 4
all 5116
imp 5117 4
imp 5118 4
all 5119
imp 5120 4
* 17 216
+ 1 5122
= 0 5123
imp 1249 5124
imp 1189 5125
imp 2968 5126
all 5127
all 5128
all 5129
imp 5130 4
imp 5121 5131
imp 5132 4
imp 5133 4
imp 2940 5134
imp 5135 4
imp 5136 4
imp 2919 5137
imp 5138 4
imp 5139 4
imp 2862 5140
imp 5141 4
imp 5142 4
all 5143
imp 5144 4
imp 5145 4
all 5146
imp 5147 4
imp 5148 4
all 5149
imp 5150 4
imp 5151 4
all 5152
imp 5153 4
* 18 383
s 5155
= 38 5156
imp 5157 4
all 5158
imp 5159 4
* 1 5156
+ 5161 0
= 200 5162
imp 5163 4
all 5164
imp 5165 4
imp 5166 4
imp 5160 5167
imp 5168 4
imp 5169 1341
imp 985 5170
all 5171
all 5172
* 121 346
s 5174
= 19 5175
imp 5176 4
all 5177
imp 5178 4
* 1 5175
+ 5180 17
= 1903 5181
imp 5182 4
all 5183
imp 5184 4
imp 5185 4
imp 5179 5186
imp 5187 4
imp 5188 1156
imp 5189 4
imp 5190 4
all 5191
imp 5192 4
imp 5193 4
all 5194
imp 5195 4
imp 5196 534
imp 5197 4
imp 5198 4
imp 199 5199
imp 5200 4
imp 5201 4
all 5202
imp 5203 4
imp 5204 4
all 5205
imp 5206 4
imp 1041 5207
all 5208
imp 5209 4
imp 1037 5210
imp 5211 4
imp 5212 4
imp 165 5213
imp 5214 4
imp 5215 4
all 5216
imp 5217 4
imp 5218 4
all 5219
imp 5220 4
+ 1 12
= 0 5222
imp 1389 5223
imp 5224 1396
imp 5225 4
imp 1840 5226
imp 5221 5227
imp 3006 5228
all 5229
all 5230
all 5231
imp 5232 4
imp 3002 5233
imp 5234 4
imp 5235 4
imp 5173 5236
imp 5237 4
imp 5238 4
imp 5154 5239
imp 5240 4
imp 5241 4
all 5242
imp 5243 4
imp 5244 4
all 5245
imp 5246 4
imp 5247 4
all 5248
imp 5249 4
imp 5250 4
all 5251
imp 5252 4
imp 215 3120
imp 5254 4
imp 5255 4
all 5256
imp 5257 4
imp 5258 4
all 5259
imp 5260 4
imp 5261 534
imp 5262 4
imp 5263 4
imp 199 5264
imp 5265 4
imp 5266 4
all 5267
imp 5268 4
imp 5269 4
all 5270
imp 5271 4
imp 3051 5272
all 5273
imp 5274 4
imp 3047 5275
imp 5276 4
imp 5277 4
imp 165 5278
imp 5279 4
imp 5280 4
all 5281
imp 5282 4
imp 5283 4
all 5284
imp 5285 4
+ 1 77
= 0 5287
imp 3199 5288
imp 5289 3203
imp 5290 4
imp 5291 4
imp 3198 5292
imp 5293 4
imp 5294 4
imp 5286 5295
imp 5296 4
imp 5297 4
imp 5253 5298
imp 5299 4
imp 5300 4
all 5301
imp 5302 4
imp 5303 4
all 5304
imp 5305 4
imp 5306 4
all 5307
imp 5308 4
imp 5309 4
all 5310
imp 5311 4
spec 5094 39 1599
= 3413 2572
imp 5314 4
all 5315
imp 5316 4
+ 2577 334
= 17 5318
imp 5319 4
all 5320
imp 5321 4
imp 5322 4
imp 5317 5323
imp 5324 4
imp 5325 4
imp 2569 5326
imp 5327 4
imp 5328 4
imp 76 5329
imp 5330 4
imp 5331 4
all 5332
imp 5333 4
imp 5334 4
all 5335
imp 5336 4
* 17 334
+ 1 5338
= 0 5339
imp 1249 5340
imp 1189 5341
imp 2601 5342
all 5343
all 5344
all 5345
imp 5346 4
imp 5337 5347
imp 5348 4
imp 5349 4
imp 2562 5350
imp 5351 4
imp 5352 4
imp 2541 5353
imp 5354 4
imp 5355 4
imp 2484 5356
imp 5357 4
imp 5358 4
all 5359
imp 5360 4
imp 5361 4
all 5362
imp 5363 4
imp 5364 4
all 5365
imp 5366 4
imp 5367 4
all 5368
imp 5369 4
* 18 572
s 5371
= 38 5372
imp 5373 4
all 5374
imp 5375 4
* 1 5372
+ 5377 0
= 383 5378
imp 5379 4
all 5380
imp 5381 4
imp 5382 4
imp 5376 5383
imp 5384 4
imp 5385 1341
imp 379 5386
all 5387
all 5388
= 255 663
imp 5390 4
all 5391
imp 5392 4
imp 5393 4
imp 661 5394
imp 5395 4
imp 5396 1380
imp 379 5397
all 5398
all 5399
* 121 1911
s 5401
= 19 5402
imp 5403 4
all 5404
imp 5405 4
* 1 5402
+ 5407 17
= 346 5408
imp 5409 4
all 5410
imp 5411 4
imp 5412 4
imp 5406 5413
imp 5414 4
imp 5415 1156
imp 5416 4
imp 5417 4
all 5418
imp 5419 4
imp 5420 4
all 5421
imp 5422 4
imp 5423 534
imp 5424 4
imp 5425 4
imp 199 5426
imp 5427 4
imp 5428 4
all 5429
imp 5430 4
imp 5431 4
all 5432
imp 5433 4
imp 1041 5434
all 5435
imp 5436 4
imp 1037 5437
imp 5438 4
imp 5439 4
imp 165 5440
imp 5441 4
imp 5442 4
all 5443
imp 5444 4
imp 5445 4
all 5446
imp 5447 4
= 216 1049
imp 5449 4
all 5450
imp 5451 4
imp 5452 4
imp 1047 5453
imp 5454 4
imp 5455 1156
imp 5456 4
imp 5457 4
all 5458
imp 5459 4
imp 5460 4
all 5461
imp 5462 4
imp 5463 534
imp 5464 4
imp 5465 4
imp 199 5466
imp 5467 4
imp 5468 4
all 5469
imp 5470 4
imp 5471 4
all 5472
imp 5473 4
imp 1041 5474
all 5475
imp 5476 4
imp 1201 5477
imp 5478 4
imp 5479 4
imp 165 5480
imp 5481 4
imp 5482 4
all 5483
imp 5484 4
imp 5485 4
all 5486
imp 5487 4
+ 1 200
= 0 5489
imp 1389 5490
imp 5491 1396
imp 5492 4
imp 5488 5493
imp 5448 5494
imp 2639 5495
all 5496
all 5497
all 5498
imp 5499 4
imp 5400 5500
imp 5501 4
imp 5502 4
imp 5389 5503
imp 5504 4
imp 5505 4
imp 5370 5506
imp 5507 4
imp 5508 4
all 5509
imp 5510 4
imp 5511 4
all 5512
imp 5513 4
imp 5514 4
all 5515
imp 5516 4
imp 5517 4
all 5518
imp 5519 4
imp 1216 2739
imp 5521 4
imp 5522 4
all 5523
imp 5524 4
imp 5525 4
all 5526
imp 5527 4
imp 5528 534
imp 5529 4
imp 5530 4
imp 199 5531
imp 5532 4
imp 5533 4
all 5534
imp 5535 4
imp 5536 4
all 5537
imp 5538 4
imp 2668 5539
all 5540
imp 5541 4
imp 823 5542
imp 5543 4
imp 5544 4
imp 165 5545
imp 5546 4
imp 5547 4
all 5548
imp 5549 4
imp 5550 4
all 5551
imp 5552 4
= 572 2016
imp 5554 4
all 5555
imp 5556 4
imp 5557 4
imp 2014 5558
imp 5559 4
imp 5560 2739
imp 5561 4
imp 5562 4
all 5563
imp 5564 4
imp 5565 4
all 5566
imp 5567 4
imp 5568 534
imp 5569 4
imp 5570 4
imp 199 5571
imp 5572 4
imp 5573 4
all 5574
imp 5575 4
imp 5576 4
all 5577
imp 5578 4
imp 2668 5579
all 5580
imp 5581 4
imp 2784 5582
imp 5583 4
imp 5584 4
imp 165 5585
imp 5586 4
imp 5587 4
all 5588
imp 5589 4
imp 5590 4
all 5591
imp 5592 4
+ 1 183
= 0 5594
imp 2818 5595
imp 5596 2822
imp 5597 4
imp 5598 4
imp 5593 5599
imp 5600 4
imp 5601 4
imp 5553 5602
imp 5603 4
imp 5604 4
imp 5520 5605
imp 5606 4
imp 5607 4
all 5608
imp 5609 4
imp 5610 4
all 5611
imp 5612 4
imp 5613 4
all 5614
imp 5615 4
spec 5310 9 1599
= 3052 2195
imp 5618 4
all 5619
imp 5620 4
+ 2200 226
= 17 5622
imp 5623 4
all 5624
imp 5625 4
imp 5626 4
imp 5621 5627
imp 5628 4
imp 5629 4
imp 2193 5630
imp 5631 4
imp 5632 4
imp 76 5633
imp 5634 4
imp 5635 4
all 5636
imp 5637 4
imp 5638 4
all 5639
imp 5640 4
* 17 226
+ 1 5642
= 0 5643
imp 1249 5644
imp 1189 5645
imp 2224 5646
all 5647
all 5648
all 5649
imp 5650 4
imp 5641 5651
imp 5652 4
imp 5653 4
imp 2186 5654
imp 5655 4
imp 5656 4
imp 2165 5657
imp 5658 4
imp 5659 4
imp 2103 5660
imp 5661 4
imp 5662 4
all 5663
imp 5664 4
imp 5665 4
all 5666
imp 5667 4
imp 5668 4
all 5669
imp 5670 4
imp 5671 4
all 5672
imp 5673 4
* 18 255
s 5675
= 38 5676
imp 5677 4
all 5678
imp 5679 4
* 1 5676
+ 5681 0
= 572 5682
imp 5683 4
all 5684
imp 5685 4
imp 5686 4
imp 5680 5687
imp 5688 4
imp 5689 1341
imp 655 5690
all 5691
all 5692
imp 1769 1380
imp 655 5694
all 5695
all 5696
* 121 216
s 5698
= 19 5699
imp 5700 4
all 5701
imp 5702 4
* 1 5699
+ 5704 17
= 1911 5705
imp 5706 4
all 5707
imp 5708 4
imp 5709 4
imp 5703 5710
imp 5711 4
imp 5712 1156
imp 5713 4
imp 5714 4
all 5715
imp 5716 4
imp 5717 4
all 5718
imp 5719 4
imp 5720 534
imp 5721 4
imp 5722 4
imp 199 5723
imp 5724 4
imp 5725 4
all 5726
imp 5727 4
imp 5728 4
all 5729
imp 5730 4
imp 1041 5731
all 5732
imp 5733 4
imp 1037 5734
imp 5735 4
imp 5736 4
imp 165 5737
imp 5738 4
imp 5739 4
all 5740
imp 5741 4
imp 5742 4
all 5743
imp 5744 4
imp 1201 1818
imp 5746 4
imp 5747 4
imp 165 5748
imp 5749 4
imp 5750 4
all 5751
imp 5752 4
imp 5753 4
all 5754
imp 5755 4
+ 1 383
= 0 5757
imp 1389 5758
imp 5759 1396
imp 5760 4
imp 5756 5761
imp 5745 5762
imp 1022 5763
all 5764
all 5765
all 5766
imp 5767 4
imp 5697 5768
imp 5769 4
imp 5770 4
imp 5693 5771
imp 5772 4
imp 5773 4
imp 5674 5774
imp 5775 4
imp 5776 4
all 5777
imp 5778 4
imp 5779 4
all 5780
imp 5781 4
imp 5782 4
all 5783
imp 5784 4
imp 5785 4
all 5786
imp 5787 4
imp 587 2361
imp 5789 4
imp 5790 4
all 5791
imp 5792 4
imp 5793 4
all 5794
imp 5795 4
imp 5796 534
imp 5797 4
imp 5798 4
imp 199 5799
imp 5800 4
imp 5801 4
all 5802
imp 5803 4
imp 5804 4
all 5805
imp 5806 4
imp 2303 5807
all 5808
imp 5809 4
imp 2299 5810
imp 5811 4
imp 5812 4
imp 165 5813
imp 5814 4
imp 5815 4
all 5816
imp 5817 4
imp 5818 4
all 5819
imp 5820 4
imp 2406 2383
imp 5822 4
imp 5823 4
imp 165 5824
imp 5825 4
imp 5826 4
all 5827
imp 5828 4
imp 5829 4
all 5830
imp 5831 4
+ 1 123
= 0 5833
imp 2440 5834
imp 5835 2444
imp 5836 4
imp 5837 4
imp 5832 5838
imp 5839 4
imp 5840 4
imp 5821 5841
imp 5842 4
imp 5843 4
imp 5788 5844
imp 5845 4
imp 5846 4
all 5847
imp 5848 4
imp 5849 4
all 5850
imp 5851 4
spec 5614 17 1599
= 2670 229
imp 5854 4
all 5855
imp 5856 4
+ 234 981
= 17 5858
imp 5859 4
all 5860
imp 5861 4
imp 5862 4
imp 5857 5863
imp 5864 4
imp 5865 4
imp 223 5866
imp 5867 4
imp 5868 4
imp 76 5869
imp 5870 4
imp 5871 4
all 5872
imp 5873 4
imp 5874 4
all 5875
imp 5876 4
* 17 981
+ 1 5878
= 0 5879
imp 1249 5880
imp 1189 5881
imp 1721 5882
all 5883
all 5884
all 5885
imp 5886 4
imp 5877 5887
imp 5888 4
imp 5889 4
imp 1692 5890
imp 5891 4
imp 5892 4
imp 1671 5893
imp 5894 4
imp 5895 4
imp 1609 5896
imp 5897 4
imp 5898 4
all 5899
imp 5900 4
imp 5901 4
all 5902
imp 5903 4
imp 5904 4
all 5905
imp 5906 4
imp 5907 4
all 5908
imp 5909 4
* 18 332
s 5911
= 38 5912
imp 5913 4
all 5914
imp 5915 4
* 1 5912
+ 5917 0
= 255 5918
imp 5919 4
all 5920
imp 5921 4
imp 5922 4
imp 5916 5923
imp 5924 4
imp 5925 1341
imp 781 5926
all 5927
all 5928
* 18 77
s 5930
= 38 5931
imp 5932 4
all 5933
imp 5934 4
* 1 5931
+ 5936 0
= 264 5937
imp 5938 4
all 5939
imp 5940 4
imp 5941 4
imp 5935 5942
imp 5943 4
imp 5944 1380
imp 781 5945
all 5946
all 5947
* 121 334
s 5949
= 19 5950
imp 5951 4
all 5952
imp 5953 4
* 1 5950
+ 5955 17
= 216 5956
imp 5957 4
all 5958
imp 5959 4
imp 5960 4
imp 5954 5961
imp 5962 4
imp 5963 1156
imp 5964 4
imp 5965 4
all 5966
imp 5967 4
imp 5968 4
all 5969
imp 5970 4
imp 5971 534
imp 5972 4
imp 5973 4
imp 199 5974
imp 5975 4
imp 5976 4
all 5977
imp 5978 4
imp 5979 4
all 5980
imp 5981 4
imp 1041 5982
all 5983
imp 5984 4
imp 1037 5985
imp 5986 4
imp 5987 4
imp 165 5988
imp 5989 4
imp 5990 4
all 5991
imp 5992 4
imp 5993 4
all 5994
imp 5995 4
* 121 981
s 5997
= 19 5998
imp 5999 4
all 6000
imp 6001 4
* 1 5998
+ 6003 17
= 226 6004
imp 6005 4
all 6006
imp 6007 4
imp 6008 4
imp 6002 6009
imp 6010 4
imp 6011 1156
imp 6012 4
imp 6013 4
all 6014
imp 6015 4
imp 6016 4
all 6017
imp 6018 4
imp 6019 534
imp 6020 4
imp 6021 4
imp 199 6022
imp 6023 4
imp 6024 4
all 6025
imp 6026 4
imp 6027 4
all 6028
imp 6029 4
imp 1041 6030
all 6031
imp 6032 4
imp 1201 6033
imp 6034 4
imp 6035 4
imp 165 6036
imp 6037 4
imp 6038 4
all 6039
imp 6040 4
imp 6041 4
all 6042
imp 6043 4
+ 1 572
= 0 6045
imp 1389 6046
imp 6047 1396
imp 6048 4
imp 6044 6049
imp 5996 6050
imp 1781 6051
all 6052
all 6053
all 6054
imp 6055 4
imp 5948 6056
imp 6057 4
imp 6058 4
imp 5929 6059
imp 6060 4
imp 6061 4
imp 5910 6062
imp 6063 4
imp 6064 4
all 6065
imp 6066 4
imp 6067 4
all 6068
imp 6069 4
imp 6070 4
all 6071
imp 6072 4
imp 6073 4
all 6074
imp 6075 4
= 122 1102
imp 6077 4
all 6078
imp 6079 4
+ 1107 46
= 17 6081
imp 6082 4
all 6083
imp 6084 4
imp 6085 4
imp 6080 6086
imp 6087 4
imp 1532 1963
imp 6089 4
imp 6090 4
all 6091
imp 6092 4
imp 6093 4
all 6094
imp 6095 4
imp 6096 534
imp 6097 4
imp 6098 4
imp 199 6099
imp 6100 4
imp 6101 4
all 6102
imp 6103 4
imp 6104 4
all 6105
imp 6106 4
imp 1876 6107
all 6108
imp 6109 4
imp 6088 6110
imp 6111 4
imp 6112 4
imp 165 6113
imp 6114 4
imp 6115 4
all 6116
imp 6117 4
imp 6118 4
all 6119
imp 6120 4
imp 1876 4297
all 6122
imp 6123 4
imp 2008 6124
imp 6125 4
imp 6126 4
imp 165 6127
imp 6128 4
imp 6129 4
all 6130
imp 6131 4
imp 6132 4
all 6133
imp 6134 4
= 17 1580
imp 2057 6136
imp 2061 1325
imp 6138 4
imp 6137 6139
imp 6140 4
imp 6141 4
imp 6135 6142
imp 6143 4
imp 6144 4
imp 6121 6145
imp 6146 4
imp 6147 4
imp 6076 6148
imp 6149 4
imp 6150 4
all 6151
imp 6152 4
spec 5850 0 1599
= 11 226
imp 6155 4
all 6156
imp 6157 4
imp 6158 647
all 6159
all 6160
all 6161
= 679 3071
imp 6163 4
all 6164
imp 6165 4
+ 3076 27
= 17 6167
imp 6168 4
all 6169
imp 6170 4
imp 6171 4
imp 6166 6172
imp 6173 4
imp 6174 4
imp 3069 6175
imp 6176 4
imp 6177 4
imp 76 6178
imp 6179 4
imp 6180 4
all 6181
imp 6182 4
imp 6183 4
all 6184
imp 6185 4
imp 6186 896
imp 6187 4
imp 6188 4
all 6189
imp 6190 4
imp 6191 4
all 6192
imp 6193 4
imp 6194 4
all 6195
imp 6196 4
imp 6197 4
all 6198
imp 6199 4
imp 6200 4
all 6201
imp 6202 4
imp 670 6203
imp 985 6204
all 6205
all 6206
imp 6186 959
imp 6208 4
imp 6209 4
all 6210
imp 6211 4
imp 6212 4
all 6213
imp 6214 4
imp 6215 4
all 6216
imp 6217 4
imp 6218 4
all 6219
imp 6220 4
imp 6221 4
all 6222
imp 6223 4
imp 932 6224
imp 985 6225
all 6226
all 6227
imp 2107 117
all 6229
all 6230
* 2669 0
s 6232
= 1693 6233
imp 6234 4
all 6235
imp 6236 4
* 1 6233
+ 6238 12
= 17 6239
imp 6240 4
all 6241
imp 6242 4
imp 6243 4
imp 6237 6244
imp 6245 4
imp 6246 4
imp 6231 6247
imp 6248 4
imp 6249 4
imp 76 6250
imp 6251 4
imp 6252 4
all 6253
imp 6254 4
imp 6255 4
all 6256
imp 6257 4
imp 3006 1726
all 6259
all 6260
all 6261
imp 6262 4
imp 6258 6263
imp 6264 4
imp 6265 4
imp 6228 6266
imp 6267 4
imp 6268 4
imp 6207 6269
imp 6270 4
imp 6271 4
imp 6162 6272
imp 6273 4
imp 6274 4
all 6275
imp 6276 4
imp 6277 4
all 6278
imp 6279 4
imp 6280 4
all 6281
imp 6282 4
imp 6283 4
all 6284
imp 6285 4
= 19 572
imp 6287 4
all 6288
imp 6289 4
imp 6290 1770
all 6291
all 6292
imp 6290 1774
all 6294
all 6295
= 1018 383
imp 6297 4
all 6298
imp 6299 4
imp 6300 1847
all 6301
all 6302
all 6303
imp 6304 4
imp 6296 6305
imp 6306 4
imp 6307 4
imp 6293 6308
imp 6309 4
imp 6310 4
imp 6286 6311
imp 6312 4
imp 6313 4
all 6314
imp 6315 4
imp 6316 4
all 6317
imp 6318 4
imp 6319 4
all 6320
imp 6321 4
imp 6322 4
all 6323
imp 6324 4
= 167 4226
imp 6326 4
all 6327
imp 6328 4
+ 4231 39
= 17 6330
imp 6331 4
all 6332
imp 6333 4
imp 6334 4
imp 6329 6335
imp 6336 4
imp 4243 3776
all 6338
imp 6339 4
imp 6337 6340
imp 6341 4
imp 6342 4
imp 165 6343
imp 6344 4
imp 6345 4
all 6346
imp 6347 4
imp 6348 4
all 6349
imp 6350 4
= 27 59
imp 6352 2059
imp 6352 4
imp 6354 1394
imp 6355 4
imp 6353 6356
imp 6357 4
imp 6358 4
imp 4276 6359
imp 6360 4
imp 6361 4
imp 6351 6362
imp 6363 4
imp 6364 4
imp 6325 6365
imp 6366 4
spec 6151 1 1599
mp 6325 1599 1599
mp 6351 1599 1599
mp 4276 1599 1599
+ 123 1
= 6372 123
imp 6373 4
all 6374
imp 6375 4
= 327 183
imp 6377 4
all 6378
imp 6379 4
imp 6135 6141
imp 6121 6381
imp 6380 6382
+ 77 1
= 6384 77
imp 6385 4
all 6386
imp 6387 4
imp 5832 5837
imp 5821 6389
imp 6388 6390
all 6391
= 1018 264
imp 6393 4
all 6394
imp 6395 4
imp 1037 1238
imp 6397 4
imp 6398 4
imp 165 6399
imp 6400 4
imp 6401 4
all 6402
imp 6403 4
imp 6404 4
all 6405
imp 6406 4
imp 1201 1554
imp 6408 4
imp 6409 4
imp 165 6410
imp 6411 4
imp 6412 4
all 6413
imp 6414 4
imp 6415 4
all 6416
imp 6417 4
imp 1389 5595
imp 6419 1396
imp 6420 4
imp 6418 6421
imp 6407 6422
imp 6396 6423
all 6424
all 6425
= 264 925
imp 6427 4
all 6428
imp 6429 4
imp 6430 4
imp 923 6431
imp 6432 4
imp 6433 1380
imp 781 6434
all 6435
all 6436
= 226 1209
imp 6438 4
all 6439
imp 6440 4
imp 6441 4
imp 1207 6442
imp 6443 4
imp 6444 1156
imp 6445 4
imp 6446 4
all 6447
imp 6448 4
imp 6449 4
all 6450
imp 6451 4
imp 6452 534
imp 6453 4
imp 6454 4
imp 199 6455
imp 6456 4
imp 6457 4
all 6458
imp 6459 4
imp 6460 4
all 6461
imp 6462 4
imp 1041 6463
all 6464
imp 6465 4
imp 1201 6466
imp 6467 4
imp 6468 4
imp 165 6469
imp 6470 4
imp 6471 4
all 6472
imp 6473 4
imp 6474 4
all 6475
imp 6476 4
imp 6477 6049
imp 5996 6478
imp 1781 6479
all 6480
all 6481
all 6482
imp 6483 4
imp 6437 6484
imp 6485 4
imp 6486 4
imp 5929 6487
imp 6488 4
imp 6489 4
imp 5910 6490
imp 6491 4
imp 6492 4
all 6493
imp 6494 4
imp 6495 4
all 6496
imp 6497 4
imp 6498 4
all 6499
imp 6500 4
imp 6501 4
all 6502
imp 6503 4
= 1018 332
imp 6505 4
all 6506
imp 6507 4
imp 215 1156
imp 6509 4
imp 6510 4
all 6511
imp 6512 4
imp 6513 4
all 6514
imp 6515 4
imp 6516 534
imp 6517 4
imp 6518 4
imp 199 6519
imp 6520 4
imp 6521 4
all 6522
imp 6523 4
imp 6524 4
all 6525
imp 6526 4
imp 1041 6527
all 6528
imp 6529 4
imp 1037 6530
imp 6531 4
imp 6532 4
imp 165 6533
imp 6534 4
imp 6535 4
all 6536
imp 6537 4
imp 6538 4
all 6539
imp 6540 4
imp 1041 3837
all 6542
imp 6543 4
imp 1201 6544
imp 6545 4
imp 6546 4
imp 165 6547
imp 6548 4
imp 6549 4
all 6550
imp 6551 4
imp 6552 4
all 6553
imp 6554 4
imp 1389 5288
imp 6556 1396
imp 6557 4
imp 6555 6558
imp 6541 6559
imp 6508 6560
all 6561
all 6562
all 6563
imp 6504 6564
imp 655 1381
all 6566
all 6567
imp 1249 5761
imp 5745 6569
imp 1022 6570
all 6571
all 6572
all 6573
imp 6574 4
imp 6568 6575
imp 6576 4
imp 6577 4
imp 5693 6578
imp 6579 4
imp 6580 4
imp 5674 6581
imp 6582 4
imp 6583 4
all 6584
imp 6585 4
imp 6586 4
all 6587
imp 6588 4
imp 6589 4
all 6590
imp 6591 4
imp 6592 4
all 6593
imp 6594 4
imp 1579 1398
imp 1189 6596
imp 1388 6597
all 6598
all 6599
all 6600
imp 6595 6601
all 6602
= 383 663
imp 6604 4
all 6605
imp 6606 4
imp 6607 4
imp 661 6608
imp 6609 4
imp 6610 1341
imp 379 6611
all 6612
all 6613
imp 379 1381
all 6615
all 6616
= 346 1049
imp 6618 4
all 6619
imp 6620 4
imp 6621 4
imp 1047 6622
imp 6623 4
imp 6624 1156
imp 6625 4
imp 6626 4
all 6627
imp 6628 4
imp 6629 4
all 6630
imp 6631 4
imp 6632 534
imp 6633 4
imp 6634 4
imp 199 6635
imp 6636 4
imp 6637 4
all 6638
imp 6639 4
imp 6640 4
all 6641
imp 6642 4
imp 1041 6643
all 6644
imp 6645 4
imp 1037 6646
imp 6647 4
imp 6648 4
imp 165 6649
imp 6650 4
imp 6651 4
all 6652
imp 6653 4
imp 6654 4
all 6655
imp 6656 4
imp 1249 5493
imp 6657 6658
imp 2639 6659
all 6660
all 6661
all 6662
imp 6663 4
imp 6617 6664
imp 6665 4
imp 6666 4
imp 6614 6667
imp 6668 4
imp 6669 4
imp 5370 6670
imp 6671 4
imp 6672 4
all 6673
imp 6674 4
imp 6675 4
all 6676
imp 6677 4
imp 6678 4
all 6679
imp 6680 4
imp 6681 4
all 6682
imp 6683 4
= 1018 572
imp 6685 4
all 6686
imp 6687 4
= 226 1525
imp 6689 4
all 6690
imp 6691 4
imp 6692 4
imp 1523 6693
imp 6694 4
imp 6695 1156
imp 6696 4
imp 6697 4
all 6698
imp 6699 4
imp 6700 4
all 6701
imp 6702 4
imp 6703 534
imp 6704 4
imp 6705 4
imp 199 6706
imp 6707 4
imp 6708 4
all 6709
imp 6710 4
imp 6711 4
all 6712
imp 6713 4
imp 1041 6714
all 6715
imp 6716 4
imp 1037 6717
imp 6718 4
imp 6719 4
imp 165 6720
imp 6721 4
imp 6722 4
all 6723
imp 6724 4
imp 6725 4
all 6726
imp 6727 4
imp 1389 4858
imp 6729 1396
imp 6730 4
imp 1579 6731
imp 6728 6732
imp 6688 6733
all 6734
all 6735
all 6736
imp 6684 6737
all 6738
all 6739
imp 985 1342
all 6741
all 6742
imp 985 1381
all 6744
all 6745
imp 1249 5226
imp 1189 6747
imp 3006 6748
all 6749
all 6750
all 6751
imp 6752 4
imp 6746 6753
imp 6754 4
imp 6755 4
imp 6743 6756
imp 6757 4
imp 6758 4
imp 5154 6759
imp 6760 4
imp 6761 4
all 6762
imp 6763 4
imp 6764 4
all 6765
imp 6766 4
imp 6767 4
all 6768
imp 6769 4
imp 6770 4
all 6771
imp 6772 4
imp 1579 1845
imp 1565 6774
imp 6300 6775
all 6776
all 6777
all 6778
imp 6773 6779
all 6780
all 6781
all 6782
= 989 681
imp 6784 4
all 6785
imp 6786 4
+ 686 383
= 17 6788
imp 6789 4
all 6790
imp 6791 4
imp 6792 4
imp 6787 6793
imp 6794 4
imp 6795 4
imp 677 6796
imp 6797 4
imp 6798 4
imp 76 6799
imp 6800 4
imp 6801 4
all 6802
imp 6803 4
imp 6804 4
all 6805
imp 6806 4
imp 3349 1254
all 6808
all 6809
all 6810
imp 6811 4
imp 6807 6812
imp 6813 4
imp 6814 4
imp 3321 6815
imp 6816 4
imp 6817 4
imp 3300 6818
imp 6819 4
imp 6820 4
imp 3243 6821
imp 6822 4
imp 6823 4
all 6824
imp 6825 4
imp 6826 4
all 6827
imp 6828 4
imp 6829 4
all 6830
imp 6831 4
imp 6832 4
all 6833
imp 6834 4
imp 1613 1342
all 6836
all 6837
imp 1613 1381
all 6839
all 6840
imp 1721 1400
all 6842
all 6843
all 6844
imp 6845 4
imp 6841 6846
imp 6847 4
imp 6848 4
imp 6838 6849
imp 6850 4
imp 6851 4
imp 6835 6852
imp 6853 4
imp 6854 4
all 6855
imp 6856 4
imp 6857 4
all 6858
imp 6859 4
imp 6860 4
all 6861
imp 6862 4
imp 6863 4
all 6864
imp 6865 4
imp 1781 1586
all 6867
all 6868
all 6869
imp 6866 6870
all 6871
all 6872
all 6873
all 6874
mp 1597 1599 1599
spec 1596 27 6876
spec 6875 20 6877
spec 6783 46 6878
spec 6740 39 6879
spec 6603 9 6880
spec 6565 17 6881
mp 6325 6882 1599
spec 6426 27 6883
spec 6392 0 6884
spec 6383 1 6885
spec 7 27 1599
mp 6376 6886 6887
mp 6351 6888 1599
mp 4276 6889 1599
mp 6358 6371 6890
intro 6891
mp 6361 6370 6892
intro 6893
mp 6364 6369 6894
intro 6895
mp 6367 6368 6896
intro 6897
mp 6153 6154 6898
intro 6899
mp 5852 5853 6900
intro 6901
mp 5616 5617 6902
intro 6903
mp 5312 5313 6904
intro 6905
mp 5096 5097 6906
intro 6907
mp 4888 4889 6908
intro 6909
mp 4766 1599 6910
intro 6911
gen 6912
mp 4278 4400 6913
intro 6914
dne 6915
mp 4224 1599 6916
intro 6917
gen 6918
mp 3699 3861 6919
intro 6920
dne 6921
mp 3586 1599 6922
intro 6923
gen 6924
mp 1427 1599 6925
intro 6926
dne 6927
mp 3235 1599 6928
intro 6929
gen 6930
mp 1430 1599 6931
intro 6932
dne 6933
mp 2854 1599 6934
intro 6935
gen 6936
mp 1433 1599 6937
intro 6938
dne 6939
mp 2476 1599 6940
intro 6941
gen 6942
mp 1436 1599 6943
intro 6944
dne 6945
mp 2095 1599 6946
intro 6947
gen 6948
mp 1439 1601 6949
intro 6950
dne 6951
gen 6952
intro 6953
intro 6954
intro 6955
intro 6956
intro 1599
mp 1598 6957 6958
intro 6959
mp 1513 6960 6958
intro 6961
mp 1442 6962 6958
intro 6963
+ 1 57
= 6965 1
spec 5 57 1599
add0 1
law 6968
mp 6966 6967 6969
intro 6970
gen 6971
mp 8 6964 6972"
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
