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
  peanis_table% "v n19
z
+ 0 1
v n18
+ 3 1
= 2 4
v n17
+ 6 1
v n16
+ 8 1
= 7 9
bot
imp 10 11
imp 5 12
imp 13 11
imp 14 11
v n3
* 1 16
s 1
v n2
* 18 19
+ 17 20
v n1
* 1 22
v n0
* 18 24
+ 23 25
+ 21 26
v n30
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n31
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n28
+ 41 42
+ 35 21
+ 44 35
v n29
+ 45 46
= 43 47
imp 48 11
imp 39 49
imp 50 11
imp 51 11
all 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 57 11
all 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 63 11
v n26
+ 27 65
v n27
+ 36 67
= 66 68
v n24
+ 41 70
v n25
+ 45 72
= 71 73
imp 74 11
imp 69 75
imp 76 11
imp 77 11
all 78
imp 79 11
imp 80 11
all 81
imp 82 11
imp 83 11
all 84
imp 85 11
imp 86 11
all 87
imp 88 11
imp 89 11
v n22
+ 27 91
v n23
+ 36 93
= 92 94
v n20
+ 41 96
v n21
+ 45 98
= 97 99
imp 100 11
imp 95 101
imp 102 11
imp 103 11
all 104
imp 105 11
imp 106 11
all 107
imp 108 11
imp 109 11
all 110
imp 111 11
imp 112 11
all 113
imp 114 11
v n7
v n35
* 116 117
v n6
v n34
* 119 120
+ 118 121
v n4
v n33
* 123 124
v n5
v n32
* 126 127
+ 125 128
+ 122 129
* 16 37
* 19 28
+ 131 132
* 24 46
* 22 42
+ 134 135
+ 133 136
+ 130 137
+ 138 1
* 119 117
* 116 120
+ 140 141
* 126 124
* 123 127
+ 143 144
+ 142 145
* 19 37
* 16 28
+ 147 148
* 22 46
* 24 42
+ 150 151
+ 149 152
+ 146 153
+ 154 18
= 139 155
* 116 124
* 119 127
+ 157 158
* 126 117
* 123 120
+ 160 161
+ 159 162
+ 163 129
* 16 46
* 19 42
+ 165 166
* 22 37
* 24 28
+ 168 169
+ 167 170
+ 171 136
+ 164 172
+ 173 1
* 119 124
* 116 127
+ 175 176
* 123 117
* 126 120
+ 178 179
+ 177 180
+ 181 145
* 19 46
* 16 42
+ 183 184
* 24 37
* 22 28
+ 186 187
+ 185 188
+ 189 152
+ 182 190
+ 191 1
= 174 192
imp 193 11
imp 156 194
imp 195 11
imp 196 11
all 197
imp 198 11
imp 199 11
all 200
imp 201 11
imp 202 11
all 203
imp 204 11
imp 205 11
all 206
imp 207 11
imp 208 11
all 209
imp 210 11
imp 211 11
all 212
imp 213 11
imp 214 11
all 215
imp 216 11
imp 217 11
all 218
imp 219 11
* 0 16
* 3 19
+ 221 222
* 8 22
* 6 24
+ 224 225
+ 223 226
+ 227 1
* 3 16
* 0 19
+ 229 230
* 6 22
* 8 24
+ 232 233
+ 231 234
+ 235 18
= 228 236
* 0 22
* 3 24
+ 238 239
* 6 16
* 8 19
+ 241 242
+ 240 243
+ 244 226
+ 245 1
* 3 22
* 0 24
+ 247 248
* 8 16
* 6 19
+ 250 251
+ 249 252
+ 253 234
+ 254 1
= 246 255
imp 256 11
imp 237 257
imp 258 11
imp 259 11
all 260
imp 261 11
imp 262 11
all 263
imp 264 11
imp 265 11
all 266
imp 267 11
imp 268 11
all 269
imp 270 11
* 37 37
* 28 28
+ 272 273
* 42 46
* 46 42
+ 275 276
+ 274 277
+ 278 19
* 28 37
* 37 28
+ 280 281
* 46 46
* 42 42
+ 283 284
+ 282 285
+ 286 16
= 279 287
* 37 46
* 28 42
+ 289 290
* 46 37
* 42 28
+ 292 293
+ 291 294
+ 295 277
+ 296 24
* 28 46
* 37 42
+ 298 299
* 42 37
* 46 28
+ 301 302
+ 300 303
+ 304 285
+ 305 22
= 297 306
imp 307 11
imp 288 308
imp 309 11
v n14
+ 137 311
v n15
+ 153 313
= 312 314
v n12
+ 172 316
v n13
+ 190 318
= 317 319
imp 320 11
imp 315 321
imp 322 11
imp 323 11
imp 310 324
imp 325 11
imp 326 11
all 327
imp 328 11
imp 329 11
all 330
imp 331 11
imp 332 11
all 333
imp 334 11
imp 335 11
all 336
imp 337 11
* 67 67
* 65 65
+ 339 340
* 70 72
* 72 70
+ 342 343
+ 341 344
+ 345 19
* 65 67
* 67 65
+ 347 348
* 72 72
* 70 70
+ 350 351
+ 349 352
+ 353 16
= 346 354
* 67 72
* 65 70
+ 356 357
* 72 67
* 70 65
+ 359 360
+ 358 361
+ 362 344
+ 363 24
* 65 72
* 67 70
+ 365 366
* 70 67
* 72 65
+ 368 369
+ 367 370
+ 371 352
+ 372 22
= 364 373
imp 374 11
imp 355 375
imp 376 11
* 16 67
* 19 65
+ 378 379
* 24 72
* 22 70
+ 381 382
+ 380 383
v n10
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n11
+ 393 394
= 386 395
* 16 72
* 19 70
+ 397 398
* 22 67
* 24 65
+ 400 401
+ 399 402
+ 403 383
v n8
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n9
+ 414 415
= 406 416
imp 417 11
imp 396 418
imp 419 11
imp 420 11
imp 377 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 11
all 430
imp 431 11
imp 432 11
all 433
imp 434 11
* 93 93
* 91 91
+ 436 437
* 96 98
* 98 96
+ 439 440
+ 438 441
+ 442 19
* 91 93
* 93 91
+ 444 445
* 98 98
* 96 96
+ 447 448
+ 446 449
+ 450 16
= 443 451
* 93 98
* 91 96
+ 453 454
* 98 93
* 96 91
+ 456 457
+ 455 458
+ 459 441
+ 460 24
* 91 98
* 93 96
+ 462 463
* 96 93
* 98 91
+ 465 466
+ 464 467
+ 468 449
+ 469 22
= 461 470
imp 471 11
imp 452 472
imp 473 11
* 16 93
* 19 91
+ 475 476
* 24 98
* 22 96
+ 478 479
+ 477 480
+ 481 119
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
+ 489 116
= 482 490
* 16 98
* 19 96
+ 492 493
* 22 93
* 24 91
+ 495 496
+ 494 497
+ 498 480
+ 499 123
* 19 98
* 16 96
+ 501 502
* 24 93
* 22 91
+ 504 505
+ 503 506
+ 507 488
+ 508 126
= 500 509
imp 510 11
imp 491 511
imp 512 11
imp 513 11
imp 474 514
imp 515 11
imp 516 11
all 517
imp 518 11
imp 519 11
all 520
imp 521 11
imp 522 11
all 523
imp 524 11
imp 525 11
all 526
imp 527 11
+ 394 116
* 311 16
* 313 19
+ 530 531
* 318 22
* 316 24
+ 533 534
+ 532 535
+ 529 536
+ 385 119
* 313 16
* 311 19
+ 539 540
* 316 22
* 318 24
+ 542 543
+ 541 544
+ 538 545
= 537 546
+ 415 126
* 311 22
* 313 24
+ 549 550
* 316 16
* 318 19
+ 552 553
+ 551 554
+ 555 535
+ 548 556
+ 405 123
* 313 22
* 311 24
+ 559 560
* 318 16
* 316 19
+ 562 563
+ 561 564
+ 565 544
+ 558 566
= 557 567
imp 568 11
imp 547 569
imp 570 11
imp 571 11
imp 528 572
imp 573 11
imp 574 11
imp 435 575
imp 576 11
imp 577 11
imp 338 578
imp 579 11
imp 580 11
imp 271 581
imp 582 11
imp 583 11
imp 220 584
imp 585 11
imp 586 11
imp 115 587
imp 588 11
imp 589 11
imp 90 590
imp 591 11
imp 592 11
imp 64 593
imp 594 11
imp 595 11
imp 15 596
imp 597 11
* 0 0
* 3 3
+ 599 600
* 3 6
* 0 8
+ 602 603
+ 601 604
* 6 6
* 8 8
+ 606 607
+ 605 608
+ 609 1
* 3 0
* 0 3
+ 611 612
* 0 6
* 3 8
+ 614 615
+ 613 616
* 8 6
* 6 8
+ 618 619
+ 617 620
+ 621 42
= 610 622
imp 623 11
imp 598 624
all 625
all 626
all 627
all 628
all 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
all 649
all 650
all 651
all 652
all 653
* 126 123
= 655 1
* 16 19
= 657 1
* 22 24
= 659 1
+ 22 24
= 661 1
imp 662 11
s 18
s 664
* 665 24
+ 119 126
= 666 667
imp 668 11
all 669
imp 670 11
imp 671 11
+ 123 16
= 666 673
imp 674 11
all 675
imp 676 11
imp 677 11
+ 19 22
= 666 679
imp 680 11
all 681
imp 682 11
+ 116 119
= 659 684
imp 685 11
all 686
imp 687 11
+ 126 123
= 659 689
imp 690 11
all 691
imp 692 11
= 24 18
imp 693 694
imp 688 695
all 696
* 126 126
* 123 123
+ 698 699
* 700 126
* 123 126
+ 702 655
* 703 123
+ 701 704
* 16 16
* 19 19
+ 706 707
* 708 16
* 19 16
+ 710 657
* 711 19
+ 709 712
+ 705 713
* 24 22
+ 715 659
* 716 22
* 22 22
* 24 24
+ 718 719
* 720 24
+ 717 721
+ 714 722
* 703 126
* 700 123
+ 724 725
* 711 16
* 708 19
+ 727 728
+ 726 729
* 720 22
* 716 24
+ 731 732
+ 730 733
= 723 734
imp 735 11
imp 697 736
imp 683 737
imp 678 738
imp 672 739
imp 663 740
imp 660 741
imp 658 742
imp 656 743
all 744
all 745
all 746
all 747
all 748
all 749
imp 654 750"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 65 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 61 8
imp 100 95
all 101
imp 102 95
all 103
= 65 1
imp 105 95
all 106
imp 107 95
all 108
= 11 8
imp 110 95
all 111
imp 112 95
all 113
= 5 8
imp 115 95
all 116
imp 117 95
all 118
= 8 0
= 28 8
imp 121 95
all 122
imp 123 95
imp 120 124
all 125
all 126
v n3
+ 128 0
= 129 20
imp 130 95
all 131
imp 132 95
= 129 8
imp 134 95
all 135
imp 136 95
imp 124 137
imp 133 138
all 139
all 140
all 141
v n4
+ 143 0
= 144 128
imp 145 95
all 146
imp 147 95
+ 143 20
+ 149 0
+ 128 8
= 150 151
imp 152 95
all 153
imp 154 95
imp 124 155
imp 148 156
all 157
all 158
all 159
all 160
* 143 20
+ 162 0
* 128 8
= 163 164
imp 165 95
all 166
imp 167 95
imp 124 168
imp 148 169
all 170
all 171
all 172
all 173
+ 151 0
= 175 21
imp 176 95
all 177
imp 178 95
imp 179 133
all 180
all 181
all 182
s 20
+ 184 0
= 185 9
imp 186 95
all 187
imp 188 95
imp 124 189
all 190
all 191
= 10 8
imp 193 95
all 194
imp 195 95
imp 196 95
all 197
= 185 8
imp 199 95
all 200
imp 201 95
imp 120 95
imp 202 203
all 204
all 205
= 0 1
imp 207 95
s 0
= 8 209
imp 210 95
all 211
imp 212 95
imp 208 213
all 214
imp 124 95
= 11 20
imp 217 95
all 218
imp 219 95
imp 216 220
all 221
all 222
imp 203 202
imp 124 224
all 225
all 226
imp 220 120
imp 124 228
all 229
all 230
= 11 1
imp 232 207
all 233
all 234
* 20 209
* 8 209
= 236 237
imp 238 40
imp 133 239
all 240
all 241
all 242
all 239
all 244
all 245
= 129 21
imp 247 95
imp 105 248
imp 249 95
imp 250 95
all 251
imp 252 95
imp 253 95
all 254
imp 255 95
all 256
all 257
* 128 20
= 259 1
imp 260 106
imp 261 95
v n7
+ 263 20
v n6
+ 265 128
= 264 266
v n5
+ 268 0
+ 143 8
= 269 270
imp 271 95
imp 267 272
imp 273 95
imp 274 95
imp 262 275
imp 276 95
imp 277 95
all 278
imp 279 95
imp 280 95
all 281
imp 282 95
imp 283 95
all 284
imp 285 95
imp 286 95
all 287
imp 288 95
all 289
all 290
all 291
all 292
+ 268 20
+ 143 128
= 294 295
imp 247 271
imp 296 297
all 298
all 299
all 300
all 301
all 302
all 303
s 57
* 128 128
* 20 20
+ 306 307
* 128 0
+ 75 309
+ 308 310
* 8 8
* 0 0
+ 312 313
+ 311 314
* 305 315
* 20 128
+ 317 259
+ 164 76
+ 318 319
+ 70 65
+ 320 321
* 1 322
+ 316 323
+ 318 321
* 21 129
* 129 21
+ 326 327
+ 325 328
+ 324 329
* 1 315
* 305 322
+ 331 332
+ 308 314
* 129 129
* 21 21
+ 335 336
+ 334 337
+ 333 338
= 330 339
all 340
all 341
all 342
all 343
+ 263 143
+ 265 268
= 345 346
+ 263 128
+ 348 144
+ 265 20
+ 268 8
+ 350 351
= 349 352
imp 247 353
imp 347 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
+ 314 1
* 11 11
+ 321 365
= 364 366
imp 105 367
all 368
all 369
* 268 8
* 143 0
+ 371 372
+ 373 310
* 143 8
* 268 0
+ 375 376
+ 377 319
= 374 378
imp 296 379
all 380
all 381
all 382
all 383
all 384
all 385
* 263 128
* 265 20
+ 387 388
+ 389 377
* 265 128
* 263 20
+ 391 392
+ 393 373
= 390 394
imp 247 395
imp 347 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
* 268 143
= 406 1
+ 294 0
+ 295 8
= 408 409
* 268 268
* 143 143
+ 411 412
* 143 128
* 268 20
+ 414 415
+ 413 416
+ 417 308
* 305 418
* 143 268
+ 420 406
* 268 128
+ 422 162
+ 421 423
+ 424 318
* 305 425
+ 268 143
* 427 427
+ 128 20
* 429 429
+ 428 430
+ 431 365
+ 426 432
= 419 433
imp 410 434
imp 105 435
imp 260 436
imp 407 437
all 438
all 439
all 440
all 441
all 442
all 443
= 10 20
imp 445 95
all 446
imp 447 95
imp 216 448
all 449
all 450
imp 202 95
imp 452 220
all 453
all 454
s 143
+ 456 0
= 457 128
imp 458 95
all 459
imp 460 95
+ 57 0
= 462 20
imp 463 95
all 464
imp 465 95
s 162
+ 467 0
= 468 164
imp 469 95
all 470
imp 471 95
imp 124 472
imp 466 473
imp 461 474
all 475
all 476
all 477
all 478
+ 412 306
+ 259 375
+ 480 481
+ 307 312
+ 482 483
+ 484 1
* 128 143
+ 486 414
+ 162 164
+ 487 488
* 8 20
+ 490 75
+ 489 491
+ 492 0
= 485 493
imp 494 95
all 495
imp 496 95
imp 262 497
all 498
all 499
all 500
all 501
= 21 129
imp 247 503
all 504
all 505
all 506
all 507
* 263 263
* 265 265
+ 509 510
* 265 268
* 263 143
+ 512 513
+ 511 514
+ 515 413
+ 516 322
* 265 263
* 263 265
+ 518 519
* 263 268
* 265 143
+ 521 522
+ 520 523
+ 524 421
+ 525 315
= 517 526
imp 274 527
all 528
all 529
all 530
all 531
all 532
all 533
all 534
all 535
all 497
all 537
all 538
all 539
v n19
+ 541 1
v n18
+ 543 1
= 542 544
v n17
+ 546 1
v n16
+ 548 1
= 547 549
imp 550 95
imp 545 551
imp 552 95
imp 553 95
* 1 128
* 57 20
+ 555 556
* 1 8
+ 558 61
+ 557 559
v n30
+ 560 561
* 57 128
* 1 20
+ 563 564
* 57 8
+ 566 54
+ 565 567
v n31
+ 568 569
= 562 570
+ 559 565
+ 572 559
v n28
+ 573 574
+ 567 557
+ 576 567
v n29
+ 577 578
= 575 579
imp 580 95
imp 571 581
imp 582 95
imp 583 95
all 584
imp 585 95
imp 586 95
all 587
imp 588 95
imp 589 95
all 590
imp 591 95
imp 592 95
all 593
imp 594 95
imp 595 95
v n26
+ 560 597
v n27
+ 568 599
= 598 600
v n24
+ 573 602
v n25
+ 577 604
= 603 605
imp 606 95
imp 601 607
imp 608 95
imp 609 95
all 610
imp 611 95
imp 612 95
all 613
imp 614 95
imp 615 95
all 616
imp 617 95
imp 618 95
all 619
imp 620 95
imp 621 95
v n22
+ 560 623
v n23
+ 568 625
= 624 626
v n20
+ 573 628
v n21
+ 577 630
= 629 631
imp 632 95
imp 627 633
imp 634 95
imp 635 95
all 636
imp 637 95
imp 638 95
all 639
imp 640 95
imp 641 95
all 642
imp 643 95
imp 644 95
all 645
imp 646 95
v n35
* 263 648
v n34
* 265 650
+ 649 651
v n33
* 143 653
v n32
* 268 655
+ 654 656
+ 652 657
* 128 569
* 20 561
+ 659 660
* 0 578
* 8 574
+ 662 663
+ 661 664
+ 658 665
+ 666 1
* 265 648
* 263 650
+ 668 669
* 268 653
* 143 655
+ 671 672
+ 670 673
* 20 569
* 128 561
+ 675 676
* 8 578
* 0 574
+ 678 679
+ 677 680
+ 674 681
+ 682 57
= 667 683
* 263 653
* 265 655
+ 685 686
* 268 648
* 143 650
+ 688 689
+ 687 690
+ 691 657
* 128 578
* 20 574
+ 693 694
* 8 569
* 0 561
+ 696 697
+ 695 698
+ 699 664
+ 692 700
+ 701 1
* 265 653
* 263 655
+ 703 704
* 143 648
* 268 650
+ 706 707
+ 705 708
+ 709 673
* 20 578
* 128 574
+ 711 712
* 0 569
* 8 561
+ 714 715
+ 713 716
+ 717 680
+ 710 718
+ 719 1
= 702 720
imp 721 95
imp 684 722
imp 723 95
imp 724 95
all 725
imp 726 95
imp 727 95
all 728
imp 729 95
imp 730 95
all 731
imp 732 95
imp 733 95
all 734
imp 735 95
imp 736 95
all 737
imp 738 95
imp 739 95
all 740
imp 741 95
imp 742 95
all 743
imp 744 95
imp 745 95
all 746
imp 747 95
* 541 128
* 543 20
+ 749 750
* 548 8
* 546 0
+ 752 753
+ 751 754
+ 755 1
* 543 128
* 541 20
+ 757 758
* 546 8
* 548 0
+ 760 761
+ 759 762
+ 763 57
= 756 764
* 541 8
* 543 0
+ 766 767
* 546 128
* 548 20
+ 769 770
+ 768 771
+ 772 754
+ 773 1
* 543 8
* 541 0
+ 775 776
* 548 128
* 546 20
+ 778 779
+ 777 780
+ 781 762
+ 782 1
= 774 783
imp 784 95
imp 765 785
imp 786 95
imp 787 95
all 788
imp 789 95
imp 790 95
all 791
imp 792 95
imp 793 95
all 794
imp 795 95
imp 796 95
all 797
imp 798 95
* 569 569
* 561 561
+ 800 801
* 574 578
* 578 574
+ 803 804
+ 802 805
+ 806 20
* 561 569
* 569 561
+ 808 809
* 578 578
* 574 574
+ 811 812
+ 810 813
+ 814 128
= 807 815
* 569 578
* 561 574
+ 817 818
* 578 569
* 574 561
+ 820 821
+ 819 822
+ 823 805
+ 824 0
* 561 578
* 569 574
+ 826 827
* 574 569
* 578 561
+ 829 830
+ 828 831
+ 832 813
+ 833 8
= 825 834
imp 835 95
imp 816 836
imp 837 95
v n14
+ 665 839
v n15
+ 681 841
= 840 842
v n12
+ 700 844
v n13
+ 718 846
= 845 847
imp 848 95
imp 843 849
imp 850 95
imp 851 95
imp 838 852
imp 853 95
imp 854 95
all 855
imp 856 95
imp 857 95
all 858
imp 859 95
imp 860 95
all 861
imp 862 95
imp 863 95
all 864
imp 865 95
* 599 599
* 597 597
+ 867 868
* 602 604
* 604 602
+ 870 871
+ 869 872
+ 873 20
* 597 599
* 599 597
+ 875 876
* 604 604
* 602 602
+ 878 879
+ 877 880
+ 881 128
= 874 882
* 599 604
* 597 602
+ 884 885
* 604 599
* 602 597
+ 887 888
+ 886 889
+ 890 872
+ 891 0
* 597 604
* 599 602
+ 893 894
* 602 599
* 604 597
+ 896 897
+ 895 898
+ 899 880
+ 900 8
= 892 901
imp 902 95
imp 883 903
imp 904 95
* 128 599
* 20 597
+ 906 907
* 0 604
* 8 602
+ 909 910
+ 908 911
v n10
+ 912 913
* 20 599
* 128 597
+ 915 916
* 8 604
* 0 602
+ 918 919
+ 917 920
v n11
+ 921 922
= 914 923
* 128 604
* 20 602
+ 925 926
* 8 599
* 0 597
+ 928 929
+ 927 930
+ 931 911
v n8
+ 932 933
* 20 604
* 128 602
+ 935 936
* 0 599
* 8 597
+ 938 939
+ 937 940
+ 941 920
v n9
+ 942 943
= 934 944
imp 945 95
imp 924 946
imp 947 95
imp 948 95
imp 905 949
imp 950 95
imp 951 95
all 952
imp 953 95
imp 954 95
all 955
imp 956 95
imp 957 95
all 958
imp 959 95
imp 960 95
all 961
imp 962 95
* 625 625
* 623 623
+ 964 965
* 628 630
* 630 628
+ 967 968
+ 966 969
+ 970 20
* 623 625
* 625 623
+ 972 973
* 630 630
* 628 628
+ 975 976
+ 974 977
+ 978 128
= 971 979
* 625 630
* 623 628
+ 981 982
* 630 625
* 628 623
+ 984 985
+ 983 986
+ 987 969
+ 988 0
* 623 630
* 625 628
+ 990 991
* 628 625
* 630 623
+ 993 994
+ 992 995
+ 996 977
+ 997 8
= 989 998
imp 999 95
imp 980 1000
imp 1001 95
* 128 625
* 20 623
+ 1003 1004
* 0 630
* 8 628
+ 1006 1007
+ 1005 1008
+ 1009 265
* 20 625
* 128 623
+ 1011 1012
* 8 630
* 0 628
+ 1014 1015
+ 1013 1016
+ 1017 263
= 1010 1018
* 128 630
* 20 628
+ 1020 1021
* 8 625
* 0 623
+ 1023 1024
+ 1022 1025
+ 1026 1008
+ 1027 143
* 20 630
* 128 628
+ 1029 1030
* 0 625
* 8 623
+ 1032 1033
+ 1031 1034
+ 1035 1016
+ 1036 268
= 1028 1037
imp 1038 95
imp 1019 1039
imp 1040 95
imp 1041 95
imp 1002 1042
imp 1043 95
imp 1044 95
all 1045
imp 1046 95
imp 1047 95
all 1048
imp 1049 95
imp 1050 95
all 1051
imp 1052 95
imp 1053 95
all 1054
imp 1055 95
+ 922 263
* 839 128
* 841 20
+ 1058 1059
* 846 8
* 844 0
+ 1061 1062
+ 1060 1063
+ 1057 1064
+ 913 265
* 841 128
* 839 20
+ 1067 1068
* 844 8
* 846 0
+ 1070 1071
+ 1069 1072
+ 1066 1073
= 1065 1074
+ 943 268
* 839 8
* 841 0
+ 1077 1078
* 844 128
* 846 20
+ 1080 1081
+ 1079 1082
+ 1083 1063
+ 1076 1084
+ 933 143
* 841 8
* 839 0
+ 1087 1088
* 846 128
* 844 20
+ 1090 1091
+ 1089 1092
+ 1093 1072
+ 1086 1094
= 1085 1095
imp 1096 95
imp 1075 1097
imp 1098 95
imp 1099 95
imp 1056 1100
imp 1101 95
imp 1102 95
imp 963 1103
imp 1104 95
imp 1105 95
imp 866 1106
imp 1107 95
imp 1108 95
imp 799 1109
imp 1110 95
imp 1111 95
imp 748 1112
imp 1113 95
imp 1114 95
imp 647 1115
imp 1116 95
imp 1117 95
imp 622 1118
imp 1119 95
imp 1120 95
imp 596 1121
imp 1122 95
imp 1123 95
imp 554 1124
imp 1125 95
* 541 541
* 543 543
+ 1127 1128
* 543 546
* 541 548
+ 1130 1131
+ 1129 1132
* 546 546
* 548 548
+ 1134 1135
+ 1133 1136
+ 1137 1
* 543 541
* 541 543
+ 1139 1140
* 541 546
* 543 548
+ 1142 1143
+ 1141 1144
* 548 546
* 546 548
+ 1146 1147
+ 1145 1148
+ 1149 574
= 1138 1150
imp 1151 95
imp 1126 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
imp 1182 1182
= 8 1
imp 208 1184
imp 105 1185
all 1186
all 1187
imp 232 95
+ 8 1
= 1190 2
+ 1 1
= 1192 1192
imp 1193 95
imp 1191 1194
imp 1195 95
imp 1196 95
imp 1189 1197
imp 105 1198
all 1199
all 1200
+ 20 143
+ 1202 371
+ 20 128
+ 1204 376
= 1203 1205
imp 1206 95
all 1207
imp 1208 95
imp 1209 95
all 1210
imp 1211 95
+ 143 371
+ 128 376
= 1213 1214
imp 1215 95
all 1216
imp 1217 95
imp 1218 95
all 1219
imp 1220 95
imp 1212 1221
all 1222
all 1223
all 1224
all 1225
+ 149 371
+ 429 376
= 1227 1228
imp 1229 95
all 1230
imp 1231 95
imp 1232 95
all 1233
imp 1234 95
imp 1221 1235
all 1236
all 1237
all 1238
all 1239
= 270 429
* 263 8
+ 265 1242
* 263 0
+ 294 1244
= 1243 1245
imp 1246 95
all 1247
imp 1248 95
imp 1249 95
all 1250
imp 1251 95
+ 143 1242
+ 429 1244
= 1253 1254
imp 1255 95
all 1256
imp 1257 95
imp 1258 95
all 1259
imp 1260 95
imp 1252 1261
imp 1241 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
+ 128 375
+ 20 372
= 1270 1271
imp 1272 95
all 1273
imp 1274 95
imp 1275 95
all 1276
imp 1277 95
+ 20 375
+ 128 372
= 1279 1280
imp 1281 95
all 1282
imp 1283 95
imp 1284 95
all 1285
imp 1286 95
imp 1278 1287
all 1288
all 1289
all 1290
+ 20 1
+ 1292 372
= 1270 1293
imp 1294 95
all 1295
imp 1296 95
imp 1297 95
all 1298
imp 1299 95
+ 128 1
+ 1301 372
= 1279 1302
imp 1303 95
all 1304
imp 1305 95
imp 1306 95
all 1307
imp 1308 95
imp 1300 1309
all 1310
all 1311
all 1312
+ 414 564
+ 1314 375
+ 555 162
+ 1316 1
+ 1317 372
= 1315 1318
imp 1319 95
all 1320
imp 1321 95
imp 1322 95
all 1323
imp 1324 95
all 1325
all 1326
all 1327
+ 560 265
+ 568 263
= 1329 1330
+ 573 143
+ 577 268
= 1332 1333
imp 1334 95
imp 1331 1335
imp 1336 95
imp 1337 95
all 1338
imp 1339 95
imp 1340 95
all 1341
imp 1342 95
imp 1343 95
all 1344
imp 1345 95
imp 1346 95
all 1347
imp 1348 95
+ 268 128
s 305
* 1351 8
+ 1350 1352
+ 149 1
* 1351 0
+ 1354 1355
= 1353 1356
imp 1357 95
all 1358
imp 1359 95
imp 1360 95
all 1361
imp 1362 95
imp 1349 1363
all 1364
all 1365
all 1366
all 1367
all 1189
imp 1369 95
imp 1370 207
all 1371
= 309 20
imp 1373 95
all 1374
imp 1375 95
= 309 21
imp 1377 95
all 1378
imp 1379 95
= 309 8
imp 1381 95
all 1382
imp 1383 95
imp 1380 1384
imp 1376 1385
all 1386
all 1387
all 1388
imp 1380 1376
imp 1384 1390
all 1391
all 1392
all 1393
+ 20 164
+ 1 309
= 1395 1396
imp 1397 95
all 1398
imp 1399 95
imp 1400 95
all 1401
imp 1402 95
= 76 8
imp 1404 95
all 1405
imp 1406 95
imp 1403 1407
all 1408
all 1409
+ 560 143
+ 568 268
= 1411 1412
+ 573 1
+ 577 1
= 1414 1415
imp 1416 95
imp 1413 1417
imp 1418 95
imp 1419 95
all 1420
imp 1421 95
imp 1422 95
all 1423
imp 1424 95
imp 1425 95
all 1426
imp 1427 95
imp 1428 95
all 1429
imp 1430 95
= 1355 21
imp 1432 95
all 1433
imp 1434 95
imp 1431 1435
imp 105 1436
all 1437
all 1438
imp 1435 95
imp 1431 95
imp 1440 1441
imp 105 1442
all 1443
all 1444
imp 1363 1349
all 1446
all 1447
all 1448
all 1449
imp 1407 1403
all 1451
all 1452
imp 1435 1431
imp 105 1454
all 1455
all 1456
= 462 8
imp 1458 95
all 1459
imp 1460 95
= 28 75
imp 1462 95
all 1463
imp 1464 95
imp 1461 1465
all 1466
all 1467
imp 208 124
imp 1407 1469
all 1470
all 1471
= 54 8
imp 1473 95
all 1474
imp 1475 95
imp 1476 207
all 1477
= 65 20
imp 1479 95
all 1480
imp 1481 95
imp 1482 120
imp 1407 1483
all 1484
all 1485
= 76 143
imp 1487 95
all 1488
imp 1489 95
= 76 128
imp 1491 95
all 1492
imp 1493 95
= 65 268
imp 1495 95
all 1496
imp 1497 95
= 65 143
imp 1499 95
all 1500
imp 1501 95
= 65 128
imp 1503 95
all 1504
imp 1505 95
imp 1502 1506
imp 1498 1507
all 1508
imp 1509 95
imp 1494 1510
imp 1511 95
imp 1512 95
imp 1490 1513
imp 1514 95
imp 1502 1482
imp 1498 1516
all 1517
imp 1518 95
imp 1506 1519
imp 1520 95
imp 1521 95
imp 1502 1522
imp 1523 95
imp 1524 120
imp 1515 1525
all 1526
all 1527
all 1528
all 1529
imp 1482 1482
imp 108 1531
all 1532
imp 1533 95
imp 98 1534
imp 1535 95
imp 1536 95
imp 108 1537
imp 1538 95
all 1539
imp 1461 213
all 1541
= 462 9
imp 1543 95
all 1544
imp 1545 95
all 1546
s 128
= 10 1548
imp 1549 95
all 1550
imp 1551 95
* 1548 0
+ 1553 8
= 1554 20
imp 1555 95
all 1556
imp 1557 95
imp 1558 95
imp 1552 1559
imp 1560 95
imp 1561 95
all 1562
imp 1563 95
all 1564
all 1565
= 10 128
imp 1567 95
all 1568
imp 1569 95
+ 75 0
= 1571 128
imp 1572 95
imp 1570 1573
imp 1574 95
imp 1575 95
all 1576
imp 1577 95
imp 1578 95
all 1579
imp 1580 95
imp 1461 1581
all 1582
all 1583
= 20 1
= 0 128
imp 1585 1586
= 462 128
imp 1588 95
all 1589
imp 1590 95
+ 309 8
= 1592 143
imp 1593 95
all 1594
imp 1595 95
imp 1596 95
imp 1570 1597
imp 1598 95
imp 1591 1599
imp 1600 95
imp 1587 1601
imp 1602 95
imp 1575 1603
all 1604
all 1605
all 1606
all 1607
= 0 20
imp 1184 1609
+ 76 8
= 1611 128
imp 1612 95
all 1613
imp 1614 95
imp 1615 95
imp 448 1616
imp 1617 95
imp 466 1618
imp 1619 95
imp 1610 1620
imp 1621 95
imp 1622 95
all 1623
imp 1624 95
all 1625
all 1626
imp 189 124
all 1628
all 1629
+ 128 371
+ 20 376
= 1631 1632
imp 1633 95
all 1634
imp 1635 95
imp 1636 95
all 1637
imp 1638 95
= 1213 1632
imp 1640 95
all 1641
imp 1642 95
imp 1643 95
all 1644
imp 1645 95
imp 1639 1646
imp 1221 1647
all 1648
all 1649
all 1650
all 1651
= 372 128
imp 1653 95
all 1654
imp 1655 95
imp 1278 1639
imp 1656 1657
all 1658
all 1659
all 1660
all 1661
imp 1498 1482
imp 1502 1663
all 1664
imp 1665 95
imp 1502 1666
imp 1667 95
imp 1668 95
imp 1506 1669
imp 1670 95
imp 1506 1663
all 1672
imp 1673 95
imp 1502 1674
imp 1675 95
imp 1676 95
imp 1482 1677
imp 1678 95
imp 1671 1679
imp 1221 1680
all 1681
all 1682
all 1683
all 1684
imp 1585 1184
= 10 143
imp 1687 95
all 1688
imp 1689 95
+ 259 0
= 1691 143
imp 1692 95
imp 1690 1693
imp 1694 95
imp 1695 95
all 1696
imp 1697 95
imp 1591 1698
imp 1699 95
imp 1686 1700
imp 1701 95
imp 1575 1702
all 1703
all 1704
all 1705
all 1706
imp 1184 207
imp 466 1578
imp 1709 95
imp 1708 1710
imp 1711 95
imp 1712 95
all 1713
imp 1714 95
all 1715
all 1716
s 268
= 457 1718
imp 1719 95
all 1720
imp 1721 95
* 456 8
+ 1723 128
= 1724 268
* 456 0
+ 1726 20
= 1727 268
imp 1728 220
imp 1725 1729
imp 1722 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
+ 1548 0
= 1738 268
imp 1739 95
all 1740
imp 1741 95
+ 414 20
= 1743 268
imp 1744 95
imp 1742 1745
imp 1746 95
= 10 268
imp 1748 95
all 1749
imp 1750 95
+ 375 0
= 1752 268
imp 1753 95
imp 1751 1754
imp 1755 95
= 128 8
= 20 0
imp 1758 95
imp 1757 1759
imp 1760 95
imp 1756 1761
imp 1747 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
imp 1603 1575
imp 1702 1770
imp 1591 1771
all 1772
all 1773
all 1774
all 1775
imp 1603 1572
imp 1702 1777
all 1778
all 1779
all 1780
all 1781
+ 143 309
= 1395 1783
imp 1784 95
all 1785
imp 1786 95
imp 1787 95
all 1788
imp 1789 95
imp 1622 1790
all 1791
all 1792
all 1793
imp 1506 1482
imp 1502 1795
all 1796
imp 1797 95
imp 1482 1798
imp 1799 95
imp 1800 95
imp 1506 1801
imp 1802 95
imp 1506 1516
all 1804
imp 1805 95
imp 1506 1806
imp 1807 95
imp 1808 95
imp 1482 1809
imp 1810 95
imp 1803 1811
all 1812
all 1813
all 1814
* 933 268
+ 1816 143
= 1817 263
* 933 20
+ 414 1819
* 933 0
+ 375 1821
+ 1822 265
= 1820 1823
+ 20 371
* 933 1825
+ 1826 387
+ 0 422
* 933 1828
+ 1829 1242
+ 1830 265
= 1827 1831
imp 1824 1832
imp 1818 1833
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
all 1842
= 129 143
imp 1844 95
all 1845
imp 1846 95
+ 391 415
* 265 8
+ 1849 376
+ 1850 143
= 1848 1851
imp 1852 95
all 1853
imp 1854 95
imp 1855 95
all 1856
imp 1857 95
imp 1858 95
all 1859
imp 1860 95
imp 1861 95
all 1862
imp 1863 95
imp 1803 1864
imp 1847 1865
all 1866
all 1867
all 1868
all 1869
all 1865
all 1871
all 1872
= 0 57
imp 1482 1874
imp 1506 1875
all 1876
= 61 20
imp 1878 95
all 1879
imp 1880 95
= 65 57
imp 1882 95
all 1883
imp 1884 95
imp 1482 1885
imp 1506 1886
all 1887
imp 1888 95
imp 103 1889
imp 1890 95
imp 1891 95
imp 1881 1892
imp 1893 95
imp 1877 1894
all 1895
all 1896
+ 373 57
= 423 1898
imp 1899 95
all 1900
imp 1901 95
imp 1902 95
all 1903
imp 1904 95
imp 1905 95
all 1906
imp 1907 95
imp 1908 95
all 1909
imp 1910 95
imp 1877 1911
all 1912
all 1913
* 8 268
* 0 143
+ 1915 1916
* 20 427
* 128 1
+ 1918 1919
+ 1917 1920
* 0 268
* 8 143
+ 1922 1923
* 128 427
* 20 1
+ 1925 1926
+ 1924 1927
= 1921 1928
imp 1929 95
all 1930
imp 1931 95
imp 1932 95
all 1933
imp 1934 95
imp 260 1935
all 1936
all 1937
all 1938
all 1939
+ 922 265
+ 913 263
= 1941 1942
+ 943 143
+ 933 268
= 1944 1945
imp 1946 95
imp 1943 1947
imp 1948 95
+ 922 20
+ 913 128
= 1950 1951
+ 943 0
+ 933 8
= 1953 1954
imp 1955 95
imp 1952 1956
imp 1957 95
imp 274 1958
imp 1949 1959
all 1960
all 1961
all 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
all 1970
all 1971
+ 841 913
+ 839 922
= 1973 1974
+ 846 933
+ 844 943
= 1976 1977
imp 1978 95
imp 1975 1979
imp 1980 95
+ 841 263
+ 913 20
+ 1982 1983
+ 839 265
+ 922 128
+ 1985 1986
= 1984 1987
+ 846 268
+ 933 0
+ 1989 1990
+ 844 143
+ 943 8
+ 1992 1993
= 1991 1994
imp 1995 95
imp 1988 1996
imp 1997 95
imp 274 1998
imp 1981 1999
all 2000
all 2001
all 2002
all 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
all 2011
all 2012
all 2013
all 2014
all 2015
* 1 1
+ 2017 2017
+ 319 2018
+ 2019 310
+ 310 2018
+ 2021 319
= 2020 2022
+ 1919 1926
+ 558 54
+ 2024 2025
+ 2026 2018
+ 2027 1
+ 1926 1919
+ 2029 2025
+ 2030 2018
+ 2031 1
= 2028 2032
imp 2033 95
imp 2023 2034
imp 2035 95
all 2036
all 2037
all 2038
all 2039
= 65 427
imp 2041 95
all 2042
imp 2043 95
= 65 429
imp 2045 95
all 2046
imp 2047 95
imp 2048 1874
imp 2044 2049
all 2050
* 263 922
* 265 913
+ 2052 2053
* 143 1
* 268 1
+ 2055 2056
+ 2054 2057
* 128 943
* 20 933
+ 2059 2060
* 8 1
+ 51 2062
+ 2061 2063
+ 2058 2064
+ 2065 1
* 265 922
* 263 913
+ 2067 2068
+ 2056 2055
+ 2069 2070
* 20 943
* 128 933
+ 2072 2073
+ 2062 51
+ 2074 2075
+ 2071 2076
+ 2077 57
= 2066 2078
* 263 1
* 265 1
+ 2080 2081
* 268 922
* 143 913
+ 2083 2084
+ 2082 2085
+ 2086 2057
* 8 943
* 0 933
+ 2088 2089
+ 2024 2090
+ 2091 2063
+ 2087 2092
+ 2093 1
+ 2081 2080
* 143 922
* 268 913
+ 2096 2097
+ 2095 2098
+ 2099 2070
* 0 943
* 8 933
+ 2101 2102
+ 2029 2103
+ 2104 2075
+ 2100 2105
+ 2106 1
= 2094 2107
imp 2108 95
imp 2079 2109
imp 2110 95
imp 2111 95
all 2112
imp 2113 95
imp 2114 95
all 2115
imp 2116 95
imp 2117 95
all 2118
imp 2119 95
imp 2120 95
all 2121
imp 2122 95
imp 2123 95
all 2124
imp 2125 95
imp 2126 95
all 2127
imp 2128 95
imp 2129 95
all 2130
imp 2131 95
imp 2132 95
all 2133
imp 2134 95
imp 2051 2135
imp 105 2136
imp 260 2137
all 2138
all 2139
all 2140
all 2141
+ 565 2025
+ 2143 1
+ 557 2025
+ 2145 57
= 2144 2146
+ 555 564
+ 567 2148
+ 2149 2025
+ 2150 1
+ 559 2148
+ 2152 2025
+ 2153 1
= 2151 2154
imp 2155 95
imp 2147 2156
imp 2157 95
imp 2158 95
all 2159
imp 2160 95
imp 2161 95
all 2162
imp 2163 95
imp 2164 95
all 2165
imp 2166 95
imp 2167 95
all 2168
imp 2169 95
+ 413 2018
+ 2171 20
+ 421 2018
+ 2173 128
= 2172 2174
* 1 268
* 1 143
+ 2176 2177
+ 2070 2178
+ 2179 2018
+ 2180 0
+ 2057 2178
+ 2182 2018
+ 2183 8
= 2181 2184
imp 2185 95
imp 2175 2186
imp 2187 95
* 128 268
* 20 143
+ 2189 2190
+ 2191 2063
* 421 268
* 413 143
+ 2193 2194
+ 2192 2195
* 20 268
+ 2197 486
+ 2198 2075
* 413 268
* 421 143
+ 2200 2201
+ 2199 2202
= 2196 2203
+ 2024 1917
+ 2205 2063
+ 2206 1
+ 2029 1924
+ 2208 2075
+ 2209 1
= 2207 2210
imp 2211 95
imp 2204 2212
imp 2213 95
imp 2214 95
imp 2188 2215
imp 2216 95
imp 2217 95
all 2218
imp 2219 95
imp 2220 95
all 2221
imp 2222 95
imp 2223 95
all 2224
imp 2225 95
imp 2226 95
all 2227
imp 2228 95
all 2229
all 2230
+ 8 20
+ 0 128
= 2232 2233
imp 247 2234
all 2235
all 2236
all 2237
all 2238
+ 128 265
+ 20 263
= 2240 2241
+ 8 143
+ 0 268
= 2243 2244
imp 2245 95
imp 2242 2246
imp 2247 95
imp 274 2248
all 2249
all 2250
all 2251
all 2252
all 2253
all 2254
all 2255
all 2256
* 20 263
* 128 265
+ 2258 2259
+ 2260 1917
+ 390 2261
* 128 263
* 20 265
+ 2263 2264
+ 2265 1924
+ 394 2266
= 2262 2267
* 265 0
+ 1242 2269
+ 2270 423
+ 2271 377
* 0 263
* 8 265
+ 2273 2274
+ 2198 2275
+ 2276 1917
+ 2272 2277
+ 1849 1244
+ 2279 416
+ 2280 373
* 8 263
* 0 265
+ 2282 2283
+ 2191 2284
+ 2285 1924
+ 2281 2286
= 2278 2287
imp 2288 95
imp 2268 2289
imp 2290 95
all 2291
all 2292
all 2293
all 2294
all 2295
all 2296
all 2297
all 2298
* 128 57
+ 2300 1926
+ 2301 2063
+ 2302 20
* 20 57
+ 2304 1919
+ 2305 2075
+ 2306 128
= 2303 2307
* 8 57
+ 2309 51
+ 2024 2310
+ 2311 2063
+ 2312 0
+ 58 2062
+ 2029 2314
+ 2315 2075
+ 2316 8
= 2313 2317
imp 2318 95
imp 2308 2319
imp 2320 95
all 2321
all 2322
all 2323
all 2324
= 1355 346
imp 2326 95
all 2327
imp 2328 95
imp 2329 95
= 1355 295
imp 2331 95
all 2332
imp 2333 95
imp 2334 95
+ 263 265
= 65 2336
imp 2337 95
all 2338
imp 2339 95
imp 2044 1874
imp 2340 2341
all 2342
* 308 128
* 318 20
+ 2344 2345
+ 2202 2346
* 321 8
* 314 0
+ 2348 2349
+ 2347 2350
* 318 128
* 308 20
+ 2352 2353
+ 2195 2354
* 314 8
* 321 0
+ 2356 2357
+ 2355 2358
= 2351 2359
imp 2360 95
imp 2343 2361
imp 1435 2362
imp 2335 2363
imp 2330 2364
imp 1189 2365
imp 105 2366
imp 260 2367
imp 407 2368
all 2369
all 2370
all 2371
all 2372
all 2373
all 2374
imp 1182 2375
hyp
mp 1182 2377 2377
intro 2378
intro 2379
+ 2062 1926
+ 483 2381
+ 2382 2018
+ 2383 1
+ 1926 2062
+ 491 2385
+ 2386 2018
+ 2387 0
= 2384 2388
imp 2389 95
all 2390
+ 1926 164
+ 308 2392
+ 2017 312
+ 2393 2394
+ 2395 1
+ 1919 75
+ 318 2397
+ 2062 558
+ 2398 2399
+ 2400 0
= 2396 2401
imp 2402 95
all 2403
imp 2404 95
+ 411 306
+ 259 371
+ 2406 2407
+ 2408 483
+ 2409 1
+ 2189 422
+ 415 164
+ 2411 2412
+ 2413 491
+ 2414 0
= 2410 2415
imp 2416 95
all 2417
imp 2418 95
all 2419
all 2420
spec 539 8 2377
spec 2421 0 2422
spec 537 1 2423
spec 2405 1 2424
= 1292 1190
imp 2426 1194
imp 2427 95
imp 2428 95
+ 560 943
+ 568 913
= 2430 2431
imp 2432 1417
imp 2433 95
imp 2434 95
all 2435
imp 2436 95
imp 2437 95
all 2438
imp 2439 95
imp 2440 95
all 2441
imp 2442 95
imp 2443 95
all 2444
imp 2445 95
imp 2446 95
+ 560 263
+ 568 933
= 2448 2449
imp 2450 1417
imp 2451 95
imp 2452 95
all 2453
imp 2454 95
imp 2455 95
all 2456
imp 2457 95
imp 2458 95
all 2459
imp 2460 95
imp 2461 95
all 2462
imp 2463 95
imp 2464 95
+ 560 268
+ 568 265
= 2466 2467
imp 2468 1417
imp 2469 95
imp 2470 95
all 2471
imp 2472 95
imp 2473 95
all 2474
imp 2475 95
imp 2476 95
all 2477
imp 2478 95
imp 2479 95
all 2480
imp 2481 95
* 263 839
* 265 846
+ 2483 2484
+ 2485 2057
* 128 844
* 20 922
+ 2487 2488
+ 2489 2063
+ 2486 2490
+ 2491 1
* 265 839
* 263 846
+ 2493 2494
+ 2495 2070
* 20 844
* 128 922
+ 2497 2498
+ 2499 2075
+ 2496 2500
+ 2501 57
= 2492 2502
* 268 839
* 143 846
+ 2504 2505
+ 2082 2506
+ 2507 2057
* 8 844
* 0 922
+ 2509 2510
+ 2024 2511
+ 2512 2063
+ 2508 2513
+ 2514 1
* 143 839
* 268 846
+ 2516 2517
+ 2095 2518
+ 2519 2070
* 0 844
* 8 922
+ 2521 2522
+ 2029 2523
+ 2524 2075
+ 2520 2525
+ 2526 1
= 2515 2527
imp 2528 95
imp 2503 2529
imp 2530 95
imp 2531 95
all 2532
imp 2533 95
imp 2534 95
all 2535
imp 2536 95
imp 2537 95
all 2538
imp 2539 95
imp 2540 95
all 2541
imp 2542 95
imp 2543 95
all 2544
imp 2545 95
imp 2546 95
all 2547
imp 2548 95
imp 2549 95
all 2550
imp 2551 95
imp 2552 95
all 2553
imp 2554 95
* 913 913
* 943 943
+ 2556 2557
+ 2558 2018
+ 2559 20
* 943 913
* 913 943
+ 2561 2562
+ 2563 2018
+ 2564 128
= 2560 2565
* 913 1
* 943 1
+ 2567 2568
* 1 913
* 1 943
+ 2570 2571
+ 2569 2572
+ 2573 2018
+ 2574 0
+ 2568 2567
+ 2576 2572
+ 2577 2018
+ 2578 8
= 2575 2579
imp 2580 95
imp 2566 2581
imp 2582 95
* 128 913
+ 2584 2072
+ 2585 2063
* 2563 913
* 2558 943
+ 2587 2588
+ 2586 2589
* 20 913
+ 2591 2059
+ 2592 2075
* 2558 913
* 2563 943
+ 2594 2595
+ 2593 2596
= 2590 2597
* 8 913
+ 2599 2101
+ 2024 2600
+ 2601 2063
+ 2602 1
* 0 913
+ 2604 2088
+ 2029 2605
+ 2606 2075
+ 2607 1
= 2603 2608
imp 2609 95
imp 2598 2610
imp 2611 95
imp 2612 95
imp 2583 2613
imp 2614 95
imp 2615 95
all 2616
imp 2617 95
imp 2618 95
all 2619
imp 2620 95
imp 2621 95
all 2622
imp 2623 95
imp 2624 95
all 2625
imp 2626 95
* 933 933
+ 2628 509
+ 2629 2018
+ 2630 20
* 263 933
* 933 263
+ 2632 2633
+ 2634 2018
+ 2635 128
= 2631 2636
* 933 1
+ 2638 2080
* 1 933
* 1 263
+ 2640 2641
+ 2639 2642
+ 2643 2018
+ 2644 0
+ 2080 2638
+ 2646 2642
+ 2647 2018
+ 2648 8
= 2645 2649
imp 2650 95
imp 2637 2651
imp 2652 95
+ 2073 2258
+ 2654 2063
* 2634 933
* 2629 263
+ 2656 2657
+ 2655 2658
+ 2060 2263
+ 2660 2075
* 2629 933
* 2634 263
+ 2662 2663
+ 2661 2664
= 2659 2665
+ 2102 2273
+ 2024 2667
+ 2668 2063
+ 2669 1
+ 2089 2282
+ 2029 2671
+ 2672 2075
+ 2673 1
= 2670 2674
imp 2675 95
imp 2666 2676
imp 2677 95
imp 2678 95
imp 2653 2679
imp 2680 95
imp 2681 95
all 2682
imp 2683 95
imp 2684 95
all 2685
imp 2686 95
imp 2687 95
all 2688
imp 2689 95
imp 2690 95
all 2691
imp 2692 95
+ 510 411
+ 2694 2018
+ 2695 20
* 268 265
+ 2697 512
+ 2698 2018
+ 2699 128
= 2696 2700
+ 2081 2056
* 1 265
+ 2703 2176
+ 2702 2704
+ 2705 2018
+ 2706 0
+ 2056 2081
+ 2708 2704
+ 2709 2018
+ 2710 8
= 2707 2711
imp 2712 95
imp 2701 2713
imp 2714 95
+ 2259 2197
+ 2716 2063
* 2698 265
* 2694 268
+ 2718 2719
+ 2717 2720
+ 2264 2189
+ 2722 2075
* 2694 265
* 2698 268
+ 2724 2725
+ 2723 2726
= 2721 2727
+ 2274 1922
+ 2024 2729
+ 2730 2063
+ 2731 1
+ 2283 1915
+ 2029 2733
+ 2734 2075
+ 2735 1
= 2732 2736
imp 2737 95
imp 2728 2738
imp 2739 95
imp 2740 95
imp 2715 2741
imp 2742 95
imp 2743 95
all 2744
imp 2745 95
imp 2746 95
all 2747
imp 2748 95
imp 2749 95
all 2750
imp 2751 95
imp 2752 95
all 2753
imp 2754 95
* 480 143
* 487 128
+ 2756 2757
+ 2726 2758
* 483 20
* 491 8
+ 2760 2761
* 1 2762
* 491 20
* 483 8
+ 2764 2765
* 57 2766
+ 2763 2767
+ 2768 2018
+ 2759 2769
* 487 143
* 480 128
+ 2771 2772
+ 2720 2773
* 57 2762
* 1 2766
+ 2775 2776
+ 2777 2018
+ 2774 2778
= 2770 2779
* 57 1
+ 2017 2781
+ 2763 2776
+ 2782 2783
+ 2784 2018
+ 1192 2785
+ 2781 2017
+ 2787 2783
+ 2788 2018
+ 1192 2789
= 2786 2790
imp 2791 95
imp 2780 2792
imp 2793 95
imp 2794 95
imp 2755 2795
imp 2796 95
imp 2797 95
imp 2693 2798
imp 2799 95
imp 2800 95
imp 2627 2801
imp 2802 95
imp 2803 95
imp 2170 2804
imp 2805 95
imp 2806 95
imp 2555 2807
imp 2808 95
imp 2809 95
imp 2482 2810
imp 2811 95
imp 2812 95
imp 2465 2813
imp 2814 95
imp 2815 95
imp 2447 2816
imp 2817 95
imp 2818 95
imp 2429 2819
imp 2820 95
= 1301 1292
imp 2822 1194
imp 2823 95
imp 2824 95
+ 560 913
+ 568 922
= 2826 2827
imp 2828 1417
imp 2829 95
imp 2830 95
all 2831
imp 2832 95
imp 2833 95
all 2834
imp 2835 95
imp 2836 95
all 2837
imp 2838 95
imp 2839 95
all 2840
imp 2841 95
imp 2842 95
+ 560 933
+ 568 943
= 2844 2845
imp 2846 1417
imp 2847 95
imp 2848 95
all 2849
imp 2850 95
imp 2851 95
all 2852
imp 2853 95
imp 2854 95
all 2855
imp 2856 95
imp 2857 95
all 2858
imp 2859 95
imp 2860 95
imp 1331 1417
imp 2862 95
imp 2863 95
all 2864
imp 2865 95
imp 2866 95
all 2867
imp 2868 95
imp 2869 95
all 2870
imp 2871 95
imp 2872 95
all 2873
imp 2874 95
* 263 841
+ 2876 2493
+ 2877 2057
* 128 846
+ 2879 2497
+ 2880 2063
+ 2878 2881
+ 2882 1
* 265 841
+ 2884 2483
+ 2885 2070
* 20 846
+ 2887 2487
+ 2888 2075
+ 2886 2889
+ 2890 57
= 2883 2891
* 268 841
+ 2893 2516
+ 2082 2894
+ 2895 2057
* 8 846
+ 2897 2521
+ 2024 2898
+ 2899 2063
+ 2896 2900
+ 2901 1
* 143 841
+ 2903 2504
+ 2095 2904
+ 2905 2070
* 0 846
+ 2907 2509
+ 2029 2908
+ 2909 2075
+ 2906 2910
+ 2911 1
= 2902 2912
imp 2913 95
imp 2892 2914
imp 2915 95
imp 2916 95
all 2917
imp 2918 95
imp 2919 95
all 2920
imp 2921 95
imp 2922 95
all 2923
imp 2924 95
imp 2925 95
all 2926
imp 2927 95
imp 2928 95
all 2929
imp 2930 95
imp 2931 95
all 2932
imp 2933 95
imp 2934 95
all 2935
imp 2936 95
imp 2937 95
all 2938
imp 2939 95
* 922 922
+ 2941 2556
+ 2942 2018
+ 2943 20
* 913 922
* 922 913
+ 2945 2946
+ 2947 2018
+ 2948 128
= 2944 2949
* 922 1
+ 2951 2567
* 1 922
+ 2953 2570
+ 2952 2954
+ 2955 2018
+ 2956 0
+ 2567 2951
+ 2958 2954
+ 2959 2018
+ 2960 8
= 2957 2961
imp 2962 95
imp 2950 2963
imp 2964 95
+ 2498 2591
+ 2966 2063
* 2947 922
* 2942 913
+ 2968 2969
+ 2967 2970
+ 2488 2584
+ 2972 2075
* 2942 922
* 2947 913
+ 2974 2975
+ 2973 2976
= 2971 2977
+ 2522 2604
+ 2024 2979
+ 2980 2063
+ 2981 1
+ 2510 2599
+ 2029 2983
+ 2984 2075
+ 2985 1
= 2982 2986
imp 2987 95
imp 2978 2988
imp 2989 95
imp 2990 95
imp 2965 2991
imp 2992 95
imp 2993 95
all 2994
imp 2995 95
imp 2996 95
all 2997
imp 2998 95
imp 2999 95
all 3000
imp 3001 95
imp 3002 95
all 3003
imp 3004 95
+ 2557 2628
+ 3006 2018
+ 3007 20
* 933 943
* 943 933
+ 3009 3010
+ 3011 2018
+ 3012 128
= 3008 3013
+ 2568 2638
+ 2571 2640
+ 3015 3016
+ 3017 2018
+ 3018 0
+ 2638 2568
+ 3020 3016
+ 3021 2018
+ 3022 8
= 3019 3023
imp 3024 95
imp 3014 3025
imp 3026 95
* 3011 943
* 3006 933
+ 3028 3029
+ 2064 3030
* 3006 943
* 3011 933
+ 3032 3033
+ 2076 3034
= 3031 3035
+ 2092 1
+ 2105 1
= 3037 3038
imp 3039 95
imp 3036 3040
imp 3041 95
imp 3042 95
imp 3027 3043
imp 3044 95
imp 3045 95
all 3046
imp 3047 95
imp 3048 95
all 3049
imp 3050 95
imp 3051 95
all 3052
imp 3053 95
imp 3054 95
all 3055
imp 3056 95
+ 511 2018
+ 3058 20
+ 520 2018
+ 3060 128
= 3059 3061
+ 2641 2703
+ 2082 3063
+ 3064 2018
+ 3065 0
+ 2095 3063
+ 3067 2018
+ 3068 8
= 3066 3069
imp 3070 95
imp 3062 3071
imp 3072 95
+ 2265 2063
* 520 263
* 511 265
+ 3075 3076
+ 3074 3077
+ 2260 2075
* 511 263
* 520 265
+ 3080 3081
+ 3079 3082
= 3078 3083
+ 2024 2284
+ 3085 2063
+ 3086 143
+ 2029 2275
+ 3088 2075
+ 3089 1
= 3087 3090
imp 3091 95
imp 3084 3092
imp 3093 95
imp 3094 95
imp 3073 3095
imp 3096 95
imp 3097 95
all 3098
imp 3099 95
imp 3100 95
all 3101
imp 3102 95
imp 3103 95
all 3104
imp 3105 95
imp 3106 95
all 3107
imp 3108 95
+ 3082 2202
* 1 2346
* 57 2354
+ 3111 3112
+ 2017 54
+ 3113 3114
+ 3110 3115
+ 3077 2195
* 57 2346
* 1 2354
+ 3118 3119
+ 3120 3114
+ 3117 3121
= 3116 3122
+ 2017 61
+ 3111 3119
+ 3124 3125
+ 3126 3114
+ 1192 3127
+ 2781 54
+ 3129 3125
+ 3130 3114
+ 1192 3131
= 3128 3132
imp 3133 95
imp 3123 3134
imp 3135 95
imp 3136 95
imp 3109 3137
imp 3138 95
imp 3139 95
imp 3057 3140
imp 3141 95
imp 3142 95
imp 3005 3143
imp 3144 95
imp 3145 95
imp 2170 3146
imp 3147 95
imp 3148 95
imp 2940 3149
imp 3150 95
imp 3151 95
imp 2875 3152
imp 3153 95
imp 3154 95
imp 2861 3155
imp 3156 95
imp 3157 95
imp 2843 3158
imp 3159 95
imp 3160 95
imp 2825 3161
imp 3162 95
+ 308 2029
+ 3164 2018
+ 3165 1
+ 318 2024
+ 3167 2018
+ 3168 8
= 3166 3169
imp 3170 95
imp 3163 3171
+ 143 1
= 3173 1301
imp 3174 1194
imp 3175 95
imp 3176 95
+ 560 922
+ 568 844
= 3178 3179
imp 3180 1417
imp 3181 95
imp 3182 95
all 3183
imp 3184 95
imp 3185 95
all 3186
imp 3187 95
imp 3188 95
all 3189
imp 3190 95
imp 3191 95
all 3192
imp 3193 95
imp 3194 95
* 263 548
+ 3196 2884
+ 3197 2057
* 128 839
+ 3199 2887
+ 3200 2063
+ 3198 3201
+ 3202 1
* 265 548
+ 3204 2876
+ 3205 2070
* 20 839
+ 3207 2879
+ 3208 2075
+ 3206 3209
+ 3210 57
= 3203 3211
* 268 548
+ 3213 2903
+ 2082 3214
+ 3215 2057
* 8 839
+ 3217 2907
+ 2024 3218
+ 3219 2063
+ 3216 3220
+ 3221 1
* 143 548
+ 3223 2893
+ 2095 3224
+ 3225 2070
* 0 839
+ 3227 2897
+ 2029 3228
+ 3229 2075
+ 3226 3230
+ 3231 1
= 3222 3232
imp 3233 95
imp 3212 3234
imp 3235 95
imp 3236 95
all 3237
imp 3238 95
imp 3239 95
all 3240
imp 3241 95
imp 3242 95
all 3243
imp 3244 95
imp 3245 95
all 3246
imp 3247 95
imp 3248 95
all 3249
imp 3250 95
imp 3251 95
all 3252
imp 3253 95
imp 3254 95
all 3255
imp 3256 95
imp 3257 95
all 3258
imp 3259 95
* 844 844
+ 3261 2941
+ 3262 2018
+ 3263 20
* 922 844
* 844 922
+ 3265 3266
+ 3267 2018
+ 3268 128
= 3264 3269
* 844 1
+ 3271 2951
* 1 844
+ 3273 2953
+ 3272 3274
+ 3275 2018
+ 3276 0
+ 2951 3271
+ 3278 3274
+ 3279 2018
+ 3280 8
= 3277 3281
imp 3282 95
imp 3270 3283
imp 3284 95
* 3267 844
* 3262 922
+ 3286 3287
+ 2490 3288
* 3262 844
* 3267 922
+ 3290 3291
+ 2500 3292
= 3289 3293
+ 2513 1
+ 2525 1
= 3295 3296
imp 3297 95
imp 3294 3298
imp 3299 95
imp 3300 95
imp 3285 3301
imp 3302 95
imp 3303 95
all 3304
imp 3305 95
imp 3306 95
all 3307
imp 3308 95
imp 3309 95
all 3310
imp 3311 95
imp 3312 95
all 3313
imp 3314 95
+ 2669 143
+ 2673 268
= 3316 3317
imp 3318 95
imp 2666 3319
imp 3320 95
imp 3321 95
imp 2653 3322
imp 3323 95
imp 3324 95
all 3325
imp 3326 95
imp 3327 95
all 3328
imp 3329 95
imp 3330 95
all 3331
imp 3332 95
imp 3333 95
all 3334
imp 3335 95
+ 2664 2726
* 1 2758
* 57 2773
+ 3338 3339
+ 3340 2025
+ 3337 3341
+ 2658 2720
* 57 2758
* 1 2773
+ 3344 3345
+ 3346 2025
+ 3343 3347
= 3342 3348
+ 3338 3345
+ 559 3350
+ 3351 2025
+ 1192 3352
+ 567 3350
+ 3354 2025
+ 1192 3355
= 3353 3356
imp 3357 95
imp 3349 3358
imp 3359 95
imp 3360 95
imp 3336 3361
imp 3362 95
imp 3363 95
imp 2627 3364
imp 3365 95
imp 3366 95
imp 3315 3367
imp 3368 95
imp 3369 95
imp 2170 3370
imp 3371 95
imp 3372 95
imp 3260 3373
imp 3374 95
imp 3375 95
imp 2464 3376
imp 3377 95
imp 3378 95
imp 2447 3379
imp 3380 95
imp 3381 95
imp 3195 3382
imp 3383 95
imp 3384 95
imp 3177 3385
imp 3386 95
+ 1919 2055
+ 480 3388
+ 3389 2018
+ 3390 1
+ 2055 1919
+ 487 3392
+ 3393 2018
+ 3394 20
= 3391 3395
imp 3396 95
imp 3387 3397
all 3398
+ 268 1
= 3400 3173
imp 3401 1194
imp 3402 95
imp 3403 95
+ 560 844
+ 568 846
= 3405 3406
imp 3407 1417
imp 3408 95
imp 3409 95
all 3410
imp 3411 95
imp 3412 95
all 3413
imp 3414 95
imp 3415 95
all 3416
imp 3417 95
imp 3418 95
all 3419
imp 3420 95
imp 3421 95
* 263 546
+ 3423 3204
+ 3424 2057
* 128 841
+ 3426 3207
+ 3427 2063
+ 3425 3428
+ 3429 1
* 265 546
+ 3431 3196
+ 3432 2070
* 20 841
+ 3434 3199
+ 3435 2075
+ 3433 3436
+ 3437 57
= 3430 3438
* 268 546
+ 3440 3223
+ 2082 3441
+ 3442 2057
* 8 841
+ 3444 3227
+ 2024 3445
+ 3446 2063
+ 3443 3447
+ 3448 1
* 143 546
+ 3450 3213
+ 2095 3451
+ 3452 2070
* 0 841
+ 3454 3217
+ 2029 3455
+ 3456 2075
+ 3453 3457
+ 3458 1
= 3449 3459
imp 3460 95
imp 3439 3461
imp 3462 95
imp 3463 95
all 3464
imp 3465 95
imp 3466 95
all 3467
imp 3468 95
imp 3469 95
all 3470
imp 3471 95
imp 3472 95
all 3473
imp 3474 95
imp 3475 95
all 3476
imp 3477 95
imp 3478 95
all 3479
imp 3480 95
imp 3481 95
all 3482
imp 3483 95
imp 3484 95
all 3485
imp 3486 95
* 846 846
+ 3488 3261
+ 3489 2018
+ 3490 20
* 844 846
* 846 844
+ 3492 3493
+ 3494 2018
+ 3495 128
= 3491 3496
* 846 1
+ 3498 3271
* 1 846
+ 3500 3273
+ 3499 3501
+ 3502 2018
+ 3503 0
+ 3271 3498
+ 3505 3501
+ 3506 2018
+ 3507 8
= 3504 3508
imp 3509 95
imp 3497 3510
imp 3511 95
* 3494 846
* 3489 844
+ 3513 3514
+ 2881 3515
* 3489 846
* 3494 844
+ 3517 3518
+ 2889 3519
= 3516 3520
+ 2900 1
+ 2910 1
= 3522 3523
imp 3524 95
imp 3521 3525
imp 3526 95
imp 3527 95
imp 3512 3528
imp 3529 95
imp 3530 95
all 3531
imp 3532 95
imp 3533 95
all 3534
imp 3535 95
imp 3536 95
all 3537
imp 3538 95
imp 3539 95
all 3540
imp 3541 95
+ 2064 265
= 3543 3035
+ 2092 143
+ 2105 268
= 3545 3546
imp 3547 95
imp 3544 3548
imp 3549 95
imp 3550 95
imp 3027 3551
imp 3552 95
imp 3553 95
all 3554
imp 3555 95
imp 3556 95
all 3557
imp 3558 95
imp 3559 95
all 3560
imp 3561 95
imp 3562 95
all 3563
imp 3564 95
+ 3034 3082
* 1 2202
+ 3567 556
+ 3568 2025
+ 3566 3569
+ 3030 3077
* 57 2202
+ 3572 564
+ 3573 2025
+ 3571 3574
= 3570 3575
+ 3567 564
+ 559 3577
+ 3578 2025
+ 1192 3579
+ 567 3577
+ 3581 2025
+ 1192 3582
= 3580 3583
imp 3584 95
imp 3576 3585
imp 3586 95
imp 3587 95
imp 3565 3588
imp 3589 95
imp 3590 95
imp 3005 3591
imp 3592 95
imp 3593 95
imp 3542 3594
imp 3595 95
imp 3596 95
imp 2170 3597
imp 3598 95
imp 3599 95
imp 3487 3600
imp 3601 95
imp 3602 95
imp 2860 3603
imp 3604 95
imp 3605 95
imp 2843 3606
imp 3607 95
imp 3608 95
imp 3422 3609
imp 3610 95
imp 3611 95
imp 3404 3612
imp 3613 95
+ 413 2057
+ 3615 2018
+ 3616 1
+ 421 2070
+ 3618 2018
+ 3619 128
= 3617 3620
imp 3621 95
imp 3614 3622
all 3623
all 3624
+ 265 1
= 3626 3400
imp 3627 1194
imp 3628 95
imp 3629 95
+ 560 846
+ 568 839
= 3631 3632
imp 3633 1417
imp 3634 95
imp 3635 95
all 3636
imp 3637 95
imp 3638 95
all 3639
imp 3640 95
imp 3641 95
all 3642
imp 3643 95
imp 3644 95
all 3645
imp 3646 95
imp 3647 95
* 263 543
+ 3649 3431
+ 3650 2057
* 128 548
+ 3652 3434
+ 3653 2063
+ 3651 3654
+ 3655 1
* 265 543
+ 3657 3423
+ 3658 2070
* 20 548
+ 3660 3426
+ 3661 2075
+ 3659 3662
+ 3663 57
= 3656 3664
* 268 543
+ 3666 3450
+ 2082 3667
+ 3668 2057
* 8 548
+ 3670 3454
+ 2024 3671
+ 3672 2063
+ 3669 3673
+ 3674 1
* 143 543
+ 3676 3440
+ 2095 3677
+ 3678 2070
* 0 548
+ 3680 3444
+ 2029 3681
+ 3682 2075
+ 3679 3683
+ 3684 1
= 3675 3685
imp 3686 95
imp 3665 3687
imp 3688 95
imp 3689 95
all 3690
imp 3691 95
imp 3692 95
all 3693
imp 3694 95
imp 3695 95
all 3696
imp 3697 95
imp 3698 95
all 3699
imp 3700 95
imp 3701 95
all 3702
imp 3703 95
imp 3704 95
all 3705
imp 3706 95
imp 3707 95
all 3708
imp 3709 95
imp 3710 95
all 3711
imp 3712 95
* 839 839
+ 3714 3488
+ 3715 2018
+ 3716 20
* 846 839
* 839 846
+ 3718 3719
+ 3720 2018
+ 3721 128
= 3717 3722
* 839 1
+ 3724 3498
* 1 839
+ 3726 3500
+ 3725 3727
+ 3728 2018
+ 3729 0
+ 3498 3724
+ 3731 3727
+ 3732 2018
+ 3733 8
= 3730 3734
imp 3735 95
imp 3723 3736
imp 3737 95
* 3720 839
* 3715 846
+ 3739 3740
+ 3201 3741
* 3715 839
* 3720 846
+ 3743 3744
+ 3209 3745
= 3742 3746
+ 3220 1
+ 3230 1
= 3748 3749
imp 3750 95
imp 3747 3751
imp 3752 95
imp 3753 95
imp 3738 3754
imp 3755 95
imp 3756 95
all 3757
imp 3758 95
imp 3759 95
all 3760
imp 3761 95
imp 3762 95
all 3763
imp 3764 95
imp 3765 95
all 3766
imp 3767 95
+ 2586 265
+ 2593 263
= 3769 3770
+ 2602 143
+ 2607 268
= 3772 3773
imp 3774 95
imp 3771 3775
imp 3776 95
imp 3777 95
imp 2583 3778
imp 3779 95
imp 3780 95
all 3781
imp 3782 95
imp 3783 95
all 3784
imp 3785 95
imp 3786 95
all 3787
imp 3788 95
imp 3789 95
all 3790
imp 3791 95
+ 2596 2664
+ 3793 2145
+ 2589 2658
+ 3795 2143
= 3794 3796
+ 1192 2153
+ 1192 2150
= 3798 3799
imp 3800 95
imp 3797 3801
imp 3802 95
imp 3803 95
imp 3792 3804
imp 3805 95
imp 3806 95
imp 3315 3807
imp 3808 95
imp 3809 95
imp 3768 3810
imp 3811 95
imp 3812 95
imp 2170 3813
imp 3814 95
imp 3815 95
imp 3713 3816
imp 3817 95
imp 3818 95
imp 2446 3819
imp 3820 95
imp 3821 95
imp 3195 3822
imp 3823 95
imp 3824 95
imp 3648 3825
imp 3826 95
imp 3827 95
imp 3630 3828
imp 3829 95
+ 2694 2708
+ 3831 2018
+ 3832 1
+ 2698 2702
+ 3834 2018
+ 3835 143
= 3833 3836
imp 3837 95
imp 3830 3838
all 3839
all 3840
all 3841
+ 263 1
= 3843 3626
imp 3844 1194
imp 3845 95
imp 3846 95
+ 560 839
+ 568 841
= 3848 3849
imp 3850 1417
imp 3851 95
imp 3852 95
all 3853
imp 3854 95
imp 3855 95
all 3856
imp 3857 95
imp 3858 95
all 3859
imp 3860 95
imp 3861 95
all 3862
imp 3863 95
imp 3864 95
* 263 541
+ 3866 3657
+ 3867 2057
* 128 546
+ 3869 3660
+ 3870 2063
+ 3868 3871
+ 3872 1
* 265 541
+ 3874 3649
+ 3875 2070
* 20 546
+ 3877 3652
+ 3878 2075
+ 3876 3879
+ 3880 57
= 3873 3881
* 268 541
+ 3883 3676
+ 2082 3884
+ 3885 2057
* 8 546
+ 3887 3680
+ 2024 3888
+ 3889 2063
+ 3886 3890
+ 3891 1
* 143 541
+ 3893 3666
+ 2095 3894
+ 3895 2070
* 0 546
+ 3897 3670
+ 2029 3898
+ 3899 2075
+ 3896 3900
+ 3901 1
= 3892 3902
imp 3903 95
imp 3882 3904
imp 3905 95
imp 3906 95
all 3907
imp 3908 95
imp 3909 95
all 3910
imp 3911 95
imp 3912 95
all 3913
imp 3914 95
imp 3915 95
all 3916
imp 3917 95
imp 3918 95
all 3919
imp 3920 95
imp 3921 95
all 3922
imp 3923 95
imp 3924 95
all 3925
imp 3926 95
imp 3927 95
all 3928
imp 3929 95
* 841 841
+ 3931 3714
+ 3932 2018
+ 3933 20
* 839 841
* 841 839
+ 3935 3936
+ 3937 2018
+ 3938 128
= 3934 3939
* 841 1
+ 3941 3724
* 1 841
+ 3943 3726
+ 3942 3944
+ 3945 2018
+ 3946 0
+ 3724 3941
+ 3948 3944
+ 3949 2018
+ 3950 8
= 3947 3951
imp 3952 95
imp 3940 3953
imp 3954 95
* 3937 841
* 3932 839
+ 3956 3957
+ 3428 3958
* 3932 841
* 3937 839
+ 3960 3961
+ 3436 3962
= 3959 3963
+ 3447 1
+ 3457 1
= 3965 3966
imp 3967 95
imp 3964 3968
imp 3969 95
imp 3970 95
imp 3955 3971
imp 3972 95
imp 3973 95
all 3974
imp 3975 95
imp 3976 95
all 3977
imp 3978 95
imp 3979 95
all 3980
imp 3981 95
imp 3982 95
all 3983
imp 3984 95
+ 2900 933
= 3986 3523
imp 3987 95
imp 3521 3988
imp 3989 95
imp 3990 95
imp 3512 3991
imp 3992 95
imp 3993 95
all 3994
imp 3995 95
imp 3996 95
all 3997
imp 3998 95
imp 3999 95
all 4000
imp 4001 95
imp 4002 95
all 4003
imp 4004 95
+ 2967 265
+ 2973 263
= 4006 4007
+ 2981 143
+ 2985 268
= 4009 4010
imp 4011 95
imp 4008 4012
imp 4013 95
imp 4014 95
imp 2965 4015
imp 4016 95
imp 4017 95
all 4018
imp 4019 95
imp 4020 95
all 4021
imp 4022 95
imp 4023 95
all 4024
imp 4025 95
imp 4026 95
all 4027
imp 4028 95
+ 2976 3034
+ 4030 2145
+ 2970 3030
+ 4032 2143
= 4031 4033
+ 1 143
+ 4035 2150
= 3798 4036
imp 4037 95
imp 4034 4038
imp 4039 95
imp 4040 95
imp 4029 4041
imp 4042 95
imp 4043 95
imp 4005 4044
imp 4045 95
imp 4046 95
imp 3985 4047
imp 4048 95
imp 4049 95
imp 2170 4050
imp 4051 95
imp 4052 95
imp 3930 4053
imp 4054 95
imp 4055 95
imp 2842 4056
imp 4057 95
imp 4058 95
imp 3422 4059
imp 4060 95
imp 4061 95
imp 3865 4062
imp 4063 95
imp 4064 95
imp 3847 4065
imp 4066 95
+ 511 2095
+ 4068 2018
+ 4069 1
+ 520 2082
+ 4071 2018
+ 4072 268
= 4070 4073
imp 4074 95
imp 4067 4075
all 4076
all 4077
all 4078
all 4079
+ 933 1
= 4081 3843
imp 4082 1194
imp 4083 95
imp 4084 95
+ 560 841
+ 568 548
= 4086 4087
imp 4088 1417
imp 4089 95
imp 4090 95
all 4091
imp 4092 95
imp 4093 95
all 4094
imp 4095 95
imp 4096 95
all 4097
imp 4098 95
imp 4099 95
all 4100
imp 4101 95
imp 4102 95
* 263 628
+ 4104 3874
+ 4105 2057
* 128 543
+ 4107 3877
+ 4108 2063
+ 4106 4109
+ 4110 1
* 265 628
+ 4112 3866
+ 4113 2070
* 20 543
+ 4115 3869
+ 4116 2075
+ 4114 4117
+ 4118 57
= 4111 4119
* 268 628
+ 4121 3893
+ 2082 4122
+ 4123 2057
* 8 543
+ 4125 3897
+ 2024 4126
+ 4127 2063
+ 4124 4128
+ 4129 1
* 143 628
+ 4131 3883
+ 2095 4132
+ 4133 2070
* 0 543
+ 4135 3887
+ 2029 4136
+ 4137 2075
+ 4134 4138
+ 4139 1
= 4130 4140
imp 4141 95
imp 4120 4142
imp 4143 95
imp 4144 95
all 4145
imp 4146 95
imp 4147 95
all 4148
imp 4149 95
imp 4150 95
all 4151
imp 4152 95
imp 4153 95
all 4154
imp 4155 95
imp 4156 95
all 4157
imp 4158 95
imp 4159 95
all 4160
imp 4161 95
imp 4162 95
all 4163
imp 4164 95
imp 4165 95
all 4166
imp 4167 95
+ 1135 3931
+ 4169 2018
+ 4170 20
* 841 548
* 548 841
+ 4172 4173
+ 4174 2018
+ 4175 128
= 4171 4176
* 548 1
+ 4178 3941
* 1 548
+ 4180 3943
+ 4179 4181
+ 4182 2018
+ 4183 0
+ 3941 4178
+ 4185 4181
+ 4186 2018
+ 4187 8
= 4184 4188
imp 4189 95
imp 4177 4190
imp 4191 95
* 4174 548
* 4169 841
+ 4193 4194
+ 3654 4195
* 4169 548
* 4174 841
+ 4197 4198
+ 3662 4199
= 4196 4200
+ 3673 1
+ 3683 1
= 4202 4203
imp 4204 95
imp 4201 4205
imp 4206 95
imp 4207 95
imp 4192 4208
imp 4209 95
imp 4210 95
all 4211
imp 4212 95
imp 4213 95
all 4214
imp 4215 95
imp 4216 95
all 4217
imp 4218 95
imp 4219 95
all 4220
imp 4221 95
+ 3220 933
+ 3230 943
= 4223 4224
imp 4225 95
imp 3747 4226
imp 4227 95
imp 4228 95
imp 3738 4229
imp 4230 95
imp 4231 95
all 4232
imp 4233 95
imp 4234 95
all 4235
imp 4236 95
imp 4237 95
all 4238
imp 4239 95
imp 4240 95
all 4241
imp 4242 95
+ 2490 265
+ 2500 263
= 4244 4245
+ 2513 143
+ 2525 268
= 4247 4248
imp 4249 95
imp 4246 4250
imp 4251 95
imp 4252 95
imp 3285 4253
imp 4254 95
imp 4255 95
all 4256
imp 4257 95
imp 4258 95
all 4259
imp 4260 95
imp 4261 95
all 4262
imp 4263 95
imp 4264 95
all 4265
imp 4266 95
+ 3292 2596
+ 4268 2145
+ 3288 2589
+ 4270 2143
= 4269 4271
+ 1 268
+ 4273 2153
= 4274 4036
imp 4275 95
imp 4272 4276
imp 4277 95
imp 4278 95
imp 4267 4279
imp 4280 95
imp 4281 95
imp 4243 4282
imp 4283 95
imp 4284 95
imp 4222 4285
imp 4286 95
imp 4287 95
imp 2170 4288
imp 4289 95
imp 4290 95
imp 4168 4291
imp 4292 95
imp 4293 95
imp 3194 4294
imp 4295 95
imp 4296 95
imp 3648 4297
imp 4298 95
imp 4299 95
imp 4103 4300
imp 4301 95
imp 4302 95
imp 4085 4303
imp 4304 95
+ 2629 2646
+ 4306 2018
+ 4307 1
+ 2634 2639
+ 4309 2018
+ 4310 265
= 4308 4311
imp 4312 95
imp 4305 4313
all 4314
all 4315
all 4316
all 4317
all 4318
+ 943 1
= 4320 4081
imp 4321 1194
imp 4322 95
imp 4323 95
+ 560 548
+ 568 546
= 4325 4326
imp 4327 1417
imp 4328 95
imp 4329 95
all 4330
imp 4331 95
imp 4332 95
all 4333
imp 4334 95
imp 4335 95
all 4336
imp 4337 95
imp 4338 95
all 4339
imp 4340 95
imp 4341 95
* 263 630
+ 4343 4112
+ 4344 2057
* 128 541
+ 4346 4115
+ 4347 2063
+ 4345 4348
+ 4349 1
* 265 630
+ 4351 4104
+ 4352 2070
* 20 541
+ 4354 4107
+ 4355 2075
+ 4353 4356
+ 4357 57
= 4350 4358
* 268 630
+ 4360 4131
+ 2082 4361
+ 4362 2057
* 8 541
+ 4364 4135
+ 2024 4365
+ 4366 2063
+ 4363 4367
+ 4368 1
* 143 630
+ 4370 4121
+ 2095 4371
+ 4372 2070
* 0 541
+ 4374 4125
+ 2029 4375
+ 4376 2075
+ 4373 4377
+ 4378 1
= 4369 4379
imp 4380 95
imp 4359 4381
imp 4382 95
imp 4383 95
all 4384
imp 4385 95
imp 4386 95
all 4387
imp 4388 95
imp 4389 95
all 4390
imp 4391 95
imp 4392 95
all 4393
imp 4394 95
imp 4395 95
all 4396
imp 4397 95
imp 4398 95
all 4399
imp 4400 95
imp 4401 95
all 4402
imp 4403 95
imp 4404 95
all 4405
imp 4406 95
+ 1136 2018
+ 4408 20
+ 1148 2018
+ 4410 128
= 4409 4411
* 546 1
+ 4413 4178
* 1 546
+ 4415 4180
+ 4414 4416
+ 4417 2018
+ 4418 0
+ 4178 4413
+ 4420 4416
+ 4421 2018
+ 4422 8
= 4419 4423
imp 4424 95
imp 4412 4425
imp 4426 95
* 1148 546
* 1136 548
+ 4428 4429
+ 3871 4430
* 1136 546
* 1148 548
+ 4432 4433
+ 3879 4434
= 4431 4435
+ 3890 1
+ 3900 1
= 4437 4438
imp 4439 95
imp 4436 4440
imp 4441 95
imp 4442 95
imp 4427 4443
imp 4444 95
imp 4445 95
all 4446
imp 4447 95
imp 4448 95
all 4449
imp 4450 95
imp 4451 95
all 4452
imp 4453 95
imp 4454 95
all 4455
imp 4456 95
+ 3428 913
= 4458 3963
+ 3447 933
+ 3457 943
= 4460 4461
imp 4462 95
imp 4459 4463
imp 4464 95
imp 4465 95
imp 3955 4466
imp 4467 95
imp 4468 95
all 4469
imp 4470 95
imp 4471 95
all 4472
imp 4473 95
imp 4474 95
all 4475
imp 4476 95
imp 4477 95
all 4478
imp 4479 95
+ 2881 265
+ 2889 263
= 4481 4482
+ 2900 143
+ 2910 268
= 4484 4485
imp 4486 95
imp 4483 4487
imp 4488 95
imp 4489 95
imp 3512 4490
imp 4491 95
imp 4492 95
all 4493
imp 4494 95
imp 4495 95
all 4496
imp 4497 95
imp 4498 95
all 4499
imp 4500 95
imp 4501 95
all 4502
imp 4503 95
+ 3519 2976
+ 4505 2145
+ 3515 265
+ 4507 2143
= 4506 4508
imp 4509 4276
imp 4510 95
imp 4511 95
imp 4504 4512
imp 4513 95
imp 4514 95
imp 4480 4515
imp 4516 95
imp 4517 95
imp 4457 4518
imp 4519 95
imp 4520 95
imp 2170 4521
imp 4522 95
imp 4523 95
imp 4407 4524
imp 4525 95
imp 4526 95
imp 3421 4527
imp 4528 95
imp 4529 95
imp 3865 4530
imp 4531 95
imp 4532 95
imp 4342 4533
imp 4534 95
imp 4535 95
imp 4324 4536
imp 4537 95
+ 3006 3020
+ 4539 2018
+ 4540 1
+ 3011 3015
+ 4542 2018
+ 4543 263
= 4541 4544
imp 4545 95
imp 4538 4546
all 4547
all 4548
all 4549
all 4550
all 4551
all 4552
+ 913 1
= 4554 4320
imp 4555 1194
imp 4556 95
imp 4557 95
+ 560 546
+ 568 543
= 4559 4560
imp 4561 1417
imp 4562 95
imp 4563 95
all 4564
imp 4565 95
imp 4566 95
all 4567
imp 4568 95
imp 4569 95
all 4570
imp 4571 95
imp 4572 95
all 4573
imp 4574 95
imp 4575 95
* 263 623
+ 4577 4351
+ 4578 2057
+ 1030 4354
+ 4580 2063
+ 4579 4581
+ 4582 1
* 265 623
+ 4584 4343
+ 4585 2070
+ 1021 4346
+ 4587 2075
+ 4586 4588
+ 4589 57
= 4583 4590
* 268 623
+ 4592 4370
+ 2082 4593
+ 4594 2057
+ 1007 4374
+ 2024 4596
+ 4597 2063
+ 4595 4598
+ 4599 1
* 143 623
+ 4601 4360
+ 2095 4602
+ 4603 2070
+ 1015 4364
+ 2029 4605
+ 4606 2075
+ 4604 4607
+ 4608 1
= 4600 4609
imp 4610 95
imp 4591 4611
imp 4612 95
imp 4613 95
all 4614
imp 4615 95
imp 4616 95
all 4617
imp 4618 95
imp 4619 95
all 4620
imp 4621 95
imp 4622 95
all 4623
imp 4624 95
imp 4625 95
all 4626
imp 4627 95
imp 4628 95
all 4629
imp 4630 95
imp 4631 95
all 4632
imp 4633 95
imp 4634 95
all 4635
imp 4636 95
+ 1128 1134
+ 4638 2018
+ 4639 20
* 546 543
+ 4641 1130
+ 4642 2018
+ 4643 128
= 4640 4644
* 543 1
+ 4646 4413
* 1 543
+ 4648 4415
+ 4647 4649
+ 4650 2018
+ 4651 0
+ 4413 4646
+ 4653 4649
+ 4654 2018
+ 4655 8
= 4652 4656
imp 4657 95
imp 4645 4658
imp 4659 95
* 4642 543
* 4638 546
+ 4661 4662
+ 4109 4663
* 4638 543
* 4642 546
+ 4665 4666
+ 4117 4667
= 4664 4668
+ 4128 1
+ 4138 1
= 4670 4671
imp 4672 95
imp 4669 4673
imp 4674 95
imp 4675 95
imp 4660 4676
imp 4677 95
imp 4678 95
all 4679
imp 4680 95
imp 4681 95
all 4682
imp 4683 95
imp 4684 95
all 4685
imp 4686 95
imp 4687 95
all 4688
imp 4689 95
+ 3654 913
+ 3662 922
= 4691 4692
+ 3673 933
+ 3683 943
= 4694 4695
imp 4696 95
imp 4693 4697
imp 4698 95
imp 4699 95
imp 4192 4700
imp 4701 95
imp 4702 95
all 4703
imp 4704 95
imp 4705 95
all 4706
imp 4707 95
imp 4708 95
all 4709
imp 4710 95
imp 4711 95
all 4712
imp 4713 95
+ 3201 265
+ 3209 263
= 4715 4716
+ 3220 143
+ 3230 268
= 4718 4719
imp 4720 95
imp 4717 4721
imp 4722 95
imp 4723 95
imp 3738 4724
imp 4725 95
imp 4726 95
all 4727
imp 4728 95
imp 4729 95
all 4730
imp 4731 95
imp 4732 95
all 4733
imp 4734 95
imp 4735 95
all 4736
imp 4737 95
+ 3745 263
+ 4739 2145
+ 3741 265
+ 4741 2143
= 4740 4742
imp 4743 4276
imp 4744 95
imp 4745 95
imp 4738 4746
imp 4747 95
imp 4748 95
imp 4714 4749
imp 4750 95
imp 4751 95
imp 4690 4752
imp 4753 95
imp 4754 95
imp 2170 4755
imp 4756 95
imp 4757 95
imp 4637 4758
imp 4759 95
imp 4760 95
imp 3647 4761
imp 4762 95
imp 4763 95
imp 4103 4764
imp 4765 95
imp 4766 95
imp 4576 4767
imp 4768 95
imp 4769 95
imp 4558 4770
imp 4771 95
+ 2558 2576
+ 4773 2018
+ 4774 1
+ 2563 2569
+ 4776 2018
+ 4777 933
= 4775 4778
imp 4779 95
imp 4772 4780
all 4781
all 4782
all 4783
all 4784
all 4785
all 4786
all 4787
+ 922 1
= 4789 4554
imp 4790 1194
imp 4791 95
imp 4792 95
+ 560 543
+ 568 541
= 4794 4795
imp 4796 1417
imp 4797 95
imp 4798 95
all 4799
imp 4800 95
imp 4801 95
all 4802
imp 4803 95
imp 4804 95
all 4805
imp 4806 95
imp 4807 95
all 4808
imp 4809 95
imp 4810 95
* 263 625
+ 4812 4584
+ 4813 2057
+ 1022 2063
+ 4814 4815
+ 4816 1
* 265 625
+ 4818 4577
+ 4819 2070
+ 1031 2075
+ 4820 4821
+ 4822 57
= 4817 4823
* 268 625
+ 4825 4601
+ 2082 4826
+ 4827 2057
+ 2024 1016
+ 4829 2063
+ 4828 4830
+ 4831 1
* 143 625
+ 4833 4592
+ 2095 4834
+ 4835 2070
+ 2029 1008
+ 4837 2075
+ 4836 4838
+ 4839 1
= 4832 4840
imp 4841 95
imp 4824 4842
imp 4843 95
imp 4844 95
all 4845
imp 4846 95
imp 4847 95
all 4848
imp 4849 95
imp 4850 95
all 4851
imp 4852 95
imp 4853 95
all 4854
imp 4855 95
imp 4856 95
all 4857
imp 4858 95
imp 4859 95
all 4860
imp 4861 95
imp 4862 95
all 4863
imp 4864 95
imp 4865 95
all 4866
imp 4867 95
+ 1129 2018
+ 4869 20
+ 1141 2018
+ 4871 128
= 4870 4872
* 541 1
+ 4874 4646
* 1 541
+ 4876 4648
+ 4875 4877
+ 4878 2018
+ 4879 0
+ 4646 4874
+ 4881 4877
+ 4882 2018
+ 4883 8
= 4880 4884
imp 4885 95
imp 4873 4886
imp 4887 95
* 1141 541
* 1129 543
+ 4889 4890
+ 4348 4891
* 1129 541
* 1141 543
+ 4893 4894
+ 4356 4895
= 4892 4896
+ 4367 844
+ 4377 1
= 4898 4899
imp 4900 95
imp 4897 4901
imp 4902 95
imp 4903 95
imp 4888 4904
imp 4905 95
imp 4906 95
all 4907
imp 4908 95
imp 4909 95
all 4910
imp 4911 95
imp 4912 95
all 4913
imp 4914 95
imp 4915 95
all 4916
imp 4917 95
+ 3871 913
+ 3879 922
= 4919 4920
+ 3890 933
+ 3900 943
= 4922 4923
imp 4924 95
imp 4921 4925
imp 4926 95
imp 4927 95
imp 4427 4928
imp 4929 95
imp 4930 95
all 4931
imp 4932 95
imp 4933 95
all 4934
imp 4935 95
imp 4936 95
all 4937
imp 4938 95
imp 4939 95
all 4940
imp 4941 95
+ 3428 265
+ 3436 263
= 4943 4944
+ 3447 143
+ 3457 268
= 4946 4947
imp 4948 95
imp 4945 4949
imp 4950 95
imp 4951 95
imp 3955 4952
imp 4953 95
imp 4954 95
all 4955
imp 4956 95
imp 4957 95
all 4958
imp 4959 95
imp 4960 95
all 4961
imp 4962 95
imp 4963 95
all 4964
imp 4965 95
+ 3962 263
+ 4967 2145
+ 3958 265
+ 4969 2143
= 4968 4970
+ 1086 2150
= 4274 4972
imp 4973 95
imp 4971 4974
imp 4975 95
imp 4976 95
imp 4966 4977
imp 4978 95
imp 4979 95
imp 4942 4980
imp 4981 95
imp 4982 95
imp 4918 4983
imp 4984 95
imp 4985 95
imp 2170 4986
imp 4987 95
imp 4988 95
imp 4868 4989
imp 4990 95
imp 4991 95
imp 3864 4992
imp 4993 95
imp 4994 95
imp 4342 4995
imp 4996 95
imp 4997 95
imp 4811 4998
imp 4999 95
imp 5000 95
imp 4793 5001
imp 5002 95
+ 2942 2958
+ 5004 2018
+ 5005 1
+ 2947 2952
+ 5007 2018
+ 5008 943
= 5006 5009
imp 5010 95
imp 5003 5011
all 5012
all 5013
all 5014
all 5015
all 5016
all 5017
all 5018
all 5019
+ 844 1
= 5021 4789
imp 5022 1194
imp 5023 95
imp 5024 95
+ 560 541
+ 568 628
= 5026 5027
imp 5028 1417
imp 5029 95
imp 5030 95
all 5031
imp 5032 95
imp 5033 95
all 5034
imp 5035 95
imp 5036 95
all 5037
imp 5038 95
imp 5039 95
all 5040
imp 5041 95
imp 5042 95
* 263 602
+ 5044 4818
+ 5045 2057
+ 1012 1029
+ 5047 2063
+ 5046 5048
+ 5049 1
* 265 602
+ 5051 4812
+ 5052 2070
+ 1004 1020
+ 5054 2075
+ 5053 5055
+ 5056 57
= 5050 5057
* 268 602
+ 5059 4833
+ 2082 5060
+ 5061 2057
+ 1033 1006
+ 2024 5063
+ 5064 2063
+ 5062 5065
+ 5066 1
* 143 602
+ 5068 4825
+ 2095 5069
+ 5070 2070
+ 1024 1014
+ 2029 5072
+ 5073 2075
+ 5071 5074
+ 5075 1
= 5067 5076
imp 5077 95
imp 5058 5078
imp 5079 95
imp 5080 95
all 5081
imp 5082 95
imp 5083 95
all 5084
imp 5085 95
imp 5086 95
all 5087
imp 5088 95
imp 5089 95
all 5090
imp 5091 95
imp 5092 95
all 5093
imp 5094 95
imp 5095 95
all 5096
imp 5097 95
imp 5098 95
all 5099
imp 5100 95
imp 5101 95
all 5102
imp 5103 95
+ 976 1127
+ 5105 2018
+ 5106 20
* 541 628
* 628 541
+ 5108 5109
+ 5110 2018
+ 5111 128
= 5107 5112
* 628 1
+ 5114 4874
* 1 628
+ 5116 4876
+ 5115 5117
+ 5118 2018
+ 5119 0
+ 4874 5114
+ 5121 5117
+ 5122 2018
+ 5123 8
= 5120 5124
imp 5125 95
imp 5113 5126
imp 5127 95
* 5110 628
* 5105 541
+ 5129 5130
+ 4581 5131
* 5105 628
* 5110 541
+ 5133 5134
+ 4588 5135
= 5132 5136
+ 4598 844
+ 4607 846
= 5138 5139
imp 5140 95
imp 5137 5141
imp 5142 95
imp 5143 95
imp 5128 5144
imp 5145 95
imp 5146 95
all 5147
imp 5148 95
imp 5149 95
all 5150
imp 5151 95
imp 5152 95
all 5153
imp 5154 95
imp 5155 95
all 5156
imp 5157 95
+ 4109 913
+ 4117 922
= 5159 5160
+ 4128 933
+ 4138 943
= 5162 5163
imp 5164 95
imp 5161 5165
imp 5166 95
imp 5167 95
imp 4660 5168
imp 5169 95
imp 5170 95
all 5171
imp 5172 95
imp 5173 95
all 5174
imp 5175 95
imp 5176 95
all 5177
imp 5178 95
imp 5179 95
all 5180
imp 5181 95
+ 3654 265
+ 3662 263
= 5183 5184
+ 3673 143
+ 3683 268
= 5186 5187
imp 5188 95
imp 5185 5189
imp 5190 95
imp 5191 95
imp 4192 5192
imp 5193 95
imp 5194 95
all 5195
imp 5196 95
imp 5197 95
all 5198
imp 5199 95
imp 5200 95
all 5201
imp 5202 95
imp 5203 95
all 5204
imp 5205 95
+ 4199 263
+ 5207 2145
+ 4195 265
+ 5209 2143
= 5208 5210
+ 1076 2153
= 5212 4972
imp 5213 95
imp 5211 5214
imp 5215 95
imp 5216 95
imp 5206 5217
imp 5218 95
imp 5219 95
imp 5182 5220
imp 5221 95
imp 5222 95
imp 5158 5223
imp 5224 95
imp 5225 95
imp 2170 5226
imp 5227 95
imp 5228 95
imp 5104 5229
imp 5230 95
imp 5231 95
imp 4102 5232
imp 5233 95
imp 5234 95
imp 4576 5235
imp 5236 95
imp 5237 95
imp 5043 5238
imp 5239 95
imp 5240 95
imp 5025 5241
imp 5242 95
+ 3262 3278
+ 5244 2018
+ 5245 1
+ 3267 3272
+ 5247 2018
+ 5248 913
= 5246 5249
imp 5250 95
imp 5243 5251
all 5252
all 5253
all 5254
all 5255
all 5256
all 5257
all 5258
all 5259
all 5260
+ 846 1
= 5262 5021
imp 5263 1194
imp 5264 95
imp 5265 95
+ 560 628
+ 568 630
= 5267 5268
imp 5269 1417
imp 5270 95
imp 5271 95
all 5272
imp 5273 95
imp 5274 95
all 5275
imp 5276 95
imp 5277 95
all 5278
imp 5279 95
imp 5280 95
all 5281
imp 5282 95
imp 5283 95
* 263 604
+ 5285 5051
+ 5286 2057
+ 1005 2063
+ 5287 5288
+ 5289 1
* 265 604
+ 5291 5044
+ 5292 2070
+ 1013 2075
+ 5293 5294
+ 5295 57
= 5290 5296
* 268 604
+ 5298 5068
+ 2082 5299
+ 5300 2057
+ 2024 1025
+ 5302 2063
+ 5301 5303
+ 5304 1
* 143 604
+ 5306 5059
+ 2095 5307
+ 5308 2070
+ 2029 1034
+ 5310 2075
+ 5309 5311
+ 5312 1
= 5305 5313
imp 5314 95
imp 5297 5315
imp 5316 95
imp 5317 95
all 5318
imp 5319 95
imp 5320 95
all 5321
imp 5322 95
imp 5323 95
all 5324
imp 5325 95
imp 5326 95
all 5327
imp 5328 95
imp 5329 95
all 5330
imp 5331 95
imp 5332 95
all 5333
imp 5334 95
imp 5335 95
all 5336
imp 5337 95
imp 5338 95
all 5339
imp 5340 95
+ 977 2018
+ 5342 20
+ 969 2018
+ 5344 128
= 5343 5345
* 630 1
+ 5347 5114
* 1 630
+ 5349 5116
+ 5348 5350
+ 5351 2018
+ 5352 0
+ 5114 5347
+ 5354 5350
+ 5355 2018
+ 5356 8
= 5353 5357
imp 5358 95
imp 5346 5359
imp 5360 95
+ 4815 839
* 977 630
* 969 628
+ 5363 5364
+ 4821 5365
= 5362 5366
+ 4830 844
+ 4838 846
= 5368 5369
imp 5370 95
imp 5367 5371
imp 5372 95
imp 5373 95
imp 5361 5374
imp 5375 95
imp 5376 95
all 5377
imp 5378 95
imp 5379 95
all 5380
imp 5381 95
imp 5382 95
all 5383
imp 5384 95
imp 5385 95
all 5386
imp 5387 95
+ 4348 913
+ 4356 922
= 5389 5390
+ 4367 933
+ 4377 943
= 5392 5393
imp 5394 95
imp 5391 5395
imp 5396 95
imp 5397 95
imp 4888 5398
imp 5399 95
imp 5400 95
all 5401
imp 5402 95
imp 5403 95
all 5404
imp 5405 95
imp 5406 95
all 5407
imp 5408 95
imp 5409 95
all 5410
imp 5411 95
+ 3871 265
+ 3879 263
= 5413 5414
+ 3890 143
+ 3900 268
= 5416 5417
imp 5418 95
imp 5415 5419
imp 5420 95
imp 5421 95
imp 4427 5422
imp 5423 95
imp 5424 95
all 5425
imp 5426 95
imp 5427 95
all 5428
imp 5429 95
imp 5430 95
all 5431
imp 5432 95
imp 5433 95
all 5434
imp 5435 95
+ 4434 263
+ 5437 2145
+ 1066 2143
= 5438 5439
imp 5440 5214
imp 5441 95
imp 5442 95
imp 5436 5443
imp 5444 95
imp 5445 95
imp 5412 5446
imp 5447 95
imp 5448 95
imp 5388 5449
imp 5450 95
imp 5451 95
imp 2170 5452
imp 5453 95
imp 5454 95
imp 5341 5455
imp 5456 95
imp 5457 95
imp 4341 5458
imp 5459 95
imp 5460 95
imp 4811 5461
imp 5462 95
imp 5463 95
imp 5284 5464
imp 5465 95
imp 5466 95
imp 5266 5467
imp 5468 95
+ 3489 3505
+ 5470 2018
+ 5471 1
+ 3494 3499
+ 5473 2018
+ 5474 922
= 5472 5475
imp 5476 95
imp 5469 5477
all 5478
all 5479
all 5480
all 5481
all 5482
all 5483
all 5484
all 5485
all 5486
all 5487
+ 839 1
= 5489 5262
imp 5490 1194
imp 5491 95
imp 5492 95
+ 560 630
+ 568 623
= 5494 5495
imp 5496 1417
imp 5497 95
imp 5498 95
all 5499
imp 5500 95
imp 5501 95
all 5502
imp 5503 95
imp 5504 95
all 5505
imp 5506 95
imp 5507 95
all 5508
imp 5509 95
imp 5510 95
* 263 597
+ 5512 5291
+ 5513 2057
+ 936 1011
+ 5515 2063
+ 5514 5516
+ 5517 1
* 265 597
+ 5519 5285
+ 5520 2070
+ 926 1003
+ 5522 2075
+ 5521 5523
+ 5524 57
= 5518 5525
* 268 597
+ 5527 5306
+ 2082 5528
+ 5529 2057
+ 910 1032
+ 2024 5531
+ 5532 2063
+ 5530 5533
+ 5534 1
* 143 597
+ 5536 5298
+ 2095 5537
+ 5538 2070
+ 919 1023
+ 2029 5540
+ 5541 2075
+ 5539 5542
+ 5543 1
= 5535 5544
imp 5545 95
imp 5526 5546
imp 5547 95
imp 5548 95
all 5549
imp 5550 95
imp 5551 95
all 5552
imp 5553 95
imp 5554 95
all 5555
imp 5556 95
imp 5557 95
all 5558
imp 5559 95
imp 5560 95
all 5561
imp 5562 95
imp 5563 95
all 5564
imp 5565 95
imp 5566 95
all 5567
imp 5568 95
imp 5569 95
all 5570
imp 5571 95
+ 965 975
+ 5573 2018
+ 5574 20
+ 994 990
+ 5576 2018
+ 5577 128
= 5575 5578
* 623 1
+ 5580 5347
* 1 623
+ 5582 5349
+ 5581 5583
+ 5584 2018
+ 5585 0
+ 5347 5580
+ 5587 5583
+ 5588 2018
+ 5589 8
= 5586 5590
imp 5591 95
imp 5579 5592
imp 5593 95
+ 5048 839
+ 5055 841
= 5595 5596
+ 5065 844
+ 5074 846
= 5598 5599
imp 5600 95
imp 5597 5601
imp 5602 95
imp 5603 95
imp 5594 5604
imp 5605 95
imp 5606 95
all 5607
imp 5608 95
imp 5609 95
all 5610
imp 5611 95
imp 5612 95
all 5613
imp 5614 95
imp 5615 95
all 5616
imp 5617 95
+ 4581 913
+ 4588 922
= 5619 5620
+ 4598 933
+ 4607 943
= 5622 5623
imp 5624 95
imp 5621 5625
imp 5626 95
imp 5627 95
imp 5128 5628
imp 5629 95
imp 5630 95
all 5631
imp 5632 95
imp 5633 95
all 5634
imp 5635 95
imp 5636 95
all 5637
imp 5638 95
imp 5639 95
all 5640
imp 5641 95
+ 4109 265
+ 4117 263
= 5643 5644
+ 4128 143
+ 4138 268
= 5646 5647
imp 5648 95
imp 5645 5649
imp 5650 95
imp 5651 95
imp 4660 5652
imp 5653 95
imp 5654 95
all 5655
imp 5656 95
imp 5657 95
all 5658
imp 5659 95
imp 5660 95
all 5661
imp 5662 95
imp 5663 95
all 5664
imp 5665 95
+ 1057 2145
= 5667 5439
imp 5668 5214
imp 5669 95
imp 5670 95
imp 5666 5671
imp 5672 95
imp 5673 95
imp 5642 5674
imp 5675 95
imp 5676 95
imp 5618 5677
imp 5678 95
imp 5679 95
imp 2170 5680
imp 5681 95
imp 5682 95
imp 5572 5683
imp 5684 95
imp 5685 95
imp 4575 5686
imp 5687 95
imp 5688 95
imp 5043 5689
imp 5690 95
imp 5691 95
imp 5511 5692
imp 5693 95
imp 5694 95
imp 5493 5695
imp 5696 95
+ 3715 3731
+ 5698 2018
+ 5699 1
+ 3720 3725
+ 5701 2018
+ 5702 844
= 5700 5703
imp 5704 95
imp 5697 5705
all 5706
all 5707
all 5708
all 5709
all 5710
all 5711
all 5712
all 5713
all 5714
all 5715
all 5716
+ 841 1
= 5718 5489
imp 5719 1194
imp 5720 95
imp 5721 95
imp 627 1417
imp 5723 95
imp 5724 95
all 5725
imp 5726 95
imp 5727 95
all 5728
imp 5729 95
imp 5730 95
all 5731
imp 5732 95
imp 5733 95
all 5734
imp 5735 95
imp 5736 95
* 263 599
+ 5738 5519
+ 5739 2057
+ 927 2063
+ 5740 5741
+ 5742 1
* 265 599
+ 5744 5512
+ 5745 2070
+ 937 2075
+ 5746 5747
+ 5748 57
= 5743 5749
* 268 599
+ 5751 5536
+ 2082 5752
+ 5753 2057
+ 2024 920
+ 5755 2063
+ 5754 5756
+ 5757 1
* 143 599
+ 5759 5527
+ 2095 5760
+ 5761 2070
+ 2029 911
+ 5763 2075
+ 5762 5764
+ 5765 1
= 5758 5766
imp 5767 95
imp 5750 5768
imp 5769 95
imp 5770 95
all 5771
imp 5772 95
imp 5773 95
all 5774
imp 5775 95
imp 5776 95
all 5777
imp 5778 95
imp 5779 95
all 5780
imp 5781 95
imp 5782 95
all 5783
imp 5784 95
imp 5785 95
all 5786
imp 5787 95
imp 5788 95
all 5789
imp 5790 95
imp 5791 95
all 5792
imp 5793 95
+ 752 54
+ 565 5795
+ 5796 1
+ 558 761
+ 557 5798
+ 5799 57
= 5797 5800
+ 555 770
+ 567 5802
+ 5803 5795
+ 5804 1
+ 778 564
+ 559 5806
+ 5807 5798
+ 5808 1
= 5805 5809
imp 5810 95
imp 5801 5811
imp 5812 95
imp 5813 95
all 5814
imp 5815 95
imp 5816 95
all 5817
imp 5818 95
imp 5819 95
all 5820
imp 5821 95
imp 5822 95
all 5823
imp 5824 95
+ 966 2018
+ 5826 20
+ 974 2018
+ 5828 128
= 5827 5829
* 625 1
+ 5831 5580
* 1 625
+ 5833 5582
+ 5832 5834
+ 5835 2018
+ 5836 0
+ 5580 5831
+ 5838 5834
+ 5839 2018
+ 5840 8
= 5837 5841
imp 5842 95
imp 5830 5843
imp 5844 95
+ 5288 839
+ 5294 841
= 5846 5847
+ 5303 844
+ 5311 846
= 5849 5850
imp 5851 95
imp 5848 5852
imp 5853 95
imp 5854 95
imp 5845 5855
imp 5856 95
imp 5857 95
all 5858
imp 5859 95
imp 5860 95
all 5861
imp 5862 95
imp 5863 95
all 5864
imp 5865 95
imp 5866 95
all 5867
imp 5868 95
+ 4815 913
+ 4821 922
= 5870 5871
+ 4830 933
+ 4838 943
= 5873 5874
imp 5875 95
imp 5872 5876
imp 5877 95
imp 5878 95
imp 5361 5879
imp 5880 95
imp 5881 95
all 5882
imp 5883 95
imp 5884 95
all 5885
imp 5886 95
imp 5887 95
all 5888
imp 5889 95
imp 5890 95
all 5891
imp 5892 95
+ 4348 265
+ 4356 263
= 5894 5895
+ 4367 143
+ 4377 268
= 5897 5898
imp 5899 95
imp 5896 5900
imp 5901 95
imp 5902 95
imp 4888 5903
imp 5904 95
imp 5905 95
all 5906
imp 5907 95
imp 5908 95
all 5909
imp 5910 95
imp 5911 95
all 5912
imp 5913 95
imp 5914 95
all 5915
imp 5916 95
+ 558 1062
+ 557 5918
+ 1057 5919
+ 1070 54
+ 565 5921
+ 1066 5922
= 5920 5923
+ 1080 564
+ 559 5925
+ 5926 5918
+ 1076 5927
+ 555 1091
+ 567 5929
+ 5930 5921
+ 1086 5931
= 5928 5932
imp 5933 95
imp 5924 5934
imp 5935 95
imp 5936 95
imp 5917 5937
imp 5938 95
imp 5939 95
imp 5893 5940
imp 5941 95
imp 5942 95
imp 5869 5943
imp 5944 95
imp 5945 95
imp 5825 5946
imp 5947 95
imp 5948 95
imp 5794 5949
imp 5950 95
imp 5951 95
imp 4810 5952
imp 5953 95
imp 5954 95
imp 5284 5955
imp 5956 95
imp 5957 95
imp 5737 5958
imp 5959 95
imp 5960 95
imp 5722 5961
imp 5962 95
+ 3932 3948
+ 5964 2018
+ 5965 1
+ 3937 3942
+ 5967 2018
+ 5968 846
= 5966 5969
imp 5970 95
imp 5963 5971
all 5972
all 5973
all 5974
all 5975
all 5976
all 5977
all 5978
all 5979
all 5980
all 5981
all 5982
all 5983
= 549 5718
imp 5985 1194
imp 5986 95
imp 5987 95
+ 560 625
+ 568 602
= 5989 5990
imp 5991 1417
imp 5992 95
imp 5993 95
all 5994
imp 5995 95
imp 5996 95
all 5997
imp 5998 95
imp 5999 95
all 6000
imp 6001 95
imp 6002 95
all 6003
imp 6004 95
imp 6005 95
* 263 574
+ 6007 5744
+ 6008 2057
+ 916 935
+ 6010 2063
+ 6009 6011
+ 6012 1
* 265 574
+ 6014 5738
+ 6015 2070
+ 907 925
+ 6017 2075
+ 6016 6018
+ 6019 57
= 6013 6020
* 268 574
+ 6022 5759
+ 2082 6023
+ 6024 2057
+ 939 909
+ 2024 6026
+ 6027 2063
+ 6025 6028
+ 6029 1
* 143 574
+ 6031 5751
+ 2095 6032
+ 6033 2070
+ 929 918
+ 2029 6035
+ 6036 2075
+ 6034 6037
+ 6038 1
= 6030 6039
imp 6040 95
imp 6021 6041
imp 6042 95
imp 6043 95
all 6044
imp 6045 95
imp 6046 95
all 6047
imp 6048 95
imp 6049 95
all 6050
imp 6051 95
imp 6052 95
all 6053
imp 6054 95
imp 6055 95
all 6056
imp 6057 95
imp 6058 95
all 6059
imp 6060 95
imp 6061 95
all 6062
imp 6063 95
imp 6064 95
all 6065
imp 6066 95
+ 565 754
+ 6068 1
+ 557 762
+ 6070 57
= 6069 6071
+ 567 771
+ 6073 754
+ 6074 1
+ 559 780
+ 6076 762
+ 6077 1
= 6075 6078
imp 6079 95
imp 6072 6080
imp 6081 95
imp 6082 95
all 6083
imp 6084 95
imp 6085 95
all 6086
imp 6087 95
imp 6088 95
all 6089
imp 6090 95
imp 6091 95
all 6092
imp 6093 95
+ 879 964
+ 6095 2018
+ 6096 20
* 625 602
* 602 625
+ 6098 6099
+ 6100 2018
+ 6101 128
= 6097 6102
* 602 1
+ 6104 5831
* 1 602
+ 6106 5833
+ 6105 6107
+ 6108 2018
+ 6109 0
+ 5831 6104
+ 6111 6107
+ 6112 2018
+ 6113 8
= 6110 6114
imp 6115 95
imp 6103 6116
imp 6117 95
+ 5516 839
+ 5523 841
= 6119 6120
+ 5533 844
+ 5542 846
= 6122 6123
imp 6124 95
imp 6121 6125
imp 6126 95
imp 6127 95
imp 6118 6128
imp 6129 95
imp 6130 95
all 6131
imp 6132 95
imp 6133 95
all 6134
imp 6135 95
imp 6136 95
all 6137
imp 6138 95
imp 6139 95
all 6140
imp 6141 95
+ 5048 913
+ 5055 922
= 6143 6144
+ 5065 933
+ 5074 943
= 6146 6147
imp 6148 95
imp 6145 6149
imp 6150 95
imp 6151 95
imp 5594 6152
imp 6153 95
imp 6154 95
all 6155
imp 6156 95
imp 6157 95
all 6158
imp 6159 95
imp 6160 95
all 6161
imp 6162 95
imp 6163 95
all 6164
imp 6165 95
+ 4581 265
+ 4588 263
= 6167 6168
+ 4598 143
+ 4607 268
= 6170 6171
imp 6172 95
imp 6169 6173
imp 6174 95
imp 6175 95
imp 5128 6176
imp 6177 95
imp 6178 95
all 6179
imp 6180 95
imp 6181 95
all 6182
imp 6183 95
imp 6184 95
all 6185
imp 6186 95
imp 6187 95
all 6188
imp 6189 95
+ 557 1063
+ 1057 6191
+ 565 1072
+ 1066 6193
= 6192 6194
+ 559 1082
+ 6196 1063
+ 1076 6197
+ 567 1092
+ 6199 1072
+ 1086 6200
= 6198 6201
imp 6202 95
imp 6195 6203
imp 6204 95
imp 6205 95
imp 6190 6206
imp 6207 95
imp 6208 95
imp 6166 6209
imp 6210 95
imp 6211 95
imp 6142 6212
imp 6213 95
imp 6214 95
imp 6094 6215
imp 6216 95
imp 6217 95
imp 6067 6218
imp 6219 95
imp 6220 95
imp 5042 6221
imp 6222 95
imp 6223 95
imp 5511 6224
imp 6225 95
imp 6226 95
imp 6006 6227
imp 6228 95
imp 6229 95
imp 5988 6230
imp 6231 95
+ 4169 4185
+ 6233 2018
+ 6234 1
+ 4174 4179
+ 6236 2018
+ 6237 839
= 6235 6238
imp 6239 95
imp 6232 6240
all 6241
all 6242
all 6243
all 6244
all 6245
all 6246
all 6247
all 6248
all 6249
all 6250
all 6251
all 6252
all 6253
imp 550 1194
imp 6255 95
imp 6256 95
+ 560 602
+ 568 604
= 6258 6259
imp 6260 1417
imp 6261 95
imp 6262 95
all 6263
imp 6264 95
imp 6265 95
all 6266
imp 6267 95
imp 6268 95
all 6269
imp 6270 95
imp 6271 95
all 6272
imp 6273 95
imp 6274 95
* 263 578
+ 6276 6014
+ 6277 2057
+ 908 2063
+ 6278 6279
+ 6280 1
* 265 578
+ 6282 6007
+ 6283 2070
+ 917 2075
+ 6284 6285
+ 6286 57
= 6281 6287
* 268 578
+ 6289 6031
+ 2082 6290
+ 6291 2057
+ 2024 930
+ 6293 2063
+ 6292 6294
+ 6295 1
* 143 578
+ 6297 6022
+ 2095 6298
+ 6299 2070
+ 2029 940
+ 6301 2075
+ 6300 6302
+ 6303 1
= 6296 6304
imp 6305 95
imp 6288 6306
imp 6307 95
imp 6308 95
all 6309
imp 6310 95
imp 6311 95
all 6312
imp 6313 95
imp 6314 95
all 6315
imp 6316 95
imp 6317 95
all 6318
imp 6319 95
imp 6320 95
all 6321
imp 6322 95
imp 6323 95
all 6324
imp 6325 95
imp 6326 95
all 6327
imp 6328 95
imp 6329 95
all 6330
imp 6331 95
+ 563 750
+ 6333 754
+ 6334 1
+ 757 556
+ 6336 762
+ 6337 57
= 6335 6338
+ 566 767
+ 6340 771
+ 6341 754
+ 6342 1
+ 775 61
+ 6344 780
+ 6345 762
+ 6346 1
= 6343 6347
imp 6348 95
imp 6339 6349
imp 6350 95
imp 6351 95
all 6352
imp 6353 95
imp 6354 95
all 6355
imp 6356 95
imp 6357 95
all 6358
imp 6359 95
imp 6360 95
all 6361
imp 6362 95
+ 880 2018
+ 6364 20
+ 872 2018
+ 6366 128
= 6365 6367
* 604 1
+ 6369 6104
* 1 604
+ 6371 6106
+ 6370 6372
+ 6373 2018
+ 6374 0
+ 6104 6369
+ 6376 6372
+ 6377 2018
+ 6378 8
= 6375 6379
imp 6380 95
imp 6368 6381
imp 6382 95
+ 5741 839
+ 5747 841
= 6384 6385
+ 5756 844
+ 5764 846
= 6387 6388
imp 6389 95
imp 6386 6390
imp 6391 95
imp 6392 95
imp 6383 6393
imp 6394 95
imp 6395 95
all 6396
imp 6397 95
imp 6398 95
all 6399
imp 6400 95
imp 6401 95
all 6402
imp 6403 95
imp 6404 95
all 6405
imp 6406 95
+ 5288 913
+ 5294 922
= 6408 6409
+ 5303 933
+ 5311 943
= 6411 6412
imp 6413 95
imp 6410 6414
imp 6415 95
imp 6416 95
imp 5845 6417
imp 6418 95
imp 6419 95
all 6420
imp 6421 95
imp 6422 95
all 6423
imp 6424 95
imp 6425 95
all 6426
imp 6427 95
imp 6428 95
all 6429
imp 6430 95
+ 4815 265
+ 4821 263
= 6432 6433
+ 4830 143
+ 4838 268
= 6435 6436
imp 6437 95
imp 6434 6438
imp 6439 95
imp 6440 95
imp 5361 6441
imp 6442 95
imp 6443 95
all 6444
imp 6445 95
imp 6446 95
all 6447
imp 6448 95
imp 6449 95
all 6450
imp 6451 95
imp 6452 95
all 6453
imp 6454 95
+ 1058 556
+ 6456 1063
+ 1057 6457
+ 563 1068
+ 6459 1072
+ 1066 6460
= 6458 6461
+ 1077 61
+ 6463 1082
+ 6464 1063
+ 1076 6465
+ 566 1088
+ 6467 1092
+ 6468 1072
+ 1086 6469
= 6466 6470
imp 6471 95
imp 6462 6472
imp 6473 95
imp 6474 95
imp 6455 6475
imp 6476 95
imp 6477 95
imp 6431 6478
imp 6479 95
imp 6480 95
imp 6407 6481
imp 6482 95
imp 6483 95
imp 6363 6484
imp 6485 95
imp 6486 95
imp 6332 6487
imp 6488 95
imp 6489 95
imp 5283 6490
imp 6491 95
imp 6492 95
imp 5737 6493
imp 6494 95
imp 6495 95
imp 6275 6496
imp 6497 95
imp 6498 95
imp 6257 6499
imp 6500 95
+ 1136 4420
+ 6502 2018
+ 6503 1
+ 1148 4414
+ 6505 2018
+ 6506 841
= 6504 6507
imp 6508 95
imp 6501 6509
all 6510
all 6511
all 6512
all 6513
all 6514
all 6515
all 6516
all 6517
all 6518
all 6519
all 6520
all 6521
all 6522
all 6523
= 544 547
imp 6525 1194
imp 6526 95
imp 6527 95
+ 560 604
+ 568 597
= 6529 6530
imp 6531 1417
imp 6532 95
imp 6533 95
all 6534
imp 6535 95
imp 6536 95
all 6537
imp 6538 95
imp 6539 95
all 6540
imp 6541 95
imp 6542 95
all 6543
imp 6544 95
imp 6545 95
* 263 561
+ 6547 6282
+ 6548 2057
+ 712 915
+ 6550 2063
+ 6549 6551
+ 6552 1
* 265 561
+ 6554 6276
+ 6555 2070
+ 694 906
+ 6557 2075
+ 6556 6558
+ 6559 57
= 6553 6560
* 268 561
+ 6562 6297
+ 2082 6563
+ 6564 2057
+ 663 938
+ 2024 6566
+ 6567 2063
+ 6565 6568
+ 6569 1
* 143 561
+ 6571 6289
+ 2095 6572
+ 6573 2070
+ 679 928
+ 2029 6575
+ 6576 2075
+ 6574 6577
+ 6578 1
= 6570 6579
imp 6580 95
imp 6561 6581
imp 6582 95
imp 6583 95
all 6584
imp 6585 95
imp 6586 95
all 6587
imp 6588 95
imp 6589 95
all 6590
imp 6591 95
imp 6592 95
all 6593
imp 6594 95
imp 6595 95
all 6596
imp 6597 95
imp 6598 95
all 6599
imp 6600 95
imp 6601 95
all 6602
imp 6603 95
imp 6604 95
all 6605
imp 6606 95
+ 868 878
+ 6608 2018
+ 6609 20
+ 897 893
+ 6611 2018
+ 6612 128
= 6610 6613
* 597 1
+ 6615 6369
* 1 597
+ 6617 6371
+ 6616 6618
+ 6619 2018
+ 6620 0
+ 6369 6615
+ 6622 6618
+ 6623 2018
+ 6624 8
= 6621 6625
imp 6626 95
imp 6614 6627
imp 6628 95
+ 6011 839
+ 6018 841
= 6630 6631
+ 6028 844
+ 6037 846
= 6633 6634
imp 6635 95
imp 6632 6636
imp 6637 95
imp 6638 95
imp 6629 6639
imp 6640 95
imp 6641 95
all 6642
imp 6643 95
imp 6644 95
all 6645
imp 6646 95
imp 6647 95
all 6648
imp 6649 95
imp 6650 95
all 6651
imp 6652 95
+ 5516 913
+ 5523 922
= 6654 6655
+ 5533 933
+ 5542 943
= 6657 6658
imp 6659 95
imp 6656 6660
imp 6661 95
imp 6662 95
imp 6118 6663
imp 6664 95
imp 6665 95
all 6666
imp 6667 95
imp 6668 95
all 6669
imp 6670 95
imp 6671 95
all 6672
imp 6673 95
imp 6674 95
all 6675
imp 6676 95
+ 5048 265
+ 5055 263
= 6678 6679
+ 5065 143
+ 5074 268
= 6681 6682
imp 6683 95
imp 6680 6684
imp 6685 95
imp 6686 95
imp 5594 6687
imp 6688 95
imp 6689 95
all 6690
imp 6691 95
imp 6692 95
all 6693
imp 6694 95
imp 6695 95
all 6696
imp 6697 95
imp 6698 95
all 6699
imp 6700 95
imp 6701 1100
imp 6702 95
imp 6703 95
imp 6677 6704
imp 6705 95
imp 6706 95
imp 6653 6707
imp 6708 95
imp 6709 95
imp 799 6710
imp 6711 95
imp 6712 95
imp 6607 6713
imp 6714 95
imp 6715 95
imp 5510 6716
imp 6717 95
imp 6718 95
imp 6006 6719
imp 6720 95
imp 6721 95
imp 6546 6722
imp 6723 95
imp 6724 95
imp 6528 6725
imp 6726 95
+ 4638 4653
+ 6728 2018
+ 6729 1
+ 4642 4647
+ 6731 2018
+ 6732 548
= 6730 6733
imp 6734 95
imp 6727 6735
all 6736
all 6737
all 6738
all 6739
all 6740
all 6741
all 6742
all 6743
all 6744
all 6745
all 6746
all 6747
all 6748
all 6749
all 6750
= 1192 549
imp 6752 95
imp 545 6753
imp 6754 95
imp 6755 95
imp 601 1417
imp 6757 95
imp 6758 95
all 6759
imp 6760 95
imp 6761 95
all 6762
imp 6763 95
imp 6764 95
all 6765
imp 6766 95
imp 6767 95
all 6768
imp 6769 95
imp 6770 95
= 629 1415
imp 6772 95
imp 627 6773
imp 6774 95
imp 6775 95
all 6776
imp 6777 95
imp 6778 95
all 6779
imp 6780 95
imp 6781 95
all 6782
imp 6783 95
imp 6784 95
all 6785
imp 6786 95
* 263 569
+ 6788 6554
+ 6789 2057
+ 695 2063
+ 6790 6791
+ 6792 1
* 265 569
+ 6794 6547
+ 6795 2070
+ 713 2075
+ 6796 6797
+ 6798 57
= 6793 6799
* 268 569
+ 6801 6571
+ 2082 6802
+ 6803 2057
+ 2024 680
+ 6805 2063
+ 6804 6806
+ 6807 1
* 143 569
+ 6809 6562
+ 2095 6810
+ 6811 2070
+ 2029 664
+ 6813 2075
+ 6812 6814
+ 6815 1
= 6808 6816
imp 6817 95
imp 6800 6818
imp 6819 95
imp 6820 95
all 6821
imp 6822 95
imp 6823 95
all 6824
imp 6825 95
imp 6826 95
all 6827
imp 6828 95
imp 6829 95
all 6830
imp 6831 95
imp 6832 95
all 6833
imp 6834 95
imp 6835 95
all 6836
imp 6837 95
imp 6838 95
all 6839
imp 6840 95
imp 6841 95
all 6842
imp 6843 95
+ 869 2018
+ 6845 20
+ 877 2018
+ 6847 128
= 6846 6848
* 599 1
+ 6850 6615
* 1 599
+ 6852 6617
+ 6851 6853
+ 6854 2018
+ 6855 0
+ 6615 6850
+ 6857 6853
+ 6858 2018
+ 6859 8
= 6856 6860
imp 6861 95
imp 6849 6862
imp 6863 95
+ 6279 839
+ 6285 841
= 6865 6866
+ 6294 844
+ 6302 846
= 6868 6869
imp 6870 95
imp 6867 6871
imp 6872 95
imp 6873 95
imp 6864 6874
imp 6875 95
imp 6876 95
all 6877
imp 6878 95
imp 6879 95
all 6880
imp 6881 95
imp 6882 95
all 6883
imp 6884 95
imp 6885 95
all 6886
imp 6887 95
+ 5741 913
+ 5747 922
= 6889 6890
+ 5756 933
+ 5764 943
= 6892 6893
imp 6894 95
imp 6891 6895
imp 6896 95
imp 6897 95
imp 6383 6898
imp 6899 95
imp 6900 95
all 6901
imp 6902 95
imp 6903 95
all 6904
imp 6905 95
imp 6906 95
all 6907
imp 6908 95
imp 6909 95
all 6910
imp 6911 95
+ 5114 5116
+ 966 6913
+ 6914 20
+ 2017 976
+ 974 6916
+ 6917 128
= 6915 6918
+ 5831 982
+ 5833 985
+ 6920 6921
+ 6922 6913
+ 6923 0
+ 5580 991
+ 993 5582
+ 6925 6926
+ 6927 6916
+ 6928 8
= 6924 6929
imp 6930 95
imp 6919 6931
imp 6932 95
+ 51 1007
+ 1005 6934
+ 6935 265
+ 2062 1015
+ 1013 6937
+ 6938 263
= 6936 6939
+ 1919 1021
+ 6941 1025
+ 6942 6934
+ 6943 143
+ 1926 1030
+ 6945 1034
+ 6946 6937
+ 6947 268
= 6944 6948
imp 6949 95
imp 6940 6950
imp 6951 95
imp 6952 95
imp 6933 6953
imp 6954 95
imp 6955 95
all 6956
imp 6957 95
imp 6958 95
all 6959
imp 6960 95
imp 6961 95
all 6962
imp 6963 95
imp 6964 95
all 6965
imp 6966 95
imp 6967 1100
imp 6968 95
imp 6969 95
imp 6912 6970
imp 6971 95
imp 6972 95
imp 6888 6973
imp 6974 95
imp 6975 95
imp 799 6976
imp 6977 95
imp 6978 95
imp 6844 6979
imp 6980 95
imp 6981 95
imp 6787 6982
imp 6983 95
imp 6984 95
imp 6275 6985
imp 6986 95
imp 6987 95
imp 6771 6988
imp 6989 95
imp 6990 95
imp 6756 6991
imp 6992 95
+ 4646 1131
+ 1129 6994
+ 2017 1135
+ 6995 6996
+ 6997 1
+ 4874 1143
+ 1141 6999
+ 4178 4180
+ 7000 7001
+ 7002 546
= 6998 7003
imp 7004 95
imp 6993 7005
all 7006
all 7007
all 7008
all 7009
all 7010
all 7011
all 7012
all 7013
all 7014
all 7015
all 7016
all 7017
all 7018
all 7019
all 7020
all 7021
+ 628 1
= 7023 542
imp 7024 551
imp 7025 95
imp 7026 95
+ 560 599
+ 568 574
= 7028 7029
imp 7030 1417
imp 7031 95
imp 7032 95
all 7033
imp 7034 95
imp 7035 95
all 7036
imp 7037 95
imp 7038 95
all 7039
imp 7040 95
imp 7041 95
all 7042
imp 7043 95
imp 7044 95
imp 5991 633
imp 7046 95
imp 7047 95
all 7048
imp 7049 95
imp 7050 95
all 7051
imp 7052 95
imp 7053 95
all 7054
imp 7055 95
imp 7056 95
all 7057
imp 7058 95
+ 704 6794
+ 7060 2057
+ 676 711
+ 7062 2063
+ 7061 7063
+ 7064 1
+ 686 6788
+ 7066 2070
+ 660 693
+ 7068 2075
+ 7067 7069
+ 7070 57
= 7065 7071
+ 656 6809
+ 2082 7073
+ 7074 2057
+ 715 662
+ 2024 7076
+ 7077 2063
+ 7075 7078
+ 7079 1
+ 672 6801
+ 2095 7081
+ 7082 2070
+ 697 678
+ 2029 7084
+ 7085 2075
+ 7083 7086
+ 7087 1
= 7080 7088
imp 7089 95
imp 7072 7090
imp 7091 95
imp 7092 95
all 7093
imp 7094 95
imp 7095 95
all 7096
imp 7097 95
imp 7098 95
all 7099
imp 7100 95
imp 7101 95
all 7102
imp 7103 95
imp 7104 95
all 7105
imp 7106 95
imp 7107 95
all 7108
imp 7109 95
imp 7110 95
all 7111
imp 7112 95
imp 7113 95
all 7114
imp 7115 95
+ 812 867
+ 7117 2018
+ 7118 20
* 599 574
* 574 599
+ 7120 7121
+ 7122 2018
+ 7123 128
= 7119 7124
* 574 1
+ 7126 6850
* 1 574
+ 7128 6852
+ 7127 7129
+ 7130 2018
+ 7131 0
+ 6850 7126
+ 7133 7129
+ 7134 2018
+ 7135 8
= 7132 7136
imp 7137 95
imp 7125 7138
imp 7139 95
+ 6551 839
+ 6558 841
= 7141 7142
+ 6568 844
+ 6577 846
= 7144 7145
imp 7146 95
imp 7143 7147
imp 7148 95
imp 7149 95
imp 7140 7150
imp 7151 95
imp 7152 95
all 7153
imp 7154 95
imp 7155 95
all 7156
imp 7157 95
imp 7158 95
all 7159
imp 7160 95
imp 7161 95
all 7162
imp 7163 95
+ 6011 913
+ 6018 922
= 7165 7166
+ 6028 933
+ 6037 943
= 7168 7169
imp 7170 95
imp 7167 7171
imp 7172 95
imp 7173 95
imp 6629 7174
imp 7175 95
imp 7176 95
all 7177
imp 7178 95
imp 7179 95
all 7180
imp 7181 95
imp 7182 95
all 7183
imp 7184 95
imp 7185 95
all 7186
imp 7187 95
+ 6095 969
+ 7189 20
+ 6100 977
+ 7191 128
= 7190 7192
* 602 630
+ 7194 991
* 630 602
+ 7196 993
+ 7195 7197
+ 7198 969
+ 7199 0
* 602 628
+ 981 7201
* 628 602
+ 7203 984
+ 7202 7204
+ 7205 977
+ 7206 8
= 7200 7207
imp 7208 95
imp 7193 7209
imp 7210 95
+ 5515 1008
+ 7212 265
+ 5522 1016
+ 7214 263
= 7213 7215
+ 1022 5531
+ 7217 1008
+ 7218 143
+ 1031 5540
+ 7220 1016
+ 7221 268
= 7219 7222
imp 7223 95
imp 7216 7224
imp 7225 95
imp 7226 95
imp 7211 7227
imp 7228 95
imp 7229 95
all 7230
imp 7231 95
imp 7232 95
all 7233
imp 7234 95
imp 7235 95
all 7236
imp 7237 95
imp 7238 95
all 7239
imp 7240 95
imp 7241 1100
imp 7242 95
imp 7243 95
imp 7188 7244
imp 7245 95
imp 7246 95
imp 7164 7247
imp 7248 95
imp 7249 95
imp 799 7250
imp 7251 95
imp 7252 95
imp 7116 7253
imp 7254 95
imp 7255 95
imp 7059 7256
imp 7257 95
imp 7258 95
imp 6546 7259
imp 7260 95
imp 7261 95
imp 7045 7262
imp 7263 95
imp 7264 95
imp 7027 7265
imp 7266 95
* 628 548
+ 1142 7268
+ 5105 7269
+ 7270 1136
+ 7271 1
* 628 546
+ 7273 1131
+ 5110 7274
+ 7275 1148
+ 7276 543
= 7272 7277
imp 7278 95
imp 7267 7279
all 7280
all 7281
all 7282
all 7283
all 7284
all 7285
all 7286
all 7287
all 7288
all 7289
all 7290
all 7291
all 7292
all 7293
all 7294
all 7295
all 7296
+ 630 1
= 7298 544
imp 7299 551
imp 7300 95
imp 7301 95
+ 560 574
+ 568 578
= 7303 7304
imp 7305 1417
imp 7306 95
imp 7307 95
all 7308
imp 7309 95
imp 7310 95
all 7311
imp 7312 95
imp 7313 95
all 7314
imp 7315 95
imp 7316 95
all 7317
imp 7318 95
imp 7319 95
= 624 6259
imp 7321 633
imp 7322 95
imp 7323 95
all 7324
imp 7325 95
imp 7326 95
all 7327
imp 7328 95
imp 7329 95
all 7330
imp 7331 95
imp 7332 95
all 7333
imp 7334 95
+ 687 2057
+ 661 2063
+ 7336 7337
+ 7338 1
+ 705 2070
+ 677 2075
+ 7340 7341
+ 7342 57
= 7339 7343
+ 2082 673
+ 7345 2057
+ 2024 698
+ 7347 2063
+ 7346 7348
+ 7349 1
+ 2095 657
+ 7351 2070
+ 2029 716
+ 7353 2075
+ 7352 7354
+ 7355 1
= 7350 7356
imp 7357 95
imp 7344 7358
imp 7359 95
imp 7360 95
all 7361
imp 7362 95
imp 7363 95
all 7364
imp 7365 95
imp 7366 95
all 7367
imp 7368 95
imp 7369 95
all 7370
imp 7371 95
imp 7372 95
all 7373
imp 7374 95
imp 7375 95
all 7376
imp 7377 95
imp 7378 95
all 7379
imp 7380 95
imp 7381 95
all 7382
imp 7383 95
+ 813 2018
+ 7385 20
+ 805 2018
+ 7387 128
= 7386 7388
* 578 1
+ 7390 7126
* 1 578
+ 7392 7128
+ 7391 7393
+ 7394 2018
+ 7395 0
+ 7126 7390
+ 7397 7393
+ 7398 2018
+ 7399 8
= 7396 7400
imp 7401 95
imp 7389 7402
imp 7403 95
+ 6791 839
+ 6797 841
= 7405 7406
+ 6806 844
+ 6814 846
= 7408 7409
imp 7410 95
imp 7407 7411
imp 7412 95
imp 7413 95
imp 7404 7414
imp 7415 95
imp 7416 95
all 7417
imp 7418 95
imp 7419 95
all 7420
imp 7421 95
imp 7422 95
all 7423
imp 7424 95
imp 7425 95
all 7426
imp 7427 95
+ 6279 913
+ 6285 922
= 7429 7430
+ 6294 933
+ 6302 943
= 7432 7433
imp 7434 95
imp 7431 7435
imp 7436 95
imp 7437 95
imp 6864 7438
imp 7439 95
imp 7440 95
all 7441
imp 7442 95
imp 7443 95
all 7444
imp 7445 95
imp 7446 95
all 7447
imp 7448 95
imp 7449 95
all 7450
imp 7451 95
+ 878 965
+ 7453 969
+ 7454 20
* 623 604
* 604 623
+ 7456 7457
+ 7458 977
+ 7459 128
= 7455 7460
* 604 630
+ 7462 982
* 630 604
+ 7464 985
+ 7463 7465
+ 7466 969
+ 7467 0
* 604 628
+ 990 7469
* 628 604
+ 7471 994
+ 7470 7472
+ 7473 977
+ 7474 8
= 7468 7475
imp 7476 95
imp 7461 7477
imp 7478 95
+ 925 1004
+ 7480 1008
+ 7481 265
+ 935 1012
+ 7483 1016
+ 7484 263
= 7482 7485
+ 918 1024
+ 1022 7487
+ 7488 1008
+ 7489 143
+ 909 1033
+ 1031 7491
+ 7492 1016
+ 7493 268
= 7490 7494
imp 7495 95
imp 7486 7496
imp 7497 95
imp 7498 95
imp 7479 7499
imp 7500 95
imp 7501 95
all 7502
imp 7503 95
imp 7504 95
all 7505
imp 7506 95
imp 7507 95
all 7508
imp 7509 95
imp 7510 95
all 7511
imp 7512 95
imp 7513 1100
imp 7514 95
imp 7515 95
imp 7452 7516
imp 7517 95
imp 7518 95
imp 7428 7519
imp 7520 95
imp 7521 95
imp 799 7522
imp 7523 95
imp 7524 95
imp 7384 7525
imp 7526 95
imp 7527 95
imp 7335 7528
imp 7529 95
imp 7530 95
imp 6771 7531
imp 7532 95
imp 7533 95
imp 7320 7534
imp 7535 95
imp 7536 95
imp 7302 7537
imp 7538 95
+ 975 1128
* 630 548
+ 1130 7541
+ 7540 7542
+ 7543 1136
+ 7544 1
* 543 630
* 630 543
+ 7546 7547
* 630 546
+ 7549 1143
+ 7548 7550
+ 7551 1148
+ 7552 541
= 7545 7553
imp 7554 95
imp 7539 7555
all 7556
all 7557
all 7558
all 7559
all 7560
all 7561
all 7562
all 7563
all 7564
all 7565
all 7566
all 7567
all 7568
all 7569
all 7570
all 7571
all 7572
all 7573
+ 560 578
+ 568 561
= 7575 7576
imp 7577 1417
imp 7578 95
imp 7579 95
all 7580
imp 7581 95
imp 7582 95
all 7583
imp 7584 95
imp 7585 95
all 7586
imp 7587 95
imp 7588 95
all 7589
imp 7590 95
imp 7591 95
+ 669 703
+ 7593 2057
* 128 655
+ 7595 675
+ 7596 2063
+ 7594 7597
+ 7598 1
+ 651 685
+ 7600 2070
* 20 655
+ 7602 659
+ 7603 2075
+ 7601 7604
+ 7605 57
= 7599 7606
+ 707 654
+ 2082 7608
+ 7609 2057
* 8 655
+ 7611 714
+ 2024 7612
+ 7613 2063
+ 7610 7614
+ 7615 1
+ 689 671
+ 2095 7617
+ 7618 2070
* 0 655
+ 7620 696
+ 2029 7621
+ 7622 2075
+ 7619 7623
+ 7624 1
= 7616 7625
imp 7626 95
imp 7607 7627
imp 7628 95
imp 7629 95
all 7630
imp 7631 95
imp 7632 95
all 7633
imp 7634 95
imp 7635 95
all 7636
imp 7637 95
imp 7638 95
all 7639
imp 7640 95
imp 7641 95
all 7642
imp 7643 95
imp 7644 95
all 7645
imp 7646 95
imp 7647 95
all 7648
imp 7649 95
imp 7650 95
all 7651
imp 7652 95
+ 801 811
+ 7654 2018
+ 7655 20
+ 830 826
+ 7657 2018
+ 7658 128
= 7656 7659
* 561 1
+ 7661 7390
* 1 561
+ 7663 7392
+ 7662 7664
+ 7665 2018
+ 7666 0
+ 7390 7661
+ 7668 7664
+ 7669 2018
+ 7670 8
= 7667 7671
imp 7672 95
imp 7660 7673
imp 7674 95
+ 7063 839
+ 7069 841
= 7676 7677
+ 7078 844
+ 7086 846
= 7679 7680
imp 7681 95
imp 7678 7682
imp 7683 95
imp 7684 95
imp 7675 7685
imp 7686 95
imp 7687 95
all 7688
imp 7689 95
imp 7690 95
all 7691
imp 7692 95
imp 7693 95
all 7694
imp 7695 95
imp 7696 95
all 7697
imp 7698 95
+ 6551 913
+ 6558 922
= 7700 7701
+ 6568 933
+ 6577 943
= 7703 7704
imp 7705 95
imp 7702 7706
imp 7707 95
imp 7708 95
imp 7140 7709
imp 7710 95
imp 7711 95
all 7712
imp 7713 95
imp 7714 95
all 7715
imp 7716 95
imp 7717 95
all 7718
imp 7719 95
imp 7720 95
all 7721
imp 7722 95
imp 7723 1103
imp 7724 95
imp 7725 95
imp 7699 7726
imp 7727 95
imp 7728 95
imp 799 7729
imp 7730 95
imp 7731 95
imp 7653 7732
imp 7733 95
imp 7734 95
imp 647 7735
imp 7736 95
imp 7737 95
imp 7045 7738
imp 7739 95
imp 7740 95
imp 7592 7741
imp 7742 95
imp 7743 95
imp 554 7744
imp 7745 95
+ 1149 628
= 1138 7747
imp 7748 95
imp 7746 7749
all 7750
all 7751
all 7752
all 7753
all 7754
all 7755
all 7756
all 7757
all 7758
all 7759
all 7760
all 7761
all 7762
all 7763
all 7764
all 7765
all 7766
all 7767
all 7768
imp 571 1417
imp 7770 95
imp 7771 95
all 7772
imp 7773 95
imp 7774 95
all 7775
imp 7776 95
imp 7777 95
all 7778
imp 7779 95
imp 7780 95
all 7781
imp 7782 95
imp 7783 95
= 603 1415
imp 7785 95
imp 7305 7786
imp 7787 95
imp 7788 95
all 7789
imp 7790 95
imp 7791 95
all 7792
imp 7793 95
imp 7794 95
all 7795
imp 7796 95
imp 7797 95
all 7798
imp 7799 95
imp 7800 95
+ 652 2057
* 128 653
+ 7803 7602
+ 51 663
+ 7804 7805
+ 7802 7806
+ 7807 1
+ 670 2070
* 20 653
+ 7810 7595
+ 2062 679
+ 7811 7812
+ 7809 7813
+ 7814 57
= 7808 7815
+ 2082 690
+ 7817 2057
+ 1919 694
* 8 653
+ 7820 7620
+ 7819 7821
+ 7822 7805
+ 7818 7823
+ 7824 1
+ 2095 708
+ 7826 2070
+ 1926 712
* 0 653
+ 7829 7611
+ 7828 7830
+ 7831 7812
+ 7827 7832
+ 7833 1
= 7825 7834
imp 7835 95
imp 7816 7836
imp 7837 95
imp 7838 95
all 7839
imp 7840 95
imp 7841 95
all 7842
imp 7843 95
imp 7844 95
all 7845
imp 7846 95
imp 7847 95
all 7848
imp 7849 95
imp 7850 95
all 7851
imp 7852 95
imp 7853 95
all 7854
imp 7855 95
imp 7856 95
all 7857
imp 7858 95
imp 7859 95
all 7860
imp 7861 95
+ 802 2018
+ 7863 20
+ 810 2018
+ 7865 128
= 7864 7866
* 569 1
+ 7868 7661
* 1 569
+ 7870 7663
+ 7869 7871
+ 7872 2018
+ 7873 0
+ 7661 7868
+ 7875 7871
+ 7876 2018
+ 7877 8
= 7874 7878
imp 7879 95
imp 7867 7880
imp 7881 95
+ 7337 839
+ 7341 841
= 7883 7884
+ 7348 844
+ 7354 846
= 7886 7887
imp 7888 95
imp 7885 7889
imp 7890 95
imp 7891 95
imp 7882 7892
imp 7893 95
imp 7894 95
all 7895
imp 7896 95
imp 7897 95
all 7898
imp 7899 95
imp 7900 95
all 7901
imp 7902 95
imp 7903 95
all 7904
imp 7905 95
+ 6104 6106
+ 813 7907
+ 7908 20
+ 2017 879
+ 805 7910
+ 7911 128
= 7909 7912
* 574 602
+ 7390 7914
* 602 574
+ 7392 7916
+ 7915 7917
+ 7918 7907
+ 7919 0
* 578 602
+ 7126 7921
* 602 578
+ 7923 7128
+ 7922 7924
+ 7925 7910
+ 7926 8
= 7920 7927
imp 7928 95
imp 7913 7929
imp 7930 95
+ 51 910
+ 695 7932
+ 7933 913
+ 2062 919
+ 713 7935
+ 7936 922
= 7934 7937
+ 1919 926
+ 7939 680
+ 7940 7932
+ 7941 933
+ 1926 936
+ 7943 664
+ 7944 7935
+ 7945 943
= 7942 7946
imp 7947 95
imp 7938 7948
imp 7949 95
imp 7950 95
imp 7931 7951
imp 7952 95
imp 7953 95
all 7954
imp 7955 95
imp 7956 95
all 7957
imp 7958 95
imp 7959 95
all 7960
imp 7961 95
imp 7962 95
all 7963
imp 7964 95
imp 7965 1103
imp 7966 95
imp 7967 95
imp 7906 7968
imp 7969 95
imp 7970 95
imp 799 7971
imp 7972 95
imp 7973 95
imp 7862 7974
imp 7975 95
imp 7976 95
imp 647 7977
imp 7978 95
imp 7979 95
imp 7801 7980
imp 7981 95
imp 7982 95
imp 7784 7983
imp 7984 95
imp 7985 95
imp 554 7986
imp 7987 95
+ 1149 630
= 1138 7989
imp 7990 95
imp 7988 7991
all 7992
all 7993
all 7994
all 7995
all 7996
all 7997
all 7998
all 7999
all 8000
all 8001
all 8002
all 8003
all 8004
all 8005
all 8006
all 8007
all 8008
all 8009
all 8010
all 8011
+ 560 569
+ 568 655
= 8013 8014
imp 8015 1417
imp 8016 95
imp 8017 95
all 8018
imp 8019 95
imp 8020 95
all 8021
imp 8022 95
imp 8023 95
all 8024
imp 8025 95
imp 8026 95
all 8027
imp 8028 95
imp 8029 95
imp 7577 607
imp 8031 95
imp 8032 95
all 8033
imp 8034 95
imp 8035 95
all 8036
imp 8037 95
imp 8038 95
all 8039
imp 8040 95
imp 8041 95
all 8042
imp 8043 95
imp 8044 95
v n36
* 263 8046
+ 8047 668
+ 8048 2057
* 128 650
+ 8050 7810
+ 8051 664
+ 8049 8052
+ 8053 1
* 265 8046
+ 8055 649
+ 8056 2070
* 20 650
+ 8058 7803
+ 8059 680
+ 8057 8060
+ 8061 57
= 8054 8062
* 268 8046
+ 8064 706
+ 2082 8065
+ 8066 2057
* 8 650
+ 8068 7829
+ 695 8069
+ 8070 664
+ 8067 8071
+ 8072 1
* 143 8046
+ 8074 688
+ 2095 8075
+ 8076 2070
* 0 650
+ 8078 7820
+ 713 8079
+ 8080 680
+ 8077 8081
+ 8082 1
= 8073 8083
imp 8084 95
imp 8063 8085
imp 8086 95
imp 8087 95
all 8088
imp 8089 95
imp 8090 95
all 8091
imp 8092 95
imp 8093 95
all 8094
imp 8095 95
imp 8096 95
all 8097
imp 8098 95
imp 8099 95
all 8100
imp 8101 95
imp 8102 95
all 8103
imp 8104 95
imp 8105 95
all 8106
imp 8107 95
imp 8108 95
all 8109
imp 8110 95
* 655 655
+ 8112 800
+ 8113 2018
+ 8114 20
* 569 655
* 655 569
+ 8116 8117
+ 8118 2018
+ 8119 128
= 8115 8120
* 655 1
+ 8122 7868
* 1 655
+ 8124 7870
+ 8123 8125
+ 8126 2018
+ 8127 0
+ 7868 8122
+ 8129 8125
+ 8130 2018
+ 8131 8
= 8128 8132
imp 8133 95
imp 8121 8134
imp 8135 95
+ 7597 839
+ 7604 841
= 8137 8138
+ 7614 844
+ 7623 846
= 8140 8141
imp 8142 95
imp 8139 8143
imp 8144 95
imp 8145 95
imp 8136 8146
imp 8147 95
imp 8148 95
all 8149
imp 8150 95
imp 8151 95
all 8152
imp 8153 95
imp 8154 95
all 8155
imp 8156 95
imp 8157 95
all 8158
imp 8159 95
+ 7654 872
+ 8161 20
+ 7657 880
+ 8163 128
= 8162 8164
* 561 604
+ 8166 7921
* 604 561
+ 8168 7923
+ 8167 8169
+ 8170 872
+ 8171 0
* 578 604
* 561 602
+ 8173 8174
* 602 561
* 604 578
+ 8176 8177
+ 8175 8178
+ 8179 880
+ 8180 8
= 8172 8181
imp 8182 95
imp 8165 8183
imp 8184 95
+ 7062 911
+ 8186 913
+ 7068 920
+ 8188 922
= 8187 8189
+ 927 7076
+ 8191 911
+ 8192 933
+ 937 7084
+ 8194 920
+ 8195 943
= 8193 8196
imp 8197 95
imp 8190 8198
imp 8199 95
imp 8200 95
imp 8185 8201
imp 8202 95
imp 8203 95
all 8204
imp 8205 95
imp 8206 95
all 8207
imp 8208 95
imp 8209 95
all 8210
imp 8211 95
imp 8212 95
all 8213
imp 8214 95
imp 8215 1103
imp 8216 95
imp 8217 95
imp 8160 8218
imp 8219 95
imp 8220 95
imp 799 8221
imp 8222 95
imp 8223 95
imp 8111 8224
imp 8225 95
imp 8226 95
imp 647 8227
imp 8228 95
imp 8229 95
imp 8045 8230
imp 8231 95
imp 8232 95
imp 8030 8233
imp 8234 95
imp 8235 95
imp 554 8236
imp 8237 95
+ 1149 623
= 1138 8239
imp 8240 95
imp 8238 8241
all 8242
all 8243
all 8244
all 8245
all 8246
all 8247
all 8248
all 8249
all 8250
all 8251
all 8252
all 8253
all 8254
all 8255
all 8256
all 8257
all 8258
all 8259
all 8260
all 8261
all 8262
+ 560 655
+ 568 653
= 8264 8265
imp 8266 1417
imp 8267 95
imp 8268 95
all 8269
imp 8270 95
imp 8271 95
all 8272
imp 8273 95
imp 8274 95
all 8275
imp 8276 95
imp 8277 95
all 8278
imp 8279 95
imp 8280 95
= 598 570
imp 8282 607
imp 8283 95
imp 8284 95
all 8285
imp 8286 95
imp 8287 95
all 8288
imp 8289 95
imp 8290 95
all 8291
imp 8292 95
imp 8293 95
all 8294
imp 8295 95
imp 8296 95
v n37
* 263 8298
+ 8299 8055
+ 8300 2057
* 128 648
+ 8302 660
+ 8303 664
+ 8301 8304
+ 8305 1
* 265 8298
+ 8307 8047
+ 8308 2070
* 20 648
+ 8310 676
+ 8311 680
+ 8309 8312
+ 8313 57
= 8306 8314
* 268 8298
+ 8316 8074
+ 2082 8317
+ 8318 2057
* 8 648
+ 8320 697
+ 695 8321
+ 8322 664
+ 8319 8323
+ 8324 1
* 143 8298
+ 8326 8064
+ 2095 8327
+ 8328 2070
* 0 648
+ 8330 715
+ 713 8331
+ 8332 680
+ 8329 8333
+ 8334 1
= 8325 8335
imp 8336 95
imp 8315 8337
imp 8338 95
imp 8339 95
all 8340
imp 8341 95
imp 8342 95
all 8343
imp 8344 95
imp 8345 95
all 8346
imp 8347 95
imp 8348 95
all 8349
imp 8350 95
imp 8351 95
all 8352
imp 8353 95
imp 8354 95
all 8355
imp 8356 95
imp 8357 95
all 8358
imp 8359 95
imp 8360 95
all 8361
imp 8362 95
* 653 653
+ 8364 8112
+ 8365 2018
+ 8366 20
* 655 653
* 653 655
+ 8368 8369
+ 8370 2018
+ 8371 128
= 8367 8372
* 653 1
+ 8374 8122
* 1 653
+ 8376 8124
+ 8375 8377
+ 8378 2018
+ 8379 0
+ 8122 8374
+ 8381 8377
+ 8382 2018
+ 8383 8
= 8380 8384
imp 8385 95
imp 8373 8386
imp 8387 95
+ 7804 2063
+ 8389 839
+ 7811 2075
+ 8391 841
= 8390 8392
+ 2024 7821
+ 8394 2063
+ 8395 844
+ 2029 7830
+ 8397 2075
+ 8398 846
= 8396 8399
imp 8400 95
imp 8393 8401
imp 8402 95
imp 8403 95
imp 8388 8404
imp 8405 95
imp 8406 95
all 8407
imp 8408 95
imp 8409 95
all 8410
imp 8411 95
imp 8412 95
all 8413
imp 8414 95
imp 8415 95
all 8416
imp 8417 95
+ 800 868
+ 8419 872
+ 8420 20
* 597 569
* 569 597
+ 8422 8423
+ 8424 880
+ 8425 128
= 8421 8426
* 569 604
+ 8428 885
* 604 569
+ 8430 888
+ 8429 8431
+ 8432 872
+ 8433 0
* 569 602
+ 893 8435
* 602 569
+ 8437 897
+ 8436 8438
+ 8439 880
+ 8440 8
= 8434 8441
imp 8442 95
imp 8427 8443
imp 8444 95
+ 659 907
+ 8446 911
+ 8447 913
+ 675 916
+ 8449 920
+ 8450 922
= 8448 8451
+ 696 929
+ 927 8453
+ 8454 911
+ 8455 933
+ 714 939
+ 937 8457
+ 8458 920
+ 8459 943
= 8456 8460
imp 8461 95
imp 8452 8462
imp 8463 95
imp 8464 95
imp 8445 8465
imp 8466 95
imp 8467 95
all 8468
imp 8469 95
imp 8470 95
all 8471
imp 8472 95
imp 8473 95
all 8474
imp 8475 95
imp 8476 95
all 8477
imp 8478 95
imp 8479 1103
imp 8480 95
imp 8481 95
imp 8418 8482
imp 8483 95
imp 8484 95
imp 799 8485
imp 8486 95
imp 8487 95
imp 8363 8488
imp 8489 95
imp 8490 95
imp 647 8491
imp 8492 95
imp 8493 95
imp 8297 8494
imp 8495 95
imp 8496 95
imp 8281 8497
imp 8498 95
imp 8499 95
imp 554 8500
imp 8501 95
+ 1149 625
= 1138 8503
imp 8504 95
imp 8502 8505
all 8506
all 8507
all 8508
all 8509
all 8510
all 8511
all 8512
all 8513
all 8514
all 8515
all 8516
all 8517
all 8518
all 8519
all 8520
all 8521
all 8522
all 8523
all 8524
all 8525
all 8526
all 8527
+ 560 653
+ 568 650
= 8529 8530
imp 8531 1417
imp 8532 95
imp 8533 95
all 8534
imp 8535 95
imp 8536 95
all 8537
imp 8538 95
imp 8539 95
all 8540
imp 8541 95
imp 8542 95
all 8543
imp 8544 95
imp 8545 95
v n38
* 263 8547
+ 8548 8307
+ 8549 2057
+ 8550 665
+ 8551 1
* 265 8547
+ 8553 8299
+ 8554 2070
+ 8555 681
+ 8556 57
= 8552 8557
* 268 8547
+ 8559 8326
+ 2082 8560
+ 8561 2057
+ 8562 700
+ 8563 1
* 143 8547
+ 8565 8316
+ 2095 8566
+ 8567 2070
+ 8568 718
+ 8569 1
= 8564 8570
imp 8571 95
imp 8558 8572
imp 8573 95
imp 8574 95
all 8575
imp 8576 95
imp 8577 95
all 8578
imp 8579 95
imp 8580 95
all 8581
imp 8582 95
imp 8583 95
all 8584
imp 8585 95
imp 8586 95
all 8587
imp 8588 95
imp 8589 95
all 8590
imp 8591 95
imp 8592 95
all 8593
imp 8594 95
imp 8595 95
all 8596
imp 8597 95
* 650 650
+ 8599 8364
+ 8600 2018
+ 8601 20
* 653 650
* 650 653
+ 8603 8604
+ 8605 2018
+ 8606 128
= 8602 8607
* 650 1
+ 8609 8374
* 1 650
+ 8611 8376
+ 8610 8612
+ 8613 2018
+ 8614 0
+ 8374 8609
+ 8616 8612
+ 8617 2018
+ 8618 8
= 8615 8619
imp 8620 95
imp 8608 8621
imp 8622 95
+ 8051 2063
+ 8624 839
+ 8059 2075
+ 8626 841
= 8625 8627
+ 2024 8069
+ 8629 2063
+ 8630 844
+ 2029 8079
+ 8632 2075
+ 8633 846
= 8631 8634
imp 8635 95
imp 8628 8636
imp 8637 95
imp 8638 95
imp 8623 8639
imp 8640 95
imp 8641 95
all 8642
imp 8643 95
imp 8644 95
all 8645
imp 8646 95
imp 8647 95
all 8648
imp 8649 95
imp 8650 95
all 8651
imp 8652 95
imp 8653 1106
imp 8654 95
imp 8655 95
imp 799 8656
imp 8657 95
imp 8658 95
imp 8598 8659
imp 8660 95
imp 8661 95
imp 647 8662
imp 8663 95
imp 8664 95
imp 622 8665
imp 8666 95
imp 8667 95
imp 8546 8668
imp 8669 95
imp 8670 95
imp 554 8671
imp 8672 95
+ 1149 602
= 1138 8674
imp 8675 95
imp 8673 8676
all 8677
all 8678
all 8679
all 8680
all 8681
all 8682
all 8683
all 8684
all 8685
all 8686
all 8687
all 8688
all 8689
all 8690
all 8691
all 8692
all 8693
all 8694
all 8695
all 8696
all 8697
all 8698
all 8699
+ 560 650
+ 568 648
= 8701 8702
= 575 1415
imp 8704 95
imp 8703 8705
imp 8706 95
imp 8707 95
all 8708
imp 8709 95
imp 8710 95
all 8711
imp 8712 95
imp 8713 95
all 8714
imp 8715 95
imp 8716 95
all 8717
imp 8718 95
imp 8719 95
v n39
* 263 8721
+ 8722 8553
+ 2055 656
+ 8723 8724
+ 8725 665
+ 8726 1
* 265 8721
+ 8728 8548
+ 2056 672
+ 8729 8730
+ 8731 681
+ 8732 57
= 8727 8733
+ 2080 686
* 268 8721
+ 8736 8565
+ 8735 8737
+ 8738 8724
+ 8739 700
+ 8740 1
+ 2081 704
* 143 8721
+ 8743 8559
+ 8742 8744
+ 8745 8730
+ 8746 718
+ 8747 1
= 8741 8748
imp 8749 95
imp 8734 8750
imp 8751 95
imp 8752 95
all 8753
imp 8754 95
imp 8755 95
all 8756
imp 8757 95
imp 8758 95
all 8759
imp 8760 95
imp 8761 95
all 8762
imp 8763 95
imp 8764 95
all 8765
imp 8766 95
imp 8767 95
all 8768
imp 8769 95
imp 8770 95
all 8771
imp 8772 95
imp 8773 95
all 8774
imp 8775 95
* 648 648
+ 8777 8599
+ 7126 7128
+ 8778 8779
+ 8780 20
* 650 648
* 648 650
+ 8782 8783
+ 2017 812
+ 8784 8785
+ 8786 128
= 8781 8787
* 648 1
* 650 574
+ 8789 8790
* 1 648
* 574 650
+ 8792 8793
+ 8791 8794
+ 8795 8779
+ 8796 0
* 648 574
+ 8609 8798
* 574 648
+ 8800 8611
+ 8799 8801
+ 8802 8785
+ 8803 8
= 8797 8804
imp 8805 95
imp 8788 8806
imp 8807 95
+ 8302 8058
+ 8809 7805
+ 8810 839
+ 8310 8050
+ 8812 7812
+ 8813 841
= 8811 8814
+ 8320 8078
+ 7819 8816
+ 8817 7805
+ 8818 844
+ 8330 8068
+ 7828 8820
+ 8821 7812
+ 8822 846
= 8819 8823
imp 8824 95
imp 8815 8825
imp 8826 95
imp 8827 95
imp 8808 8828
imp 8829 95
imp 8830 95
all 8831
imp 8832 95
imp 8833 95
all 8834
imp 8835 95
imp 8836 95
all 8837
imp 8838 95
imp 8839 95
all 8840
imp 8841 95
imp 8842 1106
imp 8843 95
imp 8844 95
imp 799 8845
imp 8846 95
imp 8847 95
imp 8776 8848
imp 8849 95
imp 8850 95
imp 647 8851
imp 8852 95
imp 8853 95
imp 622 8854
imp 8855 95
imp 8856 95
imp 8720 8857
imp 8858 95
imp 8859 95
imp 554 8860
imp 8861 95
+ 1149 604
= 1138 8863
imp 8864 95
imp 8862 8865
all 8866
all 8867
all 8868
all 8869
all 8870
all 8871
all 8872
all 8873
all 8874
all 8875
all 8876
all 8877
all 8878
all 8879
all 8880
all 8881
all 8882
all 8883
all 8884
all 8885
all 8886
all 8887
all 8888
all 8889
+ 560 648
+ 568 8046
= 8891 8892
imp 8893 581
imp 8894 95
imp 8895 95
all 8896
imp 8897 95
imp 8898 95
all 8899
imp 8900 95
imp 8901 95
all 8902
imp 8903 95
imp 8904 95
all 8905
imp 8906 95
imp 8907 95
v n40
* 263 8909
+ 8910 8728
+ 8911 657
+ 8912 665
+ 8913 1
* 265 8909
+ 8915 8722
+ 8916 673
+ 8917 681
+ 8918 57
= 8914 8919
* 268 8909
+ 8921 8743
+ 687 8922
+ 8923 657
+ 8924 700
+ 8925 1
* 143 8909
+ 8927 8736
+ 705 8928
+ 8929 673
+ 8930 718
+ 8931 1
= 8926 8932
imp 8933 95
imp 8920 8934
imp 8935 95
imp 8936 95
all 8937
imp 8938 95
imp 8939 95
all 8940
imp 8941 95
imp 8942 95
all 8943
imp 8944 95
imp 8945 95
all 8946
imp 8947 95
imp 8948 95
all 8949
imp 8950 95
imp 8951 95
all 8952
imp 8953 95
imp 8954 95
all 8955
imp 8956 95
imp 8957 95
all 8958
imp 8959 95
* 8046 8046
+ 8961 8777
+ 8962 805
+ 8963 20
* 648 8046
* 8046 648
+ 8965 8966
+ 8967 813
+ 8968 128
= 8964 8969
* 8046 578
+ 8971 8798
* 578 8046
+ 8973 8800
+ 8972 8974
+ 8975 805
+ 8976 0
* 648 578
* 8046 574
+ 8978 8979
* 574 8046
* 578 648
+ 8981 8982
+ 8980 8983
+ 8984 813
+ 8985 8
= 8977 8986
imp 8987 95
imp 8970 8988
imp 8989 95
* 128 8046
+ 8991 8310
+ 8992 664
+ 8993 839
* 20 8046
+ 8995 8302
+ 8996 680
+ 8997 841
= 8994 8998
* 8 8046
+ 9000 8330
+ 695 9001
+ 9002 664
+ 9003 844
* 0 8046
+ 9005 8320
+ 713 9006
+ 9007 680
+ 9008 846
= 9004 9009
imp 9010 95
imp 8999 9011
imp 9012 95
imp 9013 95
imp 8990 9014
imp 9015 95
imp 9016 95
all 9017
imp 9018 95
imp 9019 95
all 9020
imp 9021 95
imp 9022 95
all 9023
imp 9024 95
imp 9025 95
all 9026
imp 9027 95
imp 9028 1106
imp 9029 95
imp 9030 95
imp 799 9031
imp 9032 95
imp 9033 95
imp 8960 9034
imp 9035 95
imp 9036 95
imp 647 9037
imp 9038 95
imp 9039 95
imp 622 9040
imp 9041 95
imp 9042 95
imp 8908 9043
imp 9044 95
imp 9045 95
imp 554 9046
imp 9047 95
+ 1149 597
= 1138 9049
imp 9050 95
imp 9048 9051
all 9052
all 9053
all 9054
all 9055
all 9056
all 9057
all 9058
all 9059
all 9060
all 9061
all 9062
all 9063
all 9064
all 9065
all 9066
all 9067
all 9068
all 9069
all 9070
all 9071
all 9072
all 9073
all 9074
all 9075
all 9076
+ 568 8298
= 562 9078
imp 9079 581
imp 9080 95
imp 9081 95
all 9082
imp 9083 95
imp 9084 95
all 9085
imp 9086 95
imp 9087 95
all 9088
imp 9089 95
imp 9090 95
all 9091
imp 9092 95
imp 9093 95
v n41
* 263 9095
+ 9096 651
+ 9097 657
+ 9098 665
+ 9099 1
* 265 9095
+ 9101 669
+ 9102 673
+ 9103 681
+ 9104 57
= 9100 9105
* 268 9095
+ 9107 689
+ 687 9108
+ 9109 657
+ 9110 700
+ 9111 1
* 143 9095
+ 9113 707
+ 705 9114
+ 9115 673
+ 9116 718
+ 9117 1
= 9112 9118
imp 9119 95
imp 9106 9120
imp 9121 95
imp 9122 95
all 9123
imp 9124 95
imp 9125 95
all 9126
imp 9127 95
imp 9128 95
all 9129
imp 9130 95
imp 9131 95
all 9132
imp 9133 95
imp 9134 95
all 9135
imp 9136 95
imp 9137 95
all 9138
imp 9139 95
imp 9140 95
all 9141
imp 9142 95
imp 9143 95
all 9144
imp 9145 95
* 8298 8298
+ 9147 801
+ 9148 805
+ 9149 20
* 561 8298
* 8298 561
+ 9151 9152
+ 9153 813
+ 9154 128
= 9150 9155
* 8298 578
+ 9157 818
* 578 8298
+ 9159 821
+ 9158 9160
+ 9161 805
+ 9162 0
* 8298 574
+ 826 9164
* 574 8298
+ 9166 830
+ 9165 9167
+ 9168 813
+ 9169 8
= 9163 9170
imp 9171 95
imp 9156 9172
imp 9173 95
* 128 8298
+ 9175 660
+ 9176 664
+ 9177 839
* 20 8298
+ 9179 676
+ 9180 680
+ 9181 841
= 9178 9182
* 8 8298
+ 9184 697
+ 695 9185
+ 9186 664
+ 9187 844
* 0 8298
+ 9189 715
+ 713 9190
+ 9191 680
+ 9192 846
= 9188 9193
imp 9194 95
imp 9183 9195
imp 9196 95
imp 9197 95
imp 9174 9198
imp 9199 95
imp 9200 95
all 9201
imp 9202 95
imp 9203 95
all 9204
imp 9205 95
imp 9206 95
all 9207
imp 9208 95
imp 9209 95
all 9210
imp 9211 95
imp 9212 1106
imp 9213 95
imp 9214 95
imp 799 9215
imp 9216 95
imp 9217 95
imp 9146 9218
imp 9219 95
imp 9220 95
imp 647 9221
imp 9222 95
imp 9223 95
imp 622 9224
imp 9225 95
imp 9226 95
imp 9094 9227
imp 9228 95
imp 9229 95
imp 554 9230
imp 9231 95
+ 1149 599
= 1138 9233
imp 9234 95
imp 9232 9235
all 9236
all 9237
all 9238
all 9239
all 9240
all 9241
all 9242
all 9243
all 9244
all 9245
all 9246
all 9247
all 9248
all 9249
all 9250
all 9251
all 9252
all 9253
all 9254
all 9255
all 9256
all 9257
all 9258
all 9259
all 9260
all 9261
spec 1181 0 2378
spec 1180 265 9263
spec 9262 268 9264
spec 9077 1 9265
spec 8890 1 9266
spec 8700 143 9267
spec 8528 128 9268
spec 8263 1 9269
spec 8012 1 9270
spec 7769 20 9271
spec 7574 8 9272
spec 7297 1 9273
spec 7022 1 9274
spec 6751 57 9275
spec 6524 1 9276
spec 6254 1 9277
spec 5984 1 9278
spec 5717 2726 9279
spec 5488 2720 9280
spec 5261 1 9281
spec 5020 1 9282
spec 4788 2758 9283
spec 4553 2773 9284
spec 4319 1 9285
spec 4080 1 9286
spec 3842 2762 9287
spec 3625 2766 9288
spec 3399 1 9289
spec 3172 1 9290
= 21 1
imp 9292 95
= 75 1
= 309 1
= 129 1
imp 9296 95
= 1301 2
imp 9298 1194
imp 9299 95
imp 9300 95
imp 9297 9301
imp 9295 9302
spec 1200 20 2377
spec 9303 8 9304
mp 9294 9305 2377
mp 9293 9306 2377
mp 2429 2377 9307
= 1355 2336
imp 9309 95
all 9310
imp 9311 95
imp 9312 95
= 512 1
= 1244 1
= 1355 1954
imp 9316 95
all 9317
imp 9318 95
imp 9319 95
= 1411 2827
imp 9321 1417
imp 9322 95
imp 9323 95
all 9324
imp 9325 95
imp 9326 95
all 9327
imp 9328 95
imp 9329 95
all 9330
imp 9331 95
imp 9332 95
all 9333
imp 9334 95
imp 9335 95
imp 9320 9336
imp 9315 9337
spec 1444 265 2377
spec 9338 268 9339
mp 9314 9340 2377
mp 9313 9341 2377
mp 2447 2377 9342
= 1355 427
imp 9344 95
all 9345
imp 9346 95
imp 9347 95
= 414 1
= 376 1
+ 265 8
= 1355 9351
imp 9352 95
all 9353
imp 9354 95
imp 9355 95
= 1411 2845
imp 9357 1417
imp 9358 95
imp 9359 95
all 9360
imp 9361 95
imp 9362 95
all 9363
imp 9364 95
imp 9365 95
all 9366
imp 9367 95
imp 9368 95
all 9369
imp 9370 95
imp 9371 95
imp 9356 9372
imp 9350 9373
spec 1444 143 2377
spec 9374 128 9375
mp 9349 9376 2377
mp 9348 9377 2377
mp 2465 2377 9378
= 1355 429
imp 9380 95
all 9381
imp 9382 95
= 1355 270
imp 9384 95
all 9385
imp 9386 95
= 1411 1330
imp 9388 1417
imp 9389 95
imp 9390 95
all 9391
imp 9392 95
imp 9393 95
all 9394
imp 9395 95
imp 9396 95
all 9397
imp 9398 95
imp 9399 95
all 9400
imp 9401 95
imp 9387 9402
imp 9295 9403
spec 1456 20 2377
spec 9404 8 9405
mp 9294 9406 2377
mp 9383 9407 2377
mp 2482 2377 9408
+ 933 263
= 65 9410
imp 9411 95
all 9412
imp 9413 95
= 65 346
imp 9415 95
all 9416
imp 9417 95
imp 9418 1874
imp 9414 9419
all 9420
= 519 1
+ 943 933
= 65 9423
imp 9424 95
all 9425
imp 9426 95
= 65 264
imp 9428 95
all 9429
imp 9430 95
imp 9431 1874
imp 9427 9432
all 9433
+ 2879 2060
+ 9435 2063
+ 2878 9436
+ 9437 1
+ 2887 2073
+ 9439 2075
+ 2886 9440
+ 9441 57
= 9438 9442
+ 2897 2089
+ 2024 9444
+ 9445 2063
+ 2896 9446
+ 9447 1
+ 2907 2102
+ 2029 9449
+ 9450 2075
+ 2906 9451
+ 9452 1
= 9448 9453
imp 9454 95
imp 9443 9455
imp 9456 95
imp 9457 95
all 9458
imp 9459 95
imp 9460 95
all 9461
imp 9462 95
imp 9463 95
all 9464
imp 9465 95
imp 9466 95
all 9467
imp 9468 95
imp 9469 95
all 9470
imp 9471 95
imp 9472 95
all 9473
imp 9474 95
imp 9475 95
all 9476
imp 9477 95
imp 9478 95
all 9479
imp 9480 95
imp 9434 9481
imp 9350 9482
imp 9422 9483
= 2633 1
+ 913 943
= 65 9486
imp 9487 95
all 9488
imp 9489 95
imp 9490 2049
all 9491
+ 3198 2064
+ 9493 1
+ 3206 2076
+ 9495 57
= 9494 9496
+ 3216 2092
+ 9498 1
+ 3226 2105
+ 9500 1
= 9499 9501
imp 9502 95
imp 9497 9503
imp 9504 95
imp 9505 95
all 9506
imp 9507 95
imp 9508 95
all 9509
imp 9510 95
imp 9511 95
all 9512
imp 9513 95
imp 9514 95
all 9515
imp 9516 95
imp 9517 95
all 9518
imp 9519 95
imp 9520 95
all 9521
imp 9522 95
imp 9523 95
all 9524
imp 9525 95
imp 9526 95
all 9527
imp 9528 95
imp 9492 9529
imp 105 9530
imp 9485 9531
all 9532
* 943 20
= 9534 1
+ 922 143
= 65 9536
imp 9537 95
all 9538
imp 9539 95
imp 9540 2049
all 9541
+ 3423 2053
+ 9543 2057
+ 9544 2064
+ 9545 1
+ 3431 2068
+ 9547 2070
+ 9548 2076
+ 9549 57
= 9546 9550
+ 3440 2084
+ 2082 9552
+ 9553 2057
+ 9554 2092
+ 9555 1
+ 3450 2097
+ 2095 9557
+ 9558 2070
+ 9559 2105
+ 9560 1
= 9556 9561
imp 9562 95
imp 9551 9563
imp 9564 95
imp 9565 95
all 9566
imp 9567 95
imp 9568 95
all 9569
imp 9570 95
imp 9571 95
all 9572
imp 9573 95
imp 9574 95
all 9575
imp 9576 95
imp 9577 95
all 9578
imp 9579 95
imp 9580 95
all 9581
imp 9582 95
imp 9583 95
all 9584
imp 9585 95
imp 9586 95
all 9587
imp 9588 95
imp 9542 9589
imp 105 9590
imp 9535 9591
all 9592
all 9593
spec 2141 265 2377
spec 9594 268 9595
spec 9533 143 9596
spec 9484 128 9597
mp 9314 9598 2377
mp 9349 9599 2377
mp 9421 9600 2377
mp 2555 2377 9601
mp 2170 2377 2377
+ 2941 412
+ 9604 2018
+ 9605 20
* 922 143
+ 2096 9607
+ 9608 2018
+ 9609 128
= 9606 9610
+ 2951 2055
+ 2953 2177
+ 9612 9613
+ 9614 2018
+ 9615 0
+ 2055 2951
+ 9617 9613
+ 9618 2018
+ 9619 8
= 9616 9620
imp 9621 95
imp 9611 9622
imp 9623 95
+ 2498 2190
+ 9625 2063
* 9608 922
* 9604 143
+ 9627 9628
+ 9626 9629
+ 2488 486
+ 9631 2075
* 9604 922
* 9608 143
+ 9633 9634
+ 9632 9635
= 9630 9636
+ 2522 1916
+ 2024 9638
+ 9639 2063
+ 9640 1
+ 2510 1923
+ 2029 9642
+ 9643 2075
+ 9644 1
= 9641 9645
imp 9646 95
imp 9637 9647
imp 9648 95
imp 9649 95
imp 9624 9650
imp 9651 95
imp 9652 95
all 9653
imp 9654 95
imp 9655 95
all 9656
imp 9657 95
imp 9658 95
all 9659
imp 9660 95
imp 9661 95
all 9662
imp 9663 95
spec 2230 265 2377
spec 9664 268 9665
mp 2627 2377 9666
+ 2557 412
+ 9668 2018
+ 9669 20
* 143 943
* 943 143
+ 9671 9672
+ 9673 2018
+ 9674 128
= 9670 9675
+ 2568 2055
+ 2571 2177
+ 9677 9678
+ 9679 2018
+ 9680 0
+ 2055 2568
+ 9682 9678
+ 9683 2018
+ 9684 8
= 9681 9685
imp 9686 95
imp 9676 9687
imp 9688 95
+ 2059 2190
+ 9690 2063
* 9673 943
* 9668 143
+ 9692 9693
+ 9691 9694
+ 2072 486
+ 9696 2075
* 9668 943
* 9673 143
+ 9698 9699
+ 9697 9700
= 9695 9701
+ 2088 1916
+ 2024 9703
+ 9704 2063
+ 9705 1
+ 2101 1923
+ 2029 9707
+ 9708 2075
+ 9709 1
= 9706 9710
imp 9711 95
imp 9702 9712
imp 9713 95
imp 9714 95
imp 9689 9715
imp 9716 95
imp 9717 95
all 9718
imp 9719 95
imp 9720 95
all 9721
imp 9722 95
imp 9723 95
all 9724
imp 9725 95
imp 9726 95
all 9727
imp 9728 95
spec 2230 143 2377
spec 9729 128 9730
mp 2693 2377 9731
+ 509 412
+ 9733 2018
+ 9734 20
* 143 263
+ 9736 513
+ 9737 2018
+ 9738 128
= 9735 9739
+ 2080 2055
+ 2641 2177
+ 9741 9742
+ 9743 2018
+ 9744 0
+ 2055 2080
+ 9746 9742
+ 9747 2018
+ 9748 8
= 9745 9749
imp 9750 95
imp 9740 9751
imp 9752 95
+ 2263 2190
+ 9754 2063
* 9737 263
* 9733 143
+ 9756 9757
+ 9755 9758
+ 2258 486
+ 9760 2075
* 9733 263
* 9737 143
+ 9762 9763
+ 9761 9764
= 9759 9765
+ 2282 1916
+ 2024 9767
+ 9768 2063
+ 9769 1
+ 2273 1923
+ 2029 9771
+ 9772 2075
+ 9773 1
= 9770 9774
imp 9775 95
imp 9766 9776
imp 9777 95
imp 9778 95
imp 9753 9779
imp 9780 95
imp 9781 95
all 9782
imp 9783 95
imp 9784 95
all 9785
imp 9786 95
imp 9787 95
all 9788
imp 9789 95
imp 9790 95
all 9791
imp 9792 95
spec 2230 20 2377
spec 9793 8 9794
mp 2755 2377 9795
+ 2762 2769
+ 2766 2778
= 9797 9798
+ 1 2785
+ 1 2789
= 9800 9801
imp 9802 95
imp 9799 9803
imp 9804 95
+ 2759 2766
+ 2774 2762
= 9806 9807
+ 1192 1
= 9809 9809
imp 9810 95
imp 9808 9811
imp 9812 95
+ 3110 2354
+ 3117 2346
= 9814 9815
imp 9816 9811
imp 9817 95
+ 3113 2018
+ 2346 9819
+ 3120 2018
+ 2354 9821
= 9820 9822
+ 2787 3125
+ 9824 2018
+ 1 9825
= 5 9826
imp 9827 95
imp 9823 9828
imp 9829 95
+ 3110 9819
+ 3117 9821
= 9831 9832
+ 1192 0
+ 1192 9825
= 9834 9835
imp 9836 95
imp 9833 9837
imp 9838 95
imp 9830 9839
imp 9818 9840
+ 3337 2773
+ 3343 2758
= 9842 9843
imp 9844 9811
imp 9845 95
+ 3340 2018
+ 2758 9847
+ 3346 2018
+ 2773 9849
= 9848 9850
+ 1 8
= 5 9852
imp 9853 95
imp 9851 9854
imp 9855 95
+ 3337 9847
+ 3343 9849
= 9857 9858
+ 1192 8
= 9834 9860
imp 9861 95
imp 9859 9862
imp 9863 95
imp 9856 9864
imp 9846 9865
all 9866
+ 3566 2195
+ 3571 2202
= 9868 9869
imp 9870 9811
imp 9871 95
+ 2202 20
* 1 2195
+ 3572 9874
+ 9875 2018
+ 2195 9876
= 9873 9877
imp 9878 9854
imp 9879 95
+ 3566 20
+ 3571 9876
= 9881 9882
imp 9883 9862
imp 9884 95
imp 9880 9885
imp 9872 9886
all 9887
all 9888
+ 3793 2720
+ 3795 2726
= 9890 9891
imp 9892 9811
imp 9893 95
+ 2726 20
+ 2720 128
= 9895 9896
imp 9897 9854
imp 9898 95
+ 3793 20
+ 3795 128
= 9900 9901
imp 9902 9862
imp 9903 95
imp 9899 9904
imp 9894 9905
all 9906
all 9907
all 9908
+ 4030 3077
+ 4032 3082
= 9910 9911
+ 1192 143
= 9913 9809
imp 9914 95
imp 9912 9915
imp 9916 95
+ 3082 20
+ 3077 128
= 9918 9919
= 5 270
imp 9921 95
imp 9920 9922
imp 9923 95
+ 4030 20
+ 4032 128
= 9925 9926
imp 9927 9862
imp 9928 95
imp 9924 9929
imp 9917 9930
all 9931
all 9932
all 9933
all 9934
+ 4268 2658
+ 4270 2664
= 9936 9937
+ 1192 268
= 9913 9939
imp 9940 95
imp 9938 9941
imp 9942 95
+ 2664 20
+ 2658 128
= 9944 9945
imp 9946 272
imp 9947 95
+ 4268 20
+ 4270 128
= 9949 9950
imp 9951 9862
imp 9952 95
imp 9948 9953
imp 9943 9954
all 9955
all 9956
all 9957
all 9958
all 9959
+ 4505 265
+ 3515 2970
+ 9962 3034
= 9961 9963
imp 9964 9941
imp 9965 95
+ 3034 20
= 9967 266
imp 9968 272
imp 9969 95
+ 4505 20
+ 9962 128
= 9971 9972
imp 9973 9862
imp 9974 95
imp 9970 9975
imp 9966 9976
all 9977
all 9978
all 9979
all 9980
all 9981
all 9982
+ 3745 3292
+ 9984 265
+ 3741 3288
+ 9986 263
= 9985 9987
imp 9988 9941
imp 9989 95
+ 9984 20
+ 9986 128
= 9991 9992
imp 9993 9862
imp 9994 95
imp 274 9995
imp 9990 9996
all 9997
all 9998
all 9999
all 10000
all 10001
all 10002
all 10003
+ 3962 3519
+ 10005 265
+ 3958 3515
+ 10007 263
= 10006 10008
= 9913 1945
imp 10010 95
imp 10009 10011
imp 10012 95
+ 10005 20
+ 10007 128
= 10014 10015
= 9834 1954
imp 10017 95
imp 10016 10018
imp 10019 95
imp 274 10020
imp 10013 10021
all 10022
all 10023
all 10024
all 10025
all 10026
all 10027
all 10028
all 10029
+ 4199 3745
+ 10031 265
+ 4195 3741
+ 10033 263
= 10032 10034
imp 10035 1947
imp 10036 95
+ 10031 20
+ 10033 128
= 10038 10039
imp 10040 1956
imp 10041 95
imp 274 10042
imp 10037 10043
all 10044
all 10045
all 10046
all 10047
all 10048
all 10049
all 10050
all 10051
all 10052
+ 4434 3962
+ 10054 265
= 10055 1942
imp 10056 1947
imp 10057 95
+ 10054 20
= 10059 1951
imp 10060 1956
imp 10061 95
imp 274 10062
imp 10058 10063
all 10064
all 10065
all 10066
all 10067
all 10068
all 10069
all 10070
all 10071
all 10072
all 10073
spec 1971 2759 2377
spec 10074 2774 10075
spec 10053 1192 10076
spec 10030 1192 10077
spec 10004 2762 10078
spec 9983 2766 10079
spec 9960 1 10080
spec 9935 1 10081
spec 9909 2778 10082
spec 9889 2769 10083
spec 9867 2789 10084
spec 9841 2785 10085
mp 9808 2377 2377
refl 9809
law 10088
mp 9810 10087 10089
intro 10090
mp 9813 10086 10091
+ 2778 2766
+ 2769 2762
= 10093 10094
+ 2789 1
+ 2785 1
= 10096 10097
imp 10098 95
imp 10095 10099
imp 10100 95
+ 9821 2354
+ 9819 2346
= 10102 10103
+ 9825 0
+ 2782 3125
+ 10106 2018
+ 10107 1
= 10105 10108
imp 10109 95
imp 10104 10110
imp 10111 95
+ 1 10107
+ 0 9825
= 10113 10114
imp 10115 95
imp 9823 10116
imp 10117 95
imp 10112 10118
+ 9849 2773
+ 9847 2758
= 10120 10121
+ 2787 3350
+ 10123 2018
+ 10124 0
+ 2782 3350
+ 10126 2018
+ 10127 8
= 10125 10128
imp 10129 95
imp 10122 10130
imp 10131 95
+ 8 10127
+ 0 10124
= 10133 10134
imp 10135 95
imp 9851 10136
imp 10137 95
imp 10132 10138
all 10139
+ 9876 20
* 57 2195
+ 3567 10142
+ 10143 2018
+ 10144 2202
= 10141 10145
+ 3567 9874
+ 2787 10147
+ 10148 2018
+ 10149 0
+ 2782 10147
+ 10151 2018
+ 10152 8
= 10150 10153
imp 10154 95
imp 10146 10155
imp 10156 95
+ 2202 10144
+ 20 9876
= 10158 10159
+ 8 10152
+ 0 10149
= 10161 10162
imp 10163 95
imp 10160 10164
imp 10165 95
imp 10157 10166
all 10167
all 10168
* 57 2726
* 1 2720
+ 10170 10171
+ 10172 2018
+ 10173 20
* 1 2726
* 57 2720
+ 10175 10176
+ 10177 2018
+ 10178 128
= 10174 10179
+ 10175 10171
+ 2787 10181
+ 10182 2018
+ 10183 0
+ 2782 10181
+ 10185 2018
+ 10186 8
= 10184 10187
imp 10188 95
imp 10180 10189
imp 10190 95
+ 128 10178
+ 20 10173
= 10192 10193
+ 8 10186
+ 0 10183
= 10195 10196
imp 10197 95
imp 10194 10198
imp 10199 95
imp 10191 10200
all 10201
all 10202
all 10203
* 57 3082
* 1 3077
+ 10205 10206
+ 10207 2018
+ 10208 20
* 1 3082
* 57 3077
+ 10210 10211
+ 10212 2018
+ 10213 128
= 10209 10214
+ 10210 10206
+ 2787 10216
+ 10217 2018
+ 10218 0
= 10219 270
imp 10220 95
imp 10215 10221
imp 10222 95
+ 128 10213
+ 20 10208
= 10224 10225
+ 0 10218
= 2243 10227
imp 10228 95
imp 10226 10229
imp 10230 95
imp 10223 10231
all 10232
all 10233
all 10234
all 10235
* 57 2664
* 1 2658
+ 10237 10238
+ 10239 2018
+ 10240 20
* 1 2664
* 57 2658
+ 10242 10243
+ 10244 2018
+ 10245 128
= 10241 10246
imp 10247 272
imp 10248 95
+ 128 10245
+ 20 10240
= 10250 10251
imp 10252 2246
imp 10253 95
imp 10249 10254
all 10255
all 10256
all 10257
all 10258
all 10259
* 57 3034
* 1 3030
+ 10261 10262
+ 10263 2018
+ 10264 20
= 10265 266
imp 10266 272
imp 10267 95
+ 20 10264
= 2240 10269
imp 10270 2246
imp 10271 95
imp 10268 10272
all 10273
all 10274
all 10275
all 10276
all 10277
all 10278
spec 2256 2778 2377
spec 10279 2769 10280
spec 10260 2789 10281
spec 10236 2785 10282
spec 10204 2762 10283
spec 10169 2766 10284
spec 10140 1 10285
spec 10119 1 10286
* 2762 57
* 2766 1
+ 10288 10289
+ 10290 2018
+ 10291 2766
* 2766 57
* 2762 1
+ 10293 10294
+ 10295 2018
+ 10296 2762
= 10292 10297
+ 10294 10289
* 1 57
+ 10300 2017
+ 10299 10301
+ 10302 2018
+ 10303 1
+ 10289 10294
+ 10305 10301
+ 10306 2018
+ 10307 1
= 10304 10308
imp 10309 95
imp 10298 10310
imp 10311 95
+ 2778 10296
+ 2769 10291
= 10313 10314
+ 2789 10307
+ 2785 10303
= 10316 10317
imp 10318 95
imp 10315 10319
imp 10320 95
* 2354 57
* 2346 1
+ 10322 10323
+ 10324 2018
+ 9821 10325
* 2346 57
* 2354 1
+ 10327 10328
+ 10329 2018
+ 9819 10330
= 10326 10331
+ 10328 10323
+ 10333 10301
+ 10334 2018
+ 9825 10335
+ 10323 10328
+ 10337 10301
+ 10338 2018
+ 10107 10339
= 10336 10340
imp 10341 95
imp 10332 10342
imp 10343 95
+ 10330 2354
+ 10325 2346
= 10345 10346
+ 10339 0
+ 10335 1
= 10348 10349
imp 10350 95
imp 10347 10351
imp 10352 95
imp 10353 10112
imp 10344 10354
* 2773 57
* 2758 1
+ 10356 10357
+ 10358 2018
+ 9849 10359
* 2758 57
* 2773 1
+ 10361 10362
+ 10363 2018
+ 9847 10364
= 10360 10365
+ 10362 10357
+ 10367 10301
+ 10368 2018
+ 10124 10369
+ 10357 10362
+ 10371 10301
+ 10372 2018
+ 10127 10373
= 10370 10374
imp 10375 95
imp 10366 10376
imp 10377 95
+ 10364 2773
+ 10359 2758
= 10379 10380
+ 10373 0
+ 10369 8
= 10382 10383
imp 10384 95
imp 10381 10385
imp 10386 95
imp 10387 10132
imp 10378 10388
all 10389
* 2195 57
* 2202 1
+ 10391 10392
+ 10393 2018
+ 9876 10394
* 2202 57
* 2195 1
+ 10396 10397
+ 10398 2018
+ 10144 10399
= 10395 10400
+ 10397 10392
+ 10402 10301
+ 10403 2018
+ 10149 10404
+ 10392 10397
+ 10406 10301
+ 10407 2018
+ 10152 10408
= 10405 10409
imp 10410 95
imp 10401 10411
imp 10412 95
+ 10399 20
+ 10394 2202
= 10414 10415
+ 10408 0
+ 10404 8
= 10417 10418
imp 10419 95
imp 10416 10420
imp 10421 95
imp 10422 10157
imp 10413 10423
all 10424
all 10425
* 2720 57
* 2726 1
+ 10427 10428
+ 10429 2018
+ 10173 10430
* 2726 57
* 2720 1
+ 10432 10433
+ 10434 2018
+ 10178 10435
= 10431 10436
+ 10433 10428
+ 10438 10301
+ 10439 2018
+ 10183 10440
+ 10428 10433
+ 10442 10301
+ 10443 2018
+ 10186 10444
= 10441 10445
imp 10446 95
imp 10437 10447
imp 10448 95
+ 10435 20
+ 10430 128
= 10450 10451
+ 10444 0
+ 10440 8
= 10453 10454
imp 10455 95
imp 10452 10456
imp 10457 95
imp 10458 10191
imp 10449 10459
all 10460
all 10461
all 10462
* 3077 57
* 3082 1
+ 10464 10465
+ 10466 2018
+ 10208 10467
* 3082 57
* 3077 1
+ 10469 10470
+ 10471 2018
+ 10213 10472
= 10468 10473
+ 10218 143
+ 2782 10216
+ 10476 2018
+ 10465 10470
+ 10478 10301
+ 10479 2018
+ 10477 10480
= 10475 10481
imp 10482 95
imp 10474 10483
imp 10484 95
+ 10472 20
+ 10467 128
= 10486 10487
+ 10480 0
= 10489 270
imp 10490 95
imp 10488 10491
imp 10492 95
+ 10477 8
= 10219 10494
imp 10495 95
imp 10215 10496
imp 10497 95
imp 10493 10498
imp 10485 10499
all 10500
all 10501
all 10502
all 10503
* 2658 57
* 2664 1
+ 10505 10506
+ 10507 2018
+ 10240 10508
* 2664 57
* 2658 1
+ 10510 10511
+ 10512 2018
+ 10245 10513
= 10509 10514
+ 10242 10238
+ 2787 10516
+ 10517 2018
+ 10518 143
+ 2782 10516
+ 10520 2018
+ 10521 268
= 10519 10522
imp 10523 95
imp 10515 10524
imp 10525 95
+ 10513 20
+ 10508 128
= 10527 10528
imp 10529 272
imp 10530 95
+ 10518 0
+ 10521 8
= 10532 10533
imp 10534 95
imp 10247 10535
imp 10536 95
imp 10531 10537
imp 10526 10538
all 10539
all 10540
all 10541
all 10542
all 10543
+ 10264 265
* 1 3034
* 57 3030
+ 10546 10547
+ 10548 2018
* 3034 57
* 3030 1
+ 10550 10551
+ 10552 2018
+ 10549 10553
= 10545 10554
+ 10546 10262
+ 2787 10556
+ 10557 2018
+ 10558 143
+ 2782 10556
+ 10560 2018
+ 10561 268
= 10559 10562
imp 10563 95
imp 10555 10564
imp 10565 95
+ 10553 20
= 10567 266
imp 10568 272
imp 10569 95
+ 10549 128
= 10265 10571
+ 10558 0
+ 10561 8
= 10573 10574
imp 10575 95
imp 10572 10576
imp 10577 95
imp 10570 10578
imp 10566 10579
all 10580
all 10581
all 10582
all 10583
all 10584
all 10585
* 57 2596
* 1 2589
+ 10587 10588
+ 10589 2018
+ 10590 265
* 1 2596
* 57 2589
+ 10592 10593
+ 10594 2018
+ 10595 263
= 10591 10596
+ 10592 10588
+ 2787 10598
+ 10599 2018
+ 10600 143
+ 2782 10598
+ 10602 2018
+ 10603 268
= 10601 10604
imp 10605 95
imp 10597 10606
imp 10607 95
+ 10590 20
+ 10595 128
= 10609 10610
+ 10600 0
+ 10603 8
= 10612 10613
imp 10614 95
imp 10611 10615
imp 10616 95
imp 274 10617
imp 10608 10618
all 10619
all 10620
all 10621
all 10622
all 10623
all 10624
all 10625
* 57 2976
* 1 2970
+ 10627 10628
+ 10629 2018
+ 10630 265
* 1 2976
* 57 2970
+ 10632 10633
+ 10634 2018
+ 10635 263
= 10631 10636
+ 10632 10628
+ 2787 10638
+ 10639 2018
+ 10640 143
= 10641 1945
imp 10642 95
imp 10637 10643
imp 10644 95
+ 10630 20
+ 10635 128
= 10646 10647
+ 10640 0
= 10649 1954
imp 10650 95
imp 10648 10651
imp 10652 95
imp 274 10653
imp 10645 10654
all 10655
all 10656
all 10657
all 10658
all 10659
all 10660
all 10661
all 10662
* 57 3292
* 1 3288
+ 10664 10665
+ 10666 2018
+ 10667 265
* 1 3292
* 57 3288
+ 10669 10670
+ 10671 2018
+ 10672 263
= 10668 10673
imp 10674 1947
imp 10675 95
+ 10667 20
+ 10672 128
= 10677 10678
imp 10679 1956
imp 10680 95
imp 274 10681
imp 10676 10682
all 10683
all 10684
all 10685
all 10686
all 10687
all 10688
all 10689
all 10690
all 10691
* 57 3519
* 1 3515
+ 10693 10694
+ 10695 2018
+ 10696 265
= 10697 1942
imp 10698 1947
imp 10699 95
+ 10696 20
= 10701 1951
imp 10702 1956
imp 10703 95
imp 274 10704
imp 10700 10705
all 10706
all 10707
all 10708
all 10709
all 10710
all 10711
all 10712
all 10713
all 10714
all 10715
spec 1971 2778 2377
spec 10716 2769 10717
spec 10692 2789 10718
spec 10663 2785 10719
spec 10626 10291 10720
spec 10586 10296 10721
spec 10544 10303 10722
spec 10504 10307 10723
spec 10463 2762 10724
spec 10426 2766 10725
spec 10390 1 10726
spec 10355 1 10727
+ 2017 51
+ 10324 10729
+ 3121 10730
+ 51 2017
+ 10329 10732
+ 3115 10733
= 10731 10734
+ 58 2017
+ 10333 10736
+ 10737 10729
+ 3131 10738
+ 10300 51
+ 10337 10740
+ 10741 10732
+ 3127 10742
= 10739 10743
imp 10744 95
imp 10735 10745
imp 10746 95
+ 10358 2075
+ 3347 10748
+ 10363 2063
+ 3341 10750
= 10749 10751
+ 10367 2314
+ 10753 2075
+ 3355 10754
+ 10371 2310
+ 10756 2063
+ 3352 10757
= 10755 10758
imp 10759 95
imp 10752 10760
imp 10761 95
all 10762
+ 2304 10392
+ 10764 2075
+ 3574 10765
+ 10396 1926
+ 10767 2063
+ 3569 10768
= 10766 10769
+ 1926 10392
+ 10771 2314
+ 10772 2075
+ 3582 10773
+ 10392 1926
+ 10775 2310
+ 10776 2063
+ 3579 10777
= 10774 10778
imp 10779 95
imp 10770 10780
imp 10781 95
all 10782
all 10783
+ 2143 2306
+ 2145 2302
= 10785 10786
+ 2150 2316
+ 2153 2312
= 10788 10789
imp 10790 95
imp 10787 10791
imp 10792 95
all 10793
all 10794
all 10795
+ 375 54
+ 565 10797
+ 2062 1916
+ 2305 10799
+ 10798 10800
+ 558 372
+ 557 10802
+ 51 1923
+ 2301 10804
+ 10803 10805
= 10801 10806
+ 567 1316
+ 10808 10797
+ 1926 486
+ 10810 2314
+ 10811 10799
+ 10809 10812
+ 559 1314
+ 10814 10802
+ 1919 2190
+ 10816 2310
+ 10817 10804
+ 10815 10818
= 10813 10819
imp 10820 95
imp 10807 10821
imp 10822 95
all 10823
all 10824
all 10825
all 10826
+ 565 377
+ 2305 1917
+ 10828 10829
+ 557 373
+ 2301 1924
+ 10831 10832
= 10830 10833
+ 567 423
+ 10835 377
+ 2198 2314
+ 10837 1917
+ 10836 10838
+ 559 416
+ 10840 373
+ 2191 2310
+ 10842 1924
+ 10841 10843
= 10839 10844
imp 10845 95
imp 10834 10846
imp 10847 95
all 10848
all 10849
all 10850
all 10851
all 10852
+ 563 388
+ 10854 377
+ 2304 2259
+ 10856 1917
+ 10855 10857
+ 391 556
+ 10859 373
+ 2300 2264
+ 10861 1924
+ 10860 10862
= 10858 10863
+ 566 2269
+ 10865 423
+ 10866 377
+ 58 2274
+ 2198 10868
+ 10869 1917
+ 10867 10870
+ 1849 61
+ 10872 416
+ 10873 373
+ 2309 2283
+ 2191 10875
+ 10876 1924
+ 10874 10877
= 10871 10878
imp 10879 95
imp 10864 10880
imp 10881 95
all 10882
all 10883
all 10884
all 10885
all 10886
all 10887
spec 2298 57 2377
spec 10888 1 10889
spec 10853 1 10890
spec 10827 1 10891
spec 10796 2762 10892
spec 10784 2766 10893
spec 10763 1 10894
spec 10747 1 10895
mp 10321 10728 10896
+ 10733 2354
+ 10730 2346
= 10898 10899
+ 10742 0
+ 10738 1
= 10901 10902
imp 10903 95
imp 10900 10904
imp 10905 95
+ 10750 2773
+ 10748 2758
= 10907 10908
+ 10757 0
+ 10754 8
= 10910 10911
imp 10912 95
imp 10909 10913
imp 10914 95
all 10915
+ 10768 20
+ 10765 2202
= 10917 10918
+ 10777 0
+ 10773 8
= 10920 10921
imp 10922 95
imp 10919 10923
imp 10924 95
all 10925
all 10926
spec 2324 2762 2377
spec 10927 2766 10928
spec 10916 1 10929
spec 10906 1 10930
mp 10312 10897 10931
mp 10101 10287 10932
mp 9805 10092 10933
mp 2794 9796 10934
intro 10935
mp 2797 9732 10936
intro 10937
mp 2800 9667 10938
intro 10939
mp 2803 9603 10940
intro 10941
mp 2806 9602 10942
intro 10943
mp 2809 9409 10944
intro 10945
mp 2812 9379 10946
intro 10947
mp 2815 9343 10948
intro 10949
mp 2818 9308 10950
intro 10951
mp 2821 9291 10952
mp 2389 10953 2377
mp 95 2377 10954
intro 10955
gen 10956
mp 2391 2425 10957
intro 10958
dne 10959
intro 10960
intro 10961
intro 10962
intro 10963
intro 10964
intro 10965
intro 10966
intro 10967
intro 10968
gen 10969
gen 10970
gen 10971
gen 10972
gen 10973
gen 10974
intro 10975
mp 2376 2380 10976
intro 10977
* 143 57
+ 10979 1919
+ 10980 2381
+ 10981 128
= 10982 0
+ 2300 2055
+ 10984 2385
+ 10985 143
= 0 10986
+ 0 143
= 10986 10988
= 10985 0
add0 20
law 10991
+ 20 2075
+ 128 2385
= 10994 129
= 2385 0
add0 1
law 10997
+ 1 51
+ 1 2062
= 11000 5
mul0 0
law 11002
refl 10999
law 11004
subst 11001 51 1 11003 11005
+ 0 2062
= 2385 11007
mul0 8
law 11009
refl 2075
law 11011
subst 11008 2062 1 11010 11012
subst 10996 10999 1192 11006 11013
subst 10996 1192 1 10998 11014
refl 10993
law 11016
subst 10995 2075 1 11015 11017
+ 0 2385
= 10985 11019
= 10984 0
+ 20 1919
+ 128 2055
= 11023 129
mul0 128
law 11025
refl 11022
law 11027
subst 11024 1919 1 11026 11028
+ 0 2055
= 10984 11030
spec 59 20 2377
refl 2305
law 11033
subst 11031 2304 20 11032 11034
subst 11021 11022 1292 11029 11035
subst 11021 1292 20 10992 11036
refl 2306
law 11038
subst 11020 2305 20 11037 11039
subst 10990 10993 1292 11018 11040
subst 10990 1292 20 10992 11041
refl 2307
law 11043
subst 10989 2306 20 11042 11044
subst 10987 2307 1204 11045 11044
= 144 10988
spec 18 128 2377
spec 11047 20 11048
= 10982 2233
= 10981 0
add0 128
law 11052
+ 128 2063
+ 143 2381
= 11055 144
= 2381 0
+ 1 1926
= 11058 5
refl 11000
law 11060
subst 11059 2062 1 11010 11061
+ 0 1926
= 2381 11063
refl 2063
law 11065
subst 11064 51 1 11003 11066
subst 11057 11000 1192 11062 11067
subst 11057 1192 1 10998 11068
refl 11054
law 11070
subst 11056 2063 1 11069 11071
+ 0 2381
= 10981 11073
= 10980 0
+ 128 1926
+ 143 1919
= 11077 144
mul0 20
law 11079
refl 11076
law 11081
subst 11078 1926 1 11080 11082
+ 0 1919
= 10980 11084
spec 59 128 2377
refl 2301
law 11087
subst 11085 2300 128 11086 11088
subst 11075 11076 1301 11083 11089
subst 11075 1301 128 11053 11090
refl 2302
law 11092
subst 11074 2301 128 11091 11093
subst 11051 11054 1301 11072 11094
subst 11051 1301 128 11053 11095
refl 2303
law 11097
subst 11050 2302 128 11096 11098
subst 10983 429 1204 11049 11099
subst 10983 1204 2307 11046 11100
mp 2308 2377 11101
+ 2304 2062
+ 3392 11103
+ 11104 2381
+ 11105 8
= 11106 0
+ 2309 1926
+ 3388 11108
+ 11109 2385
+ 11110 20
= 0 11111
= 11111 45
= 11110 0
add0 0
law 11115
+ 0 2075
+ 8 2385
= 11118 11
refl 11117
law 11120
subst 11119 2075 1 11015 11121
= 11110 11019
= 11109 0
spec 6 0 2377
+ 1 2314
+ 1 11108
= 11127 5
= 11108 0
+ 8 1926
= 11130 11
refl 11007
law 11132
subst 11131 2062 1 11010 11133
= 11108 11063
spec 59 0 2377
refl 2314
law 11137
subst 11135 58 0 11136 11138
subst 11129 11007 2 11134 11139
subst 11129 2 0 11116 11140
refl 11126
law 11142
subst 11128 2314 0 11141 11143
+ 0 11108
= 11109 11145
= 3388 0
+ 1 1919
+ 1 2055
= 11149 5
refl 11148
law 11151
subst 11150 1919 1 11026 11152
= 3388 11030
refl 2029
law 11155
subst 11154 1926 1 11080 11156
subst 11147 11148 1192 11153 11157
subst 11147 1192 1 10998 11158
refl 2315
law 11160
subst 11146 2029 1 11159 11161
subst 11124 11126 5 11144 11162
subst 11124 5 0 11125 11163
refl 2316
law 11165
subst 11123 2315 0 11164 11166
subst 11114 11117 2 11122 11167
subst 11114 2 0 11116 11168
refl 2317
law 11170
subst 11113 2316 0 11169 11171
subst 11112 2317 16 11172 11171
= 28 45
spec 18 8 2377
spec 11174 0 11175
= 11106 16
= 11105 0
add0 8
law 11179
+ 8 2063
+ 20 2381
= 11182 28
refl 11181
law 11184
subst 11183 2063 1 11069 11185
= 11105 11073
= 11104 0
spec 6 8 2377
+ 1 2310
+ 1 11103
= 11191 5
= 11103 0
+ 8 51
+ 20 2062
= 11195 28
refl 11194
law 11197
subst 11196 51 1 11003 11198
= 11103 11007
spec 59 8 2377
refl 2310
law 11202
subst 11200 2309 8 11201 11203
subst 11193 11194 1190 11199 11204
subst 11193 1190 8 11180 11205
refl 11190
law 11207
subst 11192 2310 8 11206 11208
+ 0 11103
= 11104 11210
= 3392 0
= 11148 5
refl 11058
law 11214
subst 11213 1926 1 11080 11215
= 3392 11084
refl 2024
law 11218
subst 11217 1919 1 11026 11219
subst 11212 11058 1192 11216 11220
subst 11212 1192 1 10998 11221
refl 2311
law 11223
subst 11211 2024 1 11222 11224
subst 11188 11190 9852 11209 11225
subst 11188 9852 8 11189 11226
refl 2312
law 11228
subst 11187 2311 8 11227 11229
subst 11178 11181 1190 11186 11230
subst 11178 1190 8 11180 11231
refl 2313
law 11233
subst 11177 2312 8 11232 11234
subst 11107 11 16 11176 11235
subst 11107 16 2317 11173 11236
mp 2318 11102 11237
intro 11238
gen 11239
gen 11240
gen 11241
gen 11242
mp 2325 10978 11243
intro 11244
* 933 143
+ 11246 387
+ 415 1849
+ 11247 11248
+ 2073 9736
+ 2264 1915
+ 11250 11251
+ 11249 11252
= 11253 0
+ 2259 2263
+ 2258 11255
+ 2264 11256
+ 1915 11257
+ 1923 11258
+ 1922 11259
+ 1916 11260
* 933 128
+ 513 11262
+ 388 371
+ 11263 11264
* 143 933
+ 11266 2263
+ 2274 2197
+ 11267 11268
+ 11265 11269
= 0 11270
= 11270 0
+ 1915 2260
+ 1916 11273
+ 2264 2263
+ 1923 11275
+ 1922 11276
+ 11274 11277
+ 2264 11250
+ 1915 11279
+ 2263 11266
+ 2197 11281
+ 2274 11282
+ 11280 11283
= 11284 0
+ 11273 11277
+ 1916 11286
+ 11279 11283
+ 1915 11288
+ 1915 0
= 11289 11290
= 11288 0
+ 1923 11257
+ 1922 11293
+ 1915 11294
+ 9736 11266
+ 2073 11296
+ 2263 11297
+ 2197 11298
+ 2274 11299
+ 2264 11300
= 11301 0
+ 1915 11293
+ 1922 11303
+ 2264 11299
+ 2274 11305
+ 2274 0
= 11306 11307
+ 2197 0
+ 2264 11309
+ 2264 0
+ 2197 11311
= 11310 11312
+ 2263 11
+ 2263 0
+ 8 11315
= 11314 11316
all 11317
spec 37 1915 2377
spec 11318 1923 11319
spec 11313 11257 11320
refl 11304
law 11322
subst 11308 11303 11259 11321 11323
+ 2264 11307
+ 2274 11311
= 11325 11326
spec 11318 1922 11319
spec 11327 11293 11328
subst 11302 11304 11260 11324 11329
+ 2260 11277
+ 1915 11331
+ 11250 11283
+ 2264 11333
= 11334 11311
= 11333 0
+ 2264 11255
+ 1923 11337
+ 1922 11338
+ 2258 11339
+ 2263 11296
+ 2197 11341
+ 2274 11342
+ 2073 11343
= 11344 0
+ 2258 11338
+ 1922 11346
+ 2073 11342
+ 2274 11348
= 11349 11307
= 11348 0
+ 2258 11337
+ 1923 11352
+ 2073 11341
+ 2197 11354
= 11355 11309
+ 2073 11315
+ 2073 0
+ 2263 11358
= 11357 11359
+ 9671 11
+ 9671 0
+ 8 11362
= 11361 11363
all 11364
spec 37 2258 2377
spec 11365 2264 11366
spec 11360 11255 11367
refl 11353
law 11369
subst 11356 11352 11257 11368 11370
+ 2073 11309
+ 2197 11358
= 11372 11373
spec 11365 1923 11366
spec 11374 11337 11375
subst 11351 11353 11293 11371 11376
refl 11347
law 11378
subst 11350 11346 11293 11377 11379
+ 2073 11307
+ 2274 11358
= 11381 11382
spec 11365 1922 11366
spec 11383 11338 11384
subst 11345 11347 11294 11380 11385
+ 2259 11277
+ 2258 11387
+ 9736 11283
+ 2073 11389
= 11390 11358
= 11389 0
+ 2259 11276
+ 1922 11393
+ 9736 11282
+ 2274 11395
= 11396 11307
= 11395 0
+ 2259 11275
+ 1923 11399
+ 9736 11281
+ 2197 11401
= 11402 11309
+ 9736 11315
+ 9736 0
+ 2263 11405
= 11404 11406
* 268 933
+ 11408 11
+ 11408 0
+ 8 11410
= 11409 11411
all 11412
spec 37 2259 2377
spec 11413 2264 11414
spec 11407 2263 11415
refl 11400
law 11417
subst 11403 11399 11337 11416 11418
+ 9736 11309
+ 2197 11405
= 11420 11421
spec 11413 1923 11414
spec 11422 11275 11423
subst 11398 11400 11338 11419 11424
refl 11394
law 11426
subst 11397 11393 11338 11425 11427
+ 9736 11307
+ 2274 11405
= 11429 11430
spec 11413 1922 11414
spec 11431 11276 11432
subst 11392 11394 11339 11428 11433
refl 11388
law 11435
subst 11391 11387 11339 11434 11436
+ 11250 0
+ 2073 11405
= 11438 11439
+ 9671 8
+ 11441 0
= 11442 11361
all 11443
spec 26 2258 2377
spec 11444 2259 11445
spec 11440 11277 11446
subst 11336 11388 11340 11437 11447
subst 11336 11340 11294 11386 11448
refl 11332
law 11450
subst 11335 11331 11294 11449 11451
+ 11279 0
+ 2264 11438
= 11453 11454
+ 2263 8
+ 11456 0
= 11457 11314
all 11458
spec 26 1915 2377
spec 11459 2260 11460
spec 11455 11277 11461
subst 11292 11332 11295 11452 11462
subst 11292 11295 11260 11330 11463
refl 11287
law 11465
subst 11291 11286 11260 11464 11466
+ 11280 0
+ 1915 11453
= 11468 11469
+ 2264 8
+ 11471 0
+ 2264 11
= 11472 11473
all 11474
spec 26 1916 2377
spec 11475 11273 11476
spec 11470 11277 11477
subst 11285 11287 11261 11467 11478
+ 11274 2266
+ 11280 11269
= 11481 11468
= 11269 0
+ 11275 1924
+ 11281 11268
= 11485 0
+ 1923 2263
+ 1922 11487
+ 2264 11488
+ 2197 11266
+ 2274 11490
+ 2263 11491
= 11492 0
+ 2264 11487
+ 1922 11494
+ 2263 11490
+ 2274 11496
= 11497 11307
+ 2263 11309
+ 2197 11315
= 11499 11500
+ 11266 11
+ 11266 0
+ 8 11503
= 11502 11504
all 11505
spec 37 2264 2377
spec 11506 1923 11507
spec 11501 2263 11508
refl 11495
law 11510
subst 11498 11494 11276 11509 11511
+ 2263 11307
+ 2274 11315
= 11513 11514
spec 11506 1922 11507
spec 11515 11487 11516
subst 11493 11495 11277 11512 11517
+ 2263 1924
+ 2264 11519
+ 11266 11268
+ 2263 11521
= 11522 11315
= 11521 0
+ 2263 1923
+ 1922 11525
+ 11266 2197
+ 2274 11527
= 11528 11307
+ 0 11266
= 11503 11530
spec 18 2263 2377
spec 11531 1923 11532
refl 11526
law 11534
subst 11529 11525 11487 11533 11535
+ 11266 11307
+ 2274 11503
= 11537 11538
* 268 943
+ 11540 11
+ 11540 0
+ 8 11542
= 11541 11543
all 11544
spec 37 2263 2377
spec 11545 1922 11546
spec 11539 1923 11547
subst 11524 11526 11488 11536 11548
refl 11520
law 11550
subst 11523 11519 11488 11549 11551
+ 11281 0
+ 2263 11503
= 11553 11554
+ 11266 8
+ 11556 0
= 11557 11502
all 11558
spec 26 2264 2377
spec 11559 2263 11560
spec 11555 1924 11561
subst 11486 11520 11489 11552 11562
subst 11486 11489 11277 11518 11563
+ 0 11268
= 11269 11565
spec 11531 2264 11532
refl 2266
law 11568
subst 11566 2265 11275 11567 11569
subst 11483 11484 11277 11564 11570
refl 11480
law 11572
subst 11482 2266 11277 11571 11573
+ 0 11269
= 11270 11575
= 11265 0
+ 1916 1915
+ 2260 11578
+ 1915 2264
+ 11250 11580
= 11581 0
+ 1915 2259
+ 1916 11583
+ 2258 11584
+ 2264 9736
+ 1915 11586
+ 2073 11587
= 11588 0
+ 2258 11583
+ 1916 11590
+ 2073 11586
+ 1915 11592
= 11593 11290
+ 2073 11311
+ 2264 11358
= 11595 11596
spec 11365 1915 11366
spec 11597 2259 11598
refl 11591
law 11600
subst 11594 11590 11273 11599 11601
+ 2073 11290
+ 1915 11358
= 11603 11604
spec 11365 1916 11366
spec 11605 11583 11606
subst 11589 11591 11274 11602 11607
+ 2259 11578
+ 2258 11609
+ 9736 11580
+ 2073 11611
= 11612 11358
= 11611 0
+ 2259 1915
+ 1916 11615
+ 9736 2264
+ 1915 11617
= 11618 11290
+ 0 9736
= 11405 11620
spec 18 2259 2377
spec 11621 1915 11622
refl 11616
law 11624
subst 11619 11615 11583 11623 11625
+ 9736 11290
+ 1915 11405
= 11627 11628
spec 11413 1916 11414
spec 11629 1915 11630
subst 11614 11616 11584 11626 11631
refl 11610
law 11633
subst 11613 11609 11584 11632 11634
spec 11440 11578 11446
subst 11582 11610 11585 11635 11636
subst 11582 11585 11274 11608 11637
+ 2260 373
+ 11250 11264
= 11640 11438
= 11264 0
+ 0 2264
= 11311 11643
spec 18 1915 2377
spec 11644 1916 11645
+ 1915 372
+ 2264 371
= 11648 11311
= 376 1922
spec 72 143 2377
spec 11650 0 11651
refl 11647
law 11653
subst 11649 372 1916 11652 11654
+ 0 371
= 11264 11656
= 2269 2283
spec 72 268 2377
spec 11658 8 11659
refl 373
law 11661
subst 11657 371 1915 11660 11662
subst 11642 11647 1917 11655 11663
subst 11642 1917 11578 11646 11664
refl 11639
law 11666
subst 11641 373 11578 11665 11667
+ 0 11264
= 11265 11669
= 11263 0
+ 2259 2258
spec 11621 2258 11622
+ 2259 392
+ 9736 11262
= 11675 11405
= 1821 2089
spec 72 263 2377
spec 11677 20 11678
refl 11674
law 11680
subst 11676 392 2258 11679 11681
+ 0 11262
= 11263 11683
= 1244 2273
spec 72 265 2377
spec 11685 128 11686
refl 393
law 11688
subst 11684 391 2259 11687 11689
subst 11671 11674 11672 11682 11690
subst 11671 11672 2260 11673 11691
refl 394
law 11693
subst 11670 393 2260 11692 11694
subst 11577 11639 11579 11668 11695
subst 11577 11579 11274 11638 11696
refl 2267
law 11698
subst 11576 394 11274 11697 11699
subst 11272 11480 11278 11574 11700
subst 11272 11278 11261 11479 11701
subst 11271 2267 11261 11702 11699
+ 11277 11274
+ 11283 11280
= 11705 0
+ 1916 11259
+ 1922 11707
+ 2274 11290
+ 1915 11307
= 11709 11710
+ 2258 11
+ 2258 0
+ 8 11713
= 11712 11714
all 11715
spec 37 1922 2377
spec 11716 1916 11717
spec 11711 11259 11718
+ 11276 11274
+ 1922 11720
+ 11282 11280
+ 2274 11722
= 11723 11307
= 11722 0
+ 1916 11258
+ 1923 11726
+ 2197 11290
+ 1915 11309
= 11728 11729
+ 2259 11
+ 2259 0
+ 8 11732
= 11731 11733
all 11734
spec 37 1923 2377
spec 11735 1916 11736
spec 11730 11258 11737
+ 11275 11274
+ 1923 11739
+ 11281 11280
+ 2197 11741
= 11742 11309
= 11741 0
+ 1915 11256
+ 1916 11745
+ 2264 11746
+ 2264 11297
+ 1915 11748
+ 2263 11749
= 11750 0
+ 2264 11745
+ 1916 11752
+ 2263 11748
+ 1915 11754
= 11755 11290
+ 2263 11311
+ 2264 11315
= 11757 11758
spec 11506 1915 11507
spec 11759 11256 11760
refl 11753
law 11762
subst 11756 11752 11258 11761 11763
+ 2263 11290
+ 1915 11315
= 11765 11766
spec 11506 1916 11507
spec 11767 11745 11768
subst 11751 11753 11726 11764 11769
+ 2263 11274
+ 2264 11771
+ 11266 11280
+ 2263 11773
= 11774 11315
= 11773 0
+ 2263 11273
+ 1916 11777
+ 11266 11279
+ 1915 11779
= 11780 11290
= 11779 0
+ 2263 2260
+ 1915 11783
+ 11266 11250
+ 2264 11785
= 11786 11311
= 11785 0
+ 2263 2259
+ 2258 11789
+ 11266 9736
+ 2073 11791
= 11792 11358
spec 11531 2259 11532
refl 11790
law 11795
subst 11793 11789 11255 11794 11796
+ 11266 11358
+ 2073 11503
= 11798 11799
spec 11545 2258 11546
spec 11800 2259 11801
subst 11788 11790 11256 11797 11802
refl 11784
law 11804
subst 11787 11783 11256 11803 11805
+ 11266 11311
+ 2264 11503
= 11807 11808
spec 11545 1915 11546
spec 11809 2260 11810
subst 11782 11784 11745 11806 11811
refl 11778
law 11813
subst 11781 11777 11745 11812 11814
+ 11266 11290
+ 1915 11503
= 11816 11817
spec 11545 1916 11546
spec 11818 11273 11819
subst 11776 11778 11746 11815 11820
refl 11772
law 11822
subst 11775 11771 11746 11821 11823
spec 11555 11274 11561
subst 11744 11772 11747 11824 11825
subst 11744 11747 11726 11770 11826
refl 11740
law 11828
subst 11743 11739 11726 11827 11829
+ 11282 0
+ 2197 11553
= 11831 11832
+ 2259 8
+ 11834 0
= 11835 11731
all 11836
spec 26 1923 2377
spec 11837 11275 11838
spec 11833 11274 11839
subst 11725 11740 11727 11830 11840
subst 11725 11727 11707 11738 11841
refl 11721
law 11843
subst 11724 11720 11707 11842 11844
+ 11283 0
+ 2274 11831
= 11846 11847
+ 2258 8
+ 11849 0
= 11850 11712
all 11851
spec 26 1922 2377
spec 11852 11276 11853
spec 11848 11274 11854
subst 11706 11721 11708 11845 11855
subst 11706 11708 11261 11719 11856
+ 11277 2261
+ 11283 11252
= 11859 11846
= 11252 0
= 11252 11438
refl 2261
law 11863
subst 11862 1917 11578 11646 11864
subst 11861 11579 11274 11638 11865
refl 11858
law 11867
subst 11860 2261 11274 11866 11868
+ 0 11252
= 11253 11870
= 11249 0
+ 11275 377
+ 11281 11248
= 11874 11553
= 11248 0
+ 1923 1922
+ 0 2197
= 11309 11878
spec 18 1923 2377
spec 11879 1922 11880
+ 1923 376
+ 2197 1849
= 11883 11309
spec 11658 0 11659
refl 11882
law 11886
subst 11884 376 1922 11885 11887
+ 0 1849
= 11248 11889
spec 11650 8 11651
refl 377
law 11892
subst 11890 375 1923 11891 11893
subst 11876 11882 11877 11888 11894
subst 11876 11877 1924 11881 11895
refl 11873
law 11897
subst 11875 377 1924 11896 11898
+ 0 11248
= 11249 11900
= 11247 0
+ 2263 388
+ 11266 387
= 11904 11503
spec 11685 20 11686
refl 11903
law 11907
subst 11905 388 2264 11906 11908
+ 0 387
= 11247 11910
spec 11677 128 11678
refl 389
law 11913
subst 11911 387 2263 11912 11914
subst 11902 11903 2265 11909 11915
subst 11902 2265 11275 11567 11916
refl 390
law 11918
subst 11901 389 11275 11917 11919
subst 11872 11873 11484 11899 11920
subst 11872 11484 11277 11564 11921
refl 2262
law 11923
subst 11871 390 11277 11922 11924
subst 11254 11858 11704 11869 11925
subst 11254 11704 11261 11857 11926
subst 11254 11261 2267 11703 11927
mp 2268 2377 11928
+ 1819 1242
+ 522 422
+ 11930 11931
+ 11932 11248
+ 2259 420
+ 2102 2258
+ 11934 11935
+ 11936 11251
+ 11933 11937
= 11938 0
+ 486 2189
+ 2197 11940
+ 2190 11941
+ 2282 11942
+ 2274 11943
+ 1915 11944
+ 1923 11945
+ 2273 11946
+ 2283 11947
+ 1922 11948
+ 1916 11949
* 933 8
+ 392 11951
+ 406 391
+ 11952 11953
+ 11954 11264
* 143 265
+ 11956 2189
+ 2060 2282
+ 11957 11958
+ 11959 11268
+ 11955 11960
= 0 11961
= 11961 0
+ 2274 2198
+ 1915 11964
+ 2273 11965
+ 1916 11966
+ 2190 2189
+ 2282 11968
+ 1923 11969
+ 2283 11970
+ 1922 11971
+ 11967 11972
+ 2258 11934
+ 2264 11974
+ 2102 11975
+ 1915 11976
+ 2189 11956
+ 2060 11978
+ 2197 11979
+ 2282 11980
+ 2274 11981
+ 11977 11982
= 11983 0
+ 11966 11972
+ 1916 11985
+ 11976 11982
+ 1915 11987
= 11988 11290
= 11987 0
+ 2283 11946
+ 1922 11991
+ 2273 11992
+ 420 11956
+ 2259 11994
+ 2189 11995
+ 2060 11996
+ 2258 11997
+ 2264 11998
+ 2197 11999
+ 2282 12000
+ 2274 12001
+ 2102 12002
= 12003 0
+ 2273 11991
+ 1922 12005
+ 2102 12001
+ 2274 12007
= 12008 11307
+ 2282 0
+ 2102 12010
+ 2102 0
+ 2282 12012
= 12011 12013
+ 2072 11
+ 2072 0
+ 8 12016
= 12015 12017
all 12018
spec 37 2273 2377
spec 12019 2283 12020
spec 12014 11946 12021
refl 12006
law 12023
subst 12009 12005 11948 12022 12024
+ 2102 11307
+ 2274 12012
= 12026 12027
spec 12019 1922 12020
spec 12028 11991 12029
subst 12004 12006 11949 12025 12030
+ 11965 11972
+ 2273 12032
+ 11975 11982
+ 2102 12034
= 12035 12012
= 12034 0
+ 1923 11944
+ 2283 12038
+ 1922 12039
+ 1915 12040
+ 2197 11998
+ 2282 12042
+ 2274 12043
+ 2264 12044
= 12045 0
+ 1915 12039
+ 1922 12047
+ 2264 12043
+ 2274 12049
= 12050 11307
= 12049 0
+ 1915 12038
+ 2283 12053
+ 2264 12042
+ 2282 12055
= 12056 12010
spec 11313 11944 11320
refl 12054
law 12059
subst 12057 12053 11946 12058 12060
+ 2264 12010
+ 2282 11311
= 12062 12063
spec 11318 2283 11319
spec 12064 12038 12065
subst 12052 12054 11991 12061 12066
refl 12048
law 12068
subst 12051 12047 11991 12067 12069
spec 11327 12039 11328
subst 12046 12048 11992 12070 12071
+ 11964 11972
+ 1915 12073
+ 11974 11982
+ 2264 12075
= 12076 11311
= 12075 0
+ 1923 11943
+ 2283 12079
+ 1922 12080
+ 2274 12081
+ 2197 11997
+ 2282 12083
+ 2274 12084
+ 2258 12085
= 12086 0
+ 2274 12080
+ 1922 12088
+ 2258 12084
+ 2274 12090
= 12091 11307
= 12090 0
+ 2274 12079
+ 2283 12094
+ 2258 12083
+ 2282 12096
= 12097 12010
+ 2258 11309
+ 2197 11713
= 12099 12100
+ 2073 11
+ 8 11358
= 12102 12103
all 12104
spec 37 2274 2377
spec 12105 1923 12106
spec 12101 11943 12107
refl 12095
law 12109
subst 12098 12094 12038 12108 12110
+ 2258 12010
+ 2282 11713
= 12112 12113
spec 12105 2283 12106
spec 12114 12079 12115
subst 12093 12095 12039 12111 12116
refl 12089
law 12118
subst 12092 12088 12039 12117 12119
+ 2258 11307
+ 2274 11713
= 12121 12122
spec 12105 1922 12106
spec 12123 12080 12124
subst 12087 12089 12040 12120 12125
+ 2198 11972
+ 2274 12127
+ 11934 11982
+ 2258 12129
= 12130 11713
= 12129 0
+ 2190 11940
+ 2282 12133
+ 1923 12134
+ 2283 12135
+ 1922 12136
+ 2197 12137
+ 2189 11994
+ 2060 12139
+ 2197 12140
+ 2282 12141
+ 2274 12142
+ 2259 12143
= 12144 0
+ 2197 12136
+ 1922 12146
+ 2259 12142
+ 2274 12148
= 12149 11307
= 12148 0
+ 2197 12135
+ 2283 12152
+ 2259 12141
+ 2282 12154
= 12155 12010
= 12154 0
+ 2197 12134
+ 1923 12158
+ 2259 12140
+ 2197 12160
= 12161 11309
= 12160 0
+ 2197 12133
+ 2282 12164
+ 2259 12139
+ 2060 12166
+ 2060 0
= 12167 12168
+ 2189 0
+ 2259 12170
+ 2189 11732
= 12171 12172
+ 9736 11
+ 8 11405
= 12174 12175
all 12176
spec 37 2197 2377
spec 12177 2190 12178
spec 12173 11940 12179
refl 12165
law 12181
subst 12169 12164 11942 12180 12182
+ 2259 12168
+ 2060 11732
= 12184 12185
spec 12177 2282 12178
spec 12186 12133 12187
subst 12163 12165 11943 12183 12188
refl 12159
law 12190
subst 12162 12158 11943 12189 12191
+ 2259 11309
+ 2197 11732
= 12193 12194
spec 12177 1923 12178
spec 12195 12134 12196
subst 12157 12159 12079 12192 12197
refl 12153
law 12199
subst 12156 12152 12079 12198 12200
+ 2259 12010
+ 2282 11732
= 12202 12203
spec 12177 2283 12178
spec 12204 12135 12205
subst 12151 12153 12080 12201 12206
refl 12147
law 12208
subst 12150 12146 12080 12207 12209
+ 2259 11307
+ 2274 11732
= 12211 12212
spec 12177 1922 12178
spec 12213 12136 12214
subst 12145 12147 12081 12210 12215
+ 486 11972
+ 2197 12217
+ 420 11982
+ 2259 12219
= 12220 11732
= 12219 0
+ 486 11971
+ 1922 12223
+ 420 11981
+ 2274 12225
= 12226 11307
= 12225 0
+ 486 11970
+ 2283 12229
+ 420 11980
+ 2282 12231
= 12232 12010
= 12231 0
+ 486 11969
+ 1923 12235
+ 420 11979
+ 2197 12237
= 12238 11309
= 12237 0
+ 486 11968
+ 2282 12241
+ 420 11978
+ 2060 12243
= 12244 12168
+ 420 12170
+ 420 0
+ 2189 12247
= 12246 12248
+ 2697 11
+ 2697 0
+ 8 12251
= 12250 12252
all 12253
spec 37 486 2377
spec 12254 2190 12255
spec 12249 2189 12256
refl 12242
law 12258
subst 12245 12241 12133 12257 12259
+ 420 12168
+ 2060 12247
= 12261 12262
spec 12254 2282 12255
spec 12263 11968 12264
subst 12240 12242 12134 12260 12265
refl 12236
law 12267
subst 12239 12235 12134 12266 12268
+ 420 11309
+ 2197 12247
= 12270 12271
spec 12254 1923 12255
spec 12272 11969 12273
subst 12234 12236 12135 12269 12274
refl 12230
law 12276
subst 12233 12229 12135 12275 12277
+ 420 12010
+ 2282 12247
= 12279 12280
spec 12254 2283 12255
spec 12281 11970 12282
subst 12228 12230 12136 12278 12283
refl 12224
law 12285
subst 12227 12223 12136 12284 12286
+ 420 11307
+ 2274 12247
= 12288 12289
spec 12254 1922 12255
spec 12290 11971 12291
subst 12222 12224 12137 12287 12292
refl 12218
law 12294
subst 12221 12217 12137 12293 12295
+ 11934 0
+ 2259 12247
= 12297 12298
+ 9736 8
+ 12300 0
= 12301 12174
all 12302
spec 26 2197 2377
spec 12303 486 12304
spec 12299 11972 12305
subst 12132 12218 12138 12296 12306
subst 12132 12138 12081 12216 12307
refl 12128
law 12309
subst 12131 12127 12081 12308 12310
+ 11974 0
+ 2258 12297
= 12312 12313
+ 2073 8
+ 12315 0
= 12316 12102
all 12317
spec 26 2274 2377
spec 12318 2198 12319
spec 12314 11972 12320
subst 12078 12128 12082 12311 12321
subst 12078 12082 12040 12126 12322
refl 12074
law 12324
subst 12077 12073 12040 12323 12325
+ 11975 0
+ 2264 12312
= 12327 12328
spec 11459 11964 11460
spec 12329 11972 12330
subst 12037 12074 12041 12326 12331
subst 12037 12041 11992 12072 12332
refl 12033
law 12334
subst 12036 12032 11992 12333 12335
+ 11976 0
+ 2102 12327
= 12337 12338
+ 2072 8
+ 12340 0
= 12341 12015
all 12342
spec 26 2273 2377
spec 12343 11965 12344
spec 12339 11972 12345
subst 11990 12033 11993 12336 12346
subst 11990 11993 11949 12031 12347
refl 11986
law 12349
subst 11989 11985 11949 12348 12350
+ 11977 0
+ 1915 12337
= 12352 12353
spec 11475 11966 11476
spec 12354 11972 12355
subst 11984 11986 11950 12351 12356
+ 11967 2286
+ 11977 11960
= 12359 12352
= 11960 0
+ 2283 11969
+ 12362 1924
+ 2282 11979
+ 12364 11268
= 12365 0
+ 1922 11970
+ 2283 12367
+ 2282 11307
+ 2274 12010
= 12369 12370
+ 2060 11
+ 8 12168
= 12372 12373
all 12374
spec 37 2283 2377
spec 12375 1922 12376
spec 12371 11970 12377
+ 11969 1924
+ 2283 12379
+ 11979 11268
+ 2282 12381
= 12382 12010
= 12381 0
+ 1923 11968
+ 1922 12385
+ 2282 12386
+ 2197 11978
+ 2274 12388
+ 2060 12389
= 12390 0
+ 2282 12385
+ 1922 12392
+ 2060 12388
+ 2274 12394
= 12395 11307
+ 2060 11309
+ 2197 12168
= 12397 12398
+ 2059 11
+ 2059 0
+ 8 12401
= 12400 12402
all 12403
spec 37 2282 2377
spec 12404 1923 12405
spec 12399 11968 12406
refl 12393
law 12408
subst 12396 12392 11970 12407 12409
+ 2060 11307
+ 2274 12168
= 12411 12412
spec 12404 1922 12405
spec 12413 12385 12414
subst 12391 12393 12367 12410 12415
+ 11968 1924
+ 2282 12417
+ 11978 11268
+ 2060 12419
= 12420 12168
= 12419 0
+ 1923 2189
+ 1922 12423
+ 2190 12424
+ 2197 11956
+ 2274 12426
+ 2189 12427
= 12428 0
+ 2190 12423
+ 1922 12430
+ 2189 12426
+ 2274 12432
= 12433 11307
+ 2189 11309
+ 2197 12170
= 12435 12436
+ 11956 11
+ 11956 0
+ 8 12439
= 12438 12440
all 12441
spec 37 2190 2377
spec 12442 1923 12443
spec 12437 2189 12444
refl 12431
law 12446
subst 12434 12430 12385 12445 12447
+ 2189 11307
+ 2274 12170
= 12449 12450
spec 12442 1922 12443
spec 12451 12423 12452
subst 12429 12431 12386 12448 12453
+ 2189 1924
+ 2190 12455
+ 11956 11268
+ 2189 12457
= 12458 12170
= 12457 0
+ 2189 1923
+ 1922 12461
+ 11956 2197
+ 2274 12463
= 12464 11307
+ 0 11956
= 12439 12466
spec 18 2189 2377
spec 12467 1923 12468
refl 12462
law 12470
subst 12465 12461 12423 12469 12471
+ 11956 11307
+ 2274 12439
= 12473 12474
* 268 263
+ 12476 11
+ 12476 0
+ 8 12478
= 12477 12479
all 12480
spec 37 2189 2377
spec 12481 1922 12482
spec 12475 1923 12483
subst 12460 12462 12424 12472 12484
refl 12456
law 12486
subst 12459 12455 12424 12485 12487
+ 11978 0
+ 2189 12439
= 12489 12490
+ 11956 8
+ 12492 0
= 12493 12438
all 12494
spec 26 2190 2377
spec 12495 2189 12496
spec 12491 1924 12497
subst 12422 12456 12425 12488 12498
subst 12422 12425 12386 12454 12499
refl 12418
law 12501
subst 12421 12417 12386 12500 12502
+ 11979 0
+ 2060 12489
= 12504 12505
+ 2059 8
+ 12507 0
= 12508 12400
all 12509
spec 26 2282 2377
spec 12510 11968 12511
spec 12506 1924 12512
subst 12384 12418 12387 12503 12513
subst 12384 12387 12367 12416 12514
refl 12380
law 12516
subst 12383 12379 12367 12515 12517
+ 12364 0
+ 2282 12504
= 12519 12520
+ 2060 8
+ 12522 0
= 12523 12372
all 12524
spec 26 2283 2377
spec 12525 11969 12526
spec 12521 1924 12527
subst 12366 12380 12368 12518 12528
subst 12366 12368 11972 12378 12529
= 11960 11565
= 11959 0
+ 2283 2282
+ 11968 12533
+ 2282 2060
+ 11978 12535
= 12536 0
+ 2282 2189
+ 2283 12538
+ 2190 12539
+ 2060 11956
+ 2282 12541
+ 2189 12542
= 12543 0
+ 2190 12538
+ 2283 12545
+ 2189 12541
+ 2282 12547
= 12548 12010
+ 2189 12168
+ 2060 12170
= 12550 12551
spec 12442 2282 12443
spec 12552 2189 12553
refl 12546
law 12555
subst 12549 12545 11969 12554 12556
+ 2189 12010
+ 2282 12170
= 12558 12559
spec 12442 2283 12443
spec 12560 12538 12561
subst 12544 12546 12362 12557 12562
+ 2189 12533
+ 2190 12564
+ 11956 12535
+ 2189 12566
= 12567 12170
= 12566 0
+ 2189 2282
+ 2283 12570
+ 11956 2060
+ 2282 12572
= 12573 12010
spec 12467 2282 12468
refl 12571
law 12576
subst 12574 12570 12538 12575 12577
+ 11956 12010
+ 2282 12439
= 12579 12580
spec 12481 2283 12482
spec 12581 2282 12582
subst 12569 12571 12539 12578 12583
refl 12565
law 12585
subst 12568 12564 12539 12584 12586
spec 12491 12533 12497
subst 12537 12565 12540 12587 12588
subst 12537 12540 12362 12563 12589
+ 11968 2284
+ 11978 11958
= 12592 12489
+ 0 2060
= 12168 12594
spec 18 2282 2377
spec 12595 2283 12596
refl 12591
law 12598
subst 12593 2284 12533 12597 12599
+ 0 11958
= 11959 12601
spec 12467 2190 12468
refl 2285
law 12604
subst 12602 2191 11968 12603 12605
subst 12532 12591 12534 12600 12606
subst 12532 12534 12362 12590 12607
refl 2286
law 12609
subst 12531 2285 12362 12608 12610
subst 12361 12363 11972 12530 12611
refl 12358
law 12613
subst 12360 2286 11972 12612 12614
+ 0 11960
= 11961 12616
= 11955 0
+ 2273 11964
+ 12619 11578
+ 2102 11974
+ 12621 11580
= 12622 0
+ 1916 11965
+ 2273 12624
+ 2102 11290
+ 1915 12012
= 12626 12627
spec 12019 1916 12020
spec 12628 11965 12629
+ 11964 11578
+ 2273 12631
+ 11974 11580
+ 2102 12633
= 12634 12012
= 12633 0
+ 1915 2198
+ 1916 12637
+ 2274 12638
+ 2264 11934
+ 1915 12640
+ 2258 12641
= 12642 0
+ 2274 12637
+ 1916 12644
+ 2258 12640
+ 1915 12646
= 12647 11290
+ 2258 11311
+ 2264 11713
= 12649 12650
spec 12105 1915 12106
spec 12651 2198 12652
refl 12645
law 12654
subst 12648 12644 11965 12653 12655
+ 2258 11290
+ 1915 11713
= 12657 12658
spec 12105 1916 12106
spec 12659 12637 12660
subst 12643 12645 12624 12656 12661
+ 2198 11578
+ 2274 12663
+ 11934 11580
+ 2258 12665
= 12666 11713
= 12665 0
+ 1915 486
+ 1916 12669
+ 2197 12670
+ 2264 420
+ 1915 12672
+ 2259 12673
= 12674 0
+ 2197 12669
+ 1916 12676
+ 2259 12672
+ 1915 12678
= 12679 11290
+ 2259 11311
+ 2264 11732
= 12681 12682
spec 12177 1915 12178
spec 12683 486 12684
refl 12677
law 12686
subst 12680 12676 12637 12685 12687
+ 2259 11290
+ 1915 11732
= 12689 12690
spec 12177 1916 12178
spec 12691 12669 12692
subst 12675 12677 12638 12688 12693
+ 486 11578
+ 2197 12695
+ 420 11580
+ 2259 12697
= 12698 11732
= 12697 0
+ 486 1915
+ 1916 12701
+ 420 2264
+ 1915 12703
= 12704 11290
+ 0 420
= 12247 12706
spec 18 486 2377
spec 12707 1915 12708
refl 12702
law 12710
subst 12705 12701 12669 12709 12711
+ 420 11290
+ 1915 12247
= 12713 12714
spec 12254 1916 12255
spec 12715 1915 12716
subst 12700 12702 12670 12712 12717
refl 12696
law 12719
subst 12699 12695 12670 12718 12720
spec 12299 11578 12305
subst 12668 12696 12671 12721 12722
subst 12668 12671 12638 12694 12723
refl 12664
law 12725
subst 12667 12663 12638 12724 12726
spec 12314 11578 12320
subst 12636 12664 12639 12727 12728
subst 12636 12639 12624 12662 12729
refl 12632
law 12731
subst 12635 12631 12624 12730 12732
+ 12621 0
+ 2102 12312
= 12734 12735
spec 12343 11964 12344
spec 12736 11578 12737
subst 12623 12632 12625 12733 12738
subst 12623 12625 11967 12630 12739
+ 12619 373
+ 12621 11264
= 12742 12734
refl 12741
law 12744
subst 12743 373 11578 11665 12745
= 11955 11669
= 11954 0
+ 2275 2198
+ 11935 0
+ 2102 11713
= 12750 12751
spec 12343 2274 12344
spec 12752 2198 12753
+ 2275 416
+ 11935 11953
= 12756 12750
= 11953 0
+ 486 2197
spec 12707 2197 12708
+ 486 415
+ 420 391
= 12762 12247
spec 11658 20 11659
refl 12761
law 12765
subst 12763 415 2197 12764 12766
+ 0 391
= 11953 12768
spec 11650 128 11651
refl 416
law 12771
subst 12769 414 486 12770 12772
subst 12758 12761 12759 12767 12773
subst 12758 12759 2198 12760 12774
refl 12755
law 12776
subst 12757 416 2198 12775 12777
+ 0 11953
= 11954 12779
= 11952 0
+ 2274 2273
+ 0 2258
= 11713 12783
spec 18 2274 2377
spec 12784 2273 12785
+ 2274 1244
+ 2258 11951
= 12788 11713
spec 11677 0 11678
refl 12787
law 12791
subst 12789 1244 2273 12790 12792
+ 0 11951
= 11952 12794
spec 11685 8 11686
refl 2279
law 12797
subst 12795 1849 2274 12796 12798
subst 12781 12787 12782 12793 12799
subst 12781 12782 2275 12786 12800
refl 2280
law 12802
subst 12780 2279 2275 12801 12803
subst 12748 12755 12749 12778 12804
subst 12748 12749 12619 12754 12805
refl 2281
law 12807
subst 12747 2280 12619 12806 12808
subst 12618 12741 12620 12746 12809
subst 12618 12620 11967 12740 12810
refl 2287
law 12812
subst 12617 2281 11967 12811 12813
subst 11963 12358 11973 12615 12814
subst 11963 11973 11950 12357 12815
subst 11962 2287 11950 12816 12813
+ 11972 11967
+ 11982 11977
= 12819 0
+ 1916 11948
+ 1922 12821
spec 11711 11948 11718
+ 11971 11967
+ 1922 12824
+ 11981 11977
+ 2274 12826
= 12827 11307
= 12826 0
+ 1916 11947
+ 2283 12830
+ 2282 11290
+ 1915 12010
= 12832 12833
spec 12375 1916 12376
spec 12834 11947 12835
+ 11970 11967
+ 2283 12837
+ 11980 11977
+ 2282 12839
= 12840 12010
= 12839 0
+ 2273 11945
+ 1916 12843
+ 1923 12844
+ 2102 11999
+ 1915 12846
+ 2197 12847
= 12848 0
+ 1923 12843
+ 1916 12850
+ 2197 12846
+ 1915 12852
= 12853 11290
+ 2197 12012
+ 2102 11309
= 12855 12856
spec 11735 2273 11736
spec 12857 11945 12858
refl 12851
law 12860
subst 12854 12850 11947 12859 12861
spec 11730 12843 11737
subst 12849 12851 12830 12862 12863
+ 11969 11967
+ 1923 12865
+ 11979 11977
+ 2197 12867
= 12868 11309
= 12867 0
+ 2274 11942
+ 1915 12871
+ 2273 12872
+ 1916 12873
+ 2282 12874
+ 2258 11996
+ 2264 12876
+ 2102 12877
+ 1915 12878
+ 2060 12879
= 12880 0
+ 2282 12873
+ 1916 12882
+ 2060 12878
+ 1915 12884
= 12885 11290
= 12884 0
+ 2282 12872
+ 2273 12888
+ 2060 12877
+ 2102 12890
= 12891 12012
= 12890 0
+ 2282 12871
+ 1915 12894
+ 2060 12876
+ 2264 12896
= 12897 11311
+ 2060 11713
+ 2258 12168
= 12899 12900
spec 12404 2274 12405
spec 12901 11942 12902
refl 12895
law 12904
subst 12898 12894 11944 12903 12905
+ 2060 11311
+ 2264 12168
= 12907 12908
spec 12404 1915 12405
spec 12909 12871 12910
subst 12893 12895 11945 12906 12911
refl 12889
law 12913
subst 12892 12888 11945 12912 12914
+ 2060 12012
+ 2102 12168
= 12916 12917
spec 12404 2273 12405
spec 12918 12872 12919
subst 12887 12889 12843 12915 12920
refl 12883
law 12922
subst 12886 12882 12843 12921 12923
+ 2060 11290
+ 1915 12168
= 12925 12926
spec 12404 1916 12405
spec 12927 12873 12928
subst 12881 12883 12844 12924 12929
+ 11968 11967
+ 2282 12931
+ 11978 11977
+ 2060 12933
= 12934 12168
= 12933 0
+ 2274 11941
+ 1915 12937
+ 2273 12938
+ 1916 12939
+ 2190 12940
+ 2258 11995
+ 2264 12942
+ 2102 12943
+ 1915 12944
+ 2189 12945
= 12946 0
+ 2190 12939
+ 1916 12948
+ 2189 12944
+ 1915 12950
= 12951 11290
= 12950 0
+ 2190 12938
+ 2273 12954
+ 2189 12943
+ 2102 12956
= 12957 12012
= 12956 0
+ 2190 12937
+ 1915 12960
+ 2189 12942
+ 2264 12962
= 12963 11311
+ 2189 11713
+ 2258 12170
= 12965 12966
spec 12442 2274 12443
spec 12967 11941 12968
refl 12961
law 12970
subst 12964 12960 12871 12969 12971
+ 2189 11311
+ 2264 12170
= 12973 12974
spec 12442 1915 12443
spec 12975 12937 12976
subst 12959 12961 12872 12972 12977
refl 12955
law 12979
subst 12958 12954 12872 12978 12980
+ 2189 12012
+ 2102 12170
= 12982 12983
spec 12442 2273 12443
spec 12984 12938 12985
subst 12953 12955 12873 12981 12986
refl 12949
law 12988
subst 12952 12948 12873 12987 12989
+ 2189 11290
+ 1915 12170
= 12991 12992
spec 12442 1916 12443
spec 12993 12939 12994
subst 12947 12949 12874 12990 12995
+ 2189 11967
+ 2190 12997
+ 11956 11977
+ 2189 12999
= 13000 12170
= 12999 0
+ 2189 11966
+ 1916 13003
+ 11956 11976
+ 1915 13005
= 13006 11290
= 13005 0
+ 2189 11965
+ 2273 13009
+ 11956 11975
+ 2102 13011
= 13012 12012
= 13011 0
+ 2189 11964
+ 1915 13015
+ 11956 11974
+ 2264 13017
= 13018 11311
= 13017 0
+ 2189 2198
+ 2274 13021
+ 11956 11934
+ 2258 13023
= 13024 11713
= 13023 0
+ 2189 486
+ 2197 13027
+ 11956 420
+ 2259 13029
= 13030 11732
spec 12467 486 12468
refl 13028
law 13033
subst 13031 13027 11940 13032 13034
+ 11956 11732
+ 2259 12439
= 13036 13037
spec 12481 2197 12482
spec 13038 486 13039
subst 13026 13028 11941 13035 13040
refl 13022
law 13042
subst 13025 13021 11941 13041 13043
+ 11956 11713
+ 2258 12439
= 13045 13046
spec 12481 2274 12482
spec 13047 2198 13048
subst 13020 13022 12937 13044 13049
refl 13016
law 13051
subst 13019 13015 12937 13050 13052
+ 11956 11311
+ 2264 12439
= 13054 13055
spec 12481 1915 12482
spec 13056 11964 13057
subst 13014 13016 12938 13053 13058
refl 13010
law 13060
subst 13013 13009 12938 13059 13061
+ 11956 12012
+ 2102 12439
= 13063 13064
spec 12481 2273 12482
spec 13065 11965 13066
subst 13008 13010 12939 13062 13067
refl 13004
law 13069
subst 13007 13003 12939 13068 13070
+ 11956 11290
+ 1915 12439
= 13072 13073
spec 12481 1916 12482
spec 13074 11966 13075
subst 13002 13004 12940 13071 13076
refl 12998
law 13078
subst 13001 12997 12940 13077 13079
spec 12491 11967 12497
subst 12936 12998 12941 13080 13081
subst 12936 12941 12874 12996 13082
refl 12932
law 13084
subst 12935 12931 12874 13083 13085
spec 12506 11967 12512
subst 12870 12932 12875 13086 13087
subst 12870 12875 12844 12930 13088
refl 12866
law 13090
subst 12869 12865 12844 13089 13091
+ 11980 0
+ 2197 12504
= 13093 13094
spec 11837 11969 11838
spec 13095 11967 13096
subst 12842 12866 12845 13092 13097
subst 12842 12845 12830 12864 13098
refl 12838
law 13100
subst 12841 12837 12830 13099 13101
+ 11981 0
+ 2282 13093
= 13103 13104
spec 12525 11970 12526
spec 13105 11967 13106
subst 12829 12838 12831 13102 13107
subst 12829 12831 12821 12836 13108
refl 12825
law 13110
subst 12828 12824 12821 13109 13111
+ 11982 0
+ 2274 13103
= 13113 13114
spec 11852 11971 11853
spec 13115 11967 13116
subst 12820 12825 12822 13112 13117
subst 12820 12822 11950 12823 13118
+ 11972 2277
+ 11982 11937
= 13121 13113
= 11937 0
+ 12619 1917
+ 12621 11251
= 13125 12734
refl 13124
law 13127
subst 13126 1917 11578 11646 13128
+ 0 11251
= 11937 13130
= 11936 0
+ 2274 486
+ 2273 13133
+ 2197 13134
+ 2258 420
+ 2102 13136
+ 2259 13137
= 13138 0
+ 2197 13133
+ 2273 13140
+ 2259 13136
+ 2102 13142
= 13143 12012
+ 2259 11713
+ 2258 11732
= 13145 13146
spec 12177 2274 12178
spec 13147 486 13148
refl 13141
law 13150
subst 13144 13140 11964 13149 13151
+ 2259 12012
+ 2102 11732
= 13153 13154
spec 12177 2273 12178
spec 13155 13133 13156
subst 13139 13141 12619 13152 13157
+ 486 2275
+ 2197 13159
+ 420 11935
+ 2259 13161
= 13162 11732
= 13161 0
+ 486 2274
+ 2273 13165
+ 420 2258
+ 2102 13167
= 13168 12012
spec 12707 2274 12708
refl 13166
law 13171
subst 13169 13165 13133 13170 13172
+ 420 12012
+ 2102 12247
= 13174 13175
spec 12254 2273 12255
spec 13176 2274 13177
subst 13164 13166 13134 13173 13178
refl 13160
law 13180
subst 13163 13159 13134 13179 13181
spec 12299 2275 12305
subst 13132 13160 13135 13182 13183
subst 13132 13135 12619 13158 13184
refl 2277
law 13186
subst 13131 2276 12619 13185 13187
subst 13123 13124 12620 13129 13188
subst 13123 12620 11967 12740 13189
refl 13120
law 13191
subst 13122 2277 11967 13190 13192
+ 0 11937
= 11938 13194
= 11933 0
+ 12362 377
+ 12364 11248
= 13198 12519
refl 13197
law 13200
subst 13199 377 1924 11896 13201
= 11933 11900
= 11932 0
+ 12533 11968
+ 12535 0
+ 2282 12168
= 13206 13207
spec 12525 2282 12526
spec 13208 11968 13209
+ 12533 423
+ 12535 11931
= 13212 13206
= 11931 0
+ 2189 162
+ 11956 422
= 13216 12439
spec 11650 20 11651
refl 13215
law 13219
subst 13217 162 2190 13218 13220
= 11931 1828
spec 11658 128 11659
refl 423
law 13224
subst 13222 422 2189 13223 13225
subst 13214 13215 2191 13221 13226
subst 13214 2191 11968 12603 13227
refl 13211
law 13229
subst 13213 423 11968 13228 13230
+ 0 11931
= 11932 13232
= 11930 0
+ 2282 2269
+ 2060 1242
= 13236 12168
spec 11685 0 11686
refl 13235
law 13239
subst 13237 2269 2283 13238 13240
+ 0 1242
= 11930 13242
spec 11677 8 11678
refl 2270
law 13245
subst 13243 1242 2282 13244 13246
subst 13234 13235 2284 13241 13247
subst 13234 2284 12533 12597 13248
refl 2271
law 13250
subst 13233 2270 12533 13249 13251
subst 13204 13211 13205 13231 13252
subst 13204 13205 12362 13210 13253
refl 2272
law 13255
subst 13203 2271 12362 13254 13256
subst 13196 13197 12363 13202 13257
subst 13196 12363 11972 12530 13258
refl 2278
law 13260
subst 13195 2272 11972 13259 13261
subst 11939 13120 12818 13193 13262
subst 11939 12818 11950 13119 13263
subst 11939 11950 2287 12817 13264
mp 2288 11929 13265
intro 13266
gen 13267
gen 13268
gen 13269
gen 13270
gen 13271
gen 13272
gen 13273
gen 13274
mp 2299 11245 13275
intro 13276
= 1990 345
+ 143 263
+ 0 933
= 13279 13280
imp 13278 13281
+ 8 933
+ 0 943
= 13283 13284
imp 1955 13285
all 13286
+ 913 0
= 13288 21
+ 0 913
= 2232 13290
imp 13289 13291
all 13292
all 13293
spec 2238 263 2377
spec 13294 265 13295
spec 13287 128 13296
spec 13282 20 13297
mp 267 13298 2377
mp 2242 2377 13299
+ 265 0
= 13301 294
+ 20 268
+ 0 265
= 13303 13304
imp 13302 13305
+ 263 0
= 13307 9351
+ 8 265
+ 0 263
= 13309 13310
imp 13308 13311
all 13312
= 1990 21
= 2232 13280
imp 13314 13315
all 13316
all 13317
spec 2238 268 2377
spec 13318 143 13319
spec 13313 8 13320
spec 13306 0 13321
mp 271 13322 2377
mp 2245 13300 13323
intro 13324
intro 13325
mp 271 2377 2377
intro 13327
intro 13328
mp 273 2377 13329
intro 13330
dne 13331
mp 271 13326 13332
intro 13333
mp 267 2377 2377
intro 13335
intro 13336
mp 273 2377 13337
intro 13338
dne 13339
mp 267 13334 13340
intro 13341
mp 274 13342 2377
intro 13343
gen 13344
gen 13345
gen 13346
gen 13347
gen 13348
gen 13349
gen 13350
gen 13351
mp 2257 13277 13352
intro 13353
= 1204 0
= 429 0
spec 11047 0 11048
= 0 270
refl 129
law 13359
subst 13358 129 21 2377 13360
subst 13356 129 2233 13357 13361
= 0 429
= 129 2233
spec 18 20 2377
spec 13364 8 13365
refl 21
law 13367
subst 13363 21 2232 13366 13368
subst 13355 21 2233 13362 13369
intro 13370
gen 13371
gen 13372
gen 13373
gen 13374
mp 2239 13354 13375
intro 13376
+ 480 2018
+ 13378 20
+ 487 2018
+ 13380 480
= 13379 13381
+ 2177 555
+ 3392 13383
+ 13384 2018
+ 13385 0
+ 3388 13383
+ 13387 2018
+ 13388 8
= 13386 13389
imp 13390 95
imp 13382 13391
imp 13392 95
+ 2756 317
+ 13394 2063
+ 13395 2773
+ 2190 2772
+ 13397 2075
+ 13398 2758
= 13396 13399
* 480 1
+ 13401 1926
* 0 128
+ 1923 13403
+ 13402 13404
+ 13405 2063
+ 13406 1
+ 1926 13401
* 8 128
+ 1916 13409
+ 13408 13410
+ 13411 2075
+ 13412 1
= 13407 13413
imp 13414 95
imp 13400 13415
imp 13416 95
imp 13417 95
imp 13393 13418
imp 13419 95
imp 13420 95
all 13421
imp 13422 95
imp 13423 95
all 13424
imp 13425 95
imp 13426 95
all 13427
imp 13428 95
spec 2227 314 2377
+ 308 2018
+ 13431 318
+ 318 2018
+ 13433 308
= 13432 13434
+ 2024 2148
+ 13436 2018
+ 13437 0
+ 2029 2148
+ 13439 2018
+ 13440 8
= 13438 13441
imp 13442 95
imp 13435 13443
imp 13444 95
+ 2346 2063
+ 13446 2354
+ 2354 2075
+ 13448 2346
= 13447 13449
* 308 1
* 318 1
+ 13451 13452
* 0 20
+ 13409 13454
+ 13453 13455
+ 13456 2063
+ 13457 1
+ 13452 13451
+ 13403 490
+ 13459 13460
+ 13461 2075
+ 13462 1
= 13458 13463
imp 13464 95
imp 13450 13465
imp 13466 95
imp 13467 95
imp 13445 13468
imp 13469 95
imp 13470 95
all 13471
imp 13472 95
imp 13473 95
all 13474
imp 13475 95
spec 13427 321 2377
+ 483 2018
+ 13478 491
+ 491 2018
+ 13480 483
= 13479 13481
+ 564 558
+ 2385 13483
+ 13484 2018
+ 13485 0
+ 2381 13483
+ 13487 2018
+ 13488 1
= 13486 13489
imp 13490 95
imp 13482 13491
imp 13492 95
+ 2762 10732
+ 13494 2766
+ 2766 10729
+ 13496 2762
= 13495 13497
* 483 1
* 491 1
+ 13499 13500
+ 564 70
+ 13501 13502
+ 13503 10732
+ 13504 1
+ 13500 13499
+ 13454 558
+ 13506 13507
+ 13508 10729
+ 13509 1
= 13505 13510
imp 13511 95
imp 13498 13512
imp 13513 95
imp 13514 95
imp 13493 13515
imp 13516 95
imp 13517 95
all 13518
imp 13519 95
spec 13474 1 2377
+ 314 2018
+ 13522 321
+ 321 2018
+ 13524 314
= 13523 13525
+ 2075 2025
+ 13527 2018
+ 13528 1
+ 2063 2025
+ 13530 2018
+ 13531 1
= 13529 13532
imp 13533 95
imp 13526 13534
imp 13535 95
+ 2358 2018
+ 13537 2350
+ 2350 2018
+ 13539 2358
= 13538 13540
* 314 1
* 321 1
+ 13542 13543
+ 13544 2025
+ 13545 2018
+ 13546 1
+ 13543 13542
+ 13548 2025
+ 13549 2018
+ 13550 1
= 13547 13551
imp 13552 95
imp 13541 13553
imp 13554 95
imp 13555 95
imp 13536 13556
imp 13557 95
spec 13518 1 2377
+ 307 65
+ 13560 2018
+ 490 76
+ 13561 13562
+ 13562 2018
+ 13564 13560
= 13563 13565
+ 564 54
+ 2385 13567
+ 13568 2018
+ 13569 1
+ 2381 13567
+ 13571 2018
+ 13572 1
= 13570 13573
imp 13574 95
imp 13566 13575
imp 13576 95
+ 375 76
+ 13578 2018
+ 75 372
+ 13579 13580
+ 13580 2018
+ 13582 13578
= 13581 13583
+ 2055 1926
+ 13585 2025
+ 13586 2018
+ 13587 1
+ 1926 2055
+ 13589 2025
+ 13590 2018
+ 13591 1
= 13588 13592
imp 13593 95
imp 13584 13594
imp 13595 95
all 13596
all 13597
spec 2039 8 2377
spec 13598 0 13599
spec 2037 8 13600
spec 13577 0 13601
mp 13536 2377 13602
* 491 0
+ 2760 13604
+ 13605 2018
* 483 0
+ 2764 13607
+ 13606 13608
+ 13608 2018
+ 13610 13605
= 13609 13611
+ 13501 13567
+ 13613 2018
+ 13614 1
+ 13506 13567
+ 13616 2018
+ 13617 1
= 13615 13618
imp 13619 95
imp 13612 13620
imp 13621 95
* 308 8
* 318 0
+ 13623 13624
+ 13625 2018
* 318 8
* 308 0
+ 13627 13628
+ 13626 13629
+ 13629 2018
+ 13631 13625
= 13630 13632
+ 13453 2025
+ 13634 2018
+ 13635 1
+ 13459 2025
+ 13637 2018
+ 13638 1
= 13636 13639
imp 13640 95
imp 13633 13641
imp 13642 95
all 13643
* 480 8
+ 13645 76
+ 13646 2018
* 480 0
+ 75 13648
+ 13647 13649
+ 13649 2018
+ 13651 13646
= 13650 13652
+ 13402 2025
+ 13654 2018
+ 13655 1
+ 13408 2025
+ 13657 2018
+ 13658 1
= 13656 13659
imp 13660 95
imp 13653 13661
imp 13662 95
all 13663
all 13664
spec 2039 314 2377
spec 13665 321 13666
spec 13644 8 13667
spec 13622 0 13668
mp 13555 13603 13669
intro 13670
mp 13558 13559 13671
intro 13672
mp 13520 13521 13673
intro 13674
mp 13476 13477 13675
intro 13676
mp 13429 13430 13677
intro 13678
gen 13679
gen 13680
mp 2231 13377 13681
intro 13682
* 57 57
+ 13684 564
+ 13685 2025
+ 13686 1
+ 10300 556
+ 13688 2025
+ 13689 57
= 13687 13690
+ 10300 564
+ 567 13692
+ 13693 2025
+ 13694 1
+ 559 13692
+ 13696 2025
+ 13697 1
= 13695 13698
imp 13699 95
imp 13691 13700
imp 13701 95
imp 13702 95
all 13703
imp 13704 95
imp 13705 95
all 13706
imp 13707 95
imp 13708 95
all 13709
imp 13710 95
spec 2168 57 2377
+ 13684 2017
+ 13713 2025
+ 13714 1
+ 10300 2781
+ 13716 2025
+ 13717 57
= 13715 13718
+ 567 10301
+ 13720 2025
+ 13721 1
+ 559 10301
+ 13723 2025
+ 13724 1
= 13722 13725
imp 13726 95
imp 13719 13727
imp 13728 95
imp 13729 95
all 13730
imp 13731 95
imp 13732 95
all 13733
imp 13734 95
spec 13709 1 2377
+ 13713 3114
+ 13737 1
+ 13716 3114
+ 13739 57
= 13738 13740
+ 3129 10301
+ 13742 3114
+ 13743 1
+ 3124 10301
+ 13745 3114
+ 13746 1
= 13744 13747
imp 13748 95
imp 13741 13749
imp 13750 95
imp 13751 95
all 13752
imp 13753 95
spec 13733 1 2377
+ 13713 2018
+ 13756 1
+ 13716 2018
+ 13758 57
= 13757 13759
+ 2787 10301
+ 13761 2018
+ 13762 1
+ 2782 10301
+ 13764 2018
+ 13765 1
= 13763 13766
imp 13767 95
imp 13760 13768
imp 13769 95
spec 13752 1 2377
= 13757 0
= 0 13759
= 13759 0
+ 1 57
spec 6 57 2377
+ 0 57
= 13759 13777
= 13758 0
+ 1 2018
= 13780 5
= 2018 0
+ 1 2017
= 13783 5
mul0 1
law 13785
refl 13783
law 13787
subst 13784 2017 1 13786 13788
+ 0 2017
= 2018 13790
refl 2018
law 13792
subst 13791 2017 1 13786 13793
subst 13782 13783 1192 13789 13794
subst 13782 1192 1 10998 13795
refl 13780
law 13797
subst 13781 2018 1 13796 13798
+ 0 2018
= 13758 13800
= 13716 0
+ 1 2781
= 13803 5
mul0 57
law 13805
refl 13803
law 13807
subst 13804 2781 1 13806 13808
+ 0 2781
= 13716 13810
spec 55 57 2377
refl 13716
law 13813
subst 13811 10300 1 13812 13814
subst 13802 13803 1192 13809 13815
subst 13802 1192 1 10998 13816
refl 13758
law 13818
subst 13801 13716 1 13817 13819
subst 13779 13780 1192 13799 13820
subst 13779 1192 1 10998 13821
refl 13759
law 13823
subst 13778 13758 1 13822 13824
subst 13774 13775 57 13776 13825
subst 13773 13759 57 13826 13824
+ 57 1
add0 57
law 13829
= 13757 2
= 13756 0
+ 57 2018
= 13833 462
refl 13833
law 13835
subst 13834 2018 1 13796 13836
= 13756 13800
= 13713 0
+ 57 2017
= 13840 462
refl 13840
law 13842
subst 13841 2017 1 13786 13843
= 13713 13790
spec 62 57 2377
refl 13713
law 13847
subst 13845 13684 57 13846 13848
subst 13839 13840 13828 13844 13849
subst 13839 13828 57 13830 13850
refl 13756
law 13852
subst 13838 13713 57 13851 13853
subst 13832 13833 13828 13837 13854
subst 13832 13828 57 13830 13855
refl 13757
law 13857
subst 13831 13756 57 13856 13858
subst 13772 13828 57 13830 13859
subst 13772 57 13759 13827 13860
mp 13760 2377 13861
= 13763 0
= 0 13766
= 13766 0
= 13766 2
= 13765 0
= 13765 13800
= 13764 0
+ 1 10301
= 13870 5
= 10301 0
= 10301 13790
refl 10301
law 13874
subst 13873 10300 1 13812 13875
subst 13872 13783 1192 13789 13876
subst 13872 1192 1 10998 13877
refl 13870
law 13879
subst 13871 10301 1 13878 13880
+ 0 10301
= 13764 13882
= 2782 0
= 2782 13810
refl 2782
law 13886
subst 13885 2017 1 13786 13887
subst 13884 13803 1192 13809 13888
subst 13884 1192 1 10998 13889
refl 13764
law 13891
subst 13883 2782 1 13890 13892
subst 13869 13870 1192 13881 13893
subst 13869 1192 1 10998 13894
refl 13765
law 13896
subst 13868 13764 1 13895 13897
subst 13867 13780 1192 13799 13898
subst 13867 1192 1 10998 13899
refl 13766
law 13901
subst 13866 13765 1 13900 13902
subst 13865 1192 1 10998 13903
subst 13864 13766 1 13904 13902
= 13763 2
= 13762 0
= 13762 13800
= 13761 0
= 13761 13882
= 2787 0
= 2787 13790
refl 2787
law 13913
subst 13912 2781 1 13806 13914
subst 13911 13783 1192 13789 13915
subst 13911 1192 1 10998 13916
refl 13761
law 13918
subst 13910 2787 1 13917 13919
subst 13909 13870 1192 13881 13920
subst 13909 1192 1 10998 13921
refl 13762
law 13923
subst 13908 13761 1 13922 13924
subst 13907 13780 1192 13799 13925
subst 13907 1192 1 10998 13926
refl 13763
law 13928
subst 13906 13762 1 13927 13929
subst 13863 1192 1 10998 13930
subst 13863 1 13766 13905 13931
mp 13767 13862 13932
intro 13933
mp 13770 13771 13934
intro 13935
mp 13754 13755 13936
intro 13937
mp 13735 13736 13938
intro 13939
mp 13711 13712 13940
intro 13941
mp 2170 13683 13942
intro 13943
* 2336 128
* 427 20
+ 13945 13946
* 2336 8
* 427 0
+ 13948 13949
+ 13950 57
= 13947 13951
imp 13952 95
all 13953
imp 13954 95
imp 13955 95
all 13956
imp 13957 95
imp 13958 95
all 13959
imp 13960 95
imp 13961 95
all 13962
imp 9418 1875
all 13964
* 9410 128
+ 13966 162
* 9410 8
+ 13968 372
+ 13969 57
= 13967 13970
imp 13971 95
all 13972
imp 13973 95
imp 13974 95
all 13975
imp 13976 95
imp 13977 95
all 13978
imp 13979 95
imp 13980 95
all 13981
imp 13982 95
imp 13965 13983
spec 1913 429 2377
spec 13984 11 13985
mp 2051 13986 2377
* 263 844
+ 13988 2067
+ 13989 2057
+ 13990 2586
+ 13991 1
* 265 844
+ 13993 2052
+ 13994 2070
+ 13995 2593
+ 13996 57
= 13992 13997
* 268 844
+ 13999 2096
+ 2082 14000
+ 14001 2057
+ 14002 2602
+ 14003 1
* 143 844
+ 14005 2083
+ 2095 14006
+ 14007 2070
+ 14008 2607
+ 14009 1
= 14004 14010
imp 14011 95
imp 13998 14012
imp 14013 95
imp 14014 95
all 14015
imp 14016 95
imp 14017 95
all 14018
imp 14019 95
imp 14020 95
all 14021
imp 14022 95
imp 14023 95
all 14024
imp 14025 95
imp 14026 95
all 14027
imp 14028 95
imp 14029 95
all 14030
imp 14031 95
imp 14032 95
all 14033
imp 14034 95
imp 14035 95
all 14036
imp 14037 95
+ 2494 13993
+ 14039 2057
+ 14040 2967
+ 14041 1
+ 2484 13988
+ 14043 2070
+ 14044 2973
+ 14045 57
= 14042 14046
+ 2517 14005
+ 2082 14048
+ 14049 2057
+ 14050 2981
+ 14051 1
+ 2505 13999
+ 2095 14053
+ 14054 2070
+ 14055 2985
+ 14056 1
= 14052 14057
imp 14058 95
imp 14047 14059
imp 14060 95
imp 14061 95
all 14062
imp 14063 95
imp 14064 95
all 14065
imp 14066 95
imp 14067 95
all 14068
imp 14069 95
imp 14070 95
all 14071
imp 14072 95
imp 14073 95
all 14074
imp 14075 95
imp 14076 95
all 14077
imp 14078 95
imp 14079 95
all 14080
imp 14081 95
imp 14082 95
all 14083
imp 14084 95
* 128 9423
+ 14086 2056
+ 2090 14087
* 268 9423
+ 14089 1919
+ 2103 14090
= 14088 14091
imp 14092 95
all 14093
imp 14094 95
imp 14095 95
all 14096
* 20 9486
+ 14098 2081
+ 2600 14099
* 265 9486
+ 14101 1926
+ 2605 14102
= 14100 14103
imp 14104 95
all 14105
imp 14106 95
imp 14107 95
all 14108
imp 14109 95
imp 9485 14110
= 3010 1
+ 922 913
* 20 14113
+ 14114 1919
+ 2979 14115
* 128 14113
+ 14117 1926
+ 2983 14118
= 14116 14119
imp 14120 95
all 14121
imp 14122 95
imp 14123 95
all 14124
imp 14125 95
imp 14112 14126
all 14127
* 913 20
= 14129 1
+ 2509 1916
* 20 1992
+ 14132 1919
+ 14131 14133
+ 2521 1923
* 128 1992
+ 14136 1926
+ 14135 14137
= 14134 14138
imp 14139 95
all 14140
imp 14141 95
imp 14142 95
all 14143
imp 14144 95
imp 14130 14145
all 14146
all 14147
spec 1939 263 2377
spec 14148 265 14149
spec 14128 128 14150
spec 14111 8 14151
mp 9422 14152 2377
* 143 9423
+ 14154 2081
+ 2090 14155
* 265 9423
+ 14157 2055
+ 2103 14158
= 14156 14159
imp 14160 95
all 14161
imp 14162 95
imp 14163 95
all 14164
+ 14098 2080
+ 2600 14166
* 263 9486
+ 14168 1926
+ 2605 14169
= 14167 14170
imp 14171 95
all 14172
imp 14173 95
imp 14174 95
all 14175
imp 14176 95
imp 9485 14177
spec 14128 143 14150
spec 14178 20 14179
mp 9422 14180 2377
* 913 543
+ 14182 3431
+ 14183 2057
+ 14184 3654
+ 14185 1
* 913 546
+ 3657 14187
+ 14188 2070
+ 14189 3662
+ 14190 57
= 14186 14191
+ 2567 2081
+ 14193 3667
+ 14194 2057
+ 14195 3673
+ 14196 1
+ 2081 2567
+ 14198 3677
+ 14199 2070
+ 14200 3683
+ 14201 1
= 14197 14202
imp 14203 95
imp 14192 14204
imp 14205 95
imp 14206 95
all 14207
imp 14208 95
imp 14209 95
all 14210
imp 14211 95
imp 14212 95
all 14213
imp 14214 95
imp 14215 95
all 14216
imp 14217 95
imp 14218 95
all 14219
imp 14220 95
imp 14221 95
all 14222
imp 14223 95
imp 14224 95
all 14225
imp 14226 95
spec 3928 128 2377
* 943 546
* 933 548
+ 14229 14230
+ 14231 2057
+ 14232 3428
+ 14233 1
* 933 546
* 943 548
+ 14235 14236
+ 14237 2070
+ 14238 3436
+ 14239 57
= 14234 14240
+ 3015 3441
+ 14242 2057
+ 14243 3447
+ 14244 1
+ 3020 3451
+ 14246 2070
+ 14247 3457
+ 14248 1
= 14245 14249
imp 14250 95
imp 14241 14251
imp 14252 95
imp 14253 95
all 14254
imp 14255 95
imp 14256 95
all 14257
imp 14258 95
imp 14259 95
all 14260
imp 14261 95
imp 14262 95
all 14263
imp 14264 95
imp 14265 95
all 14266
imp 14267 95
imp 14268 95
all 14269
imp 14270 95
spec 14225 20 2377
+ 14230 2876
+ 2055 2017
+ 14273 14274
+ 14275 3201
+ 14276 1
* 933 841
+ 3196 14278
+ 2017 2055
+ 14279 14280
+ 14281 3209
+ 14282 57
= 14277 14283
+ 4180 2903
+ 2639 14285
+ 14286 14274
+ 14287 3220
+ 14288 1
+ 3223 3943
+ 2646 14290
+ 14291 14280
+ 14292 3230
+ 14293 1
= 14289 14294
imp 14295 95
imp 14284 14296
imp 14297 95
imp 14298 95
all 14299
imp 14300 95
imp 14301 95
all 14302
imp 14303 95
imp 14304 95
all 14305
imp 14306 95
imp 14307 95
all 14308
imp 14309 95
imp 14310 95
all 14311
imp 14312 95
spec 14269 1 2377
+ 2877 2018
+ 14315 2881
+ 14316 1
+ 2885 2018
+ 14318 2889
+ 14319 57
= 14317 14320
+ 2082 3944
+ 14322 2018
+ 14323 2900
+ 14324 1
+ 2095 3944
+ 14326 2018
+ 14327 2910
+ 14328 1
= 14325 14329
imp 14330 95
imp 14321 14331
imp 14332 95
imp 14333 95
all 14334
imp 14335 95
imp 14336 95
all 14337
imp 14338 95
imp 14339 95
all 14340
imp 14341 95
imp 14342 95
all 14343
imp 14344 95
spec 14311 1 2377
+ 2493 2517
+ 14347 2018
+ 14005 2488
+ 14349 2063
+ 14348 14350
+ 14351 1
+ 2504 2484
+ 14353 2018
+ 2497 2096
+ 14355 2075
+ 14354 14356
+ 14357 57
= 14352 14358
+ 2702 3727
+ 14360 2018
+ 13585 2511
+ 14362 2063
+ 14361 14363
+ 14364 1
+ 2708 3727
+ 14366 2018
+ 13589 2523
+ 14368 2075
+ 14367 14369
+ 14370 1
= 14365 14371
imp 14372 95
imp 14359 14373
imp 14374 95
imp 14375 95
all 14376
imp 14377 95
imp 14378 95
all 14379
imp 14380 95
imp 14381 95
all 14382
imp 14383 95
spec 14343 8 2377
+ 14048 2018
+ 14386 2967
+ 14387 1
+ 14053 2018
+ 14389 2973
+ 14390 57
= 14388 14391
+ 2070 3501
+ 14393 2018
+ 14394 2981
+ 14395 1
+ 2057 3501
+ 14397 2018
+ 14398 2985
+ 14399 1
= 14396 14400
imp 14401 95
imp 14392 14402
imp 14403 95
imp 14404 95
all 14405
imp 14406 95
imp 14407 95
all 14408
imp 14409 95
spec 14382 0 2377
+ 14005 2498
+ 14412 2018
+ 2591 2088
+ 14414 10732
+ 14413 14415
+ 14416 1
+ 2487 2096
+ 14418 2018
+ 2599 2072
+ 14420 10729
+ 14419 14421
+ 14422 57
= 14417 14423
+ 3392 3274
+ 14425 2018
+ 2570 2101
+ 2385 14427
+ 14428 10732
+ 14426 14429
+ 14430 1
+ 3388 3274
+ 14432 2018
+ 2604 2571
+ 2381 14434
+ 14435 10729
+ 14433 14436
+ 14437 1
= 14431 14438
imp 14439 95
imp 14424 14440
imp 14441 95
imp 14442 95
all 14443
imp 14444 95
spec 14408 1 2377
+ 2966 2018
+ 2090 2018
+ 14447 14448
+ 14449 1
+ 2972 2018
+ 2103 2018
+ 14451 14452
+ 14453 57
= 14450 14454
+ 2024 2954
+ 14456 2018
+ 2075 3016
+ 14458 2018
+ 14457 14459
+ 14460 1
+ 2029 2954
+ 14462 2018
+ 2063 3016
+ 14464 2018
+ 14463 14465
+ 14466 1
= 14461 14467
imp 14468 95
imp 14455 14469
imp 14470 95
spec 14443 1 2377
+ 2966 2090
+ 14473 1
+ 2972 2103
+ 14475 57
= 14474 14476
imp 14477 1194
imp 14478 95
+ 14449 14475
+ 14453 14473
= 14480 14481
imp 14482 14469
imp 14483 95
+ 14414 2018
+ 14413 14485
+ 14418 14420
+ 14486 14487
+ 14420 2018
+ 14419 14489
+ 14412 14414
+ 14490 14491
= 14488 14492
+ 2385 2572
+ 14494 2018
+ 14426 14495
+ 14496 1
+ 2381 2572
+ 14498 2018
+ 14433 14499
+ 14500 1
= 14497 14501
imp 14502 95
imp 14493 14503
imp 14504 95
+ 14491 1
+ 14487 57
= 14506 14507
= 5 1192
imp 14509 95
imp 14508 14510
imp 14511 95
+ 14486 1
+ 14490 57
= 14513 14514
+ 14496 0
= 14516 14501
imp 14517 95
imp 14515 14518
imp 14519 95
imp 14512 14520
imp 14505 14521
+ 14386 14447
+ 14053 2972
+ 14523 14524
+ 14389 14451
+ 14048 2966
+ 14526 14527
= 14525 14528
+ 14394 14457
+ 14530 1
+ 14398 14463
+ 14532 1
= 14531 14533
imp 14534 95
imp 14529 14535
imp 14536 95
+ 14527 1
+ 14524 57
= 14538 14539
imp 14540 9854
imp 14541 95
+ 14523 1
+ 14526 57
= 14543 14544
+ 14530 0
+ 14532 8
= 14546 14547
imp 14548 95
imp 14545 14549
imp 14550 95
imp 14542 14551
imp 14537 14552
all 14553
+ 14348 14413
+ 14353 14418
+ 14555 14556
+ 14354 14419
+ 14347 14412
+ 14558 14559
= 14557 14560
+ 14361 14426
+ 14562 1
+ 14367 14433
+ 14564 1
= 14563 14565
imp 14566 95
imp 14561 14567
imp 14568 95
+ 14559 20
+ 14556 57
= 14570 14571
imp 14572 9854
imp 14573 95
+ 14555 20
+ 14558 57
= 14575 14576
+ 14562 0
+ 14564 8
= 14578 14579
imp 14580 95
imp 14577 14581
imp 14582 95
imp 14574 14583
imp 14569 14584
all 14585
all 14586
+ 14315 14386
+ 2885 14053
+ 14588 14589
+ 14318 14389
+ 2877 14048
+ 14591 14592
= 14590 14593
+ 14323 14394
+ 14595 1
+ 14327 14398
+ 14597 1
= 14596 14598
imp 14599 95
imp 14594 14600
imp 14601 95
+ 14592 20
+ 14589 128
= 14603 14604
imp 14605 9854
imp 14606 95
+ 14588 20
+ 14591 128
= 14608 14609
+ 14595 0
+ 14597 8
= 14611 14612
imp 14613 95
imp 14610 14614
imp 14615 95
imp 14607 14616
imp 14602 14617
all 14618
all 14619
all 14620
+ 14273 2018
+ 14622 14348
+ 14279 14353
+ 14623 14624
+ 14279 2018
+ 14626 14354
+ 14273 14347
+ 14627 14628
= 14625 14629
+ 2639 4181
+ 14631 2018
+ 14632 14361
+ 14633 143
+ 2646 4181
+ 14635 2018
+ 14636 14367
+ 14637 1
= 14634 14638
imp 14639 95
imp 14630 14640
imp 14641 95
+ 14628 20
+ 14624 128
= 14643 14644
imp 14645 9922
imp 14646 95
+ 14623 20
+ 14627 128
= 14648 14649
+ 14633 0
+ 14637 8
= 14651 14652
imp 14653 95
imp 14650 14654
imp 14655 95
imp 14647 14656
imp 14642 14657
all 14658
all 14659
all 14660
all 14661
+ 14231 2018
+ 14663 14315
+ 14237 2885
+ 14664 14665
+ 14237 2018
+ 14667 14318
+ 14231 2877
+ 14668 14669
= 14666 14670
+ 3015 4416
+ 14672 2018
+ 14673 14323
+ 14674 143
+ 3020 4416
+ 14676 2018
+ 14677 14327
+ 14678 268
= 14675 14679
imp 14680 95
imp 14671 14681
imp 14682 95
+ 14669 20
+ 14665 128
= 14684 14685
imp 14686 272
imp 14687 95
+ 14664 20
+ 14668 128
= 14689 14690
+ 14674 0
+ 14678 8
= 14692 14693
imp 14694 95
imp 14691 14695
imp 14696 95
imp 14688 14697
imp 14683 14698
all 14699
all 14700
all 14701
all 14702
all 14703
+ 14182 14229
+ 14705 2018
+ 14706 14622
+ 14707 265
* 943 543
+ 14709 14187
+ 14710 2018
+ 14711 14626
+ 14705 14273
+ 14712 14713
= 14708 14714
+ 2569 4649
+ 14716 2018
+ 14717 14632
+ 14718 143
+ 2576 4649
+ 14720 2018
+ 14721 14636
+ 14722 268
= 14719 14723
imp 14724 95
imp 14715 14725
imp 14726 95
+ 14713 20
= 14728 266
imp 14729 272
imp 14730 95
+ 14707 20
+ 14712 128
= 14732 14733
+ 14718 0
+ 14722 8
= 14735 14736
imp 14737 95
imp 14734 14738
imp 14739 95
imp 14731 14740
imp 14727 14741
all 14742
all 14743
all 14744
all 14745
all 14746
all 14747
* 922 541
+ 14749 14182
+ 14750 2018
+ 14751 14663
+ 14752 265
* 913 541
* 922 543
+ 14754 14755
+ 14756 2018
+ 14757 14667
+ 14758 263
= 14753 14759
+ 2952 4877
+ 14761 2018
+ 14762 14673
+ 14763 143
+ 2958 4877
+ 14765 2018
+ 14766 14677
+ 14767 268
= 14764 14768
imp 14769 95
imp 14760 14770
imp 14771 95
+ 14752 20
+ 14758 128
= 14773 14774
+ 14763 0
+ 14767 8
= 14776 14777
imp 14778 95
imp 14775 14779
imp 14780 95
imp 274 14781
imp 14772 14782
all 14783
all 14784
all 14785
all 14786
all 14787
all 14788
all 14789
* 844 628
+ 14791 14749
+ 14792 2018
+ 14793 14706
+ 14794 265
* 922 628
* 844 541
+ 14796 14797
+ 14798 2018
+ 14799 14711
+ 14800 263
= 14795 14801
+ 3272 5117
+ 14803 2018
+ 14804 14717
+ 14805 143
= 14806 1945
imp 14807 95
imp 14802 14808
imp 14809 95
+ 14794 20
+ 14800 128
= 14811 14812
+ 14805 0
= 14814 1954
imp 14815 95
imp 14813 14816
imp 14817 95
imp 274 14818
imp 14810 14819
all 14820
all 14821
all 14822
all 14823
all 14824
all 14825
all 14826
all 14827
* 846 630
+ 14829 14791
+ 14830 2018
+ 14831 14751
+ 14832 265
* 844 630
* 846 628
+ 14834 14835
+ 14836 2018
+ 14837 14757
+ 14838 263
= 14833 14839
imp 14840 1947
imp 14841 95
+ 14832 20
+ 14838 128
= 14843 14844
imp 14845 1956
imp 14846 95
imp 274 14847
imp 14842 14848
all 14849
all 14850
all 14851
all 14852
all 14853
all 14854
all 14855
all 14856
all 14857
* 839 623
+ 14859 14829
+ 14860 2018
+ 14861 14793
+ 14862 265
= 14863 1942
imp 14864 1947
imp 14865 95
+ 14862 20
= 14867 1951
imp 14868 1956
imp 14869 95
imp 274 14870
imp 14866 14871
all 14872
all 14873
all 14874
all 14875
all 14876
all 14877
all 14878
all 14879
all 14880
all 14881
spec 1971 14449 2377
spec 14882 14453 14883
spec 14858 14460 14884
spec 14828 14466 14885
spec 14790 14473 14886
spec 14748 14475 14887
spec 14704 1 14888
spec 14662 1 14889
spec 14621 57 14890
spec 14587 1 14891
spec 14554 1 14892
spec 14522 1 14893
+ 14473 14475
+ 14475 14473
= 14895 14896
imp 14897 9811
imp 14898 95
+ 14460 1192
+ 14466 1192
= 14900 14901
imp 14902 95
imp 14482 14903
imp 14904 95
+ 14496 1192
+ 14500 1192
= 14906 14907
imp 14908 95
imp 14493 14909
imp 14910 95
+ 14491 14487
+ 14487 14491
= 14912 14913
= 9834 9809
imp 14915 95
imp 14914 14916
imp 14917 95
imp 14493 14518
imp 14919 95
imp 14918 14920
imp 14911 14921
+ 14530 1192
+ 14532 1192
= 14923 14924
imp 14925 95
imp 14529 14926
imp 14927 95
+ 14527 14524
+ 14524 14527
= 14929 14930
imp 14931 9862
imp 14932 95
imp 14529 14549
imp 14934 95
imp 14933 14935
imp 14928 14936
all 14937
+ 14562 1192
+ 14564 1192
= 14939 14940
imp 14941 95
imp 14561 14942
imp 14943 95
+ 14556 14559
= 14570 14945
imp 14946 9862
imp 14947 95
= 14575 14560
imp 14949 14581
imp 14950 95
imp 14948 14951
imp 14944 14952
all 14953
all 14954
+ 14595 1192
+ 14597 1192
= 14956 14957
imp 14958 95
imp 14594 14959
imp 14960 95
imp 14605 9862
imp 14962 95
imp 14963 14616
imp 14961 14964
all 14965
all 14966
all 14967
+ 14637 1192
= 14634 14969
imp 14970 95
imp 14630 14971
imp 14972 95
= 9834 270
imp 14974 95
imp 14645 14975
imp 14976 95
imp 14977 14656
imp 14973 14978
all 14979
all 14980
all 14981
all 14982
spec 14704 1192 14888
spec 14983 1192 14984
spec 14968 14473 14985
spec 14955 14475 14986
spec 14938 1 14987
spec 14922 1 14988
+ 14448 2103
+ 14452 2090
= 14990 14991
+ 14459 1
+ 14465 1
= 14993 14994
imp 14995 95
imp 14992 14996
imp 14997 95
+ 14447 2972
+ 14451 2966
= 14999 15000
+ 14457 1
+ 14463 1
= 15002 15003
imp 15004 95
imp 15001 15005
imp 15006 95
+ 14413 14418
+ 14419 14412
= 15008 15009
+ 14426 1
+ 14433 1
= 15011 15012
imp 15013 95
imp 15010 15014
imp 15015 95
+ 14485 14420
+ 14489 14414
= 15017 15018
+ 14495 0
+ 14499 1
= 15020 15021
imp 15022 95
imp 15019 15023
imp 15024 95
+ 14496 5
= 15026 14907
imp 15027 95
imp 14493 15028
imp 15029 95
imp 15025 15030
imp 15016 15031
+ 14386 14053
+ 14389 14048
= 15033 15034
+ 14394 1
+ 14398 1
= 15036 15037
imp 15038 95
imp 15035 15039
imp 15040 95
+ 14457 0
+ 14463 8
= 15042 15043
imp 15044 95
imp 15001 15045
imp 15046 95
+ 14530 5
+ 14532 9852
= 15048 15049
imp 15050 95
imp 14529 15051
imp 15052 95
imp 15047 15053
imp 15041 15054
all 15055
+ 14348 14353
+ 14354 14347
= 15057 15058
+ 14361 1
+ 14367 1
= 15060 15061
imp 15062 95
imp 15059 15063
imp 15064 95
+ 14413 20
= 15066 15009
+ 14426 0
+ 14433 8
= 15068 15069
imp 15070 95
imp 15067 15071
imp 15072 95
+ 14353 20
+ 14555 15074
= 15075 14560
+ 14562 5
+ 14564 9852
= 15077 15078
imp 15079 95
imp 15076 15080
imp 15081 95
imp 15073 15082
imp 15065 15083
all 15084
all 15085
+ 14315 2885
+ 14318 2877
= 15087 15088
+ 14323 1
+ 14327 1
= 15090 15091
imp 15092 95
imp 15089 15093
imp 15094 95
+ 14386 20
+ 14389 128
= 15096 15097
+ 14394 0
+ 14398 8
= 15099 15100
imp 15101 95
imp 15098 15102
imp 15103 95
+ 2885 20
+ 14588 15105
+ 2877 128
+ 14591 15107
= 15106 15108
+ 14595 5
+ 14597 9852
= 15110 15111
imp 15112 95
imp 15109 15113
imp 15114 95
imp 15104 15115
imp 15095 15116
all 15117
all 15118
all 15119
+ 14622 14279
+ 14626 14273
= 15121 15122
+ 14632 1
+ 14636 1
= 15124 15125
imp 15126 95
imp 15123 15127
imp 15128 95
+ 14348 20
+ 14354 128
= 15130 15131
+ 14361 0
= 15133 270
imp 15134 95
imp 15132 15135
imp 15136 95
+ 14279 20
+ 14623 15138
+ 14273 128
+ 14627 15140
= 15139 15141
+ 14633 5
+ 14636 143
+ 15144 9852
= 15143 15145
imp 15146 95
imp 15142 15147
imp 15148 95
imp 15137 15149
imp 15129 15150
all 15151
all 15152
all 15153
all 15154
+ 14663 14237
+ 14667 14231
= 15156 15157
+ 14673 1
+ 14677 1
= 15159 15160
imp 15161 95
imp 15158 15162
imp 15163 95
+ 14315 20
+ 14318 128
= 15165 15166
imp 15167 272
imp 15168 95
+ 14237 20
+ 14664 15170
+ 14231 128
+ 14668 15172
= 15171 15173
+ 14673 268
+ 15175 5
+ 14677 143
+ 15177 9852
= 15176 15178
imp 15179 95
imp 15174 15180
imp 15181 95
imp 15169 15182
imp 15164 15183
all 15184
all 15185
all 15186
all 15187
all 15188
+ 14706 14710
+ 14711 14705
= 15190 15191
+ 14717 1
+ 14721 1
= 15193 15194
imp 15195 95
imp 15192 15196
imp 15197 95
+ 14622 20
= 15199 266
imp 15200 272
imp 15201 95
+ 14710 20
+ 14707 15203
+ 14711 265
+ 14705 128
+ 15205 15206
= 15204 15207
+ 14717 268
+ 15209 5
+ 14721 143
+ 15211 9852
= 15210 15212
imp 15213 95
imp 15208 15214
imp 15215 95
imp 15202 15216
imp 15198 15217
all 15218
all 15219
all 15220
all 15221
all 15222
all 15223
+ 14751 14756
+ 14757 14750
= 15225 15226
+ 14762 1
+ 14766 1
= 15228 15229
imp 15230 95
imp 15227 15231
imp 15232 95
+ 14751 263
+ 14756 20
+ 15234 15235
+ 14757 265
+ 14750 128
+ 15237 15238
= 15236 15239
+ 14762 268
+ 15241 5
+ 14766 143
+ 15243 9852
= 15242 15244
imp 15245 95
imp 15240 15246
imp 15247 95
imp 274 15248
imp 15233 15249
all 15250
all 15251
all 15252
all 15253
all 15254
all 15255
all 15256
+ 14793 14798
+ 14799 14792
= 15258 15259
+ 14804 933
+ 3278 5117
+ 15262 2018
+ 15263 1
= 15261 15264
imp 15265 95
imp 15260 15266
imp 15267 95
+ 14793 263
+ 14798 20
+ 15269 15270
+ 14799 265
+ 14792 128
+ 15272 15273
= 15271 15274
+ 14804 268
+ 15276 1990
+ 15263 143
+ 15278 9852
= 15277 15279
imp 15280 95
imp 15275 15281
imp 15282 95
imp 274 15283
imp 15268 15284
all 15285
all 15286
all 15287
all 15288
all 15289
all 15290
all 15291
all 15292
+ 14831 14836
+ 14837 14830
= 15294 15295
+ 3499 5350
+ 15297 2018
+ 15298 933
+ 3505 5350
+ 15300 2018
+ 15301 943
= 15299 15302
imp 15303 95
imp 15296 15304
imp 15305 95
+ 14831 263
+ 14836 20
+ 15307 15308
+ 14837 265
+ 14830 128
+ 15310 15311
= 15309 15312
+ 15298 268
+ 15314 1990
+ 15301 143
+ 15316 1993
= 15315 15317
imp 15318 95
imp 15313 15319
imp 15320 95
imp 274 15321
imp 15306 15322
all 15323
all 15324
all 15325
all 15326
all 15327
all 15328
all 15329
all 15330
all 15331
+ 14861 913
* 846 623
* 839 630
+ 15334 15335
+ 15336 2018
+ 15337 14860
= 15333 15338
+ 3725 5583
+ 15340 2018
+ 15341 933
+ 3731 5583
+ 15343 2018
+ 15344 943
= 15342 15345
imp 15346 95
imp 15339 15347
imp 15348 95
+ 14861 263
+ 15350 1983
+ 15337 265
+ 14860 128
+ 15352 15353
= 15351 15354
+ 15341 268
+ 15356 1990
+ 15344 143
+ 15358 1993
= 15357 15359
imp 15360 95
imp 15355 15361
imp 15362 95
imp 274 15363
imp 15349 15364
all 15365
all 15366
all 15367
all 15368
all 15369
all 15370
all 15371
all 15372
all 15373
all 15374
* 841 625
+ 15376 14859
+ 15377 2018
+ 15378 913
* 839 625
* 841 623
+ 15380 15381
+ 15382 2018
+ 15383 922
= 15379 15384
+ 3942 5834
+ 15386 2018
+ 15387 933
+ 3948 5834
+ 15389 2018
+ 15390 943
= 15388 15391
imp 15392 95
imp 15385 15393
imp 15394 95
+ 15378 263
+ 15396 1983
+ 15383 265
+ 15398 1986
= 15397 15399
+ 15387 268
+ 15401 1990
+ 15390 143
+ 15403 1993
= 15402 15404
imp 15405 95
imp 15400 15406
imp 15407 95
imp 274 15408
imp 15395 15409
all 15410
all 15411
all 15412
all 15413
all 15414
all 15415
all 15416
all 15417
all 15418
all 15419
all 15420
* 548 602
+ 15422 15376
+ 15423 2018
+ 15424 913
* 841 602
* 548 625
+ 15426 15427
+ 15428 2018
+ 15429 922
= 15425 15430
+ 4179 6107
+ 15432 2018
+ 15433 933
= 15434 1977
imp 15435 95
imp 15431 15436
imp 15437 95
+ 15424 263
+ 15439 1983
+ 15429 265
+ 15441 1986
= 15440 15442
+ 15433 268
+ 15444 1990
= 15445 1994
imp 15446 95
imp 15443 15447
imp 15448 95
imp 274 15449
imp 15438 15450
all 15451
all 15452
all 15453
all 15454
all 15455
all 15456
all 15457
all 15458
all 15459
all 15460
all 15461
all 15462
* 546 604
+ 15464 15422
+ 15465 2018
+ 15466 913
* 548 604
* 546 602
+ 15468 15469
+ 15470 2018
+ 15471 922
= 15467 15472
imp 15473 1979
imp 15474 95
+ 15466 263
+ 15476 1983
+ 15471 265
+ 15478 1986
= 15477 15479
imp 15480 1996
imp 15481 95
imp 274 15482
imp 15475 15483
all 15484
all 15485
all 15486
all 15487
all 15488
all 15489
all 15490
all 15491
all 15492
all 15493
all 15494
all 15495
all 15496
* 543 597
+ 15498 15464
+ 15499 2018
+ 15500 913
= 15501 1974
imp 15502 1979
imp 15503 95
+ 15500 263
+ 15505 1983
= 15506 1987
imp 15507 1996
imp 15508 95
imp 274 15509
imp 15504 15510
all 15511
all 15512
all 15513
all 15514
all 15515
all 15516
all 15517
all 15518
all 15519
all 15520
all 15521
all 15522
all 15523
all 15524
spec 2015 14447 2377
spec 15525 14451 15526
spec 15497 14457 15527
spec 15463 14463 15528
spec 15421 2966 15529
spec 15375 2972 15530
spec 15332 1 15531
spec 15293 1 15532
spec 15257 14448 15533
spec 15224 14452 15534
spec 15189 14459 15535
spec 15155 14465 15536
spec 15120 2090 15537
spec 15086 2103 15538
spec 15056 1 15539
spec 15032 1 15540
+ 14005 309
+ 15542 2018
+ 2487 372
+ 15543 15544
+ 15544 2018
+ 15546 15542
= 15545 15547
+ 3273 54
+ 3392 15549
+ 15550 2018
+ 15551 1
+ 3388 15549
+ 15553 2018
+ 15554 1
= 15552 15555
imp 15556 95
imp 15548 15557
imp 15558 95
+ 373 2018
+ 15560 377
+ 377 2018
+ 15562 373
= 15561 15563
+ 2070 2025
+ 15565 2018
+ 15566 1
+ 2057 2025
+ 15568 2018
+ 15569 1
= 15567 15570
imp 15571 95
imp 15564 15572
imp 15573 95
all 15574
+ 1849 76
+ 15576 2018
+ 75 2269
+ 15577 15578
+ 15578 2018
+ 15580 15576
= 15579 15581
+ 2081 1926
+ 15583 2025
+ 15584 2018
+ 15585 1
+ 1926 2081
+ 15587 2025
+ 15588 2018
+ 15589 1
= 15586 15590
imp 15591 95
imp 15582 15592
imp 15593 95
all 15594
all 15595
spec 2039 128 2377
spec 15596 20 15597
spec 15575 922 15598
spec 15559 913 15599
mp 15007 15541 15600
+ 2591 65
+ 15602 2018
+ 2599 76
+ 15603 15604
+ 15604 2018
+ 15606 15602
= 15605 15607
+ 2570 54
+ 2385 15609
+ 15610 2018
+ 15611 1
+ 2381 15609
+ 15613 2018
+ 15614 1
= 15612 15615
imp 15616 95
imp 15608 15617
imp 15618 95
spec 2037 943 13600
spec 15619 933 15620
mp 14998 15601 15621
mp 14905 14989 15622
= 14912 0
+ 2584 2498
+ 2488 15625
+ 2591 15626
+ 2088 15627
+ 2102 15628
+ 2101 15629
+ 2089 15630
= 0 14913
= 14913 0
+ 2102 2972
+ 2101 15634
+ 2591 2498
+ 2088 15636
+ 2089 15637
+ 15635 15638
+ 2072 14418
+ 2599 15640
+ 2498 14005
+ 2591 15642
+ 2088 15643
+ 15641 15644
= 15645 0
+ 2089 15629
+ 2101 15647
+ 2088 0
+ 2599 15649
+ 2599 0
+ 2088 15651
= 15650 15652
+ 2488 11
+ 2488 0
+ 8 15655
= 15654 15656
all 15657
spec 37 2101 2377
spec 15658 2089 15659
spec 15653 15629 15660
+ 15634 15638
+ 2101 15662
+ 15640 15644
+ 2599 15664
= 15665 15651
= 15664 0
+ 2089 15628
+ 2102 15668
+ 2072 15649
+ 2088 12016
= 15670 15671
+ 2584 11
+ 2584 0
+ 8 15674
= 15673 15675
all 15676
spec 37 2102 2377
spec 15677 2089 15678
spec 15672 15628 15679
+ 2972 15638
+ 2102 15681
+ 14418 15644
+ 2072 15683
= 15684 12016
= 15683 0
+ 2591 15625
+ 2088 15687
+ 2089 15688
+ 2488 15689
+ 2096 14005
+ 2498 15691
+ 2591 15692
+ 2088 15693
+ 2487 15694
= 15695 0
+ 2488 15688
+ 2089 15697
+ 2487 15693
+ 2088 15699
= 15700 15649
= 15699 0
+ 2488 15687
+ 2088 15703
+ 2487 15692
+ 2591 15705
+ 2591 0
= 15706 15707
+ 2498 0
+ 2487 15709
+ 2487 0
+ 2498 15711
= 15710 15712
+ 2505 11
+ 2505 0
+ 8 15715
= 15714 15716
all 15717
spec 37 2488 2377
spec 15718 2591 15719
spec 15713 15625 15720
refl 15704
law 15722
subst 15708 15703 15627 15721 15723
+ 2487 15707
+ 2591 15711
= 15725 15726
spec 15718 2088 15719
spec 15727 15687 15728
subst 15702 15704 15628 15724 15729
refl 15698
law 15731
subst 15701 15697 15628 15730 15732
+ 2487 15649
+ 2088 15711
= 15734 15735
spec 15718 2089 15719
spec 15736 15688 15737
subst 15696 15698 15668 15733 15738
+ 2584 15638
+ 2488 15740
+ 2096 15644
+ 2487 15742
= 15743 15711
= 15742 0
+ 2584 15637
+ 2089 15746
+ 2096 15643
+ 2088 15748
= 15749 15649
= 15748 0
+ 2584 15636
+ 2088 15752
+ 2096 15642
+ 2591 15754
= 15755 15707
+ 2096 15709
+ 2096 0
+ 2498 15758
= 15757 15759
+ 13999 11
+ 13999 0
+ 8 15762
= 15761 15763
all 15764
spec 37 2584 2377
spec 15765 2591 15766
spec 15760 2498 15767
refl 15753
law 15769
subst 15756 15752 15687 15768 15770
+ 2096 15707
+ 2591 15758
= 15772 15773
spec 15765 2088 15766
spec 15774 15636 15775
subst 15751 15753 15688 15771 15776
refl 15747
law 15778
subst 15750 15746 15688 15777 15779
+ 2096 15649
+ 2088 15758
= 15781 15782
spec 15765 2089 15766
spec 15783 15637 15784
subst 15745 15747 15689 15780 15785
refl 15741
law 15787
subst 15744 15740 15689 15786 15788
+ 14418 0
+ 2487 15758
= 15790 15791
+ 2505 8
+ 15793 0
= 15794 15714
all 15795
spec 26 2488 2377
spec 15796 2584 15797
spec 15792 15638 15798
subst 15686 15741 15690 15789 15799
subst 15686 15690 15668 15739 15800
refl 15682
law 15802
subst 15685 15681 15668 15801 15803
+ 15640 0
+ 2072 15790
= 15805 15806
+ 2584 8
+ 15808 0
= 15809 15673
all 15810
spec 26 2102 2377
spec 15811 2972 15812
spec 15807 15638 15813
subst 15667 15682 15669 15804 15814
subst 15667 15669 15647 15680 15815
refl 15663
law 15817
subst 15666 15662 15647 15816 15818
+ 15641 0
+ 2599 15805
= 15820 15821
+ 2488 8
+ 15823 0
= 15824 15654
all 15825
spec 26 2101 2377
spec 15826 15634 15827
spec 15822 15638 15828
subst 15646 15663 15648 15819 15829
subst 15646 15648 15631 15661 15830
+ 15635 14473
+ 15641 14491
= 15833 15820
= 14491 0
+ 2089 2088
+ 15636 15836
+ 2088 2591
+ 15642 15838
= 15839 0
+ 2088 2498
+ 2089 15841
+ 2591 15842
+ 2591 14005
+ 2088 15844
+ 2498 15845
= 15846 0
+ 2591 15841
+ 2089 15848
+ 2498 15844
+ 2088 15850
= 15851 15649
+ 2498 15707
+ 2591 15709
= 15853 15854
+ 14005 11
+ 14005 0
+ 8 15857
= 15856 15858
all 15859
spec 37 2591 2377
spec 15860 2088 15861
spec 15855 2498 15862
refl 15849
law 15864
subst 15852 15848 15637 15863 15865
+ 2498 15649
+ 2088 15709
= 15867 15868
spec 15860 2089 15861
spec 15869 15841 15870
subst 15847 15849 15638 15866 15871
+ 2498 15836
+ 2591 15873
+ 14005 15838
+ 2498 15875
= 15876 15709
= 15875 0
+ 2498 2088
+ 2089 15879
+ 14005 2591
+ 2088 15881
= 15882 15649
+ 0 14005
= 15857 15884
spec 18 2498 2377
spec 15885 2088 15886
refl 15880
law 15888
subst 15883 15879 15841 15887 15889
+ 14005 15649
+ 2088 15857
= 15891 15892
+ 2517 11
+ 2517 0
+ 8 15895
= 15894 15896
all 15897
spec 37 2498 2377
spec 15898 2089 15899
spec 15893 2088 15900
subst 15878 15880 15842 15890 15901
refl 15874
law 15903
subst 15877 15873 15842 15902 15904
+ 15642 0
+ 2498 15857
= 15906 15907
+ 14005 8
+ 15909 0
= 15910 15856
all 15911
spec 26 2591 2377
spec 15912 2498 15913
spec 15908 15836 15914
subst 15840 15874 15843 15905 15915
subst 15840 15843 15638 15872 15916
+ 15636 2090
+ 15642 14414
= 15919 15906
+ 0 2591
= 15707 15921
spec 18 2088 2377
spec 15922 2089 15923
refl 15918
law 15925
subst 15920 2090 15836 15924 15926
+ 0 14414
= 14491 15928
spec 15885 2591 15886
refl 14473
law 15931
subst 15929 2966 15636 15930 15932
subst 15835 15918 15837 15927 15933
subst 15835 15837 15638 15917 15934
refl 15832
law 15936
subst 15834 14473 15638 15935 15937
+ 0 14491
= 14913 15939
= 14487 0
+ 2102 2584
+ 2101 15942
+ 2488 15943
+ 2072 2096
+ 2599 15945
+ 2487 15946
= 15947 0
+ 2488 15942
+ 2101 15949
+ 2487 15945
+ 2599 15951
= 15952 15651
+ 2487 12016
+ 2072 15711
= 15954 15955
spec 15718 2102 15719
spec 15956 2584 15957
refl 15950
law 15959
subst 15953 15949 15634 15958 15960
+ 2487 15651
+ 2599 15711
= 15962 15963
spec 15718 2101 15719
spec 15964 15942 15965
subst 15948 15950 15635 15961 15966
+ 2584 2103
+ 2488 15968
+ 2096 14420
+ 2487 15970
= 15971 15711
= 15970 0
+ 2584 2102
+ 2101 15974
+ 2096 2072
+ 2599 15976
= 15977 15651
+ 0 2096
= 15758 15979
spec 18 2584 2377
spec 15980 2102 15981
refl 15975
law 15983
subst 15978 15974 15942 15982 15984
+ 2096 15651
+ 2599 15758
= 15986 15987
spec 15765 2101 15766
spec 15988 2102 15989
subst 15973 15975 15943 15985 15990
refl 15969
law 15992
subst 15972 15968 15943 15991 15993
spec 15792 2103 15798
subst 15941 15969 15944 15994 15995
subst 15941 15944 15635 15967 15996
refl 14896
law 15998
subst 15940 14475 15635 15997 15999
subst 15633 15832 15639 15938 16000
subst 15633 15639 15631 15831 16001
subst 15632 14896 15631 16002 15999
+ 15638 15635
+ 15644 15641
= 16005 0
+ 15637 15635
+ 2089 16007
+ 15643 15641
+ 2088 16009
= 16010 15649
= 16009 0
+ 2102 15627
+ 2101 16013
+ 2088 16014
+ 2487 15691
+ 2498 16016
+ 2072 16017
+ 2599 16018
+ 2591 16019
= 16020 0
+ 2088 16013
+ 2101 16022
+ 2591 16018
+ 2599 16024
= 16025 15651
+ 2591 12016
+ 2072 15707
= 16027 16028
+ 2498 11
+ 8 15709
= 16030 16031
all 16032
spec 37 2088 2377
spec 16033 2102 16034
spec 16029 15627 16035
refl 16023
law 16037
subst 16026 16022 15629 16036 16038
+ 2591 15651
+ 2599 15707
= 16040 16041
spec 16033 2101 16034
spec 16042 16013 16043
subst 16021 16023 15630 16039 16044
+ 15636 15635
+ 2088 16046
+ 15642 15641
+ 2591 16048
= 16049 15707
= 16048 0
+ 2102 15626
+ 2101 16052
+ 2591 16053
+ 2072 16016
+ 2599 16055
+ 2498 16056
= 16057 0
+ 2591 16052
+ 2101 16059
+ 2498 16055
+ 2599 16061
= 16062 15651
+ 2498 12016
+ 2072 15709
= 16064 16065
spec 15860 2102 15861
spec 16066 15626 16067
refl 16060
law 16069
subst 16063 16059 16013 16068 16070
+ 2498 15651
+ 2599 15709
= 16072 16073
spec 15860 2101 15861
spec 16074 16052 16075
subst 16058 16060 16014 16071 16076
+ 2498 15635
+ 2591 16078
+ 14005 15641
+ 2498 16080
= 16081 15709
= 16080 0
+ 2498 15634
+ 2101 16084
+ 14005 15640
+ 2599 16086
= 16087 15651
= 16086 0
+ 2498 2972
+ 2102 16090
+ 14005 14418
+ 2072 16092
= 16093 12016
= 16092 0
+ 2498 2584
+ 2488 16096
+ 14005 2096
+ 2487 16098
= 16099 15711
spec 15885 2584 15886
refl 16097
law 16102
subst 16100 16096 15625 16101 16103
+ 14005 15711
+ 2487 15857
= 16105 16106
spec 15898 2488 15899
spec 16107 2584 16108
subst 16095 16097 15626 16104 16109
refl 16091
law 16111
subst 16094 16090 15626 16110 16112
+ 14005 12016
+ 2072 15857
= 16114 16115
spec 15898 2102 15899
spec 16116 2972 16117
subst 16089 16091 16052 16113 16118
refl 16085
law 16120
subst 16088 16084 16052 16119 16121
+ 14005 15651
+ 2599 15857
= 16123 16124
spec 15898 2101 15899
spec 16125 15634 16126
subst 16083 16085 16053 16122 16127
refl 16079
law 16129
subst 16082 16078 16053 16128 16130
spec 15908 15635 15914
subst 16051 16079 16054 16131 16132
subst 16051 16054 16014 16077 16133
refl 16047
law 16135
subst 16050 16046 16014 16134 16136
+ 15643 0
+ 2591 15906
= 16138 16139
+ 2498 8
+ 16141 0
= 16142 16030
all 16143
spec 26 2088 2377
spec 16144 15636 16145
spec 16140 15635 16146
subst 16012 16047 16015 16137 16147
subst 16012 16015 15630 16045 16148
refl 16008
law 16150
subst 16011 16007 15630 16149 16151
+ 15644 0
+ 2088 16138
= 16153 16154
+ 2591 8
+ 16156 0
+ 2591 11
= 16157 16158
all 16159
spec 26 2089 2377
spec 16160 15637 16161
spec 16155 15635 16162
subst 16006 16008 15631 16152 16163
+ 15638 14475
+ 15644 14487
= 16166 16153
refl 16165
law 16168
subst 16167 14475 15635 15997 16169
+ 0 14487
= 14912 16171
refl 14895
law 16173
subst 16172 14473 15638 15935 16174
subst 15624 16165 16004 16170 16175
subst 15624 16004 15631 16164 16176
subst 15624 15631 14896 16003 16177
mp 14897 2377 16178
mp 9810 16179 10089
intro 16180
mp 14899 15623 16181
mp 14484 14894 16182
* 263 14113
+ 16184 2056
+ 16185 14158
+ 16186 1
* 268 14113
+ 16188 2080
+ 16189 14155
+ 16190 57
= 16187 16191
+ 14473 16190
+ 14475 16186
= 16193 16194
+ 844 922
* 265 16196
+ 16197 2638
* 268 9486
+ 16199 2080
+ 16198 16200
+ 14491 16201
* 933 16196
+ 16203 2081
+ 14168 2056
+ 16204 16205
+ 14487 16206
= 16202 16207
+ 16206 0
+ 16201 57
= 16209 16210
+ 14491 0
= 16212 14507
imp 16211 16213
imp 16208 16214
+ 846 844
* 263 16216
+ 16217 2568
* 265 14113
+ 16219 2638
+ 16218 16220
+ 14527 16221
* 943 16216
+ 16223 2080
* 933 14113
+ 16225 2081
+ 16224 16226
+ 14524 16227
= 16222 16228
+ 16227 0
+ 16221 8
= 16230 16231
+ 14527 0
+ 14524 8
= 16233 16234
imp 16232 16235
imp 16229 16236
all 16237
+ 839 846
* 913 16239
+ 16240 2638
* 943 16196
+ 16242 2080
+ 16241 16243
+ 14556 16244
= 14570 16245
+ 16244 0
= 16247 21
+ 14559 0
+ 14556 8
= 16249 16250
imp 16248 16251
imp 16246 16252
all 16253
all 16254
+ 14592 0
+ 14589 8
= 16256 16257
imp 247 16258
imp 14605 16259
all 16260
all 16261
all 16262
= 14643 295
+ 14628 0
= 16265 270
imp 247 16266
imp 16264 16267
all 16268
all 16269
all 16270
all 16271
spec 303 14473 2377
spec 16272 14475 16273
spec 16263 16186 16274
spec 16255 16190 16275
spec 16238 57 16276
spec 16215 1 16277
+ 2966 16189
+ 2972 16185
= 16279 16280
+ 14412 16198
+ 14418 16204
= 16282 16283
+ 14414 0
+ 14420 16205
= 16285 16286
+ 16198 0
+ 14491 16288
= 16289 16207
imp 16287 16290
imp 16284 16291
+ 14048 16218
+ 14053 16224
= 16293 16294
+ 2966 0
+ 2972 8
= 16296 16297
+ 16218 0
+ 14527 16299
+ 16224 8
+ 14524 16301
= 16300 16302
imp 16298 16303
imp 16295 16304
all 16305
* 933 16239
+ 16307 2567
+ 14347 16308
+ 14353 16241
= 16309 16310
+ 14412 0
= 16312 21
+ 16308 0
+ 14559 16314
+ 16241 8
+ 15074 16316
= 16315 16317
imp 16313 16318
imp 16311 16319
all 16320
all 16321
+ 841 839
* 943 16323
+ 16324 2951
+ 2877 16325
* 922 16323
+ 16327 2568
+ 2885 16328
= 16326 16329
+ 16325 0
+ 15107 16331
+ 16328 8
+ 15105 16333
= 16332 16334
imp 247 16335
imp 16330 16336
all 16337
all 16338
all 16339
+ 14273 143
+ 548 841
* 844 16342
+ 16343 2567
+ 14279 16344
= 16341 16345
+ 15140 144
+ 16344 8
+ 15138 16348
= 16347 16349
imp 247 16350
imp 16346 16351
all 16352
all 16353
all 16354
all 16355
+ 14231 143
+ 14237 268
= 16357 16358
+ 15172 144
+ 15170 351
= 16360 16361
imp 247 16362
imp 16359 16363
all 16364
all 16365
all 16366
all 16367
all 16368
+ 14705 143
= 16370 346
+ 15206 144
= 16372 352
imp 247 16373
imp 16371 16374
all 16375
all 16376
all 16377
all 16378
all 16379
all 16380
spec 362 2966 2377
spec 16381 2972 16382
spec 16369 16185 16383
spec 16356 16189 16384
spec 16340 2090 16385
spec 16322 2103 16386
spec 16306 14158 16387
spec 16292 14155 16388
mp 16281 16389 2377
mp 14160 16390 2377
mp 16195 16278 16391
+ 16206 1
= 16393 0
* 14113 263
* 9423 265
+ 16395 16396
* 16196 933
* 9486 263
+ 16398 16399
= 16400 0
* 14113 268
* 9423 143
+ 16402 16403
+ 16404 57
* 16196 265
* 9486 268
+ 16406 16407
+ 16408 57
= 16409 0
+ 2097 2083
+ 9671 16411
+ 11266 16412
+ 57 16413
= 0 16210
= 16210 0
+ 16413 57
+ 2067 13993
+ 2097 16418
+ 11540 16419
+ 16420 57
= 16421 0
+ 57 16412
+ 11266 16423
+ 11540 462
+ 57 11542
= 16425 16426
+ 2053 11
+ 2053 0
+ 8 16429
= 16428 16430
all 16431
spec 37 11266 2377
spec 16432 57 16433
spec 16427 16412 16434
+ 16412 57
+ 11266 16436
+ 16419 57
+ 11540 16438
= 16439 11542
= 16438 0
+ 57 16411
+ 9671 16442
+ 2097 462
+ 2097 0
+ 57 16445
= 16444 16446
+ 2067 11
+ 2067 0
+ 8 16449
= 16448 16450
all 16451
spec 37 9671 2377
spec 16452 57 16453
spec 16447 16411 16454
+ 16411 57
+ 9671 16456
+ 16418 57
+ 2097 16458
= 16459 16445
= 16458 0
+ 57 2083
+ 2097 16462
+ 2067 462
+ 57 16449
= 16464 16465
+ 13988 11
+ 13988 0
+ 8 16468
= 16467 16469
all 16470
spec 37 2097 2377
spec 16471 57 16472
spec 16466 2083 16473
+ 2083 57
+ 2097 16475
+ 13993 57
+ 2067 16477
= 16478 16449
+ 13993 0
+ 0 13993
= 16480 16481
spec 18 2083 2377
spec 16482 57 16483
refl 16476
law 16485
subst 16479 16475 16462 16484 16486
+ 16418 0
+ 2067 16480
= 16488 16489
+ 13988 8
+ 16491 0
= 16492 16467
all 16493
spec 26 2097 2377
spec 16494 2083 16495
spec 16490 57 16496
subst 16461 16476 16463 16487 16497
subst 16461 16463 16442 16474 16498
refl 16457
law 16500
subst 16460 16456 16442 16499 16501
+ 16419 0
+ 2097 16488
= 16503 16504
+ 2067 8
+ 16506 0
= 16507 16448
all 16508
spec 26 9671 2377
spec 16509 16411 16510
spec 16505 57 16511
subst 16441 16457 16443 16502 16512
subst 16441 16443 16423 16455 16513
refl 16437
law 16515
subst 16440 16436 16423 16514 16516
+ 16420 0
+ 11540 16503
= 16518 16519
+ 2053 8
+ 16521 0
= 16522 16428
all 16523
spec 26 11266 2377
spec 16524 16412 16525
spec 16520 57 16526
subst 16422 16437 16424 16517 16527
subst 16422 16424 16414 16435 16528
= 16210 13777
= 16201 0
+ 11266 9671
+ 16411 16532
+ 11540 2097
+ 16418 16534
= 16535 0
+ 9671 2083
+ 11266 16537
+ 2097 16538
+ 2097 13993
+ 11540 16540
+ 2067 16541
= 16542 0
+ 2097 16537
+ 11266 16544
+ 2067 16540
+ 11540 16546
= 16547 11542
+ 2067 16445
+ 2097 16449
= 16549 16550
spec 16471 9671 16472
spec 16551 2083 16552
refl 16545
law 16554
subst 16548 16544 16412 16553 16555
+ 2067 11542
+ 11540 16449
= 16557 16558
spec 16471 11266 16472
spec 16559 16537 16560
subst 16543 16545 16413 16556 16561
+ 2083 16532
+ 2097 16563
+ 13993 16534
+ 2067 16565
= 16566 16449
= 16565 0
+ 2083 9671
+ 11266 16569
+ 13993 2097
+ 11540 16571
= 16572 11542
spec 16482 9671 16483
refl 16570
law 16575
subst 16573 16569 16537 16574 16576
+ 13993 11542
+ 11540 16480
= 16578 16579
+ 2494 11
+ 2494 0
+ 8 16582
= 16581 16583
all 16584
spec 37 2083 2377
spec 16585 11266 16586
spec 16580 9671 16587
subst 16568 16570 16538 16577 16588
refl 16564
law 16590
subst 16567 16563 16538 16589 16591
spec 16490 16532 16496
subst 16536 16564 16539 16592 16593
subst 16536 16539 16413 16562 16594
+ 16411 14155
+ 16418 16200
= 16597 16488
= 16200 0
+ 16532 1
add0 16532
law 16601
+ 16532 2081
+ 16534 2080
+ 16534 0
= 16604 16605
mul0 265
law 16607
refl 16603
law 16609
subst 16606 2081 1 16608 16610
+ 0 2080
= 16200 16612
= 16199 0
+ 933 943
* 143 16615
* 268 1953
+ 11540 376
= 16617 16618
* 265 11
+ 1849 2269
= 16620 16621
all 16622
spec 80 143 2377
spec 16623 933 16624
spec 16619 943 16625
= 16199 376
= 13288 13290
spec 18 943 2377
spec 16628 933 16629
refl 14154
law 16631
subst 16627 9423 16615 16630 16632
subst 16614 16616 16532 16626 16633
refl 14155
law 16635
subst 16613 14154 16532 16634 16636
subst 16599 16603 16600 16611 16637
subst 16599 16600 16532 16602 16638
refl 16596
law 16640
subst 16598 14155 16532 16639 16641
+ 0 16200
= 16201 16643
= 16198 0
+ 16411 1
add0 16411
law 16647
+ 16411 2080
+ 16418 2638
= 16650 16488
mul0 263
law 16652
refl 16649
law 16654
subst 16651 2080 1 16653 16655
+ 0 2638
= 16198 16657
= 16197 0
+ 913 922
* 268 16660
+ 922 0
* 265 16662
+ 2067 2269
= 16663 16664
* 263 11
+ 1242 1244
= 16666 16667
all 16668
spec 80 268 2377
spec 16669 913 16670
spec 16665 922 16671
= 16197 2269
+ 844 0
+ 0 844
= 16674 16675
spec 18 922 2377
spec 16676 913 16677
refl 16188
law 16679
subst 16673 14113 16660 16678 16680
subst 16659 16661 16411 16672 16681
refl 16189
law 16683
subst 16658 16188 16411 16682 16684
subst 16645 16649 16646 16656 16685
subst 16645 16646 16411 16648 16686
refl 16190
law 16688
subst 16644 16189 16411 16687 16689
subst 16531 16596 16533 16642 16690
subst 16531 16533 16413 16595 16691
refl 16191
law 16693
subst 16530 16190 16413 16692 16694
subst 16416 16417 16414 16529 16695
subst 16415 16191 16414 16696 16694
= 16409 13777
= 16408 0
+ 16411 16403
+ 16418 16407
= 16701 16488
= 16407 0
* 16615 143
+ 943 913
* 16705 268
= 16706 0
+ 11246 9672
* 943 268
* 913 268
+ 16709 16710
= 16711 0
+ 11266 9672
+ 11540 16710
= 16714 11542
* 913 0
= 16716 2604
spec 72 943 2377
spec 16717 143 16718
refl 16713
law 16720
subst 16715 9672 9671 16719 16721
+ 0 16710
= 16711 16723
* 943 0
= 16725 2101
spec 72 933 2377
spec 16726 143 16727
refl 16708
law 16729
subst 16724 11246 11266 16728 16730
subst 16712 16713 16532 16722 16731
* 16705 0
+ 16725 16716
= 16733 16734
+ 913 8
* 16736 0
+ 16716 65
= 16737 16738
all 16739
spec 86 933 2377
spec 16740 943 16741
spec 16735 143 16742
subst 16707 16708 16532 16732 16743
= 16407 1922
refl 16403
law 16746
subst 16745 9423 16615 16630 16747
subst 16703 16704 16532 16744 16748
refl 16700
law 16750
subst 16702 16403 16532 16749 16751
+ 0 16407
= 16408 16753
= 16406 0
* 16660 268
+ 922 844
* 16757 265
= 16758 0
* 922 268
+ 16710 16760
* 922 265
* 844 265
+ 16762 16763
= 16764 0
+ 2097 16760
+ 2067 16763
= 16767 16449
= 1062 2521
spec 72 922 2377
spec 16769 268 16770
refl 16766
law 16772
subst 16768 16760 2083 16771 16773
+ 0 16763
= 16764 16775
* 922 0
= 16777 2510
spec 72 913 2377
spec 16778 268 16779
refl 16761
law 16781
subst 16776 16710 2097 16780 16782
subst 16765 16766 16411 16774 16783
* 16757 0
+ 16777 1062
= 16785 16786
+ 844 8
* 16788 0
+ 1062 65
= 16789 16790
all 16791
spec 86 913 2377
spec 16792 922 16793
spec 16787 268 16794
subst 16759 16761 16411 16784 16795
= 16406 2283
refl 16402
law 16798
subst 16797 14113 16660 16678 16799
subst 16755 16756 16411 16796 16800
refl 16404
law 16802
subst 16754 16402 16411 16801 16803
subst 16699 16700 16533 16752 16804
subst 16699 16533 16413 16595 16805
refl 16405
law 16807
subst 16698 16404 16413 16806 16808
subst 16410 16417 16414 16529 16809
subst 16410 16414 16191 16697 16810
subst 16401 16405 16191 16811 2377
* 265 933
* 265 943
+ 2068 2052
+ 16814 16815
+ 16813 16816
= 0 16400
+ 16813 16814
+ 16815 16819
* 933 922
* 933 844
+ 16821 16822
* 263 943
+ 16824 2068
+ 16823 16825
= 16826 0
+ 16814 2052
+ 16813 16828
+ 2068 16829
+ 2068 16822
+ 16824 16831
+ 16821 16832
= 16833 0
+ 2068 16828
+ 16813 16835
+ 16821 16831
+ 16824 16837
+ 16824 0
= 16838 16839
+ 2068 0
+ 16821 16841
+ 16821 0
+ 2068 16843
= 16842 16844
* 943 844
+ 16846 11
+ 16846 0
+ 8 16848
= 16847 16849
all 16850
spec 37 2068 2377
spec 16851 16814 16852
spec 16845 2052 16853
refl 16836
law 16855
subst 16840 16835 16816 16854 16856
+ 16821 16839
+ 16824 16843
= 16858 16859
spec 16851 16813 16852
spec 16860 16828 16861
subst 16834 16836 16817 16857 16862
+ 2052 16819
+ 2068 16864
+ 16822 16825
+ 16821 16866
= 16867 16843
= 16866 0
+ 2052 16814
+ 16813 16870
+ 16822 2068
+ 16824 16872
= 16873 16839
+ 16822 0
+ 0 16822
= 16875 16876
spec 18 2052 2377
spec 16877 16814 16878
refl 16871
law 16880
subst 16874 16870 16828 16879 16881
+ 16822 16839
+ 16824 16875
= 16883 16884
* 943 846
+ 16886 11
+ 16886 0
+ 8 16888
= 16887 16889
all 16890
spec 37 2052 2377
spec 16891 16813 16892
spec 16885 16814 16893
subst 16869 16871 16829 16882 16894
refl 16865
law 16896
subst 16868 16864 16829 16895 16897
+ 16823 0
+ 16821 16875
= 16899 16900
+ 16846 8
+ 16902 0
= 16903 16847
all 16904
spec 26 2068 2377
spec 16905 2052 16906
spec 16901 16819 16907
subst 16827 16865 16830 16898 16908
subst 16827 16830 16817 16863 16909
+ 16815 16396
+ 16823 16399
= 16912 16899
= 16399 0
* 16615 265
* 16705 263
= 16916 0
* 933 265
* 943 265
+ 16918 16919
* 943 263
* 913 263
+ 16921 16922
= 16923 0
+ 16813 16919
+ 16824 16922
= 16926 16839
spec 16717 265 16718
refl 16925
law 16929
subst 16927 16919 16814 16928 16930
+ 0 16922
= 16923 16932
spec 16726 265 16727
refl 16920
law 16935
subst 16933 16918 16813 16934 16936
subst 16924 16925 16819 16931 16937
spec 16735 265 16742
subst 16917 16920 16819 16938 16939
= 16399 2273
refl 16396
law 16942
subst 16941 9423 16615 16630 16943
subst 16914 16915 16819 16940 16944
refl 16911
law 16946
subst 16913 16396 16819 16945 16947
+ 0 16399
= 16400 16949
= 16398 0
* 16660 263
* 16757 933
= 16953 0
* 922 263
+ 16922 16955
* 922 933
* 844 933
+ 16957 16958
= 16959 0
+ 2068 16955
+ 16821 16958
= 16962 16843
spec 16769 263 16770
refl 16961
law 16965
subst 16963 16955 2052 16964 16966
+ 0 16958
= 16959 16968
spec 16778 263 16779
refl 16956
law 16971
subst 16969 16922 2068 16970 16972
subst 16960 16961 16815 16967 16973
spec 16787 263 16794
subst 16954 16956 16815 16974 16975
= 16398 2089
refl 16395
law 16978
subst 16977 14113 16660 16678 16979
subst 16951 16952 16815 16976 16980
refl 16397
law 16982
subst 16950 16395 16815 16981 16983
subst 16401 16911 16820 16948 16984
subst 16401 16820 16817 16910 16985
subst 16818 16397 16817 16986 16983
+ 16817 1
add0 16817
law 16989
= 16393 2
= 16206 0
+ 16815 14158
+ 16823 16205
= 16994 16899
= 16205 0
+ 16819 1
add0 16819
law 16998
+ 16819 2055
+ 16825 2056
+ 16825 0
= 17001 17002
mul0 143
law 17004
refl 17000
law 17006
subst 17003 2055 1 17005 17007
+ 0 2056
= 16205 17009
= 14168 0
* 265 16615
* 263 1953
+ 16824 1244
= 17013 17014
* 933 11
+ 11951 1821
= 17016 17017
all 17018
spec 80 265 2377
spec 17019 933 17020
spec 17015 943 17021
= 14168 1244
refl 14157
law 17024
subst 17023 9423 16615 16630 17025
subst 17011 17012 16819 17022 17026
refl 14158
law 17028
subst 17010 14157 16819 17027 17029
subst 16996 17000 16997 17008 17030
subst 16996 16997 16819 16999 17031
refl 16993
law 17033
subst 16995 14158 16819 17032 17034
+ 0 16205
= 16206 17036
= 16204 0
+ 16815 1
add0 16815
law 17040
+ 16815 2056
+ 16823 2081
= 17043 16899
mul0 268
law 17045
refl 17042
law 17047
subst 17044 2056 1 17046 17048
+ 0 2081
= 16204 17050
= 16203 0
* 263 16660
* 933 16662
+ 16821 1821
= 17054 17055
* 943 11
* 943 8
+ 17058 16725
= 17057 17059
all 17060
spec 80 263 2377
spec 17061 913 17062
spec 17056 922 17063
= 16203 1821
refl 16184
law 17066
subst 17065 14113 16660 16678 17067
subst 17052 17053 16815 17064 17068
refl 16185
law 17070
subst 17051 16184 16815 17069 17071
subst 17038 17042 17039 17049 17072
subst 17038 17039 16815 17041 17073
refl 16186
law 17075
subst 17037 16185 16815 17074 17076
subst 16992 16993 16820 17035 17077
subst 16992 16820 16817 16910 17078
refl 16187
law 17080
subst 16991 16186 16817 17079 17081
subst 16394 16988 16817 16990 17082
subst 16394 16817 16397 16987 17083
subst 16394 16397 16191 16812 17084
mp 16192 16392 17085
mp 14477 2377 17086
refl 1192
law 17088
mp 1193 17087 17089
intro 17090
mp 14479 16183 17091
mp 14471 14472 17092
intro 17093
mp 14445 14446 17094
intro 17095
mp 14410 14411 17096
intro 17097
mp 14384 14385 17098
intro 17099
mp 14345 14346 17100
intro 17101
mp 14313 14314 17102
intro 17103
mp 14271 14272 17104
intro 17105
mp 14227 14228 17106
intro 17107
mp 3930 2377 17108
intro 17109
gen 17110
mp 14162 2377 17111
intro 17112
dne 17113
mp 3713 2377 17114
intro 17115
gen 17116
mp 14165 14181 17117
intro 17118
dne 17119
mp 3487 2377 17120
intro 17121
gen 17122
mp 14094 2377 17123
intro 17124
dne 17125
mp 3260 2377 17126
intro 17127
gen 17128
mp 14097 14153 17129
intro 17130
dne 17131
mp 2940 2377 17132
intro 17133
gen 17134
mp 13954 2377 17135
intro 17136
dne 17137
mp 2555 2377 17138
intro 17139
gen 17140
mp 13957 2377 17141
intro 17142
dne 17143
mp 14085 2377 17144
intro 17145
gen 17146
mp 13960 2377 17147
intro 17148
dne 17149
mp 14038 2377 17150
intro 17151
gen 17152
mp 13963 13987 17153
intro 17154
dne 17155
intro 17156
intro 17157
intro 17158
gen 17159
gen 17160
gen 17161
gen 17162
mp 2142 13944 17163
intro 17164
+ 488 2018
+ 17166 481
= 17167 0
+ 490 13409
+ 13403 17169
+ 13454 17170
+ 481 2018
+ 17172 488
= 0 17173
= 17173 0
+ 13454 13409
+ 13460 17176
+ 1923 317
+ 13409 2190
+ 17178 17179
= 17180 0
+ 13454 17169
+ 13403 17182
+ 13409 0
+ 1923 17184
+ 1923 0
+ 13409 17186
= 17185 17187
+ 2197 11
+ 8 11309
= 17189 17190
all 17191
spec 37 13403 2377
spec 17192 13454 17193
spec 17188 17169 17194
+ 490 17176
+ 13403 17196
+ 317 17179
+ 1923 17198
= 17199 17186
+ 317 17184
+ 317 0
+ 13409 17202
= 17201 17203
+ 486 11
+ 486 0
+ 8 17206
= 17205 17207
all 17208
spec 37 490 2377
spec 17209 13454 17210
spec 17204 13409 17211
refl 17197
law 17213
subst 17200 17196 17182 17212 17214
+ 17178 0
+ 1923 17202
= 17216 17217
+ 2197 8
+ 17219 0
= 17220 17189
all 17221
spec 26 13403 2377
spec 17222 490 17223
spec 17218 17176 17224
subst 17181 17197 17183 17215 17225
subst 17181 17183 17171 17195 17226
+ 13460 319
+ 17178 488
= 17229 17216
= 488 0
+ 2190 0
+ 0 2190
= 17232 17233
spec 18 13409 2377
spec 17234 13454 17235
+ 13409 76
+ 2190 164
= 17238 17232
= 309 13403
spec 72 20 2377
spec 17240 0 17241
refl 17237
law 17243
subst 17239 76 13454 17242 17244
+ 0 164
= 488 17246
= 372 1916
spec 72 128 2377
spec 17248 8 17249
refl 319
law 17251
subst 17247 164 13409 17250 17252
subst 17231 17237 13455 17245 17253
subst 17231 13455 17176 17236 17254
refl 17228
law 17256
subst 17230 319 17176 17255 17257
+ 0 488
= 17173 17259
= 17172 0
+ 13460 1
add0 13460
law 17263
+ 13460 2018
+ 17178 2018
= 17266 17216
refl 17265
law 17268
subst 17267 2018 1 13796 17269
= 17172 13800
= 481 0
+ 490 13403
+ 0 317
= 17202 17274
spec 18 490 2377
spec 17275 13403 17276
+ 490 309
+ 317 375
= 17279 17202
spec 17248 0 17249
refl 17278
law 17282
subst 17280 309 13403 17281 17283
+ 0 375
= 481 17285
spec 17240 8 17241
refl 310
law 17288
subst 17286 75 490 17287 17289
subst 17272 17278 17273 17284 17290
subst 17272 17273 13460 17277 17291
refl 2021
law 17293
subst 17271 310 13460 17292 17294
subst 17261 17265 17262 17270 17295
subst 17261 17262 13460 17264 17296
refl 2022
law 17298
subst 17260 2021 13460 17297 17299
subst 17175 17228 17177 17258 17300
subst 17175 17177 17171 17227 17301
subst 17174 2022 17171 17302 17299
+ 17176 13460
+ 17179 17178
= 17305 0
+ 13409 13460
+ 13454 17307
+ 2190 17178
+ 13409 17309
= 17310 17184
= 17309 0
+ 13409 490
+ 13403 17313
+ 2190 317
+ 1923 17315
= 17316 17186
spec 17234 490 17235
refl 17314
law 17319
subst 17317 17313 17169 17318 17320
+ 2190 17186
+ 1923 17232
= 17322 17323
+ 2189 11
+ 8 12170
= 17325 17326
all 17327
spec 37 13409 2377
spec 17328 13403 17329
spec 17324 490 17330
subst 17312 17314 17170 17321 17331
refl 17308
law 17333
subst 17311 17307 17170 17332 17334
+ 17179 0
+ 13409 17232
= 17336 17337
+ 2190 8
+ 17339 0
+ 2190 11
= 17340 17341
all 17342
spec 26 13454 2377
spec 17343 13409 17344
spec 17338 13460 17345
subst 17306 17308 17171 17335 17346
+ 17176 310
+ 17179 481
= 17349 17336
refl 17348
law 17351
subst 17350 310 13460 17292 17352
+ 0 481
= 17167 17354
= 17166 0
+ 17176 1
add0 17176
law 17358
+ 17176 2018
+ 17179 2018
= 17361 17336
refl 17360
law 17363
subst 17362 2018 1 13796 17364
= 17166 13800
refl 2019
law 17367
subst 17366 319 17176 17255 17368
subst 17356 17360 17357 17365 17369
subst 17356 17357 17176 17359 17370
refl 2020
law 17372
subst 17355 2019 17176 17371 17373
subst 17168 17348 17304 17353 17374
subst 17168 17304 17171 17347 17375
subst 17168 17171 2022 17303 17376
mp 2023 2377 17377
+ 3392 13483
+ 17379 2018
+ 17380 1
= 17381 0
+ 3388 13483
+ 17383 2018
+ 17384 1
= 0 17385
= 17385 0
= 17385 2
= 17384 0
= 17384 13800
= 17383 0
+ 1 2025
+ 1 13483
= 17393 5
= 13483 0
+ 1 54
+ 1 558
= 17397 5
spec 55 0 2377
refl 17396
law 17400
subst 17398 54 1 17399 17401
+ 0 558
= 13483 17403
spec 55 8 2377
refl 2025
law 17406
subst 17404 558 1 17405 17407
subst 17395 17396 1192 17402 17408
subst 17395 1192 1 10998 17409
refl 17392
law 17411
subst 17394 2025 1 17410 17412
+ 0 13483
= 17383 17414
refl 2030
law 17416
subst 17415 2029 1 11159 17417
subst 17391 17392 1192 17413 17418
subst 17391 1192 1 10998 17419
refl 2031
law 17421
subst 17390 2030 1 17420 17422
subst 17389 13780 1192 13799 17423
subst 17389 1192 1 10998 17424
refl 2032
law 17426
subst 17388 2031 1 17425 17427
subst 17387 1192 1 10998 17428
subst 17386 2032 1 17429 17427
= 17381 2
= 17380 0
= 17380 13800
= 17379 0
= 17379 17414
refl 2026
law 17436
subst 17435 2024 1 11222 17437
subst 17434 17392 1192 17413 17438
subst 17434 1192 1 10998 17439
refl 2027
law 17441
subst 17433 2026 1 17440 17442
subst 17432 13780 1192 13799 17443
subst 17432 1192 1 10998 17444
refl 2028
law 17446
subst 17431 2027 1 17445 17447
subst 17382 1192 1 10998 17448
subst 17382 1 2032 17430 17449
mp 2033 17378 17450
intro 17451
gen 17452
gen 17453
gen 17454
gen 17455
mp 2040 17165 17456
intro 17457
+ 548 922
+ 841 844
= 17459 17460
+ 548 933
+ 17462 16662
+ 1982 1992
= 17463 17464
imp 13278 17465
imp 17461 17466
+ 546 844
+ 548 846
= 17468 17469
+ 546 943
+ 17471 16674
+ 846 8
+ 17462 17473
= 17472 17474
imp 1955 17475
imp 17470 17476
all 17477
+ 543 846
+ 546 839
= 17479 17480
+ 543 913
+ 846 0
+ 17482 17483
+ 546 20
+ 839 8
+ 17485 17486
= 17484 17487
imp 13289 17488
imp 17481 17489
all 17490
all 17491
+ 541 839
+ 543 841
= 17493 17494
+ 541 128
+ 839 0
+ 17496 17497
+ 543 20
+ 841 8
+ 17499 17500
= 17498 17501
imp 247 17502
imp 17495 17503
all 17504
all 17505
all 17506
+ 628 143
+ 541 548
= 17508 17509
+ 628 128
+ 17511 144
+ 541 20
+ 548 8
+ 17513 17514
= 17512 17515
imp 247 17516
imp 17510 17517
all 17518
all 17519
all 17520
all 17521
+ 630 143
+ 628 268
= 17523 17524
+ 630 128
+ 17526 144
+ 628 20
+ 17528 351
= 17527 17529
imp 247 17530
imp 17525 17531
all 17532
all 17533
all 17534
all 17535
all 17536
+ 623 143
= 17538 346
+ 623 128
+ 17540 144
= 17541 352
imp 247 17542
imp 17539 17543
all 17544
all 17545
all 17546
all 17547
all 17548
all 17549
spec 362 841 2377
spec 17550 839 17551
spec 17537 922 17552
spec 17522 913 17553
spec 17507 263 17554
spec 17492 265 17555
spec 17478 128 17556
spec 17467 20 17557
mp 1975 17558 2377
mp 267 17559 2377
mp 1988 2377 17560
+ 839 943
+ 846 913
= 17562 17563
+ 1985 1953
+ 1989 1983
= 17565 17566
imp 13302 17567
imp 17564 17568
+ 1982 13288
+ 922 8
+ 1985 17571
= 17570 17572
imp 13308 17573
imp 1975 17574
all 17575
+ 841 20
+ 17577 16788
= 17463 17578
imp 13314 17579
imp 17461 17580
all 17581
all 17582
+ 546 128
+ 17584 16674
+ 548 20
+ 17586 17473
= 17585 17587
imp 247 17588
imp 17470 17589
all 17590
all 17591
all 17592
+ 543 143
= 17594 17480
+ 543 128
+ 17596 144
= 17597 17487
imp 247 17598
imp 17595 17599
all 17600
all 17601
all 17602
all 17603
+ 541 143
+ 543 268
= 17605 17606
+ 17496 144
+ 17499 351
= 17608 17609
imp 247 17610
imp 17607 17611
all 17612
all 17613
all 17614
all 17615
all 17616
= 17508 346
= 17512 352
imp 247 17619
imp 17618 17620
all 17621
all 17622
all 17623
all 17624
all 17625
all 17626
spec 362 846 2377
spec 17627 844 17628
spec 17617 943 17629
spec 17604 933 17630
spec 17593 268 17631
spec 17583 143 17632
spec 17576 8 17633
spec 17569 0 17634
mp 1978 17635 2377
mp 271 17636 2377
mp 1995 17561 17637
intro 17638
intro 17639
mp 271 17640 13332
intro 17641
mp 267 17642 13340
intro 17643
mp 274 17644 2377
intro 17645
mp 1978 2377 2377
intro 17647
intro 17648
mp 1980 2377 17649
intro 17650
dne 17651
mp 1978 17646 17652
intro 17653
mp 1975 2377 2377
intro 17655
intro 17656
mp 1980 2377 17657
intro 17658
dne 17659
mp 1975 17654 17660
intro 17661
mp 1981 17662 2377
intro 17663
intro 17664
gen 17665
gen 17666
gen 17667
gen 17668
gen 17669
gen 17670
gen 17671
gen 17672
gen 17673
gen 17674
gen 17675
gen 17676
gen 17677
gen 17678
gen 17679
gen 17680
mp 2016 17458 17681
intro 17682
+ 844 263
+ 922 933
= 17684 17685
= 16674 9536
imp 13278 17687
imp 17686 17688
= 17483 16788
imp 1955 17690
imp 1978 17691
all 17692
+ 839 20
= 17694 17563
= 17497 17473
imp 13289 17696
imp 17695 17697
all 17698
all 17699
+ 839 128
= 17577 17701
+ 841 0
= 17703 17486
imp 247 17704
imp 17702 17705
all 17706
all 17707
all 17708
= 17586 295
+ 548 0
= 17711 270
imp 247 17712
imp 17710 17713
all 17714
all 17715
all 17716
all 17717
spec 303 922 2377
spec 17718 913 17719
spec 17709 263 17720
spec 17700 265 17721
spec 17693 128 17722
spec 17689 20 17723
mp 1943 17724 2377
mp 267 17725 2377
mp 1952 2377 17726
+ 913 268
+ 943 265
= 17728 17729
+ 943 20
= 13288 17731
imp 13302 17732
imp 17730 17733
= 16662 16736
imp 13308 17735
imp 1943 17736
all 17737
+ 844 20
= 17739 17685
= 16674 17571
imp 13314 17741
imp 17740 17742
all 17743
all 17744
+ 846 20
+ 844 128
= 17746 17747
imp 247 17690
imp 17748 17749
all 17750
all 17751
all 17752
= 17694 295
= 17497 270
imp 247 17755
imp 17754 17756
all 17757
all 17758
all 17759
all 17760
spec 303 943 2377
spec 17761 933 17762
spec 17753 268 17763
spec 17745 143 17764
spec 17738 8 17765
spec 17734 0 17766
mp 1946 17767 2377
mp 271 17768 2377
mp 1955 17727 17769
intro 17770
intro 17771
mp 271 17772 13332
intro 17773
mp 267 17774 13340
intro 17775
mp 274 17776 2377
intro 17777
mp 1946 2377 2377
intro 17779
intro 17780
mp 1948 2377 17781
intro 17782
dne 17783
mp 1946 17778 17784
intro 17785
mp 1943 2377 2377
intro 17787
intro 17788
mp 1948 2377 17789
intro 17790
dne 17791
mp 1943 17786 17792
intro 17793
mp 1949 17794 2377
intro 17795
intro 17796
gen 17797
gen 17798
gen 17799
gen 17800
gen 17801
gen 17802
gen 17803
gen 17804
gen 17805
gen 17806
gen 17807
gen 17808
mp 1972 17683 17809
intro 17810
= 128 1
imp 17812 95
+ 2190 13403
* 8 295
+ 17815 1926
+ 17814 17816
+ 1916 317
* 20 295
+ 17819 2062
+ 17818 17820
= 17817 17821
imp 17822 95
all 17823
imp 17824 95
spec 1933 8 2377
* 0 429
+ 17827 2062
+ 13455 17828
* 8 429
+ 17830 51
+ 13460 17831
= 17829 17832
spec 17823 0 2377
+ 2190 65
* 8 144
+ 17836 1926
+ 17835 17837
+ 1923 76
* 20 144
+ 17840 2062
+ 17839 17841
= 17838 17842
refl 20
law 17844
subst 1586 20 1 2377 17845
+ 2190 2062
* 8 3173
+ 17848 1926
+ 17847 17849
= 17850 0
+ 13403 13409
+ 13403 2062
* 8 1301
+ 17854 51
+ 17853 17855
+ 1923 1926
* 20 3173
+ 17858 2062
+ 17857 17859
= 0 17860
= 17860 0
+ 13403 17855
+ 1923 17859
= 17864 17186
= 17859 0
+ 13409 1
add0 13409
law 17868
+ 13409 51
= 17847 17232
refl 17870
law 17872
subst 17871 51 1 11003 17873
= 17859 11007
= 17858 76
refl 17854
law 17877
subst 17876 1301 128 11053 17878
refl 17855
law 17880
subst 17875 17854 13409 17879 17881
subst 17866 17870 17867 17874 17882
subst 17866 17867 13409 17869 17883
refl 17863
law 17885
subst 17865 17855 13409 17884 17886
+ 0 17859
= 17860 17888
= 17857 0
+ 13403 1
add0 13403
law 17892
= 17857 17186
refl 17853
law 17895
subst 17894 2062 1 11010 17896
subst 17890 17891 13403 17893 17897
refl 17856
law 17899
subst 17889 17853 13403 17898 17900
subst 17862 17863 17852 17887 17901
subst 17861 17856 17852 17902 17900
+ 13409 13403
spec 17234 13403 17235
* 0 1301
+ 17906 2062
+ 13409 17907
+ 2190 17849
= 17909 17232
= 17849 0
= 17849 11063
= 17848 65
refl 17906
law 17914
subst 17913 1301 128 11053 17915
refl 17907
law 17917
subst 17912 17906 13403 17916 17918
subst 17911 17853 17891 17897 17919
subst 17911 17891 13403 17893 17920
refl 17908
law 17922
subst 17910 17907 13403 17921 17923
+ 0 17849
= 17850 17925
= 17847 0
subst 17927 17867 13409 17869 17874
+ 17870 17907
refl 17929
law 17930
subst 17926 17870 13409 17928 17931
subst 17851 17908 17904 17924 17932
subst 17851 17904 17852 17905 17933
subst 17851 17852 17856 17903 17934
subst 17843 1 20 17846 17935
mp 17833 17834 17936
intro 17937
mp 17825 17826 17938
intro 17939
intro 17940
= 317 1
imp 208 17812
imp 9295 17943
spec 1187 20 2377
spec 17944 128 17945
= 486 0
= 0 414
spec 17248 20 17249
refl 259
law 17950
subst 17948 259 317 17949 17951
subst 17947 259 1 2377 17952
mp 17942 17946 17953
mp 17813 17954 2377
mp 1585 17941 17955
mp 1935 2377 17956
intro 17957
+ 13404 17816
+ 13410 17820
= 17959 17960
imp 17961 95
all 17962
imp 17963 95
spec 1933 0 2377
+ 13460 17828
+ 13455 17831
= 17966 17967
spec 17962 8 2377
+ 65 317
* 8 2233
+ 17971 1926
+ 17970 17972
+ 76 13409
* 20 2233
+ 17975 2062
+ 17974 17976
= 17973 17977
= 0 143
refl 128
law 17980
subst 17979 128 1 2377 17981
+ 2062 317
+ 1 128
* 8 17984
+ 17985 1926
+ 17983 17986
= 17987 0
+ 13454 490
+ 2062 13454
+ 1 20
* 8 17991
+ 17992 51
+ 17990 17993
+ 1926 13409
* 20 17984
+ 17996 2062
+ 17995 17997
= 0 17998
= 17998 0
+ 13454 17993
+ 13409 17997
= 18002 17184
= 17997 0
+ 490 1
add0 490
law 18006
+ 490 51
+ 317 2062
= 18009 17202
refl 18008
law 18011
subst 18010 51 1 11003 18012
= 17997 11007
= 17996 76
spec 6 20 2377
refl 17992
law 18017
subst 18015 17991 20 18016 18018
refl 17993
law 18020
subst 18014 17992 490 18019 18021
subst 18004 18008 18005 18013 18022
subst 18004 18005 490 18007 18023
refl 18001
law 18025
subst 18003 17993 490 18024 18026
+ 0 17997
= 17998 18028
= 17995 0
+ 1 13454
spec 6 13454 2377
+ 0 13409
= 17995 18033
refl 17990
law 18035
subst 18034 2062 1 11010 18036
subst 18030 18031 13454 18032 18037
refl 17994
law 18039
subst 18029 17990 13454 18038 18040
subst 18000 18001 17989 18027 18041
subst 17999 17994 17989 18042 18040
+ 490 13454
spec 17275 13454 17276
* 0 17991
+ 18046 2062
+ 490 18047
+ 317 17986
= 18049 17202
= 17986 0
+ 13454 1
add0 13454
law 18053
+ 13454 2062
+ 13409 1926
= 18056 17184
refl 18055
law 18058
subst 18057 2062 1 11010 18059
= 17986 11063
= 17985 65
refl 18046
law 18063
subst 18062 17991 20 18016 18064
refl 18047
law 18066
subst 18061 18046 13454 18065 18067
subst 18051 18055 18052 18060 18068
subst 18051 18052 13454 18054 18069
refl 18048
law 18071
subst 18050 18047 13454 18070 18072
+ 0 17986
= 17987 18074
+ 51 490
= 17983 0
+ 1 490
spec 6 490 2377
= 17983 17274
refl 18076
law 18081
subst 18080 51 1 11003 18082
subst 18077 18078 490 18079 18083
+ 18076 18047
refl 18085
law 18086
subst 18075 18076 490 18084 18087
subst 17988 18048 18044 18073 18088
subst 17988 18044 17989 18045 18089
subst 17988 17989 17994 18043 18090
subst 17978 1 128 17982 18091
mp 17968 17969 18092
intro 18093
mp 17964 17965 18094
intro 18095
mp 1935 2377 18096
intro 18097
mp 17813 17958 18098
intro 18099
dne 18100
intro 18101
gen 18102
gen 18103
gen 18104
gen 18105
mp 1940 17811 18106
intro 18107
imp 1498 1795
all 18109
imp 18110 95
imp 1482 18111
imp 18112 95
imp 18113 95
imp 1502 18114
imp 18115 95
+ 387 415
+ 1242 376
+ 18118 143
= 18117 18119
imp 18120 95
all 18121
imp 18122 95
imp 18123 95
all 18124
imp 18125 95
imp 18126 95
all 18127
imp 18128 95
imp 18129 95
all 18130
imp 18131 95
imp 18116 18132
all 18133
spec 1872 8 2377
spec 18134 0 18135
spec 1865 57 18136
imp 1502 1875
all 18138
= 61 128
imp 18140 95
all 18141
imp 18142 95
imp 1502 1886
all 18144
imp 18145 95
imp 103 18146
imp 18147 95
imp 18148 95
imp 18143 18149
imp 18150 95
imp 18139 18151
spec 1896 8 2377
spec 18152 0 18153
mp 1877 18154 2377
mp 1894 18137 18155
intro 18156
gen 18157
gen 18158
mp 1914 18108 18159
intro 18160
spec 103 8 2377
mp 1881 2377 18162
spec 103 0 2377
mp 103 2377 18164
imp 1506 1874
imp 1502 18166
spec 18167 0 2377
mp 1506 18168 2377
mp 1482 18169 2377
spec 96 57 2377
mp 59 18171 11136
intro 18172
subst 1407 0 57 18170 18173
intro 18174
intro 18175
gen 18176
mp 1888 18165 18177
intro 18178
mp 1891 18163 18179
intro 18180
intro 18181
gen 18182
gen 18183
mp 1897 18161 18184
intro 18185
= 129 128
imp 18187 95
all 18188
imp 18189 95
= 144 143
imp 18191 95
all 18192
imp 18193 95
+ 2270 143
= 389 18195
imp 18196 95
all 18197
imp 18198 95
imp 18199 95
all 18200
imp 18201 95
imp 18202 95
all 18203
imp 18204 95
imp 18205 95
all 18206
imp 18207 95
imp 1524 18208
imp 18194 18209
= 269 268
imp 18211 95
all 18212
imp 18213 95
= 65 265
imp 18215 95
all 18216
imp 18217 95
imp 18218 1795
all 18219
imp 18220 95
imp 1482 18221
imp 18222 95
imp 18223 95
imp 1498 18224
imp 18225 95
+ 11262 415
+ 11951 376
+ 18228 143
= 18227 18229
imp 18230 95
all 18231
imp 18232 95
imp 18233 95
all 18234
imp 18235 95
imp 18236 95
all 18237
imp 18238 95
imp 18239 95
all 18240
imp 18241 95
imp 18226 18242
imp 18214 18243
all 18244
= 129 265
imp 18246 95
all 18247
imp 18248 95
imp 18249 1865
all 18250
all 18251
spec 1869 20 2377
spec 18252 20 18253
spec 18245 8 18254
spec 18210 0 18255
spec 113 20 2377
mp 18190 18256 18257
mp 1803 18258 2377
intro 18259
gen 18260
gen 18261
gen 18262
mp 1873 18186 18263
intro 18264
= 129 456
imp 18266 95
all 18267
imp 18268 95
imp 18269 1865
all 18270
all 18271
all 18272
imp 1869 18273
all 18274
all 9297
imp 18276 95
imp 18277 1865
all 18278
all 18279
all 18280
ind 1869
+ 2056 162
+ 373 128
= 18283 18284
imp 18285 95
all 18286
imp 18287 95
imp 18288 95
all 18289
imp 18290 95
imp 18291 95
all 18292
imp 18293 95
spec 1862 1 2377
+ 2055 2300
+ 375 309
+ 18297 20
= 18296 18298
imp 18299 95
all 18300
imp 18301 95
imp 18302 95
all 18303
imp 18304 95
spec 18292 57 2377
+ 1919 2304
+ 1919 76
+ 18308 8
= 18307 18309
imp 18310 95
all 18311
imp 18312 95
spec 18303 1 2377
+ 1926 2309
+ 2385 0
= 18315 18316
spec 18311 1 2377
+ 2024 0
= 18307 18319
= 0 8
= 76 20
imp 18322 95
all 18323
imp 18324 95
imp 1506 1506
imp 1502 18326
all 18327
imp 18328 95
imp 18325 18329
imp 18330 95
imp 18331 95
imp 1494 18332
imp 18333 95
= 76 268
imp 18335 95
all 18336
imp 18337 95
imp 1498 1506
imp 18218 18339
all 18340
imp 18341 95
imp 1490 18342
imp 18343 95
imp 18344 95
imp 18338 18345
imp 18346 95
imp 18218 1663
all 18348
imp 18349 95
imp 1502 18350
imp 18351 95
imp 18352 95
imp 1498 18353
imp 18354 95
imp 18355 120
imp 18347 18356
all 18357
= 76 265
imp 18359 95
all 18360
imp 18361 95
= 65 263
imp 18363 95
all 18364
imp 18365 95
imp 18366 1507
all 18367
imp 18368 95
imp 1494 18369
imp 18370 95
imp 18371 95
imp 18362 18372
imp 18373 95
imp 18366 1516
all 18375
imp 18376 95
imp 1506 18377
imp 18378 95
imp 18379 95
imp 18218 18380
imp 18381 95
imp 18382 120
imp 18374 18383
all 18384
all 18385
spec 1529 20 2377
spec 18386 8 18387
spec 18358 0 18388
spec 1526 8 18389
mp 1803 18390 2377
= 309 128
imp 18392 95
all 18393
imp 18394 95
imp 1502 1502
imp 1482 18396
all 18397
imp 18398 95
imp 18395 18399
imp 18400 95
imp 18401 95
imp 1384 18402
imp 18403 95
spec 1371 20 2377
mp 18277 18405 2377
subst 1586 20 1 18406 17845
spec 1539 8 2377
subst 18404 1 20 18407 18408
mp 18334 18391 18409
refl 0
law 18411
subst 18321 0 8 18410 18412
= 18307 0
+ 2385 8
+ 2024 20
= 0 18416
= 18416 0
= 18416 45
= 2024 0
= 2024 11063
refl 2385
law 18422
subst 18421 1926 1 11080 18423
subst 18420 11000 1192 11062 18424
subst 18420 1192 1 10998 18425
refl 18415
law 18427
subst 18419 2385 1 18426 18428
subst 18418 9852 8 11189 18429
subst 18417 18415 8 18430 18428
+ 1 2309
+ 1 2304
= 18433 5
refl 18432
law 18435
subst 18434 2309 8 11201 18436
+ 0 2304
= 18307 18438
refl 18315
law 18440
subst 18439 1926 1 11080 18441
subst 18414 18432 9852 18437 18442
subst 18414 9852 8 11189 18443
subst 18414 8 18415 18431 18444
subst 18320 8 0 18413 18445
mp 18317 18318 18446
intro 18447
mp 18313 18314 18448
intro 18449
mp 18305 18306 18450
intro 18451
mp 18294 18295 18452
intro 18453
intro 18454
intro 18455
gen 18456
gen 18457
gen 18458
mp 18281 18282 18459
imp 1585 95
imp 17812 1609
= 462 143
imp 18463 95
all 18464
imp 18465 95
+ 372 8
= 18467 128
imp 18468 95
all 18469
imp 18470 95
imp 18471 95
imp 1690 18472
imp 18473 95
imp 18466 18474
imp 18475 95
imp 18462 18476
imp 18477 95
imp 18478 95
all 18479
imp 1184 1586
= 1611 143
imp 18482 95
all 18483
imp 18484 95
imp 18485 95
imp 448 18486
imp 18487 95
imp 466 18488
imp 18489 95
imp 18481 18490
imp 18491 95
imp 18492 95
all 18493
imp 18494 95
spec 1626 8 2377
spec 18495 20 18496
+ 2270 268
= 389 18498
imp 18499 95
all 18500
imp 18501 95
imp 18502 95
all 18503
imp 18504 95
imp 18505 95
all 18506
imp 18507 95
imp 18508 95
all 18509
imp 18510 95
+ 11262 392
+ 11951 1244
+ 18513 265
= 18512 18514
imp 18515 95
all 18516
imp 18517 95
imp 18518 95
all 18519
imp 18520 95
imp 18521 95
all 18522
imp 18523 95
imp 18524 95
all 18525
imp 18526 95
= 185 268
imp 18528 95
all 18529
imp 18530 95
imp 18531 18469
imp 18532 95
+ 422 1819
+ 371 1821
+ 18535 265
= 18534 18536
imp 18537 95
all 18538
imp 18539 95
imp 18540 95
all 18541
imp 18542 95
imp 18543 95
all 18544
imp 18545 95
imp 18546 95
all 18547
= 309 268
imp 18549 95
all 18550
imp 18551 95
imp 18218 1502
imp 1506 18553
all 18554
imp 18555 95
imp 18552 18556
imp 18557 95
imp 18558 95
imp 1376 18559
imp 18560 95
= 28 265
imp 18562 95
all 18563
imp 18564 95
= 129 263
imp 18566 95
all 18567
imp 18568 95
imp 18366 1482
imp 1502 18570
all 18571
imp 18572 95
imp 18218 18573
imp 18574 95
imp 18575 95
imp 1506 18576
imp 18577 95
+ 391 9534
+ 1849 16725
+ 18580 143
= 18579 18581
imp 18582 95
all 18583
imp 18584 95
imp 18585 95
all 18586
imp 18587 95
imp 18588 95
all 18589
imp 18590 95
imp 18591 95
all 18592
imp 18593 95
imp 18578 18594
imp 18569 18595
= 144 933
imp 18597 95
all 18598
imp 18599 95
imp 18600 18133
all 18601
= 129 943
imp 18603 95
all 18604
imp 18605 95
imp 18606 1865
all 18607
all 18608
spec 18609 8 2377
spec 18602 143 18610
spec 18596 20 18611
s 265
= 185 18613
imp 18614 95
all 18615
imp 18616 95
= 1738 9
imp 18618 95
all 18619
imp 18620 95
imp 18621 137
spec 1629 8 2377
spec 18622 268 18623
= 269 18613
imp 18625 95
all 18626
imp 18627 95
= 1738 265
imp 18629 95
all 18630
imp 18631 95
= 13301 8
imp 18633 95
all 18634
imp 18635 95
= 1738 8
imp 18637 95
all 18638
imp 18639 95
imp 18636 18640
imp 18632 18641
= 457 20
imp 18643 95
all 18644
imp 18645 95
= 457 8
imp 18647 95
all 18648
imp 18649 95
imp 124 18650
imp 18646 18651
all 18652
spec 141 9 2377
spec 18653 143 18654
spec 18642 1718 18655
mp 18531 18656 2377
mp 18628 18657 2377
mp 18617 18624 18658
mp 18565 18612 18659
= 309 143
imp 18661 95
all 18662
imp 18663 95
imp 1498 18553
all 18665
imp 18666 95
imp 18552 18667
imp 18668 95
imp 18669 95
imp 18664 18670
imp 18671 95
+ 268 1849
+ 128 2269
= 18673 18674
imp 18675 95
all 18676
imp 18677 95
imp 18678 95
all 18679
imp 18680 95
+ 143 1244
= 1243 18682
imp 18683 95
all 18684
imp 18685 95
imp 18686 95
all 18687
imp 18688 95
imp 18218 18570
all 18690
imp 18691 95
imp 18218 18692
imp 18693 95
imp 18694 95
imp 1498 18695
imp 18696 95
imp 18697 18578
imp 18689 18698
+ 263 11951
+ 128 1821
= 18700 18701
imp 18702 95
all 18703
imp 18704 95
imp 18705 95
all 18706
imp 18707 95
= 65 933
imp 18709 95
all 18710
imp 18711 95
imp 18712 1482
imp 18366 18713
all 18714
imp 18715 95
imp 18366 18716
imp 18717 95
imp 18718 95
imp 18218 18719
imp 18720 95
imp 1506 18713
all 18722
imp 18723 95
imp 18366 18724
imp 18725 95
imp 18726 95
imp 1482 18727
imp 18728 95
imp 18721 18729
imp 18708 18730
all 18731
+ 143 17058
+ 128 16725
= 18733 18734
imp 18735 95
all 18736
imp 18737 95
imp 18738 95
all 18739
imp 18740 95
= 65 943
imp 18742 95
all 18743
imp 18744 95
imp 18745 1482
imp 1502 18746
all 18747
imp 18748 95
imp 18712 18749
imp 18750 95
imp 18751 95
imp 1506 18752
imp 18753 95
imp 1506 18746
all 18755
imp 18756 95
imp 18712 18757
imp 18758 95
imp 18759 95
imp 1482 18760
imp 18761 95
imp 18754 18762
imp 18741 18763
all 18764
all 18765
spec 1684 143 2377
spec 18766 128 18767
spec 18732 8 18768
spec 18699 20 18769
+ 128 1849
+ 268 2269
= 18771 18772
imp 18773 95
all 18774
imp 18775 95
imp 18776 95
all 18777
imp 18778 95
+ 20 1244
= 1253 18780
imp 18781 95
all 18782
imp 18783 95
imp 18784 95
all 18785
imp 18786 95
+ 20 1242
= 18788 18682
imp 18789 95
all 18790
imp 18791 95
imp 18792 95
all 18793
imp 18794 95
imp 18787 18795
+ 128 11951
+ 20 1821
= 18797 18798
imp 18799 95
all 18800
imp 18801 95
imp 18802 95
all 18803
imp 18804 95
+ 20 11951
= 18806 18701
imp 18807 95
all 18808
imp 18809 95
imp 18810 95
all 18811
imp 18812 95
imp 18805 18813
all 18814
spec 1290 143 2377
spec 18815 8 18816
spec 18796 128 18817
= 143 1
= 8 128
imp 18819 18820
= 462 268
imp 18822 95
all 18823
imp 18824 95
+ 376 20
= 18826 143
imp 18827 95
all 18828
imp 18829 95
imp 18830 95
imp 18531 18831
imp 18832 95
imp 18825 18833
imp 18834 95
imp 18821 18835
imp 18836 95
= 268 1
imp 18838 17979
= 462 265
imp 18840 95
all 18841
imp 18842 95
= 10 265
imp 18844 95
all 18845
imp 18846 95
+ 2269 8
= 18848 268
imp 18849 95
all 18850
imp 18851 95
imp 18852 95
imp 18847 18853
imp 18854 95
imp 18843 18855
imp 18856 95
imp 18839 18857
imp 18858 95
+ 265 1244
= 18788 18860
imp 18861 95
all 18862
imp 18863 95
imp 18864 95
all 18865
imp 18866 95
imp 18859 18867
= 0 268
imp 1184 18869
= 1611 265
imp 18871 95
all 18872
imp 18873 95
imp 18874 95
imp 448 18875
imp 18876 95
imp 466 18877
imp 18878 95
imp 18870 18879
imp 18880 95
+ 263 309
= 1395 18882
imp 18883 95
all 18884
imp 18885 95
imp 18886 95
all 18887
imp 18888 95
imp 18881 18889
all 18890
spec 1793 128 2377
spec 18891 143 18892
spec 18868 8 18893
mp 18837 18894 2377
mp 18779 18818 18895
mp 18681 18770 18896
imp 1498 1502
imp 18218 18898
all 18899
imp 18900 95
imp 18664 18901
imp 18902 95
imp 18903 95
imp 18552 18904
imp 18905 95
imp 18218 1482
imp 18366 18907
all 18908
imp 18909 95
imp 1498 18910
imp 18911 95
imp 18912 95
imp 18218 18913
imp 18914 95
imp 18915 18697
imp 18712 1795
all 18917
imp 18918 95
imp 1482 18919
imp 18920 95
imp 18921 95
imp 18366 18922
imp 18923 95
imp 18924 18729
all 18925
spec 1814 143 2377
spec 18926 128 18927
spec 18916 20 18928
mp 18906 18929 2377
mp 18672 18897 18930
mp 18561 18660 18931
* 943 128
+ 18933 1819
+ 17058 1821
+ 18935 263
= 18934 18936
imp 18937 95
all 18938
imp 18939 95
imp 18940 95
all 18941
imp 18942 95
imp 18943 95
all 18944
imp 18945 95
imp 18946 95
all 18947
imp 18948 95
* 913 128
+ 18950 9534
* 913 8
+ 18952 16725
+ 18953 933
= 18951 18954
imp 18955 95
all 18956
imp 18957 95
imp 18958 95
all 18959
imp 18960 95
imp 18961 95
all 18962
imp 18963 95
imp 18964 95
all 18965
imp 18966 95
* 922 128
+ 18968 14129
* 922 8
+ 18970 16716
+ 18971 943
= 18969 18972
imp 18973 95
all 18974
imp 18975 95
imp 18976 95
all 18977
imp 18978 95
imp 18979 95
all 18980
imp 18981 95
imp 18982 95
all 18983
imp 18984 95
* 922 20
+ 1080 18986
+ 1070 16777
+ 18988 913
= 18987 18989
imp 18990 95
all 18991
imp 18992 95
imp 18993 95
all 18994
imp 18995 95
imp 18996 95
all 18997
imp 18998 95
imp 18999 95
all 19000
imp 19001 95
+ 268 513
* 922 19003
+ 19004 14129
= 19005 18972
imp 19006 95
all 19007
imp 19008 95
imp 19009 95
all 19010
imp 19011 95
imp 19012 95
all 19013
imp 19014 95
spec 19000 1279 2377
+ 143 391
* 913 19017
+ 19018 16709
= 19019 18954
imp 19020 95
all 19021
imp 19022 95
imp 19023 95
all 19024
imp 19025 95
spec 19013 128 2377
+ 128 415
* 943 19028
+ 19029 11246
+ 8 406
* 943 19031
+ 19032 1821
+ 19033 263
= 19030 19034
imp 19035 95
all 19036
imp 19037 95
+ 0 414
spec 19024 19039 2377
* 933 1279
+ 19041 387
* 933 19039
+ 19043 1242
+ 19044 265
= 19042 19045
spec 19036 8 2377
+ 11246 268
= 19048 263
+ 16709 265
= 19050 933
+ 522 18933
+ 388 16725
+ 19053 263
= 19052 19054
+ 0 406
* 943 19056
+ 19057 1819
+ 19058 263
= 19030 19059
imp 19055 19060
imp 19051 19061
* 913 265
+ 19063 263
= 19064 943
* 913 143
+ 521 19066
+ 1242 16716
+ 19068 933
= 19067 19069
+ 143 1849
* 913 19071
+ 19072 16709
+ 0 512
* 913 19074
+ 19075 17058
+ 19076 933
= 19073 19077
imp 19070 19078
imp 19065 19079
all 19080
+ 16955 933
= 19082 913
+ 16918 18986
+ 11951 16777
+ 19085 943
= 19084 19086
* 922 18788
+ 19088 19063
+ 0 519
* 922 19090
+ 19091 18952
+ 19092 943
= 19089 19093
imp 19087 19094
imp 19083 19095
all 19096
all 19097
+ 16958 943
= 19099 922
+ 18933 1091
+ 17058 1062
+ 19102 913
= 19101 19103
* 844 18806
+ 19105 18968
* 844 11683
+ 19107 18970
+ 19108 913
= 19106 19109
imp 19104 19110
imp 19100 19111
all 19112
all 19113
all 19114
* 846 943
+ 19116 143
= 19117 844
+ 414 1081
+ 375 1071
+ 19120 922
= 19119 19121
+ 20 17058
* 846 19123
+ 19124 1080
+ 0 18933
* 846 19126
+ 19127 1070
+ 19128 922
= 19125 19129
imp 19122 19130
imp 19118 19131
all 19132
all 19133
all 19134
all 19135
* 839 268
+ 19137 143
= 19138 846
+ 414 1068
+ 375 1088
+ 19141 844
= 19140 19142
* 839 1825
+ 19144 1090
* 839 1828
+ 19146 1061
+ 19147 844
= 19145 19148
imp 19143 19149
imp 19139 19150
all 19151
all 19152
all 19153
all 19154
all 19155
* 841 268
+ 19157 143
= 19158 839
+ 414 1059
+ 375 1078
+ 19161 265
= 19160 19162
* 841 1825
+ 19164 1058
* 841 1828
+ 19166 1077
+ 19167 265
= 19165 19168
imp 19163 19169
imp 19159 19170
all 19171
all 19172
all 19173
all 19174
all 19175
all 19176
* 548 268
+ 19178 143
= 19179 263
+ 414 770
+ 375 761
+ 19182 265
= 19181 19183
* 548 1825
+ 19185 387
* 548 1828
+ 19187 1242
+ 19188 265
= 19186 19189
imp 19184 19190
imp 19180 19191
all 19192
all 19193
all 19194
all 19195
all 19196
all 19197
all 19198
spec 1842 933 2377
spec 19199 263 19200
spec 19177 265 19201
spec 19156 143 19202
spec 19136 268 19203
spec 19115 128 19204
spec 19098 20 19205
spec 19081 8 19206
spec 19062 0 19207
mp 19049 19208 2377
mp 18537 19209 2377
mp 19046 19047 19210
intro 19211
mp 19038 19040 19212
intro 19213
mp 19026 19027 19214
intro 19215
mp 19015 19016 19216
intro 19217
mp 19002 2377 19218
intro 19219
gen 19220
mp 18539 2377 19221
intro 19222
dne 19223
mp 18985 2377 19224
intro 19225
gen 19226
mp 18542 2377 19227
intro 19228
dne 19229
mp 18967 2377 19230
intro 19231
gen 19232
mp 18545 2377 19233
intro 19234
dne 19235
mp 18949 2377 19236
intro 19237
gen 19238
mp 18548 18932 19239
intro 19240
dne 19241
intro 19242
mp 18531 2377 2377
mp 18468 19244 2377
intro 19245
mp 18533 19243 19246
mp 18527 2377 19247
intro 19248
gen 19249
mp 18470 2377 19250
intro 19251
dne 19252
intro 19253
mp 18471 2377 2377
intro 19255
intro 19256
mp 18473 2377 19257
intro 19258
dne 19259
mp 18471 19254 19260
intro 19261
mp 1690 2377 2377
intro 19263
intro 19264
mp 18473 2377 19265
intro 19266
dne 19267
mp 1690 19262 19268
intro 19269
mp 18475 2377 2377
intro 19271
intro 19272
mp 18477 2377 19273
intro 19274
dne 19275
= 1 128
imp 19277 95
= 5 143
imp 19279 95
all 19280
imp 19281 95
= 1 0
imp 19283 95
imp 19284 1461
imp 118 19285
spec 226 1 2377
spec 19286 128 19287
spec 118 128 2377
mp 19282 19288 19289
refl 1
law 19291
subst 207 1 128 2377 19292
mp 17812 2377 19293
intro 19294
mp 19278 19290 19295
mp 18466 19276 19296
mp 18474 19270 19297
mp 18511 2377 19298
intro 19299
gen 19300
mp 18480 18497 19301
intro 19302
dne 19303
mp 1864 2377 19304
intro 19305
subst 18404 1 20 17846 18408
mp 18334 18391 19307
subst 18321 0 8 19308 18412
subst 18320 8 0 19309 18445
mp 18317 18318 19310
intro 19311
mp 18313 18314 19312
intro 19313
mp 18305 18306 19314
intro 19315
mp 18294 18295 19316
intro 19317
mp 1864 2377 19318
intro 19319
mp 18461 19306 19320
intro 19321
dne 19322
intro 19323
intro 19324
gen 19325
gen 19326
gen 19327
intro 19328
gen 19329
mp 18275 18460 19330
mp 1870 18265 19331
intro 19332
+ 128 388
* 943 19334
+ 19335 1916
+ 8 522
* 943 19337
+ 19338 13454
+ 19339 263
= 19336 19340
= 0 933
+ 16919 268
= 0 19343
refl 1817
law 19345
subst 19344 1817 263 2377 19346
refl 263
law 19348
subst 19342 263 1817 19347 19349
* 19343 143
+ 19335 19351
= 19352 0
* 1816 151
+ 1820 19354
* 1817 8
+ 1829 19356
+ 19357 265
+ 406 18933
* 16919 149
+ 19359 19360
= 19361 0
+ 1823 19354
+ 415 17058
+ 19364 263
+ 19365 19360
= 19366 0
* 8 11408
* 128 11408
+ 19369 265
+ 19368 19370
+ 1923 19371
+ 2089 19372
* 19343 20
+ 19338 19374
+ 19375 263
= 0 19376
= 19376 0
+ 19368 19369
+ 1923 19379
+ 2089 19380
+ 19381 265
* 20 16814
* 143 16814
+ 19383 19384
+ 2197 19385
+ 2088 19386
+ 19387 263
= 19388 0
+ 19380 265
+ 2089 19390
+ 19386 263
+ 2088 19392
= 19393 15649
= 19392 0
+ 19379 265
+ 1923 19396
+ 19385 263
+ 2197 19398
= 19399 11309
+ 19385 0
+ 19384 0
+ 19383 19402
= 19401 19403
* 128 2068
+ 19405 8
+ 19406 0
+ 19405 11
= 19407 19408
all 19409
spec 26 19368 2377
spec 19410 19369 19411
spec 19404 265 19412
refl 19397
law 19414
subst 19400 19396 19371 19413 19415
+ 19386 0
+ 2197 19401
= 19417 19418
spec 11837 19379 11838
spec 19419 265 19420
subst 19395 19397 19372 19416 19421
refl 19391
law 19423
subst 19394 19390 19372 19422 19424
+ 19387 0
+ 2088 19417
= 19426 19427
spec 16160 19380 16161
spec 19428 265 19429
subst 19389 19391 19373 19425 19430
= 19376 13310
= 19375 0
+ 2089 19369
+ 1923 19368
+ 19434 19435
+ 2088 19384
+ 2197 19383
+ 19437 19438
= 19439 0
+ 19369 19435
+ 2089 19441
+ 19384 19438
+ 2088 19443
= 19444 15649
= 19443 0
+ 19369 19368
+ 1923 19447
+ 19384 19383
+ 2197 19449
= 19450 11309
+ 0 19384
= 19402 19452
spec 18 19369 2377
spec 19453 19368 19454
refl 19448
law 19456
subst 19451 19447 19379 19455 19457
+ 19384 11309
+ 2197 19402
= 19459 19460
* 268 2068
+ 19462 11
+ 19462 0
+ 8 19464
= 19463 19465
all 19466
spec 37 19369 2377
spec 19467 1923 19468
spec 19461 19368 19469
subst 19446 19448 19380 19458 19470
refl 19442
law 19472
subst 19445 19441 19380 19471 19473
+ 19437 0
+ 2088 19402
= 19475 19476
spec 16160 19369 16161
spec 19477 19435 19478
subst 19440 19442 19381 19474 19479
+ 19434 19356
+ 19437 19374
= 19482 19475
= 19374 0
+ 143 11408
* 19485 8
+ 268 16814
* 19487 20
= 19488 0
* 11408 8
+ 375 19490
* 16814 20
+ 415 19492
= 19493 0
+ 1923 19490
+ 2197 19492
= 19496 11309
= 19492 0
* 268 2102
* 265 2072
= 19500 0
* 1915 933
* 2264 0
* 20 2269
= 19503 19504
* 164 0
* 128 65
= 19506 19507
all 19508
spec 92 8 2377
spec 19509 268 19510
spec 19505 933 19511
* 371 933
* 388 943
= 19514 2101
refl 19513
law 19516
subst 19515 371 1915 11660 19517
= 0 19514
* 388 0
* 265 76
= 19520 19521
* 1242 0
* 263 65
= 19523 19524
all 19525
spec 92 268 2377
spec 19526 8 19527
spec 19522 933 19528
subst 19519 19513 19499 19529 19517
subst 19501 19513 19502 19518 19530
subst 19501 19502 19368 19512 19531
* 268 11951
* 265 9534
= 19534 2269
spec 16726 8 16727
refl 19533
law 19537
subst 19535 11951 2102 19536 19538
* 16814 0
* 265 16725
= 19540 19541
spec 19526 933 19527
spec 19542 8 19543
subst 19498 19533 19499 19539 19544
subst 19498 19499 19368 19532 19545
refl 19495
law 19547
subst 19497 19490 19368 19546 19548
+ 0 19492
= 19493 19550
refl 19491
law 19552
subst 19551 375 1923 11891 19553
subst 19494 19495 19435 19549 19554
* 19487 0
+ 376 19540
= 19556 19557
* 9351 0
+ 2269 65
= 19559 19560
all 19561
spec 86 143 2377
spec 19562 11408 19563
spec 19558 8 19564
subst 19489 19491 19435 19555 19565
= 19374 13454
= 19343 0
+ 11408 143
+ 16814 0
+ 0 16814
= 19570 19571
spec 18 11408 2377
spec 19572 143 19573
= 19343 2244
spec 16726 268 16727
subst 19575 1816 11408 19576 19346
subst 19568 19569 19485 19574 19577
refl 19356
law 19579
subst 19567 1817 19485 19578 19580
subst 19484 19486 19435 19566 19581
refl 19481
law 19583
subst 19483 19356 19435 19582 19584
+ 0 19374
= 19375 19586
= 19338 0
+ 0 2189
* 933 19589
+ 8 11956
* 943 19591
= 19592 0
* 933 2189
+ 1821 19594
* 943 11956
+ 17058 19596
= 19597 0
+ 2089 19594
+ 2088 19596
= 19600 15649
= 19596 0
* 128 1816
* 143 16919
= 19604 372
refl 19603
law 19606
subst 19605 1816 11408 19576 19607
* 2073 268
* 9671 0
* 143 16725
= 19610 19611
* 371 0
* 268 65
= 19613 19614
all 19615
spec 92 128 2377
spec 19616 933 19617
spec 19612 268 19618
* 11262 268
* 9672 265
= 19621 2283
spec 16726 128 16727
refl 19620
law 19624
subst 19622 11262 2073 19623 19625
= 0 19621
* 9672 0
* 943 372
= 19628 19629
* 18952 0
* 913 65
= 19631 19632
all 19633
spec 92 933 2377
spec 19634 128 19635
spec 19630 268 19636
subst 19627 19620 19594 19637 19625
subst 19602 19620 19609 19626 19638
subst 19602 19609 19603 19619 19639
subst 19602 19603 19369 19608 19640
refl 19599
law 19642
subst 19601 19594 19369 19641 19643
+ 0 19596
= 19597 19645
spec 16726 0 16727
refl 19595
law 19648
subst 19646 1821 2089 19647 19649
subst 19598 19599 19434 19644 19650
* 913 11
+ 18952 16716
= 19652 19653
all 19654
spec 80 933 2377
spec 19655 0 19656
spec 17060 2189 19657
subst 19593 19595 19434 19651 19658
= 19338 16725
= 19337 11
refl 1828
law 19662
subst 19661 422 2189 13223 19663
refl 1829
law 19665
subst 19660 1828 19589 19664 19666
subst 19588 19590 19434 19659 19667
refl 19357
law 19669
subst 19587 1829 19434 19668 19670
subst 19433 19481 19436 19585 19671
subst 19433 19436 19381 19480 19672
refl 19358
law 19674
subst 19432 19357 19381 19673 19675
subst 19378 19382 19373 19431 19676
subst 19377 19358 19373 19677 19675
+ 1923 265
+ 2089 19679
+ 19680 19379
+ 2197 263
+ 2088 19682
+ 19683 19385
= 19684 0
+ 19679 19379
+ 2089 19686
+ 19682 19385
+ 2088 19688
= 19689 15649
= 19688 0
+ 265 19379
+ 1923 19692
+ 263 19385
+ 2197 19694
= 19695 11309
= 19694 0
+ 265 19369
+ 19368 19698
+ 263 19384
+ 19383 19700
+ 19383 0
= 19701 19702
= 13307 13310
spec 18 265 2377
spec 19704 19369 19705
refl 19699
law 19707
subst 19703 19698 19370 19706 19708
+ 263 19702
+ 19383 13307
= 19710 19711
+ 933 11
+ 8 1990
= 19713 19714
all 19715
spec 37 265 2377
spec 19716 19368 19717
spec 19712 19369 19718
subst 19697 19699 19371 19709 19719
refl 19693
law 19721
subst 19696 19692 19371 19720 19722
+ 19682 0
+ 2197 13307
= 19724 19725
spec 11837 265 11838
spec 19726 19379 19727
subst 19691 19693 19372 19723 19728
refl 19687
law 19730
subst 19690 19686 19372 19729 19731
+ 19683 0
+ 2088 19724
= 19733 19734
spec 16160 19679 16161
spec 19735 19379 19736
subst 19685 19687 19373 19732 19737
+ 19680 19354
+ 19683 19360
= 19740 19733
= 19360 0
+ 8 128
* 11408 19743
* 16814 1202
= 19745 0
* 11408 128
+ 19490 19747
* 16814 143
+ 19492 19749
= 19750 0
+ 19368 19747
+ 19383 19749
= 19753 19702
= 19749 0
* 268 2073
* 265 9671
= 19757 0
* 2189 933
* 11956 0
* 143 2269
= 19760 19761
spec 19616 268 19617
spec 19762 933 19763
* 422 933
* 522 943
= 19766 2101
refl 19765
law 19768
subst 19767 422 2189 13223 19769
= 0 19766
* 522 0
* 265 372
= 19772 19773
spec 19526 128 19527
spec 19774 933 19775
subst 19771 19765 19756 19776 19769
subst 19758 19765 19759 19770 19777
subst 19758 19759 19369 19764 19778
* 268 11262
* 265 9672
= 19781 2269
refl 19780
law 19783
subst 19782 11262 2073 19623 19784
spec 19542 128 19543
subst 19755 19780 19756 19785 19786
subst 19755 19756 19369 19779 19787
refl 19752
law 19789
subst 19754 19747 19369 19788 19790
+ 0 19749
= 19750 19792
refl 19748
law 19794
subst 19793 19490 19368 19546 19795
subst 19751 19752 19379 19791 19796
* 16814 28
+ 19492 19540
= 19798 19799
* 2068 11
* 2068 8
* 2068 0
+ 19802 19803
= 19801 19804
all 19805
spec 80 11408 2377
spec 19806 8 19807
spec 19800 128 19808
subst 19746 19748 19379 19797 19809
* 11408 151
* 16814 149
= 19812 19540
spec 11047 8 11048
refl 19811
law 19815
subst 19813 151 19743 19814 19816
* 0 149
= 19360 19818
refl 19354
law 19820
subst 19819 1816 11408 19576 19821
subst 19742 19811 19744 19817 19822
subst 19742 19744 19379 19810 19823
refl 19739
law 19825
subst 19741 19354 19379 19824 19826
+ 0 19360
= 19366 19828
= 19365 0
+ 2089 1923
+ 19831 265
+ 2088 2197
+ 19833 0
+ 2088 11309
= 19834 19835
spec 16160 1923 16161
spec 19836 265 19837
= 19365 13310
= 19364 0
+ 1923 2089
spec 11879 2089 11880
+ 1923 1821
+ 2197 17058
= 19844 11309
refl 19843
law 19846
subst 19845 1821 2089 19647 19847
+ 0 17058
= 19364 19849
refl 1822
law 19851
subst 19850 375 1923 11891 19852
subst 19840 19843 19841 19848 19853
subst 19840 19841 19831 19842 19854
refl 1823
law 19856
subst 19839 1822 19831 19855 19857
subst 19830 19832 19680 19838 19858
refl 19363
law 19860
subst 19829 1823 19680 19859 19861
subst 19367 19739 19681 19827 19862
subst 19367 19681 19373 19738 19863
subst 19367 19373 19358 19678 19864
= 19361 19828
refl 19355
law 19867
subst 19866 1820 1823 2377 19868
subst 19362 19363 19358 19865 19869
+ 486 19369
+ 2060 19871
+ 19368 19872
= 0 19361
+ 2060 486
+ 19875 19379
+ 2059 420
+ 19877 19385
= 19878 0
+ 19368 19871
+ 2060 19880
+ 2059 19702
+ 19383 12401
= 19882 19883
+ 2084 11
+ 2084 0
+ 8 19886
= 19885 19887
all 19888
spec 37 2060 2377
spec 19889 19368 19890
spec 19884 19871 19891
+ 486 19379
+ 2060 19893
+ 420 19385
+ 2059 19895
= 19896 12401
+ 420 19702
+ 19383 12247
= 19898 19899
spec 12254 19368 12255
spec 19900 19369 19901
refl 19894
law 19903
subst 19897 19893 19880 19902 19904
+ 19877 0
+ 2059 12247
= 19906 19907
+ 2084 8
+ 19909 0
= 19910 19885
all 19911
spec 26 2060 2377
spec 19912 486 19913
spec 19908 19379 19914
subst 19879 19894 19881 19905 19915
subst 19879 19881 19873 19892 19916
+ 19875 19354
+ 19877 19360
= 19919 19906
refl 19918
law 19921
subst 19920 19354 19379 19824 19922
= 19359 0
+ 486 2060
spec 12707 2060 12708
+ 486 1819
+ 420 18933
= 19928 12247
spec 16726 20 16727
refl 19927
law 19931
subst 19929 1819 2060 19930 19932
= 19359 19126
refl 1820
law 19935
subst 19934 414 486 12770 19936
subst 19924 19927 19925 19933 19937
subst 19924 19925 19875 19926 19938
subst 19866 1820 19875 19939 19868
subst 19362 19918 19876 19923 19940
subst 19362 19876 19873 19917 19941
subst 19874 19355 19873 19942 19868
+ 19368 2060
+ 19944 19871
+ 19383 2059
+ 19946 0
= 19947 19883
spec 19410 2060 19411
spec 19948 19871 19949
* 1817 128
+ 19944 19951
+ 19946 19351
= 19953 19947
= 19351 0
* 19485 128
* 19487 143
= 19957 0
+ 414 19747
+ 406 19749
= 19960 0
+ 486 19747
+ 420 19749
= 19963 12247
refl 19962
law 19965
subst 19964 19747 19369 19788 19966
= 19960 19792
refl 19959
law 19969
subst 19968 414 486 12770 19970
subst 19961 19962 19871 19967 19971
spec 19558 128 19564
subst 19958 19959 19871 19972 19973
= 19351 1916
refl 19951
law 19976
subst 19975 1817 19485 19578 19977
subst 19955 19956 19871 19974 19978
refl 19952
law 19980
subst 19954 19951 19871 19979 19981
+ 0 19351
= 19352 19983
= 19335 0
+ 1915 20
* 933 19986
+ 2264 128
* 943 19988
= 19989 0
* 933 1915
+ 19991 1819
* 943 2264
+ 19993 18933
= 19994 0
+ 19368 1819
+ 19383 18933
= 19997 19702
refl 19996
law 19999
subst 19998 1819 2060 19930 20000
= 19994 19126
= 19993 0
* 8 1816
* 20 16919
= 20005 76
refl 20004
law 20007
subst 20006 1816 11408 19576 20008
* 2102 268
* 2072 0
* 20 16725
= 20011 20012
spec 19509 933 19510
spec 20013 268 20014
* 11951 268
* 9534 265
= 20017 2283
refl 20016
law 20019
subst 20018 11951 2102 19536 20020
= 0 20017
* 9534 0
* 943 76
= 20023 20024
spec 19634 8 19635
spec 20025 268 20026
subst 20022 20016 19991 20027 20020
subst 20003 20016 20010 20021 20028
subst 20003 20010 20004 20015 20029
subst 20003 20004 19368 20009 20030
refl 19992
law 20032
subst 20002 19991 19368 20031 20033
subst 19995 19996 19944 20001 20034
* 943 11311
+ 19993 16725
= 20036 20037
spec 19655 1915 19656
spec 20038 20 20039
subst 19990 19992 19944 20035 20040
= 19335 16725
= 19334 0
+ 20 1915
spec 13364 1915 13365
= 19334 129
refl 1825
law 20047
subst 20046 371 1915 11660 20048
subst 20043 20044 19986 20045 20049
refl 1826
law 20051
subst 20042 1825 19986 20050 20052
subst 19985 19987 19944 20041 20053
+ 1826 19951
refl 20055
law 20056
subst 19984 1826 19944 20054 20057
subst 19353 19952 19945 19982 20058
subst 19353 19945 19873 19950 20059
subst 19353 19873 19355 19943 20060
subst 19353 19355 19358 19870 20061
subst 19341 1817 263 19350 20062
intro 20063
intro 20064
gen 20065
gen 20066
gen 20067
gen 20068
gen 20069
gen 20070
gen 20071
gen 20072
gen 20073
mp 1843 19333 20074
intro 20075
mp 1800 2377 2377
intro 20077
intro 20078
mp 1802 2377 20079
intro 20080
dne 20081
mp 1482 2377 2377
intro 20083
intro 20084
mp 1799 20082 20085
intro 20086
dne 20087
mp 1482 2377 20088
mp 1506 2377 2377
intro 20090
intro 20091
mp 1802 2377 20092
intro 20093
dne 20094
mp 1506 2377 20095
mp 1512 2377 2377
intro 20097
intro 20098
mp 1514 2377 20099
intro 20100
dne 20101
mp 1509 2377 2377
intro 20103
intro 20104
mp 1511 20102 20105
intro 20106
dne 20107
spec 1508 0 20108
mp 1502 20109 2377
mp 1506 20110 2377
intro 20111
intro 20112
gen 20113
mp 1805 20096 20114
intro 20115
mp 1808 20089 20116
intro 20117
intro 20118
gen 20119
gen 20120
gen 20121
mp 1815 20076 20122
intro 20123
imp 1585 207
+ 164 0
= 20126 143
imp 20127 95
imp 1690 20128
imp 20129 95
imp 20130 95
all 20131
imp 20132 95
imp 1591 20133
imp 20134 95
imp 20125 20135
imp 20136 95
imp 20137 95
all 20138
= 1571 268
imp 20140 95
imp 1570 20141
imp 20142 95
imp 20143 95
all 20144
imp 20145 95
imp 466 20146
imp 20147 95
imp 1708 20148
imp 20149 95
imp 20150 95
all 20151
imp 20152 95
spec 1716 20 2377
spec 20153 8 20154
+ 268 372
= 1270 20156
imp 20157 95
all 20158
imp 20159 95
imp 20160 95
all 20161
imp 20162 95
spec 20161 0 2377
+ 8 76
= 20165 11076
spec 1785 1 2377
= 1395 0
+ 164 20
= 20169 0
= 0 11077
= 11077 0
subst 20172 1301 128 11053 11083
subst 20171 11076 128 20173 11082
imp 1585 18820
= 185 128
imp 20176 95
all 20177
imp 20178 95
+ 309 20
= 20180 143
imp 20181 95
all 20182
imp 20183 95
imp 20184 95
imp 20179 20185
imp 20186 95
imp 1591 20187
imp 20188 95
imp 20175 20189
imp 20190 95
imp 17812 1184
= 163 268
imp 20193 95
imp 1751 20194
imp 20195 95
imp 20196 95
all 20197
imp 20198 95
imp 18466 20199
imp 20200 95
imp 20192 20201
imp 20202 95
imp 17812 17979
= 18467 268
imp 20205 95
all 20206
imp 20207 95
imp 20208 95
imp 1690 20209
imp 20210 95
imp 18466 20211
imp 20212 95
imp 20204 20213
imp 20214 95
imp 20215 20127
imp 20203 20216
imp 18819 1184
+ 415 0
= 20219 265
imp 20220 95
imp 18847 20221
imp 20222 95
imp 20223 95
all 20224
imp 20225 95
imp 18825 20226
imp 20227 95
imp 20218 20228
imp 20229 95
imp 18819 18869
+ 376 8
= 20232 265
imp 20233 95
all 20234
imp 20235 95
imp 20236 95
imp 1751 20237
imp 20238 95
imp 18825 20239
imp 20240 95
imp 20231 20241
imp 20242 95
imp 20243 1753
imp 20230 20244
all 20245
= 1691 263
imp 20247 95
imp 1690 20248
imp 20249 95
imp 20250 95
all 20251
imp 20252 95
imp 1591 20253
imp 20254 95
imp 1686 20255
imp 20256 95
= 0 265
imp 1585 20258
= 1592 263
imp 20260 95
all 20261
imp 20262 95
imp 20263 95
imp 1570 20264
imp 20265 95
imp 1591 20266
imp 20267 95
imp 20259 20268
imp 20269 95
= 1571 265
imp 20270 20271
imp 20257 20272
all 20273
all 20274
spec 1781 128 2377
spec 20275 20 20276
spec 20246 0 20277
spec 20217 8 20278
mp 20137 20279 2377
mp 20191 20280 2377
subst 20170 128 11076 20174 20281
+ 13454 8
= 0 20169
= 20169 45
refl 1611
law 20286
subst 20285 76 13454 17242 20287
subst 20284 1611 20283 20288 20287
+ 8 13454
spec 11174 13454 11175
= 1395 28
refl 20165
law 20293
subst 20292 76 13454 17242 20294
subst 20168 20290 20283 20291 20295
subst 20168 20283 1611 20289 20296
subst 20168 1611 11076 20282 20297
mp 20166 20167 20298
intro 20299
mp 1787 20164 20300
intro 20301
mp 20163 2377 20302
intro 20303
gen 20304
mp 20139 20155 20305
intro 20306
dne 20307
intro 20308
gen 20309
gen 20310
gen 20311
mp 1794 20124 20312
intro 20313
imp 17812 1585
+ 414 0
= 20316 268
imp 20317 95
imp 1751 20318
imp 20319 95
imp 20320 95
all 20321
imp 20322 95
imp 18466 20323
imp 20324 95
imp 20315 20325
imp 20326 95
imp 20215 1695
imp 20327 20328
imp 18466 20329
imp 20243 1756
imp 20230 20331
imp 18825 20332
all 20333
imp 20271 95
imp 1570 20335
imp 20336 95
imp 20270 20337
imp 20257 20338
imp 1591 20339
all 20340
all 20341
spec 1775 128 2377
spec 20342 20 20343
spec 20334 8 20344
spec 20330 0 20345
= 1 20
imp 20347 95
= 5 128
imp 20349 95
all 20350
imp 20351 95
spec 19286 20 19287
spec 118 20 2377
mp 20352 20353 20354
subst 207 1 20 2377 19292
mp 1585 2377 20356
intro 20357
mp 20348 20355 20358
mp 1591 20346 20359
mp 1702 20360 2377
mp 1603 20361 2377
mp 1572 2377 2377
intro 20363
intro 20364
mp 1574 20362 20365
intro 20366
dne 20367
mp 1572 2377 20368
intro 20369
+ 259 8
= 20371 0
mp 1587 2377 2377
intro 20373
intro 20374
mp 1602 2377 20375
intro 20376
dne 20377
mp 1585 20378 2377
= 20371 16
= 259 0
= 259 13454
refl 75
law 20383
subst 20382 20 1 2377 20384
subst 20381 558 1 17405 20385
refl 1571
law 20387
subst 20380 75 1 20386 20388
subst 20372 5 0 11125 20389
subst 20372 0 128 20379 20390
mp 1572 2377 20391
intro 20392
mp 18461 20370 20393
intro 20394
dne 20395
intro 20396
intro 20397
gen 20398
gen 20399
gen 20400
gen 20401
mp 1782 20314 20402
intro 20403
mp 1699 2377 2377
intro 20405
intro 20406
mp 1701 2377 20407
intro 20408
dne 20409
mp 1591 20410 2377
= 185 143
imp 20412 95
all 20413
imp 20414 95
= 20371 143
imp 20416 95
imp 20415 20417
imp 20418 95
+ 372 20
= 20420 268
imp 20421 95
all 20422
imp 20423 95
imp 20424 95
imp 20415 20425
imp 20426 95
imp 1742 20422
imp 20428 95
+ 406 0
= 20430 265
imp 20431 95
imp 18847 20432
imp 20433 95
= 128 0
= 8 20
imp 20436 95
imp 20435 20437
+ 414 8
= 20439 268
imp 20440 95
imp 18531 20441
imp 20442 95
+ 406 20
= 20444 265
imp 20445 95
imp 18632 20446
imp 20447 95
+ 371 0
= 20449 265
imp 20450 95
imp 18847 20451
imp 20452 95
= 143 8
imp 20454 1759
imp 20455 95
imp 20453 20456
imp 20448 20457
= 457 263
imp 20459 95
all 20460
imp 20461 95
+ 512 128
= 20463 263
imp 20464 95
imp 20462 20465
imp 20466 95
= 10 263
imp 20468 95
all 20469
imp 20470 95
+ 1849 0
= 20472 263
imp 20473 95
imp 20471 20474
imp 20475 95
= 268 8
imp 20435 95
imp 20477 20478
imp 20479 95
imp 20476 20480
imp 20467 20481
all 20482
= 1738 933
imp 20484 95
all 20485
imp 20486 95
+ 519 20
= 20488 933
imp 20489 95
imp 20487 20490
imp 20491 95
= 10 933
imp 20493 95
all 20494
imp 20495 95
+ 1242 0
= 20497 933
imp 20498 95
imp 20496 20499
imp 20500 95
= 265 8
imp 20502 1759
imp 20503 95
imp 20501 20504
imp 20492 20505
all 20506
all 20507
= 1738 943
imp 20509 95
all 20510
imp 20511 95
+ 11262 20
= 20513 943
imp 20514 95
imp 20512 20515
imp 20516 95
= 10 943
imp 20518 95
all 20519
imp 20520 95
+ 11951 0
= 20522 943
imp 20523 95
imp 20521 20524
imp 20525 95
imp 20526 1761
imp 20517 20527
all 20528
all 20529
all 20530
= 1743 913
imp 20532 95
imp 1742 20533
imp 20534 95
= 1752 913
imp 20536 95
imp 1751 20537
imp 20538 95
imp 20539 1761
imp 20535 20540
all 20541
all 20542
all 20543
all 20544
spec 1768 268 2377
spec 20545 143 20546
spec 20531 128 20547
spec 20508 8 20548
spec 20483 0 20549
spec 20458 20 20550
mp 20443 20551 2377
mp 20429 20552 2377
mp 20436 2377 2377
intro 20554
intro 20555
mp 20438 20553 20556
intro 20557
dne 20558
subst 20434 8 20 20559 2377
intro 20560
mp 1742 2377 2377
mp 20421 20562 2377
intro 20563
mp 20429 20561 20564
mp 1747 2377 20565
intro 20566
gen 20567
mp 20423 2377 20568
intro 20569
dne 20570
intro 20571
mp 20424 2377 2377
intro 20573
intro 20574
mp 20426 2377 20575
intro 20576
dne 20577
mp 20424 20572 20578
intro 20579
mp 20415 2377 2377
intro 20581
intro 20582
mp 20426 2377 20583
intro 20584
dne 20585
mp 20415 20580 20586
intro 20587
= 8 143
imp 17812 20589
imp 18466 20427
imp 20591 95
imp 20590 20592
mp 20591 2377 2377
intro 20594
intro 20595
mp 20593 2377 20596
intro 20597
dne 20598
mp 18466 20599 2377
mp 20427 20588 20600
intro 20601
mp 1692 2377 2377
intro 20603
intro 20604
mp 1694 2377 20605
intro 20606
dne 20607
mp 1692 20602 20608
intro 20609
mp 1694 2377 19265
intro 20611
dne 20612
mp 1690 20610 20613
intro 20614
mp 1695 20615 2377
mp 20419 2377 20616
intro 20617
gen 20618
mp 1697 20411 20619
intro 20620
dne 20621
intro 20622
intro 20623
intro 20624
gen 20625
gen 20626
gen 20627
gen 20628
mp 1776 20404 20629
intro 20630
= 268 209
imp 20632 95
all 20633
spec 1541 143 2377
= 462 1548
imp 20636 95
all 20637
imp 20638 95
= 462 456
imp 20640 95
all 20641
imp 20642 95
imp 18650 1461
imp 20643 20644
imp 124 1461
imp 466 20646
all 20647
spec 141 57 2377
spec 20648 184 20649
spec 20645 143 20650
imp 118 1546
spec 191 1 2377
spec 20652 20 20653
mp 20352 20654 20354
mp 20639 20651 20655
intro 20562
intro 20657
mp 1746 2377 20658
intro 20659
dne 20660
mp 1742 20656 20661
mp 18825 20635 20662
= 143 20
imp 1757 95
imp 20664 20665
imp 20666 95
= 457 9
imp 20668 95
all 20669
imp 20670 95
* 209 143
+ 20672 128
= 20673 265
imp 20674 95
imp 20671 20675
imp 20676 95
* 209 20
+ 20678 8
= 20679 265
imp 20680 95
imp 189 20681
imp 20682 95
= 129 268
imp 20684 95
all 20685
imp 20686 95
= 269 128
imp 20688 95
all 20689
imp 20690 95
= 11 265
imp 20692 95
all 20693
imp 20694 95
= 268 0
imp 20695 20696
imp 18636 20697
spec 230 143 2377
spec 20698 20 20699
= 1738 184
imp 20701 95
all 20702
imp 20703 95
* 9 128
+ 20705 20
= 20706 263
+ 64 143
= 20708 263
= 11 143
imp 20710 95
all 20711
imp 20712 95
imp 20709 20713
imp 20707 20714
imp 20704 20715
= 457 1548
imp 20717 95
all 20718
imp 20719 95
* 184 8
+ 20721 128
= 20722 933
* 184 0
+ 20724 268
= 20725 933
imp 20726 220
imp 20723 20727
imp 20720 20728
all 20729
+ 1718 0
= 20731 456
imp 20732 95
all 20733
imp 20734 95
* 1548 8
+ 20736 143
= 20737 943
+ 1553 20
= 20739 943
imp 20740 220
imp 20738 20741
imp 20735 20742
all 20743
all 20744
= 1724 913
= 1727 913
imp 20747 220
imp 20746 20748
imp 1722 20749
all 20750
all 20751
all 20752
= 1724 922
= 1727 922
imp 20755 220
imp 20754 20756
imp 1722 20757
all 20758
all 20759
all 20760
all 20761
spec 1736 265 2377
spec 20762 0 20763
spec 20753 8 20764
spec 20745 128 20765
spec 20730 20 20766
spec 20716 143 20767
mp 189 20768 2377
mp 20680 20769 2377
mp 20674 20770 2377
mp 20691 20700 20771
= 20731 184
imp 20773 95
all 20774
imp 20775 95
* 9 268
+ 20777 143
= 20778 263
+ 64 20
= 20780 263
imp 20781 20695
imp 20779 20782
imp 20776 20783
+ 18613 0
= 20785 1548
imp 20786 95
all 20787
imp 20788 95
+ 20721 268
= 20790 933
+ 20724 128
= 20792 933
imp 20793 220
imp 20791 20794
imp 20789 20795
all 20796
s 263
+ 20798 0
= 20799 456
imp 20800 95
all 20801
imp 20802 95
+ 20736 265
= 20804 943
imp 20805 20741
imp 20803 20806
all 20807
all 20808
spec 20753 128 20764
spec 20809 8 20810
spec 20797 143 20811
spec 20784 20 20812
mp 20671 20813 2377
mp 20674 20814 2377
mp 20680 20815 2377
mp 20687 20772 20816
mp 20664 2377 20817
+ 20672 8
= 20673 20819
= 10988 45
imp 20821 20664
= 2244 16
imp 20823 20477
all 20824
spec 49 128 2377
spec 20825 8 20826
spec 20822 20672 20827
= 20778 0
= 263 0
= 20706 20780
refl 143
law 20832
subst 18869 143 20 20817 20833
refl 20679
law 20835
subst 20831 20 143 20834 20836
= 0 20706
subst 20838 20679 265 2377 20836
subst 20830 20679 20819 20837 20839
subst 20829 265 20819 20840 2377
mp 20820 20828 20841
mp 1757 20818 20842
intro 20843
intro 20844
mp 20680 2377 2377
intro 20846
intro 20847
mp 20682 2377 20848
intro 20849
dne 20850
mp 20680 20845 20851
intro 20852
mp 189 2377 2377
intro 20854
intro 20855
mp 20682 2377 20856
intro 20857
dne 20858
mp 189 20853 20859
intro 20860
+ 13403 20
= 20862 263
imp 20863 95
imp 18640 20864
imp 20865 95
subst 20866 268 209 2377 2377
mp 20683 20861 20867
intro 20868
mp 20674 2377 2377
intro 20870
intro 20871
mp 20676 2377 20872
intro 20873
dne 20874
mp 20674 20869 20875
intro 20876
mp 20671 2377 2377
intro 20878
intro 20879
mp 20676 2377 20880
intro 20881
dne 20882
mp 20671 20877 20883
intro 20884
= 20731 8
imp 20886 95
all 20887
imp 20888 95
+ 1922 143
= 20890 263
imp 20891 95
imp 20889 20892
imp 20893 95
subst 20894 268 209 2377 2377
mp 20677 20885 20895
mp 20667 2377 20896
intro 20897
gen 20898
mp 20634 20663 20899
intro 20900
dne 20901
intro 20902
intro 20903
gen 20904
gen 20905
gen 20906
gen 20907
gen 20908
gen 20909
mp 1769 20631 20910
intro 20911
* 1718 20
+ 20913 143
s 20914
+ 20915 0
= 20916 20914
imp 20917 95
all 20918
imp 20919 95
spec 197 1724 2377
* 1718 8
+ 20922 128
+ 20923 0
= 20924 20914
imp 20925 95
all 20926
imp 20927 95
= 20916 20923
imp 20929 95
all 20930
imp 20931 95
* 18613 128
+ 20933 268
s 20934
+ 20935 0
* 18613 20
+ 20937 143
= 20936 20938
imp 20939 95
all 20940
imp 20941 95
+ 20938 0
= 20943 8
imp 20944 95
all 20945
imp 20946 95
= 20936 8
imp 20948 95
all 20949
imp 20950 95
imp 20947 20951
imp 20942 20952
* 20798 143
+ 20954 265
s 20955
+ 20956 0
= 20957 20
imp 20958 95
all 20959
imp 20960 95
= 20957 8
imp 20962 95
all 20963
imp 20964 95
imp 124 20965
imp 20961 20966
all 20967
s 1724
spec 141 20969 2377
spec 20968 1727 20970
spec 20953 1724 20971
+ 20913 1718
+ 20973 0
= 20974 20923
imp 20975 95
all 20976
imp 20977 95
= 20916 20973
imp 20979 95
all 20980
imp 20981 95
+ 20933 18613
= 20936 20983
imp 20984 95
all 20985
imp 20986 95
+ 20983 0
= 20988 8
imp 20989 95
all 20990
imp 20991 95
imp 20992 20951
imp 20987 20993
+ 1723 456
spec 20968 20995 20970
spec 20994 1727 20996
+ 20913 456
+ 20998 0
= 20999 20973
imp 21000 95
all 21001
imp 21002 95
= 20916 20998
imp 21004 95
all 21005
imp 21006 95
+ 20933 1718
= 20936 21008
imp 21009 95
all 21010
imp 21011 95
+ 21008 0
= 21013 8
imp 21014 95
all 21015
imp 21016 95
imp 21017 20951
imp 21012 21018
+ 1723 1548
spec 20968 21020 20970
spec 21019 20995 21021
= 20969 21020
= 20915 0
imp 21024 20951
spec 126 20969 2377
spec 21025 21020 21026
= 0 20998
addS 1723 128
law 21029
refl 21020
law 21031
subst 21028 21020 20969 21030 21032
mp 21023 21027 21033
mp 21007 21022 21034
+ 20913 0
= 21036 20913
imp 21037 95
all 21038
imp 21039 95
+ 20933 0
= 21041 20933
imp 21042 95
all 21043
imp 21044 95
+ 20933 8
= 21013 21046
imp 21047 95
all 21048
imp 21049 95
imp 20889 21050
imp 21045 21051
+ 20954 0
= 21053 20954
imp 21054 95
all 21055
imp 21056 95
+ 20954 20
+ 21058 0
+ 20954 8
= 21059 21060
imp 21061 95
all 21062
imp 21063 95
imp 124 21064
imp 21057 21065
all 21066
s 933
* 21068 268
+ 21069 0
= 21070 128
imp 21071 95
all 21072
imp 21073 95
+ 21069 20
+ 21075 0
= 21076 151
imp 21077 95
all 21078
imp 21079 95
imp 124 21080
imp 21074 21081
all 21082
all 21083
spec 160 1723 2377
spec 21084 1723 21085
spec 21067 1548 21086
spec 21052 456 21087
spec 113 1723 2377
mp 21040 21088 21089
mp 1722 21090 2377
mp 21003 21035 21091
mp 20982 20997 21092
+ 20922 0
= 21094 20923
imp 21095 95
all 21096
imp 21097 95
= 20974 20922
imp 21099 95
all 21100
imp 21101 95
= 20988 20937
imp 21103 95
all 21104
imp 21105 95
+ 20937 0
= 21107 8
imp 21108 95
all 21109
imp 21110 95
imp 21111 20992
imp 21106 21112
+ 20954 20798
+ 21114 0
= 21115 20
imp 21116 95
all 21117
imp 21118 95
= 21115 8
imp 21120 95
all 21121
imp 21122 95
imp 124 21123
imp 21119 21124
all 21125
spec 141 20995 2377
spec 21126 1726 21127
spec 21113 1727 21128
* 1718 184
+ 21130 0
= 21131 20922
imp 21132 95
all 21133
imp 21134 95
= 20974 21130
imp 21136 95
all 21137
imp 21138 95
* 18613 1548
= 20988 21140
imp 21141 95
all 21142
imp 21143 95
+ 21140 0
= 21145 8
imp 21146 95
all 21147
imp 21148 95
imp 21149 20992
imp 21144 21150
* 456 9
spec 21126 21152 21127
spec 21151 1726 21153
= 20995 21152
= 20973 0
imp 21156 20992
spec 126 20995 2377
spec 21157 21152 21158
= 0 21130
mulS 456 8
law 21161
refl 21152
law 21163
subst 21160 21152 20995 21162 21164
mp 21155 21159 21165
mp 21139 21154 21166
= 20731 1718
imp 21168 95
all 21169
imp 21170 95
= 20785 18613
imp 21172 95
all 21173
imp 21174 95
* 18613 8
= 21145 21176
imp 21177 95
all 21178
imp 21179 95
imp 18640 21180
imp 21175 21181
= 20799 20798
imp 21183 95
all 21184
imp 21185 95
* 20798 20
+ 21187 0
* 20798 8
= 21188 21189
imp 21190 95
all 21191
imp 21192 95
imp 124 21193
imp 21186 21194
all 21195
+ 21068 0
= 21197 128
imp 21198 95
all 21199
imp 21200 95
* 21068 20
+ 21202 0
= 21203 164
imp 21204 95
all 21205
imp 21206 95
imp 124 21207
imp 21201 21208
all 21209
all 21210
spec 173 456 2377
spec 21211 456 21212
spec 21196 9 21213
spec 21182 0 21214
spec 113 456 2377
mp 21171 21215 21216
mp 202 21217 2377
mp 21135 21167 21218
mp 21102 21129 21219
= 1727 1727
spec 21096 20 2377
refl 1727
law 21223
mp 21221 21222 21224
intro 21225
mp 21098 21220 21226
mp 20978 21093 21227
mp 20932 20972 21228
= 1727 1724
= 20923 0
imp 21231 20947
spec 126 1727 2377
spec 21232 1724 21233
= 0 20914
refl 1724
law 21236
subst 21235 1724 268 2377 21237
subst 21231 268 1724 21238 2377
mp 21230 21234 21239
mp 20928 21229 21240
mp 20920 20921 21241
intro 21242
imp 220 95
spec 450 0 2377
spec 449 8 21245
mp 21244 21246 2377
mp 202 21243 21247
intro 21248
dne 21249
intro 21250
intro 21251
intro 21252
gen 21253
gen 21254
gen 21255
gen 21256
gen 21257
gen 21258
mp 1737 20912 21259
intro 21260
= 1571 143
imp 21262 95
imp 1570 21263
imp 21264 95
imp 21265 95
all 21266
imp 21267 95
imp 21268 95
all 21269
imp 21270 95
imp 1461 21271
spec 1583 8 2377
spec 21272 0 21273
spec 19286 0 19287
spec 118 0 2377
mp 118 21275 21276
subst 207 1 0 2377 19292
mp 207 2377 21278
intro 21279
mp 19284 21277 21280
mp 1461 21274 21281
imp 20139 95
imp 17812 207
imp 1756 95
all 21285
imp 21286 95
imp 18466 21287
imp 21288 95
imp 21284 21289
imp 21290 95
imp 21291 95
all 21292
imp 21293 95
spec 21292 8 2377
imp 1695 20327
imp 1756 20230
all 21297
imp 20337 20257
all 21299
all 21300
spec 1706 128 2377
spec 21301 20 21302
spec 21298 8 21303
spec 21296 0 21304
mp 1575 21305 2377
mp 1702 21295 21306
intro 21307
mp 21294 2377 21308
intro 21309
gen 21310
mp 1577 2377 21311
intro 21312
dne 21313
mp 21283 2377 21314
intro 21315
gen 21316
mp 1580 21282 21317
intro 21318
dne 21319
mp 1715 2377 21320
intro 21321
= 1 1
imp 207 21323
+ 2062 0
= 21325 20
imp 21326 95
imp 448 21327
imp 21328 95
imp 21329 95
all 21330
imp 21331 95
imp 1461 21332
imp 21333 95
imp 21324 21334
imp 21335 95
spec 1713 1 2377
intro 19292
mp 21324 2377 21338
imp 1461 19284
spec 205 1 2377
spec 21340 0 21341
mp 1461 21342 2377
subst 18321 0 1 2377 18412
mp 19283 21343 21344
intro 21345
dne 21346
intro 21347
mp 21333 21339 21348
intro 21349
mp 21336 21337 21350
intro 21351
mp 1715 2377 21352
intro 21353
mp 208 21322 21354
intro 21355
dne 21356
gen 21357
gen 21358
mp 1717 21261 21359
intro 21360
spec 21340 20 21341
= 462 184
imp 21363 95
all 21364
imp 21365 95
imp 202 1461
imp 21366 21367
spec 20648 209 20649
spec 21368 20 21369
spec 20652 0 20653
mp 118 21371 21276
mp 1546 21370 21372
mp 1570 2377 2377
intro 21374
intro 21375
mp 1574 2377 21376
intro 21377
dne 21378
mp 1570 21373 21379
mp 1591 21362 21380
mp 20347 21381 17846
intro 21382
dne 21383
intro 21384
mp 1686 2377 21385
spec 1696 0 2377
mp 1575 21387 2377
intro 21388
intro 21389
mp 1699 21386 21390
intro 21391
intro 21392
gen 21393
gen 21394
gen 21395
gen 21396
mp 1707 21361 21397
intro 21398
+ 128 75
+ 1 76
= 21400 21401
imp 21402 95
all 21403
imp 21404 95
imp 21405 95
all 21406
imp 21407 95
spec 1409 0 2377
spec 1408 8 21409
+ 143 75
= 21411 21401
imp 21412 95
all 21413
imp 21414 95
imp 21415 95
all 21416
imp 21417 95
+ 143 76
= 21400 21419
imp 21420 95
all 21421
imp 21422 95
imp 21423 95
all 21424
imp 21425 95
+ 143 164
+ 268 309
= 21427 21428
imp 21429 95
all 21430
imp 21431 95
imp 21432 95
all 21433
imp 21434 95
+ 268 164
+ 20 309
= 21436 21437
imp 21438 95
all 21439
imp 21440 95
imp 21441 95
all 21442
imp 21443 95
= 21427 21437
imp 21445 95
all 21446
imp 21447 95
imp 21448 95
all 21449
imp 21450 95
imp 21444 21451
imp 21435 21452
+ 268 375
= 21454 1280
imp 21455 95
all 21456
imp 21457 95
imp 21458 95
all 21459
imp 21460 95
= 21454 1271
imp 21462 95
all 21463
imp 21464 95
imp 21465 95
all 21466
imp 21467 95
imp 1278 21468
imp 21461 21469
all 21470
spec 1651 0 2377
spec 1650 8 21472
spec 21471 20 21473
spec 21453 1 21474
+ 128 76
= 21411 21476
imp 21477 95
all 21478
imp 21479 95
imp 21480 95
all 21481
imp 21482 95
= 1395 21428
imp 21484 95
all 21485
imp 21486 95
imp 21487 95
all 21488
imp 21489 95
imp 21444 21490
spec 1290 0 2377
spec 1289 20 21492
spec 21491 8 21493
+ 20 2269
= 18673 21495
imp 21496 95
all 21497
imp 21498 95
imp 21499 95
all 21500
imp 21501 95
imp 21502 21444
imp 18338 21503
= 309 265
imp 21505 95
all 21506
imp 21507 95
+ 128 1242
= 21509 18780
imp 21510 95
all 21511
imp 21512 95
imp 21513 95
all 21514
imp 21515 95
imp 21516 1278
imp 21508 21517
all 21518
spec 1661 0 2377
spec 1660 128 21520
spec 21519 20 21521
spec 21504 8 21522
mp 1668 2377 2377
intro 21524
intro 21525
mp 1670 2377 21526
intro 21527
dne 21528
mp 1502 2377 2377
intro 21530
intro 21531
mp 1667 21529 21532
intro 21533
dne 21534
mp 1502 21523 21535
mp 1221 21536 2377
mp 21483 21494 21537
mp 21426 21475 21538
spec 1452 0 2377
spec 1451 20 21540
mp 1670 2377 20092
intro 21542
dne 21543
mp 1506 21541 21544
mp 21418 21539 21545
mp 21408 21410 21546
mp 1482 2377 21547
mp 1502 2377 21535
imp 18218 1506
imp 1498 21550
all 21551
imp 21552 95
imp 18338 21553
imp 21554 95
imp 21555 95
imp 1490 21556
mp 21555 2377 2377
intro 21558
intro 21559
mp 21557 2377 21560
intro 21561
dne 21562
mp 21552 2377 2377
intro 21564
intro 21565
mp 21554 21563 21566
intro 21567
dne 21568
spec 21551 0 21569
+ 268 75
= 21571 21401
imp 21572 95
all 21573
imp 21574 95
imp 21575 95
all 21576
imp 21577 95
spec 1408 128 21409
= 21571 21419
imp 21580 95
all 21581
imp 21582 95
imp 21583 95
all 21584
imp 21585 95
+ 265 164
= 21587 21428
imp 21588 95
all 21589
imp 21590 95
imp 21591 95
all 21592
imp 21593 95
= 21587 21437
imp 21595 95
all 21596
imp 21597 95
imp 21598 95
all 21599
imp 21600 95
imp 21444 21601
imp 21594 21602
+ 263 375
= 21604 1280
imp 21605 95
all 21606
imp 21607 95
imp 21608 95
all 21609
imp 21610 95
= 21604 1271
imp 21612 95
all 21613
imp 21614 95
imp 21615 95
all 21616
imp 21617 95
imp 1278 21618
imp 21611 21619
all 21620
spec 1650 128 21472
spec 21621 20 21622
spec 21603 1 21623
+ 268 76
= 21411 21625
imp 21626 95
all 21627
imp 21628 95
imp 21629 95
all 21630
imp 21631 95
spec 21491 128 21493
= 19071 18772
imp 21634 95
all 21635
imp 21636 95
imp 21637 95
all 21638
imp 21639 95
+ 268 1242
= 21641 18780
imp 21642 95
all 21643
imp 21644 95
imp 21645 95
all 21646
imp 21647 95
imp 21648 21444
imp 18362 21649
= 309 263
imp 21651 95
all 21652
imp 21653 95
imp 18805 1278
imp 21654 21655
all 21656
spec 1660 143 21520
spec 21657 20 21658
spec 21650 128 21659
mp 1498 21660 2377
+ 143 2269
= 18673 21662
imp 21663 95
all 21664
imp 21665 95
imp 21666 95
all 21667
imp 21668 95
= 1243 18780
imp 21670 95
all 21671
imp 21672 95
imp 21673 95
all 21674
imp 21675 95
imp 21676 18867
spec 18815 128 18816
spec 21677 20 21678
mp 21669 21679 2377
mp 21640 21661 21680
mp 21632 21633 21681
mp 21586 21624 21682
mp 1506 21541 2377
mp 21418 21683 21684
mp 21578 21579 21685
mp 1502 21570 21686
mp 1498 21687 2377
intro 21688
intro 21689
gen 21690
mp 1673 21549 21691
intro 21692
mp 1676 21548 21693
intro 21694
intro 21695
intro 21696
gen 21697
gen 21698
gen 21699
gen 21700
mp 1685 21399 21701
intro 21702
= 19071 18674
imp 21704 95
all 21705
imp 21706 95
imp 21707 95
all 21708
imp 21709 95
= 21641 18682
imp 21711 95
all 21712
imp 21713 95
imp 21714 95
all 21715
imp 21716 95
+ 265 11951
+ 268 1821
= 21718 21719
imp 21720 95
all 21721
imp 21722 95
imp 21723 95
all 21724
imp 21725 95
* 263 259
+ 268 21727
= 21728 18682
imp 21729 95
all 21730
imp 21731 95
spec 21724 75 2377
* 265 75
+ 143 21734
+ 128 19521
= 21735 21736
spec 21730 76 2377
= 21728 0
* 388 8
+ 143 21740
* 387 20
+ 268 21742
= 21743 0
+ 268 388
= 21745 0
= 19071 0
+ 128 19520
* 387 8
+ 143 21749
= 21750 0
* 0 2264
+ 21752 128
* 263 164
+ 143 21754
= 0 21755
= 21755 0
+ 128 21752
spec 11047 21752 11048
= 21755 144
= 21754 0
* 265 13454
* 263 13409
= 21763 0
* 0 388
* 8 387
= 21766 65
refl 21765
law 21768
subst 21767 388 2264 11906 21769
* 2283 20
* 2282 0
* 8 1244
= 21772 21773
spec 92 0 2377
spec 91 265 21775
spec 21774 20 21776
* 2269 20
* 1242 128
= 21779 13403
refl 21778
law 21781
subst 21780 2269 2283 13238 21782
= 0 21779
* 11951 0
* 933 65
= 21785 21786
all 21787
spec 92 265 2377
spec 21788 0 21789
spec 19525 20 21790
subst 21784 21778 21762 21791 21782
subst 21764 21778 21771 21783 21792
subst 21764 21771 21765 21777 21793
subst 21764 21765 21752 21770 21794
= 21754 1244
refl 19521
law 21797
subst 21796 76 13454 17242 21798
subst 21761 21762 21752 21795 21799
refl 21736
law 21801
subst 21760 19521 21752 21800 21802
subst 21757 21758 21753 21759 21803
subst 21756 21736 21753 21804 21802
= 21750 144
= 21749 0
* 2263 8
= 21808 0
* 20 2283
* 128 2282
= 21811 0
* 13454 265
* 13409 0
* 8 309
= 21814 21815
spec 91 20 21775
spec 21816 265 21817
* 76 265
* 164 263
= 21820 2273
refl 21819
law 21822
subst 21821 76 13454 17242 21823
= 0 21820
* 375 0
* 143 65
= 21826 21827
all 21828
spec 92 20 2377
spec 21829 0 21830
spec 19508 265 21831
subst 21825 21819 21810 21832 21823
subst 21812 21819 21813 21824 21833
subst 21812 21813 21752 21818 21834
* 128 1242
= 21836 309
refl 19504
law 21838
subst 21837 2269 2283 13238 21839
* 2263 0
* 128 1244
= 21841 21842
spec 21829 265 21830
spec 21843 0 21844
subst 21809 19504 21810 21840 21845
subst 21809 21810 21752 21835 21846
= 21749 70
refl 19520
law 21849
subst 21848 388 2264 11906 21850
subst 21807 19503 21752 21847 21851
refl 21748
law 21853
subst 21806 19520 21752 21852 21854
subst 21751 21758 21753 21759 21855
subst 21751 21753 21736 21805 21856
+ 143 70
= 19071 21858
= 0 387
refl 388
law 21861
subst 21860 388 268 2377 21862
refl 1214
law 21864
subst 21859 268 388 21863 21865
subst 21747 21748 21736 21857 21866
subst 21746 1214 21736 21867 2377
+ 268 13454
= 21743 21869
refl 21741
law 21871
subst 21870 388 268 2377 21872
subst 21744 1213 21736 21868 21873
* 8 2264
+ 21875 143
= 0 21743
+ 143 21875
= 269 2244
spec 18 143 2377
spec 21879 21875 21880
= 21743 269
= 21742 0
* 2264 8
* 2263 20
= 21885 0
* 20 2274
* 128 2258
= 21888 0
* 490 265
* 317 0
* 20 309
= 21891 21892
spec 19509 20 19510
spec 21893 265 21894
* 75 265
* 259 263
= 21897 2273
refl 21896
law 21899
subst 21898 75 490 17287 21900
= 0 21897
* 259 0
* 128 76
= 21903 21904
spec 21829 8 21830
spec 21905 265 21906
subst 21902 21896 21887 21907 21900
subst 21889 21896 21890 21901 21908
subst 21889 21890 21875 21895 21909
* 20 1849
* 128 392
= 21912 309
refl 21911
law 21914
subst 21913 1849 2274 12796 21915
spec 21843 8 21844
subst 21886 21911 21887 21916 21917
subst 21886 21887 21875 21910 21918
= 21742 13454
refl 21740
law 21921
subst 21920 388 2264 11906 21922
subst 21883 21884 21875 21919 21923
subst 21882 21740 21875 21924 21872
subst 21744 21878 21876 21881 21925
subst 21877 21741 21876 21926 21872
= 21728 269
= 21727 0
* 265 490
* 263 317
= 21931 0
* 8 388
* 20 387
= 21934 76
refl 21933
law 21936
subst 21935 388 2264 11906 21937
* 2274 20
* 2258 0
* 20 1244
= 21940 21941
spec 19509 265 19510
spec 21942 20 21943
* 1849 20
* 392 128
= 21946 13403
refl 21945
law 21948
subst 21947 1849 2274 12796 21949
= 0 21946
* 392 0
* 263 76
= 21952 21953
spec 21788 8 21789
spec 21954 20 21955
subst 21951 21945 21930 21956 21949
subst 21932 21945 21939 21950 21957
subst 21932 21939 21933 21944 21958
subst 21932 21933 21875 21938 21959
= 21727 1244
refl 21734
law 21962
subst 21961 75 490 17287 21963
subst 21929 21930 21875 21960 21964
refl 21735
law 21966
subst 21928 21734 21875 21965 21967
subst 21739 21878 21876 21881 21968
subst 21739 21876 21741 21927 21969
subst 21739 21741 21736 21874 21970
mp 21737 21738 21971
intro 21972
mp 21732 21733 21973
intro 21974
mp 21726 2377 21975
intro 21976
gen 21977
mp 1217 2377 21978
intro 21979
dne 21980
mp 21717 2377 21981
intro 21982
gen 21983
mp 1220 2377 21984
intro 21985
dne 21986
mp 21710 2377 21987
intro 21988
gen 21989
mp 1655 2377 21990
intro 21991
dne 21992
intro 21993
intro 21994
gen 21995
gen 21996
gen 21997
gen 21998
mp 1662 21703 21999
intro 22000
= 18700 21719
imp 22002 95
all 22003
imp 22004 95
imp 22005 95
all 22006
imp 22007 95
+ 933 17058
+ 265 16725
= 22009 22010
imp 22011 95
all 22012
imp 22013 95
imp 22014 95
all 22015
imp 22016 95
* 933 149
+ 263 22018
= 22019 21719
imp 22020 95
all 22021
imp 22022 95
spec 22015 151 2377
* 263 151
+ 265 22025
* 263 28
+ 143 22027
= 22026 22028
spec 22021 28 2377
= 22019 0
+ 265 387
+ 22032 1242
+ 263 11246
+ 22034 1819
= 22035 0
+ 268 392
+ 22037 1242
+ 265 11262
+ 22039 1819
= 22040 0
+ 21641 392
+ 265 1819
+ 22043 11262
= 22044 0
+ 18682 392
+ 268 11951
+ 22047 11262
= 22048 0
+ 2258 143
+ 2273 22050
* 933 151
+ 268 22052
= 0 22053
= 22053 0
+ 2273 2258
+ 143 22056
+ 2102 2073
+ 268 22058
= 22059 0
+ 143 2258
+ 2273 22061
+ 268 2073
+ 2102 22063
= 22064 12012
spec 21879 2258 21880
refl 22062
law 22067
subst 22065 22061 22050 22066 22068
+ 268 12012
+ 2102 269
= 22070 22071
+ 265 11
+ 8 13301
= 22073 22074
all 22075
spec 37 143 2377
spec 22076 2273 22077
spec 22072 2258 22078
subst 22060 22062 22051 22069 22079
= 22053 269
= 22052 0
* 263 45
* 933 19743
= 22084 0
+ 1244 392
+ 11951 11262
= 22087 0
+ 2273 392
+ 2102 11262
= 22090 12012
refl 22089
law 22092
subst 22091 392 2258 11679 22093
= 22087 11683
refl 22086
law 22096
subst 22095 1244 2273 12790 22097
subst 22088 22089 22056 22094 22098
spec 17061 0 17062
spec 17018 20 22100
subst 22085 22086 22056 22099 22101
= 22052 1821
spec 13364 0 13365
refl 22027
law 22105
subst 22103 28 45 22104 22106
subst 22082 22083 22056 22102 22107
refl 22028
law 22109
subst 22081 22027 22056 22108 22110
subst 22055 22057 22051 22080 22111
subst 22054 22028 22051 22112 22110
+ 2273 143
+ 22114 2258
+ 2102 268
+ 22116 2073
= 22117 0
+ 22116 0
= 22119 22071
spec 12343 143 12344
spec 22120 2258 22121
subst 22118 22062 22051 22069 22122
+ 22114 392
+ 22116 11262
= 22125 22119
refl 22124
law 22127
subst 22126 392 2258 11679 22128
= 22048 11683
= 22047 0
+ 143 2273
spec 21879 2273 21880
= 22047 269
refl 18682
law 22135
subst 22134 1244 2273 12790 22136
subst 22131 22132 22114 22133 22137
refl 22046
law 22139
subst 22130 18682 22114 22138 22140
subst 22049 22124 22115 22129 22141
subst 22049 22115 22051 22123 22142
subst 22049 22051 22028 22113 22143
= 22044 11683
refl 22042
law 22146
subst 22145 21641 18682 2377 22147
subst 22045 22046 22028 22144 22148
+ 2258 268
+ 2282 22150
= 0 22044
+ 2282 268
+ 22153 2258
+ 2060 265
+ 22155 2073
= 22156 0
+ 268 2258
+ 2282 22158
+ 265 2073
+ 2060 22160
= 22161 12168
= 13301 13304
spec 18 268 2377
spec 22163 2258 22164
refl 22159
law 22166
subst 22162 22158 22150 22165 22167
+ 22155 0
+ 2060 13301
= 22169 22170
spec 12510 268 12511
spec 22171 2258 22172
subst 22157 22159 22151 22168 22173
+ 22153 392
+ 22155 11262
= 22176 22169
refl 22175
law 22178
subst 22177 392 2258 11679 22179
= 22043 0
+ 268 2282
spec 22163 2282 22164
= 22043 13301
refl 21641
law 22185
subst 22184 1242 2282 13244 22186
subst 22181 22182 22153 22183 22187
subst 22145 21641 22153 22188 22147
subst 22045 22175 22154 22180 22189
subst 22045 22154 22151 22174 22190
subst 22152 22042 22151 22191 22147
+ 22150 2282
+ 2073 265
+ 22194 2060
= 22195 0
+ 2258 22153
+ 2073 12168
+ 2060 11358
= 22198 22199
spec 11365 2282 11366
spec 22200 268 22201
+ 2258 22182
+ 265 2060
+ 2073 22204
= 22205 11358
refl 22203
law 22207
subst 22206 22182 22153 22183 22208
+ 22194 0
+ 2073 13301
= 22210 22211
spec 11444 268 11445
spec 22212 2282 22213
subst 22196 22203 22197 22209 22214
subst 22196 22197 22151 22202 22215
+ 22150 1242
+ 22194 1819
= 22218 22210
refl 22217
law 22220
subst 22219 1242 2282 13244 22221
+ 0 1819
= 22040 22223
= 22039 0
= 22039 13301
refl 22037
law 22227
subst 22226 392 2258 11679 22228
subst 22225 22158 22150 22165 22229
refl 22038
law 22231
subst 22224 22037 22150 22230 22232
subst 22041 22217 22193 22222 22233
subst 22041 22193 22151 22216 22234
subst 22041 22151 22042 22192 22235
subst 22041 22042 22028 22149 22236
= 22035 22223
refl 22033
law 22239
subst 22238 22032 22037 2377 22240
subst 22036 22038 22028 22237 22241
+ 2263 265
+ 2282 22243
= 0 22035
+ 22243 2282
+ 11266 263
+ 22247 2060
= 22248 0
+ 2282 265
+ 2263 22250
+ 11266 12168
+ 2060 11503
= 22252 22253
spec 11545 2282 11546
spec 22254 265 22255
+ 265 2282
+ 2263 22257
+ 263 2060
+ 11266 22259
= 22260 11503
spec 19704 2282 19705
refl 22258
law 22263
subst 22261 22257 22250 22262 22264
+ 22247 0
+ 11266 13307
= 22266 22267
+ 11540 8
+ 22269 0
= 22270 11541
all 22271
spec 26 2263 2377
spec 22272 265 22273
spec 22268 2282 22274
subst 22249 22258 22251 22265 22275
subst 22249 22251 22244 22256 22276
+ 22243 1242
+ 22247 1819
= 22279 22266
refl 22278
law 22281
subst 22280 1242 2282 13244 22282
= 22034 0
+ 265 2263
spec 19704 2263 19705
= 22034 13307
refl 22032
law 22288
subst 22287 387 2263 11912 22289
subst 22284 22285 22243 22286 22290
subst 22238 22032 22243 22291 22240
subst 22036 22278 22246 22283 22292
subst 22036 22246 22244 22277 22293
subst 22245 22033 22244 22294 22240
+ 2282 2263
+ 265 22296
+ 2060 11266
+ 263 22298
= 22299 0
+ 2282 22285
+ 263 11266
+ 2060 22302
= 22303 12168
refl 22301
law 22305
subst 22304 22285 22243 22286 22306
+ 263 12168
+ 2060 13307
= 22308 22309
spec 19716 2282 19717
spec 22310 2263 22311
subst 22300 22301 22244 22307 22312
= 22019 13307
= 22018 0
* 263 19743
* 933 1202
= 22317 0
+ 1242 387
+ 1819 11246
= 22320 0
+ 2282 387
+ 2060 11246
= 22323 12168
refl 22322
law 22325
subst 22324 387 2263 11912 22326
+ 0 11246
= 22320 22328
refl 22319
law 22330
subst 22329 1242 2282 13244 22331
subst 22321 22322 22296 22327 22332
* 933 28
+ 1819 1821
= 22334 22335
spec 17061 8 17062
spec 22336 128 22337
subst 22318 22319 22296 22333 22338
= 22018 1821
refl 22025
law 22341
subst 22340 151 19743 19814 22342
subst 22315 22316 22296 22339 22343
refl 22026
law 22345
subst 22314 22025 22296 22344 22346
subst 22031 22297 22244 22313 22347
subst 22031 22244 22033 22295 22348
subst 22031 22033 22028 22242 22349
mp 22029 22030 22350
intro 22351
mp 22023 22024 22352
intro 22353
mp 22017 2377 22354
intro 22355
gen 22356
mp 21713 2377 22357
intro 22358
dne 22359
mp 22008 2377 22360
intro 22361
gen 22362
mp 21716 2377 22363
intro 22364
dne 22365
mp 18689 2377 22366
intro 22367
gen 22368
mp 1217 2377 22369
intro 22370
dne 22371
mp 18681 2377 22372
intro 22373
gen 22374
mp 1220 2377 22375
intro 22376
dne 22377
intro 22378
intro 22379
gen 22380
gen 22381
gen 22382
gen 22383
mp 1652 22001 22384
intro 22385
+ 20 57
+ 22387 0
+ 8 57
= 22388 22389
imp 22390 95
all 22391
imp 22392 95
+ 270 0
= 22394 21
imp 22395 95
all 22396
imp 22397 95
= 144 20
imp 22399 95
all 22400
imp 22401 95
imp 22398 22402
all 22403
spec 182 8 2377
spec 22404 0 22405
spec 180 57 22406
= 185 22389
imp 22408 95
all 22409
imp 22410 95
= 22388 184
imp 22412 95
all 22413
imp 22414 95
+ 128 57
+ 22416 0
= 22417 1548
imp 22418 95
all 22419
imp 22420 95
= 22417 8
imp 22422 95
all 22423
imp 22424 95
imp 18640 22425
imp 22421 22426
+ 143 57
+ 22428 0
= 22429 20
imp 22430 95
all 22431
imp 22432 95
= 22429 8
imp 22434 95
all 22435
imp 22436 95
imp 124 22437
imp 22433 22438
all 22439
spec 141 22389 2377
spec 22440 9 22441
spec 22427 13777 22442
= 22389 9
= 22387 0
imp 22445 22425
spec 126 22389 2377
spec 22446 9 22447
+ 57 8
= 0 184
= 184 0
spec 11174 57 11175
= 0 22387
s 1190
s 1292
= 22455 209
refl 22454
law 22457
subst 22456 1190 8 11180 22458
addS 8 1
law 22460
subst 22445 22454 9 22459 22461
refl 22389
law 22463
subst 22453 22389 9 22462 22464
subst 22451 22389 22449 22452 22465
refl 9
law 22467
subst 22450 9 22449 22466 22468
subst 22445 22449 9 22469 22452
mp 22444 22448 22470
mp 22415 22443 22471
= 10 22389
imp 22473 95
all 22474
imp 22475 95
imp 202 18640
imp 20704 22477
spec 18653 209 18654
spec 22478 13777 22479
mp 189 22480 2377
= 209 13777
= 9 0
imp 22483 202
spec 126 209 2377
spec 22484 13777 22485
= 0 22389
spec 18 0 2377
spec 17 57 22488
refl 13777
law 22490
subst 22487 13777 462 22489 22491
= 22389 0
s 2
= 22454 209
refl 22494
law 22496
subst 22495 2 0 11116 22497
addS 0 1
law 22499
subst 22493 22494 209 22498 22500
subst 22487 13777 209 22501 22491
subst 22483 13777 462 22489 22502
subst 22483 462 13777 22492 22503
mp 22482 22486 22504
mp 22476 22481 22505
mp 22411 22472 22506
mp 22393 22407 22507
intro 22508
gen 22509
gen 22510
mp 1630 22386 22511
intro 22512
imp 1603 95
all 22514
imp 22515 95
imp 20215 95
all 22517
imp 22518 95
spec 22517 0 2377
imp 1695 20215
imp 1756 20243
all 22522
imp 20337 20270
all 22524
all 22525
spec 1607 128 2377
spec 22526 20 22527
spec 22523 8 22528
spec 22521 0 22529
mp 1575 22530 2377
mp 1603 22520 22531
intro 22532
mp 22519 2377 22533
intro 22534
gen 22535
mp 1577 2377 22536
intro 22537
dne 22538
mp 22516 2377 22539
intro 22540
gen 22541
mp 1580 21282 22542
intro 22543
dne 22544
mp 1625 2377 22545
intro 22546
= 8 8
imp 207 22548
+ 65 20
= 22550 20
imp 22551 95
all 22552
imp 22553 95
imp 22554 95
imp 202 22555
imp 22556 95
imp 1461 22557
imp 22558 95
imp 22549 22559
imp 22560 95
spec 1623 8 2377
refl 8
law 22563
intro 22564
mp 22549 2377 22565
mp 22558 22566 21348
intro 22567
mp 22561 22562 22568
intro 22569
mp 1625 2377 22570
intro 22571
mp 208 22547 22572
intro 22573
dne 22574
gen 22575
gen 22576
mp 1627 22513 22577
intro 22578
mp 1587 2377 21385
mp 1570 2377 21379
spec 1594 8 2377
mp 1574 2377 20365
intro 22583
dne 22584
mp 1572 22582 22585
intro 22586
mp 1596 22581 22587
intro 22588
intro 22589
mp 1600 22580 22590
intro 22591
intro 22592
gen 22593
gen 22594
gen 22595
gen 22596
mp 1608 22579 22597
intro 22598
spec 1541 0 2377
mp 1461 22600 2377
imp 20133 95
all 22602
imp 22603 95
imp 20146 95
all 22605
imp 22606 95
subst 1609 8 209 2377 22564
= 10 184
imp 22609 95
all 22610
imp 22611 95
+ 20724 8
= 22613 143
imp 22614 95
all 22615
imp 22616 95
imp 22617 95
imp 22612 22618
imp 22619 95
imp 22620 95
all 22621
spec 1565 0 2377
spec 1564 20 22623
= 10 456
imp 22625 95
all 22626
imp 22627 95
+ 20736 0
= 22629 268
imp 22630 95
imp 22628 22631
imp 22632 95
imp 22633 95
all 22634
imp 22635 95
imp 22636 95
all 22637
imp 22638 95
= 10 1718
imp 22640 95
all 22641
imp 22642 95
+ 1723 0
= 22644 265
imp 22645 95
imp 22643 22646
imp 22647 95
imp 22648 95
all 22649
imp 22650 95
imp 22651 95
all 22652
imp 22653 95
spec 22652 0 2377
= 185 1548
imp 22656 95
all 22657
imp 22658 95
imp 22659 22615
imp 22660 95
spec 22634 8 2377
mp 22659 2377 2377
mp 22614 22663 2377
intro 22664
mp 22661 22662 22665
intro 22666
mp 22636 22655 22667
intro 22668
mp 22654 2377 22669
intro 22670
gen 22671
mp 22616 2377 22672
intro 22673
dne 22674
intro 22675
mp 22617 2377 2377
intro 22677
intro 22678
mp 22619 2377 22679
intro 22680
dne 22681
mp 22617 22676 22682
intro 22683
mp 22612 2377 2377
intro 22685
intro 22686
mp 22619 2377 22687
intro 22688
dne 22689
mp 22612 22684 22690
intro 22691
mp 22620 22692 2377
mp 22639 2377 22693
intro 22694
gen 22695
mp 22622 22624 22696
intro 22697
dne 22698
subst 22607 209 8 22608 22699
mp 22604 2377 22700
intro 22701
gen 22702
mp 212 22601 22703
intro 22704
dne 22705
intro 22706
gen 22707
gen 22708
mp 1584 22599 22709
intro 22710
= 1554 184
imp 22712 95
all 22713
imp 22714 95
imp 22715 95
imp 1552 22716
imp 22717 95
imp 22718 95
all 22719
imp 22720 95
imp 1564 22721
all 22722
= 22613 1
imp 22724 95
all 22725
imp 22726 95
imp 22727 95
imp 22612 22728
imp 22729 95
imp 22730 95
all 22731
imp 22732 95
ind 1564
+ 64 1
= 22735 1
imp 22736 95
all 22737
imp 22738 95
imp 22739 95
imp 1546 22740
imp 22741 95
spec 22731 1 2377
spec 1546 0 2377
mp 1546 2377 22744
* 209 1
+ 22746 1
= 22747 1
spec 22737 1 2377
* 9 1
+ 22750 1
= 22751 0
mul0 209
law 22753
add0 22746
law 22755
subst 22752 22746 1 22754 22756
mp 22748 22749 22757
intro 22758
mp 22739 22745 22759
intro 22760
mp 22742 22743 22761
intro 22762
mp 22733 22734 22763
+ 1726 8
= 22765 1548
imp 22766 95
all 22767
imp 22768 95
imp 22769 95
imp 22628 22770
imp 22771 95
imp 22772 95
all 22773
imp 22774 95
mp 1558 2377 2377
intro 22776
intro 22777
mp 1560 2377 22778
intro 22779
dne 22780
* 1718 0
+ 22782 8
= 22783 456
imp 22784 95
all 22785
imp 22786 95
imp 22787 95
imp 22643 22788
imp 22789 95
imp 22790 95
all 22791
imp 22792 95
= 9 1548
imp 22794 95
s 184
+ 22796 0
= 22797 456
imp 22798 95
all 22799
imp 22800 95
+ 1726 184
= 22802 1548
imp 22803 95
all 22804
imp 22805 95
imp 22806 95
imp 22801 22807
imp 22808 95
spec 22791 9 2377
= 185 456
imp 22811 95
all 22812
imp 22813 95
imp 22451 95
s 1548
+ 22816 0
= 22817 8
imp 22818 95
all 22819
imp 22820 95
imp 22815 22821
imp 18640 22822
spec 226 9 2377
spec 22823 1548 22824
mp 22814 22825 2377
mp 22795 22826 2377
mp 22801 2377 22827
+ 1553 9
= 22829 184
spec 22804 0 2377
+ 1723 184
= 22832 0
s 1554
+ 1723 20
s 22835
= 22836 209
refl 22834
law 22838
subst 22837 1554 20 2377 22839
addS 1553 8
law 22841
subst 22833 22834 184 22840 22842
mp 22830 22831 22843
intro 22844
mp 22806 22828 22845
intro 22846
mp 22809 22810 22847
intro 22848
mp 22793 2377 22849
intro 22850
+ 1726 1
= 22852 1548
imp 22853 95
all 22854
imp 22855 95
imp 22856 95
imp 20643 22857
imp 22858 95
spec 22791 1 2377
spec 1546 128 2377
mp 20643 2377 22861
* 1548 209
+ 22863 1
= 22864 184
spec 22854 209 2377
+ 21152 1
= 22867 0
+ 1553 1548
= 20995 0
+ 70 0
+ 70 184
= 22871 22872
= 0 456
subst 22450 9 1548 2377 22468
refl 1548
law 22876
subst 22874 1548 9 22875 22877
+ 64 9
refl 22879
law 22880
subst 22873 9 1548 22878 22881
subst 22870 22829 184 22843 22882
mulS 1548 0
law 22884
add0 22863
law 22886
subst 22868 22863 22869 22885 22887
subst 22868 22869 184 22883 22888
mp 22865 22866 22889
intro 22890
mp 22856 22862 22891
intro 22892
mp 22859 22860 22893
intro 22894
mp 22793 2377 22895
intro 22896
mp 22795 22851 22897
intro 22898
dne 22899
mp 22793 2377 22900
intro 22901
gen 22902
mp 1557 22781 22903
intro 22904
dne 22905
intro 22906
mp 1552 2377 2377
intro 22908
intro 22909
mp 1560 2377 22910
intro 22911
dne 22912
mp 1552 22907 22913
mp 22775 2377 22914
intro 22915
gen 22916
mp 1563 2377 22917
intro 22918
dne 22919
intro 22920
gen 22921
mp 22723 22764 22922
gen 22923
mp 1566 22711 22924
intro 22925
gen 21372
mp 1547 22926 22927
intro 22928
spec 214 0 2377
mp 208 22930 21346
intro 22931
gen 22932
mp 1542 22929 22933
intro 22934
spec 108 0 2377
mp 108 2377 22936
spec 98 0 2377
mp 98 2377 22938
intro 2377
intro 22940
gen 22941
mp 1533 22939 22942
intro 22943
mp 1536 22937 22944
intro 22945
gen 22946
mp 1540 22935 22947
intro 22948
imp 1506 1758
imp 1384 22950
spec 1485 8 2377
spec 22951 0 22952
mp 1521 2377 2377
intro 22954
intro 22955
mp 1523 2377 22956
intro 22957
dne 22958
mp 1518 2377 2377
intro 22960
intro 22961
mp 1520 22959 22962
intro 22963
dne 22964
spec 1517 8 22965
mp 1490 2377 2377
intro 22967
intro 22968
mp 1514 2377 22969
intro 22970
dne 22971
mp 1490 22966 22972
mp 1494 2377 2377
intro 22974
intro 22975
mp 1511 20102 22976
intro 22977
dne 22978
mp 1494 22973 22979
mp 1407 22953 22980
mp 1523 2377 21532
intro 22982
dne 22983
mp 1502 20109 22984
mp 1520 22959 20092
intro 22986
dne 22987
mp 1506 22985 22988
mp 1482 22981 22989
intro 22990
intro 22991
gen 22992
gen 22993
gen 22994
gen 22995
mp 1530 22949 22996
intro 22997
imp 1184 95
= 11 128
imp 23000 95
all 23001
imp 23002 95
imp 23003 1758
imp 137 23004
spec 230 8 2377
spec 23005 0 23006
imp 208 137
imp 1384 23008
spec 1471 8 2377
spec 23009 0 23010
mp 1407 23011 2377
mp 208 23012 2377
mp 124 23007 23013
spec 1471 0 2377
spec 1470 8 23015
mp 1482 23016 2377
mp 22999 23017 2377
mp 220 23014 23018
mp 120 2377 23019
intro 23020
subst 1609 8 1 2377 22564
subst 120 1 8 23022 2377
intro 23023
= 54 20
imp 23025 95
all 23026
imp 23027 95
spec 1477 8 2377
subst 1506 0 1 2377 2377
mp 23028 23029 23030
mp 1184 23024 23031
subst 18321 0 8 23032 18412
mp 120 2377 23033
intro 23034
mp 208 23021 23035
intro 23036
dne 23037
mp 120 2377 23038
intro 23039
subst 1758 1 0 21344 2377
intro 23041
spec 1477 0 2377
subst 1482 8 1 2377 2377
mp 1476 23043 23044
mp 207 23042 23045
mp 120 2377 23046
intro 23047
mp 22999 23040 23048
intro 23049
dne 23050
intro 23051
intro 23052
gen 23053
gen 23054
mp 1486 22998 23055
intro 23056
= 0 558
refl 54
law 23059
subst 23058 54 8 2377 23060
subst 1758 54 1 17399 23061
mp 1184 2377 23062
intro 23063
gen 23064
mp 1475 2377 23065
intro 23066
dne 23067
intro 23068
gen 23069
mp 1478 23057 23070
intro 23071
= 20126 20
imp 23073 95
all 23074
imp 23075 95
= 129 164
imp 23077 95
all 23078
imp 23079 95
= 144 162
imp 23081 95
all 23082
imp 23083 95
= 163 8
imp 23085 95
all 23086
imp 23087 95
= 144 8
imp 23089 95
all 23090
imp 23091 95
imp 23088 23092
imp 23084 23093
= 269 20
imp 23095 95
all 23096
imp 23097 95
= 269 8
imp 23099 95
all 23100
imp 23101 95
imp 124 23102
imp 23098 23103
all 23104
spec 141 20 2377
spec 23105 76 23106
spec 23094 8 23107
= 144 375
imp 23109 95
all 23110
imp 23111 95
imp 1461 23112
spec 1467 20 2377
spec 23113 0 23114
mp 1461 23115 21281
mp 23080 23108 23116
= 164 0
imp 23118 23088
spec 126 76 2377
spec 23119 8 23120
mp 1404 23121 2377
mp 23076 23117 23122
intro 23123
= 164 309
refl 76
law 23126
subst 23125 0 1 2377 23127
subst 23118 1926 1 11080 23128
= 0 164
subst 23130 76 8 2377 23127
subst 1758 76 1 23129 23131
mp 1184 2377 23132
intro 23133
mp 208 23124 23134
mp 133 2377 23135
intro 23136
gen 23137
mp 1406 2377 23138
intro 23139
dne 23140
intro 23141
intro 23142
gen 23143
gen 23144
mp 1472 23072 23145
intro 23146
+ 2304 0
= 23148 75
imp 23149 95
all 23150
imp 23151 95
= 28 2304
imp 23153 95
all 23154
imp 23155 95
= 129 2300
imp 23157 95
all 23158
imp 23159 95
+ 2300 0
= 23161 8
imp 23162 95
all 23163
imp 23164 95
imp 23165 137
imp 23160 23166
imp 124 23092
imp 22402 23168
all 23169
spec 141 8 2377
spec 23170 2309 23171
spec 23167 65 23172
= 8 2309
imp 1758 137
spec 126 8 2377
spec 23175 2309 23176
= 0 2304
refl 2309
law 23179
subst 23178 2309 8 11201 23180
mp 23174 23177 23181
mp 23156 23173 23182
= 28 20
imp 23184 95
all 23185
imp 23186 95
= 23161 164
imp 23188 95
all 23189
imp 23190 95
imp 1461 23191
imp 18190 23192
= 163 375
imp 23194 95
all 23195
imp 23196 95
imp 124 23197
imp 18194 23198
all 23199
= 20219 164
imp 23201 95
all 23202
imp 23203 95
imp 124 23204
imp 20691 23205
all 23206
all 23207
spec 173 8 2377
spec 23208 8 23209
spec 23200 57 23210
spec 23193 0 23211
spec 113 8 2377
mp 23187 23212 23213
mp 1461 23214 2377
mp 23152 23183 23215
intro 23216
gen 23217
gen 23218
mp 1468 23147 23219
intro 23220
+ 1301 1352
+ 1292 1
+ 23223 1355
= 23222 23224
imp 23225 95
all 23226
imp 23227 95
imp 23228 95
all 23229
imp 23230 95
+ 3173 1352
+ 429 1
+ 23233 1355
= 23232 23234
imp 23235 95
all 23236
imp 23237 95
imp 23238 95
all 23239
imp 23240 95
= 1332 1415
imp 23242 95
imp 2468 23243
imp 23244 95
imp 23245 95
all 23246
imp 23247 95
imp 23248 95
all 23249
imp 23250 95
imp 23251 95
all 23252
imp 23253 95
imp 23254 95
all 23255
imp 23256 95
imp 23241 23257
+ 266 1352
= 23259 1356
imp 23260 95
all 23261
imp 23262 95
imp 23263 95
all 23264
imp 23265 95
= 1329 2449
imp 23267 1335
imp 23268 95
imp 23269 95
all 23270
imp 23271 95
imp 23272 95
all 23273
imp 23274 95
imp 23275 95
all 23276
imp 23277 95
imp 23278 95
all 23279
imp 23280 95
imp 23266 23281
all 23282
all 23283
spec 1449 8 2377
spec 23284 0 23285
spec 1447 1 23286
spec 23258 1 23287
+ 128 1352
+ 1292 1355
= 23289 23290
imp 23291 95
all 23292
imp 23293 95
imp 23294 95
all 23295
imp 23296 95
+ 8 2
+ 0 1190
= 23298 23299
+ 20 1190
+ 8 1292
= 23301 23302
+ 143 1352
+ 429 1355
= 23304 23305
imp 23306 95
all 23307
imp 23308 95
imp 23309 95
all 23310
imp 23311 95
+ 1301 20
+ 23313 1355
= 23232 23314
imp 23315 95
all 23316
imp 23317 95
imp 23318 95
all 23319
imp 23320 95
imp 23312 23321
imp 23303 23322
+ 20 1301
= 151 23324
+ 268 1352
+ 149 1355
= 23326 23327
imp 23328 95
all 23329
imp 23330 95
imp 23331 95
all 23332
imp 23333 95
+ 3400 1352
= 23335 23305
imp 23336 95
all 23337
imp 23338 95
imp 23339 95
all 23340
imp 23341 95
imp 23334 23342
imp 23325 23343
all 23344
+ 265 1352
+ 294 1355
= 23346 23347
imp 23348 95
all 23349
imp 23350 95
imp 23351 95
all 23352
imp 23353 95
imp 23354 23312
imp 1241 23355
all 23356
all 23357
= 351 429
+ 263 1352
= 23360 23347
imp 23361 95
all 23362
imp 23363 95
imp 23364 95
all 23365
imp 23366 95
imp 23367 23312
imp 23359 23368
all 23369
all 23370
all 23371
all 23358
all 23373
spec 1268 1351 2377
spec 23374 8 23375
spec 23372 0 23376
spec 23358 1190 23377
spec 23345 2 23378
spec 23323 1 23379
= 23301 0
= 0 23302
= 23302 11
refl 23299
law 23384
subst 23383 1190 8 11180 23385
subst 23382 23299 16 23386 23385
= 23301 28
refl 23298
law 23389
subst 23388 2 0 11116 23390
subst 23381 11 16 11176 23391
subst 23381 16 23299 23387 23392
mp 23300 23380 23393
+ 20 1355
= 23304 23395
imp 23396 95
all 23397
imp 23398 95
imp 23399 95
all 23400
imp 23401 95
= 0 1190
= 2 1
subst 23404 1 0 21344 10998
refl 2
law 23406
subst 23403 2 1 23405 23407
+ 20 1352
+ 1 1355
= 23409 23410
imp 23411 95
all 23412
imp 23413 95
imp 23414 95
all 23415
imp 23416 95
= 1355 20
imp 23418 95
all 23419
imp 23420 95
= 1355 8
imp 23422 95
all 23423
imp 23424 95
imp 23425 23417
spec 1452 1351 2377
spec 23426 8 23427
subst 23184 1 0 21344 11180
subst 23425 11 8 23429 2377
mp 23421 23428 23430
subst 23417 8 8 22564 23431
subst 23402 1 2 23408 23432
intro 23433
= 70 1
spec 1187 0 2377
spec 1186 8 23436
= 490 0
= 0 75
= 76 13454
spec 72 8 2377
spec 23440 0 23441
refl 65
law 23443
subst 23439 65 70 23442 23444
subst 23438 65 1 2377 23445
mp 23435 23437 23446
mp 22999 23447 2377
mp 207 23434 23448
mp 23297 2377 23449
intro 23450
subst 23403 2 0 11116 23407
+ 128 1355
= 23409 23453
imp 23454 95
all 23455
imp 23456 95
imp 23457 95
all 23458
imp 23459 95
= 23289 23395
imp 23461 95
all 23462
imp 23463 95
imp 23464 95
all 23465
imp 23466 95
imp 23467 23460
all 23468
spec 1290 1351 2377
spec 23469 0 23470
spec 23468 1 23471
spec 23426 0 23427
= 16 8
subst 23474 1 8 23022 11125
subst 23425 11 0 23475 2377
mp 23425 23473 23476
mp 23417 23472 23477
subst 23460 1 8 23022 23478
subst 23402 0 2 23452 23479
mp 23297 2377 23480
intro 23481
mp 22999 23451 23482
intro 23483
dne 23484
mp 23297 23394 23485
mp 23231 23288 23486
intro 23487
intro 23488
gen 23489
gen 23490
mp 1457 23221 23491
intro 23492
+ 1 372
= 1270 23494
imp 23495 95
all 23496
imp 23497 95
imp 23498 95
all 23499
imp 23500 95
= 11022 1396
imp 23502 95
all 23503
imp 23504 95
spec 23499 1 2377
= 11130 21401
spec 23503 0 2377
= 11022 0
+ 1 164
= 0 23510
= 23510 0
= 23510 5
refl 21401
law 23514
subst 23513 76 13454 17242 23515
subst 23512 18031 13454 18032 23516
subst 23511 21401 13454 23517 23515
subst 23118 13454 21401 23518 17242
subst 1758 76 21401 23519 23131
= 11022 28
refl 11130
law 23522
subst 23521 1926 1 11080 23523
subst 23509 1190 8 11180 23524
subst 23509 8 21401 23520 23525
mp 23507 23508 23526
intro 23527
mp 23505 23506 23528
intro 23529
mp 23501 2377 23530
intro 23531
gen 23532
mp 1406 2377 23533
intro 23534
dne 23535
intro 23536
gen 23537
gen 23538
mp 1453 23493 23539
intro 23540
+ 573 268
+ 577 265
= 23542 23543
imp 23544 95
imp 2450 23545
imp 23546 95
imp 23547 95
all 23548
imp 23549 95
imp 23550 95
all 23551
imp 23552 95
imp 23553 95
all 23554
imp 23555 95
imp 23556 95
all 23557
imp 23558 95
+ 573 265
+ 577 263
= 23560 23561
imp 23562 95
imp 2846 23563
imp 23564 95
imp 23565 95
all 23566
imp 23567 95
imp 23568 95
all 23569
imp 23570 95
imp 23571 95
all 23572
imp 23573 95
imp 23574 95
all 23575
imp 23576 95
* 1 348
+ 23578 556
+ 23579 559
+ 23580 263
* 57 348
+ 23582 564
+ 23583 567
+ 23584 933
= 23581 23585
+ 559 23583
+ 23587 559
+ 23588 268
+ 567 23579
+ 23590 567
+ 23591 265
= 23589 23592
imp 23593 95
imp 23586 23594
imp 23595 95
imp 23596 95
all 23597
imp 23598 95
imp 23599 95
all 23600
imp 23601 95
imp 23602 95
all 23603
imp 23604 95
spec 23575 144 2377
* 1 350
+ 23607 23582
+ 23608 559
+ 23609 265
* 57 350
+ 23611 23578
+ 23612 567
+ 23613 263
= 23610 23614
+ 559 23612
+ 23616 559
+ 23617 143
+ 567 23608
+ 23619 567
+ 23620 268
= 23618 23621
imp 23622 95
imp 23615 23623
imp 23624 95
imp 23625 95
all 23626
imp 23627 95
imp 23628 95
all 23629
imp 23630 95
spec 23603 351 2377
* 1 351
+ 23633 23611
+ 564 61
+ 23634 23635
+ 23636 268
* 57 351
+ 23638 23607
+ 556 54
+ 23639 23640
+ 23641 265
= 23637 23642
+ 23635 23639
+ 23644 23635
+ 23645 128
+ 23640 23634
+ 23647 23640
+ 23648 143
= 23646 23649
imp 23650 95
imp 23643 23651
imp 23652 95
imp 23653 95
all 23654
imp 23655 95
spec 23629 8 2377
* 1 144
+ 23658 23638
+ 23659 559
+ 23660 143
* 57 144
+ 23662 23633
+ 23663 567
+ 23664 268
= 23661 23665
+ 559 23663
+ 23667 559
+ 23668 20
+ 567 23659
+ 23670 567
+ 23671 128
= 23669 23672
imp 23673 95
imp 23666 23674
imp 23675 95
spec 23654 0 2377
+ 564 566
+ 23634 23678
+ 23679 268
= 23680 0
+ 143 268
+ 8 23682
+ 0 23683
+ 556 558
+ 23639 23685
+ 23686 265
= 0 23687
= 23687 0
+ 0 2243
+ 23690 268
+ 8 13303
+ 23692 265
= 23693 0
+ 2243 268
+ 0 23695
+ 13303 265
+ 8 23697
= 23698 11
+ 13303 0
+ 20 269
= 23700 23701
+ 128 11
= 175 23703
all 23704
spec 26 8 2377
spec 23705 143 23706
spec 23702 268 23707
refl 23696
law 23709
subst 23699 23695 23683 23708 23710
+ 23692 0
+ 8 23700
= 23712 23713
spec 26 0 2377
spec 25 2243 23715
spec 23714 268 23716
subst 23694 23696 23684 23711 23717
= 23687 13304
= 23686 0
+ 10988 8
+ 8 268
+ 23722 20
= 23723 0
+ 0 270
+ 8 294
= 23726 11
spec 21879 8 21880
refl 23725
law 23729
subst 23727 270 2243 23728 23730
+ 23722 0
+ 8 269
= 23732 23733
spec 25 143 23715
spec 23734 8 23735
subst 23724 23725 23690 23731 23736
+ 10988 567
+ 23722 23685
= 23739 23732
= 23685 0
+ 8 54
+ 20 558
= 23743 28
refl 23742
law 23745
subst 23744 54 1 17399 23746
= 23685 17403
spec 62 8 2377
refl 567
law 23750
subst 23748 566 8 23749 23751
subst 23741 23742 1190 23747 23752
subst 23741 1190 8 11180 23753
refl 23738
law 23755
subst 23740 567 8 23754 23756
+ 0 23685
= 23686 23758
= 23639 0
+ 10988 1
add0 10988
law 23762
+ 10988 23633
+ 23722 23607
= 23765 23732
= 23607 0
* 1 23722
spec 55 23722 2377
= 23607 54
spec 22163 8 22164
refl 23633
law 23772
subst 23770 351 23722 23771 23773
subst 23767 23768 1 23769 23774
refl 23764
law 23776
subst 23766 23633 1 23775 23777
+ 0 23607
= 23639 23779
= 23638 0
* 57 10988
* 57 23722
= 23783 0
* 57 143
+ 61 23785
* 57 268
+ 566 23787
= 23788 0
+ 0 23785
+ 8 23787
= 23791 11
spec 62 143 2377
refl 23790
law 23794
subst 23792 23785 143 23793 23795
+ 0 23787
= 23788 23797
spec 62 0 2377
refl 23786
law 23800
subst 23798 61 0 23799 23801
subst 23789 23790 10988 23796 23802
* 57 11
+ 566 61
= 23804 23805
all 23806
spec 80 57 2377
spec 23807 0 23808
spec 23806 143 23809
subst 23784 23786 10988 23803 23810
= 23638 61
spec 21879 0 21880
refl 23662
law 23814
subst 23812 144 10988 23813 23815
subst 23781 23782 10988 23811 23816
refl 23663
law 23818
subst 23780 23662 10988 23817 23819
subst 23760 23764 23761 23778 23820
subst 23760 23761 10988 23763 23821
refl 23664
law 23823
subst 23759 23663 10988 23822 23824
subst 23720 23738 23721 23757 23825
subst 23720 23721 23690 23737 23826
refl 23665
law 23828
subst 23719 23664 23690 23827 23829
subst 23689 23691 23684 23718 23830
subst 23688 23665 23684 23831 23829
+ 0 23722
+ 23833 143
+ 20 265
+ 8 23835
+ 23836 268
= 23837 0
+ 23722 143
+ 0 23839
+ 23835 268
+ 8 23841
= 23842 11
= 23841 0
+ 8 427
+ 20 346
= 23846 28
spec 22163 143 22164
refl 23845
law 23849
subst 23847 427 23682 23848 23850
+ 23835 0
+ 20 13301
= 23852 23853
spec 23705 268 23706
spec 23854 143 23855
subst 23844 23845 23683 23851 23856
refl 23840
law 23858
subst 23843 23839 23683 23857 23859
+ 23836 0
+ 8 23852
= 23861 23862
spec 25 23722 23715
spec 23863 143 23864
subst 23838 23840 23684 23860 23865
= 23680 2244
= 23679 0
+ 23835 8
= 23869 0
+ 8 2244
+ 8 129
= 23703 23872
all 23873
spec 37 8 2377
spec 23874 0 23875
spec 35 268 23876
+ 20 9351
= 23878 28
spec 22163 0 22164
refl 23733
law 23881
subst 23879 269 2244 23880 23882
spec 23854 0 23855
subst 23870 23733 23871 23883 23884
subst 23870 23871 23833 23877 23885
+ 23722 559
+ 23835 23678
= 23888 23852
= 23678 0
+ 1 61
+ 1 566
= 23892 5
refl 23891
law 23894
subst 23893 61 0 23799 23895
+ 0 566
= 23678 23897
refl 559
law 23899
subst 23898 558 1 17405 23900
subst 23890 23891 5 23896 23901
subst 23890 5 0 11125 23902
refl 23887
law 23904
subst 23889 559 0 23903 23905
+ 0 23678
= 23679 23907
= 23634 0
+ 1 23722
spec 6 23722 2377
+ 1 23638
+ 1 23611
= 23913 5
= 23611 0
* 57 23835
= 23916 0
* 57 265
+ 556 23918
= 23919 0
+ 20 23918
= 23921 28
spec 62 268 2377
refl 23791
law 23924
subst 23922 23787 268 23923 23925
+ 0 23918
= 23919 23927
refl 23788
law 23929
subst 23928 566 8 23749 23930
subst 23920 23791 23722 23926 23931
* 57 28
+ 556 61
= 23933 23934
spec 23807 8 23808
spec 23935 268 23936
subst 23917 23788 23722 23932 23937
= 23611 61
refl 23638
law 23940
subst 23939 351 23722 23771 23941
subst 23915 23783 23722 23938 23942
refl 23912
law 23944
subst 23914 23638 23722 23943 23945
+ 0 23611
= 23634 23947
= 23633 0
* 1 10988
spec 55 10988 2377
= 23633 54
refl 23658
law 23953
subst 23952 144 10988 23813 23954
subst 23949 23950 1 23951 23955
refl 23659
law 23957
subst 23948 23658 1 23956 23958
subst 23909 23912 23910 23946 23959
subst 23909 23910 23722 23911 23960
refl 23660
law 23962
subst 23908 23659 23722 23961 23963
subst 23868 23887 23732 23906 23964
subst 23868 23732 23833 23886 23965
refl 23661
law 23967
subst 23867 23660 23833 23966 23968
subst 23681 23834 23684 23866 23969
subst 23681 23684 23665 23832 23970
mp 23666 2377 23971
+ 558 1355
+ 143 23973
+ 23974 20
+ 1352 54
+ 268 23976
+ 23977 128
= 23975 23978
+ 23668 23977
+ 23671 23974
= 23980 23981
+ 23678 23639
+ 23983 23678
* 1351 20
+ 23985 558
+ 265 23986
+ 23984 23987
+ 23685 23634
+ 23989 23685
+ 564 1352
+ 268 23991
+ 23990 23992
= 23988 23993
+ 23992 0
+ 23987 143
= 23995 23996
+ 23984 0
+ 23990 143
= 23998 23999
imp 23997 24000
imp 23994 24001
+ 557 23612
+ 24003 557
* 1351 128
+ 24005 564
+ 263 24006
+ 24004 24007
+ 565 23608
+ 24009 565
+ 555 23985
+ 265 24011
+ 24010 24012
= 24008 24013
+ 24012 0
+ 24007 8
= 24015 24016
+ 24004 0
+ 24010 8
= 24018 24019
imp 24017 24020
imp 24014 24021
all 24022
+ 2177 563
* 1 1086
+ 23582 24025
+ 24024 24026
+ 24027 24024
+ 24028 20
+ 23785 555
* 57 1086
+ 23578 24031
+ 24030 24032
+ 24033 24030
+ 2177 24005
+ 263 24035
+ 24034 24036
= 24029 24037
+ 24036 0
= 24039 21
+ 24028 0
+ 24034 8
= 24041 24042
imp 24040 24043
imp 24038 24044
all 24045
all 24046
+ 2176 23785
* 1 1076
+ 24031 24049
+ 24048 24050
+ 24051 24048
+ 24052 20
+ 23787 2177
* 57 1076
+ 24025 24055
+ 24054 24056
+ 24057 24054
+ 24058 128
= 24053 24059
+ 24052 0
+ 24058 8
= 24061 24062
imp 247 24063
imp 24060 24064
all 24065
all 24066
all 24067
+ 2703 23787
* 1 1066
+ 24055 24070
+ 24069 24071
+ 24072 24069
+ 24073 20
= 24074 295
+ 24073 0
= 24076 270
imp 247 24077
imp 24075 24078
all 24079
all 24080
all 24081
all 24082
spec 303 23668 2377
spec 24083 23671 24084
spec 24068 23974 24085
spec 24047 23977 24086
spec 24023 128 24087
spec 24002 20 24088
= 23988 0
+ 8 23683
+ 8 24091
+ 0 24092
+ 0 24093
+ 0 24094
= 0 23993
= 23993 0
+ 8 23722
+ 8 24098
+ 0 10988
+ 0 24100
+ 24099 24101
+ 20 23835
+ 20 24103
+ 24104 24099
= 24105 0
+ 0 24091
+ 0 24107
+ 0 24108
+ 8 24109
+ 268 265
+ 20 24111
+ 20 24112
+ 8 24113
+ 8 24114
+ 8 24115
+ 20 24116
= 24117 0
+ 8 24108
+ 0 24119
+ 20 24115
+ 8 24121
= 24122 11
= 24121 0
+ 8 24107
+ 0 24125
+ 20 24114
+ 8 24127
= 24128 11
spec 35 24091 23876
refl 24126
law 24131
subst 24129 24125 24093 24130 24132
spec 35 24107 23876
subst 24124 24126 24094 24133 24134
refl 24120
law 24136
subst 24123 24119 24094 24135 24137
spec 35 24108 23876
subst 24118 24120 24095 24138 24139
+ 24098 24101
+ 8 24141
+ 24103 24099
+ 20 24143
= 24144 28
= 24143 0
+ 0 23684
+ 0 24147
+ 8 24148
+ 8 24112
+ 8 24150
+ 8 24151
+ 20 24152
= 24153 0
+ 8 24147
+ 0 24155
+ 20 24151
+ 8 24157
= 24158 11
= 24157 0
+ 8 23684
+ 0 24161
+ 20 24150
+ 8 24163
= 24164 11
spec 35 23683 23876
refl 24162
law 24167
subst 24165 24161 24107 24166 24168
spec 35 23684 23876
subst 24160 24162 24108 24169 24170
refl 24156
law 24172
subst 24159 24155 24108 24171 24173
spec 35 24147 23876
subst 24154 24156 24109 24174 24175
+ 23722 24101
+ 8 24177
+ 23835 24099
+ 20 24179
= 24180 28
= 24179 0
+ 0 23682
+ 0 24183
+ 0 24184
+ 8 24185
+ 8 24111
+ 8 24187
+ 8 24188
+ 20 24189
= 24190 0
+ 8 24184
+ 0 24192
+ 20 24188
+ 8 24194
= 24195 11
= 24194 0
+ 8 24183
+ 0 24198
+ 20 24187
+ 8 24200
= 24201 11
spec 35 23682 23876
refl 24199
law 24204
subst 24202 24198 23684 24203 24205
spec 35 24183 23876
subst 24197 24199 24147 24206 24207
refl 24193
law 24209
subst 24196 24192 24147 24208 24210
spec 35 24184 23876
subst 24191 24193 24148 24211 24212
+ 268 24101
+ 8 24214
+ 265 24099
+ 20 24216
= 24217 28
= 24216 0
+ 268 24100
+ 0 24220
+ 265 24098
+ 8 24222
= 24223 11
= 24222 0
+ 268 10988
+ 0 24226
+ 265 23722
+ 8 24228
= 24229 11
= 24228 0
+ 0 427
+ 8 346
= 24233 11
refl 24232
law 24235
subst 24234 427 23682 23848 24236
+ 263 11
+ 8 13307
= 24238 24239
all 24240
spec 37 268 2377
spec 24241 0 24242
spec 22075 143 24243
subst 24231 24232 24183 24237 24244
refl 24227
law 24246
subst 24230 24226 24183 24245 24247
spec 22075 10988 24243
subst 24225 24227 24184 24248 24249
refl 24221
law 24251
subst 24224 24220 24184 24250 24252
spec 22075 24100 24243
subst 24219 24221 24185 24253 24254
refl 24215
law 24256
subst 24218 24214 24185 24255 24257
spec 23854 24101 23855
subst 24182 24215 24186 24258 24259
subst 24182 24186 24148 24213 24260
refl 24178
law 24262
subst 24181 24177 24148 24261 24263
+ 24103 0
+ 20 23852
= 24265 24266
spec 23705 23722 23706
spec 24267 24101 24268
subst 24146 24178 24149 24264 24269
subst 24146 24149 24109 24176 24270
refl 24142
law 24272
subst 24145 24141 24109 24271 24273
+ 24104 0
+ 20 24265
= 24275 24276
spec 23705 24098 23706
spec 24277 24101 24278
subst 24106 24142 24110 24274 24279
subst 24106 24110 24095 24140 24280
+ 24099 23974
+ 24104 23992
= 24283 24275
= 23992 0
+ 0 0
+ 0 24286
+ 143 24287
+ 8 8
+ 8 24289
+ 268 24290
= 24291 0
+ 143 24286
+ 0 24293
+ 268 24289
+ 8 24295
= 24296 11
= 24295 0
+ 0 144
+ 8 351
= 24300 11
refl 24299
law 24302
subst 24301 144 10988 23813 24303
+ 268 11
= 24305 23733
spec 22076 0 22077
spec 24306 0 24307
subst 24298 24299 24100 24304 24308
refl 24294
law 24310
subst 24297 24293 24100 24309 24311
spec 24306 24286 24307
subst 24292 24294 24101 24312 24313
= 23992 269
= 23991 0
+ 1 24287
spec 6 24287 2377
+ 1 1352
= 24319 5
= 1352 0
+ 57 57
+ 57 24322
* 24323 0
* 24323 8
= 24325 0
* 24322 0
+ 61 24327
* 24322 8
+ 566 24329
= 24330 0
+ 0 24327
+ 8 24329
= 24333 11
= 24329 0
+ 61 61
+ 566 566
= 24337 0
+ 0 61
+ 8 566
= 24340 11
refl 24339
law 24342
subst 24341 61 0 23799 24343
= 24337 23897
refl 24336
law 24346
subst 24345 61 0 23799 24347
subst 24338 24339 24286 24344 24348
= 24327 24336
* 22449 0
+ 61 65
= 24351 24352
all 24353
spec 86 57 2377
spec 24354 57 24355
spec 24350 0 24356
subst 24335 24336 24286 24349 24357
refl 24332
law 24359
subst 24334 24327 24286 24358 24360
+ 0 24329
= 24330 24362
refl 24328
law 24364
subst 24363 61 0 23799 24365
subst 24331 24332 24287 24361 24366
= 24324 24328
spec 24354 24322 24355
spec 24368 0 24369
subst 24326 24328 24287 24367 24370
= 1352 70
= 1351 0
+ 24322 57
+ 24322 0
+ 57 462
= 24375 24376
+ 22449 0
+ 57 11
= 24378 24379
all 24380
spec 26 57 2377
spec 24381 57 24382
spec 24377 57 24383
s 24322
= 0 24374
= 24374 0
+ 24322 1
s 24388
= 24389 209
add0 24322
law 24391
refl 24389
law 24393
subst 24390 24388 24322 24392 24394
addS 24322 1
law 24396
subst 24387 24389 24385 24395 24397
refl 24374
law 24399
subst 24386 24374 24385 24398 24400
= 1351 209
= 0 24322
= 24322 0
s 13828
= 24405 209
refl 24405
law 24407
subst 24406 13828 57 13830 24408
addS 57 1
law 24410
subst 24404 24405 305 24409 24411
refl 24322
law 24413
subst 24403 24322 305 24412 24414
refl 1351
law 24416
subst 24402 305 24322 24415 24417
subst 24373 24385 24374 24401 24418
subst 24373 24374 24323 24384 24419
refl 1355
law 24421
subst 24372 1351 24323 24420 24422
subst 24321 24324 24287 24371 24423
refl 23410
law 24425
subst 24320 1355 24287 24424 24426
+ 0 1352
= 23991 24428
refl 23973
law 24430
subst 24429 558 1 17405 24431
subst 24316 23410 24317 24427 24432
subst 24316 24317 24287 24318 24433
refl 23974
law 24435
subst 24315 23973 24287 24434 24436
subst 24285 24288 24101 24314 24437
refl 24282
law 24439
subst 24284 23974 24101 24438 24440
+ 0 23992
= 23993 24442
= 23990 0
+ 24098 8
+ 24103 20
= 24446 0
+ 23722 8
+ 8 24448
+ 23835 20
+ 20 24450
= 24451 28
= 24450 0
+ 20 350
= 24454 28
refl 24300
law 24456
subst 24455 351 23722 23771 24457
spec 23854 8 23855
subst 24453 24300 24098 24458 24459
refl 24449
law 24461
subst 24452 24448 24098 24460 24462
spec 24267 8 24268
subst 24447 24449 24099 24463 24464
+ 24098 567
+ 24103 23685
= 24467 24265
refl 24466
law 24469
subst 24468 567 8 23754 24470
= 23990 23758
= 23989 0
+ 8 23659
+ 20 23634
= 24475 28
refl 24474
law 24477
subst 24476 23659 23722 23961 24478
+ 0 23634
= 23989 24480
refl 23670
law 24482
subst 24481 567 8 23754 24483
subst 24473 24474 24098 24479 24484
refl 23671
law 24486
subst 24472 23670 24098 24485 24487
subst 24444 24466 24445 24471 24488
subst 24444 24445 24099 24465 24489
refl 23981
law 24491
subst 24443 23671 24099 24490 24492
subst 24097 24282 24102 24441 24493
subst 24097 24102 24095 24281 24494
subst 24096 23981 24095 24495 24492
+ 24101 24099
+ 24099 24104
= 24498 0
+ 24100 24099
+ 0 24500
+ 24098 24104
+ 8 24502
= 24503 11
= 24502 0
+ 10988 24099
+ 0 24506
+ 23722 24104
+ 8 24508
= 24509 11
= 24508 0
+ 143 24099
+ 0 24512
+ 268 24104
+ 8 24514
= 24515 11
= 24514 0
+ 143 24098
+ 8 24518
+ 268 24103
+ 20 24520
= 24521 28
= 24520 0
+ 143 23722
+ 8 24524
+ 268 23835
+ 20 24526
= 24527 28
+ 268 28
= 24529 23701
spec 22076 8 22077
spec 24530 268 24531
refl 24525
law 24533
subst 24528 24524 23683 24532 24534
spec 24530 23722 24531
subst 24523 24525 24091 24535 24536
refl 24519
law 24538
subst 24522 24518 24091 24537 24539
spec 24530 24098 24531
subst 24517 24519 24092 24540 24541
refl 24513
law 24543
subst 24516 24512 24092 24542 24544
spec 23734 24099 23735
subst 24511 24513 24093 24545 24546
refl 24507
law 24548
subst 24510 24506 24093 24547 24549
+ 24098 0
+ 8 23732
= 24551 24552
spec 25 10988 23715
spec 24553 24099 24554
subst 24505 24507 24094 24550 24555
refl 24501
law 24557
subst 24504 24500 24094 24556 24558
+ 24099 0
+ 8 24551
= 24560 24561
spec 25 24100 23715
spec 24562 24099 24563
subst 24499 24501 24095 24559 24564
+ 24101 23977
+ 24099 23987
= 24567 24560
= 23987 0
+ 20 20
+ 20 24570
+ 265 24571
= 24572 0
+ 265 24570
+ 20 24574
= 24575 28
= 24574 0
+ 265 28
= 24578 23853
spec 24241 8 24242
spec 24579 8 24580
subst 24577 24300 24098 24458 24581
refl 24296
law 24583
subst 24576 24295 24098 24582 24584
spec 24579 24289 24580
subst 24573 24296 24099 24585 24586
= 23987 13301
= 23986 0
+ 24290 1
add0 24290
law 24591
+ 24290 54
+ 24571 558
+ 24571 0
= 24594 24595
refl 24593
law 24597
subst 24596 54 1 17399 24598
= 23986 17403
= 23985 0
* 24323 20
= 24602 0
* 24322 20
+ 556 24604
= 24605 0
+ 20 24604
= 24607 28
= 24604 0
+ 556 556
= 24610 0
+ 20 556
= 24612 28
refl 24340
law 24614
subst 24613 566 8 23749 24615
+ 0 556
= 24610 24617
refl 24337
law 24619
subst 24618 566 8 23749 24620
subst 24611 24340 24289 24616 24621
spec 24350 8 24356
subst 24609 24337 24289 24622 24623
refl 24333
law 24625
subst 24608 24329 24289 24624 24626
+ 0 24604
= 24605 24628
refl 24330
law 24630
subst 24629 566 8 23749 24631
subst 24606 24333 24290 24627 24632
spec 24368 8 24369
subst 24603 24330 24290 24633 24634
= 23985 13454
refl 1352
law 24637
subst 24636 1351 24323 24420 24638
subst 24601 24325 24290 24635 24639
refl 23976
law 24641
subst 24600 1352 24290 24640 24642
subst 24589 24593 24590 24599 24643
subst 24589 24590 24290 24592 24644
refl 23977
law 24646
subst 24588 23976 24290 24645 24647
subst 24569 24291 24099 24587 24648
refl 24566
law 24650
subst 24568 23977 24099 24649 24651
+ 0 23987
= 23988 24653
= 23984 0
+ 24100 0
= 24445 0
+ 10988 0
+ 0 24658
= 24449 11
= 24448 0
spec 23734 0 23735
subst 24661 24299 24100 24304 24662
refl 24659
law 24664
subst 24660 24658 24100 24663 24665
spec 24553 0 24554
subst 24657 24659 24101 24666 24667
+ 24100 559
+ 24098 23678
= 24670 24551
refl 24669
law 24672
subst 24671 559 0 23903 24673
= 23984 23907
= 23983 0
+ 0 23663
+ 8 23639
= 24678 11
refl 24677
law 24680
subst 24679 23663 10988 23822 24681
+ 0 23639
= 23983 24683
refl 23667
law 24685
subst 24684 559 0 23903 24686
subst 24676 24677 24100 24682 24687
refl 23668
law 24689
subst 24675 23667 24100 24688 24690
subst 24655 24669 24656 24674 24691
subst 24655 24656 24101 24668 24692
refl 23980
law 24694
subst 24654 23668 24101 24693 24695
subst 24090 24566 24497 24652 24696
subst 24090 24497 24095 24565 24697
subst 24090 24095 23981 24496 24698
mp 23982 24089 24699
+ 23992 128
= 24701 0
+ 1350 1
+ 24703 1352
= 24704 0
+ 265 143
+ 24706 23985
= 24707 0
+ 128 268
+ 8 24709
+ 8 24710
+ 8 24711
= 0 23996
= 23996 0
+ 24099 128
+ 24104 143
= 24716 0
+ 24098 128
+ 8 24718
+ 24103 143
+ 20 24720
= 24721 28
= 24720 0
+ 23722 128
+ 8 24724
+ 23835 143
+ 20 24726
= 24727 28
= 24726 0
+ 8 1350
+ 20 24706
= 24731 28
spec 22163 128 22164
refl 24730
law 24734
subst 24732 1350 24709 24733 24735
spec 23854 128 23855
subst 24729 24730 24710 24736 24737
refl 24725
law 24739
subst 24728 24724 24710 24738 24740
spec 24267 128 24268
subst 24723 24725 24711 24741 24742
refl 24719
law 24744
subst 24722 24718 24711 24743 24745
spec 24277 128 24278
subst 24717 24719 24712 24746 24747
= 23996 10988
refl 23978
law 24750
subst 24749 23977 24099 24649 24751
subst 24714 24715 24712 24748 24752
subst 24713 23978 24712 24753 24751
+ 24709 24290
+ 143 265
+ 24756 24571
= 24757 0
+ 128 24099
+ 143 24104
= 24760 0
+ 128 24098
+ 8 24762
+ 143 24103
+ 20 24764
= 24765 28
= 24764 0
+ 128 23722
+ 8 24768
+ 143 23835
+ 20 24770
= 24771 28
+ 143 28
+ 20 144
= 24773 24774
all 24306
spec 37 128 2377
spec 24776 8 24777
spec 24775 268 24778
refl 24769
law 24780
subst 24772 24768 24710 24779 24781
spec 24775 23722 24778
subst 24767 24769 24711 24782 24783
refl 24763
law 24785
subst 24766 24762 24711 24784 24786
spec 24775 24098 24778
subst 24761 24763 24712 24787 24788
+ 128 24291
+ 143 24572
= 24791 144
refl 24790
law 24793
subst 24792 24291 24099 24587 24794
+ 24756 0
+ 143 13301
= 24796 24797
+ 351 0
= 24799 24305
all 24800
spec 26 128 2377
spec 24801 268 24802
spec 24798 24290 24803
subst 24758 24790 24759 24795 24804
subst 24758 24759 24712 24789 24805
+ 24709 1352
+ 24756 23985
= 24808 24796
refl 24807
law 24810
subst 24809 1352 24290 24640 24811
+ 0 23985
= 24707 24813
refl 1353
law 24815
subst 24814 1350 24709 24733 24816
subst 24708 24807 24755 24812 24817
subst 24708 24755 24712 24806 24818
subst 24708 24712 23978 24754 24819
= 0 24707
subst 24821 1353 1356 2377 24816
subst 24705 1353 23978 24820 24822
+ 0 1202
+ 0 24824
+ 0 24825
= 0 24704
+ 1202 24287
= 24755 0
+ 20 24101
= 24759 0
+ 20 24100
+ 0 24832
= 24763 11
= 24762 0
+ 20 10988
+ 0 24836
= 24769 11
+ 143 11
+ 8 144
= 24839 24840
all 24841
spec 37 20 2377
spec 24842 0 24843
spec 23873 143 24844
refl 24837
law 24846
subst 24838 24836 24824 24845 24847
spec 23873 10988 24844
subst 24835 24837 24825 24848 24849
refl 24833
law 24851
subst 24834 24832 24825 24850 24852
spec 23873 24100 24844
subst 24831 24833 24826 24853 24854
+ 20 24288
= 24790 129
refl 24856
law 24858
subst 24857 24288 24101 24314 24859
+ 24709 0
+ 128 269
= 24861 24862
= 22394 24839
all 24864
spec 26 20 2377
spec 24865 143 24866
spec 24863 24287 24867
subst 24829 24856 24830 24860 24868
subst 24829 24830 24826 24855 24869
+ 1202 1355
= 24807 24861
refl 24871
law 24873
subst 24872 1355 24287 24424 24874
= 24704 24428
= 24703 0
+ 1202 1
add0 1202
law 24879
= 24703 2
spec 21879 20 21880
refl 1354
law 24883
subst 24881 149 1202 24882 24884
subst 24877 24878 1202 24880 24885
refl 1356
law 24887
subst 24876 1354 1202 24886 24888
subst 24705 24871 24828 24875 24889
subst 24705 24828 24826 24870 24890
subst 24827 1356 24826 24891 24888
+ 24101 20
= 24715 0
+ 24100 20
+ 0 24895
= 24719 11
= 24718 0
+ 10988 20
+ 0 24899
= 24725 11
= 24724 0
+ 0 149
= 24730 11
refl 24903
law 24905
subst 24904 149 1202 24882 24906
spec 23734 20 23735
subst 24902 24903 24824 24907 24908
refl 24900
law 24910
subst 24901 24899 24824 24909 24911
spec 24553 20 24554
subst 24898 24900 24825 24912 24913
refl 24896
law 24915
subst 24897 24895 24825 24914 24916
spec 24562 20 24563
subst 24894 24896 24826 24917 24918
= 24701 2233
refl 23975
law 24921
subst 24920 23974 24101 24438 24922
subst 24702 24893 24826 24919 24923
subst 24702 24826 1356 24892 24924
subst 24702 1356 23978 24823 24925
mp 23979 24700 24926
mp 23673 23972 24927
intro 24928
mp 23676 23677 24929
intro 24930
mp 23656 23657 24931
intro 24932
mp 23631 23632 24933
intro 24934
mp 23605 23606 24935
intro 24936
mp 23577 2377 24937
intro 24938
gen 24939
mp 1359 2377 24940
intro 24941
dne 24942
mp 23559 2377 24943
intro 24944
gen 24945
mp 1362 2377 24946
intro 24947
dne 24948
intro 24949
gen 24950
gen 24951
gen 24952
gen 24953
mp 1450 23541 24954
intro 24955
= 76 1
= 1411 2467
imp 24958 1417
imp 24959 95
imp 24960 95
all 24961
imp 24962 95
imp 24963 95
all 24964
imp 24965 95
imp 24966 95
all 24967
imp 24968 95
imp 24969 95
all 24970
imp 24971 95
= 1355 151
imp 24973 95
all 24974
imp 24975 95
imp 24972 24976
imp 24957 24977
spec 1438 8 2377
spec 24978 0 24979
mp 105 24980 2377
mp 1431 24981 2377
mp 1435 2377 24982
intro 24983
intro 24984
intro 24985
gen 24986
gen 24987
mp 1445 24956 24988
intro 24989
= 20 28
= 0 1292
refl 1190
law 24993
subst 24992 1190 8 11180 24994
subst 24991 1 0 21344 24995
= 23289 23410
imp 24997 95
all 24998
imp 24999 95
imp 25000 95
all 25001
imp 25002 95
imp 23417 23425
spec 1409 1351 2377
spec 25004 8 25005
+ 1301 1355
= 23409 25007
imp 25008 95
all 25009
imp 25010 95
imp 25011 95
all 25012
imp 25013 95
subst 25014 8 8 22564 2377
subst 23402 2 1 23405 25015
mp 25003 25006 25016
subst 23425 8 11 24996 25017
intro 25018
mp 207 25019 23448
mp 1435 2377 25020
intro 25021
= 8 16
= 0 9852
refl 5
law 25025
subst 25024 5 0 11125 25026
subst 25023 1 8 23022 25027
spec 25004 0 25005
= 24319 23395
imp 25030 95
all 25031
imp 25032 95
imp 25033 95
all 25034
imp 25035 95
imp 25036 23417
spec 23469 1 23470
spec 25037 0 25038
subst 25014 8 1 2377 2377
subst 25036 2 0 11116 25040
mp 25036 25039 25041
mp 23417 25029 25042
subst 23425 0 11 25028 25043
mp 1435 2377 25044
intro 25045
mp 22999 25022 25046
intro 25047
dne 25048
intro 25049
+ 1190 0
+ 2 8
= 25051 25052
+ 1292 8
+ 1190 20
= 25054 25055
imp 23321 23312
imp 25056 25057
+ 1301 8
+ 1292 128
= 25059 25060
+ 3173 20
+ 25062 1355
= 23335 25063
imp 25064 95
all 25065
imp 25066 95
imp 25067 95
all 25068
imp 25069 95
= 23326 23305
imp 25071 95
all 25072
imp 25073 95
imp 25074 95
all 25075
imp 25076 95
imp 25070 25077
imp 25061 25078
all 25079
+ 3173 8
= 25081 23313
+ 3626 1352
+ 3400 20
+ 25084 1355
= 25083 25085
imp 25086 95
all 25087
imp 25088 95
imp 25089 95
all 25090
imp 25091 95
imp 25092 23312
imp 25082 25093
all 25094
all 25095
+ 3400 8
= 25097 429
+ 3843 1352
= 25099 23347
imp 25100 95
all 25101
imp 25102 95
imp 25103 95
all 25104
imp 25105 95
imp 25106 23312
imp 25098 25107
all 25108
all 25109
all 25110
spec 23374 1190 23375
spec 25111 2 25112
spec 25096 8 25113
spec 25080 0 25114
spec 25058 1 25115
= 25054 0
= 0 25055
= 25055 45
refl 25052
law 25120
subst 25119 2 0 11116 25121
subst 25118 25052 16 25122 25121
= 25054 16
refl 25051
law 25125
subst 25124 1190 8 11180 25126
subst 25117 11 16 11176 25127
subst 25117 16 25052 25123 25128
mp 25053 25116 25129
mp 23231 25130 2377
mp 23297 25050 25131
intro 25132
imp 23257 23241
imp 23281 23266
all 25135
all 25136
spec 1367 8 2377
spec 25137 0 25138
spec 1365 1 25139
spec 25134 1 25140
mp 1431 25141 2377
mp 23231 25133 25142
intro 25143
intro 25144
gen 25145
gen 25146
mp 1439 24990 25147
intro 25148
+ 128 162
= 372 25150
imp 25151 95
all 25152
imp 25153 95
= 372 162
imp 25155 95
all 25156
imp 25157 95
= 376 8
imp 25159 95
all 25160
imp 25161 95
= 376 270
imp 25163 95
all 25164
imp 25165 95
= 376 143
imp 25167 95
all 25168
imp 25169 95
imp 25166 25170
imp 25162 25171
= 2269 8
imp 25173 95
all 25174
imp 25175 95
= 2269 21
imp 25177 95
all 25178
imp 25179 95
= 2269 20
imp 25181 95
all 25182
imp 25183 95
imp 25180 25184
imp 25176 25185
all 25186
spec 1393 128 2377
spec 25187 20 25188
spec 25172 164 25189
= 164 164
spec 25156 8 2377
refl 164
law 25193
mp 25191 25192 25194
intro 25195
mp 25158 25190 25196
= 309 1395
spec 25152 0 2377
= 375 0
= 0 25150
refl 1395
law 25202
subst 25201 1395 1396 2377 25203
+ 1 375
= 0 25205
= 25205 0
+ 1 13403
spec 6 13403 2377
= 25205 5
refl 1396
law 25211
subst 25210 309 13403 17281 25212
subst 25207 25208 13403 25209 25213
subst 25206 1396 13403 25214 25212
subst 25200 13403 1396 25215 17281
subst 25200 1396 1395 25204 25216
mp 25198 25199 25217
intro 25218
mp 25154 25197 25219
mp 1656 2377 25220
intro 25221
gen 25222
mp 1399 2377 25223
intro 25224
dne 25225
mp 1376 2377 25226
intro 25227
gen 25228
mp 1402 2377 25229
intro 25230
dne 25231
intro 25232
gen 25233
gen 25234
mp 1410 25149 25235
intro 25236
= 309 2232
imp 25238 95
all 25239
imp 25240 95
= 372 20
imp 25242 95
all 25243
imp 25244 95
= 372 21
imp 25246 95
all 25247
imp 25248 95
= 372 8
imp 25250 95
all 25251
imp 25252 95
imp 25249 25253
imp 25245 25254
= 376 20
imp 25256 95
all 25257
imp 25258 95
= 376 21
imp 25260 95
all 25261
imp 25262 95
imp 25263 25162
imp 25259 25264
all 25265
spec 1388 20 2377
spec 25266 0 25267
spec 25255 8 25268
mp 1384 25269 2377
subst 25253 11 16 11176 2377
mp 25241 25270 25271
intro 25272
intro 25273
gen 25274
gen 25275
gen 25276
mp 1394 25237 25277
intro 25278
= 372 429
imp 25280 95
all 25281
= 376 128
imp 25283 95
all 25284
imp 25285 95
+ 295 0
= 25287 143
imp 25288 95
all 25289
imp 25290 95
spec 108 143 2377
subst 25176 1 20 17846 25292
intro 25293
+ 128 143
+ 25295 0
= 25296 4035
imp 25297 95
all 25298
imp 25299 95
= 22394 9852
imp 25301 95
all 25302
imp 25303 95
= 144 1
imp 25305 95
all 25306
imp 25307 95
imp 25304 25308
= 24799 21
imp 25310 95
all 25311
imp 25312 95
imp 25313 23098
all 25314
spec 182 20 2377
spec 25315 1 25316
spec 25309 128 25317
= 25287 4035
imp 25319 95
all 25320
imp 25321 95
= 25296 295
imp 25323 95
all 25324
imp 25325 95
+ 23682 0
= 25327 427
imp 25328 95
all 25329
imp 25330 95
+ 427 0
= 25332 8
imp 25333 95
all 25334
imp 25335 95
= 25327 8
imp 25337 95
all 25338
imp 25339 95
imp 25336 25340
imp 25331 25341
+ 24111 0
= 25343 20
imp 25344 95
all 25345
imp 25346 95
= 25343 8
imp 25348 95
all 25349
imp 25350 95
imp 124 25351
imp 25347 25352
all 25353
spec 141 1204 2377
spec 25354 429 25355
spec 25342 17984 25356
= 1204 429
= 25295 0
imp 25359 25340
spec 126 1204 2377
spec 25360 429 25361
= 0 295
refl 429
law 25364
subst 25363 429 1204 11049 25365
mp 25358 25362 25366
mp 25326 25357 25367
= 144 4035
imp 25369 95
all 25370
imp 25371 95
= 25332 268
imp 25373 95
all 25374
imp 25375 95
imp 23102 25336
imp 25376 25377
+ 346 0
= 25379 20
imp 25380 95
all 25381
imp 25382 95
= 25379 8
imp 25384 95
all 25385
imp 25386 95
imp 124 25387
imp 25383 25388
all 25389
spec 141 429 2377
spec 25390 128 25391
spec 25378 17984 25392
mp 25291 25393 2377
= 128 17984
= 143 0
imp 25396 23102
spec 126 128 2377
spec 25397 17984 25398
= 0 4035
spec 6 128 2377
refl 17984
law 25402
subst 25400 17984 128 25401 25403
mp 25395 25399 25404
mp 25372 25394 25405
mp 25322 25368 25406
mp 25300 25318 25407
mp 18277 18405 25408
mp 1585 25294 25409
intro 25410
= 20449 143
imp 25412 95
all 25413
imp 25414 95
= 25287 371
imp 25416 95
all 25417
imp 25418 95
= 25332 388
imp 25420 95
all 25421
imp 25422 95
+ 388 0
= 25424 8
imp 25425 95
all 25426
imp 25427 95
imp 25428 25336
imp 25423 25429
spec 25390 372 25391
spec 25430 128 25431
= 429 372
= 295 0
imp 25434 25336
spec 126 429 2377
spec 25435 372 25436
= 0 371
refl 372
law 25439
subst 25438 372 429 2377 25440
mp 25433 25437 25441
mp 25419 25432 25442
= 20219 143
imp 25444 95
all 25445
imp 25446 95
= 20449 415
imp 25448 95
all 25449
imp 25450 95
= 25424 391
imp 25452 95
all 25453
imp 25454 95
+ 391 0
= 25456 8
imp 25457 95
all 25458
imp 25459 95
imp 25460 25428
imp 25455 25461
+ 387 0
= 25463 20
imp 25464 95
all 25465
imp 25466 95
= 25463 8
imp 25468 95
all 25469
imp 25470 95
imp 124 25471
imp 25467 25472
all 25473
spec 141 372 2377
spec 25474 375 25475
spec 25462 128 25476
= 13301 265
imp 25478 95
all 25479
imp 25480 95
= 25424 1849
imp 25482 95
all 25483
imp 25484 95
imp 124 25485
imp 25481 25486
= 13307 263
imp 25488 95
all 25489
imp 25490 95
+ 392 0
= 25492 1242
imp 25493 95
all 25494
imp 25495 95
imp 124 25496
imp 25491 25497
all 25498
= 1990 128
imp 25500 95
all 25501
imp 25502 95
+ 1819 0
= 25504 164
imp 25505 95
all 25506
imp 25507 95
imp 124 25508
imp 25503 25509
all 25510
all 25511
spec 173 143 2377
spec 25512 143 25513
spec 25499 0 25514
spec 25487 8 25515
spec 113 143 2377
mp 18214 25516 25517
imp 137 95
imp 25519 23003
spec 222 8 2377
spec 25520 0 25521
mp 216 25522 2377
mp 220 25518 25523
mp 25451 25477 25524
= 375 128
= 415 0
imp 25527 25460
spec 126 375 2377
spec 25528 128 25529
mp 25526 25530 2377
mp 25447 25525 25531
mp 25415 25443 25532
mp 25291 25411 25533
mp 25286 2377 25534
intro 25535
= 2269 143
imp 25537 95
all 25538
imp 25539 95
spec 25538 0 2377
+ 143 376
= 25542 295
= 11889 10988
= 1849 143
imp 25544 25545
+ 0 392
= 25547 16
= 392 8
imp 25548 25549
all 25550
spec 49 376 2377
spec 25551 128 25552
spec 25546 143 25553
= 18673 0
+ 415 376
+ 391 1849
= 25557 0
* 268 28
* 265 151
= 25560 0
= 25560 2269
refl 25559
law 25563
subst 25562 28 8 2377 25564
subst 25561 371 295 2377 25565
= 0 25560
* 265 129
+ 391 2269
= 25568 25569
spec 16669 20 16670
spec 25570 0 25571
subst 25567 25559 25556 25572 25564
subst 25558 25559 295 25566 25573
= 18673 11889
= 0 391
refl 415
law 25577
subst 25576 415 143 2377 25578
refl 25542
law 25580
subst 25575 143 415 25579 25581
subst 25555 25556 295 25574 25582
mp 25543 25554 25583
mp 25283 25541 25584
intro 25585
mp 25540 2377 25586
intro 25587
gen 25588
mp 123 2377 25589
intro 25590
dne 25591
mp 25286 2377 25592
intro 25593
mp 216 25536 25594
intro 25595
dne 25596
mp 25286 2377 25597
intro 25598
gen 25599
mp 25282 2377 25600
intro 25601
dne 25602
mp 25245 2377 25603
intro 25604
gen 25605
mp 1375 2377 25606
intro 25607
dne 25608
intro 25609
intro 25610
gen 25611
gen 25612
gen 25613
mp 1389 25279 25614
intro 25615
spec 230 0 2377
spec 229 1 25617
mp 1370 25618 2377
mp 118 25619 21276
intro 25620
gen 25621
mp 1372 25616 25622
intro 25623
+ 24706 1352
+ 24703 1355
= 25625 25626
imp 25627 95
all 25628
imp 25629 95
imp 25630 95
all 25631
imp 25632 95
+ 263 268
+ 25634 1352
+ 24706 1
+ 25636 1355
= 25635 25637
imp 25638 95
all 25639
imp 25640 95
imp 25641 95
all 25642
imp 25643 95
+ 933 265
+ 25645 1352
+ 25634 1
+ 25647 1355
= 25646 25648
imp 25649 95
all 25650
imp 25651 95
imp 25652 95
all 25653
imp 25654 95
+ 943 263
+ 25656 1352
+ 25645 1
+ 25658 1355
= 25657 25659
imp 25660 95
all 25661
imp 25662 95
imp 25663 95
all 25664
imp 25665 95
+ 24048 557
+ 557 24054
+ 25668 557
+ 25667 25669
+ 25670 1352
+ 24054 565
+ 565 24048
+ 25673 565
+ 25672 25674
+ 25675 1
+ 25676 1355
= 25671 25677
imp 25678 95
all 25679
imp 25680 95
imp 25681 95
all 25682
imp 25683 95
+ 560 573
+ 25685 24706
+ 568 577
+ 25687 25634
= 25686 25688
+ 24024 23678
+ 23678 24030
+ 25691 23678
+ 25690 25692
+ 25693 25634
+ 24030 23685
+ 23685 24024
+ 25696 23685
+ 25695 25697
+ 25698 25645
= 25694 25699
+ 24069 24024
+ 23918 2176
+ 24024 25702
+ 25703 24024
+ 25701 25704
+ 25705 1352
+ 25702 24030
+ 24030 24069
+ 25708 24030
+ 25707 25709
+ 25710 20
+ 25711 1355
= 25706 25712
imp 25713 95
all 25714
imp 25715 95
imp 25716 95
all 25717
imp 25718 95
+ 913 933
+ 25720 1352
+ 25656 20
+ 25722 1355
= 25721 25723
imp 25724 95
all 25725
imp 25726 95
imp 25727 95
all 25728
imp 25729 95
imp 25719 25730
imp 25700 25731
+ 25670 8
+ 25675 25656
= 25733 25734
+ 2641 23918
+ 25736 24048
* 57 263
+ 25738 2703
+ 24048 25739
+ 25740 24048
+ 25737 25741
+ 25742 1352
+ 25739 24054
+ 24054 25736
+ 25745 24054
+ 25744 25746
+ 25747 20
+ 25748 1355
= 25743 25749
imp 25750 95
all 25751
imp 25752 95
imp 25753 95
all 25754
imp 25755 95
+ 922 943
+ 25757 1352
= 25758 23305
imp 25759 95
all 25760
imp 25761 95
imp 25762 95
all 25763
imp 25764 95
imp 25756 25765
imp 25735 25766
all 25767
+ 25705 8
= 25769 25711
+ 2640 25738
+ 25771 24069
* 57 933
+ 25773 2641
+ 24069 25774
+ 25775 24069
+ 25772 25776
+ 25777 1352
+ 25774 25702
+ 25702 25771
+ 25780 25702
+ 25779 25781
+ 25782 20
+ 25783 1355
= 25778 25784
imp 25785 95
all 25786
imp 25787 95
imp 25788 95
all 25789
imp 25790 95
imp 25791 23312
imp 25770 25792
all 25793
all 25794
+ 25742 8
= 25796 429
+ 2571 25773
+ 25798 25736
* 57 943
+ 25800 2640
+ 25736 25801
+ 25802 25736
+ 25799 25803
+ 25804 1352
= 25805 23347
imp 25806 95
all 25807
imp 25808 95
imp 25809 95
all 25810
imp 25811 95
imp 25812 23312
imp 25797 25813
all 25814
all 25815
all 25816
spec 23374 25685 23375
spec 25817 25687 25818
spec 25795 25634 25819
spec 25768 24706 25820
spec 25732 1 25821
+ 25690 263
+ 25695 933
= 25823 25824
+ 25692 0
+ 25697 265
= 25826 25827
+ 25693 13307
= 25829 25699
imp 25828 25830
imp 25825 25831
+ 25667 933
+ 25672 943
= 25833 25834
+ 25669 0
+ 25674 8
= 25836 25837
+ 25670 1990
+ 25675 1993
= 25839 25840
imp 25838 25841
imp 25835 25842
all 25843
+ 25701 943
+ 25707 913
= 25845 25846
+ 25704 0
= 25848 21
+ 25705 1953
+ 25707 20
+ 25851 16736
= 25850 25852
imp 25849 25853
imp 25847 25854
all 25855
all 25856
+ 25737 913
+ 25744 922
= 25858 25859
+ 25737 128
+ 25861 13288
+ 25744 20
+ 25863 17571
= 25862 25864
imp 247 25865
imp 25860 25866
all 25867
all 25868
all 25869
+ 25772 143
+ 25779 844
= 25871 25872
+ 25772 128
+ 25874 144
+ 25779 20
+ 25876 16788
= 25875 25877
imp 247 25878
imp 25873 25879
all 25880
all 25881
all 25882
all 25883
+ 25799 143
+ 25801 25739
+ 25886 268
= 25885 25887
+ 25799 128
+ 25889 144
+ 25886 20
+ 25891 351
= 25890 25892
imp 247 25893
imp 25888 25894
all 25895
all 25896
all 25897
all 25898
all 25899
+ 2570 25800
+ 25901 25771
+ 25902 143
= 25903 346
+ 25902 128
+ 25905 144
= 25906 352
imp 247 25907
imp 25904 25908
all 25909
all 25910
all 25911
all 25912
all 25913
all 25914
spec 362 560 2377
spec 25915 568 25916
spec 25900 263 25917
spec 25884 265 25918
spec 25870 573 25919
spec 25857 577 25920
spec 25844 268 25921
spec 25832 143 25922
mp 1331 25923 2377
mp 1334 25924 2377
mp 25689 25822 25925
+ 24011 1352
+ 24006 1
+ 25928 1355
= 25927 25929
imp 25930 95
all 25931
imp 25932 95
imp 25933 95
all 25934
imp 25935 95
+ 23973 25687
+ 23976 25685
= 25937 25938
+ 23991 25698
+ 23986 25693
= 25940 25941
+ 24035 1352
* 1351 143
+ 25944 555
+ 25945 20
+ 25946 1355
= 25943 25947
imp 25948 95
all 25949
imp 25950 95
imp 25951 95
all 25952
imp 25953 95
imp 25954 25719
imp 25942 25955
+ 24011 8
+ 24006 25670
= 25957 25958
+ 2176 25944
+ 25960 1352
* 1351 268
+ 25962 2177
+ 25963 20
+ 25964 1355
= 25961 25965
imp 25966 95
all 25967
imp 25968 95
imp 25969 95
all 25970
imp 25971 95
= 25743 23305
imp 25973 95
all 25974
imp 25975 95
imp 25976 95
all 25977
imp 25978 95
imp 25972 25979
imp 25959 25980
all 25981
+ 24035 8
= 25983 25946
+ 2703 25962
+ 25985 1352
* 1351 265
+ 25987 2176
+ 25988 20
+ 25989 1355
= 25986 25990
imp 25991 95
all 25992
imp 25993 95
imp 25994 95
all 25995
imp 25996 95
imp 25997 23312
imp 25984 25998
all 25999
all 26000
+ 25960 8
= 26002 429
+ 2641 25987
+ 26004 1352
= 26005 23347
imp 26006 95
all 26007
imp 26008 95
imp 26009 95
all 26010
imp 26011 95
imp 26012 23312
imp 26003 26013
all 26014
all 26015
all 26016
spec 23374 23973 23375
spec 26017 23976 26018
spec 26001 25685 26019
spec 25982 25687 26020
spec 25956 1 26021
= 25940 0
+ 8 1204
+ 8 26024
+ 8 26025
+ 0 26026
+ 0 26027
+ 0 26028
= 0 25941
= 25941 0
+ 0 1204
+ 0 26032
+ 0 26033
+ 24290 26034
+ 8 25295
+ 8 26036
+ 8 26037
+ 24571 26038
= 26039 0
+ 0 26025
+ 0 26041
+ 0 26042
+ 8 26043
+ 20 25295
+ 20 26045
+ 8 26046
+ 8 26047
+ 8 26048
+ 20 26049
= 26050 0
+ 8 26042
+ 0 26052
+ 20 26048
+ 8 26054
= 26055 11
= 26054 0
+ 8 26041
+ 0 26058
+ 20 26047
+ 8 26060
= 26061 11
spec 35 26025 23876
refl 26059
law 26064
subst 26062 26058 26027 26063 26065
spec 35 26041 23876
subst 26057 26059 26028 26066 26067
refl 26053
law 26069
subst 26056 26052 26028 26068 26070
spec 35 26042 23876
subst 26051 26053 26029 26071 26072
+ 24289 26034
+ 8 26074
+ 24570 26038
+ 20 26076
= 26077 28
= 26076 0
+ 0 26024
+ 0 26080
+ 0 26081
+ 8 26082
+ 8 26045
+ 8 26084
+ 8 26085
+ 20 26086
= 26087 0
+ 8 26081
+ 0 26089
+ 20 26085
+ 8 26091
= 26092 11
= 26091 0
+ 8 26080
+ 0 26095
+ 20 26084
+ 8 26097
= 26098 11
spec 35 26024 23876
refl 26096
law 26101
subst 26099 26095 26041 26100 26102
spec 35 26080 23876
subst 26094 26096 26042 26103 26104
refl 26090
law 26106
subst 26093 26089 26042 26105 26107
spec 35 26081 23876
subst 26088 26090 26043 26108 26109
+ 8 26034
+ 8 26111
+ 20 26038
+ 20 26113
= 26114 28
= 26113 0
+ 8 26033
+ 0 26117
+ 20 26037
+ 8 26119
= 26120 11
= 26119 0
+ 8 26032
+ 0 26123
+ 20 26036
+ 8 26125
= 26126 11
spec 35 1204 23876
refl 26124
law 26129
subst 26127 26123 26080 26128 26130
spec 35 26032 23876
subst 26122 26124 26081 26131 26132
refl 26118
law 26134
subst 26121 26117 26081 26133 26135
spec 35 26033 23876
subst 26116 26118 26082 26136 26137
refl 26112
law 26139
subst 26115 26111 26082 26138 26140
+ 24570 0
+ 20 28
= 26142 26143
spec 23705 8 23706
spec 26144 26034 26145
subst 26079 26112 26083 26141 26146
subst 26079 26083 26043 26110 26147
refl 26075
law 26149
subst 26078 26074 26043 26148 26150
+ 20 26142
= 24595 26152
spec 23705 24289 23706
spec 26153 26034 26154
subst 26040 26075 26044 26151 26155
subst 26040 26044 26029 26073 26156
+ 24290 25685
+ 24571 25693
= 26159 24595
= 25693 0
+ 0 2233
+ 45 26162
+ 8 2243
+ 19743 26164
= 26165 0
+ 20 26162
+ 0 26167
+ 128 26164
+ 8 26169
= 26170 11
= 26169 0
+ 20 2233
+ 0 26173
+ 128 2243
+ 8 26175
= 26176 11
spec 23873 128 24844
refl 26174
law 26179
subst 26177 26173 26032 26178 26180
spec 23873 2233 24844
subst 26172 26174 26033 26181 26182
refl 26168
law 26184
subst 26171 26167 26033 26183 26185
+ 19743 0
= 26187 23872
spec 25 20 23715
spec 26188 26162 26189
subst 26166 26168 26034 26186 26190
+ 45 573
+ 19743 25692
= 26193 26187
= 25692 0
+ 2233 0
+ 2243 8
= 26197 0
+ 0 129
+ 8 270
= 26200 11
refl 26199
law 26202
subst 26201 129 2233 13357 26203
+ 2243 0
= 26205 24840
spec 25 128 23715
spec 26206 0 26207
subst 26198 26199 26162 26204 26208
+ 2233 559
+ 2243 23678
= 26211 26205
refl 26210
law 26213
subst 26212 559 0 23903 26214
= 25692 23907
= 25691 0
+ 0 565
+ 8 24030
= 26219 11
= 24030 0
+ 128 564
+ 143 555
= 26223 144
spec 55 20 2377
refl 26222
law 26226
subst 26224 564 1 26225 26227
+ 0 555
= 24030 26229
spec 62 128 2377
refl 565
law 26232
subst 26230 563 128 26231 26233
subst 26221 26222 1301 26228 26234
subst 26221 1301 128 11053 26235
refl 26218
law 26237
subst 26220 565 128 26236 26238
+ 0 24030
= 25691 26240
refl 572
law 26242
subst 26241 559 0 23903 26243
subst 26217 26218 2233 26239 26244
refl 573
law 26246
subst 26216 572 2233 26245 26247
subst 26195 26210 26196 26215 26248
subst 26195 26196 26162 26209 26249
refl 26192
law 26251
subst 26194 573 26162 26250 26252
+ 0 25692
= 25693 26254
= 25690 0
+ 20 559
+ 128 23678
= 26258 129
refl 26257
law 26260
subst 26259 559 0 23903 26261
= 25690 23907
= 24024 0
+ 1 556
+ 1 563
= 26266 5
spec 62 20 2377
refl 26265
law 26269
subst 26267 556 20 26268 26270
+ 0 563
= 24024 26272
spec 55 128 2377
refl 557
law 26275
subst 26273 555 1 26274 26276
subst 26264 26265 17991 26271 26277
subst 26264 17991 20 18016 26278
refl 560
law 26280
subst 26263 557 20 26279 26281
subst 26256 26257 28 26262 26282
subst 26256 28 45 22104 26283
refl 25685
law 26285
subst 26255 560 45 26284 26286
subst 26161 26192 26163 26253 26287
subst 26161 26163 26034 26191 26288
refl 26158
law 26290
subst 26160 25685 26034 26289 26291
+ 0 25693
= 25941 26293
refl 25938
law 26295
subst 26294 23976 24290 24645 26296
subst 26031 26158 26035 26292 26297
subst 26031 26035 26029 26157 26298
subst 26030 25938 26029 26299 26296
+ 24287 26026
+ 20 26046
+ 24290 26302
= 26303 0
+ 24286 26026
+ 0 26305
+ 24289 26302
+ 8 26307
= 26308 11
+ 24289 0
+ 8 11
= 26310 26311
spec 25 0 23715
spec 26312 26026 26313
refl 26306
law 26315
subst 26309 26305 26028 26314 26316
+ 24290 0
+ 8 26310
= 26318 26319
spec 25 24286 23715
spec 26320 26026 26321
subst 26304 26306 26029 26317 26322
+ 24287 25687
+ 24290 25698
= 26325 26318
= 25698 0
+ 8 2232
+ 19743 26328
+ 20 1204
+ 1202 26330
= 26331 0
+ 128 26328
+ 8 26333
+ 143 26330
+ 20 26335
= 26336 28
= 26335 0
+ 128 2232
+ 8 26339
+ 143 1204
+ 20 26341
= 26342 28
= 26341 0
+ 8 429
+ 20 295
= 26346 28
refl 26345
law 26348
subst 26347 429 1204 11049 26349
spec 24775 20 24778
subst 26344 26345 26024 26350 26351
refl 26340
law 26353
subst 26343 26339 26024 26352 26354
spec 24775 2232 24778
subst 26338 26340 26025 26355 26356
refl 26334
law 26358
subst 26337 26333 26025 26357 26359
+ 1202 0
= 26361 24774
spec 23705 128 23706
spec 26362 26328 26363
subst 26332 26334 26026 26360 26364
+ 19743 577
+ 1202 25697
= 26367 26361
= 25697 0
+ 2232 8
+ 1204 20
= 26371 0
+ 8 21
+ 20 429
= 26374 28
refl 26373
law 26376
subst 26375 21 2232 13366 26377
+ 1204 0
+ 20 129
= 26379 26380
spec 23705 20 23706
spec 26381 8 26382
subst 26372 26373 26328 26378 26383
+ 2232 567
+ 1204 23685
= 26386 26379
refl 26385
law 26388
subst 26387 567 8 23754 26389
= 25697 23758
= 25696 0
+ 8 557
+ 20 24024
= 26394 28
refl 26393
law 26396
subst 26395 557 20 26279 26397
+ 0 24024
= 25696 26399
refl 576
law 26401
subst 26400 567 8 23754 26402
subst 26392 26393 2232 26398 26403
refl 577
law 26405
subst 26391 576 2232 26404 26406
subst 26369 26385 26370 26390 26407
subst 26369 26370 26328 26384 26408
refl 26366
law 26410
subst 26368 577 26328 26409 26411
+ 0 25697
= 25698 26413
= 25695 0
+ 128 567
+ 143 23685
= 26417 144
refl 26416
law 26419
subst 26418 567 8 23754 26420
= 25695 23758
refl 568
law 26423
subst 26422 565 128 26236 26424
subst 26415 26416 151 26421 26425
subst 26415 151 19743 19814 26426
refl 25687
law 26428
subst 26414 568 19743 26427 26429
subst 26327 26366 26329 26412 26430
subst 26327 26329 26026 26365 26431
refl 26324
law 26433
subst 26326 25687 26026 26432 26434
+ 0 25698
= 25940 26436
refl 25937
law 26438
subst 26437 23973 24287 24434 26439
subst 26023 26324 26301 26435 26440
subst 26023 26301 26029 26323 26441
subst 26023 26029 25938 26300 26442
mp 25939 26022 26443
+ 24006 1352
+ 24011 1
+ 26446 1355
= 26445 26447
imp 26448 95
all 26449
imp 26450 95
imp 26451 95
all 26452
imp 26453 95
+ 25945 1352
= 26455 23290
imp 26456 95
all 26457
imp 26458 95
imp 26459 95
all 26460
imp 26461 95
+ 25945 1
+ 26463 1355
= 23409 26464
imp 26465 95
all 26466
imp 26467 95
imp 26468 95
all 26469
imp 26470 95
imp 26462 26471
imp 23297 25014
all 26473
spec 1312 1351 2377
spec 26474 23976 26475
spec 26472 23973 26476
+ 25944 564
+ 26478 1352
+ 2177 23985
+ 26480 1
+ 26481 1355
= 26479 26482
imp 26483 95
all 26484
imp 26485 95
imp 26486 95
all 26487
imp 26488 95
all 26454
spec 1327 1351 2377
spec 26490 8 26491
spec 26489 0 26492
mp 26454 26477 26493
mp 25936 26444 26494
mp 25684 25926 26495
intro 26496
mp 1334 2377 2377
intro 26498
intro 26499
mp 1336 2377 26500
intro 26501
dne 26502
mp 1334 26497 26503
intro 26504
mp 1331 2377 2377
intro 26506
intro 26507
mp 1336 2377 26508
intro 26509
dne 26510
mp 1331 26505 26511
intro 26512
mp 1337 26513 2377
mp 25666 2377 26514
intro 26515
gen 26516
mp 1339 2377 26517
intro 26518
dne 26519
mp 25655 2377 26520
intro 26521
gen 26522
mp 1342 2377 26523
intro 26524
dne 26525
mp 25644 2377 26526
intro 26527
gen 26528
mp 1345 2377 26529
intro 26530
dne 26531
mp 25633 2377 26532
intro 26533
gen 26534
mp 1348 2377 26535
intro 26536
dne 26537
intro 26538
gen 26539
gen 26540
gen 26541
gen 26542
mp 1368 25624 26543
intro 26544
+ 259 558
+ 26546 164
+ 564 164
+ 26548 1
+ 26549 309
= 26547 26550
imp 26551 95
all 26552
imp 26553 95
spec 1323 0 2377
+ 75 54
+ 26556 76
+ 558 76
+ 26558 1
+ 26559 75
= 26557 26560
spec 26552 8 2377
= 26547 0
+ 26549 259
= 0 26564
= 26564 0
+ 13454 75
+ 13409 259
= 26568 17184
refl 26567
law 26570
subst 26569 75 490 17287 26571
+ 0 259
= 26564 26573
= 26549 0
= 26549 2
= 26548 0
= 26548 17246
refl 26558
law 26579
subst 26578 558 1 17405 26580
subst 26577 21401 18031 23516 26581
subst 26577 18031 13454 18032 26582
refl 26559
law 26584
subst 26576 26558 13454 26583 26585
subst 26575 18052 13454 18054 26586
refl 26560
law 26588
subst 26574 26559 13454 26587 26589
subst 26566 26567 17989 26572 26590
subst 26565 26560 17989 26591 26589
+ 317 164
= 26593 17202
refl 13562
law 26595
subst 26594 76 13454 17242 26596
= 26547 17246
= 26546 0
+ 490 54
+ 317 558
= 26601 17202
refl 26600
law 26603
subst 26602 54 1 17399 26604
= 26546 17403
refl 26556
law 26607
subst 26606 75 490 17287 26608
subst 26599 26600 18005 26605 26609
subst 26599 18005 490 18007 26610
refl 26557
law 26612
subst 26598 26556 490 26611 26613
subst 26563 13562 18044 26597 26614
subst 26563 18044 17989 18045 26615
subst 26563 17989 26560 26592 26616
mp 26561 26562 26617
intro 26618
mp 26554 26555 26619
intro 26620
gen 26621
gen 26622
gen 26623
mp 1328 26545 26624
intro 26625
= 1825 25542
imp 26627 95
all 26628
imp 26629 95
imp 26630 95
all 26631
imp 26632 95
imp 1646 26633
= 18771 21495
imp 26635 95
all 26636
imp 26637 95
imp 26638 95
all 26639
imp 26640 95
+ 20 1849
= 26642 18674
imp 26643 95
all 26644
imp 26645 95
imp 26646 95
all 26647
imp 26648 95
imp 26641 26649
all 26650
spec 1290 20 2377
spec 26651 8 26652
spec 26634 2 26653
mp 1300 26654 2377
subst 26633 2 0 11116 26655
subst 1639 8 1190 24995 26656
intro 26657
gen 26658
gen 26659
gen 26660
mp 1313 26626 26661
intro 26662
= 1631 25542
imp 26664 95
all 26665
imp 26666 95
imp 26667 95
all 26668
imp 26669 95
spec 21638 0 2377
= 1271 1270
spec 26665 8 2377
+ 143 415
= 0 26674
refl 1270
law 26676
subst 26675 1270 1271 2377 26677
mp 26672 26673 26678
intro 26679
mp 26667 26671 26680
intro 26681
mp 21640 2377 26682
intro 26683
gen 26684
mp 1274 2377 26685
intro 26686
dne 26687
mp 26670 2377 26688
intro 26689
gen 26690
mp 1277 2377 26691
intro 26692
dne 26693
intro 26694
gen 26695
gen 26696
gen 26697
mp 1291 26663 26698
intro 26699
+ 427 1242
+ 268 429
+ 26702 1244
= 26701 26703
imp 26704 95
all 26705
imp 26706 95
imp 26707 95
all 26708
imp 26709 95
+ 13303 11951
+ 26346 1821
= 26711 26712
imp 26713 95
all 26714
imp 26715 95
imp 26716 95
all 26717
imp 26718 95
+ 295 1821
= 22047 26720
imp 26721 95
all 26722
imp 26723 95
imp 26724 95
all 26725
imp 26726 95
imp 26719 26727
+ 23835 17058
+ 1204 16725
= 26729 26730
imp 26731 95
all 26732
imp 26733 95
imp 26734 95
all 26735
imp 26736 95
+ 265 17058
= 26738 18734
imp 26739 95
all 26740
imp 26741 95
imp 26742 95
all 26743
imp 26744 95
imp 26737 26745
all 26746
+ 1202 18952
+ 1204 16716
= 26748 26749
imp 26750 95
all 26751
imp 26752 95
imp 26753 95
all 26754
imp 26755 95
+ 143 18952
+ 128 16716
= 26757 26758
imp 26759 95
all 26760
imp 26761 95
imp 26762 95
all 26763
imp 26764 95
imp 26756 26765
all 26766
all 26767
spec 1225 268 2377
spec 26768 20 26769
spec 26747 11 26770
spec 26728 128 26771
+ 346 11951
= 26773 18798
imp 26774 95
all 26775
imp 26776 95
imp 26777 95
all 26778
imp 26779 95
+ 129 8
+ 270 20
= 26782 0
+ 0 19743
+ 143 21
= 0 26785
= 26785 0
+ 128 16
+ 143 2232
= 26789 0
+ 0 151
+ 8 149
= 26792 11
refl 26791
law 26794
subst 26793 151 19743 19814 26795
spec 24776 0 24777
spec 24841 8 26797
subst 26790 26791 26784 26796 26798
= 26785 144
refl 23703
law 26801
subst 26800 11 16 11176 26802
subst 26787 26788 26784 26799 26803
subst 26786 23703 26784 26804 26802
+ 2233 8
+ 2243 20
= 26807 0
spec 26206 8 26207
subst 26808 26791 26784 26796 26809
= 26782 45
refl 26781
law 26812
subst 26811 129 2233 13357 26813
subst 26783 26806 26784 26810 26814
subst 26783 26784 23703 26805 26815
+ 266 143
+ 26817 1821
= 18806 26818
imp 26819 95
all 26820
imp 26821 95
imp 26822 95
all 26823
imp 26824 95
+ 266 1821
= 18700 26826
imp 26827 95
all 26828
imp 26829 95
imp 26830 95
all 26831
imp 26832 95
+ 264 11951
+ 266 20
+ 26835 1821
= 26834 26836
imp 26837 95
all 26838
imp 26839 95
imp 26840 95
all 26841
imp 26842 95
imp 26833 26843
= 22009 18734
imp 26845 95
all 26846
imp 26847 95
imp 26848 95
all 26849
imp 26850 95
+ 933 20
+ 26852 17058
+ 429 16725
= 26853 26854
imp 26855 95
all 26856
imp 26857 95
imp 26858 95
all 26859
imp 26860 95
imp 26851 26861
all 26862
+ 149 18952
+ 429 16716
= 26864 26865
imp 26866 95
all 26867
imp 26868 95
imp 26869 95
all 26870
imp 26871 95
imp 26765 26872
all 26873
all 26874
spec 1239 268 2377
spec 26875 143 26876
spec 26863 129 26877
spec 26844 8 26878
mp 1252 26879 2377
subst 26825 270 429 2377 26880
subst 26780 26781 23703 26816 26881
mp 26710 26772 26882
intro 26883
intro 26884
gen 26885
gen 26886
gen 26887
gen 26888
gen 26889
gen 26890
mp 1269 26700 26891
intro 26892
+ 1350 1849
+ 295 2269
= 26894 26895
imp 26896 95
all 26897
imp 26898 95
imp 26899 95
all 26900
imp 26901 95
+ 24706 1242
+ 427 1244
= 26903 26904
imp 26905 95
all 26906
imp 26907 95
imp 26908 95
all 26909
imp 26910 95
+ 1350 388
= 26912 26895
imp 26913 95
all 26914
imp 26915 95
spec 26909 8 2377
spec 26914 0 2377
= 26912 0
+ 1213 20
+ 21745 128
= 26921 0
+ 1214 20
+ 19071 128
= 26924 0
+ 1922 1204
+ 295 1849
= 0 26927
= 26927 0
+ 1204 1922
+ 25295 2274
= 26931 0
+ 1922 128
+ 20 26933
+ 128 11307
+ 2274 129
= 26935 26936
spec 24842 1922 24843
spec 26937 128 26938
+ 128 1922
+ 20 26940
+ 143 2274
+ 128 26942
= 26943 129
spec 11047 1922 11048
refl 26941
law 26946
subst 26944 26940 26933 26945 26947
+ 128 144
= 25296 26949
spec 24865 128 24866
spec 26950 1922 26951
subst 26932 26941 26934 26948 26952
subst 26932 26934 26926 26939 26953
+ 25295 1849
= 26955 25296
refl 1205
law 26957
subst 26956 376 1922 11885 26958
= 26927 11889
refl 1228
law 26961
subst 26960 429 1204 11049 26962
subst 26929 1205 26930 26959 26963
subst 26929 26930 26926 26954 26964
subst 26928 1228 26926 26965 26962
+ 26933 20
+ 2274 143
+ 26968 128
= 26969 0
+ 1922 429
+ 2274 295
= 26972 11307
refl 26971
law 26974
subst 26973 429 1204 11049 26975
+ 26968 0
+ 2274 144
= 26977 26978
spec 11852 128 11853
spec 26979 20 26980
subst 26970 26971 26926 26976 26981
= 26924 2233
= 19071 144
subst 26984 376 1922 11885 21865
subst 21747 26940 26933 26945 26985
refl 26923
law 26987
subst 26983 1214 26933 26986 26988
subst 26925 26967 26926 26982 26989
subst 26925 26926 1228 26966 26990
= 26921 2233
refl 26920
law 26993
subst 26992 1213 1214 2377 26994
subst 26922 26923 1228 26991 26995
+ 1915 1202
= 0 26921
+ 1915 143
+ 26999 20
+ 2264 268
+ 27001 128
= 27002 0
+ 1915 149
+ 2264 1350
= 27005 11311
refl 27004
law 27007
subst 27006 149 1202 24882 27008
+ 27001 0
+ 2264 269
= 27010 27011
spec 11459 143 11460
spec 27012 20 27013
subst 27003 27004 26997 27009 27014
+ 143 1915
spec 21879 1915 21880
= 21745 269
refl 1213
law 27019
subst 27018 371 1915 11660 27020
subst 21746 27016 26999 27017 27021
subst 26992 1213 26999 27022 26994
subst 26922 27000 26997 27015 27023
subst 26998 26920 26997 27024 26994
+ 1202 1915
+ 24709 2264
= 27027 0
+ 20 26999
+ 128 11311
+ 2264 129
= 27030 27031
spec 24842 1915 24843
spec 27032 143 27033
+ 20 27016
+ 268 2264
+ 128 27036
= 27037 129
refl 27035
law 27039
subst 27038 27016 26999 27017 27040
spec 24863 1915 24867
subst 27028 27035 27029 27041 27042
subst 27028 27029 26997 27034 27043
+ 24709 388
= 27045 24861
refl 1203
law 27047
subst 27046 371 1915 11660 27048
+ 0 388
= 26912 27050
refl 1227
law 27052
subst 27051 149 1202 24882 27053
subst 26919 1203 27026 27049 27054
subst 26919 27026 26997 27044 27055
subst 26919 26997 26920 27025 27056
subst 26919 26920 1228 26996 27057
mp 1229 26918 27058
intro 27059
mp 26916 26917 27060
intro 27061
mp 26911 2377 27062
intro 27063
gen 27064
mp 1217 2377 27065
intro 27066
dne 27067
mp 26902 2377 27068
intro 27069
gen 27070
mp 1220 2377 27071
intro 27072
dne 27073
intro 27074
gen 27075
gen 27076
gen 27077
gen 27078
mp 1240 26893 27079
intro 27080
+ 268 1244
= 1243 27082
imp 27083 95
all 27084
imp 27085 95
imp 27086 95
all 27087
imp 27088 95
= 21745 21662
imp 27090 95
all 27091
imp 27092 95
spec 27087 8 2377
spec 27091 0 2377
+ 20 1213
+ 20 1214
= 27096 27097
+ 0 21745
+ 0 19071
= 27099 27100
= 21745 19071
imp 27101 27102
+ 0 22032
= 27104 16
= 22032 8
imp 27105 27106
all 27107
spec 49 1213 2377
spec 27108 1214 27109
spec 27103 20 27110
+ 128 21745
= 27112 0
= 27045 0
= 26955 0
+ 128 19071
= 0 27116
= 27116 0
= 27116 129
refl 27097
law 27120
subst 27119 1214 26933 26986 27121
subst 27118 26934 26926 26939 27122
subst 27117 27097 26926 27123 27121
subst 27115 26930 26926 26954 26959
subst 27115 26926 27097 27124 27125
subst 27114 1205 27097 27126 2377
= 0 27045
subst 27114 27026 26997 27044 27049
subst 27128 1203 26997 27129 27048
= 27112 129
refl 27096
law 27132
subst 27131 1213 26999 27022 27133
subst 27113 27029 26997 27034 27134
subst 27113 26997 1203 27130 27135
subst 27113 1203 27097 27127 27136
mp 27098 27111 27137
mp 1215 27095 27138
intro 27139
mp 27093 27094 27140
intro 27141
mp 27089 2377 27142
intro 27143
gen 27144
mp 1208 2377 27145
intro 27146
dne 27147
mp 21669 2377 27148
intro 27149
gen 27150
mp 1211 2377 27151
intro 27152
dne 27153
intro 27154
gen 27155
gen 27156
gen 27157
gen 27158
mp 1226 27081 27159
intro 27160
= 28 1
= 1292 0
subst 27163 2 1 23405 2377
subst 1758 1190 1 27164 24995
subst 1609 8 1 27165 22564
subst 23404 1 8 27166 10998
subst 27162 1 0 21344 27167
mp 232 2377 27168
intro 27169
mp 207 27170 23448
mp 95 2377 27171
intro 27172
= 16 1
= 5 1
= 1190 0
subst 23404 1 8 23022 10998
subst 24992 1190 2 2377 24994
subst 27176 1190 1 27177 27178
subst 120 2 1 27179 23452
subst 18321 0 1 27180 18412
subst 27175 1 0 27181 10998
subst 27174 1 8 23022 27182
mp 232 2377 27183
mp 95 2377 27184
intro 27185
mp 22999 27173 27186
intro 27187
dne 27188
intro 27189
mp 1191 2377 2377
intro 27191
intro 27192
mp 1195 2377 27193
intro 27194
dne 27195
mp 1191 27190 27196
intro 27197
intro 27198
intro 27199
gen 27200
gen 27201
mp 1201 27161 27202
intro 27203
mp 208 22930 2377
* 1 209
= 236 27206
* 128 209
= 27208 27206
imp 27209 17812
* 143 209
= 27211 237
imp 27212 20454
all 27213
spec 245 20 2377
spec 27214 1 27215
spec 27210 0 27216
mp 27207 27217 2377
intro 27218
* 128 9
= 27220 0
* 1 9
= 0 27222
spec 55 209 2377
refl 27206
law 27225
subst 27223 27206 1 27224 27226
subst 20381 1 27206 27227 2377
= 27220 309
refl 236
law 27230
subst 27229 209 8 22608 27231
subst 27221 75 27206 27228 27232
mp 27207 27219 27233
mp 1585 2377 27234
intro 27235
gen 27236
mp 212 27205 27237
intro 27238
dne 27239
intro 27240
intro 27241
gen 27242
gen 27243
mp 1188 27204 27244
intro 27245
mp 1183 27246 22940
intro 27247
= 26852 348
= 13301 270
imp 27250 95
imp 27249 27251
imp 27252 95
imp 27253 95
imp 262 27254
imp 27255 95
imp 27256 95
all 27257
imp 27258 95
imp 27259 95
all 27260
imp 27261 95
imp 27262 95
all 27263
imp 27264 95
imp 27265 95
all 27266
imp 27267 95
+ 933 128
= 17731 27269
imp 27270 272
imp 27271 95
imp 27272 95
imp 262 27273
imp 27274 95
imp 27275 95
all 27276
imp 27277 95
imp 27278 95
all 27279
imp 27280 95
imp 27281 95
all 27282
imp 27283 95
imp 27284 95
all 27285
imp 27286 95
all 27287
= 1983 266
imp 27289 272
imp 27290 95
imp 27291 95
imp 262 27292
imp 27293 95
imp 27294 95
all 27295
imp 27296 95
imp 27297 95
all 27298
imp 27299 95
imp 27300 95
all 27301
imp 27302 95
imp 27303 95
all 27304
imp 27305 95
all 27306
all 27307
spec 292 128 2377
spec 27308 20 27309
spec 27288 8 27310
spec 27268 0 27311
+ 418 1
+ 425 0
= 27313 27314
imp 27315 95
all 27316
imp 27317 95
+ 2694 11953
+ 27319 480
+ 27320 1
+ 2698 11931
+ 27322 487
+ 27323 0
= 27321 27324
imp 27325 95
all 27326
imp 27327 95
+ 516 1
+ 525 0
= 27329 27330
imp 27331 95
all 27332
imp 27333 95
+ 519 1816
+ 2629 27335
+ 27336 2694
+ 27337 1
+ 16918 521
+ 2634 27339
+ 27340 2698
+ 27341 0
= 27338 27342
imp 27343 95
all 27344
imp 27345 95
imp 24957 95
imp 9349 27347
imp 27348 95
+ 414 371
+ 413 27350
+ 306 312
+ 27351 27352
+ 27353 1
+ 422 375
+ 421 27355
+ 13409 164
+ 27356 27357
+ 27358 0
= 27354 27359
imp 27360 95
all 27361
imp 27362 95
imp 27349 27363
imp 407 106
imp 27365 95
+ 2694 11248
+ 27367 483
+ 27368 1
+ 2698 11264
+ 27370 491
+ 27371 0
= 27369 27372
imp 27373 95
all 27374
imp 27375 95
imp 27366 27376
all 27377
= 388 1
imp 27379 106
imp 27380 95
+ 509 306
+ 259 1242
+ 27382 27383
+ 27384 483
+ 27385 1
+ 2263 387
+ 392 164
+ 27387 27388
+ 27389 491
+ 27390 0
= 27386 27391
imp 27392 95
all 27393
imp 27394 95
imp 27381 27395
all 27396
all 27397
spec 501 128 2377
spec 27398 20 27399
spec 27378 8 27400
spec 27364 0 27401
mp 262 27402 2377
+ 2633 16919
+ 3006 27404
+ 27405 511
+ 27406 1
+ 16921 16918
+ 3011 27408
+ 27409 520
+ 27410 0
= 27407 27411
imp 27412 95
all 27413
imp 27414 95
spec 27413 0 2377
+ 27337 492
+ 27341 484
= 27417 27418
+ 27406 425
+ 27410 418
= 27420 27421
+ 418 0
+ 425 8
= 27423 27424
+ 27406 0
+ 27410 8
= 27426 27427
imp 27425 27428
imp 27422 27429
+ 3010 16922
+ 2558 27431
+ 27432 2629
+ 27433 27323
* 913 933
+ 27435 16921
+ 2563 27436
+ 27437 2634
+ 27438 27320
= 27434 27439
+ 27320 0
+ 27323 8
= 27441 27442
+ 27433 0
+ 27438 8
= 27444 27445
imp 27443 27446
imp 27440 27447
all 27448
+ 2562 16957
+ 2942 27450
+ 27451 3006
+ 27452 20
* 922 943
+ 27454 27435
+ 2947 27455
+ 27456 3011
+ 27457 516
= 27453 27458
+ 516 0
= 27460 21
+ 27452 0
+ 27457 8
= 27462 27463
imp 27461 27464
imp 27459 27465
all 27466
all 27467
* 844 943
+ 2946 27469
+ 3262 27470
+ 27471 2558
+ 27472 20
* 844 913
+ 27474 27454
+ 3267 27475
+ 27476 2563
+ 27477 128
= 27473 27478
+ 27472 0
+ 27477 8
= 27480 27481
imp 247 27482
imp 27479 27483
all 27484
all 27485
all 27486
* 846 913
+ 3266 27488
+ 3489 27489
+ 27490 2942
+ 27491 20
= 27492 295
+ 27491 0
= 27494 270
imp 247 27495
imp 27493 27496
all 27497
all 27498
all 27499
all 27500
spec 303 27337 2377
spec 27501 27341 27502
spec 27487 484 27503
spec 27468 492 27504
spec 27449 0 27505
spec 27430 1 27506
= 27269 345
= 9351 294
imp 27509 95
imp 27508 27510
imp 27511 95
= 13307 266
imp 27513 95
imp 1946 27514
imp 27515 95
+ 422 372
+ 421 27517
+ 13403 309
+ 27518 27519
+ 27406 27520
+ 414 376
+ 413 27522
+ 306 313
+ 27523 27524
+ 27410 27525
= 27521 27526
imp 27516 27527
+ 263 8
= 1990 27529
imp 27530 95
imp 17730 27531
imp 27532 95
+ 2698 1850
+ 27534 321
+ 27433 27535
+ 371 2269
+ 2694 27537
+ 27538 314
+ 27438 27539
= 27536 27540
imp 27533 27541
all 27542
= 1950 1942
imp 27544 1956
imp 27545 95
+ 2258 392
+ 1242 76
+ 27547 27548
+ 27549 321
+ 27452 27550
+ 509 307
+ 75 1244
+ 27552 27553
+ 27554 314
+ 27457 27555
= 27551 27556
imp 27546 27557
all 27558
all 27559
= 17739 1986
= 13288 1993
imp 27562 95
imp 27561 27563
imp 27564 95
+ 27472 322
+ 27477 315
= 27566 27567
imp 27565 27568
all 27569
all 27570
all 27571
= 16662 270
imp 27573 95
imp 17748 27574
imp 27575 95
* 846 143
+ 3266 27577
+ 3489 27578
+ 27579 9604
+ 27580 322
* 846 922
* 844 143
+ 27582 27583
+ 3494 27584
+ 27585 9608
+ 27586 315
= 27581 27587
imp 27576 27588
all 27589
all 27590
all 27591
all 27592
+ 846 128
= 17694 27594
imp 27595 272
imp 27596 95
* 846 268
* 839 143
+ 27598 27599
+ 3715 27600
+ 27601 413
+ 27602 322
+ 19137 27577
+ 3720 27604
+ 27605 421
+ 27606 315
= 27603 27607
imp 27597 27608
all 27609
all 27610
all 27611
all 27612
all 27613
= 17577 266
imp 27615 272
imp 27616 95
+ 3931 510
* 841 143
+ 512 27619
+ 27618 27620
+ 27621 413
+ 27622 322
* 841 265
+ 2884 27624
+ 19157 522
+ 27625 27626
+ 27627 421
+ 27628 315
= 27623 27629
imp 27617 27630
all 27631
all 27632
all 27633
all 27634
all 27635
all 27636
spec 535 933 2377
spec 27637 263 27638
spec 27614 265 27639
spec 27593 268 27640
spec 27572 143 27641
spec 27560 128 27642
spec 27543 20 27643
spec 27528 8 27644
mp 27512 27645 2377
mp 27419 27507 27646
mp 494 27647 2377
mp 27343 27416 27648
intro 27649
mp 27415 2377 27650
intro 27651
gen 27652
mp 496 27403 27653
intro 27654
dne 27655
intro 27656
mp 274 2377 2377
intro 27658
intro 27659
mp 276 2377 27660
intro 27661
dne 27662
mp 274 27657 27663
intro 27664
mp 262 2377 2377
intro 27666
intro 27667
mp 276 2377 27668
intro 27669
dne 27670
mp 262 27665 27671
intro 27672
mp 277 27673 2377
mp 27346 2377 27674
intro 27675
gen 27676
mp 279 2377 27677
intro 27678
dne 27679
mp 27334 2377 27680
intro 27681
gen 27682
mp 282 2377 27683
intro 27684
dne 27685
mp 27328 2377 27686
intro 27687
gen 27688
mp 285 2377 27689
intro 27690
dne 27691
mp 27318 2377 27692
intro 27693
gen 27694
mp 288 27312 27695
intro 27696
dne 27697
gen 27698
gen 27699
gen 27700
gen 27701
mp 540 27248 27702
intro 27703
+ 413 321
+ 421 314
= 27705 27706
+ 515 320
+ 524 311
= 27708 27709
+ 27336 489
+ 27340 482
= 27711 27712
+ 2694 0
+ 2698 483
= 27714 27715
+ 489 0
+ 27337 27717
= 27718 27418
imp 27716 27719
imp 27713 27720
+ 27405 424
+ 27409 417
= 27722 27723
+ 511 0
+ 520 8
= 27725 27726
+ 424 0
+ 27406 27728
+ 417 8
+ 27410 27730
= 27729 27731
imp 27727 27732
imp 27724 27733
all 27734
+ 27432 27322
+ 27437 27319
= 27736 27737
+ 2629 0
= 27739 21
+ 27322 0
+ 27433 27741
+ 27437 20
+ 27319 8
+ 27743 27744
= 27742 27745
imp 27740 27746
imp 27738 27747
all 27748
all 27749
+ 27451 524
+ 27456 515
= 27751 27752
+ 27451 128
+ 524 0
+ 27754 27755
+ 27456 20
+ 515 8
+ 27757 27758
= 27756 27759
imp 247 27760
imp 27753 27761
all 27762
all 27763
all 27764
+ 27471 143
+ 27476 27336
= 27766 27767
+ 27471 128
+ 27769 144
+ 27476 20
+ 27336 8
+ 27771 27772
= 27770 27773
imp 247 27774
imp 27768 27775
all 27776
all 27777
all 27778
all 27779
+ 27490 143
+ 27582 27474
+ 3494 27782
+ 27783 268
= 27781 27784
+ 27490 128
+ 27786 144
+ 27783 20
+ 27788 351
= 27787 27789
imp 247 27790
imp 27785 27791
all 27792
all 27793
all 27794
all 27795
all 27796
* 839 922
+ 3493 27798
+ 3715 27799
+ 27800 143
= 27801 346
+ 27800 128
+ 27803 144
= 27804 352
imp 247 27805
imp 27802 27806
all 27807
all 27808
all 27809
all 27810
all 27811
all 27812
spec 362 515 2377
spec 27813 524 27814
spec 27797 311 27815
spec 27780 320 27816
spec 27765 413 27817
spec 27750 421 27818
spec 27735 314 27819
spec 27721 321 27820
+ 514 319
+ 523 310
= 27822 27823
+ 511 318
+ 520 308
= 27825 27826
+ 2629 487
+ 2634 480
= 27828 27829
+ 27335 0
+ 27339 481
= 27831 27832
+ 487 0
+ 27336 27834
= 27835 27712
imp 27833 27836
imp 27830 27837
+ 3006 421
+ 3011 413
= 27839 27840
+ 27404 0
+ 27408 8
= 27842 27843
+ 421 0
+ 27405 27845
+ 413 8
+ 27409 27847
= 27846 27848
imp 27844 27849
imp 27841 27850
all 27851
+ 2558 2698
+ 2563 2694
= 27853 27854
+ 27431 0
= 27856 21
+ 2698 0
+ 27432 27858
+ 2563 20
+ 2694 8
+ 27860 27861
= 27859 27862
imp 27857 27863
imp 27855 27864
all 27865
all 27866
+ 2942 520
+ 2947 511
= 27868 27869
+ 2942 128
+ 520 0
+ 27871 27872
+ 2947 20
+ 511 8
+ 27874 27875
= 27873 27876
imp 247 27877
imp 27870 27878
all 27879
all 27880
all 27881
+ 3262 143
+ 3267 2629
= 27883 27884
+ 3262 128
+ 27886 144
+ 3267 20
+ 2629 8
+ 27888 27889
= 27887 27890
imp 247 27891
imp 27885 27892
all 27893
all 27894
all 27895
all 27896
+ 3489 143
+ 3494 268
= 27898 27899
+ 3489 128
+ 27901 144
+ 3494 20
+ 27903 351
= 27902 27904
imp 247 27905
imp 27900 27906
all 27907
all 27908
all 27909
all 27910
all 27911
+ 3715 143
= 27913 346
+ 3715 128
+ 27915 144
= 27916 352
imp 247 27917
imp 27914 27918
all 27919
all 27920
all 27921
all 27922
all 27923
all 27924
spec 362 511 2377
spec 27925 520 27926
spec 27912 308 27927
spec 27897 318 27928
spec 27882 514 27929
spec 27867 523 27930
spec 27852 310 27931
spec 27838 319 27932
+ 486 372
+ 2629 27934
+ 412 309
+ 2634 27936
= 27935 27937
imp 13278 27938
imp 27508 27939
+ 3006 377
+ 3011 373
= 27941 27942
imp 1955 27943
imp 1946 27944
all 27945
+ 2556 9534
+ 27947 27537
+ 2561 14129
+ 27949 1850
= 27948 27950
imp 13289 27951
imp 17730 27952
all 27953
all 27954
+ 18969 2279
+ 18950 18986
+ 27957 2270
= 27956 27958
imp 247 27959
imp 1943 27960
all 27961
all 27962
all 27963
= 1992 17685
+ 18987 1822
+ 18968 1091
+ 11951 372
+ 27967 27968
= 27966 27969
imp 247 27970
imp 27965 27971
all 27972
all 27973
all 27974
all 27975
+ 846 143
+ 844 268
= 27977 27978
+ 1092 377
+ 1082 373
= 27980 27981
imp 247 27982
imp 27979 27983
all 27984
all 27985
all 27986
all 27987
all 27988
+ 839 143
= 27990 346
+ 1058 388
+ 27992 377
+ 391 1068
+ 27994 373
= 27993 27995
imp 247 27996
imp 27991 27997
all 27998
all 27999
all 28000
all 28001
all 28002
all 28003
spec 404 263 2377
spec 28004 265 28005
spec 27989 128 28006
spec 27976 20 28007
spec 27964 263 28008
spec 27955 265 28009
spec 27946 128 28010
spec 27940 20 28011
mp 267 28012 2377
mp 267 28013 2377
mp 27827 27933 28014
= 27823 27822
+ 27339 0
+ 27335 488
= 28017 28018
= 28018 28017
imp 28019 28020
+ 27408 0
+ 27404 8
= 28022 28023
= 28023 28022
imp 28024 28025
all 28026
+ 27436 0
= 28028 21
= 21 28028
imp 28029 28030
all 28031
all 28032
spec 507 523 2377
spec 28033 514 28034
spec 28027 319 28035
spec 28021 310 28036
+ 259 372
+ 27339 28038
+ 162 309
+ 27335 28040
= 28039 28041
imp 13302 28042
imp 27508 28043
+ 27408 377
+ 27404 373
= 28045 28046
imp 13308 28047
imp 1946 28048
all 28049
+ 27435 9534
+ 28051 27537
+ 3010 14129
+ 28053 1850
= 28052 28054
imp 13314 28055
imp 17730 28056
all 28057
all 28058
spec 27964 268 28008
spec 28059 143 28060
spec 28050 8 28061
spec 28044 0 28062
mp 267 28063 2377
mp 271 28064 2377
mp 28016 28037 28065
mp 27824 28015 28066
mp 27710 27821 28067
+ 2694 13562
+ 2698 13560
= 28069 28070
imp 13302 28071
imp 27509 28072
+ 511 310
+ 520 319
= 28074 28075
imp 13308 28076
imp 267 28077
all 28078
+ 2628 392
+ 164 372
+ 28080 28081
+ 2632 1819
+ 28083 18297
= 28082 28084
imp 13314 28085
imp 27508 28086
all 28087
all 28088
+ 18934 377
+ 11262 9534
+ 28091 373
= 28090 28092
imp 247 28093
imp 1946 28094
all 28095
all 28096
all 28097
+ 913 143
= 28099 17729
+ 375 2269
+ 18951 28101
+ 18933 14129
+ 1849 372
+ 28103 28104
= 28102 28105
imp 247 28106
imp 28100 28107
all 28108
all 28109
all 28110
all 28111
= 9536 17728
+ 18969 377
+ 27957 373
= 28114 28115
imp 247 28116
imp 28113 28117
all 28118
all 28119
all 28120
all 28121
all 28122
= 1992 346
+ 1080 388
+ 28125 377
+ 391 1091
+ 28127 373
= 28126 28128
imp 247 28129
imp 28124 28130
all 28131
all 28132
all 28133
all 28134
all 28135
all 28136
spec 404 268 2377
spec 28137 143 28138
spec 28123 8 28139
spec 28112 0 28140
spec 28098 268 28141
spec 28089 143 28142
spec 28079 8 28143
spec 28073 0 28144
mp 271 28145 2377
mp 271 28146 2377
mp 27707 28068 28147
intro 28148
mp 271 28149 13332
intro 28150
mp 267 28151 13340
intro 28152
mp 274 28153 2377
intro 28154
gen 28155
gen 28156
gen 28157
gen 28158
gen 28159
gen 28160
gen 28161
gen 28162
mp 536 27704 28163
intro 28164
subst 13356 129 129 13360 13361
subst 13356 21 129 28166 13368
intro 28167
gen 28168
gen 28169
gen 28170
gen 28171
mp 508 28165 28172
intro 28173
imp 410 95
imp 105 28175
imp 28176 95
imp 28177 95
all 28178
imp 28179 95
imp 28180 95
all 28181
+ 266 0
= 28183 21
imp 28184 95
imp 105 28185
imp 28186 95
imp 28187 95
all 28188
imp 28189 95
imp 28190 95
all 28191
imp 28192 95
spec 257 129 2377
spec 28193 21 28194
= 27324 27320
imp 28196 95
all 28197
s 27320
+ 28199 0
= 28200 27323
imp 28201 95
all 28202
imp 28203 95
imp 28204 95
s 516
+ 28206 0
= 28207 8
imp 28208 95
all 28209
imp 28210 95
imp 28211 95
= 11 516
imp 28213 95
all 28214
imp 28215 95
imp 28212 28216
spec 454 418 2377
spec 28217 425 28218
* 305 27320
s 28220
+ 28221 0
= 28222 28220
imp 28223 95
all 28224
imp 28225 95
spec 197 419 2377
* 305 27323
+ 28228 0
= 28229 28220
imp 28230 95
all 28231
imp 28232 95
= 28222 28228
imp 28234 95
all 28235
imp 28236 95
* 305 516
s 28238
+ 28239 0
* 305 525
= 28240 28241
imp 28242 95
all 28243
imp 28244 95
+ 28241 0
= 28246 8
imp 28247 95
all 28248
imp 28249 95
= 28240 8
imp 28251 95
all 28252
imp 28253 95
imp 28250 28254
imp 28245 28255
* 305 27337
s 28257
+ 28258 0
= 28259 20
imp 28260 95
all 28261
imp 28262 95
= 28259 8
imp 28264 95
all 28265
imp 28266 95
imp 124 28267
imp 28263 28268
all 28269
s 419
spec 141 28271 2377
spec 28270 426 28272
spec 28256 419 28273
* 27320 305
s 28275
+ 28276 0
= 28277 28228
imp 28278 95
all 28279
imp 28280 95
= 28222 28276
imp 28282 95
all 28283
imp 28284 95
* 516 305
s 28286
= 28240 28287
imp 28288 95
all 28289
imp 28290 95
+ 28287 0
= 28292 8
imp 28293 95
all 28294
imp 28295 95
imp 28296 28254
imp 28291 28297
* 418 305
s 28299
spec 28270 28300 28272
spec 28298 426 28301
= 28271 28300
= 28221 0
imp 28304 28254
spec 126 28271 2377
spec 28305 28300 28306
+ 411 411
+ 412 28308
+ 412 28309
+ 486 28310
+ 486 28311
+ 306 28312
+ 306 28313
+ 2197 28314
+ 2197 28315
+ 307 28316
+ 307 28317
+ 57 28318
= 0 28276
= 28276 0
+ 28318 57
+ 510 510
+ 411 28323
+ 411 28324
+ 420 28325
+ 420 28326
+ 412 28327
+ 412 28328
+ 2259 28329
+ 2259 28330
+ 306 28331
+ 306 28332
+ 28333 57
= 28334 0
+ 57 28317
+ 307 28336
+ 306 462
+ 306 0
+ 57 28339
= 28338 28340
+ 412 11
+ 412 0
+ 8 28343
= 28342 28344
all 28345
spec 37 307 2377
spec 28346 57 28347
spec 28341 28317 28348
+ 28317 57
+ 307 28350
+ 28332 57
+ 306 28352
= 28353 28339
= 28352 0
+ 57 28316
+ 307 28356
spec 28341 28316 28348
+ 28316 57
+ 307 28359
+ 28331 57
+ 306 28361
= 28362 28339
= 28361 0
+ 57 28315
+ 2197 28365
+ 2259 462
+ 57 11732
= 28367 28368
spec 12177 57 12178
spec 28369 28315 28370
+ 28315 57
+ 2197 28372
+ 28330 57
+ 2259 28374
= 28375 11732
= 28374 0
+ 57 28314
+ 2197 28378
spec 28369 28314 28370
+ 28314 57
+ 2197 28381
+ 28329 57
+ 2259 28383
= 28384 11732
= 28383 0
+ 57 28313
+ 306 28387
+ 412 462
+ 57 28343
= 28389 28390
+ 411 11
+ 411 0
+ 8 28393
= 28392 28394
all 28395
spec 37 306 2377
spec 28396 57 28397
spec 28391 28313 28398
+ 28313 57
+ 306 28400
+ 28328 57
+ 412 28402
= 28403 28343
= 28402 0
+ 57 28312
+ 306 28406
spec 28391 28312 28398
+ 28312 57
+ 306 28409
+ 28327 57
+ 412 28411
= 28412 28343
= 28411 0
+ 57 28311
+ 486 28415
+ 420 462
+ 57 12247
= 28417 28418
spec 12254 57 12255
spec 28419 28311 28420
+ 28311 57
+ 486 28422
+ 28326 57
+ 420 28424
= 28425 12247
= 28424 0
+ 57 28310
+ 486 28428
spec 28419 28310 28420
+ 28310 57
+ 486 28431
+ 28325 57
+ 420 28433
= 28434 12247
= 28433 0
+ 57 28309
+ 412 28437
+ 411 462
+ 57 28393
= 28439 28440
+ 510 11
+ 510 0
+ 8 28443
= 28442 28444
all 28445
spec 37 412 2377
spec 28446 57 28447
spec 28441 28309 28448
+ 28309 57
+ 412 28450
+ 28324 57
+ 411 28452
= 28453 28393
= 28452 0
+ 57 28308
+ 412 28456
spec 28441 28308 28448
+ 28308 57
+ 412 28459
+ 28323 57
+ 411 28461
= 28462 28393
= 28461 0
+ 57 411
+ 411 28465
+ 510 462
+ 57 28443
= 28467 28468
+ 509 11
+ 509 0
+ 8 28471
= 28470 28472
all 28473
spec 37 411 2377
spec 28474 57 28475
spec 28469 411 28476
+ 411 57
+ 411 28478
+ 510 57
+ 510 28480
= 28481 28443
+ 0 510
= 28443 28483
spec 18 411 2377
spec 28484 57 28485
refl 28479
law 28487
subst 28482 28478 28465 28486 28488
+ 28323 0
+ 510 28443
= 28490 28491
+ 509 8
+ 28493 0
= 28494 28470
all 28495
spec 26 411 2377
spec 28496 411 28497
spec 28492 57 28498
subst 28464 28479 28466 28489 28499
subst 28464 28466 28456 28477 28500
refl 28460
law 28502
subst 28463 28459 28456 28501 28503
+ 28324 0
+ 411 28490
= 28505 28506
+ 510 8
+ 28508 0
= 28509 28442
all 28510
spec 26 412 2377
spec 28511 28308 28512
spec 28507 57 28513
subst 28455 28460 28457 28504 28514
subst 28455 28457 28437 28458 28515
refl 28451
law 28517
subst 28454 28450 28437 28516 28518
+ 28325 0
+ 411 28505
= 28520 28521
spec 28511 28309 28512
spec 28522 57 28523
subst 28436 28451 28438 28519 28524
subst 28436 28438 28428 28449 28525
refl 28432
law 28527
subst 28435 28431 28428 28526 28528
+ 28326 0
+ 420 28520
= 28530 28531
+ 2697 8
+ 28533 0
= 28534 12250
all 28535
spec 26 486 2377
spec 28536 28310 28537
spec 28532 57 28538
subst 28427 28432 28429 28529 28539
subst 28427 28429 28415 28430 28540
refl 28423
law 28542
subst 28426 28422 28415 28541 28543
+ 28327 0
+ 420 28530
= 28545 28546
spec 28536 28311 28537
spec 28547 57 28548
subst 28414 28423 28416 28544 28549
subst 28414 28416 28406 28421 28550
refl 28410
law 28552
subst 28413 28409 28406 28551 28553
+ 28328 0
+ 412 28545
= 28555 28556
+ 411 8
+ 28558 0
= 28559 28392
all 28560
spec 26 306 2377
spec 28561 28312 28562
spec 28557 57 28563
subst 28405 28410 28407 28554 28564
subst 28405 28407 28387 28408 28565
refl 28401
law 28567
subst 28404 28400 28387 28566 28568
+ 28329 0
+ 412 28555
= 28570 28571
spec 28561 28313 28562
spec 28572 57 28573
subst 28386 28401 28388 28569 28574
subst 28386 28388 28378 28399 28575
refl 28382
law 28577
subst 28385 28381 28378 28576 28578
+ 28330 0
+ 2259 28570
= 28580 28581
spec 12303 28314 12304
spec 28582 57 28583
subst 28377 28382 28379 28579 28584
subst 28377 28379 28365 28380 28585
refl 28373
law 28587
subst 28376 28372 28365 28586 28588
+ 28331 0
+ 2259 28580
= 28590 28591
spec 12303 28315 12304
spec 28592 57 28593
subst 28364 28373 28366 28589 28594
subst 28364 28366 28356 28371 28595
refl 28360
law 28597
subst 28363 28359 28356 28596 28598
+ 28332 0
+ 306 28590
= 28600 28601
+ 412 8
+ 28603 0
= 28604 28342
all 28605
spec 26 307 2377
spec 28606 28316 28607
spec 28602 57 28608
subst 28355 28360 28357 28599 28609
subst 28355 28357 28336 28358 28610
refl 28351
law 28612
subst 28354 28350 28336 28611 28613
+ 28333 0
+ 306 28600
= 28615 28616
spec 28606 28317 28607
spec 28617 57 28618
subst 28335 28351 28337 28614 28619
subst 28335 28337 28319 28349 28620
s 28318
= 0 28334
+ 28318 1
s 28624
+ 28333 1
s 28626
= 28627 209
add0 28318
law 28629
refl 28625
law 28631
subst 28628 28624 28318 28630 28632
addS 28318 1
law 28634
subst 28335 28625 28622 28633 28635
refl 28322
law 28637
subst 28623 28322 28622 28636 28638
= 28276 209
= 28275 0
+ 412 411
+ 486 28642
+ 306 28643
+ 2197 28644
+ 307 28645
* 28646 24322
+ 411 510
+ 420 28648
+ 412 28649
+ 2259 28650
+ 306 28651
* 28652 24322
= 28653 0
+ 307 307
+ 28655 28316
+ 306 306
+ 28657 0
+ 306 28339
= 28658 28659
spec 28606 307 28607
spec 28660 28316 28661
* 307 24322
* 28645 24322
+ 28663 28664
* 306 24322
* 28651 24322
+ 28666 28667
= 28668 0
+ 28655 28664
+ 28657 28667
= 28671 28658
= 28667 0
+ 2197 2197
+ 28674 28314
+ 2259 2259
+ 28676 0
+ 2259 11732
= 28677 28678
spec 12303 2197 12304
spec 28679 28314 28680
* 2197 24322
* 28644 24322
+ 28682 28683
* 2259 24322
* 28650 24322
+ 28685 28686
= 28687 0
+ 28674 28683
+ 28676 28686
= 28690 28677
= 28686 0
+ 28657 28312
+ 412 412
+ 28694 0
+ 412 28343
= 28695 28696
spec 28561 306 28562
spec 28697 28312 28698
* 28643 24322
+ 28666 28700
* 412 24322
* 28649 24322
+ 28702 28703
= 28704 0
+ 28657 28700
+ 28694 28703
= 28707 28695
= 28703 0
+ 486 486
+ 28710 28310
+ 420 420
+ 28712 0
+ 420 12247
= 28713 28714
spec 28536 486 28537
spec 28715 28310 28716
* 486 24322
* 28642 24322
+ 28718 28719
* 420 24322
* 28648 24322
+ 28721 28722
= 28723 0
+ 28710 28719
+ 28712 28722
= 28726 28713
= 28722 0
+ 28694 28308
+ 28308 0
+ 411 28393
= 28730 28731
spec 28511 412 28512
spec 28732 28308 28733
* 411 24322
+ 28702 28735
* 510 24322
+ 28735 28737
= 28738 0
+ 28694 28735
+ 28308 28737
= 28741 28730
= 28737 0
* 411 57
+ 28744 28744
* 510 57
+ 28746 28746
= 28747 0
+ 411 28744
+ 510 28746
= 28750 28443
spec 59 411 2377
refl 28749
law 28753
subst 28751 28744 411 28752 28754
+ 0 28746
= 28747 28756
refl 28745
law 28758
subst 28757 28744 411 28752 28759
subst 28748 28749 28308 28755 28760
* 510 462
* 510 0
+ 28746 28763
= 28762 28764
* 509 11
* 509 8
* 509 0
+ 28767 28768
= 28766 28769
all 28770
spec 80 411 2377
spec 28771 57 28772
spec 28765 57 28773
subst 28743 28745 28308 28761 28774
refl 28740
law 28776
subst 28742 28735 28308 28775 28777
+ 0 28737
= 28738 28779
= 28735 0
* 412 57
+ 28782 28782
= 28745 0
+ 412 28782
= 28749 28393
spec 59 412 2377
refl 28785
law 28788
subst 28786 28782 412 28787 28789
+ 0 28744
= 28745 28791
refl 28783
law 28793
subst 28792 28782 412 28787 28794
subst 28784 28785 28694 28790 28795
* 411 462
* 411 0
+ 28744 28798
= 28797 28799
* 510 11
* 510 8
+ 28802 28763
= 28801 28803
all 28804
spec 80 412 2377
spec 28805 57 28806
spec 28800 57 28807
subst 28781 28783 28694 28796 28808
refl 28736
law 28810
subst 28780 28702 28694 28809 28811
subst 28739 28740 28729 28778 28812
* 28648 0
+ 28798 28763
= 28814 28815
* 28508 0
+ 28763 65
= 28817 28818
all 28819
spec 86 412 2377
spec 28820 411 28821
spec 28816 24322 28822
subst 28728 28736 28729 28813 28823
subst 28728 28729 28310 28734 28824
refl 28725
law 28826
subst 28727 28719 28310 28825 28827
+ 0 28722
= 28723 28829
= 28721 0
* 486 57
+ 28832 28832
* 420 57
+ 28834 28834
= 28835 0
+ 486 28832
+ 420 28834
= 28838 12247
spec 59 486 2377
refl 28837
law 28841
subst 28839 28832 486 28840 28842
+ 0 28834
= 28835 28844
refl 28833
law 28846
subst 28845 28832 486 28840 28847
subst 28836 28837 28710 28843 28848
* 420 462
* 420 0
+ 28834 28851
= 28850 28852
* 2697 11
* 2697 8
* 2697 0
+ 28855 28856
= 28854 28857
all 28858
spec 80 486 2377
spec 28859 57 28860
spec 28853 57 28861
subst 28831 28833 28710 28849 28862
refl 28720
law 28864
subst 28830 28718 28710 28863 28865
subst 28724 28725 28711 28828 28866
* 28649 0
+ 28851 28814
= 28868 28869
* 28533 0
+ 28856 65
= 28871 28872
all 28873
spec 86 486 2377
spec 28874 28642 28875
spec 28870 24322 28876
subst 28709 28720 28711 28867 28877
subst 28709 28711 28312 28717 28878
refl 28706
law 28880
subst 28708 28700 28312 28879 28881
+ 0 28703
= 28704 28883
= 28702 0
* 306 57
+ 28886 28886
= 28783 0
+ 306 28886
= 28785 28343
spec 59 306 2377
refl 28889
law 28892
subst 28890 28886 306 28891 28893
+ 0 28782
= 28783 28895
refl 28887
law 28897
subst 28896 28886 306 28891 28898
subst 28888 28889 28657 28894 28899
* 412 462
* 412 0
+ 28782 28902
= 28901 28903
* 411 11
* 411 8
+ 28906 28798
= 28905 28907
all 28908
spec 80 306 2377
spec 28909 57 28910
spec 28904 57 28911
subst 28885 28887 28657 28900 28912
refl 28701
law 28914
subst 28884 28666 28657 28913 28915
subst 28705 28706 28693 28882 28916
* 28650 0
+ 28902 28868
= 28918 28919
* 28558 0
+ 28798 65
= 28921 28922
all 28923
spec 86 306 2377
spec 28924 28643 28925
spec 28920 24322 28926
subst 28692 28701 28693 28917 28927
subst 28692 28693 28314 28699 28928
refl 28689
law 28930
subst 28691 28683 28314 28929 28931
+ 0 28686
= 28687 28933
= 28685 0
* 2197 57
+ 28936 28936
* 2259 57
+ 28938 28938
= 28939 0
+ 2197 28936
+ 2259 28938
= 28942 11732
spec 59 2197 2377
refl 28941
law 28945
subst 28943 28936 2197 28944 28946
+ 0 28938
= 28939 28948
refl 28937
law 28950
subst 28949 28936 2197 28944 28951
subst 28940 28941 28674 28947 28952
* 2259 462
* 2259 0
+ 28938 28955
= 28954 28956
* 9736 11
* 9736 8
* 9736 0
+ 28959 28960
= 28958 28961
all 28962
spec 80 2197 2377
spec 28963 57 28964
spec 28957 57 28965
subst 28935 28937 28674 28953 28966
refl 28684
law 28968
subst 28934 28682 28674 28967 28969
subst 28688 28689 28675 28932 28970
* 28651 0
+ 28955 28918
= 28972 28973
* 12300 0
+ 28960 65
= 28975 28976
all 28977
spec 86 2197 2377
spec 28978 28644 28979
spec 28974 24322 28980
subst 28673 28684 28675 28971 28981
subst 28673 28675 28316 28681 28982
refl 28670
law 28984
subst 28672 28664 28316 28983 28985
+ 0 28667
= 28668 28987
= 28666 0
* 307 57
+ 28990 28990
= 28887 0
+ 307 28990
= 28889 28339
spec 59 307 2377
refl 28993
law 28996
subst 28994 28990 307 28995 28997
+ 0 28886
= 28887 28999
refl 28991
law 29001
subst 29000 28990 307 28995 29002
subst 28992 28993 28655 28998 29003
* 306 462
* 306 0
+ 28886 29006
= 29005 29007
* 412 11
* 412 8
+ 29010 28902
= 29009 29011
all 29012
spec 80 307 2377
spec 29013 57 29014
spec 29008 57 29015
subst 28989 28991 28655 29004 29016
refl 28665
law 29018
subst 28988 28663 28655 29017 29019
subst 28669 28670 28656 28986 29020
* 28652 0
+ 29006 28972
= 29022 29023
* 28603 0
+ 28902 65
= 29025 29026
all 29027
spec 86 307 2377
spec 29028 28645 29029
spec 29024 24322 29030
subst 28654 28665 28656 29021 29031
subst 28654 28656 28318 28662 29032
* 28646 305
* 28652 305
= 29035 29022
refl 29034
law 29037
subst 29036 305 24322 24415 29038
* 0 305
= 28275 29040
= 27320 0
+ 2197 28643
+ 307 306
+ 29043 29044
+ 2259 28649
+ 306 412
+ 29046 29047
= 29048 0
+ 307 28644
+ 2197 29050
+ 2259 28339
+ 306 11732
= 29052 29053
spec 12177 307 12178
spec 29054 28644 29055
+ 28643 29044
+ 2197 29057
+ 28649 29047
+ 2259 29059
= 29060 11732
= 29059 0
+ 306 28642
+ 307 29063
+ 486 29064
+ 412 28648
+ 306 29066
+ 420 29067
= 29068 0
+ 486 29063
+ 307 29070
+ 420 29066
+ 306 29072
= 29073 28339
+ 420 28343
+ 412 12247
= 29075 29076
spec 12254 306 12255
spec 29077 28642 29078
refl 29071
law 29080
subst 29074 29070 28644 29079 29081
+ 420 28339
+ 306 12247
= 29083 29084
spec 12254 307 12255
spec 29085 29063 29086
subst 29069 29071 29050 29082 29087
+ 28642 29044
+ 486 29089
+ 28648 29047
+ 420 29091
= 29092 12247
= 29091 0
+ 306 411
+ 307 29095
+ 412 29096
+ 412 510
+ 306 29098
+ 411 29099
= 29100 0
+ 412 29095
+ 307 29102
+ 411 29098
+ 306 29104
= 29105 28339
+ 411 28343
+ 412 28393
= 29107 29108
spec 28446 306 28447
spec 29109 411 29110
refl 29103
law 29112
subst 29106 29102 29063 29111 29113
+ 411 28339
+ 306 28393
= 29115 29116
spec 28446 307 28447
spec 29117 29095 29118
subst 29101 29103 29064 29114 29119
+ 411 29044
+ 412 29121
+ 510 29047
+ 411 29123
= 29124 28393
= 29123 0
+ 307 2406
+ 510 412
+ 306 29128
= 29129 28339
spec 28484 306 28485
refl 29127
law 29132
subst 29130 2406 29095 29131 29133
+ 510 28339
+ 306 28443
= 29135 29136
spec 28474 307 28475
spec 29137 306 29138
subst 29126 29127 29096 29134 29139
refl 29122
law 29141
subst 29125 29121 29096 29140 29142
+ 28648 0
+ 411 28443
= 29144 29145
spec 28511 411 28512
spec 29146 29044 29147
subst 29094 29122 29097 29143 29148
subst 29094 29097 29064 29120 29149
refl 29090
law 29151
subst 29093 29089 29064 29150 29152
+ 28649 0
+ 420 29144
= 29154 29155
spec 28536 28642 28537
spec 29156 29044 29157
subst 29062 29090 29065 29153 29158
subst 29062 29065 29050 29088 29159
refl 29058
law 29161
subst 29061 29057 29050 29160 29162
+ 29046 0
+ 2259 29154
= 29164 29165
spec 12303 28643 12304
spec 29166 29044 29167
subst 29049 29058 29051 29163 29168
subst 29049 29051 28646 29056 29169
+ 29043 308
+ 29046 480
= 29172 29164
+ 0 412
= 28343 29174
spec 18 306 2377
spec 29175 307 29176
refl 29171
law 29178
subst 29173 308 29044 29177 29179
+ 0 480
= 27320 29181
= 27319 0
+ 28642 2198
+ 28648 11934
= 29185 0
+ 486 411
+ 2197 29187
+ 412 29188
+ 420 510
+ 2259 29190
+ 411 29191
= 29192 0
+ 412 29187
+ 2197 29194
+ 411 29190
+ 2259 29196
= 29197 11732
+ 411 12247
+ 420 28393
= 29199 29200
spec 28446 486 28447
spec 29201 411 29202
refl 29195
law 29204
subst 29198 29194 28643 29203 29205
+ 411 11732
+ 2259 28393
= 29207 29208
spec 28446 2197 28447
spec 29209 29187 29210
subst 29193 29195 29043 29206 29211
+ 411 2198
+ 412 29213
+ 510 11934
+ 411 29215
= 29216 28393
= 29215 0
+ 411 486
+ 2197 29219
+ 510 420
+ 2259 29221
= 29222 11732
spec 28484 486 28485
refl 29220
law 29225
subst 29223 29219 29187 29224 29226
+ 510 11732
+ 2259 28443
= 29228 29229
spec 28474 2197 28475
spec 29230 486 29231
subst 29218 29220 29188 29227 29232
refl 29214
law 29234
subst 29217 29213 29188 29233 29235
spec 29146 2198 29147
subst 29186 29214 29189 29236 29237
subst 29186 29189 29043 29212 29238
+ 28642 416
+ 28648 11953
= 29241 29144
refl 29240
law 29243
subst 29242 416 2198 12775 29244
= 27319 12779
spec 28484 412 28485
refl 417
law 29248
subst 29246 413 28642 29247 29249
subst 29183 29240 29184 29245 29250
subst 29183 29184 29043 29239 29251
refl 418
law 29253
subst 29182 417 29043 29252 29254
subst 29042 29171 29045 29180 29255
subst 29042 29045 28646 29170 29256
refl 28299
law 29258
subst 29041 418 28646 29257 29259
subst 28641 29034 28647 29039 29260
subst 28641 28647 28318 29033 29261
refl 28300
law 29263
subst 28640 28299 28318 29262 29264
subst 28321 28622 28322 28639 29265
subst 28321 28322 28319 28621 29266
subst 28320 28300 28319 29267 29264
= 28221 209
= 28220 0
* 24322 28646
* 24322 28652
= 29272 0
+ 28646 28646
+ 28652 28652
= 29275 0
+ 28645 28646
+ 307 29277
+ 28651 28652
+ 306 29279
= 29280 28339
= 29279 0
+ 307 28315
+ 2197 29283
spec 29054 28315 29055
+ 28644 28646
+ 2197 29286
+ 28650 28652
+ 2259 29288
= 29289 11732
= 29288 0
+ 2197 28313
+ 307 29292
+ 306 29293
+ 2259 28328
+ 306 29295
+ 412 29296
= 29297 0
+ 306 29292
+ 307 29299
+ 412 29295
+ 306 29301
= 29302 28339
+ 412 11732
+ 2259 28343
= 29304 29305
spec 28396 2197 28397
spec 29306 28313 29307
refl 29300
law 29309
subst 29303 29299 28315 29308 29310
+ 412 28339
+ 306 28343
= 29312 29313
spec 28396 307 28397
spec 29314 29292 29315
subst 29298 29300 29283 29311 29316
+ 28643 28646
+ 306 29318
+ 28649 28652
+ 412 29320
= 29321 28343
= 29320 0
+ 306 28311
+ 2197 29324
+ 307 29325
+ 486 29326
+ 412 28326
+ 2259 29328
+ 306 29329
+ 420 29330
= 29331 0
+ 486 29325
+ 307 29333
+ 420 29329
+ 306 29335
= 29336 28339
= 29335 0
+ 486 29324
+ 2197 29339
+ 420 29328
+ 2259 29341
= 29342 11732
spec 29077 28311 29078
refl 29340
law 29345
subst 29343 29339 28313 29344 29346
+ 420 11732
= 29348 12298
spec 12254 2197 12255
spec 29349 29324 29350
subst 29338 29340 29292 29347 29351
refl 29334
law 29353
subst 29337 29333 29292 29352 29354
spec 29085 29325 29086
subst 29332 29334 29293 29355 29356
+ 28642 28646
+ 486 29358
+ 28648 28652
+ 420 29360
= 29361 12247
= 29360 0
+ 486 28309
+ 306 29364
+ 2197 29365
+ 307 29366
+ 412 29367
+ 420 28324
+ 412 29369
+ 2259 29370
+ 306 29371
+ 411 29372
= 29373 0
+ 412 29366
+ 307 29375
+ 411 29371
+ 306 29377
= 29378 28339
= 29377 0
+ 412 29365
+ 2197 29381
+ 411 29370
+ 2259 29383
= 29384 11732
= 29383 0
+ 412 29364
+ 306 29387
+ 411 29369
+ 412 29389
= 29390 28343
spec 29201 28309 29202
refl 29388
law 29393
subst 29391 29387 28311 29392 29394
spec 29109 29364 29110
subst 29386 29388 29324 29395 29396
refl 29382
law 29398
subst 29385 29381 29324 29397 29399
spec 29209 29365 29210
subst 29380 29382 29325 29400 29401
refl 29376
law 29403
subst 29379 29375 29325 29402 29404
spec 29117 29366 29118
subst 29374 29376 29326 29405 29406
+ 411 28646
+ 412 29408
+ 510 28652
+ 411 29410
= 29411 28393
= 29410 0
+ 411 28645
+ 307 29414
+ 510 28651
+ 306 29416
= 29417 28339
= 29416 0
+ 411 28644
+ 2197 29420
+ 510 28650
+ 2259 29422
= 29423 11732
= 29422 0
+ 411 28643
+ 306 29426
+ 510 28649
+ 412 29428
= 29429 28343
= 29428 0
+ 411 28642
+ 486 29432
+ 510 28648
+ 420 29434
= 29435 12247
+ 510 28393
= 29437 29145
spec 28474 412 28475
spec 29438 411 29439
refl 29433
law 29441
subst 29436 29432 28309 29440 29442
+ 510 12247
+ 420 28443
= 29444 29445
spec 28474 486 28475
spec 29446 28642 29447
subst 29431 29433 29364 29443 29448
refl 29427
law 29450
subst 29430 29426 29364 29449 29451
+ 510 28343
+ 412 28443
= 29453 29454
spec 28474 306 28475
spec 29455 28643 29456
subst 29425 29427 29365 29452 29457
refl 29421
law 29459
subst 29424 29420 29365 29458 29460
spec 29230 28644 29231
subst 29419 29421 29366 29461 29462
refl 29415
law 29464
subst 29418 29414 29366 29463 29465
spec 29137 28645 29138
subst 29413 29415 29367 29466 29467
refl 29409
law 29469
subst 29412 29408 29367 29468 29470
spec 29146 28646 29147
subst 29363 29409 29368 29471 29472
subst 29363 29368 29326 29407 29473
refl 29359
law 29475
subst 29362 29358 29326 29474 29476
spec 29156 28646 29157
subst 29323 29359 29327 29477 29478
subst 29323 29327 29293 29357 29479
refl 29319
law 29481
subst 29322 29318 29293 29480 29482
+ 28650 0
+ 412 29154
= 29484 29485
spec 28561 28643 28562
spec 29486 28646 29487
subst 29291 29319 29294 29483 29488
subst 29291 29294 29283 29317 29489
refl 29287
law 29491
subst 29290 29286 29283 29490 29492
+ 28651 0
+ 2259 29484
= 29494 29495
spec 12303 28644 12304
spec 29496 28646 29497
subst 29282 29287 29284 29493 29498
subst 29282 29284 28317 29285 29499
refl 29278
law 29501
subst 29281 29277 28317 29500 29502
+ 28652 0
+ 306 29494
= 29504 29505
spec 28606 28645 28607
spec 29506 28646 29507
subst 29276 29278 28318 29503 29508
* 57 28646
+ 29510 29510
* 57 28652
+ 29512 29512
= 29513 0
+ 28646 29510
+ 28652 29512
= 29516 29504
= 29512 0
* 57 307
* 57 28645
+ 29519 29520
* 57 306
* 57 28651
+ 29522 29523
= 29524 0
+ 307 29520
+ 306 29523
= 29527 28339
= 29523 0
* 57 2197
* 57 28644
+ 29530 29531
* 57 2259
* 57 28650
+ 29533 29534
= 29535 0
+ 2197 29531
+ 2259 29534
= 29538 11732
= 29534 0
* 57 28643
+ 29522 29541
* 57 412
* 57 28649
+ 29543 29544
= 29545 0
+ 306 29541
+ 412 29544
= 29548 28343
= 29544 0
* 57 486
* 57 28642
+ 29551 29552
* 57 420
* 57 28648
+ 29554 29555
= 29556 0
+ 486 29552
+ 420 29555
= 29559 12247
= 29555 0
* 57 411
+ 29543 29562
* 57 510
+ 29562 29564
= 29565 0
+ 412 29562
+ 411 29564
= 29568 28393
spec 62 411 2377
refl 29567
law 29571
subst 29569 29562 411 29570 29572
+ 0 29564
= 29565 29574
spec 62 412 2377
refl 29563
law 29577
subst 29575 29543 412 29576 29578
subst 29566 29567 28642 29573 29579
* 57 28393
+ 29562 61
= 29581 29582
spec 23807 412 23808
spec 29583 411 29584
subst 29561 29563 28642 29580 29585
refl 29558
law 29587
subst 29560 29552 28642 29586 29588
+ 0 29555
= 29556 29590
spec 62 486 2377
refl 29553
law 29593
subst 29591 29551 486 29592 29594
subst 29557 29558 28643 29589 29595
* 57 12247
+ 29554 61
= 29597 29598
spec 23807 486 23808
spec 29599 28642 29600
subst 29550 29553 28643 29596 29601
refl 29547
law 29603
subst 29549 29541 28643 29602 29604
+ 0 29544
= 29545 29606
spec 62 306 2377
refl 29542
law 29609
subst 29607 29522 306 29608 29610
subst 29546 29547 28644 29605 29611
* 57 28343
+ 29543 61
= 29613 29614
spec 23807 306 23808
spec 29615 28643 29616
subst 29540 29542 28644 29612 29617
refl 29537
law 29619
subst 29539 29531 28644 29618 29620
+ 0 29534
= 29535 29622
spec 62 2197 2377
refl 29532
law 29625
subst 29623 29530 2197 29624 29626
subst 29536 29537 28645 29621 29627
* 57 11732
+ 29533 61
= 29629 29630
spec 23807 2197 23808
spec 29631 28644 29632
subst 29529 29532 28645 29628 29633
refl 29526
law 29635
subst 29528 29520 28645 29634 29636
+ 0 29523
= 29524 29638
spec 62 307 2377
refl 29521
law 29641
subst 29639 29519 307 29640 29642
subst 29525 29526 28646 29637 29643
* 57 28339
+ 29522 61
= 29645 29646
spec 23807 307 23808
spec 29647 28645 29648
subst 29518 29521 28646 29644 29649
refl 29515
law 29651
subst 29517 29510 28646 29650 29652
+ 0 29512
= 29513 29654
refl 29511
law 29656
subst 29655 29510 28646 29650 29657
subst 29514 29515 29274 29653 29658
spec 24350 28646 24356
subst 29273 29511 29274 29659 29660
subst 29273 29274 28318 29509 29661
* 24322 418
* 24322 27320
= 29664 24327
refl 29663
law 29666
subst 29665 418 28646 29257 29667
* 0 27320
= 28220 29669
refl 419
law 29671
subst 29670 305 24322 24415 29672
subst 29270 29663 29271 29668 29673
subst 29270 29271 28318 29662 29674
refl 28271
law 29676
subst 29269 419 28318 29675 29677
subst 28304 28622 28322 28639 29678
subst 28304 28322 28319 28621 29679
subst 28304 28319 28300 29268 29680
mp 28303 28307 29681
mp 28285 28302 29682
* 27323 305
+ 29684 0
= 29685 28228
imp 29686 95
all 29687
imp 29688 95
= 28277 29684
imp 29690 95
all 29691
imp 29692 95
* 525 305
= 28292 29694
imp 29695 95
all 29696
imp 29697 95
+ 29694 0
= 29699 8
imp 29700 95
all 29701
imp 29702 95
imp 29703 28296
imp 29698 29704
* 27337 305
s 29706
+ 29707 0
= 29708 20
imp 29709 95
all 29710
imp 29711 95
= 29708 8
imp 29713 95
all 29714
imp 29715 95
imp 124 29716
imp 29712 29717
all 29718
* 425 305
spec 141 28300 2377
spec 29719 29720 29721
spec 29705 426 29722
+ 305 0
= 29724 305
imp 29725 95
all 29726
imp 29727 95
= 462 305
imp 29729 95
all 29730
imp 29731 95
= 28207 525
imp 29733 95
all 29734
imp 29735 95
= 29724 8
imp 29737 95
all 29738
imp 29739 95
* 525 8
= 28292 29741
imp 29742 95
all 29743
imp 29744 95
imp 29740 29745
imp 29732 29746
imp 29736 29747
s 27337
+ 29749 0
= 29750 27341
imp 29751 95
all 29752
imp 29753 95
* 27337 20
s 29755
+ 29756 0
* 27341 8
= 29757 29758
imp 29759 95
all 29760
imp 29761 95
imp 124 29762
imp 466 29763
imp 29754 29764
all 29765
s 27406
+ 29767 0
= 29768 128
imp 29769 95
all 29770
imp 29771 95
* 27406 20
s 29773
+ 29774 0
= 29775 164
imp 29776 95
all 29777
imp 29778 95
imp 124 29779
imp 466 29780
imp 29772 29781
all 29782
all 29783
spec 478 418 2377
spec 29784 425 29785
spec 29766 305 29786
spec 29748 305 29787
mp 28204 29788 2377
= 24322 305
spec 29730 57 2377
= 0 305
refl 305
law 29793
subst 29792 305 24322 24415 29794
mp 29790 29791 29795
intro 29796
mp 29732 29789 29797
spec 113 305 2377
mp 29728 29798 29799
mp 29693 29723 29800
= 29720 426
= 29684 0
imp 29803 29703
spec 126 29720 2377
spec 29804 426 29805
+ 420 28712
+ 420 29807
+ 2189 29808
+ 2189 29809
+ 2190 29810
+ 2190 29811
+ 317 29812
+ 317 29813
+ 317 29814
+ 317 29815
= 0 28228
= 28228 0
+ 2189 28712
+ 2190 29819
+ 317 29820
+ 317 29821
* 24322 29822
+ 2697 2697
+ 11956 29824
+ 2189 29825
+ 486 29826
+ 486 29827
* 24322 29828
= 29829 0
+ 29822 29822
+ 29828 29828
= 29832 0
+ 29821 29822
+ 317 29834
+ 29827 29828
+ 486 29836
= 29837 17206
= 29836 0
+ 29820 29822
+ 317 29840
+ 29826 29828
+ 486 29842
= 29843 17206
= 29842 0
+ 317 29811
+ 317 29846
+ 2190 29847
+ 2697 29824
+ 2697 29849
+ 11956 29850
+ 11956 29851
+ 2189 29852
+ 486 29853
+ 486 29854
+ 2189 29855
= 29856 0
+ 2190 29846
+ 317 29858
+ 2189 29854
+ 486 29860
= 29861 17206
+ 2189 17206
+ 486 12170
= 29863 29864
spec 12442 317 12443
spec 29865 29811 29866
refl 29859
law 29868
subst 29862 29858 29813 29867 29869
spec 29865 29846 29866
subst 29857 29859 29814 29870 29871
+ 29819 29822
+ 2190 29873
+ 29825 29828
+ 2189 29875
= 29876 12170
= 29875 0
+ 2190 29809
+ 317 29879
+ 317 29880
+ 2189 29881
+ 2189 29851
+ 486 29883
+ 486 29884
+ 11956 29885
= 29886 0
+ 2189 29880
+ 317 29888
+ 11956 29884
+ 486 29890
= 29891 17206
= 29890 0
+ 2189 29879
+ 317 29894
+ 11956 29883
+ 486 29896
= 29897 17206
+ 11956 12170
= 29899 12490
spec 12481 2190 12482
spec 29900 29809 29901
refl 29895
law 29903
subst 29898 29894 29811 29902 29904
+ 11956 17206
+ 486 12439
= 29906 29907
spec 12481 317 12482
spec 29908 29879 29909
subst 29893 29895 29846 29905 29910
refl 29889
law 29912
subst 29892 29888 29846 29911 29913
spec 29908 29880 29909
subst 29887 29889 29847 29914 29915
+ 28712 29822
+ 2189 29917
+ 29824 29828
+ 11956 29919
= 29920 12439
= 29919 0
+ 2189 29807
+ 2190 29923
+ 317 29924
+ 317 29925
+ 420 29926
+ 11956 29849
+ 2189 29928
+ 486 29929
+ 486 29930
+ 2697 29931
= 29932 0
+ 420 29925
+ 317 29934
+ 2697 29930
+ 486 29936
= 29937 17206
= 29936 0
+ 420 29924
+ 317 29940
+ 2697 29929
+ 486 29942
= 29943 17206
= 29942 0
+ 420 29923
+ 2190 29946
+ 2697 29928
+ 2189 29948
= 29949 12170
+ 2697 12439
+ 11956 12251
= 29951 29952
+ 518 11
+ 518 0
+ 8 29955
= 29954 29956
all 29957
spec 37 420 2377
spec 29958 2189 29959
spec 29953 29807 29960
refl 29947
law 29962
subst 29950 29946 29809 29961 29963
+ 2697 12170
+ 2189 12251
= 29965 29966
spec 29958 2190 29959
spec 29967 29923 29968
subst 29945 29947 29879 29964 29969
refl 29941
law 29971
subst 29944 29940 29879 29970 29972
+ 2697 17206
+ 486 12251
= 29974 29975
spec 29958 317 29959
spec 29976 29924 29977
subst 29939 29941 29880 29973 29978
refl 29935
law 29980
subst 29938 29934 29880 29979 29981
spec 29976 29925 29977
subst 29933 29935 29881 29982 29983
+ 420 29822
+ 420 29985
+ 2697 29828
+ 2697 29987
= 29988 12251
= 29987 0
+ 420 29821
+ 317 29991
+ 2697 29827
+ 486 29993
= 29994 17206
= 29993 0
+ 420 29820
+ 317 29997
+ 2697 29826
+ 486 29999
= 30000 17206
= 29999 0
+ 420 29819
+ 2190 30003
+ 2697 29825
+ 2189 30005
= 30006 12170
spec 29953 28712 29960
refl 30004
law 30009
subst 30007 30003 29923 30008 30010
spec 29967 29819 29968
subst 30002 30004 29924 30011 30012
refl 29998
law 30014
subst 30001 29997 29924 30013 30015
spec 29976 29820 29977
subst 29996 29998 29925 30016 30017
refl 29992
law 30019
subst 29995 29991 29925 30018 30020
spec 29976 29821 29977
subst 29990 29992 29926 30021 30022
refl 29986
law 30024
subst 29989 29985 29926 30023 30025
+ 29824 0
+ 2697 12251
= 30027 30028
+ 518 8
+ 30030 0
= 30031 29954
all 30032
spec 26 420 2377
spec 30033 420 30034
spec 30029 29822 30035
subst 29922 29986 29927 30026 30036
subst 29922 29927 29881 29984 30037
refl 29918
law 30039
subst 29921 29917 29881 30038 30040
+ 29825 0
+ 11956 30027
= 30042 30043
+ 12476 8
+ 30045 0
= 30046 12477
all 30047
spec 26 2189 2377
spec 30048 28712 30049
spec 30044 29822 30050
subst 29878 29918 29882 30041 30051
subst 29878 29882 29847 29916 30052
refl 29874
law 30054
subst 29877 29873 29847 30053 30055
+ 29826 0
+ 2189 30042
= 30057 30058
spec 12495 29819 12496
spec 30059 29822 30060
subst 29845 29874 29848 30056 30061
subst 29845 29848 29814 29872 30062
refl 29841
law 30064
subst 29844 29840 29814 30063 30065
+ 29827 0
+ 486 30057
= 30067 30068
+ 420 8
+ 30070 0
+ 420 11
= 30071 30072
all 30073
spec 26 317 2377
spec 30074 29820 30075
spec 30069 29822 30076
subst 29839 29841 29815 30066 30077
refl 29835
law 30079
subst 29838 29834 29815 30078 30080
+ 29828 0
+ 486 30067
= 30082 30083
spec 30074 29821 30075
spec 30084 29822 30085
subst 29833 29835 29816 30081 30086
* 57 29822
+ 30088 30088
* 57 29828
+ 30090 30090
= 30091 0
+ 29822 30088
+ 29828 30090
= 30094 30082
= 30090 0
* 57 317
* 57 29821
+ 30097 30098
* 57 29827
+ 29551 30100
= 30101 0
+ 317 30098
+ 486 30100
= 30104 17206
= 30100 0
* 57 29820
+ 30097 30107
* 57 29826
+ 29551 30109
= 30110 0
+ 317 30107
+ 486 30109
= 30113 17206
= 30109 0
* 57 2190
* 57 29819
+ 30116 30117
* 57 2189
* 57 29825
+ 30119 30120
= 30121 0
+ 2190 30117
+ 2189 30120
= 30124 12170
= 30120 0
* 57 28712
+ 30119 30127
* 57 11956
* 57 29824
+ 30129 30130
= 30131 0
+ 2189 30127
+ 11956 30130
= 30134 12439
= 30130 0
+ 29554 29554
* 57 2697
+ 30138 30138
= 30139 0
+ 420 29554
+ 2697 30138
= 30142 12251
spec 62 420 2377
refl 30141
law 30145
subst 30143 29554 420 30144 30146
+ 0 30138
= 30139 30148
refl 30137
law 30150
subst 30149 29554 420 30144 30151
subst 30140 30141 28712 30147 30152
* 57 12251
+ 30138 61
= 30154 30155
spec 23807 420 23808
spec 30156 420 30157
subst 30136 30137 28712 30153 30158
refl 30133
law 30160
subst 30135 30127 28712 30159 30161
+ 0 30130
= 30131 30163
spec 62 2189 2377
refl 30128
law 30166
subst 30164 30119 2189 30165 30167
subst 30132 30133 29819 30162 30168
* 57 12439
+ 30129 61
= 30170 30171
spec 23807 2189 23808
spec 30172 28712 30173
subst 30126 30128 29819 30169 30174
refl 30123
law 30176
subst 30125 30117 29819 30175 30177
+ 0 30120
= 30121 30179
spec 62 2190 2377
refl 30118
law 30182
subst 30180 30116 2190 30181 30183
subst 30122 30123 29820 30178 30184
* 57 12170
+ 30119 61
= 30186 30187
spec 23807 2190 23808
spec 30188 29819 30189
subst 30115 30118 29820 30185 30190
refl 30112
law 30192
subst 30114 30107 29820 30191 30193
+ 0 30109
= 30110 30195
spec 62 317 2377
refl 30108
law 30198
subst 30196 30097 317 30197 30199
subst 30111 30112 29821 30194 30200
* 57 17206
+ 29551 61
= 30202 30203
spec 23807 317 23808
spec 30204 29820 30205
subst 30106 30108 29821 30201 30206
refl 30103
law 30208
subst 30105 30098 29821 30207 30209
+ 0 30100
= 30101 30211
refl 30099
law 30213
subst 30212 30097 317 30197 30214
subst 30102 30103 29822 30210 30215
spec 30204 29821 30205
subst 30096 30099 29822 30216 30217
refl 30093
law 30219
subst 30095 30088 29822 30218 30220
+ 0 30090
= 30091 30222
refl 30089
law 30224
subst 30223 30088 29822 30218 30225
subst 30092 30093 29831 30221 30226
spec 24350 29822 24356
subst 29830 30089 29831 30227 30228
subst 29830 29831 29816 30087 30229
* 24322 425
* 24322 27323
= 30232 24327
= 27323 0
+ 317 317
+ 29820 30235
+ 29826 28710
= 30237 0
+ 317 29819
+ 317 30239
+ 2190 30240
+ 486 29825
+ 486 30242
+ 2189 30243
= 30244 0
+ 2190 30239
+ 317 30246
+ 2189 30242
+ 486 30248
= 30249 17206
spec 29865 29819 29866
refl 30247
law 30252
subst 30250 30246 29821 30251 30253
spec 29865 30239 29866
subst 30245 30247 29822 30254 30255
+ 29819 30235
+ 2190 30257
+ 29825 28710
+ 2189 30259
= 30260 12170
= 30259 0
+ 317 28712
+ 317 30263
+ 2189 30264
+ 486 29824
+ 486 30266
+ 11956 30267
= 30268 0
+ 2189 30263
+ 317 30270
+ 11956 30266
+ 486 30272
= 30273 17206
spec 29908 28712 29909
refl 30271
law 30276
subst 30274 30270 30239 30275 30277
spec 29908 30263 29909
subst 30269 30271 30240 30278 30279
+ 28712 30235
+ 2189 30281
+ 29824 28710
+ 11956 30283
= 30284 12439
= 30283 0
+ 317 420
+ 317 30287
+ 420 30288
+ 486 2697
+ 486 30290
+ 2697 30291
= 30292 0
+ 420 30287
+ 317 30294
+ 2697 30290
+ 486 30296
= 30297 17206
spec 29976 420 29977
refl 30295
law 30300
subst 30298 30294 30263 30299 30301
spec 29976 30287 29977
subst 30293 30295 30264 30302 30303
+ 420 30235
+ 420 30305
+ 2697 28710
+ 2697 30307
= 30308 12251
= 30307 0
+ 420 317
+ 317 30311
+ 2697 486
+ 486 30313
= 30314 17206
+ 0 2697
= 12251 30316
spec 18 420 2377
spec 30317 317 30318
refl 30312
law 30320
subst 30315 30311 30287 30319 30321
spec 29976 317 29977
subst 30310 30312 30288 30322 30323
refl 30306
law 30325
subst 30309 30305 30288 30324 30326
spec 30029 30235 30035
subst 30286 30306 30289 30327 30328
subst 30286 30289 30264 30304 30329
refl 30282
law 30331
subst 30285 30281 30264 30330 30332
spec 30044 30235 30050
subst 30262 30282 30265 30333 30334
subst 30262 30265 30240 30280 30335
refl 30258
law 30337
subst 30261 30257 30240 30336 30338
spec 30059 30235 30060
subst 30238 30258 30241 30339 30340
subst 30238 30241 29822 30256 30341
+ 29820 318
+ 29826 487
= 30344 30057
= 487 17206
refl 318
law 30347
subst 30346 259 317 17949 30348
refl 30343
law 30350
subst 30345 318 30235 30349 30351
+ 0 487
= 27323 30353
= 27322 0
+ 28712 11968
+ 29824 11978
= 30357 0
+ 2189 420
+ 2190 30359
+ 420 30360
+ 11956 2697
+ 2189 30362
+ 2697 30363
= 30364 0
+ 420 30359
+ 2190 30366
+ 2697 30362
+ 2189 30368
= 30369 12170
spec 29953 420 29960
refl 30367
law 30372
subst 30370 30366 29819 30371 30373
spec 29967 30359 29968
subst 30365 30367 29820 30374 30375
+ 420 11968
+ 420 30377
+ 2697 11978
+ 2697 30379
= 30380 12251
= 30379 0
+ 420 2189
+ 2190 30383
+ 2697 11956
+ 2189 30385
= 30386 12170
spec 30317 2189 30318
refl 30384
law 30389
subst 30387 30383 30359 30388 30390
spec 29967 2189 29968
subst 30382 30384 30360 30391 30392
refl 30378
law 30394
subst 30381 30377 30360 30393 30395
spec 30029 11968 30035
subst 30358 30378 30361 30396 30397
subst 30358 30361 29820 30376 30398
+ 28712 423
+ 29824 11931
= 30401 30027
refl 30400
law 30403
subst 30402 423 11968 13228 30404
= 27322 13232
= 2698 12251
spec 11658 143 11659
refl 421
law 30409
subst 30407 406 420 30408 30410
refl 424
law 30412
subst 30406 421 28712 30411 30413
subst 30355 30400 30356 30405 30414
subst 30355 30356 29820 30399 30415
refl 425
law 30417
subst 30354 424 29820 30416 30418
subst 30234 30343 30236 30352 30419
subst 30234 30236 29822 30342 30420
refl 30231
law 30422
subst 30233 425 29822 30421 30423
* 0 27323
= 28228 30425
refl 426
law 30427
subst 30426 305 24322 24415 30428
subst 29818 30231 29823 30424 30429
subst 29818 29823 29816 30230 30430
subst 29817 426 29816 30431 30428
* 29822 24322
* 29828 24322
= 30434 0
+ 30235 29814
+ 28710 0
+ 486 17206
= 30437 30438
spec 30074 317 30075
spec 30439 29814 30440
* 317 24322
* 29821 24322
+ 30442 30443
* 29827 24322
+ 28718 30445
= 30446 0
+ 30235 30443
+ 28710 30445
= 30449 30437
= 30445 0
+ 30235 29812
spec 30439 29812 30440
* 29820 24322
+ 30442 30454
* 29826 24322
+ 28718 30456
= 30457 0
+ 30235 30454
+ 28710 30456
= 30460 30437
= 30456 0
+ 2190 2190
+ 30463 29810
+ 2189 2189
+ 30465 0
+ 2189 12170
= 30466 30467
spec 12495 2190 12496
spec 30468 29810 30469
* 2190 24322
* 29819 24322
+ 30471 30472
* 2189 24322
* 29825 24322
+ 30474 30475
= 30476 0
+ 30463 30472
+ 30465 30475
= 30479 30466
= 30475 0
+ 30465 29808
+ 11956 11956
+ 30483 0
+ 11956 12439
= 30484 30485
spec 30048 2189 30049
spec 30486 29808 30487
* 28712 24322
+ 30474 30489
* 11956 24322
* 29824 24322
+ 30491 30492
= 30493 0
+ 30465 30489
+ 30483 30492
= 30496 30484
= 30492 0
+ 28712 28712
spec 30029 28712 30035
+ 28721 28721
* 2697 24322
+ 30502 30502
= 30503 0
+ 28712 28721
+ 29824 30502
= 30506 30027
= 30502 0
* 2697 57
+ 30509 30509
= 30510 0
+ 2697 30509
= 30512 12251
spec 59 420 2377
refl 28838
law 30515
subst 30513 28834 420 30514 30516
+ 0 30509
= 30510 30518
refl 28835
law 30520
subst 30519 28834 420 30514 30521
subst 30511 28838 28712 30517 30522
* 2697 462
+ 30509 28856
= 30524 30525
* 518 11
* 518 8
* 518 0
+ 30528 30529
= 30527 30530
all 30531
spec 80 420 2377
spec 30532 57 30533
spec 30526 57 30534
subst 30508 28835 28712 30523 30535
refl 30505
law 30537
subst 30507 28721 28712 30536 30538
+ 0 30502
= 30503 30540
refl 30501
law 30542
subst 30541 28721 28712 30536 30543
subst 30504 30505 30499 30539 30544
* 29824 0
+ 28856 28856
= 30546 30547
* 30030 0
+ 30529 65
= 30549 30550
all 30551
spec 86 420 2377
spec 30552 420 30553
spec 30548 24322 30554
subst 30498 30501 30499 30545 30555
subst 30498 30499 29808 30500 30556
refl 30495
law 30558
subst 30497 30489 29808 30557 30559
+ 0 30492
= 30493 30561
= 30491 0
* 2189 57
+ 30564 30564
* 11956 57
+ 30566 30566
= 30567 0
+ 2189 30564
+ 11956 30566
= 30570 12439
spec 59 2189 2377
refl 30569
law 30573
subst 30571 30564 2189 30572 30574
+ 0 30566
= 30567 30576
refl 30565
law 30578
subst 30577 30564 2189 30572 30579
subst 30568 30569 30465 30575 30580
* 11956 462
+ 30566 19760
= 30582 30583
* 12476 11
* 12476 8
* 12476 0
+ 30586 30587
= 30585 30588
all 30589
spec 80 2189 2377
spec 30590 57 30591
spec 30584 57 30592
subst 30563 30565 30465 30581 30593
refl 30490
law 30595
subst 30562 30474 30465 30594 30596
subst 30494 30495 30482 30560 30597
* 29825 0
+ 19760 30546
= 30599 30600
* 30045 0
+ 30587 65
= 30602 30603
all 30604
spec 86 2189 2377
spec 30605 28712 30606
spec 30601 24322 30607
subst 30481 30490 30482 30598 30608
subst 30481 30482 29810 30488 30609
refl 30478
law 30611
subst 30480 30472 29810 30610 30612
+ 0 30475
= 30476 30614
= 30474 0
* 2190 57
+ 30617 30617
= 30565 0
+ 2190 30617
= 30569 12170
spec 59 2190 2377
refl 30620
law 30623
subst 30621 30617 2190 30622 30624
+ 0 30564
= 30565 30626
refl 30618
law 30628
subst 30627 30617 2190 30622 30629
subst 30619 30620 30463 30625 30630
* 2189 462
* 2189 0
+ 30564 30633
= 30632 30634
* 11956 11
* 11956 8
+ 30637 19760
= 30636 30638
all 30639
spec 80 2190 2377
spec 30640 57 30641
spec 30635 57 30642
subst 30616 30618 30463 30631 30643
refl 30473
law 30645
subst 30615 30471 30463 30644 30646
subst 30477 30478 30464 30613 30647
* 29826 0
+ 30633 30599
= 30649 30650
* 12492 0
+ 19760 65
= 30652 30653
all 30654
spec 86 2190 2377
spec 30655 29819 30656
spec 30651 24322 30657
subst 30462 30473 30464 30648 30658
subst 30462 30464 29812 30470 30659
refl 30459
law 30661
subst 30461 30454 29812 30660 30662
+ 0 30456
= 30457 30664
= 28718 0
* 317 57
+ 30667 30667
= 28833 0
+ 317 30667
= 28837 17206
spec 59 317 2377
refl 30670
law 30673
subst 30671 30667 317 30672 30674
+ 0 28832
= 28833 30676
refl 30668
law 30678
subst 30677 30667 317 30672 30679
subst 30669 30670 30235 30675 30680
* 486 462
* 486 0
+ 28832 30683
= 30682 30684
* 420 11
* 420 8
+ 30687 28851
= 30686 30688
all 30689
spec 80 317 2377
spec 30690 57 30691
spec 30685 57 30692
subst 30666 30668 30235 30681 30693
refl 30455
law 30695
subst 30665 30442 30235 30694 30696
subst 30458 30459 30452 30663 30697
* 29827 0
+ 30683 30649
= 30699 30700
* 30070 0
+ 28851 65
= 30702 30703
all 30704
spec 86 317 2377
spec 30705 29820 30706
spec 30701 24322 30707
subst 30451 30455 30452 30698 30708
subst 30451 30452 29814 30453 30709
refl 30448
law 30711
subst 30450 30443 29814 30710 30712
+ 0 30445
= 30446 30714
refl 30444
law 30716
subst 30715 30442 30235 30694 30717
subst 30447 30448 30436 30713 30718
* 29828 0
+ 30683 30699
= 30720 30721
spec 30705 29821 30706
spec 30722 24322 30723
subst 30435 30444 30436 30719 30724
subst 30435 30436 29816 30441 30725
* 29822 305
* 29828 305
= 30728 30720
refl 30727
law 30730
subst 30729 305 24322 24415 30731
= 29684 29040
refl 29720
law 30734
subst 30733 425 29822 30421 30735
subst 29803 30727 30433 30732 30736
subst 29803 30433 29816 30726 30737
subst 29803 29816 426 30432 30738
mp 29802 29806 30739
mp 29689 29801 30740
mp 28281 29683 30741
mp 28237 28274 30742
+ 28228 1
+ 30744 0
= 30745 28220
imp 30746 95
all 30747
imp 30748 95
= 28229 30744
imp 30750 95
all 30751
imp 30752 95
+ 28241 1
= 28246 30754
imp 30755 95
all 30756
imp 30757 95
+ 30754 0
= 30759 8
imp 30760 95
all 30761
imp 30762 95
imp 30763 28250
imp 30758 30764
* 305 27341
+ 30766 0
= 30767 20
imp 30768 95
all 30769
imp 30770 95
= 30767 8
imp 30772 95
all 30773
imp 30774 95
imp 124 30775
imp 30771 30776
all 30777
+ 426 1
spec 141 426 2377
spec 30778 30779 30780
spec 30765 419 30781
= 426 30779
imp 29818 28250
spec 126 426 2377
spec 30784 30779 30785
= 0 30744
= 30744 0
+ 29816 1
add0 29816
law 30790
= 30744 2
refl 30779
law 30793
subst 30792 426 29816 30431 30794
subst 30788 30789 29816 30791 30795
subst 30787 30779 29816 30796 30794
subst 29818 29816 30779 30797 30431
mp 30783 30786 30798
mp 30753 30782 30799
* 346 346
* 295 295
+ 30801 30802
+ 30803 336
+ 28228 30804
+ 30805 0
= 30806 28220
imp 30807 95
all 30808
imp 30809 95
= 30745 30805
imp 30811 95
all 30812
imp 30813 95
* 2336 2336
+ 30815 428
+ 30816 430
+ 28241 30817
= 30759 30818
imp 30819 95
all 30820
imp 30821 95
+ 30818 0
= 30823 8
imp 30824 95
all 30825
imp 30826 95
imp 30827 30763
imp 30822 30828
+ 30766 1
+ 30830 0
= 30831 20
imp 30832 95
all 30833
imp 30834 95
= 30831 8
imp 30836 95
all 30837
imp 30838 95
imp 124 30839
imp 30835 30840
all 30841
spec 141 30779 2377
spec 30842 433 30843
spec 30829 419 30844
= 5 30804
imp 30846 95
all 30847
imp 30848 95
= 28229 28228
imp 30850 95
all 30851
imp 30852 95
= 28246 28241
imp 30854 95
all 30855
imp 30856 95
+ 28241 8
= 30759 30858
imp 30859 95
all 30860
imp 30861 95
imp 118 30862
imp 30857 30863
= 30767 30766
imp 30865 95
all 30866
imp 30867 95
+ 30766 20
+ 30869 0
+ 30766 8
= 30870 30871
imp 30872 95
all 30873
imp 30874 95
imp 124 30875
imp 30868 30876
all 30877
* 305 27410
+ 30879 0
= 30880 128
imp 30881 95
all 30882
imp 30883 95
+ 30879 20
+ 30885 0
= 30886 151
imp 30887 95
all 30888
imp 30889 95
imp 124 30890
imp 30884 30891
all 30892
all 30893
spec 160 426 2377
spec 30894 426 30895
spec 30878 1 30896
spec 30864 432 30897
spec 113 426 2377
mp 30853 30898 30899
spec 118 432 2377
mp 30849 30900 30901
mp 30814 30845 30902
= 433 419
= 30805 0
imp 30905 30827
spec 126 433 2377
spec 30906 419 30907
= 0 28220
subst 30909 419 433 2377 29672
mp 30904 30908 30910
mp 30810 30903 30911
mp 30749 30800 30912
mp 28233 30743 30913
mp 28226 28227 30914
intro 30915
mp 28205 28219 30916
spec 27332 0 2377
= 27329 0
+ 525 8
= 0 30920
refl 27324
law 30922
subst 30921 27324 27320 2377 30923
= 0 516
= 516 0
+ 510 509
+ 2697 30927
+ 9736 30928
+ 30929 28642
= 30930 0
+ 306 28650
+ 2259 30932
+ 9736 28343
+ 412 11405
= 30934 30935
spec 11413 306 11414
spec 30936 28650 30937
+ 30928 28642
+ 9736 30939
= 30940 11405
= 30939 0
+ 411 30927
+ 412 30943
+ 2697 30944
= 30945 0
+ 2697 30943
+ 412 30947
= 30948 28343
+ 2697 28393
+ 411 12251
= 30950 30951
spec 29958 412 29959
spec 30952 28648 30953
refl 29073
law 30955
subst 30949 29072 28650 30954 30956
+ 2697 28343
+ 412 12251
= 30958 30959
spec 29958 306 29959
spec 30960 29066 30961
subst 30946 29073 30932 30957 30962
+ 30927 28642
+ 2697 30964
= 30965 12251
= 30964 0
+ 411 509
+ 412 30968
+ 510 30969
= 30970 0
+ 510 30968
+ 412 30972
= 30973 28343
spec 29438 510 29439
refl 29105
law 30976
subst 30974 29104 29066 30975 30977
spec 29455 29098 29456
subst 30971 29105 29067 30978 30979
+ 509 28642
+ 510 30981
= 30982 28443
= 30981 0
+ 509 411
+ 412 30985
= 30986 28343
+ 0 509
= 28471 30988
spec 18 510 2377
spec 30989 412 30990
refl 29129
law 30992
subst 30987 29128 29098 30991 30993
+ 509 28343
+ 412 28471
= 30995 30996
+ 2628 11
+ 2628 0
+ 8 30999
= 30998 31000
all 31001
spec 37 510 2377
spec 31002 306 31003
spec 30997 412 31004
subst 30984 29129 29099 30994 31005
refl 29124
law 31007
subst 30983 29123 29099 31006 31008
+ 30927 0
+ 510 28471
= 31010 31011
spec 28496 510 28497
spec 31012 29047 31013
subst 30967 29124 29100 31009 31014
subst 30967 29100 29067 30980 31015
refl 29092
law 31017
subst 30966 29091 29067 31016 31018
+ 30928 0
+ 2697 31010
= 31020 31021
spec 30033 28648 30034
spec 31022 29047 31023
subst 30942 29092 29068 31019 31024
subst 30942 29068 30932 30963 31025
refl 29060
law 31027
subst 30941 29059 30932 31026 31028
+ 30929 0
+ 9736 31020
= 31030 31031
+ 11408 8
+ 31033 0
= 31034 11409
all 31035
spec 26 2259 2377
spec 31036 28649 31037
spec 31032 29047 31038
subst 30931 29060 30933 31029 31039
subst 30931 30933 28652 30938 31040
+ 30929 413
= 31042 31030
+ 0 411
= 28393 31044
spec 18 412 2377
spec 31045 306 31046
refl 29172
law 31048
subst 31043 480 29047 31047 31049
+ 0 413
= 516 31051
= 515 0
+ 9736 2697
+ 30927 31054
= 31055 0
+ 2697 509
+ 9736 31057
+ 510 31058
= 31059 0
+ 510 31057
+ 9736 31061
= 31062 11405
+ 510 12251
+ 2697 28443
= 31064 31065
spec 28474 420 28475
spec 31066 510 31067
refl 29197
law 31069
subst 31063 29196 28649 31068 31070
+ 510 11405
+ 9736 28443
= 31072 31073
spec 28474 2259 28475
spec 31074 29190 31075
subst 31060 29197 29046 31071 31076
+ 509 31054
+ 510 31078
= 31079 28443
= 31078 0
+ 509 2697
+ 9736 31082
= 31083 11405
spec 30989 420 30990
refl 29222
law 31086
subst 31084 29221 29190 31085 31087
+ 509 11405
+ 9736 28471
= 31089 31090
spec 31002 2259 31003
spec 31091 420 31092
subst 31081 29222 29191 31088 31093
refl 29216
law 31095
subst 31080 29215 29191 31094 31096
spec 31012 11934 31013
subst 31056 29216 29192 31097 31098
subst 31056 29192 29046 31077 31099
+ 30927 514
= 31101 31010
= 514 0
+ 420 2259
spec 30317 2259 30318
+ 2697 513
= 31106 12251
refl 12762
law 31108
subst 31107 391 2259 11687 31109
+ 0 513
= 514 31111
refl 11953
law 31113
subst 31112 406 420 30408 31114
subst 31103 12762 31104 31110 31115
subst 31103 31104 11934 31105 31116
refl 29241
law 31118
subst 31102 11953 11934 31117 31119
+ 0 514
= 515 31121
spec 30989 411 30990
refl 27319
law 31124
subst 31122 2694 28648 31123 31125
subst 31053 29241 29185 31120 31126
subst 31053 29185 29046 31100 31127
refl 27320
law 31129
subst 31052 27319 29046 31128 31130
subst 30926 29172 29048 31050 31131
subst 30926 29048 28652 31041 31132
subst 30925 27320 28652 31133 31130
+ 28652 1
add0 28652
law 31136
= 27329 2
refl 27321
law 31139
subst 31138 27320 28652 31133 31140
subst 30919 31135 28652 31137 31141
subst 30919 28652 27320 31134 31142
subst 30919 27320 27324 30924 31143
mp 27325 30918 31144
intro 31145
mp 27334 2377 31146
intro 31147
gen 31148
mp 28198 30917 31149
intro 31150
dne 31151
intro 31152
+ 427 20
= 28183 31154
* 28 28
+ 30803 31156
+ 28228 31157
= 28220 31158
imp 31155 31159
imp 24957 31160
imp 9349 31161
imp 9314 31162
+ 345 0
+ 346 8
= 31164 31165
+ 30816 365
+ 28241 31167
= 28238 31168
imp 31166 31169
imp 105 31170
imp 407 31171
imp 9422 31172
all 31173
+ 26852 0
+ 2336 8
= 31175 31176
+ 519 1819
+ 2629 31178
+ 510 307
+ 31179 31180
* 305 31181
+ 16918 392
+ 2634 31183
+ 2264 388
+ 31184 31185
* 305 31186
* 9410 9410
* 350 350
+ 31188 31189
+ 31190 365
+ 31187 31191
= 31182 31192
imp 31177 31193
imp 105 31194
imp 27379 31195
imp 9485 31196
all 31197
all 31198
+ 17731 0
+ 27269 8
= 31200 31201
+ 3006 28091
+ 31203 308
* 305 31204
+ 3011 18934
+ 31206 318
* 305 31207
* 9423 9423
+ 31209 430
+ 31210 365
+ 31208 31211
= 31205 31212
imp 31202 31213
imp 105 31214
imp 260 31215
imp 14112 31216
all 31217
all 31218
all 31219
= 19066 1
+ 1983 0
= 31222 409
+ 2556 412
+ 414 14129
+ 31224 31225
+ 31226 308
* 305 31227
+ 2084 19066
+ 18950 162
+ 31229 31230
+ 31231 318
* 305 31232
* 28099 28099
+ 31234 430
+ 31235 365
+ 31233 31236
= 31228 31237
imp 31223 31238
imp 105 31239
imp 260 31240
imp 31221 31241
all 31242
all 31243
all 31244
all 31245
spec 443 268 2377
spec 31246 143 31247
spec 31220 128 31248
spec 31199 20 31249
spec 31174 8 31250
spec 31163 0 31251
mp 407 31252 2377
mp 260 31253 2377
mp 105 31254 2377
mp 410 31255 2377
mp 434 31153 31256
intro 31257
mp 410 2377 2377
intro 31259
intro 31260
mp 28176 2377 31261
intro 31262
dne 31263
mp 410 31258 31264
intro 31265
mp 105 2377 2377
intro 31267
intro 31268
mp 28176 2377 31269
intro 31270
dne 31271
mp 105 31266 31272
intro 31273
mp 28177 31274 2377
mp 27328 2377 31275
intro 31276
gen 31277
mp 28179 2377 31278
intro 31279
dne 31280
mp 27318 2377 31281
intro 31282
gen 31283
mp 28182 28195 31284
intro 31285
dne 31286
intro 31287
mp 261 2377 31269
intro 31289
dne 31290
mp 105 31288 31291
intro 31292
mp 260 2377 2377
intro 31294
intro 31295
mp 261 2377 31296
intro 31297
dne 31298
mp 260 31293 31299
intro 31300
mp 262 31301 2377
intro 31302
gen 31303
gen 31304
gen 31305
gen 31306
mp 502 28174 31307
intro 31308
* 456 20
+ 31310 0
= 31311 164
imp 31312 95
all 31313
imp 31314 95
= 468 31310
imp 31316 95
all 31317
imp 31318 95
s 422
+ 31320 0
* 1718 128
= 31321 31322
imp 31323 95
all 31324
imp 31325 95
+ 31322 0
= 31327 8
imp 31328 95
all 31329
imp 31330 95
= 31321 8
imp 31332 95
all 31333
imp 31334 95
imp 31331 31335
imp 31326 31336
s 522
+ 31338 0
= 31339 20
imp 31340 95
all 31341
imp 31342 95
= 31339 8
imp 31344 95
all 31345
imp 31346 95
imp 124 31347
imp 31343 31348
all 31349
s 164
spec 141 31351 2377
spec 31350 20736 31352
spec 31337 76 31353
+ 162 57
+ 31355 0
= 31356 31310
imp 31357 95
all 31358
imp 31359 95
= 468 31355
imp 31361 95
all 31362
imp 31363 95
+ 422 57
= 31321 31365
imp 31366 95
all 31367
imp 31368 95
+ 31365 0
= 31370 8
imp 31371 95
all 31372
imp 31373 95
imp 31374 31335
imp 31369 31375
+ 164 57
spec 31350 31377 31352
spec 31376 20736 31378
= 31351 31377
= 467 0
imp 31381 31335
spec 126 31351 2377
spec 31382 31377 31383
+ 57 13409
= 0 31355
= 31355 0
+ 13409 57
spec 17234 57 17235
= 31355 13777
refl 31377
law 31391
subst 31390 164 13409 17250 31392
subst 31387 31388 31385 31389 31393
subst 31386 31377 31385 31394 31392
s 13409
+ 2190 57
= 0 31397
= 31397 0
s 17867
+ 2190 1
s 31401
= 31402 209
refl 31400
law 31404
subst 31403 17867 13409 17869 31405
addS 13409 1
law 31407
subst 31399 31400 31396 31406 31408
refl 31388
law 31410
subst 31398 31388 31396 31409 31411
= 467 209
refl 31351
law 31414
subst 31413 164 13409 17250 31415
subst 31381 31396 31388 31412 31416
subst 31381 31388 31385 31389 31417
subst 31381 31385 31377 31395 31418
mp 31380 31384 31419
mp 31364 31379 31420
+ 162 20
+ 31422 0
= 31423 31310
imp 31424 95
all 31425
imp 31426 95
= 31356 31422
imp 31428 95
all 31429
imp 31430 95
+ 422 128
= 31370 31432
imp 31433 95
all 31434
imp 31435 95
+ 31432 0
= 31437 8
imp 31438 95
all 31439
imp 31440 95
imp 31441 31374
imp 31436 31442
+ 522 57
+ 31444 0
= 31445 20
imp 31446 95
all 31447
imp 31448 95
= 31445 8
imp 31450 95
all 31451
imp 31452 95
imp 124 31453
imp 31449 31454
all 31455
+ 164 8
spec 141 31377 2377
spec 31456 31457 31458
spec 31443 20736 31459
= 163 162
imp 31461 95
all 31462
imp 31463 95
+ 422 0
= 31465 422
imp 31466 95
all 31467
imp 31468 95
+ 422 8
= 31370 31470
imp 31471 95
all 31472
imp 31473 95
imp 1461 31474
imp 31469 31475
+ 522 0
= 31477 522
imp 31478 95
all 31479
imp 31480 95
+ 522 20
+ 31482 0
+ 522 8
= 31483 31484
imp 31485 95
all 31486
imp 31487 95
imp 124 31488
imp 31481 31489
all 31490
+ 521 0
= 31492 128
imp 31493 95
all 31494
imp 31495 95
+ 521 20
+ 31497 0
= 31498 151
imp 31499 95
all 31500
imp 31501 95
imp 124 31502
imp 31496 31503
all 31504
all 31505
spec 160 164 2377
spec 31506 164 31507
spec 31491 57 31508
spec 31476 8 31509
spec 113 164 2377
mp 31464 31510 31511
mp 466 31512 2377
mp 31431 31460 31513
= 31457 20736
= 31422 0
imp 31516 31441
spec 126 31457 2377
spec 31517 20736 31518
+ 8 13409
= 0 31310
= 31310 0
+ 57 128
* 31523 8
+ 57 143
* 31525 20
= 31526 0
+ 566 164
+ 556 162
= 31529 0
+ 8 164
+ 20 162
= 31532 28
refl 31531
law 31534
subst 31533 164 13409 17250 31535
+ 0 162
= 31529 31537
refl 31528
law 31539
subst 31538 566 8 23749 31540
subst 31530 31531 31520 31536 31541
* 31525 0
+ 61 372
= 31543 31544
spec 24354 128 24355
spec 31545 8 31546
subst 31527 31528 31520 31542 31547
= 31310 13454
= 456 0
spec 11047 57 11048
= 0 22428
= 22428 0
s 1301
s 3173
= 31555 209
refl 31554
law 31557
subst 31556 1301 128 11053 31558
addS 128 1
law 31560
subst 31553 31554 1548 31559 31561
refl 22416
law 31563
subst 31552 22416 1548 31562 31564
subst 31550 22416 31523 31551 31565
refl 20736
law 31567
subst 31549 1548 31523 31566 31568
subst 31522 31524 31520 31548 31569
subst 31521 20736 31520 31570 31568
+ 13409 8
spec 17234 8 17235
= 31422 45
refl 31457
law 31575
subst 31574 164 13409 17250 31576
subst 31516 31572 31520 31573 31577
subst 31516 31520 20736 31571 31578
mp 31515 31519 31579
mp 31427 31514 31580
mp 31360 31421 31581
mp 31319 31354 31582
= 20731 143
imp 31584 95
all 31585
imp 31586 95
= 31327 375
imp 31588 95
all 31589
imp 31590 95
imp 137 31591
imp 31587 31592
= 20785 268
imp 31594 95
all 31595
imp 31596 95
= 21107 371
imp 31598 95
all 31599
imp 31600 95
imp 124 31601
imp 31597 31602
all 31603
= 20799 128
imp 31605 95
all 31606
imp 31607 95
= 21188 164
imp 31609 95
all 31610
imp 31611 95
imp 124 31612
imp 31608 31613
all 31614
all 31615
spec 173 1548 2377
spec 31616 20 31617
spec 31604 8 31618
spec 31593 0 31619
mp 461 31620 2377
mp 124 31621 2377
mp 31315 31583 31622
intro 31623
intro 31624
intro 31625
gen 31626
gen 31627
gen 31628
gen 31629
mp 479 31309 31630
intro 31631
mp 202 2377 21247
intro 31633
dne 31634
intro 31635
gen 31636
gen 31637
mp 455 31632 31638
intro 31639
imp 18321 95
spec 226 0 2377
spec 225 8 31642
mp 220 31643 25523
spec 23175 0 23176
subst 18321 0 8 2377 18412
mp 120 31645 31646
mp 124 2377 31647
intro 31648
mp 31641 31644 31649
intro 31650
gen 31651
gen 31652
mp 451 31640 31653
intro 31654
* 1 425
+ 419 31656
+ 31657 1
* 1 27323
+ 28220 31659
+ 31660 1
= 31661 0
* 1 418
+ 31663 426
+ 31664 432
* 1 27320
+ 31666 28228
+ 31667 30804
= 31668 0
+ 420 411
+ 420 31670
+ 420 31671
+ 420 31672
+ 420 31673
+ 420 31674
+ 412 31675
+ 2189 31676
+ 2189 31677
+ 306 31678
+ 2190 31679
+ 2190 31680
+ 317 31681
+ 317 31682
+ 317 31683
+ 317 31684
+ 317 31685
+ 317 31686
+ 307 31687
+ 312 31688
+ 70 31689
+ 70 31690
+ 313 31691
= 0 30805
+ 412 31671
+ 306 31694
+ 317 31695
+ 317 31696
+ 307 31697
+ 312 31698
+ 70 31699
+ 70 31700
+ 313 31701
+ 29816 31702
+ 2189 29853
+ 486 31704
+ 486 31705
+ 486 31706
+ 486 31707
+ 2697 510
+ 2697 31709
+ 411 31710
+ 412 31711
+ 486 31712
+ 486 31713
+ 306 31714
+ 307 31715
+ 490 31716
+ 490 31717
+ 312 31718
+ 31708 31719
= 31720 0
+ 307 31686
+ 312 31722
+ 70 31723
+ 70 31724
+ 313 31725
+ 317 31726
+ 2697 31710
+ 2697 31728
+ 2697 31729
+ 2697 31730
+ 411 31731
+ 11956 31732
+ 11956 31733
+ 412 31734
+ 2189 31735
+ 2189 31736
+ 486 31737
+ 486 31738
+ 486 31739
+ 486 31740
+ 486 31741
+ 306 31742
+ 307 31743
+ 490 31744
+ 490 31745
+ 312 31746
+ 486 31747
= 31748 0
+ 317 31725
+ 313 31750
+ 486 31746
+ 312 31752
+ 312 0
= 31753 31754
= 31752 0
+ 317 31724
+ 70 31757
+ 486 31745
+ 490 31759
+ 490 0
= 31760 31761
= 31759 0
+ 317 31723
+ 70 31764
+ 486 31744
+ 490 31766
= 31767 31761
= 31766 0
+ 317 31722
+ 312 31770
+ 486 31743
+ 307 31772
+ 307 0
= 31773 31774
+ 486 28339
+ 306 17206
= 31776 31777
+ 8 12247
= 30072 31779
all 31780
spec 37 317 2377
spec 31781 307 31782
spec 31778 31686 31783
refl 31771
law 31785
subst 31775 31770 31688 31784 31786
+ 486 31774
+ 307 17206
= 31788 31789
spec 31781 312 31782
spec 31790 31722 31791
subst 31769 31771 31689 31787 31792
refl 31765
law 31794
subst 31768 31764 31689 31793 31795
+ 486 31761
+ 490 17206
= 31797 31798
spec 31781 70 31782
spec 31799 31723 31800
subst 31763 31765 31690 31796 31801
refl 31758
law 31803
subst 31762 31757 31690 31802 31804
spec 31799 31724 31800
subst 31756 31758 31691 31805 31806
refl 31751
law 31808
subst 31755 31750 31691 31807 31809
+ 486 31754
+ 312 17206
= 31811 31812
spec 31781 313 31782
spec 31813 31725 31814
subst 31749 31751 31692 31810 31815
+ 29815 31702
+ 317 31817
+ 31707 31719
+ 486 31819
= 31820 17206
= 31819 0
+ 307 31685
+ 312 31823
+ 70 31824
+ 70 31825
+ 313 31826
+ 317 31827
+ 306 31741
+ 307 31829
+ 490 31830
+ 490 31831
+ 312 31832
+ 486 31833
= 31834 0
+ 317 31826
+ 313 31836
+ 486 31832
+ 312 31838
= 31839 31754
= 31838 0
+ 317 31825
+ 70 31842
+ 486 31831
+ 490 31844
= 31845 31761
= 31844 0
+ 317 31824
+ 70 31848
+ 486 31830
+ 490 31850
= 31851 31761
= 31850 0
+ 317 31823
+ 312 31854
+ 486 31829
+ 307 31856
= 31857 31774
spec 31778 31685 31783
refl 31855
law 31860
subst 31858 31854 31722 31859 31861
spec 31790 31823 31791
subst 31853 31855 31723 31862 31863
refl 31849
law 31865
subst 31852 31848 31723 31864 31866
spec 31799 31824 31800
subst 31847 31849 31724 31867 31868
refl 31843
law 31870
subst 31846 31842 31724 31869 31871
spec 31799 31825 31800
subst 31841 31843 31725 31872 31873
refl 31837
law 31875
subst 31840 31836 31725 31874 31876
spec 31813 31826 31814
subst 31835 31837 31726 31877 31878
+ 29814 31702
+ 317 31880
+ 31706 31719
+ 486 31882
= 31883 17206
= 31882 0
+ 307 31684
+ 312 31886
+ 70 31887
+ 70 31888
+ 313 31889
+ 317 31890
+ 306 31740
+ 307 31892
+ 490 31893
+ 490 31894
+ 312 31895
+ 486 31896
= 31897 0
+ 317 31889
+ 313 31899
+ 486 31895
+ 312 31901
= 31902 31754
= 31901 0
+ 317 31888
+ 70 31905
+ 486 31894
+ 490 31907
= 31908 31761
= 31907 0
+ 317 31887
+ 70 31911
+ 486 31893
+ 490 31913
= 31914 31761
= 31913 0
+ 317 31886
+ 312 31917
+ 486 31892
+ 307 31919
= 31920 31774
spec 31778 31684 31783
refl 31918
law 31923
subst 31921 31917 31823 31922 31924
spec 31790 31886 31791
subst 31916 31918 31824 31925 31926
refl 31912
law 31928
subst 31915 31911 31824 31927 31929
spec 31799 31887 31800
subst 31910 31912 31825 31930 31931
refl 31906
law 31933
subst 31909 31905 31825 31932 31934
spec 31799 31888 31800
subst 31904 31906 31826 31935 31936
refl 31900
law 31938
subst 31903 31899 31826 31937 31939
spec 31813 31889 31814
subst 31898 31900 31827 31940 31941
+ 29813 31702
+ 317 31943
+ 31705 31719
+ 486 31945
= 31946 17206
= 31945 0
+ 307 31683
+ 312 31949
+ 70 31950
+ 70 31951
+ 313 31952
+ 317 31953
+ 306 31739
+ 307 31955
+ 490 31956
+ 490 31957
+ 312 31958
+ 486 31959
= 31960 0
+ 317 31952
+ 313 31962
+ 486 31958
+ 312 31964
= 31965 31754
= 31964 0
+ 317 31951
+ 70 31968
+ 486 31957
+ 490 31970
= 31971 31761
= 31970 0
+ 317 31950
+ 70 31974
+ 486 31956
+ 490 31976
= 31977 31761
= 31976 0
+ 317 31949
+ 312 31980
+ 486 31955
+ 307 31982
= 31983 31774
spec 31778 31683 31783
refl 31981
law 31986
subst 31984 31980 31886 31985 31987
spec 31790 31949 31791
subst 31979 31981 31887 31988 31989
refl 31975
law 31991
subst 31978 31974 31887 31990 31992
spec 31799 31950 31800
subst 31973 31975 31888 31993 31994
refl 31969
law 31996
subst 31972 31968 31888 31995 31997
spec 31799 31951 31800
subst 31967 31969 31889 31998 31999
refl 31963
law 32001
subst 31966 31962 31889 32000 32002
spec 31813 31952 31814
subst 31961 31963 31890 32003 32004
+ 29812 31702
+ 317 32006
+ 31704 31719
+ 486 32008
= 32009 17206
= 32008 0
+ 317 31680
+ 317 32012
+ 307 32013
+ 312 32014
+ 70 32015
+ 70 32016
+ 313 32017
+ 2190 32018
+ 486 31736
+ 486 32020
+ 306 32021
+ 307 32022
+ 490 32023
+ 490 32024
+ 312 32025
+ 2189 32026
= 32027 0
+ 2190 32017
+ 313 32029
+ 2189 32025
+ 312 32031
= 32032 31754
= 32031 0
+ 2190 32016
+ 70 32035
+ 2189 32024
+ 490 32037
= 32038 31761
= 32037 0
+ 2190 32015
+ 70 32041
+ 2189 32023
+ 490 32043
= 32044 31761
= 32043 0
+ 2190 32014
+ 312 32047
+ 2189 32022
+ 307 32049
= 32050 31774
= 32049 0
+ 2190 32013
+ 307 32053
+ 2189 32021
+ 306 32055
= 32056 28339
= 32055 0
+ 2190 32012
+ 317 32059
+ 2189 32020
+ 486 32061
= 32062 17206
spec 29865 31680 29866
refl 32060
law 32065
subst 32063 32059 31682 32064 32066
spec 29865 32012 29866
subst 32058 32060 31683 32067 32068
refl 32054
law 32070
subst 32057 32053 31683 32069 32071
+ 2189 28339
+ 306 12170
= 32073 32074
spec 12442 307 12443
spec 32075 32013 32076
subst 32052 32054 31949 32072 32077
refl 32048
law 32079
subst 32051 32047 31949 32078 32080
+ 2189 31774
+ 307 12170
= 32082 32083
spec 12442 312 12443
spec 32084 32014 32085
subst 32046 32048 31950 32081 32086
refl 32042
law 32088
subst 32045 32041 31950 32087 32089
+ 2189 31761
+ 490 12170
= 32091 32092
spec 12442 70 12443
spec 32093 32015 32094
subst 32040 32042 31951 32090 32095
refl 32036
law 32097
subst 32039 32035 31951 32096 32098
spec 32093 32016 32094
subst 32034 32036 31952 32099 32100
refl 32030
law 32102
subst 32033 32029 31952 32101 32103
+ 2189 31754
+ 312 12170
= 32105 32106
spec 12442 313 12443
spec 32107 32017 32108
subst 32028 32030 31953 32104 32109
+ 29811 31702
+ 2190 32111
+ 29853 31719
+ 2189 32113
= 32114 12170
= 32113 0
+ 317 31679
+ 317 32117
+ 307 32118
+ 312 32119
+ 70 32120
+ 70 32121
+ 313 32122
+ 2190 32123
+ 486 31735
+ 486 32125
+ 306 32126
+ 307 32127
+ 490 32128
+ 490 32129
+ 312 32130
+ 2189 32131
= 32132 0
+ 2190 32122
+ 313 32134
+ 2189 32130
+ 312 32136
= 32137 31754
= 32136 0
+ 2190 32121
+ 70 32140
+ 2189 32129
+ 490 32142
= 32143 31761
= 32142 0
+ 2190 32120
+ 70 32146
+ 2189 32128
+ 490 32148
= 32149 31761
= 32148 0
+ 2190 32119
+ 312 32152
+ 2189 32127
+ 307 32154
= 32155 31774
= 32154 0
+ 2190 32118
+ 307 32158
+ 2189 32126
+ 306 32160
= 32161 28339
= 32160 0
+ 2190 32117
+ 317 32164
+ 2189 32125
+ 486 32166
= 32167 17206
spec 29865 31679 29866
refl 32165
law 32170
subst 32168 32164 32012 32169 32171
spec 29865 32117 29866
subst 32163 32165 32013 32172 32173
refl 32159
law 32175
subst 32162 32158 32013 32174 32176
spec 32075 32118 32076
subst 32157 32159 32014 32177 32178
refl 32153
law 32180
subst 32156 32152 32014 32179 32181
spec 32084 32119 32085
subst 32151 32153 32015 32182 32183
refl 32147
law 32185
subst 32150 32146 32015 32184 32186
spec 32093 32120 32094
subst 32145 32147 32016 32187 32188
refl 32141
law 32190
subst 32144 32140 32016 32189 32191
spec 32093 32121 32094
subst 32139 32141 32017 32192 32193
refl 32135
law 32195
subst 32138 32134 32017 32194 32196
spec 32107 32122 32108
subst 32133 32135 32018 32197 32198
+ 29810 31702
+ 2190 32200
+ 29852 31719
+ 2189 32202
= 32203 12170
= 32202 0
+ 306 31677
+ 317 32206
+ 317 32207
+ 307 32208
+ 312 32209
+ 70 32210
+ 70 32211
+ 313 32212
+ 2189 32213
+ 412 31733
+ 486 32215
+ 486 32216
+ 306 32217
+ 307 32218
+ 490 32219
+ 490 32220
+ 312 32221
+ 11956 32222
= 32223 0
+ 2189 32212
+ 313 32225
+ 11956 32221
+ 312 32227
= 32228 31754
= 32227 0
+ 2189 32211
+ 70 32231
+ 11956 32220
+ 490 32233
= 32234 31761
= 32233 0
+ 2189 32210
+ 70 32237
+ 11956 32219
+ 490 32239
= 32240 31761
= 32239 0
+ 2189 32209
+ 312 32243
+ 11956 32218
+ 307 32245
= 32246 31774
= 32245 0
+ 2189 32208
+ 307 32249
+ 11956 32217
+ 306 32251
= 32252 28339
= 32251 0
+ 2189 32207
+ 317 32255
+ 11956 32216
+ 486 32257
= 32258 17206
= 32257 0
+ 2189 32206
+ 317 32261
+ 11956 32215
+ 486 32263
= 32264 17206
+ 11956 28343
+ 412 12439
= 32266 32267
spec 12481 306 12482
spec 32268 31677 32269
refl 32262
law 32271
subst 32265 32261 31679 32270 32272
spec 29908 32206 29909
subst 32260 32262 32117 32273 32274
refl 32256
law 32276
subst 32259 32255 32117 32275 32277
spec 29908 32207 29909
subst 32254 32256 32118 32278 32279
refl 32250
law 32281
subst 32253 32249 32118 32280 32282
+ 11956 28339
+ 306 12439
= 32284 32285
spec 12481 307 12482
spec 32286 32208 32287
subst 32248 32250 32119 32283 32288
refl 32244
law 32290
subst 32247 32243 32119 32289 32291
+ 11956 31774
+ 307 12439
= 32293 32294
spec 12481 312 12482
spec 32295 32209 32296
subst 32242 32244 32120 32292 32297
refl 32238
law 32299
subst 32241 32237 32120 32298 32300
+ 11956 31761
+ 490 12439
= 32302 32303
spec 12481 70 12482
spec 32304 32210 32305
subst 32236 32238 32121 32301 32306
refl 32232
law 32308
subst 32235 32231 32121 32307 32309
spec 32304 32211 32305
subst 32230 32232 32122 32310 32311
refl 32226
law 32313
subst 32229 32225 32122 32312 32314
+ 11956 31754
+ 312 12439
= 32316 32317
spec 12481 313 12482
spec 32318 32212 32319
subst 32224 32226 32123 32315 32320
+ 29809 31702
+ 2189 32322
+ 29851 31719
+ 11956 32324
= 32325 12439
= 32324 0
+ 306 31676
+ 317 32328
+ 317 32329
+ 307 32330
+ 312 32331
+ 70 32332
+ 70 32333
+ 313 32334
+ 2189 32335
+ 412 31732
+ 486 32337
+ 486 32338
+ 306 32339
+ 307 32340
+ 490 32341
+ 490 32342
+ 312 32343
+ 11956 32344
= 32345 0
+ 2189 32334
+ 313 32347
+ 11956 32343
+ 312 32349
= 32350 31754
= 32349 0
+ 2189 32333
+ 70 32353
+ 11956 32342
+ 490 32355
= 32356 31761
= 32355 0
+ 2189 32332
+ 70 32359
+ 11956 32341
+ 490 32361
= 32362 31761
= 32361 0
+ 2189 32331
+ 312 32365
+ 11956 32340
+ 307 32367
= 32368 31774
= 32367 0
+ 2189 32330
+ 307 32371
+ 11956 32339
+ 306 32373
= 32374 28339
= 32373 0
+ 2189 32329
+ 317 32377
+ 11956 32338
+ 486 32379
= 32380 17206
= 32379 0
+ 2189 32328
+ 317 32383
+ 11956 32337
+ 486 32385
= 32386 17206
spec 32268 31676 32269
refl 32384
law 32389
subst 32387 32383 32206 32388 32390
spec 29908 32328 29909
subst 32382 32384 32207 32391 32392
refl 32378
law 32394
subst 32381 32377 32207 32393 32395
spec 29908 32329 29909
subst 32376 32378 32208 32396 32397
refl 32372
law 32399
subst 32375 32371 32208 32398 32400
spec 32286 32330 32287
subst 32370 32372 32209 32401 32402
refl 32366
law 32404
subst 32369 32365 32209 32403 32405
spec 32295 32331 32296
subst 32364 32366 32210 32406 32407
refl 32360
law 32409
subst 32363 32359 32210 32408 32410
spec 32304 32332 32305
subst 32358 32360 32211 32411 32412
refl 32354
law 32414
subst 32357 32353 32211 32413 32415
spec 32304 32333 32305
subst 32352 32354 32212 32416 32417
refl 32348
law 32419
subst 32351 32347 32212 32418 32420
spec 32318 32334 32319
subst 32346 32348 32213 32421 32422
+ 29808 31702
+ 2189 32424
+ 29850 31719
+ 11956 32426
= 32427 12439
= 32426 0
+ 412 31674
+ 306 32430
+ 317 32431
+ 317 32432
+ 307 32433
+ 312 32434
+ 70 32435
+ 70 32436
+ 313 32437
+ 420 32438
+ 411 31730
+ 412 32440
+ 486 32441
+ 486 32442
+ 306 32443
+ 307 32444
+ 490 32445
+ 490 32446
+ 312 32447
+ 2697 32448
= 32449 0
+ 420 32437
+ 313 32451
+ 2697 32447
+ 312 32453
= 32454 31754
= 32453 0
+ 420 32436
+ 70 32457
+ 2697 32446
+ 490 32459
= 32460 31761
= 32459 0
+ 420 32435
+ 70 32463
+ 2697 32445
+ 490 32465
= 32466 31761
= 32465 0
+ 420 32434
+ 312 32469
+ 2697 32444
+ 307 32471
= 32472 31774
= 32471 0
+ 420 32433
+ 307 32475
+ 2697 32443
+ 306 32477
= 32478 28339
= 32477 0
+ 420 32432
+ 317 32481
+ 2697 32442
+ 486 32483
= 32484 17206
= 32483 0
+ 420 32431
+ 317 32487
+ 2697 32441
+ 486 32489
= 32490 17206
= 32489 0
+ 420 32430
+ 306 32493
+ 2697 32440
+ 412 32495
= 32496 28343
spec 30952 31674 30953
refl 32494
law 32499
subst 32497 32493 31676 32498 32500
spec 30960 32430 30961
subst 32492 32494 32328 32501 32502
refl 32488
law 32504
subst 32491 32487 32328 32503 32505
spec 29976 32431 29977
subst 32486 32488 32329 32506 32507
refl 32482
law 32509
subst 32485 32481 32329 32508 32510
spec 29976 32432 29977
subst 32480 32482 32330 32511 32512
refl 32476
law 32514
subst 32479 32475 32330 32513 32515
+ 2697 28339
+ 306 12251
= 32517 32518
spec 29958 307 29959
spec 32519 32433 32520
subst 32474 32476 32331 32516 32521
refl 32470
law 32523
subst 32473 32469 32331 32522 32524
+ 2697 31774
+ 307 12251
= 32526 32527
spec 29958 312 29959
spec 32528 32434 32529
subst 32468 32470 32332 32525 32530
refl 32464
law 32532
subst 32467 32463 32332 32531 32533
+ 2697 31761
+ 490 12251
= 32535 32536
spec 29958 70 29959
spec 32537 32435 32538
subst 32462 32464 32333 32534 32539
refl 32458
law 32541
subst 32461 32457 32333 32540 32542
spec 32537 32436 32538
subst 32456 32458 32334 32543 32544
refl 32452
law 32546
subst 32455 32451 32334 32545 32547
+ 2697 31754
+ 312 12251
= 32549 32550
spec 29958 313 29959
spec 32551 32437 32552
subst 32450 32452 32335 32548 32553
+ 29807 31702
+ 420 32555
+ 29849 31719
+ 2697 32557
= 32558 12251
= 32557 0
+ 412 31673
+ 306 32561
+ 317 32562
+ 317 32563
+ 307 32564
+ 312 32565
+ 70 32566
+ 70 32567
+ 313 32568
+ 420 32569
+ 411 31729
+ 412 32571
+ 486 32572
+ 486 32573
+ 306 32574
+ 307 32575
+ 490 32576
+ 490 32577
+ 312 32578
+ 2697 32579
= 32580 0
+ 420 32568
+ 313 32582
+ 2697 32578
+ 312 32584
= 32585 31754
= 32584 0
+ 420 32567
+ 70 32588
+ 2697 32577
+ 490 32590
= 32591 31761
= 32590 0
+ 420 32566
+ 70 32594
+ 2697 32576
+ 490 32596
= 32597 31761
= 32596 0
+ 420 32565
+ 312 32600
+ 2697 32575
+ 307 32602
= 32603 31774
= 32602 0
+ 420 32564
+ 307 32606
+ 2697 32574
+ 306 32608
= 32609 28339
= 32608 0
+ 420 32563
+ 317 32612
+ 2697 32573
+ 486 32614
= 32615 17206
= 32614 0
+ 420 32562
+ 317 32618
+ 2697 32572
+ 486 32620
= 32621 17206
= 32620 0
+ 420 32561
+ 306 32624
+ 2697 32571
+ 412 32626
= 32627 28343
spec 30952 31673 30953
refl 32625
law 32630
subst 32628 32624 32430 32629 32631
spec 30960 32561 30961
subst 32623 32625 32431 32632 32633
refl 32619
law 32635
subst 32622 32618 32431 32634 32636
spec 29976 32562 29977
subst 32617 32619 32432 32637 32638
refl 32613
law 32640
subst 32616 32612 32432 32639 32641
spec 29976 32563 29977
subst 32611 32613 32433 32642 32643
refl 32607
law 32645
subst 32610 32606 32433 32644 32646
spec 32519 32564 32520
subst 32605 32607 32434 32647 32648
refl 32601
law 32650
subst 32604 32600 32434 32649 32651
spec 32528 32565 32529
subst 32599 32601 32435 32652 32653
refl 32595
law 32655
subst 32598 32594 32435 32654 32656
spec 32537 32566 32538
subst 32593 32595 32436 32657 32658
refl 32589
law 32660
subst 32592 32588 32436 32659 32661
spec 32537 32567 32538
subst 32587 32589 32437 32662 32663
refl 32583
law 32665
subst 32586 32582 32437 32664 32666
spec 32551 32568 32552
subst 32581 32583 32438 32667 32668
+ 28712 31702
+ 420 32670
+ 29824 31719
+ 2697 32672
= 32673 12251
= 32672 0
+ 412 31672
+ 306 32676
+ 317 32677
+ 317 32678
+ 307 32679
+ 312 32680
+ 70 32681
+ 70 32682
+ 313 32683
+ 420 32684
+ 411 31728
+ 412 32686
+ 486 32687
+ 486 32688
+ 306 32689
+ 307 32690
+ 490 32691
+ 490 32692
+ 312 32693
+ 2697 32694
= 32695 0
+ 420 32683
+ 313 32697
+ 2697 32693
+ 312 32699
= 32700 31754
= 32699 0
+ 420 32682
+ 70 32703
+ 2697 32692
+ 490 32705
= 32706 31761
= 32705 0
+ 420 32681
+ 70 32709
+ 2697 32691
+ 490 32711
= 32712 31761
= 32711 0
+ 420 32680
+ 312 32715
+ 2697 32690
+ 307 32717
= 32718 31774
= 32717 0
+ 420 32679
+ 307 32721
+ 2697 32689
+ 306 32723
= 32724 28339
= 32723 0
+ 420 32678
+ 317 32727
+ 2697 32688
+ 486 32729
= 32730 17206
= 32729 0
+ 420 32677
+ 317 32733
+ 2697 32687
+ 486 32735
= 32736 17206
= 32735 0
+ 420 32676
+ 306 32739
+ 2697 32686
+ 412 32741
= 32742 28343
spec 30952 31672 30953
refl 32740
law 32745
subst 32743 32739 32561 32744 32746
spec 30960 32676 30961
subst 32738 32740 32562 32747 32748
refl 32734
law 32750
subst 32737 32733 32562 32749 32751
spec 29976 32677 29977
subst 32732 32734 32563 32752 32753
refl 32728
law 32755
subst 32731 32727 32563 32754 32756
spec 29976 32678 29977
subst 32726 32728 32564 32757 32758
refl 32722
law 32760
subst 32725 32721 32564 32759 32761
spec 32519 32679 32520
subst 32720 32722 32565 32762 32763
refl 32716
law 32765
subst 32719 32715 32565 32764 32766
spec 32528 32680 32529
subst 32714 32716 32566 32767 32768
refl 32710
law 32770
subst 32713 32709 32566 32769 32771
spec 32537 32681 32538
subst 32708 32710 32567 32772 32773
refl 32704
law 32775
subst 32707 32703 32567 32774 32776
spec 32537 32682 32538
subst 32702 32704 32568 32777 32778
refl 32698
law 32780
subst 32701 32697 32568 32779 32781
spec 32551 32683 32552
subst 32696 32698 32569 32782 32783
+ 420 31702
+ 420 32785
+ 2697 31719
+ 2697 32787
= 32788 12251
= 32787 0
+ 420 31701
+ 313 32791
+ 2697 31718
+ 312 32793
= 32794 31754
= 32793 0
+ 420 31700
+ 70 32797
+ 2697 31717
+ 490 32799
= 32800 31761
= 32799 0
+ 420 31699
+ 70 32803
+ 2697 31716
+ 490 32805
= 32806 31761
= 32805 0
+ 420 31698
+ 312 32809
+ 2697 31715
+ 307 32811
= 32812 31774
= 32811 0
+ 420 31697
+ 307 32815
+ 2697 31714
+ 306 32817
= 32818 28339
= 32817 0
+ 420 31696
+ 317 32821
+ 2697 31713
+ 486 32823
= 32824 17206
= 32823 0
+ 420 31695
+ 317 32827
+ 2697 31712
+ 486 32829
= 32830 17206
= 32829 0
+ 420 31694
+ 306 32833
+ 2697 31711
+ 412 32835
= 32836 28343
spec 30952 31671 30953
refl 32834
law 32839
subst 32837 32833 32676 32838 32840
spec 30960 31694 30961
subst 32832 32834 32677 32841 32842
refl 32828
law 32844
subst 32831 32827 32677 32843 32845
spec 29976 31695 29977
subst 32826 32828 32678 32846 32847
refl 32822
law 32849
subst 32825 32821 32678 32848 32850
spec 29976 31696 29977
subst 32820 32822 32679 32851 32852
refl 32816
law 32854
subst 32819 32815 32679 32853 32855
spec 32519 31697 32520
subst 32814 32816 32680 32856 32857
refl 32810
law 32859
subst 32813 32809 32680 32858 32860
spec 32528 31698 32529
subst 32808 32810 32681 32861 32862
refl 32804
law 32864
subst 32807 32803 32681 32863 32865
spec 32537 31699 32538
subst 32802 32804 32682 32866 32867
refl 32798
law 32869
subst 32801 32797 32682 32868 32870
spec 32537 31700 32538
subst 32796 32798 32683 32871 32872
refl 32792
law 32874
subst 32795 32791 32683 32873 32875
spec 32551 31701 32552
subst 32790 32792 32684 32876 32877
refl 32786
law 32879
subst 32789 32785 32684 32878 32880
spec 30029 31702 30035
subst 32675 32786 32685 32881 32882
subst 32675 32685 32569 32784 32883
refl 32671
law 32885
subst 32674 32670 32569 32884 32886
+ 29849 0
+ 2697 30027
= 32888 32889
spec 30033 28712 30034
spec 32890 31702 32891
subst 32560 32671 32570 32887 32892
subst 32560 32570 32438 32669 32893
refl 32556
law 32895
subst 32559 32555 32438 32894 32896
+ 29850 0
+ 2697 32888
= 32898 32899
spec 30033 29807 30034
spec 32900 31702 32901
subst 32429 32556 32439 32897 32902
subst 32429 32439 32335 32554 32903
refl 32425
law 32905
subst 32428 32424 32335 32904 32906
+ 29851 0
+ 11956 32898
= 32908 32909
spec 30048 29808 30049
spec 32910 31702 32911
subst 32327 32425 32336 32907 32912
subst 32327 32336 32213 32423 32913
refl 32323
law 32915
subst 32326 32322 32213 32914 32916
+ 29852 0
+ 11956 32908
= 32918 32919
spec 30048 29809 30049
spec 32920 31702 32921
subst 32205 32323 32214 32917 32922
subst 32205 32214 32123 32321 32923
refl 32201
law 32925
subst 32204 32200 32123 32924 32926
+ 29853 0
+ 2189 32918
= 32928 32929
spec 12495 29810 12496
spec 32930 31702 32931
subst 32116 32201 32124 32927 32932
subst 32116 32124 32018 32199 32933
refl 32112
law 32935
subst 32115 32111 32018 32934 32936
+ 31704 0
+ 2189 32928
= 32938 32939
spec 12495 29811 12496
spec 32940 31702 32941
subst 32011 32112 32019 32937 32942
subst 32011 32019 31953 32110 32943
refl 32007
law 32945
subst 32010 32006 31953 32944 32946
+ 31705 0
+ 486 32938
= 32948 32949
spec 30074 29812 30075
spec 32950 31702 32951
subst 31948 32007 31954 32947 32952
subst 31948 31954 31890 32005 32953
refl 31944
law 32955
subst 31947 31943 31890 32954 32956
+ 31706 0
+ 486 32948
= 32958 32959
spec 30074 29813 30075
spec 32960 31702 32961
subst 31885 31944 31891 32957 32962
subst 31885 31891 31827 31942 32963
refl 31881
law 32965
subst 31884 31880 31827 32964 32966
+ 31707 0
+ 486 32958
= 32968 32969
spec 30074 29814 30075
spec 32970 31702 32971
subst 31822 31881 31828 32967 32972
subst 31822 31828 31726 31879 32973
refl 31818
law 32975
subst 31821 31817 31726 32974 32976
+ 31708 0
+ 486 32968
= 32978 32979
spec 30074 29815 30075
spec 32980 31702 32981
subst 31721 31818 31727 32977 32982
subst 31721 31727 31692 31816 32983
+ 29816 432
+ 31708 30804
= 32986 32978
= 30804 0
+ 70 312
+ 70 32989
+ 313 32990
+ 31698 32991
+ 490 307
+ 490 32993
+ 312 32994
+ 31715 32995
= 32996 0
+ 312 31697
+ 70 32998
+ 70 32999
+ 313 33000
+ 307 33001
+ 307 31714
+ 490 33003
+ 490 33004
+ 312 33005
+ 306 33006
= 33007 0
+ 307 33000
+ 313 33009
+ 306 33005
+ 312 33011
= 33012 31754
= 33011 0
+ 307 32999
+ 70 33015
+ 306 33004
+ 490 33017
= 33018 31761
= 33017 0
+ 307 32998
+ 70 33021
+ 306 33003
+ 490 33023
= 33024 31761
+ 306 31774
+ 307 28339
= 33026 33027
spec 28346 312 28347
spec 33028 31697 33029
refl 33022
law 33031
subst 33025 33021 31699 33030 33032
+ 306 31761
+ 490 28339
= 33034 33035
spec 28346 70 28347
spec 33036 32998 33037
subst 33020 33022 31700 33033 33038
refl 33016
law 33040
subst 33019 33015 31700 33039 33041
spec 33036 32999 33037
subst 33014 33016 31701 33042 33043
refl 33010
law 33045
subst 33013 33009 31701 33044 33046
+ 306 31754
+ 312 28339
= 33048 33049
spec 28346 313 28347
spec 33050 33000 33051
subst 33008 33010 31702 33047 33052
+ 31697 32991
+ 307 33054
+ 31714 32995
+ 306 33056
= 33057 28339
= 33056 0
+ 312 31696
+ 70 33060
+ 70 33061
+ 313 33062
+ 317 33063
+ 307 31713
+ 490 33065
+ 490 33066
+ 312 33067
+ 486 33068
= 33069 0
+ 317 33062
+ 313 33071
+ 486 33067
+ 312 33073
= 33074 31754
= 33073 0
+ 317 33061
+ 70 33077
+ 486 33066
+ 490 33079
= 33080 31761
= 33079 0
+ 317 33060
+ 70 33083
+ 486 33065
+ 490 33085
= 33086 31761
spec 31790 31696 31791
refl 33084
law 33089
subst 33087 33083 32998 33088 33090
spec 31799 33060 31800
subst 33082 33084 32999 33091 33092
refl 33078
law 33094
subst 33081 33077 32999 33093 33095
spec 31799 33061 31800
subst 33076 33078 33000 33096 33097
refl 33072
law 33099
subst 33075 33071 33000 33098 33100
spec 31813 33062 31814
subst 33070 33072 33001 33101 33102
+ 31696 32991
+ 317 33104
+ 31713 32995
+ 486 33106
= 33107 17206
= 33106 0
+ 312 31695
+ 70 33110
+ 70 33111
+ 313 33112
+ 317 33113
+ 307 31712
+ 490 33115
+ 490 33116
+ 312 33117
+ 486 33118
= 33119 0
+ 317 33112
+ 313 33121
+ 486 33117
+ 312 33123
= 33124 31754
= 33123 0
+ 317 33111
+ 70 33127
+ 486 33116
+ 490 33129
= 33130 31761
= 33129 0
+ 317 33110
+ 70 33133
+ 486 33115
+ 490 33135
= 33136 31761
spec 31790 31695 31791
refl 33134
law 33139
subst 33137 33133 33060 33138 33140
spec 31799 33110 31800
subst 33132 33134 33061 33141 33142
refl 33128
law 33144
subst 33131 33127 33061 33143 33145
spec 31799 33111 31800
subst 33126 33128 33062 33146 33147
refl 33122
law 33149
subst 33125 33121 33062 33148 33150
spec 31813 33112 31814
subst 33120 33122 33063 33151 33152
+ 31695 32991
+ 317 33154
+ 31712 32995
+ 486 33156
= 33157 17206
= 33156 0
+ 312 31694
+ 70 33160
+ 70 33161
+ 313 33162
+ 306 33163
+ 307 31711
+ 490 33165
+ 490 33166
+ 312 33167
+ 412 33168
= 33169 0
+ 306 33162
+ 313 33171
+ 412 33167
+ 312 33173
= 33174 31754
= 33173 0
+ 306 33161
+ 70 33177
+ 412 33166
+ 490 33179
= 33180 31761
= 33179 0
+ 306 33160
+ 70 33183
+ 412 33165
+ 490 33185
= 33186 31761
+ 412 31774
+ 307 28343
= 33188 33189
spec 28396 312 28397
spec 33190 31694 33191
refl 33184
law 33193
subst 33187 33183 33110 33192 33194
+ 412 31761
+ 490 28343
= 33196 33197
spec 28396 70 28397
spec 33198 33160 33199
subst 33182 33184 33111 33195 33200
refl 33178
law 33202
subst 33181 33177 33111 33201 33203
spec 33198 33161 33199
subst 33176 33178 33112 33204 33205
refl 33172
law 33207
subst 33175 33171 33112 33206 33208
+ 412 31754
+ 312 28343
= 33210 33211
spec 28396 313 28397
spec 33212 33162 33213
subst 33170 33172 33113 33209 33214
+ 31694 32991
+ 306 33216
+ 31711 32995
+ 412 33218
= 33219 28343
= 33218 0
+ 312 31671
+ 70 33222
+ 70 33223
+ 313 33224
+ 412 33225
+ 307 31710
+ 490 33227
+ 490 33228
+ 312 33229
+ 411 33230
= 33231 0
+ 412 33224
+ 313 33233
+ 411 33229
+ 312 33235
= 33236 31754
= 33235 0
+ 412 33223
+ 70 33239
+ 411 33228
+ 490 33241
= 33242 31761
= 33241 0
+ 412 33222
+ 70 33245
+ 411 33227
+ 490 33247
= 33248 31761
+ 411 31774
+ 307 28393
= 33250 33251
spec 28446 312 28447
spec 33252 31671 33253
refl 33246
law 33255
subst 33249 33245 33160 33254 33256
+ 411 31761
+ 490 28393
= 33258 33259
spec 28446 70 28447
spec 33260 33222 33261
subst 33244 33246 33161 33257 33262
refl 33240
law 33264
subst 33243 33239 33161 33263 33265
spec 33260 33223 33261
subst 33238 33240 33162 33266 33267
refl 33234
law 33269
subst 33237 33233 33162 33268 33270
+ 411 31754
+ 312 28393
= 33272 33273
spec 28446 313 28447
spec 33274 33224 33275
subst 33232 33234 33163 33271 33276
+ 31671 32991
+ 412 33278
+ 31710 32995
+ 411 33280
= 33281 28393
= 33280 0
+ 312 31670
+ 70 33284
+ 70 33285
+ 313 33286
+ 420 33287
+ 307 31709
+ 490 33289
+ 490 33290
+ 312 33291
+ 2697 33292
= 33293 0
+ 420 33286
+ 313 33295
+ 2697 33291
+ 312 33297
= 33298 31754
= 33297 0
+ 420 33285
+ 70 33301
+ 2697 33290
+ 490 33303
= 33304 31761
= 33303 0
+ 420 33284
+ 70 33307
+ 2697 33289
+ 490 33309
= 33310 31761
spec 32528 31670 32529
refl 33308
law 33313
subst 33311 33307 33222 33312 33314
spec 32537 33284 32538
subst 33306 33308 33223 33315 33316
refl 33302
law 33318
subst 33305 33301 33223 33317 33319
spec 32537 33285 32538
subst 33300 33302 33224 33320 33321
refl 33296
law 33323
subst 33299 33295 33224 33322 33324
spec 32551 33286 32552
subst 33294 33296 33225 33325 33326
+ 31670 32991
+ 420 33328
+ 31709 32995
+ 2697 33330
= 33331 12251
= 33330 0
+ 312 411
+ 70 33334
+ 70 33335
+ 313 33336
+ 420 33337
+ 307 510
+ 490 33339
+ 490 33340
+ 312 33341
+ 2697 33342
= 33343 0
+ 420 33336
+ 313 33345
+ 2697 33341
+ 312 33347
= 33348 31754
= 33347 0
+ 420 33335
+ 70 33351
+ 2697 33340
+ 490 33353
= 33354 31761
= 33353 0
+ 420 33334
+ 70 33357
+ 2697 33339
+ 490 33359
= 33360 31761
spec 32528 411 32529
refl 33358
law 33363
subst 33361 33357 33284 33362 33364
spec 32537 33334 32538
subst 33356 33358 33285 33365 33366
refl 33352
law 33368
subst 33355 33351 33285 33367 33369
spec 32537 33335 32538
subst 33350 33352 33286 33370 33371
refl 33346
law 33373
subst 33349 33345 33286 33372 33374
spec 32551 33336 32552
subst 33344 33346 33287 33375 33376
+ 411 32991
+ 420 33378
+ 510 32995
+ 2697 33380
= 33381 12251
= 33380 0
+ 411 32990
+ 313 33384
+ 510 32994
+ 312 33386
= 33387 31754
= 33386 0
+ 411 32989
+ 70 33390
+ 510 32993
+ 490 33392
= 33393 31761
= 33392 0
+ 411 312
+ 70 33396
+ 490 31180
= 33398 31761
spec 28484 312 28485
refl 33397
law 33401
subst 33399 33396 33334 33400 33402
+ 510 31761
+ 490 28443
= 33404 33405
spec 28474 70 28475
spec 33406 312 33407
subst 33395 33397 33335 33403 33408
refl 33391
law 33410
subst 33394 33390 33335 33409 33411
spec 33406 32989 33407
subst 33389 33391 33336 33412 33413
refl 33385
law 33415
subst 33388 33384 33336 33414 33416
+ 510 31754
+ 312 28443
= 33418 33419
spec 28474 313 28475
spec 33420 32990 33421
subst 33383 33385 33337 33417 33422
refl 33379
law 33424
subst 33382 33378 33337 33423 33425
+ 31709 0
= 33427 31065
spec 30033 411 30034
spec 33428 32991 33429
subst 33333 33379 33338 33426 33430
subst 33333 33338 33287 33377 33431
refl 33329
law 33433
subst 33332 33328 33287 33432 33434
+ 31710 0
+ 2697 33427
= 33436 33437
spec 30033 31670 30034
spec 33438 32991 33439
subst 33283 33329 33288 33435 33440
subst 33283 33288 33225 33327 33441
refl 33279
law 33443
subst 33282 33278 33225 33442 33444
+ 31711 0
+ 411 33436
= 33446 33447
spec 28511 31671 28512
spec 33448 32991 33449
subst 33221 33279 33226 33445 33450
subst 33221 33226 33163 33277 33451
refl 33217
law 33453
subst 33220 33216 33163 33452 33454
+ 31712 0
+ 412 33446
= 33456 33457
spec 28561 31694 28562
spec 33458 32991 33459
subst 33159 33217 33164 33455 33460
subst 33159 33164 33113 33215 33461
refl 33155
law 33463
subst 33158 33154 33113 33462 33464
+ 31713 0
+ 486 33456
= 33466 33467
spec 30074 31695 30075
spec 33468 32991 33469
subst 33109 33155 33114 33465 33470
subst 33109 33114 33063 33153 33471
refl 33105
law 33473
subst 33108 33104 33063 33472 33474
+ 31714 0
+ 486 33466
= 33476 33477
spec 30074 31696 30075
spec 33478 32991 33479
subst 33059 33105 33064 33475 33480
subst 33059 33064 33001 33103 33481
refl 33055
law 33483
subst 33058 33054 33001 33482 33484
+ 31715 0
+ 306 33476
= 33486 33487
spec 28606 31697 28607
spec 33488 32991 33489
subst 32997 33055 33002 33485 33490
subst 32997 33002 31702 33053 33491
+ 31698 365
+ 31715 336
= 33494 33486
= 336 0
* 16 16
* 2232 2232
= 33498 0
+ 313 70
+ 33500 32989
+ 312 490
+ 33502 0
+ 312 31761
= 33503 33504
+ 307 8
+ 33506 0
+ 307 11
= 33507 33508
all 33509
spec 26 313 2377
spec 33510 70 33511
spec 33505 32989 33512
* 0 16
* 8 16
+ 33514 33515
* 8 2232
* 20 2232
+ 33517 33518
= 33519 0
+ 33500 33515
+ 33502 33518
= 33522 33503
= 33518 0
+ 65 312
+ 75 307
+ 0 307
= 33526 33527
refl 33525
law 33529
subst 33528 65 70 23442 33530
* 128 11
+ 164 309
= 33532 33533
all 33534
spec 80 8 2377
spec 33535 0 33536
spec 78 8 33537
subst 33524 33525 32989 33531 33538
refl 33521
law 33540
subst 33523 33515 32989 33539 33541
+ 0 33518
= 33519 33543
* 8 11
+ 312 65
= 33545 33546
spec 80 0 2377
spec 79 0 33548
spec 33547 8 33549
refl 33516
law 33551
subst 33544 33514 33500 33550 33552
subst 33520 33521 33501 33542 33553
* 2232 0
+ 65 76
= 33555 33556
spec 86 0 2377
spec 85 8 33558
spec 33557 16 33559
subst 33499 33516 33501 33554 33560
subst 33499 33501 32991 33513 33561
* 16 11
* 2232 21
= 33564 33555
refl 33563
law 33566
subst 33565 11 16 11176 33567
* 0 21
= 336 33569
refl 365
law 33571
subst 33570 11 16 11176 33572
subst 33496 33563 33497 33568 33573
subst 33496 33497 32991 33562 33574
refl 33493
law 33576
subst 33495 365 32991 33575 33577
+ 0 336
= 30804 33579
= 30803 0
+ 317 306
+ 317 33582
+ 307 33583
+ 31694 33584
+ 486 412
+ 486 33586
+ 306 33587
+ 31711 33588
= 33589 0
+ 306 31671
+ 317 33591
+ 317 33592
+ 307 33593
+ 412 33594
+ 412 31710
+ 486 33596
+ 486 33597
+ 306 33598
+ 411 33599
= 33600 0
+ 412 33593
+ 307 33602
+ 411 33598
+ 306 33604
= 33605 28339
= 33604 0
+ 412 33592
+ 317 33608
+ 411 33597
+ 486 33610
= 33611 17206
= 33610 0
+ 412 33591
+ 317 33614
+ 411 33596
+ 486 33616
= 33617 17206
spec 29109 31671 29110
refl 33615
law 33620
subst 33618 33614 31695 33619 33621
+ 411 17206
+ 486 28393
= 33623 33624
spec 28446 317 28447
spec 33625 33591 33626
subst 33613 33615 31696 33622 33627
refl 33609
law 33629
subst 33612 33608 31696 33628 33630
spec 33625 33592 33626
subst 33607 33609 31697 33631 33632
refl 33603
law 33634
subst 33606 33602 31697 33633 33635
spec 29117 33593 29118
subst 33601 33603 31698 33636 33637
+ 31671 33584
+ 412 33639
+ 31710 33588
+ 411 33641
= 33642 28393
= 33641 0
+ 306 31670
+ 317 33645
+ 317 33646
+ 307 33647
+ 420 33648
+ 412 31709
+ 486 33650
+ 486 33651
+ 306 33652
+ 2697 33653
= 33654 0
+ 420 33647
+ 307 33656
+ 2697 33652
+ 306 33658
= 33659 28339
= 33658 0
+ 420 33646
+ 317 33662
+ 2697 33651
+ 486 33664
= 33665 17206
= 33664 0
+ 420 33645
+ 317 33668
+ 2697 33650
+ 486 33670
= 33671 17206
spec 30960 31670 30961
refl 33669
law 33674
subst 33672 33668 33591 33673 33675
spec 29976 33645 29977
subst 33667 33669 33592 33676 33677
refl 33663
law 33679
subst 33666 33662 33592 33678 33680
spec 29976 33646 29977
subst 33661 33663 33593 33681 33682
refl 33657
law 33684
subst 33660 33656 33593 33683 33685
spec 32519 33647 32520
subst 33655 33657 33594 33686 33687
+ 31670 33584
+ 420 33689
+ 31709 33588
+ 2697 33691
= 33692 12251
= 33691 0
+ 317 29095
+ 317 33695
+ 307 33696
+ 420 33697
+ 486 29098
+ 486 33699
+ 306 33700
+ 2697 33701
= 33702 0
+ 420 33696
+ 307 33704
+ 2697 33700
+ 306 33706
= 33707 28339
= 33706 0
+ 420 33695
+ 317 33710
+ 2697 33699
+ 486 33712
= 33713 17206
= 33712 0
+ 420 29095
+ 317 33716
+ 2697 29098
+ 486 33718
= 33719 17206
spec 30960 411 30961
refl 33717
law 33722
subst 33720 33716 33645 33721 33723
spec 29976 29095 29977
subst 33715 33717 33646 33724 33725
refl 33711
law 33727
subst 33714 33710 33646 33726 33728
spec 29976 33695 29977
subst 33709 33711 33647 33729 33730
refl 33705
law 33732
subst 33708 33704 33647 33731 33733
spec 32519 33696 32520
subst 33703 33705 33648 33734 33735
+ 411 33584
+ 420 33737
+ 510 33588
+ 2697 33739
= 33740 12251
= 33739 0
+ 411 33583
+ 307 33743
+ 510 33587
+ 306 33745
= 33746 28339
= 33745 0
+ 411 33582
+ 317 33749
+ 510 33586
+ 486 33751
= 33752 17206
= 33751 0
+ 317 2406
+ 486 29128
= 33756 17206
refl 33755
law 33758
subst 33757 2406 29095 29131 33759
+ 510 17206
+ 486 28443
= 33761 33762
spec 28474 317 28475
spec 33763 306 33764
subst 33754 33755 33695 33760 33765
refl 33750
law 33767
subst 33753 33749 33695 33766 33768
spec 33763 33582 33764
subst 33748 33750 33696 33769 33770
refl 33744
law 33772
subst 33747 33743 33696 33771 33773
spec 29137 33583 29138
subst 33742 33744 33697 33774 33775
refl 33738
law 33777
subst 33741 33737 33697 33776 33778
spec 33428 33584 33429
subst 33694 33738 33698 33779 33780
subst 33694 33698 33648 33736 33781
refl 33690
law 33783
subst 33693 33689 33648 33782 33784
spec 33438 33584 33439
subst 33644 33690 33649 33785 33786
subst 33644 33649 33594 33688 33787
refl 33640
law 33789
subst 33643 33639 33594 33788 33790
spec 33448 33584 33449
subst 33590 33640 33595 33791 33792
subst 33590 33595 31698 33638 33793
+ 31694 430
+ 31711 30802
= 33796 33446
= 30802 0
* 1204 1204
* 25295 25295
= 33800 0
+ 307 317
+ 33802 33582
+ 306 486
+ 33804 0
= 33805 31777
spec 28606 317 28607
spec 33806 33582 33807
* 20 1204
* 128 1204
+ 33809 33810
* 128 25295
* 143 25295
+ 33812 33813
= 33814 0
+ 33802 33810
+ 33804 33813
= 33817 33805
= 33813 0
+ 259 306
+ 414 412
= 33821 29174
refl 33820
law 33823
subst 33822 259 317 17949 33824
* 143 129
+ 414 372
= 33826 33827
* 268 11
+ 371 376
= 33829 33830
all 33831
spec 80 128 2377
spec 33832 20 33833
spec 33828 128 33834
subst 33819 33820 33582 33825 33835
refl 33816
law 33837
subst 33818 33810 33582 33836 33838
+ 0 33813
= 33814 33840
* 128 129
+ 306 309
= 33842 33843
* 143 11
+ 375 372
= 33845 33846
all 33847
spec 80 20 2377
spec 33848 20 33849
spec 33844 128 33850
refl 33811
law 33852
subst 33841 33809 33802 33851 33853
subst 33815 33816 33803 33839 33854
* 25295 0
+ 309 372
= 33856 33857
* 270 0
+ 372 65
= 33859 33860
all 33861
spec 86 20 2377
spec 33862 128 33863
spec 33858 1204 33864
subst 33801 33811 33803 33855 33865
subst 33801 33803 33584 33808 33866
* 1204 429
* 25295 295
= 33869 33856
refl 33868
law 33871
subst 33870 429 1204 11049 33872
* 0 295
= 30802 33874
refl 430
law 33876
subst 33875 429 1204 11049 33877
subst 33798 33868 33799 33873 33878
subst 33798 33799 33584 33867 33879
refl 33795
law 33881
subst 33797 430 33584 33880 33882
+ 0 30802
= 30803 33884
= 30801 0
* 23682 23682
* 24111 24111
= 33888 0
+ 412 420
+ 33890 31670
+ 411 2697
+ 33892 0
= 33893 30951
spec 28511 420 28512
spec 33894 31670 33895
* 143 23682
* 268 23682
+ 33897 33898
* 268 24111
* 265 24111
+ 33900 33901
= 33902 0
+ 33890 33898
+ 33892 33901
= 33905 33893
= 33901 0
+ 406 411
+ 512 510
= 33909 28483
refl 33908
law 33911
subst 33910 406 420 30408 33912
* 265 269
+ 512 2269
= 33914 33915
spec 16669 143 16670
spec 33916 268 33917
subst 33907 33908 31670 33913 33918
refl 33904
law 33920
subst 33906 33898 31670 33919 33921
+ 0 33901
= 33902 33923
* 268 269
+ 411 376
= 33925 33926
spec 16623 143 16624
spec 33927 268 33928
refl 33899
law 33930
subst 33924 33897 33890 33929 33931
subst 33903 33904 33891 33922 33932
* 24111 0
+ 376 2269
= 33934 33935
spec 19562 268 19563
spec 33936 23682 33937
subst 33889 33899 33891 33933 33938
subst 33889 33891 31694 33896 33939
* 23682 427
* 24111 346
= 33942 33934
refl 33941
law 33944
subst 33943 427 23682 23848 33945
* 0 346
= 30801 33947
refl 428
law 33949
subst 33948 427 23682 23848 33950
subst 33886 33941 33887 33946 33951
subst 33886 33887 31694 33940 33952
refl 431
law 33954
subst 33885 428 31694 33953 33955
subst 33581 33795 33585 33883 33956
subst 33581 33585 31698 33794 33957
refl 432
law 33959
subst 33580 431 31698 33958 33960
subst 32988 33493 32992 33578 33961
subst 32988 32992 31702 33492 33962
refl 32985
law 33964
subst 32987 432 31702 33963 33965
+ 0 30804
= 30805 33967
refl 433
law 33969
subst 33968 426 29816 30431 33970
subst 30905 32985 31703 33966 33971
subst 30905 31703 31692 32984 33972
subst 31693 433 31692 33973 33970
= 31668 33967
= 31667 0
+ 1 29816
spec 6 29816 2377
+ 1 426
+ 1 28228
= 33980 5
refl 33979
law 33982
subst 33981 426 29816 30431 33983
+ 0 28228
= 31667 33985
= 31666 0
* 1 28646
spec 55 28646 2377
= 31666 54
refl 31663
law 33991
subst 33990 418 28646 29257 33992
subst 33987 33988 1 33989 33993
refl 31664
law 33995
subst 33986 31663 1 33994 33996
subst 33976 33979 33977 33984 33997
subst 33976 33977 29816 33978 33998
refl 31665
law 34000
subst 33975 31664 29816 33999 34001
subst 31669 32985 31703 33966 34002
subst 31669 31703 31692 32984 34003
subst 31669 31692 433 33974 34004
+ 413 308
* 294 294
+ 34007 30802
+ 34006 34008
+ 34009 1
+ 421 318
* 295 294
* 294 295
+ 34012 34013
+ 34011 34014
+ 34015 432
= 34010 34016
+ 31657 34015
+ 31664 34009
= 34018 34019
+ 2698 487
* 427 266
* 266 427
+ 34022 34023
+ 34021 34024
+ 31660 34025
+ 2694 480
* 266 266
+ 34028 428
+ 34027 34029
+ 31667 34030
= 34026 34031
+ 34030 0
+ 34025 30804
= 34033 34034
+ 31660 0
= 34036 31668
imp 34035 34037
imp 34032 34038
* 1 525
+ 28238 34040
+ 520 421
* 346 345
* 345 346
+ 34043 34044
+ 34042 34045
+ 34041 34046
* 1 516
+ 34048 28241
+ 511 413
* 345 345
+ 34051 30801
+ 34050 34052
+ 34049 34053
= 34047 34054
+ 34053 0
+ 34046 8
= 34056 34057
+ 34041 0
+ 34049 8
= 34059 34060
imp 34058 34061
imp 34055 34062
all 34063
* 1 27341
+ 28257 34065
+ 34066 20
* 1 27337
+ 34068 30766
+ 2629 2694
* 1945 1945
+ 34071 30815
+ 34070 34072
+ 34069 34073
= 34067 34074
+ 34073 0
= 34076 21
+ 34066 0
+ 34069 8
= 34078 34079
imp 34077 34080
imp 34075 34081
all 34082
all 34083
* 305 27406
* 1 27410
+ 34085 34086
+ 34087 20
* 1 27406
+ 34089 30879
+ 34090 128
= 34088 34091
+ 34087 0
+ 34090 8
= 34093 34094
imp 247 34095
imp 34092 34096
all 34097
all 34098
all 34099
* 305 27433
* 1 27438
+ 34101 34102
+ 34103 20
= 34104 295
+ 34103 0
= 34106 270
imp 247 34107
imp 34105 34108
all 34109
all 34110
all 34111
all 34112
spec 303 31657 2377
spec 34113 31664 34114
spec 34100 34009 34115
spec 34084 34015 34116
spec 34064 432 34117
spec 34039 1 34118
+ 406 2269
+ 2694 34120
+ 412 313
+ 34121 34122
* 305 34123
+ 522 376
+ 2698 34125
+ 1916 372
+ 34126 34127
* 1 34128
+ 34124 34129
+ 2698 34127
* 427 13301
* 13301 427
+ 34132 34133
+ 34131 34134
+ 34130 34135
* 1 34123
* 305 34128
+ 34137 34138
+ 2694 34122
* 13301 13301
+ 34141 428
+ 34140 34142
+ 34139 34143
= 34136 34144
+ 511 2279
+ 34146 314
* 305 34147
+ 520 2270
+ 34149 321
* 1 34150
+ 34148 34151
+ 520 321
* 9351 13307
* 13307 9351
+ 34154 34155
+ 34153 34156
+ 34152 34157
* 1 34147
* 305 34150
+ 34159 34160
+ 511 314
* 13307 13307
* 9351 9351
+ 34163 34164
+ 34162 34165
+ 34161 34166
= 34158 34167
all 34168
+ 2628 307
+ 75 1821
+ 34170 34171
+ 34172 314
* 305 34173
+ 2060 1819
+ 11951 76
+ 34175 34176
+ 34177 321
* 1 34178
+ 34174 34179
+ 34175 321
* 21 1990
* 1990 21
+ 34182 34183
+ 34181 34184
+ 34180 34185
* 1 34173
* 305 34178
+ 34187 34188
+ 34170 314
* 1990 1990
+ 34191 336
+ 34190 34192
+ 34189 34193
= 34186 34194
all 34195
all 34196
spec 343 268 2377
spec 34197 143 34198
spec 34169 128 34199
spec 34145 20 34200
mp 34020 34119 34201
+ 432 1
+ 9809 432
= 34203 34204
+ 34009 9809
= 34206 34016
+ 34030 9809
= 34208 34034
+ 30804 0
+ 9809 30804
= 34210 34211
imp 34212 34035
imp 34209 34213
+ 34053 9809
+ 34046 30817
= 34215 34216
+ 30817 0
+ 9809 8
= 34218 34219
imp 34220 34058
imp 34217 34221
all 34222
+ 34073 20
+ 2634 2698
* 2336 1945
* 1945 2336
+ 34226 34227
+ 34225 34228
+ 31188 30801
+ 34230 30802
+ 34229 34231
= 34224 34232
+ 34231 0
= 34234 21
+ 34229 8
= 34076 34236
imp 34235 34237
imp 34233 34238
all 34239
all 34240
+ 3006 511
* 17729 17729
+ 34243 31188
+ 34242 34244
+ 34245 20
+ 3011 520
* 9410 17729
* 17729 9410
+ 34248 34249
+ 34247 34250
+ 34251 128
= 34246 34252
+ 34245 0
+ 34251 8
= 34254 34255
imp 247 34256
imp 34253 34257
all 34258
all 34259
all 34260
+ 2558 2629
* 1942 1942
+ 34263 31209
+ 34262 34264
+ 34265 20
= 34266 295
+ 34265 0
= 34268 270
imp 247 34269
imp 34267 34270
all 34271
all 34272
all 34273
all 34274
spec 303 34009 2377
spec 34275 34015 34276
spec 34261 432 34277
spec 34241 9809 34278
spec 34223 432 34279
spec 34214 1 34280
+ 34008 1
+ 34014 365
= 34282 34283
+ 34006 1192
+ 34011 431
= 34285 34286
+ 34027 1192
+ 34021 30803
= 34288 34289
+ 34029 0
+ 34024 336
= 34291 34292
+ 34030 9834
= 34294 34034
imp 34293 34295
imp 34290 34296
+ 34050 1192
+ 34042 30816
= 34298 34299
+ 34052 0
+ 34045 8
= 34301 34302
+ 34053 9834
+ 30816 8
+ 34046 34305
= 34304 34306
imp 34303 34307
imp 34300 34308
all 34309
+ 34070 1192
+ 34225 34230
= 34311 34312
+ 34072 0
= 34314 21
+ 34073 9834
+ 34225 20
+ 34230 8
+ 34317 34318
= 34316 34319
imp 34315 34320
imp 34313 34321
all 34322
all 34323
+ 34242 1192
+ 31209 30815
+ 34247 34326
= 34325 34327
+ 34242 128
+ 34329 9834
+ 34247 20
+ 34326 8
+ 34331 34332
= 34330 34333
imp 247 34334
imp 34328 34335
all 34336
all 34337
all 34338
+ 34262 143
+ 2563 2634
* 9486 9486
+ 34342 31188
+ 34341 34343
= 34340 34344
+ 34262 128
+ 34346 144
+ 34341 20
+ 34343 8
+ 34348 34349
= 34347 34350
imp 247 34351
imp 34345 34352
all 34353
all 34354
all 34355
all 34356
+ 2942 3006
+ 34358 143
+ 2947 3011
+ 34360 268
= 34359 34361
+ 34358 128
+ 34363 144
+ 34360 20
+ 34365 351
= 34364 34366
imp 247 34367
imp 34362 34368
all 34369
all 34370
all 34371
all 34372
all 34373
+ 3262 2558
+ 34375 143
= 34376 346
+ 34375 128
+ 34378 144
= 34379 352
imp 247 34380
imp 34377 34381
all 34382
all 34383
all 34384
all 34385
all 34386
all 34387
spec 362 34006 2377
spec 34388 34011 34389
spec 34374 431 34390
spec 34357 1192 34391
spec 34339 34008 34392
spec 34324 34014 34393
spec 34310 365 34394
spec 34297 1 34395
+ 308 1
+ 318 430
= 34397 34398
+ 413 1
+ 421 428
= 34400 34401
+ 2694 1
+ 2698 30801
= 34403 34404
+ 480 0
+ 487 30802
= 34406 34407
+ 34027 5
= 34409 34289
imp 34408 34410
imp 34405 34411
+ 511 1
+ 520 30815
= 34413 34414
+ 413 0
+ 421 8
= 34416 34417
+ 34050 5
+ 30815 8
+ 34042 34420
= 34419 34421
imp 34418 34422
imp 34415 34423
all 34424
+ 2629 1
+ 2634 31188
= 34426 34427
= 27714 21
+ 34070 5
+ 2634 20
+ 31188 8
+ 34431 34432
= 34430 34433
imp 34429 34434
imp 34428 34435
all 34436
all 34437
+ 3006 1
+ 3011 31209
= 34439 34440
+ 3006 128
+ 34442 5
+ 3011 20
+ 31209 8
+ 34444 34445
= 34443 34446
imp 247 34447
imp 34441 34448
all 34449
all 34450
all 34451
+ 2558 143
+ 2563 34342
= 34453 34454
+ 2558 128
+ 34456 144
+ 34342 8
+ 27860 34458
= 34457 34459
imp 247 34460
imp 34455 34461
all 34462
all 34463
all 34464
all 34465
+ 2942 143
+ 2947 268
= 34467 34468
+ 27871 144
+ 27874 351
= 34470 34471
imp 247 34472
imp 34469 34473
all 34474
all 34475
all 34476
all 34477
all 34478
= 27883 346
= 27887 352
imp 247 34481
imp 34480 34482
all 34483
all 34484
all 34485
all 34486
all 34487
all 34488
spec 362 413 2377
spec 34489 421 34490
spec 34479 428 34491
spec 34466 1 34492
spec 34452 308 34493
spec 34438 318 34494
spec 34425 430 34495
spec 34412 1 34496
= 2269 1
+ 510 313
+ 34499 1
+ 2283 2269
+ 34501 34141
= 34500 34502
imp 34498 34503
spec 369 268 2377
spec 34504 143 34505
mp 407 34506 2377
mp 34402 34497 34507
= 372 1
+ 34122 1
* 144 144
+ 34127 34511
= 34510 34512
imp 34509 34513
spec 369 128 2377
spec 34514 20 34515
mp 260 34516 2377
mp 34399 34508 34517
mp 34287 34396 34518
+ 34008 321
+ 34014 314
= 34520 34521
+ 34029 491
+ 34024 483
= 34523 34524
+ 483 0
+ 491 336
= 34526 34527
imp 34528 34293
imp 34525 34529
+ 34052 318
+ 34045 308
= 34531 34532
+ 308 0
+ 318 8
= 34534 34535
imp 34536 34303
imp 34533 34537
all 34538
+ 34072 20
+ 34228 480
= 34540 34541
= 34406 21
+ 34228 8
= 34314 34544
imp 34543 34545
imp 34542 34546
all 34547
all 34548
+ 34244 20
+ 34250 128
= 34550 34551
+ 34244 0
+ 34250 8
= 34553 34554
imp 247 34555
imp 34552 34556
all 34557
all 34558
all 34559
+ 34264 20
= 34561 295
+ 34264 0
= 34563 270
imp 247 34564
imp 34562 34565
all 34566
all 34567
all 34568
all 34569
spec 303 34008 2377
spec 34570 34014 34571
spec 34560 314 34572
spec 34549 321 34573
spec 34539 365 34574
spec 34530 1 34575
+ 266 8
= 34577 31154
+ 34029 13562
+ 34024 13560
= 34579 34580
imp 31155 34581
imp 34578 34582
+ 345 20
+ 346 128
= 34584 34585
+ 34052 310
+ 34045 319
= 34587 34588
imp 31166 34589
imp 34586 34590
all 34591
+ 1945 128
+ 2336 143
= 34593 34594
+ 1945 0
= 34596 21
* 2336 20
+ 34071 34598
+ 34599 28081
* 1945 20
+ 34226 34601
+ 34602 18297
= 34600 34603
imp 34597 34604
imp 34595 34605
all 34606
all 34607
+ 17729 143
+ 9410 268
= 34609 34610
* 17729 128
* 9410 20
+ 34612 34613
+ 34614 377
* 17729 20
+ 13966 34616
+ 34617 373
= 34615 34618
imp 247 34619
imp 34611 34620
all 34621
all 34622
all 34623
+ 1942 143
+ 9423 265
= 34625 34626
* 1942 128
* 9423 20
+ 34628 34629
+ 34630 28101
* 9423 128
* 1942 20
+ 34632 34633
+ 34634 28104
= 34631 34635
imp 247 34636
imp 34627 34637
all 34638
all 34639
all 34640
all 34641
+ 17685 143
+ 9486 268
= 34643 34644
* 17685 128
* 9486 20
+ 34646 34647
+ 34648 377
* 9486 128
* 17685 20
+ 34650 34651
+ 34652 373
= 34649 34653
imp 247 34654
imp 34645 34655
all 34656
all 34657
all 34658
all 34659
all 34660
+ 1977 143
= 34662 346
* 1977 128
+ 34664 388
+ 34665 377
* 1977 20
+ 391 34667
+ 34668 373
= 34666 34669
imp 247 34670
imp 34663 34671
all 34672
all 34673
all 34674
all 34675
all 34676
all 34677
spec 404 294 2377
spec 34678 295 34679
spec 34661 8 34680
spec 34642 0 34681
spec 34624 294 34682
spec 34608 295 34683
spec 34592 8 34684
spec 34583 0 34685
mp 410 34686 2377
mp 410 34687 2377
mp 34522 34576 34688
+ 307 313
+ 34690 1
+ 13454 76
+ 34692 31156
= 34691 34693
imp 24957 34694
spec 369 8 2377
spec 34695 0 34696
mp 105 34697 2377
mp 367 34689 34698
mp 34284 34519 34699
mp 34207 34281 34700
+ 30804 1
= 34702 0
= 0 34211
= 34211 0
+ 1 31702
spec 6 31702 2377
+ 1 432
+ 1 30804
= 34709 5
refl 34708
law 34711
subst 34710 432 31702 33963 34712
= 34211 33967
= 9809 0
= 9809 2
subst 34716 1192 1 10998 10089
subst 34715 1192 1 10998 34717
refl 34204
law 34719
subst 34714 9809 1 34718 34720
subst 34705 34708 34706 34713 34721
subst 34705 34706 31702 34707 34722
subst 34704 34204 31702 34723 34720
+ 31702 1
add0 31702
law 34726
= 34702 2
refl 34203
law 34729
subst 34728 432 31702 33963 34730
subst 34703 34725 31702 34727 34731
subst 34703 31702 34204 34724 34732
mp 34205 34701 34733
mp 34017 34202 34734
subst 31662 31665 433 34005 34735
= 0 31661
= 31661 2
= 31660 0
+ 28318 31656
+ 28333 31659
= 34741 28615
= 31659 0
* 1 29822
spec 55 29822 2377
= 31659 54
refl 31656
law 34747
subst 34746 425 29822 30421 34748
subst 34743 34744 1 34745 34749
refl 34740
law 34751
subst 34742 31656 1 34750 34752
+ 0 31659
= 31660 34754
refl 31657
law 34756
subst 34755 419 28318 29675 34757
subst 34739 34740 28624 34753 34758
subst 34739 28624 28318 28630 34759
refl 31658
law 34761
subst 34738 31657 28318 34760 34762
subst 31662 28624 28318 28630 34763
subst 34737 31658 28318 34764 34762
subst 29270 28318 31658 34765 29675
subst 29270 31658 433 34736 34766
intro 34767
intro 34768
intro 34769
intro 34770
gen 34771
gen 34772
gen 34773
gen 34774
gen 34775
gen 34776
mp 444 31655 34777
intro 34778
+ 423 377
+ 416 373
= 34780 34781
+ 389 416
+ 393 423
= 34783 34784
+ 11247 11953
+ 11263 11931
= 34786 34787
+ 11931 0
+ 11953 11264
= 34789 34790
+ 11247 0
= 34792 11265
imp 34791 34793
imp 34788 34794
+ 16709 11246
+ 34796 514
+ 1816 9672
+ 34798 523
= 34797 34799
+ 523 0
+ 514 8
= 34801 34802
+ 34796 0
+ 34798 8
= 34804 34805
imp 34803 34806
imp 34800 34807
all 34808
+ 19063 16709
+ 34810 20
+ 16919 16710
+ 34812 27339
= 34811 34813
= 28017 21
+ 34810 0
+ 34812 8
= 34816 34817
imp 34815 34818
imp 34814 34819
all 34820
all 34821
+ 16955 19063
+ 34823 20
+ 16922 16762
+ 34825 128
= 34824 34826
+ 34823 0
+ 34825 8
= 34828 34829
imp 247 34830
imp 34827 34831
all 34832
all 34833
all 34834
+ 16958 16955
+ 34836 20
= 34837 295
+ 34836 0
= 34839 270
imp 247 34840
imp 34838 34841
all 34842
all 34843
all 34844
all 34845
spec 303 389 2377
spec 34846 393 34847
spec 34835 423 34848
spec 34822 416 34849
spec 34809 373 34850
spec 34795 377 34851
= 1945 2336
+ 11246 1244
+ 34854 34120
+ 513 1821
+ 34856 34125
= 34855 34857
imp 34853 34858
= 17729 9410
+ 18935 2279
+ 11951 16725
+ 34862 2270
= 34861 34863
imp 34860 34864
all 34865
= 1983 9423
+ 18953 34171
+ 17058 16716
+ 34869 34176
= 34868 34870
imp 34867 34871
all 34872
all 34873
+ 18971 310
+ 18952 16777
+ 34876 319
= 34875 34877
imp 1952 34878
all 34879
all 34880
all 34881
= 17739 295
+ 1070 372
+ 34884 310
+ 375 1062
+ 34886 319
= 34885 34887
imp 34883 34888
all 34889
all 34890
all 34891
all 34892
spec 385 263 2377
spec 34893 265 34894
spec 34882 268 34895
spec 34874 143 34896
spec 34866 128 34897
spec 34859 20 34898
mp 347 34899 2377
mp 34785 34852 34900
+ 2191 377
+ 2198 373
= 34902 34903
+ 423 2198
+ 416 2191
= 34905 34906
+ 11931 11934
+ 11953 11957
= 34908 34909
+ 11957 0
+ 11934 11264
= 34911 34912
imp 34913 34791
imp 34910 34914
+ 523 31054
+ 12476 11956
+ 514 34917
= 34916 34918
+ 34917 0
+ 31054 8
= 34920 34921
imp 34922 34803
imp 34919 34923
all 34924
+ 27339 20
+ 16813 12476
+ 27335 34927
= 34926 34928
+ 34927 0
= 34930 21
+ 27335 8
= 28017 34932
imp 34931 34933
imp 34929 34934
all 34935
all 34936
+ 27408 20
+ 27404 128
= 34938 34939
imp 247 28024
imp 34940 34941
all 34942
all 34943
all 34944
+ 27436 20
= 34946 295
= 28028 270
imp 247 34948
imp 34947 34949
all 34950
all 34951
all 34952
all 34953
spec 303 423 2377
spec 34954 416 34955
spec 34945 2191 34956
spec 34937 2198 34957
spec 34925 373 34958
spec 34915 377 34959
= 34908 0
= 0 34909
= 34909 0
+ 2198 11968
+ 11934 11978
= 34965 0
+ 2197 12241
+ 2259 12243
= 34968 11732
refl 34967
law 34970
subst 34969 12241 12133 12257 34971
spec 12299 11968 12305
subst 34966 34967 12164 34972 34973
subst 34966 12164 11942 12180 34974
+ 2198 2191
+ 11934 11957
= 34977 12297
refl 34976
law 34979
subst 34978 2191 11968 12603 34980
+ 0 11957
= 34909 34982
refl 34906
law 34984
subst 34983 416 2198 12775 34985
subst 34963 34976 34964 34981 34986
subst 34963 34964 11942 34975 34987
subst 34962 34906 11942 34988 34985
+ 11968 2198
+ 11978 11934
= 34991 0
+ 2190 13021
+ 2189 13023
= 34994 12170
refl 34993
law 34996
subst 34995 13021 11941 13041 34997
spec 12491 2198 12497
subst 34992 34993 11942 34998 34999
+ 0 11934
= 34908 35001
refl 34905
law 35003
subst 35002 423 11968 13228 35004
subst 34961 34990 11942 35000 35005
subst 34961 11942 34906 34989 35006
mp 34907 34960 35007
+ 1917 377
+ 1924 373
= 35009 35010
+ 2191 1924
+ 2198 1917
= 35012 35013
+ 11957 11268
+ 11934 11251
= 35015 35016
+ 11251 0
+ 11268 11264
= 35018 35019
imp 35020 34913
imp 35017 35021
+ 34917 2260
+ 31054 2265
= 35023 35024
+ 2265 0
+ 2260 8
= 35026 35027
imp 35028 34922
imp 35025 35029
all 35030
+ 34927 20
+ 11408 518
+ 35033 11267
= 35032 35034
+ 11267 0
= 35036 21
+ 35033 8
= 34930 35038
imp 35037 35039
imp 35035 35040
all 35041
all 35042
+ 16824 16813
+ 35044 20
+ 16814 2632
+ 35046 128
= 35045 35047
+ 35044 0
+ 35046 8
= 35049 35050
imp 247 35051
imp 35048 35052
all 35053
all 35054
all 35055
* 933 913
+ 35057 16824
+ 35058 20
= 35059 295
+ 35058 0
= 35061 270
imp 247 35062
imp 35060 35063
all 35064
all 35065
all 35066
all 35067
spec 303 2191 2377
spec 35068 2198 35069
spec 35056 1917 35070
spec 35043 1924 35071
spec 35031 373 35072
spec 35022 377 35073
+ 11956 309
+ 2274 76
+ 35075 35076
+ 2259 372
+ 2264 65
+ 35078 35079
= 35077 35080
imp 1241 35081
= 350 427
+ 1850 13580
+ 27537 13578
= 35084 35085
imp 35083 35086
all 35087
all 35088
+ 2270 310
+ 2279 319
= 35090 35091
imp 267 35092
all 35093
all 35094
all 35095
= 26852 295
+ 27968 310
+ 1822 319
= 35098 35099
imp 35097 35100
all 35101
all 35102
all 35103
all 35104
spec 385 128 2377
spec 35105 20 35106
spec 35096 8 35107
spec 35089 0 35108
spec 381 268 35109
spec 35082 143 35110
mp 247 35111 2377
mp 35014 35074 35112
+ 11251 11248
= 35114 0
+ 1923 1915
+ 1922 35116
+ 1916 35117
= 0 35019
= 35019 0
+ 1924 11578
+ 11268 11580
= 35122 0
+ 1916 35116
+ 1922 35124
spec 11711 35116 11718
+ 1923 11578
+ 1922 35127
+ 2197 11580
+ 2274 35129
= 35130 11307
spec 11730 1915 11737
refl 35128
law 35133
subst 35131 35127 35124 35132 35134
+ 11268 0
+ 2274 11309
= 35136 35137
spec 11852 1923 11853
spec 35138 11578 35139
subst 35123 35128 35125 35135 35140
subst 35123 35125 35118 35126 35141
= 35019 35136
refl 35010
law 35144
subst 35143 373 11578 11665 35145
subst 35120 35121 35118 35142 35146
subst 35119 35010 35118 35147 35145
+ 11578 1924
+ 11580 11268
= 35150 0
+ 1915 1924
+ 1916 35152
+ 2264 11268
+ 1915 35154
= 35155 11290
= 35154 0
+ 1915 1923
+ 1922 35158
+ 2264 2197
+ 2274 35160
= 35161 11307
spec 11644 1923 11645
refl 35159
law 35164
subst 35162 35158 35116 35163 35165
spec 11327 1923 11328
subst 35157 35159 35117 35166 35167
refl 35153
law 35169
subst 35156 35152 35117 35168 35170
+ 11580 0
+ 1915 11311
= 35172 35173
spec 11475 1915 11476
spec 35174 1924 35175
subst 35151 35153 35118 35171 35176
+ 11578 377
+ 11580 11248
= 35179 35172
refl 35178
law 35181
subst 35180 377 1924 11896 35182
= 35114 11900
refl 35009
law 35185
subst 35184 1917 11578 11646 35186
subst 35115 35178 35149 35183 35187
subst 35115 35149 35118 35177 35188
subst 35115 35118 35010 35148 35189
mp 35011 35113 35190
mp 34904 35008 35191
mp 34782 34901 35192
intro 35193
intro 35194
gen 35195
gen 35196
gen 35197
gen 35198
gen 35199
gen 35200
gen 35201
gen 35202
mp 405 34779 35203
intro 35204
+ 11264 481
= 35206 0
* 294 8
* 295 0
+ 35208 35209
* 266 20
* 427 8
+ 35211 35212
= 35213 0
* 295 8
+ 35215 35209
+ 13946 35212
= 35217 0
* 294 0
+ 35215 35219
* 266 8
+ 13946 35221
= 35222 0
+ 13409 1923
+ 1922 35224
+ 13454 35225
+ 11248 488
= 0 35227
= 35227 0
+ 1924 17176
+ 11268 17179
= 35231 0
+ 13454 35224
+ 1922 35233
+ 2274 17184
+ 13409 11307
= 35235 35236
spec 11716 13454 11717
spec 35237 35224 35238
+ 1923 17176
+ 1922 35240
+ 2197 17179
+ 2274 35242
= 35243 11307
= 35242 0
+ 1923 13409
+ 13454 35246
+ 2197 2190
+ 13409 35248
= 35249 17184
spec 11879 13409 11880
refl 35247
law 35252
subst 35250 35246 35224 35251 35253
+ 2197 17184
+ 13409 11309
= 35255 35256
spec 11735 13454 11736
spec 35257 13409 35258
subst 35245 35247 35233 35254 35259
refl 35241
law 35261
subst 35244 35240 35233 35260 35262
spec 35138 17176 35139
subst 35232 35241 35234 35263 35264
subst 35232 35234 35226 35239 35265
+ 1924 319
+ 11268 488
= 35268 35136
refl 35267
law 35270
subst 35269 319 17176 17255 35271
= 35227 17259
refl 378
law 35274
subst 35273 377 1924 11896 35275
subst 35229 35267 35230 35272 35276
subst 35229 35230 35226 35266 35277
subst 35228 378 35226 35278 35275
+ 13454 1922
+ 35224 35280
+ 2190 2197
+ 13409 2274
+ 35282 35283
= 35284 0
+ 13454 1924
+ 13409 35286
+ 13409 11268
+ 2190 35288
= 35289 0
+ 13409 1924
+ 13454 35291
+ 2190 11268
+ 13409 35293
= 35294 17184
+ 2190 11307
+ 2274 17232
= 35296 35297
spec 17328 1922 17329
spec 35298 1923 35299
refl 35292
law 35301
subst 35295 35291 35225 35300 35302
+ 2190 17184
= 35304 17337
spec 17328 13454 17329
spec 35305 1924 35306
subst 35290 35292 35226 35303 35307
+ 1923 35280
+ 13409 35309
+ 2197 35283
+ 2190 35311
= 35312 17232
= 35311 0
+ 13454 11877
+ 2197 2274
+ 13409 35316
= 35317 17184
refl 35315
law 35319
subst 35318 11877 1924 11881 35320
spec 35257 1922 35258
subst 35314 35315 35286 35321 35322
refl 35310
law 35324
subst 35313 35309 35286 35323 35325
+ 35282 0
+ 2190 11309
= 35327 35328
+ 2189 8
+ 35330 0
= 35331 17325
all 35332
spec 26 13409 2377
spec 35333 1923 35334
spec 35329 35280 35335
subst 35285 35310 35287 35326 35336
subst 35285 35287 35226 35308 35337
+ 35224 35219
+ 35282 35221
= 35340 35327
= 35221 0
* 13303 0
* 2240 8
= 35344 0
+ 76 376
+ 164 1849
= 35347 0
+ 13454 376
+ 13409 1849
= 35350 17184
refl 35349
law 35352
subst 35351 376 1922 11885 35353
= 35347 11889
refl 35346
law 35356
subst 35355 76 13454 17242 35357
subst 35348 35349 35280 35354 35358
* 2240 0
+ 309 2269
= 35360 35361
spec 33862 268 33863
spec 35362 0 35363
subst 35345 35346 35280 35359 35364
= 35221 70
spec 22163 20 22164
refl 35219
law 35368
subst 35366 294 13303 35367 35369
subst 35342 35343 35280 35365 35370
refl 35339
law 35372
subst 35341 35219 35280 35371 35373
+ 0 35221
= 35222 35375
= 13946 0
* 25295 8
* 23682 20
= 35379 0
+ 164 375
+ 162 415
= 35382 0
+ 13409 375
+ 2190 415
= 35385 17232
refl 35384
law 35387
subst 35386 375 1923 11891 35388
+ 0 415
= 35382 35390
refl 35381
law 35392
subst 35391 164 13409 17250 35393
subst 35383 35384 35224 35389 35394
* 23682 0
+ 372 376
= 35396 35397
* 351 0
+ 376 65
= 35399 35400
all 35401
spec 86 128 2377
spec 35402 143 35403
spec 35398 8 35404
subst 35380 35381 35224 35395 35405
= 13946 13454
spec 21879 128 21880
refl 35215
law 35409
subst 35407 295 25295 35408 35410
subst 35377 35378 35224 35406 35411
refl 35220
law 35413
subst 35376 35215 35224 35412 35414
subst 35223 35339 35281 35374 35415
subst 35223 35281 35226 35338 35416
subst 35223 35226 378 35279 35417
+ 13946 70
= 35217 35419
= 0 266
refl 294
law 35422
subst 35421 294 295 2377 35423
refl 35216
law 35425
subst 35420 295 294 35424 35426
subst 35218 35220 378 35418 35427
+ 13454 35212
= 35213 35429
refl 35210
law 35431
subst 35430 294 295 2377 35432
subst 35214 35216 378 35428 35433
+ 490 1915
+ 1916 35435
+ 13403 35436
= 0 35213
+ 13403 1916
+ 35435 35439
+ 317 2264
+ 35441 35116
= 35442 0
+ 13403 11578
+ 490 35444
+ 1923 11580
+ 317 35446
= 35447 0
+ 490 11578
+ 13403 35449
+ 317 11580
+ 1923 35451
= 35452 17186
+ 317 11290
+ 1915 17202
= 35454 35455
spec 17209 1916 17210
spec 35456 1915 35457
refl 35450
law 35459
subst 35453 35449 35436 35458 35460
+ 317 17186
= 35462 17217
spec 17209 13403 17210
spec 35463 11578 35464
subst 35448 35450 35437 35461 35465
+ 1915 35439
+ 490 35467
+ 2264 35116
+ 317 35469
= 35470 17202
= 35469 0
+ 13403 1917
+ 1923 11251
= 35474 17186
refl 35473
law 35476
subst 35475 1917 11578 11646 35477
+ 2264 17186
+ 1923 11311
= 35479 35480
spec 11318 13403 11319
spec 35481 1916 35482
subst 35472 35473 35444 35478 35483
refl 35468
law 35485
subst 35471 35467 35444 35484 35486
+ 35441 0
+ 317 11311
= 35488 35489
+ 486 8
+ 35491 0
= 35492 17205
all 35493
spec 26 490 2377
spec 35494 1915 35495
spec 35490 35439 35496
subst 35443 35468 35445 35487 35497
subst 35443 35445 35437 35466 35498
+ 35435 35209
+ 35441 35212
= 35501 35488
= 35212 0
* 23682 8
= 35504 0
+ 375 371
= 35506 0
+ 13403 372
+ 1923 371
= 35509 17186
refl 35508
law 35511
subst 35510 372 1916 11652 35512
= 35506 11656
refl 33857
law 35515
subst 35514 309 13403 17281 35516
subst 35507 35508 35439 35513 35517
spec 35398 0 35404
subst 35505 33857 35439 35518 35519
= 35212 70
refl 35209
law 35522
subst 35521 295 25295 35408 35523
subst 35503 33856 35439 35520 35524
refl 35500
law 35526
subst 35502 35209 35439 35525 35527
+ 0 35212
= 35213 35529
= 35211 0
* 13303 8
* 2240 20
= 35533 0
+ 75 371
+ 259 388
= 35536 0
+ 490 371
+ 317 388
= 35539 17202
refl 35538
law 35541
subst 35540 371 1915 11660 35542
= 35536 27050
refl 35535
law 35545
subst 35544 75 490 17287 35546
subst 35537 35538 35435 35543 35547
spec 35362 8 35363
subst 35534 35535 35435 35548 35549
= 35211 13454
refl 35208
law 35552
subst 35551 294 13303 35367 35553
subst 35531 35532 35435 35550 35554
subst 35530 35208 35435 35555 35432
subst 35214 35500 35440 35528 35556
subst 35214 35440 35437 35499 35557
subst 35438 35210 35437 35558 35432
+ 11578 13460
+ 11580 17178
= 35561 0
+ 13403 35435
+ 1916 35563
+ 1915 17186
+ 1923 11290
= 35565 35566
+ 8 11311
= 11473 35568
all 35569
spec 37 1916 2377
spec 35570 13403 35571
spec 35567 35435 35572
+ 1915 13460
+ 1916 35574
+ 2264 17178
+ 1915 35576
= 35577 11290
= 35576 0
+ 1915 490
+ 13403 35580
+ 2264 317
+ 1923 35582
= 35583 17186
spec 11644 490 11645
refl 35581
law 35586
subst 35584 35580 35435 35585 35587
spec 35481 490 35482
subst 35579 35581 35563 35588 35589
refl 35575
law 35591
subst 35578 35574 35563 35590 35592
spec 35174 13460 35175
subst 35562 35575 35564 35593 35594
subst 35562 35564 35437 35573 35595
+ 11578 310
+ 11580 481
= 35598 35172
refl 35597
law 35600
subst 35599 310 13460 17292 35601
= 35206 17354
refl 374
law 35604
subst 35603 373 11578 11665 35605
subst 35207 35597 35560 35602 35606
subst 35207 35560 35437 35596 35607
subst 35207 35437 35210 35559 35608
subst 35207 35210 378 35434 35609
intro 35610
gen 35611
gen 35612
gen 35613
gen 35614
gen 35615
gen 35616
mp 386 35205 35617
intro 35618
+ 483 1
= 35620 0
= 483 0
s 1351
* 35623 65
+ 314 35624
* 35623 75
+ 483 35626
= 35627 0
+ 70 32990
+ 70 35629
+ 313 35630
= 0 34527
= 34527 0
+ 70 70
+ 35634 32991
+ 490 490
+ 35636 32995
= 35637 0
+ 313 35629
+ 70 35639
+ 490 31754
= 35641 33504
+ 317 11
+ 8 17202
= 35643 35644
all 35645
spec 37 70 2377
spec 35646 313 35647
spec 35642 35629 35648
+ 70 32991
+ 70 35650
+ 490 32995
+ 490 35652
= 35653 31761
spec 35642 32990 35648
refl 35651
law 35656
subst 35654 35650 35639 35655 35657
+ 35636 0
+ 490 31761
= 35659 35660
+ 317 8
+ 35662 0
= 35663 35643
all 35664
spec 26 70 2377
spec 35665 70 35666
spec 35661 32991 35667
subst 35638 35651 35640 35658 35668
subst 35638 35640 35631 35649 35669
+ 35634 365
+ 35636 336
= 35672 35659
refl 35671
law 35674
subst 35673 365 32991 33575 35675
= 34527 33579
= 491 31761
refl 321
law 35679
subst 35678 65 70 23442 35680
refl 366
law 35682
subst 35677 321 35634 35681 35683
subst 35633 35671 35635 35676 35684
subst 35633 35635 35631 35670 35685
subst 35632 366 35631 35686 35683
+ 313 312
+ 70 35634
+ 70 35689
+ 35688 35690
+ 312 307
+ 490 35636
+ 490 35693
+ 35692 35694
= 35695 0
+ 312 35690
+ 313 35697
+ 307 35694
+ 312 35699
= 35700 31754
= 35699 0
+ 312 35689
+ 70 35703
+ 307 35693
+ 490 35705
= 35706 31761
= 35705 0
+ 312 35634
+ 70 35709
+ 307 35636
+ 490 35711
= 35712 31761
= 35711 0
+ 312 70
+ 70 35715
+ 307 490
+ 490 35717
= 35718 31761
= 31774 33527
spec 18 312 2377
spec 35720 70 35721
refl 35716
law 35723
subst 35719 35715 32989 35722 35724
+ 307 31761
+ 490 31774
= 35726 35727
+ 306 11
+ 8 28339
= 35729 35730
all 35731
spec 37 312 2377
spec 35732 70 35733
spec 35728 70 35734
subst 35714 35716 32990 35725 35735
refl 35710
law 35737
subst 35713 35709 32990 35736 35738
spec 35728 35634 35734
subst 35708 35710 35629 35739 35740
refl 35704
law 35742
subst 35707 35703 35629 35741 35743
spec 35728 35689 35734
subst 35702 35704 35630 35744 35745
refl 35698
law 35747
subst 35701 35697 35630 35746 35748
+ 35692 0
+ 312 31774
= 35750 35751
spec 33510 312 33511
spec 35752 35690 35753
subst 35696 35698 35631 35749 35754
+ 35688 35624
+ 35692 35626
= 35757 35750
= 35626 0
+ 57 24323
* 35760 70
* 35760 490
= 35762 0
* 57 70
* 24323 70
+ 35764 35765
* 57 490
* 24323 490
+ 35767 35768
= 35769 0
+ 70 35765
+ 490 35768
= 35772 31761
= 35768 0
* 24322 70
+ 35764 35775
* 24322 490
+ 35767 35777
= 35778 0
+ 70 35775
+ 490 35777
= 35781 31761
= 35777 0
+ 35764 35764
+ 35767 35767
= 35785 0
+ 70 35764
+ 490 35767
= 35788 31761
spec 62 70 2377
refl 35787
law 35791
subst 35789 35764 70 35790 35792
+ 0 35767
= 35785 35794
refl 35784
law 35796
subst 35795 35764 70 35790 35797
subst 35786 35787 35634 35793 35798
spec 24350 70 24356
subst 35783 35784 35634 35799 35800
refl 35780
law 35802
subst 35782 35775 35634 35801 35803
+ 0 35777
= 35778 35805
refl 35776
law 35807
subst 35806 35764 70 35790 35808
subst 35779 35780 35689 35804 35809
spec 24368 70 24369
subst 35774 35776 35689 35810 35811
refl 35771
law 35813
subst 35773 35765 35689 35812 35814
+ 0 35768
= 35769 35816
refl 35766
law 35818
subst 35817 35764 70 35790 35819
subst 35770 35771 35690 35815 35820
* 35760 0
+ 61 24324
= 35822 35823
spec 24354 24323 24355
spec 35824 70 35825
subst 35763 35766 35690 35821 35826
* 35760 65
* 35760 75
= 35829 35822
refl 35828
law 35831
subst 35830 65 70 23442 35832
* 0 75
= 35626 35834
= 35623 0
+ 24323 57
= 35837 0
+ 57 24374
= 35839 462
refl 35839
law 35841
subst 35840 24374 24323 24384 35842
+ 24323 0
+ 57 24375
= 35844 35845
spec 24381 24322 24382
spec 35846 57 35847
subst 35838 35839 35760 35843 35848
s 24323
= 0 35837
+ 24323 1
s 35852
= 35853 209
add0 24323
law 35855
refl 35853
law 35857
subst 35854 35852 24323 35856 35858
addS 24323 1
law 35860
subst 35838 35853 35850 35859 35861
refl 35837
law 35863
subst 35851 35837 35850 35862 35864
= 35623 209
refl 35623
law 35867
subst 35866 1351 24323 24420 35868
subst 35836 35850 35837 35865 35869
subst 35836 35837 35760 35849 35870
refl 35624
law 35872
subst 35835 35623 35760 35871 35873
subst 35759 35828 35761 35833 35874
subst 35759 35761 35690 35827 35875
refl 35756
law 35877
subst 35758 35624 35690 35876 35878
+ 0 35626
= 35627 35880
spec 35720 313 35721
refl 35625
law 35883
subst 35881 314 35688 35882 35884
subst 35628 35756 35691 35879 35885
subst 35628 35691 35631 35755 35886
subst 35628 35631 366 35687 35887
* 35623 0
+ 483 35889
= 483 35890
subst 23439 65 1 2377 23444
* 35623 1
+ 314 35893
+ 483 35893
= 0 35895
= 35895 0
+ 35688 1
add0 35688
law 35899
+ 35688 35893
+ 35692 35893
= 35902 35750
= 35893 0
* 35760 1
mul0 35760
law 35906
= 35893 51
refl 35893
law 35909
subst 35908 35623 35760 35871 35910
subst 35904 35905 1 35907 35911
refl 35901
law 35913
subst 35903 35893 1 35912 35914
+ 0 35893
= 35895 35916
refl 35894
law 35918
subst 35917 314 35688 35882 35919
subst 35897 35901 35898 35915 35920
subst 35897 35898 35688 35900 35921
subst 35896 35894 35688 35922 35919
subst 35622 35688 35894 35923 35882
subst 35891 1 65 35892 35924
subst 35622 35625 366 35888 35925
= 0 483
refl 314
law 35928
subst 35927 314 35688 35882 35929
= 35620 2
refl 364
law 35932
subst 35931 314 35688 35882 35933
subst 35621 35898 35688 35900 35934
subst 35621 35688 314 35930 35935
subst 35621 314 366 35926 35936
intro 35937
gen 35938
gen 35939
mp 370 35619 35940
intro 35941
+ 1086 351
= 35943 0
+ 345 129
+ 1945 270
= 35946 0
+ 346 129
+ 2336 270
= 35949 0
+ 346 21
+ 2336 429
= 35952 0
+ 348 350
= 0 35954
= 35954 0
+ 23835 23722
+ 128 263
+ 35958 23835
= 35959 0
+ 128 28
= 35961 26380
spec 24842 8 24843
spec 35962 24111 35963
+ 20 24228
+ 263 23835
+ 128 35966
= 35967 129
= 35966 0
+ 20 2336
= 35970 28
spec 19704 268 19705
refl 24233
law 35973
subst 35971 346 24111 35972 35974
+ 263 28
+ 20 13307
= 35976 35977
spec 19716 8 19717
spec 35978 268 35979
subst 35969 24233 24187 35975 35980
refl 35965
law 35982
subst 35968 24228 24187 35981 35983
+ 35958 0
+ 128 13307
= 35985 35986
spec 24865 265 24866
spec 35987 23722 35988
subst 35960 35965 24200 35984 35989
subst 35960 24200 24150 35964 35990
+ 23835 351
+ 35958 350
= 35993 35985
refl 35992
law 35995
subst 35994 351 23722 23771 35996
+ 0 350
= 35954 35998
spec 19704 20 19705
refl 352
law 36001
subst 35999 350 23835 36000 36002
subst 35956 35992 35957 35997 36003
subst 35956 35957 24150 35991 36004
subst 35955 352 24150 36005 36002
+ 24111 2232
+ 265 263
+ 36008 1204
= 36009 0
+ 268 23836
+ 20 35958
+ 265 36012
= 36013 0
+ 8 24526
+ 265 35958
+ 20 36016
= 36017 28
+ 265 129
+ 128 13301
= 36019 36020
spec 24241 20 24242
spec 36021 265 36022
refl 36015
law 36024
subst 36018 24526 24112 36023 36025
spec 24579 23835 24580
subst 36014 36015 24150 36026 36027
+ 265 2232
+ 268 36029
+ 263 1204
+ 265 36031
= 36032 13301
= 36031 0
+ 8 350
+ 20 348
= 36036 28
refl 36035
law 36038
subst 36037 350 23835 36000 36039
spec 35978 20 35979
subst 36034 36035 23836 36040 36041
refl 36030
law 36043
subst 36033 36029 23836 36042 36044
+ 36008 0
+ 265 13307
= 36046 36047
+ 27529 0
= 36049 24238
all 36050
spec 26 268 2377
spec 36051 265 36052
spec 36048 2232 36053
subst 36010 36030 36011 36045 36054
subst 36010 36011 24150 36028 36055
+ 24111 21
+ 36008 429
= 36058 36046
refl 36057
law 36060
subst 36059 21 2232 13366 36061
+ 0 429
= 35952 36063
refl 35951
law 36065
subst 36064 346 24111 35972 36066
subst 35953 36057 36007 36062 36067
subst 35953 36007 24150 36056 36068
subst 35953 24150 352 36006 36069
+ 2336 0
= 36071 35952
subst 36072 21 129 13361 36066
subst 35950 35951 352 36070 36073
= 23725 35949
= 0 1945
refl 345
law 36077
subst 36076 345 346 2377 36078
refl 35948
law 36080
subst 36075 346 345 36079 36081
subst 35947 35948 352 36074 36082
+ 128 13279
+ 0 36084
= 0 35946
+ 13279 2233
+ 268 933
+ 36088 2243
= 36089 0
+ 0 35958
+ 143 36091
+ 143 933
+ 8 36093
+ 268 36094
= 36095 0
+ 143 35958
+ 0 36097
+ 268 36093
+ 8 36099
= 36100 11
+ 268 144
+ 143 269
= 36102 36103
spec 22076 128 22077
spec 36104 263 36105
refl 36098
law 36107
subst 36101 36097 36084 36106 36108
spec 24306 35958 24307
subst 36096 36098 36085 36109 36110
+ 263 2233
+ 143 36112
+ 933 2243
+ 268 36114
= 36115 269
= 36114 0
+ 0 348
+ 8 1086
= 36119 11
= 1990 13280
spec 18 263 2377
spec 36121 128 36122
refl 36118
law 36124
subst 36120 348 35958 36123 36125
+ 943 11
+ 8 1953
= 36127 36128
all 36129
spec 37 263 2377
spec 36130 0 36131
spec 19715 128 36132
subst 36117 36118 36091 36126 36133
refl 36113
law 36135
subst 36116 36112 36091 36134 36136
+ 36088 0
+ 268 1990
= 36138 36139
+ 9351 0
= 36141 22073
all 36142
spec 26 143 2377
spec 36143 263 36144
spec 36140 2233 36145
subst 36090 36113 36092 36137 36146
subst 36090 36092 36085 36111 36147
+ 13279 129
+ 36088 270
= 36150 36138
refl 36149
law 36152
subst 36151 129 2233 13357 36153
= 35946 23725
spec 36121 143 36122
refl 35945
law 36157
subst 36155 345 13279 36156 36158
subst 35947 36149 36087 36154 36159
subst 35947 36087 36085 36148 36160
subst 36086 35945 36085 36161 36158
+ 35958 10988
+ 36093 23722
= 36164 0
+ 0 13279
+ 128 36166
spec 24841 13279 26797
+ 263 10988
+ 128 36169
+ 933 23722
+ 143 36171
= 36172 144
= 36171 0
+ 0 345
+ 8 1945
= 36176 11
refl 36175
law 36178
subst 36177 345 13279 36156 36179
spec 19715 143 36132
subst 36174 36175 36166 36180 36181
refl 36170
law 36183
subst 36173 36169 36166 36182 36184
+ 36093 0
+ 143 1990
= 36186 36187
spec 24801 263 24802
spec 36188 10988 36189
subst 36165 36170 36167 36185 36190
subst 36165 36167 36085 36168 36191
+ 35958 144
+ 36093 351
= 36194 36186
refl 36193
law 36196
subst 36195 144 10988 23813 36197
+ 0 351
= 35943 36199
refl 349
law 36201
subst 36200 348 35958 36123 36202
subst 35944 36193 36163 36198 36203
subst 35944 36163 36085 36192 36204
subst 35944 36085 35945 36162 36205
subst 35944 35945 352 36083 36206
intro 36207
intro 36208
gen 36209
gen 36210
gen 36211
gen 36212
gen 36213
gen 36214
gen 36215
gen 36216
mp 363 35942 36217
intro 36218
* 305 484
* 1 492
+ 36220 36221
+ 487 491
* 429 270
* 270 429
+ 36224 36225
+ 36223 36226
+ 36222 36227
= 36228 0
+ 317 28657
+ 317 36230
+ 317 36231
+ 317 36232
+ 307 36233
+ 307 36234
+ 13409 36235
+ 13409 36236
+ 490 36237
+ 490 36238
+ 312 36239
+ 312 36240
+ 13403 36241
+ 13403 36242
+ 13454 36243
+ 13454 36244
+ 70 36245
+ 70 36246
+ 70 36247
+ 70 36248
+ 313 36249
+ 313 36250
* 1 484
* 305 492
+ 36252 36253
+ 480 483
* 270 270
+ 36256 430
+ 36255 36257
+ 36254 36258
= 0 36259
= 36259 0
+ 317 30235
+ 317 36262
+ 13409 36263
+ 13409 36264
+ 13454 36265
+ 13454 36266
+ 70 36267
+ 70 36268
+ 70 36269
+ 70 36270
+ 307 28657
+ 307 36272
+ 490 36273
+ 490 36274
+ 312 36275
+ 312 36276
+ 13403 36277
+ 13403 36278
+ 313 36279
+ 313 36280
+ 36271 36281
+ 486 28710
+ 486 36283
+ 2190 36284
+ 2190 36285
+ 13409 36286
+ 13409 36287
+ 490 36288
+ 490 36289
+ 490 36290
+ 490 36291
+ 306 28694
+ 306 36293
+ 317 36294
+ 317 36295
+ 307 36296
+ 307 36297
+ 1923 36298
+ 1923 36299
+ 312 36300
+ 312 36301
+ 36292 36302
= 36303 0
+ 313 36248
+ 313 36305
+ 70 36306
+ 486 28694
+ 486 36308
+ 486 36309
+ 486 36310
+ 306 36311
+ 306 36312
+ 2190 36313
+ 2190 36314
+ 317 36315
+ 317 36316
+ 307 36317
+ 307 36318
+ 1923 36319
+ 1923 36320
+ 13409 36321
+ 13409 36322
+ 490 36323
+ 490 36324
+ 490 36325
+ 312 36326
+ 312 36327
+ 490 36328
= 36329 0
+ 70 36305
+ 313 36331
+ 490 36327
+ 312 36333
= 36334 31754
spec 35642 36248 35648
refl 36332
law 36337
subst 36335 36331 36250 36336 36338
spec 35642 36305 35648
subst 36330 36332 36251 36339 36340
+ 36270 36281
+ 70 36342
+ 36291 36302
+ 490 36344
= 36345 31761
= 36344 0
+ 313 36247
+ 313 36348
+ 70 36349
+ 312 36325
+ 312 36351
+ 490 36352
= 36353 0
+ 70 36348
+ 313 36355
+ 490 36351
+ 312 36357
= 36358 31754
spec 35642 36247 35648
refl 36356
law 36361
subst 36359 36355 36305 36360 36362
spec 35642 36348 35648
subst 36354 36356 36306 36363 36364
+ 36269 36281
+ 70 36366
+ 36290 36302
+ 490 36368
= 36369 31761
= 36368 0
+ 313 36246
+ 313 36372
+ 70 36373
+ 312 36324
+ 312 36375
+ 490 36376
= 36377 0
+ 70 36372
+ 313 36379
+ 490 36375
+ 312 36381
= 36382 31754
spec 35642 36246 35648
refl 36380
law 36385
subst 36383 36379 36348 36384 36386
spec 35642 36372 35648
subst 36378 36380 36349 36387 36388
+ 36268 36281
+ 70 36390
+ 36289 36302
+ 490 36392
= 36393 31761
= 36392 0
+ 313 36245
+ 313 36396
+ 70 36397
+ 312 36323
+ 312 36399
+ 490 36400
= 36401 0
+ 70 36396
+ 313 36403
+ 490 36399
+ 312 36405
= 36406 31754
spec 35642 36245 35648
refl 36404
law 36409
subst 36407 36403 36372 36408 36410
spec 35642 36396 35648
subst 36402 36404 36373 36411 36412
+ 36267 36281
+ 70 36414
+ 36288 36302
+ 490 36416
= 36417 31761
= 36416 0
+ 313 36244
+ 313 36420
+ 13454 36421
+ 312 36322
+ 312 36423
+ 13409 36424
= 36425 0
+ 13454 36420
+ 313 36427
+ 13409 36423
+ 312 36429
= 36430 31754
+ 13409 31754
+ 312 17184
= 36432 36433
+ 8 17232
= 17341 36435
all 36436
spec 37 13454 2377
spec 36437 313 36438
spec 36434 36244 36439
refl 36428
law 36441
subst 36431 36427 36396 36440 36442
spec 36434 36420 36439
subst 36426 36428 36397 36443 36444
+ 36266 36281
+ 13454 36446
+ 36287 36302
+ 13409 36448
= 36449 17184
= 36448 0
+ 313 36243
+ 313 36452
+ 13454 36453
+ 312 36321
+ 312 36455
+ 13409 36456
= 36457 0
+ 13454 36452
+ 313 36459
+ 13409 36455
+ 312 36461
= 36462 31754
spec 36434 36243 36439
refl 36460
law 36465
subst 36463 36459 36420 36464 36466
spec 36434 36452 36439
subst 36458 36460 36421 36467 36468
+ 36265 36281
+ 13454 36470
+ 36286 36302
+ 13409 36472
= 36473 17184
= 36472 0
+ 490 36236
+ 490 36476
+ 312 36477
+ 312 36478
+ 13403 36479
+ 13403 36480
+ 313 36481
+ 313 36482
+ 13409 36483
+ 317 36314
+ 317 36485
+ 307 36486
+ 307 36487
+ 1923 36488
+ 1923 36489
+ 312 36490
+ 312 36491
+ 2190 36492
= 36493 0
+ 13409 36482
+ 313 36495
+ 2190 36491
+ 312 36497
= 36498 31754
= 36497 0
+ 13409 36481
+ 313 36501
+ 2190 36490
+ 312 36503
= 36504 31754
= 36503 0
+ 13409 36480
+ 13403 36507
+ 2190 36489
+ 1923 36509
= 36510 17186
= 36509 0
+ 13409 36479
+ 13403 36513
+ 2190 36488
+ 1923 36515
= 36516 17186
= 36515 0
+ 13409 36478
+ 312 36519
+ 2190 36487
+ 307 36521
= 36522 31774
= 36521 0
+ 13409 36477
+ 312 36525
+ 2190 36486
+ 307 36527
= 36528 31774
= 36527 0
+ 13409 36476
+ 490 36531
+ 2190 36485
+ 317 36533
= 36534 17202
+ 2190 17202
+ 317 17232
= 36536 36537
spec 17328 490 17329
spec 36538 36236 36539
refl 36532
law 36541
subst 36535 36531 36238 36540 36542
spec 36538 36476 36539
subst 36530 36532 36239 36543 36544
refl 36526
law 36546
subst 36529 36525 36239 36545 36547
+ 2190 31774
+ 307 17232
= 36549 36550
spec 17328 312 17329
spec 36551 36477 36552
subst 36524 36526 36240 36548 36553
refl 36520
law 36555
subst 36523 36519 36240 36554 36556
spec 36551 36478 36552
subst 36518 36520 36241 36557 36558
refl 36514
law 36560
subst 36517 36513 36241 36559 36561
spec 17324 36479 17330
subst 36512 36514 36242 36562 36563
refl 36508
law 36565
subst 36511 36507 36242 36564 36566
spec 17324 36480 17330
subst 36506 36508 36243 36567 36568
refl 36502
law 36570
subst 36505 36501 36243 36569 36571
+ 2190 31754
+ 312 17232
= 36573 36574
spec 17328 313 17329
spec 36575 36481 36576
subst 36500 36502 36452 36572 36577
refl 36496
law 36579
subst 36499 36495 36452 36578 36580
spec 36575 36482 36576
subst 36494 36496 36453 36581 36582
+ 36264 36281
+ 13409 36584
+ 36285 36302
+ 2190 36586
= 36587 17232
= 36586 0
+ 490 36235
+ 490 36590
+ 312 36591
+ 312 36592
+ 13403 36593
+ 13403 36594
+ 313 36595
+ 313 36596
+ 13409 36597
+ 317 36313
+ 317 36599
+ 307 36600
+ 307 36601
+ 1923 36602
+ 1923 36603
+ 312 36604
+ 312 36605
+ 2190 36606
= 36607 0
+ 13409 36596
+ 313 36609
+ 2190 36605
+ 312 36611
= 36612 31754
= 36611 0
+ 13409 36595
+ 313 36615
+ 2190 36604
+ 312 36617
= 36618 31754
= 36617 0
+ 13409 36594
+ 13403 36621
+ 2190 36603
+ 1923 36623
= 36624 17186
= 36623 0
+ 13409 36593
+ 13403 36627
+ 2190 36602
+ 1923 36629
= 36630 17186
= 36629 0
+ 13409 36592
+ 312 36633
+ 2190 36601
+ 307 36635
= 36636 31774
= 36635 0
+ 13409 36591
+ 312 36639
+ 2190 36600
+ 307 36641
= 36642 31774
= 36641 0
+ 13409 36590
+ 490 36645
+ 2190 36599
+ 317 36647
= 36648 17202
spec 36538 36235 36539
refl 36646
law 36651
subst 36649 36645 36476 36650 36652
spec 36538 36590 36539
subst 36644 36646 36477 36653 36654
refl 36640
law 36656
subst 36643 36639 36477 36655 36657
spec 36551 36591 36552
subst 36638 36640 36478 36658 36659
refl 36634
law 36661
subst 36637 36633 36478 36660 36662
spec 36551 36592 36552
subst 36632 36634 36479 36663 36664
refl 36628
law 36666
subst 36631 36627 36479 36665 36667
spec 17324 36593 17330
subst 36626 36628 36480 36668 36669
refl 36622
law 36671
subst 36625 36621 36480 36670 36672
spec 17324 36594 17330
subst 36620 36622 36481 36673 36674
refl 36616
law 36676
subst 36619 36615 36481 36675 36677
spec 36575 36595 36576
subst 36614 36616 36482 36678 36679
refl 36610
law 36681
subst 36613 36609 36482 36680 36682
spec 36575 36596 36576
subst 36608 36610 36483 36683 36684
+ 36263 36281
+ 13409 36686
+ 36284 36302
+ 2190 36688
= 36689 17232
= 36688 0
+ 307 36232
+ 307 36692
+ 490 36693
+ 490 36694
+ 312 36695
+ 312 36696
+ 13403 36697
+ 13403 36698
+ 313 36699
+ 313 36700
+ 317 36701
+ 306 36310
+ 306 36703
+ 317 36704
+ 317 36705
+ 307 36706
+ 307 36707
+ 1923 36708
+ 1923 36709
+ 312 36710
+ 312 36711
+ 486 36712
= 36713 0
+ 317 36700
+ 313 36715
+ 486 36711
+ 312 36717
= 36718 31754
= 36717 0
+ 317 36699
+ 313 36721
+ 486 36710
+ 312 36723
= 36724 31754
= 36723 0
+ 317 36698
+ 13403 36727
+ 486 36709
+ 1923 36729
= 36730 17186
= 36729 0
+ 317 36697
+ 13403 36733
+ 486 36708
+ 1923 36735
= 36736 17186
= 36735 0
+ 317 36696
+ 312 36739
+ 486 36707
+ 307 36741
= 36742 31774
= 36741 0
+ 317 36695
+ 312 36745
+ 486 36706
+ 307 36747
= 36748 31774
= 36747 0
+ 317 36694
+ 490 36751
+ 486 36705
+ 317 36753
= 36754 17202
= 36753 0
+ 317 36693
+ 490 36757
+ 486 36704
+ 317 36759
= 36760 17202
= 36759 0
+ 317 36692
+ 307 36763
+ 486 36703
+ 306 36765
= 36766 28339
spec 31778 36232 31783
refl 36764
law 36769
subst 36767 36763 36234 36768 36770
spec 31778 36692 31783
subst 36762 36764 36235 36771 36772
refl 36758
law 36774
subst 36761 36757 36235 36773 36775
+ 486 17202
+ 317 17206
= 36777 36778
spec 31781 490 31782
spec 36779 36693 36780
subst 36756 36758 36590 36776 36781
refl 36752
law 36783
subst 36755 36751 36590 36782 36784
spec 36779 36694 36780
subst 36750 36752 36591 36785 36786
refl 36746
law 36788
subst 36749 36745 36591 36787 36789
spec 31790 36695 31791
subst 36744 36746 36592 36790 36791
refl 36740
law 36793
subst 36743 36739 36592 36792 36794
spec 31790 36696 31791
subst 36738 36740 36593 36795 36796
refl 36734
law 36798
subst 36737 36733 36593 36797 36799
+ 486 17186
+ 1923 17206
= 36801 36802
spec 31781 13403 31782
spec 36803 36697 36804
subst 36732 36734 36594 36800 36805
refl 36728
law 36807
subst 36731 36727 36594 36806 36808
spec 36803 36698 36804
subst 36726 36728 36595 36809 36810
refl 36722
law 36812
subst 36725 36721 36595 36811 36813
spec 31813 36699 31814
subst 36720 36722 36596 36814 36815
refl 36716
law 36817
subst 36719 36715 36596 36816 36818
spec 31813 36700 31814
subst 36714 36716 36597 36819 36820
+ 36262 36281
+ 317 36822
+ 36283 36302
+ 486 36824
= 36825 17206
= 36824 0
+ 307 36231
+ 307 36828
+ 490 36829
+ 490 36830
+ 312 36831
+ 312 36832
+ 13403 36833
+ 13403 36834
+ 313 36835
+ 313 36836
+ 317 36837
+ 306 36309
+ 306 36839
+ 317 36840
+ 317 36841
+ 307 36842
+ 307 36843
+ 1923 36844
+ 1923 36845
+ 312 36846
+ 312 36847
+ 486 36848
= 36849 0
+ 317 36836
+ 313 36851
+ 486 36847
+ 312 36853
= 36854 31754
= 36853 0
+ 317 36835
+ 313 36857
+ 486 36846
+ 312 36859
= 36860 31754
= 36859 0
+ 317 36834
+ 13403 36863
+ 486 36845
+ 1923 36865
= 36866 17186
= 36865 0
+ 317 36833
+ 13403 36869
+ 486 36844
+ 1923 36871
= 36872 17186
= 36871 0
+ 317 36832
+ 312 36875
+ 486 36843
+ 307 36877
= 36878 31774
= 36877 0
+ 317 36831
+ 312 36881
+ 486 36842
+ 307 36883
= 36884 31774
= 36883 0
+ 317 36830
+ 490 36887
+ 486 36841
+ 317 36889
= 36890 17202
= 36889 0
+ 317 36829
+ 490 36893
+ 486 36840
+ 317 36895
= 36896 17202
= 36895 0
+ 317 36828
+ 307 36899
+ 486 36839
+ 306 36901
= 36902 28339
spec 31778 36231 31783
refl 36900
law 36905
subst 36903 36899 36692 36904 36906
spec 31778 36828 31783
subst 36898 36900 36693 36907 36908
refl 36894
law 36910
subst 36897 36893 36693 36909 36911
spec 36779 36829 36780
subst 36892 36894 36694 36912 36913
refl 36888
law 36915
subst 36891 36887 36694 36914 36916
spec 36779 36830 36780
subst 36886 36888 36695 36917 36918
refl 36882
law 36920
subst 36885 36881 36695 36919 36921
spec 31790 36831 31791
subst 36880 36882 36696 36922 36923
refl 36876
law 36925
subst 36879 36875 36696 36924 36926
spec 31790 36832 31791
subst 36874 36876 36697 36927 36928
refl 36870
law 36930
subst 36873 36869 36697 36929 36931
spec 36803 36833 36804
subst 36868 36870 36698 36932 36933
refl 36864
law 36935
subst 36867 36863 36698 36934 36936
spec 36803 36834 36804
subst 36862 36864 36699 36937 36938
refl 36858
law 36940
subst 36861 36857 36699 36939 36941
spec 31813 36835 31814
subst 36856 36858 36700 36942 36943
refl 36852
law 36945
subst 36855 36851 36700 36944 36946
spec 31813 36836 31814
subst 36850 36852 36701 36947 36948
+ 30235 36281
+ 317 36950
+ 28710 36302
+ 486 36952
= 36953 17206
= 36952 0
+ 307 36230
+ 307 36956
+ 490 36957
+ 490 36958
+ 312 36959
+ 312 36960
+ 13403 36961
+ 13403 36962
+ 313 36963
+ 313 36964
+ 317 36965
+ 306 36308
+ 306 36967
+ 317 36968
+ 317 36969
+ 307 36970
+ 307 36971
+ 1923 36972
+ 1923 36973
+ 312 36974
+ 312 36975
+ 486 36976
= 36977 0
+ 317 36964
+ 313 36979
+ 486 36975
+ 312 36981
= 36982 31754
= 36981 0
+ 317 36963
+ 313 36985
+ 486 36974
+ 312 36987
= 36988 31754
= 36987 0
+ 317 36962
+ 13403 36991
+ 486 36973
+ 1923 36993
= 36994 17186
= 36993 0
+ 317 36961
+ 13403 36997
+ 486 36972
+ 1923 36999
= 37000 17186
= 36999 0
+ 317 36960
+ 312 37003
+ 486 36971
+ 307 37005
= 37006 31774
= 37005 0
+ 317 36959
+ 312 37009
+ 486 36970
+ 307 37011
= 37012 31774
= 37011 0
+ 317 36958
+ 490 37015
+ 486 36969
+ 317 37017
= 37018 17202
= 37017 0
+ 317 36957
+ 490 37021
+ 486 36968
+ 317 37023
= 37024 17202
= 37023 0
+ 317 36956
+ 307 37027
+ 486 36967
+ 306 37029
= 37030 28339
spec 31778 36230 31783
refl 37028
law 37033
subst 37031 37027 36828 37032 37034
spec 31778 36956 31783
subst 37026 37028 36829 37035 37036
refl 37022
law 37038
subst 37025 37021 36829 37037 37039
spec 36779 36957 36780
subst 37020 37022 36830 37040 37041
refl 37016
law 37043
subst 37019 37015 36830 37042 37044
spec 36779 36958 36780
subst 37014 37016 36831 37045 37046
refl 37010
law 37048
subst 37013 37009 36831 37047 37049
spec 31790 36959 31791
subst 37008 37010 36832 37050 37051
refl 37004
law 37053
subst 37007 37003 36832 37052 37054
spec 31790 36960 31791
subst 37002 37004 36833 37055 37056
refl 36998
law 37058
subst 37001 36997 36833 37057 37059
spec 36803 36961 36804
subst 36996 36998 36834 37060 37061
refl 36992
law 37063
subst 36995 36991 36834 37062 37064
spec 36803 36962 36804
subst 36990 36992 36835 37065 37066
refl 36986
law 37068
subst 36989 36985 36835 37067 37069
spec 31813 36963 31814
subst 36984 36986 36836 37070 37071
refl 36980
law 37073
subst 36983 36979 36836 37072 37074
spec 31813 36964 31814
subst 36978 36980 36837 37075 37076
+ 317 36281
+ 317 37078
+ 486 36302
+ 486 37080
= 37081 17206
= 37080 0
+ 317 36280
+ 313 37084
+ 486 36301
+ 312 37086
= 37087 31754
= 37086 0
+ 317 36279
+ 313 37090
+ 486 36300
+ 312 37092
= 37093 31754
= 37092 0
+ 317 36278
+ 13403 37096
+ 486 36299
+ 1923 37098
= 37099 17186
= 37098 0
+ 317 36277
+ 13403 37102
+ 486 36298
+ 1923 37104
= 37105 17186
= 37104 0
+ 317 36276
+ 312 37108
+ 486 36297
+ 307 37110
= 37111 31774
= 37110 0
+ 317 36275
+ 312 37114
+ 486 36296
+ 307 37116
= 37117 31774
= 37116 0
+ 317 36274
+ 490 37120
+ 486 36295
+ 317 37122
= 37123 17202
= 37122 0
+ 317 36273
+ 490 37126
+ 486 36294
+ 317 37128
= 37129 17202
= 37128 0
+ 317 36272
+ 307 37132
+ 486 36293
+ 306 37134
= 37135 28339
spec 31778 28657 31783
refl 37133
law 37138
subst 37136 37132 36956 37137 37139
spec 31778 36272 31783
subst 37131 37133 36957 37140 37141
refl 37127
law 37143
subst 37130 37126 36957 37142 37144
spec 36779 36273 36780
subst 37125 37127 36958 37145 37146
refl 37121
law 37148
subst 37124 37120 36958 37147 37149
spec 36779 36274 36780
subst 37119 37121 36959 37150 37151
refl 37115
law 37153
subst 37118 37114 36959 37152 37154
spec 31790 36275 31791
subst 37113 37115 36960 37155 37156
refl 37109
law 37158
subst 37112 37108 36960 37157 37159
spec 31790 36276 31791
subst 37107 37109 36961 37160 37161
refl 37103
law 37163
subst 37106 37102 36961 37162 37164
spec 36803 36277 36804
subst 37101 37103 36962 37165 37166
refl 37097
law 37168
subst 37100 37096 36962 37167 37169
spec 36803 36278 36804
subst 37095 37097 36963 37170 37171
refl 37091
law 37173
subst 37094 37090 36963 37172 37174
spec 31813 36279 31814
subst 37089 37091 36964 37175 37176
refl 37085
law 37178
subst 37088 37084 36964 37177 37179
spec 31813 36280 31814
subst 37083 37085 36965 37180 37181
refl 37079
law 37183
subst 37082 37078 36965 37182 37184
spec 30439 36281 30440
subst 36955 37079 36966 37185 37186
subst 36955 36966 36837 37077 37187
refl 36951
law 37189
subst 36954 36950 36837 37188 37190
+ 36283 0
+ 486 30437
= 37192 37193
spec 30074 30235 30075
spec 37194 36281 37195
subst 36827 36951 36838 37191 37196
subst 36827 36838 36701 36949 37197
refl 36823
law 37199
subst 36826 36822 36701 37198 37200
+ 36284 0
+ 486 37192
= 37202 37203
spec 30074 36262 30075
spec 37204 36281 37205
subst 36691 36823 36702 37201 37206
subst 36691 36702 36597 36821 37207
refl 36687
law 37209
subst 36690 36686 36597 37208 37210
+ 36285 0
+ 2190 37202
= 37212 37213
spec 35333 36263 35334
spec 37214 36281 37215
subst 36589 36687 36598 37211 37216
subst 36589 36598 36483 36685 37217
refl 36585
law 37219
subst 36588 36584 36483 37218 37220
+ 36286 0
+ 2190 37212
= 37222 37223
spec 35333 36264 35334
spec 37224 36281 37225
subst 36475 36585 36484 37221 37226
subst 36475 36484 36453 36583 37227
refl 36471
law 37229
subst 36474 36470 36453 37228 37230
+ 36287 0
+ 13409 37222
= 37232 37233
spec 17343 36265 17344
spec 37234 36281 37235
subst 36451 36471 36454 37231 37236
subst 36451 36454 36421 36469 37237
refl 36447
law 37239
subst 36450 36446 36421 37238 37240
+ 36288 0
+ 13409 37232
= 37242 37243
spec 17343 36266 17344
spec 37244 36281 37245
subst 36419 36447 36422 37241 37246
subst 36419 36422 36397 36445 37247
refl 36415
law 37249
subst 36418 36414 36397 37248 37250
+ 36289 0
+ 490 37242
= 37252 37253
spec 35665 36267 35666
spec 37254 36281 37255
subst 36395 36415 36398 37251 37256
subst 36395 36398 36373 36413 37257
refl 36391
law 37259
subst 36394 36390 36373 37258 37260
+ 36290 0
+ 490 37252
= 37262 37263
spec 35665 36268 35666
spec 37264 36281 37265
subst 36371 36391 36374 37261 37266
subst 36371 36374 36349 36389 37267
refl 36367
law 37269
subst 36370 36366 36349 37268 37270
+ 36291 0
+ 490 37262
= 37272 37273
spec 35665 36269 35666
spec 37274 36281 37275
subst 36347 36367 36350 37271 37276
subst 36347 36350 36306 36365 37277
refl 36343
law 37279
subst 36346 36342 36306 37278 37280
+ 36292 0
+ 490 37272
= 37282 37283
spec 35665 36270 35666
spec 37284 36281 37285
subst 36304 36343 36307 37281 37286
subst 36304 36307 36251 36341 37287
+ 36271 338
+ 36292 36258
= 37290 37282
= 36258 0
+ 312 29044
+ 313 37293
+ 490 29044
+ 490 37295
+ 312 37296
+ 13403 37297
+ 13403 37298
+ 313 37299
+ 37294 37300
+ 307 29047
+ 312 37302
+ 317 29047
+ 317 37304
+ 307 37305
+ 1923 37306
+ 1923 37307
+ 312 37308
+ 37303 37309
= 37310 0
+ 37293 37300
+ 313 37312
+ 37302 37309
+ 312 37314
= 37315 31754
= 37314 0
+ 13403 36276
+ 13403 37318
+ 313 37319
+ 312 37320
+ 1923 36297
+ 1923 37322
+ 312 37323
+ 307 37324
= 37325 0
+ 312 37319
+ 313 37327
+ 307 37323
+ 312 37329
= 37330 31754
= 37329 0
+ 312 37318
+ 13403 37333
+ 307 37322
+ 1923 37335
= 37336 17186
+ 307 17186
+ 1923 31774
= 37338 37339
spec 35732 13403 35733
spec 37340 36276 37341
refl 37334
law 37343
subst 37337 37333 36278 37342 37344
spec 37340 37318 37341
subst 37332 37334 36279 37345 37346
refl 37328
law 37348
subst 37331 37327 36279 37347 37349
+ 307 31754
= 37351 35751
spec 35732 313 35733
spec 37352 37319 37353
subst 37326 37328 36280 37350 37354
+ 29044 37300
+ 312 37356
+ 29047 37309
+ 307 37358
= 37359 31774
= 37358 0
+ 490 36272
+ 490 37362
+ 312 37363
+ 13403 37364
+ 13403 37365
+ 313 37366
+ 307 37367
+ 317 36293
+ 317 37369
+ 307 37370
+ 1923 37371
+ 1923 37372
+ 312 37373
+ 306 37374
= 37375 0
+ 307 37366
+ 313 37377
+ 306 37373
+ 312 37379
= 37380 31754
= 37379 0
+ 307 37365
+ 13403 37383
+ 306 37372
+ 1923 37385
= 37386 17186
= 37385 0
+ 307 37364
+ 13403 37389
+ 306 37371
+ 1923 37391
= 37392 17186
= 37391 0
+ 307 37363
+ 312 37395
+ 306 37370
+ 307 37397
= 37398 31774
= 37397 0
+ 307 37362
+ 490 37401
+ 306 37369
+ 317 37403
= 37404 17202
+ 306 17202
+ 317 28339
= 37406 37407
spec 28346 490 28347
spec 37408 36272 37409
refl 37402
law 37411
subst 37405 37401 36274 37410 37412
spec 37408 37362 37409
subst 37400 37402 36275 37413 37414
refl 37396
law 37416
subst 37399 37395 36275 37415 37417
spec 33028 37363 33029
subst 37394 37396 36276 37418 37419
refl 37390
law 37421
subst 37393 37389 36276 37420 37422
+ 306 17186
+ 1923 28339
= 37424 37425
spec 28346 13403 28347
spec 37426 37364 37427
subst 37388 37390 37318 37423 37428
refl 37384
law 37430
subst 37387 37383 37318 37429 37431
spec 37426 37365 37427
subst 37382 37384 37319 37432 37433
refl 37378
law 37435
subst 37381 37377 37319 37434 37436
spec 33050 37366 33051
subst 37376 37378 37320 37437 37438
+ 306 37300
+ 307 37440
+ 412 37309
+ 306 37442
= 37443 28339
= 37442 0
+ 306 37299
+ 313 37446
+ 412 37308
+ 312 37448
= 37449 31754
= 37448 0
+ 306 37298
+ 13403 37452
+ 412 37307
+ 1923 37454
= 37455 17186
= 37454 0
+ 306 37297
+ 13403 37458
+ 412 37306
+ 1923 37460
= 37461 17186
= 37460 0
+ 306 37296
+ 312 37464
+ 412 37305
+ 307 37466
= 37467 31774
= 37466 0
+ 306 37295
+ 490 37470
+ 412 37304
+ 317 37472
= 37473 17202
= 37472 0
+ 306 29044
+ 490 37476
+ 412 29047
+ 317 37478
= 37479 17202
spec 29314 306 29315
refl 37477
law 37482
subst 37480 37476 36272 37481 37483
+ 412 17202
+ 317 28343
= 37485 37486
spec 28396 490 28397
spec 37487 29044 37488
subst 37475 37477 37362 37484 37489
refl 37471
law 37491
subst 37474 37470 37362 37490 37492
spec 37487 37295 37488
subst 37469 37471 37363 37493 37494
refl 37465
law 37496
subst 37468 37464 37363 37495 37497
spec 33190 37296 33191
subst 37463 37465 37364 37498 37499
refl 37459
law 37501
subst 37462 37458 37364 37500 37502
+ 412 17186
+ 1923 28343
= 37504 37505
spec 28396 13403 28397
spec 37506 37297 37507
subst 37457 37459 37365 37503 37508
refl 37453
law 37510
subst 37456 37452 37365 37509 37511
spec 37506 37298 37507
subst 37451 37453 37366 37512 37513
refl 37447
law 37515
subst 37450 37446 37366 37514 37516
spec 33212 37299 33213
subst 37445 37447 37367 37517 37518
refl 37441
law 37520
subst 37444 37440 37367 37519 37521
+ 29047 0
= 37523 29313
spec 28606 306 28607
spec 37524 37300 37525
subst 37361 37441 37368 37522 37526
subst 37361 37368 37320 37439 37527
refl 37357
law 37529
subst 37360 37356 37320 37528 37530
+ 37302 0
+ 307 37523
= 37532 37533
+ 306 8
+ 37535 0
= 37536 35729
all 37537
spec 26 312 2377
spec 37538 29044 37539
spec 37534 37300 37540
subst 37317 37357 37321 37531 37541
subst 37317 37321 36280 37355 37542
refl 37313
law 37544
subst 37316 37312 36280 37543 37545
+ 37303 0
+ 312 37532
= 37547 37548
spec 33510 37293 33511
spec 37549 37300 37550
subst 37311 37313 36281 37546 37551
+ 37294 337
+ 37303 36257
= 37554 37547
= 36257 0
+ 13403 306
+ 13403 37557
+ 313 37558
+ 37559 32995
+ 1923 412
+ 1923 37561
+ 312 37562
+ 37563 33584
= 37564 0
+ 37558 32995
+ 313 37566
+ 37562 33584
+ 312 37568
= 37569 31754
= 37568 0
+ 37557 32995
+ 13403 37572
+ 37561 33584
+ 1923 37574
= 37575 17186
= 37574 0
+ 306 32995
+ 13403 37578
+ 412 33584
+ 1923 37580
= 37581 17186
= 37580 0
+ 306 32994
+ 312 37584
+ 412 33583
+ 307 37586
= 37587 31774
= 37586 0
+ 306 32993
+ 490 37590
+ 412 33582
+ 317 37592
= 37593 17202
= 37592 0
+ 490 308
+ 317 480
= 37597 17202
refl 37596
law 37599
subst 37598 308 29044 29177 37600
spec 37487 307 37488
subst 37595 37596 37295 37601 37602
refl 37591
law 37604
subst 37594 37590 37295 37603 37605
spec 37487 32993 37488
subst 37589 37591 37296 37606 37607
refl 37585
law 37609
subst 37588 37584 37296 37608 37610
spec 33190 32994 33191
subst 37583 37585 37297 37611 37612
refl 37579
law 37614
subst 37582 37578 37297 37613 37615
+ 37561 0
= 37617 37505
spec 17222 306 17223
spec 37618 32995 37619
subst 37577 37579 37298 37616 37620
refl 37573
law 37622
subst 37576 37572 37298 37621 37623
+ 37562 0
+ 1923 37617
= 37625 37626
spec 17222 37557 17223
spec 37627 32995 37628
subst 37571 37573 37299 37624 37629
refl 37567
law 37631
subst 37570 37566 37299 37630 37632
+ 37563 0
+ 312 37625
= 37634 37635
spec 33510 37558 33511
spec 37636 32995 37637
subst 37565 37567 37300 37633 37638
+ 37559 336
+ 37563 430
= 37641 37634
= 430 0
= 33799 0
+ 33502 32993
+ 33802 0
+ 307 17202
= 37646 37647
spec 37538 490 37539
spec 37648 32993 37649
= 33811 0
= 33816 37646
= 33810 0
+ 0 306
= 33820 37654
refl 33526
law 37656
subst 37655 75 490 17287 37657
* 128 28
+ 259 309
= 37659 37660
spec 33848 8 33849
spec 37661 20 37662
subst 37653 33526 32993 37658 37663
refl 33522
law 37665
subst 37652 33518 32993 37664 37666
+ 0 33810
= 33811 37668
* 20 28
+ 307 76
= 37670 37671
spec 33535 8 33536
spec 37672 20 37673
refl 33519
law 37675
subst 37669 33517 33502 37674 37676
subst 37651 33522 37645 37667 37677
* 1204 0
+ 76 309
= 37679 37680
* 151 0
+ 309 65
= 37682 37683
all 37684
spec 86 8 2377
spec 37685 20 37686
spec 37681 2232 37687
subst 37644 33519 37645 37678 37688
subst 37644 37645 32995 37650 37689
= 33868 37679
refl 33564
law 37692
subst 37691 21 2232 13366 37693
= 430 17827
refl 336
law 37696
subst 37695 21 2232 13366 37697
subst 37643 33564 33498 37694 37698
subst 37643 33498 32995 37690 37699
refl 37640
law 37701
subst 37642 336 32995 37700 37702
+ 0 430
= 36257 37704
= 36256 0
* 2233 2233
* 2243 2243
= 37708 0
+ 313 13403
+ 37710 37557
+ 312 1923
+ 37712 0
+ 312 17186
= 37713 37714
spec 33510 13403 33511
spec 37715 37557 37716
* 0 2233
* 128 2233
+ 37718 37719
* 8 2243
* 143 2243
+ 37721 37722
= 37723 0
+ 37710 37719
+ 37712 37722
= 37726 37713
= 37722 0
+ 309 306
+ 375 412
= 37730 29174
refl 37729
law 37732
subst 37731 309 13403 17281 37733
spec 33832 0 33833
spec 33847 128 37735
subst 37728 37729 37557 37734 37736
refl 37725
law 37738
subst 37727 37719 37557 37737 37739
+ 0 37722
= 37723 37741
spec 33547 128 33549
refl 37720
law 37744
subst 37742 37718 37710 37743 37745
subst 37724 37725 37711 37740 37746
* 2243 0
+ 65 372
= 37748 37749
spec 85 128 33558
spec 37750 2233 37751
subst 37709 37720 37711 37747 37752
subst 37709 37711 37559 37717 37753
* 2233 129
* 2243 270
= 37756 37748
refl 37755
law 37758
subst 37757 129 2233 13357 37759
* 0 270
= 36256 37761
refl 335
law 37763
subst 37762 129 2233 13357 37764
subst 37706 37755 37707 37760 37765
subst 37706 37707 37559 37754 37766
refl 337
law 37768
subst 37705 335 37559 37767 37769
subst 37556 37640 37560 37703 37770
subst 37556 37560 37300 37639 37771
refl 37553
law 37773
subst 37555 337 37300 37772 37774
+ 0 36257
= 36258 37776
= 36255 0
+ 29044 35688
+ 29047 35692
= 37780 0
+ 312 306
+ 313 37782
+ 307 37783
+ 307 412
+ 312 37785
+ 306 37786
= 37787 0
+ 307 37782
+ 313 37789
+ 306 37785
+ 312 37791
= 37792 31754
spec 33028 306 33029
refl 37790
law 37795
subst 37793 37789 37293 37794 37796
spec 33050 37782 33051
subst 37788 37790 37294 37797 37798
+ 306 35688
+ 307 37800
+ 412 35692
+ 306 37802
= 37803 28339
= 37802 0
+ 313 27352
+ 412 307
+ 312 37807
= 37808 31754
spec 29175 312 29176
refl 37806
law 37811
subst 37809 27352 37782 37810 37812
spec 33212 312 33213
subst 37805 37806 37783 37813 37814
refl 37801
law 37816
subst 37804 37800 37783 37815 37817
spec 37524 35688 37525
subst 37781 37801 37784 37818 37819
subst 37781 37784 37294 37799 37820
+ 29044 314
+ 29047 483
= 37823 37523
refl 37822
law 37825
subst 37824 314 35688 35882 37826
+ 0 483
= 36255 37828
refl 334
law 37830
subst 37829 308 29044 29177 37831
subst 37778 37822 37779 37827 37832
subst 37778 37779 37294 37821 37833
refl 338
law 37835
subst 37777 334 37294 37834 37836
subst 37292 37553 37301 37775 37837
subst 37292 37301 36281 37552 37838
refl 37289
law 37840
subst 37291 338 36281 37839 37841
+ 0 36258
= 36259 37843
= 36254 0
+ 1 36271
spec 6 36271 2377
+ 1 332
+ 1 36253
= 37849 5
= 36253 0
+ 13409 30235
+ 13454 37852
+ 70 37853
+ 70 37854
* 24322 37855
+ 2190 28710
+ 13409 37857
+ 490 37858
+ 490 37859
* 24322 37860
= 37861 0
+ 37855 37855
+ 37860 37860
= 37864 0
+ 37854 37855
+ 70 37866
+ 37859 37860
+ 490 37868
= 37869 31761
= 37868 0
+ 37853 37855
+ 70 37872
+ 37858 37860
+ 490 37874
= 37875 31761
= 37874 0
+ 70 36266
+ 70 37878
+ 13454 37879
+ 490 36287
+ 490 37881
+ 13409 37882
= 37883 0
+ 13454 37878
+ 70 37885
+ 13409 37881
+ 490 37887
= 37888 31761
+ 13409 31761
+ 490 17184
= 37890 37891
spec 36437 70 36438
spec 37892 36266 37893
refl 37886
law 37895
subst 37889 37885 36268 37894 37896
spec 37892 37878 37893
subst 37884 37886 36269 37897 37898
+ 37852 37855
+ 13454 37900
+ 37857 37860
+ 13409 37902
= 37903 17184
= 37902 0
+ 13454 36264
+ 70 37906
+ 70 37907
+ 13409 37908
+ 13409 36285
+ 490 37910
+ 490 37911
+ 2190 37912
= 37913 0
+ 13409 37907
+ 70 37915
+ 2190 37911
+ 490 37917
= 37918 31761
= 37917 0
+ 13409 37906
+ 70 37921
+ 2190 37910
+ 490 37923
= 37924 31761
spec 35305 36264 35306
refl 37922
law 37927
subst 37925 37921 36266 37926 37928
+ 2190 31761
+ 490 17232
= 37930 37931
spec 17328 70 17329
spec 37932 37906 37933
subst 37920 37922 37878 37929 37934
refl 37916
law 37936
subst 37919 37915 37878 37935 37937
spec 37932 37907 37933
subst 37914 37916 37879 37938 37939
+ 30235 37855
+ 13409 37941
+ 28710 37860
+ 2190 37943
= 37944 17232
= 37943 0
+ 13409 36262
+ 13454 37947
+ 70 37948
+ 70 37949
+ 317 37950
+ 2190 36283
+ 13409 37952
+ 490 37953
+ 490 37954
+ 486 37955
= 37956 0
+ 317 37949
+ 70 37958
+ 486 37954
+ 490 37960
= 37961 31761
= 37960 0
+ 317 37948
+ 70 37964
+ 486 37953
+ 490 37966
= 37967 31761
= 37966 0
+ 317 37947
+ 13454 37970
+ 486 37952
+ 13409 37972
= 37973 17184
+ 486 17232
+ 2190 17206
= 37975 37976
spec 31781 13409 31782
spec 37977 36262 37978
refl 37971
law 37980
subst 37974 37970 36264 37979 37981
+ 486 17184
+ 13409 17206
= 37983 37984
spec 31781 13454 31782
spec 37985 37947 37986
subst 37969 37971 37906 37982 37987
refl 37965
law 37989
subst 37968 37964 37906 37988 37990
spec 31799 37948 31800
subst 37963 37965 37907 37991 37992
refl 37959
law 37994
subst 37962 37958 37907 37993 37995
spec 31799 37949 31800
subst 37957 37959 37908 37996 37997
+ 317 37855
+ 317 37999
+ 486 37860
+ 486 38001
= 38002 17206
= 38001 0
+ 317 37854
+ 70 38005
+ 486 37859
+ 490 38007
= 38008 31761
= 38007 0
+ 317 37853
+ 70 38011
+ 486 37858
+ 490 38013
= 38014 31761
= 38013 0
+ 317 37852
+ 13454 38017
+ 486 37857
+ 13409 38019
= 38020 17184
spec 37977 30235 37978
refl 38018
law 38023
subst 38021 38017 37947 38022 38024
spec 37985 37852 37986
subst 38016 38018 37948 38025 38026
refl 38012
law 38028
subst 38015 38011 37948 38027 38029
spec 31799 37853 31800
subst 38010 38012 37949 38030 38031
refl 38006
law 38033
subst 38009 38005 37949 38032 38034
spec 31799 37854 31800
subst 38004 38006 37950 38035 38036
refl 38000
law 38038
subst 38003 37999 37950 38037 38039
spec 30439 37855 30440
subst 37946 38000 37951 38040 38041
subst 37946 37951 37908 37998 38042
refl 37942
law 38044
subst 37945 37941 37908 38043 38045
+ 37857 0
+ 2190 30437
= 38047 38048
spec 35333 30235 35334
spec 38049 37855 38050
subst 37905 37942 37909 38046 38051
subst 37905 37909 37879 37940 38052
refl 37901
law 38054
subst 37904 37900 37879 38053 38055
+ 37858 0
+ 13409 38047
= 38057 38058
spec 17343 37852 17344
spec 38059 37855 38060
subst 37877 37901 37880 38056 38061
subst 37877 37880 36269 37899 38062
refl 37873
law 38064
subst 37876 37872 36269 38063 38065
+ 37859 0
+ 490 38057
= 38067 38068
spec 35665 37853 35666
spec 38069 37855 38070
subst 37871 37873 36270 38066 38071
refl 37867
law 38073
subst 37870 37866 36270 38072 38074
+ 37860 0
+ 490 38067
= 38076 38077
spec 35665 37854 35666
spec 38078 37855 38079
subst 37865 37867 36271 38075 38080
* 57 37855
+ 38082 38082
* 57 37860
+ 38084 38084
= 38085 0
+ 37855 38082
+ 37860 38084
= 38088 38076
= 38084 0
* 57 37854
+ 35764 38091
* 57 37859
+ 35767 38093
= 38094 0
+ 70 38091
+ 490 38093
= 38097 31761
= 38093 0
* 57 37853
+ 35764 38100
* 57 37858
+ 35767 38102
= 38103 0
+ 70 38100
+ 490 38102
= 38106 31761
= 38102 0
* 57 13454
* 57 37852
+ 38109 38110
* 57 13409
* 57 37857
+ 38112 38113
= 38114 0
+ 13454 38110
+ 13409 38113
= 38117 17184
= 38113 0
* 57 30235
+ 38112 38120
* 57 28710
+ 30116 38122
= 38123 0
+ 13409 38120
+ 2190 38122
= 38126 17232
= 38122 0
+ 30097 30097
+ 29551 29551
= 38130 0
+ 317 30097
+ 486 29551
= 38133 17206
refl 38132
law 38135
subst 38134 30097 317 30197 38136
+ 0 29551
= 38130 38138
refl 38129
law 38140
subst 38139 30097 317 30197 38141
subst 38131 38132 30235 38137 38142
spec 30204 317 30205
subst 38128 38129 30235 38143 38144
refl 38125
law 38146
subst 38127 38120 30235 38145 38147
+ 0 38122
= 38123 38149
spec 62 13409 2377
refl 38121
law 38152
subst 38150 38112 13409 38151 38153
subst 38124 38125 37852 38148 38154
* 57 17232
+ 30116 61
= 38156 38157
spec 23807 13409 23808
spec 38158 30235 38159
subst 38119 38121 37852 38155 38160
refl 38116
law 38162
subst 38118 38110 37852 38161 38163
+ 0 38113
= 38114 38165
spec 62 13454 2377
refl 38111
law 38168
subst 38166 38109 13454 38167 38169
subst 38115 38116 37853 38164 38170
* 57 17184
+ 38112 61
= 38172 38173
spec 23807 13454 23808
spec 38174 37852 38175
subst 38108 38111 37853 38171 38176
refl 38105
law 38178
subst 38107 38100 37853 38177 38179
+ 0 38102
= 38103 38181
refl 38101
law 38183
subst 38182 35764 70 35790 38184
subst 38104 38105 37854 38180 38185
* 57 31761
+ 35767 61
= 38187 38188
spec 23807 70 23808
spec 38189 37853 38190
subst 38099 38101 37854 38186 38191
refl 38096
law 38193
subst 38098 38091 37854 38192 38194
+ 0 38093
= 38094 38196
refl 38092
law 38198
subst 38197 35764 70 35790 38199
subst 38095 38096 37855 38195 38200
spec 38189 37854 38190
subst 38090 38092 37855 38201 38202
refl 38087
law 38204
subst 38089 38082 37855 38203 38205
+ 0 38084
= 38085 38207
refl 38083
law 38209
subst 38208 38082 37855 38203 38210
subst 38086 38087 37863 38206 38211
spec 24350 37855 24356
subst 37862 38083 37863 38212 38213
subst 37862 37863 36271 38081 38214
* 24322 322
* 24322 492
= 38217 24327
= 492 0
+ 37853 35634
+ 37858 35636
= 38221 0
+ 70 37852
+ 70 38223
+ 13454 38224
+ 490 37857
+ 490 38226
+ 13409 38227
= 38228 0
+ 13454 38223
+ 70 38230
+ 13409 38226
+ 490 38232
= 38233 31761
spec 37892 37852 37893
refl 38231
law 38236
subst 38234 38230 37854 38235 38237
spec 37892 38223 37893
subst 38229 38231 37855 38238 38239
+ 37852 35634
+ 13454 38241
+ 37857 35636
+ 13409 38243
= 38244 17184
= 38243 0
+ 70 30235
+ 70 38247
+ 13409 38248
+ 490 28710
+ 490 38250
+ 2190 38251
= 38252 0
+ 13409 38247
+ 70 38254
+ 2190 38250
+ 490 38256
= 38257 31761
spec 37932 30235 37933
refl 38255
law 38260
subst 38258 38254 38223 38259 38261
spec 37932 38247 37933
subst 38253 38255 38224 38262 38263
+ 30235 35634
+ 13409 38265
+ 28710 35636
+ 2190 38267
= 38268 17232
= 38267 0
+ 70 317
+ 70 38271
+ 317 38272
+ 490 486
+ 490 38274
+ 486 38275
= 38276 0
+ 317 38271
+ 70 38278
+ 486 38274
+ 490 38280
= 38281 31761
spec 31799 317 31800
refl 38279
law 38284
subst 38282 38278 38247 38283 38285
spec 31799 38271 31800
subst 38277 38279 38248 38286 38287
+ 317 35634
+ 317 38289
+ 486 35636
+ 486 38291
= 38292 17206
= 38291 0
+ 317 70
+ 70 38295
+ 486 490
+ 490 38297
= 38298 31761
+ 0 486
= 17206 38300
spec 18 317 2377
spec 38301 70 38302
refl 38296
law 38304
subst 38299 38295 38271 38303 38305
spec 31799 70 31800
subst 38294 38296 38272 38306 38307
refl 38290
law 38309
subst 38293 38289 38272 38308 38310
spec 30439 35634 30440
subst 38270 38290 38273 38311 38312
subst 38270 38273 38248 38288 38313
refl 38266
law 38315
subst 38269 38265 38248 38314 38316
spec 38049 35634 38050
subst 38246 38266 38249 38317 38318
subst 38246 38249 38224 38264 38319
refl 38242
law 38321
subst 38245 38241 38224 38320 38322
spec 38059 35634 38060
subst 38222 38242 38225 38323 38324
subst 38222 38225 37855 38240 38325
+ 37853 321
+ 37858 491
= 38328 38057
refl 38327
law 38330
subst 38329 321 35634 35681 38331
+ 0 491
= 492 38333
= 489 0
+ 30235 17176
+ 28710 17179
= 38337 0
+ 13409 317
+ 13454 38339
+ 317 38340
+ 2190 486
+ 13409 38342
+ 486 38343
= 38344 0
+ 317 38339
+ 13454 38346
+ 486 38342
+ 13409 38348
= 38349 17184
spec 37977 317 37978
refl 38347
law 38352
subst 38350 38346 37852 38351 38353
spec 37985 38339 37986
subst 38345 38347 37853 38354 38355
+ 317 17176
+ 317 38357
+ 486 17179
+ 486 38359
= 38360 17206
= 38359 0
+ 317 13409
+ 13454 38363
+ 486 2190
+ 13409 38365
= 38366 17184
spec 38301 13409 38302
refl 38364
law 38369
subst 38367 38363 38339 38368 38370
spec 37985 13409 37986
subst 38362 38364 38340 38371 38372
refl 38358
law 38374
subst 38361 38357 38340 38373 38375
spec 30439 17176 30440
subst 38338 38358 38341 38376 38377
subst 38338 38341 37853 38356 38378
+ 30235 319
+ 28710 488
= 38381 30437
refl 38380
law 38383
subst 38382 319 17176 17255 38384
= 489 17259
refl 320
law 38387
subst 38386 318 30235 30349 38388
subst 38335 38380 38336 38385 38389
subst 38335 38336 37853 38379 38390
refl 322
law 38392
subst 38334 320 37853 38391 38393
subst 38219 38327 38220 38332 38394
subst 38219 38220 37855 38326 38395
refl 38216
law 38397
subst 38218 322 37855 38396 38398
* 0 492
= 36253 38400
refl 332
law 38402
subst 38401 305 24322 24415 38403
subst 37851 38216 37856 38399 38404
subst 37851 37856 36271 38215 38405
refl 37848
law 38407
subst 37850 332 36271 38406 38408
+ 0 36253
= 36254 38410
= 36252 0
+ 312 37295
+ 13403 38413
+ 313 38414
* 1 38415
spec 55 38415 2377
= 36252 54
= 484 0
+ 13403 37295
+ 38420 35688
+ 1923 37304
+ 38422 35692
= 38423 0
+ 313 38413
+ 13403 38425
+ 1923 31754
= 38427 37714
spec 17192 313 17193
spec 38428 38413 38429
+ 37295 35688
+ 13403 38431
+ 37304 35692
+ 1923 38433
= 38434 17186
= 38433 0
+ 490 37294
+ 317 37303
= 38438 0
+ 490 37293
+ 313 38440
+ 317 37302
+ 312 38442
= 38443 31754
+ 317 31774
= 38445 37647
spec 17209 312 17210
spec 38446 29044 38447
refl 38441
law 38449
subst 38444 38440 38413 38448 38450
+ 317 31754
+ 312 17202
= 38452 38453
spec 17209 313 17210
spec 38454 37293 38455
subst 38439 38441 38425 38451 38456
+ 490 37779
+ 317 37780
= 38459 17202
refl 38458
law 38461
subst 38460 37779 37294 37821 38462
+ 37304 0
+ 317 37523
= 38464 38465
spec 35494 29044 35495
spec 38466 35688 38467
subst 38436 38458 38437 38463 38468
subst 38436 38437 38425 38457 38469
refl 38432
law 38471
subst 38435 38431 38425 38470 38472
+ 38422 0
+ 1923 38464
= 38474 38475
spec 17222 37295 17223
spec 38476 35688 38477
subst 38424 38432 38426 38473 38478
subst 38424 38426 38415 38430 38479
+ 38420 314
+ 38422 483
= 38482 38474
refl 38481
law 38484
subst 38483 314 35688 35882 38485
= 484 37828
= 482 0
+ 29044 13460
+ 29047 17178
= 38490 0
+ 490 306
+ 13403 38492
+ 307 38493
+ 317 412
+ 1923 38495
+ 306 38496
= 38497 0
+ 307 38492
+ 13403 38499
+ 306 38495
+ 1923 38501
= 38502 17186
spec 37408 306 37409
refl 38500
law 38505
subst 38503 38499 37295 38504 38506
spec 37426 38492 37427
subst 38498 38500 38420 38507 38508
+ 306 13460
+ 307 38510
+ 412 17178
+ 306 38512
= 38513 28339
= 38512 0
+ 306 490
+ 13403 38516
+ 412 317
+ 1923 38518
= 38519 17186
spec 29175 490 29176
refl 38517
law 38522
subst 38520 38516 38492 38521 38523
spec 37506 490 37507
subst 38515 38517 38493 38524 38525
refl 38511
law 38527
subst 38514 38510 38493 38526 38528
spec 37524 13460 37525
subst 38491 38511 38494 38529 38530
subst 38491 38494 38420 38509 38531
+ 29044 310
+ 29047 481
= 38534 37523
refl 38533
law 38536
subst 38535 310 13460 17292 38537
= 482 17354
refl 311
law 38540
subst 38539 308 29044 29177 38541
subst 38488 38533 38489 38538 38542
subst 38488 38489 38420 38532 38543
refl 315
law 38545
subst 38487 311 38420 38544 38546
subst 38419 38481 38421 38486 38547
subst 38419 38421 38415 38480 38548
refl 331
law 38550
subst 38418 315 38415 38549 38551
subst 38412 38416 1 38417 38552
refl 333
law 38554
subst 38411 331 1 38553 38555
subst 37845 37848 37846 38409 38556
subst 37845 37846 36271 37847 38557
refl 339
law 38559
subst 37844 333 36271 38558 38560
subst 36261 37289 36282 37842 38561
subst 36261 36282 36251 37288 38562
subst 36260 339 36251 38563 38560
+ 36281 36271
+ 36302 36292
= 38566 0
+ 36280 36271
+ 313 38568
+ 36301 36292
+ 312 38570
= 38571 31754
= 38570 0
+ 36279 36271
+ 313 38574
+ 36300 36292
+ 312 38576
= 38577 31754
= 38576 0
+ 13454 36242
+ 13454 38580
+ 70 38581
+ 70 38582
+ 70 38583
+ 70 38584
+ 13403 38585
+ 13409 36320
+ 13409 38587
+ 490 38588
+ 490 38589
+ 490 38590
+ 490 38591
+ 1923 38592
= 38593 0
+ 13403 38584
+ 70 38595
+ 1923 38591
+ 490 38597
= 38598 31761
= 38597 0
+ 13403 38583
+ 70 38601
+ 1923 38590
+ 490 38603
= 38604 31761
= 38603 0
+ 13403 38582
+ 70 38607
+ 1923 38589
+ 490 38609
= 38610 31761
= 38609 0
+ 13403 38581
+ 70 38613
+ 1923 38588
+ 490 38615
= 38616 31761
= 38615 0
+ 13403 38580
+ 13454 38619
+ 1923 38587
+ 13409 38621
= 38622 17184
spec 17188 36242 17194
refl 38620
law 38625
subst 38623 38619 36244 38624 38626
spec 17188 38580 17194
subst 38618 38620 36245 38627 38628
refl 38614
law 38630
subst 38617 38613 36245 38629 38631
+ 1923 31761
+ 490 17186
= 38633 38634
spec 17192 70 17193
spec 38635 38581 38636
subst 38612 38614 36246 38632 38637
refl 38608
law 38639
subst 38611 38607 36246 38638 38640
spec 38635 38582 38636
subst 38606 38608 36247 38641 38642
refl 38602
law 38644
subst 38605 38601 36247 38643 38645
spec 38635 38583 38636
subst 38600 38602 36248 38646 38647
refl 38596
law 38649
subst 38599 38595 36248 38648 38650
spec 38635 38584 38636
subst 38594 38596 36249 38651 38652
+ 36278 36271
+ 13403 38654
+ 36299 36292
+ 1923 38656
= 38657 17186
= 38656 0
+ 13454 36241
+ 13454 38660
+ 70 38661
+ 70 38662
+ 70 38663
+ 70 38664
+ 13403 38665
+ 13409 36319
+ 13409 38667
+ 490 38668
+ 490 38669
+ 490 38670
+ 490 38671
+ 1923 38672
= 38673 0
+ 13403 38664
+ 70 38675
+ 1923 38671
+ 490 38677
= 38678 31761
= 38677 0
+ 13403 38663
+ 70 38681
+ 1923 38670
+ 490 38683
= 38684 31761
= 38683 0
+ 13403 38662
+ 70 38687
+ 1923 38669
+ 490 38689
= 38690 31761
= 38689 0
+ 13403 38661
+ 70 38693
+ 1923 38668
+ 490 38695
= 38696 31761
= 38695 0
+ 13403 38660
+ 13454 38699
+ 1923 38667
+ 13409 38701
= 38702 17184
spec 17188 36241 17194
refl 38700
law 38705
subst 38703 38699 38580 38704 38706
spec 17188 38660 17194
subst 38698 38700 38581 38707 38708
refl 38694
law 38710
subst 38697 38693 38581 38709 38711
spec 38635 38661 38636
subst 38692 38694 38582 38712 38713
refl 38688
law 38715
subst 38691 38687 38582 38714 38716
spec 38635 38662 38636
subst 38686 38688 38583 38717 38718
refl 38682
law 38720
subst 38685 38681 38583 38719 38721
spec 38635 38663 38636
subst 38680 38682 38584 38722 38723
refl 38676
law 38725
subst 38679 38675 38584 38724 38726
spec 38635 38664 38636
subst 38674 38676 38585 38727 38728
+ 36277 36271
+ 13403 38730
+ 36298 36292
+ 1923 38732
= 38733 17186
= 38732 0
+ 13454 36240
+ 13454 38736
+ 70 38737
+ 70 38738
+ 70 38739
+ 70 38740
+ 312 38741
+ 13409 36318
+ 13409 38743
+ 490 38744
+ 490 38745
+ 490 38746
+ 490 38747
+ 307 38748
= 38749 0
+ 312 38740
+ 70 38751
+ 307 38747
+ 490 38753
= 38754 31761
= 38753 0
+ 312 38739
+ 70 38757
+ 307 38746
+ 490 38759
= 38760 31761
= 38759 0
+ 312 38738
+ 70 38763
+ 307 38745
+ 490 38765
= 38766 31761
= 38765 0
+ 312 38737
+ 70 38769
+ 307 38744
+ 490 38771
= 38772 31761
= 38771 0
+ 312 38736
+ 13454 38775
+ 307 38743
+ 13409 38777
= 38778 17184
+ 307 17184
+ 13409 31774
= 38780 38781
spec 35732 13454 35733
spec 38782 36240 38783
refl 38776
law 38785
subst 38779 38775 38660 38784 38786
spec 38782 38736 38783
subst 38774 38776 38661 38787 38788
refl 38770
law 38790
subst 38773 38769 38661 38789 38791
spec 35728 38737 35734
subst 38768 38770 38662 38792 38793
refl 38764
law 38795
subst 38767 38763 38662 38794 38796
spec 35728 38738 35734
subst 38762 38764 38663 38797 38798
refl 38758
law 38800
subst 38761 38757 38663 38799 38801
spec 35728 38739 35734
subst 38756 38758 38664 38802 38803
refl 38752
law 38805
subst 38755 38751 38664 38804 38806
spec 35728 38740 35734
subst 38750 38752 38665 38807 38808
+ 36276 36271
+ 312 38810
+ 36297 36292
+ 307 38812
= 38813 31774
= 38812 0
+ 13454 36239
+ 13454 38816
+ 70 38817
+ 70 38818
+ 70 38819
+ 70 38820
+ 312 38821
+ 13409 36317
+ 13409 38823
+ 490 38824
+ 490 38825
+ 490 38826
+ 490 38827
+ 307 38828
= 38829 0
+ 312 38820
+ 70 38831
+ 307 38827
+ 490 38833
= 38834 31761
= 38833 0
+ 312 38819
+ 70 38837
+ 307 38826
+ 490 38839
= 38840 31761
= 38839 0
+ 312 38818
+ 70 38843
+ 307 38825
+ 490 38845
= 38846 31761
= 38845 0
+ 312 38817
+ 70 38849
+ 307 38824
+ 490 38851
= 38852 31761
= 38851 0
+ 312 38816
+ 13454 38855
+ 307 38823
+ 13409 38857
= 38858 17184
spec 38782 36239 38783
refl 38856
law 38861
subst 38859 38855 38736 38860 38862
spec 38782 38816 38783
subst 38854 38856 38737 38863 38864
refl 38850
law 38866
subst 38853 38849 38737 38865 38867
spec 35728 38817 35734
subst 38848 38850 38738 38868 38869
refl 38844
law 38871
subst 38847 38843 38738 38870 38872
spec 35728 38818 35734
subst 38842 38844 38739 38873 38874
refl 38838
law 38876
subst 38841 38837 38739 38875 38877
spec 35728 38819 35734
subst 38836 38838 38740 38878 38879
refl 38832
law 38881
subst 38835 38831 38740 38880 38882
spec 35728 38820 35734
subst 38830 38832 38741 38883 38884
+ 36275 36271
+ 312 38886
+ 36296 36292
+ 307 38888
= 38889 31774
= 38888 0
+ 13454 36238
+ 13454 38892
+ 70 38893
+ 70 38894
+ 70 38895
+ 70 38896
+ 490 38897
+ 13409 36316
+ 13409 38899
+ 490 38900
+ 490 38901
+ 490 38902
+ 490 38903
+ 317 38904
= 38905 0
+ 490 38896
+ 70 38907
+ 317 38903
+ 490 38909
= 38910 31761
= 38909 0
+ 490 38895
+ 70 38913
+ 317 38902
+ 490 38915
= 38916 31761
= 38915 0
+ 490 38894
+ 70 38919
+ 317 38901
+ 490 38921
= 38922 31761
= 38921 0
+ 490 38893
+ 70 38925
+ 317 38900
+ 490 38927
= 38928 31761
= 38927 0
+ 490 38892
+ 13454 38931
+ 317 38899
+ 13409 38933
= 38934 17184
spec 17204 36238 17211
refl 38932
law 38937
subst 38935 38931 38816 38936 38938
spec 17204 38892 17211
subst 38930 38932 38817 38939 38940
refl 38926
law 38942
subst 38929 38925 38817 38941 38943
+ 317 31761
+ 490 17202
= 38945 38946
spec 17209 70 17210
spec 38947 38893 38948
subst 38924 38926 38818 38944 38949
refl 38920
law 38951
subst 38923 38919 38818 38950 38952
spec 38947 38894 38948
subst 38918 38920 38819 38953 38954
refl 38914
law 38956
subst 38917 38913 38819 38955 38957
spec 38947 38895 38948
subst 38912 38914 38820 38958 38959
refl 38908
law 38961
subst 38911 38907 38820 38960 38962
spec 38947 38896 38948
subst 38906 38908 38821 38963 38964
+ 36274 36271
+ 490 38966
+ 36295 36292
+ 317 38968
= 38969 17202
= 38968 0
+ 13454 36237
+ 13454 38972
+ 70 38973
+ 70 38974
+ 70 38975
+ 70 38976
+ 490 38977
+ 13409 36315
+ 13409 38979
+ 490 38980
+ 490 38981
+ 490 38982
+ 490 38983
+ 317 38984
= 38985 0
+ 490 38976
+ 70 38987
+ 317 38983
+ 490 38989
= 38990 31761
= 38989 0
+ 490 38975
+ 70 38993
+ 317 38982
+ 490 38995
= 38996 31761
= 38995 0
+ 490 38974
+ 70 38999
+ 317 38981
+ 490 39001
= 39002 31761
= 39001 0
+ 490 38973
+ 70 39005
+ 317 38980
+ 490 39007
= 39008 31761
= 39007 0
+ 490 38972
+ 13454 39011
+ 317 38979
+ 13409 39013
= 39014 17184
spec 17204 36237 17211
refl 39012
law 39017
subst 39015 39011 38892 39016 39018
spec 17204 38972 17211
subst 39010 39012 38893 39019 39020
refl 39006
law 39022
subst 39009 39005 38893 39021 39023
spec 38947 38973 38948
subst 39004 39006 38894 39024 39025
refl 39000
law 39027
subst 39003 38999 38894 39026 39028
spec 38947 38974 38948
subst 38998 39000 38895 39029 39030
refl 38994
law 39032
subst 38997 38993 38895 39031 39033
spec 38947 38975 38948
subst 38992 38994 38896 39034 39035
refl 38988
law 39037
subst 38991 38987 38896 39036 39038
spec 38947 38976 38948
subst 38986 38988 38897 39039 39040
+ 36273 36271
+ 490 39042
+ 36294 36292
+ 317 39044
= 39045 17202
= 39044 0
+ 13409 36234
+ 13409 39048
+ 13454 39049
+ 13454 39050
+ 70 39051
+ 70 39052
+ 70 39053
+ 70 39054
+ 307 39055
+ 2190 36312
+ 2190 39057
+ 13409 39058
+ 13409 39059
+ 490 39060
+ 490 39061
+ 490 39062
+ 490 39063
+ 306 39064
= 39065 0
+ 307 39054
+ 70 39067
+ 306 39063
+ 490 39069
= 39070 31761
= 39069 0
+ 307 39053
+ 70 39073
+ 306 39062
+ 490 39075
= 39076 31761
= 39075 0
+ 307 39052
+ 70 39079
+ 306 39061
+ 490 39081
= 39082 31761
= 39081 0
+ 307 39051
+ 70 39085
+ 306 39060
+ 490 39087
= 39088 31761
= 39087 0
+ 307 39050
+ 13454 39091
+ 306 39059
+ 13409 39093
= 39094 17184
= 39093 0
+ 307 39049
+ 13454 39097
+ 306 39058
+ 13409 39099
= 39100 17184
= 39099 0
+ 307 39048
+ 13409 39103
+ 306 39057
+ 2190 39105
= 39106 17232
+ 306 17232
+ 2190 28339
= 39108 39109
spec 28346 13409 28347
spec 39110 36234 39111
refl 39104
law 39113
subst 39107 39103 36236 39112 39114
spec 39110 39048 39111
subst 39102 39104 36237 39115 39116
refl 39098
law 39118
subst 39101 39097 36237 39117 39119
+ 306 17184
+ 13409 28339
= 39121 39122
spec 28346 13454 28347
spec 39123 39049 39124
subst 39096 39098 38972 39120 39125
refl 39092
law 39127
subst 39095 39091 38972 39126 39128
spec 39123 39050 39124
subst 39090 39092 38973 39129 39130
refl 39086
law 39132
subst 39089 39085 38973 39131 39133
spec 33036 39051 33037
subst 39084 39086 38974 39134 39135
refl 39080
law 39137
subst 39083 39079 38974 39136 39138
spec 33036 39052 33037
subst 39078 39080 38975 39139 39140
refl 39074
law 39142
subst 39077 39073 38975 39141 39143
spec 33036 39053 33037
subst 39072 39074 38976 39144 39145
refl 39068
law 39147
subst 39071 39067 38976 39146 39148
spec 33036 39054 33037
subst 39066 39068 38977 39149 39150
+ 36272 36271
+ 307 39152
+ 36293 36292
+ 306 39154
= 39155 28339
= 39154 0
+ 13409 36233
+ 13409 39158
+ 13454 39159
+ 13454 39160
+ 70 39161
+ 70 39162
+ 70 39163
+ 70 39164
+ 307 39165
+ 2190 36311
+ 2190 39167
+ 13409 39168
+ 13409 39169
+ 490 39170
+ 490 39171
+ 490 39172
+ 490 39173
+ 306 39174
= 39175 0
+ 307 39164
+ 70 39177
+ 306 39173
+ 490 39179
= 39180 31761
= 39179 0
+ 307 39163
+ 70 39183
+ 306 39172
+ 490 39185
= 39186 31761
= 39185 0
+ 307 39162
+ 70 39189
+ 306 39171
+ 490 39191
= 39192 31761
= 39191 0
+ 307 39161
+ 70 39195
+ 306 39170
+ 490 39197
= 39198 31761
= 39197 0
+ 307 39160
+ 13454 39201
+ 306 39169
+ 13409 39203
= 39204 17184
= 39203 0
+ 307 39159
+ 13454 39207
+ 306 39168
+ 13409 39209
= 39210 17184
= 39209 0
+ 307 39158
+ 13409 39213
+ 306 39167
+ 2190 39215
= 39216 17232
spec 39110 36233 39111
refl 39214
law 39219
subst 39217 39213 39048 39218 39220
spec 39110 39158 39111
subst 39212 39214 39049 39221 39222
refl 39208
law 39224
subst 39211 39207 39049 39223 39225
spec 39123 39159 39124
subst 39206 39208 39050 39226 39227
refl 39202
law 39229
subst 39205 39201 39050 39228 39230
spec 39123 39160 39124
subst 39200 39202 39051 39231 39232
refl 39196
law 39234
subst 39199 39195 39051 39233 39235
spec 33036 39161 33037
subst 39194 39196 39052 39236 39237
refl 39190
law 39239
subst 39193 39189 39052 39238 39240
spec 33036 39162 33037
subst 39188 39190 39053 39241 39242
refl 39184
law 39244
subst 39187 39183 39053 39243 39245
spec 33036 39163 33037
subst 39182 39184 39054 39246 39247
refl 39178
law 39249
subst 39181 39177 39054 39248 39250
spec 33036 39164 33037
subst 39176 39178 39055 39251 39252
+ 28657 36271
+ 307 39254
+ 28694 36292
+ 306 39256
= 39257 28339
= 39256 0
+ 317 33583
+ 317 39260
+ 13409 39261
+ 13409 39262
+ 13454 39263
+ 13454 39264
+ 70 39265
+ 70 39266
+ 70 39267
+ 70 39268
+ 306 39269
+ 486 33587
+ 486 39271
+ 2190 39272
+ 2190 39273
+ 13409 39274
+ 13409 39275
+ 490 39276
+ 490 39277
+ 490 39278
+ 490 39279
+ 412 39280
= 39281 0
+ 306 39268
+ 70 39283
+ 412 39279
+ 490 39285
= 39286 31761
= 39285 0
+ 306 39267
+ 70 39289
+ 412 39278
+ 490 39291
= 39292 31761
= 39291 0
+ 306 39266
+ 70 39295
+ 412 39277
+ 490 39297
= 39298 31761
= 39297 0
+ 306 39265
+ 70 39301
+ 412 39276
+ 490 39303
= 39304 31761
= 39303 0
+ 306 39264
+ 13454 39307
+ 412 39275
+ 13409 39309
= 39310 17184
= 39309 0
+ 306 39263
+ 13454 39313
+ 412 39274
+ 13409 39315
= 39316 17184
= 39315 0
+ 306 39262
+ 13409 39319
+ 412 39273
+ 2190 39321
= 39322 17232
= 39321 0
+ 306 39261
+ 13409 39325
+ 412 39272
+ 2190 39327
= 39328 17232
= 39327 0
+ 306 39260
+ 317 39331
+ 412 39271
+ 486 39333
= 39334 17206
= 39333 0
+ 306 33583
+ 317 39337
+ 412 33587
+ 486 39339
= 39340 17206
= 39339 0
+ 306 33582
+ 317 39343
+ 412 33586
+ 486 39345
= 39346 17206
+ 412 17206
+ 486 28343
= 39348 39349
spec 28396 317 28397
spec 39350 306 39351
refl 39344
law 39353
subst 39347 39343 36230 39352 39354
spec 39350 33582 39351
subst 39342 39344 36231 39355 39356
refl 39338
law 39358
subst 39341 39337 36231 39357 39359
spec 39350 33583 39351
subst 39336 39338 36232 39360 39361
refl 39332
law 39363
subst 39335 39331 36232 39362 39364
spec 39350 39260 39351
subst 39330 39332 36233 39365 39366
refl 39326
law 39368
subst 39329 39325 36233 39367 39369
+ 412 17232
+ 2190 28343
= 39371 39372
spec 28396 13409 28397
spec 39373 39261 39374
subst 39324 39326 39158 39370 39375
refl 39320
law 39377
subst 39323 39319 39158 39376 39378
spec 39373 39262 39374
subst 39318 39320 39159 39379 39380
refl 39314
law 39382
subst 39317 39313 39159 39381 39383
+ 412 17184
+ 13409 28343
= 39385 39386
spec 28396 13454 28397
spec 39387 39263 39388
subst 39312 39314 39160 39384 39389
refl 39308
law 39391
subst 39311 39307 39160 39390 39392
spec 39387 39264 39388
subst 39306 39308 39161 39393 39394
refl 39302
law 39396
subst 39305 39301 39161 39395 39397
spec 33198 39265 33199
subst 39300 39302 39162 39398 39399
refl 39296
law 39401
subst 39299 39295 39162 39400 39402
spec 33198 39266 33199
subst 39294 39296 39163 39403 39404
refl 39290
law 39406
subst 39293 39289 39163 39405 39407
spec 33198 39267 33199
subst 39288 39290 39164 39408 39409
refl 39284
law 39411
subst 39287 39283 39164 39410 39412
spec 33198 39268 33199
subst 39282 39284 39165 39413 39414
+ 306 36271
+ 306 39416
+ 412 36292
+ 412 39418
= 39419 28343
= 39418 0
+ 306 36270
+ 70 39422
+ 412 36291
+ 490 39424
= 39425 31761
= 39424 0
+ 306 36269
+ 70 39428
+ 412 36290
+ 490 39430
= 39431 31761
= 39430 0
+ 306 36268
+ 70 39434
+ 412 36289
+ 490 39436
= 39437 31761
= 39436 0
+ 306 36267
+ 70 39440
+ 412 36288
+ 490 39442
= 39443 31761
= 39442 0
+ 306 36266
+ 13454 39446
+ 412 36287
+ 13409 39448
= 39449 17184
= 39448 0
+ 306 36265
+ 13454 39452
+ 412 36286
+ 13409 39454
= 39455 17184
= 39454 0
+ 306 36264
+ 13409 39458
+ 412 36285
+ 2190 39460
= 39461 17232
= 39460 0
+ 306 36263
+ 13409 39464
+ 412 36284
+ 2190 39466
= 39467 17232
= 39466 0
+ 306 36262
+ 317 39470
+ 412 36283
+ 486 39472
= 39473 17206
= 39472 0
+ 306 30235
+ 317 39476
+ 412 28710
+ 486 39478
= 39479 17206
= 39478 0
+ 306 317
+ 317 39482
+ 412 486
+ 486 39484
= 39485 17206
spec 29175 317 29176
refl 39483
law 39488
subst 39486 39482 33582 39487 39489
spec 39350 317 39351
subst 39481 39483 33583 39490 39491
refl 39477
law 39493
subst 39480 39476 33583 39492 39494
spec 39350 30235 39351
subst 39475 39477 39260 39495 39496
refl 39471
law 39498
subst 39474 39470 39260 39497 39499
spec 39350 36262 39351
subst 39469 39471 39261 39500 39501
refl 39465
law 39503
subst 39468 39464 39261 39502 39504
spec 39373 36263 39374
subst 39463 39465 39262 39505 39506
refl 39459
law 39508
subst 39462 39458 39262 39507 39509
spec 39373 36264 39374
subst 39457 39459 39263 39510 39511
refl 39453
law 39513
subst 39456 39452 39263 39512 39514
spec 39387 36265 39388
subst 39451 39453 39264 39515 39516
refl 39447
law 39518
subst 39450 39446 39264 39517 39519
spec 39387 36266 39388
subst 39445 39447 39265 39520 39521
refl 39441
law 39523
subst 39444 39440 39265 39522 39524
spec 33198 36267 33199
subst 39439 39441 39266 39525 39526
refl 39435
law 39528
subst 39438 39434 39266 39527 39529
spec 33198 36268 33199
subst 39433 39435 39267 39530 39531
refl 39429
law 39533
subst 39432 39428 39267 39532 39534
spec 33198 36269 33199
subst 39427 39429 39268 39535 39536
refl 39423
law 39538
subst 39426 39422 39268 39537 39539
spec 33198 36270 33199
subst 39421 39423 39269 39540 39541
refl 39417
law 39543
subst 39420 39416 39269 39542 39544
spec 28697 36271 28698
subst 39259 39417 39270 39545 39546
subst 39259 39270 39165 39415 39547
refl 39255
law 39549
subst 39258 39254 39165 39548 39550
+ 36293 0
+ 306 28695
= 39552 39553
spec 28606 28657 28607
spec 39554 36271 39555
subst 39157 39255 39166 39551 39556
subst 39157 39166 39055 39253 39557
refl 39153
law 39559
subst 39156 39152 39055 39558 39560
+ 36294 0
+ 306 39552
= 39562 39563
spec 28606 36272 28607
spec 39564 36271 39565
subst 39047 39153 39056 39561 39566
subst 39047 39056 38977 39151 39567
refl 39043
law 39569
subst 39046 39042 38977 39568 39570
+ 36295 0
+ 317 39562
= 39572 39573
spec 35494 36273 35495
spec 39574 36271 39575
subst 38971 39043 38978 39571 39576
subst 38971 38978 38897 39041 39577
refl 38967
law 39579
subst 38970 38966 38897 39578 39580
+ 36296 0
+ 317 39572
= 39582 39583
spec 35494 36274 35495
spec 39584 36271 39585
subst 38891 38967 38898 39581 39586
subst 38891 38898 38821 38965 39587
refl 38887
law 39589
subst 38890 38886 38821 39588 39590
+ 36297 0
+ 307 39582
= 39592 39593
spec 37538 36275 37539
spec 39594 36271 39595
subst 38815 38887 38822 39591 39596
subst 38815 38822 38741 38885 39597
refl 38811
law 39599
subst 38814 38810 38741 39598 39600
+ 36298 0
+ 307 39592
= 39602 39603
spec 37538 36276 37539
spec 39604 36271 39605
subst 38735 38811 38742 39601 39606
subst 38735 38742 38665 38809 39607
refl 38731
law 39609
subst 38734 38730 38665 39608 39610
+ 36299 0
+ 1923 39602
= 39612 39613
spec 17222 36277 17223
spec 39614 36271 39615
subst 38659 38731 38666 39611 39616
subst 38659 38666 38585 38729 39617
refl 38655
law 39619
subst 38658 38654 38585 39618 39620
+ 36300 0
+ 1923 39612
= 39622 39623
spec 17222 36278 17223
spec 39624 36271 39625
subst 38579 38655 38586 39621 39626
subst 38579 38586 36249 38653 39627
refl 38575
law 39629
subst 38578 38574 36249 39628 39630
+ 36301 0
+ 312 39622
= 39632 39633
spec 33510 36279 33511
spec 39634 36271 39635
subst 38573 38575 36250 39631 39636
refl 38569
law 39638
subst 38572 38568 36250 39637 39639
+ 36302 0
+ 312 39632
= 39641 39642
spec 33510 36280 33511
spec 39643 36271 39644
subst 38567 38569 36251 39640 39645
+ 36281 329
+ 36302 36227
= 39648 39641
= 36227 0
+ 13409 37852
+ 13454 39651
+ 13454 39652
+ 70 39653
+ 70 39654
+ 38248 39655
+ 2190 37857
+ 13409 39657
+ 13409 39658
+ 490 39659
+ 490 39660
+ 38251 39661
= 39662 0
+ 38247 39655
+ 70 39664
+ 38250 39661
+ 490 39666
= 39667 31761
= 39666 0
+ 30235 39655
+ 70 39670
+ 28710 39661
+ 490 39672
= 39673 31761
= 39672 0
+ 13409 37947
+ 13454 39676
+ 13454 39677
+ 70 39678
+ 70 39679
+ 317 39680
+ 2190 37952
+ 13409 39682
+ 13409 39683
+ 490 39684
+ 490 39685
+ 486 39686
= 39687 0
+ 317 39679
+ 70 39689
+ 486 39685
+ 490 39691
= 39692 31761
= 39691 0
+ 317 39678
+ 70 39695
+ 486 39684
+ 490 39697
= 39698 31761
= 39697 0
+ 317 39677
+ 13454 39701
+ 486 39683
+ 13409 39703
= 39704 17184
= 39703 0
+ 317 39676
+ 13454 39707
+ 486 39682
+ 13409 39709
= 39710 17184
= 39709 0
+ 13409 37970
+ 2190 37972
= 39714 17232
refl 39713
law 39716
subst 39715 37970 36264 37979 39717
spec 37977 37947 37978
subst 39712 39713 36265 39718 39719
refl 39708
law 39721
subst 39711 39707 36265 39720 39722
spec 37985 39676 37986
subst 39706 39708 36266 39723 39724
refl 39702
law 39726
subst 39705 39701 36266 39725 39727
spec 37985 39677 37986
subst 39700 39702 36267 39728 39729
refl 39696
law 39731
subst 39699 39695 36267 39730 39732
spec 31799 39678 31800
subst 39694 39696 36268 39733 39734
refl 39690
law 39736
subst 39693 39689 36268 39735 39737
spec 31799 39679 31800
subst 39688 39690 36269 39738 39739
+ 317 39655
+ 317 39741
+ 486 39661
+ 486 39743
= 39744 17206
= 39743 0
+ 317 39654
+ 70 39747
+ 486 39660
+ 490 39749
= 39750 31761
= 39749 0
+ 317 39653
+ 70 39753
+ 486 39659
+ 490 39755
= 39756 31761
= 39755 0
+ 317 39652
+ 13454 39759
+ 486 39658
+ 13409 39761
= 39762 17184
= 39761 0
+ 317 39651
+ 13454 39765
+ 486 39657
+ 13409 39767
= 39768 17184
= 39767 0
+ 13409 38017
+ 2190 38019
= 39772 17232
refl 39771
law 39774
subst 39773 38017 37947 38022 39775
spec 37977 37852 37978
subst 39770 39771 39676 39776 39777
refl 39766
law 39779
subst 39769 39765 39676 39778 39780
spec 37985 39651 37986
subst 39764 39766 39677 39781 39782
refl 39760
law 39784
subst 39763 39759 39677 39783 39785
spec 37985 39652 37986
subst 39758 39760 39678 39786 39787
refl 39754
law 39789
subst 39757 39753 39678 39788 39790
spec 31799 39653 31800
subst 39752 39754 39679 39791 39792
refl 39748
law 39794
subst 39751 39747 39679 39793 39795
spec 31799 39654 31800
subst 39746 39748 39680 39796 39797
refl 39742
law 39799
subst 39745 39741 39680 39798 39800
spec 30439 39655 30440
subst 39675 39742 39681 39801 39802
subst 39675 39681 36269 39740 39803
refl 39671
law 39805
subst 39674 39670 36269 39804 39806
+ 38250 0
+ 490 30437
= 39808 39809
spec 35665 30235 35666
spec 39810 39655 39811
subst 39669 39671 36270 39807 39812
refl 39665
law 39814
subst 39668 39664 36270 39813 39815
+ 38251 0
+ 490 39808
= 39817 39818
spec 35665 38247 35666
spec 39819 39655 39820
subst 39663 39665 36271 39816 39821
+ 38248 328
+ 38251 36226
= 39824 39817
= 36226 0
+ 70 38340
+ 39827 39827
+ 490 38343
+ 39829 39829
= 39830 0
+ 38340 39827
+ 70 39832
+ 38343 39829
+ 490 39834
= 39835 31761
= 39834 0
+ 70 39652
+ 13454 39838
spec 37892 39652 37893
+ 38339 39827
+ 13454 39841
+ 38342 39829
+ 13409 39843
= 39844 17184
= 39843 0
+ 13409 37854
+ 2190 37859
= 39848 0
+ 13409 37853
+ 70 39850
+ 2190 37858
+ 490 39852
= 39853 31761
spec 35305 37852 35306
refl 39851
law 39856
subst 39854 39850 39652 39855 39857
spec 37932 37853 37933
subst 39849 39851 39838 39858 39859
+ 317 39827
+ 13409 39861
+ 486 39829
+ 2190 39863
= 39864 17232
= 39863 0
+ 70 38341
+ 490 38344
= 39868 31761
refl 39867
law 39870
subst 39869 38341 37853 38356 39871
spec 31799 38340 31800
subst 39866 39867 37854 39872 39873
refl 39862
law 39875
subst 39865 39861 37854 39874 39876
+ 38342 0
= 39878 37976
spec 35333 317 35334
spec 39879 39827 39880
subst 39846 39862 39847 39877 39881
subst 39846 39847 39838 39860 39882
refl 39842
law 39884
subst 39845 39841 39838 39883 39885
+ 38343 0
+ 13409 39878
= 39887 39888
spec 17343 38339 17344
spec 39889 39827 39890
subst 39837 39842 39839 39886 39891
subst 39837 39839 39654 39840 39892
refl 39833
law 39894
subst 39836 39832 39654 39893 39895
+ 39829 0
+ 490 39887
= 39897 39898
spec 35665 38340 35666
spec 39899 39827 39900
subst 39831 39833 39655 39896 39901
+ 39827 327
+ 39829 36225
= 39904 39897
= 36225 0
* 2233 2232
* 2243 1204
= 39908 0
+ 70 13454
+ 39910 38339
+ 17169 0
= 39912 37891
spec 35665 13454 35666
spec 39913 38339 39914
* 0 2232
* 128 2232
+ 39916 39917
* 8 1204
* 143 1204
+ 39919 39920
= 39921 0
+ 39910 39917
+ 17169 39920
= 39924 39912
= 39920 0
+ 164 259
+ 162 414
= 39928 0
+ 2190 414
= 39930 17232
refl 26568
law 39932
subst 39931 259 317 17949 39933
= 39928 19039
refl 39927
law 39936
subst 39935 164 13409 17250 39937
subst 39929 26568 38339 39934 39938
* 143 28
+ 162 372
= 39940 39941
spec 33832 8 33833
spec 39942 20 39943
subst 39926 39927 38339 39939 39944
refl 39923
law 39946
subst 39925 39917 38339 39945 39947
+ 0 39920
= 39921 39949
* 8 28
+ 490 65
= 39951 39952
spec 79 8 33548
spec 39953 20 39954
refl 39918
law 39956
subst 39950 39916 39910 39955 39957
subst 39922 39923 39911 39948 39958
spec 37750 2232 37751
subst 39909 39918 39911 39959 39960
subst 39909 39911 39827 39915 39961
* 2233 21
* 2243 429
= 39964 37748
refl 39963
law 39966
subst 39965 21 2232 13366 39967
= 36225 17827
refl 327
law 39970
subst 39969 129 2233 13357 39971
subst 39906 39963 39907 39968 39972
subst 39906 39907 39827 39962 39973
refl 39903
law 39975
subst 39905 327 39827 39974 39976
+ 0 36225
= 36226 39978
= 36224 0
* 2232 2233
* 1204 2243
= 39982 0
+ 70 13409
+ 13454 317
+ 39984 39985
+ 490 2190
+ 13409 486
+ 39987 39988
= 39989 0
+ 13409 39985
+ 70 39991
+ 2190 39988
+ 490 39993
= 39994 31761
spec 35305 317 35306
refl 39992
law 39997
subst 39995 39991 38340 39996 39998
+ 39987 0
= 40000 37931
spec 35665 13409 35666
spec 40001 39985 40002
subst 39990 39992 39827 39999 40003
+ 17971 17975
* 20 2243
* 128 2243
+ 40006 40007
= 40008 0
+ 39984 17975
+ 39987 40007
= 40011 40000
= 40007 0
+ 76 317
+ 164 486
= 40015 38300
refl 40014
law 40017
subst 40016 76 13454 17242 40018
spec 33848 0 33849
spec 33534 128 40020
subst 40013 40014 39985 40019 40021
refl 40010
law 40023
subst 40012 17975 39985 40022 40024
+ 0 40007
= 40008 40026
= 40006 0
+ 65 13409
+ 75 2190
= 40030 17233
refl 40029
law 40032
subst 40031 65 70 23442 40033
spec 78 128 33537
subst 40028 40029 39984 40034 40035
refl 40005
law 40037
subst 40027 17971 39984 40036 40038
subst 40009 40010 39986 40025 40039
spec 37681 2233 37687
subst 39983 40005 39986 40040 40041
subst 39983 39986 39827 40004 40042
* 2232 129
* 1204 270
= 40045 37679
refl 40044
law 40047
subst 40046 129 2233 13357 40048
= 36224 37761
refl 326
law 40051
subst 40050 21 2232 13366 40052
subst 39980 40044 39981 40049 40053
subst 39980 39981 39827 40043 40054
refl 328
law 40056
subst 39979 326 39827 40055 40057
subst 39826 39903 39828 39977 40058
subst 39826 39828 39655 39902 40059
refl 39823
law 40061
subst 39825 328 39655 40060 40062
+ 0 36226
= 36227 40064
= 36223 0
+ 30235 321
+ 28710 491
= 40068 30437
refl 40067
law 40070
subst 40069 321 35634 35681 40071
= 36223 38333
refl 325
law 40074
subst 40073 318 30235 30349 40075
subst 40066 40067 38265 40072 40076
subst 40066 38265 38248 38314 40077
refl 329
law 40079
subst 40065 325 38248 40078 40080
subst 39650 39823 39656 40063 40081
subst 39650 39656 36271 39822 40082
refl 39647
law 40084
subst 39649 329 36271 40083 40085
+ 0 36227
= 36228 40087
= 36222 0
+ 36281 1
add0 36281
law 40091
+ 36281 323
+ 36302 36221
= 40094 39641
= 36221 0
* 1 37855
spec 55 37855 2377
= 36221 54
refl 323
law 40100
subst 40099 322 37855 38396 40101
subst 40096 40097 1 40098 40102
refl 40093
law 40104
subst 40095 323 1 40103 40105
+ 0 36221
= 36222 40107
= 36220 0
* 24322 38415
+ 307 37304
+ 1923 40111
+ 312 40112
* 24322 40113
= 40114 0
+ 38415 38415
+ 40113 40113
= 40117 0
+ 38414 38415
+ 313 40119
+ 40112 40113
+ 312 40121
= 40122 31754
= 40121 0
+ 313 36278
+ 13403 40125
spec 38428 36278 38429
+ 38413 38415
+ 13403 40128
+ 40111 40113
+ 1923 40130
= 40131 17186
= 40130 0
+ 313 37318
+ 312 40134
+ 312 37322
+ 307 40136
= 40137 0
+ 313 37333
+ 312 37335
= 40140 31754
refl 40139
law 40142
subst 40141 37333 36278 37342 40143
spec 37352 37318 37353
subst 40138 40139 40125 40144 40145
+ 37295 38415
+ 312 40147
+ 37304 40113
+ 307 40149
= 40150 31774
= 40149 0
+ 312 36274
+ 13403 40153
+ 313 40154
+ 490 40155
+ 307 36295
+ 1923 40157
+ 312 40158
+ 317 40159
= 40160 0
+ 490 40154
+ 313 40162
+ 317 40158
+ 312 40164
= 40165 31754
= 40164 0
+ 490 40153
+ 13403 40168
+ 317 40157
+ 1923 40170
= 40171 17186
spec 38446 36274 38447
refl 40169
law 40174
subst 40172 40168 36276 40173 40175
spec 35463 40153 35464
subst 40167 40169 37318 40176 40177
refl 40163
law 40179
subst 40166 40162 37318 40178 40180
spec 38454 40154 38455
subst 40161 40163 40134 40181 40182
+ 29044 38415
+ 490 40184
+ 29047 40113
+ 317 40186
= 40187 17202
= 40186 0
+ 312 37362
+ 13403 40190
+ 313 40191
+ 307 40192
+ 307 37369
+ 1923 40194
+ 312 40195
+ 306 40196
= 40197 0
+ 307 40191
+ 313 40199
+ 306 40195
+ 312 40201
= 40202 31754
= 40201 0
+ 307 40190
+ 13403 40205
+ 306 40194
+ 1923 40207
= 40208 17186
= 40207 0
+ 312 37401
+ 307 37403
= 40212 31774
refl 40211
law 40214
subst 40213 37401 36274 37410 40215
spec 33028 37362 33029
subst 40210 40211 40153 40216 40217
refl 40206
law 40219
subst 40209 40205 40153 40218 40220
spec 37426 40190 37427
subst 40204 40206 40154 40221 40222
refl 40200
law 40224
subst 40203 40199 40154 40223 40225
spec 33050 40191 33051
subst 40198 40200 40155 40226 40227
+ 306 38415
+ 307 40229
+ 412 40113
+ 306 40231
= 40232 28339
= 40231 0
+ 306 38414
+ 313 40235
+ 412 40112
+ 312 40237
= 40238 31754
= 40237 0
+ 306 38413
+ 13403 40241
+ 412 40111
+ 1923 40243
= 40244 17186
= 40243 0
+ 312 37470
+ 307 37472
= 40248 31774
refl 40247
law 40250
subst 40249 37470 37362 37490 40251
spec 33190 37295 33191
subst 40246 40247 40190 40252 40253
refl 40242
law 40255
subst 40245 40241 40190 40254 40256
spec 37506 38413 37507
subst 40240 40242 40191 40257 40258
refl 40236
law 40260
subst 40239 40235 40191 40259 40261
spec 33212 38414 33213
subst 40234 40236 40192 40262 40263
refl 40230
law 40265
subst 40233 40229 40192 40264 40266
spec 37524 38415 37525
subst 40189 40230 40193 40267 40268
subst 40189 40193 40155 40228 40269
refl 40185
law 40271
subst 40188 40184 40155 40270 40272
spec 38466 38415 38467
subst 40152 40185 40156 40273 40274
subst 40152 40156 40134 40183 40275
refl 40148
law 40277
subst 40151 40147 40134 40276 40278
+ 40111 0
+ 307 38464
= 40280 40281
spec 37538 37295 37539
spec 40282 38415 40283
subst 40133 40148 40135 40279 40284
subst 40133 40135 40125 40146 40285
refl 40129
law 40287
subst 40132 40128 40125 40286 40288
+ 40112 0
+ 1923 40280
= 40290 40291
spec 17222 38413 17223
spec 40292 38415 40293
subst 40124 40129 40126 40289 40294
subst 40124 40126 36280 40127 40295
refl 40120
law 40297
subst 40123 40119 36280 40296 40298
+ 40113 0
+ 312 40290
= 40300 40301
spec 33510 38414 33511
spec 40302 38415 40303
subst 40118 40120 36281 40299 40304
* 57 38415
+ 40306 40306
* 57 40113
+ 40308 40308
= 40309 0
+ 38415 40306
+ 40113 40308
= 40312 40300
= 40308 0
* 57 313
* 57 38414
+ 40315 40316
* 57 312
* 57 40112
+ 40318 40319
= 40320 0
+ 313 40316
+ 312 40319
= 40323 31754
= 40319 0
* 57 13403
* 57 38413
+ 40326 40327
* 57 1923
* 57 40111
+ 40329 40330
= 40331 0
+ 13403 40327
+ 1923 40330
= 40334 17186
= 40330 0
* 57 37295
+ 40318 40337
* 57 37304
+ 29519 40339
= 40340 0
+ 312 40337
+ 307 40339
= 40343 31774
= 40339 0
* 57 29044
+ 35767 40346
* 57 29047
+ 30097 40348
= 40349 0
+ 490 40346
+ 317 40348
= 40352 17202
= 40348 0
+ 29519 29522
+ 29522 29543
= 40356 0
+ 307 29522
+ 306 29543
= 40359 28339
refl 40358
law 40361
subst 40360 29522 306 29608 40362
+ 0 29543
= 40356 40364
refl 40355
law 40366
subst 40365 29519 307 29640 40367
subst 40357 40358 29044 40363 40368
spec 29647 306 29648
subst 40354 40355 29044 40369 40370
refl 40351
law 40372
subst 40353 40346 29044 40371 40373
+ 0 40348
= 40349 40375
spec 62 490 2377
refl 40347
law 40378
subst 40376 35767 490 40377 40379
subst 40350 40351 37295 40374 40380
* 57 17202
+ 30097 61
= 40382 40383
spec 23807 490 23808
spec 40384 29044 40385
subst 40345 40347 37295 40381 40386
refl 40342
law 40388
subst 40344 40337 37295 40387 40389
+ 0 40339
= 40340 40391
spec 62 312 2377
refl 40338
law 40394
subst 40392 40318 312 40393 40395
subst 40341 40342 38413 40390 40396
* 57 31774
+ 29519 61
= 40398 40399
spec 23807 312 23808
spec 40400 37295 40401
subst 40336 40338 38413 40397 40402
refl 40333
law 40404
subst 40335 40327 38413 40403 40405
+ 0 40330
= 40331 40407
spec 62 13403 2377
refl 40328
law 40410
subst 40408 40326 13403 40409 40411
subst 40332 40333 38414 40406 40412
* 57 17186
+ 40329 61
= 40414 40415
spec 23807 13403 23808
spec 40416 38413 40417
subst 40325 40328 38414 40413 40418
refl 40322
law 40420
subst 40324 40316 38414 40419 40421
+ 0 40319
= 40320 40423
spec 62 313 2377
refl 40317
law 40426
subst 40424 40315 313 40425 40427
subst 40321 40322 38415 40422 40428
* 57 31754
+ 40318 61
= 40430 40431
spec 23807 313 23808
spec 40432 38414 40433
subst 40314 40317 38415 40429 40434
refl 40311
law 40436
subst 40313 40306 38415 40435 40437
+ 0 40308
= 40309 40439
refl 40307
law 40441
subst 40440 40306 38415 40435 40442
subst 40310 40311 40116 40438 40443
spec 24350 38415 24356
subst 40115 40307 40116 40444 40445
subst 40115 40116 36281 40305 40446
* 24322 315
* 24322 484
= 40449 24327
refl 40448
law 40451
subst 40450 315 38415 38549 40452
* 0 484
= 36220 40454
refl 316
law 40456
subst 40455 305 24322 24415 40457
subst 40109 40448 40110 40453 40458
subst 40109 40110 36281 40447 40459
refl 324
law 40461
subst 40108 316 36281 40460 40462
subst 40089 40093 40090 40106 40463
subst 40089 40090 36281 40092 40464
refl 330
law 40466
subst 40088 324 36281 40465 40467
subst 36229 39647 38565 40086 40468
subst 36229 38565 36251 39646 40469
subst 36229 36251 339 38564 40470
gen 40471
gen 40472
gen 40473
gen 40474
mp 344 36219 40475
intro 40476
+ 269 429
+ 270 429
= 40478 40479
= 36141 408
imp 40481 27509
+ 264 0
= 40483 11
= 264 8
imp 40484 40485
all 40486
spec 43 269 2377
spec 40487 270 40488
spec 40482 429 40489
mp 40480 40490 2377
intro 40491
+ 9351 295
= 40493 0
+ 294 129
+ 266 270
= 40496 0
+ 295 21
+ 427 429
= 40499 0
+ 294 295
= 0 40501
= 40501 0
+ 2243 1204
+ 13303 25295
= 40505 0
+ 8 26341
+ 268 25295
+ 20 40508
= 40509 28
= 40508 0
+ 128 427
= 40512 129
refl 26346
law 40514
subst 40513 295 25295 35408 40515
+ 268 129
= 40517 24862
spec 22076 20 22077
spec 40518 128 40519
subst 40511 26346 26045 40516 40520
refl 40507
law 40522
subst 40510 26341 26045 40521 40523
spec 23702 1204 23707
subst 40506 40507 26084 40524 40525
+ 2243 429
+ 13303 295
= 40528 23700
refl 40527
law 40530
subst 40529 429 1204 11049 40531
+ 0 295
= 40501 40533
refl 40479
law 40535
subst 40534 270 2243 23728 40536
subst 40503 40527 40504 40532 40537
subst 40503 40504 26084 40526 40538
subst 40502 40479 26084 40539 40536
+ 25295 2232
+ 23682 1204
= 40542 0
+ 8 1202
+ 128 40544
+ 20 24709
+ 143 40546
= 40547 0
+ 128 1202
+ 8 40549
+ 143 24709
+ 20 40551
= 40552 28
+ 143 129
= 40554 26949
spec 24776 20 24777
spec 40555 143 40556
refl 40550
law 40558
subst 40553 40549 26045 40557 40559
spec 24775 1202 24778
subst 40548 40550 26084 40560 40561
+ 128 26789
+ 268 1204
+ 143 40564
= 40565 144
= 40564 0
+ 20 1350
= 40568 28
refl 26792
law 40570
subst 40569 149 1202 24882 40571
spec 24530 20 24531
subst 40567 26792 40544 40572 40573
refl 40563
law 40575
subst 40566 26789 40544 40574 40576
= 25327 36103
spec 24801 143 24802
spec 40578 2232 40579
subst 40543 40563 40545 40577 40580
subst 40543 40545 26084 40562 40581
+ 25295 21
+ 23682 429
= 40584 25327
refl 40583
law 40586
subst 40585 21 2232 13366 40587
= 40499 36063
refl 40498
law 40590
subst 40589 295 25295 35408 40591
subst 40500 40583 40541 40588 40592
subst 40500 40541 26084 40582 40593
subst 40500 26084 40479 40540 40594
= 23725 40499
= 25332 40499
subst 40597 21 129 13361 40591
subst 40596 295 294 35424 40598
subst 40497 40498 40479 40595 40599
+ 0 40546
= 0 40496
+ 13303 2233
+ 2240 2243
= 40604 0
+ 0 24709
+ 20 40606
spec 23873 24709 24844
+ 268 2233
+ 20 40609
+ 265 2243
+ 128 40611
= 40612 129
= 40611 0
+ 0 1350
+ 8 24706
= 40616 11
refl 40615
law 40618
subst 40617 1350 24709 24733 40619
spec 22075 128 24243
subst 40614 40615 40606 40620 40621
refl 40610
law 40623
subst 40613 40609 40606 40622 40624
+ 2240 0
= 40626 36020
spec 24865 268 24866
spec 40627 2233 40628
subst 40605 40610 40607 40625 40629
subst 40605 40607 40601 40608 40630
+ 13303 129
+ 2240 270
= 40633 40626
refl 40632
law 40635
subst 40634 129 2233 13357 40636
= 40496 23725
refl 40495
law 40639
subst 40638 294 13303 35367 40640
subst 40497 40632 40603 40637 40641
subst 40497 40603 40601 40631 40642
subst 40602 40495 40601 40643 40640
+ 2244 1204
+ 13309 25295
= 40646 0
+ 0 40564
+ 265 25295
+ 8 40649
= 40650 11
= 40649 0
+ 128 24706
= 40653 129
refl 40568
law 40655
subst 40654 1350 24709 24733 40656
spec 36021 128 36022
subst 40652 40568 40546 40657 40658
refl 40648
law 40660
subst 40651 40564 40546 40659 40661
+ 13309 0
= 40663 22074
spec 25 268 23715
spec 40664 1204 40665
subst 40647 40648 40601 40662 40666
+ 2244 429
+ 13309 295
= 40669 40663
refl 40668
law 40671
subst 40670 429 1204 11049 40672
= 40493 40533
refl 40478
law 40675
subst 40674 269 2244 23880 40676
subst 40494 40668 40645 40673 40677
subst 40494 40645 40601 40667 40678
subst 40494 40601 40495 40644 40679
subst 40494 40495 40479 40600 40680
mp 40480 40492 40681
intro 40682
intro 40683
gen 40684
gen 40685
gen 40686
gen 40687
gen 40688
gen 40689
mp 304 40477 40690
intro 40691
imp 105 272
imp 40693 95
imp 40694 95
all 40695
imp 40696 95
imp 40697 95
all 40698
= 13301 21
imp 40700 95
imp 105 40701
imp 40702 95
imp 40703 95
all 40704
imp 40705 95
imp 40706 95
all 40707
imp 40708 95
spec 257 128 2377
spec 40709 20 40710
= 13301 351
imp 40712 95
imp 27249 40713
imp 40714 95
imp 40715 95
imp 262 40716
imp 40717 95
imp 40718 95
all 40719
imp 40720 95
imp 40721 95
all 40722
imp 40723 95
imp 40724 95
all 40725
imp 40726 95
imp 40727 95
all 40728
imp 40729 95
imp 13308 95
imp 27270 40731
imp 40732 95
imp 40733 95
imp 262 40734
imp 40735 95
imp 40736 95
all 40737
imp 40738 95
imp 40739 95
all 40740
imp 40741 95
imp 40742 95
all 40743
imp 40744 95
imp 40745 95
all 40746
imp 40747 95
+ 943 128
= 1983 40749
imp 40750 27531
imp 40751 95
imp 40752 95
imp 262 40753
imp 40754 95
imp 40755 95
all 40756
imp 40757 95
imp 40758 95
all 40759
imp 40760 95
imp 40761 95
all 40762
imp 40763 95
imp 40764 95
all 40765
imp 40766 95
imp 1958 95
imp 262 40768
imp 40769 95
imp 40770 95
all 40771
imp 40772 95
imp 40773 95
all 40774
imp 40775 95
imp 40776 95
all 40777
imp 40778 95
imp 40779 95
all 40780
imp 40781 95
imp 267 95
imp 260 40783
imp 40784 95
= 1983 17729
imp 40786 27531
imp 40787 95
imp 40788 95
imp 27381 40789
imp 40790 95
imp 40791 95
all 40792
imp 40793 95
imp 40794 95
all 40795
imp 40796 95
imp 40797 95
all 40798
imp 40799 95
spec 40780 128 2377
imp 1946 40731
imp 40802 95
imp 40803 95
imp 27366 40804
imp 40805 95
imp 40806 95
all 40807
imp 40808 95
imp 40809 95
all 40810
imp 40811 95
spec 40798 20 2377
imp 13302 95
imp 27508 40814
imp 40815 95
imp 40816 95
imp 27349 40817
imp 40818 95
imp 40819 95
all 40820
imp 40821 95
spec 40810 8 2377
spec 40820 0 2377
mp 105 31294 2377
intro 40825
mp 262 2377 40826
mp 271 13335 2377
intro 40828
mp 274 40827 40829
intro 40830
mp 277 40824 40831
intro 40832
mp 40822 40823 40833
intro 40834
mp 40812 40813 40835
intro 40836
mp 40800 40801 40837
intro 40838
intro 40839
mp 40693 2377 13329
intro 40841
dne 40842
mp 271 40840 40843
intro 40844
mp 40693 2377 31269
intro 40846
dne 40847
mp 105 40845 40848
intro 40849
mp 40694 40850 2377
intro 40851
mp 40784 2377 13337
intro 40853
dne 40854
mp 267 40852 40855
intro 40856
mp 40784 2377 31296
intro 40858
dne 40859
mp 260 40857 40860
intro 40861
mp 40785 40862 2377
mp 40782 2377 40863
intro 40864
gen 40865
mp 40696 2377 40866
intro 40867
dne 40868
mp 40767 2377 40869
intro 40870
gen 40871
mp 40699 40711 40872
intro 40873
dne 40874
mp 40748 2377 40875
intro 40876
gen 40877
mp 40696 2377 40878
intro 40879
dne 40880
mp 40730 2377 40881
intro 40882
gen 40883
mp 40699 40711 40884
intro 40885
dne 40886
gen 40887
gen 40888
gen 40889
gen 40890
mp 293 40692 40891
intro 40892
= 144 151
imp 40894 95
imp 105 40895
imp 40896 95
imp 40897 95
all 40898
imp 40899 95
imp 40900 95
all 40901
imp 40902 95
= 129 1292
imp 40904 95
imp 55 40905
imp 40906 95
imp 40907 95
all 40908
imp 40909 95
spec 40901 1 2377
= 28 1190
imp 40912 95
imp 55 40913
imp 40914 95
spec 40908 0 2377
mp 55 2377 17399
= 151 0
spec 3 8 2377
subst 24992 1190 8 40919 24994
subst 40918 8 1190 40920 2377
mp 40912 40917 40921
intro 40922
mp 40915 40916 40923
intro 40924
mp 40910 40911 40925
intro 40926
mp 40903 2377 40927
mp 95 2377 40928
intro 40929
gen 40930
mp 123 2377 40931
intro 40932
dne 40933
intro 40934
spec 222 0 2377
spec 221 8 40936
mp 21244 40937 2377
mp 124 40935 40938
intro 40939
spec 40901 0 2377
= 1292 11
imp 40942 95
imp 52 40943
imp 40944 95
spec 251 1 2377
spec 52 0 2377
mp 52 2377 40947
= 1301 0
= 0 21
refl 11
law 40951
subst 40950 11 20 2377 40952
spec 3 20 2377
subst 40949 20 11 40953 40954
mp 40942 40948 40955
intro 40956
mp 40945 40946 40957
intro 40958
mp 253 40941 40959
intro 40960
mp 40903 2377 40961
mp 95 2377 40962
intro 40963
gen 40964
mp 219 2377 40965
intro 40966
dne 40967
intro 40968
mp 21244 40940 40969
intro 40970
dne 40971
gen 40972
gen 40973
mp 258 40893 40974
intro 40975
imp 133 95
= 237 236
= 28 128
imp 40979 95
all 40980
imp 40981 95
= 236 27208
= 20 128
imp 40983 40984
imp 1847 40985
= 27208 237
imp 40987 1757
imp 22402 40988
all 40989
spec 242 8 2377
spec 40990 20 40991
spec 40986 0 40992
imp 23092 95
imp 40994 20713
spec 222 20 2377
spec 40995 8 40996
mp 40977 40997 2377
mp 40982 40993 40998
= 0 27220
subst 41000 236 237 2377 27231
mp 40978 40999 41001
subst 1609 8 20 41002 22564
mp 40 2377 41003
intro 41004
= 27208 236
= 128 20
imp 41006 41007
imp 148 41008
imp 23098 27213
all 41010
spec 242 20 2377
spec 41011 8 41012
spec 41009 0 41013
mp 133 41014 2377
mp 238 41015 2377
mp 40 2377 41016
intro 41017
mp 40977 41005 41018
intro 41019
dne 41020
intro 41021
gen 41022
gen 41023
gen 41024
mp 246 40976 41025
intro 41026
* 0 9
= 41028 1
= 143 144
= 0 3173
refl 1301
law 41032
subst 41031 1301 128 11053 41033
subst 41030 1 0 21344 41034
subst 25396 129 20 2377 41035
intro 41036
= 22871 1
= 31761 1
imp 41039 207
spec 234 70 2377
spec 41040 0 41041
+ 490 8
= 41043 0
* 8 184
= 0 41045
mulS 0 8
law 41047
refl 41028
law 41049
subst 41046 41028 22871 41048 41050
subst 41044 41028 1 2377 41051
mp 41038 41042 41052
mp 207 41037 41053
intro 41054
+ 27220 41028
+ 27220 1
= 41056 41057
+ 0 41045
= 41059 2
= 41045 1
imp 41060 41061
* 20 1548
+ 0 41063
= 41064 16
= 41063 8
imp 41065 41066
all 41067
spec 49 41028 2377
spec 41068 1 41069
spec 41062 27220 41070
* 143 184
+ 41072 41045
= 41073 0
* 129 9
* 270 184
= 41076 0
* 20 9
* 128 184
= 41079 0
+ 41072 1
= 0 41081
add0 27220
law 41083
refl 41057
law 41085
subst 41082 41057 27220 41084 41086
= 0 41072
refl 27220
law 41089
subst 41088 27220 41078 2377 41090
subst 41080 27220 41057 41087 41091
* 0 184
= 41076 41093
refl 41075
law 41095
subst 41094 129 20 2377 41096
subst 41077 41078 41057 41092 41097
+ 13409 128
+ 70 41099
+ 0 41100
= 0 41076
* 2233 22449
+ 57 20
* 2243 41104
= 41105 0
+ 0 70
+ 41107 41099
+ 8 490
+ 41109 0
+ 8 31761
= 41110 41111
spec 25 70 23715
spec 41112 41099 41113
* 0 22449
* 128 22449
+ 41115 41116
* 8 41104
* 143 41104
+ 41118 41119
= 41120 0
+ 41107 41116
+ 41109 41119
= 41123 41110
= 41119 0
+ 128 13409
spec 11047 13409 11048
+ 2300 164
+ 10979 162
= 41129 0
+ 128 164
+ 143 162
= 41132 144
refl 41131
law 41134
subst 41133 164 13409 17250 41135
= 41129 31537
refl 41128
law 41138
subst 41137 2300 128 11086 41139
subst 41130 41131 41126 41136 41140
* 143 462
+ 10979 372
= 41142 41143
spec 33832 57 33833
spec 41144 8 41145
subst 41125 41128 41126 41141 41146
subst 41125 41126 41099 41127 41147
refl 41122
law 41149
subst 41124 41116 41099 41148 41150
+ 0 41119
= 41120 41152
= 41118 0
+ 58 70
+ 2309 490
+ 0 490
= 41156 41157
refl 41155
law 41159
subst 41158 58 0 11136 41160
* 8 462
+ 2309 65
= 41162 41163
spec 79 57 33548
spec 41164 8 41165
subst 41154 41155 41107 41161 41166
refl 41117
law 41168
subst 41153 41115 41107 41167 41169
subst 41121 41122 41108 41151 41170
spec 37750 22449 37751
subst 41106 41117 41108 41171 41172
subst 41106 41108 41101 41114 41173
* 2233 9
* 2243 184
= 41176 37748
refl 41175
law 41178
subst 41177 9 22449 22466 41179
subst 41094 129 2233 13357 41096
subst 41077 41175 41103 41180 41181
subst 41077 41103 41101 41174 41182
subst 41102 41075 41101 41183 41096
+ 41099 41107
+ 2190 143
+ 41186 41109
= 41187 0
+ 70 128
+ 0 41189
+ 13409 41190
+ 490 143
+ 8 41192
+ 2190 41193
= 41194 0
+ 13409 41189
+ 0 41196
+ 2190 41192
+ 8 41198
= 41199 11
spec 37932 128 37933
refl 41197
law 41202
subst 41200 41196 41100 41201 41203
spec 17328 0 17329
spec 36436 41189 41205
subst 41195 41197 41101 41204 41206
+ 128 41107
+ 13409 41208
+ 143 41109
+ 2190 41210
= 41211 17232
= 41210 0
+ 128 70
+ 0 41214
+ 143 490
+ 8 41216
= 41217 11
spec 11047 70 11048
refl 41215
law 41220
subst 41218 41214 41189 41219 41221
spec 24841 70 26797
subst 41213 41215 41190 41222 41223
refl 41209
law 41225
subst 41212 41208 41190 41224 41226
+ 41186 0
+ 2190 144
= 41228 41229
spec 35333 128 35334
spec 41230 41107 41231
subst 41188 41209 41191 41227 41232
subst 41188 41191 41101 41207 41233
+ 41099 41028
+ 41186 41045
= 41236 41228
= 41045 0
= 41045 65
subst 41239 9 22449 22466 41050
subst 41238 41115 41107 41167 41240
refl 41235
law 41242
subst 41237 41028 41107 41241 41243
= 41073 41059
= 41072 0
= 41072 372
subst 41247 9 22449 22466 41090
subst 41246 41116 41099 41148 41248
refl 41056
law 41250
subst 41245 27220 41099 41249 41251
subst 41074 41235 41185 41244 41252
subst 41074 41185 41101 41234 41253
subst 41074 41101 41075 41184 41254
subst 41074 41075 41057 41098 41255
mp 41058 41071 41256
mp 41029 41055 41257
mp 41007 2377 41258
intro 41259
gen 41260
mp 132 2377 41261
intro 41262
dne 41263
intro 41264
intro 41265
gen 41266
gen 41267
gen 41268
mp 243 41027 41269
intro 41270
+ 8 209
= 41272 1
= 209 1
imp 41273 41274
imp 233 41275
all 41276
imp 23404 21323
ind 233
mp 41278 41279 21338
= 12 1
nz 11
law 41282
s 21
= 41284 0
+ 20 9
= 0 41286
addS 8 0
law 41288
refl 41272
law 41290
subst 41287 41272 12 41289 41291
subst 41285 41272 1 2377 41292
mp 41281 41283 41293
intro 41294
dne 41295
intro 41296
intro 41297
gen 41298
mp 41277 41280 41299
gen 41300
mp 235 41271 41301
intro 41302
= 185 20
imp 41304 95
all 41305
imp 41306 95
spec 197 8 2377
= 1738 20
imp 41309 95
all 41310
imp 41311 95
imp 124 18640
imp 41312 41313
spec 18653 0 18654
spec 41314 8 41315
imp 1759 18640
imp 137 41317
spec 226 8 2377
spec 41318 0 41319
mp 124 41320 2377
mp 203 41321 2377
mp 202 41316 41322
mp 220 41323 2377
mp 41307 41308 41324
intro 41325
dne 41326
intro 41327
intro 41328
gen 41329
gen 41330
mp 231 41303 41331
intro 41332
spec 459 0 2377
+ 456 8
= 41335 0
= 0 149
refl 151
law 41338
subst 41337 151 20 2377 41339
subst 1586 20 151 41340 17845
= 41335 144
+ 57 2233
+ 128 209
+ 143 9
= 0 41345
= 41345 0
+ 128 462
+ 143 22449
= 41349 0
+ 57 129
+ 57 270
= 41352 462
refl 41351
law 41354
subst 41353 129 2233 13357 41355
+ 143 462
+ 57 144
= 41357 41358
spec 24776 57 24777
spec 41359 0 41360
subst 41350 41351 41343 41356 41361
= 41345 144
refl 41344
law 41364
subst 41363 209 462 22503 41365
subst 41347 41348 41343 41362 41366
subst 41346 41344 41343 41367 41365
+ 31523 0
+ 31525 8
= 41370 0
+ 31525 0
= 41372 41358
spec 24381 128 24382
spec 41373 0 41374
subst 41371 41351 41343 41356 41375
= 41335 16
refl 1738
law 41378
subst 41377 1548 31523 31566 41379
subst 41336 41369 41343 41376 41380
subst 41336 41343 41344 41368 41381
subst 41342 209 8 22608 41382
subst 41336 151 20 41341 41383
mp 41309 41334 41384
intro 41385
mp 461 2377 41386
intro 41387
gen 41388
mp 212 27205 41389
intro 41390
dne 41391
mp 41312 2377 41392
intro 41393
= 128 129
= 0 1301
refl 1292
law 41397
subst 41396 1292 20 10992 41398
subst 41395 1 0 21344 41399
subst 20435 28 8 2377 41400
mp 40 2377 41401
intro 41402
dne 41403
mp 41312 2377 41404
intro 41405
mp 208 41394 41406
intro 41407
dne 41408
mp 41312 2377 41409
intro 41410
gen 41411
mp 123 2377 41412
intro 41413
dne 41414
intro 41415
intro 41416
gen 41417
gen 41418
mp 227 41333 41419
intro 41420
= 11 184
imp 41422 95
all 41423
imp 41424 95
imp 452 41425
all 41426
imp 222 41427
all 41428
imp 118 95
imp 41430 1370
all 41431
ind 222
mp 118 2377 21276
intro 41434
dne 41435
intro 41436
gen 41437
mp 41432 41433 41438
= 28 1548
imp 41440 95
all 41441
imp 41442 95
= 11 456
imp 41444 95
all 41445
imp 41446 95
spec 191 0 2377
spec 190 20 41448
spec 40995 0 2377
imp 23092 20671
spec 191 20 2377
spec 41451 0 41452
mp 137 41453 2377
subst 18650 209 8 22608 41454
mp 41312 2377 41455
intro 41456
mp 25519 41450 41457
mp 23003 41449 41458
subst 41447 209 8 22608 41459
mp 41443 2377 41460
intro 41461
gen 41462
mp 212 27205 41463
intro 41464
dne 41465
mp 41425 2377 41466
intro 41467
= 11 1548
imp 41469 95
all 41470
imp 41471 95
spec 118 9 2377
subst 41472 1 0 21344 41473
mp 41425 2377 41474
intro 41475
mp 208 41468 41476
intro 41477
dne 41478
intro 41479
gen 41480
intro 41481
gen 41482
mp 41429 41439 41483
mp 223 41421 41484
intro 41485
imp 41274 95
= 9 209
imp 41488 95
all 41489
imp 41490 95
imp 41487 41491
imp 214 41492
all 41493
imp 21323 95
= 1 209
imp 41496 95
all 41497
imp 41498 95
imp 41495 41499
ind 214
mp 21323 2377 19292
intro 41502
dne 41503
intro 41504
mp 41500 41501 41505
= 209 209
spec 41489 0 2377
refl 209
law 41509
mp 41507 41508 41510
intro 41511
intro 41512
intro 41513
gen 41514
mp 41494 41506 41515
mp 215 41486 41516
intro 41517
mp 202 41316 2377
spec 126 0 2377
spec 125 8 41520
subst 1609 8 0 2377 22564
mp 18321 41521 41522
mp 220 41519 41523
mp 41307 41308 41524
intro 41525
intro 41526
gen 41527
gen 41528
mp 206 41518 41529
intro 41530
nz 0
law 41532
= 41272 1190
+ 0 9
= 41535 2
= 9 1
imp 41536 41537
+ 0 184
= 41539 16
= 184 8
imp 41540 41541
all 41542
spec 49 209 2377
spec 41543 1 41544
spec 41538 8 41545
= 41286 0
+ 184 8
= 41548 0
subst 41549 8 1190 24995 2377
+ 57 16
= 0 41548
+ 41104 8
= 41553 0
+ 57 21
= 41555 462
refl 24379
law 41557
subst 41556 11 16 11176 41558
+ 41104 0
+ 57 28
= 41560 41561
spec 24381 8 24382
spec 41562 0 41563
subst 41554 24379 41551 41559 41564
= 41548 16
refl 10
law 41567
subst 41566 9 22449 22466 41568
subst 41549 24378 41551 41565 41569
subst 41552 10 41551 41570 41568
+ 8 462
+ 20 22449
= 41573 0
+ 20 462
= 41575 41561
spec 23874 57 23875
spec 41576 0 41577
subst 41574 24379 41551 41559 41578
= 41286 28
subst 41580 209 462 22503 41291
subst 41547 41572 41551 41579 41581
subst 41547 41551 10 41571 41582
subst 41547 10 1190 41550 41583
mp 41534 41546 41584
mp 41274 41533 41585
mp 95 2377 41586
intro 41587
gen 41588
mp 195 2377 41589
intro 41590
dne 41591
intro 41592
gen 41593
mp 198 41531 41594
intro 41595
spec 20702 0 2377
+ 1548 8
= 41598 209
= 0 151
refl 28
law 41601
subst 41600 28 8 2377 41602
subst 1609 8 28 41603 22564
= 41598 0
+ 57 45
s 28
s 151
= 0 41608
= 41608 0
+ 45 57
+ 19743 57
= 41612 0
+ 0 41104
= 41572 24379
spec 37 0 2377
spec 36 57 41616
spec 41615 20 41617
+ 0 22387
+ 8 22416
= 41620 11
spec 13364 57 13365
refl 41619
law 41623
subst 41621 22387 41104 41622 41624
spec 26188 57 26189
subst 41613 41619 41614 41625 41626
subst 41613 41614 41606 41618 41627
s 45
= 0 41612
+ 45 1
s 41631
+ 19743 1
s 41633
= 41634 209
add0 45
law 41636
refl 41632
law 41638
subst 41635 41631 45 41637 41639
addS 45 1
law 41641
subst 41613 41632 41629 41640 41642
refl 41611
law 41644
subst 41630 41611 41629 41643 41645
= 41608 209
refl 41607
law 41648
subst 41647 28 45 22104 41649
subst 41610 41629 41611 41646 41650
subst 41610 41611 41606 41628 41651
subst 41609 41607 41606 41652 41649
+ 31523 8
= 41654 0
+ 57 151
= 41656 462
refl 41561
law 41658
subst 41657 28 45 22104 41659
= 41369 41351
spec 24381 20 24382
spec 41661 0 41662
subst 41655 41561 41606 41660 41663
= 41598 16
= 1548 0
= 0 22416
= 22416 0
= 31554 209
refl 22455
law 41670
subst 41669 1292 20 10992 41671
addS 20 1
law 41673
subst 41668 22455 184 41672 41674
refl 22387
law 41676
subst 41667 22387 184 41675 41677
subst 41666 22387 41104 41622 41678
refl 185
law 41680
subst 41665 184 41104 41679 41681
subst 41605 41560 41606 41664 41682
subst 41605 41606 41607 41653 41683
subst 41599 28 8 41604 41684
mp 186 41597 41685
intro 41686
mp 20704 2377 41687
intro 41688
gen 41689
mp 123 2377 41690
intro 41691
dne 41692
intro 41693
gen 41694
gen 41695
mp 192 41596 41696
intro 41697
spec 146 0 2377
= 26781 21
= 22394 129
= 270 128
imp 41701 41702
= 408 11
= 294 8
imp 41704 41705
all 41706
spec 43 129 2377
spec 41707 20 41708
spec 41703 8 41709
+ 149 8
= 0 41711
= 41711 0
+ 1202 8
= 41714 0
+ 8 2233
spec 35 128 23876
+ 20 270
= 41718 28
refl 23872
law 41720
subst 41719 129 2233 13357 41721
spec 26362 0 26363
subst 41715 23872 41716 41722 41723
subst 41715 41716 26784 41717 41724
= 41711 16
refl 175
law 41727
subst 41726 151 19743 19814 41728
subst 41713 26187 26784 41725 41729
subst 41712 175 26784 41730 41728
subst 26783 26784 175 41731 26815
subst 26783 175 21 2377 41732
mp 41700 41710 41733
mp 130 41699 41734
intro 41735
mp 148 2377 41736
intro 41737
gen 41738
mp 178 2377 41739
intro 41740
dne 41741
intro 41742
gen 41743
gen 41744
gen 41745
mp 183 41698 41746
intro 41747
= 31465 162
imp 41749 95
all 41750
imp 41751 95
= 31477 422
imp 41753 95
all 41754
imp 41755 95
+ 13409 372
+ 422 41757
= 41758 162
spec 41754 41757 2377
+ 2190 70
+ 522 41761
= 41762 13403
= 0 350
refl 351
law 41765
subst 41764 351 143 2377 41766
subst 18869 143 351 41767 20833
* 350 8
+ 2190 41769
+ 522 41770
* 350 0
= 41771 41772
subst 13358 129 20 2377 13360
subst 1586 20 129 41774 17845
= 41771 0
+ 13409 2189
+ 1922 41777
+ 70 41778
* 351 129
* 350 270
= 0 41781
= 41781 0
* 23722 2233
* 23835 2243
= 41785 0
+ 1922 2189
+ 39984 41787
+ 2274 11956
+ 39987 41789
= 41790 0
+ 13409 41787
+ 70 41792
+ 2190 41789
+ 490 41794
= 41795 31761
spec 35298 2189 35299
refl 41793
law 41798
subst 41796 41792 41778 41797 41799
spec 40001 41787 40002
subst 41791 41793 41779 41800 41801
* 268 2233
+ 17971 41803
* 265 2243
+ 40006 41805
= 41806 0
+ 39984 41803
+ 39987 41805
= 41809 40000
= 41805 0
+ 376 422
+ 1849 522
= 41813 0
+ 1922 422
+ 2274 522
= 41816 11307
refl 41815
law 41818
subst 41817 422 2189 13223 41819
+ 0 522
= 41813 41821
refl 41812
law 41823
subst 41822 376 1922 11885 41824
subst 41814 41815 41787 41820 41825
spec 16669 0 16670
spec 16622 128 41827
subst 41811 41812 41787 41826 41828
refl 41808
law 41830
subst 41810 41803 41787 41829 41831
+ 0 41805
= 41806 41833
refl 41804
law 41835
subst 41834 17971 39984 40036 41836
subst 41807 41808 41788 41832 41837
* 23835 0
+ 76 2269
= 41839 41840
spec 37685 268 37686
spec 41841 2233 41842
subst 41786 41804 41788 41838 41843
subst 41786 41788 41779 41802 41844
* 23722 129
* 23835 270
= 41847 41839
refl 41846
law 41849
subst 41848 129 2233 13357 41850
= 41781 37761
refl 41780
law 41853
subst 41852 351 23722 23771 41854
subst 41783 41846 41784 41851 41855
subst 41783 41784 41779 41845 41856
subst 41782 41780 41779 41857 41854
+ 1922 13409
+ 70 41859
+ 2189 41860
+ 2274 2190
+ 490 41862
+ 11956 41863
= 41864 0
+ 2189 41859
+ 70 41866
+ 11956 41862
+ 490 41868
= 41869 31761
= 41868 0
+ 2189 13409
+ 1922 41872
+ 11956 2190
+ 2274 41874
= 41875 11307
spec 12467 13409 12468
refl 41873
law 41878
subst 41876 41872 41777 41877 41879
spec 12475 13409 12483
subst 41871 41873 41778 41880 41881
refl 41867
law 41883
subst 41870 41866 41778 41882 41884
spec 32304 41859 32305
subst 41865 41867 41779 41885 41886
+ 13409 35399
+ 2189 41888
+ 11956 41770
= 41890 12439
= 41770 0
+ 70 1922
+ 13409 41893
+ 490 2274
+ 2190 41895
= 41896 0
+ 13409 1922
+ 70 41898
+ 2190 2274
+ 490 41900
= 41901 31761
spec 17234 1922 17235
refl 41899
law 41904
subst 41902 41898 41859 41903 41905
spec 37932 1922 37933
subst 41897 41899 41860 41906 41907
= 41770 17232
= 41769 0
* 23722 0
* 23835 8
= 41912 0
+ 65 376
+ 75 1849
= 41915 0
+ 70 376
+ 490 1849
= 41918 31761
refl 41917
law 41920
subst 41919 376 1922 11885 41921
= 41915 11889
refl 41914
law 41924
subst 41923 65 70 23442 41925
subst 41916 41917 41893 41922 41926
spec 41841 0 41842
subst 41913 41914 41893 41927 41928
= 41769 70
refl 35399
law 41931
subst 41930 351 23722 23771 41932
subst 41910 41911 41893 41929 41933
refl 41888
law 41935
subst 41909 35399 41893 41934 41936
subst 41892 41894 41860 41908 41937
refl 41889
law 41939
subst 41891 41888 41860 41938 41940
+ 0 41770
= 41771 41942
+ 422 41888
refl 41944
law 41945
subst 41943 422 2189 13223 41946
subst 41776 41889 41861 41941 41947
subst 41776 41861 41779 41887 41948
subst 41776 41779 41780 41858 41949
subst 41773 129 20 41775 41950
subst 41763 351 143 41768 41951
mp 41759 41760 41952
intro 41953
mp 41756 2377 41954
intro 41955
gen 41956
mp 132 2377 41957
intro 41958
dne 41959
mp 41752 2377 41960
intro 41961
gen 41962
mp 147 2377 41963
intro 41964
dne 41965
intro 41966
intro 41967
gen 41968
gen 41969
gen 41970
gen 41971
mp 174 41748 41972
intro 41973
+ 1350 0
= 41975 149
imp 41976 95
all 41977
imp 41978 95
+ 24706 0
= 41980 1350
imp 41981 95
all 41982
imp 41983 95
+ 1350 11
= 41985 149
spec 41982 11 2377
+ 24706 21
= 41988 2233
+ 350 0
= 41988 41990
= 41988 0
+ 0 24710
+ 351 129
+ 350 270
= 0 41995
= 41995 0
+ 23722 2233
+ 23835 2243
= 41999 0
+ 8 40606
spec 35 24709 23876
+ 8 40609
+ 20 40611
= 42004 28
refl 42003
law 42006
subst 42005 40609 40606 40622 42007
spec 23854 2233 23855
subst 42000 42003 42001 42008 42009
subst 42000 42001 41993 42002 42010
+ 23722 129
+ 23835 270
= 42013 23852
refl 42012
law 42015
subst 42014 129 2233 13357 42016
= 41995 23725
refl 41994
law 42019
subst 42018 351 23722 23771 42020
subst 41997 42012 41998 42017 42021
subst 41997 41998 41993 42011 42022
subst 41996 41994 41993 42023 42020
+ 24709 16
+ 24756 2232
= 42026 0
+ 128 23833
+ 143 23836
= 42029 0
+ 0 24768
+ 8 24770
= 42032 11
refl 42031
law 42034
subst 42033 24768 24710 24779 42035
spec 24841 23722 26797
subst 42030 42031 41993 42036 42037
+ 268 16
+ 128 42039
+ 143 36029
= 42041 144
= 36029 0
= 36035 11
refl 36199
law 42045
subst 42044 351 23722 23771 42046
spec 22075 8 24243
subst 42043 36199 23833 42047 42048
refl 42040
law 42050
subst 42042 42039 23833 42049 42051
spec 24798 16 24803
subst 42027 42040 42028 42052 42053
subst 42027 42028 41993 42038 42054
+ 24709 11
+ 24756 21
= 42057 24796
refl 42056
law 42059
subst 42058 11 16 11176 42060
+ 0 21
= 41988 42062
refl 41985
law 42064
subst 42063 1350 24709 24733 42065
subst 41992 42056 42025 42061 42066
subst 41992 42025 41993 42055 42067
subst 41992 41993 41994 42024 42068
subst 41991 129 20 41775 42069
subst 41989 351 143 41768 42070
mp 41986 41987 42071
intro 42072
mp 41984 2377 42073
intro 42074
gen 42075
mp 132 2377 42076
intro 42077
dne 42078
mp 41979 2377 42079
intro 42080
gen 42081
mp 147 2377 42082
intro 42083
dne 42084
intro 42085
intro 42086
gen 42087
gen 42088
gen 42089
gen 42090
mp 161 41974 42091
intro 42092
= 24839 20
spec 20689 11 2377
+ 268 21
= 42096 0
= 42096 16
= 0 294
refl 270
law 42100
subst 42099 270 128 2377 42101
subst 17979 128 270 42102 17981
+ 294 8
= 0 42104
= 42104 0
+ 13303 8
= 42107 0
+ 8 10988
spec 35 143 23876
+ 20 351
= 42111 28
refl 24840
law 42113
subst 42112 144 10988 23813 42114
spec 23702 0 23707
subst 42108 24840 42109 42115 42116
subst 42108 42109 23690 42110 42117
= 42104 16
refl 22394
law 42120
subst 42119 270 2243 23728 42121
subst 42106 26205 23690 42118 42122
subst 42105 22394 23690 42123 42121
+ 143 16
+ 268 2232
= 42126 0
spec 24306 8 24307
subst 42127 23725 23690 23731 42128
= 42096 269
refl 24839
law 42131
subst 42130 11 16 11176 42132
subst 42097 42125 23690 42129 42133
subst 42097 23690 22394 42124 42134
subst 42098 270 128 42103 42135
subst 42097 129 20 41775 42136
mp 42094 42095 42137
intro 42138
mp 20691 2377 42139
intro 42140
gen 42141
mp 132 2377 42142
intro 42143
dne 42144
mp 22402 2377 42145
intro 42146
gen 42147
mp 132 2377 42148
intro 42149
dne 42150
intro 42151
intro 42152
gen 42153
gen 42154
gen 42155
mp 142 42093 42156
intro 42157
spec 122 1 2377
subst 27163 8 0 2377 11180
mp 27176 42159 42160
intro 42161
intro 42162
gen 42163
gen 42164
mp 127 42158 42165
intro 42166
spec 116 0 2377
mp 6 42168 11125
intro 42169
gen 42170
mp 119 42167 42171
intro 42172
spec 111 1 2377
mp 3 42174 11116
intro 42175
gen 42176
mp 114 42173 42177
intro 42178
spec 106 1 2377
mp 52 42180 11003
intro 42181
gen 42182
mp 109 42179 42183
intro 42184
spec 101 0 2377
mp 62 42186 23799
intro 42187
gen 42188
mp 104 42185 42189
intro 42190
gen 18173
mp 99 42191 42192
intro 42193
* 75 209
* 20 237
= 42195 42196
imp 90 42197
all 42198
* 65 1
* 8 51
= 42200 42201
ind 90
* 75 1
= 42204 0
= 1926 76
= 0 2062
refl 51
law 42208
subst 42207 51 1 11003 42209
refl 2062
law 42211
subst 42206 1 51 42210 42212
= 0 1926
subst 42214 2062 1 11010 42212
subst 19283 2062 42201 42213 42215
mul0 65
law 42217
subst 42205 1 42201 42216 42218
mp 42202 42203 42219
* 259 9
= 42221 0
+ 88 75
* 259 8
+ 42224 259
= 42225 0
+ 89 75
* 128 75
+ 42228 259
= 42229 0
+ 65 8
* 20 42231
+ 75 20
* 128 42233
= 42234 309
= 0 41078
mulS 8 0
law 42237
refl 237
law 42239
subst 42236 237 42231 42238 42240
refl 42232
law 42242
subst 42235 42231 237 42241 42243
= 0 42234
* 128 1571
+ 42228 309
= 42246 42247
spec 33848 65 33849
spec 42248 8 42249
subst 42245 42232 42227 42250 42243
subst 42230 42232 42196 42244 42251
= 42225 26573
refl 42223
law 42254
subst 42253 88 89 2377 42255
subst 42226 42227 42196 42252 42256
mulS 75 0
law 42258
subst 42222 42223 42196 42257 42259
intro 42260
gen 42261
mp 42199 42220 42262
gen 42263
gen 42264
mp 93 42194 42265
intro 42266
* 429 8
= 42268 0
= 17830 0
+ 13454 70
= 17313 0
+ 76 70
+ 164 490
= 42274 20126
spec 72 0 2377
spec 71 8 42276
refl 42273
law 42278
subst 42275 70 65 42277 42279
= 17313 41157
spec 71 20 42276
refl 42271
law 42283
subst 42281 13454 76 42282 42284
subst 42272 42273 83 42280 42285
* 8 129
+ 13409 65
= 42287 42288
spec 79 20 33548
spec 42289 8 42290
subst 42270 42271 83 42286 42291
* 429 0
= 42293 17827
spec 72 21 2377
spec 42294 0 42295
subst 42269 33569 83 42292 42296
gen 42297
gen 42298
gen 42299
mp 87 42267 42300
intro 42301
* 20 41272
+ 75 236
= 42303 42304
imp 78 42305
all 42306
* 8 2
+ 65 2062
= 42308 42309
ind 78
* 20 1190
= 42312 0
= 75 0
+ 65 1
+ 75 1
= 42316 1571
refl 42315
law 42318
subst 42317 1 2062 42215 42319
= 0 42316
add0 65
law 42322
subst 42321 42315 65 42323 42319
subst 42314 42315 42309 42320 42324
= 42312 76
refl 42308
law 42327
subst 42326 2 0 11116 42328
subst 42313 65 42309 42325 42329
mp 42310 42311 42330
* 128 41286
= 42332 0
* 20 12
* 128 41284
= 42335 0
+ 74 20
* 128 21
+ 42338 128
= 42339 0
+ 77 20
+ 259 164
+ 42342 128
= 42343 0
+ 76 20
+ 75 42345
+ 164 128
+ 259 42347
= 42348 1691
mulS 20 0
law 42350
subst 41000 236 42345 42351 27231
refl 42346
law 42353
subst 42349 42345 236 42352 42354
+ 42342 0
+ 259 20126
= 42356 42357
+ 20439 0
+ 414 11
= 42359 42360
all 42361
spec 26 75 2377
spec 42362 76 42363
spec 42358 20 42364
subst 42344 42346 42304 42355 42365
= 42339 2233
refl 42337
law 42368
subst 42367 74 77 2377 42369
subst 42340 42341 42304 42366 42370
mulS 20 11
law 42372
subst 42336 42337 42304 42371 42373
= 42332 309
refl 42303
law 42376
subst 42375 41272 12 41289 42377
subst 42333 42334 42304 42374 42378
intro 42379
gen 42380
mp 42307 42331 42381
gen 42382
gen 42383
mp 81 42302 42384
intro 42385
* 209 8
= 237 42387
imp 71 42388
all 42389
= 51 54
ind 71
= 2062 0
subst 23058 54 1 17399 23060
subst 42393 1 54 42394 11003
mp 42391 42392 42395
= 41078 0
= 42233 0
+ 70 8
* 9 20
= 0 42400
spec 68 0 2377
spec 67 8 42402
refl 42387
law 42404
subst 42401 42387 42399 42403 42405
= 42233 45
refl 42231
law 42408
subst 42407 65 70 2377 42409
subst 42398 42399 42387 42406 42410
subst 42397 42231 42387 42411 42238
intro 42412
gen 42413
mp 42390 42396 42414
gen 42415
mp 73 42386 42416
intro 42417
* 9 209
+ 237 209
= 42419 42420
imp 67 42421
all 42422
+ 51 1
= 22746 42424
ind 67
= 22750 0
+ 2062 1
= 0 42428
add0 51
law 42430
refl 42424
law 42432
subst 42429 42424 51 42431 42433
subst 19283 51 42424 42434 42210
subst 42427 1 42424 42435 22754
mp 42425 42426 42436
* 184 9
= 42438 0
+ 20721 184
= 42440 0
+ 66 9
+ 75 8
+ 42443 184
= 42444 0
+ 66 8
s 42446
+ 42443 20
s 42448
= 42449 0
+ 42231 0
s 42451
+ 42233 8
s 42453
= 42454 0
+ 42231 209
+ 42233 9
= 42457 41535
refl 42456
law 42459
subst 42458 42231 237 42241 42460
= 0 42457
addS 42231 0
law 42463
subst 42462 42456 42452 42464 42460
subst 42455 42456 42420 42461 42465
= 42449 209
+ 42443 0
+ 1571 8
= 42468 42469
+ 20371 0
+ 1691 8
= 42471 42472
all 42473
spec 32 65 2377
spec 42474 0 42475
spec 42470 8 42476
refl 42447
law 42478
subst 42467 42446 42451 42477 42479
subst 42450 42452 42420 42466 42480
addS 66 8
law 42482
subst 42445 42447 42420 42481 42483
= 42440 41539
subst 42485 64 66 2377 22881
subst 42441 42442 42420 42484 42486
mulS 9 0
law 42488
subst 42439 22879 42420 42487 42489
intro 42490
gen 42491
mp 42423 42437 42492
gen 42493
mp 69 42418 42494
intro 42495
* 57 209
= 42497 209
imp 62 42498
all 42499
= 2781 1
ind 62
mp 42501 42502 13806
* 57 9
= 42504 0
+ 61 57
+ 566 57
= 42507 0
+ 61 1
s 42509
+ 566 1
s 42511
= 42512 0
s 61
s 566
= 42515 209
refl 42514
law 42517
subst 42516 61 0 2377 42518
= 42512 209
add0 61
law 42521
refl 42510
law 42523
subst 42520 42509 61 42522 42524
subst 42513 42514 209 42519 42525
addS 61 1
law 42527
subst 42508 42510 209 42526 42528
mulS 57 0
law 42530
subst 42505 42506 209 42529 42531
intro 42532
gen 42533
mp 42500 42503 42534
mp 63 42496 42535
intro 42536
= 2309 0
+ 51 0
+ 2062 8
= 42540 0
= 42540 16
refl 42539
law 42543
subst 42542 51 1 11003 42544
subst 42541 5 0 11125 42545
mulS 0 1
law 42547
subst 42538 42539 0 42546 42548
gen 42549
mp 60 42537 42550
intro 42551
= 27206 1
imp 55 42553
all 42554
= 2017 1
ind 55
mp 42556 42557 13786
= 27222 0
+ 54 1
+ 558 1
= 42561 0
add0 54
law 42563
subst 42562 54 1 2377 42564
mulS 1 0
law 42566
subst 42559 42560 1 42565 42567
intro 42568
gen 42569
mp 42555 42558 42570
mp 56 42552 42571
intro 42572
gen 11003
mp 53 42573 42574
intro 42575
= 129 28
imp 42577 41007
= 144 11
imp 42579 20454
all 42580
spec 43 20 2377
spec 42581 8 42582
spec 42578 0 42583
= 19743 0
spec 17 8 22488
subst 42585 16 11 42586 2377
subst 40918 45 11 42587 22104
mp 39 42584 42588
intro 42589
gen 42590
gen 42591
gen 42592
mp 50 42576 42593
intro 42594
+ 20 209
= 42596 41272
imp 42597 40
imp 41 42598
all 42599
imp 1191 120
ind 41
subst 27163 2 0 11116 2377
subst 1758 1190 0 42603 24995
intro 42604
mp 42601 42602 42605
= 41607 12
inj 28 11
law 42608
+ 128 9
= 42610 0
subst 42611 41272 12 41289 2377
= 0 42610
addS 20 0
law 42614
refl 42596
law 42616
subst 42613 42596 41607 42615 42617
subst 41610 42596 12 42612 42618
mp 42607 42609 42619
mp 39 2377 42620
intro 42621
intro 42622
gen 42623
mp 42600 42606 42624
gen 42625
gen 42626
mp 44 42595 42627
intro 42628
+ 128 21
= 42630 0
+ 429 8
= 42632 0
+ 2232 0
spec 26381 0 26382
= 42632 16
refl 22
law 42637
subst 42636 21 2232 13366 42638
subst 42633 42634 34 42635 42639
= 0 42632
+ 429 0
= 42642 35961
spec 24865 8 24866
spec 42643 0 42644
subst 42641 22 23 42645 42638
subst 42631 22 34 42640 42646
gen 42647
gen 42648
gen 42649
mp 38 42629 42650
intro 42651
+ 20 16
+ 151 20
= 0 42654
spec 24865 0 24866
spec 23704 8 42656
refl 29
law 42658
subst 42655 29 42653 42657 42659
= 42630 129
refl 23
law 42662
subst 42661 11 16 11176 42663
subst 42631 42653 29 42660 42664
subst 42633 23 29 42665 42645
gen 42666
gen 42667
gen 42668
mp 33 42652 42669
intro 42670
+ 21 209
+ 20 41272
= 42672 42673
imp 24 42674
all 42675
+ 11 1
= 42677 23298
ind 24
+ 21 1
= 42680 0
= 21 28
subst 42682 0 2 23452 40952
add0 11
law 42684
subst 42681 11 23298 42683 42685
mp 42678 42679 42686
+ 429 9
= 42688 0
s 22
s 42632
= 42691 0
s 23
s 42630
= 42694 0
+ 20 12
+ 128 41284
= 42697 129
refl 42696
law 42699
subst 42698 12 41272 41292 42700
= 0 42697
addS 20 11
law 42703
subst 42702 42696 42693 42704 42700
subst 42695 42696 42673 42701 42705
= 42691 209
refl 42690
law 42708
subst 42707 22 23 2377 42709
subst 42692 42693 42673 42706 42710
addS 21 0
law 42712
subst 42689 42690 42673 42711 42713
intro 42714
gen 42715
mp 42676 42687 42716
gen 42717
gen 42718
mp 27 42671 42719
intro 42720
+ 209 8
= 41272 42722
imp 17 42723
all 42724
= 2 5
ind 17
subst 27176 0 5 25027 11116
mp 42726 42727 42728
s 16
+ 9 20
= 0 42731
spec 14 0 2377
spec 13 8 42733
refl 42722
law 42735
subst 42732 42722 42730 42734 42736
= 41284 209
refl 12
law 42739
subst 42738 11 16 2377 42740
subst 41285 42730 42722 42737 42741
subst 41547 12 42722 42742 41289
intro 42743
gen 42744
mp 42725 42729 42745
gen 42746
mp 19 42721 42747
intro 42748
+ 9 209
s 41272
= 42750 42751
imp 13 42752
all 42753
+ 209 1
= 42755 22494
ind 13
+ 9 1
= 42758 0
subst 41488 0 2 23452 41510
add0 209
law 42761
subst 42759 209 22494 42760 42762
mp 42756 42757 42763
+ 184 9
= 42765 0
s 10
s 41548
= 42768 0
s 12
s 41284
= 42771 209
refl 42770
law 42773
subst 42772 12 41272 41292 42774
= 42768 209
refl 42767
law 42777
subst 42776 10 12 2377 42778
subst 42769 42770 42751 42775 42779
addS 9 0
law 42781
subst 42766 42767 42751 42780 42782
intro 42783
gen 42784
mp 42754 42764 42785
gen 42786
mp 15 42749 42787
intro 42788
+ 1 209
= 42790 209
imp 6 42791
all 42792
= 1192 1
ind 6
mp 42794 42795 10998
+ 1 9
= 42797 0
s 5
s 9852
= 42800 209
refl 42799
law 42802
subst 42801 5 0 2377 42803
addS 1 0
law 42805
subst 42798 42799 209 42804 42806
intro 42807
gen 42808
mp 42793 42796 42809
mp 7 42789 42810
intro 42811
gen 11116
mp 4 42812 42813"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((((n9 + 0) = (n10 + 0)) → (((n11 + 0) = (n12 + 0)) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n2) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n1)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n4) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n6) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n5)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n8) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n10) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n9)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n12) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + (((n33 * n5) + (n34 * n6)) + ((n36 * n7) + (n35 * n8)))) + 0) = (((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + (((n34 * n5) + (n33 * n6)) + ((n35 * n7) + (n36 * n8)))) + (Nat.succ 0))) → ((((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + ((((n33 * n7) + (n34 * n8)) + ((n35 * n5) + (n36 * n6))) + ((n36 * n7) + (n35 * n8)))) + 0) = ((((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + ((((n34 * n7) + (n33 * n8)) + ((n36 * n5) + (n35 * n6))) + ((n35 * n7) + (n36 * n8)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((n13 * n29) + (n14 * n30)) + ((n16 * n31) + (n15 * n32))) + 0) = ((((n14 * n29) + (n13 * n30)) + ((n15 * n31) + (n16 * n32))) + (Nat.succ 0))) → (((((((n13 * n31) + (n14 * n32)) + ((n15 * n29) + (n16 * n30))) + ((n16 * n31) + (n15 * n32))) + 0) = (((((n14 * n31) + (n13 * n32)) + ((n16 * n29) + (n15 * n30))) + ((n15 * n31) + (n16 * n32))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n1 * n1) + (n2 * n2)) + ((n4 * n3) + (n3 * n4))) + n30) = ((((n2 * n1) + (n1 * n2)) + ((n3 * n3) + (n4 * n4))) + n29)) → (((((((n1 * n3) + (n2 * n4)) + ((n3 * n1) + (n4 * n2))) + ((n4 * n3) + (n3 * n4))) + n32) = (((((n2 * n3) + (n1 * n4)) + ((n4 * n1) + (n3 * n2))) + ((n3 * n3) + (n4 * n4))) + n31)) → False)) → False) → ((((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + n18) = ((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + n17)) → (((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + n20) = (((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n5 * n5) + (n6 * n6)) + ((n8 * n7) + (n7 * n8))) + n30) = ((((n6 * n5) + (n5 * n6)) + ((n7 * n7) + (n8 * n8))) + n29)) → (((((((n5 * n7) + (n6 * n8)) + ((n7 * n5) + (n8 * n6))) + ((n8 * n7) + (n7 * n8))) + n32) = (((((n6 * n7) + (n5 * n8)) + ((n8 * n5) + (n7 * n6))) + ((n7 * n7) + (n8 * n8))) + n31)) → False)) → False) → ((((((((n29 * n5) + (n30 * n6)) + ((n32 * n7) + (n31 * n8))) + n22) = ((((n30 * n5) + (n29 * n6)) + ((n31 * n7) + (n32 * n8))) + n21)) → (((((((n29 * n7) + (n30 * n8)) + ((n31 * n5) + (n32 * n6))) + ((n32 * n7) + (n31 * n8))) + n24) = (((((n30 * n7) + (n29 * n8)) + ((n32 * n5) + (n31 * n6))) + ((n31 * n7) + (n32 * n8))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n9 * n9) + (n10 * n10)) + ((n12 * n11) + (n11 * n12))) + n30) = ((((n10 * n9) + (n9 * n10)) + ((n11 * n11) + (n12 * n12))) + n29)) → (((((((n9 * n11) + (n10 * n12)) + ((n11 * n9) + (n12 * n10))) + ((n12 * n11) + (n11 * n12))) + n32) = (((((n10 * n11) + (n9 * n12)) + ((n12 * n9) + (n11 * n10))) + ((n11 * n11) + (n12 * n12))) + n31)) → False)) → False) → ((((((((n29 * n9) + (n30 * n10)) + ((n32 * n11) + (n31 * n12))) + n26) = ((((n30 * n9) + (n29 * n10)) + ((n31 * n11) + (n32 * n12))) + n25)) → (((((((n29 * n11) + (n30 * n12)) + ((n31 * n9) + (n32 * n10))) + ((n32 * n11) + (n31 * n12))) + n28) = (((((n30 * n11) + (n29 * n12)) + ((n32 * n9) + (n31 * n10))) + ((n31 * n11) + (n32 * n12))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n17 + n21) + (((n14 * n25) + (n13 * n26)) + ((n15 * n27) + (n16 * n28)))) = ((n18 + n22) + (((n13 * n25) + (n14 * n26)) + ((n16 * n27) + (n15 * n28))))) → ((((n19 + n23) + ((((n14 * n27) + (n13 * n28)) + ((n16 * n25) + (n15 * n26))) + ((n15 * n27) + (n16 * n28)))) = ((n20 + n24) + ((((n13 * n27) + (n14 * n28)) + ((n15 * n25) + (n16 * n26))) + ((n16 * n27) + (n15 * n28))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 * n9) + (n10 * n10)) + ((n10 * n11) + (n9 * n12))) + ((n11 * n11) + (n12 * n12))) + 0) = (((((n10 * n9) + (n9 * n10)) + ((n9 * n11) + (n10 * n12))) + ((n12 * n11) + (n11 * n12))) + n0)) → False))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3)) → False)) → False) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((n9 + 0) = (n10 + 0)) ∧ ((n11 + 0) = (n12 + 0))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n2) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n1)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n4) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n3))))))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n6) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n5)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n8) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n7))))))) → False) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n10) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n9)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n12) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n11))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + (((n33 * n5) + (n34 * n6)) + ((n36 * n7) + (n35 * n8)))) + 0) = (((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + (((n34 * n5) + (n33 * n6)) + ((n35 * n7) + (n36 * n8)))) + (Nat.succ 0))) ∧ (((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + ((((n33 * n7) + (n34 * n8)) + ((n35 * n5) + (n36 * n6))) + ((n36 * n7) + (n35 * n8)))) + 0) = ((((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + ((((n34 * n7) + (n33 * n8)) + ((n36 * n5) + (n35 * n6))) + ((n35 * n7) + (n36 * n8)))) + 0))))))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((n13 * n29) + (n14 * n30)) + ((n16 * n31) + (n15 * n32))) + 0) = ((((n14 * n29) + (n13 * n30)) + ((n15 * n31) + (n16 * n32))) + (Nat.succ 0))) ∧ ((((((n13 * n31) + (n14 * n32)) + ((n15 * n29) + (n16 * n30))) + ((n16 * n31) + (n15 * n32))) + 0) = (((((n14 * n31) + (n13 * n32)) + ((n16 * n29) + (n15 * n30))) + ((n15 * n31) + (n16 * n32))) + 0))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n1 * n1) + (n2 * n2)) + ((n4 * n3) + (n3 * n4))) + n30) = ((((n2 * n1) + (n1 * n2)) + ((n3 * n3) + (n4 * n4))) + n29)) ∧ ((((((n1 * n3) + (n2 * n4)) + ((n3 * n1) + (n4 * n2))) + ((n4 * n3) + (n3 * n4))) + n32) = (((((n2 * n3) + (n1 * n4)) + ((n4 * n1) + (n3 * n2))) + ((n3 * n3) + (n4 * n4))) + n31))) ∧ ((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + n18) = ((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + n17)) ∧ ((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + n20) = (((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + n19)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n5 * n5) + (n6 * n6)) + ((n8 * n7) + (n7 * n8))) + n30) = ((((n6 * n5) + (n5 * n6)) + ((n7 * n7) + (n8 * n8))) + n29)) ∧ ((((((n5 * n7) + (n6 * n8)) + ((n7 * n5) + (n8 * n6))) + ((n8 * n7) + (n7 * n8))) + n32) = (((((n6 * n7) + (n5 * n8)) + ((n8 * n5) + (n7 * n6))) + ((n7 * n7) + (n8 * n8))) + n31))) ∧ ((((((n29 * n5) + (n30 * n6)) + ((n32 * n7) + (n31 * n8))) + n22) = ((((n30 * n5) + (n29 * n6)) + ((n31 * n7) + (n32 * n8))) + n21)) ∧ ((((((n29 * n7) + (n30 * n8)) + ((n31 * n5) + (n32 * n6))) + ((n32 * n7) + (n31 * n8))) + n24) = (((((n30 * n7) + (n29 * n8)) + ((n32 * n5) + (n31 * n6))) + ((n31 * n7) + (n32 * n8))) + n23)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n9 * n9) + (n10 * n10)) + ((n12 * n11) + (n11 * n12))) + n30) = ((((n10 * n9) + (n9 * n10)) + ((n11 * n11) + (n12 * n12))) + n29)) ∧ ((((((n9 * n11) + (n10 * n12)) + ((n11 * n9) + (n12 * n10))) + ((n12 * n11) + (n11 * n12))) + n32) = (((((n10 * n11) + (n9 * n12)) + ((n12 * n9) + (n11 * n10))) + ((n11 * n11) + (n12 * n12))) + n31))) ∧ ((((((n29 * n9) + (n30 * n10)) + ((n32 * n11) + (n31 * n12))) + n26) = ((((n30 * n9) + (n29 * n10)) + ((n31 * n11) + (n32 * n12))) + n25)) ∧ ((((((n29 * n11) + (n30 * n12)) + ((n31 * n9) + (n32 * n10))) + ((n32 * n11) + (n31 * n12))) + n28) = (((((n30 * n11) + (n29 * n12)) + ((n32 * n9) + (n31 * n10))) + ((n31 * n11) + (n32 * n12))) + n27)))))))) ∧ ((((n17 + n21) + (((n14 * n25) + (n13 * n26)) + ((n15 * n27) + (n16 * n28)))) = ((n18 + n22) + (((n13 * n25) + (n14 * n26)) + ((n16 * n27) + (n15 * n28))))) ∧ (((n19 + n23) + ((((n14 * n27) + (n13 * n28)) + ((n16 * n25) + (n15 * n26))) + ((n15 * n27) + (n16 * n28)))) = ((n20 + n24) + ((((n13 * n27) + (n14 * n28)) + ((n15 * n25) + (n16 * n26))) + ((n16 * n27) + (n15 * n28))))))))))))))) → (((((((n9 * n9) + (n10 * n10)) + ((n10 * n11) + (n9 * n12))) + ((n11 * n11) + (n12 * n12))) + 0) = (((((n10 * n9) + (n9 * n10)) + ((n9 * n11) + (n10 * n12))) + ((n12 * n11) + (n11 * n12))) + n0)) → False))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3))) → False) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5))) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False)))))))))))))))) :=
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
