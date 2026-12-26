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
  peanis_table% "v n7
v n3
* 0 1
v n6
v n2
* 3 4
+ 2 5
v n4
v n1
* 7 8
v n5
v n0
* 10 11
+ 9 12
+ 6 13
z
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
s 15
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
+ 34 15
* 3 8
* 0 11
+ 36 37
* 7 1
* 10 4
+ 39 40
+ 38 41
+ 42 22
+ 43 15
= 35 44
bot
imp 45 46
imp 26 47
imp 48 46
imp 49 46
all 50
imp 51 46
imp 52 46
all 53
imp 54 46
imp 55 46
all 56
imp 57 46
imp 58 46
all 59
imp 60 46
imp 49 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
v n11
* 71 1
v n10
* 73 4
+ 72 74
v n8
* 76 8
v n9
* 78 11
+ 77 79
+ 75 80
+ 81 15
* 73 1
* 71 4
+ 83 84
* 78 8
* 76 11
+ 86 87
+ 85 88
+ 89 24
= 82 90
* 71 8
* 73 11
+ 92 93
* 78 1
* 76 4
+ 95 96
+ 94 97
+ 98 80
+ 99 15
* 73 8
* 71 11
+ 101 102
* 76 1
* 78 4
+ 104 105
+ 103 106
+ 107 88
+ 108 15
= 100 109
imp 110 46
imp 91 111
imp 112 46
imp 113 46
all 114
imp 115 46
imp 116 46
all 117
imp 118 46
imp 119 46
all 120
imp 121 46
imp 122 46
all 123
imp 124 46
* 71 0
* 73 3
+ 126 127
* 76 10
* 78 7
+ 129 130
+ 128 131
* 132 1
* 73 0
* 71 3
+ 134 135
* 78 10
* 76 7
+ 137 138
+ 136 139
* 140 4
+ 133 141
* 73 10
* 71 7
+ 143 144
* 76 0
* 78 3
+ 146 147
+ 145 148
+ 149 139
* 150 8
* 71 10
* 73 7
+ 152 153
* 78 0
* 76 3
+ 155 156
+ 154 157
+ 158 131
* 159 11
+ 151 160
+ 142 161
+ 162 15
* 140 1
* 132 4
+ 164 165
* 159 8
* 150 11
+ 167 168
+ 166 169
+ 170 24
= 163 171
* 132 8
* 140 11
+ 173 174
* 159 1
* 150 4
+ 176 177
+ 175 178
+ 179 161
+ 180 15
* 140 8
* 132 11
+ 182 183
* 150 1
* 159 4
+ 185 186
+ 184 187
+ 188 169
+ 189 15
= 181 190
imp 191 46
imp 172 192
imp 193 46
imp 194 46
all 195
imp 196 46
imp 197 46
all 198
imp 199 46
imp 200 46
all 201
imp 202 46
imp 203 46
all 204
imp 205 46
imp 61 206
imp 125 207
all 208
all 209
all 210
all 211
all 212
all 213
all 214
all 215
v n15
* 0 217
v n14
* 3 219
+ 218 220
v n13
* 7 222
v n12
* 10 224
+ 223 225
+ 221 226
* 1 71
* 4 73
+ 228 229
* 11 78
* 8 76
+ 231 232
+ 230 233
+ 227 234
+ 235 15
* 3 217
* 0 219
+ 237 238
* 10 222
* 7 224
+ 240 241
+ 239 242
* 4 71
* 1 73
+ 244 245
* 8 78
* 11 76
+ 247 248
+ 246 249
+ 243 250
+ 251 24
= 236 252
* 0 222
* 3 224
+ 254 255
* 10 217
* 7 219
+ 257 258
+ 256 259
+ 260 226
* 1 78
* 4 76
+ 262 263
* 8 71
* 11 73
+ 265 266
+ 264 267
+ 268 233
+ 261 269
+ 270 15
* 3 222
* 0 224
+ 272 273
* 7 217
* 10 219
+ 275 276
+ 274 277
+ 278 242
* 4 78
* 1 76
+ 280 281
* 11 71
* 8 73
+ 283 284
+ 282 285
+ 286 249
+ 279 287
+ 288 15
= 271 289
imp 290 46
imp 253 291
imp 292 46
imp 293 46
all 294
imp 295 46
imp 296 46
all 297
imp 298 46
imp 299 46
all 300
imp 301 46
imp 302 46
all 303
imp 304 46
imp 305 46
all 306
imp 307 46
imp 308 46
all 309
imp 310 46
imp 311 46
all 312
imp 313 46
imp 314 46
all 315
imp 316 46
imp 61 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
v n19
+ 327 15
v n18
+ 329 15
= 328 330
v n17
+ 332 15
v n16
+ 334 15
= 333 335
imp 336 46
imp 331 337
imp 338 46
imp 339 46
v n27
* 0 341
v n26
* 3 343
+ 342 344
v n25
* 7 346
v n24
* 10 348
+ 347 349
+ 345 350
v n23
* 1 352
v n22
* 4 354
+ 353 355
v n21
* 11 357
v n20
* 8 359
+ 358 360
+ 356 361
+ 351 362
+ 363 15
* 3 341
* 0 343
+ 365 366
* 10 346
* 7 348
+ 368 369
+ 367 370
* 4 352
* 1 354
+ 372 373
* 8 357
* 11 359
+ 375 376
+ 374 377
+ 371 378
+ 379 24
= 364 380
* 0 346
* 3 348
+ 382 383
* 10 341
* 7 343
+ 385 386
+ 384 387
+ 388 350
* 1 357
* 4 359
+ 390 391
* 8 352
* 11 354
+ 393 394
+ 392 395
+ 396 361
+ 389 397
+ 398 15
* 3 346
* 0 348
+ 400 401
* 7 341
* 10 343
+ 403 404
+ 402 405
+ 406 370
* 4 357
* 1 359
+ 408 409
* 11 352
* 8 354
+ 411 412
+ 410 413
+ 414 377
+ 407 415
+ 416 15
= 399 417
imp 418 46
imp 381 419
imp 420 46
imp 421 46
all 422
imp 423 46
imp 424 46
all 425
imp 426 46
imp 427 46
all 428
imp 429 46
imp 430 46
all 431
imp 432 46
imp 433 46
all 434
imp 435 46
imp 436 46
all 437
imp 438 46
imp 439 46
all 440
imp 441 46
imp 442 46
all 443
imp 444 46
* 217 217
* 219 219
+ 446 447
* 224 222
* 222 224
+ 449 450
+ 448 451
+ 452 4
* 219 217
* 217 219
+ 454 455
* 222 222
* 224 224
+ 457 458
+ 456 459
+ 460 1
= 453 461
* 217 222
* 219 224
+ 463 464
* 222 217
* 224 219
+ 466 467
+ 465 468
+ 469 451
+ 470 11
* 219 222
* 217 224
+ 472 473
* 224 217
* 222 219
+ 475 476
+ 474 477
+ 478 459
+ 479 8
= 471 480
imp 481 46
imp 462 482
imp 483 46
* 1 217
* 4 219
+ 485 486
* 11 222
* 8 224
+ 488 489
+ 487 490
+ 491 3
* 4 217
* 1 219
+ 493 494
* 8 222
* 11 224
+ 496 497
+ 495 498
+ 499 0
= 492 500
* 1 222
* 4 224
+ 502 503
* 8 217
* 11 219
+ 505 506
+ 504 507
+ 508 490
+ 509 7
* 4 222
* 1 224
+ 511 512
* 11 217
* 8 219
+ 514 515
+ 513 516
+ 517 498
+ 518 10
= 510 519
imp 520 46
imp 501 521
imp 522 46
imp 523 46
imp 484 524
imp 525 46
imp 526 46
all 527
imp 528 46
imp 529 46
all 530
imp 531 46
imp 532 46
all 533
imp 534 46
imp 535 46
all 536
imp 537 46
* 327 217
* 329 219
+ 539 540
* 334 222
* 332 224
+ 542 543
+ 541 544
+ 545 23
* 329 217
* 327 219
+ 547 548
* 332 222
* 334 224
+ 550 551
+ 549 552
+ 553 14
= 546 554
* 327 222
* 329 224
+ 556 557
* 332 217
* 334 219
+ 559 560
+ 558 561
+ 562 544
+ 563 43
* 329 222
* 327 224
+ 565 566
* 334 217
* 332 219
+ 568 569
+ 567 570
+ 571 552
+ 572 34
= 564 573
imp 574 46
imp 555 575
imp 576 46
+ 491 73
+ 499 71
= 578 579
+ 509 76
+ 518 78
= 581 582
imp 583 46
imp 580 584
imp 585 46
imp 586 46
imp 484 587
imp 588 46
imp 589 46
all 590
imp 591 46
imp 592 46
all 593
imp 594 46
imp 595 46
all 596
imp 597 46
imp 598 46
all 599
imp 600 46
v n30
+ 14 602
v n31
+ 23 604
= 603 605
v n28
+ 34 607
v n29
+ 43 609
= 608 610
imp 611 46
imp 606 612
imp 613 46
imp 614 46
imp 61 615
imp 616 46
imp 617 46
imp 601 618
imp 619 46
imp 620 46
all 621
imp 622 46
imp 623 46
all 624
imp 625 46
imp 626 46
all 627
imp 628 46
imp 629 46
all 630
imp 631 46
imp 632 46
all 633
imp 634 46
imp 635 46
all 636
imp 637 46
imp 638 46
all 639
imp 640 46
imp 641 46
all 642
imp 643 46
imp 644 46
all 645
imp 646 46
imp 647 46
all 648
imp 649 46
imp 650 46
all 651
imp 652 46
imp 653 46
all 654
imp 655 46
imp 577 656
imp 125 657
imp 538 658
imp 445 659
imp 340 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
+ 352 15
+ 354 15
= 682 683
+ 357 15
+ 359 15
= 685 686
imp 687 46
imp 684 688
imp 689 46
imp 690 46
+ 217 15
+ 219 15
= 692 693
+ 222 15
+ 224 15
= 695 696
imp 697 46
imp 694 698
imp 699 46
imp 700 46
* 0 604
* 3 602
+ 702 703
* 7 609
* 10 607
+ 705 706
+ 704 707
* 1 341
* 4 343
+ 709 710
* 11 346
* 8 348
+ 712 713
+ 711 714
+ 708 715
+ 716 15
* 3 604
* 0 602
+ 718 719
* 10 609
* 7 607
+ 721 722
+ 720 723
* 4 341
* 1 343
+ 725 726
* 8 346
* 11 348
+ 728 729
+ 727 730
+ 724 731
+ 732 24
= 717 733
* 0 609
* 3 607
+ 735 736
* 10 604
* 7 602
+ 738 739
+ 737 740
+ 741 707
* 1 346
* 4 348
+ 743 744
* 8 341
* 11 343
+ 746 747
+ 745 748
+ 749 714
+ 742 750
+ 751 15
* 3 609
* 0 607
+ 753 754
* 7 604
* 10 602
+ 756 757
+ 755 758
+ 759 723
* 4 346
* 1 348
+ 761 762
* 11 341
* 8 343
+ 764 765
+ 763 766
+ 767 730
+ 760 768
+ 769 15
= 752 770
imp 771 46
imp 734 772
imp 773 46
imp 774 46
all 775
imp 776 46
imp 777 46
all 778
imp 779 46
imp 780 46
all 781
imp 782 46
imp 783 46
all 784
imp 785 46
imp 786 46
all 787
imp 788 46
imp 789 46
all 790
imp 791 46
imp 792 46
all 793
imp 794 46
imp 795 46
all 796
imp 797 46
+ 708 362
+ 799 15
+ 724 378
+ 801 24
= 800 802
+ 742 397
+ 804 15
+ 760 415
+ 806 15
= 805 807
imp 808 46
imp 803 809
imp 810 46
imp 811 46
all 812
imp 813 46
imp 814 46
all 815
imp 816 46
imp 817 46
all 818
imp 819 46
imp 820 46
all 821
imp 822 46
imp 823 46
all 824
imp 825 46
imp 826 46
all 827
imp 828 46
imp 829 46
all 830
imp 831 46
imp 832 46
all 833
imp 834 46
* 352 545
* 354 553
+ 836 837
* 359 563
* 357 572
+ 839 840
+ 838 841
+ 842 23
* 354 545
* 352 553
+ 844 845
* 357 563
* 359 572
+ 847 848
+ 846 849
+ 850 14
= 843 851
* 352 563
* 354 572
+ 853 854
* 357 545
* 359 553
+ 856 857
+ 855 858
+ 859 841
+ 860 43
* 354 563
* 352 572
+ 862 863
* 359 545
* 357 553
+ 865 866
+ 864 867
+ 868 849
+ 869 34
= 861 870
imp 871 46
imp 852 872
imp 873 46
v n34
+ 14 875
v n35
+ 23 877
= 876 878
v n32
+ 34 880
v n33
+ 43 882
= 881 883
imp 884 46
imp 879 885
imp 886 46
imp 887 46
imp 61 888
imp 889 46
imp 890 46
imp 601 891
imp 892 46
imp 893 46
all 894
imp 895 46
imp 896 46
all 897
imp 898 46
imp 899 46
all 900
imp 901 46
imp 902 46
all 903
imp 904 46
imp 905 46
all 906
imp 907 46
imp 908 46
all 909
imp 910 46
imp 911 46
all 912
imp 913 46
imp 914 46
all 915
imp 916 46
imp 917 46
all 918
imp 919 46
imp 920 46
all 921
imp 922 46
imp 923 46
all 924
imp 925 46
imp 926 46
all 927
imp 928 46
+ 14 343
+ 23 341
= 930 931
+ 34 348
+ 43 346
= 933 934
imp 935 46
imp 932 936
imp 937 46
imp 938 46
imp 61 939
imp 940 46
imp 941 46
imp 601 942
imp 943 46
imp 944 46
all 945
imp 946 46
imp 947 46
all 948
imp 949 46
imp 950 46
all 951
imp 952 46
imp 953 46
all 954
imp 955 46
imp 956 46
all 957
imp 958 46
imp 959 46
all 960
imp 961 46
imp 962 46
all 963
imp 964 46
imp 965 46
all 966
imp 967 46
imp 968 46
all 969
imp 970 46
imp 971 46
all 972
imp 973 46
imp 974 46
all 975
imp 976 46
imp 977 46
all 978
imp 979 46
imp 980 46
imp 656 981
imp 982 46
imp 983 46
imp 929 984
imp 985 46
imp 874 986
imp 125 987
imp 538 988
imp 445 989
imp 835 990
imp 798 991
imp 701 992
imp 340 993
imp 691 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
imp 1019 46
imp 681 1020
imp 1021 46
imp 1022 46
imp 326 1023
imp 1024 46
imp 1025 46
imp 216 1026
imp 1027 46
imp 1028 46
imp 70 1029
imp 1030 46
* 71 71
* 73 73
+ 1032 1033
* 76 78
* 78 76
+ 1035 1036
+ 1034 1037
+ 1038 4
* 73 71
* 71 73
+ 1040 1041
* 78 78
* 76 76
+ 1043 1044
+ 1042 1045
+ 1046 1
= 1039 1047
* 71 78
* 73 76
+ 1049 1050
* 78 71
* 76 73
+ 1052 1053
+ 1051 1054
+ 1055 1037
+ 1056 11
* 73 78
* 71 76
+ 1058 1059
* 76 71
* 78 73
+ 1061 1062
+ 1060 1063
+ 1064 1045
+ 1065 8
= 1057 1066
imp 1067 46
imp 1048 1068
imp 1069 46
+ 234 3
+ 250 0
= 1071 1072
+ 269 7
+ 287 10
= 1074 1075
imp 1076 46
imp 1073 1077
imp 1078 46
imp 1079 46
imp 1070 1080
imp 1081 46
imp 1082 46
all 1083
imp 1084 46
imp 1085 46
all 1086
imp 1087 46
imp 1088 46
all 1089
imp 1090 46
imp 1091 46
all 1092
imp 1093 46
+ 81 3
+ 89 0
= 1095 1096
+ 99 7
+ 108 10
= 1098 1099
imp 1100 46
imp 1097 1101
imp 1102 46
imp 1103 46
all 1104
imp 1105 46
imp 1106 46
all 1107
imp 1108 46
imp 1109 46
all 1110
imp 1111 46
imp 1112 46
all 1113
imp 1114 46
imp 1094 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
* 327 327
* 329 329
+ 1125 1126
* 334 332
* 332 334
+ 1128 1129
+ 1127 1130
+ 1131 4
* 329 327
* 327 329
+ 1133 1134
* 332 332
* 334 334
+ 1136 1137
+ 1135 1138
+ 1139 1
= 1132 1140
* 327 332
* 329 334
+ 1142 1143
* 332 327
* 334 329
+ 1145 1146
+ 1144 1147
+ 1148 1130
+ 1149 11
* 329 332
* 327 334
+ 1151 1152
* 334 327
* 332 329
+ 1154 1155
+ 1153 1156
+ 1157 1138
+ 1158 8
= 1150 1159
imp 1160 46
imp 1141 1161
imp 1162 46
* 1 327
* 4 329
+ 1164 1165
* 11 332
* 8 334
+ 1167 1168
+ 1166 1169
+ 1170 219
* 4 327
* 1 329
+ 1172 1173
* 8 332
* 11 334
+ 1175 1176
+ 1174 1177
+ 1178 217
= 1171 1179
* 1 332
* 4 334
+ 1181 1182
* 8 327
* 11 329
+ 1184 1185
+ 1183 1186
+ 1187 1169
+ 1188 224
* 4 332
* 1 334
+ 1190 1191
* 11 327
* 8 329
+ 1193 1194
+ 1192 1195
+ 1196 1177
+ 1197 222
= 1189 1198
imp 1199 46
imp 1180 1200
imp 1201 46
imp 1202 46
imp 1163 1203
imp 1204 46
imp 1205 46
all 1206
imp 1207 46
imp 1208 46
all 1209
imp 1210 46
imp 1211 46
all 1212
imp 1213 46
imp 1214 46
all 1215
imp 1216 46
+ 132 4
+ 140 1
= 1218 1219
+ 159 11
+ 150 8
= 1221 1222
imp 1223 46
imp 1220 1224
imp 1225 46
* 327 1
* 329 4
+ 1227 1228
* 334 8
* 332 11
+ 1230 1231
+ 1229 1232
+ 1233 3
* 329 1
* 327 4
+ 1235 1236
* 332 8
* 334 11
+ 1238 1239
+ 1237 1240
+ 1241 0
= 1234 1242
* 327 8
* 329 11
+ 1244 1245
* 332 1
* 334 4
+ 1247 1248
+ 1246 1249
+ 1250 1232
+ 1251 7
* 329 8
* 327 11
+ 1253 1254
* 334 1
* 332 4
+ 1256 1257
+ 1255 1258
+ 1259 1240
+ 1260 10
= 1252 1261
imp 1262 46
imp 1243 1263
imp 1264 46
imp 1265 46
all 1266
imp 1267 46
imp 1268 46
all 1269
imp 1270 46
imp 1271 46
all 1272
imp 1273 46
imp 1274 46
all 1275
imp 1276 46
imp 1226 1277
imp 1217 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
all 1290
all 1291
all 1292
all 1293
all 1294
* 15 1
* 24 4
+ 1296 1297
* 15 8
* 24 11
+ 1299 1300
+ 1298 1301
+ 1302 3
* 24 1
* 15 4
+ 1304 1305
* 24 8
* 15 11
+ 1307 1308
+ 1306 1309
+ 1310 0
= 1303 1311
+ 1301 1306
+ 1313 1301
+ 1314 7
+ 1309 1298
+ 1316 1309
+ 1317 10
= 1315 1318
imp 1319 46
imp 1312 1320
imp 1321 46
imp 1322 46
all 1323
imp 1324 46
imp 1325 46
all 1326
imp 1327 46
imp 1328 46
all 1329
imp 1330 46
imp 1331 46
all 1332
imp 1333 46
imp 1334 46
+ 1302 73
+ 1310 71
= 1336 1337
+ 1314 76
+ 1317 78
= 1339 1340
imp 1341 46
imp 1338 1342
imp 1343 46
imp 1344 46
all 1345
imp 1346 46
imp 1347 46
all 1348
imp 1349 46
imp 1350 46
all 1351
imp 1352 46
imp 1353 46
all 1354
imp 1355 46
imp 1356 46
imp 1335 1357
imp 1115 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
+ 1302 0
+ 1310 3
= 1368 1369
+ 1314 10
+ 1317 7
= 1371 1372
imp 1373 46
imp 1370 1374
imp 1375 46
imp 1376 46
all 1377
imp 1378 46
imp 1379 46
all 1380
imp 1381 46
imp 1382 46
all 1383
imp 1384 46
imp 1385 46
all 1386
imp 1387 46
imp 1388 46
imp 1335 1389
all 1390
all 1391
all 1392
all 1393
+ 245 244
+ 248 247
+ 1395 1396
+ 227 1397
+ 1398 15
+ 229 228
+ 232 231
+ 1400 1401
+ 243 1402
+ 1403 24
= 1399 1404
+ 281 280
+ 284 283
+ 1406 1407
+ 1408 1396
+ 261 1409
+ 1410 15
+ 263 262
+ 266 265
+ 1412 1413
+ 1414 1401
+ 279 1415
+ 1416 15
= 1411 1417
imp 1418 46
imp 1405 1419
imp 1420 46
imp 1421 46
all 1422
imp 1423 46
imp 1424 46
all 1425
imp 1426 46
imp 1427 46
all 1428
imp 1429 46
imp 1430 46
all 1431
imp 1432 46
imp 1433 46
all 1434
imp 1435 46
imp 1436 46
all 1437
imp 1438 46
imp 1439 46
all 1440
imp 1441 46
imp 1442 46
all 1443
imp 1444 46
imp 317 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
imp 1454 46
imp 1394 1455
imp 1456 46
imp 1457 46
imp 1367 1458
imp 1459 46
imp 1460 46
imp 1295 1461
imp 1462 46
imp 1463 46
imp 1124 1464
imp 1465 46
* 217 1
* 219 4
+ 1467 1468
* 224 8
* 222 11
+ 1470 1471
+ 1469 1472
+ 1473 73
* 219 1
* 217 4
+ 1475 1476
* 222 8
* 224 11
+ 1478 1479
+ 1477 1480
+ 1481 71
= 1474 1482
* 217 8
* 219 11
+ 1484 1485
* 222 1
* 224 4
+ 1487 1488
+ 1486 1489
+ 1490 1472
+ 1491 76
* 219 8
* 217 11
+ 1493 1494
* 224 1
* 222 4
+ 1496 1497
+ 1495 1498
+ 1499 1480
+ 1500 78
= 1492 1501
imp 1502 46
imp 1483 1503
imp 1504 46
imp 1505 46
all 1506
imp 1507 46
imp 1508 46
all 1509
imp 1510 46
imp 1511 46
all 1512
imp 1513 46
imp 1514 46
all 1515
imp 1516 46
+ 1473 3
+ 1481 0
= 1518 1519
+ 1491 7
+ 1500 10
= 1521 1522
imp 1523 46
imp 1520 1524
imp 1525 46
imp 1526 46
all 1527
imp 1528 46
imp 1529 46
all 1530
imp 1531 46
imp 1532 46
all 1533
imp 1534 46
imp 1535 46
all 1536
imp 1537 46
imp 1115 1538
imp 1517 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
all 1546
all 1547
all 1548
all 1549
all 1550
all 1551
+ 1233 219
+ 1241 217
= 1553 1554
+ 1251 224
+ 1260 222
= 1556 1557
imp 1558 46
imp 1555 1559
imp 1560 46
imp 1561 46
all 1562
imp 1563 46
imp 1564 46
all 1565
imp 1566 46
imp 1567 46
all 1568
imp 1569 46
imp 1570 46
all 1571
imp 1572 46
+ 1233 73
+ 1241 71
= 1574 1575
+ 1251 76
+ 1260 78
= 1577 1578
imp 1579 46
imp 1576 1580
imp 1581 46
imp 1582 46
all 1583
imp 1584 46
imp 1585 46
all 1586
imp 1587 46
imp 1588 46
all 1589
imp 1590 46
imp 1591 46
all 1592
imp 1593 46
* 0 327
* 3 329
+ 1595 1596
* 7 332
* 10 334
+ 1598 1599
+ 1597 1600
+ 1601 491
+ 1602 73
* 3 327
* 0 329
+ 1604 1605
* 10 332
* 7 334
+ 1607 1608
+ 1606 1609
+ 1610 499
+ 1611 71
= 1603 1612
* 0 332
* 3 334
+ 1614 1615
* 10 327
* 7 329
+ 1617 1618
+ 1616 1619
+ 1620 1600
+ 1621 509
+ 1622 76
* 3 332
* 0 334
+ 1624 1625
* 7 327
* 10 329
+ 1627 1628
+ 1626 1629
+ 1630 1609
+ 1631 518
+ 1632 78
= 1623 1633
imp 1634 46
imp 1613 1635
imp 1636 46
imp 1637 46
all 1638
imp 1639 46
imp 1640 46
all 1641
imp 1642 46
imp 1643 46
all 1644
imp 1645 46
imp 1646 46
all 1647
imp 1648 46
imp 1649 46
all 1650
imp 1651 46
imp 1652 46
all 1653
imp 1654 46
imp 1655 46
all 1656
imp 1657 46
imp 1658 46
all 1659
imp 1660 46
imp 1661 1277
imp 1594 1662
imp 1573 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
all 1679
* 0 71
* 3 73
+ 1681 1682
* 7 78
* 10 76
+ 1684 1685
+ 1683 1686
+ 1687 491
+ 1688 15
* 3 71
* 0 73
+ 1690 1691
* 10 78
* 7 76
+ 1693 1694
+ 1692 1695
+ 1696 499
+ 1697 24
= 1689 1698
* 0 78
* 3 76
+ 1700 1701
* 10 71
* 7 73
+ 1703 1704
+ 1702 1705
+ 1706 1686
+ 1707 509
+ 1708 15
* 3 78
* 0 76
+ 1710 1711
* 7 71
* 10 73
+ 1713 1714
+ 1712 1715
+ 1716 1695
+ 1717 518
+ 1718 15
= 1709 1719
imp 1720 46
imp 1699 1721
imp 1722 46
imp 1723 46
all 1724
imp 1725 46
imp 1726 46
all 1727
imp 1728 46
imp 1729 46
all 1730
imp 1731 46
imp 1732 46
all 1733
imp 1734 46
imp 1735 46
all 1736
imp 1737 46
imp 1738 46
all 1739
imp 1740 46
imp 1741 46
all 1742
imp 1743 46
imp 1744 46
all 1745
imp 1746 46
imp 317 1747
all 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
+ 1601 234
+ 1757 15
+ 1610 250
+ 1759 24
= 1758 1760
+ 1621 269
+ 1762 15
+ 1631 287
+ 1764 15
= 1763 1765
imp 1766 46
imp 1761 1767
imp 1768 46
imp 1769 46
all 1770
imp 1771 46
imp 1772 46
all 1773
imp 1774 46
imp 1775 46
all 1776
imp 1777 46
imp 1778 46
all 1779
imp 1780 46
imp 1781 46
all 1782
imp 1783 46
imp 1784 46
all 1785
imp 1786 46
imp 1787 46
all 1788
imp 1789 46
imp 1790 46
all 1791
imp 1792 46
imp 1517 1793
imp 317 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
+ 227 1170
+ 1808 15
+ 243 1178
+ 1810 24
= 1809 1811
+ 261 1188
+ 1813 15
+ 279 1197
+ 1815 15
= 1814 1816
imp 1817 46
imp 1812 1818
imp 1819 46
imp 1820 46
all 1821
imp 1822 46
imp 1823 46
all 1824
imp 1825 46
imp 1826 46
all 1827
imp 1828 46
imp 1829 46
all 1830
imp 1831 46
imp 1832 46
all 1833
imp 1834 46
imp 1835 46
all 1836
imp 1837 46
imp 1838 46
all 1839
imp 1840 46
imp 1841 46
all 1842
imp 1843 46
imp 1538 1844
imp 317 1845
all 1846
all 1847
all 1848
all 1849
all 1850
all 1851
all 1852
all 1853
all 1854
all 1855
all 1856
all 1857
+ 1602 15
+ 1611 24
= 1859 1860
+ 1622 15
+ 1632 15
= 1862 1863
imp 1864 46
imp 1861 1865
imp 1866 46
imp 1867 46
all 1868
imp 1869 46
imp 1870 46
all 1871
imp 1872 46
imp 1873 46
all 1874
imp 1875 46
imp 1876 46
all 1877
imp 1878 46
imp 1879 46
all 1880
imp 1881 46
imp 1882 46
all 1883
imp 1884 46
imp 1885 46
all 1886
imp 1887 46
imp 1888 46
all 1889
imp 1890 46
+ 1473 140
+ 1481 132
= 1892 1893
+ 1491 150
+ 1500 159
= 1895 1896
imp 1897 46
imp 1894 1898
imp 1899 46
imp 1900 46
all 1901
imp 1902 46
imp 1903 46
all 1904
imp 1905 46
imp 1906 46
all 1907
imp 1908 46
imp 1909 46
all 1910
imp 1911 46
imp 1912 1538
imp 1891 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
imp 1926 46
imp 1858 1927
imp 1928 46
imp 1929 46
imp 1807 1930
imp 1931 46
imp 1932 46
imp 1756 1933
imp 1934 46
imp 1935 46
imp 1680 1936
imp 1937 46
imp 1938 46
imp 1552 1939
imp 1940 46
+ 1 15
+ 4 15
= 1942 1943
+ 8 15
+ 11 15
= 1945 1946
imp 1947 46
imp 1944 1948
imp 1949 46
imp 1950 46
+ 0 15
+ 3 15
= 1952 1953
+ 10 15
+ 7 15
= 1955 1956
imp 1957 46
imp 1954 1958
imp 1959 46
imp 1960 46
imp 1951 1961
imp 1115 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
all 1970
+ 71 15
+ 73 15
= 1972 1973
+ 78 15
+ 76 15
= 1975 1976
imp 1977 46
imp 1974 1978
imp 1979 46
imp 1980 46
+ 132 329
+ 140 327
= 1982 1983
+ 159 334
+ 150 332
= 1985 1986
imp 1987 46
imp 1984 1988
imp 1989 46
+ 81 219
+ 89 217
= 1991 1992
+ 99 224
+ 108 222
= 1994 1995
imp 1996 46
imp 1993 1997
imp 1998 46
+ 363 329
+ 379 327
= 2000 2001
+ 398 334
+ 416 332
= 2003 2004
imp 2005 46
imp 2002 2006
imp 2007 46
imp 2008 46
all 2009
imp 2010 46
imp 2011 46
all 2012
imp 2013 46
imp 2014 46
all 2015
imp 2016 46
imp 2017 46
all 2018
imp 2019 46
imp 2020 46
all 2021
imp 2022 46
imp 2023 46
all 2024
imp 2025 46
imp 2026 46
all 2027
imp 2028 46
imp 2029 46
all 2030
imp 2031 46
imp 2032 317
imp 1999 2033
imp 1990 2034
imp 1981 2035
all 2036
all 2037
all 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
all 2046
all 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
all 2055
+ 14 73
+ 23 71
= 2057 2058
+ 34 76
+ 43 78
= 2060 2061
imp 2062 46
imp 2059 2063
imp 2064 46
imp 2065 46
all 2066
imp 2067 46
imp 2068 46
all 2069
imp 2070 46
imp 2071 46
all 2072
imp 2073 46
imp 2074 46
all 2075
imp 2076 46
imp 61 1104
imp 2078 46
imp 2079 46
all 2080
imp 2081 46
imp 2082 46
all 2083
imp 2084 46
imp 2085 46
all 2086
imp 2087 46
imp 2088 46
all 2089
imp 2090 46
imp 2077 2091
imp 1115 2092
imp 1961 2093
all 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
all 2101
* 0 352
* 3 354
+ 2103 2104
* 7 357
* 10 359
+ 2106 2107
+ 2105 2108
+ 2109 234
+ 2110 15
* 3 352
* 0 354
+ 2112 2113
* 10 357
* 7 359
+ 2115 2116
+ 2114 2117
+ 2118 250
+ 2119 24
= 2111 2120
* 0 357
* 3 359
+ 2122 2123
* 10 352
* 7 354
+ 2125 2126
+ 2124 2127
+ 2128 2108
+ 2129 269
+ 2130 15
* 3 357
* 0 359
+ 2132 2133
* 7 352
* 10 354
+ 2135 2136
+ 2134 2137
+ 2138 2117
+ 2139 287
+ 2140 15
= 2131 2141
imp 2142 46
imp 2121 2143
imp 2144 46
imp 2145 46
all 2146
imp 2147 46
imp 2148 46
all 2149
imp 2150 46
imp 2151 46
all 2152
imp 2153 46
imp 2154 46
all 2155
imp 2156 46
imp 2157 46
all 2158
imp 2159 46
imp 2160 46
all 2161
imp 2162 46
imp 2163 46
all 2164
imp 2165 46
imp 2166 46
all 2167
imp 2168 46
* 217 71
* 219 73
+ 2170 2171
* 224 78
* 222 76
+ 2173 2174
+ 2172 2175
+ 2176 23
* 219 71
* 217 73
+ 2178 2179
* 222 78
* 224 76
+ 2181 2182
+ 2180 2183
+ 2184 14
= 2177 2185
* 217 78
* 219 76
+ 2187 2188
* 222 71
* 224 73
+ 2190 2191
+ 2189 2192
+ 2193 2175
+ 2194 43
* 219 78
* 217 76
+ 2196 2197
* 224 71
* 222 73
+ 2199 2200
+ 2198 2201
+ 2202 2183
+ 2203 34
= 2195 2204
imp 2205 46
imp 2186 2206
imp 2207 46
+ 81 329
+ 89 327
= 2209 2210
+ 99 334
+ 108 332
= 2212 2213
imp 2214 46
imp 2211 2215
imp 2216 46
imp 2217 46
imp 61 2218
imp 2219 46
imp 2220 46
all 2221
imp 2222 46
imp 2223 46
all 2224
imp 2225 46
imp 2226 46
all 2227
imp 2228 46
imp 2229 46
all 2230
imp 2231 46
imp 2208 2232
imp 1844 2233
imp 2169 2234
imp 1961 2235
all 2236
all 2237
all 2238
all 2239
all 2240
all 2241
all 2242
all 2243
all 2244
all 2245
all 2246
all 2247
all 2248
all 2249
all 2250
all 2251
imp 2252 46
imp 2102 2253
imp 2254 46
imp 2255 46
imp 2056 2256
imp 2257 46
imp 2258 46
imp 1971 2259
imp 2260 46
+ 1296 1305
+ 2262 1301
+ 0 2263
* 15 2264
+ 2262 1309
+ 3 2266
* 15 2267
+ 2265 2268
+ 1299 1308
+ 2270 1306
+ 2271 1301
+ 10 2272
* 15 2273
+ 2270 1298
+ 2275 1309
+ 7 2276
* 24 2277
+ 2274 2278
+ 2269 2279
+ 1298 1309
+ 0 2281
* 15 2282
+ 1306 1301
+ 3 2284
* 24 2285
+ 2283 2286
+ 1301 1298
+ 2288 1309
+ 10 2289
* 24 2290
+ 1309 1306
+ 2292 1301
+ 7 2293
* 15 2294
+ 2291 2295
+ 2287 2296
+ 2280 2297
+ 1306 2270
+ 0 2299
+ 2298 2300
* 24 2273
* 15 2277
+ 2302 2303
+ 2269 2304
* 24 2282
* 15 2285
+ 2306 2307
* 15 2290
* 24 2294
+ 2309 2310
+ 2308 2311
+ 2305 2312
+ 1298 2270
+ 3 2314
+ 2313 2315
= 2301 2316
+ 2274 2303
* 24 2264
+ 2319 2268
+ 2318 2320
+ 2321 2279
+ 2311 2287
+ 2323 2296
+ 2322 2324
+ 1309 2262
+ 2326 2270
+ 10 2327
+ 2325 2328
* 24 2267
+ 2265 2330
+ 2318 2331
+ 2332 2304
+ 2296 2308
+ 2334 2311
+ 2333 2335
+ 1301 2262
+ 2337 2270
+ 7 2338
+ 2336 2339
= 2329 2340
imp 2341 46
imp 2317 2342
imp 2343 46
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
all 2351
* 15 71
s 24
s 2354
s 2355
s 2356
s 2357
s 2358
s 2359
s 2360
* 2361 73
+ 2353 2362
* 2361 78
* 15 76
+ 2364 2365
+ 2363 2366
* 15 217
* 24 219
+ 2368 2369
* 15 222
* 15 224
+ 2371 2372
+ 2370 2373
+ 329 2374
+ 2367 2375
* 2361 71
* 15 73
+ 2377 2378
* 15 78
* 2361 76
+ 2380 2381
+ 2379 2382
* 24 217
* 15 219
+ 2384 2385
+ 2386 2373
+ 327 2387
+ 2383 2388
= 2376 2389
+ 2382 2363
+ 2391 2366
* 24 224
+ 2371 2393
+ 2368 2385
+ 2394 2395
+ 2396 2373
+ 334 2397
+ 2392 2398
+ 2366 2379
+ 2400 2382
* 24 222
+ 2402 2372
+ 2403 2395
+ 2404 2373
+ 332 2405
+ 2401 2406
= 2399 2407
imp 2408 46
imp 2390 2409
imp 2410 46
* 15 0
* 24 3
+ 2412 2413
* 15 10
* 24 7
+ 2415 2416
+ 2414 2417
+ 2395 2403
+ 329 2419
+ 2418 2420
* 24 0
* 15 3
+ 2422 2423
* 24 10
* 15 7
+ 2425 2426
+ 2424 2427
+ 2395 2394
+ 327 2429
+ 2428 2430
= 2421 2431
+ 2417 2424
+ 2433 2417
+ 2373 2370
+ 2435 2403
+ 334 2436
+ 2434 2437
+ 2427 2414
+ 2439 2427
+ 2373 2386
+ 2441 2394
+ 332 2442
+ 2440 2443
= 2438 2444
imp 2445 46
imp 2432 2446
imp 2447 46
+ 2386 2394
+ 329 2449
+ 1302 2450
+ 2370 2403
+ 327 2452
+ 1310 2453
= 2451 2454
+ 2403 2386
+ 2456 2394
+ 334 2457
+ 1314 2458
+ 2394 2370
+ 2460 2403
+ 332 2461
+ 1317 2462
= 2459 2463
imp 2464 46
imp 2455 2465
imp 2466 46
+ 2412 2423
+ 2468 2417
+ 2469 2281
* 2355 71
+ 2471 2378
* 2358 76
+ 2380 2473
+ 2472 2474
+ 2470 2475
+ 2468 2427
+ 2477 2284
* 2355 73
+ 2353 2479
* 2358 78
+ 2481 2365
+ 2480 2482
+ 2478 2483
= 2476 2484
+ 2415 2426
+ 2486 2424
+ 2487 2417
+ 2488 2289
* 2355 78
+ 2490 2365
* 2358 71
+ 2492 2378
+ 2491 2493
+ 2494 2474
+ 2489 2495
+ 2486 2414
+ 2497 2427
+ 2498 2293
* 2355 76
+ 2380 2500
* 2358 73
+ 2353 2502
+ 2501 2503
+ 2504 2482
+ 2499 2505
= 2496 2506
imp 2507 46
imp 2485 2508
imp 2509 46
imp 2467 2510
imp 2448 2511
imp 2411 2512
all 2513
all 2514
all 2515
all 2516
all 2517
all 2518
all 2519
all 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
+ 23 15
+ 14 24
= 2534 2535
= 44 35
imp 2537 46
imp 2536 2538
imp 2539 46
imp 2540 46
all 2541
imp 2542 46
imp 2543 46
all 2544
imp 2545 46
imp 2546 46
all 2547
imp 2548 46
imp 2549 46
all 2550
imp 2551 46
imp 61 2552
all 2553
all 2554
all 2555
all 2556
+ 1033 1032
+ 1036 1035
+ 2558 2559
+ 2560 4
+ 1041 1040
+ 1044 1043
+ 2562 2563
+ 2564 1
= 2561 2565
+ 1050 1049
+ 1053 1052
+ 2567 2568
+ 2569 2559
+ 2570 11
+ 1059 1058
+ 1062 1061
+ 2572 2573
+ 2574 2563
+ 2575 8
= 2571 2576
imp 2577 46
imp 2566 2578
imp 2579 46
+ 1397 0
+ 1402 3
= 2581 2582
+ 1409 10
+ 1415 7
= 2584 2585
imp 2586 46
imp 2583 2587
imp 2588 46
imp 2589 46
imp 2580 2590
imp 2591 46
imp 2592 46
all 2593
imp 2594 46
imp 2595 46
all 2596
imp 2597 46
imp 2598 46
all 2599
imp 2600 46
imp 2601 46
all 2602
imp 2603 46
imp 1094 2604
all 2605
all 2606
all 2607
all 2608
all 2609
all 2610
all 2611
all 2612
* 15 604
* 15 602
+ 2614 2615
* 15 609
* 24 607
+ 2617 2618
+ 2616 2619
* 15 341
* 24 343
+ 2621 2622
* 24 346
* 15 348
+ 2624 2625
+ 2623 2626
+ 2620 2627
* 2355 877
* 15 875
+ 2629 2630
* 15 882
* 2358 880
+ 2632 2633
+ 2631 2634
+ 2628 2635
* 24 609
* 15 607
+ 2637 2638
+ 2616 2639
* 24 341
* 15 343
+ 2641 2642
* 15 346
* 24 348
+ 2644 2645
+ 2643 2646
+ 2640 2647
* 15 877
* 2355 875
+ 2649 2650
* 2358 882
* 15 880
+ 2652 2653
+ 2651 2654
+ 2648 2655
= 2636 2656
+ 2617 2638
* 24 604
+ 2659 2615
+ 2658 2660
+ 2661 2619
+ 2646 2623
+ 2663 2626
+ 2662 2664
* 2355 882
+ 2666 2653
* 2358 877
+ 2668 2630
+ 2667 2669
+ 2670 2634
+ 2665 2671
* 24 602
+ 2614 2673
+ 2658 2674
+ 2675 2639
+ 2626 2643
+ 2677 2646
+ 2676 2678
* 2355 880
+ 2632 2680
* 2358 875
+ 2649 2682
+ 2681 2683
+ 2684 2654
+ 2679 2685
= 2672 2686
imp 2687 46
imp 2657 2688
imp 2689 46
* 327 0
* 329 3
+ 2691 2692
* 334 10
* 332 7
+ 2694 2695
+ 2693 2696
+ 2697 602
* 329 0
* 327 3
+ 2699 2700
* 332 10
* 334 7
+ 2702 2703
+ 2701 2704
+ 2705 604
= 2698 2706
* 327 10
* 329 7
+ 2708 2709
* 332 0
* 334 3
+ 2711 2712
+ 2710 2713
+ 2714 2696
+ 2715 607
* 329 10
* 327 7
+ 2717 2718
* 334 0
* 332 3
+ 2720 2721
+ 2719 2722
+ 2723 2704
+ 2724 609
= 2716 2725
imp 2726 46
imp 2707 2727
imp 2728 46
+ 1473 343
+ 1481 341
= 2730 2731
+ 1491 348
+ 1500 346
= 2733 2734
imp 2735 46
imp 2732 2736
imp 2737 46
* 352 71
* 354 73
+ 2739 2740
* 359 78
* 357 76
+ 2742 2743
+ 2741 2744
+ 2745 875
* 354 71
* 352 73
+ 2747 2748
* 357 78
* 359 76
+ 2750 2751
+ 2749 2752
+ 2753 877
= 2746 2754
* 352 78
* 354 76
+ 2756 2757
* 357 71
* 359 73
+ 2759 2760
+ 2758 2761
+ 2762 2744
+ 2763 880
* 354 78
* 352 76
+ 2765 2766
* 359 71
* 357 73
+ 2768 2769
+ 2767 2770
+ 2771 2752
+ 2772 882
= 2764 2773
imp 2774 46
imp 2755 2775
imp 2776 46
* 2469 327
* 2477 329
+ 2778 2779
* 2498 332
* 2488 334
+ 2781 2782
+ 2780 2783
* 2281 217
* 2284 219
+ 2785 2786
* 2293 222
* 2289 224
+ 2788 2789
+ 2787 2790
+ 2784 2791
* 2355 352
* 15 354
+ 2793 2794
* 15 357
* 2358 359
+ 2796 2797
+ 2795 2798
* 71 2799
* 15 352
* 2355 354
+ 2801 2802
* 2358 357
* 15 359
+ 2804 2805
+ 2803 2806
* 73 2807
+ 2800 2808
* 2355 357
+ 2810 2805
* 2358 352
+ 2812 2794
+ 2811 2813
+ 2814 2798
* 76 2815
* 2355 359
+ 2796 2817
* 2358 354
+ 2801 2819
+ 2818 2820
+ 2821 2806
* 78 2822
+ 2816 2823
+ 2809 2824
+ 2792 2825
* 2477 327
* 2469 329
+ 2827 2828
* 2488 332
* 2498 334
+ 2830 2831
+ 2829 2832
* 2284 217
* 2281 219
+ 2834 2835
* 2289 222
* 2293 224
+ 2837 2838
+ 2836 2839
+ 2833 2840
* 73 2799
* 71 2807
+ 2842 2843
* 78 2815
* 76 2822
+ 2845 2846
+ 2844 2847
+ 2841 2848
= 2826 2849
* 2469 332
* 2477 334
+ 2851 2852
* 2488 327
* 2498 329
+ 2854 2855
+ 2853 2856
+ 2857 2783
* 2281 222
* 2284 224
+ 2859 2860
* 2289 217
* 2293 219
+ 2862 2863
+ 2861 2864
+ 2865 2790
+ 2858 2866
* 71 2815
* 73 2822
+ 2868 2869
* 78 2799
* 76 2807
+ 2871 2872
+ 2870 2873
+ 2874 2824
+ 2867 2875
* 2477 332
* 2469 334
+ 2877 2878
* 2498 327
* 2488 329
+ 2880 2881
+ 2879 2882
+ 2883 2832
* 2284 222
* 2281 224
+ 2885 2886
* 2293 217
* 2289 219
+ 2888 2889
+ 2887 2890
+ 2891 2839
+ 2884 2892
* 73 2815
* 71 2822
+ 2894 2895
* 76 2799
* 78 2807
+ 2897 2898
+ 2896 2899
+ 2900 2847
+ 2893 2901
= 2876 2902
imp 2903 46
imp 2850 2904
imp 2905 46
imp 2777 2906
imp 2738 2907
imp 2729 2908
imp 2690 2909
all 2910
all 2911
all 2912
all 2913
all 2914
all 2915
all 2916
all 2917
all 2918
all 2919
all 2920
all 2921
all 2922
all 2923
all 2924
all 2925
all 2926
all 2927
all 2928
all 2929
all 2930
all 2931
all 2932
all 2933
all 2934
all 2935
all 2936
all 2937
all 2938
all 2939
all 2940
all 2941
all 2942
all 2943
all 2944
all 2945
+ 2353 2378
* 24 76
+ 2380 2948
+ 2947 2949
* 2950 341
* 24 78
+ 2952 2365
+ 2947 2953
* 2954 343
+ 2951 2955
+ 2380 2365
* 24 73
+ 2353 2958
+ 2957 2959
+ 2960 2953
* 2961 346
* 24 71
+ 2963 2378
+ 2957 2964
+ 2965 2949
* 2966 348
+ 2962 2967
+ 2956 2968
+ 2414 2427
* 2970 352
+ 2424 2417
* 2972 354
+ 2971 2973
+ 2427 2424
+ 2975 2417
* 2976 357
+ 2417 2414
+ 2978 2427
* 2979 359
+ 2977 2980
+ 2974 2981
+ 2969 2982
* 2355 327
* 15 329
+ 2984 2985
* 15 332
* 2358 334
+ 2987 2988
+ 2986 2989
* 217 2990
* 15 327
* 2355 329
+ 2992 2993
* 2358 332
* 15 334
+ 2995 2996
+ 2994 2997
* 219 2998
+ 2991 2999
* 2355 332
+ 3001 2996
* 2358 327
+ 3003 2985
+ 3002 3004
+ 3005 2989
* 224 3006
* 2355 334
+ 2987 3008
* 2358 329
+ 2992 3010
+ 3009 3011
+ 3012 2997
* 222 3013
+ 3007 3014
+ 3000 3015
+ 2983 3016
* 2954 341
* 2950 343
+ 3018 3019
* 2966 346
* 2961 348
+ 3021 3022
+ 3020 3023
* 2972 352
* 2970 354
+ 3025 3026
* 2979 357
* 2976 359
+ 3028 3029
+ 3027 3030
+ 3024 3031
* 219 2990
* 217 2998
+ 3033 3034
* 222 3006
* 224 3013
+ 3036 3037
+ 3035 3038
+ 3032 3039
= 3017 3040
* 2950 346
* 2954 348
+ 3042 3043
* 2966 341
* 2961 343
+ 3045 3046
+ 3044 3047
+ 3048 2968
* 2970 357
* 2972 359
+ 3050 3051
* 2979 352
* 2976 354
+ 3053 3054
+ 3052 3055
+ 3056 2981
+ 3049 3057
* 217 3006
* 219 3013
+ 3059 3060
* 222 2990
* 224 2998
+ 3062 3063
+ 3061 3064
+ 3065 3015
+ 3058 3066
* 2954 346
* 2950 348
+ 3068 3069
* 2961 341
* 2966 343
+ 3071 3072
+ 3070 3073
+ 3074 3023
* 2972 357
* 2970 359
+ 3076 3077
* 2976 352
* 2979 354
+ 3079 3080
+ 3078 3081
+ 3082 3030
+ 3075 3083
* 219 3006
* 217 3013
+ 3085 3086
* 224 2990
* 222 2998
+ 3088 3089
+ 3087 3090
+ 3091 3038
+ 3084 3092
= 3067 3093
imp 3094 46
imp 3041 3095
imp 3096 46
* 2950 1
* 2954 4
+ 3098 3099
* 2961 8
* 2966 11
+ 3101 3102
+ 3100 3103
+ 3104 15
* 2954 1
* 2950 4
+ 3106 3107
* 2966 8
* 2961 11
+ 3109 3110
+ 3108 3111
+ 3112 24
= 3105 3113
* 2950 8
* 2954 11
+ 3115 3116
* 2966 1
* 2961 4
+ 3118 3119
+ 3117 3120
+ 3121 3103
+ 3122 15
* 2954 8
* 2950 11
+ 3124 3125
* 2961 1
* 2966 4
+ 3127 3128
+ 3126 3129
+ 3130 3111
+ 3131 15
= 3123 3132
imp 3133 46
imp 3114 3134
imp 3135 46
* 1 2970
* 4 2972
+ 3137 3138
* 11 2979
* 8 2976
+ 3140 3141
+ 3139 3142
* 3143 352
* 4 2970
* 1 2972
+ 3145 3146
* 8 2979
* 11 2976
+ 3148 3149
+ 3147 3150
* 3151 354
+ 3144 3152
* 4 2979
* 1 2976
+ 3154 3155
* 11 2970
* 8 2972
+ 3157 3158
+ 3156 3159
+ 3160 3150
* 3161 357
* 1 2979
* 4 2976
+ 3163 3164
* 8 2970
* 11 2972
+ 3166 3167
+ 3165 3168
+ 3169 3142
* 3170 359
+ 3162 3171
+ 3153 3172
+ 341 3173
+ 486 485
+ 489 488
+ 3175 3176
* 3177 2990
+ 494 493
+ 497 496
+ 3179 3180
* 3181 2998
+ 3178 3182
+ 512 511
+ 515 514
+ 3184 3185
+ 3186 3180
* 3187 3006
+ 503 502
+ 506 505
+ 3189 3190
+ 3191 3176
* 3192 3013
+ 3188 3193
+ 3183 3194
+ 3174 3195
* 3151 352
* 3143 354
+ 3197 3198
* 3170 357
* 3161 359
+ 3200 3201
+ 3199 3202
+ 343 3203
* 3181 2990
* 3177 2998
+ 3205 3206
* 3192 3006
* 3187 3013
+ 3208 3209
+ 3207 3210
+ 3204 3211
= 3196 3212
* 3143 357
* 3151 359
+ 3214 3215
* 3170 352
* 3161 354
+ 3217 3218
+ 3216 3219
+ 3220 3172
+ 346 3221
* 3177 3006
* 3181 3013
+ 3223 3224
* 3192 2990
* 3187 2998
+ 3226 3227
+ 3225 3228
+ 3229 3194
+ 3222 3230
* 3151 357
* 3143 359
+ 3232 3233
* 3161 352
* 3170 354
+ 3235 3236
+ 3234 3237
+ 3238 3202
+ 348 3239
* 3181 3006
* 3177 3013
+ 3241 3242
* 3187 2990
* 3192 2998
+ 3244 3245
+ 3243 3246
+ 3247 3210
+ 3240 3248
= 3231 3249
imp 3250 46
imp 3213 3251
imp 3252 46
imp 3136 3253
imp 3097 3254
all 3255
all 3256
all 3257
all 3258
all 3259
all 3260
all 3261
all 3262
all 3263
all 3264
all 3265
all 3266
all 3267
all 3268
all 3269
all 3270
all 3271
all 3272
all 3273
all 3274
all 3275
all 3276
all 3277
all 3278
all 3279
all 3280
all 3281
all 3282
imp 3283 46
imp 2946 3284
imp 3285 46
imp 3286 46
imp 2613 3287
imp 3288 46
imp 3289 46
imp 2557 3290
imp 3291 46
imp 3292 46
imp 2533 3293
imp 3294 46
imp 3295 46
imp 2352 3296
imp 3297 46
* 341 1
* 343 4
+ 3299 3300
* 348 8
* 346 11
+ 3302 3303
+ 3301 3304
+ 3305 15
* 343 1
* 341 4
+ 3307 3308
* 346 8
* 348 11
+ 3310 3311
+ 3309 3312
+ 3313 24
= 3306 3314
* 341 8
* 343 11
+ 3316 3317
* 346 1
* 348 4
+ 3319 3320
+ 3318 3321
+ 3322 3304
+ 3323 15
* 343 8
* 341 11
+ 3325 3326
* 348 1
* 346 4
+ 3328 3329
+ 3327 3330
+ 3331 3312
+ 3332 15
= 3324 3333
imp 3334 46
imp 3315 3335
imp 3336 46
imp 3337 46
all 3338
imp 3339 46
imp 3340 46
all 3341
imp 3342 46
imp 3343 46
all 3344
imp 3345 46
imp 3346 46
all 3347
imp 3348 46
* 2361 329
+ 2992 3350
* 2361 332
+ 3352 2996
+ 3351 3353
+ 2674 2658
+ 875 3355
+ 3354 3356
* 2361 327
+ 3358 2985
* 2361 334
+ 2987 3360
+ 3359 3361
+ 2660 2658
+ 877 3363
+ 3362 3364
= 3357 3365
+ 3361 3351
+ 3367 3353
+ 2619 2616
+ 3369 2658
+ 880 3370
+ 3368 3371
+ 3353 3359
+ 3373 3361
+ 2639 2616
+ 3375 2658
+ 882 3376
+ 3374 3377
= 3372 3378
imp 3379 46
imp 3366 3380
imp 3381 46
+ 2370 2394
+ 875 2640
+ 3383 3384
+ 2386 2403
+ 877 2620
+ 3386 3387
= 3385 3388
+ 2394 2386
+ 3390 2394
+ 880 2676
+ 3391 3392
+ 2403 2370
+ 3394 2403
+ 882 2662
+ 3395 3396
= 3393 3397
imp 3398 46
imp 3389 3399
imp 3400 46
+ 2959 2949
+ 2660 2619
+ 875 3403
+ 3402 3404
+ 2964 2953
+ 2674 2639
+ 877 3407
+ 3406 3408
= 3405 3409
+ 2949 2964
+ 3411 2949
+ 2639 2660
+ 3413 2619
+ 880 3414
+ 3412 3415
+ 2953 2959
+ 3417 2953
+ 2619 2674
+ 3419 2639
+ 882 3420
+ 3418 3421
= 3416 3422
imp 3423 46
imp 3410 3424
imp 3425 46
* 2355 10
+ 3427 2426
+ 2468 3428
+ 3429 343
* 2355 7
+ 2415 3431
+ 2468 3432
+ 3433 341
= 3430 3434
* 2355 3
+ 2412 3436
+ 2486 3437
+ 3438 3428
+ 3439 348
* 2355 0
+ 3441 2423
+ 2486 3442
+ 3443 3432
+ 3444 346
= 3440 3445
imp 3446 46
imp 3435 3447
imp 3448 46
* 327 2176
* 329 2184
+ 3450 3451
* 334 2194
* 332 2203
+ 3453 3454
+ 3452 3455
* 354 1
* 352 4
+ 3457 3458
* 357 8
* 359 11
+ 3460 3461
+ 3459 3462
+ 3456 3463
* 329 2176
* 327 2184
+ 3465 3466
* 332 2194
* 334 2203
+ 3468 3469
+ 3467 3470
* 352 1
* 354 4
+ 3472 3473
* 359 8
* 357 11
+ 3475 3476
+ 3474 3477
+ 3471 3478
= 3464 3479
* 327 2194
* 329 2203
+ 3481 3482
* 332 2176
* 334 2184
+ 3484 3485
+ 3483 3486
+ 3487 3455
* 354 8
* 352 11
+ 3489 3490
* 359 1
* 357 4
+ 3492 3493
+ 3491 3494
+ 3495 3462
+ 3488 3496
* 329 2194
* 327 2203
+ 3498 3499
* 334 2176
* 332 2184
+ 3501 3502
+ 3500 3503
+ 3504 3470
* 352 8
* 354 11
+ 3506 3507
* 357 1
* 359 4
+ 3509 3510
+ 3508 3511
+ 3512 3477
+ 3505 3513
= 3497 3514
imp 3515 46
imp 3480 3516
imp 3517 46
+ 1302 329
+ 1310 327
= 3519 3520
+ 1314 334
+ 1317 332
= 3522 3523
imp 3524 46
imp 3521 3525
imp 3526 46
imp 3527 46
all 3528
imp 3529 46
imp 3530 46
all 3531
imp 3532 46
imp 3533 46
all 3534
imp 3535 46
imp 3536 46
all 3537
imp 3538 46
imp 3539 46
+ 1302 219
+ 1310 217
= 3541 3542
+ 1314 224
+ 1317 222
= 3544 3545
imp 3546 46
imp 3543 3547
imp 3548 46
imp 3549 46
all 3550
imp 3551 46
imp 3552 46
all 3553
imp 3554 46
imp 3555 46
all 3556
imp 3557 46
imp 3558 46
all 3559
imp 3560 46
imp 3561 46
+ 351 1170
+ 3563 15
+ 371 1178
+ 3565 24
= 3564 3566
+ 389 1188
+ 3568 15
+ 407 1197
+ 3570 15
= 3569 3571
imp 3572 46
imp 3567 3573
imp 3574 46
imp 3575 46
all 3576
imp 3577 46
imp 3578 46
all 3579
imp 3580 46
imp 3581 46
all 3582
imp 3583 46
imp 3584 46
all 3585
imp 3586 46
imp 3587 46
all 3588
imp 3589 46
imp 3590 46
all 3591
imp 3592 46
imp 3593 46
all 3594
imp 3595 46
imp 3596 46
all 3597
imp 3598 46
+ 2109 1170
+ 3600 15
+ 2118 1178
+ 3602 24
= 3601 3603
+ 2129 1188
+ 3605 15
+ 2139 1197
+ 3607 15
= 3606 3608
imp 3609 46
imp 3604 3610
imp 3611 46
imp 3612 46
all 3613
imp 3614 46
imp 3615 46
all 3616
imp 3617 46
imp 3618 46
all 3619
imp 3620 46
imp 3621 46
all 3622
imp 3623 46
imp 3624 46
all 3625
imp 3626 46
imp 3627 46
all 3628
imp 3629 46
imp 3630 46
all 3631
imp 3632 46
imp 3633 46
all 3634
imp 3635 46
imp 1981 46
imp 701 3637
imp 3638 46
imp 3639 46
imp 340 3640
imp 3641 46
imp 3642 46
imp 3636 3643
imp 3644 46
imp 3645 46
imp 3599 3646
imp 3647 46
imp 3648 46
imp 445 3649
imp 3650 46
imp 3651 46
imp 3562 3652
imp 3653 46
imp 3654 46
imp 3540 3655
imp 3656 46
imp 3657 46
imp 3518 3658
imp 3659 46
imp 3660 46
imp 1094 3661
imp 3662 46
imp 3663 46
imp 3449 3664
imp 3665 46
imp 3666 46
imp 3426 3667
imp 3668 46
imp 3669 46
imp 3401 3670
imp 3671 46
imp 3672 46
imp 3382 3673
imp 3674 46
v n39
* 3676 3676
v n38
* 3678 3678
+ 3677 3679
v n36
v n37
* 3681 3682
* 3682 3681
+ 3683 3684
+ 3680 3685
+ 3686 4
* 3678 3676
* 3676 3678
+ 3688 3689
* 3682 3682
* 3681 3681
+ 3691 3692
+ 3690 3693
+ 3694 1
= 3687 3695
* 3676 3682
* 3678 3681
+ 3697 3698
* 3682 3676
* 3681 3678
+ 3700 3701
+ 3699 3702
+ 3703 3685
+ 3704 11
* 3678 3682
* 3676 3681
+ 3706 3707
* 3681 3676
* 3682 3678
+ 3709 3710
+ 3708 3711
+ 3712 3693
+ 3713 8
= 3705 3714
imp 3715 46
imp 3696 3716
imp 3717 46
* 1 3676
* 4 3678
+ 3719 3720
* 11 3682
* 8 3681
+ 3722 3723
+ 3721 3724
+ 3725 875
* 4 3676
* 1 3678
+ 3727 3728
* 8 3682
* 11 3681
+ 3730 3731
+ 3729 3732
+ 3733 877
= 3726 3734
* 1 3682
* 4 3681
+ 3736 3737
* 8 3676
* 11 3678
+ 3739 3740
+ 3738 3741
+ 3742 3724
+ 3743 880
* 4 3682
* 1 3681
+ 3745 3746
* 11 3676
* 8 3678
+ 3748 3749
+ 3747 3750
+ 3751 3732
+ 3752 882
= 3744 3753
imp 3754 46
imp 3735 3755
imp 3756 46
imp 3757 46
imp 3718 3758
imp 3759 46
imp 3760 46
all 3761
imp 3762 46
imp 3763 46
all 3764
imp 3765 46
imp 3766 46
all 3767
imp 3768 46
imp 3769 46
all 3770
imp 3771 46
* 604 1
* 602 4
+ 3773 3774
* 607 8
* 609 11
+ 3776 3777
+ 3775 3778
+ 3779 15
* 602 1
* 604 4
+ 3781 3782
* 609 8
* 607 11
+ 3784 3785
+ 3783 3786
+ 3787 24
= 3780 3788
* 604 8
* 602 11
+ 3790 3791
* 609 1
* 607 4
+ 3793 3794
+ 3792 3795
+ 3796 3778
+ 3797 15
* 602 8
* 604 11
+ 3799 3800
* 607 1
* 609 4
+ 3802 3803
+ 3801 3804
+ 3805 3786
+ 3806 15
= 3798 3807
imp 3808 46
imp 3789 3809
imp 3810 46
imp 3811 46
all 3812
imp 3813 46
imp 3814 46
all 3815
imp 3816 46
imp 3817 46
all 3818
imp 3819 46
imp 3820 46
all 3821
imp 3822 46
* 604 341
* 602 343
+ 3824 3825
* 607 346
* 609 348
+ 3827 3828
+ 3826 3829
v n54
+ 3830 3831
* 602 341
* 604 343
+ 3833 3834
* 609 346
* 607 348
+ 3836 3837
+ 3835 3838
v n55
+ 3839 3840
= 3832 3841
* 604 346
* 602 348
+ 3843 3844
* 609 341
* 607 343
+ 3846 3847
+ 3845 3848
+ 3849 3829
v n52
+ 3850 3851
* 602 346
* 604 348
+ 3853 3854
* 607 341
* 609 343
+ 3856 3857
+ 3855 3858
+ 3859 3838
v n53
+ 3860 3861
= 3852 3862
imp 3863 46
imp 3842 3864
imp 3865 46
* 341 341
* 343 343
+ 3867 3868
* 348 346
* 346 348
+ 3870 3871
+ 3869 3872
+ 3873 4
* 343 341
* 341 343
+ 3875 3876
* 346 346
* 348 348
+ 3878 3879
+ 3877 3880
+ 3881 1
= 3874 3882
* 341 346
* 343 348
+ 3884 3885
* 346 341
* 348 343
+ 3887 3888
+ 3886 3889
+ 3890 3872
+ 3891 11
* 343 346
* 341 348
+ 3893 3894
* 348 341
* 346 343
+ 3896 3897
+ 3895 3898
+ 3899 3880
+ 3900 8
= 3892 3901
imp 3902 46
imp 3883 3903
imp 3904 46
+ 715 354
+ 731 352
= 3906 3907
+ 750 359
+ 768 357
= 3909 3910
imp 3911 46
imp 3908 3912
imp 3913 46
imp 3914 46
imp 3905 3915
imp 3916 46
imp 3917 46
all 3918
imp 3919 46
imp 3920 46
all 3921
imp 3922 46
imp 3923 46
all 3924
imp 3925 46
imp 3926 46
all 3927
imp 3928 46
+ 1233 15
+ 1241 24
= 3930 3931
+ 1251 15
+ 1260 15
= 3933 3934
imp 3935 46
imp 3932 3936
imp 3937 46
imp 3938 46
all 3939
imp 3940 46
imp 3941 46
all 3942
imp 3943 46
imp 3944 46
all 3945
imp 3946 46
imp 3947 46
all 3948
imp 3949 46
v n50
+ 545 3951
v n51
+ 553 3953
= 3952 3954
v n48
+ 563 3956
v n49
+ 572 3958
= 3957 3959
imp 3960 46
imp 3955 3961
imp 3962 46
v n46
+ 14 3964
v n47
+ 23 3966
= 3965 3967
v n44
+ 34 3969
v n45
+ 43 3971
= 3970 3972
imp 3973 46
imp 3968 3974
imp 3975 46
+ 877 15
+ 875 15
= 3977 3978
+ 882 15
+ 880 15
= 3980 3981
imp 3982 46
imp 3979 3983
imp 3984 46
imp 3985 46
+ 1302 343
+ 1310 341
= 3987 3988
+ 1314 348
+ 1317 346
= 3990 3991
imp 3992 46
imp 3989 3993
imp 3994 46
imp 3995 46
all 3996
imp 3997 46
imp 3998 46
all 3999
imp 4000 46
imp 4001 46
all 4002
imp 4003 46
imp 4004 46
all 4005
imp 4006 46
imp 4007 46
+ 708 1170
+ 4009 15
+ 724 1178
+ 4011 24
= 4010 4012
+ 742 1188
+ 4014 15
+ 760 1197
+ 4016 15
= 4015 4017
imp 4018 46
imp 4013 4019
imp 4020 46
imp 4021 46
all 4022
imp 4023 46
imp 4024 46
all 4025
imp 4026 46
imp 4027 46
all 4028
imp 4029 46
imp 4030 46
all 4031
imp 4032 46
imp 4033 46
all 4034
imp 4035 46
imp 4036 46
all 4037
imp 4038 46
imp 4039 46
all 4040
imp 4041 46
imp 4042 46
all 4043
imp 4044 46
* 2429 327
* 2419 329
+ 4046 4047
* 2436 332
* 2442 334
+ 4049 4050
+ 4048 4051
* 2281 0
* 2284 3
+ 4053 4054
* 2293 10
* 2289 7
+ 4056 4057
+ 4055 4058
+ 4052 4059
* 2355 604
+ 4061 2615
* 2358 607
+ 2617 4063
+ 4062 4064
* 341 4065
* 2355 602
+ 2614 4067
* 2358 609
+ 4069 2638
+ 4068 4070
* 343 4071
+ 4066 4072
* 2355 609
+ 4074 2638
* 2358 604
+ 4076 2615
+ 4075 4077
+ 4078 4064
* 348 4079
* 2355 607
+ 2617 4081
* 2358 602
+ 2614 4083
+ 4082 4084
+ 4085 4070
* 346 4086
+ 4080 4087
+ 4073 4088
+ 4060 4089
* 2419 327
* 2429 329
+ 4091 4092
* 2442 332
* 2436 334
+ 4094 4095
+ 4093 4096
* 2284 0
* 2281 3
+ 4098 4099
* 2289 10
* 2293 7
+ 4101 4102
+ 4100 4103
+ 4097 4104
* 343 4065
* 341 4071
+ 4106 4107
* 346 4079
* 348 4086
+ 4109 4110
+ 4108 4111
+ 4105 4112
= 4090 4113
* 2429 332
* 2419 334
+ 4115 4116
* 2442 327
* 2436 329
+ 4118 4119
+ 4117 4120
+ 4121 4051
* 2281 10
* 2284 7
+ 4123 4124
* 2289 0
* 2293 3
+ 4126 4127
+ 4125 4128
+ 4129 4058
+ 4122 4130
* 341 4079
* 343 4086
+ 4132 4133
* 346 4065
* 348 4071
+ 4135 4136
+ 4134 4137
+ 4138 4088
+ 4131 4139
* 2419 332
* 2429 334
+ 4141 4142
* 2436 327
* 2442 329
+ 4144 4145
+ 4143 4146
+ 4147 4096
* 2284 10
* 2281 7
+ 4149 4150
* 2293 0
* 2289 3
+ 4152 4153
+ 4151 4154
+ 4155 4103
+ 4148 4156
* 343 4079
* 341 4086
+ 4158 4159
* 348 4065
* 346 4071
+ 4161 4162
+ 4160 4163
+ 4164 4111
+ 4157 4165
= 4140 4166
imp 4167 46
imp 4114 4168
imp 4169 46
imp 4170 46
imp 4045 4171
imp 4172 46
imp 4173 46
imp 3562 4174
imp 4175 46
imp 4176 46
imp 4008 4177
imp 4178 46
imp 4179 46
imp 3986 4180
imp 4181 46
imp 4182 46
imp 3976 4183
imp 4184 46
imp 4185 46
imp 61 4186
imp 4187 46
imp 4188 46
imp 601 4189
imp 4190 46
imp 4191 46
imp 3963 4192
imp 4193 46
imp 4194 46
imp 3950 4195
imp 4196 46
imp 4197 46
imp 3929 4198
imp 4199 46
imp 4200 46
imp 3866 4201
imp 4202 46
imp 4203 46
imp 3823 4204
imp 4205 46
imp 4206 46
imp 3772 4207
imp 4208 46
imp 4209 46
all 4210
imp 4211 46
imp 4212 46
all 4213
imp 4214 46
imp 4215 46
all 4216
imp 4217 46
imp 4218 46
all 4219
imp 4220 46
imp 4221 46
all 4222
imp 4223 46
imp 4224 46
all 4225
imp 4226 46
imp 4227 46
all 4228
imp 4229 46
imp 4230 46
all 4231
imp 4232 46
imp 4233 46
all 4234
imp 4235 46
imp 4236 46
all 4237
imp 4238 46
imp 4239 46
all 4240
imp 4241 46
imp 4242 46
all 4243
imp 4244 46
imp 4245 46
all 4246
imp 4247 46
imp 4248 46
all 4249
imp 4250 46
imp 4251 46
all 4252
imp 4253 46
imp 4254 46
all 4255
imp 4256 46
imp 4257 46
all 4258
imp 4259 46
imp 4260 46
all 4261
imp 4262 46
imp 4263 46
all 4264
imp 4265 46
imp 4266 46
all 4267
imp 4268 46
imp 4269 46
all 4270
imp 4271 46
imp 4272 46
all 4273
imp 4274 46
imp 4275 46
all 4276
imp 4277 46
imp 4278 46
all 4279
imp 4280 46
imp 4281 46
all 4282
imp 4283 46
imp 4284 46
all 4285
imp 4286 46
imp 4287 46
all 4288
imp 4289 46
imp 4290 46
all 4291
imp 4292 46
imp 4293 46
all 4294
imp 4295 46
imp 4296 46
all 4297
imp 4298 46
imp 4299 46
all 4300
imp 4301 46
imp 4302 46
all 4303
imp 4304 46
imp 4305 46
all 4306
imp 4307 46
imp 4308 46
all 4309
imp 4310 46
imp 4311 46
all 4312
imp 4313 46
imp 4314 46
all 4315
imp 4316 46
imp 3675 4317
imp 3349 4318
all 4319
all 4320
all 4321
all 4322
all 4323
all 4324
all 4325
all 4326
all 4327
all 4328
all 4329
all 4330
all 4331
all 4332
all 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
all 4341
all 4342
all 4343
all 4344
all 4345
all 4346
all 4347
all 4348
all 4349
all 4350
all 4351
all 4352
all 4353
all 4354
imp 3298 4355
imp 2261 4356
imp 1941 4357
imp 1466 4358
imp 1031 4359"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n7
v n3
* 0 1
v n6
v n2
* 3 4
+ 2 5
v n4
v n1
* 7 8
v n5
v n0
* 10 11
+ 9 12
+ 6 13
z
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
s 15
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
+ 34 15
* 3 8
* 0 11
+ 36 37
* 7 1
* 10 4
+ 39 40
+ 38 41
+ 42 22
+ 43 15
= 35 44
bot
imp 45 46
imp 26 47
imp 48 46
imp 49 46
all 50
imp 51 46
imp 52 46
all 53
imp 54 46
imp 55 46
all 56
imp 57 46
imp 58 46
all 59
imp 60 46
imp 49 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
v n11
* 71 1
v n10
* 73 4
+ 72 74
v n8
* 76 8
v n9
* 78 11
+ 77 79
+ 75 80
+ 81 15
* 73 1
* 71 4
+ 83 84
* 78 8
* 76 11
+ 86 87
+ 85 88
+ 89 24
= 82 90
* 71 8
* 73 11
+ 92 93
* 78 1
* 76 4
+ 95 96
+ 94 97
+ 98 80
+ 99 15
* 73 8
* 71 11
+ 101 102
* 76 1
* 78 4
+ 104 105
+ 103 106
+ 107 88
+ 108 15
= 100 109
imp 110 46
imp 91 111
imp 112 46
imp 113 46
all 114
imp 115 46
imp 116 46
all 117
imp 118 46
imp 119 46
all 120
imp 121 46
imp 122 46
all 123
imp 124 46
* 71 0
* 73 3
+ 126 127
* 76 10
* 78 7
+ 129 130
+ 128 131
* 132 1
* 73 0
* 71 3
+ 134 135
* 78 10
* 76 7
+ 137 138
+ 136 139
* 140 4
+ 133 141
* 73 10
* 71 7
+ 143 144
* 76 0
* 78 3
+ 146 147
+ 145 148
+ 149 139
* 150 8
* 71 10
* 73 7
+ 152 153
* 78 0
* 76 3
+ 155 156
+ 154 157
+ 158 131
* 159 11
+ 151 160
+ 142 161
+ 162 15
* 140 1
* 132 4
+ 164 165
* 159 8
* 150 11
+ 167 168
+ 166 169
+ 170 24
= 163 171
* 132 8
* 140 11
+ 173 174
* 159 1
* 150 4
+ 176 177
+ 175 178
+ 179 161
+ 180 15
* 140 8
* 132 11
+ 182 183
* 150 1
* 159 4
+ 185 186
+ 184 187
+ 188 169
+ 189 15
= 181 190
imp 191 46
imp 172 192
imp 193 46
imp 194 46
all 195
imp 196 46
imp 197 46
all 198
imp 199 46
imp 200 46
all 201
imp 202 46
imp 203 46
all 204
imp 205 46
imp 61 206
imp 125 207
all 208
all 209
all 210
all 211
all 212
all 213
all 214
all 215
v n15
* 0 217
v n14
* 3 219
+ 218 220
v n13
* 7 222
v n12
* 10 224
+ 223 225
+ 221 226
* 1 71
* 4 73
+ 228 229
* 11 78
* 8 76
+ 231 232
+ 230 233
+ 227 234
+ 235 15
* 3 217
* 0 219
+ 237 238
* 10 222
* 7 224
+ 240 241
+ 239 242
* 4 71
* 1 73
+ 244 245
* 8 78
* 11 76
+ 247 248
+ 246 249
+ 243 250
+ 251 24
= 236 252
* 0 222
* 3 224
+ 254 255
* 10 217
* 7 219
+ 257 258
+ 256 259
+ 260 226
* 1 78
* 4 76
+ 262 263
* 8 71
* 11 73
+ 265 266
+ 264 267
+ 268 233
+ 261 269
+ 270 15
* 3 222
* 0 224
+ 272 273
* 7 217
* 10 219
+ 275 276
+ 274 277
+ 278 242
* 4 78
* 1 76
+ 280 281
* 11 71
* 8 73
+ 283 284
+ 282 285
+ 286 249
+ 279 287
+ 288 15
= 271 289
imp 290 46
imp 253 291
imp 292 46
imp 293 46
all 294
imp 295 46
imp 296 46
all 297
imp 298 46
imp 299 46
all 300
imp 301 46
imp 302 46
all 303
imp 304 46
imp 305 46
all 306
imp 307 46
imp 308 46
all 309
imp 310 46
imp 311 46
all 312
imp 313 46
imp 314 46
all 315
imp 316 46
imp 61 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
v n19
+ 327 15
v n18
+ 329 15
= 328 330
v n17
+ 332 15
v n16
+ 334 15
= 333 335
imp 336 46
imp 331 337
imp 338 46
imp 339 46
v n27
* 0 341
v n26
* 3 343
+ 342 344
v n25
* 7 346
v n24
* 10 348
+ 347 349
+ 345 350
v n23
* 1 352
v n22
* 4 354
+ 353 355
v n21
* 11 357
v n20
* 8 359
+ 358 360
+ 356 361
+ 351 362
+ 363 15
* 3 341
* 0 343
+ 365 366
* 10 346
* 7 348
+ 368 369
+ 367 370
* 4 352
* 1 354
+ 372 373
* 8 357
* 11 359
+ 375 376
+ 374 377
+ 371 378
+ 379 24
= 364 380
* 0 346
* 3 348
+ 382 383
* 10 341
* 7 343
+ 385 386
+ 384 387
+ 388 350
* 1 357
* 4 359
+ 390 391
* 8 352
* 11 354
+ 393 394
+ 392 395
+ 396 361
+ 389 397
+ 398 15
* 3 346
* 0 348
+ 400 401
* 7 341
* 10 343
+ 403 404
+ 402 405
+ 406 370
* 4 357
* 1 359
+ 408 409
* 11 352
* 8 354
+ 411 412
+ 410 413
+ 414 377
+ 407 415
+ 416 15
= 399 417
imp 418 46
imp 381 419
imp 420 46
imp 421 46
all 422
imp 423 46
imp 424 46
all 425
imp 426 46
imp 427 46
all 428
imp 429 46
imp 430 46
all 431
imp 432 46
imp 433 46
all 434
imp 435 46
imp 436 46
all 437
imp 438 46
imp 439 46
all 440
imp 441 46
imp 442 46
all 443
imp 444 46
* 217 217
* 219 219
+ 446 447
* 224 222
* 222 224
+ 449 450
+ 448 451
+ 452 4
* 219 217
* 217 219
+ 454 455
* 222 222
* 224 224
+ 457 458
+ 456 459
+ 460 1
= 453 461
* 217 222
* 219 224
+ 463 464
* 222 217
* 224 219
+ 466 467
+ 465 468
+ 469 451
+ 470 11
* 219 222
* 217 224
+ 472 473
* 224 217
* 222 219
+ 475 476
+ 474 477
+ 478 459
+ 479 8
= 471 480
imp 481 46
imp 462 482
imp 483 46
* 1 217
* 4 219
+ 485 486
* 11 222
* 8 224
+ 488 489
+ 487 490
+ 491 3
* 4 217
* 1 219
+ 493 494
* 8 222
* 11 224
+ 496 497
+ 495 498
+ 499 0
= 492 500
* 1 222
* 4 224
+ 502 503
* 8 217
* 11 219
+ 505 506
+ 504 507
+ 508 490
+ 509 7
* 4 222
* 1 224
+ 511 512
* 11 217
* 8 219
+ 514 515
+ 513 516
+ 517 498
+ 518 10
= 510 519
imp 520 46
imp 501 521
imp 522 46
imp 523 46
imp 484 524
imp 525 46
imp 526 46
all 527
imp 528 46
imp 529 46
all 530
imp 531 46
imp 532 46
all 533
imp 534 46
imp 535 46
all 536
imp 537 46
* 327 217
* 329 219
+ 539 540
* 334 222
* 332 224
+ 542 543
+ 541 544
+ 545 23
* 329 217
* 327 219
+ 547 548
* 332 222
* 334 224
+ 550 551
+ 549 552
+ 553 14
= 546 554
* 327 222
* 329 224
+ 556 557
* 332 217
* 334 219
+ 559 560
+ 558 561
+ 562 544
+ 563 43
* 329 222
* 327 224
+ 565 566
* 334 217
* 332 219
+ 568 569
+ 567 570
+ 571 552
+ 572 34
= 564 573
imp 574 46
imp 555 575
imp 576 46
+ 491 73
+ 499 71
= 578 579
+ 509 76
+ 518 78
= 581 582
imp 583 46
imp 580 584
imp 585 46
imp 586 46
imp 484 587
imp 588 46
imp 589 46
all 590
imp 591 46
imp 592 46
all 593
imp 594 46
imp 595 46
all 596
imp 597 46
imp 598 46
all 599
imp 600 46
v n30
+ 14 602
v n31
+ 23 604
= 603 605
v n28
+ 34 607
v n29
+ 43 609
= 608 610
imp 611 46
imp 606 612
imp 613 46
imp 614 46
imp 61 615
imp 616 46
imp 617 46
imp 601 618
imp 619 46
imp 620 46
all 621
imp 622 46
imp 623 46
all 624
imp 625 46
imp 626 46
all 627
imp 628 46
imp 629 46
all 630
imp 631 46
imp 632 46
all 633
imp 634 46
imp 635 46
all 636
imp 637 46
imp 638 46
all 639
imp 640 46
imp 641 46
all 642
imp 643 46
imp 644 46
all 645
imp 646 46
imp 647 46
all 648
imp 649 46
imp 650 46
all 651
imp 652 46
imp 653 46
all 654
imp 655 46
imp 577 656
imp 125 657
imp 538 658
imp 445 659
imp 340 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
+ 352 15
+ 354 15
= 682 683
+ 357 15
+ 359 15
= 685 686
imp 687 46
imp 684 688
imp 689 46
imp 690 46
+ 217 15
+ 219 15
= 692 693
+ 222 15
+ 224 15
= 695 696
imp 697 46
imp 694 698
imp 699 46
imp 700 46
* 0 604
* 3 602
+ 702 703
* 7 609
* 10 607
+ 705 706
+ 704 707
* 1 341
* 4 343
+ 709 710
* 11 346
* 8 348
+ 712 713
+ 711 714
+ 708 715
+ 716 15
* 3 604
* 0 602
+ 718 719
* 10 609
* 7 607
+ 721 722
+ 720 723
* 4 341
* 1 343
+ 725 726
* 8 346
* 11 348
+ 728 729
+ 727 730
+ 724 731
+ 732 24
= 717 733
* 0 609
* 3 607
+ 735 736
* 10 604
* 7 602
+ 738 739
+ 737 740
+ 741 707
* 1 346
* 4 348
+ 743 744
* 8 341
* 11 343
+ 746 747
+ 745 748
+ 749 714
+ 742 750
+ 751 15
* 3 609
* 0 607
+ 753 754
* 7 604
* 10 602
+ 756 757
+ 755 758
+ 759 723
* 4 346
* 1 348
+ 761 762
* 11 341
* 8 343
+ 764 765
+ 763 766
+ 767 730
+ 760 768
+ 769 15
= 752 770
imp 771 46
imp 734 772
imp 773 46
imp 774 46
all 775
imp 776 46
imp 777 46
all 778
imp 779 46
imp 780 46
all 781
imp 782 46
imp 783 46
all 784
imp 785 46
imp 786 46
all 787
imp 788 46
imp 789 46
all 790
imp 791 46
imp 792 46
all 793
imp 794 46
imp 795 46
all 796
imp 797 46
+ 708 362
+ 799 15
+ 724 378
+ 801 24
= 800 802
+ 742 397
+ 804 15
+ 760 415
+ 806 15
= 805 807
imp 808 46
imp 803 809
imp 810 46
imp 811 46
all 812
imp 813 46
imp 814 46
all 815
imp 816 46
imp 817 46
all 818
imp 819 46
imp 820 46
all 821
imp 822 46
imp 823 46
all 824
imp 825 46
imp 826 46
all 827
imp 828 46
imp 829 46
all 830
imp 831 46
imp 832 46
all 833
imp 834 46
* 352 545
* 354 553
+ 836 837
* 359 563
* 357 572
+ 839 840
+ 838 841
+ 842 23
* 354 545
* 352 553
+ 844 845
* 357 563
* 359 572
+ 847 848
+ 846 849
+ 850 14
= 843 851
* 352 563
* 354 572
+ 853 854
* 357 545
* 359 553
+ 856 857
+ 855 858
+ 859 841
+ 860 43
* 354 563
* 352 572
+ 862 863
* 359 545
* 357 553
+ 865 866
+ 864 867
+ 868 849
+ 869 34
= 861 870
imp 871 46
imp 852 872
imp 873 46
v n34
+ 14 875
v n35
+ 23 877
= 876 878
v n32
+ 34 880
v n33
+ 43 882
= 881 883
imp 884 46
imp 879 885
imp 886 46
imp 887 46
imp 61 888
imp 889 46
imp 890 46
imp 601 891
imp 892 46
imp 893 46
all 894
imp 895 46
imp 896 46
all 897
imp 898 46
imp 899 46
all 900
imp 901 46
imp 902 46
all 903
imp 904 46
imp 905 46
all 906
imp 907 46
imp 908 46
all 909
imp 910 46
imp 911 46
all 912
imp 913 46
imp 914 46
all 915
imp 916 46
imp 917 46
all 918
imp 919 46
imp 920 46
all 921
imp 922 46
imp 923 46
all 924
imp 925 46
imp 926 46
all 927
imp 928 46
+ 14 343
+ 23 341
= 930 931
+ 34 348
+ 43 346
= 933 934
imp 935 46
imp 932 936
imp 937 46
imp 938 46
imp 61 939
imp 940 46
imp 941 46
imp 601 942
imp 943 46
imp 944 46
all 945
imp 946 46
imp 947 46
all 948
imp 949 46
imp 950 46
all 951
imp 952 46
imp 953 46
all 954
imp 955 46
imp 956 46
all 957
imp 958 46
imp 959 46
all 960
imp 961 46
imp 962 46
all 963
imp 964 46
imp 965 46
all 966
imp 967 46
imp 968 46
all 969
imp 970 46
imp 971 46
all 972
imp 973 46
imp 974 46
all 975
imp 976 46
imp 977 46
all 978
imp 979 46
imp 980 46
imp 656 981
imp 982 46
imp 983 46
imp 929 984
imp 985 46
imp 874 986
imp 125 987
imp 538 988
imp 445 989
imp 835 990
imp 798 991
imp 701 992
imp 340 993
imp 691 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
imp 1019 46
imp 681 1020
imp 1021 46
imp 1022 46
imp 326 1023
imp 1024 46
imp 1025 46
imp 216 1026
imp 1027 46
imp 1028 46
imp 70 1029
imp 1030 46
imp 1031 1019
* 15 1
* 15 4
+ 1033 1034
* 15 8
* 24 11
+ 1036 1037
+ 1035 1038
+ 0 1039
* 15 1040
* 24 8
* 15 11
+ 1042 1043
+ 1035 1044
+ 3 1045
* 15 1046
+ 1041 1047
+ 1036 1043
* 24 1
+ 1050 1034
+ 1049 1051
+ 1052 1038
+ 10 1053
* 15 1054
* 24 4
+ 1033 1056
+ 1049 1057
+ 1058 1044
+ 7 1059
* 24 1060
+ 1055 1061
+ 1048 1062
+ 1057 1044
+ 0 1064
* 15 1065
+ 1051 1038
+ 3 1067
* 24 1068
+ 1066 1069
+ 1038 1057
+ 1071 1044
+ 10 1072
* 24 1073
+ 1044 1051
+ 1075 1038
+ 7 1076
* 15 1077
+ 1074 1078
+ 1070 1079
+ 1063 1080
+ 1051 1049
+ 0 1082
+ 1081 1083
* 24 1054
* 15 1060
+ 1085 1086
+ 1048 1087
* 24 1065
* 15 1068
+ 1089 1090
* 15 1073
* 24 1077
+ 1092 1093
+ 1091 1094
+ 1088 1095
+ 1057 1049
+ 3 1097
+ 1096 1098
= 1084 1099
+ 1055 1086
* 24 1040
+ 1102 1047
+ 1101 1103
+ 1104 1062
+ 1094 1070
+ 1106 1079
+ 1105 1107
+ 1044 1035
+ 1109 1049
+ 10 1110
+ 1108 1111
* 24 1046
+ 1041 1113
+ 1101 1114
+ 1115 1087
+ 1079 1091
+ 1117 1094
+ 1116 1118
+ 1038 1035
+ 1120 1049
+ 7 1121
+ 1119 1122
= 1112 1123
imp 1124 46
imp 1100 1125
imp 1126 46
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
* 15 71
s 24
s 1137
s 1138
s 1139
s 1140
s 1141
s 1142
s 1143
* 1144 73
+ 1136 1145
* 1144 78
* 15 76
+ 1147 1148
+ 1146 1149
* 15 217
* 24 219
+ 1151 1152
* 15 222
* 15 224
+ 1154 1155
+ 1153 1156
+ 329 1157
+ 1150 1158
* 1144 71
* 15 73
+ 1160 1161
* 15 78
* 1144 76
+ 1163 1164
+ 1162 1165
* 24 217
* 15 219
+ 1167 1168
+ 1169 1156
+ 327 1170
+ 1166 1171
= 1159 1172
+ 1165 1146
+ 1174 1149
* 24 224
+ 1154 1176
+ 1151 1168
+ 1177 1178
+ 1179 1156
+ 334 1180
+ 1175 1181
+ 1149 1162
+ 1183 1165
* 24 222
+ 1185 1155
+ 1186 1178
+ 1187 1156
+ 332 1188
+ 1184 1189
= 1182 1190
imp 1191 46
imp 1173 1192
imp 1193 46
* 15 0
* 24 3
+ 1195 1196
* 15 10
* 24 7
+ 1198 1199
+ 1197 1200
+ 1178 1186
+ 329 1202
+ 1201 1203
* 24 0
* 15 3
+ 1205 1206
* 24 10
* 15 7
+ 1208 1209
+ 1207 1210
+ 1178 1177
+ 327 1212
+ 1211 1213
= 1204 1214
+ 1200 1207
+ 1216 1200
+ 1156 1153
+ 1218 1186
+ 334 1219
+ 1217 1220
+ 1210 1197
+ 1222 1210
+ 1156 1169
+ 1224 1177
+ 332 1225
+ 1223 1226
= 1221 1227
imp 1228 46
imp 1215 1229
imp 1230 46
+ 1057 1038
+ 1169 1177
+ 329 1233
+ 1232 1234
+ 1051 1044
+ 1153 1186
+ 327 1237
+ 1236 1238
= 1235 1239
+ 1038 1051
+ 1241 1038
+ 1186 1169
+ 1243 1177
+ 334 1244
+ 1242 1245
+ 1044 1057
+ 1247 1044
+ 1177 1153
+ 1249 1186
+ 332 1250
+ 1248 1251
= 1246 1252
imp 1253 46
imp 1240 1254
imp 1255 46
+ 1195 1206
+ 1257 1200
+ 1258 1064
* 1138 71
+ 1260 1161
* 1141 76
+ 1163 1262
+ 1261 1263
+ 1259 1264
+ 1257 1210
+ 1266 1067
* 1138 73
+ 1136 1268
* 1141 78
+ 1270 1148
+ 1269 1271
+ 1267 1272
= 1265 1273
+ 1198 1209
+ 1275 1207
+ 1276 1200
+ 1277 1072
* 1138 78
+ 1279 1148
* 1141 71
+ 1281 1161
+ 1280 1282
+ 1283 1263
+ 1278 1284
+ 1275 1197
+ 1286 1210
+ 1287 1076
* 1138 76
+ 1163 1289
* 1141 73
+ 1136 1291
+ 1290 1292
+ 1293 1271
+ 1288 1294
= 1285 1295
imp 1296 46
imp 1274 1297
imp 1298 46
imp 1256 1299
imp 1231 1300
imp 1194 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
all 1320
all 1321
+ 23 15
+ 14 24
= 1323 1324
= 44 35
imp 1326 46
imp 1325 1327
imp 1328 46
imp 1329 46
all 1330
imp 1331 46
imp 1332 46
all 1333
imp 1334 46
imp 1335 46
all 1336
imp 1337 46
imp 1338 46
all 1339
imp 1340 46
imp 61 1341
all 1342
all 1343
all 1344
all 1345
* 71 71
* 73 73
+ 1347 1348
* 76 78
* 78 76
+ 1350 1351
+ 1349 1352
+ 1353 4
* 73 71
* 71 73
+ 1355 1356
* 78 78
* 76 76
+ 1358 1359
+ 1357 1360
+ 1361 1
= 1354 1362
* 71 78
* 73 76
+ 1364 1365
* 78 71
* 76 73
+ 1367 1368
+ 1366 1369
+ 1370 1352
+ 1371 11
* 73 78
* 71 76
+ 1373 1374
* 76 71
* 78 73
+ 1376 1377
+ 1375 1378
+ 1379 1360
+ 1380 8
= 1372 1381
imp 1382 46
imp 1363 1383
imp 1384 46
+ 234 3
+ 250 0
= 1386 1387
+ 269 7
+ 287 10
= 1389 1390
imp 1391 46
imp 1388 1392
imp 1393 46
imp 1394 46
imp 1385 1395
imp 1396 46
imp 1397 46
all 1398
imp 1399 46
imp 1400 46
all 1401
imp 1402 46
imp 1403 46
all 1404
imp 1405 46
imp 1406 46
all 1407
imp 1408 46
+ 1348 1347
+ 1351 1350
+ 1410 1411
+ 1412 4
+ 1356 1355
+ 1359 1358
+ 1414 1415
+ 1416 1
= 1413 1417
+ 1365 1364
+ 1368 1367
+ 1419 1420
+ 1421 1411
+ 1422 11
+ 1374 1373
+ 1377 1376
+ 1424 1425
+ 1426 1415
+ 1427 8
= 1423 1428
imp 1429 46
imp 1418 1430
imp 1431 46
+ 245 244
+ 248 247
+ 1433 1434
+ 1435 0
+ 229 228
+ 232 231
+ 1437 1438
+ 1439 3
= 1436 1440
+ 281 280
+ 284 283
+ 1442 1443
+ 1444 1434
+ 1445 10
+ 263 262
+ 266 265
+ 1447 1448
+ 1449 1438
+ 1450 7
= 1446 1451
imp 1452 46
imp 1441 1453
imp 1454 46
imp 1455 46
imp 1432 1456
imp 1457 46
imp 1458 46
all 1459
imp 1460 46
imp 1461 46
all 1462
imp 1463 46
imp 1464 46
all 1465
imp 1466 46
imp 1467 46
all 1468
imp 1469 46
imp 1409 1470
all 1471
all 1472
all 1473
all 1474
all 1475
all 1476
all 1477
all 1478
* 15 604
* 15 602
+ 1480 1481
* 15 609
* 24 607
+ 1483 1484
+ 1482 1485
* 15 341
* 24 343
+ 1487 1488
* 24 346
* 15 348
+ 1490 1491
+ 1489 1492
+ 1486 1493
* 1138 877
* 15 875
+ 1495 1496
* 15 882
* 1141 880
+ 1498 1499
+ 1497 1500
+ 1494 1501
* 24 609
* 15 607
+ 1503 1504
+ 1482 1505
* 24 341
* 15 343
+ 1507 1508
* 15 346
* 24 348
+ 1510 1511
+ 1509 1512
+ 1506 1513
* 15 877
* 1138 875
+ 1515 1516
* 1141 882
* 15 880
+ 1518 1519
+ 1517 1520
+ 1514 1521
= 1502 1522
+ 1483 1504
* 24 604
+ 1525 1481
+ 1524 1526
+ 1527 1485
+ 1512 1489
+ 1529 1492
+ 1528 1530
* 1138 882
+ 1532 1519
* 1141 877
+ 1534 1496
+ 1533 1535
+ 1536 1500
+ 1531 1537
* 24 602
+ 1480 1539
+ 1524 1540
+ 1541 1505
+ 1492 1509
+ 1543 1512
+ 1542 1544
* 1138 880
+ 1498 1546
* 1141 875
+ 1515 1548
+ 1547 1549
+ 1550 1520
+ 1545 1551
= 1538 1552
imp 1553 46
imp 1523 1554
imp 1555 46
* 327 0
* 329 3
+ 1557 1558
* 334 10
* 332 7
+ 1560 1561
+ 1559 1562
+ 1563 602
* 329 0
* 327 3
+ 1565 1566
* 332 10
* 334 7
+ 1568 1569
+ 1567 1570
+ 1571 604
= 1564 1572
* 327 10
* 329 7
+ 1574 1575
* 332 0
* 334 3
+ 1577 1578
+ 1576 1579
+ 1580 1562
+ 1581 607
* 329 10
* 327 7
+ 1583 1584
* 334 0
* 332 3
+ 1586 1587
+ 1585 1588
+ 1589 1570
+ 1590 609
= 1582 1591
imp 1592 46
imp 1573 1593
imp 1594 46
* 217 1
* 219 4
+ 1596 1597
* 224 8
* 222 11
+ 1599 1600
+ 1598 1601
+ 1602 343
* 219 1
* 217 4
+ 1604 1605
* 222 8
* 224 11
+ 1607 1608
+ 1606 1609
+ 1610 341
= 1603 1611
* 217 8
* 219 11
+ 1613 1614
* 222 1
* 224 4
+ 1616 1617
+ 1615 1618
+ 1619 1601
+ 1620 348
* 219 8
* 217 11
+ 1622 1623
* 224 1
* 222 4
+ 1625 1626
+ 1624 1627
+ 1628 1609
+ 1629 346
= 1621 1630
imp 1631 46
imp 1612 1632
imp 1633 46
* 352 71
* 354 73
+ 1635 1636
* 359 78
* 357 76
+ 1638 1639
+ 1637 1640
+ 1641 875
* 354 71
* 352 73
+ 1643 1644
* 357 78
* 359 76
+ 1646 1647
+ 1645 1648
+ 1649 877
= 1642 1650
* 352 78
* 354 76
+ 1652 1653
* 357 71
* 359 73
+ 1655 1656
+ 1654 1657
+ 1658 1640
+ 1659 880
* 354 78
* 352 76
+ 1661 1662
* 359 71
* 357 73
+ 1664 1665
+ 1663 1666
+ 1667 1648
+ 1668 882
= 1660 1669
imp 1670 46
imp 1651 1671
imp 1672 46
* 1258 327
* 1266 329
+ 1674 1675
* 1287 332
* 1277 334
+ 1677 1678
+ 1676 1679
* 1064 217
* 1067 219
+ 1681 1682
* 1076 222
* 1072 224
+ 1684 1685
+ 1683 1686
+ 1680 1687
* 1138 352
* 15 354
+ 1689 1690
* 15 357
* 1141 359
+ 1692 1693
+ 1691 1694
* 71 1695
* 15 352
* 1138 354
+ 1697 1698
* 1141 357
* 15 359
+ 1700 1701
+ 1699 1702
* 73 1703
+ 1696 1704
* 1138 357
+ 1706 1701
* 1141 352
+ 1708 1690
+ 1707 1709
+ 1710 1694
* 76 1711
* 1138 359
+ 1692 1713
* 1141 354
+ 1697 1715
+ 1714 1716
+ 1717 1702
* 78 1718
+ 1712 1719
+ 1705 1720
+ 1688 1721
* 1266 327
* 1258 329
+ 1723 1724
* 1277 332
* 1287 334
+ 1726 1727
+ 1725 1728
* 1067 217
* 1064 219
+ 1730 1731
* 1072 222
* 1076 224
+ 1733 1734
+ 1732 1735
+ 1729 1736
* 73 1695
* 71 1703
+ 1738 1739
* 78 1711
* 76 1718
+ 1741 1742
+ 1740 1743
+ 1737 1744
= 1722 1745
* 1258 332
* 1266 334
+ 1747 1748
* 1277 327
* 1287 329
+ 1750 1751
+ 1749 1752
+ 1753 1679
* 1064 222
* 1067 224
+ 1755 1756
* 1072 217
* 1076 219
+ 1758 1759
+ 1757 1760
+ 1761 1686
+ 1754 1762
* 71 1711
* 73 1718
+ 1764 1765
* 78 1695
* 76 1703
+ 1767 1768
+ 1766 1769
+ 1770 1720
+ 1763 1771
* 1266 332
* 1258 334
+ 1773 1774
* 1287 327
* 1277 329
+ 1776 1777
+ 1775 1778
+ 1779 1728
* 1067 222
* 1064 224
+ 1781 1782
* 1076 217
* 1072 219
+ 1784 1785
+ 1783 1786
+ 1787 1735
+ 1780 1788
* 73 1711
* 71 1718
+ 1790 1791
* 76 1695
* 78 1703
+ 1793 1794
+ 1792 1795
+ 1796 1743
+ 1789 1797
= 1772 1798
imp 1799 46
imp 1746 1800
imp 1801 46
imp 1673 1802
imp 1634 1803
imp 1595 1804
imp 1556 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
all 1812
all 1813
all 1814
all 1815
all 1816
all 1817
all 1818
all 1819
all 1820
all 1821
all 1822
all 1823
all 1824
all 1825
all 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
+ 1136 1161
* 24 76
+ 1163 1844
+ 1843 1845
* 1846 341
* 24 78
+ 1848 1148
+ 1843 1849
* 1850 343
+ 1847 1851
+ 1163 1148
* 24 73
+ 1136 1854
+ 1853 1855
+ 1856 1849
* 1857 346
* 24 71
+ 1859 1161
+ 1853 1860
+ 1861 1845
* 1862 348
+ 1858 1863
+ 1852 1864
+ 1197 1210
* 1866 352
+ 1207 1200
* 1868 354
+ 1867 1869
+ 1210 1207
+ 1871 1200
* 1872 357
+ 1200 1197
+ 1874 1210
* 1875 359
+ 1873 1876
+ 1870 1877
+ 1865 1878
* 1138 327
* 15 329
+ 1880 1881
* 15 332
* 1141 334
+ 1883 1884
+ 1882 1885
* 217 1886
* 15 327
* 1138 329
+ 1888 1889
* 1141 332
* 15 334
+ 1891 1892
+ 1890 1893
* 219 1894
+ 1887 1895
* 1138 332
+ 1897 1892
* 1141 327
+ 1899 1881
+ 1898 1900
+ 1901 1885
* 224 1902
* 1138 334
+ 1883 1904
* 1141 329
+ 1888 1906
+ 1905 1907
+ 1908 1893
* 222 1909
+ 1903 1910
+ 1896 1911
+ 1879 1912
* 1850 341
* 1846 343
+ 1914 1915
* 1862 346
* 1857 348
+ 1917 1918
+ 1916 1919
* 1868 352
* 1866 354
+ 1921 1922
* 1875 357
* 1872 359
+ 1924 1925
+ 1923 1926
+ 1920 1927
* 219 1886
* 217 1894
+ 1929 1930
* 222 1902
* 224 1909
+ 1932 1933
+ 1931 1934
+ 1928 1935
= 1913 1936
* 1846 346
* 1850 348
+ 1938 1939
* 1862 341
* 1857 343
+ 1941 1942
+ 1940 1943
+ 1944 1864
* 1866 357
* 1868 359
+ 1946 1947
* 1875 352
* 1872 354
+ 1949 1950
+ 1948 1951
+ 1952 1877
+ 1945 1953
* 217 1902
* 219 1909
+ 1955 1956
* 222 1886
* 224 1894
+ 1958 1959
+ 1957 1960
+ 1961 1911
+ 1954 1962
* 1850 346
* 1846 348
+ 1964 1965
* 1857 341
* 1862 343
+ 1967 1968
+ 1966 1969
+ 1970 1919
* 1868 357
* 1866 359
+ 1972 1973
* 1872 352
* 1875 354
+ 1975 1976
+ 1974 1977
+ 1978 1926
+ 1971 1979
* 219 1902
* 217 1909
+ 1981 1982
* 224 1886
* 222 1894
+ 1984 1985
+ 1983 1986
+ 1987 1934
+ 1980 1988
= 1963 1989
imp 1990 46
imp 1937 1991
imp 1992 46
* 1846 1
* 1850 4
+ 1994 1995
* 1857 8
* 1862 11
+ 1997 1998
+ 1996 1999
+ 2000 15
* 1850 1
* 1846 4
+ 2002 2003
* 1862 8
* 1857 11
+ 2005 2006
+ 2004 2007
+ 2008 24
= 2001 2009
* 1846 8
* 1850 11
+ 2011 2012
* 1862 1
* 1857 4
+ 2014 2015
+ 2013 2016
+ 2017 1999
+ 2018 15
* 1850 8
* 1846 11
+ 2020 2021
* 1857 1
* 1862 4
+ 2023 2024
+ 2022 2025
+ 2026 2007
+ 2027 15
= 2019 2028
imp 2029 46
imp 2010 2030
imp 2031 46
* 1 1866
* 4 1868
+ 2033 2034
* 11 1875
* 8 1872
+ 2036 2037
+ 2035 2038
* 2039 352
* 4 1866
* 1 1868
+ 2041 2042
* 8 1875
* 11 1872
+ 2044 2045
+ 2043 2046
* 2047 354
+ 2040 2048
* 4 1875
* 1 1872
+ 2050 2051
* 11 1866
* 8 1868
+ 2053 2054
+ 2052 2055
+ 2056 2046
* 2057 357
* 1 1875
* 4 1872
+ 2059 2060
* 8 1866
* 11 1868
+ 2062 2063
+ 2061 2064
+ 2065 2038
* 2066 359
+ 2058 2067
+ 2049 2068
+ 341 2069
+ 486 485
+ 489 488
+ 2071 2072
* 2073 1886
+ 494 493
+ 497 496
+ 2075 2076
* 2077 1894
+ 2074 2078
+ 512 511
+ 515 514
+ 2080 2081
+ 2082 2076
* 2083 1902
+ 503 502
+ 506 505
+ 2085 2086
+ 2087 2072
* 2088 1909
+ 2084 2089
+ 2079 2090
+ 2070 2091
* 2047 352
* 2039 354
+ 2093 2094
* 2066 357
* 2057 359
+ 2096 2097
+ 2095 2098
+ 343 2099
* 2077 1886
* 2073 1894
+ 2101 2102
* 2088 1902
* 2083 1909
+ 2104 2105
+ 2103 2106
+ 2100 2107
= 2092 2108
* 2039 357
* 2047 359
+ 2110 2111
* 2066 352
* 2057 354
+ 2113 2114
+ 2112 2115
+ 2116 2068
+ 346 2117
* 2073 1902
* 2077 1909
+ 2119 2120
* 2088 1886
* 2083 1894
+ 2122 2123
+ 2121 2124
+ 2125 2090
+ 2118 2126
* 2047 357
* 2039 359
+ 2128 2129
* 2057 352
* 2066 354
+ 2131 2132
+ 2130 2133
+ 2134 2098
+ 348 2135
* 2077 1902
* 2073 1909
+ 2137 2138
* 2083 1886
* 2088 1894
+ 2140 2141
+ 2139 2142
+ 2143 2106
+ 2136 2144
= 2127 2145
imp 2146 46
imp 2109 2147
imp 2148 46
imp 2032 2149
imp 1993 2150
all 2151
all 2152
all 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
all 2161
all 2162
all 2163
all 2164
all 2165
all 2166
all 2167
all 2168
all 2169
all 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
all 2178
imp 2179 46
imp 1842 2180
imp 2181 46
imp 2182 46
imp 1479 2183
imp 2184 46
imp 2185 46
imp 1346 2186
imp 2187 46
imp 2188 46
imp 1322 2189
imp 2190 46
imp 2191 46
imp 1135 2192
imp 2193 46
imp 2194 1322
+ 81 3
+ 89 0
= 2196 2197
+ 99 7
+ 108 10
= 2199 2200
imp 2201 46
imp 2198 2202
imp 2203 46
imp 2204 46
all 2205
imp 2206 46
imp 2207 46
all 2208
imp 2209 46
imp 2210 46
all 2211
imp 2212 46
imp 2213 46
all 2214
imp 2215 46
+ 1 15
+ 4 15
= 2217 2218
+ 8 15
+ 11 15
= 2220 2221
imp 2222 46
imp 2219 2223
imp 2224 46
imp 2225 46
+ 0 15
+ 3 15
= 2227 2228
+ 10 15
+ 7 15
= 2230 2231
imp 2232 46
imp 2229 2233
imp 2234 46
imp 2235 46
imp 2226 2236
imp 2216 2237
all 2238
all 2239
all 2240
all 2241
all 2242
all 2243
all 2244
all 2245
+ 71 15
+ 73 15
= 2247 2248
+ 78 15
+ 76 15
= 2250 2251
imp 2252 46
imp 2249 2253
imp 2254 46
imp 2255 46
+ 132 329
+ 140 327
= 2257 2258
+ 159 334
+ 150 332
= 2260 2261
imp 2262 46
imp 2259 2263
imp 2264 46
+ 81 219
+ 89 217
= 2266 2267
+ 99 224
+ 108 222
= 2269 2270
imp 2271 46
imp 2268 2272
imp 2273 46
+ 363 329
+ 379 327
= 2275 2276
+ 398 334
+ 416 332
= 2278 2279
imp 2280 46
imp 2277 2281
imp 2282 46
imp 2283 46
all 2284
imp 2285 46
imp 2286 46
all 2287
imp 2288 46
imp 2289 46
all 2290
imp 2291 46
imp 2292 46
all 2293
imp 2294 46
imp 2295 46
all 2296
imp 2297 46
imp 2298 46
all 2299
imp 2300 46
imp 2301 46
all 2302
imp 2303 46
imp 2304 46
all 2305
imp 2306 46
imp 2307 317
imp 2274 2308
imp 2265 2309
imp 2256 2310
all 2311
all 2312
all 2313
all 2314
all 2315
all 2316
all 2317
all 2318
all 2319
all 2320
all 2321
all 2322
all 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
+ 14 73
+ 23 71
= 2332 2333
+ 34 76
+ 43 78
= 2335 2336
imp 2337 46
imp 2334 2338
imp 2339 46
imp 2340 46
all 2341
imp 2342 46
imp 2343 46
all 2344
imp 2345 46
imp 2346 46
all 2347
imp 2348 46
imp 2349 46
all 2350
imp 2351 46
imp 61 2205
imp 2353 46
imp 2354 46
all 2355
imp 2356 46
imp 2357 46
all 2358
imp 2359 46
imp 2360 46
all 2361
imp 2362 46
imp 2363 46
all 2364
imp 2365 46
imp 2352 2366
imp 2216 2367
imp 2236 2368
all 2369
all 2370
all 2371
all 2372
all 2373
all 2374
all 2375
all 2376
* 0 352
* 3 354
+ 2378 2379
* 7 357
* 10 359
+ 2381 2382
+ 2380 2383
+ 2384 234
+ 2385 15
* 3 352
* 0 354
+ 2387 2388
* 10 357
* 7 359
+ 2390 2391
+ 2389 2392
+ 2393 250
+ 2394 24
= 2386 2395
* 0 357
* 3 359
+ 2397 2398
* 10 352
* 7 354
+ 2400 2401
+ 2399 2402
+ 2403 2383
+ 2404 269
+ 2405 15
* 3 357
* 0 359
+ 2407 2408
* 7 352
* 10 354
+ 2410 2411
+ 2409 2412
+ 2413 2392
+ 2414 287
+ 2415 15
= 2406 2416
imp 2417 46
imp 2396 2418
imp 2419 46
imp 2420 46
all 2421
imp 2422 46
imp 2423 46
all 2424
imp 2425 46
imp 2426 46
all 2427
imp 2428 46
imp 2429 46
all 2430
imp 2431 46
imp 2432 46
all 2433
imp 2434 46
imp 2435 46
all 2436
imp 2437 46
imp 2438 46
all 2439
imp 2440 46
imp 2441 46
all 2442
imp 2443 46
* 1 327
* 4 329
+ 2445 2446
* 11 332
* 8 334
+ 2448 2449
+ 2447 2450
+ 227 2451
+ 2452 15
* 4 327
* 1 329
+ 2454 2455
* 8 332
* 11 334
+ 2457 2458
+ 2456 2459
+ 243 2460
+ 2461 24
= 2453 2462
* 1 332
* 4 334
+ 2464 2465
* 8 327
* 11 329
+ 2467 2468
+ 2466 2469
+ 2470 2450
+ 261 2471
+ 2472 15
* 4 332
* 1 334
+ 2474 2475
* 11 327
* 8 329
+ 2477 2478
+ 2476 2479
+ 2480 2459
+ 279 2481
+ 2482 15
= 2473 2483
imp 2484 46
imp 2463 2485
imp 2486 46
imp 2487 46
all 2488
imp 2489 46
imp 2490 46
all 2491
imp 2492 46
imp 2493 46
all 2494
imp 2495 46
imp 2496 46
all 2497
imp 2498 46
imp 2499 46
all 2500
imp 2501 46
imp 2502 46
all 2503
imp 2504 46
imp 2505 46
all 2506
imp 2507 46
imp 2508 46
all 2509
imp 2510 46
* 217 71
* 219 73
+ 2512 2513
* 224 78
* 222 76
+ 2515 2516
+ 2514 2517
+ 2518 23
* 219 71
* 217 73
+ 2520 2521
* 222 78
* 224 76
+ 2523 2524
+ 2522 2525
+ 2526 14
= 2519 2527
* 217 78
* 219 76
+ 2529 2530
* 222 71
* 224 73
+ 2532 2533
+ 2531 2534
+ 2535 2517
+ 2536 43
* 219 78
* 217 76
+ 2538 2539
* 224 71
* 222 73
+ 2541 2542
+ 2540 2543
+ 2544 2525
+ 2545 34
= 2537 2546
imp 2547 46
imp 2528 2548
imp 2549 46
+ 81 329
+ 89 327
= 2551 2552
+ 99 334
+ 108 332
= 2554 2555
imp 2556 46
imp 2553 2557
imp 2558 46
imp 2559 46
imp 61 2560
imp 2561 46
imp 2562 46
all 2563
imp 2564 46
imp 2565 46
all 2566
imp 2567 46
imp 2568 46
all 2569
imp 2570 46
imp 2571 46
all 2572
imp 2573 46
imp 2550 2574
imp 2511 2575
imp 2444 2576
imp 2236 2577
all 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
all 2593
imp 2594 46
imp 2377 2595
imp 2596 46
imp 2597 46
imp 2331 2598
imp 2599 46
imp 2600 46
imp 2246 2601
imp 2602 46
imp 2603 2246
imp 1409 2216
all 2605
all 2606
all 2607
all 2608
all 2609
all 2610
all 2611
all 2612
* 327 327
* 329 329
+ 2614 2615
* 334 332
* 332 334
+ 2617 2618
+ 2616 2619
+ 2620 4
* 329 327
* 327 329
+ 2622 2623
* 332 332
* 334 334
+ 2625 2626
+ 2624 2627
+ 2628 1
= 2621 2629
* 327 332
* 329 334
+ 2631 2632
* 332 327
* 334 329
+ 2634 2635
+ 2633 2636
+ 2637 2619
+ 2638 11
* 329 332
* 327 334
+ 2640 2641
* 334 327
* 332 329
+ 2643 2644
+ 2642 2645
+ 2646 2627
+ 2647 8
= 2639 2648
imp 2649 46
imp 2630 2650
imp 2651 46
+ 2451 219
+ 2460 217
= 2653 2654
+ 2471 224
+ 2481 222
= 2656 2657
imp 2658 46
imp 2655 2659
imp 2660 46
imp 2661 46
imp 2652 2662
imp 2663 46
imp 2664 46
all 2665
imp 2666 46
imp 2667 46
all 2668
imp 2669 46
imp 2670 46
all 2671
imp 2672 46
imp 2673 46
all 2674
imp 2675 46
+ 132 4
+ 140 1
= 2677 2678
+ 159 11
+ 150 8
= 2680 2681
imp 2682 46
imp 2679 2683
imp 2684 46
* 327 1
* 329 4
+ 2686 2687
* 334 8
* 332 11
+ 2689 2690
+ 2688 2691
+ 2692 3
* 329 1
* 327 4
+ 2694 2695
* 332 8
* 334 11
+ 2697 2698
+ 2696 2699
+ 2700 0
= 2693 2701
* 327 8
* 329 11
+ 2703 2704
* 332 1
* 334 4
+ 2706 2707
+ 2705 2708
+ 2709 2691
+ 2710 7
* 329 8
* 327 11
+ 2712 2713
* 334 1
* 332 4
+ 2715 2716
+ 2714 2717
+ 2718 2699
+ 2719 10
= 2711 2720
imp 2721 46
imp 2702 2722
imp 2723 46
imp 2724 46
all 2725
imp 2726 46
imp 2727 46
all 2728
imp 2729 46
imp 2730 46
all 2731
imp 2732 46
imp 2733 46
all 2734
imp 2735 46
imp 2685 2736
imp 2676 2737
all 2738
all 2739
all 2740
all 2741
all 2742
all 2743
all 2744
all 2745
all 2746
all 2747
all 2748
all 2749
all 2750
all 2751
all 2752
all 2753
+ 1232 3
+ 1236 0
= 2755 2756
+ 1242 7
+ 1248 10
= 2758 2759
imp 2760 46
imp 2757 2761
imp 2762 46
imp 2763 46
all 2764
imp 2765 46
imp 2766 46
all 2767
imp 2768 46
imp 2769 46
all 2770
imp 2771 46
imp 2772 46
all 2773
imp 2774 46
imp 2775 46
+ 1232 73
+ 1236 71
= 2777 2778
+ 1242 76
+ 1248 78
= 2780 2781
imp 2782 46
imp 2779 2783
imp 2784 46
imp 2785 46
all 2786
imp 2787 46
imp 2788 46
all 2789
imp 2790 46
imp 2791 46
all 2792
imp 2793 46
imp 2794 46
all 2795
imp 2796 46
imp 2797 46
imp 2776 2798
imp 2216 2799
all 2800
all 2801
all 2802
all 2803
all 2804
all 2805
all 2806
all 2807
+ 1232 0
+ 1236 3
= 2809 2810
+ 1242 10
+ 1248 7
= 2812 2813
imp 2814 46
imp 2811 2815
imp 2816 46
imp 2817 46
all 2818
imp 2819 46
imp 2820 46
all 2821
imp 2822 46
imp 2823 46
all 2824
imp 2825 46
imp 2826 46
all 2827
imp 2828 46
imp 2829 46
imp 2776 2830
all 2831
all 2832
all 2833
all 2834
+ 227 1435
+ 2836 15
+ 243 1439
+ 2838 24
= 2837 2839
+ 261 1445
+ 2841 15
+ 279 1450
+ 2843 15
= 2842 2844
imp 2845 46
imp 2840 2846
imp 2847 46
imp 2848 46
all 2849
imp 2850 46
imp 2851 46
all 2852
imp 2853 46
imp 2854 46
all 2855
imp 2856 46
imp 2857 46
all 2858
imp 2859 46
imp 2860 46
all 2861
imp 2862 46
imp 2863 46
all 2864
imp 2865 46
imp 2866 46
all 2867
imp 2868 46
imp 2869 46
all 2870
imp 2871 46
imp 317 2872
all 2873
all 2874
all 2875
all 2876
all 2877
all 2878
all 2879
all 2880
imp 2881 46
imp 2835 2882
imp 2883 46
imp 2884 46
imp 2808 2885
imp 2886 46
imp 2887 46
imp 2754 2888
imp 2889 46
imp 2890 46
imp 2613 2891
imp 2892 46
imp 2893 2754
imp 2893 2808
+ 1602 73
+ 1610 71
= 2896 2897
+ 1620 76
+ 1629 78
= 2899 2900
imp 2901 46
imp 2898 2902
imp 2903 46
imp 2904 46
all 2905
imp 2906 46
imp 2907 46
all 2908
imp 2909 46
imp 2910 46
all 2911
imp 2912 46
imp 2913 46
all 2914
imp 2915 46
+ 1602 3
+ 1610 0
= 2917 2918
+ 1620 7
+ 1629 10
= 2920 2921
imp 2922 46
imp 2919 2923
imp 2924 46
imp 2925 46
all 2926
imp 2927 46
imp 2928 46
all 2929
imp 2930 46
imp 2931 46
all 2932
imp 2933 46
imp 2934 46
all 2935
imp 2936 46
imp 2216 2937
imp 2916 2938
all 2939
all 2940
all 2941
all 2942
all 2943
all 2944
all 2945
all 2946
all 2947
all 2948
all 2949
all 2950
+ 2692 219
+ 2700 217
= 2952 2953
+ 2710 224
+ 2719 222
= 2955 2956
imp 2957 46
imp 2954 2958
imp 2959 46
imp 2960 46
all 2961
imp 2962 46
imp 2963 46
all 2964
imp 2965 46
imp 2966 46
all 2967
imp 2968 46
imp 2969 46
all 2970
imp 2971 46
+ 2692 73
+ 2700 71
= 2973 2974
+ 2710 76
+ 2719 78
= 2976 2977
imp 2978 46
imp 2975 2979
imp 2980 46
imp 2981 46
all 2982
imp 2983 46
imp 2984 46
all 2985
imp 2986 46
imp 2987 46
all 2988
imp 2989 46
imp 2990 46
all 2991
imp 2992 46
* 0 327
* 3 329
+ 2994 2995
* 7 332
* 10 334
+ 2997 2998
+ 2996 2999
+ 3000 491
+ 3001 73
* 3 327
* 0 329
+ 3003 3004
* 10 332
* 7 334
+ 3006 3007
+ 3005 3008
+ 3009 499
+ 3010 71
= 3002 3011
* 0 332
* 3 334
+ 3013 3014
* 10 327
* 7 329
+ 3016 3017
+ 3015 3018
+ 3019 2999
+ 3020 509
+ 3021 76
* 3 332
* 0 334
+ 3023 3024
* 7 327
* 10 329
+ 3026 3027
+ 3025 3028
+ 3029 3008
+ 3030 518
+ 3031 78
= 3022 3032
imp 3033 46
imp 3012 3034
imp 3035 46
imp 3036 46
all 3037
imp 3038 46
imp 3039 46
all 3040
imp 3041 46
imp 3042 46
all 3043
imp 3044 46
imp 3045 46
all 3046
imp 3047 46
imp 3048 46
all 3049
imp 3050 46
imp 3051 46
all 3052
imp 3053 46
imp 3054 46
all 3055
imp 3056 46
imp 3057 46
all 3058
imp 3059 46
imp 3060 2736
imp 2993 3061
imp 2972 3062
all 3063
all 3064
all 3065
all 3066
all 3067
all 3068
all 3069
all 3070
all 3071
all 3072
all 3073
all 3074
all 3075
all 3076
all 3077
all 3078
* 0 71
* 3 73
+ 3080 3081
* 7 78
* 10 76
+ 3083 3084
+ 3082 3085
+ 3086 491
+ 3087 15
* 3 71
* 0 73
+ 3089 3090
* 10 78
* 7 76
+ 3092 3093
+ 3091 3094
+ 3095 499
+ 3096 24
= 3088 3097
* 0 78
* 3 76
+ 3099 3100
* 10 71
* 7 73
+ 3102 3103
+ 3101 3104
+ 3105 3085
+ 3106 509
+ 3107 15
* 3 78
* 0 76
+ 3109 3110
* 7 71
* 10 73
+ 3112 3113
+ 3111 3114
+ 3115 3094
+ 3116 518
+ 3117 15
= 3108 3118
imp 3119 46
imp 3098 3120
imp 3121 46
imp 3122 46
all 3123
imp 3124 46
imp 3125 46
all 3126
imp 3127 46
imp 3128 46
all 3129
imp 3130 46
imp 3131 46
all 3132
imp 3133 46
imp 3134 46
all 3135
imp 3136 46
imp 3137 46
all 3138
imp 3139 46
imp 3140 46
all 3141
imp 3142 46
imp 3143 46
all 3144
imp 3145 46
imp 317 3146
all 3147
all 3148
all 3149
all 3150
all 3151
all 3152
all 3153
all 3154
+ 3000 234
+ 3156 15
+ 3009 250
+ 3158 24
= 3157 3159
+ 3020 269
+ 3161 15
+ 3030 287
+ 3163 15
= 3162 3164
imp 3165 46
imp 3160 3166
imp 3167 46
imp 3168 46
all 3169
imp 3170 46
imp 3171 46
all 3172
imp 3173 46
imp 3174 46
all 3175
imp 3176 46
imp 3177 46
all 3178
imp 3179 46
imp 3180 46
all 3181
imp 3182 46
imp 3183 46
all 3184
imp 3185 46
imp 3186 46
all 3187
imp 3188 46
imp 3189 46
all 3190
imp 3191 46
imp 2916 3192
imp 317 3193
all 3194
all 3195
all 3196
all 3197
all 3198
all 3199
all 3200
all 3201
all 3202
all 3203
all 3204
all 3205
imp 2937 2511
imp 317 3207
all 3208
all 3209
all 3210
all 3211
all 3212
all 3213
all 3214
all 3215
all 3216
all 3217
all 3218
all 3219
+ 3001 15
+ 3010 24
= 3221 3222
+ 3021 15
+ 3031 15
= 3224 3225
imp 3226 46
imp 3223 3227
imp 3228 46
imp 3229 46
all 3230
imp 3231 46
imp 3232 46
all 3233
imp 3234 46
imp 3235 46
all 3236
imp 3237 46
imp 3238 46
all 3239
imp 3240 46
imp 3241 46
all 3242
imp 3243 46
imp 3244 46
all 3245
imp 3246 46
imp 3247 46
all 3248
imp 3249 46
imp 3250 46
all 3251
imp 3252 46
+ 1602 140
+ 1610 132
= 3254 3255
+ 1620 150
+ 1629 159
= 3257 3258
imp 3259 46
imp 3256 3260
imp 3261 46
imp 3262 46
all 3263
imp 3264 46
imp 3265 46
all 3266
imp 3267 46
imp 3268 46
all 3269
imp 3270 46
imp 3271 46
all 3272
imp 3273 46
imp 3274 2937
imp 3253 3275
all 3276
all 3277
all 3278
all 3279
all 3280
all 3281
all 3282
all 3283
all 3284
all 3285
all 3286
all 3287
imp 3288 46
imp 3220 3289
imp 3290 46
imp 3291 46
imp 3206 3292
imp 3293 46
imp 3294 46
imp 3155 3295
imp 3296 46
imp 3297 46
imp 3079 3298
imp 3299 46
imp 3300 46
imp 2951 3301
imp 3302 46
imp 3303 3220
imp 3303 3206
imp 2194 1842
* 1144 329
+ 1888 3307
* 1144 332
+ 3309 1892
+ 3308 3310
+ 1540 1524
+ 875 3312
+ 3311 3313
* 1144 327
+ 3315 1881
* 1144 334
+ 1883 3317
+ 3316 3318
+ 1526 1524
+ 877 3320
+ 3319 3321
= 3314 3322
+ 3318 3308
+ 3324 3310
+ 1485 1482
+ 3326 1524
+ 880 3327
+ 3325 3328
+ 3310 3316
+ 3330 3318
+ 1505 1482
+ 3332 1524
+ 882 3333
+ 3331 3334
= 3329 3335
imp 3336 46
imp 3323 3337
imp 3338 46
+ 1153 1177
+ 875 1506
+ 3340 3341
+ 1169 1186
+ 877 1486
+ 3343 3344
= 3342 3345
+ 1177 1169
+ 3347 1177
+ 880 1542
+ 3348 3349
+ 1186 1153
+ 3351 1186
+ 882 1528
+ 3352 3353
= 3350 3354
imp 3355 46
imp 3346 3356
imp 3357 46
+ 1855 1845
+ 1526 1485
+ 875 3360
+ 3359 3361
+ 1860 1849
+ 1540 1505
+ 877 3364
+ 3363 3365
= 3362 3366
+ 1845 1860
+ 3368 1845
+ 1505 1526
+ 3370 1485
+ 880 3371
+ 3369 3372
+ 1849 1855
+ 3374 1849
+ 1485 1540
+ 3376 1505
+ 882 3377
+ 3375 3378
= 3373 3379
imp 3380 46
imp 3367 3381
imp 3382 46
* 1138 10
+ 3384 1209
+ 1257 3385
+ 3386 343
* 1138 7
+ 1198 3388
+ 1257 3389
+ 3390 341
= 3387 3391
* 1138 3
+ 1195 3393
+ 1275 3394
+ 3395 3385
+ 3396 348
* 1138 0
+ 3398 1206
+ 1275 3399
+ 3400 3389
+ 3401 346
= 3397 3402
imp 3403 46
imp 3392 3404
imp 3405 46
* 327 2518
* 329 2526
+ 3407 3408
* 334 2536
* 332 2545
+ 3410 3411
+ 3409 3412
* 354 1
* 352 4
+ 3414 3415
* 357 8
* 359 11
+ 3417 3418
+ 3416 3419
+ 3413 3420
* 329 2518
* 327 2526
+ 3422 3423
* 332 2536
* 334 2545
+ 3425 3426
+ 3424 3427
* 352 1
* 354 4
+ 3429 3430
* 359 8
* 357 11
+ 3432 3433
+ 3431 3434
+ 3428 3435
= 3421 3436
* 327 2536
* 329 2545
+ 3438 3439
* 332 2518
* 334 2526
+ 3441 3442
+ 3440 3443
+ 3444 3412
* 354 8
* 352 11
+ 3446 3447
* 359 1
* 357 4
+ 3449 3450
+ 3448 3451
+ 3452 3419
+ 3445 3453
* 329 2536
* 327 2545
+ 3455 3456
* 334 2518
* 332 2526
+ 3458 3459
+ 3457 3460
+ 3461 3427
* 352 8
* 354 11
+ 3463 3464
* 357 1
* 359 4
+ 3466 3467
+ 3465 3468
+ 3469 3434
+ 3462 3470
= 3454 3471
imp 3472 46
imp 3437 3473
imp 3474 46
+ 1232 329
+ 1236 327
= 3476 3477
+ 1242 334
+ 1248 332
= 3479 3480
imp 3481 46
imp 3478 3482
imp 3483 46
imp 3484 46
all 3485
imp 3486 46
imp 3487 46
all 3488
imp 3489 46
imp 3490 46
all 3491
imp 3492 46
imp 3493 46
all 3494
imp 3495 46
imp 3496 46
+ 1232 219
+ 1236 217
= 3498 3499
+ 1242 224
+ 1248 222
= 3501 3502
imp 3503 46
imp 3500 3504
imp 3505 46
imp 3506 46
all 3507
imp 3508 46
imp 3509 46
all 3510
imp 3511 46
imp 3512 46
all 3513
imp 3514 46
imp 3515 46
all 3516
imp 3517 46
imp 3518 46
+ 351 2451
+ 3520 15
+ 371 2460
+ 3522 24
= 3521 3523
+ 389 2471
+ 3525 15
+ 407 2481
+ 3527 15
= 3526 3528
imp 3529 46
imp 3524 3530
imp 3531 46
imp 3532 46
all 3533
imp 3534 46
imp 3535 46
all 3536
imp 3537 46
imp 3538 46
all 3539
imp 3540 46
imp 3541 46
all 3542
imp 3543 46
imp 3544 46
all 3545
imp 3546 46
imp 3547 46
all 3548
imp 3549 46
imp 3550 46
all 3551
imp 3552 46
imp 3553 46
all 3554
imp 3555 46
+ 2384 2451
+ 3557 15
+ 2393 2460
+ 3559 24
= 3558 3560
+ 2404 2471
+ 3562 15
+ 2414 2481
+ 3564 15
= 3563 3565
imp 3566 46
imp 3561 3567
imp 3568 46
imp 3569 46
all 3570
imp 3571 46
imp 3572 46
all 3573
imp 3574 46
imp 3575 46
all 3576
imp 3577 46
imp 3578 46
all 3579
imp 3580 46
imp 3581 46
all 3582
imp 3583 46
imp 3584 46
all 3585
imp 3586 46
imp 3587 46
all 3588
imp 3589 46
imp 3590 46
all 3591
imp 3592 46
imp 2256 46
imp 701 3594
imp 3595 46
imp 3596 46
imp 340 3597
imp 3598 46
imp 3599 46
imp 3593 3600
imp 3601 46
imp 3602 46
imp 3556 3603
imp 3604 46
imp 3605 46
imp 445 3606
imp 3607 46
imp 3608 46
imp 3519 3609
imp 3610 46
imp 3611 46
imp 3497 3612
imp 3613 46
imp 3614 46
imp 3475 3615
imp 3616 46
imp 3617 46
imp 1409 3618
imp 3619 46
imp 3620 46
imp 3406 3621
imp 3622 46
imp 3623 46
imp 3383 3624
imp 3625 46
imp 3626 46
imp 3358 3627
imp 3628 46
imp 3629 46
imp 3339 3630
imp 3631 46
+ 14 354
+ 23 352
= 3633 3634
+ 34 359
+ 43 357
= 3636 3637
imp 3638 46
imp 3635 3639
imp 3640 46
imp 3641 46
imp 61 3642
imp 3643 46
imp 3644 46
imp 601 3645
imp 3646 46
imp 3647 46
all 3648
imp 3649 46
imp 3650 46
all 3651
imp 3652 46
imp 3653 46
all 3654
imp 3655 46
imp 3656 46
all 3657
imp 3658 46
imp 3659 46
all 3660
imp 3661 46
imp 3662 46
all 3663
imp 3664 46
imp 3665 46
all 3666
imp 3667 46
imp 3668 46
all 3669
imp 3670 46
imp 3671 46
all 3672
imp 3673 46
imp 3674 46
all 3675
imp 3676 46
imp 3677 46
all 3678
imp 3679 46
imp 3680 46
all 3681
imp 3682 46
imp 3683 46
imp 980 3684
imp 3685 46
imp 3686 46
imp 656 3687
imp 3688 46
hyp
v n39
* 3691 3691
v n38
* 3693 3693
+ 3692 3694
v n36
v n37
* 3696 3697
* 3697 3696
+ 3698 3699
+ 3695 3700
+ 3701 4
* 3693 3691
* 3691 3693
+ 3703 3704
* 3697 3697
* 3696 3696
+ 3706 3707
+ 3705 3708
+ 3709 1
= 3702 3710
* 3691 3697
* 3693 3696
+ 3712 3713
* 3697 3691
* 3696 3693
+ 3715 3716
+ 3714 3717
+ 3718 3700
+ 3719 11
* 3693 3697
* 3691 3696
+ 3721 3722
* 3696 3691
* 3697 3693
+ 3724 3725
+ 3723 3726
+ 3727 3708
+ 3728 8
= 3720 3729
imp 3730 46
imp 3711 3731
imp 3732 46
* 1 3691
* 4 3693
+ 3734 3735
* 11 3697
* 8 3696
+ 3737 3738
+ 3736 3739
+ 3740 875
* 4 3691
* 1 3693
+ 3742 3743
* 8 3697
* 11 3696
+ 3745 3746
+ 3744 3747
+ 3748 877
= 3741 3749
* 1 3697
* 4 3696
+ 3751 3752
* 8 3691
* 11 3693
+ 3754 3755
+ 3753 3756
+ 3757 3739
+ 3758 880
* 4 3697
* 1 3696
+ 3760 3761
* 11 3691
* 8 3693
+ 3763 3764
+ 3762 3765
+ 3766 3747
+ 3767 882
= 3759 3768
imp 3769 46
imp 3750 3770
imp 3771 46
imp 3772 46
imp 3733 3773
imp 3774 46
imp 3775 46
all 3776
imp 3777 46
imp 3778 46
all 3779
imp 3780 46
imp 3781 46
all 3782
imp 3783 46
imp 3784 46
all 3785
imp 3786 46
* 604 1
* 602 4
+ 3788 3789
* 607 8
* 609 11
+ 3791 3792
+ 3790 3793
+ 3794 15
* 602 1
* 604 4
+ 3796 3797
* 609 8
* 607 11
+ 3799 3800
+ 3798 3801
+ 3802 24
= 3795 3803
* 604 8
* 602 11
+ 3805 3806
* 609 1
* 607 4
+ 3808 3809
+ 3807 3810
+ 3811 3793
+ 3812 15
* 602 8
* 604 11
+ 3814 3815
* 607 1
* 609 4
+ 3817 3818
+ 3816 3819
+ 3820 3801
+ 3821 15
= 3813 3822
imp 3823 46
imp 3804 3824
imp 3825 46
imp 3826 46
all 3827
imp 3828 46
imp 3829 46
all 3830
imp 3831 46
imp 3832 46
all 3833
imp 3834 46
imp 3835 46
all 3836
imp 3837 46
* 604 341
* 602 343
+ 3839 3840
* 607 346
* 609 348
+ 3842 3843
+ 3841 3844
v n55
+ 3845 3846
* 602 341
* 604 343
+ 3848 3849
* 609 346
* 607 348
+ 3851 3852
+ 3850 3853
v n56
+ 3854 3855
= 3847 3856
* 604 346
* 602 348
+ 3858 3859
* 609 341
* 607 343
+ 3861 3862
+ 3860 3863
+ 3864 3844
v n53
+ 3865 3866
* 602 346
* 604 348
+ 3868 3869
* 607 341
* 609 343
+ 3871 3872
+ 3870 3873
+ 3874 3853
v n54
+ 3875 3876
= 3867 3877
imp 3878 46
imp 3857 3879
imp 3880 46
* 341 341
* 343 343
+ 3882 3883
* 348 346
* 346 348
+ 3885 3886
+ 3884 3887
+ 3888 4
* 343 341
* 341 343
+ 3890 3891
* 346 346
* 348 348
+ 3893 3894
+ 3892 3895
+ 3896 1
= 3889 3897
* 341 346
* 343 348
+ 3899 3900
* 346 341
* 348 343
+ 3902 3903
+ 3901 3904
+ 3905 3887
+ 3906 11
* 343 346
* 341 348
+ 3908 3909
* 348 341
* 346 343
+ 3911 3912
+ 3910 3913
+ 3914 3895
+ 3915 8
= 3907 3916
imp 3917 46
imp 3898 3918
imp 3919 46
+ 715 354
+ 731 352
= 3921 3922
+ 750 359
+ 768 357
= 3924 3925
imp 3926 46
imp 3923 3927
imp 3928 46
imp 3929 46
imp 3920 3930
imp 3931 46
imp 3932 46
all 3933
imp 3934 46
imp 3935 46
all 3936
imp 3937 46
imp 3938 46
all 3939
imp 3940 46
imp 3941 46
all 3942
imp 3943 46
+ 2692 15
+ 2700 24
= 3945 3946
+ 2710 15
+ 2719 15
= 3948 3949
imp 3950 46
imp 3947 3951
imp 3952 46
imp 3953 46
all 3954
imp 3955 46
imp 3956 46
all 3957
imp 3958 46
imp 3959 46
all 3960
imp 3961 46
imp 3962 46
all 3963
imp 3964 46
v n51
+ 545 3966
v n52
+ 553 3968
= 3967 3969
v n49
+ 563 3971
v n50
+ 572 3973
= 3972 3974
imp 3975 46
imp 3970 3976
imp 3977 46
v n47
+ 14 3979
v n48
+ 23 3981
= 3980 3982
v n45
+ 34 3984
v n46
+ 43 3986
= 3985 3987
imp 3988 46
imp 3983 3989
imp 3990 46
+ 877 15
+ 875 15
= 3992 3993
+ 882 15
+ 880 15
= 3995 3996
imp 3997 46
imp 3994 3998
imp 3999 46
imp 4000 46
+ 1232 343
+ 1236 341
= 4002 4003
+ 1242 348
+ 1248 346
= 4005 4006
imp 4007 46
imp 4004 4008
imp 4009 46
imp 4010 46
all 4011
imp 4012 46
imp 4013 46
all 4014
imp 4015 46
imp 4016 46
all 4017
imp 4018 46
imp 4019 46
all 4020
imp 4021 46
imp 4022 46
+ 708 2451
+ 4024 15
+ 724 2460
+ 4026 24
= 4025 4027
+ 742 2471
+ 4029 15
+ 760 2481
+ 4031 15
= 4030 4032
imp 4033 46
imp 4028 4034
imp 4035 46
imp 4036 46
all 4037
imp 4038 46
imp 4039 46
all 4040
imp 4041 46
imp 4042 46
all 4043
imp 4044 46
imp 4045 46
all 4046
imp 4047 46
imp 4048 46
all 4049
imp 4050 46
imp 4051 46
all 4052
imp 4053 46
imp 4054 46
all 4055
imp 4056 46
imp 4057 46
all 4058
imp 4059 46
* 1212 327
* 1202 329
+ 4061 4062
* 1219 332
* 1225 334
+ 4064 4065
+ 4063 4066
* 1064 0
* 1067 3
+ 4068 4069
* 1076 10
* 1072 7
+ 4071 4072
+ 4070 4073
+ 4067 4074
* 1138 604
+ 4076 1481
* 1141 607
+ 1483 4078
+ 4077 4079
* 341 4080
* 1138 602
+ 1480 4082
* 1141 609
+ 4084 1504
+ 4083 4085
* 343 4086
+ 4081 4087
* 1138 609
+ 4089 1504
* 1141 604
+ 4091 1481
+ 4090 4092
+ 4093 4079
* 348 4094
* 1138 607
+ 1483 4096
* 1141 602
+ 1480 4098
+ 4097 4099
+ 4100 4085
* 346 4101
+ 4095 4102
+ 4088 4103
+ 4075 4104
* 1202 327
* 1212 329
+ 4106 4107
* 1225 332
* 1219 334
+ 4109 4110
+ 4108 4111
* 1067 0
* 1064 3
+ 4113 4114
* 1072 10
* 1076 7
+ 4116 4117
+ 4115 4118
+ 4112 4119
* 343 4080
* 341 4086
+ 4121 4122
* 346 4094
* 348 4101
+ 4124 4125
+ 4123 4126
+ 4120 4127
= 4105 4128
* 1212 332
* 1202 334
+ 4130 4131
* 1225 327
* 1219 329
+ 4133 4134
+ 4132 4135
+ 4136 4066
* 1064 10
* 1067 7
+ 4138 4139
* 1072 0
* 1076 3
+ 4141 4142
+ 4140 4143
+ 4144 4073
+ 4137 4145
* 341 4094
* 343 4101
+ 4147 4148
* 346 4080
* 348 4086
+ 4150 4151
+ 4149 4152
+ 4153 4103
+ 4146 4154
* 1202 332
* 1212 334
+ 4156 4157
* 1219 327
* 1225 329
+ 4159 4160
+ 4158 4161
+ 4162 4111
* 1067 10
* 1064 7
+ 4164 4165
* 1076 0
* 1072 3
+ 4167 4168
+ 4166 4169
+ 4170 4118
+ 4163 4171
* 343 4094
* 341 4101
+ 4173 4174
* 348 4080
* 346 4086
+ 4176 4177
+ 4175 4178
+ 4179 4126
+ 4172 4180
= 4155 4181
imp 4182 46
imp 4129 4183
imp 4184 46
imp 4185 46
imp 4060 4186
imp 4187 46
imp 4188 46
imp 3519 4189
imp 4190 46
imp 4191 46
imp 4023 4192
imp 4193 46
imp 4194 46
imp 4001 4195
imp 4196 46
imp 4197 46
imp 3991 4198
imp 4199 46
imp 4200 46
imp 61 4201
imp 4202 46
imp 4203 46
imp 601 4204
imp 4205 46
imp 4206 46
imp 3978 4207
imp 4208 46
imp 4209 46
imp 3965 4210
imp 4211 46
imp 4212 46
imp 3944 4213
imp 4214 46
imp 4215 46
imp 3881 4216
imp 4217 46
imp 4218 46
imp 3838 4219
imp 4220 46
imp 4221 46
imp 3787 4222
imp 4223 46
imp 4224 46
all 4225
imp 4226 46
imp 4227 46
all 4228
imp 4229 46
imp 4230 46
all 4231
imp 4232 46
imp 4233 46
all 4234
imp 4235 46
imp 4236 46
all 4237
imp 4238 46
imp 4239 46
all 4240
imp 4241 46
imp 4242 46
all 4243
imp 4244 46
imp 4245 46
all 4246
imp 4247 46
imp 4248 46
all 4249
imp 4250 46
imp 4251 46
all 4252
imp 4253 46
imp 4254 46
all 4255
imp 4256 46
imp 4257 46
all 4258
imp 4259 46
imp 4260 46
all 4261
imp 4262 46
imp 4263 46
all 4264
imp 4265 46
imp 4266 46
all 4267
imp 4268 46
imp 4269 46
all 4270
imp 4271 46
imp 4272 46
all 4273
imp 4274 46
imp 4275 46
all 4276
imp 4277 46
imp 4278 46
all 4279
imp 4280 46
imp 4281 46
all 4282
imp 4283 46
imp 4284 46
all 4285
imp 4286 46
imp 4287 46
all 4288
imp 4289 46
imp 4290 46
all 4291
imp 4292 46
imp 4293 46
all 4294
imp 4295 46
imp 4296 46
all 4297
imp 4298 46
imp 4299 46
all 4300
imp 4301 46
imp 4302 46
all 4303
imp 4304 46
imp 4305 46
all 4306
imp 4307 46
imp 4308 46
all 4309
imp 4310 46
imp 4311 46
all 4312
imp 4313 46
imp 4314 46
all 4315
imp 4316 46
imp 4317 46
all 4318
imp 4319 46
imp 4320 46
all 4321
imp 4322 46
imp 4323 46
all 4324
imp 4325 46
imp 4326 46
all 4327
imp 4328 46
imp 4329 46
all 4330
imp 4331 46
+ 3845 3855
v n57
+ 3854 4334
= 4333 4335
+ 3865 3876
+ 3875 3846
= 4337 4338
imp 4339 46
imp 4336 4340
imp 4341 46
+ 545 3968
+ 553 3866
= 4343 4344
+ 563 3973
+ 572 3966
= 4346 4347
imp 4348 46
imp 4345 4349
imp 4350 46
+ 14 3981
+ 23 3971
= 4352 4353
+ 34 3986
+ 43 3979
= 4355 4356
imp 4357 46
imp 4354 4358
imp 4359 46
imp 4360 4198
imp 4361 46
imp 4362 46
imp 61 4363
imp 4364 46
imp 4365 46
imp 601 4366
imp 4367 46
imp 4368 46
imp 4351 4369
imp 4370 46
imp 4371 46
imp 3965 4372
imp 4373 46
imp 4374 46
imp 3944 4375
imp 4376 46
imp 4377 46
imp 4342 4378
imp 4379 46
imp 4380 46
imp 3838 4381
imp 4382 46
imp 4383 46
imp 3787 4384
imp 4385 46
imp 4386 46
all 4387
imp 4388 46
imp 4389 46
all 4390
imp 4391 46
imp 4392 46
all 4393
imp 4394 46
imp 4395 46
all 4396
imp 4397 46
imp 4398 46
all 4399
imp 4400 46
imp 4401 46
all 4402
imp 4403 46
imp 4404 46
all 4405
imp 4406 46
imp 4407 46
all 4408
imp 4409 46
imp 4410 46
all 4411
imp 4412 46
imp 4413 46
all 4414
imp 4415 46
imp 4416 46
all 4417
imp 4418 46
imp 4419 46
all 4420
imp 4421 46
imp 4422 46
all 4423
imp 4424 46
imp 4425 46
all 4426
imp 4427 46
imp 4428 46
all 4429
imp 4430 46
imp 4431 46
all 4432
imp 4433 46
imp 4434 46
all 4435
imp 4436 46
imp 4437 46
all 4438
imp 4439 46
imp 4440 46
all 4441
imp 4442 46
imp 4443 46
all 4444
imp 4445 46
imp 4446 46
all 4447
imp 4448 46
imp 4449 46
all 4450
imp 4451 46
imp 4452 46
all 4453
imp 4454 46
imp 4455 46
all 4456
imp 4457 46
imp 4458 46
all 4459
imp 4460 46
imp 4461 46
all 4462
imp 4463 46
imp 4464 46
all 4465
imp 4466 46
imp 4467 46
all 4468
imp 4469 46
imp 4470 46
all 4471
imp 4472 46
imp 4473 46
all 4474
imp 4475 46
imp 4476 46
all 4477
imp 4478 46
imp 4479 46
all 4480
imp 4481 46
imp 4482 46
all 4483
imp 4484 46
imp 4485 46
all 4486
imp 4487 46
imp 4488 46
all 4489
imp 4490 46
imp 4491 46
all 4492
imp 4493 46
+ 3845 4334
v n58
+ 3854 4496
= 4495 4497
+ 3865 3846
+ 3875 3855
= 4499 4500
imp 4501 46
imp 4498 4502
imp 4503 46
+ 545 3866
+ 553 3876
= 4505 4506
+ 563 3966
+ 572 3968
= 4508 4509
imp 4510 46
imp 4507 4511
imp 4512 46
+ 14 3971
+ 23 3973
= 4514 4515
+ 34 3979
+ 43 3981
= 4517 4518
imp 4519 46
imp 4516 4520
imp 4521 46
imp 4522 4198
imp 4523 46
imp 4524 46
imp 61 4525
imp 4526 46
imp 4527 46
imp 601 4528
imp 4529 46
imp 4530 46
imp 4513 4531
imp 4532 46
imp 4533 46
imp 3965 4534
imp 4535 46
imp 4536 46
imp 3944 4537
imp 4538 46
imp 4539 46
imp 4504 4540
imp 4541 46
imp 4542 46
imp 3838 4543
imp 4544 46
imp 4545 46
imp 3787 4546
imp 4547 46
imp 4548 46
all 4549
imp 4550 46
imp 4551 46
all 4552
imp 4553 46
imp 4554 46
all 4555
imp 4556 46
imp 4557 46
all 4558
imp 4559 46
imp 4560 46
all 4561
imp 4562 46
imp 4563 46
all 4564
imp 4565 46
imp 4566 46
all 4567
imp 4568 46
imp 4569 46
all 4570
imp 4571 46
imp 4572 46
all 4573
imp 4574 46
imp 4575 46
all 4576
imp 4577 46
imp 4578 46
all 4579
imp 4580 46
imp 4581 46
all 4582
imp 4583 46
imp 4584 46
all 4585
imp 4586 46
imp 4587 46
all 4588
imp 4589 46
imp 4590 46
all 4591
imp 4592 46
imp 4593 46
all 4594
imp 4595 46
imp 4596 46
all 4597
imp 4598 46
imp 4599 46
all 4600
imp 4601 46
imp 4602 46
all 4603
imp 4604 46
imp 4605 46
all 4606
imp 4607 46
imp 4608 46
all 4609
imp 4610 46
imp 4611 46
all 4612
imp 4613 46
imp 4614 46
all 4615
imp 4616 46
imp 4617 46
all 4618
imp 4619 46
imp 4620 46
all 4621
imp 4622 46
imp 4623 46
all 4624
imp 4625 46
imp 4626 46
all 4627
imp 4628 46
imp 4629 46
all 4630
imp 4631 46
imp 4632 46
all 4633
imp 4634 46
imp 4635 46
all 4636
imp 4637 46
imp 4638 46
all 4639
imp 4640 46
imp 4641 46
all 4642
imp 4643 46
imp 4644 46
all 4645
imp 4646 46
imp 4647 46
all 4648
imp 4649 46
imp 4650 46
all 4651
imp 4652 46
imp 4653 46
all 4654
imp 4655 46
+ 3845 4496
v n59
+ 3854 4658
= 4657 4659
+ 3865 3855
+ 3875 4334
= 4661 4662
imp 4663 46
imp 4660 4664
imp 4665 46
+ 545 3876
+ 553 3846
= 4667 4668
+ 563 3968
+ 572 3866
= 4670 4671
imp 4672 46
imp 4669 4673
imp 4674 46
+ 14 3973
+ 23 3966
= 4676 4677
+ 34 3981
+ 43 3971
= 4679 4680
imp 4681 46
imp 4678 4682
imp 4683 46
imp 4684 4198
imp 4685 46
imp 4686 46
imp 61 4687
imp 4688 46
imp 4689 46
imp 601 4690
imp 4691 46
imp 4692 46
imp 4675 4693
imp 4694 46
imp 4695 46
imp 3965 4696
imp 4697 46
imp 4698 46
imp 3944 4699
imp 4700 46
imp 4701 46
imp 4666 4702
imp 4703 46
imp 4704 46
imp 3838 4705
imp 4706 46
imp 4707 46
imp 3787 4708
imp 4709 46
imp 4710 46
all 4711
imp 4712 46
imp 4713 46
all 4714
imp 4715 46
imp 4716 46
all 4717
imp 4718 46
imp 4719 46
all 4720
imp 4721 46
imp 4722 46
all 4723
imp 4724 46
imp 4725 46
all 4726
imp 4727 46
imp 4728 46
all 4729
imp 4730 46
imp 4731 46
all 4732
imp 4733 46
imp 4734 46
all 4735
imp 4736 46
imp 4737 46
all 4738
imp 4739 46
imp 4740 46
all 4741
imp 4742 46
imp 4743 46
all 4744
imp 4745 46
imp 4746 46
all 4747
imp 4748 46
imp 4749 46
all 4750
imp 4751 46
imp 4752 46
all 4753
imp 4754 46
imp 4755 46
all 4756
imp 4757 46
imp 4758 46
all 4759
imp 4760 46
imp 4761 46
all 4762
imp 4763 46
imp 4764 46
all 4765
imp 4766 46
imp 4767 46
all 4768
imp 4769 46
imp 4770 46
all 4771
imp 4772 46
imp 4773 46
all 4774
imp 4775 46
imp 4776 46
all 4777
imp 4778 46
imp 4779 46
all 4780
imp 4781 46
imp 4782 46
all 4783
imp 4784 46
imp 4785 46
all 4786
imp 4787 46
imp 4788 46
all 4789
imp 4790 46
imp 4791 46
all 4792
imp 4793 46
imp 4794 46
all 4795
imp 4796 46
imp 4797 46
all 4798
imp 4799 46
imp 4800 46
all 4801
imp 4802 46
imp 4803 46
all 4804
imp 4805 46
imp 4806 46
all 4807
imp 4808 46
imp 4809 46
all 4810
imp 4811 46
imp 4812 46
all 4813
imp 4814 46
imp 4815 46
all 4816
imp 4817 46
+ 3845 4658
v n60
+ 3854 4820
= 4819 4821
+ 3865 4334
+ 3875 4496
= 4823 4824
imp 4825 46
imp 4822 4826
imp 4827 46
+ 545 3846
+ 553 3855
= 4829 4830
+ 563 3866
+ 572 3876
= 4832 4833
imp 4834 46
imp 4831 4835
imp 4836 46
+ 14 3966
+ 23 3968
= 4838 4839
+ 34 3971
+ 43 3973
= 4841 4842
imp 4843 46
imp 4840 4844
imp 4845 46
imp 4846 4198
imp 4847 46
imp 4848 46
imp 61 4849
imp 4850 46
imp 4851 46
imp 601 4852
imp 4853 46
imp 4854 46
imp 4837 4855
imp 4856 46
imp 4857 46
imp 3965 4858
imp 4859 46
imp 4860 46
imp 3944 4861
imp 4862 46
imp 4863 46
imp 4828 4864
imp 4865 46
imp 4866 46
imp 3838 4867
imp 4868 46
imp 4869 46
imp 3787 4870
imp 4871 46
imp 4872 46
all 4873
imp 4874 46
imp 4875 46
all 4876
imp 4877 46
imp 4878 46
all 4879
imp 4880 46
imp 4881 46
all 4882
imp 4883 46
imp 4884 46
all 4885
imp 4886 46
imp 4887 46
all 4888
imp 4889 46
imp 4890 46
all 4891
imp 4892 46
imp 4893 46
all 4894
imp 4895 46
imp 4896 46
all 4897
imp 4898 46
imp 4899 46
all 4900
imp 4901 46
imp 4902 46
all 4903
imp 4904 46
imp 4905 46
all 4906
imp 4907 46
imp 4908 46
all 4909
imp 4910 46
imp 4911 46
all 4912
imp 4913 46
imp 4914 46
all 4915
imp 4916 46
imp 4917 46
all 4918
imp 4919 46
imp 4920 46
all 4921
imp 4922 46
imp 4923 46
all 4924
imp 4925 46
imp 4926 46
all 4927
imp 4928 46
imp 4929 46
all 4930
imp 4931 46
imp 4932 46
all 4933
imp 4934 46
imp 4935 46
all 4936
imp 4937 46
imp 4938 46
all 4939
imp 4940 46
imp 4941 46
all 4942
imp 4943 46
imp 4944 46
all 4945
imp 4946 46
imp 4947 46
all 4948
imp 4949 46
imp 4950 46
all 4951
imp 4952 46
imp 4953 46
all 4954
imp 4955 46
imp 4956 46
all 4957
imp 4958 46
imp 4959 46
all 4960
imp 4961 46
imp 4962 46
all 4963
imp 4964 46
imp 4965 46
all 4966
imp 4967 46
imp 4968 46
all 4969
imp 4970 46
imp 4971 46
all 4972
imp 4973 46
imp 4974 46
all 4975
imp 4976 46
imp 4977 46
all 4978
imp 4979 46
+ 3845 4820
v n61
+ 3854 4982
= 4981 4983
+ 3865 4496
+ 3875 4658
= 4985 4986
imp 4987 46
imp 4984 4988
imp 4989 46
+ 545 3855
+ 553 4334
= 4991 4992
+ 563 3876
+ 572 3846
= 4994 4995
imp 4996 46
imp 4993 4997
imp 4998 46
+ 14 3968
+ 23 3866
= 5000 5001
+ 34 3973
+ 43 3966
= 5003 5004
imp 5005 46
imp 5002 5006
imp 5007 46
imp 5008 4198
imp 5009 46
imp 5010 46
imp 61 5011
imp 5012 46
imp 5013 46
imp 601 5014
imp 5015 46
imp 5016 46
imp 4999 5017
imp 5018 46
imp 5019 46
imp 3965 5020
imp 5021 46
imp 5022 46
imp 3944 5023
imp 5024 46
imp 5025 46
imp 4990 5026
imp 5027 46
imp 5028 46
imp 3838 5029
imp 5030 46
imp 5031 46
imp 3787 5032
imp 5033 46
imp 5034 46
all 5035
imp 5036 46
imp 5037 46
all 5038
imp 5039 46
imp 5040 46
all 5041
imp 5042 46
imp 5043 46
all 5044
imp 5045 46
imp 5046 46
all 5047
imp 5048 46
imp 5049 46
all 5050
imp 5051 46
imp 5052 46
all 5053
imp 5054 46
imp 5055 46
all 5056
imp 5057 46
imp 5058 46
all 5059
imp 5060 46
imp 5061 46
all 5062
imp 5063 46
imp 5064 46
all 5065
imp 5066 46
imp 5067 46
all 5068
imp 5069 46
imp 5070 46
all 5071
imp 5072 46
imp 5073 46
all 5074
imp 5075 46
imp 5076 46
all 5077
imp 5078 46
imp 5079 46
all 5080
imp 5081 46
imp 5082 46
all 5083
imp 5084 46
imp 5085 46
all 5086
imp 5087 46
imp 5088 46
all 5089
imp 5090 46
imp 5091 46
all 5092
imp 5093 46
imp 5094 46
all 5095
imp 5096 46
imp 5097 46
all 5098
imp 5099 46
imp 5100 46
all 5101
imp 5102 46
imp 5103 46
all 5104
imp 5105 46
imp 5106 46
all 5107
imp 5108 46
imp 5109 46
all 5110
imp 5111 46
imp 5112 46
all 5113
imp 5114 46
imp 5115 46
all 5116
imp 5117 46
imp 5118 46
all 5119
imp 5120 46
imp 5121 46
all 5122
imp 5123 46
imp 5124 46
all 5125
imp 5126 46
imp 5127 46
all 5128
imp 5129 46
imp 5130 46
all 5131
imp 5132 46
imp 5133 46
all 5134
imp 5135 46
imp 5136 46
all 5137
imp 5138 46
imp 5139 46
all 5140
imp 5141 46
+ 3845 4982
v n62
+ 3854 5144
= 5143 5145
+ 3865 4658
+ 3875 4820
= 5147 5148
imp 5149 46
imp 5146 5150
imp 5151 46
+ 545 4334
+ 553 4496
= 5153 5154
+ 563 3846
+ 572 3855
= 5156 5157
imp 5158 46
imp 5155 5159
imp 5160 46
+ 14 3866
+ 23 3876
= 5162 5163
+ 34 3966
+ 43 3968
= 5165 5166
imp 5167 46
imp 5164 5168
imp 5169 46
imp 5170 4198
imp 5171 46
imp 5172 46
imp 61 5173
imp 5174 46
imp 5175 46
imp 601 5176
imp 5177 46
imp 5178 46
imp 5161 5179
imp 5180 46
imp 5181 46
imp 3965 5182
imp 5183 46
imp 5184 46
imp 3944 5185
imp 5186 46
imp 5187 46
imp 5152 5188
imp 5189 46
imp 5190 46
imp 3838 5191
imp 5192 46
imp 5193 46
imp 3787 5194
imp 5195 46
imp 5196 46
all 5197
imp 5198 46
imp 5199 46
all 5200
imp 5201 46
imp 5202 46
all 5203
imp 5204 46
imp 5205 46
all 5206
imp 5207 46
imp 5208 46
all 5209
imp 5210 46
imp 5211 46
all 5212
imp 5213 46
imp 5214 46
all 5215
imp 5216 46
imp 5217 46
all 5218
imp 5219 46
imp 5220 46
all 5221
imp 5222 46
imp 5223 46
all 5224
imp 5225 46
imp 5226 46
all 5227
imp 5228 46
imp 5229 46
all 5230
imp 5231 46
imp 5232 46
all 5233
imp 5234 46
imp 5235 46
all 5236
imp 5237 46
imp 5238 46
all 5239
imp 5240 46
imp 5241 46
all 5242
imp 5243 46
imp 5244 46
all 5245
imp 5246 46
imp 5247 46
all 5248
imp 5249 46
imp 5250 46
all 5251
imp 5252 46
imp 5253 46
all 5254
imp 5255 46
imp 5256 46
all 5257
imp 5258 46
imp 5259 46
all 5260
imp 5261 46
imp 5262 46
all 5263
imp 5264 46
imp 5265 46
all 5266
imp 5267 46
imp 5268 46
all 5269
imp 5270 46
imp 5271 46
all 5272
imp 5273 46
imp 5274 46
all 5275
imp 5276 46
imp 5277 46
all 5278
imp 5279 46
imp 5280 46
all 5281
imp 5282 46
imp 5283 46
all 5284
imp 5285 46
imp 5286 46
all 5287
imp 5288 46
imp 5289 46
all 5290
imp 5291 46
imp 5292 46
all 5293
imp 5294 46
imp 5295 46
all 5296
imp 5297 46
imp 5298 46
all 5299
imp 5300 46
imp 5301 46
all 5302
imp 5303 46
+ 3845 5144
v n63
+ 3854 5306
= 5305 5307
+ 3865 4820
+ 3875 4982
= 5309 5310
imp 5311 46
imp 5308 5312
imp 5313 46
+ 545 4496
+ 553 4658
= 5315 5316
+ 563 3855
+ 572 4334
= 5318 5319
imp 5320 46
imp 5317 5321
imp 5322 46
+ 14 3876
+ 23 3846
= 5324 5325
+ 34 3968
+ 43 3866
= 5327 5328
imp 5329 46
imp 5326 5330
imp 5331 46
imp 5332 4198
imp 5333 46
imp 5334 46
imp 61 5335
imp 5336 46
imp 5337 46
imp 601 5338
imp 5339 46
imp 5340 46
imp 5323 5341
imp 5342 46
imp 5343 46
imp 3965 5344
imp 5345 46
imp 5346 46
imp 3944 5347
imp 5348 46
imp 5349 46
imp 5314 5350
imp 5351 46
imp 5352 46
imp 3838 5353
imp 5354 46
imp 5355 46
imp 3787 5356
imp 5357 46
imp 5358 46
all 5359
imp 5360 46
imp 5361 46
all 5362
imp 5363 46
imp 5364 46
all 5365
imp 5366 46
imp 5367 46
all 5368
imp 5369 46
imp 5370 46
all 5371
imp 5372 46
imp 5373 46
all 5374
imp 5375 46
imp 5376 46
all 5377
imp 5378 46
imp 5379 46
all 5380
imp 5381 46
imp 5382 46
all 5383
imp 5384 46
imp 5385 46
all 5386
imp 5387 46
imp 5388 46
all 5389
imp 5390 46
imp 5391 46
all 5392
imp 5393 46
imp 5394 46
all 5395
imp 5396 46
imp 5397 46
all 5398
imp 5399 46
imp 5400 46
all 5401
imp 5402 46
imp 5403 46
all 5404
imp 5405 46
imp 5406 46
all 5407
imp 5408 46
imp 5409 46
all 5410
imp 5411 46
imp 5412 46
all 5413
imp 5414 46
imp 5415 46
all 5416
imp 5417 46
imp 5418 46
all 5419
imp 5420 46
imp 5421 46
all 5422
imp 5423 46
imp 5424 46
all 5425
imp 5426 46
imp 5427 46
all 5428
imp 5429 46
imp 5430 46
all 5431
imp 5432 46
imp 5433 46
all 5434
imp 5435 46
imp 5436 46
all 5437
imp 5438 46
imp 5439 46
all 5440
imp 5441 46
imp 5442 46
all 5443
imp 5444 46
imp 5445 46
all 5446
imp 5447 46
imp 5448 46
all 5449
imp 5450 46
imp 5451 46
all 5452
imp 5453 46
imp 5454 46
all 5455
imp 5456 46
imp 5457 46
all 5458
imp 5459 46
imp 5460 46
all 5461
imp 5462 46
imp 5463 46
all 5464
imp 5465 46
+ 3845 5306
v n64
+ 3854 5468
= 5467 5469
+ 3865 4982
+ 3875 5144
= 5471 5472
imp 5473 46
imp 5470 5474
imp 5475 46
+ 545 4658
+ 553 4820
= 5477 5478
+ 563 4334
+ 572 4496
= 5480 5481
imp 5482 46
imp 5479 5483
imp 5484 46
+ 14 3846
+ 23 3855
= 5486 5487
+ 34 3866
+ 43 3876
= 5489 5490
imp 5491 46
imp 5488 5492
imp 5493 46
imp 5494 4198
imp 5495 46
imp 5496 46
imp 61 5497
imp 5498 46
imp 5499 46
imp 601 5500
imp 5501 46
imp 5502 46
imp 5485 5503
imp 5504 46
imp 5505 46
imp 3965 5506
imp 5507 46
imp 5508 46
imp 3944 5509
imp 5510 46
imp 5511 46
imp 5476 5512
imp 5513 46
imp 5514 46
imp 3838 5515
imp 5516 46
imp 5517 46
imp 3787 5518
imp 5519 46
imp 5520 46
all 5521
imp 5522 46
imp 5523 46
all 5524
imp 5525 46
imp 5526 46
all 5527
imp 5528 46
imp 5529 46
all 5530
imp 5531 46
imp 5532 46
all 5533
imp 5534 46
imp 5535 46
all 5536
imp 5537 46
imp 5538 46
all 5539
imp 5540 46
imp 5541 46
all 5542
imp 5543 46
imp 5544 46
all 5545
imp 5546 46
imp 5547 46
all 5548
imp 5549 46
imp 5550 46
all 5551
imp 5552 46
imp 5553 46
all 5554
imp 5555 46
imp 5556 46
all 5557
imp 5558 46
imp 5559 46
all 5560
imp 5561 46
imp 5562 46
all 5563
imp 5564 46
imp 5565 46
all 5566
imp 5567 46
imp 5568 46
all 5569
imp 5570 46
imp 5571 46
all 5572
imp 5573 46
imp 5574 46
all 5575
imp 5576 46
imp 5577 46
all 5578
imp 5579 46
imp 5580 46
all 5581
imp 5582 46
imp 5583 46
all 5584
imp 5585 46
imp 5586 46
all 5587
imp 5588 46
imp 5589 46
all 5590
imp 5591 46
imp 5592 46
all 5593
imp 5594 46
imp 5595 46
all 5596
imp 5597 46
imp 5598 46
all 5599
imp 5600 46
imp 5601 46
all 5602
imp 5603 46
imp 5604 46
all 5605
imp 5606 46
imp 5607 46
all 5608
imp 5609 46
imp 5610 46
all 5611
imp 5612 46
imp 5613 46
all 5614
imp 5615 46
imp 5616 46
all 5617
imp 5618 46
imp 5619 46
all 5620
imp 5621 46
imp 5622 46
all 5623
imp 5624 46
imp 5625 46
all 5626
imp 5627 46
+ 3845 5468
v n65
+ 3854 5630
= 5629 5631
+ 3865 5144
+ 3875 5306
= 5633 5634
imp 5635 46
imp 5632 5636
imp 5637 46
+ 545 4820
+ 553 4982
= 5639 5640
+ 563 4496
+ 572 4658
= 5642 5643
imp 5644 46
imp 5641 5645
imp 5646 46
+ 14 3855
+ 23 4334
= 5648 5649
+ 34 3876
+ 43 3846
= 5651 5652
imp 5653 46
imp 5650 5654
imp 5655 46
imp 5656 4198
imp 5657 46
imp 5658 46
imp 61 5659
imp 5660 46
imp 5661 46
imp 601 5662
imp 5663 46
imp 5664 46
imp 5647 5665
imp 5666 46
imp 5667 46
imp 3965 5668
imp 5669 46
imp 5670 46
imp 3944 5671
imp 5672 46
imp 5673 46
imp 5638 5674
imp 5675 46
imp 5676 46
imp 3838 5677
imp 5678 46
imp 5679 46
imp 3787 5680
imp 5681 46
imp 5682 46
all 5683
imp 5684 46
imp 5685 46
all 5686
imp 5687 46
imp 5688 46
all 5689
imp 5690 46
imp 5691 46
all 5692
imp 5693 46
imp 5694 46
all 5695
imp 5696 46
imp 5697 46
all 5698
imp 5699 46
imp 5700 46
all 5701
imp 5702 46
imp 5703 46
all 5704
imp 5705 46
imp 5706 46
all 5707
imp 5708 46
imp 5709 46
all 5710
imp 5711 46
imp 5712 46
all 5713
imp 5714 46
imp 5715 46
all 5716
imp 5717 46
imp 5718 46
all 5719
imp 5720 46
imp 5721 46
all 5722
imp 5723 46
imp 5724 46
all 5725
imp 5726 46
imp 5727 46
all 5728
imp 5729 46
imp 5730 46
all 5731
imp 5732 46
imp 5733 46
all 5734
imp 5735 46
imp 5736 46
all 5737
imp 5738 46
imp 5739 46
all 5740
imp 5741 46
imp 5742 46
all 5743
imp 5744 46
imp 5745 46
all 5746
imp 5747 46
imp 5748 46
all 5749
imp 5750 46
imp 5751 46
all 5752
imp 5753 46
imp 5754 46
all 5755
imp 5756 46
imp 5757 46
all 5758
imp 5759 46
imp 5760 46
all 5761
imp 5762 46
imp 5763 46
all 5764
imp 5765 46
imp 5766 46
all 5767
imp 5768 46
imp 5769 46
all 5770
imp 5771 46
imp 5772 46
all 5773
imp 5774 46
imp 5775 46
all 5776
imp 5777 46
imp 5778 46
all 5779
imp 5780 46
imp 5781 46
all 5782
imp 5783 46
imp 5784 46
all 5785
imp 5786 46
imp 5787 46
all 5788
imp 5789 46
+ 3845 5630
v n66
+ 3854 5792
= 5791 5793
+ 3865 5306
+ 3875 5468
= 5795 5796
imp 5797 46
imp 5794 5798
imp 5799 46
+ 545 4982
+ 553 5144
= 5801 5802
+ 563 4658
+ 572 4820
= 5804 5805
imp 5806 46
imp 5803 5807
imp 5808 46
+ 14 4334
+ 23 4496
= 5810 5811
+ 34 3846
+ 43 3855
= 5813 5814
imp 5815 46
imp 5812 5816
imp 5817 46
imp 5818 4198
imp 5819 46
imp 5820 46
imp 61 5821
imp 5822 46
imp 5823 46
imp 601 5824
imp 5825 46
imp 5826 46
imp 5809 5827
imp 5828 46
imp 5829 46
imp 3965 5830
imp 5831 46
imp 5832 46
imp 3944 5833
imp 5834 46
imp 5835 46
imp 5800 5836
imp 5837 46
imp 5838 46
imp 3838 5839
imp 5840 46
imp 5841 46
imp 3787 5842
imp 5843 46
imp 5844 46
all 5845
imp 5846 46
imp 5847 46
all 5848
imp 5849 46
imp 5850 46
all 5851
imp 5852 46
imp 5853 46
all 5854
imp 5855 46
imp 5856 46
all 5857
imp 5858 46
imp 5859 46
all 5860
imp 5861 46
imp 5862 46
all 5863
imp 5864 46
imp 5865 46
all 5866
imp 5867 46
imp 5868 46
all 5869
imp 5870 46
imp 5871 46
all 5872
imp 5873 46
imp 5874 46
all 5875
imp 5876 46
imp 5877 46
all 5878
imp 5879 46
imp 5880 46
all 5881
imp 5882 46
imp 5883 46
all 5884
imp 5885 46
imp 5886 46
all 5887
imp 5888 46
imp 5889 46
all 5890
imp 5891 46
imp 5892 46
all 5893
imp 5894 46
imp 5895 46
all 5896
imp 5897 46
imp 5898 46
all 5899
imp 5900 46
imp 5901 46
all 5902
imp 5903 46
imp 5904 46
all 5905
imp 5906 46
imp 5907 46
all 5908
imp 5909 46
imp 5910 46
all 5911
imp 5912 46
imp 5913 46
all 5914
imp 5915 46
imp 5916 46
all 5917
imp 5918 46
imp 5919 46
all 5920
imp 5921 46
imp 5922 46
all 5923
imp 5924 46
imp 5925 46
all 5926
imp 5927 46
imp 5928 46
all 5929
imp 5930 46
imp 5931 46
all 5932
imp 5933 46
imp 5934 46
all 5935
imp 5936 46
imp 5937 46
all 5938
imp 5939 46
imp 5940 46
all 5941
imp 5942 46
imp 5943 46
all 5944
imp 5945 46
imp 5946 46
all 5947
imp 5948 46
imp 5949 46
all 5950
imp 5951 46
+ 3845 5792
v n67
+ 3854 5954
= 5953 5955
+ 3865 5468
+ 3875 5630
= 5957 5958
imp 5959 46
imp 5956 5960
imp 5961 46
+ 545 5144
+ 553 5306
= 5963 5964
+ 563 4820
+ 572 4982
= 5966 5967
imp 5968 46
imp 5965 5969
imp 5970 46
+ 14 4496
+ 23 4658
= 5972 5973
+ 34 3855
+ 43 4334
= 5975 5976
imp 5977 46
imp 5974 5978
imp 5979 46
imp 5980 4198
imp 5981 46
imp 5982 46
imp 61 5983
imp 5984 46
imp 5985 46
imp 601 5986
imp 5987 46
imp 5988 46
imp 5971 5989
imp 5990 46
imp 5991 46
imp 3965 5992
imp 5993 46
imp 5994 46
imp 3944 5995
imp 5996 46
imp 5997 46
imp 5962 5998
imp 5999 46
imp 6000 46
imp 3838 6001
imp 6002 46
imp 6003 46
imp 3787 6004
imp 6005 46
imp 6006 46
all 6007
imp 6008 46
imp 6009 46
all 6010
imp 6011 46
imp 6012 46
all 6013
imp 6014 46
imp 6015 46
all 6016
imp 6017 46
imp 6018 46
all 6019
imp 6020 46
imp 6021 46
all 6022
imp 6023 46
imp 6024 46
all 6025
imp 6026 46
imp 6027 46
all 6028
imp 6029 46
imp 6030 46
all 6031
imp 6032 46
imp 6033 46
all 6034
imp 6035 46
imp 6036 46
all 6037
imp 6038 46
imp 6039 46
all 6040
imp 6041 46
imp 6042 46
all 6043
imp 6044 46
imp 6045 46
all 6046
imp 6047 46
imp 6048 46
all 6049
imp 6050 46
imp 6051 46
all 6052
imp 6053 46
imp 6054 46
all 6055
imp 6056 46
imp 6057 46
all 6058
imp 6059 46
imp 6060 46
all 6061
imp 6062 46
imp 6063 46
all 6064
imp 6065 46
imp 6066 46
all 6067
imp 6068 46
imp 6069 46
all 6070
imp 6071 46
imp 6072 46
all 6073
imp 6074 46
imp 6075 46
all 6076
imp 6077 46
imp 6078 46
all 6079
imp 6080 46
imp 6081 46
all 6082
imp 6083 46
imp 6084 46
all 6085
imp 6086 46
imp 6087 46
all 6088
imp 6089 46
imp 6090 46
all 6091
imp 6092 46
imp 6093 46
all 6094
imp 6095 46
imp 6096 46
all 6097
imp 6098 46
imp 6099 46
all 6100
imp 6101 46
imp 6102 46
all 6103
imp 6104 46
imp 6105 46
all 6106
imp 6107 46
imp 6108 46
all 6109
imp 6110 46
imp 6111 46
all 6112
imp 6113 46
+ 14 3693
+ 23 3691
= 6115 6116
+ 34 3696
+ 43 3697
= 6118 6119
imp 6120 46
imp 6117 6121
imp 6122 46
imp 6123 46
imp 61 6124
imp 6125 46
imp 6126 46
imp 601 6127
imp 6128 46
imp 6129 46
all 6130
imp 6131 46
imp 6132 46
all 6133
imp 6134 46
imp 6135 46
all 6136
imp 6137 46
imp 6138 46
all 6139
imp 6140 46
imp 6141 46
all 6142
imp 6143 46
imp 6144 46
all 6145
imp 6146 46
imp 6147 46
all 6148
imp 6149 46
imp 6150 46
all 6151
imp 6152 46
imp 6153 46
all 6154
imp 6155 46
imp 6156 46
all 6157
imp 6158 46
imp 6159 46
all 6160
imp 6161 46
imp 6162 46
all 6163
+ 3845 5954
v n68
+ 3854 6166
= 6165 6167
+ 3865 5630
+ 3875 5792
= 6169 6170
imp 6171 46
imp 6168 6172
imp 6173 46
+ 545 5306
+ 553 5468
= 6175 6176
+ 563 4982
+ 572 5144
= 6178 6179
imp 6180 46
imp 6177 6181
imp 6182 46
+ 14 4658
+ 23 4820
= 6184 6185
+ 34 4334
+ 43 4496
= 6187 6188
imp 6189 46
imp 6186 6190
imp 6191 46
imp 6192 4198
imp 6193 46
imp 6194 46
imp 61 6195
imp 6196 46
imp 6197 46
imp 601 6198
imp 6199 46
imp 6200 46
imp 6183 6201
imp 6202 46
imp 6203 46
imp 3965 6204
imp 6205 46
imp 6206 46
imp 3944 6207
imp 6208 46
imp 6209 46
imp 6174 6210
imp 6211 46
imp 6212 46
imp 3838 6213
imp 6214 46
imp 6215 46
imp 3787 6216
imp 6217 46
imp 6218 46
all 6219
imp 6220 46
imp 6221 46
all 6222
imp 6223 46
imp 6224 46
all 6225
imp 6226 46
imp 6227 46
all 6228
imp 6229 46
imp 6230 46
all 6231
imp 6232 46
imp 6233 46
all 6234
imp 6235 46
imp 6236 46
all 6237
imp 6238 46
imp 6239 46
all 6240
imp 6241 46
imp 6242 46
all 6243
imp 6244 46
imp 6245 46
all 6246
imp 6247 46
imp 6248 46
all 6249
imp 6250 46
imp 6251 46
all 6252
imp 6253 46
imp 6254 46
all 6255
imp 6256 46
imp 6257 46
all 6258
imp 6259 46
imp 6260 46
all 6261
imp 6262 46
imp 6263 46
all 6264
imp 6265 46
imp 6266 46
all 6267
imp 6268 46
imp 6269 46
all 6270
imp 6271 46
imp 6272 46
all 6273
imp 6274 46
imp 6275 46
all 6276
imp 6277 46
imp 6278 46
all 6279
imp 6280 46
imp 6281 46
all 6282
imp 6283 46
imp 6284 46
all 6285
imp 6286 46
imp 6287 46
all 6288
imp 6289 46
imp 6290 46
all 6291
imp 6292 46
imp 6293 46
all 6294
imp 6295 46
imp 6296 46
all 6297
imp 6298 46
imp 6299 46
all 6300
imp 6301 46
imp 6302 46
all 6303
imp 6304 46
imp 6305 46
all 6306
imp 6307 46
imp 6308 46
all 6309
imp 6310 46
imp 6311 46
all 6312
imp 6313 46
imp 6314 46
all 6315
imp 6316 46
imp 6317 46
all 6318
imp 6319 46
imp 6320 46
all 6321
imp 6322 46
imp 6323 46
all 6324
imp 6325 46
+ 3845 6166
v n69
+ 3854 6328
= 6327 6329
+ 3865 5792
+ 3875 5954
= 6331 6332
imp 6333 46
imp 6330 6334
imp 6335 46
+ 545 5468
+ 553 5630
= 6337 6338
+ 563 5144
+ 572 5306
= 6340 6341
imp 6342 46
imp 6339 6343
imp 6344 46
+ 14 4820
+ 23 4982
= 6346 6347
+ 34 4496
+ 43 4658
= 6349 6350
imp 6351 46
imp 6348 6352
imp 6353 46
imp 6354 4198
imp 6355 46
imp 6356 46
imp 61 6357
imp 6358 46
imp 6359 46
imp 601 6360
imp 6361 46
imp 6362 46
imp 6345 6363
imp 6364 46
imp 6365 46
imp 3965 6366
imp 6367 46
imp 6368 46
imp 3944 6369
imp 6370 46
imp 6371 46
imp 6336 6372
imp 6373 46
imp 6374 46
imp 3838 6375
imp 6376 46
imp 6377 46
imp 3787 6378
imp 6379 46
imp 6380 46
all 6381
imp 6382 46
imp 6383 46
all 6384
imp 6385 46
imp 6386 46
all 6387
imp 6388 46
imp 6389 46
all 6390
imp 6391 46
imp 6392 46
all 6393
imp 6394 46
imp 6395 46
all 6396
imp 6397 46
imp 6398 46
all 6399
imp 6400 46
imp 6401 46
all 6402
imp 6403 46
imp 6404 46
all 6405
imp 6406 46
imp 6407 46
all 6408
imp 6409 46
imp 6410 46
all 6411
imp 6412 46
imp 6413 46
all 6414
imp 6415 46
imp 6416 46
all 6417
imp 6418 46
imp 6419 46
all 6420
imp 6421 46
imp 6422 46
all 6423
imp 6424 46
imp 6425 46
all 6426
imp 6427 46
imp 6428 46
all 6429
imp 6430 46
imp 6431 46
all 6432
imp 6433 46
imp 6434 46
all 6435
imp 6436 46
imp 6437 46
all 6438
imp 6439 46
imp 6440 46
all 6441
imp 6442 46
imp 6443 46
all 6444
imp 6445 46
imp 6446 46
all 6447
imp 6448 46
imp 6449 46
all 6450
imp 6451 46
imp 6452 46
all 6453
imp 6454 46
imp 6455 46
all 6456
imp 6457 46
imp 6458 46
all 6459
imp 6460 46
imp 6461 46
all 6462
imp 6463 46
imp 6464 46
all 6465
imp 6466 46
imp 6467 46
all 6468
imp 6469 46
imp 6470 46
all 6471
imp 6472 46
imp 6473 46
all 6474
imp 6475 46
imp 6476 46
all 6477
imp 6478 46
imp 6479 46
all 6480
imp 6481 46
imp 6482 46
all 6483
imp 6484 46
imp 6485 46
all 6486
imp 6487 46
+ 3845 6328
v n70
+ 3854 6490
= 6489 6491
+ 3865 5954
+ 3875 6166
= 6493 6494
imp 6495 46
imp 6492 6496
imp 6497 46
+ 545 5630
+ 553 5792
= 6499 6500
+ 563 5306
+ 572 5468
= 6502 6503
imp 6504 46
imp 6501 6505
imp 6506 46
+ 14 4982
+ 23 5144
= 6508 6509
+ 34 4658
+ 43 4820
= 6511 6512
imp 6513 46
imp 6510 6514
imp 6515 46
imp 6516 4198
imp 6517 46
imp 6518 46
imp 61 6519
imp 6520 46
imp 6521 46
imp 601 6522
imp 6523 46
imp 6524 46
imp 6507 6525
imp 6526 46
imp 6527 46
imp 3965 6528
imp 6529 46
imp 6530 46
imp 3944 6531
imp 6532 46
imp 6533 46
imp 6498 6534
imp 6535 46
imp 6536 46
imp 3838 6537
imp 6538 46
imp 6539 46
imp 3787 6540
imp 6541 46
imp 6542 46
all 6543
imp 6544 46
imp 6545 46
all 6546
imp 6547 46
imp 6548 46
all 6549
imp 6550 46
imp 6551 46
all 6552
imp 6553 46
imp 6554 46
all 6555
imp 6556 46
imp 6557 46
all 6558
imp 6559 46
imp 6560 46
all 6561
imp 6562 46
imp 6563 46
all 6564
imp 6565 46
imp 6566 46
all 6567
imp 6568 46
imp 6569 46
all 6570
imp 6571 46
imp 6572 46
all 6573
imp 6574 46
imp 6575 46
all 6576
imp 6577 46
imp 6578 46
all 6579
imp 6580 46
imp 6581 46
all 6582
imp 6583 46
imp 6584 46
all 6585
imp 6586 46
imp 6587 46
all 6588
imp 6589 46
imp 6590 46
all 6591
imp 6592 46
imp 6593 46
all 6594
imp 6595 46
imp 6596 46
all 6597
imp 6598 46
imp 6599 46
all 6600
imp 6601 46
imp 6602 46
all 6603
imp 6604 46
imp 6605 46
all 6606
imp 6607 46
imp 6608 46
all 6609
imp 6610 46
imp 6611 46
all 6612
imp 6613 46
imp 6614 46
all 6615
imp 6616 46
imp 6617 46
all 6618
imp 6619 46
imp 6620 46
all 6621
imp 6622 46
imp 6623 46
all 6624
imp 6625 46
imp 6626 46
all 6627
imp 6628 46
imp 6629 46
all 6630
imp 6631 46
imp 6632 46
all 6633
imp 6634 46
imp 6635 46
all 6636
imp 6637 46
imp 6638 46
all 6639
imp 6640 46
imp 6641 46
all 6642
imp 6643 46
imp 6644 46
all 6645
imp 6646 46
imp 6647 46
all 6648
imp 6649 46
+ 3845 6490
v n71
+ 3854 6652
= 6651 6653
+ 3865 6166
+ 3875 6328
= 6655 6656
imp 6657 46
imp 6654 6658
imp 6659 46
+ 545 5792
+ 553 5954
= 6661 6662
+ 563 5468
+ 572 5630
= 6664 6665
imp 6666 46
imp 6663 6667
imp 6668 46
+ 14 5144
+ 23 5306
= 6670 6671
+ 34 4820
+ 43 4982
= 6673 6674
imp 6675 46
imp 6672 6676
imp 6677 46
imp 6678 4198
imp 6679 46
imp 6680 46
imp 61 6681
imp 6682 46
imp 6683 46
imp 601 6684
imp 6685 46
imp 6686 46
imp 6669 6687
imp 6688 46
imp 6689 46
imp 3965 6690
imp 6691 46
imp 6692 46
imp 3944 6693
imp 6694 46
imp 6695 46
imp 6660 6696
imp 6697 46
imp 6698 46
imp 3838 6699
imp 6700 46
imp 6701 46
imp 3787 6702
imp 6703 46
imp 6704 46
all 6705
imp 6706 46
imp 6707 46
all 6708
imp 6709 46
imp 6710 46
all 6711
imp 6712 46
imp 6713 46
all 6714
imp 6715 46
imp 6716 46
all 6717
imp 6718 46
imp 6719 46
all 6720
imp 6721 46
imp 6722 46
all 6723
imp 6724 46
imp 6725 46
all 6726
imp 6727 46
imp 6728 46
all 6729
imp 6730 46
imp 6731 46
all 6732
imp 6733 46
imp 6734 46
all 6735
imp 6736 46
imp 6737 46
all 6738
imp 6739 46
imp 6740 46
all 6741
imp 6742 46
imp 6743 46
all 6744
imp 6745 46
imp 6746 46
all 6747
imp 6748 46
imp 6749 46
all 6750
imp 6751 46
imp 6752 46
all 6753
imp 6754 46
imp 6755 46
all 6756
imp 6757 46
imp 6758 46
all 6759
imp 6760 46
imp 6761 46
all 6762
imp 6763 46
imp 6764 46
all 6765
imp 6766 46
imp 6767 46
all 6768
imp 6769 46
imp 6770 46
all 6771
imp 6772 46
imp 6773 46
all 6774
imp 6775 46
imp 6776 46
all 6777
imp 6778 46
imp 6779 46
all 6780
imp 6781 46
imp 6782 46
all 6783
imp 6784 46
imp 6785 46
all 6786
imp 6787 46
imp 6788 46
all 6789
imp 6790 46
imp 6791 46
all 6792
imp 6793 46
imp 6794 46
all 6795
imp 6796 46
imp 6797 46
all 6798
imp 6799 46
imp 6800 46
all 6801
imp 6802 46
imp 6803 46
all 6804
imp 6805 46
imp 6806 46
all 6807
imp 6808 46
imp 6809 46
all 6810
imp 6811 46
+ 3845 6652
v n72
+ 3854 6814
= 6813 6815
+ 3865 6328
+ 3875 6490
= 6817 6818
imp 6819 46
imp 6816 6820
imp 6821 46
+ 545 5954
+ 553 6166
= 6823 6824
+ 563 5630
+ 572 5792
= 6826 6827
imp 6828 46
imp 6825 6829
imp 6830 46
+ 14 5306
+ 23 5468
= 6832 6833
+ 34 4982
+ 43 5144
= 6835 6836
imp 6837 46
imp 6834 6838
imp 6839 46
imp 6840 4198
imp 6841 46
imp 6842 46
imp 61 6843
imp 6844 46
imp 6845 46
imp 601 6846
imp 6847 46
imp 6848 46
imp 6831 6849
imp 6850 46
imp 6851 46
imp 3965 6852
imp 6853 46
imp 6854 46
imp 3944 6855
imp 6856 46
imp 6857 46
imp 6822 6858
imp 6859 46
imp 6860 46
imp 3838 6861
imp 6862 46
imp 6863 46
imp 3787 6864
imp 6865 46
imp 6866 46
all 6867
imp 6868 46
imp 6869 46
all 6870
imp 6871 46
imp 6872 46
all 6873
imp 6874 46
imp 6875 46
all 6876
imp 6877 46
imp 6878 46
all 6879
imp 6880 46
imp 6881 46
all 6882
imp 6883 46
imp 6884 46
all 6885
imp 6886 46
imp 6887 46
all 6888
imp 6889 46
imp 6890 46
all 6891
imp 6892 46
imp 6893 46
all 6894
imp 6895 46
imp 6896 46
all 6897
imp 6898 46
imp 6899 46
all 6900
imp 6901 46
imp 6902 46
all 6903
imp 6904 46
imp 6905 46
all 6906
imp 6907 46
imp 6908 46
all 6909
imp 6910 46
imp 6911 46
all 6912
imp 6913 46
imp 6914 46
all 6915
imp 6916 46
imp 6917 46
all 6918
imp 6919 46
imp 6920 46
all 6921
imp 6922 46
imp 6923 46
all 6924
imp 6925 46
imp 6926 46
all 6927
imp 6928 46
imp 6929 46
all 6930
imp 6931 46
imp 6932 46
all 6933
imp 6934 46
imp 6935 46
all 6936
imp 6937 46
imp 6938 46
all 6939
imp 6940 46
imp 6941 46
all 6942
imp 6943 46
imp 6944 46
all 6945
imp 6946 46
imp 6947 46
all 6948
imp 6949 46
imp 6950 46
all 6951
imp 6952 46
imp 6953 46
all 6954
imp 6955 46
imp 6956 46
all 6957
imp 6958 46
imp 6959 46
all 6960
imp 6961 46
imp 6962 46
all 6963
imp 6964 46
imp 6965 46
all 6966
imp 6967 46
imp 6968 46
all 6969
imp 6970 46
imp 6971 46
all 6972
imp 6973 46
+ 3845 6814
v n73
+ 3854 6976
= 6975 6977
+ 3865 6490
+ 3875 6652
= 6979 6980
imp 6981 46
imp 6978 6982
imp 6983 46
+ 545 6166
+ 553 6328
= 6985 6986
+ 563 5792
+ 572 5954
= 6988 6989
imp 6990 46
imp 6987 6991
imp 6992 46
+ 14 5468
+ 23 5630
= 6994 6995
+ 34 5144
+ 43 5306
= 6997 6998
imp 6999 46
imp 6996 7000
imp 7001 46
imp 7002 4198
imp 7003 46
imp 7004 46
imp 61 7005
imp 7006 46
imp 7007 46
imp 601 7008
imp 7009 46
imp 7010 46
imp 6993 7011
imp 7012 46
imp 7013 46
imp 3965 7014
imp 7015 46
imp 7016 46
imp 3944 7017
imp 7018 46
imp 7019 46
imp 6984 7020
imp 7021 46
imp 7022 46
imp 3838 7023
imp 7024 46
imp 7025 46
imp 3787 7026
imp 7027 46
imp 7028 46
all 7029
imp 7030 46
imp 7031 46
all 7032
imp 7033 46
imp 7034 46
all 7035
imp 7036 46
imp 7037 46
all 7038
imp 7039 46
imp 7040 46
all 7041
imp 7042 46
imp 7043 46
all 7044
imp 7045 46
imp 7046 46
all 7047
imp 7048 46
imp 7049 46
all 7050
imp 7051 46
imp 7052 46
all 7053
imp 7054 46
imp 7055 46
all 7056
imp 7057 46
imp 7058 46
all 7059
imp 7060 46
imp 7061 46
all 7062
imp 7063 46
imp 7064 46
all 7065
imp 7066 46
imp 7067 46
all 7068
imp 7069 46
imp 7070 46
all 7071
imp 7072 46
imp 7073 46
all 7074
imp 7075 46
imp 7076 46
all 7077
imp 7078 46
imp 7079 46
all 7080
imp 7081 46
imp 7082 46
all 7083
imp 7084 46
imp 7085 46
all 7086
imp 7087 46
imp 7088 46
all 7089
imp 7090 46
imp 7091 46
all 7092
imp 7093 46
imp 7094 46
all 7095
imp 7096 46
imp 7097 46
all 7098
imp 7099 46
imp 7100 46
all 7101
imp 7102 46
imp 7103 46
all 7104
imp 7105 46
imp 7106 46
all 7107
imp 7108 46
imp 7109 46
all 7110
imp 7111 46
imp 7112 46
all 7113
imp 7114 46
imp 7115 46
all 7116
imp 7117 46
imp 7118 46
all 7119
imp 7120 46
imp 7121 46
all 7122
imp 7123 46
imp 7124 46
all 7125
imp 7126 46
imp 7127 46
all 7128
imp 7129 46
imp 7130 46
all 7131
imp 7132 46
imp 7133 46
all 7134
imp 7135 46
+ 3845 6976
v n74
+ 3854 7138
= 7137 7139
+ 3865 6652
+ 3875 6814
= 7141 7142
imp 7143 46
imp 7140 7144
imp 7145 46
+ 545 6328
+ 553 6490
= 7147 7148
+ 563 5954
+ 572 6166
= 7150 7151
imp 7152 46
imp 7149 7153
imp 7154 46
+ 14 5630
+ 23 5792
= 7156 7157
+ 34 5306
+ 43 5468
= 7159 7160
imp 7161 46
imp 7158 7162
imp 7163 46
imp 7164 4198
imp 7165 46
imp 7166 46
imp 61 7167
imp 7168 46
imp 7169 46
imp 601 7170
imp 7171 46
imp 7172 46
imp 7155 7173
imp 7174 46
imp 7175 46
imp 3965 7176
imp 7177 46
imp 7178 46
imp 3944 7179
imp 7180 46
imp 7181 46
imp 7146 7182
imp 7183 46
imp 7184 46
imp 3838 7185
imp 7186 46
imp 7187 46
imp 3787 7188
imp 7189 46
imp 7190 46
all 7191
imp 7192 46
imp 7193 46
all 7194
imp 7195 46
imp 7196 46
all 7197
imp 7198 46
imp 7199 46
all 7200
imp 7201 46
imp 7202 46
all 7203
imp 7204 46
imp 7205 46
all 7206
imp 7207 46
imp 7208 46
all 7209
imp 7210 46
imp 7211 46
all 7212
imp 7213 46
imp 7214 46
all 7215
imp 7216 46
imp 7217 46
all 7218
imp 7219 46
imp 7220 46
all 7221
imp 7222 46
imp 7223 46
all 7224
imp 7225 46
imp 7226 46
all 7227
imp 7228 46
imp 7229 46
all 7230
imp 7231 46
imp 7232 46
all 7233
imp 7234 46
imp 7235 46
all 7236
imp 7237 46
imp 7238 46
all 7239
imp 7240 46
imp 7241 46
all 7242
imp 7243 46
imp 7244 46
all 7245
imp 7246 46
imp 7247 46
all 7248
imp 7249 46
imp 7250 46
all 7251
imp 7252 46
imp 7253 46
all 7254
imp 7255 46
imp 7256 46
all 7257
imp 7258 46
imp 7259 46
all 7260
imp 7261 46
imp 7262 46
all 7263
imp 7264 46
imp 7265 46
all 7266
imp 7267 46
imp 7268 46
all 7269
imp 7270 46
imp 7271 46
all 7272
imp 7273 46
imp 7274 46
all 7275
imp 7276 46
imp 7277 46
all 7278
imp 7279 46
imp 7280 46
all 7281
imp 7282 46
imp 7283 46
all 7284
imp 7285 46
imp 7286 46
all 7287
imp 7288 46
imp 7289 46
all 7290
imp 7291 46
imp 7292 46
all 7293
imp 7294 46
imp 7295 46
all 7296
imp 7297 46
+ 3845 7138
v n75
+ 3854 7300
= 7299 7301
+ 3865 6814
+ 3875 6976
= 7303 7304
imp 7305 46
imp 7302 7306
imp 7307 46
+ 545 6490
+ 553 6652
= 7309 7310
+ 563 6166
+ 572 6328
= 7312 7313
imp 7314 46
imp 7311 7315
imp 7316 46
+ 14 5792
+ 23 5954
= 7318 7319
+ 34 5468
+ 43 5630
= 7321 7322
imp 7323 46
imp 7320 7324
imp 7325 46
imp 7326 4198
imp 7327 46
imp 7328 46
imp 61 7329
imp 7330 46
imp 7331 46
imp 601 7332
imp 7333 46
imp 7334 46
imp 7317 7335
imp 7336 46
imp 7337 46
imp 3965 7338
imp 7339 46
imp 7340 46
imp 3944 7341
imp 7342 46
imp 7343 46
imp 7308 7344
imp 7345 46
imp 7346 46
imp 3838 7347
imp 7348 46
imp 7349 46
imp 3787 7350
imp 7351 46
imp 7352 46
all 7353
imp 7354 46
imp 7355 46
all 7356
imp 7357 46
imp 7358 46
all 7359
imp 7360 46
imp 7361 46
all 7362
imp 7363 46
imp 7364 46
all 7365
imp 7366 46
imp 7367 46
all 7368
imp 7369 46
imp 7370 46
all 7371
imp 7372 46
imp 7373 46
all 7374
imp 7375 46
imp 7376 46
all 7377
imp 7378 46
imp 7379 46
all 7380
imp 7381 46
imp 7382 46
all 7383
imp 7384 46
imp 7385 46
all 7386
imp 7387 46
imp 7388 46
all 7389
imp 7390 46
imp 7391 46
all 7392
imp 7393 46
imp 7394 46
all 7395
imp 7396 46
imp 7397 46
all 7398
imp 7399 46
imp 7400 46
all 7401
imp 7402 46
imp 7403 46
all 7404
imp 7405 46
imp 7406 46
all 7407
imp 7408 46
imp 7409 46
all 7410
imp 7411 46
imp 7412 46
all 7413
imp 7414 46
imp 7415 46
all 7416
imp 7417 46
imp 7418 46
all 7419
imp 7420 46
imp 7421 46
all 7422
imp 7423 46
imp 7424 46
all 7425
imp 7426 46
imp 7427 46
all 7428
imp 7429 46
imp 7430 46
all 7431
imp 7432 46
imp 7433 46
all 7434
imp 7435 46
imp 7436 46
all 7437
imp 7438 46
imp 7439 46
all 7440
imp 7441 46
imp 7442 46
all 7443
imp 7444 46
imp 7445 46
all 7446
imp 7447 46
imp 7448 46
all 7449
imp 7450 46
imp 7451 46
all 7452
imp 7453 46
imp 7454 46
all 7455
imp 7456 46
imp 7457 46
all 7458
imp 7459 46
+ 3845 7300
v n76
+ 3854 7462
= 7461 7463
+ 3865 6976
+ 3875 7138
= 7465 7466
imp 7467 46
imp 7464 7468
imp 7469 46
+ 545 6652
+ 553 6814
= 7471 7472
+ 563 6328
+ 572 6490
= 7474 7475
imp 7476 46
imp 7473 7477
imp 7478 46
+ 14 5954
+ 23 6166
= 7480 7481
+ 34 5630
+ 43 5792
= 7483 7484
imp 7485 46
imp 7482 7486
imp 7487 46
imp 7488 4198
imp 7489 46
imp 7490 46
imp 61 7491
imp 7492 46
imp 7493 46
imp 601 7494
imp 7495 46
imp 7496 46
imp 7479 7497
imp 7498 46
imp 7499 46
imp 3965 7500
imp 7501 46
imp 7502 46
imp 3944 7503
imp 7504 46
imp 7505 46
imp 7470 7506
imp 7507 46
imp 7508 46
imp 3838 7509
imp 7510 46
imp 7511 46
imp 3787 7512
imp 7513 46
imp 7514 46
all 7515
imp 7516 46
imp 7517 46
all 7518
imp 7519 46
imp 7520 46
all 7521
imp 7522 46
imp 7523 46
all 7524
imp 7525 46
imp 7526 46
all 7527
imp 7528 46
imp 7529 46
all 7530
imp 7531 46
imp 7532 46
all 7533
imp 7534 46
imp 7535 46
all 7536
imp 7537 46
imp 7538 46
all 7539
imp 7540 46
imp 7541 46
all 7542
imp 7543 46
imp 7544 46
all 7545
imp 7546 46
imp 7547 46
all 7548
imp 7549 46
imp 7550 46
all 7551
imp 7552 46
imp 7553 46
all 7554
imp 7555 46
imp 7556 46
all 7557
imp 7558 46
imp 7559 46
all 7560
imp 7561 46
imp 7562 46
all 7563
imp 7564 46
imp 7565 46
all 7566
imp 7567 46
imp 7568 46
all 7569
imp 7570 46
imp 7571 46
all 7572
imp 7573 46
imp 7574 46
all 7575
imp 7576 46
imp 7577 46
all 7578
imp 7579 46
imp 7580 46
all 7581
imp 7582 46
imp 7583 46
all 7584
imp 7585 46
imp 7586 46
all 7587
imp 7588 46
imp 7589 46
all 7590
imp 7591 46
imp 7592 46
all 7593
imp 7594 46
imp 7595 46
all 7596
imp 7597 46
imp 7598 46
all 7599
imp 7600 46
imp 7601 46
all 7602
imp 7603 46
imp 7604 46
all 7605
imp 7606 46
imp 7607 46
all 7608
imp 7609 46
imp 7610 46
all 7611
imp 7612 46
imp 7613 46
all 7614
imp 7615 46
imp 7616 46
all 7617
imp 7618 46
imp 7619 46
all 7620
imp 7621 46
+ 3845 7462
v n77
+ 3854 7624
= 7623 7625
+ 3865 7138
+ 3875 7300
= 7627 7628
imp 7629 46
imp 7626 7630
imp 7631 46
+ 545 6814
+ 553 6976
= 7633 7634
+ 563 6490
+ 572 6652
= 7636 7637
imp 7638 46
imp 7635 7639
imp 7640 46
+ 14 6166
+ 23 6328
= 7642 7643
+ 34 5792
+ 43 5954
= 7645 7646
imp 7647 46
imp 7644 7648
imp 7649 46
imp 7650 4198
imp 7651 46
imp 7652 46
imp 61 7653
imp 7654 46
imp 7655 46
imp 601 7656
imp 7657 46
imp 7658 46
imp 7641 7659
imp 7660 46
imp 7661 46
imp 3965 7662
imp 7663 46
imp 7664 46
imp 3944 7665
imp 7666 46
imp 7667 46
imp 7632 7668
imp 7669 46
imp 7670 46
imp 3838 7671
imp 7672 46
imp 7673 46
imp 3787 7674
imp 7675 46
imp 7676 46
all 7677
imp 7678 46
imp 7679 46
all 7680
imp 7681 46
imp 7682 46
all 7683
imp 7684 46
imp 7685 46
all 7686
imp 7687 46
imp 7688 46
all 7689
imp 7690 46
imp 7691 46
all 7692
imp 7693 46
imp 7694 46
all 7695
imp 7696 46
imp 7697 46
all 7698
imp 7699 46
imp 7700 46
all 7701
imp 7702 46
imp 7703 46
all 7704
imp 7705 46
imp 7706 46
all 7707
imp 7708 46
imp 7709 46
all 7710
imp 7711 46
imp 7712 46
all 7713
imp 7714 46
imp 7715 46
all 7716
imp 7717 46
imp 7718 46
all 7719
imp 7720 46
imp 7721 46
all 7722
imp 7723 46
imp 7724 46
all 7725
imp 7726 46
imp 7727 46
all 7728
imp 7729 46
imp 7730 46
all 7731
imp 7732 46
imp 7733 46
all 7734
imp 7735 46
imp 7736 46
all 7737
imp 7738 46
imp 7739 46
all 7740
imp 7741 46
imp 7742 46
all 7743
imp 7744 46
imp 7745 46
all 7746
imp 7747 46
imp 7748 46
all 7749
imp 7750 46
imp 7751 46
all 7752
imp 7753 46
imp 7754 46
all 7755
imp 7756 46
imp 7757 46
all 7758
imp 7759 46
imp 7760 46
all 7761
imp 7762 46
imp 7763 46
all 7764
imp 7765 46
imp 7766 46
all 7767
imp 7768 46
imp 7769 46
all 7770
imp 7771 46
imp 7772 46
all 7773
imp 7774 46
imp 7775 46
all 7776
imp 7777 46
imp 7778 46
all 7779
imp 7780 46
imp 7781 46
all 7782
imp 7783 46
+ 3845 7624
v n78
+ 3854 7786
= 7785 7787
+ 3865 7300
+ 3875 7462
= 7789 7790
imp 7791 46
imp 7788 7792
imp 7793 46
+ 545 6976
+ 553 7138
= 7795 7796
+ 563 6652
+ 572 6814
= 7798 7799
imp 7800 46
imp 7797 7801
imp 7802 46
+ 14 6328
+ 23 6490
= 7804 7805
+ 34 5954
+ 43 6166
= 7807 7808
imp 7809 46
imp 7806 7810
imp 7811 46
imp 7812 4198
imp 7813 46
imp 7814 46
imp 61 7815
imp 7816 46
imp 7817 46
imp 601 7818
imp 7819 46
imp 7820 46
imp 7803 7821
imp 7822 46
imp 7823 46
imp 3965 7824
imp 7825 46
imp 7826 46
imp 3944 7827
imp 7828 46
imp 7829 46
imp 7794 7830
imp 7831 46
imp 7832 46
imp 3838 7833
imp 7834 46
imp 7835 46
imp 3787 7836
imp 7837 46
imp 7838 46
all 7839
imp 7840 46
imp 7841 46
all 7842
imp 7843 46
imp 7844 46
all 7845
imp 7846 46
imp 7847 46
all 7848
imp 7849 46
imp 7850 46
all 7851
imp 7852 46
imp 7853 46
all 7854
imp 7855 46
imp 7856 46
all 7857
imp 7858 46
imp 7859 46
all 7860
imp 7861 46
imp 7862 46
all 7863
imp 7864 46
imp 7865 46
all 7866
imp 7867 46
imp 7868 46
all 7869
imp 7870 46
imp 7871 46
all 7872
imp 7873 46
imp 7874 46
all 7875
imp 7876 46
imp 7877 46
all 7878
imp 7879 46
imp 7880 46
all 7881
imp 7882 46
imp 7883 46
all 7884
imp 7885 46
imp 7886 46
all 7887
imp 7888 46
imp 7889 46
all 7890
imp 7891 46
imp 7892 46
all 7893
imp 7894 46
imp 7895 46
all 7896
imp 7897 46
imp 7898 46
all 7899
imp 7900 46
imp 7901 46
all 7902
imp 7903 46
imp 7904 46
all 7905
imp 7906 46
imp 7907 46
all 7908
imp 7909 46
imp 7910 46
all 7911
imp 7912 46
imp 7913 46
all 7914
imp 7915 46
imp 7916 46
all 7917
imp 7918 46
imp 7919 46
all 7920
imp 7921 46
imp 7922 46
all 7923
imp 7924 46
imp 7925 46
all 7926
imp 7927 46
imp 7928 46
all 7929
imp 7930 46
imp 7931 46
all 7932
imp 7933 46
imp 7934 46
all 7935
imp 7936 46
imp 7937 46
all 7938
imp 7939 46
imp 7940 46
all 7941
imp 7942 46
imp 7943 46
all 7944
imp 7945 46
+ 3845 7786
v n79
+ 3854 7948
= 7947 7949
+ 3865 7462
+ 3875 7624
= 7951 7952
imp 7953 46
imp 7950 7954
imp 7955 46
+ 545 7138
+ 553 7300
= 7957 7958
+ 563 6814
+ 572 6976
= 7960 7961
imp 7962 46
imp 7959 7963
imp 7964 46
+ 14 6490
+ 23 6652
= 7966 7967
+ 34 6166
+ 43 6328
= 7969 7970
imp 7971 46
imp 7968 7972
imp 7973 46
imp 7974 4198
imp 7975 46
imp 7976 46
imp 61 7977
imp 7978 46
imp 7979 46
imp 601 7980
imp 7981 46
imp 7982 46
imp 7965 7983
imp 7984 46
imp 7985 46
imp 3965 7986
imp 7987 46
imp 7988 46
imp 3944 7989
imp 7990 46
imp 7991 46
imp 7956 7992
imp 7993 46
imp 7994 46
imp 3838 7995
imp 7996 46
imp 7997 46
imp 3787 7998
imp 7999 46
imp 8000 46
all 8001
imp 8002 46
imp 8003 46
all 8004
imp 8005 46
imp 8006 46
all 8007
imp 8008 46
imp 8009 46
all 8010
imp 8011 46
imp 8012 46
all 8013
imp 8014 46
imp 8015 46
all 8016
imp 8017 46
imp 8018 46
all 8019
imp 8020 46
imp 8021 46
all 8022
imp 8023 46
imp 8024 46
all 8025
imp 8026 46
imp 8027 46
all 8028
imp 8029 46
imp 8030 46
all 8031
imp 8032 46
imp 8033 46
all 8034
imp 8035 46
imp 8036 46
all 8037
imp 8038 46
imp 8039 46
all 8040
imp 8041 46
imp 8042 46
all 8043
imp 8044 46
imp 8045 46
all 8046
imp 8047 46
imp 8048 46
all 8049
imp 8050 46
imp 8051 46
all 8052
imp 8053 46
imp 8054 46
all 8055
imp 8056 46
imp 8057 46
all 8058
imp 8059 46
imp 8060 46
all 8061
imp 8062 46
imp 8063 46
all 8064
imp 8065 46
imp 8066 46
all 8067
imp 8068 46
imp 8069 46
all 8070
imp 8071 46
imp 8072 46
all 8073
imp 8074 46
imp 8075 46
all 8076
imp 8077 46
imp 8078 46
all 8079
imp 8080 46
imp 8081 46
all 8082
imp 8083 46
imp 8084 46
all 8085
imp 8086 46
imp 8087 46
all 8088
imp 8089 46
imp 8090 46
all 8091
imp 8092 46
imp 8093 46
all 8094
imp 8095 46
imp 8096 46
all 8097
imp 8098 46
imp 8099 46
all 8100
imp 8101 46
imp 8102 46
all 8103
imp 8104 46
imp 8105 46
all 8106
imp 8107 46
+ 14 3986
+ 23 3979
= 8109 8110
v n44
+ 34 8112
+ 43 3984
= 8113 8114
imp 8115 46
imp 8111 8116
imp 8117 46
imp 8118 46
imp 61 8119
imp 8120 46
imp 8121 46
imp 601 8122
imp 8123 46
imp 8124 46
all 8125
imp 8126 46
imp 8127 46
all 8128
imp 8129 46
imp 8130 46
all 8131
imp 8132 46
imp 8133 46
all 8134
imp 8135 46
imp 8136 46
all 8137
imp 8138 46
imp 8139 46
all 8140
imp 8141 46
imp 8142 46
all 8143
imp 8144 46
imp 8145 46
all 8146
imp 8147 46
imp 8148 46
all 8149
imp 8150 46
imp 8151 46
all 8152
imp 8153 46
imp 8154 46
all 8155
imp 8156 46
imp 8157 46
all 8158
+ 3845 7948
v n80
+ 3854 8161
= 8160 8162
+ 3865 7624
+ 3875 7786
= 8164 8165
imp 8166 46
imp 8163 8167
imp 8168 46
+ 545 7300
+ 553 7462
= 8170 8171
+ 563 6976
+ 572 7138
= 8173 8174
imp 8175 46
imp 8172 8176
imp 8177 46
+ 14 6652
+ 23 6814
= 8179 8180
+ 34 6328
+ 43 6490
= 8182 8183
imp 8184 46
imp 8181 8185
imp 8186 46
imp 8187 4198
imp 8188 46
imp 8189 46
imp 61 8190
imp 8191 46
imp 8192 46
imp 601 8193
imp 8194 46
imp 8195 46
imp 8178 8196
imp 8197 46
imp 8198 46
imp 3965 8199
imp 8200 46
imp 8201 46
imp 3944 8202
imp 8203 46
imp 8204 46
imp 8169 8205
imp 8206 46
imp 8207 46
imp 3838 8208
imp 8209 46
imp 8210 46
imp 3787 8211
imp 8212 46
imp 8213 46
all 8214
imp 8215 46
imp 8216 46
all 8217
imp 8218 46
imp 8219 46
all 8220
imp 8221 46
imp 8222 46
all 8223
imp 8224 46
imp 8225 46
all 8226
imp 8227 46
imp 8228 46
all 8229
imp 8230 46
imp 8231 46
all 8232
imp 8233 46
imp 8234 46
all 8235
imp 8236 46
imp 8237 46
all 8238
imp 8239 46
imp 8240 46
all 8241
imp 8242 46
imp 8243 46
all 8244
imp 8245 46
imp 8246 46
all 8247
imp 8248 46
imp 8249 46
all 8250
imp 8251 46
imp 8252 46
all 8253
imp 8254 46
imp 8255 46
all 8256
imp 8257 46
imp 8258 46
all 8259
imp 8260 46
imp 8261 46
all 8262
imp 8263 46
imp 8264 46
all 8265
imp 8266 46
imp 8267 46
all 8268
imp 8269 46
imp 8270 46
all 8271
imp 8272 46
imp 8273 46
all 8274
imp 8275 46
imp 8276 46
all 8277
imp 8278 46
imp 8279 46
all 8280
imp 8281 46
imp 8282 46
all 8283
imp 8284 46
imp 8285 46
all 8286
imp 8287 46
imp 8288 46
all 8289
imp 8290 46
imp 8291 46
all 8292
imp 8293 46
imp 8294 46
all 8295
imp 8296 46
imp 8297 46
all 8298
imp 8299 46
imp 8300 46
all 8301
imp 8302 46
imp 8303 46
all 8304
imp 8305 46
imp 8306 46
all 8307
imp 8308 46
imp 8309 46
all 8310
imp 8311 46
imp 8312 46
all 8313
imp 8314 46
imp 8315 46
all 8316
imp 8317 46
imp 8318 46
all 8319
imp 8320 46
+ 3845 8161
v n81
+ 3854 8323
= 8322 8324
+ 3865 7786
+ 3875 7948
= 8326 8327
imp 8328 46
imp 8325 8329
imp 8330 46
+ 545 7462
+ 553 7624
= 8332 8333
+ 563 7138
+ 572 7300
= 8335 8336
imp 8337 46
imp 8334 8338
imp 8339 46
+ 14 6814
+ 23 6976
= 8341 8342
+ 34 6490
+ 43 6652
= 8344 8345
imp 8346 46
imp 8343 8347
imp 8348 46
imp 8349 4198
imp 8350 46
imp 8351 46
imp 61 8352
imp 8353 46
imp 8354 46
imp 601 8355
imp 8356 46
imp 8357 46
imp 8340 8358
imp 8359 46
imp 8360 46
imp 3965 8361
imp 8362 46
imp 8363 46
imp 3944 8364
imp 8365 46
imp 8366 46
imp 8331 8367
imp 8368 46
imp 8369 46
imp 3838 8370
imp 8371 46
imp 8372 46
imp 3787 8373
imp 8374 46
imp 8375 46
all 8376
imp 8377 46
imp 8378 46
all 8379
imp 8380 46
imp 8381 46
all 8382
imp 8383 46
imp 8384 46
all 8385
imp 8386 46
imp 8387 46
all 8388
imp 8389 46
imp 8390 46
all 8391
imp 8392 46
imp 8393 46
all 8394
imp 8395 46
imp 8396 46
all 8397
imp 8398 46
imp 8399 46
all 8400
imp 8401 46
imp 8402 46
all 8403
imp 8404 46
imp 8405 46
all 8406
imp 8407 46
imp 8408 46
all 8409
imp 8410 46
imp 8411 46
all 8412
imp 8413 46
imp 8414 46
all 8415
imp 8416 46
imp 8417 46
all 8418
imp 8419 46
imp 8420 46
all 8421
imp 8422 46
imp 8423 46
all 8424
imp 8425 46
imp 8426 46
all 8427
imp 8428 46
imp 8429 46
all 8430
imp 8431 46
imp 8432 46
all 8433
imp 8434 46
imp 8435 46
all 8436
imp 8437 46
imp 8438 46
all 8439
imp 8440 46
imp 8441 46
all 8442
imp 8443 46
imp 8444 46
all 8445
imp 8446 46
imp 8447 46
all 8448
imp 8449 46
imp 8450 46
all 8451
imp 8452 46
imp 8453 46
all 8454
imp 8455 46
imp 8456 46
all 8457
imp 8458 46
imp 8459 46
all 8460
imp 8461 46
imp 8462 46
all 8463
imp 8464 46
imp 8465 46
all 8466
imp 8467 46
imp 8468 46
all 8469
imp 8470 46
imp 8471 46
all 8472
imp 8473 46
imp 8474 46
all 8475
imp 8476 46
imp 8477 46
all 8478
imp 8479 46
imp 8480 46
all 8481
imp 8482 46
+ 3845 8323
v n82
+ 3854 8485
= 8484 8486
+ 3865 7948
+ 3875 8161
= 8488 8489
imp 8490 46
imp 8487 8491
imp 8492 46
+ 545 7624
+ 553 7786
= 8494 8495
+ 563 7300
+ 572 7462
= 8497 8498
imp 8499 46
imp 8496 8500
imp 8501 46
+ 14 6976
+ 23 7138
= 8503 8504
+ 34 6652
+ 43 6814
= 8506 8507
imp 8508 46
imp 8505 8509
imp 8510 46
imp 8511 4198
imp 8512 46
imp 8513 46
imp 61 8514
imp 8515 46
imp 8516 46
imp 601 8517
imp 8518 46
imp 8519 46
imp 8502 8520
imp 8521 46
imp 8522 46
imp 3965 8523
imp 8524 46
imp 8525 46
imp 3944 8526
imp 8527 46
imp 8528 46
imp 8493 8529
imp 8530 46
imp 8531 46
imp 3838 8532
imp 8533 46
imp 8534 46
imp 3787 8535
imp 8536 46
imp 8537 46
all 8538
imp 8539 46
imp 8540 46
all 8541
imp 8542 46
imp 8543 46
all 8544
imp 8545 46
imp 8546 46
all 8547
imp 8548 46
imp 8549 46
all 8550
imp 8551 46
imp 8552 46
all 8553
imp 8554 46
imp 8555 46
all 8556
imp 8557 46
imp 8558 46
all 8559
imp 8560 46
imp 8561 46
all 8562
imp 8563 46
imp 8564 46
all 8565
imp 8566 46
imp 8567 46
all 8568
imp 8569 46
imp 8570 46
all 8571
imp 8572 46
imp 8573 46
all 8574
imp 8575 46
imp 8576 46
all 8577
imp 8578 46
imp 8579 46
all 8580
imp 8581 46
imp 8582 46
all 8583
imp 8584 46
imp 8585 46
all 8586
imp 8587 46
imp 8588 46
all 8589
imp 8590 46
imp 8591 46
all 8592
imp 8593 46
imp 8594 46
all 8595
imp 8596 46
imp 8597 46
all 8598
imp 8599 46
imp 8600 46
all 8601
imp 8602 46
imp 8603 46
all 8604
imp 8605 46
imp 8606 46
all 8607
imp 8608 46
imp 8609 46
all 8610
imp 8611 46
imp 8612 46
all 8613
imp 8614 46
imp 8615 46
all 8616
imp 8617 46
imp 8618 46
all 8619
imp 8620 46
imp 8621 46
all 8622
imp 8623 46
imp 8624 46
all 8625
imp 8626 46
imp 8627 46
all 8628
imp 8629 46
imp 8630 46
all 8631
imp 8632 46
imp 8633 46
all 8634
imp 8635 46
imp 8636 46
all 8637
imp 8638 46
imp 8639 46
all 8640
imp 8641 46
imp 8642 46
all 8643
imp 8644 46
+ 3845 8485
v n83
+ 3854 8647
= 8646 8648
+ 3865 8161
+ 3875 8323
= 8650 8651
imp 8652 46
imp 8649 8653
imp 8654 46
+ 545 7786
+ 553 7948
= 8656 8657
+ 563 7462
+ 572 7624
= 8659 8660
imp 8661 46
imp 8658 8662
imp 8663 46
+ 14 7138
+ 23 7300
= 8665 8666
+ 34 6814
+ 43 6976
= 8668 8669
imp 8670 46
imp 8667 8671
imp 8672 46
imp 8673 4198
imp 8674 46
imp 8675 46
imp 61 8676
imp 8677 46
imp 8678 46
imp 601 8679
imp 8680 46
imp 8681 46
imp 8664 8682
imp 8683 46
imp 8684 46
imp 3965 8685
imp 8686 46
imp 8687 46
imp 3944 8688
imp 8689 46
imp 8690 46
imp 8655 8691
imp 8692 46
imp 8693 46
imp 3838 8694
imp 8695 46
imp 8696 46
imp 3787 8697
imp 8698 46
imp 8699 46
all 8700
imp 8701 46
imp 8702 46
all 8703
imp 8704 46
imp 8705 46
all 8706
imp 8707 46
imp 8708 46
all 8709
imp 8710 46
imp 8711 46
all 8712
imp 8713 46
imp 8714 46
all 8715
imp 8716 46
imp 8717 46
all 8718
imp 8719 46
imp 8720 46
all 8721
imp 8722 46
imp 8723 46
all 8724
imp 8725 46
imp 8726 46
all 8727
imp 8728 46
imp 8729 46
all 8730
imp 8731 46
imp 8732 46
all 8733
imp 8734 46
imp 8735 46
all 8736
imp 8737 46
imp 8738 46
all 8739
imp 8740 46
imp 8741 46
all 8742
imp 8743 46
imp 8744 46
all 8745
imp 8746 46
imp 8747 46
all 8748
imp 8749 46
imp 8750 46
all 8751
imp 8752 46
imp 8753 46
all 8754
imp 8755 46
imp 8756 46
all 8757
imp 8758 46
imp 8759 46
all 8760
imp 8761 46
imp 8762 46
all 8763
imp 8764 46
imp 8765 46
all 8766
imp 8767 46
imp 8768 46
all 8769
imp 8770 46
imp 8771 46
all 8772
imp 8773 46
imp 8774 46
all 8775
imp 8776 46
imp 8777 46
all 8778
imp 8779 46
imp 8780 46
all 8781
imp 8782 46
imp 8783 46
all 8784
imp 8785 46
imp 8786 46
all 8787
imp 8788 46
imp 8789 46
all 8790
imp 8791 46
imp 8792 46
all 8793
imp 8794 46
imp 8795 46
all 8796
imp 8797 46
imp 8798 46
all 8799
imp 8800 46
imp 8801 46
all 8802
imp 8803 46
imp 8804 46
all 8805
imp 8806 46
+ 3845 8647
v n84
+ 3854 8809
= 8808 8810
+ 3865 8323
+ 3875 8485
= 8812 8813
imp 8814 46
imp 8811 8815
imp 8816 46
+ 545 7948
+ 553 8161
= 8818 8819
+ 563 7624
+ 572 7786
= 8821 8822
imp 8823 46
imp 8820 8824
imp 8825 46
+ 14 7300
+ 23 7462
= 8827 8828
+ 34 6976
+ 43 7138
= 8830 8831
imp 8832 46
imp 8829 8833
imp 8834 46
imp 8835 4198
imp 8836 46
imp 8837 46
imp 61 8838
imp 8839 46
imp 8840 46
imp 601 8841
imp 8842 46
imp 8843 46
imp 8826 8844
imp 8845 46
imp 8846 46
imp 3965 8847
imp 8848 46
imp 8849 46
imp 3944 8850
imp 8851 46
imp 8852 46
imp 8817 8853
imp 8854 46
imp 8855 46
imp 3838 8856
imp 8857 46
imp 8858 46
imp 3787 8859
imp 8860 46
imp 8861 46
all 8862
imp 8863 46
imp 8864 46
all 8865
imp 8866 46
imp 8867 46
all 8868
imp 8869 46
imp 8870 46
all 8871
imp 8872 46
imp 8873 46
all 8874
imp 8875 46
imp 8876 46
all 8877
imp 8878 46
imp 8879 46
all 8880
imp 8881 46
imp 8882 46
all 8883
imp 8884 46
imp 8885 46
all 8886
imp 8887 46
imp 8888 46
all 8889
imp 8890 46
imp 8891 46
all 8892
imp 8893 46
imp 8894 46
all 8895
imp 8896 46
imp 8897 46
all 8898
imp 8899 46
imp 8900 46
all 8901
imp 8902 46
imp 8903 46
all 8904
imp 8905 46
imp 8906 46
all 8907
imp 8908 46
imp 8909 46
all 8910
imp 8911 46
imp 8912 46
all 8913
imp 8914 46
imp 8915 46
all 8916
imp 8917 46
imp 8918 46
all 8919
imp 8920 46
imp 8921 46
all 8922
imp 8923 46
imp 8924 46
all 8925
imp 8926 46
imp 8927 46
all 8928
imp 8929 46
imp 8930 46
all 8931
imp 8932 46
imp 8933 46
all 8934
imp 8935 46
imp 8936 46
all 8937
imp 8938 46
imp 8939 46
all 8940
imp 8941 46
imp 8942 46
all 8943
imp 8944 46
imp 8945 46
all 8946
imp 8947 46
imp 8948 46
all 8949
imp 8950 46
imp 8951 46
all 8952
imp 8953 46
imp 8954 46
all 8955
imp 8956 46
imp 8957 46
all 8958
imp 8959 46
imp 8960 46
all 8961
imp 8962 46
imp 8963 46
all 8964
imp 8965 46
imp 8966 46
all 8967
imp 8968 46
+ 3845 8809
v n85
+ 3854 8971
= 8970 8972
+ 3865 8485
+ 3875 8647
= 8974 8975
imp 8976 46
imp 8973 8977
imp 8978 46
+ 545 8161
+ 553 8323
= 8980 8981
+ 563 7786
+ 572 7948
= 8983 8984
imp 8985 46
imp 8982 8986
imp 8987 46
+ 14 7462
+ 23 7624
= 8989 8990
+ 34 7138
+ 43 7300
= 8992 8993
imp 8994 46
imp 8991 8995
imp 8996 46
imp 8997 4198
imp 8998 46
imp 8999 46
imp 61 9000
imp 9001 46
imp 9002 46
imp 601 9003
imp 9004 46
imp 9005 46
imp 8988 9006
imp 9007 46
imp 9008 46
imp 3965 9009
imp 9010 46
imp 9011 46
imp 3944 9012
imp 9013 46
imp 9014 46
imp 8979 9015
imp 9016 46
imp 9017 46
imp 3838 9018
imp 9019 46
imp 9020 46
imp 3787 9021
imp 9022 46
imp 9023 46
all 9024
imp 9025 46
imp 9026 46
all 9027
imp 9028 46
imp 9029 46
all 9030
imp 9031 46
imp 9032 46
all 9033
imp 9034 46
imp 9035 46
all 9036
imp 9037 46
imp 9038 46
all 9039
imp 9040 46
imp 9041 46
all 9042
imp 9043 46
imp 9044 46
all 9045
imp 9046 46
imp 9047 46
all 9048
imp 9049 46
imp 9050 46
all 9051
imp 9052 46
imp 9053 46
all 9054
imp 9055 46
imp 9056 46
all 9057
imp 9058 46
imp 9059 46
all 9060
imp 9061 46
imp 9062 46
all 9063
imp 9064 46
imp 9065 46
all 9066
imp 9067 46
imp 9068 46
all 9069
imp 9070 46
imp 9071 46
all 9072
imp 9073 46
imp 9074 46
all 9075
imp 9076 46
imp 9077 46
all 9078
imp 9079 46
imp 9080 46
all 9081
imp 9082 46
imp 9083 46
all 9084
imp 9085 46
imp 9086 46
all 9087
imp 9088 46
imp 9089 46
all 9090
imp 9091 46
imp 9092 46
all 9093
imp 9094 46
imp 9095 46
all 9096
imp 9097 46
imp 9098 46
all 9099
imp 9100 46
imp 9101 46
all 9102
imp 9103 46
imp 9104 46
all 9105
imp 9106 46
imp 9107 46
all 9108
imp 9109 46
imp 9110 46
all 9111
imp 9112 46
imp 9113 46
all 9114
imp 9115 46
imp 9116 46
all 9117
imp 9118 46
imp 9119 46
all 9120
imp 9121 46
imp 9122 46
all 9123
imp 9124 46
imp 9125 46
all 9126
imp 9127 46
imp 9128 46
all 9129
imp 9130 46
+ 3845 8971
v n86
+ 3854 9133
= 9132 9134
+ 3865 8647
+ 3875 8809
= 9136 9137
imp 9138 46
imp 9135 9139
imp 9140 46
+ 545 8323
+ 553 8485
= 9142 9143
+ 563 7948
+ 572 8161
= 9145 9146
imp 9147 46
imp 9144 9148
imp 9149 46
+ 14 7624
+ 23 7786
= 9151 9152
+ 34 7300
+ 43 7462
= 9154 9155
imp 9156 46
imp 9153 9157
imp 9158 46
imp 9159 4198
imp 9160 46
imp 9161 46
imp 61 9162
imp 9163 46
imp 9164 46
imp 601 9165
imp 9166 46
imp 9167 46
imp 9150 9168
imp 9169 46
imp 9170 46
imp 3965 9171
imp 9172 46
imp 9173 46
imp 3944 9174
imp 9175 46
imp 9176 46
imp 9141 9177
imp 9178 46
imp 9179 46
imp 3838 9180
imp 9181 46
imp 9182 46
imp 3787 9183
imp 9184 46
imp 9185 46
all 9186
imp 9187 46
imp 9188 46
all 9189
imp 9190 46
imp 9191 46
all 9192
imp 9193 46
imp 9194 46
all 9195
imp 9196 46
imp 9197 46
all 9198
imp 9199 46
imp 9200 46
all 9201
imp 9202 46
imp 9203 46
all 9204
imp 9205 46
imp 9206 46
all 9207
imp 9208 46
imp 9209 46
all 9210
imp 9211 46
imp 9212 46
all 9213
imp 9214 46
imp 9215 46
all 9216
imp 9217 46
imp 9218 46
all 9219
imp 9220 46
imp 9221 46
all 9222
imp 9223 46
imp 9224 46
all 9225
imp 9226 46
imp 9227 46
all 9228
imp 9229 46
imp 9230 46
all 9231
imp 9232 46
imp 9233 46
all 9234
imp 9235 46
imp 9236 46
all 9237
imp 9238 46
imp 9239 46
all 9240
imp 9241 46
imp 9242 46
all 9243
imp 9244 46
imp 9245 46
all 9246
imp 9247 46
imp 9248 46
all 9249
imp 9250 46
imp 9251 46
all 9252
imp 9253 46
imp 9254 46
all 9255
imp 9256 46
imp 9257 46
all 9258
imp 9259 46
imp 9260 46
all 9261
imp 9262 46
imp 9263 46
all 9264
imp 9265 46
imp 9266 46
all 9267
imp 9268 46
imp 9269 46
all 9270
imp 9271 46
imp 9272 46
all 9273
imp 9274 46
imp 9275 46
all 9276
imp 9277 46
imp 9278 46
all 9279
imp 9280 46
imp 9281 46
all 9282
imp 9283 46
imp 9284 46
all 9285
imp 9286 46
imp 9287 46
all 9288
imp 9289 46
imp 9290 46
all 9291
imp 9292 46
+ 3845 9133
v n87
+ 3854 9295
= 9294 9296
+ 3865 8809
+ 3875 8971
= 9298 9299
imp 9300 46
imp 9297 9301
imp 9302 46
+ 545 8485
+ 553 8647
= 9304 9305
+ 563 8161
+ 572 8323
= 9307 9308
imp 9309 46
imp 9306 9310
imp 9311 46
+ 14 7786
+ 23 7948
= 9313 9314
+ 34 7462
+ 43 7624
= 9316 9317
imp 9318 46
imp 9315 9319
imp 9320 46
imp 9321 4198
imp 9322 46
imp 9323 46
imp 61 9324
imp 9325 46
imp 9326 46
imp 601 9327
imp 9328 46
imp 9329 46
imp 9312 9330
imp 9331 46
imp 9332 46
imp 3965 9333
imp 9334 46
imp 9335 46
imp 3944 9336
imp 9337 46
imp 9338 46
imp 9303 9339
imp 9340 46
imp 9341 46
imp 3838 9342
imp 9343 46
imp 9344 46
imp 3787 9345
imp 9346 46
imp 9347 46
all 9348
imp 9349 46
imp 9350 46
all 9351
imp 9352 46
imp 9353 46
all 9354
imp 9355 46
imp 9356 46
all 9357
imp 9358 46
imp 9359 46
all 9360
imp 9361 46
imp 9362 46
all 9363
imp 9364 46
imp 9365 46
all 9366
imp 9367 46
imp 9368 46
all 9369
imp 9370 46
imp 9371 46
all 9372
imp 9373 46
imp 9374 46
all 9375
imp 9376 46
imp 9377 46
all 9378
imp 9379 46
imp 9380 46
all 9381
imp 9382 46
imp 9383 46
all 9384
imp 9385 46
imp 9386 46
all 9387
imp 9388 46
imp 9389 46
all 9390
imp 9391 46
imp 9392 46
all 9393
imp 9394 46
imp 9395 46
all 9396
imp 9397 46
imp 9398 46
all 9399
imp 9400 46
imp 9401 46
all 9402
imp 9403 46
imp 9404 46
all 9405
imp 9406 46
imp 9407 46
all 9408
imp 9409 46
imp 9410 46
all 9411
imp 9412 46
imp 9413 46
all 9414
imp 9415 46
imp 9416 46
all 9417
imp 9418 46
imp 9419 46
all 9420
imp 9421 46
imp 9422 46
all 9423
imp 9424 46
imp 9425 46
all 9426
imp 9427 46
imp 9428 46
all 9429
imp 9430 46
imp 9431 46
all 9432
imp 9433 46
imp 9434 46
all 9435
imp 9436 46
imp 9437 46
all 9438
imp 9439 46
imp 9440 46
all 9441
imp 9442 46
imp 9443 46
all 9444
imp 9445 46
imp 9446 46
all 9447
imp 9448 46
imp 9449 46
all 9450
imp 9451 46
imp 9452 46
all 9453
imp 9454 46
+ 3845 9295
v n88
+ 3854 9457
= 9456 9458
+ 3865 8971
+ 3875 9133
= 9460 9461
imp 9462 46
imp 9459 9463
imp 9464 46
+ 545 8647
+ 553 8809
= 9466 9467
+ 563 8323
+ 572 8485
= 9469 9470
imp 9471 46
imp 9468 9472
imp 9473 46
+ 14 7948
+ 23 8161
= 9475 9476
+ 34 7624
+ 43 7786
= 9478 9479
imp 9480 46
imp 9477 9481
imp 9482 46
imp 9483 4198
imp 9484 46
imp 9485 46
imp 61 9486
imp 9487 46
imp 9488 46
imp 601 9489
imp 9490 46
imp 9491 46
imp 9474 9492
imp 9493 46
imp 9494 46
imp 3965 9495
imp 9496 46
imp 9497 46
imp 3944 9498
imp 9499 46
imp 9500 46
imp 9465 9501
imp 9502 46
imp 9503 46
imp 3838 9504
imp 9505 46
imp 9506 46
imp 3787 9507
imp 9508 46
imp 9509 46
all 9510
imp 9511 46
imp 9512 46
all 9513
imp 9514 46
imp 9515 46
all 9516
imp 9517 46
imp 9518 46
all 9519
imp 9520 46
imp 9521 46
all 9522
imp 9523 46
imp 9524 46
all 9525
imp 9526 46
imp 9527 46
all 9528
imp 9529 46
imp 9530 46
all 9531
imp 9532 46
imp 9533 46
all 9534
imp 9535 46
imp 9536 46
all 9537
imp 9538 46
imp 9539 46
all 9540
imp 9541 46
imp 9542 46
all 9543
imp 9544 46
imp 9545 46
all 9546
imp 9547 46
imp 9548 46
all 9549
imp 9550 46
imp 9551 46
all 9552
imp 9553 46
imp 9554 46
all 9555
imp 9556 46
imp 9557 46
all 9558
imp 9559 46
imp 9560 46
all 9561
imp 9562 46
imp 9563 46
all 9564
imp 9565 46
imp 9566 46
all 9567
imp 9568 46
imp 9569 46
all 9570
imp 9571 46
imp 9572 46
all 9573
imp 9574 46
imp 9575 46
all 9576
imp 9577 46
imp 9578 46
all 9579
imp 9580 46
imp 9581 46
all 9582
imp 9583 46
imp 9584 46
all 9585
imp 9586 46
imp 9587 46
all 9588
imp 9589 46
imp 9590 46
all 9591
imp 9592 46
imp 9593 46
all 9594
imp 9595 46
imp 9596 46
all 9597
imp 9598 46
imp 9599 46
all 9600
imp 9601 46
imp 9602 46
all 9603
imp 9604 46
imp 9605 46
all 9606
imp 9607 46
imp 9608 46
all 9609
imp 9610 46
imp 9611 46
all 9612
imp 9613 46
imp 9614 46
all 9615
imp 9616 46
+ 3845 9457
v n89
+ 3854 9619
= 9618 9620
+ 3865 9133
+ 3875 9295
= 9622 9623
imp 9624 46
imp 9621 9625
imp 9626 46
+ 545 8809
+ 553 8971
= 9628 9629
+ 563 8485
+ 572 8647
= 9631 9632
imp 9633 46
imp 9630 9634
imp 9635 46
+ 14 8161
+ 23 8323
= 9637 9638
+ 34 7786
+ 43 7948
= 9640 9641
imp 9642 46
imp 9639 9643
imp 9644 46
imp 9645 4198
imp 9646 46
imp 9647 46
imp 61 9648
imp 9649 46
imp 9650 46
imp 601 9651
imp 9652 46
imp 9653 46
imp 9636 9654
imp 9655 46
imp 9656 46
imp 3965 9657
imp 9658 46
imp 9659 46
imp 3944 9660
imp 9661 46
imp 9662 46
imp 9627 9663
imp 9664 46
imp 9665 46
imp 3838 9666
imp 9667 46
imp 9668 46
imp 3787 9669
imp 9670 46
imp 9671 46
all 9672
imp 9673 46
imp 9674 46
all 9675
imp 9676 46
imp 9677 46
all 9678
imp 9679 46
imp 9680 46
all 9681
imp 9682 46
imp 9683 46
all 9684
imp 9685 46
imp 9686 46
all 9687
imp 9688 46
imp 9689 46
all 9690
imp 9691 46
imp 9692 46
all 9693
imp 9694 46
imp 9695 46
all 9696
imp 9697 46
imp 9698 46
all 9699
imp 9700 46
imp 9701 46
all 9702
imp 9703 46
imp 9704 46
all 9705
imp 9706 46
imp 9707 46
all 9708
imp 9709 46
imp 9710 46
all 9711
imp 9712 46
imp 9713 46
all 9714
imp 9715 46
imp 9716 46
all 9717
imp 9718 46
imp 9719 46
all 9720
imp 9721 46
imp 9722 46
all 9723
imp 9724 46
imp 9725 46
all 9726
imp 9727 46
imp 9728 46
all 9729
imp 9730 46
imp 9731 46
all 9732
imp 9733 46
imp 9734 46
all 9735
imp 9736 46
imp 9737 46
all 9738
imp 9739 46
imp 9740 46
all 9741
imp 9742 46
imp 9743 46
all 9744
imp 9745 46
imp 9746 46
all 9747
imp 9748 46
imp 9749 46
all 9750
imp 9751 46
imp 9752 46
all 9753
imp 9754 46
imp 9755 46
all 9756
imp 9757 46
imp 9758 46
all 9759
imp 9760 46
imp 9761 46
all 9762
imp 9763 46
imp 9764 46
all 9765
imp 9766 46
imp 9767 46
all 9768
imp 9769 46
imp 9770 46
all 9771
imp 9772 46
imp 9773 46
all 9774
imp 9775 46
imp 9776 46
all 9777
imp 9778 46
+ 3845 9619
v n90
+ 3854 9781
= 9780 9782
+ 3865 9295
+ 3875 9457
= 9784 9785
imp 9786 46
imp 9783 9787
imp 9788 46
+ 545 8971
+ 553 9133
= 9790 9791
+ 563 8647
+ 572 8809
= 9793 9794
imp 9795 46
imp 9792 9796
imp 9797 46
+ 14 8323
+ 23 8485
= 9799 9800
+ 34 7948
+ 43 8161
= 9802 9803
imp 9804 46
imp 9801 9805
imp 9806 46
imp 9807 4198
imp 9808 46
imp 9809 46
imp 61 9810
imp 9811 46
imp 9812 46
imp 601 9813
imp 9814 46
imp 9815 46
imp 9798 9816
imp 9817 46
imp 9818 46
imp 3965 9819
imp 9820 46
imp 9821 46
imp 3944 9822
imp 9823 46
imp 9824 46
imp 9789 9825
imp 9826 46
imp 9827 46
imp 3838 9828
imp 9829 46
imp 9830 46
imp 3787 9831
imp 9832 46
imp 9833 46
all 9834
imp 9835 46
imp 9836 46
all 9837
imp 9838 46
imp 9839 46
all 9840
imp 9841 46
imp 9842 46
all 9843
imp 9844 46
imp 9845 46
all 9846
imp 9847 46
imp 9848 46
all 9849
imp 9850 46
imp 9851 46
all 9852
imp 9853 46
imp 9854 46
all 9855
imp 9856 46
imp 9857 46
all 9858
imp 9859 46
imp 9860 46
all 9861
imp 9862 46
imp 9863 46
all 9864
imp 9865 46
imp 9866 46
all 9867
imp 9868 46
imp 9869 46
all 9870
imp 9871 46
imp 9872 46
all 9873
imp 9874 46
imp 9875 46
all 9876
imp 9877 46
imp 9878 46
all 9879
imp 9880 46
imp 9881 46
all 9882
imp 9883 46
imp 9884 46
all 9885
imp 9886 46
imp 9887 46
all 9888
imp 9889 46
imp 9890 46
all 9891
imp 9892 46
imp 9893 46
all 9894
imp 9895 46
imp 9896 46
all 9897
imp 9898 46
imp 9899 46
all 9900
imp 9901 46
imp 9902 46
all 9903
imp 9904 46
imp 9905 46
all 9906
imp 9907 46
imp 9908 46
all 9909
imp 9910 46
imp 9911 46
all 9912
imp 9913 46
imp 9914 46
all 9915
imp 9916 46
imp 9917 46
all 9918
imp 9919 46
imp 9920 46
all 9921
imp 9922 46
imp 9923 46
all 9924
imp 9925 46
imp 9926 46
all 9927
imp 9928 46
imp 9929 46
all 9930
imp 9931 46
imp 9932 46
all 9933
imp 9934 46
imp 9935 46
all 9936
imp 9937 46
imp 9938 46
all 9939
imp 9940 46
+ 3845 9781
v n91
+ 3854 9943
= 9942 9944
+ 3865 9457
+ 3875 9619
= 9946 9947
imp 9948 46
imp 9945 9949
imp 9950 46
+ 545 9133
+ 553 9295
= 9952 9953
+ 563 8809
+ 572 8971
= 9955 9956
imp 9957 46
imp 9954 9958
imp 9959 46
+ 14 8485
+ 23 8647
= 9961 9962
+ 34 8161
+ 43 8323
= 9964 9965
imp 9966 46
imp 9963 9967
imp 9968 46
imp 9969 4198
imp 9970 46
imp 9971 46
imp 61 9972
imp 9973 46
imp 9974 46
imp 601 9975
imp 9976 46
imp 9977 46
imp 9960 9978
imp 9979 46
imp 9980 46
imp 3965 9981
imp 9982 46
imp 9983 46
imp 3944 9984
imp 9985 46
imp 9986 46
imp 9951 9987
imp 9988 46
imp 9989 46
imp 3838 9990
imp 9991 46
imp 9992 46
imp 3787 9993
imp 9994 46
imp 9995 46
all 9996
imp 9997 46
imp 9998 46
all 9999
imp 10000 46
imp 10001 46
all 10002
imp 10003 46
imp 10004 46
all 10005
imp 10006 46
imp 10007 46
all 10008
imp 10009 46
imp 10010 46
all 10011
imp 10012 46
imp 10013 46
all 10014
imp 10015 46
imp 10016 46
all 10017
imp 10018 46
imp 10019 46
all 10020
imp 10021 46
imp 10022 46
all 10023
imp 10024 46
imp 10025 46
all 10026
imp 10027 46
imp 10028 46
all 10029
imp 10030 46
imp 10031 46
all 10032
imp 10033 46
imp 10034 46
all 10035
imp 10036 46
imp 10037 46
all 10038
imp 10039 46
imp 10040 46
all 10041
imp 10042 46
imp 10043 46
all 10044
imp 10045 46
imp 10046 46
all 10047
imp 10048 46
imp 10049 46
all 10050
imp 10051 46
imp 10052 46
all 10053
imp 10054 46
imp 10055 46
all 10056
imp 10057 46
imp 10058 46
all 10059
imp 10060 46
imp 10061 46
all 10062
imp 10063 46
imp 10064 46
all 10065
imp 10066 46
imp 10067 46
all 10068
imp 10069 46
imp 10070 46
all 10071
imp 10072 46
imp 10073 46
all 10074
imp 10075 46
imp 10076 46
all 10077
imp 10078 46
imp 10079 46
all 10080
imp 10081 46
imp 10082 46
all 10083
imp 10084 46
imp 10085 46
all 10086
imp 10087 46
imp 10088 46
all 10089
imp 10090 46
imp 10091 46
all 10092
imp 10093 46
imp 10094 46
all 10095
imp 10096 46
imp 10097 46
all 10098
imp 10099 46
imp 10100 46
all 10101
imp 10102 46
* 15 3966
* 15 3973
+ 10104 10105
* 15 3971
* 24 3981
+ 10107 10108
+ 10106 10109
* 15 3979
* 24 3986
+ 10111 10112
* 24 3984
* 15 8112
+ 10114 10115
+ 10113 10116
+ 10110 10117
* 1138 3846
* 15 3876
+ 10119 10120
* 15 3866
* 1141 3968
+ 10122 10123
+ 10121 10124
+ 10118 10125
* 24 3971
* 15 3981
+ 10127 10128
+ 10106 10129
* 24 3979
* 15 3986
+ 10131 10132
* 15 3984
* 24 8112
+ 10134 10135
+ 10133 10136
+ 10130 10137
* 15 3846
* 1138 3876
+ 10139 10140
* 1141 3866
* 15 3968
+ 10142 10143
+ 10141 10144
+ 10138 10145
= 10126 10146
+ 10107 10128
* 24 3966
+ 10149 10105
+ 10148 10150
+ 10151 10109
+ 10136 10113
+ 10153 10116
+ 10152 10154
* 1138 3866
+ 10156 10143
* 1141 3846
+ 10158 10120
+ 10157 10159
+ 10160 10124
+ 10155 10161
* 24 3973
+ 10104 10163
+ 10148 10164
+ 10165 10129
+ 10116 10133
+ 10167 10136
+ 10166 10168
* 1138 3968
+ 10122 10170
* 1141 3876
+ 10139 10172
+ 10171 10173
+ 10174 10144
+ 10169 10175
= 10162 10176
imp 10177 46
imp 10147 10178
imp 10179 46
* 7138 7138
+ 10181 3694
+ 10182 3700
+ 10183 4
* 3693 7138
* 7138 3693
+ 10185 10186
+ 10187 3708
+ 10188 1
= 10184 10189
* 7138 3697
+ 10191 3713
* 3697 7138
+ 10193 3716
+ 10192 10194
+ 10195 3700
+ 10196 11
* 7138 3696
+ 3721 10198
* 3696 7138
+ 10200 3725
+ 10199 10201
+ 10202 3708
+ 10203 8
= 10197 10204
imp 10205 46
imp 10190 10206
imp 10207 46
* 1 7138
+ 10209 3735
+ 10210 3739
+ 10211 875
* 4 7138
+ 10213 3743
+ 10214 3747
+ 10215 877
= 10212 10216
* 8 7138
+ 10218 3755
+ 3753 10219
+ 10220 3739
+ 10221 880
* 11 7138
+ 10223 3764
+ 3762 10224
+ 10225 3747
+ 10226 882
= 10222 10227
imp 10228 46
imp 10217 10229
imp 10230 46
imp 10231 46
imp 10208 10232
imp 10233 46
imp 10234 46
all 10235
imp 10236 46
imp 10237 46
all 10238
imp 10239 46
imp 10240 46
all 10241
imp 10242 46
imp 10243 46
all 10244
imp 10245 46
+ 6490 15
= 10247 3993
imp 10248 3998
imp 10249 46
imp 10250 46
imp 10251 4195
imp 10252 46
imp 10253 46
imp 9807 10254
imp 10255 46
imp 10256 46
imp 61 10257
imp 10258 46
imp 10259 46
imp 601 10260
imp 10261 46
imp 10262 46
imp 9798 10263
imp 10264 46
imp 10265 46
imp 3965 10266
imp 10267 46
imp 10268 46
imp 3944 10269
imp 10270 46
imp 10271 46
imp 9789 10272
imp 10273 46
imp 10274 46
imp 3838 10275
imp 10276 46
imp 10277 46
imp 10246 10278
imp 10279 46
imp 10280 46
all 10281
imp 10282 46
imp 10283 46
all 10284
imp 10285 46
imp 10286 46
all 10287
imp 10288 46
imp 10289 46
all 10290
imp 10291 46
imp 10292 46
all 10293
imp 10294 46
imp 10295 46
all 10296
imp 10297 46
imp 10298 46
all 10299
imp 10300 46
imp 10301 46
all 10302
imp 10303 46
imp 10304 46
all 10305
imp 10306 46
imp 10307 46
all 10308
imp 10309 46
imp 10310 46
all 10311
imp 10312 46
imp 10313 46
all 10314
imp 10315 46
imp 10316 46
all 10317
imp 10318 46
imp 10319 46
all 10320
imp 10321 46
imp 10322 46
all 10323
imp 10324 46
imp 10325 46
all 10326
imp 10327 46
imp 10328 46
all 10329
imp 10330 46
imp 10331 46
all 10332
imp 10333 46
imp 10334 46
all 10335
imp 10336 46
imp 10337 46
all 10338
imp 10339 46
imp 10340 46
all 10341
imp 10342 46
imp 10343 46
all 10344
imp 10345 46
imp 10346 46
all 10347
imp 10348 46
imp 10349 46
all 10350
imp 10351 46
imp 10352 46
all 10353
imp 10354 46
imp 10355 46
all 10356
imp 10357 46
imp 10358 46
all 10359
imp 10360 46
imp 10361 46
all 10362
imp 10363 46
imp 10364 46
all 10365
imp 10366 46
imp 10367 46
all 10368
imp 10369 46
imp 10370 46
all 10371
imp 10372 46
imp 10373 46
all 10374
imp 10375 46
imp 10376 46
all 10377
imp 10378 46
imp 10379 46
all 10380
imp 10381 46
imp 10382 46
all 10383
imp 10384 46
spec 10101 877 3690
* 6976 6976
* 6814 6814
+ 10387 10388
+ 10389 3700
+ 10390 4
* 6814 6976
* 6976 6814
+ 10392 10393
+ 10394 3708
+ 10395 1
= 10391 10396
* 6976 3697
* 6814 3696
+ 10398 10399
* 3697 6976
* 3696 6814
+ 10401 10402
+ 10400 10403
+ 10404 3700
+ 10405 11
* 6814 3697
* 6976 3696
+ 10407 10408
* 3696 6976
* 3697 6814
+ 10410 10411
+ 10409 10412
+ 10413 3708
+ 10414 8
= 10406 10415
imp 10416 46
imp 10397 10417
imp 10418 46
* 1 6976
* 4 6814
+ 10420 10421
+ 10422 3739
+ 10423 875
* 4 6976
* 1 6814
+ 10425 10426
+ 10427 3747
+ 10428 877
= 10424 10429
* 8 6976
* 11 6814
+ 10431 10432
+ 3753 10433
+ 10434 3739
+ 10435 880
* 11 6976
* 8 6814
+ 10437 10438
+ 3762 10439
+ 10440 3747
+ 10441 882
= 10436 10442
imp 10443 46
imp 10430 10444
imp 10445 46
imp 10446 46
imp 10419 10447
imp 10448 46
imp 10449 46
all 10450
imp 10451 46
imp 10452 46
all 10453
imp 10454 46
imp 10455 46
all 10456
imp 10457 46
imp 10458 46
all 10459
imp 10460 46
+ 6328 15
+ 6166 15
= 10462 10463
imp 10464 3998
imp 10465 46
imp 10466 46
imp 10467 4195
imp 10468 46
imp 10469 46
imp 9645 10470
imp 10471 46
imp 10472 46
imp 61 10473
imp 10474 46
imp 10475 46
imp 601 10476
imp 10477 46
imp 10478 46
imp 9636 10479
imp 10480 46
imp 10481 46
imp 3965 10482
imp 10483 46
imp 10484 46
imp 3944 10485
imp 10486 46
imp 10487 46
imp 9627 10488
imp 10489 46
imp 10490 46
imp 3838 10491
imp 10492 46
imp 10493 46
imp 10461 10494
imp 10495 46
imp 10496 46
all 10497
imp 10498 46
imp 10499 46
all 10500
imp 10501 46
imp 10502 46
all 10503
imp 10504 46
imp 10505 46
all 10506
imp 10507 46
imp 10508 46
all 10509
imp 10510 46
imp 10511 46
all 10512
imp 10513 46
imp 10514 46
all 10515
imp 10516 46
imp 10517 46
all 10518
imp 10519 46
imp 10520 46
all 10521
imp 10522 46
imp 10523 46
all 10524
imp 10525 46
imp 10526 46
all 10527
imp 10528 46
imp 10529 46
all 10530
imp 10531 46
imp 10532 46
all 10533
imp 10534 46
imp 10535 46
all 10536
imp 10537 46
imp 10538 46
all 10539
imp 10540 46
imp 10541 46
all 10542
imp 10543 46
imp 10544 46
all 10545
imp 10546 46
imp 10547 46
all 10548
imp 10549 46
imp 10550 46
all 10551
imp 10552 46
imp 10553 46
all 10554
imp 10555 46
imp 10556 46
all 10557
imp 10558 46
imp 10559 46
all 10560
imp 10561 46
imp 10562 46
all 10563
imp 10564 46
imp 10565 46
all 10566
imp 10567 46
imp 10568 46
all 10569
imp 10570 46
imp 10571 46
all 10572
imp 10573 46
imp 10574 46
all 10575
imp 10576 46
imp 10577 46
all 10578
imp 10579 46
imp 10580 46
all 10581
imp 10582 46
imp 10583 46
all 10584
imp 10585 46
imp 10586 46
all 10587
imp 10588 46
imp 10589 46
all 10590
imp 10591 46
imp 10592 46
all 10593
imp 10594 46
imp 10595 46
all 10596
imp 10597 46
spec 10383 875 3690
* 6652 6652
+ 10388 10600
* 3696 6490
* 6490 3696
+ 10602 10603
+ 10601 10604
+ 10605 4
* 6652 6814
* 6814 6652
+ 10607 10608
* 6490 6490
+ 10610 3707
+ 10609 10611
+ 10612 1
= 10606 10613
* 6814 6490
* 6652 3696
+ 10615 10616
* 6490 6814
* 3696 6652
+ 10618 10619
+ 10617 10620
+ 10621 10604
+ 10622 11
* 6652 6490
+ 10624 10399
* 6490 6652
+ 10402 10626
+ 10625 10627
+ 10628 10611
+ 10629 8
= 10623 10630
imp 10631 46
imp 10614 10632
imp 10633 46
* 4 6652
+ 10426 10635
* 11 6490
+ 10637 3738
+ 10636 10638
+ 10639 875
* 1 6652
+ 10421 10641
* 8 6490
+ 10643 3746
+ 10642 10644
+ 10645 877
= 10640 10646
* 1 6490
+ 10648 3752
* 11 6652
+ 10438 10650
+ 10649 10651
+ 10652 10638
+ 10653 880
* 4 6490
+ 10655 3761
* 8 6652
+ 10432 10657
+ 10656 10658
+ 10659 10644
+ 10660 882
= 10654 10661
imp 10662 46
imp 10647 10663
imp 10664 46
imp 10665 46
imp 10634 10666
imp 10667 46
imp 10668 46
all 10669
imp 10670 46
imp 10671 46
all 10672
imp 10673 46
imp 10674 46
all 10675
imp 10676 46
imp 10677 46
all 10678
imp 10679 46
+ 5954 15
= 10463 10681
+ 5792 15
= 10683 3996
imp 10684 46
imp 10682 10685
imp 10686 46
imp 10687 46
imp 10688 4195
imp 10689 46
imp 10690 46
imp 9483 10691
imp 10692 46
imp 10693 46
imp 61 10694
imp 10695 46
imp 10696 46
imp 601 10697
imp 10698 46
imp 10699 46
imp 9474 10700
imp 10701 46
imp 10702 46
imp 3965 10703
imp 10704 46
imp 10705 46
imp 3944 10706
imp 10707 46
imp 10708 46
imp 9465 10709
imp 10710 46
imp 10711 46
imp 3838 10712
imp 10713 46
imp 10714 46
imp 10680 10715
imp 10716 46
imp 10717 46
all 10718
imp 10719 46
imp 10720 46
all 10721
imp 10722 46
imp 10723 46
all 10724
imp 10725 46
imp 10726 46
all 10727
imp 10728 46
imp 10729 46
all 10730
imp 10731 46
imp 10732 46
all 10733
imp 10734 46
imp 10735 46
all 10736
imp 10737 46
imp 10738 46
all 10739
imp 10740 46
imp 10741 46
all 10742
imp 10743 46
imp 10744 46
all 10745
imp 10746 46
imp 10747 46
all 10748
imp 10749 46
imp 10750 46
all 10751
imp 10752 46
imp 10753 46
all 10754
imp 10755 46
imp 10756 46
all 10757
imp 10758 46
imp 10759 46
all 10760
imp 10761 46
imp 10762 46
all 10763
imp 10764 46
imp 10765 46
all 10766
imp 10767 46
imp 10768 46
all 10769
imp 10770 46
imp 10771 46
all 10772
imp 10773 46
imp 10774 46
all 10775
imp 10776 46
imp 10777 46
all 10778
imp 10779 46
imp 10780 46
all 10781
imp 10782 46
imp 10783 46
all 10784
imp 10785 46
imp 10786 46
all 10787
imp 10788 46
imp 10789 46
all 10790
imp 10791 46
imp 10792 46
all 10793
imp 10794 46
imp 10795 46
all 10796
imp 10797 46
imp 10798 46
all 10799
imp 10800 46
imp 10801 46
all 10802
imp 10803 46
imp 10804 46
all 10805
imp 10806 46
imp 10807 46
all 10808
imp 10809 46
imp 10810 46
all 10811
imp 10812 46
imp 10813 46
all 10814
imp 10815 46
spec 10596 882 3690
+ 10600 10610
* 6166 6328
* 6328 6166
+ 10819 10820
+ 10818 10821
+ 10822 4
+ 10626 10624
* 6328 6328
* 6166 6166
+ 10825 10826
+ 10824 10827
+ 10828 1
= 10823 10829
* 6652 6328
* 6490 6166
+ 10831 10832
* 6328 6652
* 6166 6490
+ 10834 10835
+ 10833 10836
+ 10837 10821
+ 10838 11
* 6490 6328
* 6652 6166
+ 10840 10841
* 6166 6652
* 6328 6490
+ 10843 10844
+ 10842 10845
+ 10846 10827
+ 10847 8
= 10839 10848
imp 10849 46
imp 10830 10850
imp 10851 46
+ 10641 10655
* 11 6328
* 8 6166
+ 10854 10855
+ 10853 10856
+ 10857 875
+ 10635 10648
* 8 6328
* 11 6166
+ 10860 10861
+ 10859 10862
+ 10863 877
= 10858 10864
* 1 6328
* 4 6166
+ 10866 10867
+ 10657 10637
+ 10868 10869
+ 10870 10856
+ 10871 880
* 4 6328
* 1 6166
+ 10873 10874
+ 10650 10643
+ 10875 10876
+ 10877 10862
+ 10878 882
= 10872 10879
imp 10880 46
imp 10865 10881
imp 10882 46
imp 10883 46
imp 10852 10884
imp 10885 46
imp 10886 46
all 10887
imp 10888 46
imp 10889 46
all 10890
imp 10891 46
imp 10892 46
all 10893
imp 10894 46
imp 10895 46
all 10896
imp 10897 46
= 10681 10683
+ 5630 15
+ 5468 15
= 10900 10901
imp 10902 46
imp 10899 10903
imp 10904 46
imp 10905 46
imp 10906 4195
imp 10907 46
imp 10908 46
imp 9321 10909
imp 10910 46
imp 10911 46
imp 61 10912
imp 10913 46
imp 10914 46
imp 601 10915
imp 10916 46
imp 10917 46
imp 9312 10918
imp 10919 46
imp 10920 46
imp 3965 10921
imp 10922 46
imp 10923 46
imp 3944 10924
imp 10925 46
imp 10926 46
imp 9303 10927
imp 10928 46
imp 10929 46
imp 3838 10930
imp 10931 46
imp 10932 46
imp 10898 10933
imp 10934 46
imp 10935 46
all 10936
imp 10937 46
imp 10938 46
all 10939
imp 10940 46
imp 10941 46
all 10942
imp 10943 46
imp 10944 46
all 10945
imp 10946 46
imp 10947 46
all 10948
imp 10949 46
imp 10950 46
all 10951
imp 10952 46
imp 10953 46
all 10954
imp 10955 46
imp 10956 46
all 10957
imp 10958 46
imp 10959 46
all 10960
imp 10961 46
imp 10962 46
all 10963
imp 10964 46
imp 10965 46
all 10966
imp 10967 46
imp 10968 46
all 10969
imp 10970 46
imp 10971 46
all 10972
imp 10973 46
imp 10974 46
all 10975
imp 10976 46
imp 10977 46
all 10978
imp 10979 46
imp 10980 46
all 10981
imp 10982 46
imp 10983 46
all 10984
imp 10985 46
imp 10986 46
all 10987
imp 10988 46
imp 10989 46
all 10990
imp 10991 46
imp 10992 46
all 10993
imp 10994 46
imp 10995 46
all 10996
imp 10997 46
imp 10998 46
all 10999
imp 11000 46
imp 11001 46
all 11002
imp 11003 46
imp 11004 46
all 11005
imp 11006 46
imp 11007 46
all 11008
imp 11009 46
imp 11010 46
all 11011
imp 11012 46
imp 11013 46
all 11014
imp 11015 46
imp 11016 46
all 11017
imp 11018 46
imp 11019 46
all 11020
imp 11021 46
imp 11022 46
all 11023
imp 11024 46
imp 11025 46
all 11026
imp 11027 46
imp 11028 46
all 11029
imp 11030 46
spec 10814 880 3690
+ 10610 10825
* 5954 6166
* 6166 5954
+ 11034 11035
+ 11033 11036
+ 11037 4
+ 10844 10840
* 5954 5954
+ 10826 11040
+ 11039 11041
+ 11042 1
= 11038 11043
* 6328 5954
+ 10832 11045
* 5954 6328
+ 10835 11047
+ 11046 11048
+ 11049 11036
+ 11050 11
* 6490 5954
+ 10820 11052
* 5954 6490
+ 11054 10819
+ 11053 11055
+ 11056 11041
+ 11057 8
= 11051 11058
imp 11059 46
imp 11044 11060
imp 11061 46
+ 10648 10873
* 8 5954
+ 10861 11064
+ 11063 11065
+ 11066 875
+ 10655 10866
* 11 5954
+ 10855 11069
+ 11068 11070
+ 11071 5792
= 11067 11072
* 4 5954
+ 10874 11074
+ 10643 10854
+ 11075 11076
+ 11077 11065
+ 11078 880
* 1 5954
+ 10867 11080
+ 10637 10860
+ 11081 11082
+ 11083 11070
+ 11084 882
= 11079 11085
imp 11086 46
imp 11073 11087
imp 11088 46
imp 11089 46
imp 11062 11090
imp 11091 46
imp 11092 46
all 11093
imp 11094 46
imp 11095 46
all 11096
imp 11097 46
imp 11098 46
all 11099
imp 11100 46
imp 11101 46
all 11102
imp 11103 46
* 5144 341
+ 11105 3840
+ 11106 3844
+ 11107 8971
* 5144 343
+ 3848 11109
+ 11110 3853
+ 11111 9133
= 11108 11112
* 5144 346
+ 11114 3859
+ 11115 3863
+ 11116 3844
+ 11117 8647
* 5144 348
+ 3868 11119
+ 11120 3873
+ 11121 3853
+ 11122 8809
= 11118 11123
imp 11124 46
imp 11113 11125
imp 11126 46
= 10683 10900
+ 5306 15
= 10901 11129
imp 11130 46
imp 11128 11131
imp 11132 46
imp 11133 46
* 1138 5144
+ 11135 1481
+ 11136 4079
* 341 11137
* 15 5144
+ 11139 4082
+ 11140 4085
* 343 11141
+ 11138 11142
* 1141 5144
+ 11144 1481
+ 4090 11145
+ 11146 4079
* 348 11147
+ 11139 4098
+ 4097 11149
+ 11150 4085
* 346 11151
+ 11148 11152
+ 11143 11153
+ 4075 11154
* 343 11137
* 341 11141
+ 11156 11157
* 346 11147
* 348 11151
+ 11159 11160
+ 11158 11161
+ 4120 11162
= 11155 11163
* 341 11147
* 343 11151
+ 11165 11166
* 346 11137
* 348 11141
+ 11168 11169
+ 11167 11170
+ 11171 11153
+ 4146 11172
* 343 11147
* 341 11151
+ 11174 11175
* 348 11137
* 346 11141
+ 11177 11178
+ 11176 11179
+ 11180 11161
+ 4172 11181
= 11173 11182
imp 11183 46
imp 11164 11184
imp 11185 46
imp 11186 46
imp 4060 11187
imp 11188 46
imp 11189 46
imp 3519 11190
imp 11191 46
imp 11192 46
imp 4023 11193
imp 11194 46
imp 11195 46
imp 11134 11196
imp 11197 46
imp 11198 46
imp 9159 11199
imp 11200 46
imp 11201 46
imp 61 11202
imp 11203 46
imp 11204 46
imp 601 11205
imp 11206 46
imp 11207 46
imp 9150 11208
imp 11209 46
imp 11210 46
imp 3965 11211
imp 11212 46
imp 11213 46
imp 3944 11214
imp 11215 46
imp 11216 46
imp 11127 11217
imp 11218 46
imp 11219 46
imp 3838 11220
imp 11221 46
imp 11222 46
imp 11104 11223
imp 11224 46
imp 11225 46
all 11226
imp 11227 46
imp 11228 46
all 11229
imp 11230 46
imp 11231 46
all 11232
imp 11233 46
imp 11234 46
all 11235
imp 11236 46
imp 11237 46
all 11238
imp 11239 46
imp 11240 46
all 11241
imp 11242 46
imp 11243 46
all 11244
imp 11245 46
imp 11246 46
all 11247
imp 11248 46
imp 11249 46
all 11250
imp 11251 46
imp 11252 46
all 11253
imp 11254 46
imp 11255 46
all 11256
imp 11257 46
imp 11258 46
all 11259
imp 11260 46
imp 11261 46
all 11262
imp 11263 46
imp 11264 46
all 11265
imp 11266 46
imp 11267 46
all 11268
imp 11269 46
imp 11270 46
all 11271
imp 11272 46
imp 11273 46
all 11274
imp 11275 46
imp 11276 46
all 11277
imp 11278 46
imp 11279 46
all 11280
imp 11281 46
imp 11282 46
all 11283
imp 11284 46
imp 11285 46
all 11286
imp 11287 46
imp 11288 46
all 11289
imp 11290 46
imp 11291 46
all 11292
imp 11293 46
imp 11294 46
all 11295
imp 11296 46
imp 11297 46
all 11298
imp 11299 46
imp 11300 46
all 11301
imp 11302 46
imp 11303 46
all 11304
imp 11305 46
imp 11306 46
all 11307
imp 11308 46
imp 11309 46
all 11310
imp 11311 46
imp 11312 46
all 11313
imp 11314 46
imp 11315 46
all 11316
imp 11317 46
spec 11029 604 3690
* 5792 5954
* 5954 5792
+ 11320 11321
+ 10827 11322
+ 11323 4
* 5792 5792
+ 11040 11325
+ 10821 11326
+ 11327 1
= 11324 11328
* 6166 5792
+ 11045 11330
* 5792 6166
+ 11047 11332
+ 11331 11333
+ 11334 11322
+ 11335 11
* 6328 5792
+ 11035 11337
* 5792 6328
+ 11339 11034
+ 11338 11340
+ 11341 11326
+ 11342 8
= 11336 11343
imp 11344 46
imp 11329 11345
imp 11346 46
* 8 5792
+ 11069 11348
+ 10868 11349
+ 11350 5468
* 11 5792
+ 11064 11352
+ 10875 11353
+ 11354 5630
= 11351 11355
* 4 5792
+ 11080 11357
+ 11358 10862
+ 11359 11349
+ 11360 880
* 1 5792
+ 11074 11362
+ 11363 10856
+ 11364 11353
+ 11365 882
= 11361 11366
imp 11367 46
imp 11356 11368
imp 11369 46
imp 11370 46
imp 11347 11371
imp 11372 46
imp 11373 46
all 11374
imp 11375 46
imp 11376 46
all 11377
imp 11378 46
imp 11379 46
all 11380
imp 11381 46
imp 11382 46
all 11383
imp 11384 46
* 4982 341
* 4820 343
+ 11386 11387
+ 11388 3844
+ 11389 8809
* 4820 341
* 4982 343
+ 11391 11392
+ 11393 3853
+ 11394 8971
= 11390 11395
* 4982 346
* 4820 348
+ 11397 11398
+ 11399 3863
+ 11400 3844
+ 11401 8485
* 4820 346
* 4982 348
+ 11403 11404
+ 11405 3873
+ 11406 3853
+ 11407 8647
= 11402 11408
imp 11409 46
imp 11396 11410
imp 11411 46
+ 5144 15
= 11129 11413
imp 11414 46
imp 10902 11415
imp 11416 46
imp 11417 46
* 1138 4982
* 15 4820
+ 11419 11420
+ 11421 4079
* 341 11422
* 15 4982
* 1138 4820
+ 11424 11425
+ 11426 4085
* 343 11427
+ 11423 11428
* 1141 4982
+ 11430 11420
+ 4090 11431
+ 11432 4079
* 348 11433
* 1141 4820
+ 11424 11435
+ 4097 11436
+ 11437 4085
* 346 11438
+ 11434 11439
+ 11429 11440
+ 4075 11441
* 343 11422
* 341 11427
+ 11443 11444
* 346 11433
* 348 11438
+ 11446 11447
+ 11445 11448
+ 4120 11449
= 11442 11450
* 341 11433
* 343 11438
+ 11452 11453
* 346 11422
* 348 11427
+ 11455 11456
+ 11454 11457
+ 11458 11440
+ 4146 11459
* 343 11433
* 341 11438
+ 11461 11462
* 348 11422
* 346 11427
+ 11464 11465
+ 11463 11466
+ 11467 11448
+ 4172 11468
= 11460 11469
imp 11470 46
imp 11451 11471
imp 11472 46
imp 11473 46
imp 4060 11474
imp 11475 46
imp 11476 46
imp 3519 11477
imp 11478 46
imp 11479 46
imp 4023 11480
imp 11481 46
imp 11482 46
imp 11418 11483
imp 11484 46
imp 11485 46
imp 8997 11486
imp 11487 46
imp 11488 46
imp 61 11489
imp 11490 46
imp 11491 46
imp 601 11492
imp 11493 46
imp 11494 46
imp 8988 11495
imp 11496 46
imp 11497 46
imp 3965 11498
imp 11499 46
imp 11500 46
imp 3944 11501
imp 11502 46
imp 11503 46
imp 11412 11504
imp 11505 46
imp 11506 46
imp 3838 11507
imp 11508 46
imp 11509 46
imp 11385 11510
imp 11511 46
imp 11512 46
all 11513
imp 11514 46
imp 11515 46
all 11516
imp 11517 46
imp 11518 46
all 11519
imp 11520 46
imp 11521 46
all 11522
imp 11523 46
imp 11524 46
all 11525
imp 11526 46
imp 11527 46
all 11528
imp 11529 46
imp 11530 46
all 11531
imp 11532 46
imp 11533 46
all 11534
imp 11535 46
imp 11536 46
all 11537
imp 11538 46
imp 11539 46
all 11540
imp 11541 46
imp 11542 46
all 11543
imp 11544 46
imp 11545 46
all 11546
imp 11547 46
imp 11548 46
all 11549
imp 11550 46
imp 11551 46
all 11552
imp 11553 46
imp 11554 46
all 11555
imp 11556 46
imp 11557 46
all 11558
imp 11559 46
imp 11560 46
all 11561
imp 11562 46
imp 11563 46
all 11564
imp 11565 46
imp 11566 46
all 11567
imp 11568 46
imp 11569 46
all 11570
imp 11571 46
imp 11572 46
all 11573
imp 11574 46
imp 11575 46
all 11576
imp 11577 46
imp 11578 46
all 11579
imp 11580 46
imp 11581 46
all 11582
imp 11583 46
imp 11584 46
all 11585
imp 11586 46
imp 11587 46
all 11588
imp 11589 46
imp 11590 46
all 11591
imp 11592 46
imp 11593 46
all 11594
imp 11595 46
imp 11596 46
all 11597
imp 11598 46
imp 11599 46
all 11600
imp 11601 46
spec 11316 602 3690
* 5630 5792
* 5792 5630
+ 11604 11605
+ 11041 11606
+ 11607 4
* 5630 5630
+ 11325 11609
+ 11036 11610
+ 11611 1
= 11608 11612
* 5954 5630
+ 11330 11614
* 5630 5954
+ 11332 11616
+ 11615 11617
+ 11618 11606
+ 11619 11
* 6166 5630
+ 11321 11621
* 5630 6166
+ 11623 11320
+ 11622 11624
+ 11625 11610
+ 11626 8
= 11620 11627
imp 11628 46
imp 11613 11629
imp 11630 46
* 8 5630
+ 11352 11632
+ 11075 11633
+ 11634 5306
* 11 5630
+ 11348 11636
+ 11081 11637
+ 11638 5468
= 11635 11639
* 4 5630
+ 11362 11641
+ 11642 11070
+ 11643 11633
+ 11644 880
* 1 5630
+ 11357 11646
+ 11647 11065
+ 11648 11637
+ 11649 5144
= 11645 11650
imp 11651 46
imp 11640 11652
imp 11653 46
imp 11654 46
imp 11631 11655
imp 11656 46
imp 11657 46
all 11658
imp 11659 46
imp 11660 46
all 11661
imp 11662 46
imp 11663 46
all 11664
imp 11665 46
imp 11666 46
all 11667
imp 11668 46
* 4658 343
+ 11391 11670
* 4496 348
+ 3842 11672
+ 11671 11673
+ 11674 8647
* 4658 341
+ 11676 11387
* 4496 346
+ 11678 3852
+ 11677 11679
+ 11680 8809
= 11675 11681
* 4658 348
+ 11403 11683
* 4496 341
+ 11685 3862
+ 11684 11686
+ 11687 11673
+ 11688 8323
* 4658 346
+ 11690 11398
* 4496 343
+ 3871 11692
+ 11691 11693
+ 11694 11679
+ 11695 8485
= 11689 11696
imp 11697 46
imp 11682 11698
imp 11699 46
+ 4982 15
= 11413 11701
imp 11702 46
imp 11130 11703
imp 11704 46
imp 11705 46
* 15 4658
+ 11425 11707
* 15 4496
+ 11709 4078
+ 11708 11710
* 341 11711
* 1138 4658
+ 11420 11713
* 1141 4496
+ 11715 1504
+ 11714 11716
* 343 11717
+ 11712 11718
* 1138 4496
+ 11720 1504
+ 11435 11707
+ 11721 11722
+ 11723 11710
* 348 11724
+ 11709 4096
* 1141 4658
+ 11420 11727
+ 11726 11728
+ 11729 11716
* 346 11730
+ 11725 11731
+ 11719 11732
+ 4075 11733
* 343 11711
* 341 11717
+ 11735 11736
* 346 11724
* 348 11730
+ 11738 11739
+ 11737 11740
+ 4120 11741
= 11734 11742
* 341 11724
* 343 11730
+ 11744 11745
* 346 11711
* 348 11717
+ 11747 11748
+ 11746 11749
+ 11750 11732
+ 4146 11751
* 343 11724
* 341 11730
+ 11753 11754
* 348 11711
* 346 11717
+ 11756 11757
+ 11755 11758
+ 11759 11740
+ 4172 11760
= 11752 11761
imp 11762 46
imp 11743 11763
imp 11764 46
imp 11765 46
imp 4060 11766
imp 11767 46
imp 11768 46
imp 3519 11769
imp 11770 46
imp 11771 46
imp 4023 11772
imp 11773 46
imp 11774 46
imp 11706 11775
imp 11776 46
imp 11777 46
imp 8835 11778
imp 11779 46
imp 11780 46
imp 61 11781
imp 11782 46
imp 11783 46
imp 601 11784
imp 11785 46
imp 11786 46
imp 8826 11787
imp 11788 46
imp 11789 46
imp 3965 11790
imp 11791 46
imp 11792 46
imp 3944 11793
imp 11794 46
imp 11795 46
imp 11700 11796
imp 11797 46
imp 11798 46
imp 3838 11799
imp 11800 46
imp 11801 46
imp 11669 11802
imp 11803 46
imp 11804 46
all 11805
imp 11806 46
imp 11807 46
all 11808
imp 11809 46
imp 11810 46
all 11811
imp 11812 46
imp 11813 46
all 11814
imp 11815 46
imp 11816 46
all 11817
imp 11818 46
imp 11819 46
all 11820
imp 11821 46
imp 11822 46
all 11823
imp 11824 46
imp 11825 46
all 11826
imp 11827 46
imp 11828 46
all 11829
imp 11830 46
imp 11831 46
all 11832
imp 11833 46
imp 11834 46
all 11835
imp 11836 46
imp 11837 46
all 11838
imp 11839 46
imp 11840 46
all 11841
imp 11842 46
imp 11843 46
all 11844
imp 11845 46
imp 11846 46
all 11847
imp 11848 46
imp 11849 46
all 11850
imp 11851 46
imp 11852 46
all 11853
imp 11854 46
imp 11855 46
all 11856
imp 11857 46
imp 11858 46
all 11859
imp 11860 46
imp 11861 46
all 11862
imp 11863 46
imp 11864 46
all 11865
imp 11866 46
imp 11867 46
all 11868
imp 11869 46
imp 11870 46
all 11871
imp 11872 46
imp 11873 46
all 11874
imp 11875 46
imp 11876 46
all 11877
imp 11878 46
imp 11879 46
all 11880
imp 11881 46
imp 11882 46
all 11883
imp 11884 46
imp 11885 46
all 11886
imp 11887 46
imp 11888 46
all 11889
imp 11890 46
spec 11600 609 3690
* 5468 5630
* 5630 5468
+ 11893 11894
+ 11326 11895
+ 11896 4
* 5468 5468
+ 11609 11898
+ 11322 11899
+ 11900 1
= 11897 11901
* 5792 5468
+ 11614 11903
* 5468 5792
+ 11616 11905
+ 11904 11906
+ 11907 11895
+ 11908 11
* 5954 5468
+ 11605 11910
* 5468 5954
+ 11912 11604
+ 11911 11913
+ 11914 11899
+ 11915 8
= 11909 11916
imp 11917 46
imp 11902 11918
imp 11919 46
* 8 5468
+ 11636 11921
+ 11358 11922
+ 11923 5144
* 11 5468
+ 11632 11925
+ 11363 11926
+ 11927 5306
= 11924 11928
* 4 5468
+ 11646 11930
+ 11931 11353
+ 11932 11922
+ 11933 4820
* 1 5468
+ 11641 11935
+ 11936 11349
+ 11937 11926
+ 11938 4982
= 11934 11939
imp 11940 46
imp 11929 11941
imp 11942 46
imp 11943 46
imp 11920 11944
imp 11945 46
imp 11946 46
all 11947
imp 11948 46
imp 11949 46
all 11950
imp 11951 46
imp 11952 46
all 11953
imp 11954 46
imp 11955 46
all 11956
imp 11957 46
+ 11676 11692
* 3855 346
* 4334 348
+ 11960 11961
+ 11959 11962
+ 11963 8485
+ 11685 11670
* 4334 346
* 3855 348
+ 11966 11967
+ 11965 11968
+ 11969 8647
= 11964 11970
+ 11690 11672
* 4334 341
* 3855 343
+ 11973 11974
+ 11972 11975
+ 11976 11962
+ 11977 8161
+ 11678 11683
* 3855 341
* 4334 343
+ 11980 11981
+ 11979 11982
+ 11983 11968
+ 11984 8323
= 11978 11985
imp 11986 46
imp 11971 11987
imp 11988 46
+ 4820 15
= 11701 11990
imp 11991 46
imp 11414 11992
imp 11993 46
imp 11994 46
+ 11713 11709
* 15 4334
* 1141 3855
+ 11997 11998
+ 11996 11999
* 341 12000
+ 11707 11720
* 1141 4334
* 15 3855
+ 12003 12004
+ 12002 12005
* 343 12006
+ 12001 12007
* 1138 4334
+ 12009 12004
+ 11727 11709
+ 12010 12011
+ 12012 11999
* 348 12013
* 1138 3855
+ 11997 12015
+ 11707 11715
+ 12016 12017
+ 12018 12005
* 346 12019
+ 12014 12020
+ 12008 12021
+ 4075 12022
* 343 12000
* 341 12006
+ 12024 12025
* 346 12013
* 348 12019
+ 12027 12028
+ 12026 12029
+ 4120 12030
= 12023 12031
* 341 12013
* 343 12019
+ 12033 12034
* 346 12000
* 348 12006
+ 12036 12037
+ 12035 12038
+ 12039 12021
+ 4146 12040
* 343 12013
* 341 12019
+ 12042 12043
* 348 12000
* 346 12006
+ 12045 12046
+ 12044 12047
+ 12048 12029
+ 4172 12049
= 12041 12050
imp 12051 46
imp 12032 12052
imp 12053 46
imp 12054 46
imp 4060 12055
imp 12056 46
imp 12057 46
imp 3519 12058
imp 12059 46
imp 12060 46
imp 4023 12061
imp 12062 46
imp 12063 46
imp 11995 12064
imp 12065 46
imp 12066 46
imp 8673 12067
imp 12068 46
imp 12069 46
imp 61 12070
imp 12071 46
imp 12072 46
imp 601 12073
imp 12074 46
imp 12075 46
imp 8664 12076
imp 12077 46
imp 12078 46
imp 3965 12079
imp 12080 46
imp 12081 46
imp 3944 12082
imp 12083 46
imp 12084 46
imp 11989 12085
imp 12086 46
imp 12087 46
imp 3838 12088
imp 12089 46
imp 12090 46
imp 11958 12091
imp 12092 46
imp 12093 46
all 12094
imp 12095 46
imp 12096 46
all 12097
imp 12098 46
imp 12099 46
all 12100
imp 12101 46
imp 12102 46
all 12103
imp 12104 46
imp 12105 46
all 12106
imp 12107 46
imp 12108 46
all 12109
imp 12110 46
imp 12111 46
all 12112
imp 12113 46
imp 12114 46
all 12115
imp 12116 46
imp 12117 46
all 12118
imp 12119 46
imp 12120 46
all 12121
imp 12122 46
imp 12123 46
all 12124
imp 12125 46
imp 12126 46
all 12127
imp 12128 46
imp 12129 46
all 12130
imp 12131 46
imp 12132 46
all 12133
imp 12134 46
imp 12135 46
all 12136
imp 12137 46
imp 12138 46
all 12139
imp 12140 46
imp 12141 46
all 12142
imp 12143 46
imp 12144 46
all 12145
imp 12146 46
imp 12147 46
all 12148
imp 12149 46
imp 12150 46
all 12151
imp 12152 46
imp 12153 46
all 12154
imp 12155 46
imp 12156 46
all 12157
imp 12158 46
imp 12159 46
all 12160
imp 12161 46
imp 12162 46
all 12163
imp 12164 46
imp 12165 46
all 12166
imp 12167 46
imp 12168 46
all 12169
imp 12170 46
imp 12171 46
all 12172
imp 12173 46
imp 12174 46
all 12175
imp 12176 46
spec 11889 607 3690
* 5306 5468
* 5468 5306
+ 12179 12180
+ 11610 12181
+ 12182 4
* 5306 5306
+ 11898 12184
+ 11606 12185
+ 12186 1
= 12183 12187
* 5630 5306
+ 11903 12189
* 5306 5630
+ 11905 12191
+ 12190 12192
+ 12193 12181
+ 12194 11
* 5792 5306
+ 11894 12196
* 5306 5792
+ 12198 11893
+ 12197 12199
+ 12200 12185
+ 12201 8
= 12195 12202
imp 12203 46
imp 12188 12204
imp 12205 46
* 8 5306
+ 11925 12207
+ 11642 12208
+ 12209 4982
* 11 5306
+ 11921 12211
+ 11647 12212
+ 12213 5144
= 12210 12214
* 4 5306
+ 11935 12216
+ 12217 11637
+ 12218 12208
+ 12219 4658
* 1 5306
+ 11930 12221
+ 12222 11633
+ 12223 12212
+ 12224 4820
= 12220 12225
imp 12226 46
imp 12215 12227
imp 12228 46
imp 12229 46
imp 12206 12230
imp 12231 46
imp 12232 46
all 12233
imp 12234 46
imp 12235 46
all 12236
imp 12237 46
imp 12238 46
all 12239
imp 12240 46
imp 12241 46
all 12242
imp 12243 46
* 4496 1
+ 12245 3789
+ 12246 3793
+ 12247 15
* 4496 4
+ 3796 12249
+ 12250 3801
+ 12251 24
= 12248 12252
* 4496 8
+ 12254 3806
+ 12255 3810
+ 12256 3793
+ 12257 15
* 4496 11
+ 3814 12259
+ 12260 3819
+ 12261 3801
+ 12262 15
= 12258 12263
imp 12264 46
imp 12253 12265
imp 12266 46
imp 12267 46
all 12268
imp 12269 46
imp 12270 46
all 12271
imp 12272 46
imp 12273 46
all 12274
imp 12275 46
imp 12276 46
all 12277
imp 12278 46
* 4496 3876
+ 12280 11981
* 3846 346
+ 12282 11967
+ 12281 12283
+ 12284 8323
* 4334 3876
+ 12286 11692
* 3846 348
+ 11960 12288
+ 12287 12289
+ 12290 8485
= 12285 12291
+ 11678 11961
* 3855 3876
* 3846 343
+ 12294 12295
+ 12293 12296
+ 12297 12283
+ 12298 7948
+ 11966 11672
* 3846 3876
+ 12301 11974
+ 12300 12302
+ 12303 12289
+ 12304 8161
= 12299 12305
imp 12306 46
imp 12292 12307
imp 12308 46
+ 4658 15
= 11990 12310
imp 12311 46
imp 11702 12312
imp 12313 46
imp 12314 46
+ 11720 11997
+ 12004 10158
+ 12316 12317
* 3876 12318
+ 11709 12009
+ 11998 10139
+ 12320 12321
* 343 12322
+ 12319 12323
+ 12015 10139
+ 11715 11997
+ 12325 12326
+ 12327 12317
* 348 12328
+ 12004 10119
+ 11709 12003
+ 12330 12331
+ 12332 12321
* 346 12333
+ 12329 12334
+ 12324 12335
+ 4075 12336
* 343 12318
* 3876 12322
+ 12338 12339
* 346 12328
* 348 12333
+ 12341 12342
+ 12340 12343
+ 4120 12344
= 12337 12345
* 3876 12328
* 343 12333
+ 12347 12348
* 346 12318
* 348 12322
+ 12350 12351
+ 12349 12352
+ 12353 12335
+ 4146 12354
* 343 12328
* 3876 12333
+ 12356 12357
* 348 12318
* 346 12322
+ 12359 12360
+ 12358 12361
+ 12362 12343
+ 4172 12363
= 12355 12364
imp 12365 46
imp 12346 12366
imp 12367 46
imp 12368 46
imp 4060 12369
imp 12370 46
imp 12371 46
imp 3519 12372
imp 12373 46
imp 12374 46
imp 4023 12375
imp 12376 46
imp 12377 46
imp 12315 12378
imp 12379 46
imp 12380 46
imp 8511 12381
imp 12382 46
imp 12383 46
imp 61 12384
imp 12385 46
imp 12386 46
imp 601 12387
imp 12388 46
imp 12389 46
imp 8502 12390
imp 12391 46
imp 12392 46
imp 3965 12393
imp 12394 46
imp 12395 46
imp 3944 12396
imp 12397 46
imp 12398 46
imp 12309 12399
imp 12400 46
imp 12401 46
imp 12279 12402
imp 12403 46
imp 12404 46
imp 12244 12405
imp 12406 46
imp 12407 46
all 12408
imp 12409 46
imp 12410 46
all 12411
imp 12412 46
imp 12413 46
all 12414
imp 12415 46
imp 12416 46
all 12417
imp 12418 46
imp 12419 46
all 12420
imp 12421 46
imp 12422 46
all 12423
imp 12424 46
imp 12425 46
all 12426
imp 12427 46
imp 12428 46
all 12429
imp 12430 46
imp 12431 46
all 12432
imp 12433 46
imp 12434 46
all 12435
imp 12436 46
imp 12437 46
all 12438
imp 12439 46
imp 12440 46
all 12441
imp 12442 46
imp 12443 46
all 12444
imp 12445 46
imp 12446 46
all 12447
imp 12448 46
imp 12449 46
all 12450
imp 12451 46
imp 12452 46
all 12453
imp 12454 46
imp 12455 46
all 12456
imp 12457 46
imp 12458 46
all 12459
imp 12460 46
imp 12461 46
all 12462
imp 12463 46
imp 12464 46
all 12465
imp 12466 46
imp 12467 46
all 12468
imp 12469 46
imp 12470 46
all 12471
imp 12472 46
imp 12473 46
all 12474
imp 12475 46
imp 12476 46
all 12477
imp 12478 46
imp 12479 46
all 12480
imp 12481 46
imp 12482 46
all 12483
imp 12484 46
imp 12485 46
all 12486
imp 12487 46
spec 12175 341 3690
* 5144 5306
* 5306 5144
+ 12490 12491
+ 11899 12492
+ 12493 4
* 5144 5144
+ 12184 12495
+ 11895 12496
+ 12497 1
= 12494 12498
* 5468 5144
+ 12189 12500
* 5144 5468
+ 12191 12502
+ 12501 12503
+ 12504 12492
+ 12505 11
* 5630 5144
+ 12180 12507
* 5144 5630
+ 12509 12179
+ 12508 12510
+ 12511 12496
+ 12512 8
= 12506 12513
imp 12514 46
imp 12499 12515
imp 12516 46
* 8 5144
+ 12211 12518
+ 11931 12519
+ 12520 4820
* 11 5144
+ 12207 12522
+ 11936 12523
+ 12524 4982
= 12521 12525
* 4 5144
+ 12221 12527
+ 12528 11926
+ 12529 12519
+ 12530 4496
* 1 5144
+ 12216 12532
+ 12533 11922
+ 12534 12523
+ 12535 4658
= 12531 12536
imp 12537 46
imp 12526 12538
imp 12539 46
imp 12540 46
imp 12517 12541
imp 12542 46
imp 12543 46
all 12544
imp 12545 46
imp 12546 46
all 12547
imp 12548 46
imp 12549 46
all 12550
imp 12551 46
imp 12552 46
all 12553
imp 12554 46
* 4334 1
* 3855 4
+ 12556 12557
+ 12558 3793
+ 12559 15
* 3855 1
* 4334 4
+ 12561 12562
+ 12563 3801
+ 12564 24
= 12560 12565
* 4334 8
* 3855 11
+ 12567 12568
+ 12569 3810
+ 12570 3793
+ 12571 15
* 3855 8
* 4334 11
+ 12573 12574
+ 12575 3819
+ 12576 3801
+ 12577 15
= 12572 12578
imp 12579 46
imp 12566 12580
imp 12581 46
imp 12582 46
all 12583
imp 12584 46
imp 12585 46
all 12586
imp 12587 46
imp 12588 46
all 12589
imp 12590 46
imp 12591 46
all 12592
imp 12593 46
* 4334 3866
* 3855 3968
+ 12595 12596
* 3876 346
+ 12598 12288
+ 12597 12599
+ 12600 8161
* 3855 3866
* 4334 3968
+ 12602 12603
* 3876 348
+ 12282 12605
+ 12604 12606
+ 12607 8323
= 12601 12608
* 3846 3866
* 3876 3968
+ 12610 12611
+ 11968 12612
+ 12613 12599
+ 12614 7786
* 3876 3866
* 3846 3968
+ 12616 12617
+ 11962 12618
+ 12619 12606
+ 12620 7948
= 12615 12621
imp 12622 46
imp 12609 12623
imp 12624 46
+ 4496 15
= 12310 12626
imp 12627 46
imp 11991 12628
imp 12629 46
imp 12630 46
+ 12010 10173
* 3866 12632
+ 12016 10159
* 3968 12634
+ 12633 12635
+ 10121 12005
+ 12637 10173
* 348 12638
+ 10141 11999
+ 12640 10159
* 346 12641
+ 12639 12642
+ 12636 12643
+ 4075 12644
* 3968 12632
* 3866 12634
+ 12646 12647
* 346 12638
* 348 12641
+ 12649 12650
+ 12648 12651
+ 4120 12652
= 12645 12653
* 3866 12638
* 3968 12641
+ 12655 12656
* 346 12632
* 348 12634
+ 12658 12659
+ 12657 12660
+ 12661 12643
+ 4146 12662
* 3968 12638
* 3866 12641
+ 12664 12665
* 348 12632
* 346 12634
+ 12667 12668
+ 12666 12669
+ 12670 12651
+ 4172 12671
= 12663 12672
imp 12673 46
imp 12654 12674
imp 12675 46
imp 12676 46
imp 4060 12677
imp 12678 46
imp 12679 46
imp 3519 12680
imp 12681 46
imp 12682 46
imp 4023 12683
imp 12684 46
imp 12685 46
imp 12631 12686
imp 12687 46
imp 12688 46
imp 8349 12689
imp 12690 46
imp 12691 46
imp 61 12692
imp 12693 46
imp 12694 46
imp 601 12695
imp 12696 46
imp 12697 46
imp 8340 12698
imp 12699 46
imp 12700 46
imp 3965 12701
imp 12702 46
imp 12703 46
imp 3944 12704
imp 12705 46
imp 12706 46
imp 12625 12707
imp 12708 46
imp 12709 46
imp 12594 12710
imp 12711 46
imp 12712 46
imp 12555 12713
imp 12714 46
imp 12715 46
all 12716
imp 12717 46
imp 12718 46
all 12719
imp 12720 46
imp 12721 46
all 12722
imp 12723 46
imp 12724 46
all 12725
imp 12726 46
imp 12727 46
all 12728
imp 12729 46
imp 12730 46
all 12731
imp 12732 46
imp 12733 46
all 12734
imp 12735 46
imp 12736 46
all 12737
imp 12738 46
imp 12739 46
all 12740
imp 12741 46
imp 12742 46
all 12743
imp 12744 46
imp 12745 46
all 12746
imp 12747 46
imp 12748 46
all 12749
imp 12750 46
imp 12751 46
all 12752
imp 12753 46
imp 12754 46
all 12755
imp 12756 46
imp 12757 46
all 12758
imp 12759 46
imp 12760 46
all 12761
imp 12762 46
imp 12763 46
all 12764
imp 12765 46
imp 12766 46
all 12767
imp 12768 46
imp 12769 46
all 12770
imp 12771 46
imp 12772 46
all 12773
imp 12774 46
imp 12775 46
all 12776
imp 12777 46
imp 12778 46
all 12779
imp 12780 46
imp 12781 46
all 12782
imp 12783 46
imp 12784 46
all 12785
imp 12786 46
imp 12787 46
all 12788
imp 12789 46
imp 12790 46
all 12791
imp 12792 46
spec 12486 343 3690
* 4982 5144
* 5144 4982
+ 12795 12796
+ 12185 12797
+ 12798 4
* 4982 4982
+ 12495 12800
+ 12181 12801
+ 12802 1
= 12799 12803
* 5306 4982
+ 12500 12805
* 4982 5306
+ 12502 12807
+ 12806 12808
+ 12809 12797
+ 12810 11
* 5468 4982
+ 12491 12812
* 4982 5468
+ 12814 12490
+ 12813 12815
+ 12816 12801
+ 12817 8
= 12811 12818
imp 12819 46
imp 12804 12820
imp 12821 46
* 8 4982
+ 12522 12823
+ 12217 12824
+ 12825 4658
* 11 4982
+ 12518 12827
+ 12222 12828
+ 12829 4820
= 12826 12830
* 4 4982
+ 12532 12832
+ 12833 12212
+ 12834 12824
+ 12835 4334
* 1 4982
+ 12527 12837
+ 12838 12208
+ 12839 12828
+ 12840 4496
= 12836 12841
imp 12842 46
imp 12831 12843
imp 12844 46
imp 12845 46
imp 12822 12846
imp 12847 46
imp 12848 46
all 12849
imp 12850 46
imp 12851 46
all 12852
imp 12853 46
imp 12854 46
all 12855
imp 12856 46
imp 12857 46
all 12858
imp 12859 46
* 3846 4
+ 12561 12861
* 3876 11
+ 3791 12863
+ 12862 12864
+ 12865 15
* 3846 1
+ 12867 12557
* 3876 8
+ 12869 3800
+ 12868 12870
+ 12871 24
= 12866 12872
* 3846 11
+ 12573 12874
* 3876 1
+ 12876 3809
+ 12875 12877
+ 12878 12864
+ 12879 15
* 3846 8
+ 12881 12568
* 3876 4
+ 3817 12883
+ 12882 12884
+ 12885 12870
+ 12886 15
= 12880 12887
imp 12888 46
imp 12873 12889
imp 12890 46
imp 12891 46
all 12892
imp 12893 46
imp 12894 46
all 12895
imp 12896 46
imp 12897 46
all 12898
imp 12899 46
imp 12900 46
all 12901
imp 12902 46
* 3846 3966
+ 12596 12904
* 3866 3973
+ 12906 12605
+ 12905 12907
+ 12908 7948
* 3855 3966
+ 12617 12910
* 3876 3973
* 3866 348
+ 12912 12913
+ 12911 12914
+ 12915 8161
= 12909 12916
* 3855 3973
+ 12918 12288
* 3866 3966
+ 12611 12920
+ 12919 12921
+ 12922 12907
+ 12923 7624
* 3846 3973
+ 12925 11967
* 3866 3968
* 3876 3966
+ 12927 12928
+ 12926 12929
+ 12930 12914
+ 12931 7786
= 12924 12932
imp 12933 46
imp 12917 12934
imp 12935 46
+ 4334 15
= 12626 12937
imp 12938 46
imp 12311 12939
imp 12940 46
imp 12941 46
+ 10120 10142
+ 12325 12943
* 3968 12944
+ 10172 10122
+ 12330 12946
* 3966 12947
+ 12945 12948
+ 10140 10122
+ 12950 12321
+ 12951 12943
* 348 12952
+ 10120 10156
+ 12954 12317
+ 12955 12946
* 3973 12956
+ 12953 12957
+ 12949 12958
+ 4075 12959
* 3966 12944
* 3968 12947
+ 12961 12962
* 3973 12952
* 348 12956
+ 12964 12965
+ 12963 12966
+ 4120 12967
= 12960 12968
* 3968 12952
* 3966 12956
+ 12970 12971
* 3973 12944
* 348 12947
+ 12973 12974
+ 12972 12975
+ 12976 12958
+ 4146 12977
* 3966 12952
* 3968 12956
+ 12979 12980
* 348 12944
* 3973 12947
+ 12982 12983
+ 12981 12984
+ 12985 12966
+ 4172 12986
= 12978 12987
imp 12988 46
imp 12969 12989
imp 12990 46
imp 12991 46
imp 4060 12992
imp 12993 46
imp 12994 46
imp 3519 12995
imp 12996 46
imp 12997 46
imp 4023 12998
imp 12999 46
imp 13000 46
imp 12942 13001
imp 13002 46
imp 13003 46
imp 8187 13004
imp 13005 46
imp 13006 46
imp 61 13007
imp 13008 46
imp 13009 46
imp 601 13010
imp 13011 46
imp 13012 46
imp 8178 13013
imp 13014 46
imp 13015 46
imp 3965 13016
imp 13017 46
imp 13018 46
imp 3944 13019
imp 13020 46
imp 13021 46
imp 12936 13022
imp 13023 46
imp 13024 46
imp 12903 13025
imp 13026 46
imp 13027 46
imp 12860 13028
imp 13029 46
imp 13030 46
all 13031
imp 13032 46
imp 13033 46
all 13034
imp 13035 46
imp 13036 46
all 13037
imp 13038 46
imp 13039 46
all 13040
imp 13041 46
imp 13042 46
all 13043
imp 13044 46
imp 13045 46
all 13046
imp 13047 46
imp 13048 46
all 13049
imp 13050 46
imp 13051 46
all 13052
imp 13053 46
imp 13054 46
all 13055
imp 13056 46
imp 13057 46
all 13058
imp 13059 46
imp 13060 46
all 13061
imp 13062 46
imp 13063 46
all 13064
imp 13065 46
imp 13066 46
all 13067
imp 13068 46
imp 13069 46
all 13070
imp 13071 46
imp 13072 46
all 13073
imp 13074 46
imp 13075 46
all 13076
imp 13077 46
imp 13078 46
all 13079
imp 13080 46
imp 13081 46
all 13082
imp 13083 46
imp 13084 46
all 13085
imp 13086 46
imp 13087 46
all 13088
imp 13089 46
imp 13090 46
all 13091
imp 13092 46
imp 13093 46
all 13094
imp 13095 46
imp 13096 46
all 13097
imp 13098 46
imp 13099 46
all 13100
imp 13101 46
imp 13102 46
all 13103
imp 13104 46
spec 12791 346 3690
* 4820 4982
* 4982 4820
+ 13107 13108
+ 12496 13109
+ 13110 4
* 4820 4820
+ 12800 13112
+ 12492 13113
+ 13114 1
= 13111 13115
* 5144 4820
+ 12805 13117
* 4820 5144
+ 12807 13119
+ 13118 13120
+ 13121 13109
+ 13122 11
* 5306 4820
+ 12796 13124
* 4820 5306
+ 13126 12795
+ 13125 13127
+ 13128 13113
+ 13129 8
= 13123 13130
imp 13131 46
imp 13116 13132
imp 13133 46
* 8 4820
+ 12827 13135
+ 12528 13136
+ 13137 4496
* 11 4820
+ 12823 13139
+ 12533 13140
+ 13141 4658
= 13138 13142
* 4 4820
+ 12837 13144
+ 13145 12523
+ 13146 13136
+ 13147 3855
* 1 4820
+ 12832 13149
+ 13150 12519
+ 13151 13140
+ 13152 4334
= 13148 13153
imp 13154 46
imp 13143 13155
imp 13156 46
imp 13157 46
imp 13134 13158
imp 13159 46
imp 13160 46
all 13161
imp 13162 46
imp 13163 46
all 13164
imp 13165 46
imp 13166 46
all 13167
imp 13168 46
imp 13169 46
all 13170
imp 13171 46
+ 12867 12883
* 3968 8
* 3866 11
+ 13174 13175
+ 13173 13176
+ 13177 15
+ 12876 12861
* 3866 8
* 3968 11
+ 13180 13181
+ 13179 13182
+ 13183 24
= 13178 13184
+ 12881 12863
* 3866 1
* 3968 4
+ 13187 13188
+ 13186 13189
+ 13190 13176
+ 13191 15
+ 12869 12874
* 3968 1
* 3866 4
+ 13194 13195
+ 13193 13196
+ 13197 13182
+ 13198 15
= 13192 13199
imp 13200 46
imp 13185 13201
imp 13202 46
imp 13203 46
all 13204
imp 13205 46
imp 13206 46
all 13207
imp 13208 46
imp 13209 46
all 13210
imp 13211 46
imp 13212 46
all 13213
imp 13214 46
+ 12904 12912
* 3968 3971
* 3866 3981
+ 13217 13218
+ 13216 13219
+ 13220 7786
+ 12928 12925
* 3866 3971
* 3968 3981
+ 13223 13224
+ 13222 13225
+ 13226 7948
= 13221 13227
* 3846 3971
* 3876 3981
+ 13229 13230
* 3968 3973
+ 12920 13232
+ 13231 13233
+ 13234 13219
+ 13235 7462
* 3876 3971
* 3846 3981
+ 13237 13238
* 3968 3966
+ 13240 12906
+ 13239 13241
+ 13242 13225
+ 13243 7624
= 13236 13244
imp 13245 46
imp 13228 13246
imp 13247 46
+ 3855 15
= 12937 13249
imp 13250 46
imp 12627 13251
imp 13252 46
imp 13253 46
* 3966 10125
* 3973 10145
+ 13255 13256
* 3981 10161
* 3971 10175
+ 13258 13259
+ 13257 13260
+ 4075 13261
* 3973 10125
* 3966 10145
+ 13263 13264
* 3971 10161
* 3981 10175
+ 13266 13267
+ 13265 13268
+ 4120 13269
= 13262 13270
* 3966 10161
* 3973 10175
+ 13272 13273
* 3971 10125
* 3981 10145
+ 13275 13276
+ 13274 13277
+ 13278 13260
+ 4146 13279
* 3973 10161
* 3966 10175
+ 13281 13282
* 3981 10125
* 3971 10145
+ 13284 13285
+ 13283 13286
+ 13287 13268
+ 4172 13288
= 13280 13289
imp 13290 46
imp 13271 13291
imp 13292 46
imp 13293 46
imp 4060 13294
imp 13295 46
imp 13296 46
imp 3519 13297
imp 13298 46
imp 13299 46
imp 4023 13300
imp 13301 46
imp 13302 46
imp 13254 13303
imp 13304 46
imp 13305 46
imp 7974 13306
imp 13307 46
imp 13308 46
imp 61 13309
imp 13310 46
imp 13311 46
imp 601 13312
imp 13313 46
imp 13314 46
imp 7965 13315
imp 13316 46
imp 13317 46
imp 3965 13318
imp 13319 46
imp 13320 46
imp 3944 13321
imp 13322 46
imp 13323 46
imp 13248 13324
imp 13325 46
imp 13326 46
imp 13215 13327
imp 13328 46
imp 13329 46
imp 13172 13330
imp 13331 46
imp 13332 46
all 13333
imp 13334 46
imp 13335 46
all 13336
imp 13337 46
imp 13338 46
all 13339
imp 13340 46
imp 13341 46
all 13342
imp 13343 46
imp 13344 46
all 13345
imp 13346 46
imp 13347 46
all 13348
imp 13349 46
imp 13350 46
all 13351
imp 13352 46
imp 13353 46
all 13354
imp 13355 46
imp 13356 46
all 13357
imp 13358 46
imp 13359 46
all 13360
imp 13361 46
imp 13362 46
all 13363
imp 13364 46
imp 13365 46
all 13366
imp 13367 46
imp 13368 46
all 13369
imp 13370 46
imp 13371 46
all 13372
imp 13373 46
imp 13374 46
all 13375
imp 13376 46
imp 13377 46
all 13378
imp 13379 46
imp 13380 46
all 13381
imp 13382 46
imp 13383 46
all 13384
imp 13385 46
imp 13386 46
all 13387
imp 13388 46
imp 13389 46
all 13390
imp 13391 46
imp 13392 46
all 13393
imp 13394 46
imp 13395 46
all 13396
imp 13397 46
imp 13398 46
all 13399
imp 13400 46
imp 13401 46
all 13402
imp 13403 46
spec 13103 348 3690
* 4658 4820
* 4820 4658
+ 13406 13407
+ 12801 13408
+ 13409 4
* 4658 4658
+ 13112 13411
+ 12797 13412
+ 13413 1
= 13410 13414
* 4982 4658
+ 13117 13416
* 4658 4982
+ 13119 13418
+ 13417 13419
+ 13420 13408
+ 13421 11
* 5144 4658
+ 13108 13423
* 4658 5144
+ 13425 13107
+ 13424 13426
+ 13427 13412
+ 13428 8
= 13422 13429
imp 13430 46
imp 13415 13431
imp 13432 46
* 8 4658
+ 13139 13434
+ 12833 13435
+ 13436 4334
* 11 4658
+ 13135 13438
+ 12838 13439
+ 13440 4496
= 13437 13441
* 4 4658
+ 13149 13443
+ 13444 12828
+ 13445 13435
+ 13446 3846
* 1 4658
+ 13144 13448
+ 13449 12824
+ 13450 13439
+ 13451 3855
= 13447 13452
imp 13453 46
imp 13442 13454
imp 13455 46
imp 13456 46
imp 13433 13457
imp 13458 46
imp 13459 46
all 13460
imp 13461 46
imp 13462 46
all 13463
imp 13464 46
imp 13465 46
all 13466
imp 13467 46
imp 13468 46
all 13469
imp 13470 46
+ 12876 13195
* 3966 8
+ 13473 13181
+ 13472 13474
+ 13475 15
+ 13187 12883
* 3966 11
+ 13174 13478
+ 13477 13479
+ 13480 24
= 13476 13481
+ 12869 13175
* 3966 4
+ 13194 13484
+ 13483 13485
+ 13486 13474
+ 13487 15
+ 13180 12863
* 3966 1
+ 13490 13188
+ 13489 13491
+ 13492 13479
+ 13493 15
= 13488 13494
imp 13495 46
imp 13482 13496
imp 13497 46
imp 13498 46
all 13499
imp 13500 46
imp 13501 46
all 13502
imp 13503 46
imp 13504 46
all 13505
imp 13506 46
imp 13507 46
all 13508
imp 13509 46
+ 12912 13223
* 3966 3981
* 3968 3979
+ 13512 13513
+ 13511 13514
+ 13515 7624
+ 12906 13237
* 3966 3979
+ 13224 13518
+ 13517 13519
+ 13520 7786
= 13516 13521
* 3866 3979
+ 13230 13523
* 3966 3971
+ 13232 13525
+ 13524 13526
+ 13527 13514
+ 13528 7300
* 3876 3979
+ 13218 13530
* 3966 3973
+ 13532 13217
+ 13531 13533
+ 13534 13519
+ 13535 7462
= 13529 13536
imp 13537 46
imp 13522 13538
imp 13539 46
* 3973 3973
+ 13541 3883
+ 13542 3887
+ 13543 4
* 343 3973
* 3973 343
+ 13545 13546
+ 13547 3895
+ 13548 1
= 13544 13549
* 3973 346
+ 13551 3900
* 346 3973
+ 13553 3903
+ 13552 13554
+ 13555 3887
+ 13556 11
* 3973 348
+ 3908 13558
* 348 3973
+ 13560 3912
+ 13559 13561
+ 13562 3895
+ 13563 8
= 13557 13564
imp 13565 46
imp 13550 13566
imp 13567 46
* 1 3973
+ 13569 710
+ 13570 714
+ 13571 354
* 4 3973
+ 13573 726
+ 13574 730
+ 13575 352
= 13572 13576
* 8 3973
+ 13578 747
+ 745 13579
+ 13580 714
+ 13581 359
* 11 3973
+ 13583 765
+ 763 13584
+ 13585 730
+ 13586 357
= 13582 13587
imp 13588 46
imp 13577 13589
imp 13590 46
imp 13591 46
imp 13568 13592
imp 13593 46
imp 13594 46
all 13595
imp 13596 46
imp 13597 46
all 13598
imp 13599 46
imp 13600 46
all 13601
imp 13602 46
imp 13603 46
all 13604
imp 13605 46
+ 3846 15
= 13249 13607
imp 13608 46
imp 12938 13609
imp 13610 46
imp 13611 46
+ 1236 3973
= 4002 13613
imp 13614 4008
imp 13615 46
imp 13616 46
all 13617
imp 13618 46
imp 13619 46
all 13620
imp 13621 46
imp 13622 46
all 13623
imp 13624 46
imp 13625 46
all 13626
imp 13627 46
imp 13628 46
* 0 3876
+ 13630 703
+ 13631 707
+ 13632 2451
+ 13633 15
* 3 3876
+ 13635 719
+ 13636 723
+ 13637 2460
+ 13638 24
= 13634 13639
* 10 3876
+ 13641 739
+ 737 13642
+ 13643 707
+ 13644 2471
+ 13645 15
* 7 3876
+ 13647 757
+ 755 13648
+ 13649 723
+ 13650 2481
+ 13651 15
= 13646 13652
imp 13653 46
imp 13640 13654
imp 13655 46
imp 13656 46
all 13657
imp 13658 46
imp 13659 46
all 13660
imp 13661 46
imp 13662 46
all 13663
imp 13664 46
imp 13665 46
all 13666
imp 13667 46
imp 13668 46
all 13669
imp 13670 46
imp 13671 46
all 13672
imp 13673 46
imp 13674 46
all 13675
imp 13676 46
imp 13677 46
all 13678
imp 13679 46
* 1141 3966
+ 10143 13681
+ 12950 13682
* 3973 13683
+ 10123 10104
+ 12954 13685
* 3971 13686
+ 13684 13687
+ 10170 10104
+ 13689 12946
+ 13690 13682
* 3979 13691
* 1138 3966
+ 10143 13693
+ 13694 12943
+ 13695 13685
* 3981 13696
+ 13692 13697
+ 13688 13698
+ 4075 13699
* 3971 13683
* 3973 13686
+ 13701 13702
* 3981 13691
* 3979 13696
+ 13704 13705
+ 13703 13706
+ 4120 13707
= 13700 13708
* 3973 13691
* 3971 13696
+ 13710 13711
* 3981 13683
* 3979 13686
+ 13713 13714
+ 13712 13715
+ 13716 13698
+ 4146 13717
* 3971 13691
* 3973 13696
+ 13719 13720
* 3979 13683
* 3981 13686
+ 13722 13723
+ 13721 13724
+ 13725 13706
+ 4172 13726
= 13718 13727
imp 13728 46
imp 13709 13729
imp 13730 46
imp 13731 46
imp 13680 13732
imp 13733 46
imp 13734 46
imp 3519 13735
imp 13736 46
imp 13737 46
imp 13629 13738
imp 13739 46
imp 13740 46
imp 13612 13741
imp 13742 46
imp 13743 46
imp 7812 13744
imp 13745 46
imp 13746 46
imp 61 13747
imp 13748 46
imp 13749 46
imp 601 13750
imp 13751 46
imp 13752 46
imp 7803 13753
imp 13754 46
imp 13755 46
imp 3965 13756
imp 13757 46
imp 13758 46
imp 13606 13759
imp 13760 46
imp 13761 46
imp 13540 13762
imp 13763 46
imp 13764 46
imp 13510 13765
imp 13766 46
imp 13767 46
imp 13471 13768
imp 13769 46
imp 13770 46
all 13771
imp 13772 46
imp 13773 46
all 13774
imp 13775 46
imp 13776 46
all 13777
imp 13778 46
imp 13779 46
all 13780
imp 13781 46
imp 13782 46
all 13783
imp 13784 46
imp 13785 46
all 13786
imp 13787 46
imp 13788 46
all 13789
imp 13790 46
imp 13791 46
all 13792
imp 13793 46
imp 13794 46
all 13795
imp 13796 46
imp 13797 46
all 13798
imp 13799 46
imp 13800 46
all 13801
imp 13802 46
imp 13803 46
all 13804
imp 13805 46
imp 13806 46
all 13807
imp 13808 46
imp 13809 46
all 13810
imp 13811 46
imp 13812 46
all 13813
imp 13814 46
imp 13815 46
all 13816
imp 13817 46
imp 13818 46
all 13819
imp 13820 46
imp 13821 46
all 13822
imp 13823 46
imp 13824 46
all 13825
imp 13826 46
imp 13827 46
all 13828
imp 13829 46
imp 13830 46
all 13831
imp 13832 46
imp 13833 46
all 13834
imp 13835 46
imp 13836 46
all 13837
imp 13838 46
spec 13402 352 3690
* 4496 4658
* 4658 4496
+ 13841 13842
+ 13113 13843
+ 13844 4
* 4496 4496
+ 13411 13846
+ 13109 13847
+ 13848 1
= 13845 13849
* 4820 4496
+ 13416 13851
* 4496 4820
+ 13418 13853
+ 13852 13854
+ 13855 13843
+ 13856 11
* 4982 4496
+ 13407 13858
* 4496 4982
+ 13860 13406
+ 13859 13861
+ 13862 13847
+ 13863 8
= 13857 13864
imp 13865 46
imp 13850 13866
imp 13867 46
* 8 4496
+ 13438 13869
+ 13145 13870
+ 13871 3855
* 11 4496
+ 13434 13873
+ 13150 13874
+ 13875 4334
= 13872 13876
* 4 4496
+ 13448 13878
+ 13879 13140
+ 13880 13870
+ 13881 3876
* 1 4496
+ 13443 13883
+ 13884 13136
+ 13885 13874
+ 13886 3846
= 13882 13887
imp 13888 46
imp 13877 13889
imp 13890 46
imp 13891 46
imp 13868 13892
imp 13893 46
imp 13894 46
all 13895
imp 13896 46
imp 13897 46
all 13898
imp 13899 46
imp 13900 46
all 13901
imp 13902 46
imp 13903 46
all 13904
imp 13905 46
* 3973 8
+ 13907 13478
+ 13189 13908
+ 13909 15
* 3973 11
+ 13473 13911
+ 13196 13912
+ 13913 24
= 13910 13914
* 3973 4
+ 13490 13916
+ 13182 13917
+ 13918 13908
+ 13919 15
* 3973 1
+ 13921 13484
+ 13176 13922
+ 13923 13912
+ 13924 15
= 13920 13925
imp 13926 46
imp 13915 13927
imp 13928 46
imp 13929 46
all 13930
imp 13931 46
imp 13932 46
all 13933
imp 13934 46
imp 13935 46
all 13936
imp 13937 46
imp 13938 46
all 13939
imp 13940 46
* 3973 3979
* 3966 3986
+ 13942 13943
+ 13225 13944
+ 13945 7462
* 3973 3986
+ 13518 13947
+ 13219 13948
+ 13949 7624
= 13946 13950
* 3968 3986
+ 13523 13952
* 3973 3981
+ 13525 13954
+ 13953 13955
+ 13956 13944
+ 13957 7138
* 3866 3986
+ 13513 13959
* 3973 3971
+ 13961 13512
+ 13960 13962
+ 13963 13948
+ 13964 7300
= 13958 13965
imp 13966 46
imp 13951 13967
imp 13968 46
* 3971 3971
* 3981 3981
+ 13970 13971
+ 13972 3887
+ 13973 4
* 3981 3971
* 3971 3981
+ 13975 13976
+ 13977 3895
+ 13978 1
= 13974 13979
* 3971 346
* 3981 348
+ 13981 13982
* 346 3971
* 348 3981
+ 13984 13985
+ 13983 13986
+ 13987 3887
+ 13988 11
* 3981 346
* 3971 348
+ 13990 13991
* 348 3971
* 346 3981
+ 13993 13994
+ 13992 13995
+ 13996 3895
+ 13997 8
= 13989 13998
imp 13999 46
imp 13980 14000
imp 14001 46
* 1 3971
* 4 3981
+ 14003 14004
+ 14005 714
+ 14006 354
* 4 3971
* 1 3981
+ 14008 14009
+ 14010 730
+ 14011 352
= 14007 14012
* 8 3971
* 11 3981
+ 14014 14015
+ 745 14016
+ 14017 714
+ 14018 359
* 11 3971
* 8 3981
+ 14020 14021
+ 763 14022
+ 14023 730
+ 14024 357
= 14019 14025
imp 14026 46
imp 14013 14027
imp 14028 46
imp 14029 46
imp 14002 14030
imp 14031 46
imp 14032 46
all 14033
imp 14034 46
imp 14035 46
all 14036
imp 14037 46
imp 14038 46
all 14039
imp 14040 46
imp 14041 46
all 14042
imp 14043 46
+ 3876 15
= 13607 14045
imp 14046 46
imp 13250 14047
imp 14048 46
imp 14049 46
+ 1232 3981
+ 1236 3971
= 14051 14052
imp 14053 4008
imp 14054 46
imp 14055 46
all 14056
imp 14057 46
imp 14058 46
all 14059
imp 14060 46
imp 14061 46
all 14062
imp 14063 46
imp 14064 46
all 14065
imp 14066 46
imp 14067 46
* 0 3866
* 3 3968
+ 14069 14070
+ 14071 707
+ 14072 2451
+ 14073 15
* 3 3866
* 0 3968
+ 14075 14076
+ 14077 723
+ 14078 2460
+ 14079 24
= 14074 14080
* 10 3866
* 7 3968
+ 14082 14083
+ 737 14084
+ 14085 707
+ 14086 2471
+ 14087 15
* 7 3866
* 10 3968
+ 14089 14090
+ 755 14091
+ 14092 723
+ 14093 2481
+ 14094 15
= 14088 14095
imp 14096 46
imp 14081 14097
imp 14098 46
imp 14099 46
all 14100
imp 14101 46
imp 14102 46
all 14103
imp 14104 46
imp 14105 46
all 14106
imp 14107 46
imp 14108 46
all 14109
imp 14110 46
imp 14111 46
all 14112
imp 14113 46
imp 14114 46
all 14115
imp 14116 46
imp 14117 46
all 14118
imp 14119 46
imp 14120 46
all 14121
imp 14122 46
* 1141 3973
+ 10104 14124
+ 10157 14125
* 3971 14126
+ 13681 10105
+ 10171 14128
* 3981 14129
+ 14127 14130
+ 13693 10105
+ 14132 10144
+ 14133 14125
* 3986 14134
* 1138 3973
+ 10104 14136
+ 14137 10124
+ 14138 14128
* 3979 14139
+ 14135 14140
+ 14131 14141
+ 4075 14142
* 3981 14126
* 3971 14129
+ 14144 14145
* 3979 14134
* 3986 14139
+ 14147 14148
+ 14146 14149
+ 4120 14150
= 14143 14151
* 3971 14134
* 3981 14139
+ 14153 14154
* 3979 14126
* 3986 14129
+ 14156 14157
+ 14155 14158
+ 14159 14141
+ 4146 14160
* 3981 14134
* 3971 14139
+ 14162 14163
* 3986 14126
* 3979 14129
+ 14165 14166
+ 14164 14167
+ 14168 14149
+ 4172 14169
= 14161 14170
imp 14171 46
imp 14152 14172
imp 14173 46
imp 14174 46
imp 14123 14175
imp 14176 46
imp 14177 46
imp 3519 14178
imp 14179 46
imp 14180 46
imp 14068 14181
imp 14182 46
imp 14183 46
imp 14050 14184
imp 14185 46
imp 14186 46
imp 7650 14187
imp 14188 46
imp 14189 46
imp 61 14190
imp 14191 46
imp 14192 46
imp 601 14193
imp 14194 46
imp 14195 46
imp 7641 14196
imp 14197 46
imp 14198 46
imp 3965 14199
imp 14200 46
imp 14201 46
imp 14044 14202
imp 14203 46
imp 14204 46
imp 13969 14205
imp 14206 46
imp 14207 46
imp 13941 14208
imp 14209 46
imp 14210 46
imp 13906 14211
imp 14212 46
imp 14213 46
all 14214
imp 14215 46
imp 14216 46
all 14217
imp 14218 46
imp 14219 46
all 14220
imp 14221 46
imp 14222 46
all 14223
imp 14224 46
imp 14225 46
all 14226
imp 14227 46
imp 14228 46
all 14229
imp 14230 46
imp 14231 46
all 14232
imp 14233 46
imp 14234 46
all 14235
imp 14236 46
imp 14237 46
all 14238
imp 14239 46
imp 14240 46
all 14241
imp 14242 46
imp 14243 46
all 14244
imp 14245 46
imp 14246 46
all 14247
imp 14248 46
imp 14249 46
all 14250
imp 14251 46
imp 14252 46
all 14253
imp 14254 46
imp 14255 46
all 14256
imp 14257 46
imp 14258 46
all 14259
imp 14260 46
imp 14261 46
all 14262
imp 14263 46
imp 14264 46
all 14265
imp 14266 46
imp 14267 46
all 14268
imp 14269 46
imp 14270 46
all 14271
imp 14272 46
imp 14273 46
all 14274
imp 14275 46
imp 14276 46
all 14277
imp 14278 46
spec 13837 354 3690
* 4334 4496
* 4496 4334
+ 14281 14282
+ 13412 14283
+ 14284 4
* 4334 4334
+ 13846 14286
+ 13408 14287
+ 14288 1
= 14285 14289
* 4658 4334
+ 13851 14291
* 4334 4658
+ 13853 14293
+ 14292 14294
+ 14295 14283
+ 14296 11
* 4820 4334
+ 13842 14298
* 4334 4820
+ 14300 13841
+ 14299 14301
+ 14302 14287
+ 14303 8
= 14297 14304
imp 14305 46
imp 14290 14306
imp 14307 46
* 8 4334
+ 13873 14309
+ 13444 14310
+ 14311 3846
* 11 4334
+ 13869 14313
+ 13449 14314
+ 14315 3855
= 14312 14316
* 4 4334
+ 13883 14318
+ 14319 13439
+ 14320 14310
+ 14321 3866
* 1 4334
+ 13878 14323
+ 14324 13435
+ 14325 14314
+ 14326 3876
= 14322 14327
imp 14328 46
imp 14317 14329
imp 14330 46
imp 14331 46
imp 14308 14332
imp 14333 46
imp 14334 46
all 14335
imp 14336 46
imp 14337 46
all 14338
imp 14339 46
imp 14340 46
all 14341
imp 14342 46
imp 14343 46
all 14344
imp 14345 46
* 3971 8
+ 14347 13911
+ 13485 14348
+ 14349 15
* 3971 11
+ 13907 14351
+ 13491 14352
+ 14353 24
= 14350 14354
* 3971 4
+ 13921 14356
+ 13479 14357
+ 14358 14348
+ 14359 15
* 3971 1
+ 14361 13916
+ 13474 14362
+ 14363 14352
+ 14364 15
= 14360 14365
imp 14366 46
imp 14355 14367
imp 14368 46
imp 14369 46
all 14370
imp 14371 46
imp 14372 46
all 14373
imp 14374 46
imp 14375 46
all 14376
imp 14377 46
imp 14378 46
all 14379
imp 14380 46
* 3971 3986
* 3973 3984
+ 14382 14383
+ 13519 14384
+ 14385 7300
* 3971 3984
+ 13947 14387
+ 13514 14388
+ 14389 7462
= 14386 14390
* 3966 3984
+ 13952 14392
* 3971 3979
+ 13954 14394
+ 14393 14395
+ 14396 14384
+ 14397 6976
* 3968 3984
+ 13943 14399
+ 13976 13942
+ 14400 14401
+ 14402 14388
+ 14403 7138
= 14398 14404
imp 14405 46
imp 14391 14406
imp 14407 46
* 3979 3979
+ 13971 14409
* 348 3986
* 3986 348
+ 14411 14412
+ 14410 14413
+ 14414 4
* 3979 3981
* 3981 3979
+ 14416 14417
* 3986 3986
+ 14419 3894
+ 14418 14420
+ 14421 1
= 14415 14422
* 3981 3986
* 3979 348
+ 14424 14425
* 3986 3981
* 348 3979
+ 14427 14428
+ 14426 14429
+ 14430 14413
+ 14431 11
* 3979 3986
+ 14433 13982
* 3986 3979
+ 13985 14435
+ 14434 14436
+ 14437 14420
+ 14438 8
= 14432 14439
imp 14440 46
imp 14423 14441
imp 14442 46
* 4 3979
+ 14009 14444
* 11 3986
+ 14446 713
+ 14445 14447
+ 14448 354
* 1 3979
+ 14004 14450
* 8 3986
+ 14452 729
+ 14451 14453
+ 14454 352
= 14449 14455
* 1 3986
+ 14457 744
* 11 3979
+ 14021 14459
+ 14458 14460
+ 14461 14447
+ 14462 359
* 4 3986
+ 14464 762
* 8 3979
+ 14015 14466
+ 14465 14467
+ 14468 14453
+ 14469 357
= 14463 14470
imp 14471 46
imp 14456 14472
imp 14473 46
imp 14474 46
imp 14443 14475
imp 14476 46
imp 14477 46
all 14478
imp 14479 46
imp 14480 46
all 14481
imp 14482 46
imp 14483 46
all 14484
imp 14485 46
imp 14486 46
all 14487
imp 14488 46
+ 3866 15
= 14045 14490
imp 14491 46
imp 13608 14492
imp 14493 46
imp 14494 46
+ 1232 3979
+ 1236 3981
= 14496 14497
+ 1248 3986
= 4005 14499
imp 14500 46
imp 14498 14501
imp 14502 46
imp 14503 46
all 14504
imp 14505 46
imp 14506 46
all 14507
imp 14508 46
imp 14509 46
all 14510
imp 14511 46
imp 14512 46
all 14513
imp 14514 46
imp 14515 46
* 3 3966
+ 14076 14517
* 7 3973
+ 14519 706
+ 14518 14520
+ 14521 2451
+ 14522 15
* 0 3966
+ 14070 14524
* 10 3973
+ 14526 722
+ 14525 14527
+ 14528 2460
+ 14529 24
= 14523 14530
* 0 3973
+ 14532 736
* 7 3966
+ 14090 14534
+ 14533 14535
+ 14536 14520
+ 14537 2471
+ 14538 15
* 3 3973
+ 14540 754
* 10 3966
+ 14083 14542
+ 14541 14543
+ 14544 14527
+ 14545 2481
+ 14546 15
= 14539 14547
imp 14548 46
imp 14531 14549
imp 14550 46
imp 14551 46
all 14552
imp 14553 46
imp 14554 46
all 14555
imp 14556 46
imp 14557 46
all 14558
imp 14559 46
imp 14560 46
all 14561
imp 14562 46
imp 14563 46
all 14564
imp 14565 46
imp 14566 46
all 14567
imp 14568 46
imp 14569 46
all 14570
imp 14571 46
imp 14572 46
all 14573
imp 14574 46
* 1141 3971
+ 10105 14576
+ 13689 14577
* 3981 14578
+ 14124 10107
+ 13694 14580
* 3979 14581
+ 14579 14582
+ 14136 10107
+ 14584 13685
+ 14585 14577
* 3984 14586
* 1138 3971
+ 10105 14588
+ 14589 13682
+ 14590 14580
* 3986 14591
+ 14587 14592
+ 14583 14593
+ 4075 14594
* 3979 14578
* 3981 14581
+ 14596 14597
* 3986 14586
* 3984 14591
+ 14599 14600
+ 14598 14601
+ 4120 14602
= 14595 14603
* 3981 14586
* 3979 14591
+ 14605 14606
* 3986 14578
* 3984 14581
+ 14608 14609
+ 14607 14610
+ 14611 14593
+ 4146 14612
* 3979 14586
* 3981 14591
+ 14614 14615
* 3984 14578
* 3986 14581
+ 14617 14618
+ 14616 14619
+ 14620 14601
+ 4172 14621
= 14613 14622
imp 14623 46
imp 14604 14624
imp 14625 46
imp 14626 46
imp 14575 14627
imp 14628 46
imp 14629 46
imp 3519 14630
imp 14631 46
imp 14632 46
imp 14516 14633
imp 14634 46
imp 14635 46
imp 14495 14636
imp 14637 46
imp 14638 46
imp 7488 14639
imp 14640 46
imp 14641 46
imp 61 14642
imp 14643 46
imp 14644 46
imp 601 14645
imp 14646 46
imp 14647 46
imp 7479 14648
imp 14649 46
imp 14650 46
imp 3965 14651
imp 14652 46
imp 14653 46
imp 14489 14654
imp 14655 46
imp 14656 46
imp 14408 14657
imp 14658 46
imp 14659 46
imp 14381 14660
imp 14661 46
imp 14662 46
imp 14346 14663
imp 14664 46
imp 14665 46
all 14666
imp 14667 46
imp 14668 46
all 14669
imp 14670 46
imp 14671 46
all 14672
imp 14673 46
imp 14674 46
all 14675
imp 14676 46
imp 14677 46
all 14678
imp 14679 46
imp 14680 46
all 14681
imp 14682 46
imp 14683 46
all 14684
imp 14685 46
imp 14686 46
all 14687
imp 14688 46
imp 14689 46
all 14690
imp 14691 46
imp 14692 46
all 14693
imp 14694 46
imp 14695 46
all 14696
imp 14697 46
imp 14698 46
all 14699
imp 14700 46
imp 14701 46
all 14702
imp 14703 46
imp 14704 46
all 14705
imp 14706 46
imp 14707 46
all 14708
imp 14709 46
imp 14710 46
all 14711
imp 14712 46
imp 14713 46
all 14714
imp 14715 46
imp 14716 46
all 14717
imp 14718 46
imp 14719 46
all 14720
imp 14721 46
imp 14722 46
all 14723
imp 14724 46
imp 14725 46
all 14726
imp 14727 46
spec 14277 357 3690
* 3855 4334
* 4334 3855
+ 14730 14731
+ 13847 14732
+ 14733 4
* 3855 3855
+ 14286 14735
+ 13843 14736
+ 14737 1
= 14734 14738
* 4496 3855
+ 14291 14740
* 3855 4496
+ 14293 14742
+ 14741 14743
+ 14744 14732
+ 14745 11
* 4658 3855
+ 14282 14747
* 3855 4658
+ 14749 14281
+ 14748 14750
+ 14751 14736
+ 14752 8
= 14746 14753
imp 14754 46
imp 14739 14755
imp 14756 46
* 8 3855
+ 14313 14758
+ 13879 14759
+ 14760 3876
* 11 3855
+ 14309 14762
+ 13884 14763
+ 14764 3846
= 14761 14765
* 4 3855
+ 14323 14767
+ 14768 13874
+ 14769 14759
+ 14770 3968
* 1 3855
+ 14318 14772
+ 14773 13870
+ 14774 14763
+ 14775 3866
= 14771 14776
imp 14777 46
imp 14766 14778
imp 14779 46
imp 14780 46
imp 14757 14781
imp 14782 46
imp 14783 46
all 14784
imp 14785 46
imp 14786 46
all 14787
imp 14788 46
imp 14789 46
all 14790
imp 14791 46
imp 14792 46
all 14793
imp 14794 46
* 3981 8
+ 14796 14351
+ 13917 14797
+ 14798 15
* 3981 11
+ 14347 14800
+ 13922 14801
+ 14802 24
= 14799 14803
* 3981 4
+ 14361 14805
+ 13912 14806
+ 14807 14797
+ 14808 15
* 3981 1
+ 14810 14356
+ 13908 14811
+ 14812 14801
+ 14813 15
= 14809 14814
imp 14815 46
imp 14804 14816
imp 14817 46
imp 14818 46
all 14819
imp 14820 46
imp 14821 46
all 14822
imp 14823 46
imp 14824 46
all 14825
imp 14826 46
imp 14827 46
all 14828
imp 14829 46
* 3981 3984
* 3971 8112
+ 14831 14832
+ 13948 14833
+ 14834 7138
* 3981 8112
+ 14387 14836
+ 13944 14837
+ 14838 7300
= 14835 14839
* 3973 8112
+ 14392 14841
+ 14394 14424
+ 14842 14843
+ 14844 14833
+ 14845 6814
* 3966 8112
+ 14383 14847
+ 14417 14382
+ 14848 14849
+ 14850 14837
+ 14851 6976
= 14846 14852
imp 14853 46
imp 14840 14854
imp 14855 46
+ 14409 14419
* 8112 3984
* 3984 8112
+ 14858 14859
+ 14857 14860
+ 14861 4
+ 14435 14433
* 3984 3984
* 8112 8112
+ 14864 14865
+ 14863 14866
+ 14867 1
= 14862 14868
* 3979 3984
* 3986 8112
+ 14870 14871
* 3984 3979
* 8112 3986
+ 14873 14874
+ 14872 14875
+ 14876 14860
+ 14877 11
* 3986 3984
* 3979 8112
+ 14879 14880
* 8112 3979
* 3984 3986
+ 14882 14883
+ 14881 14884
+ 14885 14866
+ 14886 8
= 14878 14887
imp 14888 46
imp 14869 14889
imp 14890 46
+ 14450 14464
* 11 3984
* 8 8112
+ 14893 14894
+ 14892 14895
+ 14896 354
+ 14444 14457
* 8 3984
* 11 8112
+ 14899 14900
+ 14898 14901
+ 14902 352
= 14897 14903
* 1 3984
* 4 8112
+ 14905 14906
+ 14466 14446
+ 14907 14908
+ 14909 14895
+ 14910 359
* 4 3984
* 1 8112
+ 14912 14913
+ 14459 14452
+ 14914 14915
+ 14916 14901
+ 14917 357
= 14911 14918
imp 14919 46
imp 14904 14920
imp 14921 46
imp 14922 46
imp 14891 14923
imp 14924 46
imp 14925 46
all 14926
imp 14927 46
imp 14928 46
all 14929
imp 14930 46
imp 14931 46
all 14932
imp 14933 46
imp 14934 46
all 14935
imp 14936 46
+ 3968 15
= 14490 14938
imp 14939 46
imp 14046 14940
imp 14941 46
imp 14942 46
+ 1232 3986
+ 1236 3979
= 14944 14945
+ 1242 8112
+ 1248 3984
= 14947 14948
imp 14949 46
imp 14946 14950
imp 14951 46
imp 14952 46
all 14953
imp 14954 46
imp 14955 46
all 14956
imp 14957 46
imp 14958 46
all 14959
imp 14960 46
imp 14961 46
all 14962
imp 14963 46
imp 14964 46
+ 14524 14540
* 7 3971
* 10 3981
+ 14967 14968
+ 14966 14969
+ 14970 2451
+ 14971 15
+ 14517 14532
* 10 3971
* 7 3981
+ 14974 14975
+ 14973 14976
+ 14977 2460
+ 14978 24
= 14972 14979
* 0 3971
* 3 3981
+ 14981 14982
+ 14542 14519
+ 14983 14984
+ 14985 14969
+ 14986 2471
+ 14987 15
* 3 3971
* 0 3981
+ 14989 14990
+ 14534 14526
+ 14991 14992
+ 14993 14976
+ 14994 2481
+ 14995 15
= 14988 14996
imp 14997 46
imp 14980 14998
imp 14999 46
imp 15000 46
all 15001
imp 15002 46
imp 15003 46
all 15004
imp 15005 46
imp 15006 46
all 15007
imp 15008 46
imp 15009 46
all 15010
imp 15011 46
imp 15012 46
all 15013
imp 15014 46
imp 15015 46
all 15016
imp 15017 46
imp 15018 46
all 15019
imp 15020 46
imp 15021 46
all 15022
imp 15023 46
* 1141 3981
+ 10107 15025
+ 14132 15026
* 3979 15027
+ 14576 10128
+ 14137 15029
* 3986 15030
+ 15028 15031
+ 14588 10128
+ 15033 14128
+ 15034 15026
* 8112 15035
* 1138 3981
+ 10107 15037
+ 15038 14125
+ 15039 15029
* 3984 15040
+ 15036 15041
+ 15032 15042
+ 4075 15043
* 3986 15027
* 3979 15030
+ 15045 15046
* 3984 15035
* 8112 15040
+ 15048 15049
+ 15047 15050
+ 4120 15051
= 15044 15052
* 3979 15035
* 3986 15040
+ 15054 15055
* 3984 15027
* 8112 15030
+ 15057 15058
+ 15056 15059
+ 15060 15042
+ 4146 15061
* 3986 15035
* 3979 15040
+ 15063 15064
* 8112 15027
* 3984 15030
+ 15066 15067
+ 15065 15068
+ 15069 15050
+ 4172 15070
= 15062 15071
imp 15072 46
imp 15053 15073
imp 15074 46
imp 15075 46
imp 15024 15076
imp 15077 46
imp 15078 46
imp 3519 15079
imp 15080 46
imp 15081 46
imp 14965 15082
imp 15083 46
imp 15084 46
imp 14943 15085
imp 15086 46
imp 15087 46
imp 7326 15088
imp 15089 46
imp 15090 46
imp 61 15091
imp 15092 46
imp 15093 46
imp 601 15094
imp 15095 46
imp 15096 46
imp 7317 15097
imp 15098 46
imp 15099 46
imp 3965 15100
imp 15101 46
imp 15102 46
imp 14937 15103
imp 15104 46
imp 15105 46
imp 14856 15106
imp 15107 46
imp 15108 46
imp 14830 15109
imp 15110 46
imp 15111 46
imp 14795 15112
imp 15113 46
imp 15114 46
all 15115
imp 15116 46
imp 15117 46
all 15118
imp 15119 46
imp 15120 46
all 15121
imp 15122 46
imp 15123 46
all 15124
imp 15125 46
imp 15126 46
all 15127
imp 15128 46
imp 15129 46
all 15130
imp 15131 46
imp 15132 46
all 15133
imp 15134 46
imp 15135 46
all 15136
imp 15137 46
imp 15138 46
all 15139
imp 15140 46
imp 15141 46
all 15142
imp 15143 46
imp 15144 46
all 15145
imp 15146 46
imp 15147 46
all 15148
imp 15149 46
imp 15150 46
all 15151
imp 15152 46
imp 15153 46
all 15154
imp 15155 46
imp 15156 46
all 15157
imp 15158 46
imp 15159 46
all 15160
imp 15161 46
imp 15162 46
all 15163
imp 15164 46
imp 15165 46
all 15166
imp 15167 46
imp 15168 46
all 15169
imp 15170 46
imp 15171 46
all 15172
imp 15173 46
spec 14726 359 3690
* 3846 3855
* 3855 3846
+ 15176 15177
+ 14287 15178
+ 15179 4
* 3846 3846
+ 14735 15181
+ 14283 15182
+ 15183 1
= 15180 15184
* 4334 3846
+ 14740 15186
* 3846 4334
+ 14742 15188
+ 15187 15189
+ 15190 15178
+ 15191 11
* 4496 3846
+ 14731 15193
* 3846 4496
+ 15195 14730
+ 15194 15196
+ 15197 15182
+ 15198 8
= 15192 15199
imp 15200 46
imp 15185 15201
imp 15202 46
* 8 3846
+ 14762 15204
+ 14319 15205
+ 15206 3866
* 11 3846
+ 14758 15208
+ 14324 15209
+ 15210 3876
= 15207 15211
* 4 3846
+ 14772 15213
+ 15214 14314
+ 15215 15205
+ 15216 3966
* 1 3846
+ 14767 15218
+ 15219 14310
+ 15220 15209
+ 15221 3968
= 15217 15222
imp 15223 46
imp 15212 15224
imp 15225 46
imp 15226 46
imp 15203 15227
imp 15228 46
imp 15229 46
all 15230
imp 15231 46
imp 15232 46
all 15233
imp 15234 46
imp 15235 46
all 15236
imp 15237 46
imp 15238 46
all 15239
imp 15240 46
* 3979 8
+ 15242 14800
+ 14357 15243
+ 15244 15
* 3979 11
+ 14796 15246
+ 14362 15247
+ 15248 24
= 15245 15249
* 3979 4
+ 14810 15251
+ 14352 15252
+ 15253 15243
+ 15254 15
* 3979 1
+ 15256 14805
+ 14348 15257
+ 15258 15247
+ 15259 15
= 15255 15260
imp 15261 46
imp 15250 15262
imp 15263 46
imp 15264 46
all 15265
imp 15266 46
imp 15267 46
all 15268
imp 15269 46
imp 15270 46
all 15271
imp 15272 46
imp 15273 46
all 15274
imp 15275 46
v n43
* 3981 15277
+ 14880 15278
+ 14388 15279
+ 15280 6976
* 3979 15277
+ 14836 15282
+ 14384 15283
+ 15284 7138
= 15281 15285
* 3971 15277
+ 14841 15287
+ 14424 14870
+ 15288 15289
+ 15290 15279
+ 15291 6652
* 3973 15277
+ 14832 15293
+ 14433 14831
+ 15294 15295
+ 15296 15283
+ 15297 6814
= 15292 15298
imp 15299 46
imp 15286 15300
imp 15301 46
+ 14419 14864
* 15277 8112
* 8112 15277
+ 15304 15305
+ 15303 15306
+ 15307 4
+ 14883 14879
* 15277 15277
+ 14865 15310
+ 15309 15311
+ 15312 1
= 15308 15313
* 3984 15277
+ 14871 15315
* 15277 3984
+ 14874 15317
+ 15316 15318
+ 15319 15306
+ 15320 11
* 3986 15277
+ 14859 15322
* 15277 3986
+ 15324 14858
+ 15323 15325
+ 15326 15311
+ 15327 8
= 15321 15328
imp 15329 46
imp 15314 15330
imp 15331 46
+ 14457 14912
* 8 15277
+ 14900 15334
+ 15333 15335
+ 15336 354
+ 14464 14905
* 11 15277
+ 14894 15339
+ 15338 15340
v n42
+ 15341 15342
= 15337 15343
* 4 15277
+ 14913 15345
+ 14452 14893
+ 15346 15347
+ 15348 15335
+ 15349 359
* 1 15277
+ 14906 15351
+ 14446 14899
+ 15352 15353
+ 15354 15340
+ 15355 357
= 15350 15356
imp 15357 46
imp 15344 15358
imp 15359 46
imp 15360 46
imp 15332 15361
imp 15362 46
imp 15363 46
all 15364
imp 15365 46
imp 15366 46
all 15367
imp 15368 46
imp 15369 46
all 15370
imp 15371 46
imp 15372 46
all 15373
imp 15374 46
* 3693 217
+ 15376 540
+ 15377 544
+ 15378 6328
* 3693 219
+ 547 15380
+ 15381 552
+ 15382 6490
= 15379 15383
* 3693 222
+ 15385 557
+ 15386 561
+ 15387 544
+ 15388 5954
* 3693 224
+ 565 15390
+ 15391 570
+ 15392 552
+ 15393 6166
= 15389 15394
imp 15395 46
imp 15384 15396
imp 15397 46
+ 3966 15
= 14938 15399
imp 15400 46
imp 14491 15401
imp 15402 46
imp 15403 46
+ 1232 3984
+ 1236 3986
= 15405 15406
+ 1242 15277
+ 1248 8112
= 15408 15409
imp 15410 46
imp 15407 15411
imp 15412 46
imp 15413 46
all 15414
imp 15415 46
imp 15416 46
all 15417
imp 15418 46
imp 15419 46
all 15420
imp 15421 46
imp 15422 46
all 15423
imp 15424 46
imp 15425 46
+ 14532 14989
* 10 3979
+ 14975 15428
+ 15427 15429
+ 15430 2451
+ 15431 15
+ 14540 14981
* 7 3979
+ 14968 15434
+ 15433 15435
+ 15436 2460
+ 15437 24
= 15432 15438
* 3 3979
+ 14990 15440
+ 14526 14967
+ 15441 15442
+ 15443 15429
+ 15444 2471
+ 15445 15
* 0 3979
+ 14982 15447
+ 14519 14974
+ 15448 15449
+ 15450 15435
+ 15451 2481
+ 15452 15
= 15446 15453
imp 15454 46
imp 15439 15455
imp 15456 46
imp 15457 46
all 15458
imp 15459 46
imp 15460 46
all 15461
imp 15462 46
imp 15463 46
all 15464
imp 15465 46
imp 15466 46
all 15467
imp 15468 46
imp 15469 46
all 15470
imp 15471 46
imp 15472 46
all 15473
imp 15474 46
imp 15475 46
all 15476
imp 15477 46
imp 15478 46
all 15479
imp 15480 46
* 1212 3693
+ 15482 4062
+ 15483 4066
+ 15484 4074
* 1141 3979
+ 10128 15486
+ 14584 15487
* 3986 15488
+ 15025 10111
+ 14589 15490
* 3984 15491
+ 15489 15492
+ 15037 10111
+ 15494 14580
+ 15495 15487
* 15277 15496
* 1138 3979
+ 10128 15498
+ 15499 14577
+ 15500 15490
* 8112 15501
+ 15497 15502
+ 15493 15503
+ 15485 15504
* 1202 3693
+ 15506 4107
+ 15507 4111
+ 15508 4119
* 3984 15488
* 3986 15491
+ 15510 15511
* 8112 15496
* 15277 15501
+ 15513 15514
+ 15512 15515
+ 15509 15516
= 15505 15517
* 1225 3693
+ 15519 4134
+ 4132 15520
+ 15521 4066
+ 15522 4145
* 3986 15496
* 3984 15501
+ 15524 15525
* 8112 15488
* 15277 15491
+ 15527 15528
+ 15526 15529
+ 15530 15503
+ 15523 15531
* 1219 3693
+ 15533 4160
+ 4158 15534
+ 15535 4111
+ 15536 4171
* 3984 15496
* 3986 15501
+ 15538 15539
* 15277 15488
* 8112 15491
+ 15541 15542
+ 15540 15543
+ 15544 15515
+ 15537 15545
= 15532 15546
imp 15547 46
imp 15518 15548
imp 15549 46
imp 15550 46
imp 15481 15551
imp 15552 46
imp 15553 46
imp 3519 15554
imp 15555 46
imp 15556 46
imp 15426 15557
imp 15558 46
imp 15559 46
imp 15404 15560
imp 15561 46
imp 15562 46
imp 7164 15563
imp 15564 46
imp 15565 46
imp 61 15566
imp 15567 46
imp 15568 46
imp 601 15569
imp 15570 46
imp 15571 46
imp 15398 15572
imp 15573 46
imp 15574 46
imp 3965 15575
imp 15576 46
imp 15577 46
imp 15375 15578
imp 15579 46
imp 15580 46
imp 15302 15581
imp 15582 46
imp 15583 46
imp 15276 15584
imp 15585 46
imp 15586 46
imp 15241 15587
imp 15588 46
imp 15589 46
all 15590
imp 15591 46
imp 15592 46
all 15593
imp 15594 46
imp 15595 46
all 15596
imp 15597 46
imp 15598 46
all 15599
imp 15600 46
imp 15601 46
all 15602
imp 15603 46
imp 15604 46
all 15605
imp 15606 46
imp 15607 46
all 15608
imp 15609 46
imp 15610 46
all 15611
imp 15612 46
imp 15613 46
all 15614
imp 15615 46
imp 15616 46
all 15617
imp 15618 46
imp 15619 46
all 15620
imp 15621 46
imp 15622 46
all 15623
imp 15624 46
imp 15625 46
all 15626
imp 15627 46
imp 15628 46
all 15629
imp 15630 46
imp 15631 46
all 15632
imp 15633 46
imp 15634 46
all 15635
imp 15636 46
imp 15637 46
all 15638
imp 15639 46
imp 15640 46
all 15641
imp 15642 46
imp 15643 46
all 15644
imp 15645 46
spec 15172 327 3690
* 3876 3846
+ 15648 12301
+ 14736 15649
+ 15650 4
* 3876 3876
+ 15181 15652
+ 14732 15653
+ 15654 1
= 15651 15655
+ 15186 12294
* 3876 3855
+ 15188 15658
+ 15657 15659
+ 15660 15649
+ 15661 11
+ 15177 12286
* 3876 4334
+ 15664 15176
+ 15663 15665
+ 15666 15653
+ 15667 8
= 15662 15668
imp 15669 46
imp 15656 15670
imp 15671 46
* 8 3876
+ 15208 15673
+ 14768 15674
+ 15675 3968
* 11 3876
+ 15204 15677
+ 14773 15678
+ 15679 3866
= 15676 15680
* 4 3876
+ 15218 15682
+ 15683 14763
+ 15684 15674
+ 15685 3973
* 1 3876
+ 15213 15687
+ 15688 14759
+ 15689 15678
+ 15690 3966
= 15686 15691
imp 15692 46
imp 15681 15693
imp 15694 46
imp 15695 46
imp 15672 15696
imp 15697 46
imp 15698 46
all 15699
imp 15700 46
imp 15701 46
all 15702
imp 15703 46
imp 15704 46
all 15705
imp 15706 46
imp 15707 46
all 15708
imp 15709 46
* 3986 8
+ 15711 15246
+ 14806 15712
+ 15713 15
* 3986 11
+ 15242 15715
+ 14811 15716
+ 15717 24
= 15714 15718
* 3986 4
+ 15256 15720
+ 14801 15721
+ 15722 15712
+ 15723 15
* 3986 1
+ 15725 15251
+ 14797 15726
+ 15727 15716
+ 15728 15
= 15724 15729
imp 15730 46
imp 15719 15731
imp 15732 46
imp 15733 46
all 15734
imp 15735 46
imp 15736 46
all 15737
imp 15738 46
imp 15739 46
all 15740
imp 15741 46
imp 15742 46
all 15743
imp 15744 46
* 3979 15342
+ 15322 15746
+ 14837 15747
+ 15748 6814
* 3986 15342
+ 15282 15750
+ 14833 15751
+ 15752 6976
= 15749 15753
* 3981 15342
+ 15287 15755
+ 15756 14872
+ 15757 15747
+ 15758 6490
* 3971 15342
+ 15278 15760
+ 15761 14881
+ 15762 15751
+ 15763 6652
= 15759 15764
imp 15765 46
imp 15754 15766
imp 15767 46
* 15342 15277
* 15277 15342
+ 15769 15770
+ 14866 15771
+ 15772 4
* 15342 15342
+ 15310 15774
+ 14860 15775
+ 15776 1
= 15773 15777
* 8112 15342
+ 15315 15779
* 15342 8112
+ 15317 15781
+ 15780 15782
+ 15783 15771
+ 15784 11
* 3984 15342
+ 15305 15786
* 15342 3984
+ 15788 15304
+ 15787 15789
+ 15790 15775
+ 15791 8
= 15785 15792
imp 15793 46
imp 15778 15794
imp 15795 46
* 8 15342
+ 15339 15797
+ 14907 15798
v n40
+ 15799 15800
* 11 15342
+ 15334 15802
+ 14914 15803
v n41
+ 15804 15805
= 15801 15806
* 4 15342
+ 15351 15808
+ 15809 14901
+ 15810 15798
+ 15811 359
* 1 15342
+ 15345 15813
+ 15814 14895
+ 15815 15803
+ 15816 357
= 15812 15817
imp 15818 46
imp 15807 15819
imp 15820 46
imp 15821 46
imp 15796 15822
imp 15823 46
imp 15824 46
all 15825
imp 15826 46
imp 15827 46
all 15828
imp 15829 46
imp 15830 46
all 15831
imp 15832 46
imp 15833 46
all 15834
imp 15835 46
* 3697 217
* 3696 219
+ 15837 15838
+ 15839 544
+ 15840 6166
* 3696 217
* 3697 219
+ 15842 15843
+ 15844 552
+ 15845 6328
= 15841 15846
* 3697 222
* 3696 224
+ 15848 15849
+ 15850 561
+ 15851 544
+ 15852 5792
* 3696 222
* 3697 224
+ 15854 15855
+ 15856 570
+ 15857 552
+ 15858 5954
= 15853 15859
imp 15860 46
imp 15847 15861
imp 15862 46
+ 3973 15
= 15399 15864
imp 15865 46
imp 14939 15866
imp 15867 46
imp 15868 46
+ 1232 8112
+ 1236 3984
= 15870 15871
+ 1242 15342
+ 1248 15277
= 15873 15874
imp 15875 46
imp 15872 15876
imp 15877 46
imp 15878 46
all 15879
imp 15880 46
imp 15881 46
all 15882
imp 15883 46
imp 15884 46
all 15885
imp 15886 46
imp 15887 46
all 15888
imp 15889 46
imp 15890 46
* 10 3986
+ 15434 15892
+ 14983 15893
+ 15894 2451
+ 15895 15
* 7 3986
+ 15428 15897
+ 14991 15898
+ 15899 2460
+ 15900 24
= 15896 15901
* 3 3986
+ 15447 15903
+ 15904 14976
+ 15905 15893
+ 15906 2471
+ 15907 15
* 0 3986
+ 15440 15909
+ 15910 14969
+ 15911 15898
+ 15912 2481
+ 15913 15
= 15908 15914
imp 15915 46
imp 15902 15916
imp 15917 46
imp 15918 46
all 15919
imp 15920 46
imp 15921 46
all 15922
imp 15923 46
imp 15924 46
all 15925
imp 15926 46
imp 15927 46
all 15928
imp 15929 46
imp 15930 46
all 15931
imp 15932 46
imp 15933 46
all 15934
imp 15935 46
imp 15936 46
all 15937
imp 15938 46
imp 15939 46
all 15940
imp 15941 46
* 1212 3697
* 1202 3696
+ 15943 15944
+ 15945 4066
+ 15946 4074
* 1141 3986
+ 10111 15948
+ 15033 15949
* 3984 15950
+ 15486 10132
+ 15038 15952
* 8112 15953
+ 15951 15954
+ 15498 10132
+ 15956 15029
+ 15957 15949
* 15342 15958
* 1138 3986
+ 10111 15960
+ 15961 15026
+ 15962 15952
* 15277 15963
+ 15959 15964
+ 15955 15965
+ 15947 15966
* 1202 3697
* 1212 3696
+ 15968 15969
+ 15970 4111
+ 15971 4119
* 8112 15950
* 3984 15953
+ 15973 15974
* 15277 15958
* 15342 15963
+ 15976 15977
+ 15975 15978
+ 15972 15979
= 15967 15980
* 1225 3697
* 1219 3696
+ 15982 15983
+ 4132 15984
+ 15985 4066
+ 15986 4145
* 3984 15958
* 8112 15963
+ 15988 15989
* 15277 15950
* 15342 15953
+ 15991 15992
+ 15990 15993
+ 15994 15965
+ 15987 15995
* 1219 3697
* 1225 3696
+ 15997 15998
+ 4158 15999
+ 16000 4111
+ 16001 4171
* 8112 15958
* 3984 15963
+ 16003 16004
* 15342 15950
* 15277 15953
+ 16006 16007
+ 16005 16008
+ 16009 15978
+ 16002 16010
= 15996 16011
imp 16012 46
imp 15981 16013
imp 16014 46
imp 16015 46
imp 15942 16016
imp 16017 46
imp 16018 46
imp 3519 16019
imp 16020 46
imp 16021 46
imp 15891 16022
imp 16023 46
imp 16024 46
imp 15869 16025
imp 16026 46
imp 16027 46
imp 7002 16028
imp 16029 46
imp 16030 46
imp 61 16031
imp 16032 46
imp 16033 46
imp 601 16034
imp 16035 46
imp 16036 46
imp 15863 16037
imp 16038 46
imp 16039 46
imp 3965 16040
imp 16041 46
imp 16042 46
imp 15836 16043
imp 16044 46
imp 16045 46
imp 15768 16046
imp 16047 46
imp 16048 46
imp 15745 16049
imp 16050 46
imp 16051 46
imp 15710 16052
imp 16053 46
imp 16054 46
all 16055
imp 16056 46
imp 16057 46
all 16058
imp 16059 46
imp 16060 46
all 16061
imp 16062 46
imp 16063 46
all 16064
imp 16065 46
imp 16066 46
all 16067
imp 16068 46
imp 16069 46
all 16070
imp 16071 46
imp 16072 46
all 16073
imp 16074 46
imp 16075 46
all 16076
imp 16077 46
imp 16078 46
all 16079
imp 16080 46
imp 16081 46
all 16082
imp 16083 46
imp 16084 46
all 16085
imp 16086 46
imp 16087 46
all 16088
imp 16089 46
imp 16090 46
all 16091
imp 16092 46
imp 16093 46
all 16094
imp 16095 46
imp 16096 46
all 16097
imp 16098 46
imp 16099 46
all 16100
imp 16101 46
imp 16102 46
all 16103
imp 16104 46
imp 16105 46
all 16106
imp 16107 46
spec 15644 329 3690
* 3866 3876
+ 16110 12616
+ 15182 16111
+ 16112 4
* 3866 3866
+ 15652 16114
+ 15178 16115
+ 16116 1
= 16113 16117
+ 12294 12610
* 3866 3846
+ 15658 16120
+ 16119 16121
+ 16122 16111
+ 16123 11
+ 12301 12602
* 3866 3855
+ 16126 15648
+ 16125 16127
+ 16128 16115
+ 16129 8
= 16124 16130
imp 16131 46
imp 16118 16132
imp 16133 46
* 8 3866
+ 15677 16135
+ 15214 16136
+ 16137 3966
* 11 3866
+ 15673 16139
+ 15219 16140
+ 16141 3968
= 16138 16142
* 4 3866
+ 15687 16144
+ 16145 15209
+ 16146 16136
+ 16147 3971
* 1 3866
+ 15682 16149
+ 16150 15205
+ 16151 16140
+ 16152 3973
= 16148 16153
imp 16154 46
imp 16143 16155
imp 16156 46
imp 16157 46
imp 16134 16158
imp 16159 46
imp 16160 46
all 16161
imp 16162 46
imp 16163 46
all 16164
imp 16165 46
imp 16166 46
all 16167
imp 16168 46
imp 16169 46
all 16170
imp 16171 46
* 3984 8
+ 16173 15715
+ 15252 16174
+ 16175 15
* 3984 11
+ 15711 16177
+ 15257 16178
+ 16179 24
= 16176 16180
* 3984 4
+ 15725 16182
+ 15247 16183
+ 16184 16174
+ 16185 15
* 3984 1
+ 16187 15720
+ 15243 16188
+ 16189 16178
+ 16190 15
= 16186 16191
imp 16192 46
imp 16181 16193
imp 16194 46
imp 16195 46
all 16196
imp 16197 46
imp 16198 46
all 16199
imp 16200 46
imp 16201 46
all 16202
imp 16203 46
imp 16204 46
all 16205
imp 16206 46
* 3986 15805
+ 15786 16208
+ 15283 16209
+ 16210 6652
* 3984 15805
+ 15750 16212
+ 15279 16213
+ 16214 6814
= 16211 16215
* 3979 15805
+ 15755 16217
+ 16218 15316
+ 16219 16209
+ 16220 6328
* 3981 15805
+ 15746 16222
+ 16223 15323
+ 16224 16213
+ 16225 6490
= 16221 16226
imp 16227 46
imp 16216 16228
imp 16229 46
* 15805 15342
* 15342 15805
+ 16231 16232
+ 15311 16233
+ 16234 4
* 15805 15805
+ 15774 16236
+ 15306 16237
+ 16238 1
= 16235 16239
* 15277 15805
+ 15779 16241
* 15805 15277
+ 15781 16243
+ 16242 16244
+ 16245 16233
+ 16246 11
* 8112 15805
+ 15770 16248
* 15805 8112
+ 16250 15769
+ 16249 16251
+ 16252 16237
+ 16253 8
= 16247 16254
imp 16255 46
imp 16240 16256
imp 16257 46
* 8 15805
+ 15802 16259
+ 15346 16260
+ 16261 3691
* 11 15805
+ 15797 16263
+ 15352 16264
+ 16265 15800
= 16262 16266
* 4 15805
+ 15813 16268
+ 16269 15340
+ 16270 16260
+ 16271 359
* 1 15805
+ 15808 16273
+ 16274 15335
+ 16275 16264
+ 16276 3693
= 16272 16277
imp 16278 46
imp 16267 16279
imp 16280 46
imp 16281 46
imp 16258 16282
imp 16283 46
imp 16284 46
all 16285
imp 16286 46
imp 16287 46
all 16288
imp 16289 46
imp 16290 46
all 16291
imp 16292 46
imp 16293 46
all 16294
imp 16295 46
* 877 219
+ 15842 16297
* 875 224
+ 542 16299
+ 16298 16300
+ 16301 5954
* 877 217
+ 16303 15838
* 875 222
+ 16305 551
+ 16304 16306
+ 16307 6166
= 16302 16308
* 877 224
+ 15854 16310
* 875 217
+ 16312 560
+ 16311 16313
+ 16314 16300
+ 16315 5630
* 877 222
+ 16317 15849
* 875 219
+ 568 16319
+ 16318 16320
+ 16321 16306
+ 16322 5792
= 16316 16323
imp 16324 46
imp 16309 16325
imp 16326 46
+ 3971 15
= 15864 16328
imp 16329 46
imp 15400 16330
imp 16331 46
imp 16332 46
+ 1232 15277
+ 1236 8112
= 16334 16335
+ 1242 15805
+ 1248 15342
= 16337 16338
imp 16339 46
imp 16336 16340
imp 16341 46
imp 16342 46
all 16343
imp 16344 46
imp 16345 46
all 16346
imp 16347 46
imp 16348 46
all 16349
imp 16350 46
imp 16351 46
all 16352
imp 16353 46
imp 16354 46
* 10 3984
+ 15897 16356
+ 15441 16357
+ 16358 2451
+ 16359 15
* 7 3984
+ 15892 16361
+ 15448 16362
+ 16363 2460
+ 16364 24
= 16360 16365
* 3 3984
+ 15909 16367
+ 16368 15435
+ 16369 16357
+ 16370 2471
+ 16371 15
* 0 3984
+ 15903 16373
+ 16374 15429
+ 16375 16362
+ 16376 2481
+ 16377 15
= 16372 16378
imp 16379 46
imp 16366 16380
imp 16381 46
imp 16382 46
all 16383
imp 16384 46
imp 16385 46
all 16386
imp 16387 46
imp 16388 46
all 16389
imp 16390 46
imp 16391 46
all 16392
imp 16393 46
imp 16394 46
all 16395
imp 16396 46
imp 16397 46
all 16398
imp 16399 46
imp 16400 46
all 16401
imp 16402 46
imp 16403 46
all 16404
imp 16405 46
* 1202 877
+ 15969 16407
* 1219 875
+ 16409 4065
+ 16408 16410
+ 16411 4074
* 1141 3984
+ 10132 16413
+ 15494 16414
* 8112 16415
+ 15948 10134
+ 15499 16417
* 15277 16418
+ 16416 16419
+ 15960 10134
+ 16421 15490
+ 16422 16414
* 15805 16423
* 1138 3984
+ 10132 16425
+ 16426 15487
+ 16427 16417
* 15342 16428
+ 16424 16429
+ 16420 16430
+ 16412 16431
* 1212 877
+ 15944 16433
* 1225 875
+ 16435 4110
+ 16434 16436
+ 16437 4119
* 15277 16415
* 8112 16418
+ 16439 16440
* 15342 16423
* 15805 16428
+ 16442 16443
+ 16441 16444
+ 16438 16445
= 16432 16446
* 1212 875
+ 16448 4131
* 1219 877
+ 15998 16450
+ 16449 16451
+ 16452 16410
+ 16453 4145
* 8112 16423
* 15277 16428
+ 16455 16456
* 15342 16415
* 15805 16418
+ 16458 16459
+ 16457 16460
+ 16461 16430
+ 16454 16462
* 1202 875
+ 16464 4157
* 1225 877
+ 15983 16466
+ 16465 16467
+ 16468 16436
+ 16469 4171
* 15277 16423
* 8112 16428
+ 16471 16472
* 15805 16415
* 15342 16418
+ 16474 16475
+ 16473 16476
+ 16477 16444
+ 16470 16478
= 16463 16479
imp 16480 46
imp 16447 16481
imp 16482 46
imp 16483 46
imp 16406 16484
imp 16485 46
imp 16486 46
imp 3519 16487
imp 16488 46
imp 16489 46
imp 16355 16490
imp 16491 46
imp 16492 46
imp 16333 16493
imp 16494 46
imp 16495 46
imp 6840 16496
imp 16497 46
imp 16498 46
imp 61 16499
imp 16500 46
imp 16501 46
imp 601 16502
imp 16503 46
imp 16504 46
imp 16327 16505
imp 16506 46
imp 16507 46
imp 3965 16508
imp 16509 46
imp 16510 46
imp 16296 16511
imp 16512 46
imp 16513 46
imp 16230 16514
imp 16515 46
imp 16516 46
imp 16207 16517
imp 16518 46
imp 16519 46
imp 16172 16520
imp 16521 46
imp 16522 46
all 16523
imp 16524 46
imp 16525 46
all 16526
imp 16527 46
imp 16528 46
all 16529
imp 16530 46
imp 16531 46
all 16532
imp 16533 46
imp 16534 46
all 16535
imp 16536 46
imp 16537 46
all 16538
imp 16539 46
imp 16540 46
all 16541
imp 16542 46
imp 16543 46
all 16544
imp 16545 46
imp 16546 46
all 16547
imp 16548 46
imp 16549 46
all 16550
imp 16551 46
imp 16552 46
all 16553
imp 16554 46
imp 16555 46
all 16556
imp 16557 46
imp 16558 46
all 16559
imp 16560 46
imp 16561 46
all 16562
imp 16563 46
imp 16564 46
all 16565
imp 16566 46
imp 16567 46
all 16568
imp 16569 46
imp 16570 46
all 16571
imp 16572 46
spec 16106 332 3690
* 3968 3866
+ 16575 12927
+ 15653 16576
+ 16577 4
* 3968 3968
+ 16114 16579
+ 15649 16580
+ 16581 1
= 16578 16582
* 3968 3876
+ 16120 16584
+ 12612 16585
+ 16586 16576
+ 16587 11
* 3968 3846
+ 16589 16110
+ 12618 16590
+ 16591 16580
+ 16592 8
= 16588 16593
imp 16594 46
imp 16583 16595
imp 16596 46
* 8 3968
+ 16139 16598
+ 15683 16599
+ 16600 3973
* 11 3968
+ 16135 16602
+ 15688 16603
+ 16604 3966
= 16601 16605
* 4 3968
+ 16149 16607
+ 16608 15678
+ 16609 16599
+ 16610 3981
* 1 3968
+ 16144 16612
+ 16613 15674
+ 16614 16603
+ 16615 3971
= 16611 16616
imp 16617 46
imp 16606 16618
imp 16619 46
imp 16620 46
imp 16597 16621
imp 16622 46
imp 16623 46
all 16624
imp 16625 46
imp 16626 46
all 16627
imp 16628 46
imp 16629 46
all 16630
imp 16631 46
imp 16632 46
all 16633
imp 16634 46
* 8112 8
+ 16636 16177
+ 15721 16637
+ 16638 15
* 8112 11
+ 16173 16640
+ 15726 16641
+ 16642 24
= 16639 16643
* 8112 4
+ 16187 16645
+ 15716 16646
+ 16647 16637
+ 16648 15
* 8112 1
+ 16650 16182
+ 15712 16651
+ 16652 16641
+ 16653 15
= 16649 16654
imp 16655 46
imp 16644 16656
imp 16657 46
imp 16658 46
all 16659
imp 16660 46
imp 16661 46
all 16662
imp 16663 46
imp 16664 46
all 16665
imp 16666 46
imp 16667 46
all 16668
imp 16669 46
* 3984 15800
+ 16248 16671
+ 15751 16672
+ 16673 6490
* 8112 15800
+ 16212 16675
+ 15747 16676
+ 16677 6652
= 16674 16678
* 3986 15800
+ 16217 16680
+ 16681 15780
+ 16682 16672
+ 16683 6166
* 3979 15800
+ 16208 16685
+ 16686 15787
+ 16687 16676
+ 16688 6328
= 16684 16689
imp 16690 46
imp 16679 16691
imp 16692 46
* 15800 15805
* 15805 15800
+ 16694 16695
+ 15775 16696
+ 16697 4
* 15800 15800
+ 16236 16699
+ 15771 16700
+ 16701 1
= 16698 16702
* 15342 15800
+ 16241 16704
* 15800 15342
+ 16243 16706
+ 16705 16707
+ 16708 16696
+ 16709 11
* 15277 15800
+ 16232 16711
* 15800 15277
+ 16713 16231
+ 16712 16714
+ 16715 16700
+ 16716 8
= 16710 16717
imp 16718 46
imp 16703 16719
imp 16720 46
* 8 15800
+ 16263 16722
+ 15809 16723
+ 16724 3693
* 11 15800
+ 16259 16726
+ 15814 16727
+ 16728 3691
= 16725 16729
* 4 15800
+ 16273 16731
+ 16732 15803
+ 16733 16723
+ 16734 3696
* 1 15800
+ 16268 16736
+ 16737 15798
+ 16738 16727
+ 16739 3697
= 16735 16740
imp 16741 46
imp 16730 16742
imp 16743 46
imp 16744 46
imp 16721 16745
imp 16746 46
imp 16747 46
all 16748
imp 16749 46
imp 16750 46
all 16751
imp 16752 46
imp 16753 46
all 16754
imp 16755 46
imp 16756 46
all 16757
imp 16758 46
+ 16303 16319
* 880 222
* 882 224
+ 16761 16762
+ 16760 16763
+ 16764 5792
+ 16312 16297
* 882 222
* 880 224
+ 16767 16768
+ 16766 16769
+ 16770 5954
= 16765 16771
+ 16317 16299
* 882 217
* 880 219
+ 16774 16775
+ 16773 16776
+ 16777 16763
+ 16778 5468
+ 16305 16310
* 880 217
* 882 219
+ 16781 16782
+ 16780 16783
+ 16784 16769
+ 16785 5630
= 16779 16786
imp 16787 46
imp 16772 16788
imp 16789 46
+ 3981 15
= 16328 16791
imp 16792 46
imp 15865 16793
imp 16794 46
imp 16795 46
+ 1232 15342
+ 1236 15277
= 16797 16798
+ 1242 15800
+ 1248 15805
= 16800 16801
imp 16802 46
imp 16799 16803
imp 16804 46
imp 16805 46
all 16806
imp 16807 46
imp 16808 46
all 16809
imp 16810 46
imp 16811 46
all 16812
imp 16813 46
imp 16814 46
all 16815
imp 16816 46
imp 16817 46
* 10 8112
+ 16361 16819
+ 15904 16820
+ 16821 2451
+ 16822 15
* 7 8112
+ 16356 16824
+ 15910 16825
+ 16826 2460
+ 16827 24
= 16823 16828
* 3 8112
+ 16373 16830
+ 16831 15898
+ 16832 16820
+ 16833 2471
+ 16834 15
* 0 8112
+ 16367 16836
+ 16837 15893
+ 16838 16825
+ 16839 2481
+ 16840 15
= 16835 16841
imp 16842 46
imp 16829 16843
imp 16844 46
imp 16845 46
all 16846
imp 16847 46
imp 16848 46
all 16849
imp 16850 46
imp 16851 46
all 16852
imp 16853 46
imp 16854 46
all 16855
imp 16856 46
imp 16857 46
all 16858
imp 16859 46
imp 16860 46
all 16861
imp 16862 46
imp 16863 46
all 16864
imp 16865 46
imp 16866 46
all 16867
imp 16868 46
+ 16433 16464
* 1219 882
* 1225 880
+ 16871 16872
+ 16870 16873
+ 16874 4074
* 1141 8112
+ 10134 16876
+ 15956 16877
* 15277 16878
+ 16413 10115
+ 15961 16880
* 15342 16881
+ 16879 16882
+ 16425 10115
+ 16884 15952
+ 16885 16877
* 15800 16886
* 1138 8112
+ 10134 16888
+ 16889 15949
+ 16890 16880
* 15805 16891
+ 16887 16892
+ 16883 16893
+ 16875 16894
+ 16407 16448
* 1225 882
* 1219 880
+ 16897 16898
+ 16896 16899
+ 16900 4119
* 15342 16878
* 15277 16881
+ 16902 16903
* 15805 16886
* 15800 16891
+ 16905 16906
+ 16904 16907
+ 16901 16908
= 16895 16909
* 1212 882
* 1202 880
+ 16911 16912
+ 16466 16409
+ 16913 16914
+ 16915 16873
+ 16916 4145
* 15277 16886
* 15342 16891
+ 16918 16919
* 15805 16878
* 15800 16881
+ 16921 16922
+ 16920 16923
+ 16924 16893
+ 16917 16925
* 1202 882
* 1212 880
+ 16927 16928
+ 16450 16435
+ 16929 16930
+ 16931 16899
+ 16932 4171
* 15342 16886
* 15277 16891
+ 16934 16935
* 15800 16878
* 15805 16881
+ 16937 16938
+ 16936 16939
+ 16940 16907
+ 16933 16941
= 16926 16942
imp 16943 46
imp 16910 16944
imp 16945 46
imp 16946 46
imp 16869 16947
imp 16948 46
imp 16949 46
imp 3519 16950
imp 16951 46
imp 16952 46
imp 16818 16953
imp 16954 46
imp 16955 46
imp 16796 16956
imp 16957 46
imp 16958 46
imp 6678 16959
imp 16960 46
imp 16961 46
imp 61 16962
imp 16963 46
imp 16964 46
imp 601 16965
imp 16966 46
imp 16967 46
imp 16790 16968
imp 16969 46
imp 16970 46
imp 3965 16971
imp 16972 46
imp 16973 46
imp 16759 16974
imp 16975 46
imp 16976 46
imp 16693 16977
imp 16978 46
imp 16979 46
imp 16670 16980
imp 16981 46
imp 16982 46
imp 16635 16983
imp 16984 46
imp 16985 46
all 16986
imp 16987 46
imp 16988 46
all 16989
imp 16990 46
imp 16991 46
all 16992
imp 16993 46
imp 16994 46
all 16995
imp 16996 46
imp 16997 46
all 16998
imp 16999 46
imp 17000 46
all 17001
imp 17002 46
imp 17003 46
all 17004
imp 17005 46
imp 17006 46
all 17007
imp 17008 46
imp 17009 46
all 17010
imp 17011 46
imp 17012 46
all 17013
imp 17014 46
imp 17015 46
all 17016
imp 17017 46
imp 17018 46
all 17019
imp 17020 46
imp 17021 46
all 17022
imp 17023 46
imp 17024 46
all 17025
imp 17026 46
imp 17027 46
all 17028
imp 17029 46
imp 17030 46
all 17031
imp 17032 46
spec 16571 334 3690
* 3966 3968
+ 17035 13240
+ 16115 17036
+ 17037 4
* 3966 3966
+ 16579 17039
+ 16111 17040
+ 17041 1
= 17038 17042
* 3966 3866
+ 16584 17044
+ 12921 17045
+ 17046 17036
+ 17047 11
* 3966 3876
+ 17049 16575
+ 12929 17050
+ 17051 17040
+ 17052 8
= 17048 17053
imp 17054 46
imp 17043 17055
imp 17056 46
* 8 3966
+ 16602 17058
+ 16145 17059
+ 17060 3971
* 11 3966
+ 16598 17062
+ 16150 17063
+ 17064 3973
= 17061 17065
* 4 3966
+ 16612 17067
+ 17068 16140
+ 17069 17059
+ 17070 3979
* 1 3966
+ 16607 17072
+ 17073 16136
+ 17074 17063
+ 17075 3981
= 17071 17076
imp 17077 46
imp 17066 17078
imp 17079 46
imp 17080 46
imp 17057 17081
imp 17082 46
imp 17083 46
all 17084
imp 17085 46
imp 17086 46
all 17087
imp 17088 46
imp 17089 46
all 17090
imp 17091 46
imp 17092 46
all 17093
imp 17094 46
* 15277 8
+ 17096 16640
+ 16183 17097
+ 17098 15
* 15277 11
+ 16636 17100
+ 16188 17101
+ 17102 24
= 17099 17103
* 15277 4
+ 16650 17105
+ 16178 17106
+ 17107 17097
+ 17108 15
* 15277 1
+ 17110 16645
+ 16174 17111
+ 17112 17101
+ 17113 15
= 17109 17114
imp 17115 46
imp 17104 17116
imp 17117 46
imp 17118 46
all 17119
imp 17120 46
imp 17121 46
all 17122
imp 17123 46
imp 17124 46
all 17125
imp 17126 46
imp 17127 46
all 17128
imp 17129 46
* 8112 3691
+ 16711 17131
+ 16213 17132
+ 17133 6328
* 15277 3691
+ 16675 17135
+ 16209 17136
+ 17137 6490
= 17134 17138
* 3984 3691
+ 16680 17140
+ 17141 16242
+ 17142 17132
+ 17143 5954
* 3986 3691
+ 16671 17145
+ 17146 16249
+ 17147 17136
+ 17148 6166
= 17144 17149
imp 17150 46
imp 17139 17151
imp 17152 46
* 3691 15800
* 15800 3691
+ 17154 17155
+ 16237 17156
+ 17157 4
+ 16699 3692
+ 16233 17159
+ 17160 1
= 17158 17161
* 15805 3691
+ 16704 17163
* 3691 15805
+ 16706 17165
+ 17164 17166
+ 17167 17156
+ 17168 11
* 15342 3691
+ 16695 17170
* 3691 15342
+ 17172 16694
+ 17171 17173
+ 17174 17159
+ 17175 8
= 17169 17176
imp 17177 46
imp 17162 17178
imp 17179 46
+ 16726 3754
+ 16269 17181
+ 17182 3697
+ 16722 3763
+ 16274 17184
+ 17185 3693
= 17183 17186
+ 16736 3742
+ 17188 16264
+ 17189 17181
+ 17190 877
+ 16731 3734
+ 17192 16260
+ 17193 17184
+ 17194 3696
= 17191 17195
imp 17196 46
imp 17187 17197
imp 17198 46
imp 17199 46
imp 17180 17200
imp 17201 46
imp 17202 46
all 17203
imp 17204 46
imp 17205 46
all 17206
imp 17207 46
imp 17208 46
all 17209
imp 17210 46
imp 17211 46
all 17212
imp 17213 46
* 875 1
+ 17215 2687
+ 17216 2691
+ 17217 15
* 875 4
+ 2694 17219
+ 17220 2699
+ 17221 24
= 17218 17222
* 875 8
+ 17224 2704
+ 17225 2708
+ 17226 2691
+ 17227 15
* 875 11
+ 2712 17229
+ 17230 2717
+ 17231 2699
+ 17232 15
= 17228 17233
imp 17234 46
imp 17223 17235
imp 17236 46
imp 17237 46
all 17238
imp 17239 46
imp 17240 46
all 17241
imp 17242 46
imp 17243 46
all 17244
imp 17245 46
imp 17246 46
all 17247
imp 17248 46
* 875 602
+ 17250 16782
* 604 222
+ 17252 16768
+ 17251 17253
+ 17254 5630
* 882 602
+ 17256 16319
* 604 224
+ 16761 17258
+ 17257 17259
+ 17260 5792
= 17255 17261
+ 16305 16762
* 880 602
* 604 219
+ 17264 17265
+ 17263 17266
+ 17267 17253
+ 17268 5306
+ 16767 16299
* 604 602
+ 17271 16775
+ 17270 17272
+ 17273 17259
+ 17274 5468
= 17269 17275
imp 17276 46
imp 17262 17277
imp 17278 46
+ 3979 15
= 16791 17280
imp 17281 46
imp 16329 17282
imp 17283 46
imp 17284 46
+ 1232 15805
+ 1236 15342
= 17286 17287
+ 1242 3691
+ 1248 15800
= 17289 17290
imp 17291 46
imp 17288 17292
imp 17293 46
imp 17294 46
all 17295
imp 17296 46
imp 17297 46
all 17298
imp 17299 46
imp 17300 46
all 17301
imp 17302 46
imp 17303 46
all 17304
imp 17305 46
imp 17306 46
* 10 15277
+ 16824 17308
+ 16368 17309
+ 17310 2451
+ 17311 15
* 7 15277
+ 16819 17313
+ 16374 17314
+ 17315 2460
+ 17316 24
= 17312 17317
* 3 15277
+ 16836 17319
+ 17320 16362
+ 17321 17309
+ 17322 2471
+ 17323 15
* 0 15277
+ 16830 17325
+ 17326 16357
+ 17327 17314
+ 17328 2481
+ 17329 15
= 17324 17330
imp 17331 46
imp 17318 17332
imp 17333 46
imp 17334 46
all 17335
imp 17336 46
imp 17337 46
all 17338
imp 17339 46
imp 17340 46
all 17341
imp 17342 46
imp 17343 46
all 17344
imp 17345 46
imp 17346 46
all 17347
imp 17348 46
imp 17349 46
all 17350
imp 17351 46
imp 17352 46
all 17353
imp 17354 46
imp 17355 46
all 17356
imp 17357 46
+ 1481 1168
+ 17359 1177
* 17360 875
+ 17359 1186
* 17362 882
+ 17361 17363
+ 1481 1152
+ 1156 17365
+ 17366 1186
* 17367 880
+ 1539 1168
+ 1156 17369
+ 17370 1177
* 17371 604
+ 17368 17372
+ 17364 17373
+ 17374 4074
* 1141 15277
+ 10115 17376
+ 16421 17377
* 15342 17378
* 15 15277
+ 16876 17380
+ 16426 17381
* 15805 17382
+ 17379 17383
+ 16888 17380
+ 17385 16417
+ 17386 17377
* 3691 17387
* 1138 15277
+ 10115 17389
+ 17390 16414
+ 17391 17381
* 15800 17392
+ 17388 17393
+ 17384 17394
+ 17375 17395
* 17362 875
* 17360 882
+ 17397 17398
* 17371 880
* 17367 604
+ 17400 17401
+ 17399 17402
+ 17403 4119
* 15805 17378
* 15342 17382
+ 17405 17406
* 15800 17387
* 3691 17392
+ 17408 17409
+ 17407 17410
+ 17404 17411
= 17396 17412
* 17360 880
* 17362 604
+ 17414 17415
* 17371 875
* 17367 882
+ 17417 17418
+ 17416 17419
+ 17420 17373
+ 17421 4145
* 15342 17387
* 15805 17392
+ 17423 17424
* 15800 17378
* 3691 17382
+ 17426 17427
+ 17425 17428
+ 17429 17394
+ 17422 17430
* 17362 880
* 17360 604
+ 17432 17433
* 17367 875
* 17371 882
+ 17435 17436
+ 17434 17437
+ 17438 17402
+ 17439 4171
* 15805 17387
* 15342 17392
+ 17441 17442
* 3691 17378
* 15800 17382
+ 17444 17445
+ 17443 17446
+ 17447 17410
+ 17440 17448
= 17431 17449
imp 17450 46
imp 17413 17451
imp 17452 46
imp 17453 46
imp 17358 17454
imp 17455 46
imp 17456 46
imp 3519 17457
imp 17458 46
imp 17459 46
imp 17307 17460
imp 17461 46
imp 17462 46
imp 17285 17463
imp 17464 46
imp 17465 46
imp 6516 17466
imp 17467 46
imp 17468 46
imp 61 17469
imp 17470 46
imp 17471 46
imp 601 17472
imp 17473 46
imp 17474 46
imp 17279 17475
imp 17476 46
imp 17477 46
imp 17249 17478
imp 17479 46
imp 17480 46
imp 17214 17481
imp 17482 46
imp 17483 46
imp 17153 17484
imp 17485 46
imp 17486 46
imp 17130 17487
imp 17488 46
imp 17489 46
imp 17095 17490
imp 17491 46
imp 17492 46
all 17493
imp 17494 46
imp 17495 46
all 17496
imp 17497 46
imp 17498 46
all 17499
imp 17500 46
imp 17501 46
all 17502
imp 17503 46
imp 17504 46
all 17505
imp 17506 46
imp 17507 46
all 17508
imp 17509 46
imp 17510 46
all 17511
imp 17512 46
imp 17513 46
all 17514
imp 17515 46
imp 17516 46
all 17517
imp 17518 46
imp 17519 46
all 17520
imp 17521 46
imp 17522 46
all 17523
imp 17524 46
imp 17525 46
all 17526
imp 17527 46
imp 17528 46
all 17529
imp 17530 46
imp 17531 46
all 17532
imp 17533 46
imp 17534 46
all 17535
imp 17536 46
spec 17031 217 3690
* 3973 3966
+ 17539 13532
+ 16580 17540
+ 17541 4
+ 17039 13541
+ 16576 17543
+ 17544 1
= 17542 17545
* 3973 3968
+ 17044 17547
+ 13233 17548
+ 17549 17540
+ 17550 11
* 3973 3866
+ 17552 17035
+ 13241 17553
+ 17554 17543
+ 17555 8
= 17551 17556
imp 17557 46
imp 17546 17558
imp 17559 46
+ 17062 13578
+ 16608 17561
+ 17562 3981
+ 17058 13583
+ 16613 17564
+ 17565 3971
= 17563 17566
+ 17072 13573
+ 17568 16603
+ 17569 17561
+ 17570 3986
+ 17067 13569
+ 17572 16599
+ 17573 17564
+ 17574 3979
= 17571 17575
imp 17576 46
imp 17567 17577
imp 17578 46
imp 17579 46
imp 17560 17580
imp 17581 46
imp 17582 46
all 17583
imp 17584 46
imp 17585 46
all 17586
imp 17587 46
imp 17588 46
all 17589
imp 17590 46
imp 17591 46
all 17592
imp 17593 46
* 15342 8
+ 17595 17100
+ 16646 17596
+ 17597 15
* 15342 11
+ 17096 17599
+ 16651 17600
+ 17601 24
= 17598 17602
* 15342 4
+ 17110 17604
+ 16641 17605
+ 17606 17596
+ 17607 15
* 15342 1
+ 17609 17105
+ 16637 17610
+ 17611 17600
+ 17612 15
= 17608 17613
imp 17614 46
imp 17603 17615
imp 17616 46
imp 17617 46
all 17618
imp 17619 46
imp 17620 46
all 17621
imp 17622 46
imp 17623 46
all 17624
imp 17625 46
imp 17626 46
all 17627
imp 17628 46
* 15277 3693
+ 17170 17630
+ 16676 17631
+ 17632 6166
* 15342 3693
+ 17135 17634
+ 16672 17635
+ 17636 6328
= 17633 17637
* 8112 3693
+ 17140 17639
+ 17640 16705
+ 17641 17631
+ 17642 5792
* 3984 3693
+ 17131 17644
+ 17645 16712
+ 17646 17635
+ 17647 5954
= 17643 17648
imp 17649 46
imp 17638 17650
imp 17651 46
+ 16700 3705
+ 17653 4
+ 16696 3695
+ 17655 1
= 17654 17656
* 15800 3693
+ 17163 17658
* 3693 15800
+ 17165 17660
+ 17659 17661
+ 17662 3705
+ 17663 11
* 15805 3693
+ 17155 17665
* 3693 15805
+ 17667 17154
+ 17666 17668
+ 17669 3695
+ 17670 8
= 17664 17671
imp 17672 46
imp 17657 17673
imp 17674 46
+ 16732 3765
+ 17676 3696
+ 16737 3756
+ 17678 3697
= 17677 17679
+ 3736 16727
+ 17681 3765
+ 17682 875
+ 3744 16723
+ 17684 3756
+ 17685 877
= 17683 17686
imp 17687 46
imp 17680 17688
imp 17689 46
imp 17690 46
imp 17675 17691
imp 17692 46
imp 17693 46
all 17694
imp 17695 46
imp 17696 46
all 17697
imp 17698 46
imp 17699 46
all 17700
imp 17701 46
imp 17702 46
all 17703
imp 17704 46
* 882 1
* 880 4
+ 17706 17707
+ 17708 2691
+ 17709 15
* 880 1
* 882 4
+ 17711 17712
+ 17713 2699
+ 17714 24
= 17710 17715
* 882 8
* 880 11
+ 17717 17718
+ 17719 2708
+ 17720 2691
+ 17721 15
* 880 8
* 882 11
+ 17723 17724
+ 17725 2717
+ 17726 2699
+ 17727 15
= 17722 17728
imp 17729 46
imp 17716 17730
imp 17731 46
imp 17732 46
all 17733
imp 17734 46
imp 17735 46
all 17736
imp 17737 46
imp 17738 46
all 17739
imp 17740 46
imp 17741 46
all 17742
imp 17743 46
* 882 609
* 880 607
+ 17745 17746
* 602 222
+ 17748 17258
+ 17747 17749
+ 17750 5468
* 880 609
* 882 607
+ 17752 17753
* 602 224
+ 17252 17755
+ 17754 17756
+ 17757 5630
= 17751 17758
* 604 609
* 602 607
+ 17760 17761
+ 16769 17762
+ 17763 17749
+ 17764 5144
* 602 609
* 604 607
+ 17766 17767
+ 16763 17768
+ 17769 17756
+ 17770 5306
= 17765 17771
imp 17772 46
imp 17759 17773
imp 17774 46
+ 3986 15
= 17280 17776
imp 17777 46
imp 16792 17778
imp 17779 46
imp 17780 46
+ 1232 15800
+ 1236 15805
= 17782 17783
+ 1242 3693
+ 1248 3691
= 17785 17786
imp 17787 46
imp 17784 17788
imp 17789 46
imp 17790 46
all 17791
imp 17792 46
imp 17793 46
all 17794
imp 17795 46
imp 17796 46
all 17797
imp 17798 46
imp 17799 46
all 17800
imp 17801 46
imp 17802 46
* 10 15342
+ 17313 17804
+ 16831 17805
+ 17806 2451
+ 17807 15
* 7 15342
+ 17308 17809
+ 16837 17810
+ 17811 2460
+ 17812 24
= 17808 17813
* 3 15342
+ 17325 17815
+ 17816 16825
+ 17817 17805
+ 17818 2471
+ 17819 15
* 0 15342
+ 17319 17821
+ 17822 16820
+ 17823 17810
+ 17824 2481
+ 17825 15
= 17820 17826
imp 17827 46
imp 17814 17828
imp 17829 46
imp 17830 46
all 17831
imp 17832 46
imp 17833 46
all 17834
imp 17835 46
imp 17836 46
all 17837
imp 17838 46
imp 17839 46
all 17840
imp 17841 46
imp 17842 46
all 17843
imp 17844 46
imp 17845 46
all 17846
imp 17847 46
imp 17848 46
all 17849
imp 17850 46
imp 17851 46
all 17852
imp 17853 46
+ 1524 1177
* 17855 882
+ 1524 1186
* 17857 880
+ 17856 17858
+ 1156 1485
+ 17860 1186
* 17861 604
+ 1156 1505
+ 17863 1177
* 17864 602
+ 17862 17865
+ 17859 17866
+ 17867 4074
* 1141 15342
+ 17380 17869
+ 16884 17870
* 15805 17871
* 15 15342
+ 17376 17873
+ 16889 17874
* 15800 17875
+ 17872 17876
+ 17389 17873
+ 17878 16880
+ 17879 17870
* 3693 17880
* 1138 15342
+ 17380 17882
+ 17883 16877
+ 17884 17874
* 3691 17885
+ 17881 17886
+ 17877 17887
+ 17868 17888
* 17857 882
* 17855 880
+ 17890 17891
* 17864 604
* 17861 602
+ 17893 17894
+ 17892 17895
+ 17896 4119
* 15800 17871
* 15805 17875
+ 17898 17899
* 3691 17880
* 3693 17885
+ 17901 17902
+ 17900 17903
+ 17897 17904
= 17889 17905
* 17855 604
* 17857 602
+ 17907 17908
* 17864 882
* 17861 880
+ 17910 17911
+ 17909 17912
+ 17913 17866
+ 17914 4145
* 15805 17880
* 15800 17885
+ 17916 17917
* 3691 17871
* 3693 17875
+ 17919 17920
+ 17918 17921
+ 17922 17887
+ 17915 17923
* 17857 604
* 17855 602
+ 17925 17926
* 17861 882
* 17864 880
+ 17928 17929
+ 17927 17930
+ 17931 17895
+ 17932 4171
* 15800 17880
* 15805 17885
+ 17934 17935
* 3693 17871
* 3691 17875
+ 17937 17938
+ 17936 17939
+ 17940 17903
+ 17933 17941
= 17924 17942
imp 17943 46
imp 17906 17944
imp 17945 46
imp 17946 46
imp 17854 17947
imp 17948 46
imp 17949 46
imp 3519 17950
imp 17951 46
imp 17952 46
imp 17803 17953
imp 17954 46
imp 17955 46
imp 17781 17956
imp 17957 46
imp 17958 46
imp 6354 17959
imp 17960 46
imp 17961 46
imp 61 17962
imp 17963 46
imp 17964 46
imp 601 17965
imp 17966 46
imp 17967 46
imp 17775 17968
imp 17969 46
imp 17970 46
imp 17744 17971
imp 17972 46
imp 17973 46
imp 17705 17974
imp 17975 46
imp 17976 46
imp 17652 17977
imp 17978 46
imp 17979 46
imp 17629 17980
imp 17981 46
imp 17982 46
imp 17594 17983
imp 17984 46
imp 17985 46
all 17986
imp 17987 46
imp 17988 46
all 17989
imp 17990 46
imp 17991 46
all 17992
imp 17993 46
imp 17994 46
all 17995
imp 17996 46
imp 17997 46
all 17998
imp 17999 46
imp 18000 46
all 18001
imp 18002 46
imp 18003 46
all 18004
imp 18005 46
imp 18006 46
all 18007
imp 18008 46
imp 18009 46
all 18010
imp 18011 46
imp 18012 46
all 18013
imp 18014 46
imp 18015 46
all 18016
imp 18017 46
imp 18018 46
all 18019
imp 18020 46
imp 18021 46
all 18022
imp 18023 46
imp 18024 46
all 18025
imp 18026 46
spec 17535 219 3690
* 3971 3973
+ 18029 13961
+ 17040 18030
+ 18031 4
+ 13541 13970
+ 17036 18033
+ 18034 1
= 18032 18035
* 3971 3966
+ 17547 18037
+ 13526 18038
+ 18039 18030
+ 18040 11
* 3971 3968
+ 18042 17539
+ 13533 18043
+ 18044 18033
+ 18045 8
= 18041 18046
imp 18047 46
imp 18036 18048
imp 18049 46
+ 13583 14014
+ 17068 18051
+ 18052 3979
+ 13578 14020
+ 17073 18054
+ 18055 3981
= 18053 18056
+ 13569 14008
+ 18058 17063
+ 18059 18051
+ 18060 3984
+ 13573 14003
+ 18062 17059
+ 18063 18054
+ 18064 3986
= 18061 18065
imp 18066 46
imp 18057 18067
imp 18068 46
imp 18069 46
imp 18050 18070
imp 18071 46
imp 18072 46
all 18073
imp 18074 46
imp 18075 46
all 18076
imp 18077 46
imp 18078 46
all 18079
imp 18080 46
imp 18081 46
all 18082
imp 18083 46
* 15805 8
+ 18085 17599
+ 17106 18086
+ 18087 15
* 15805 11
+ 17595 18089
+ 17111 18090
+ 18091 24
= 18088 18092
* 15805 4
+ 17609 18094
+ 17101 18095
+ 18096 18086
+ 18097 15
* 15805 1
+ 18099 17604
+ 17097 18100
+ 18101 18090
+ 18102 15
= 18098 18103
imp 18104 46
imp 18093 18105
imp 18106 46
imp 18107 46
all 18108
imp 18109 46
imp 18110 46
all 18111
imp 18112 46
imp 18113 46
all 18114
imp 18115 46
imp 18116 46
all 18117
imp 18118 46
* 15342 3697
+ 17665 18120
+ 17136 18121
+ 18122 5954
* 15805 3697
+ 17634 18124
+ 17132 18125
+ 18126 6166
= 18123 18127
* 15277 3697
+ 17639 18129
+ 18130 17164
+ 18131 18121
+ 18132 5630
* 8112 3697
+ 17630 18134
+ 18135 17171
+ 18136 18125
+ 18137 5792
= 18133 18138
imp 18139 46
imp 18128 18140
imp 18141 46
+ 3725 3721
+ 17159 18143
+ 18144 4
+ 3694 3706
+ 17156 18146
+ 18147 1
= 18145 18148
+ 17658 3712
+ 17660 3715
+ 18150 18151
+ 18152 18143
+ 18153 11
* 15800 3697
+ 3704 18155
* 3697 15800
+ 18157 3703
+ 18156 18158
+ 18159 18146
+ 18160 8
= 18154 18161
imp 18162 46
imp 18149 18163
imp 18164 46
+ 3755 3745
+ 17188 18166
+ 18167 877
+ 3764 3737
+ 17192 18169
+ 18170 3696
= 18168 18171
+ 3743 3760
+ 18173 17184
+ 18174 18166
+ 18175 882
+ 3735 3751
+ 18177 17181
+ 18178 18169
+ 18179 875
= 18176 18180
imp 18181 46
imp 18172 18182
imp 18183 46
imp 18184 46
imp 18165 18185
imp 18186 46
imp 18187 46
all 18188
imp 18189 46
imp 18190 46
all 18191
imp 18192 46
imp 18193 46
all 18194
imp 18195 46
imp 18196 46
all 18197
imp 18198 46
+ 17711 3797
+ 2689 3806
+ 18200 18201
+ 18202 15
+ 3788 17707
+ 3814 2698
+ 18204 18205
+ 18206 24
= 18203 18207
+ 17723 3815
+ 3796 2707
+ 18209 18210
+ 18211 18201
+ 18212 15
+ 3805 17718
+ 2715 3789
+ 18214 18215
+ 18216 18205
+ 18217 15
= 18213 18218
imp 18219 46
imp 18208 18220
imp 18221 46
imp 18222 46
all 18223
imp 18224 46
imp 18225 46
all 18226
imp 18227 46
imp 18228 46
all 18229
imp 18230 46
imp 18231 46
all 18232
imp 18233 46
+ 17746 3839
+ 3872 17755
+ 18235 18236
+ 18237 5306
* 880 341
+ 17767 18239
* 609 224
+ 3840 18241
+ 18240 18242
+ 18243 5468
= 18238 18244
* 880 343
+ 18246 17258
+ 17761 3861
+ 18247 18248
+ 18249 18236
+ 18250 4982
+ 3849 16768
* 609 607
+ 18253 3848
+ 18252 18254
+ 18255 18242
+ 18256 5144
= 18251 18257
imp 18258 46
imp 18245 18259
imp 18260 46
+ 3984 15
= 17776 18262
imp 18263 46
imp 17281 18264
imp 18265 46
imp 18266 46
+ 1232 3691
+ 1236 15800
= 18268 18269
+ 1242 3697
+ 1248 3693
= 18271 18272
imp 18273 46
imp 18270 18274
imp 18275 46
imp 18276 46
all 18277
imp 18278 46
imp 18279 46
all 18280
imp 18281 46
imp 18282 46
all 18283
imp 18284 46
imp 18285 46
all 18286
imp 18287 46
imp 18288 46
* 10 15805
+ 17809 18290
+ 17320 18291
+ 18292 2451
+ 18293 15
* 7 15805
+ 17804 18295
+ 17326 18296
+ 18297 2460
+ 18298 24
= 18294 18299
* 3 15805
+ 17821 18301
+ 18302 17314
+ 18303 18291
+ 18304 2471
+ 18305 15
* 0 15805
+ 17815 18307
+ 18308 17309
+ 18309 18296
+ 18310 2481
+ 18311 15
= 18306 18312
imp 18313 46
imp 18300 18314
imp 18315 46
imp 18316 46
all 18317
imp 18318 46
imp 18319 46
all 18320
imp 18321 46
imp 18322 46
all 18323
imp 18324 46
imp 18325 46
all 18326
imp 18327 46
imp 18328 46
all 18329
imp 18330 46
imp 18331 46
all 18332
imp 18333 46
imp 18334 46
all 18335
imp 18336 46
imp 18337 46
all 18338
imp 18339 46
+ 1504 1487
+ 1508 1176
+ 18341 18342
* 18343 880
+ 1488 1155
+ 18341 18345
* 18346 604
+ 18344 18347
+ 1508 1155
+ 1504 1507
+ 18349 18350
+ 18351 18345
* 18352 602
+ 1484 1487
+ 18349 18354
+ 18355 18342
* 18356 609
+ 18353 18357
+ 18348 18358
+ 18359 4074
* 1141 15805
+ 17873 18361
+ 17385 18362
* 15800 18363
* 15 15805
+ 17869 18365
+ 17390 18366
* 3691 18367
+ 18364 18368
+ 17882 18365
+ 18370 17381
+ 18371 18362
* 3697 18372
* 1138 15805
+ 17873 18374
+ 18375 17377
+ 18376 18366
* 3693 18377
+ 18373 18378
+ 18369 18379
+ 18360 18380
* 18346 880
* 18343 604
+ 18382 18383
* 18356 602
* 18352 609
+ 18385 18386
+ 18384 18387
+ 18388 4119
* 3691 18363
* 15800 18367
+ 18390 18391
* 3693 18372
* 3697 18377
+ 18393 18394
+ 18392 18395
+ 18389 18396
= 18381 18397
* 18343 602
* 18346 609
+ 18399 18400
* 18356 880
* 18352 604
+ 18402 18403
+ 18401 18404
+ 18405 18358
+ 18406 4145
* 15800 18372
* 3691 18377
+ 18408 18409
* 3693 18363
* 3697 18367
+ 18411 18412
+ 18410 18413
+ 18414 18379
+ 18407 18415
* 18346 602
* 18343 609
+ 18417 18418
* 18352 880
* 18356 604
+ 18420 18421
+ 18419 18422
+ 18423 18387
+ 18424 4171
* 3691 18372
* 15800 18377
+ 18426 18427
* 3697 18363
* 3693 18367
+ 18429 18430
+ 18428 18431
+ 18432 18395
+ 18425 18433
= 18416 18434
imp 18435 46
imp 18398 18436
imp 18437 46
imp 18438 46
imp 18340 18439
imp 18440 46
imp 18441 46
imp 3519 18442
imp 18443 46
imp 18444 46
imp 18289 18445
imp 18446 46
imp 18447 46
imp 18267 18448
imp 18449 46
imp 18450 46
imp 6192 18451
imp 18452 46
imp 18453 46
imp 61 18454
imp 18455 46
imp 18456 46
imp 601 18457
imp 18458 46
imp 18459 46
imp 18261 18460
imp 18461 46
imp 18462 46
imp 18234 18463
imp 18464 46
imp 18465 46
imp 18199 18466
imp 18467 46
imp 18468 46
imp 18142 18469
imp 18470 46
imp 18471 46
imp 18119 18472
imp 18473 46
imp 18474 46
imp 18084 18475
imp 18476 46
imp 18477 46
all 18478
imp 18479 46
imp 18480 46
all 18481
imp 18482 46
imp 18483 46
all 18484
imp 18485 46
imp 18486 46
all 18487
imp 18488 46
imp 18489 46
all 18490
imp 18491 46
imp 18492 46
all 18493
imp 18494 46
imp 18495 46
all 18496
imp 18497 46
imp 18498 46
all 18499
imp 18500 46
imp 18501 46
all 18502
imp 18503 46
imp 18504 46
all 18505
imp 18506 46
imp 18507 46
all 18508
imp 18509 46
imp 18510 46
all 18511
imp 18512 46
imp 18513 46
all 18514
imp 18515 46
spec 18025 222 3690
+ 17543 13977
+ 18518 4
+ 17540 13972
+ 18520 1
= 18519 18521
* 3981 3973
+ 18037 18523
+ 13955 18524
+ 18525 13977
+ 18526 11
* 3981 3966
+ 18528 18029
+ 13962 18529
+ 18530 13972
+ 18531 8
= 18527 18532
imp 18533 46
imp 18522 18534
imp 18535 46
+ 17568 14022
+ 18537 3986
+ 17572 14016
+ 18539 3979
= 18538 18540
+ 14005 17564
+ 18542 14022
+ 18543 8112
+ 14010 17561
+ 18545 14016
+ 18546 3984
= 18544 18547
imp 18548 46
imp 18541 18549
imp 18550 46
imp 18551 46
imp 18536 18552
imp 18553 46
imp 18554 46
all 18555
imp 18556 46
imp 18557 46
all 18558
imp 18559 46
imp 18560 46
all 18561
imp 18562 46
imp 18563 46
all 18564
imp 18565 46
* 15800 8
+ 18567 18089
+ 17605 18568
+ 18569 15
* 15800 11
+ 18085 18571
+ 17610 18572
+ 18573 24
= 18570 18574
* 15800 4
+ 18099 18576
+ 17600 18577
+ 18578 18568
+ 18579 15
* 15800 1
+ 18581 18094
+ 17596 18582
+ 18583 18572
+ 18584 15
= 18580 18585
imp 18586 46
imp 18575 18587
imp 18588 46
imp 18589 46
all 18590
imp 18591 46
imp 18592 46
all 18593
imp 18594 46
imp 18595 46
all 18596
imp 18597 46
imp 18598 46
all 18599
imp 18600 46
* 15805 3696
+ 18155 18602
+ 17635 18603
+ 18604 5792
* 15800 3696
+ 18124 18606
+ 17631 18607
+ 18608 5954
= 18605 18609
* 15342 3696
+ 18129 18611
+ 18612 17659
+ 18613 18603
+ 18614 5468
* 15277 3696
+ 18120 18616
+ 18617 17666
+ 18618 18607
+ 18619 5630
= 18615 18620
imp 18621 46
imp 18610 18622
imp 18623 46
+ 8112 15
= 18262 18625
imp 18626 46
imp 17777 18627
imp 18628 46
imp 18629 46
+ 1232 3693
+ 1236 3691
= 18631 18632
+ 1242 3696
+ 1248 3697
= 18634 18635
imp 18636 46
imp 18633 18637
imp 18638 46
imp 18639 46
all 18640
imp 18641 46
imp 18642 46
all 18643
imp 18644 46
imp 18645 46
all 18646
imp 18647 46
imp 18648 46
all 18649
imp 18650 46
imp 18651 46
* 10 15800
+ 18295 18653
+ 17816 18654
+ 18655 2451
+ 18656 15
* 7 15800
+ 18290 18658
+ 17822 18659
+ 18660 2460
+ 18661 24
= 18657 18662
* 3 15800
+ 18307 18664
+ 18665 17810
+ 18666 18654
+ 18667 2471
+ 18668 15
* 0 15800
+ 18301 18670
+ 18671 17805
+ 18672 18659
+ 18673 2481
+ 18674 15
= 18669 18675
imp 18676 46
imp 18663 18677
imp 18678 46
imp 18679 46
all 18680
imp 18681 46
imp 18682 46
all 18683
imp 18684 46
imp 18685 46
all 18686
imp 18687 46
imp 18688 46
all 18689
imp 18690 46
imp 18691 46
all 18692
imp 18693 46
imp 18694 46
all 18695
imp 18696 46
imp 18697 46
all 18698
imp 18699 46
imp 18700 46
all 18701
imp 18702 46
+ 1487 1508
+ 18704 1512
* 18705 604
+ 18704 1492
* 18707 602
+ 18706 18708
+ 1510 1491
+ 18710 1489
+ 18711 1492
* 18712 609
+ 18710 1509
+ 18714 1512
* 18715 607
+ 18713 18716
+ 18709 18717
+ 18718 4074
* 1141 15800
+ 18365 18720
+ 17878 18721
* 3691 18722
* 15 15800
+ 18361 18724
+ 17883 18725
* 3693 18726
+ 18723 18727
+ 18374 18724
+ 18729 17874
+ 18730 18721
* 3696 18731
* 1138 15800
+ 18365 18733
+ 18734 17870
+ 18735 18725
* 3697 18736
+ 18732 18737
+ 18728 18738
+ 18719 18739
* 18707 604
* 18705 602
+ 18741 18742
* 18715 609
* 18712 607
+ 18744 18745
+ 18743 18746
+ 18747 4119
* 3693 18722
* 3691 18726
+ 18749 18750
* 3697 18731
* 3696 18736
+ 18752 18753
+ 18751 18754
+ 18748 18755
= 18740 18756
* 18705 609
* 18707 607
+ 18758 18759
* 18715 604
* 18712 602
+ 18761 18762
+ 18760 18763
+ 18764 18717
+ 18765 4145
* 3691 18731
* 3693 18736
+ 18767 18768
* 3697 18722
* 3696 18726
+ 18770 18771
+ 18769 18772
+ 18773 18738
+ 18766 18774
* 18707 609
* 18705 607
+ 18776 18777
* 18712 604
* 18715 602
+ 18779 18780
+ 18778 18781
+ 18782 18746
+ 18783 4171
* 3693 18731
* 3691 18736
+ 18785 18786
* 3696 18722
* 3697 18726
+ 18788 18789
+ 18787 18790
+ 18791 18754
+ 18784 18792
= 18775 18793
imp 18794 46
imp 18757 18795
imp 18796 46
imp 18797 46
imp 18703 18798
imp 18799 46
imp 18800 46
imp 3519 18801
imp 18802 46
imp 18803 46
imp 18652 18804
imp 18805 46
imp 18806 46
imp 18630 18807
imp 18808 46
imp 18809 46
imp 5980 18810
imp 18811 46
imp 18812 46
imp 61 18813
imp 18814 46
imp 18815 46
imp 601 18816
imp 18817 46
imp 18818 46
imp 5314 18819
imp 18820 46
imp 18821 46
imp 3838 18822
imp 18823 46
imp 18824 46
imp 3787 18825
imp 18826 46
imp 18827 46
imp 18624 18828
imp 18829 46
imp 18830 46
imp 18601 18831
imp 18832 46
imp 18833 46
imp 18566 18834
imp 18835 46
imp 18836 46
all 18837
imp 18838 46
imp 18839 46
all 18840
imp 18841 46
imp 18842 46
all 18843
imp 18844 46
imp 18845 46
all 18846
imp 18847 46
imp 18848 46
all 18849
imp 18850 46
imp 18851 46
all 18852
imp 18853 46
imp 18854 46
all 18855
imp 18856 46
imp 18857 46
all 18858
imp 18859 46
imp 18860 46
all 18861
imp 18862 46
imp 18863 46
all 18864
imp 18865 46
imp 18866 46
all 18867
imp 18868 46
imp 18869 46
all 18870
imp 18871 46
spec 18514 224 3690
+ 18033 14418
+ 18874 4
+ 18030 14410
+ 18876 1
= 18875 18877
* 3979 3971
+ 18523 18879
+ 14395 18880
+ 18881 14418
+ 18882 11
* 3979 3973
+ 18884 13975
+ 14401 18885
+ 18886 14410
+ 18887 8
= 18883 18888
imp 18889 46
imp 18878 18890
imp 18891 46
+ 18058 14467
+ 18893 3984
+ 18062 14460
+ 18895 3986
= 18894 18896
+ 14445 18054
+ 18898 14467
+ 18899 15277
+ 14451 18051
+ 18901 14460
+ 18902 8112
= 18900 18903
imp 18904 46
imp 18897 18905
imp 18906 46
imp 18907 46
imp 18892 18908
imp 18909 46
imp 18910 46
all 18911
imp 18912 46
imp 18913 46
all 18914
imp 18915 46
imp 18916 46
all 18917
imp 18918 46
imp 18919 46
all 18920
imp 18921 46
* 3691 8
+ 18923 18571
+ 18095 18924
+ 18925 15
* 3691 11
+ 18567 18927
+ 18100 18928
+ 18929 24
= 18926 18930
* 3691 4
+ 18581 18932
+ 18090 18933
+ 18934 18924
+ 18935 15
* 3691 1
+ 18937 18576
+ 18086 18938
+ 18939 18928
+ 18940 15
= 18936 18941
imp 18942 46
imp 18931 18943
imp 18944 46
imp 18945 46
all 18946
imp 18947 46
imp 18948 46
all 18949
imp 18950 46
imp 18951 46
all 18952
imp 18953 46
imp 18954 46
all 18955
imp 18956 46
* 15800 877
+ 3722 18958
+ 18125 18959
+ 18960 5630
* 3691 877
+ 18606 18962
+ 18121 18963
+ 18964 5792
= 18961 18965
* 15805 877
+ 18611 18967
+ 18968 18150
+ 18969 18959
+ 18970 5306
* 15342 877
+ 18602 18972
+ 18973 18156
+ 18974 18963
+ 18975 5468
= 18971 18976
imp 18977 46
imp 18966 18978
imp 18979 46
* 877 3696
* 3696 877
+ 18981 18982
+ 18146 18983
+ 18984 4
* 877 877
+ 3707 18986
+ 18143 18987
+ 18988 1
= 18985 18989
* 3697 877
+ 3713 18991
* 877 3697
+ 3716 18993
+ 18992 18994
+ 18995 18983
+ 18996 11
* 3693 877
+ 3699 18998
* 877 3693
+ 19000 3698
+ 18999 19001
+ 19002 18987
+ 19003 8
= 18997 19004
imp 19005 46
imp 18990 19006
imp 19007 46
* 8 877
+ 3746 19009
+ 18173 19010
+ 19011 882
* 11 877
+ 3738 19013
+ 18177 19014
+ 19015 875
= 19012 19016
* 4 877
+ 3761 19018
+ 19019 18169
+ 19020 19010
+ 19021 604
* 1 877
+ 3752 19023
+ 19024 18166
+ 19025 19014
+ 19026 880
= 19022 19027
imp 19028 46
imp 19017 19029
imp 19030 46
imp 19031 46
imp 19008 19032
imp 19033 46
imp 19034 46
all 19035
imp 19036 46
imp 19037 46
all 19038
imp 19039 46
imp 19040 46
all 19041
imp 19042 46
imp 19043 46
all 19044
imp 19045 46
+ 3796 3818
* 341 8
+ 19048 3800
+ 19047 19049
+ 19050 15
+ 3808 3789
* 341 11
+ 3791 19053
+ 19052 19054
+ 19055 24
= 19051 19056
+ 3814 3792
* 341 4
+ 3817 19059
+ 19058 19060
+ 19061 19049
+ 19062 15
+ 3799 3806
* 341 1
+ 19065 3809
+ 19064 19066
+ 19067 19054
+ 19068 15
= 19063 19069
imp 19070 46
imp 19057 19071
imp 19072 46
imp 19073 46
all 19074
imp 19075 46
imp 19076 46
all 19077
imp 19078 46
imp 19079 46
all 19080
imp 19081 46
imp 19082 46
all 19083
imp 19084 46
+ 3840 3851
* 607 352
+ 3909 19087
+ 19086 19088
+ 19089 4982
+ 3872 3868
* 341 352
+ 3852 19092
+ 19091 19093
+ 19094 5144
= 19090 19095
* 609 352
+ 3859 19097
+ 3862 3899
+ 19098 19099
+ 19100 19088
+ 19101 4658
* 602 352
+ 3843 19103
+ 3891 3842
+ 19104 19105
+ 19106 19093
+ 19107 4820
= 19102 19108
imp 19109 46
imp 19096 19110
imp 19111 46
+ 3883 447
+ 19113 451
+ 19114 4
* 219 343
* 343 219
+ 19116 19117
+ 19118 459
+ 19119 1
= 19115 19120
* 343 222
+ 19122 464
* 222 343
+ 19124 467
+ 19123 19125
+ 19126 451
+ 19127 11
* 343 224
+ 472 19129
* 224 343
+ 19131 476
+ 19130 19132
+ 19133 459
+ 19134 8
= 19128 19135
imp 19136 46
imp 19121 19137
imp 19138 46
+ 726 486
+ 19140 490
+ 19141 73
+ 710 494
+ 19143 498
+ 19144 71
= 19142 19145
+ 765 506
+ 504 19147
+ 19148 490
+ 19149 76
+ 747 515
+ 513 19151
+ 19152 498
+ 19153 78
= 19150 19154
imp 19155 46
imp 19146 19156
imp 19157 46
imp 19158 46
imp 19139 19159
imp 19160 46
imp 19161 46
all 19162
imp 19163 46
imp 19164 46
all 19165
imp 19166 46
imp 19167 46
all 19168
imp 19169 46
imp 19170 46
all 19171
imp 19172 46
+ 15277 15
= 18625 19174
imp 19175 46
imp 18263 19176
imp 19177 46
imp 19178 46
+ 1232 3697
+ 1236 3693
= 19180 19181
+ 1242 877
+ 1248 3696
= 19183 19184
imp 19185 46
imp 19182 19186
imp 19187 46
imp 19188 46
all 19189
imp 19190 46
imp 19191 46
all 19192
imp 19193 46
imp 19194 46
all 19195
imp 19196 46
imp 19197 46
all 19198
imp 19199 46
imp 19200 46
+ 1236 343
= 3498 19202
imp 19203 3504
imp 19204 46
imp 19205 46
all 19206
imp 19207 46
imp 19208 46
all 19209
imp 19210 46
imp 19211 46
all 19212
imp 19213 46
imp 19214 46
all 19215
imp 19216 46
imp 19217 46
* 10 3691
+ 18658 19219
+ 18302 19220
* 1 602
+ 19222 2446
+ 19223 2450
+ 19221 19224
+ 19225 15
* 7 3691
+ 18653 19227
+ 18308 19228
* 4 602
+ 19230 2455
+ 19231 2459
+ 19229 19232
+ 19233 24
= 19226 19234
* 3 3691
+ 18670 19236
+ 19237 18296
+ 19238 19220
* 8 602
+ 19240 2468
+ 2466 19241
+ 19242 2450
+ 19239 19243
+ 19244 15
* 0 3691
+ 18664 19246
+ 19247 18291
+ 19248 19228
* 11 602
+ 19250 2478
+ 2476 19251
+ 19252 2459
+ 19249 19253
+ 19254 15
= 19245 19255
imp 19256 46
imp 19235 19257
imp 19258 46
imp 19259 46
all 19260
imp 19261 46
imp 19262 46
all 19263
imp 19264 46
imp 19265 46
all 19266
imp 19267 46
imp 19268 46
all 19269
imp 19270 46
imp 19271 46
all 19272
imp 19273 46
imp 19274 46
all 19275
imp 19276 46
imp 19277 46
all 19278
imp 19279 46
imp 19280 46
all 19281
imp 19282 46
+ 1508 1510
* 24 352
+ 1491 19285
+ 19284 19286
* 19287 602
+ 1511 1697
+ 19284 19289
* 19290 609
+ 19288 19291
+ 1491 1697
+ 1508 1490
+ 19293 19294
+ 19295 19289
* 19296 607
+ 1488 1510
+ 19293 19298
+ 19299 19286
* 19300 341
+ 19297 19301
+ 19292 19302
+ 19303 4074
* 1141 3691
+ 18724 19305
+ 18370 19306
* 3693 19307
* 15 3691
+ 18720 19309
+ 18375 19310
* 3697 19311
+ 19308 19312
+ 18733 19309
+ 19314 18366
+ 19315 19306
* 877 19316
* 1138 3691
+ 18724 19318
+ 19319 18362
+ 19320 19310
* 3696 19321
+ 19317 19322
+ 19313 19323
+ 19304 19324
* 19290 602
* 19287 609
+ 19326 19327
* 19300 607
* 19296 341
+ 19329 19330
+ 19328 19331
+ 19332 4119
* 3697 19307
* 3693 19311
+ 19334 19335
* 3696 19316
* 877 19321
+ 19337 19338
+ 19336 19339
+ 19333 19340
= 19325 19341
* 19287 607
* 19290 341
+ 19343 19344
* 19300 602
* 19296 609
+ 19346 19347
+ 19345 19348
+ 19349 19302
+ 19350 4145
* 3693 19316
* 3697 19321
+ 19352 19353
* 3696 19307
* 877 19311
+ 19355 19356
+ 19354 19357
+ 19358 19323
+ 19351 19359
* 19290 607
* 19287 341
+ 19361 19362
* 19296 602
* 19300 609
+ 19364 19365
+ 19363 19366
+ 19367 19331
+ 19368 4171
* 3697 19316
* 3693 19321
+ 19370 19371
* 877 19307
* 3696 19311
+ 19373 19374
+ 19372 19375
+ 19376 19339
+ 19369 19377
= 19360 19378
imp 19379 46
imp 19342 19380
imp 19381 46
imp 19382 46
imp 19283 19383
imp 19384 46
imp 19385 46
imp 19218 19386
imp 19387 46
imp 19388 46
imp 19201 19389
imp 19390 46
imp 19391 46
imp 19179 19392
imp 19393 46
imp 19394 46
imp 5818 19395
imp 19396 46
imp 19397 46
imp 61 19398
imp 19399 46
imp 19400 46
imp 19173 19401
imp 19402 46
imp 19403 46
imp 19112 19404
imp 19405 46
imp 19406 46
imp 19085 19407
imp 19408 46
imp 19409 46
imp 19046 19410
imp 19411 46
imp 19412 46
imp 18980 19413
imp 19414 46
imp 19415 46
imp 18957 19416
imp 19417 46
imp 19418 46
imp 18922 19419
imp 19420 46
imp 19421 46
all 19422
imp 19423 46
imp 19424 46
all 19425
imp 19426 46
imp 19427 46
all 19428
imp 19429 46
imp 19430 46
all 19431
imp 19432 46
imp 19433 46
all 19434
imp 19435 46
imp 19436 46
all 19437
imp 19438 46
imp 19439 46
all 19440
imp 19441 46
imp 19442 46
all 19443
imp 19444 46
imp 19445 46
all 19446
imp 19447 46
imp 19448 46
all 19449
imp 19450 46
imp 19451 46
all 19452
imp 19453 46
spec 18870 71 3690
+ 13972 14863
+ 19456 4
+ 13977 14857
+ 19458 1
= 19457 19459
+ 18879 14427
+ 14843 19461
+ 19462 14863
+ 19463 11
* 3986 3971
+ 19465 14416
+ 14849 19466
+ 19467 14857
+ 19468 8
= 19464 19469
imp 19470 46
imp 19460 19471
imp 19472 46
+ 14005 14915
+ 19474 8112
+ 14010 14908
+ 19476 3984
= 19475 19477
+ 14892 14016
+ 19479 14915
+ 19480 15342
+ 14898 14022
+ 19482 14908
+ 19483 15277
= 19481 19484
imp 19485 46
imp 19478 19486
imp 19487 46
imp 19488 46
imp 19473 19489
imp 19490 46
imp 19491 46
all 19492
imp 19493 46
imp 19494 46
all 19495
imp 19496 46
imp 19497 46
all 19498
imp 19499 46
imp 19500 46
all 19501
imp 19502 46
* 3693 8
+ 19504 18927
+ 18577 19505
+ 19506 15
* 3693 11
+ 18923 19508
+ 18582 19509
+ 19510 24
= 19507 19511
* 3693 4
+ 18937 19513
+ 18572 19514
+ 19515 19505
+ 19516 15
* 3693 1
+ 19518 18932
+ 18568 19519
+ 19520 19509
+ 19521 15
= 19517 19522
imp 19523 46
imp 19512 19524
imp 19525 46
imp 19526 46
all 19527
imp 19528 46
imp 19529 46
all 19530
imp 19531 46
imp 19532 46
all 19533
imp 19534 46
imp 19535 46
all 19536
imp 19537 46
* 3691 875
+ 18998 19539
+ 18607 19540
+ 19541 5468
* 3693 875
+ 18962 19543
+ 18603 19544
+ 19545 5630
= 19542 19546
* 15800 875
+ 18967 19548
+ 19549 3714
+ 19550 19540
+ 19551 5144
* 15805 875
+ 18958 19553
+ 19554 3723
+ 19555 19544
+ 19556 5306
= 19552 19557
imp 19558 46
imp 19547 19559
imp 19560 46
* 875 877
* 877 875
+ 19562 19563
+ 3708 19564
+ 19565 4
* 875 875
+ 18986 19567
+ 3700 19568
+ 19569 1
= 19566 19570
* 3696 875
+ 18991 19572
* 875 3696
+ 18993 19574
+ 19573 19575
+ 19576 19564
+ 19577 11
* 3697 875
+ 18982 19579
* 875 3697
+ 19581 18981
+ 19580 19582
+ 19583 19568
+ 19584 8
= 19578 19585
imp 19586 46
imp 19571 19587
imp 19588 46
* 8 875
+ 19013 19590
+ 3753 19591
+ 19592 880
* 11 875
+ 19009 19594
+ 3762 19595
+ 19596 882
= 19593 19597
* 4 875
+ 19023 19599
+ 19600 3747
+ 19601 19591
+ 19602 602
* 1 875
+ 19018 19604
+ 19605 3739
+ 19606 19595
+ 19607 604
= 19603 19608
imp 19609 46
imp 19598 19610
imp 19611 46
imp 19612 46
imp 19589 19613
imp 19614 46
imp 19615 46
all 19616
imp 19617 46
imp 19618 46
all 19619
imp 19620 46
imp 19621 46
all 19622
imp 19623 46
imp 19624 46
all 19625
imp 19626 46
* 343 8
+ 19628 19053
+ 3810 19629
+ 19630 15
* 343 11
+ 19048 19632
+ 3819 19633
+ 19634 24
= 19631 19635
* 343 4
+ 19065 19637
+ 3801 19638
+ 19639 19629
+ 19640 15
* 343 1
+ 19642 19059
+ 3793 19643
+ 19644 19633
+ 19645 15
= 19641 19646
imp 19647 46
imp 19636 19648
imp 19649 46
imp 19650 46
all 19651
imp 19652 46
imp 19653 46
all 19654
imp 19655 46
imp 19656 46
all 19657
imp 19658 46
imp 19659 46
all 19660
imp 19661 46
* 343 352
* 341 354
+ 19663 19664
+ 3853 19665
+ 19666 4820
* 343 354
+ 19092 19668
+ 3844 19669
+ 19670 4982
= 19667 19671
* 607 354
+ 19097 19673
+ 19674 3901
+ 19675 19665
+ 19676 4496
* 609 354
+ 19087 19678
+ 19679 3910
+ 19680 19669
+ 19681 4658
= 19677 19682
imp 19683 46
imp 19672 19684
imp 19685 46
+ 3895 451
+ 19687 4
+ 3887 459
+ 19689 1
= 19688 19690
* 346 222
* 348 224
+ 19692 19693
* 222 346
* 224 348
+ 19695 19696
+ 19694 19697
+ 19698 451
+ 19699 11
* 348 222
* 346 224
+ 19701 19702
* 224 346
* 222 348
+ 19704 19705
+ 19703 19706
+ 19707 459
+ 19708 8
= 19700 19709
imp 19710 46
imp 19691 19711
imp 19712 46
+ 745 490
+ 19714 73
+ 763 498
+ 19716 71
= 19715 19717
+ 504 730
+ 19719 490
+ 19720 76
+ 513 714
+ 19722 498
+ 19723 78
= 19721 19724
imp 19725 46
imp 19718 19726
imp 19727 46
imp 19728 46
imp 19713 19729
imp 19730 46
imp 19731 46
all 19732
imp 19733 46
imp 19734 46
all 19735
imp 19736 46
imp 19737 46
all 19738
imp 19739 46
imp 19740 46
all 19741
imp 19742 46
+ 15342 15
= 19174 19744
imp 19745 46
imp 18626 19746
imp 19747 46
imp 19748 46
+ 1232 3696
+ 1236 3697
= 19750 19751
+ 1242 875
+ 1248 877
= 19753 19754
imp 19755 46
imp 19752 19756
imp 19757 46
imp 19758 46
all 19759
imp 19760 46
imp 19761 46
all 19762
imp 19763 46
imp 19764 46
all 19765
imp 19766 46
imp 19767 46
all 19768
imp 19769 46
imp 19770 46
+ 1232 348
+ 1236 346
= 19772 19773
imp 19774 3504
imp 19775 46
imp 19776 46
all 19777
imp 19778 46
imp 19779 46
all 19780
imp 19781 46
imp 19782 46
all 19783
imp 19784 46
imp 19785 46
all 19786
imp 19787 46
imp 19788 46
* 10 3693
+ 19227 19790
+ 18665 19791
* 1 609
* 4 607
+ 19793 19794
+ 19795 2450
+ 19792 19796
+ 19797 15
* 7 3693
+ 19219 19799
+ 18671 19800
* 4 609
* 1 607
+ 19802 19803
+ 19804 2459
+ 19801 19805
+ 19806 24
= 19798 19807
* 3 3693
+ 19246 19809
+ 19810 18659
+ 19811 19791
* 8 609
* 11 607
+ 19813 19814
+ 2466 19815
+ 19816 2450
+ 19812 19817
+ 19818 15
* 0 3693
+ 19236 19820
+ 19821 18654
+ 19822 19800
* 11 609
* 8 607
+ 19824 19825
+ 2476 19826
+ 19827 2459
+ 19823 19828
+ 19829 15
= 19819 19830
imp 19831 46
imp 19808 19832
imp 19833 46
imp 19834 46
all 19835
imp 19836 46
imp 19837 46
all 19838
imp 19839 46
imp 19840 46
all 19841
imp 19842 46
imp 19843 46
all 19844
imp 19845 46
imp 19846 46
all 19847
imp 19848 46
imp 19849 46
all 19850
imp 19851 46
imp 19852 46
all 19853
imp 19854 46
imp 19855 46
all 19856
imp 19857 46
* 24 354
+ 1697 19859
+ 18710 19860
* 19861 609
+ 19285 1690
+ 18710 19863
* 19864 607
+ 19862 19865
+ 1697 1690
+ 19867 1512
+ 19868 19863
* 19869 341
+ 19867 1492
+ 19871 19860
* 19872 343
+ 19870 19873
+ 19866 19874
+ 19875 4074
* 1141 3693
+ 19309 19877
+ 18729 19878
* 3697 19879
* 15 3693
+ 19305 19881
+ 18734 19882
* 3696 19883
+ 19880 19884
+ 19318 19881
+ 19886 18725
+ 19887 19878
* 875 19888
* 1138 3693
+ 19309 19890
+ 19891 18721
+ 19892 19882
* 877 19893
+ 19889 19894
+ 19885 19895
+ 19876 19896
* 19864 609
* 19861 607
+ 19898 19899
* 19872 341
* 19869 343
+ 19901 19902
+ 19900 19903
+ 19904 4119
* 3696 19879
* 3697 19883
+ 19906 19907
* 877 19888
* 875 19893
+ 19909 19910
+ 19908 19911
+ 19905 19912
= 19897 19913
* 19861 341
* 19864 343
+ 19915 19916
* 19872 609
* 19869 607
+ 19918 19919
+ 19917 19920
+ 19921 19874
+ 19922 4145
* 3697 19888
* 3696 19893
+ 19924 19925
* 877 19879
* 875 19883
+ 19927 19928
+ 19926 19929
+ 19930 19895
+ 19923 19931
* 19864 341
* 19861 343
+ 19933 19934
* 19869 609
* 19872 607
+ 19936 19937
+ 19935 19938
+ 19939 19903
+ 19940 4171
* 3696 19888
* 3697 19893
+ 19942 19943
* 875 19879
* 877 19883
+ 19945 19946
+ 19944 19947
+ 19948 19911
+ 19941 19949
= 19932 19950
imp 19951 46
imp 19914 19952
imp 19953 46
imp 19954 46
imp 19858 19955
imp 19956 46
imp 19957 46
imp 19789 19958
imp 19959 46
imp 19960 46
imp 19771 19961
imp 19962 46
imp 19963 46
imp 19749 19964
imp 19965 46
imp 19966 46
imp 5656 19967
imp 19968 46
imp 19969 46
imp 61 19970
imp 19971 46
imp 19972 46
imp 19743 19973
imp 19974 46
imp 19975 46
imp 19686 19976
imp 19977 46
imp 19978 46
imp 19662 19979
imp 19980 46
imp 19981 46
imp 19627 19982
imp 19983 46
imp 19984 46
imp 19561 19985
imp 19986 46
imp 19987 46
imp 19538 19988
imp 19989 46
imp 19990 46
imp 19503 19991
imp 19992 46
imp 19993 46
all 19994
imp 19995 46
imp 19996 46
all 19997
imp 19998 46
imp 19999 46
all 20000
imp 20001 46
imp 20002 46
all 20003
imp 20004 46
imp 20005 46
all 20006
imp 20007 46
imp 20008 46
all 20009
imp 20010 46
imp 20011 46
all 20012
imp 20013 46
imp 20014 46
all 20015
imp 20016 46
imp 20017 46
all 20018
imp 20019 46
imp 20020 46
all 20021
imp 20022 46
spec 19452 73 3690
+ 14410 15309
+ 20025 4
+ 14418 15303
+ 20027 1
= 20026 20028
+ 14427 14873
+ 15289 20030
+ 20031 15309
+ 20032 11
* 3984 3981
+ 20034 14435
+ 15295 20035
+ 20036 15303
+ 20037 8
= 20033 20038
imp 20039 46
imp 20029 20040
imp 20041 46
+ 14445 15353
+ 20043 15277
+ 14451 15347
+ 20045 8112
= 20044 20046
+ 15333 14460
+ 20048 15353
+ 20049 15805
+ 15338 14467
+ 20051 15347
+ 20052 15342
= 20050 20053
imp 20054 46
imp 20047 20055
imp 20056 46
imp 20057 46
imp 20042 20058
imp 20059 46
imp 20060 46
all 20061
imp 20062 46
imp 20063 46
all 20064
imp 20065 46
imp 20066 46
all 20067
imp 20068 46
imp 20069 46
all 20070
imp 20071 46
* 3697 8
+ 20073 19508
+ 18933 20074
+ 20075 15
* 3697 11
+ 19504 20077
+ 18938 20078
+ 20079 24
= 20076 20080
* 3697 4
+ 19518 20082
+ 18928 20083
+ 20084 20074
+ 20085 15
* 3697 1
+ 20087 19513
+ 18924 20088
+ 20089 20078
+ 20090 15
= 20086 20091
imp 20092 46
imp 20081 20093
imp 20094 46
imp 20095 46
all 20096
imp 20097 46
imp 20098 46
all 20099
imp 20100 46
imp 20101 46
all 20102
imp 20103 46
imp 20104 46
all 20105
imp 20106 46
* 3693 882
+ 19579 20108
+ 18963 20109
+ 20110 5306
* 3697 882
+ 19543 20112
+ 18959 20113
+ 20114 5468
= 20111 20115
* 3691 882
+ 19548 20117
+ 20118 18992
+ 20119 20109
+ 20120 4982
* 15800 882
+ 19539 20122
+ 20123 18999
+ 20124 20113
+ 20125 5144
= 20121 20126
imp 20127 46
imp 20116 20128
imp 20129 46
* 882 875
* 875 882
+ 20131 20132
+ 18987 20133
+ 20134 4
* 882 882
+ 19567 20136
+ 18983 20137
+ 20138 1
= 20135 20139
* 877 882
+ 19572 20141
* 882 877
+ 19574 20143
+ 20142 20144
+ 20145 20133
+ 20146 11
* 3696 882
+ 19563 20148
* 882 3696
+ 20150 19562
+ 20149 20151
+ 20152 20137
+ 20153 8
= 20147 20154
imp 20155 46
imp 20140 20156
imp 20157 46
* 8 882
+ 19594 20159
+ 19019 20160
+ 20161 604
* 11 882
+ 19590 20163
+ 19024 20164
+ 20165 880
= 20162 20166
* 4 882
+ 19604 20168
+ 20169 19014
+ 20170 20160
+ 20171 609
* 1 882
+ 19599 20173
+ 20174 19010
+ 20175 20164
+ 20176 602
= 20172 20177
imp 20178 46
imp 20167 20179
imp 20180 46
imp 20181 46
imp 20158 20182
imp 20183 46
imp 20184 46
all 20185
imp 20186 46
imp 20187 46
all 20188
imp 20189 46
imp 20190 46
all 20191
imp 20192 46
imp 20193 46
all 20194
imp 20195 46
* 346 8
+ 20197 19632
+ 19060 20198
+ 20199 15
* 346 11
+ 19628 20201
+ 19066 20202
+ 20203 24
= 20200 20204
* 346 4
+ 19642 20206
+ 19054 20207
+ 20208 20198
+ 20209 15
* 346 1
+ 20211 19637
+ 19049 20212
+ 20213 20202
+ 20214 15
= 20210 20215
imp 20216 46
imp 20205 20217
imp 20218 46
imp 20219 46
all 20220
imp 20221 46
imp 20222 46
all 20223
imp 20224 46
imp 20225 46
all 20226
imp 20227 46
imp 20228 46
all 20229
imp 20230 46
* 346 354
* 343 357
+ 20232 20233
+ 19093 20234
+ 20235 4658
* 346 357
+ 19668 20237
+ 19088 20238
+ 20239 4820
= 20236 20240
* 341 357
+ 19673 20242
* 346 352
+ 3900 20244
+ 20243 20245
+ 20246 20234
+ 20247 4334
* 607 357
+ 19664 20249
+ 3886 19663
+ 20250 20251
+ 20252 20238
+ 20253 4496
= 20248 20254
imp 20255 46
imp 20241 20256
imp 20257 46
* 352 352
+ 3894 20259
* 224 354
* 354 224
+ 20261 20262
+ 20260 20263
+ 20264 4
* 352 348
* 348 352
+ 20266 20267
* 354 354
+ 20269 458
+ 20268 20270
+ 20271 1
= 20265 20272
* 348 354
* 352 224
+ 20274 20275
* 354 348
* 224 352
+ 20277 20278
+ 20276 20279
+ 20280 20263
+ 20281 11
* 352 354
+ 20283 19693
* 354 352
+ 19696 20285
+ 20284 20286
+ 20287 20270
+ 20288 8
= 20282 20289
imp 20290 46
imp 20273 20291
imp 20292 46
+ 762 372
+ 394 489
+ 20294 20295
+ 20296 73
+ 744 353
+ 412 497
+ 20298 20299
+ 20300 71
= 20297 20301
+ 373 503
+ 713 411
+ 20303 20304
+ 20305 20295
+ 20306 76
+ 355 512
+ 729 393
+ 20308 20309
+ 20310 20299
+ 20311 78
= 20307 20312
imp 20313 46
imp 20302 20314
imp 20315 46
imp 20316 46
imp 20293 20317
imp 20318 46
imp 20319 46
all 20320
imp 20321 46
imp 20322 46
all 20323
imp 20324 46
imp 20325 46
all 20326
imp 20327 46
imp 20328 46
all 20329
imp 20330 46
+ 15805 15
= 19744 20332
imp 20333 46
imp 19175 20334
imp 20335 46
imp 20336 46
+ 1232 877
+ 1236 3696
= 20338 20339
+ 1242 882
+ 1248 875
= 20341 20342
imp 20343 46
imp 20340 20344
imp 20345 46
imp 20346 46
all 20347
imp 20348 46
imp 20349 46
all 20350
imp 20351 46
imp 20352 46
all 20353
imp 20354 46
imp 20355 46
all 20356
imp 20357 46
imp 20358 46
+ 1232 352
+ 1236 348
= 20360 20361
+ 1248 354
= 3501 20363
imp 20364 46
imp 20362 20365
imp 20366 46
imp 20367 46
all 20368
imp 20369 46
imp 20370 46
all 20371
imp 20372 46
imp 20373 46
all 20374
imp 20375 46
imp 20376 46
all 20377
imp 20378 46
imp 20379 46
* 10 3697
+ 19799 20381
+ 19237 20382
+ 19803 725
+ 747 2449
+ 20384 20385
+ 20383 20386
+ 20387 15
* 7 3697
+ 19790 20389
+ 19247 20390
+ 19794 709
+ 765 2458
+ 20392 20393
+ 20391 20394
+ 20395 24
= 20388 20396
* 3 3697
+ 19820 20398
+ 20399 19228
+ 20400 20382
+ 726 2465
+ 19825 764
+ 20402 20403
+ 20404 20385
+ 20401 20405
+ 20406 15
* 0 3697
+ 19809 20408
+ 20409 19220
+ 20410 20390
+ 710 2475
+ 19814 746
+ 20412 20413
+ 20414 20393
+ 20411 20415
+ 20416 15
= 20407 20417
imp 20418 46
imp 20397 20419
imp 20420 46
imp 20421 46
all 20422
imp 20423 46
imp 20424 46
all 20425
imp 20426 46
imp 20427 46
all 20428
imp 20429 46
imp 20430 46
all 20431
imp 20432 46
imp 20433 46
all 20434
imp 20435 46
imp 20436 46
all 20437
imp 20438 46
imp 20439 46
all 20440
imp 20441 46
imp 20442 46
all 20443
imp 20444 46
* 24 357
+ 1690 20446
+ 19293 20447
* 20448 607
+ 19859 1692
+ 19293 20450
* 20451 341
+ 20449 20452
+ 1690 1692
+ 20454 19286
+ 20455 20450
* 20456 343
+ 20454 19289
+ 20458 20447
* 20459 346
+ 20457 20460
+ 20453 20461
+ 20462 4074
* 1141 3697
+ 19881 20464
+ 19314 20465
* 3696 20466
* 15 3697
+ 19877 20468
+ 19319 20469
* 877 20470
+ 20467 20471
+ 19890 20468
+ 20473 19310
+ 20474 20465
* 882 20475
* 1138 3697
+ 19881 20477
+ 20478 19306
+ 20479 20469
* 875 20480
+ 20476 20481
+ 20472 20482
+ 20463 20483
* 20451 607
* 20448 341
+ 20485 20486
* 20459 343
* 20456 346
+ 20488 20489
+ 20487 20490
+ 20491 4119
* 877 20466
* 3696 20470
+ 20493 20494
* 875 20475
* 882 20480
+ 20496 20497
+ 20495 20498
+ 20492 20499
= 20484 20500
* 20448 343
* 20451 346
+ 20502 20503
* 20459 607
* 20456 341
+ 20505 20506
+ 20504 20507
+ 20508 20461
+ 20509 4145
* 3696 20475
* 877 20480
+ 20511 20512
* 875 20466
* 882 20470
+ 20514 20515
+ 20513 20516
+ 20517 20482
+ 20510 20518
* 20451 343
* 20448 346
+ 20520 20521
* 20456 607
* 20459 341
+ 20523 20524
+ 20522 20525
+ 20526 20490
+ 20527 4171
* 877 20475
* 3696 20480
+ 20529 20530
* 882 20466
* 875 20470
+ 20532 20533
+ 20531 20534
+ 20535 20498
+ 20528 20536
= 20519 20537
imp 20538 46
imp 20501 20539
imp 20540 46
imp 20541 46
imp 20445 20542
imp 20543 46
imp 20544 46
imp 20380 20545
imp 20546 46
imp 20547 46
imp 20359 20548
imp 20549 46
imp 20550 46
imp 20337 20551
imp 20552 46
imp 20553 46
imp 5494 20554
imp 20555 46
imp 20556 46
imp 61 20557
imp 20558 46
imp 20559 46
imp 20331 20560
imp 20561 46
imp 20562 46
imp 20258 20563
imp 20564 46
imp 20565 46
imp 20231 20566
imp 20567 46
imp 20568 46
imp 20196 20569
imp 20570 46
imp 20571 46
imp 20130 20572
imp 20573 46
imp 20574 46
imp 20107 20575
imp 20576 46
imp 20577 46
imp 20072 20578
imp 20579 46
imp 20580 46
all 20581
imp 20582 46
imp 20583 46
all 20584
imp 20585 46
imp 20586 46
all 20587
imp 20588 46
imp 20589 46
all 20590
imp 20591 46
imp 20592 46
all 20593
imp 20594 46
imp 20595 46
all 20596
imp 20597 46
imp 20598 46
all 20599
imp 20600 46
imp 20601 46
all 20602
imp 20603 46
imp 20604 46
all 20605
imp 20606 46
spec 20021 78 3690
+ 14896 15342
+ 14902 15277
= 20609 20610
+ 14910 15800
+ 14917 15805
= 20612 20613
imp 20614 46
imp 20611 20615
imp 20616 46
imp 20617 46
imp 14891 20618
imp 20619 46
imp 20620 46
all 20621
imp 20622 46
imp 20623 46
all 20624
imp 20625 46
imp 20626 46
all 20627
imp 20628 46
imp 20629 46
all 20630
imp 20631 46
* 3696 8
+ 20633 20077
+ 19514 20634
+ 20635 15
* 3696 11
+ 20073 20637
+ 19519 20638
+ 20639 24
= 20636 20640
* 3696 4
+ 20087 20642
+ 19509 20643
+ 20644 20634
+ 20645 15
* 3696 1
+ 20647 20082
+ 19505 20648
+ 20649 20638
+ 20650 15
= 20646 20651
imp 20652 46
imp 20641 20653
imp 20654 46
imp 20655 46
all 20656
imp 20657 46
imp 20658 46
all 20659
imp 20660 46
imp 20661 46
all 20662
imp 20663 46
imp 20664 46
all 20665
imp 20666 46
* 3697 880
+ 20148 20668
+ 19544 20669
+ 20670 5144
* 3696 880
+ 20112 20672
+ 19540 20673
+ 20674 5306
= 20671 20675
* 3693 880
+ 20117 20677
+ 20678 19573
+ 20679 20669
+ 20680 4820
* 3691 880
+ 20108 20682
+ 20683 19580
+ 20684 20673
+ 20685 4982
= 20681 20686
imp 20687 46
imp 20676 20688
imp 20689 46
* 880 882
* 882 880
+ 20691 20692
+ 19568 20693
+ 20694 4
* 880 880
+ 20136 20696
+ 19564 20697
+ 20698 1
= 20695 20699
* 875 880
+ 20141 20701
* 880 875
+ 20143 20703
+ 20702 20704
+ 20705 20693
+ 20706 11
* 877 880
+ 20132 20708
* 880 877
+ 20710 20131
+ 20709 20711
+ 20712 20697
+ 20713 8
= 20707 20714
imp 20715 46
imp 20700 20716
imp 20717 46
* 8 880
+ 20163 20719
+ 19600 20720
+ 20721 602
* 11 880
+ 20159 20723
+ 19605 20724
+ 20725 604
= 20722 20726
* 4 880
+ 20173 20728
+ 20729 19595
+ 20730 20720
+ 20731 607
* 1 880
+ 20168 20733
+ 20734 19591
+ 20735 20724
+ 20736 609
= 20732 20737
imp 20738 46
imp 20727 20739
imp 20740 46
imp 20741 46
imp 20718 20742
imp 20743 46
imp 20744 46
all 20745
imp 20746 46
imp 20747 46
all 20748
imp 20749 46
imp 20750 46
all 20751
imp 20752 46
imp 20753 46
all 20754
imp 20755 46
* 348 8
+ 20757 20201
+ 19638 20758
+ 20759 15
* 348 11
+ 20197 20761
+ 19643 20762
+ 20763 24
= 20760 20764
* 348 4
+ 20211 20766
+ 19633 20767
+ 20768 20758
+ 20769 15
* 348 1
+ 20771 20206
+ 19629 20772
+ 20773 20762
+ 20774 15
= 20770 20775
imp 20776 46
imp 20765 20777
imp 20778 46
imp 20779 46
all 20780
imp 20781 46
imp 20782 46
all 20783
imp 20784 46
imp 20785 46
all 20786
imp 20787 46
imp 20788 46
all 20789
imp 20790 46
* 348 357
* 346 359
+ 20792 20793
+ 19669 20794
+ 20795 4496
* 348 359
+ 20237 20797
+ 19665 20798
+ 20799 4658
= 20796 20800
* 343 359
+ 20242 20802
+ 20244 20274
+ 20803 20804
+ 20805 20794
+ 20806 3855
* 341 359
+ 20233 20808
+ 20267 20232
+ 20809 20810
+ 20811 20798
+ 20812 4334
= 20807 20813
imp 20814 46
imp 20801 20815
imp 20816 46
+ 20259 20269
* 359 357
* 357 359
+ 20819 20820
+ 20818 20821
+ 20822 4
+ 20285 20283
* 357 357
* 359 359
+ 20825 20826
+ 20824 20827
+ 20828 1
= 20823 20829
* 352 357
* 354 359
+ 20831 20832
* 357 352
* 359 354
+ 20834 20835
+ 20833 20836
+ 20837 20821
+ 20838 11
* 354 357
* 352 359
+ 20840 20841
* 359 352
* 357 354
+ 20843 20844
+ 20842 20845
+ 20846 20827
+ 20847 8
= 20839 20848
imp 20849 46
imp 20830 20850
imp 20851 46
+ 362 73
+ 378 71
= 20853 20854
+ 397 76
+ 415 78
= 20856 20857
imp 20858 46
imp 20855 20859
imp 20860 46
imp 20861 46
imp 20852 20862
imp 20863 46
imp 20864 46
all 20865
imp 20866 46
imp 20867 46
all 20868
imp 20869 46
imp 20870 46
all 20871
imp 20872 46
imp 20873 46
all 20874
imp 20875 46
+ 15800 15
= 20332 20877
imp 20878 46
imp 19745 20879
imp 20880 46
imp 20881 46
+ 1232 875
+ 1236 877
= 20883 20884
+ 1242 880
+ 1248 882
= 20886 20887
imp 20888 46
imp 20885 20889
imp 20890 46
imp 20891 46
all 20892
imp 20893 46
imp 20894 46
all 20895
imp 20896 46
imp 20897 46
all 20898
imp 20899 46
imp 20900 46
all 20901
imp 20902 46
imp 20903 46
+ 1232 354
+ 1236 352
= 20905 20906
+ 1242 359
+ 1248 357
= 20908 20909
imp 20910 46
imp 20907 20911
imp 20912 46
imp 20913 46
all 20914
imp 20915 46
imp 20916 46
all 20917
imp 20918 46
imp 20919 46
all 20920
imp 20921 46
imp 20922 46
all 20923
imp 20924 46
imp 20925 46
* 10 3696
+ 20389 20927
+ 19810 20928
+ 20929 715
+ 20930 15
* 7 3696
+ 20381 20932
+ 19821 20933
+ 20934 731
+ 20935 24
= 20931 20936
* 3 3696
+ 20408 20938
+ 20939 19800
+ 20940 20928
+ 20941 750
+ 20942 15
* 0 3696
+ 20398 20944
+ 20945 19791
+ 20946 20933
+ 20947 768
+ 20948 15
= 20943 20949
imp 20950 46
imp 20937 20951
imp 20952 46
imp 20953 46
all 20954
imp 20955 46
imp 20956 46
all 20957
imp 20958 46
imp 20959 46
all 20960
imp 20961 46
imp 20962 46
all 20963
imp 20964 46
imp 20965 46
all 20966
imp 20967 46
imp 20968 46
all 20969
imp 20970 46
imp 20971 46
all 20972
imp 20973 46
imp 20974 46
all 20975
imp 20976 46
* 24 359
+ 1692 20978
+ 19867 20979
* 20980 341
+ 20446 1701
+ 19867 20982
* 20983 343
+ 20981 20984
+ 1692 1701
+ 20986 19860
+ 20987 20982
* 20988 346
+ 20986 19863
+ 20990 20979
* 20991 348
+ 20989 20992
+ 20985 20993
+ 20994 4074
* 1141 3696
+ 20468 20996
+ 19886 20997
* 877 20998
* 15 3696
+ 20464 21000
+ 19891 21001
* 875 21002
+ 20999 21003
+ 20477 21000
+ 21005 19882
+ 21006 20997
* 880 21007
* 1138 3696
+ 20468 21009
+ 21010 19878
+ 21011 21001
* 882 21012
+ 21008 21013
+ 21004 21014
+ 20995 21015
* 20983 341
* 20980 343
+ 21017 21018
* 20991 346
* 20988 348
+ 21020 21021
+ 21019 21022
+ 21023 4119
* 875 20998
* 877 21002
+ 21025 21026
* 882 21007
* 880 21012
+ 21028 21029
+ 21027 21030
+ 21024 21031
= 21016 21032
* 20980 346
* 20983 348
+ 21034 21035
* 20991 341
* 20988 343
+ 21037 21038
+ 21036 21039
+ 21040 20993
+ 21041 4145
* 877 21007
* 875 21012
+ 21043 21044
* 882 20998
* 880 21002
+ 21046 21047
+ 21045 21048
+ 21049 21014
+ 21042 21050
* 20983 346
* 20980 348
+ 21052 21053
* 20988 341
* 20991 343
+ 21055 21056
+ 21054 21057
+ 21058 21022
+ 21059 4171
* 875 21007
* 877 21012
+ 21061 21062
* 880 20998
* 882 21002
+ 21064 21065
+ 21063 21066
+ 21067 21030
+ 21060 21068
= 21051 21069
imp 21070 46
imp 21033 21071
imp 21072 46
imp 21073 46
imp 20977 21074
imp 21075 46
imp 21076 46
imp 20926 21077
imp 21078 46
imp 21079 46
imp 20904 21080
imp 21081 46
imp 21082 46
imp 20882 21083
imp 21084 46
imp 21085 46
imp 5332 21086
imp 21087 46
imp 21088 46
imp 61 21089
imp 21090 46
imp 21091 46
imp 20876 21092
imp 21093 46
imp 21094 46
imp 20817 21095
imp 21096 46
imp 21097 46
imp 20791 21098
imp 21099 46
imp 21100 46
imp 20756 21101
imp 21102 46
imp 21103 46
imp 20690 21104
imp 21105 46
imp 21106 46
imp 20667 21107
imp 21108 46
imp 21109 46
imp 20632 21110
imp 21111 46
imp 21112 46
all 21113
imp 21114 46
imp 21115 46
all 21116
imp 21117 46
imp 21118 46
all 21119
imp 21120 46
imp 21121 46
all 21122
imp 21123 46
imp 21124 46
all 21125
imp 21126 46
imp 21127 46
all 21128
imp 21129 46
imp 21130 46
all 21131
imp 21132 46
imp 21133 46
all 21134
imp 21135 46
spec 20605 76 3690
+ 15336 15805
= 21138 15343
+ 15349 3691
+ 15355 15800
= 21140 21141
imp 21142 46
imp 21139 21143
imp 21144 46
imp 21145 46
imp 15332 21146
imp 21147 46
imp 21148 46
all 21149
imp 21150 46
imp 21151 46
all 21152
imp 21153 46
imp 21154 46
all 21155
imp 21156 46
imp 21157 46
all 21158
imp 21159 46
* 877 8
+ 21161 20637
+ 20083 21162
+ 21163 15
* 877 11
+ 20633 21165
+ 20088 21166
+ 21167 24
= 21164 21168
* 877 4
+ 20647 21170
+ 20078 21171
+ 21172 21162
+ 21173 15
* 877 1
+ 21175 20642
+ 20074 21176
+ 21177 21166
+ 21178 15
= 21174 21179
imp 21180 46
imp 21169 21181
imp 21182 46
imp 21183 46
all 21184
imp 21185 46
imp 21186 46
all 21187
imp 21188 46
imp 21189 46
all 21190
imp 21191 46
imp 21192 46
all 21193
imp 21194 46
* 3696 604
+ 20708 21196
+ 20113 21197
+ 21198 4982
* 877 604
+ 20672 21200
+ 20109 21201
+ 21202 5144
= 21199 21203
* 3697 604
+ 20677 21205
+ 21206 20142
+ 21207 21197
+ 21208 4658
* 3693 604
+ 20668 21210
+ 21211 20149
+ 21212 21201
+ 21213 4820
= 21209 21214
imp 21215 46
imp 21204 21216
imp 21217 46
* 604 880
* 880 604
+ 21219 21220
+ 20137 21221
+ 21222 4
* 604 604
+ 20696 21224
+ 20133 21225
+ 21226 1
= 21223 21227
* 882 604
+ 20701 21229
* 604 882
+ 20703 21231
+ 21230 21232
+ 21233 21221
+ 21234 11
* 875 604
+ 20692 21236
* 604 875
+ 21238 20691
+ 21237 21239
+ 21240 21225
+ 21241 8
= 21235 21242
imp 21243 46
imp 21228 21244
imp 21245 46
* 8 604
+ 20723 21247
+ 20169 21248
+ 21249 609
* 11 604
+ 20719 21251
+ 20174 21252
+ 21253 602
= 21250 21254
* 4 604
+ 20733 21256
+ 21257 20164
+ 21258 21248
+ 21259 341
* 1 604
+ 20728 21261
+ 21262 20160
+ 21263 21252
+ 21264 607
= 21260 21265
imp 21266 46
imp 21255 21267
imp 21268 46
imp 21269 46
imp 21246 21270
imp 21271 46
imp 21272 46
all 21273
imp 21274 46
imp 21275 46
all 21276
imp 21277 46
imp 21278 46
all 21279
imp 21280 46
imp 21281 46
all 21282
imp 21283 46
+ 3463 20761
+ 20207 21285
+ 21286 15
+ 20757 3447
+ 20212 21288
+ 21289 24
= 21287 21290
+ 20771 3415
+ 20202 21292
+ 21293 21285
+ 21294 15
+ 3429 20766
+ 20198 21296
+ 21297 21288
+ 21298 15
= 21295 21299
imp 21300 46
imp 21291 21301
imp 21302 46
imp 21303 46
all 21304
imp 21305 46
imp 21306 46
all 21307
imp 21308 46
imp 21309 46
all 21310
imp 21311 46
imp 21312 46
all 21313
imp 21314 46
* 348 327
+ 20841 21316
+ 20238 21317
+ 21318 4334
* 352 327
+ 20797 21320
+ 20234 21321
+ 21322 4496
= 21319 21323
* 346 327
+ 20802 21325
+ 20274 20831
+ 21326 21327
+ 21328 21317
+ 21329 3846
* 343 327
+ 20793 21331
+ 20283 20792
+ 21332 21333
+ 21334 21321
+ 21335 3855
= 21330 21336
imp 21337 46
imp 21324 21338
imp 21339 46
+ 20269 20825
* 327 359
* 359 327
+ 21342 21343
+ 21341 21344
+ 21345 4
+ 20844 20840
+ 20826 2614
+ 21347 21348
+ 21349 1
= 21346 21350
* 357 327
+ 20832 21352
* 327 357
+ 20835 21354
+ 21353 21355
+ 21356 21344
+ 21357 11
* 354 327
+ 20820 21359
* 327 354
+ 21361 20819
+ 21360 21362
+ 21363 21348
+ 21364 8
= 21358 21365
imp 21366 46
imp 21351 21367
imp 21368 46
+ 373 408
+ 376 2467
+ 21370 21371
+ 21372 73
+ 355 390
+ 360 2477
+ 21374 21375
+ 21376 329
= 21373 21377
+ 409 2454
+ 412 358
+ 21379 21380
+ 21381 21371
+ 21382 76
+ 391 2445
+ 394 375
+ 21384 21385
+ 21386 21375
+ 21387 78
= 21383 21388
imp 21389 46
imp 21378 21390
imp 21391 46
imp 21392 46
imp 21369 21393
imp 21394 46
imp 21395 46
all 21396
imp 21397 46
imp 21398 46
all 21399
imp 21400 46
imp 21401 46
all 21402
imp 21403 46
imp 21404 46
all 21405
imp 21406 46
+ 1604 5
+ 21408 13
+ 21409 3866
+ 17 1597
+ 21411 22
+ 21412 3876
= 21410 21413
+ 1622 28
+ 21415 32
+ 21416 13
+ 21417 3966
+ 36 1614
+ 21419 41
+ 21420 22
+ 21421 3968
= 21418 21422
imp 21423 46
imp 21414 21424
imp 21425 46
+ 3691 15
= 20877 21427
imp 21428 46
imp 20333 21429
imp 21430 46
imp 21431 46
+ 1232 882
+ 1236 875
= 21433 21434
+ 1242 604
+ 1248 880
= 21436 21437
imp 21438 46
imp 21435 21439
imp 21440 46
imp 21441 46
all 21442
imp 21443 46
imp 21444 46
all 21445
imp 21446 46
imp 21447 46
all 21448
imp 21449 46
imp 21450 46
all 21451
imp 21452 46
imp 21453 46
+ 1232 357
+ 1236 354
= 21455 21456
+ 1242 327
+ 1248 359
= 21458 21459
imp 21460 46
imp 21457 21461
imp 21462 46
imp 21463 46
all 21464
imp 21465 46
imp 21466 46
all 21467
imp 21468 46
imp 21469 46
all 21470
imp 21471 46
imp 21472 46
all 21473
imp 21474 46
imp 21475 46
* 10 877
+ 20932 21477
+ 20399 21478
+ 726 761
+ 21480 20309
+ 21479 21481
+ 21482 15
* 7 877
+ 20927 21484
+ 20409 21485
+ 710 743
+ 21487 20304
+ 21486 21488
+ 21489 24
= 21483 21490
* 3 877
+ 20944 21492
+ 21493 20390
+ 21494 21478
+ 765 712
+ 20294 21496
+ 21497 20309
+ 21495 21498
+ 21499 15
* 0 877
+ 20938 21501
+ 21502 20382
+ 21503 21485
+ 747 728
+ 20298 21505
+ 21506 20304
+ 21504 21507
+ 21508 15
= 21500 21509
imp 21510 46
imp 21491 21511
imp 21512 46
imp 21513 46
all 21514
imp 21515 46
imp 21516 46
all 21517
imp 21518 46
imp 21519 46
all 21520
imp 21521 46
imp 21522 46
all 21523
imp 21524 46
imp 21525 46
all 21526
imp 21527 46
imp 21528 46
all 21529
imp 21530 46
imp 21531 46
all 21532
imp 21533 46
imp 21534 46
all 21535
imp 21536 46
* 24 327
+ 1701 21538
+ 20454 21539
* 21540 343
+ 20978 1888
+ 20454 21542
* 21543 346
+ 21541 21544
+ 1701 1888
+ 21546 20447
+ 21547 21542
* 21548 348
+ 21546 20450
+ 21550 21539
* 21551 352
+ 21549 21552
+ 21545 21553
+ 1731 4069
+ 21555 4073
+ 21554 21556
+ 21000 1534
+ 20473 21558
* 875 21559
+ 20996 1515
+ 20478 21561
* 882 21562
+ 21560 21563
+ 21009 1515
+ 21565 20469
+ 21566 21558
* 604 21567
+ 21000 1495
+ 21569 20465
+ 21570 21561
* 880 21571
+ 21568 21572
+ 21564 21573
+ 21557 21574
* 21543 343
* 21540 346
+ 21576 21577
* 21551 348
* 21548 352
+ 21579 21580
+ 21578 21581
+ 1682 4114
+ 21583 4118
+ 21582 21584
* 882 21559
* 875 21562
+ 21586 21587
* 880 21567
* 604 21571
+ 21589 21590
+ 21588 21591
+ 21585 21592
= 21575 21593
* 21540 348
* 21543 352
+ 21595 21596
* 21551 343
* 21548 346
+ 21598 21599
+ 21597 21600
+ 21601 21553
+ 1785 4142
+ 4140 21603
+ 21604 4073
+ 21602 21605
* 875 21567
* 882 21571
+ 21607 21608
* 880 21559
* 604 21562
+ 21610 21611
+ 21609 21612
+ 21613 21573
+ 21606 21614
* 21543 348
* 21540 352
+ 21616 21617
* 21548 343
* 21551 346
+ 21619 21620
+ 21618 21621
+ 21622 21581
+ 1759 4168
+ 4166 21624
+ 21625 4118
+ 21623 21626
* 882 21567
* 875 21571
+ 21628 21629
* 604 21559
* 880 21562
+ 21631 21632
+ 21630 21633
+ 21634 21591
+ 21627 21635
= 21615 21636
imp 21637 46
imp 21594 21638
imp 21639 46
imp 21640 46
imp 21537 21641
imp 21642 46
imp 21643 46
imp 21476 21644
imp 21645 46
imp 21646 46
imp 21454 21647
imp 21648 46
imp 21649 46
imp 21432 21650
imp 21651 46
imp 21652 46
imp 21426 21653
imp 21654 46
imp 21655 46
imp 61 21656
imp 21657 46
imp 21658 46
imp 21407 21659
imp 21660 46
imp 21661 46
imp 21340 21662
imp 21663 46
imp 21664 46
imp 21315 21665
imp 21666 46
imp 21667 46
imp 21284 21668
imp 21669 46
imp 21670 46
imp 21218 21671
imp 21672 46
imp 21673 46
imp 21195 21674
imp 21675 46
imp 21676 46
imp 21160 21677
imp 21678 46
imp 21679 46
all 21680
imp 21681 46
imp 21682 46
all 21683
imp 21684 46
imp 21685 46
all 21686
imp 21687 46
imp 21688 46
all 21689
imp 21690 46
imp 21691 46
all 21692
imp 21693 46
imp 21694 46
all 21695
imp 21696 46
imp 21697 46
all 21698
imp 21699 46
spec 21134 0 3690
+ 15811 3693
+ 15816 3691
= 21702 21703
imp 21704 46
imp 15807 21705
imp 21706 46
imp 21707 46
imp 15796 21708
imp 21709 46
imp 21710 46
all 21711
imp 21712 46
imp 21713 46
all 21714
imp 21715 46
imp 21716 46
all 21717
imp 21718 46
imp 21719 46
all 21720
imp 21721 46
+ 17224 21165
+ 20643 21723
+ 21724 15
+ 21161 17229
+ 20648 21726
+ 21727 24
= 21725 21728
+ 21175 17219
+ 20638 21730
+ 21731 21723
+ 21732 15
+ 17215 21170
+ 20634 21734
+ 21735 21726
+ 21736 15
= 21733 21737
imp 21738 46
imp 21729 21739
imp 21740 46
imp 21741 46
all 21742
imp 21743 46
imp 21744 46
all 21745
imp 21746 46
imp 21747 46
all 21748
imp 21749 46
imp 21750 46
all 21751
imp 21752 46
* 877 602
+ 21236 21754
+ 20673 21755
+ 21756 4820
+ 21200 17250
+ 20669 21758
+ 21759 4982
= 21757 21760
* 3696 602
+ 21205 21762
+ 21763 20702
+ 21764 21755
+ 21765 4496
* 3697 602
+ 21196 21767
+ 21768 20709
+ 21769 21758
+ 21770 4658
= 21766 21771
imp 21772 46
imp 21761 21773
imp 21774 46
* 602 604
+ 21776 17271
+ 20697 21777
+ 21778 4
* 602 602
+ 21224 21780
+ 20693 21781
+ 21782 1
= 21779 21783
+ 21229 17264
* 602 880
+ 21231 21786
+ 21785 21787
+ 21788 21777
+ 21789 11
+ 21220 17256
* 602 882
+ 21792 21219
+ 21791 21793
+ 21794 21781
+ 21795 8
= 21790 21796
imp 21797 46
imp 21784 21798
imp 21799 46
+ 21251 19240
+ 20729 21801
+ 21802 607
+ 21247 19250
+ 20734 21804
+ 21805 609
= 21803 21806
+ 21261 19230
+ 21808 20724
+ 21809 21801
+ 21810 343
+ 21256 19222
+ 21812 20720
+ 21813 21804
+ 21814 341
= 21811 21815
imp 21816 46
imp 21807 21817
imp 21818 46
imp 21819 46
imp 21800 21820
imp 21821 46
imp 21822 46
all 21823
imp 21824 46
imp 21825 46
all 21826
imp 21827 46
imp 21828 46
all 21829
imp 21830 46
imp 21831 46
all 21832
imp 21833 46
+ 20767 3448
+ 21835 15
+ 20772 3465
+ 21837 24
= 21836 21838
+ 20762 3431
+ 21840 3448
+ 21841 15
+ 20758 3416
+ 21843 3465
+ 21844 15
= 21842 21845
imp 21846 46
imp 21839 21847
imp 21848 46
imp 21849 46
all 21850
imp 21851 46
imp 21852 46
all 21853
imp 21854 46
imp 21855 46
all 21856
imp 21857 46
imp 21858 46
all 21859
imp 21860 46
* 352 329
+ 21359 21862
+ 20798 21863
+ 21864 3855
* 354 329
+ 21320 21866
+ 20794 21867
+ 21868 4334
= 21865 21869
* 348 329
+ 21325 21871
+ 21872 20833
+ 21873 21863
+ 21874 3876
* 346 329
+ 21316 21876
+ 21877 20842
+ 21878 21867
+ 21879 3846
= 21875 21880
imp 21881 46
imp 21870 21882
imp 21883 46
+ 20827 2624
+ 21885 4
+ 20821 2616
+ 21887 1
= 21886 21888
* 359 329
+ 21352 21890
* 329 359
+ 21354 21892
+ 21891 21893
+ 21894 2624
+ 21895 11
* 357 329
+ 21343 21897
* 329 357
+ 21899 21342
+ 21898 21900
+ 21901 2616
+ 21902 8
= 21896 21903
imp 21904 46
imp 21889 21905
imp 21906 46
+ 392 2479
+ 21908 334
+ 410 2469
+ 21910 332
= 21909 21911
+ 2447 377
+ 21913 2479
+ 21914 76
+ 2456 361
+ 21916 2469
+ 21917 78
= 21915 21918
imp 21919 46
imp 21912 21920
imp 21921 46
imp 21922 46
imp 21907 21923
imp 21924 46
imp 21925 46
all 21926
imp 21927 46
imp 21928 46
all 21929
imp 21930 46
imp 21931 46
all 21932
imp 21933 46
imp 21934 46
all 21935
imp 21936 46
+ 1618 13
+ 21938 3968
+ 1627 22
+ 21940 3866
= 21939 21941
+ 1609 32
+ 21943 13
+ 21944 3973
+ 1601 41
+ 21946 22
+ 21947 3966
= 21945 21948
imp 21949 46
imp 21942 21950
imp 21951 46
+ 3693 15
= 21427 21953
imp 21954 46
imp 20878 21955
imp 21956 46
imp 21957 46
+ 1232 880
+ 1236 882
= 21959 21960
+ 1242 602
+ 1248 604
= 21962 21963
imp 21964 46
imp 21961 21965
imp 21966 46
imp 21967 46
all 21968
imp 21969 46
imp 21970 46
all 21971
imp 21972 46
imp 21973 46
all 21974
imp 21975 46
imp 21976 46
all 21977
imp 21978 46
imp 21979 46
+ 1232 359
+ 1236 357
= 21981 21982
+ 1242 329
+ 1248 327
= 21984 21985
imp 21986 46
imp 21983 21987
imp 21988 46
imp 21989 46
all 21990
imp 21991 46
imp 21992 46
all 21993
imp 21994 46
imp 21995 46
all 21996
imp 21997 46
imp 21998 46
all 21999
imp 22000 46
imp 22001 46
* 10 875
+ 21484 22003
+ 20939 22004
+ 745 413
+ 22005 22006
+ 22007 15
* 7 875
+ 21477 22009
+ 20945 22010
+ 763 395
+ 22011 22012
+ 22013 24
= 22008 22014
* 3 875
+ 21501 22016
+ 22017 20933
+ 22018 22004
+ 356 730
+ 22020 413
+ 22019 22021
+ 22022 15
* 0 875
+ 21492 22024
+ 22025 20928
+ 22026 22010
+ 374 714
+ 22028 395
+ 22027 22029
+ 22030 15
= 22023 22031
imp 22032 46
imp 22015 22033
imp 22034 46
imp 22035 46
all 22036
imp 22037 46
imp 22038 46
all 22039
imp 22040 46
imp 22041 46
all 22042
imp 22043 46
imp 22044 46
all 22045
imp 22046 46
imp 22047 46
all 22048
imp 22049 46
imp 22050 46
all 22051
imp 22052 46
imp 22053 46
all 22054
imp 22055 46
imp 22056 46
all 22057
imp 22058 46
* 24 329
+ 1888 22060
+ 20986 22061
* 22062 346
+ 21538 1881
+ 20986 22064
* 22065 348
+ 22063 22066
+ 1888 1881
+ 22068 20979
+ 22069 22064
* 22070 352
+ 22068 20982
+ 22072 22061
* 22073 354
+ 22071 22074
+ 22067 22075
+ 1757 4073
+ 22076 22077
+ 21005 1549
* 882 22079
+ 21010 1535
* 880 22081
+ 22080 22082
+ 1497 21001
+ 22084 1549
* 602 22085
+ 1517 20997
+ 22087 1535
* 604 22088
+ 22086 22089
+ 22083 22090
+ 22078 22091
* 22065 346
* 22062 348
+ 22093 22094
* 22073 352
* 22070 354
+ 22096 22097
+ 22095 22098
+ 1783 4118
+ 22099 22100
* 880 22079
* 882 22081
+ 22102 22103
* 604 22085
* 602 22088
+ 22105 22106
+ 22104 22107
+ 22101 22108
= 22092 22109
* 22062 352
* 22065 354
+ 22111 22112
* 22073 346
* 22070 348
+ 22114 22115
+ 22113 22116
+ 22117 22075
+ 4140 1735
+ 22119 4073
+ 22118 22120
* 882 22085
* 880 22088
+ 22122 22123
* 604 22079
* 602 22081
+ 22125 22126
+ 22124 22127
+ 22128 22090
+ 22121 22129
* 22065 352
* 22062 354
+ 22131 22132
* 22070 346
* 22073 348
+ 22134 22135
+ 22133 22136
+ 22137 22098
+ 4166 1686
+ 22139 4118
+ 22138 22140
* 880 22085
* 882 22088
+ 22142 22143
* 602 22079
* 604 22081
+ 22145 22146
+ 22144 22147
+ 22148 22107
+ 22141 22149
= 22130 22150
imp 22151 46
imp 22110 22152
imp 22153 46
imp 22154 46
imp 22059 22155
imp 22156 46
imp 22157 46
imp 22002 22158
imp 22159 46
imp 22160 46
imp 21980 22161
imp 22162 46
imp 22163 46
imp 21958 22164
imp 22165 46
imp 22166 46
imp 21952 22167
imp 22168 46
imp 22169 46
imp 61 22170
imp 22171 46
imp 22172 46
imp 21937 22173
imp 22174 46
imp 22175 46
imp 21884 22176
imp 22177 46
imp 22178 46
imp 21861 22179
imp 22180 46
imp 22181 46
imp 21834 22182
imp 22183 46
imp 22184 46
imp 21775 22185
imp 22186 46
imp 22187 46
imp 21753 22188
imp 22189 46
imp 22190 46
imp 21722 22191
imp 22192 46
imp 22193 46
all 22194
imp 22195 46
imp 22196 46
all 22197
imp 22198 46
imp 22199 46
all 22200
imp 22201 46
imp 22202 46
all 22203
imp 22204 46
imp 22205 46
all 22206
imp 22207 46
imp 22208 46
all 22209
imp 22210 46
spec 21698 3 3690
+ 16271 3697
= 22213 16277
imp 22214 46
imp 16267 22215
imp 22216 46
imp 22217 46
imp 16258 22218
imp 22219 46
imp 22220 46
all 22221
imp 22222 46
imp 22223 46
all 22224
imp 22225 46
imp 22226 46
all 22227
imp 22228 46
imp 22229 46
all 22230
imp 22231 46
+ 17717 17229
+ 21171 22233
+ 22234 15
+ 17224 17724
+ 21176 22236
+ 22237 24
= 22235 22238
+ 17215 17712
+ 21166 22240
+ 22241 22233
+ 22242 15
+ 17706 17219
+ 21162 22244
+ 22245 22236
+ 22246 15
= 22243 22247
imp 22248 46
imp 22239 22249
imp 22250 46
imp 22251 46
all 22252
imp 22253 46
imp 22254 46
all 22255
imp 22256 46
imp 22257 46
all 22258
imp 22259 46
imp 22260 46
all 22261
imp 22262 46
* 875 609
+ 17256 22264
+ 21201 22265
+ 22266 4658
+ 17250 17745
+ 21197 22268
+ 22269 4820
= 22267 22270
* 877 609
+ 21762 22272
+ 22273 21230
+ 22274 22265
+ 22275 4334
* 3696 609
+ 21754 22277
+ 22278 21237
+ 22279 22268
+ 22280 4496
= 22276 22281
imp 22282 46
imp 22271 22283
imp 22284 46
* 609 602
+ 22286 17766
+ 21225 22287
+ 22288 4
* 609 609
+ 21780 22290
+ 21221 22291
+ 22292 1
= 22289 22293
+ 17264 17760
* 609 604
+ 21786 22296
+ 22295 22297
+ 22298 22287
+ 22299 11
+ 17271 17752
* 609 880
+ 22302 21776
+ 22301 22303
+ 22304 22291
+ 22305 8
= 22300 22306
imp 22307 46
imp 22294 22308
imp 22309 46
+ 19250 19813
+ 21257 22311
+ 22312 341
+ 19240 19824
+ 21262 22314
+ 22315 607
= 22313 22316
+ 19222 19802
+ 22318 21252
+ 22319 22311
+ 22320 346
+ 19230 19793
+ 22322 21248
+ 22323 22314
+ 22324 343
= 22321 22325
imp 22326 46
imp 22317 22327
imp 22328 46
imp 22329 46
imp 22310 22330
imp 22331 46
imp 22332 46
all 22333
imp 22334 46
imp 22335 46
all 22336
imp 22337 46
imp 22338 46
all 22339
imp 22340 46
imp 22341 46
all 22342
imp 22343 46
+ 3417 3464
+ 21292 22345
+ 22346 15
+ 3446 3433
+ 21296 22348
+ 22349 24
= 22347 22350
+ 3414 3450
+ 21288 22352
+ 22353 22345
+ 22354 15
+ 3466 3430
+ 21285 22356
+ 22357 22348
+ 22358 15
= 22355 22359
imp 22360 46
imp 22351 22361
imp 22362 46
imp 22363 46
all 22364
imp 22365 46
imp 22366 46
all 22367
imp 22368 46
imp 22369 46
all 22370
imp 22371 46
imp 22372 46
all 22373
imp 22374 46
* 354 332
+ 21897 22376
+ 21321 22377
+ 22378 3846
* 357 332
+ 21866 22380
+ 21317 22381
+ 22382 3855
= 22379 22383
* 352 332
+ 21871 22385
+ 22386 21353
+ 22387 22377
+ 22388 3866
* 348 332
+ 21862 22390
+ 22391 21360
+ 22392 22381
+ 22393 3876
= 22389 22394
imp 22395 46
imp 22384 22396
imp 22397 46
+ 2644 2640
+ 21348 22399
+ 22400 4
+ 2615 2625
+ 21344 22402
+ 22403 1
= 22401 22404
+ 21890 2631
+ 21892 2634
+ 22406 22407
+ 22408 22399
+ 22409 11
* 359 332
+ 2623 22411
* 332 359
+ 22413 2622
+ 22412 22414
+ 22415 22402
+ 22416 8
= 22410 22417
imp 22418 46
imp 22405 22419
imp 22420 46
+ 2468 2457
+ 21379 22422
+ 22423 217
+ 2478 2448
+ 21384 22425
+ 22426 334
= 22424 22427
+ 2455 2474
+ 22429 21375
+ 22430 22422
+ 22431 76
+ 2446 2464
+ 22433 21371
+ 22434 22425
+ 22435 219
= 22432 22436
imp 22437 46
imp 22428 22438
imp 22439 46
imp 22440 46
imp 22421 22441
imp 22442 46
imp 22443 46
all 22444
imp 22445 46
imp 22446 46
all 22447
imp 22448 46
imp 22449 46
all 22450
imp 22451 46
imp 22452 46
all 22453
imp 22454 46
+ 1625 84
+ 9 93
+ 22456 22457
+ 22458 3966
+ 72 1617
+ 101 21
+ 22460 22461
+ 22462 3968
= 22459 22463
+ 1599 102
+ 83 31
+ 22465 22466
+ 22467 22457
+ 22468 3971
+ 92 1608
+ 39 74
+ 22470 22471
+ 22472 22461
+ 22473 3973
= 22469 22474
imp 22475 46
imp 22464 22476
imp 22477 46
+ 3697 15
= 21953 22479
imp 22480 46
imp 21428 22481
imp 22482 46
imp 22483 46
+ 1232 604
+ 1236 880
= 22485 22486
+ 1242 609
+ 1248 602
= 22488 22489
imp 22490 46
imp 22487 22491
imp 22492 46
imp 22493 46
all 22494
imp 22495 46
imp 22496 46
all 22497
imp 22498 46
imp 22499 46
all 22500
imp 22501 46
imp 22502 46
all 22503
imp 22504 46
imp 22505 46
+ 1232 327
+ 1236 359
= 22507 22508
+ 1242 332
+ 1248 329
= 22510 22511
imp 22512 46
imp 22509 22513
imp 22514 46
imp 22515 46
all 22516
imp 22517 46
imp 22518 46
all 22519
imp 22520 46
imp 22521 46
all 22522
imp 22523 46
imp 22524 46
all 22525
imp 22526 46
imp 22527 46
* 10 882
+ 22009 22529
+ 21493 22530
+ 20294 21385
+ 22531 22532
+ 22533 15
* 7 882
+ 22003 22535
+ 21502 22536
+ 20298 21380
+ 22537 22538
+ 22539 24
= 22534 22540
* 3 882
+ 22024 22542
+ 22543 21485
+ 22544 22530
+ 21370 20304
+ 22546 21385
+ 22545 22547
+ 22548 15
* 0 882
+ 22016 22550
+ 22551 21478
+ 22552 22536
+ 21374 20309
+ 22554 21380
+ 22553 22555
+ 22556 15
= 22549 22557
imp 22558 46
imp 22541 22559
imp 22560 46
imp 22561 46
all 22562
imp 22563 46
imp 22564 46
all 22565
imp 22566 46
imp 22567 46
all 22568
imp 22569 46
imp 22570 46
all 22571
imp 22572 46
imp 22573 46
all 22574
imp 22575 46
imp 22576 46
all 22577
imp 22578 46
imp 22579 46
all 22580
imp 22581 46
imp 22582 46
all 22583
imp 22584 46
* 24 332
+ 1881 22586
+ 21546 22587
* 22588 348
+ 22060 1883
+ 21546 22590
* 22591 352
+ 22589 22592
+ 1881 1883
+ 22594 21539
+ 22595 22590
* 22596 354
+ 22594 21542
+ 22598 22587
* 22599 357
+ 22597 22600
+ 22593 22601
* 1067 71
+ 1782 22603
* 1076 73
+ 22605 4072
+ 22604 22606
+ 22602 22607
+ 1496 1518
+ 21565 22609
* 880 22610
+ 1548 1498
+ 21569 22612
* 604 22613
+ 22611 22614
+ 1516 1498
+ 22616 21561
+ 22617 22609
* 609 22618
+ 1496 1532
+ 22620 21558
+ 22621 22612
* 602 22622
+ 22619 22623
+ 22615 22624
+ 22608 22625
* 22591 348
* 22588 352
+ 22627 22628
* 22599 354
* 22596 357
+ 22630 22631
+ 22629 22632
* 1064 71
+ 1756 22634
* 1072 73
+ 22636 4117
+ 22635 22637
+ 22633 22638
* 604 22610
* 880 22613
+ 22640 22641
* 602 22618
* 609 22622
+ 22643 22644
+ 22642 22645
+ 22639 22646
= 22626 22647
* 22588 354
* 22591 357
+ 22649 22650
* 22599 348
* 22596 352
+ 22652 22653
+ 22651 22654
+ 22655 22601
* 1064 73
+ 22657 4139
* 1076 71
+ 1685 22659
+ 22658 22660
+ 22661 22606
+ 22656 22662
* 880 22618
* 604 22622
+ 22664 22665
* 602 22610
* 609 22613
+ 22667 22668
+ 22666 22669
+ 22670 22624
+ 22663 22671
* 22591 354
* 22588 357
+ 22673 22674
* 22596 348
* 22599 352
+ 22676 22677
+ 22675 22678
+ 22679 22632
* 1067 73
+ 22681 4165
* 1072 71
+ 1734 22683
+ 22682 22684
+ 22685 22637
+ 22680 22686
* 604 22618
* 880 22622
+ 22688 22689
* 609 22610
* 602 22613
+ 22691 22692
+ 22690 22693
+ 22694 22645
+ 22687 22695
= 22672 22696
imp 22697 46
imp 22648 22698
imp 22699 46
imp 22700 46
imp 22585 22701
imp 22702 46
imp 22703 46
imp 22528 22704
imp 22705 46
imp 22706 46
imp 22506 22707
imp 22708 46
imp 22709 46
imp 22484 22710
imp 22711 46
imp 22712 46
imp 22478 22713
imp 22714 46
imp 22715 46
imp 61 22716
imp 22717 46
imp 22718 46
imp 22455 22719
imp 22720 46
imp 22721 46
imp 22398 22722
imp 22723 46
imp 22724 46
imp 22375 22725
imp 22726 46
imp 22727 46
imp 22344 22728
imp 22729 46
imp 22730 46
imp 22285 22731
imp 22732 46
imp 22733 46
imp 22263 22734
imp 22735 46
imp 22736 46
imp 22232 22737
imp 22738 46
imp 22739 46
all 22740
imp 22741 46
imp 22742 46
all 22743
imp 22744 46
imp 22745 46
all 22746
imp 22747 46
imp 22748 46
all 22749
imp 22750 46
imp 22751 46
all 22752
imp 22753 46
spec 22209 10 3690
+ 21730 17725
+ 22756 15
+ 21734 17719
+ 22758 24
= 22757 22759
+ 21726 17708
+ 22761 17725
+ 22762 15
+ 21723 17713
+ 22764 17719
+ 22765 15
= 22763 22766
imp 22767 46
imp 22760 22768
imp 22769 46
imp 22770 46
all 22771
imp 22772 46
imp 22773 46
all 22774
imp 22775 46
imp 22776 46
all 22777
imp 22778 46
imp 22779 46
all 22780
imp 22781 46
+ 21758 17754
+ 22783 4496
+ 21755 17747
+ 22785 4658
= 22784 22786
* 875 607
+ 22272 22788
+ 22789 21785
+ 22790 17754
+ 22791 3855
* 877 607
+ 22264 22793
+ 22794 21791
+ 22795 17747
+ 22796 4334
= 22792 22797
imp 22798 46
imp 22787 22799
imp 22800 46
* 607 609
+ 22802 18253
+ 21781 22803
+ 22804 4
* 607 607
+ 22290 22806
+ 21777 22807
+ 22808 1
= 22805 22809
* 607 602
+ 22296 22811
+ 17762 22812
+ 22813 22803
+ 22814 11
* 607 604
+ 22816 22286
+ 17768 22817
+ 22818 22807
+ 22819 8
= 22815 22820
imp 22821 46
imp 22810 22822
imp 22823 46
+ 21808 19826
+ 22825 343
+ 21812 19815
+ 22827 341
= 22826 22828
+ 19795 21804
+ 22830 19826
+ 22831 348
+ 19804 21801
+ 22833 19815
+ 22834 346
= 22832 22835
imp 22836 46
imp 22829 22837
imp 22838 46
imp 22839 46
imp 22824 22840
imp 22841 46
imp 22842 46
all 22843
imp 22844 46
imp 22845 46
all 22846
imp 22847 46
imp 22848 46
all 22849
imp 22850 46
imp 22851 46
all 22852
imp 22853 46
+ 3435 15
+ 3420 24
= 22855 22856
+ 3470 15
+ 3453 15
= 22858 22859
imp 22860 46
imp 22857 22861
imp 22862 46
imp 22863 46
all 22864
imp 22865 46
imp 22866 46
all 22867
imp 22868 46
imp 22869 46
all 22870
imp 22871 46
imp 22872 46
all 22873
imp 22874 46
* 357 334
+ 22411 22876
+ 21867 22877
+ 22878 3876
* 359 334
+ 22380 22880
+ 21863 22881
+ 22882 3846
= 22879 22883
* 354 334
+ 22385 22885
+ 22886 21891
+ 22887 22877
+ 22888 3968
* 352 334
+ 22376 22890
+ 22891 21898
+ 22892 22881
+ 22893 3866
= 22889 22894
imp 22895 46
imp 22884 22896
imp 22897 46
+ 81 3973
+ 89 3966
= 22899 22900
+ 99 3981
+ 108 3971
= 22902 22903
imp 22904 46
imp 22901 22905
imp 22906 46
+ 3696 15
= 22479 22908
imp 22909 46
imp 21954 22910
imp 22911 46
imp 22912 46
+ 1232 602
+ 1236 604
= 22914 22915
+ 1242 607
+ 1248 609
= 22917 22918
imp 22919 46
imp 22916 22920
imp 22921 46
imp 22922 46
all 22923
imp 22924 46
imp 22925 46
all 22926
imp 22927 46
imp 22928 46
all 22929
imp 22930 46
imp 22931 46
all 22932
imp 22933 46
imp 22934 46
* 10 880
+ 22535 22936
+ 22017 22937
+ 22938 362
+ 22939 15
* 7 880
+ 22529 22941
+ 22025 22942
+ 22943 378
+ 22944 24
= 22940 22945
* 3 880
+ 22550 22947
+ 22948 22010
+ 22949 22937
+ 22950 397
+ 22951 15
* 0 880
+ 22542 22953
+ 22954 22004
+ 22955 22942
+ 22956 415
+ 22957 15
= 22952 22958
imp 22959 46
imp 22946 22960
imp 22961 46
imp 22962 46
all 22963
imp 22964 46
imp 22965 46
all 22966
imp 22967 46
imp 22968 46
all 22969
imp 22970 46
imp 22971 46
all 22972
imp 22973 46
imp 22974 46
all 22975
imp 22976 46
imp 22977 46
all 22978
imp 22979 46
imp 22980 46
all 22981
imp 22982 46
imp 22983 46
all 22984
imp 22985 46
* 24 334
+ 1883 22987
+ 22068 22988
* 22989 352
+ 22586 1892
+ 22068 22991
* 22992 354
+ 22990 22993
+ 1883 1892
+ 22995 22061
+ 22996 22991
* 22997 357
+ 22995 22064
+ 22999 22988
* 23000 359
+ 22998 23001
+ 22994 23002
+ 22634 22681
* 1076 78
* 1072 76
+ 23005 23006
+ 23004 23007
+ 23003 23008
* 604 1501
* 602 1521
+ 23010 23011
* 607 1537
* 609 1551
+ 23013 23014
+ 23012 23015
+ 23009 23016
* 22992 352
* 22989 354
+ 23018 23019
* 23000 357
* 22997 359
+ 23021 23022
+ 23020 23023
+ 22603 22657
* 1072 78
* 1076 76
+ 23026 23027
+ 23025 23028
+ 23024 23029
* 602 1501
* 604 1521
+ 23031 23032
* 609 1537
* 607 1551
+ 23034 23035
+ 23033 23036
+ 23030 23037
= 23017 23038
* 22989 357
* 22992 359
+ 23040 23041
* 23000 352
* 22997 354
+ 23043 23044
+ 23042 23045
+ 23046 23002
* 1064 78
* 1067 76
+ 23048 23049
+ 22683 22605
+ 23050 23051
+ 23052 23007
+ 23047 23053
* 604 1537
* 602 1551
+ 23055 23056
* 609 1501
* 607 1521
+ 23058 23059
+ 23057 23060
+ 23061 23015
+ 23054 23062
* 22992 357
* 22989 359
+ 23064 23065
* 22997 352
* 23000 354
+ 23067 23068
+ 23066 23069
+ 23070 23023
* 1067 78
* 1064 76
+ 23072 23073
+ 22659 22636
+ 23074 23075
+ 23076 23028
+ 23071 23077
* 602 1537
* 604 1551
+ 23079 23080
* 607 1501
* 609 1521
+ 23082 23083
+ 23081 23084
+ 23085 23036
+ 23078 23086
= 23063 23087
imp 23088 46
imp 23039 23089
imp 23090 46
imp 23091 46
imp 22986 23092
imp 23093 46
imp 23094 46
imp 3497 23095
imp 23096 46
imp 23097 46
imp 22935 23098
imp 23099 46
imp 23100 46
imp 22913 23101
imp 23102 46
imp 23103 46
imp 22907 23104
imp 23105 46
imp 23106 46
imp 61 23107
imp 23108 46
imp 23109 46
imp 2676 23110
imp 23111 46
imp 23112 46
imp 22898 23113
imp 23114 46
imp 23115 46
imp 22875 23116
imp 23117 46
imp 23118 46
imp 22854 23119
imp 23120 46
imp 23121 46
imp 22801 23122
imp 23123 46
imp 23124 46
imp 22782 23125
imp 23126 46
imp 23127 46
imp 16759 23128
imp 23129 46
imp 23130 46
all 23131
imp 23132 46
imp 23133 46
all 23134
imp 23135 46
imp 23136 46
all 23137
imp 23138 46
imp 23139 46
all 23140
imp 23141 46
spec 22752 7 3690
+ 22240 18214
+ 23144 15
+ 22244 18209
+ 23146 24
= 23145 23147
+ 22236 18200
+ 23149 18214
+ 23150 15
+ 22233 18204
+ 23152 18209
+ 23153 15
= 23151 23154
imp 23155 46
imp 23148 23156
imp 23157 46
imp 23158 46
all 23159
imp 23160 46
imp 23161 46
all 23162
imp 23163 46
imp 23164 46
all 23165
imp 23166 46
imp 23167 46
all 23168
imp 23169 46
+ 22268 18240
+ 23171 4334
+ 22265 18235
+ 23173 4496
= 23172 23174
* 882 341
+ 22788 23176
+ 23177 22295
+ 23178 18240
+ 23179 3846
* 875 341
+ 17753 23181
+ 23182 22301
+ 23183 18235
+ 23184 3855
= 23180 23185
imp 23186 46
imp 23175 23187
imp 23188 46
* 341 607
+ 23190 3871
+ 22291 23191
+ 23192 4
+ 22806 3882
+ 22287 23194
+ 23195 1
= 23193 23196
* 341 609
+ 22811 23198
+ 18248 23199
+ 23200 23191
+ 23201 11
* 341 602
+ 23203 22802
+ 18254 23204
+ 23205 23194
+ 23206 8
= 23202 23207
imp 23208 46
imp 23197 23209
imp 23210 46
+ 22318 20413
+ 23212 346
+ 22322 20403
+ 23214 343
= 23213 23215
+ 20384 22314
+ 23217 20413
+ 23218 352
+ 20392 22311
+ 23220 20403
+ 23221 348
= 23219 23222
imp 23223 46
imp 23216 23224
imp 23225 46
imp 23226 46
imp 23211 23227
imp 23228 46
imp 23229 46
all 23230
imp 23231 46
imp 23232 46
all 23233
imp 23234 46
imp 23235 46
all 23236
imp 23237 46
imp 23238 46
all 23239
imp 23240 46
+ 2703 3418
+ 22352 23242
+ 23243 15
+ 3432 2713
+ 22356 23245
+ 23246 24
= 23244 23247
+ 3449 2695
+ 22348 23249
+ 23250 23242
+ 23251 15
+ 2686 3467
+ 22345 23253
+ 23254 23245
+ 23255 15
= 23252 23256
imp 23257 46
imp 23248 23258
imp 23259 46
imp 23260 46
all 23261
imp 23262 46
imp 23263 46
all 23264
imp 23265 46
imp 23266 46
all 23267
imp 23268 46
imp 23269 46
all 23270
imp 23271 46
* 359 217
+ 2641 23273
+ 22381 23274
+ 23275 3866
+ 22880 539
+ 22377 23277
+ 23278 3876
= 23276 23279
* 357 217
+ 22885 23281
+ 23282 22406
+ 23283 23274
+ 23284 3966
* 354 217
+ 22876 23286
+ 23287 22412
+ 23288 23277
+ 23289 3968
= 23285 23290
imp 23291 46
imp 23280 23292
imp 23293 46
* 217 334
+ 23295 568
+ 22402 23296
+ 23297 4
+ 2626 446
+ 22399 23299
+ 23300 1
= 23298 23301
+ 2632 559
* 217 332
+ 2635 23304
+ 23303 23305
+ 23306 23296
+ 23307 11
+ 2618 547
* 217 329
+ 23310 2617
+ 23309 23311
+ 23312 23299
+ 23313 8
= 23308 23314
imp 23315 46
imp 23302 23316
imp 23317 46
+ 2458 505
+ 22429 23319
+ 23320 222
+ 2449 514
+ 22433 23322
+ 23323 219
= 23321 23324
+ 2475 493
+ 23326 22425
+ 23327 23319
+ 23328 71
+ 2465 485
+ 23330 22422
+ 23331 23322
+ 23332 224
= 23329 23333
imp 23334 46
imp 23325 23335
imp 23336 46
imp 23337 46
imp 23318 23338
imp 23339 46
imp 23340 46
all 23341
imp 23342 46
imp 23343 46
all 23344
imp 23345 46
imp 23346 46
all 23347
imp 23348 46
imp 23349 46
all 23350
imp 23351 46
+ 83 5
+ 23353 13
+ 23354 15
+ 17 74
+ 23356 22
+ 23357 24
= 23355 23358
+ 101 28
+ 23360 32
+ 23361 13
+ 23362 15
+ 36 93
+ 23364 41
+ 23365 22
+ 23366 15
= 23363 23367
imp 23368 46
imp 23359 23369
imp 23370 46
imp 23371 46
all 23372
imp 23373 46
imp 23374 46
all 23375
imp 23376 46
imp 23377 46
all 23378
imp 23379 46
imp 23380 46
all 23381
imp 23382 46
+ 127 105
+ 27 87
+ 23384 23385
+ 23386 3971
+ 147 74
+ 77 37
+ 23388 23389
+ 23390 3973
= 23387 23391
+ 101 79
+ 156 18
+ 23393 23394
+ 23395 23385
+ 23396 3979
+ 86 93
* 0 3
+ 23399 96
+ 23398 23400
+ 23401 23389
+ 23402 3981
= 23397 23403
imp 23404 46
imp 23392 23405
imp 23406 46
= 22908 3992
imp 23408 46
imp 22480 23409
imp 23410 46
imp 23411 46
+ 1232 609
+ 1236 602
= 23413 23414
+ 1242 341
+ 1248 607
= 23416 23417
imp 23418 46
imp 23415 23419
imp 23420 46
imp 23421 46
all 23422
imp 23423 46
imp 23424 46
all 23425
imp 23426 46
imp 23427 46
all 23428
imp 23429 46
imp 23430 46
all 23431
imp 23432 46
imp 23433 46
+ 1232 332
+ 1236 329
= 23435 23436
+ 1242 217
+ 1248 334
= 23438 23439
imp 23440 46
imp 23437 23441
imp 23442 46
imp 23443 46
all 23444
imp 23445 46
imp 23446 46
all 23447
imp 23448 46
imp 23449 46
all 23450
imp 23451 46
imp 23452 46
all 23453
imp 23454 46
imp 23455 46
+ 22941 738
+ 22543 23457
+ 23458 21372
+ 23459 15
+ 22936 756
+ 22551 23461
+ 23462 21376
+ 23463 24
= 23460 23464
+ 22953 718
+ 23466 22536
+ 23467 23457
+ 23468 21382
+ 23469 15
+ 22947 702
+ 23471 22530
+ 23472 23461
+ 23473 21387
+ 23474 15
= 23470 23475
imp 23476 46
imp 23465 23477
imp 23478 46
imp 23479 46
all 23480
imp 23481 46
imp 23482 46
all 23483
imp 23484 46
imp 23485 46
all 23486
imp 23487 46
imp 23488 46
all 23489
imp 23490 46
imp 23491 46
all 23492
imp 23493 46
imp 23494 46
all 23495
imp 23496 46
imp 23497 46
all 23498
imp 23499 46
imp 23500 46
all 23501
imp 23502 46
+ 1892 1167
+ 22594 23504
* 23505 354
+ 22987 1151
+ 22594 23507
* 23508 357
+ 23506 23509
+ 1892 1151
+ 23511 22587
+ 23512 23507
* 23513 359
+ 23511 22590
+ 23515 23504
* 23516 327
+ 23514 23517
+ 23510 23518
+ 1206 1056
+ 23520 1044
* 23521 73
+ 1196 1034
+ 23523 1038
* 23524 78
+ 23522 23525
+ 1044 23523
+ 23527 1038
* 23528 76
+ 1038 23520
+ 23530 1044
* 23531 0
+ 23529 23532
+ 23526 23533
+ 23519 23534
+ 1519 4091
+ 22616 23536
* 602 23537
+ 1499 1480
+ 22620 23539
* 609 23540
+ 23538 23541
+ 1546 1480
+ 23543 22612
+ 23544 23536
* 341 23545
+ 1519 4076
+ 23547 22609
+ 23548 23539
* 607 23549
+ 23546 23550
+ 23542 23551
+ 23535 23552
* 23508 354
* 23505 357
+ 23554 23555
* 23516 359
* 23513 327
+ 23557 23558
+ 23556 23559
* 23524 73
* 23521 78
+ 23561 23562
* 23531 76
* 23528 0
+ 23564 23565
+ 23563 23566
+ 23560 23567
* 609 23537
* 602 23540
+ 23569 23570
* 607 23545
* 341 23549
+ 23572 23573
+ 23571 23574
+ 23568 23575
= 23553 23576
* 23505 359
* 23508 327
+ 23578 23579
* 23516 354
* 23513 357
+ 23581 23582
+ 23580 23583
+ 23584 23518
* 23521 76
* 23524 0
+ 23586 23587
* 23531 73
* 23528 78
+ 23589 23590
+ 23588 23591
+ 23592 23533
+ 23585 23593
* 602 23545
* 609 23549
+ 23595 23596
* 607 23537
* 341 23540
+ 23598 23599
+ 23597 23600
+ 23601 23551
+ 23594 23602
* 23508 359
* 23505 327
+ 23604 23605
* 23513 354
* 23516 357
+ 23607 23608
+ 23606 23609
+ 23610 23559
* 23524 76
* 23521 0
+ 23612 23613
* 23528 73
* 23531 78
+ 23615 23616
+ 23614 23617
+ 23618 23566
+ 23611 23619
* 609 23545
* 602 23549
+ 23621 23622
* 341 23537
* 607 23540
+ 23624 23625
+ 23623 23626
+ 23627 23574
+ 23620 23628
= 23603 23629
imp 23630 46
imp 23577 23631
imp 23632 46
imp 23633 46
imp 23503 23634
imp 23635 46
imp 23636 46
imp 23456 23637
imp 23638 46
imp 23639 46
imp 23434 23640
imp 23641 46
imp 23642 46
imp 23412 23643
imp 23644 46
imp 23645 46
imp 23407 23646
imp 23647 46
imp 23648 46
imp 23383 23649
imp 23650 46
imp 23651 46
imp 23352 23652
imp 23653 46
imp 23654 46
imp 23294 23655
imp 23656 46
imp 23657 46
imp 23272 23658
imp 23659 46
imp 23660 46
imp 23241 23661
imp 23662 46
imp 23663 46
imp 23189 23664
imp 23665 46
imp 23666 46
imp 23170 23667
imp 23668 46
imp 23669 46
imp 17214 23670
imp 23671 46
imp 23672 46
all 23673
imp 23674 46
imp 23675 46
all 23676
imp 23677 46
imp 23678 46
all 23679
imp 23680 46
spec 23140 1 3690
+ 17708 3816
+ 23683 15
+ 17713 3807
+ 23685 24
= 23684 23686
+ 17719 3790
+ 23688 3816
+ 23689 15
+ 17725 3798
+ 23691 3807
+ 23692 15
= 23690 23693
imp 23694 46
imp 23687 23695
imp 23696 46
imp 23697 46
all 23698
imp 23699 46
imp 23700 46
all 23701
imp 23702 46
imp 23703 46
all 23704
imp 23705 46
imp 23706 46
all 23707
imp 23708 46
+ 17747 3850
+ 23710 3855
+ 17754 3841
+ 23712 4334
= 23711 23713
+ 23176 18246
+ 23715 17762
+ 23716 3850
+ 23717 3876
* 882 343
+ 18239 23719
+ 23720 17768
+ 23721 3841
+ 23722 3846
= 23718 23723
imp 23724 46
imp 23714 23725
imp 23726 46
+ 22807 3892
+ 23728 4
+ 22803 3884
+ 23730 1
= 23729 23731
* 343 607
+ 23198 23733
+ 3863 23734
+ 23735 3892
+ 23736 11
* 343 609
+ 23738 23190
+ 3873 23739
+ 23740 3884
+ 23741 8
= 23737 23742
imp 23743 46
imp 23732 23744
imp 23745 46
+ 19795 766
+ 23747 348
+ 19804 748
+ 23749 346
= 23748 23750
+ 711 19815
+ 23752 766
+ 23753 354
+ 727 19826
+ 23755 748
+ 23756 352
= 23754 23757
imp 23758 46
imp 23751 23759
imp 23760 46
imp 23761 46
imp 23746 23762
imp 23763 46
imp 23764 46
all 23765
imp 23766 46
imp 23767 46
all 23768
imp 23769 46
imp 23770 46
all 23771
imp 23772 46
imp 23773 46
all 23774
imp 23775 46
+ 3468 2714
+ 23777 15
+ 3451 2705
+ 23779 24
= 23778 23780
+ 3419 2688
+ 23782 2714
+ 23783 15
+ 3434 2696
+ 23785 2705
+ 23786 15
= 23784 23787
imp 23788 46
imp 23781 23789
imp 23790 46
imp 23791 46
all 23792
imp 23793 46
imp 23794 46
all 23795
imp 23796 46
imp 23797 46
all 23798
imp 23799 46
imp 23800 46
all 23801
imp 23802 46
+ 22881 549
+ 23804 3968
+ 22877 541
+ 23806 3866
= 23805 23807
* 359 219
+ 23281 23809
+ 23810 2633
+ 23811 549
+ 23812 3973
* 357 219
+ 23273 23814
+ 23815 2642
+ 23816 541
+ 23817 3966
= 23813 23818
imp 23819 46
imp 23808 23820
imp 23821 46
+ 2627 456
+ 23823 4
+ 2619 448
+ 23825 1
= 23824 23826
* 219 334
+ 23304 23828
+ 561 23829
+ 23830 456
+ 23831 11
* 219 332
+ 23833 23295
+ 570 23834
+ 23835 448
+ 23836 8
= 23832 23837
imp 23838 46
imp 23827 23839
imp 23840 46
+ 2466 516
+ 23842 224
+ 2476 507
+ 23844 222
= 23843 23845
+ 487 2459
+ 23847 516
+ 23848 73
+ 495 2450
+ 23850 507
+ 23851 71
= 23849 23852
imp 23853 46
imp 23846 23854
imp 23855 46
imp 23856 46
imp 23841 23857
imp 23858 46
imp 23859 46
all 23860
imp 23861 46
imp 23862 46
all 23863
imp 23864 46
imp 23865 46
all 23866
imp 23867 46
imp 23868 46
all 23869
imp 23870 46
+ 97 13
+ 23872 15
+ 106 22
+ 23874 24
= 23873 23875
+ 88 32
+ 23877 13
+ 23878 15
+ 80 41
+ 23880 22
+ 23881 15
= 23879 23882
imp 23883 46
imp 23876 23884
imp 23885 46
imp 23886 46
all 23887
imp 23888 46
imp 23889 46
all 23890
imp 23891 46
imp 23892 46
all 23893
imp 23894 46
imp 23895 46
all 23896
imp 23897 46
+ 139 38
+ 23899 3981
+ 131 29
+ 23901 3971
= 23900 23902
* 0 10
* 3 7
+ 23904 23905
+ 88 23906
+ 23907 38
+ 23908 3986
* 3 10
* 0 7
+ 23910 23911
+ 80 23912
+ 23913 29
+ 23914 3979
= 23909 23915
imp 23916 46
imp 23903 23917
imp 23918 46
imp 3994 46
imp 22909 23920
imp 23921 46
imp 23922 46
+ 1232 607
+ 1236 609
= 23924 23925
+ 1242 343
+ 1248 341
= 23927 23928
imp 23929 46
imp 23926 23930
imp 23931 46
imp 23932 46
all 23933
imp 23934 46
imp 23935 46
all 23936
imp 23937 46
imp 23938 46
all 23939
imp 23940 46
imp 23941 46
all 23942
imp 23943 46
imp 23944 46
+ 1232 334
+ 1236 332
= 23946 23947
+ 1242 219
+ 1248 217
= 23949 23950
imp 23951 46
imp 23948 23952
imp 23953 46
imp 23954 46
all 23955
imp 23956 46
imp 23957 46
all 23958
imp 23959 46
imp 23960 46
all 23961
imp 23962 46
imp 23963 46
all 23964
imp 23965 46
imp 23966 46
+ 22948 758
+ 23968 21908
+ 23969 15
+ 22954 740
+ 23971 21910
+ 23972 24
= 23970 23973
+ 704 22942
+ 23975 758
+ 23976 21914
+ 23977 15
+ 720 22937
+ 23979 740
+ 23980 21917
+ 23981 15
= 23978 23982
imp 23983 46
imp 23974 23984
imp 23985 46
imp 23986 46
all 23987
imp 23988 46
imp 23989 46
all 23990
imp 23991 46
imp 23992 46
all 23993
imp 23994 46
imp 23995 46
all 23996
imp 23997 46
imp 23998 46
all 23999
imp 24000 46
imp 24001 46
all 24002
imp 24003 46
imp 24004 46
all 24005
imp 24006 46
imp 24007 46
all 24008
imp 24009 46
+ 22995 1153
* 24011 357
+ 22995 1169
* 24013 359
+ 24012 24014
+ 1178 22988
+ 24016 1169
* 24017 327
+ 1178 22991
+ 24019 1153
* 24020 329
+ 24018 24021
+ 24015 24022
+ 1200 1044
* 24024 78
+ 1210 1038
* 24026 76
+ 24025 24027
+ 1044 1210
+ 24029 1038
* 24030 0
+ 1038 1200
+ 24032 1044
* 24033 3
+ 24031 24034
+ 24028 24035
+ 24023 24036
+ 1533 4099
* 609 24038
+ 1547 4092
* 607 24040
+ 24039 24041
+ 4077 1520
+ 24043 4099
* 343 24044
+ 4083 1500
+ 24046 4092
* 341 24047
+ 24045 24048
+ 24042 24049
+ 24037 24050
* 24013 357
* 24011 359
+ 24052 24053
* 24020 327
* 24017 329
+ 24055 24056
+ 24054 24057
* 24026 78
* 24024 76
+ 24059 24060
* 24033 0
* 24030 3
+ 24062 24063
+ 24061 24064
+ 24058 24065
* 607 24038
* 609 24040
+ 24067 24068
* 341 24044
* 343 24047
+ 24070 24071
+ 24069 24072
+ 24066 24073
= 24051 24074
* 24011 327
* 24013 329
+ 24076 24077
* 24020 357
* 24017 359
+ 24079 24080
+ 24078 24081
+ 24082 24022
* 24024 0
* 24026 3
+ 24084 24085
* 24033 78
* 24030 76
+ 24087 24088
+ 24086 24089
+ 24090 24035
+ 24083 24091
* 609 24044
* 607 24047
+ 24093 24094
* 341 24038
* 343 24040
+ 24096 24097
+ 24095 24098
+ 24099 24049
+ 24092 24100
* 24013 327
* 24011 329
+ 24102 24103
* 24017 357
* 24020 359
+ 24105 24106
+ 24104 24107
+ 24108 24057
* 24026 0
* 24024 3
+ 24110 24111
* 24030 78
* 24033 76
+ 24113 24114
+ 24112 24115
+ 24116 24064
+ 24109 24117
* 607 24044
* 609 24047
+ 24119 24120
* 343 24038
* 341 24040
+ 24122 24123
+ 24121 24124
+ 24125 24072
+ 24118 24126
= 24101 24127
imp 24128 46
imp 24075 24129
imp 24130 46
imp 24131 46
imp 24010 24132
imp 24133 46
imp 24134 46
imp 23967 24135
imp 24136 46
imp 24137 46
imp 23945 24138
imp 24139 46
imp 24140 46
imp 23923 24141
imp 24142 46
imp 24143 46
imp 23919 24144
imp 24145 46
imp 24146 46
imp 23898 24147
imp 24148 46
imp 24149 46
imp 23871 24150
imp 24151 46
imp 24152 46
imp 23822 24153
imp 24154 46
imp 24155 46
imp 23803 24156
imp 24157 46
imp 24158 46
imp 23776 24159
imp 24160 46
imp 24161 46
imp 23727 24162
imp 24163 46
imp 24164 46
imp 23709 24165
imp 24166 46
imp 24167 46
imp 17705 24168
imp 24169 46
imp 24170 46
all 24171
imp 24172 46
imp 24173 46
all 24174
imp 24175 46
spec 23679 4 3690
+ 18200 19064
+ 24178 15
+ 18204 19058
+ 24180 24
= 24179 24181
+ 18209 19047
+ 24183 19064
+ 24184 15
+ 18214 19052
+ 24186 19058
+ 24187 15
= 24185 24188
imp 24189 46
imp 24182 24190
imp 24191 46
imp 24192 46
all 24193
imp 24194 46
imp 24195 46
all 24196
imp 24197 46
imp 24198 46
all 24199
imp 24200 46
imp 24201 46
all 24202
imp 24203 46
+ 18235 19091
+ 24205 3846
+ 18240 19086
+ 24207 3855
= 24206 24208
+ 18246 3858
+ 24210 18248
+ 24211 19091
+ 24212 3866
* 880 346
+ 3849 24214
+ 24215 18254
+ 24216 19086
+ 24217 3876
= 24213 24218
imp 24219 46
imp 24209 24220
imp 24221 46
+ 3912 3908
+ 23194 24223
+ 24224 4
+ 3883 3893
+ 23191 24226
+ 24227 1
= 24225 24228
+ 23733 3902
+ 19099 24230
+ 24231 24223
+ 24232 11
* 346 607
+ 24234 3890
+ 19105 24235
+ 24236 24226
+ 24237 8
= 24233 24238
imp 24239 46
imp 24229 24240
imp 24241 46
+ 20384 21505
+ 24243 352
+ 20392 21496
+ 24245 348
= 24244 24246
+ 21480 20403
+ 24248 21505
+ 24249 357
+ 21487 20413
+ 24251 21496
+ 24252 354
= 24250 24253
imp 24254 46
imp 24247 24255
imp 24256 46
imp 24257 46
imp 24242 24258
imp 24259 46
imp 24260 46
all 24261
imp 24262 46
imp 24263 46
all 24264
imp 24265 46
imp 24266 46
all 24267
imp 24268 46
imp 24269 46
all 24270
imp 24271 46
+ 2697 2704
+ 23249 24273
+ 24274 15
+ 2712 2690
+ 23253 24276
+ 24277 24
= 24275 24278
+ 2694 2716
+ 23245 24280
+ 24281 24273
+ 24282 15
+ 2706 2687
+ 23242 24284
+ 24285 24276
+ 24286 15
= 24283 24287
imp 24288 46
imp 24279 24289
imp 24290 46
imp 24291 46
all 24292
imp 24293 46
imp 24294 46
all 24295
imp 24296 46
imp 24297 46
all 24298
imp 24299 46
imp 24300 46
all 24301
imp 24302 46
+ 569 565
+ 23277 24304
+ 24305 3966
+ 540 550
+ 23274 24307
+ 24308 3968
= 24306 24309
+ 23809 556
+ 24311 23303
+ 24312 24304
+ 24313 3971
* 359 222
+ 548 24315
+ 24316 23309
+ 24317 24307
+ 24318 3973
= 24314 24319
imp 24320 46
imp 24310 24321
imp 24322 46
+ 476 472
+ 23299 24324
+ 24325 4
+ 447 457
+ 23296 24327
+ 24328 1
= 24326 24329
+ 560 463
+ 23828 466
+ 24331 24332
+ 24333 24324
+ 24334 11
+ 455 542
* 222 334
+ 24337 454
+ 24336 24338
+ 24339 24327
+ 24340 8
= 24335 24341
imp 24342 46
imp 24330 24343
imp 24344 46
+ 506 496
+ 23326 24346
+ 24347 71
+ 515 488
+ 23330 24349
+ 24350 224
= 24348 24351
+ 494 511
+ 24353 23322
+ 24354 24346
+ 24355 78
+ 486 502
+ 24357 23319
+ 24358 24349
+ 24359 73
= 24356 24360
imp 24361 46
imp 24352 24362
imp 24363 46
imp 24364 46
imp 24345 24365
imp 24366 46
imp 24367 46
all 24368
imp 24369 46
imp 24370 46
all 24371
imp 24372 46
imp 24373 46
all 24374
imp 24375 46
imp 24376 46
all 24377
imp 24378 46
+ 104 18
+ 9 28
+ 24380 24381
+ 24382 15
+ 2 96
+ 36 21
+ 24384 24385
+ 24386 24
= 24383 24387
+ 17 31
+ 23389 24389
+ 24390 24381
+ 24391 15
+ 39 5
+ 23385 24393
+ 24394 24385
+ 24395 15
= 24392 24396
imp 24397 46
imp 24388 24398
imp 24399 46
imp 24400 46
all 24401
imp 24402 46
imp 24403 46
all 24404
imp 24405 46
imp 24406 46
all 24407
imp 24408 46
imp 24409 46
all 24410
imp 24411 46
+ 138 2
+ 40 28
+ 24413 24414
+ 24415 3979
+ 23911 104
+ 5 12
+ 24417 24418
+ 24419 3981
= 24416 24420
+ 96 37
+ 23905 30
+ 24422 24423
+ 24424 24414
+ 24425 3984
+ 18 87
* 10 7
+ 24428 17
+ 24427 24429
+ 24430 24418
+ 24431 3986
= 24426 24432
imp 24433 46
imp 24421 24434
imp 24435 46
= 3993 3995
imp 24437 46
imp 23408 24438
imp 24439 46
imp 24440 46
+ 1232 341
+ 1236 607
= 24442 24443
+ 1242 346
+ 1248 343
= 24445 24446
imp 24447 46
imp 24444 24448
imp 24449 46
imp 24450 46
all 24451
imp 24452 46
imp 24453 46
all 24454
imp 24455 46
imp 24456 46
all 24457
imp 24458 46
imp 24459 46
all 24460
imp 24461 46
imp 24462 46
+ 1232 217
+ 1236 334
= 24464 24465
+ 1242 222
+ 1248 219
= 24467 24468
imp 24469 46
imp 24466 24470
imp 24471 46
imp 24472 46
all 24473
imp 24474 46
imp 24475 46
all 24476
imp 24477 46
imp 24478 46
all 24479
imp 24480 46
imp 24481 46
all 24482
imp 24483 46
imp 24484 46
+ 739 721
+ 23466 24486
+ 24487 22423
+ 24488 15
+ 757 705
+ 23471 24490
+ 24491 22426
+ 24492 24
= 24489 24493
+ 719 753
+ 24495 23461
+ 24496 24486
+ 24497 22431
+ 24498 15
+ 703 735
+ 24500 23457
+ 24501 24490
+ 24502 22435
+ 24503 15
= 24499 24504
imp 24505 46
imp 24494 24506
imp 24507 46
imp 24508 46
all 24509
imp 24510 46
imp 24511 46
all 24512
imp 24513 46
imp 24514 46
all 24515
imp 24516 46
imp 24517 46
all 24518
imp 24519 46
imp 24520 46
all 24521
imp 24522 46
imp 24523 46
all 24524
imp 24525 46
imp 24526 46
all 24527
imp 24528 46
imp 24529 46
all 24530
imp 24531 46
+ 1168 1185
+ 23511 24533
* 24534 359
+ 1152 1154
+ 23511 24536
* 24537 327
+ 24535 24538
+ 1168 1154
+ 24540 23504
+ 24541 24536
* 24542 329
+ 24540 23507
+ 24544 24533
* 24545 332
+ 24543 24546
+ 24539 24547
+ 1209 1050
+ 1056 1043
+ 24549 24550
* 24551 76
+ 1199 1033
+ 1034 1037
+ 24553 24554
* 24555 0
+ 24552 24556
+ 24550 24553
+ 24558 24554
* 24559 3
+ 24554 24549
+ 24561 24550
* 24562 10
+ 24560 24563
+ 24557 24564
+ 24548 24565
+ 1481 4084
+ 23543 24567
* 607 24568
+ 4098 1483
+ 23547 24570
* 341 24571
+ 24569 24572
+ 4082 1483
+ 24574 23539
+ 24575 24567
* 346 24576
+ 1481 4089
+ 24578 23536
+ 24579 24570
* 343 24580
+ 24577 24581
+ 24573 24582
+ 24566 24583
* 24537 359
* 24534 327
+ 24585 24586
* 24545 329
* 24542 332
+ 24588 24589
+ 24587 24590
* 24555 76
* 24551 0
+ 24592 24593
* 24562 3
* 24559 10
+ 24595 24596
+ 24594 24597
+ 24591 24598
* 341 24568
* 607 24571
+ 24600 24601
* 343 24576
* 346 24580
+ 24603 24604
+ 24602 24605
+ 24599 24606
= 24584 24607
* 24534 329
* 24537 332
+ 24609 24610
* 24545 359
* 24542 327
+ 24612 24613
+ 24611 24614
+ 24615 24547
* 24551 3
* 24555 10
+ 24617 24618
* 24562 76
* 24559 0
+ 24620 24621
+ 24619 24622
+ 24623 24564
+ 24616 24624
* 607 24576
* 341 24580
+ 24626 24627
* 343 24568
* 346 24571
+ 24629 24630
+ 24628 24631
+ 24632 24582
+ 24625 24633
* 24537 329
* 24534 332
+ 24635 24636
* 24542 359
* 24545 327
+ 24638 24639
+ 24637 24640
+ 24641 24590
* 24555 3
* 24551 10
+ 24643 24644
* 24559 76
* 24562 0
+ 24646 24647
+ 24645 24648
+ 24649 24597
+ 24642 24650
* 341 24576
* 607 24580
+ 24652 24653
* 346 24568
* 343 24571
+ 24655 24656
+ 24654 24657
+ 24658 24605
+ 24651 24659
= 24634 24660
imp 24661 46
imp 24608 24662
imp 24663 46
imp 24664 46
imp 24532 24665
imp 24666 46
imp 24667 46
imp 24485 24668
imp 24669 46
imp 24670 46
imp 24463 24671
imp 24672 46
imp 24673 46
imp 24441 24674
imp 24675 46
imp 24676 46
imp 24436 24677
imp 24678 46
imp 24679 46
imp 24412 24680
imp 24681 46
imp 24682 46
imp 24379 24683
imp 24684 46
imp 24685 46
imp 24323 24686
imp 24687 46
imp 24688 46
imp 24303 24689
imp 24690 46
imp 24691 46
imp 24272 24692
imp 24693 46
imp 24694 46
imp 24222 24695
imp 24696 46
imp 24697 46
imp 24204 24698
imp 24699 46
imp 24700 46
imp 18199 24701
imp 24702 46
imp 24703 46
all 24704
imp 24705 46
spec 24174 8 3690
+ 3845 3876
+ 3854 3846
= 24708 24709
+ 3865 3968
+ 3875 3866
= 24711 24712
imp 24713 46
imp 24710 24714
imp 24715 46
+ 545 3973
+ 553 3966
= 24717 24718
+ 563 3981
+ 572 3971
= 24720 24721
imp 24722 46
imp 24719 24723
imp 24724 46
imp 8118 4198
imp 24726 46
imp 24727 46
imp 61 24728
imp 24729 46
imp 24730 46
imp 601 24731
imp 24732 46
imp 24733 46
imp 24725 24734
imp 24735 46
imp 24736 46
imp 3965 24737
imp 24738 46
imp 24739 46
imp 3944 24740
imp 24741 46
imp 24742 46
imp 24716 24743
imp 24744 46
imp 24745 46
imp 3838 24746
imp 24747 46
imp 24748 46
imp 3787 24749
imp 24750 46
spec 24704 11 3690
mp 3787 3690 3690
mp 3838 3690 3690
mp 24716 3690 3690
mp 3944 3690 3690
mp 3965 3690 3690
mp 24725 3690 3690
mp 601 3690 3690
mp 61 3690 3690
mp 8118 3690 3690
+ 20635 4496
+ 20639 4658
= 24762 24763
+ 20645 3855
+ 20650 4334
= 24765 24766
imp 24767 46
imp 24764 24768
imp 24769 46
imp 24770 46
all 24771
imp 24772 46
imp 24773 46
all 24774
imp 24775 46
imp 24776 46
all 24777
imp 24778 46
imp 24779 46
all 24780
imp 24781 46
+ 20075 4658
+ 20079 4820
= 24783 24784
+ 20085 7
+ 20090 4496
= 24786 24787
imp 24788 46
imp 24785 24789
imp 24790 46
imp 24791 46
all 24792
imp 24793 46
imp 24794 46
all 24795
imp 24796 46
imp 24797 46
all 24798
imp 24799 46
imp 24800 46
all 24801
imp 24802 46
= 14045 2221
imp 24804 46
imp 13608 24805
imp 24806 46
imp 24807 46
imp 24808 24441
imp 24803 24809
+ 19506 4820
+ 19510 4982
= 24811 24812
+ 19516 7
+ 19521 10
= 24814 24815
imp 24816 46
imp 24813 24817
imp 24818 46
imp 24819 46
all 24820
imp 24821 46
imp 24822 46
all 24823
imp 24824 46
imp 24825 46
all 24826
imp 24827 46
imp 24828 46
all 24829
imp 24830 46
imp 13250 2223
imp 24832 46
imp 24833 46
imp 24834 23923
imp 24831 24835
all 24836
+ 18925 3
+ 18929 5144
= 24838 24839
+ 18935 7
+ 18940 10
= 24841 24842
imp 24843 46
imp 24840 24844
imp 24845 46
imp 24846 46
all 24847
imp 24848 46
imp 24849 46
all 24850
imp 24851 46
imp 24852 46
all 24853
imp 24854 46
imp 24855 46
all 24856
imp 24857 46
= 12626 2218
imp 24859 2223
imp 24860 46
imp 24861 46
imp 24862 23412
imp 24858 24863
all 24864
all 24865
+ 18569 3
+ 18573 0
= 24867 24868
+ 18579 7
+ 18584 10
= 24870 24871
imp 24872 46
imp 24869 24873
imp 24874 46
imp 24875 46
all 24876
imp 24877 46
imp 24878 46
all 24879
imp 24880 46
imp 24881 46
all 24882
imp 24883 46
imp 24884 46
all 24885
imp 24886 46
imp 2226 22913
imp 24887 24888
all 24889
all 24890
all 24891
+ 77 17599
+ 17106 24893
+ 24894 3
+ 17595 87
+ 17111 24896
+ 24897 0
= 24895 24898
+ 17609 96
+ 17101 24900
+ 24901 24893
+ 24902 7
+ 104 17604
+ 17097 24904
+ 24905 24896
+ 24906 10
= 24903 24907
imp 24908 46
imp 24899 24909
imp 24910 46
imp 24911 46
all 24912
imp 24913 46
imp 24914 46
all 24915
imp 24916 46
imp 24917 46
all 24918
imp 24919 46
imp 24920 46
all 24921
imp 24922 46
= 21953 2231
imp 24924 46
imp 21428 24925
imp 24926 46
imp 24927 46
imp 2226 24928
imp 24923 24929
all 24930
all 24931
all 24932
all 24933
+ 16646 80
+ 24935 3
+ 16651 88
+ 24937 0
= 24936 24938
+ 16641 97
+ 24940 80
+ 24941 7
+ 16637 106
+ 24943 88
+ 24944 10
= 24942 24945
imp 24946 46
imp 24939 24947
imp 24948 46
imp 24949 46
all 24950
imp 24951 46
imp 24952 46
all 24953
imp 24954 46
imp 24955 46
all 24956
imp 24957 46
imp 24958 46
all 24959
imp 24960 46
imp 20878 2233
imp 24962 46
imp 24963 46
imp 2226 24964
imp 24961 24965
all 24966
all 24967
all 24968
all 24969
all 24970
+ 15725 74
+ 24972 80
+ 24973 3
+ 83 15720
+ 24975 88
+ 24976 0
= 24974 24977
+ 15711 93
+ 24979 97
+ 24980 80
+ 24981 7
+ 101 15715
+ 24983 106
+ 24984 88
+ 24985 10
= 24982 24986
imp 24987 46
imp 24978 24988
imp 24989 46
imp 24990 46
all 24991
imp 24992 46
imp 24993 46
all 24994
imp 24995 46
imp 24996 46
all 24997
imp 24998 46
imp 24999 46
all 25000
imp 25001 46
= 19744 2228
imp 25003 2233
imp 25004 46
imp 25005 46
imp 2226 25006
imp 25002 25007
all 25008
all 25009
all 25010
all 25011
all 25012
all 25013
mp 2603 3690 3690
spec 2245 877 25015
spec 25014 875 25016
spec 24971 882 25017
spec 24934 880 25018
spec 24892 3846 25019
spec 24866 3876 25020
spec 24837 3866 25021
spec 24810 3968 25022
+ 24212 11
= 25024 24218
imp 25025 46
imp 24209 25026
imp 25027 46
imp 25028 24803
imp 18199 25029
+ 23717 11
+ 23722 8
= 25031 25032
imp 25033 46
imp 23714 25034
imp 25035 46
imp 25036 24831
imp 17705 25037
all 25038
+ 23171 4
= 25040 23174
+ 23179 11
+ 23184 8
= 25042 25043
imp 25044 46
imp 25041 25045
imp 25046 46
imp 25047 24858
imp 17214 25048
all 25049
all 25050
+ 22783 4
+ 22785 1
= 25052 25053
+ 22791 11
+ 22796 8
= 25055 25056
imp 25057 46
imp 25054 25058
imp 25059 46
imp 25060 24887
imp 16759 25061
all 25062
all 25063
all 25064
* 875 7
+ 17256 25066
+ 21201 25067
+ 25068 4
* 882 7
+ 17250 25070
+ 21197 25071
+ 25072 1
= 25069 25073
* 877 7
+ 21762 25075
+ 25076 21230
+ 25077 25067
+ 25078 11
* 3696 7
+ 21754 25080
+ 25081 21237
+ 25082 25071
+ 25083 8
= 25079 25084
imp 25085 46
imp 25074 25086
imp 25087 46
+ 18087 3
+ 18091 0
= 25089 25090
+ 18097 7
+ 18102 10
= 25092 25093
imp 25094 46
imp 25091 25095
imp 25096 46
imp 25097 46
all 25098
imp 25099 46
imp 25100 46
all 25101
imp 25102 46
imp 25103 46
all 25104
imp 25105 46
imp 25106 46
all 25107
imp 25108 46
imp 25088 25109
imp 22232 25110
all 25111
all 25112
all 25113
all 25114
* 875 10
+ 25116 25075
+ 20673 25117
+ 25118 4
* 877 10
+ 25120 25066
+ 20669 25121
+ 25122 1
= 25119 25123
* 3697 10
+ 25125 25080
+ 25126 20702
+ 25127 25117
+ 25128 11
* 3696 10
* 3697 7
+ 25130 25131
+ 25132 20709
+ 25133 25121
+ 25134 8
= 25129 25135
imp 25136 46
imp 25124 25137
imp 25138 46
+ 17597 3
+ 17601 0
= 25140 25141
+ 17607 7
+ 17612 10
= 25143 25144
imp 25145 46
imp 25142 25146
imp 25147 46
imp 25148 46
all 25149
imp 25150 46
imp 25151 46
all 25152
imp 25153 46
imp 25154 46
all 25155
imp 25156 46
imp 25157 46
all 25158
imp 25159 46
imp 25139 25160
imp 21722 25161
all 25162
all 25163
all 25164
all 25165
all 25166
* 3697 3
+ 19543 25168
+ 25120 25080
+ 25169 25170
+ 25171 4
* 3693 3
+ 19579 25173
+ 25130 25075
+ 25174 25175
+ 25176 1
= 25172 25177
* 3693 10
+ 25179 25131
* 877 3
+ 19572 25181
+ 25180 25182
+ 25183 25170
+ 25184 11
* 3693 7
+ 25125 25186
* 3696 3
+ 19563 25188
+ 25187 25189
+ 25190 25175
+ 25191 8
= 25185 25192
imp 25193 46
imp 25178 25194
imp 25195 46
+ 17098 3
+ 17102 0
= 25197 25198
+ 17108 7
+ 17113 10
= 25200 25201
imp 25202 46
imp 25199 25203
imp 25204 46
imp 25205 46
all 25206
imp 25207 46
imp 25208 46
all 25209
imp 25210 46
imp 25211 46
all 25212
imp 25213 46
imp 25214 46
all 25215
imp 25216 46
imp 25196 25217
imp 21160 25218
all 25219
all 25220
all 25221
all 25222
all 25223
all 25224
* 3691 0
+ 25226 25173
+ 25227 25132
+ 25228 4
* 3693 0
* 3691 3
+ 25230 25231
+ 25232 25126
+ 25233 1
= 25229 25234
* 3691 10
+ 25236 25186
* 3697 0
+ 25238 25188
+ 25237 25239
+ 25240 25132
+ 25241 11
* 3691 7
+ 25179 25243
* 3696 0
+ 25245 25168
+ 25244 25246
+ 25247 25126
+ 25248 8
= 25242 25249
imp 25250 46
imp 25235 25251
imp 25252 46
+ 16638 3
+ 16642 0
= 25254 25255
+ 16648 7
+ 16653 10
= 25257 25258
imp 25259 46
imp 25256 25260
imp 25261 46
imp 25262 46
all 25263
imp 25264 46
imp 25265 46
all 25266
imp 25267 46
imp 25268 46
all 25269
imp 25270 46
imp 25271 46
all 25272
imp 25273 46
imp 25253 25274
imp 20632 25275
all 25276
all 25277
all 25278
all 25279
all 25280
all 25281
all 25282
+ 20049 224
= 25284 20053
imp 25285 46
imp 20047 25286
imp 25287 46
imp 25288 46
imp 20042 25289
imp 25290 46
imp 25291 46
all 25292
imp 25293 46
imp 25294 46
all 25295
imp 25296 46
imp 25297 46
all 25298
imp 25299 46
imp 25300 46
all 25301
imp 25302 46
* 15800 0
+ 25304 25231
+ 129 25186
+ 25305 25306
+ 25307 4
* 15800 3
+ 25226 25309
+ 25179 138
+ 25310 25311
+ 25312 1
= 25308 25313
* 15800 10
+ 25315 25243
+ 25230 156
+ 25316 25317
+ 25318 25306
+ 25319 11
* 15800 7
+ 25236 25321
+ 146 25173
+ 25322 25323
+ 25324 25311
+ 25325 8
= 25320 25326
imp 25327 46
imp 25314 25328
imp 25329 46
+ 16175 3
+ 16179 0
= 25331 25332
+ 16185 7
+ 16190 10
= 25334 25335
imp 25336 46
imp 25333 25337
imp 25338 46
imp 25339 46
all 25340
imp 25341 46
imp 25342 46
all 25343
imp 25344 46
imp 25345 46
all 25346
imp 25347 46
imp 25348 46
all 25349
imp 25350 46
imp 25330 25351
imp 25303 25352
all 25353
all 25354
all 25355
all 25356
all 25357
all 25358
all 25359
all 25360
+ 19480 224
+ 19483 222
= 25362 25363
imp 25364 46
imp 19478 25365
imp 25366 46
imp 25367 46
imp 19473 25368
imp 25369 46
imp 25370 46
all 25371
imp 25372 46
imp 25373 46
all 25374
imp 25375 46
imp 25376 46
all 25377
imp 25378 46
imp 25379 46
all 25380
imp 25381 46
* 15805 0
+ 25383 25309
+ 25384 131
+ 25385 4
* 15805 3
+ 25304 25387
+ 25388 139
+ 25389 1
= 25386 25390
* 15805 10
+ 25392 25321
+ 25393 157
+ 25394 131
+ 25395 11
* 15805 7
+ 25315 25397
+ 25398 148
+ 25399 139
+ 25400 8
= 25396 25401
imp 25402 46
imp 25391 25403
imp 25404 46
+ 15713 3
+ 15717 0
= 25406 25407
+ 15723 7
+ 15728 10
= 25409 25410
imp 25411 46
imp 25408 25412
imp 25413 46
imp 25414 46
all 25415
imp 25416 46
imp 25417 46
all 25418
imp 25419 46
imp 25420 46
all 25421
imp 25422 46
imp 25423 46
all 25424
imp 25425 46
imp 25405 25426
imp 25382 25427
all 25428
all 25429
all 25430
all 25431
all 25432
all 25433
all 25434
all 25435
all 25436
+ 18893 219
= 25438 18896
+ 18899 224
+ 18902 222
= 25440 25441
imp 25442 46
imp 25439 25443
imp 25444 46
imp 25445 46
imp 18892 25446
imp 25447 46
imp 25448 46
all 25449
imp 25450 46
imp 25451 46
all 25452
imp 25453 46
imp 25454 46
all 25455
imp 25456 46
imp 25457 46
all 25458
imp 25459 46
* 15342 0
+ 25461 127
+ 25462 131
+ 25463 4
* 15342 3
+ 134 25465
+ 25466 139
+ 25467 1
= 25464 25468
* 15342 10
+ 25470 153
+ 25471 157
+ 25472 131
+ 25473 11
* 15342 7
+ 143 25475
+ 25476 148
+ 25477 139
+ 25478 8
= 25474 25479
imp 25480 46
imp 25469 25481
imp 25482 46
+ 15244 3
+ 15248 0
= 25484 25485
+ 15254 7
+ 15259 10
= 25487 25488
imp 25489 46
imp 25486 25490
imp 25491 46
imp 25492 46
all 25493
imp 25494 46
imp 25495 46
all 25496
imp 25497 46
imp 25498 46
all 25499
imp 25500 46
imp 25501 46
all 25502
imp 25503 46
imp 25483 25504
imp 25460 25505
all 25506
all 25507
all 25508
all 25509
all 25510
all 25511
all 25512
all 25513
all 25514
all 25515
+ 18537 219
+ 18539 217
= 25517 25518
+ 18543 224
+ 18546 222
= 25520 25521
imp 25522 46
imp 25519 25523
imp 25524 46
imp 25525 46
imp 18536 25526
imp 25527 46
imp 25528 46
all 25529
imp 25530 46
imp 25531 46
all 25532
imp 25533 46
imp 25534 46
all 25535
imp 25536 46
imp 25537 46
all 25538
imp 25539 46
+ 14798 3
+ 14802 0
= 25541 25542
+ 14808 7
+ 14813 10
= 25544 25545
imp 25546 46
imp 25543 25547
imp 25548 46
imp 25549 46
all 25550
imp 25551 46
imp 25552 46
all 25553
imp 25554 46
imp 25555 46
all 25556
imp 25557 46
imp 25558 46
all 25559
imp 25560 46
imp 2685 25561
imp 25540 25562
all 25563
all 25564
all 25565
all 25566
all 25567
all 25568
all 25569
all 25570
all 25571
all 25572
all 25573
* 334 3973
* 3973 334
+ 25575 25576
+ 17040 25577
+ 25578 4
+ 13541 2626
+ 17036 25580
+ 25581 1
= 25579 25582
* 3966 334
+ 13232 25584
* 334 3966
+ 17547 25586
+ 25585 25587
+ 25588 25577
+ 25589 11
* 3968 334
+ 13532 25591
* 334 3968
+ 25593 17539
+ 25592 25594
+ 25595 25580
+ 25596 8
= 25590 25597
imp 25598 46
imp 25583 25599
imp 25600 46
+ 13583 2449
+ 17068 25602
+ 25603 219
+ 13578 2458
+ 17073 25605
+ 25606 217
= 25604 25607
+ 13569 2465
+ 25609 17063
+ 25610 25602
+ 25611 224
+ 13573 2475
+ 25613 17059
+ 25614 25605
+ 25615 222
= 25612 25616
imp 25617 46
imp 25608 25618
imp 25619 46
imp 25620 46
imp 25601 25621
imp 25622 46
imp 25623 46
all 25624
imp 25625 46
imp 25626 46
all 25627
imp 25628 46
imp 25629 46
all 25630
imp 25631 46
imp 25632 46
all 25633
imp 25634 46
+ 2689 13911
+ 13485 25636
+ 25637 3
+ 13907 2698
+ 13491 25639
+ 25640 0
= 25638 25641
+ 13921 2707
+ 13479 25643
+ 25644 25636
+ 25645 7
+ 2715 13916
+ 13474 25647
+ 25648 25639
+ 25649 10
= 25646 25650
imp 25651 46
imp 25642 25652
imp 25653 46
imp 25654 46
all 25655
imp 25656 46
imp 25657 46
all 25658
imp 25659 46
imp 25660 46
all 25661
imp 25662 46
imp 25663 46
all 25664
imp 25665 46
imp 2685 25666
imp 25635 25667
all 25668
all 25669
all 25670
all 25671
all 25672
all 25673
all 25674
all 25675
all 25676
all 25677
all 25678
all 25679
+ 16580 2619
+ 25681 4
+ 16576 2627
+ 25683 1
= 25682 25684
* 3866 332
+ 25686 25591
* 332 3866
+ 25688 25593
+ 25687 25689
+ 25690 2619
+ 25691 11
* 3968 332
* 3866 334
+ 25693 25694
* 334 3866
* 332 3968
+ 25696 25697
+ 25695 25698
+ 25699 2627
+ 25700 8
= 25692 25701
imp 25702 46
imp 25685 25703
imp 25704 46
+ 16608 2450
+ 25706 219
+ 16613 2459
+ 25708 217
= 25707 25709
+ 2466 16603
+ 25711 2450
+ 25712 224
+ 2476 16599
+ 25714 2459
+ 25715 222
= 25713 25716
imp 25717 46
imp 25710 25718
imp 25719 46
imp 25720 46
imp 25705 25721
imp 25722 46
imp 25723 46
all 25724
imp 25725 46
imp 25726 46
all 25727
imp 25728 46
imp 25729 46
all 25730
imp 25731 46
imp 25732 46
all 25733
imp 25734 46
+ 13189 2691
+ 25736 3
+ 13196 2699
+ 25738 0
= 25737 25739
+ 13182 2708
+ 25741 2691
+ 25742 7
+ 13176 2717
+ 25744 2699
+ 25745 10
= 25743 25746
imp 25747 46
imp 25740 25748
imp 25749 46
imp 25750 46
all 25751
imp 25752 46
imp 25753 46
all 25754
imp 25755 46
imp 25756 46
all 25757
imp 25758 46
imp 25759 46
all 25760
imp 25761 46
imp 2685 25762
imp 25735 25763
all 25764
all 25765
all 25766
all 25767
all 25768
all 25769
all 25770
all 25771
all 25772
all 25773
all 25774
all 25775
all 25776
+ 15652 2615
+ 25778 2619
+ 25779 4
* 329 3876
* 3876 329
+ 25781 25782
+ 25783 2627
+ 25784 1
= 25780 25785
* 3876 332
+ 25787 2632
* 332 3876
+ 25789 2635
+ 25788 25790
+ 25791 2619
+ 25792 11
* 3876 334
+ 2640 25794
* 334 3876
+ 25796 2644
+ 25795 25797
+ 25798 2627
+ 25799 8
= 25793 25800
imp 25801 46
imp 25786 25802
imp 25803 46
+ 15687 2446
+ 25805 2450
+ 25806 219
+ 15682 2455
+ 25808 2459
+ 25809 217
= 25807 25810
+ 15673 2468
+ 2466 25812
+ 25813 2450
+ 25814 224
+ 15677 2478
+ 2476 25816
+ 25817 2459
+ 25818 222
= 25815 25819
imp 25820 46
imp 25811 25821
imp 25822 46
imp 25823 46
imp 25804 25824
imp 25825 46
imp 25826 46
all 25827
imp 25828 46
imp 25829 46
all 25830
imp 25831 46
imp 25832 46
all 25833
imp 25834 46
imp 25835 46
all 25836
imp 25837 46
+ 12876 2687
+ 25839 2691
+ 25840 3
+ 2694 12883
+ 25842 2699
+ 25843 0
= 25841 25844
+ 12869 2704
+ 25846 2708
+ 25847 2691
+ 25848 7
+ 2712 12863
+ 25850 2717
+ 25851 2699
+ 25852 10
= 25849 25853
imp 25854 46
imp 25845 25855
imp 25856 46
imp 25857 46
all 25858
imp 25859 46
imp 25860 46
all 25861
imp 25862 46
imp 25863 46
all 25864
imp 25865 46
imp 25866 46
all 25867
imp 25868 46
imp 2685 25869
imp 25838 25870
all 25871
all 25872
all 25873
all 25874
all 25875
all 25876
all 25877
all 25878
all 25879
all 25880
all 25881
all 25882
all 25883
all 25884
mp 2893 3690 3690
spec 2753 877 25886
spec 25885 875 25887
spec 25777 882 25888
spec 25680 880 25889
spec 25574 604 25890
spec 25516 602 25891
spec 25437 609 25892
spec 25361 607 25893
spec 25283 341 25894
spec 25225 343 25895
spec 25167 346 25896
spec 25115 348 25897
spec 25065 3846 25898
spec 25051 3876 25899
spec 25039 3866 25900
spec 25030 3968 25901
mp 3787 25902 3690
mp 24716 25903 3690
mp 24782 25023 25904
mp 14943 25905 3690
mp 4001 3690 25906
+ 1232 3876
+ 1236 3846
= 25908 25909
+ 1242 3968
+ 1248 3866
= 25911 25912
imp 25913 46
imp 25910 25914
imp 25915 46
imp 25916 46
all 25917
imp 25918 46
imp 25919 46
all 25920
imp 25921 46
imp 25922 46
all 25923
imp 25924 46
imp 25925 46
all 25926
imp 25927 46
imp 25928 46
+ 20759 3876
+ 20763 3846
= 25930 25931
+ 20769 3968
+ 20774 3866
= 25933 25934
imp 25935 46
imp 25932 25936
imp 25937 46
imp 25938 46
all 25939
imp 25940 46
imp 25941 46
all 25942
imp 25943 46
imp 25944 46
all 25945
imp 25946 46
imp 25947 46
all 25948
imp 25949 46
+ 20199 3846
+ 20203 3855
= 25951 25952
+ 20209 7
+ 20214 3876
= 25954 25955
imp 25956 46
imp 25953 25957
imp 25958 46
imp 25959 46
all 25960
imp 25961 46
imp 25962 46
all 25963
imp 25964 46
imp 25965 46
all 25966
imp 25967 46
imp 25968 46
all 25969
imp 25970 46
+ 1232 3846
+ 1236 3855
= 25972 25973
+ 1248 3876
= 2758 25975
imp 25976 46
imp 25974 25977
imp 25978 46
imp 25979 46
all 25980
imp 25981 46
imp 25982 46
all 25983
imp 25984 46
imp 25985 46
all 25986
imp 25987 46
imp 25988 46
all 25989
imp 25990 46
imp 25991 46
imp 25992 24463
imp 25971 25993
+ 19630 3855
+ 19634 4334
= 25995 25996
+ 19640 7
+ 19645 10
= 25998 25999
imp 26000 46
imp 25997 26001
imp 26002 46
imp 26003 46
all 26004
imp 26005 46
imp 26006 46
all 26007
imp 26008 46
imp 26009 46
all 26010
imp 26011 46
imp 26012 46
all 26013
imp 26014 46
+ 1232 3855
+ 1236 4334
= 26016 26017
imp 26018 2761
imp 26019 46
imp 26020 46
all 26021
imp 26022 46
imp 26023 46
all 26024
imp 26025 46
imp 26026 46
all 26027
imp 26028 46
imp 26029 46
all 26030
imp 26031 46
imp 26032 46
imp 26033 23945
imp 26015 26034
all 26035
+ 19050 3
+ 19055 4496
= 26037 26038
+ 19062 7
+ 19068 10
= 26040 26041
imp 26042 46
imp 26039 26043
imp 26044 46
imp 26045 46
all 26046
imp 26047 46
imp 26048 46
all 26049
imp 26050 46
imp 26051 46
all 26052
imp 26053 46
imp 26054 46
all 26055
imp 26056 46
+ 1236 4496
= 2755 26058
imp 26059 2761
imp 26060 46
imp 26061 46
all 26062
imp 26063 46
imp 26064 46
all 26065
imp 26066 46
imp 26067 46
all 26068
imp 26069 46
imp 26070 46
all 26071
imp 26072 46
imp 26073 46
imp 26074 23434
imp 26057 26075
all 26076
all 26077
+ 3794 3
+ 3802 0
= 26079 26080
+ 3812 7
+ 3821 10
= 26082 26083
imp 26084 46
imp 26081 26085
imp 26086 46
imp 26087 46
all 26088
imp 26089 46
imp 26090 46
all 26091
imp 26092 46
imp 26093 46
all 26094
imp 26095 46
imp 26096 46
all 26097
imp 26098 46
imp 2776 22935
imp 26099 26100
all 26101
all 26102
all 26103
+ 77 3806
+ 18200 26105
+ 26106 3
+ 3814 87
+ 18204 26108
+ 26109 0
= 26107 26110
+ 3796 96
+ 18209 26112
+ 26113 26105
+ 26114 7
+ 104 3789
+ 18214 26116
+ 26117 26108
+ 26118 10
= 26115 26119
imp 26120 46
imp 26111 26121
imp 26122 46
imp 26123 46
all 26124
imp 26125 46
imp 26126 46
all 26127
imp 26128 46
imp 26129 46
all 26130
imp 26131 46
imp 26132 46
all 26133
imp 26134 46
= 2780 22489
imp 26136 46
imp 22487 26137
imp 26138 46
imp 26139 46
all 26140
imp 26141 46
imp 26142 46
all 26143
imp 26144 46
imp 26145 46
all 26146
imp 26147 46
imp 26148 46
all 26149
imp 26150 46
imp 26151 46
imp 2776 26152
imp 26135 26153
all 26154
all 26155
all 26156
all 26157
+ 17708 80
+ 26159 3
+ 17713 88
+ 26161 0
= 26160 26162
+ 17719 97
+ 26164 80
+ 26165 7
+ 17725 106
+ 26167 88
+ 26168 10
= 26166 26169
imp 26170 46
imp 26163 26171
imp 26172 46
imp 26173 46
all 26174
imp 26175 46
imp 26176 46
all 26177
imp 26178 46
imp 26179 46
all 26180
imp 26181 46
imp 26182 46
all 26183
imp 26184 46
imp 21961 2783
imp 26186 46
imp 26187 46
all 26188
imp 26189 46
imp 26190 46
all 26191
imp 26192 46
imp 26193 46
all 26194
imp 26195 46
imp 26196 46
all 26197
imp 26198 46
imp 26199 46
imp 2776 26200
imp 26185 26201
all 26202
all 26203
all 26204
all 26205
all 26206
+ 17215 74
+ 26208 80
+ 26209 3
+ 83 17219
+ 26211 88
+ 26212 0
= 26210 26213
+ 17224 93
+ 26215 97
+ 26216 80
+ 26217 7
+ 101 17229
+ 26219 106
+ 26220 88
+ 26221 10
= 26218 26222
imp 26223 46
imp 26214 26224
imp 26225 46
imp 26226 46
all 26227
imp 26228 46
imp 26229 46
all 26230
imp 26231 46
imp 26232 46
all 26233
imp 26234 46
imp 26235 46
all 26236
imp 26237 46
= 2777 21434
imp 26239 2783
imp 26240 46
imp 26241 46
all 26242
imp 26243 46
imp 26244 46
all 26245
imp 26246 46
imp 26247 46
all 26248
imp 26249 46
imp 26250 46
all 26251
imp 26252 46
imp 26253 46
imp 2776 26254
imp 26238 26255
all 26256
all 26257
all 26258
all 26259
all 26260
all 26261
spec 2807 352 25886
spec 26262 354 26263
spec 26207 357 26264
spec 26158 359 26265
spec 26104 3966 26266
spec 26078 3973 26267
spec 26036 3971 26268
spec 25994 3981 26269
+ 24313 11
= 26271 24319
imp 26272 46
imp 24310 26273
imp 26274 46
imp 26275 25971
imp 24272 26276
+ 23812 11
+ 23817 8
= 26278 26279
imp 26280 46
imp 23808 26281
imp 26282 46
imp 26283 26015
imp 23776 26284
all 26285
+ 23275 4
= 26287 23279
+ 23284 11
+ 23289 8
= 26289 26290
imp 26291 46
imp 26288 26292
imp 26293 46
imp 26294 26057
imp 23241 26295
all 26296
all 26297
+ 22878 4
+ 22882 1
= 26299 26300
+ 22888 11
+ 22893 8
= 26302 26303
imp 26304 46
imp 26301 26305
imp 26306 46
imp 26307 26099
imp 22854 26308
all 26309
all 26310
all 26311
* 354 7
+ 21897 26313
+ 21321 26314
+ 26315 4
* 357 7
+ 21866 26317
+ 21317 26318
+ 26319 1
= 26316 26320
* 352 7
+ 21871 26322
+ 26323 21353
+ 26324 26314
+ 26325 11
* 348 7
+ 21862 26327
+ 26328 21360
+ 26329 26318
+ 26330 8
= 26326 26331
imp 26332 46
imp 26321 26333
imp 26334 46
+ 24178 3
+ 24180 0
= 26336 26337
+ 24184 7
+ 24187 10
= 26339 26340
imp 26341 46
imp 26338 26342
imp 26343 46
imp 26344 46
all 26345
imp 26346 46
imp 26347 46
all 26348
imp 26349 46
imp 26350 46
all 26351
imp 26352 46
imp 26353 46
all 26354
imp 26355 46
imp 26335 26356
imp 22344 26357
all 26358
all 26359
all 26360
all 26361
* 354 10
+ 26363 26322
+ 20798 26364
+ 26365 4
* 352 10
+ 26367 26313
+ 20794 26368
+ 26369 1
= 26366 26370
* 346 10
+ 26372 26327
+ 26373 20833
+ 26374 26364
+ 26375 11
* 348 10
* 346 7
+ 26377 26378
+ 26379 20842
+ 26380 26368
+ 26381 8
= 26376 26382
imp 26383 46
imp 26371 26384
imp 26385 46
+ 23683 3
+ 23685 0
= 26387 26388
+ 23689 7
+ 23692 10
= 26390 26391
imp 26392 46
imp 26389 26393
imp 26394 46
imp 26395 46
all 26396
imp 26397 46
imp 26398 46
all 26399
imp 26400 46
imp 26401 46
all 26402
imp 26403 46
imp 26404 46
all 26405
imp 26406 46
imp 26386 26407
imp 21834 26408
all 26409
all 26410
all 26411
all 26412
all 26413
* 346 3
+ 19668 26415
+ 26367 26327
+ 26416 26417
+ 26418 4
* 343 3
+ 20232 26420
+ 26377 26322
+ 26421 26422
+ 26423 1
= 26419 26424
* 343 10
+ 26426 26378
* 352 3
+ 20274 26428
+ 26427 26429
+ 26430 26417
+ 26431 11
* 343 7
+ 26372 26433
* 348 3
+ 20283 26435
+ 26434 26436
+ 26437 26422
+ 26438 8
= 26432 26439
imp 26440 46
imp 26425 26441
imp 26442 46
+ 23144 3
+ 23146 0
= 26444 26445
+ 23150 7
+ 23153 10
= 26447 26448
imp 26449 46
imp 26446 26450
imp 26451 46
imp 26452 46
all 26453
imp 26454 46
imp 26455 46
all 26456
imp 26457 46
imp 26458 46
all 26459
imp 26460 46
imp 26461 46
all 26462
imp 26463 46
imp 26443 26464
imp 21284 26465
all 26466
all 26467
all 26468
all 26469
all 26470
all 26471
* 341 0
+ 26473 26420
+ 26474 26379
+ 26475 4
* 343 0
* 341 3
+ 26477 26478
+ 26479 26373
+ 26480 1
= 26476 26481
* 341 10
+ 26483 26433
* 346 0
+ 26485 26435
+ 26484 26486
+ 26487 26379
+ 26488 11
* 341 7
+ 26426 26490
* 348 0
+ 26492 26415
+ 26491 26493
+ 26494 26373
+ 26495 8
= 26489 26496
imp 26497 46
imp 26482 26498
imp 26499 46
+ 22756 3
+ 22758 0
= 26501 26502
+ 22762 7
+ 22765 10
= 26504 26505
imp 26506 46
imp 26503 26507
imp 26508 46
imp 26509 46
all 26510
imp 26511 46
imp 26512 46
all 26513
imp 26514 46
imp 26515 46
all 26516
imp 26517 46
imp 26518 46
all 26519
imp 26520 46
imp 26500 26521
imp 20756 26522
all 26523
all 26524
all 26525
all 26526
all 26527
all 26528
all 26529
+ 20171 224
= 26531 20177
imp 26532 46
imp 20167 26533
imp 26534 46
imp 26535 46
imp 20158 26536
imp 26537 46
imp 26538 46
all 26539
imp 26540 46
imp 26541 46
all 26542
imp 26543 46
imp 26544 46
all 26545
imp 26546 46
imp 26547 46
all 26548
imp 26549 46
* 607 0
+ 26551 26478
+ 129 26433
+ 26552 26553
+ 26554 4
* 607 3
+ 26473 26556
+ 26426 138
+ 26557 26558
+ 26559 1
= 26555 26560
* 607 10
+ 26562 26490
+ 26477 156
+ 26563 26564
+ 26565 26553
+ 26566 11
* 607 7
+ 26483 26568
+ 146 26420
+ 26569 26570
+ 26571 26558
+ 26572 8
= 26567 26573
imp 26574 46
imp 26561 26575
imp 26576 46
+ 22234 3
+ 22237 0
= 26578 26579
+ 22242 7
+ 22246 10
= 26581 26582
imp 26583 46
imp 26580 26584
imp 26585 46
imp 26586 46
all 26587
imp 26588 46
imp 26589 46
all 26590
imp 26591 46
imp 26592 46
all 26593
imp 26594 46
imp 26595 46
all 26596
imp 26597 46
imp 26577 26598
imp 26550 26599
all 26600
all 26601
all 26602
all 26603
all 26604
all 26605
all 26606
all 26607
+ 19602 224
+ 19607 222
= 26609 26610
imp 26611 46
imp 19598 26612
imp 26613 46
imp 26614 46
imp 19589 26615
imp 26616 46
imp 26617 46
all 26618
imp 26619 46
imp 26620 46
all 26621
imp 26622 46
imp 26623 46
all 26624
imp 26625 46
imp 26626 46
all 26627
imp 26628 46
* 609 0
+ 26630 26556
+ 26631 131
+ 26632 4
* 609 3
+ 26551 26634
+ 26635 139
+ 26636 1
= 26633 26637
* 609 10
+ 26639 26568
+ 26640 157
+ 26641 131
+ 26642 11
* 609 7
+ 26562 26644
+ 26645 148
+ 26646 139
+ 26647 8
= 26643 26648
imp 26649 46
imp 26638 26650
imp 26651 46
+ 21724 3
+ 21727 0
= 26653 26654
+ 21732 7
+ 21736 10
= 26656 26657
imp 26658 46
imp 26655 26659
imp 26660 46
imp 26661 46
all 26662
imp 26663 46
imp 26664 46
all 26665
imp 26666 46
imp 26667 46
all 26668
imp 26669 46
imp 26670 46
all 26671
imp 26672 46
imp 26652 26673
imp 26629 26674
all 26675
all 26676
all 26677
all 26678
all 26679
all 26680
all 26681
all 26682
all 26683
+ 19011 219
= 26685 19016
+ 19021 224
+ 19026 222
= 26687 26688
imp 26689 46
imp 26686 26690
imp 26691 46
imp 26692 46
imp 19008 26693
imp 26694 46
imp 26695 46
all 26696
imp 26697 46
imp 26698 46
all 26699
imp 26700 46
imp 26701 46
all 26702
imp 26703 46
imp 26704 46
all 26705
imp 26706 46
* 602 0
+ 26708 127
+ 26709 131
+ 26710 4
* 602 3
+ 134 26712
+ 26713 139
+ 26714 1
= 26711 26715
* 602 10
+ 26717 153
+ 26718 157
+ 26719 131
+ 26720 11
* 602 7
+ 143 26722
+ 26723 148
+ 26724 139
+ 26725 8
= 26721 26726
imp 26727 46
imp 26716 26728
imp 26729 46
+ 21163 3
+ 21167 0
= 26731 26732
+ 21173 7
+ 21178 10
= 26734 26735
imp 26736 46
imp 26733 26737
imp 26738 46
imp 26739 46
all 26740
imp 26741 46
imp 26742 46
all 26743
imp 26744 46
imp 26745 46
all 26746
imp 26747 46
imp 26748 46
all 26749
imp 26750 46
imp 26730 26751
imp 26707 26752
all 26753
all 26754
all 26755
all 26756
all 26757
all 26758
all 26759
all 26760
all 26761
all 26762
+ 3740 219
+ 3748 217
= 26764 26765
+ 3758 224
+ 3767 222
= 26767 26768
imp 26769 46
imp 26766 26770
imp 26771 46
imp 26772 46
imp 3733 26773
imp 26774 46
imp 26775 46
all 26776
imp 26777 46
imp 26778 46
all 26779
imp 26780 46
imp 26781 46
all 26782
imp 26783 46
imp 26784 46
all 26785
imp 26786 46
+ 20635 3
+ 20639 0
= 26788 26789
+ 20645 7
+ 20650 10
= 26791 26792
imp 26793 46
imp 26790 26794
imp 26795 46
imp 26796 46
all 26797
imp 26798 46
imp 26799 46
all 26800
imp 26801 46
imp 26802 46
all 26803
imp 26804 46
imp 26805 46
all 26806
imp 26807 46
imp 2685 26808
imp 26787 26809
all 26810
all 26811
all 26812
all 26813
all 26814
all 26815
all 26816
all 26817
all 26818
all 26819
all 26820
* 334 3693
* 3693 334
+ 26822 26823
+ 17159 26824
+ 26825 4
+ 3694 2626
+ 17156 26827
+ 26828 1
= 26826 26829
* 3691 334
+ 17658 26831
* 334 3691
+ 17660 26833
+ 26832 26834
+ 26835 26824
+ 26836 11
* 15800 334
+ 3704 26838
* 334 15800
+ 26840 3703
+ 26839 26841
+ 26842 26827
+ 26843 8
= 26837 26844
imp 26845 46
imp 26830 26846
imp 26847 46
+ 3755 2449
+ 17188 26849
+ 26850 219
+ 3764 2458
+ 17192 26852
+ 26853 217
= 26851 26854
+ 3743 2465
+ 26856 17184
+ 26857 26849
+ 26858 224
+ 3735 2475
+ 26860 17181
+ 26861 26852
+ 26862 222
= 26859 26863
imp 26864 46
imp 26855 26865
imp 26866 46
imp 26867 46
imp 26848 26868
imp 26869 46
imp 26870 46
all 26871
imp 26872 46
imp 26873 46
all 26874
imp 26875 46
imp 26876 46
all 26877
imp 26878 46
imp 26879 46
all 26880
imp 26881 46
+ 2689 19508
+ 18933 26883
+ 26884 3
+ 19504 2698
+ 18938 26886
+ 26887 0
= 26885 26888
+ 19518 2707
+ 18928 26890
+ 26891 26883
+ 26892 7
+ 2715 19513
+ 18924 26894
+ 26895 26886
+ 26896 10
= 26893 26897
imp 26898 46
imp 26889 26899
imp 26900 46
imp 26901 46
all 26902
imp 26903 46
imp 26904 46
all 26905
imp 26906 46
imp 26907 46
all 26908
imp 26909 46
imp 26910 46
all 26911
imp 26912 46
imp 2685 26913
imp 26882 26914
all 26915
all 26916
all 26917
all 26918
all 26919
all 26920
all 26921
all 26922
all 26923
all 26924
all 26925
all 26926
+ 16700 2619
+ 26928 4
+ 16696 2627
+ 26930 1
= 26929 26931
* 15805 332
+ 26933 26838
* 332 15805
+ 26935 26840
+ 26934 26936
+ 26937 2619
+ 26938 11
* 15800 332
* 15805 334
+ 26940 26941
* 334 15805
* 332 15800
+ 26943 26944
+ 26942 26945
+ 26946 2627
+ 26947 8
= 26939 26948
imp 26949 46
imp 26932 26950
imp 26951 46
+ 16732 2450
+ 26953 219
+ 16737 2459
+ 26955 217
= 26954 26956
+ 2466 16727
+ 26958 2450
+ 26959 224
+ 2476 16723
+ 26961 2459
+ 26962 222
= 26960 26963
imp 26964 46
imp 26957 26965
imp 26966 46
imp 26967 46
imp 26952 26968
imp 26969 46
imp 26970 46
all 26971
imp 26972 46
imp 26973 46
all 26974
imp 26975 46
imp 26976 46
all 26977
imp 26978 46
imp 26979 46
all 26980
imp 26981 46
+ 18577 2691
+ 26983 3
+ 18582 2699
+ 26985 0
= 26984 26986
+ 18572 2708
+ 26988 2691
+ 26989 7
+ 18568 2717
+ 26991 2699
+ 26992 10
= 26990 26993
imp 26994 46
imp 26987 26995
imp 26996 46
imp 26997 46
all 26998
imp 26999 46
imp 27000 46
all 27001
imp 27002 46
imp 27003 46
all 27004
imp 27005 46
imp 27006 46
all 27007
imp 27008 46
imp 2685 27009
imp 26982 27010
all 27011
all 27012
all 27013
all 27014
all 27015
all 27016
all 27017
all 27018
all 27019
all 27020
all 27021
all 27022
all 27023
+ 15774 2615
+ 27025 2619
+ 27026 4
* 329 15342
* 15342 329
+ 27028 27029
+ 27030 2627
+ 27031 1
= 27027 27032
* 15342 332
+ 27034 2632
* 332 15342
+ 27036 2635
+ 27035 27037
+ 27038 2619
+ 27039 11
* 15342 334
+ 2640 27041
* 334 15342
+ 27043 2644
+ 27042 27044
+ 27045 2627
+ 27046 8
= 27040 27047
imp 27048 46
imp 27033 27049
imp 27050 46
+ 15813 2446
+ 27052 2450
+ 27053 219
+ 15808 2455
+ 27055 2459
+ 27056 217
= 27054 27057
+ 15797 2468
+ 2466 27059
+ 27060 2450
+ 27061 224
+ 15802 2478
+ 2476 27063
+ 27064 2459
+ 27065 222
= 27062 27066
imp 27067 46
imp 27058 27068
imp 27069 46
imp 27070 46
imp 27051 27071
imp 27072 46
imp 27073 46
all 27074
imp 27075 46
imp 27076 46
all 27077
imp 27078 46
imp 27079 46
all 27080
imp 27081 46
imp 27082 46
all 27083
imp 27084 46
+ 17609 2687
+ 27086 2691
+ 27087 3
+ 2694 17604
+ 27089 2699
+ 27090 0
= 27088 27091
+ 17595 2704
+ 27093 2708
+ 27094 2691
+ 27095 7
+ 2712 17599
+ 27097 2717
+ 27098 2699
+ 27099 10
= 27096 27100
imp 27101 46
imp 27092 27102
imp 27103 46
imp 27104 46
all 27105
imp 27106 46
imp 27107 46
all 27108
imp 27109 46
imp 27110 46
all 27111
imp 27112 46
imp 27113 46
all 27114
imp 27115 46
imp 2685 27116
imp 27085 27117
all 27118
all 27119
all 27120
all 27121
all 27122
all 27123
all 27124
all 27125
all 27126
all 27127
all 27128
all 27129
all 27130
all 27131
spec 2753 352 25886
spec 27132 354 27133
spec 27024 357 27134
spec 26927 359 27135
spec 26821 327 27136
spec 26763 329 27137
spec 26684 332 27138
spec 26608 334 27139
spec 26530 217 27140
spec 26472 219 27141
spec 26414 222 27142
spec 26362 224 27143
spec 26312 3966 27144
spec 26298 3973 27145
spec 26286 3971 27146
spec 26277 3981 27147
mp 3944 27148 3690
mp 24725 27149 3690
mp 25950 26270 27150
mp 25929 27151 3690
mp 4023 3690 27152
+ 1232 3973
+ 1236 3966
= 27154 27155
+ 1242 3981
+ 1248 3971
= 27157 27158
imp 27159 46
imp 27156 27160
imp 27161 46
imp 27162 46
all 27163
imp 27164 46
imp 27165 46
all 27166
imp 27167 46
imp 27168 46
all 27169
imp 27170 46
imp 27171 46
all 27172
imp 27173 46
imp 27174 46
+ 1602 3973
+ 1610 3966
= 27176 27177
+ 1620 3981
+ 1629 3971
= 27179 27180
imp 27181 46
imp 27178 27182
imp 27183 46
imp 27184 46
all 27185
imp 27186 46
imp 27187 46
all 27188
imp 27189 46
imp 27190 46
all 27191
imp 27192 46
imp 27193 46
all 27194
imp 27195 46
+ 2715 1605
+ 1607 1614
+ 27197 27198
+ 27199 3966
+ 1596 2707
+ 1622 1600
+ 27201 27202
+ 27203 3968
= 27200 27204
+ 2689 1623
+ 1604 1626
+ 27206 27207
+ 27208 27198
+ 27209 7
+ 1613 2698
+ 1616 1597
+ 27211 27212
+ 27213 27202
+ 27214 3973
= 27210 27215
imp 27216 46
imp 27205 27217
imp 27218 46
imp 27219 46
all 27220
imp 27221 46
imp 27222 46
all 27223
imp 27224 46
imp 27225 46
all 27226
imp 27227 46
imp 27228 46
all 27229
imp 27230 46
+ 1232 3966
+ 1236 3968
= 27232 27233
+ 1248 3973
= 2758 27235
imp 27236 46
imp 27234 27237
imp 27238 46
imp 27239 46
all 27240
imp 27241 46
imp 27242 46
all 27243
imp 27244 46
imp 27245 46
all 27246
imp 27247 46
imp 27248 46
all 27249
imp 27250 46
imp 27251 46
imp 27252 24485
imp 27231 27253
+ 2708 1624
+ 27255 3968
+ 2717 1615
+ 27257 3866
= 27256 27258
+ 2699 1598
+ 27260 1624
+ 27261 7
+ 2691 1606
+ 27263 1615
+ 27264 10
= 27262 27265
imp 27266 46
imp 27259 27267
imp 27268 46
imp 27269 46
all 27270
imp 27271 46
imp 27272 46
all 27273
imp 27274 46
imp 27275 46
all 27276
imp 27277 46
imp 27278 46
all 27279
imp 27280 46
+ 1232 3968
+ 1236 3866
= 27282 27283
imp 27284 2761
imp 27285 46
imp 27286 46
all 27287
imp 27288 46
imp 27289 46
all 27290
imp 27291 46
imp 27292 46
all 27293
imp 27294 46
imp 27295 46
all 27296
imp 27297 46
imp 27298 46
imp 27299 23967
imp 27281 27300
all 27301
+ 24280 27211
+ 27303 3
+ 24284 27206
+ 27305 3876
= 27304 27306
+ 24276 27197
+ 27308 27211
+ 27309 7
+ 24273 27201
+ 27311 27206
+ 27312 10
= 27310 27313
imp 27314 46
imp 27307 27315
imp 27316 46
imp 27317 46
all 27318
imp 27319 46
imp 27320 46
all 27321
imp 27322 46
imp 27323 46
all 27324
imp 27325 46
imp 27326 46
all 27327
imp 27328 46
+ 1236 3876
= 2755 27330
imp 27331 2761
imp 27332 46
imp 27333 46
all 27334
imp 27335 46
imp 27336 46
all 27337
imp 27338 46
imp 27339 46
all 27340
imp 27341 46
imp 27342 46
all 27343
imp 27344 46
imp 27345 46
imp 27346 23456
imp 27329 27347
all 27348
all 27349
imp 2776 3497
imp 2736 27351
all 27352
all 27353
all 27354
+ 77 2704
+ 23249 27356
+ 27357 3
+ 2712 87
+ 23253 27359
+ 27360 0
= 27358 27361
+ 2694 96
+ 23245 27363
+ 27364 27356
+ 27365 7
+ 104 2687
+ 23242 27367
+ 27368 27359
+ 27369 10
= 27366 27370
imp 27371 46
imp 27362 27372
imp 27373 46
imp 27374 46
all 27375
imp 27376 46
imp 27377 46
all 27378
imp 27379 46
imp 27380 46
all 27381
imp 27382 46
imp 27383 46
all 27384
imp 27385 46
= 2780 22511
imp 27387 46
imp 22509 27388
imp 27389 46
imp 27390 46
all 27391
imp 27392 46
imp 27393 46
all 27394
imp 27395 46
imp 27396 46
all 27397
imp 27398 46
imp 27399 46
all 27400
imp 27401 46
imp 27402 46
imp 2776 27403
imp 27386 27404
all 27405
all 27406
all 27407
all 27408
+ 3468 80
+ 27410 3
+ 3451 88
+ 27412 0
= 27411 27413
+ 3419 97
+ 27415 80
+ 27416 7
+ 3434 106
+ 27418 88
+ 27419 10
= 27417 27420
imp 27421 46
imp 27414 27422
imp 27423 46
imp 27424 46
all 27425
imp 27426 46
imp 27427 46
all 27428
imp 27429 46
imp 27430 46
all 27431
imp 27432 46
imp 27433 46
all 27434
imp 27435 46
imp 21983 2783
imp 27437 46
imp 27438 46
all 27439
imp 27440 46
imp 27441 46
all 27442
imp 27443 46
imp 27444 46
all 27445
imp 27446 46
imp 27447 46
all 27448
imp 27449 46
imp 27450 46
imp 2776 27451
imp 27436 27452
all 27453
all 27454
all 27455
all 27456
all 27457
+ 3414 74
+ 27459 80
+ 27460 3
+ 83 3430
+ 27462 88
+ 27463 0
= 27461 27464
+ 3446 93
+ 27466 97
+ 27467 80
+ 27468 7
+ 101 3464
+ 27470 106
+ 27471 88
+ 27472 10
= 27469 27473
imp 27474 46
imp 27465 27475
imp 27476 46
imp 27477 46
all 27478
imp 27479 46
imp 27480 46
all 27481
imp 27482 46
imp 27483 46
all 27484
imp 27485 46
imp 27486 46
all 27487
imp 27488 46
= 2777 21456
imp 27490 2783
imp 27491 46
imp 27492 46
all 27493
imp 27494 46
imp 27495 46
all 27496
imp 27497 46
imp 27498 46
all 27499
imp 27500 46
imp 27501 46
all 27502
imp 27503 46
imp 27504 46
imp 2776 27505
imp 27489 27506
all 27507
all 27508
all 27509
all 27510
all 27511
all 27512
spec 2807 71 25886
spec 27513 73 27514
spec 27458 78 27515
spec 27409 76 27516
spec 27355 3979 27517
spec 27350 3986 27518
spec 27302 3984 27519
spec 27254 8112 27520
+ 40 36
+ 24413 27522
+ 27523 3979
+ 5 20
+ 24417 27525
+ 27526 3981
= 27524 27527
+ 96 27
+ 27529 24423
+ 27530 27522
+ 27531 11
+ 18 77
+ 27533 24429
+ 27534 27525
+ 27535 3986
= 27532 27536
imp 27537 46
imp 27528 27538
imp 27539 46
imp 27540 27231
imp 24379 27541
+ 139 19
+ 27543 3981
+ 131 6
+ 27545 3971
= 27544 27546
+ 97 23906
+ 27548 19
+ 27549 11
+ 106 23912
+ 27551 6
+ 27552 8
= 27550 27553
imp 27554 46
imp 27547 27555
imp 27556 46
imp 27557 27281
imp 23871 27558
all 27559
+ 127 137
+ 27561 24417
+ 27562 4
+ 147 143
+ 27564 24413
+ 27565 3973
= 27563 27566
+ 153 95
+ 156 23904
+ 27568 27569
+ 27570 24417
+ 27571 11
+ 130 83
+ 23399 129
+ 27573 27574
+ 27575 24413
+ 27576 8
= 27572 27577
imp 27578 46
imp 27567 27579
imp 27580 46
imp 27581 27329
imp 23352 27582
all 27583
all 27584
+ 22431 222
= 27586 22436
imp 27587 46
imp 22428 27588
imp 27589 46
imp 27590 46
imp 22421 27591
imp 27592 46
imp 27593 46
all 27594
imp 27595 46
imp 27596 46
all 27597
imp 27598 46
imp 27599 46
all 27600
imp 27601 46
imp 27602 46
all 27603
imp 27604 46
+ 2524 126
+ 147 153
+ 27606 27607
+ 27608 4
* 224 0
+ 1374 27610
+ 127 130
+ 27611 27612
+ 27613 1
= 27609 27614
* 224 3
+ 27616 144
+ 1365 155
+ 27617 27618
+ 27619 27607
+ 27620 11
* 224 7
+ 135 27622
+ 1351 134
+ 27623 27624
+ 27625 27612
+ 27626 8
= 27621 27627
imp 27628 46
imp 27615 27629
imp 27630 46
+ 24274 3
+ 24277 0
= 27632 27633
+ 24282 7
+ 24286 10
= 27635 27636
imp 27637 46
imp 27634 27638
imp 27639 46
imp 27640 46
all 27641
imp 27642 46
imp 27643 46
all 27644
imp 27645 46
imp 27646 46
all 27647
imp 27648 46
imp 27649 46
all 27650
imp 27651 46
imp 27631 27652
imp 27605 27653
all 27654
all 27655
all 27656
all 27657
+ 21914 219
+ 21917 217
= 27659 27660
imp 27661 46
imp 21912 27662
imp 27663 46
imp 27664 46
imp 21907 27665
imp 27666 46
imp 27667 46
all 27668
imp 27669 46
imp 27670 46
all 27671
imp 27672 46
imp 27673 46
all 27674
imp 27675 46
imp 27676 46
all 27677
imp 27678 46
+ 2525 145
+ 27680 4
+ 2517 154
+ 27682 1
= 27681 27683
* 222 10
+ 27685 27622
+ 27686 1366
+ 27687 145
+ 27688 11
* 224 10
* 222 7
+ 27690 27691
+ 27692 1375
+ 27693 154
+ 27694 8
= 27689 27695
imp 27696 46
imp 27684 27697
imp 27698 46
+ 23777 3
+ 23779 0
= 27700 27701
+ 23783 7
+ 23786 10
= 27703 27704
imp 27705 46
imp 27702 27706
imp 27707 46
imp 27708 46
all 27709
imp 27710 46
imp 27711 46
all 27712
imp 27713 46
imp 27714 46
all 27715
imp 27716 46
imp 27717 46
all 27718
imp 27719 46
imp 27699 27720
imp 27679 27721
all 27722
all 27723
all 27724
all 27725
all 27726
+ 21372 332
= 27728 21377
+ 21382 217
+ 21387 334
= 27730 27731
imp 27732 46
imp 27729 27733
imp 27734 46
imp 27735 46
imp 21369 27736
imp 27737 46
imp 27738 46
all 27739
imp 27740 46
imp 27741 46
all 27742
imp 27743 46
imp 27744 46
all 27745
imp 27746 46
imp 27747 46
all 27748
imp 27749 46
* 222 3
+ 2513 27751
+ 152 27622
+ 27752 27753
+ 27754 4
* 219 3
+ 2542 27756
+ 27690 144
+ 27757 27758
+ 27759 1
= 27755 27760
* 219 10
+ 27762 27691
+ 2533 135
+ 27763 27764
+ 27765 27753
+ 27766 11
* 219 7
+ 27685 27768
+ 1356 27616
+ 27769 27770
+ 27771 27758
+ 27772 8
= 27767 27773
imp 27774 46
imp 27761 27775
imp 27776 46
+ 23243 3
+ 23246 0
= 27778 27779
+ 23251 7
+ 23255 10
= 27781 27782
imp 27783 46
imp 27780 27784
imp 27785 46
imp 27786 46
all 27787
imp 27788 46
imp 27789 46
all 27790
imp 27791 46
imp 27792 46
all 27793
imp 27794 46
imp 27795 46
all 27796
imp 27797 46
imp 27777 27798
imp 27750 27799
all 27800
all 27801
all 27802
all 27803
all 27804
all 27805
+ 362 329
+ 378 327
= 27807 27808
+ 397 334
+ 415 332
= 27810 27811
imp 27812 46
imp 27809 27813
imp 27814 46
imp 27815 46
imp 20852 27816
imp 27817 46
imp 27818 46
all 27819
imp 27820 46
imp 27821 46
all 27822
imp 27823 46
imp 27824 46
all 27825
imp 27826 46
imp 27827 46
all 27828
imp 27829 46
* 217 0
+ 27831 27756
+ 27832 27692
+ 27833 4
* 219 0
* 217 3
+ 27835 27836
+ 27837 27686
+ 27838 1
= 27834 27839
* 217 10
+ 27841 27768
* 222 0
+ 27843 27616
+ 27842 27844
+ 27845 27692
+ 27846 11
* 217 7
+ 27762 27848
+ 27610 27751
+ 27849 27850
+ 27851 27686
+ 27852 8
= 27847 27853
imp 27854 46
imp 27840 27855
imp 27856 46
+ 3435 3
+ 3420 0
= 27858 27859
+ 3470 7
+ 3453 10
= 27861 27862
imp 27863 46
imp 27860 27864
imp 27865 46
imp 27866 46
all 27867
imp 27868 46
imp 27869 46
all 27870
imp 27871 46
imp 27872 46
all 27873
imp 27874 46
imp 27875 46
all 27876
imp 27877 46
imp 27857 27878
imp 27830 27879
all 27880
all 27881
all 27882
all 27883
all 27884
all 27885
all 27886
+ 20260 21347
+ 27888 4
+ 20268 21341
+ 27890 1
= 27889 27891
+ 20277 20834
+ 21327 27893
+ 27894 21347
+ 27895 11
* 357 348
+ 27897 20285
+ 21333 27898
+ 27899 21341
+ 27900 8
= 27896 27901
imp 27902 46
imp 27892 27903
imp 27904 46
+ 22532 327
+ 22538 359
= 27906 27907
+ 22547 224
+ 22555 329
= 27909 27910
imp 27911 46
imp 27908 27912
imp 27913 46
imp 27914 46
imp 27905 27915
imp 27916 46
imp 27917 46
all 27918
imp 27919 46
imp 27920 46
all 27921
imp 27922 46
imp 27923 46
all 27924
imp 27925 46
imp 27926 46
all 27927
imp 27928 46
+ 1586 27836
+ 129 27768
+ 27930 27931
+ 27932 4
+ 27831 1578
+ 27762 138
+ 27934 27935
+ 27936 1
= 27933 27937
+ 1560 27848
+ 27835 156
+ 27939 27940
+ 27941 27931
+ 27942 11
+ 27841 1569
+ 146 27756
+ 27944 27945
+ 27946 27935
+ 27947 8
= 27943 27948
imp 27949 46
imp 27938 27950
imp 27951 46
+ 22346 3
+ 22349 0
= 27953 27954
+ 22354 7
+ 22358 10
= 27956 27957
imp 27958 46
imp 27955 27959
imp 27960 46
imp 27961 46
all 27962
imp 27963 46
imp 27964 46
all 27965
imp 27966 46
imp 27967 46
all 27968
imp 27969 46
imp 27970 46
all 27971
imp 27972 46
imp 27952 27973
imp 27929 27974
all 27975
all 27976
all 27977
all 27978
all 27979
all 27980
all 27981
all 27982
+ 3895 20824
+ 27984 4
+ 3887 20818
+ 27986 1
= 27985 27987
* 352 346
+ 27989 20277
+ 20804 27990
+ 27991 20824
+ 27992 11
* 354 346
+ 27994 20266
+ 20810 27995
+ 27996 20818
+ 27997 8
= 27993 27998
imp 27999 46
imp 27988 28000
imp 28001 46
+ 22006 359
+ 22012 357
= 28003 28004
+ 22021 224
+ 22029 222
= 28006 28007
imp 28008 46
imp 28005 28009
imp 28010 46
imp 28011 46
imp 28002 28012
imp 28013 46
imp 28014 46
all 28015
imp 28016 46
imp 28017 46
all 28018
imp 28019 46
imp 28020 46
all 28021
imp 28022 46
imp 28023 46
all 28024
imp 28025 46
+ 1579 131
+ 28027 4
+ 1588 139
+ 28029 1
= 28028 28030
+ 1570 157
+ 28032 131
+ 28033 11
+ 1562 148
+ 28035 139
+ 28036 8
= 28034 28037
imp 28038 46
imp 28031 28039
imp 28040 46
+ 21835 3
+ 21837 0
= 28042 28043
+ 21841 7
+ 21844 10
= 28045 28046
imp 28047 46
imp 28044 28048
imp 28049 46
imp 28050 46
all 28051
imp 28052 46
imp 28053 46
all 28054
imp 28055 46
imp 28056 46
all 28057
imp 28058 46
imp 28059 46
all 28060
imp 28061 46
imp 28041 28062
imp 28026 28063
all 28064
all 28065
all 28066
all 28067
all 28068
all 28069
all 28070
all 28071
all 28072
+ 24226 20268
+ 28074 4
+ 24223 20260
+ 28076 1
= 28075 28077
+ 3903 27989
+ 20245 28079
+ 28080 20268
+ 28081 11
* 352 343
+ 28083 3885
+ 20251 28084
+ 28085 20260
+ 28086 8
= 28082 28087
imp 28088 46
imp 28078 28089
imp 28090 46
+ 21481 219
+ 21488 354
= 28092 28093
+ 21498 224
+ 21507 222
= 28095 28096
imp 28097 46
imp 28094 28098
imp 28099 46
imp 28100 46
imp 28091 28101
imp 28102 46
imp 28103 46
all 28104
imp 28105 46
imp 28106 46
all 28107
imp 28108 46
imp 28109 46
all 28110
imp 28111 46
imp 28112 46
all 28113
imp 28114 46
+ 1565 127
+ 28116 131
+ 28117 4
+ 134 1558
+ 28119 139
+ 28120 1
= 28118 28121
+ 1583 153
+ 28123 157
+ 28124 131
+ 28125 11
+ 143 1575
+ 28127 148
+ 28128 139
+ 28129 8
= 28126 28130
imp 28131 46
imp 28122 28132
imp 28133 46
+ 21286 3
+ 21289 0
= 28135 28136
+ 21294 7
+ 21298 10
= 28138 28139
imp 28140 46
imp 28137 28141
imp 28142 46
imp 28143 46
all 28144
imp 28145 46
imp 28146 46
all 28147
imp 28148 46
imp 28149 46
all 28150
imp 28151 46
imp 28152 46
all 28153
imp 28154 46
imp 28134 28155
imp 28115 28156
all 28157
all 28158
all 28159
all 28160
all 28161
all 28162
all 28163
all 28164
all 28165
all 28166
+ 715 219
+ 731 217
= 28168 28169
+ 750 224
+ 768 222
= 28171 28172
imp 28173 46
imp 28170 28174
imp 28175 46
imp 28176 46
imp 3920 28177
imp 28178 46
imp 28179 46
all 28180
imp 28181 46
imp 28182 46
all 28183
imp 28184 46
imp 28185 46
all 28186
imp 28187 46
imp 28188 46
all 28189
imp 28190 46
+ 20759 3
+ 20763 0
= 28192 28193
+ 20769 7
+ 20774 10
= 28195 28196
imp 28197 46
imp 28194 28198
imp 28199 46
imp 28200 46
all 28201
imp 28202 46
imp 28203 46
all 28204
imp 28205 46
imp 28206 46
all 28207
imp 28208 46
imp 28209 46
all 28210
imp 28211 46
imp 2685 28212
imp 28191 28213
all 28214
all 28215
all 28216
all 28217
all 28218
all 28219
all 28220
all 28221
all 28222
all 28223
all 28224
* 334 343
* 343 334
+ 28226 28227
+ 23194 28228
+ 28229 4
+ 3883 2626
+ 23191 28231
+ 28232 1
= 28230 28233
* 341 334
+ 3862 28235
* 334 341
+ 23733 28237
+ 28236 28238
+ 28239 28228
+ 28240 11
* 607 334
+ 3891 28242
* 334 607
+ 28244 3890
+ 28243 28245
+ 28246 28231
+ 28247 8
= 28241 28248
imp 28249 46
imp 28234 28250
imp 28251 46
+ 20386 219
+ 20394 217
= 28253 28254
+ 20405 224
+ 20415 222
= 28256 28257
imp 28258 46
imp 28255 28259
imp 28260 46
imp 28261 46
imp 28252 28262
imp 28263 46
imp 28264 46
all 28265
imp 28266 46
imp 28267 46
all 28268
imp 28269 46
imp 28270 46
all 28271
imp 28272 46
imp 28273 46
all 28274
imp 28275 46
+ 2689 19632
+ 19060 28277
+ 28278 3
+ 19628 2698
+ 19066 28280
+ 28281 0
= 28279 28282
+ 19642 2707
+ 19054 28284
+ 28285 28277
+ 28286 7
+ 2715 19637
+ 19049 28288
+ 28289 28280
+ 28290 10
= 28287 28291
imp 28292 46
imp 28283 28293
imp 28294 46
imp 28295 46
all 28296
imp 28297 46
imp 28298 46
all 28299
imp 28300 46
imp 28301 46
all 28302
imp 28303 46
imp 28304 46
all 28305
imp 28306 46
imp 2685 28307
imp 28276 28308
all 28309
all 28310
all 28311
all 28312
all 28313
all 28314
all 28315
all 28316
all 28317
all 28318
all 28319
all 28320
+ 22807 2619
+ 28322 4
+ 22803 2627
+ 28324 1
= 28323 28325
* 609 332
+ 28327 28242
* 332 609
+ 28329 28244
+ 28328 28330
+ 28331 2619
+ 28332 11
* 607 332
* 609 334
+ 28334 28335
* 334 609
* 332 607
+ 28337 28338
+ 28336 28339
+ 28340 2627
+ 28341 8
= 28333 28342
imp 28343 46
imp 28326 28344
imp 28345 46
+ 19796 219
+ 19805 217
= 28347 28348
+ 19817 224
+ 19828 222
= 28350 28351
imp 28352 46
imp 28349 28353
imp 28354 46
imp 28355 46
imp 28346 28356
imp 28357 46
imp 28358 46
all 28359
imp 28360 46
imp 28361 46
all 28362
imp 28363 46
imp 28364 46
all 28365
imp 28366 46
imp 28367 46
all 28368
imp 28369 46
+ 3810 2691
+ 28371 3
+ 3819 2699
+ 28373 0
= 28372 28374
+ 3801 2708
+ 28376 2691
+ 28377 7
+ 3793 2717
+ 28379 2699
+ 28380 10
= 28378 28381
imp 28382 46
imp 28375 28383
imp 28384 46
imp 28385 46
all 28386
imp 28387 46
imp 28388 46
all 28389
imp 28390 46
imp 28391 46
all 28392
imp 28393 46
imp 28394 46
all 28395
imp 28396 46
imp 2685 28397
imp 28370 28398
all 28399
all 28400
all 28401
all 28402
all 28403
all 28404
all 28405
all 28406
all 28407
all 28408
all 28409
all 28410
all 28411
+ 21780 2615
+ 28413 2619
+ 28414 4
* 329 602
* 602 329
+ 28416 28417
+ 28418 2627
+ 28419 1
= 28415 28420
* 602 332
+ 28422 2632
* 332 602
+ 28424 2635
+ 28423 28425
+ 28426 2619
+ 28427 11
* 602 334
+ 2640 28429
* 334 602
+ 28431 2644
+ 28430 28432
+ 28433 2627
+ 28434 8
= 28428 28435
imp 28436 46
imp 28421 28437
imp 28438 46
+ 19224 219
+ 19232 217
= 28440 28441
+ 19243 224
+ 19253 222
= 28443 28444
imp 28445 46
imp 28442 28446
imp 28447 46
imp 28448 46
imp 28439 28449
imp 28450 46
imp 28451 46
all 28452
imp 28453 46
imp 28454 46
all 28455
imp 28456 46
imp 28457 46
all 28458
imp 28459 46
imp 28460 46
all 28461
imp 28462 46
+ 3796 2687
+ 28464 2691
+ 28465 3
+ 2694 3789
+ 28467 2699
+ 28468 0
= 28466 28469
+ 3814 2704
+ 28471 2708
+ 28472 2691
+ 28473 7
+ 2712 3806
+ 28475 2717
+ 28476 2699
+ 28477 10
= 28474 28478
imp 28479 46
imp 28470 28480
imp 28481 46
imp 28482 46
all 28483
imp 28484 46
imp 28485 46
all 28486
imp 28487 46
imp 28488 46
all 28489
imp 28490 46
imp 28491 46
all 28492
imp 28493 46
imp 2685 28494
imp 28463 28495
all 28496
all 28497
all 28498
all 28499
all 28500
all 28501
all 28502
all 28503
all 28504
all 28505
all 28506
all 28507
all 28508
all 28509
spec 2753 71 25886
spec 28510 73 28511
spec 28412 78 28512
spec 28321 76 28513
spec 28225 0 28514
spec 28167 3 28515
spec 28073 10 28516
spec 27983 7 28517
spec 27887 1 28518
spec 27806 4 28519
spec 27727 8 28520
spec 27658 11 28521
spec 2741 3979 28522
spec 27585 3986 28523
spec 27560 3984 28524
spec 27542 8112 28525
mp 601 28526 3690
mp 8118 28527 3690
mp 27196 27521 28528
mp 27175 28529 3690
mp 3519 3690 28530
+ 708 16600
+ 28532 15
+ 724 16604
+ 28534 24
= 28533 28535
+ 742 16610
+ 28537 15
+ 760 16615
+ 28539 15
= 28538 28540
imp 28541 46
imp 28536 28542
imp 28543 46
imp 28544 46
all 28545
imp 28546 46
imp 28547 46
all 28548
imp 28549 46
imp 28550 46
all 28551
imp 28552 46
imp 28553 46
all 28554
imp 28555 46
imp 28556 46
all 28557
imp 28558 46
imp 28559 46
all 28560
imp 28561 46
imp 28562 46
all 28563
imp 28564 46
imp 28565 46
all 28566
imp 28567 46
+ 15677 232
+ 15214 28569
+ 24487 28570
+ 28571 15
+ 15673 248
+ 15219 28573
+ 24491 28574
+ 28575 24
= 28572 28576
+ 15687 263
+ 28578 15209
+ 28579 28569
+ 24497 28580
+ 28581 15
+ 15682 281
+ 28583 15205
+ 28584 28573
+ 24502 28585
+ 28586 15
= 28582 28587
imp 28588 46
imp 28577 28589
imp 28590 46
imp 28591 46
all 28592
imp 28593 46
imp 28594 46
all 28595
imp 28596 46
imp 28597 46
all 28598
imp 28599 46
imp 28600 46
all 28601
imp 28602 46
imp 28603 46
all 28604
imp 28605 46
imp 28606 46
all 28607
imp 28608 46
imp 28609 46
all 28610
imp 28611 46
imp 28612 46
all 28613
imp 28614 46
imp 27231 24532
imp 28615 28616
+ 14768 233
+ 23968 28618
+ 28619 15
+ 14773 249
+ 23971 28621
+ 28622 24
= 28620 28623
+ 264 14763
+ 28625 233
+ 23976 28626
+ 28627 15
+ 282 14759
+ 28629 249
+ 23980 28630
+ 28631 15
= 28628 28632
imp 28633 46
imp 28624 28634
imp 28635 46
imp 28636 46
all 28637
imp 28638 46
imp 28639 46
all 28640
imp 28641 46
imp 28642 46
all 28643
imp 28644 46
imp 28645 46
all 28646
imp 28647 46
imp 28648 46
all 28649
imp 28650 46
imp 28651 46
all 28652
imp 28653 46
imp 28654 46
all 28655
imp 28656 46
imp 28657 46
all 28658
imp 28659 46
imp 27281 24010
imp 28660 28661
all 28662
+ 13883 229
+ 28664 233
+ 23458 28665
+ 28666 15
+ 13878 245
+ 28668 249
+ 23462 28669
+ 28670 24
= 28667 28671
+ 13869 266
+ 264 28673
+ 28674 233
+ 23468 28675
+ 28676 15
+ 13873 284
+ 282 28678
+ 28679 249
+ 23473 28680
+ 28681 15
= 28677 28682
imp 28683 46
imp 28672 28684
imp 28685 46
imp 28686 46
all 28687
imp 28688 46
imp 28689 46
all 28690
imp 28691 46
imp 28692 46
all 28693
imp 28694 46
imp 28695 46
all 28696
imp 28697 46
imp 28698 46
all 28699
imp 28700 46
imp 28701 46
all 28702
imp 28703 46
imp 28704 46
all 28705
imp 28706 46
imp 28707 46
all 28708
imp 28709 46
imp 27329 23503
imp 28710 28711
all 28712
all 28713
+ 22938 234
+ 28715 15
+ 22943 250
+ 28717 24
= 28716 28718
+ 22950 269
+ 28720 15
+ 22956 287
+ 28722 15
= 28721 28723
imp 28724 46
imp 28719 28725
imp 28726 46
imp 28727 46
all 28728
imp 28729 46
imp 28730 46
all 28731
imp 28732 46
imp 28733 46
all 28734
imp 28735 46
imp 28736 46
all 28737
imp 28738 46
imp 28739 46
all 28740
imp 28741 46
imp 28742 46
all 28743
imp 28744 46
imp 28745 46
all 28746
imp 28747 46
imp 28748 46
all 28749
imp 28750 46
imp 2736 22986
imp 28751 28752
all 28753
all 28754
all 28755
+ 22009 225
+ 21493 28757
+ 28758 234
+ 28759 15
+ 22003 241
+ 21502 28761
+ 28762 250
+ 28763 24
= 28760 28764
+ 22024 255
+ 28766 21485
+ 28767 28757
+ 28768 269
+ 28769 15
+ 22016 273
+ 28771 21478
+ 28772 28761
+ 28773 287
+ 28774 15
= 28770 28775
imp 28776 46
imp 28765 28777
imp 28778 46
imp 28779 46
all 28780
imp 28781 46
imp 28782 46
all 28783
imp 28784 46
imp 28785 46
all 28786
imp 28787 46
imp 28788 46
all 28789
imp 28790 46
imp 28791 46
all 28792
imp 28793 46
imp 28794 46
all 28795
imp 28796 46
imp 28797 46
all 28798
imp 28799 46
imp 28800 46
all 28801
imp 28802 46
+ 28758 22532
+ 28804 15
+ 28762 22538
+ 28806 24
= 28805 28807
+ 28768 22547
+ 28809 15
+ 28773 22555
+ 28811 15
= 28810 28812
imp 28813 46
imp 28808 28814
imp 28815 46
imp 28816 46
all 28817
imp 28818 46
imp 28819 46
all 28820
imp 28821 46
imp 28822 46
all 28823
imp 28824 46
imp 28825 46
all 28826
imp 28827 46
imp 28828 46
all 28829
imp 28830 46
imp 28831 46
all 28832
imp 28833 46
imp 28834 46
all 28835
imp 28836 46
imp 28837 46
all 28838
imp 28839 46
imp 27652 28840
imp 28803 28841
all 28842
all 28843
all 28844
all 28845
+ 20939 226
+ 28847 234
+ 28848 15
+ 20945 242
+ 28850 250
+ 28851 24
= 28849 28852
+ 256 20933
+ 28854 226
+ 28855 269
+ 28856 15
+ 274 20928
+ 28858 242
+ 28859 287
+ 28860 15
= 28857 28861
imp 28862 46
imp 28853 28863
imp 28864 46
imp 28865 46
all 28866
imp 28867 46
imp 28868 46
all 28869
imp 28870 46
imp 28871 46
all 28872
imp 28873 46
imp 28874 46
all 28875
imp 28876 46
imp 28877 46
all 28878
imp 28879 46
imp 28880 46
all 28881
imp 28882 46
imp 28883 46
all 28884
imp 28885 46
imp 28886 46
all 28887
imp 28888 46
+ 28847 22006
+ 28890 15
+ 28850 22012
+ 28892 24
= 28891 28893
+ 28855 22021
+ 28895 15
+ 28859 22029
+ 28897 15
= 28896 28898
imp 28899 46
imp 28894 28900
imp 28901 46
imp 28902 46
all 28903
imp 28904 46
imp 28905 46
all 28906
imp 28907 46
imp 28908 46
all 28909
imp 28910 46
imp 28911 46
all 28912
imp 28913 46
imp 28914 46
all 28915
imp 28916 46
imp 28917 46
all 28918
imp 28919 46
imp 28920 46
all 28921
imp 28922 46
imp 28923 46
all 28924
imp 28925 46
imp 27720 28926
imp 28889 28927
all 28928
all 28929
all 28930
all 28931
all 28932
+ 19820 220
+ 28934 226
+ 28935 234
+ 28936 15
+ 19809 238
+ 28938 242
+ 28939 250
+ 28940 24
= 28937 28941
+ 19790 258
+ 256 28943
+ 28944 226
+ 28945 269
+ 28946 15
+ 19799 276
+ 274 28948
+ 28949 242
+ 28950 287
+ 28951 15
= 28947 28952
imp 28953 46
imp 28942 28954
imp 28955 46
imp 28956 46
all 28957
imp 28958 46
imp 28959 46
all 28960
imp 28961 46
imp 28962 46
all 28963
imp 28964 46
imp 28965 46
all 28966
imp 28967 46
imp 28968 46
all 28969
imp 28970 46
imp 28971 46
all 28972
imp 28973 46
imp 28974 46
all 28975
imp 28976 46
imp 28977 46
all 28978
imp 28979 46
+ 28935 21481
+ 28981 15
+ 28939 21488
+ 28983 24
= 28982 28984
+ 28945 21498
+ 28986 15
+ 28950 21507
+ 28988 15
= 28987 28989
imp 28990 46
imp 28985 28991
imp 28992 46
imp 28993 46
all 28994
imp 28995 46
imp 28996 46
all 28997
imp 28998 46
imp 28999 46
all 29000
imp 29001 46
imp 29002 46
all 29003
imp 29004 46
imp 29005 46
all 29006
imp 29007 46
imp 29008 46
all 29009
imp 29010 46
imp 29011 46
all 29012
imp 29013 46
imp 29014 46
all 29015
imp 29016 46
imp 27798 29017
imp 28980 29018
all 29019
all 29020
all 29021
all 29022
all 29023
all 29024
+ 227 715
+ 29026 15
+ 243 731
+ 29028 24
= 29027 29029
+ 261 750
+ 29031 15
+ 279 768
+ 29033 15
= 29032 29034
imp 29035 46
imp 29030 29036
imp 29037 46
imp 29038 46
all 29039
imp 29040 46
imp 29041 46
all 29042
imp 29043 46
imp 29044 46
all 29045
imp 29046 46
imp 29047 46
all 29048
imp 29049 46
imp 29050 46
all 29051
imp 29052 46
imp 29053 46
all 29054
imp 29055 46
imp 29056 46
all 29057
imp 29058 46
imp 29059 46
all 29060
imp 29061 46
imp 27878 29062
imp 317 29063
all 29064
all 29065
all 29066
all 29067
all 29068
all 29069
all 29070
+ 1599 3464
+ 21292 29072
+ 29073 3
+ 3446 1608
+ 21296 29075
+ 29076 0
= 29074 29077
+ 3414 1617
+ 21288 29079
+ 29080 29072
+ 29081 7
+ 1625 3430
+ 21285 29083
+ 29084 29075
+ 29085 10
= 29082 29086
imp 29087 46
imp 29078 29088
imp 29089 46
imp 29090 46
all 29091
imp 29092 46
imp 29093 46
all 29094
imp 29095 46
imp 29096 46
all 29097
imp 29098 46
imp 29099 46
all 29100
imp 29101 46
+ 227 20386
+ 29103 15
+ 243 20394
+ 29105 24
= 29104 29106
+ 261 20405
+ 29108 15
+ 279 20415
+ 29110 15
= 29109 29111
imp 29112 46
imp 29107 29113
imp 29114 46
imp 29115 46
all 29116
imp 29117 46
imp 29118 46
all 29119
imp 29120 46
imp 29121 46
all 29122
imp 29123 46
imp 29124 46
all 29125
imp 29126 46
imp 29127 46
all 29128
imp 29129 46
imp 29130 46
all 29131
imp 29132 46
imp 29133 46
all 29134
imp 29135 46
imp 29136 46
all 29137
imp 29138 46
imp 29102 29139
imp 317 29140
all 29141
all 29142
all 29143
all 29144
all 29145
all 29146
all 29147
all 29148
+ 20767 1601
+ 29150 3
+ 20772 1609
+ 29152 0
= 29151 29153
+ 20762 1618
+ 29155 1601
+ 29156 7
+ 20758 1627
+ 29158 1609
+ 29159 10
= 29157 29160
imp 29161 46
imp 29154 29162
imp 29163 46
imp 29164 46
all 29165
imp 29166 46
imp 29167 46
all 29168
imp 29169 46
imp 29170 46
all 29171
imp 29172 46
imp 29173 46
all 29174
imp 29175 46
+ 227 19796
+ 29177 15
+ 243 19805
+ 29179 24
= 29178 29180
+ 261 19817
+ 29182 15
+ 279 19828
+ 29184 15
= 29183 29185
imp 29186 46
imp 29181 29187
imp 29188 46
imp 29189 46
all 29190
imp 29191 46
imp 29192 46
all 29193
imp 29194 46
imp 29195 46
all 29196
imp 29197 46
imp 29198 46
all 29199
imp 29200 46
imp 29201 46
all 29202
imp 29203 46
imp 29204 46
all 29205
imp 29206 46
imp 29207 46
all 29208
imp 29209 46
imp 29210 46
all 29211
imp 29212 46
imp 29176 29213
imp 317 29214
all 29215
all 29216
all 29217
all 29218
all 29219
all 29220
all 29221
all 29222
all 29223
+ 19642 1597
+ 29225 1601
+ 29226 3
+ 1604 19637
+ 29228 1609
+ 29229 0
= 29227 29230
+ 19628 1614
+ 29232 1618
+ 29233 1601
+ 29234 7
+ 1622 19632
+ 29236 1627
+ 29237 1609
+ 29238 10
= 29235 29239
imp 29240 46
imp 29231 29241
imp 29242 46
imp 29243 46
all 29244
imp 29245 46
imp 29246 46
all 29247
imp 29248 46
imp 29249 46
all 29250
imp 29251 46
imp 29252 46
all 29253
imp 29254 46
+ 227 19224
+ 29256 15
+ 243 19232
+ 29258 24
= 29257 29259
+ 261 19243
+ 29261 15
+ 279 19253
+ 29263 15
= 29262 29264
imp 29265 46
imp 29260 29266
imp 29267 46
imp 29268 46
all 29269
imp 29270 46
imp 29271 46
all 29272
imp 29273 46
imp 29274 46
all 29275
imp 29276 46
imp 29277 46
all 29278
imp 29279 46
imp 29280 46
all 29281
imp 29282 46
imp 29283 46
all 29284
imp 29285 46
imp 29286 46
all 29287
imp 29288 46
imp 29289 46
all 29290
imp 29291 46
imp 29255 29292
imp 317 29293
all 29294
all 29295
all 29296
all 29297
all 29298
all 29299
all 29300
all 29301
all 29302
all 29303
mp 3303 3690 3690
spec 3219 71 29305
spec 29304 73 29306
spec 29224 78 29307
spec 29149 76 29308
spec 29071 352 29309
spec 29025 354 29310
spec 28933 357 29311
spec 28846 359 29312
spec 28756 3979 29313
spec 28714 3986 29314
spec 28663 3984 29315
spec 28617 8112 29316
* 0 4658
* 3 4496
+ 29318 29319
* 7 4334
* 10 3855
+ 29321 29322
+ 29320 29323
+ 29324 16600
+ 29325 15
* 3 4658
* 0 4496
+ 29327 29328
* 10 4334
* 7 3855
+ 29330 29331
+ 29329 29332
+ 29333 16604
+ 29334 24
= 29326 29335
* 0 4334
* 3 3855
+ 29337 29338
* 10 4658
* 7 4496
+ 29340 29341
+ 29339 29342
+ 29343 29323
+ 29344 16610
+ 29345 15
* 3 4334
* 0 3855
+ 29347 29348
* 7 4658
* 10 4496
+ 29350 29351
+ 29349 29352
+ 29353 29332
+ 29354 16615
+ 29355 15
= 29346 29356
imp 29357 46
imp 29336 29358
imp 29359 46
imp 29360 46
all 29361
imp 29362 46
imp 29363 46
all 29364
imp 29365 46
imp 29366 46
all 29367
imp 29368 46
imp 29369 46
all 29370
imp 29371 46
imp 29372 46
all 29373
imp 29374 46
imp 29375 46
all 29376
imp 29377 46
imp 29378 46
all 29379
imp 29380 46
imp 29381 46
all 29382
imp 29383 46
* 0 4820
+ 29385 29327
+ 29341 29330
+ 29386 29387
+ 29388 28570
+ 29389 15
* 3 4820
+ 29391 29318
+ 29351 29321
+ 29392 29393
+ 29394 28574
+ 29395 24
= 29390 29396
+ 29328 29347
* 10 4820
+ 29399 29350
+ 29398 29400
+ 29401 29387
+ 29402 28580
+ 29403 15
+ 29319 29337
* 7 4820
+ 29406 29340
+ 29405 29407
+ 29408 29393
+ 29409 28585
+ 29410 15
= 29404 29411
imp 29412 46
imp 29397 29413
imp 29414 46
imp 29415 46
all 29416
imp 29417 46
imp 29418 46
all 29419
imp 29420 46
imp 29421 46
all 29422
imp 29423 46
imp 29424 46
all 29425
imp 29426 46
imp 29427 46
all 29428
imp 29429 46
imp 29430 46
all 29431
imp 29432 46
imp 29433 46
all 29434
imp 29435 46
imp 29436 46
all 29437
imp 29438 46
+ 20209 3866
= 29440 25955
imp 29441 46
imp 25953 29442
imp 29443 46
imp 29444 46
all 29445
imp 29446 46
imp 29447 46
all 29448
imp 29449 46
imp 29450 46
all 29451
imp 29452 46
imp 29453 46
all 29454
imp 29455 46
imp 29456 28615
imp 29439 29457
* 0 4982
+ 29459 29391
+ 29460 29352
+ 29461 28618
+ 29462 15
* 3 4982
+ 29464 29385
+ 29465 29342
+ 29466 28621
+ 29467 24
= 29463 29468
* 10 4982
+ 29470 29406
+ 29320 29471
+ 29472 29352
+ 29473 28626
+ 29474 15
* 7 4982
+ 29476 29399
+ 29329 29477
+ 29478 29342
+ 29479 28630
+ 29480 15
= 29475 29481
imp 29482 46
imp 29469 29483
imp 29484 46
imp 29485 46
all 29486
imp 29487 46
imp 29488 46
all 29489
imp 29490 46
imp 29491 46
all 29492
imp 29493 46
imp 29494 46
all 29495
imp 29496 46
imp 29497 46
all 29498
imp 29499 46
imp 29500 46
all 29501
imp 29502 46
imp 29503 46
all 29504
imp 29505 46
imp 29506 46
all 29507
imp 29508 46
+ 19640 3876
+ 19645 3846
= 29510 29511
imp 29512 46
imp 25997 29513
imp 29514 46
imp 29515 46
all 29516
imp 29517 46
imp 29518 46
all 29519
imp 29520 46
imp 29521 46
all 29522
imp 29523 46
imp 29524 46
all 29525
imp 29526 46
imp 29527 28660
imp 29509 29528
all 29529
* 0 5144
+ 29531 29464
+ 29532 29407
+ 29533 28665
+ 29534 15
* 3 5144
+ 29536 29459
+ 29537 29400
+ 29538 28669
+ 29539 24
= 29535 29540
* 10 5144
+ 29542 29476
+ 29386 29543
+ 29544 29407
+ 29545 28675
+ 29546 15
* 7 5144
+ 29548 29470
+ 29392 29549
+ 29550 29400
+ 29551 28680
+ 29552 15
= 29547 29553
imp 29554 46
imp 29541 29555
imp 29556 46
imp 29557 46
all 29558
imp 29559 46
imp 29560 46
all 29561
imp 29562 46
imp 29563 46
all 29564
imp 29565 46
imp 29566 46
all 29567
imp 29568 46
imp 29569 46
all 29570
imp 29571 46
imp 29572 46
all 29573
imp 29574 46
imp 29575 46
all 29576
imp 29577 46
imp 29578 46
all 29579
imp 29580 46
+ 19050 4334
= 29582 26038
+ 19062 3846
+ 19068 3855
= 29584 29585
imp 29586 46
imp 29583 29587
imp 29588 46
imp 29589 46
all 29590
imp 29591 46
imp 29592 46
all 29593
imp 29594 46
imp 29595 46
all 29596
imp 29597 46
imp 29598 46
all 29599
imp 29600 46
imp 29601 28710
imp 29581 29602
all 29603
all 29604
* 0 5306
+ 29606 29536
+ 29607 29477
+ 29608 234
+ 29609 15
* 3 5306
+ 29611 29531
+ 29612 29471
+ 29613 250
+ 29614 24
= 29610 29615
* 10 5306
+ 29617 29548
+ 29460 29618
+ 29619 29477
+ 29620 269
+ 29621 15
* 7 5306
+ 29623 29542
+ 29465 29624
+ 29625 29471
+ 29626 287
+ 29627 15
= 29622 29628
imp 29629 46
imp 29616 29630
imp 29631 46
imp 29632 46
all 29633
imp 29634 46
imp 29635 46
all 29636
imp 29637 46
imp 29638 46
all 29639
imp 29640 46
imp 29641 46
all 29642
imp 29643 46
imp 29644 46
all 29645
imp 29646 46
imp 29647 46
all 29648
imp 29649 46
imp 29650 46
all 29651
imp 29652 46
imp 29653 46
all 29654
imp 29655 46
+ 3794 4496
+ 3802 4658
= 29657 29658
+ 3812 3855
+ 3821 4334
= 29660 29661
imp 29662 46
imp 29659 29663
imp 29664 46
imp 29665 46
all 29666
imp 29667 46
imp 29668 46
all 29669
imp 29670 46
imp 29671 46
all 29672
imp 29673 46
imp 29674 46
all 29675
imp 29676 46
imp 29677 28751
imp 29656 29678
all 29679
all 29680
all 29681
* 0 5468
+ 29683 29611
+ 29548 225
+ 29684 29685
+ 29686 234
+ 29687 15
* 3 5468
+ 29689 29606
+ 29542 241
+ 29690 29691
+ 29692 250
+ 29693 24
= 29688 29694
+ 29531 255
* 10 5468
+ 29697 29623
+ 29696 29698
+ 29699 29685
+ 29700 269
+ 29701 15
+ 29536 273
* 7 5468
+ 29704 29617
+ 29703 29705
+ 29706 29691
+ 29707 287
+ 29708 15
= 29702 29709
imp 29710 46
imp 29695 29711
imp 29712 46
imp 29713 46
all 29714
imp 29715 46
imp 29716 46
all 29717
imp 29718 46
imp 29719 46
all 29720
imp 29721 46
imp 29722 46
all 29723
imp 29724 46
imp 29725 46
all 29726
imp 29727 46
imp 29728 46
all 29729
imp 29730 46
imp 29731 46
all 29732
imp 29733 46
imp 29734 46
all 29735
imp 29736 46
+ 24178 4658
+ 24180 4820
= 29738 29739
+ 24184 76
+ 24187 4496
= 29741 29742
imp 29743 46
imp 29740 29744
imp 29745 46
imp 29746 46
all 29747
imp 29748 46
imp 29749 46
all 29750
imp 29751 46
imp 29752 46
all 29753
imp 29754 46
imp 29755 46
all 29756
imp 29757 46
+ 22531 234
+ 29759 15
+ 22537 250
+ 29761 24
= 29760 29762
+ 22545 269
+ 29764 15
+ 22553 287
+ 29766 15
= 29765 29767
imp 29768 46
imp 29763 29769
imp 29770 46
imp 29771 46
all 29772
imp 29773 46
imp 29774 46
all 29775
imp 29776 46
imp 29777 46
all 29778
imp 29779 46
imp 29780 46
all 29781
imp 29782 46
imp 29783 46
all 29784
imp 29785 46
imp 29786 46
all 29787
imp 29788 46
imp 29789 46
all 29790
imp 29791 46
imp 29792 46
all 29793
imp 29794 46
imp 29758 29795
imp 29737 29796
all 29797
all 29798
all 29799
all 29800
* 0 5630
+ 29802 29689
+ 29803 226
+ 29804 234
+ 29805 15
* 3 5630
+ 29807 29683
+ 29808 242
+ 29809 250
+ 29810 24
= 29806 29811
* 10 5630
+ 29813 29704
+ 256 29814
+ 29815 226
+ 29816 269
+ 29817 15
* 7 5630
+ 29819 29697
+ 274 29820
+ 29821 242
+ 29822 287
+ 29823 15
= 29818 29824
imp 29825 46
imp 29812 29826
imp 29827 46
imp 29828 46
all 29829
imp 29830 46
imp 29831 46
all 29832
imp 29833 46
imp 29834 46
all 29835
imp 29836 46
imp 29837 46
all 29838
imp 29839 46
imp 29840 46
all 29841
imp 29842 46
imp 29843 46
all 29844
imp 29845 46
imp 29846 46
all 29847
imp 29848 46
imp 29849 46
all 29850
imp 29851 46
+ 23683 4820
+ 23685 4982
= 29853 29854
+ 23689 76
+ 23692 78
= 29856 29857
imp 29858 46
imp 29855 29859
imp 29860 46
imp 29861 46
all 29862
imp 29863 46
imp 29864 46
all 29865
imp 29866 46
imp 29867 46
all 29868
imp 29869 46
imp 29870 46
all 29871
imp 29872 46
+ 22005 234
+ 29874 15
+ 22011 250
+ 29876 24
= 29875 29877
+ 22019 269
+ 29879 15
+ 22027 287
+ 29881 15
= 29880 29882
imp 29883 46
imp 29878 29884
imp 29885 46
imp 29886 46
all 29887
imp 29888 46
imp 29889 46
all 29890
imp 29891 46
imp 29892 46
all 29893
imp 29894 46
imp 29895 46
all 29896
imp 29897 46
imp 29898 46
all 29899
imp 29900 46
imp 29901 46
all 29902
imp 29903 46
imp 29904 46
all 29905
imp 29906 46
imp 29907 46
all 29908
imp 29909 46
imp 29873 29910
imp 29852 29911
all 29912
all 29913
all 29914
all 29915
all 29916
* 0 5792
+ 29918 220
+ 29919 226
+ 29920 234
+ 29921 15
* 3 5792
+ 29923 238
+ 29924 242
+ 29925 250
+ 29926 24
= 29922 29927
* 10 5792
+ 29929 258
+ 256 29930
+ 29931 226
+ 29932 269
+ 29933 15
* 7 5792
+ 29935 276
+ 274 29936
+ 29937 242
+ 29938 287
+ 29939 15
= 29934 29940
imp 29941 46
imp 29928 29942
imp 29943 46
imp 29944 46
all 29945
imp 29946 46
imp 29947 46
all 29948
imp 29949 46
imp 29950 46
all 29951
imp 29952 46
imp 29953 46
all 29954
imp 29955 46
imp 29956 46
all 29957
imp 29958 46
imp 29959 46
all 29960
imp 29961 46
imp 29962 46
all 29963
imp 29964 46
imp 29965 46
all 29966
imp 29967 46
+ 23144 73
+ 23146 5144
= 29969 29970
+ 23150 76
+ 23153 78
= 29972 29973
imp 29974 46
imp 29971 29975
imp 29976 46
imp 29977 46
all 29978
imp 29979 46
imp 29980 46
all 29981
imp 29982 46
imp 29983 46
all 29984
imp 29985 46
imp 29986 46
all 29987
imp 29988 46
+ 21479 234
+ 29990 15
+ 21486 250
+ 29992 24
= 29991 29993
+ 21495 269
+ 29995 15
+ 21504 287
+ 29997 15
= 29996 29998
imp 29999 46
imp 29994 30000
imp 30001 46
imp 30002 46
all 30003
imp 30004 46
imp 30005 46
all 30006
imp 30007 46
imp 30008 46
all 30009
imp 30010 46
imp 30011 46
all 30012
imp 30013 46
imp 30014 46
all 30015
imp 30016 46
imp 30017 46
all 30018
imp 30019 46
imp 30020 46
all 30021
imp 30022 46
imp 30023 46
all 30024
imp 30025 46
imp 29989 30026
imp 29968 30027
all 30028
all 30029
all 30030
all 30031
all 30032
all 30033
+ 22756 73
+ 22758 71
= 30035 30036
+ 22762 76
+ 22765 78
= 30038 30039
imp 30040 46
imp 30037 30041
imp 30042 46
imp 30043 46
all 30044
imp 30045 46
imp 30046 46
all 30047
imp 30048 46
imp 30049 46
all 30050
imp 30051 46
imp 30052 46
all 30053
imp 30054 46
+ 20929 234
+ 30056 15
+ 20934 250
+ 30058 24
= 30057 30059
+ 20941 269
+ 30061 15
+ 20947 287
+ 30063 15
= 30062 30064
imp 30065 46
imp 30060 30066
imp 30067 46
imp 30068 46
all 30069
imp 30070 46
imp 30071 46
all 30072
imp 30073 46
imp 30074 46
all 30075
imp 30076 46
imp 30077 46
all 30078
imp 30079 46
imp 30080 46
all 30081
imp 30082 46
imp 30083 46
all 30084
imp 30085 46
imp 30086 46
all 30087
imp 30088 46
imp 30089 46
all 30090
imp 30091 46
imp 30055 30092
imp 317 30093
all 30094
all 30095
all 30096
all 30097
all 30098
all 30099
all 30100
+ 1599 17229
+ 21171 30102
+ 30103 73
+ 17224 1608
+ 21176 30105
+ 30106 71
= 30104 30107
+ 17215 1617
+ 21166 30109
+ 30110 30102
+ 30111 76
+ 1625 17219
+ 21162 30113
+ 30114 30105
+ 30115 78
= 30112 30116
imp 30117 46
imp 30108 30118
imp 30119 46
imp 30120 46
all 30121
imp 30122 46
imp 30123 46
all 30124
imp 30125 46
imp 30126 46
all 30127
imp 30128 46
imp 30129 46
all 30130
imp 30131 46
+ 19799 2998
+ 19237 30133
+ 30134 234
+ 30135 15
+ 19790 3007
+ 19247 30137
+ 30138 250
+ 30139 24
= 30136 30140
+ 19820 3014
+ 30142 19228
+ 30143 30133
+ 30144 269
+ 30145 15
+ 19809 3024
+ 30147 19220
+ 30148 30137
+ 30149 287
+ 30150 15
= 30146 30151
imp 30152 46
imp 30141 30153
imp 30154 46
imp 30155 46
all 30156
imp 30157 46
imp 30158 46
all 30159
imp 30160 46
imp 30161 46
all 30162
imp 30163 46
imp 30164 46
all 30165
imp 30166 46
imp 30167 46
all 30168
imp 30169 46
imp 30170 46
all 30171
imp 30172 46
imp 30173 46
all 30174
imp 30175 46
imp 30176 46
all 30177
imp 30178 46
imp 30132 30179
imp 317 30180
all 30181
all 30182
all 30183
all 30184
all 30185
all 30186
all 30187
all 30188
+ 20643 1601
+ 30190 73
+ 20648 1609
+ 30192 71
= 30191 30193
+ 20638 1618
+ 30195 1601
+ 30196 76
+ 20634 1627
+ 30198 1609
+ 30199 78
= 30197 30200
imp 30201 46
imp 30194 30202
imp 30203 46
imp 30204 46
all 30205
imp 30206 46
imp 30207 46
all 30208
imp 30209 46
imp 30210 46
all 30211
imp 30212 46
imp 30213 46
all 30214
imp 30215 46
+ 18665 2999
+ 30217 234
+ 30218 15
+ 18671 3008
+ 30220 250
+ 30221 24
= 30219 30222
+ 3015 18659
+ 30224 2999
+ 30225 269
+ 30226 15
+ 3025 18654
+ 30228 3008
+ 30229 287
+ 30230 15
= 30227 30231
imp 30232 46
imp 30223 30233
imp 30234 46
imp 30235 46
all 30236
imp 30237 46
imp 30238 46
all 30239
imp 30240 46
imp 30241 46
all 30242
imp 30243 46
imp 30244 46
all 30245
imp 30246 46
imp 30247 46
all 30248
imp 30249 46
imp 30250 46
all 30251
imp 30252 46
imp 30253 46
all 30254
imp 30255 46
imp 30256 46
all 30257
imp 30258 46
imp 30216 30259
imp 317 30260
all 30261
all 30262
all 30263
all 30264
all 30265
all 30266
all 30267
all 30268
all 30269
+ 19518 1597
+ 30271 1601
+ 30272 73
+ 1604 19513
+ 30274 1609
+ 30275 71
= 30273 30276
+ 19504 1614
+ 30278 1618
+ 30279 1601
+ 30280 76
+ 1622 19508
+ 30282 1627
+ 30283 1609
+ 30284 78
= 30281 30285
imp 30286 46
imp 30277 30287
imp 30288 46
imp 30289 46
all 30290
imp 30291 46
imp 30292 46
all 30293
imp 30294 46
imp 30295 46
all 30296
imp 30297 46
imp 30298 46
all 30299
imp 30300 46
+ 17821 2995
+ 30302 2999
+ 30303 234
+ 30304 15
+ 17815 3004
+ 30306 3008
+ 30307 250
+ 30308 24
= 30305 30309
+ 17804 3017
+ 3015 30311
+ 30312 2999
+ 30313 269
+ 30314 15
+ 17809 3027
+ 3025 30316
+ 30317 3008
+ 30318 287
+ 30319 15
= 30315 30320
imp 30321 46
imp 30310 30322
imp 30323 46
imp 30324 46
all 30325
imp 30326 46
imp 30327 46
all 30328
imp 30329 46
imp 30330 46
all 30331
imp 30332 46
imp 30333 46
all 30334
imp 30335 46
imp 30336 46
all 30337
imp 30338 46
imp 30339 46
all 30340
imp 30341 46
imp 30342 46
all 30343
imp 30344 46
imp 30345 46
all 30346
imp 30347 46
imp 30301 30348
imp 317 30349
all 30350
all 30351
all 30352
all 30353
all 30354
all 30355
all 30356
all 30357
all 30358
all 30359
spec 3205 352 29305
spec 30360 354 30361
spec 30270 357 30362
spec 30189 359 30363
spec 30101 3966 30364
spec 30034 3973 30365
spec 29917 3971 30366
spec 29801 3981 30367
spec 29682 3979 30368
spec 29605 3986 30369
spec 29530 3984 30370
spec 29458 8112 30371
mp 29384 30372 3690
mp 25950 30373 27150
mp 28568 29317 30374
mp 27196 30375 28528
mp 4060 3690 30376
+ 10143 10104
+ 10105 10127
+ 30378 30379
+ 10128 10131
+ 10112 10134
+ 30381 30382
+ 30380 30383
+ 30384 12944
+ 10163 10107
+ 30378 30386
+ 10108 10111
+ 10132 10114
+ 30388 30389
+ 30387 30390
+ 30391 12947
= 30385 30392
+ 10105 10107
* 24 3968
+ 30395 10104
+ 30394 30396
+ 30397 30379
+ 30389 30381
+ 30399 30382
+ 30398 30400
+ 30401 12952
+ 10143 10149
+ 30394 30403
+ 30404 30386
+ 30382 30388
+ 30406 30389
+ 30405 30407
+ 30408 12956
= 30402 30409
imp 30410 46
imp 30393 30411
imp 30412 46
imp 24222 24664
imp 24436 30414
imp 24323 30415
imp 30413 30416
+ 10122 10143
+ 30418 10164
+ 10109 10133
+ 30419 30420
+ 30421 12632
+ 30418 10150
+ 10129 10113
+ 30423 30424
+ 30425 12634
= 30422 30426
* 24 3866
+ 30428 10143
+ 10106 30429
+ 30430 10164
+ 10113 10109
+ 30432 10133
+ 30431 30433
+ 30434 12638
+ 10122 30395
+ 10106 30436
+ 30437 10150
+ 10133 10129
+ 30439 10113
+ 30438 30440
+ 30441 12641
= 30435 30442
imp 30443 46
imp 30427 30444
imp 30445 46
imp 23727 24131
imp 23919 30447
imp 23822 30448
imp 30446 30449
all 30450
+ 10120 10122
+ 30452 30403
+ 30379 30388
+ 30453 30454
+ 30455 12318
+ 30452 30396
+ 30386 30381
+ 30457 30458
+ 30459 12322
= 30456 30460
* 24 3876
+ 30462 10122
+ 30378 30463
+ 30464 30403
+ 30381 30379
+ 30466 30388
+ 30465 30467
+ 30468 12328
+ 10120 30428
+ 30378 30470
+ 30471 30396
+ 30388 30386
+ 30473 30381
+ 30472 30474
+ 30475 12333
= 30469 30476
imp 30477 46
imp 30461 30478
imp 30479 46
imp 23189 23633
imp 23407 30481
imp 23294 30482
imp 30480 30483
all 30484
all 30485
+ 10139 10120
+ 30487 30436
+ 10164 10129
+ 30488 30489
+ 30490 12000
+ 30487 30429
+ 10150 10109
+ 30492 30493
+ 30494 12006
= 30491 30495
* 24 3846
+ 30497 10120
+ 30418 30498
+ 30499 30436
+ 10109 10164
+ 30501 10129
+ 30500 30502
+ 30503 12013
+ 10139 30462
+ 30418 30505
+ 30506 30429
+ 10129 10150
+ 30508 10109
+ 30507 30509
+ 30510 12019
= 30504 30511
imp 30512 46
imp 30496 30513
imp 30514 46
imp 22801 23091
imp 22907 30516
imp 22898 30517
imp 30515 30518
all 30519
all 30520
all 30521
+ 12004 10139
+ 30523 30470
+ 30403 30386
+ 30524 30525
+ 11708 12331
+ 30526 30527
+ 30523 30463
+ 30396 30379
+ 30529 30530
+ 11714 12326
+ 30531 30532
= 30528 30533
* 24 3855
+ 30535 10139
+ 30452 30536
+ 30537 30470
+ 30379 30403
+ 30539 30386
+ 30538 30540
+ 12316 11722
+ 30542 12331
+ 30541 30543
+ 12004 30497
+ 30452 30545
+ 30546 30463
+ 30386 30396
+ 30548 30379
+ 30547 30549
+ 12320 11728
+ 30551 12326
+ 30550 30552
= 30544 30553
imp 30554 46
imp 30534 30555
imp 30556 46
+ 26315 3846
+ 26319 3855
= 30558 30559
+ 26325 3866
+ 26330 3876
= 30561 30562
imp 30563 46
imp 30560 30564
imp 30565 46
+ 22456 23398
+ 30567 3966
+ 22460 23393
+ 30569 3968
= 30568 30570
+ 83 105
+ 22465 30572
+ 30573 23398
+ 30574 3971
+ 95 74
+ 22470 30576
+ 30577 23393
+ 30578 3973
= 30575 30579
imp 30580 46
imp 30571 30581
imp 30582 46
+ 1881 1199
+ 21546 30584
* 30585 348
+ 22060 1209
+ 21546 30587
* 30588 352
+ 30586 30589
+ 1881 1209
+ 30591 21539
+ 30592 30587
* 30593 354
+ 30591 21542
+ 30595 30584
* 30596 357
+ 30594 30597
+ 30590 30598
+ 22605 23026
+ 22604 30600
+ 30599 30601
+ 30602 22625
* 30588 348
* 30585 352
+ 30604 30605
* 30596 354
* 30593 357
+ 30607 30608
+ 30606 30609
+ 22636 23005
+ 22635 30611
+ 30610 30612
+ 30613 22646
= 30603 30614
* 30585 354
* 30588 357
+ 30616 30617
* 30596 348
* 30593 352
+ 30619 30620
+ 30618 30621
+ 30622 30598
+ 22657 23072
+ 30624 22660
+ 30625 30600
+ 30623 30626
+ 30627 22671
* 30588 354
* 30585 357
+ 30629 30630
* 30593 348
* 30596 352
+ 30632 30633
+ 30631 30634
+ 30635 30609
+ 22681 23048
+ 30637 22684
+ 30638 30611
+ 30636 30639
+ 30640 22695
= 30628 30641
imp 30642 46
imp 30615 30643
imp 30644 46
imp 22285 30645
imp 30583 30646
imp 30566 30647
imp 30557 30648
all 30649
all 30650
all 30651
all 30652
+ 11997 12004
+ 30654 30505
+ 30436 10150
+ 30655 30656
+ 11421 12017
+ 30657 30658
+ 30654 30498
+ 30429 10164
+ 30660 30661
+ 11426 12011
+ 30662 30663
= 30659 30664
* 24 4334
+ 30666 12004
+ 30487 30667
+ 30668 30505
+ 10164 30436
+ 30670 10150
+ 30669 30671
+ 11996 11431
+ 30673 12017
+ 30672 30674
+ 11997 30535
+ 30487 30676
+ 30677 30498
+ 10150 30429
+ 30679 10164
+ 30678 30680
+ 12002 11436
+ 30682 12011
+ 30681 30683
= 30675 30684
imp 30685 46
imp 30665 30686
imp 30687 46
+ 26365 3855
+ 26369 4334
= 30689 30690
+ 26375 3876
+ 26381 3846
= 30692 30693
imp 30694 46
imp 30691 30695
imp 30696 46
+ 1618 103
+ 30698 3968
+ 1627 94
+ 30700 3866
= 30699 30701
+ 1609 75
+ 30703 103
+ 30704 3973
+ 1601 85
+ 30706 94
+ 30707 3966
= 30705 30708
imp 30709 46
imp 30702 30710
imp 30711 46
+ 20986 1200
* 30713 346
+ 20986 1210
* 30715 348
+ 30714 30716
+ 1275 20979
+ 30718 1210
* 30719 352
+ 1275 20982
+ 30721 1200
* 30722 354
+ 30720 30723
+ 30717 30724
+ 1757 23075
+ 30725 30726
+ 30727 22091
* 30715 346
* 30713 348
+ 30729 30730
* 30722 352
* 30719 354
+ 30732 30733
+ 30731 30734
+ 1783 23051
+ 30735 30736
+ 30737 22108
= 30728 30738
* 30713 352
* 30715 354
+ 30740 30741
* 30722 346
* 30719 348
+ 30743 30744
+ 30742 30745
+ 30746 30724
+ 23004 1735
+ 30748 23075
+ 30747 30749
+ 30750 22129
* 30715 352
* 30713 354
+ 30752 30753
* 30719 346
* 30722 348
+ 30755 30756
+ 30754 30757
+ 30758 30734
+ 23025 1686
+ 30760 23051
+ 30759 30761
+ 30762 22149
= 30751 30763
imp 30764 46
imp 30739 30765
imp 30766 46
imp 21775 30767
imp 30712 30768
imp 30697 30769
imp 30688 30770
all 30771
all 30772
all 30773
all 30774
all 30775
+ 11709 11997
+ 30777 30545
+ 30470 30396
+ 30778 30779
+ 11135 11424
+ 30781 11728
+ 30780 30782
+ 30777 30536
+ 30463 30403
+ 30784 30785
+ 11139 11419
+ 30787 11722
+ 30786 30788
= 30783 30789
* 24 4496
+ 30791 11997
+ 30523 30792
+ 30793 30545
+ 30403 30470
+ 30795 30396
+ 30794 30796
+ 11144 11424
+ 11708 30798
+ 30799 11728
+ 30797 30800
+ 11709 30666
+ 30523 30802
+ 30803 30536
+ 30396 30463
+ 30805 30403
+ 30804 30806
+ 11139 11430
+ 11714 30808
+ 30809 11722
+ 30807 30810
= 30801 30811
imp 30812 46
imp 30790 30813
imp 30814 46
+ 26418 4334
+ 26423 4496
= 30816 30817
+ 26431 3846
+ 26438 3855
= 30819 30820
imp 30821 46
imp 30818 30822
imp 30823 46
+ 27207 22470
+ 30825 3866
+ 27212 22465
+ 30827 3876
= 30826 30828
+ 27202 22456
+ 30830 22470
+ 30831 3966
+ 27198 22460
+ 30833 22465
+ 30834 3968
= 30832 30835
imp 30836 46
imp 30829 30837
imp 30838 46
+ 1690 1206
+ 30840 1200
* 30841 343
+ 30840 1210
* 30843 346
+ 30842 30844
+ 1690 1196
+ 1275 30846
+ 30847 1210
* 30848 348
+ 19859 1206
+ 1275 30850
+ 30851 1200
* 30852 352
+ 30849 30853
+ 30845 30854
+ 1731 1781
+ 30856 22684
+ 30855 30857
+ 30858 21574
* 30843 343
* 30841 346
+ 30860 30861
* 30852 348
* 30848 352
+ 30863 30864
+ 30862 30865
+ 1682 1755
+ 30867 22660
+ 30866 30868
+ 30869 21592
= 30859 30870
* 30841 348
* 30843 352
+ 30872 30873
* 30852 343
* 30848 346
+ 30875 30876
+ 30874 30877
+ 30878 30854
+ 1785 1684
+ 22604 30880
+ 30881 22684
+ 30879 30882
+ 30883 21614
* 30843 348
* 30841 352
+ 30885 30886
* 30848 343
* 30852 346
+ 30888 30889
+ 30887 30890
+ 30891 30865
+ 1759 1733
+ 22635 30893
+ 30894 22660
+ 30892 30895
+ 30896 21635
= 30884 30897
imp 30898 46
imp 30871 30899
imp 30900 46
imp 21218 30901
imp 30839 30902
imp 30824 30903
imp 30815 30904
all 30905
all 30906
all 30907
all 30908
all 30909
all 30910
+ 11707 11709
+ 30912 30676
+ 30505 30429
+ 30913 30914
* 1138 5306
+ 30916 11139
+ 30917 11436
+ 30915 30918
+ 30912 30667
+ 30498 30436
+ 30920 30921
* 15 5306
+ 30923 11135
+ 30924 11431
+ 30922 30925
= 30919 30926
* 24 4658
+ 30928 11709
+ 30654 30929
+ 30930 30676
+ 30436 30505
+ 30932 30429
+ 30931 30933
* 1141 5306
+ 30935 11139
+ 11421 30936
+ 30937 11436
+ 30934 30938
+ 11707 30791
+ 30654 30940
+ 30941 30667
+ 30429 30498
+ 30943 30436
+ 30942 30944
+ 30923 11144
+ 11426 30946
+ 30947 11431
+ 30945 30948
= 30939 30949
imp 30950 46
imp 30927 30951
imp 30952 46
+ 26475 4496
+ 26480 4658
= 30954 30955
+ 26488 3855
+ 26495 4334
= 30957 30958
imp 30959 46
imp 30956 30960
imp 30961 46
+ 1602 3876
+ 1610 3846
= 30963 30964
+ 1620 3968
+ 1629 3866
= 30966 30967
imp 30968 46
imp 30965 30969
imp 30970 46
* 1258 341
* 1266 343
+ 30972 30973
* 1287 346
* 1277 348
+ 30975 30976
+ 30974 30977
+ 30978 1687
+ 30979 21015
* 1266 341
* 1258 343
+ 30981 30982
* 1277 346
* 1287 348
+ 30984 30985
+ 30983 30986
+ 30987 1736
+ 30988 21031
= 30980 30989
* 1258 346
* 1266 348
+ 30991 30992
* 1277 341
* 1287 343
+ 30994 30995
+ 30993 30996
+ 30997 30977
+ 30998 1762
+ 30999 21050
* 1266 346
* 1258 348
+ 31001 31002
* 1287 341
* 1277 343
+ 31004 31005
+ 31003 31006
+ 31007 30986
+ 31008 1788
+ 31009 21068
= 31000 31010
imp 31011 46
imp 30990 31012
imp 31013 46
imp 20690 31014
imp 30971 31015
imp 30962 31016
imp 30953 31017
all 31018
all 31019
all 31020
all 31021
all 31022
all 31023
all 31024
+ 11420 11707
+ 31026 30802
+ 30545 30463
+ 31027 31028
* 1138 5468
+ 31030 30923
+ 31031 30808
+ 31029 31032
+ 31026 30792
+ 30536 30470
+ 31034 31035
* 15 5468
+ 31037 30916
+ 31038 30798
+ 31036 31039
= 31033 31040
* 24 4820
+ 31042 11707
+ 30777 31043
+ 31044 30802
+ 30470 30545
+ 31046 30463
+ 31045 31047
* 1141 5468
+ 31049 30923
+ 30781 31050
+ 31051 30808
+ 31048 31052
+ 11420 30928
+ 30777 31054
+ 31055 30792
+ 30463 30536
+ 31057 30470
+ 31056 31058
+ 31037 30935
+ 30787 31060
+ 31061 30798
+ 31059 31062
= 31053 31063
imp 31064 46
imp 31041 31065
imp 31066 46
+ 26552 26434
+ 31068 4658
+ 26557 26427
+ 31070 4820
= 31069 31071
+ 26477 26415
+ 26563 31073
+ 31074 26434
+ 31075 4334
+ 26485 26420
+ 26569 31077
+ 31078 26427
+ 31079 4496
= 31076 31080
imp 31081 46
imp 31072 31082
imp 31083 46
+ 27199 3846
+ 27203 3855
= 31085 31086
+ 27209 3866
+ 27214 3876
= 31088 31089
imp 31090 46
imp 31087 31091
imp 31092 46
* 3693 76
+ 19579 31094
+ 18963 31095
+ 31096 5306
* 3697 76
+ 19543 31098
+ 18959 31099
+ 31100 5468
= 31097 31101
* 3691 76
+ 19548 31103
+ 31104 18992
+ 31105 31095
+ 31106 4982
* 15800 76
+ 19539 31108
+ 31109 18999
+ 31110 31099
+ 31111 5144
= 31107 31112
imp 31113 46
imp 31102 31114
imp 31115 46
* 1258 607
+ 31117 30981
+ 30995 30984
+ 31118 31119
* 1064 334
+ 31121 1730
+ 31122 30893
+ 31120 31123
* 76 20475
+ 31125 20481
+ 20472 31126
+ 31124 31127
* 1266 607
+ 31129 30972
+ 31005 30975
+ 31130 31131
* 1067 334
+ 31133 1681
+ 31134 30880
+ 31132 31135
* 76 20480
+ 20496 31137
+ 20495 31138
+ 31136 31139
= 31128 31140
+ 30982 31001
* 1277 607
+ 31143 31004
+ 31142 31144
+ 31145 31119
* 1072 334
+ 31147 1784
+ 30856 31148
+ 31149 30893
+ 31146 31150
* 76 20470
+ 20514 31152
+ 20513 31153
+ 31154 31126
+ 31151 31155
+ 30973 30991
* 1287 607
+ 31158 30994
+ 31157 31159
+ 31160 31131
* 1076 334
+ 31162 1758
+ 30867 31163
+ 31164 30880
+ 31161 31165
* 76 20466
+ 31167 20533
+ 20531 31168
+ 31169 31138
+ 31166 31170
= 31156 31171
imp 31172 46
imp 31141 31173
imp 31174 46
imp 31116 31175
imp 31093 31176
imp 31084 31177
imp 31067 31178
all 31179
all 31180
all 31181
all 31182
all 31183
all 31184
all 31185
all 31186
+ 11424 11420
+ 31188 30940
+ 30676 30498
+ 31189 31190
* 1138 5630
+ 31192 31037
+ 31193 30946
+ 31191 31194
+ 31188 30929
+ 30667 30505
+ 31196 31197
* 15 5630
+ 31199 31030
+ 31200 30936
+ 31198 31201
= 31195 31202
* 24 4982
+ 31204 11420
+ 30912 31205
+ 31206 30940
+ 30505 30676
+ 31208 30498
+ 31207 31209
* 1141 5630
+ 31211 31037
+ 30917 31212
+ 31213 30946
+ 31210 31214
+ 11424 31042
+ 30912 31216
+ 31217 30929
+ 30498 30667
+ 31219 30505
+ 31218 31220
+ 31199 31049
+ 30924 31222
+ 31223 30936
+ 31221 31224
= 31215 31225
imp 31226 46
imp 31203 31227
imp 31228 46
+ 26631 26491
+ 31230 4820
+ 26635 26484
+ 31232 4982
= 31231 31233
+ 26640 26474
+ 31235 26491
+ 31236 4496
+ 26645 26479
+ 31238 26484
+ 31239 4658
= 31237 31240
imp 31241 46
imp 31234 31242
imp 31243 46
+ 27255 3855
+ 27257 4334
= 31245 31246
+ 27261 3876
+ 27264 3846
= 31248 31249
imp 31250 46
imp 31247 31251
imp 31252 46
* 3693 78
+ 31254 31103
+ 18607 31255
+ 31256 5468
* 3691 78
+ 31258 31094
+ 18603 31259
+ 31260 5630
= 31257 31261
* 15805 78
+ 31263 31108
+ 31264 3714
+ 31265 31255
+ 31266 5144
* 15800 78
* 15805 76
+ 31268 31269
+ 31270 3723
+ 31271 31259
+ 31272 5306
= 31267 31273
imp 31274 46
imp 31262 31275
imp 31276 46
* 1258 609
+ 31278 31129
+ 31279 31006
* 1064 332
+ 31281 31133
+ 31282 1786
+ 31280 31283
* 76 19888
* 78 19893
+ 31285 31286
+ 19885 31287
+ 31284 31288
* 1266 609
+ 31290 31117
+ 31291 30996
* 1067 332
+ 31293 31121
+ 31294 1760
+ 31292 31295
* 78 19888
* 76 19893
+ 31297 31298
+ 19908 31299
+ 31296 31300
= 31289 31301
* 1277 609
+ 31303 31158
+ 30974 31304
+ 31305 31006
* 1072 332
+ 31307 31162
+ 1683 31308
+ 31309 1786
+ 31306 31310
* 78 19879
* 76 19883
+ 31312 31313
+ 19926 31314
+ 31315 31287
+ 31311 31316
* 1287 609
+ 31318 31143
+ 30983 31319
+ 31320 30996
* 1076 332
+ 31322 31147
+ 1732 31323
+ 31324 1760
+ 31321 31325
* 76 19879
* 78 19883
+ 31327 31328
+ 19944 31329
+ 31330 31299
+ 31326 31331
= 31317 31332
imp 31333 46
imp 31302 31334
imp 31335 46
imp 31277 31336
imp 31253 31337
imp 31244 31338
imp 31229 31339
all 31340
all 31341
all 31342
all 31343
all 31344
all 31345
all 31346
all 31347
all 31348
+ 11139 11424
+ 31350 31054
+ 30802 30536
+ 31351 31352
* 1138 5792
+ 31354 31199
+ 31355 31060
+ 31353 31356
+ 31350 31043
+ 30792 30545
+ 31358 31359
* 15 5792
+ 31361 31192
+ 31362 31050
+ 31360 31363
= 31357 31364
* 24 5144
+ 31366 11424
+ 31026 31367
+ 31368 31054
+ 30545 30802
+ 31370 30536
+ 31369 31371
* 1141 5792
+ 31373 31199
+ 31031 31374
+ 31375 31060
+ 31372 31376
+ 11139 31204
+ 31026 31378
+ 31379 31043
+ 30536 30792
+ 31381 30545
+ 31380 31382
+ 31361 31211
+ 31038 31384
+ 31385 31050
+ 31383 31386
= 31377 31387
imp 31388 46
imp 31365 31389
imp 31390 46
+ 26708 26634
+ 31392 26569
+ 31393 4982
+ 26630 26712
+ 31395 26563
+ 31396 5144
= 31394 31397
+ 26717 26644
+ 31399 26552
+ 31400 26569
+ 31401 4658
+ 26639 26722
+ 31403 26557
+ 31404 26563
+ 31405 4820
= 31402 31406
imp 31407 46
imp 31398 31408
imp 31409 46
+ 27303 4334
+ 27305 4496
= 31411 31412
+ 27309 3846
+ 27312 3855
= 31414 31415
imp 31416 46
imp 31413 31417
imp 31418 46
* 15805 73
+ 17634 31420
+ 31258 31108
+ 31421 31422
+ 31423 5630
* 15342 73
+ 17665 31425
+ 31268 31103
+ 31426 31427
+ 31428 5792
= 31424 31429
* 15342 78
+ 31431 31269
* 3691 73
+ 17658 31433
+ 31432 31434
+ 31435 31422
+ 31436 5306
* 15342 76
+ 31263 31438
* 15800 73
+ 3704 31440
+ 31439 31441
+ 31442 31427
+ 31443 5468
= 31437 31444
imp 31445 46
imp 31430 31446
imp 31447 46
* 1258 602
+ 31449 31290
+ 31450 31159
* 1064 329
+ 31452 31293
+ 31453 31163
+ 31451 31454
* 73 19311
+ 19308 31456
* 76 19316
* 78 19321
+ 31458 31459
+ 31457 31460
+ 31455 31461
* 1266 602
+ 31463 31278
+ 31464 31144
* 1067 329
+ 31466 31281
+ 31467 31148
+ 31465 31468
* 73 19307
+ 31470 19335
* 78 19316
* 76 19321
+ 31472 31473
+ 31471 31474
+ 31469 31475
= 31462 31476
* 1277 602
+ 31478 31318
+ 31118 31479
+ 31480 31159
* 1072 329
+ 31482 31322
+ 31122 31483
+ 31484 31163
+ 31481 31485
* 73 19321
+ 19352 31487
* 78 19307
* 76 19311
+ 31489 31490
+ 31488 31491
+ 31492 31460
+ 31486 31493
* 1287 602
+ 31495 31303
+ 31130 31496
+ 31497 31144
* 1076 329
+ 31499 31307
+ 31134 31500
+ 31501 31148
+ 31498 31502
* 73 19316
+ 31504 19371
* 76 19307
* 78 19311
+ 31506 31507
+ 31505 31508
+ 31509 31474
+ 31503 31510
= 31494 31511
imp 31512 46
imp 31477 31513
imp 31514 46
imp 31448 31515
imp 31419 31516
imp 31410 31517
imp 31391 31518
all 31519
all 31520
all 31521
all 31522
all 31523
all 31524
all 31525
all 31526
all 31527
all 31528
+ 30923 11139
+ 31530 31216
+ 30940 30667
+ 31531 31532
* 1138 5954
+ 31534 31361
+ 31535 31222
+ 31533 31536
+ 31530 31205
+ 30929 30676
+ 31538 31539
* 15 5954
+ 31541 31354
+ 31542 31212
+ 31540 31543
= 31537 31544
* 24 5306
+ 31546 11139
+ 31188 31547
+ 31548 31216
+ 30676 30940
+ 31550 30667
+ 31549 31551
* 1141 5954
+ 31553 31361
+ 31193 31554
+ 31555 31222
+ 31552 31556
+ 30923 31366
+ 31188 31558
+ 31559 31205
+ 30667 30929
+ 31561 30676
+ 31560 31562
+ 31541 31373
+ 31200 31564
+ 31565 31212
+ 31563 31566
= 31557 31567
imp 31568 46
imp 31545 31569
imp 31570 46
* 604 0
+ 31572 26712
+ 31573 26645
+ 31574 5144
* 604 3
+ 26708 31576
+ 31577 26640
+ 31578 5306
= 31575 31579
* 604 10
+ 31581 26722
+ 31582 26631
+ 31583 26645
+ 31584 4820
* 604 7
+ 26717 31586
+ 31587 26635
+ 31588 26640
+ 31589 4982
= 31585 31590
imp 31591 46
imp 31580 31592
imp 31593 46
+ 2692 4496
+ 2700 4658
= 31595 31596
+ 2710 3855
+ 2719 4334
= 31598 31599
imp 31600 46
imp 31597 31601
imp 31602 46
* 15277 71
+ 31604 31425
+ 31605 31270
+ 31606 5792
* 15342 71
* 15277 73
+ 31608 31609
+ 31610 31264
+ 31611 5954
= 31607 31612
* 15277 78
+ 31614 31438
* 15805 71
+ 31616 31440
+ 31615 31617
+ 31618 31270
+ 31619 5468
* 15277 76
+ 31431 31621
* 15800 71
+ 31623 31420
+ 31622 31624
+ 31625 31264
+ 31626 5630
= 31620 31627
imp 31628 46
imp 31613 31629
imp 31630 46
* 1258 604
+ 31632 31463
+ 31633 31319
* 1064 327
+ 31635 31466
+ 31636 31323
+ 31634 31637
* 71 18722
* 73 18726
+ 31639 31640
* 76 18731
* 78 18736
+ 31642 31643
+ 31641 31644
+ 31638 31645
* 1266 604
+ 31647 31449
+ 31648 31304
* 1067 327
+ 31650 31452
+ 31651 31308
+ 31649 31652
* 73 18722
* 71 18726
+ 31654 31655
* 78 18731
* 76 18736
+ 31657 31658
+ 31656 31659
+ 31653 31660
= 31646 31661
* 1277 604
+ 31663 31495
+ 31279 31664
+ 31665 31319
* 1072 327
+ 31667 31499
+ 31282 31668
+ 31669 31323
+ 31666 31670
* 71 18731
* 73 18736
+ 31672 31673
* 78 18722
* 76 18726
+ 31675 31676
+ 31674 31677
+ 31678 31644
+ 31671 31679
* 1287 604
+ 31681 31478
+ 31291 31682
+ 31683 31304
* 1076 327
+ 31685 31482
+ 31294 31686
+ 31687 31308
+ 31684 31688
* 73 18731
* 71 18736
+ 31690 31691
* 76 18722
* 78 18726
+ 31693 31694
+ 31692 31695
+ 31696 31659
+ 31689 31697
= 31680 31698
imp 31699 46
imp 31662 31700
imp 31701 46
imp 31631 31702
imp 31603 31703
imp 31594 31704
imp 31571 31705
all 31706
all 31707
all 31708
all 31709
all 31710
all 31711
all 31712
all 31713
all 31714
all 31715
all 31716
+ 31037 30923
+ 31718 31378
+ 31054 30792
+ 31719 31720
* 1138 6166
+ 31722 31541
+ 31723 31384
+ 31721 31724
+ 31718 31367
+ 31043 30802
+ 31726 31727
* 15 6166
+ 31729 31534
+ 31730 31374
+ 31728 31731
= 31725 31732
* 24 5468
+ 31734 30923
+ 31350 31735
+ 31736 31378
+ 30802 31054
+ 31738 30792
+ 31737 31739
* 1141 6166
+ 31741 31541
+ 31355 31742
+ 31743 31384
+ 31740 31744
+ 31037 31546
+ 31350 31746
+ 31747 31367
+ 30792 31043
+ 31749 30802
+ 31748 31750
+ 31729 31553
+ 31362 31752
+ 31753 31374
+ 31751 31754
= 31745 31755
imp 31756 46
imp 31733 31757
imp 31758 46
* 880 0
+ 31760 31576
+ 31761 31403
+ 31762 5306
* 880 3
+ 31572 31764
+ 31765 31399
+ 31766 5468
= 31763 31767
* 880 10
+ 31769 31586
+ 31770 31392
+ 31771 31403
+ 31772 4982
* 880 7
+ 31581 31774
+ 31775 31395
+ 31776 31399
+ 31777 5144
= 31773 31778
imp 31779 46
imp 31768 31780
imp 31781 46
+ 1599 2704
+ 23249 31783
+ 31784 4658
+ 2712 1608
+ 23253 31786
+ 31787 4820
= 31785 31788
+ 2694 1617
+ 23245 31790
+ 31791 31783
+ 31792 4334
+ 1625 2687
+ 23242 31794
+ 31795 31786
+ 31796 4496
= 31793 31797
imp 31798 46
imp 31789 31799
imp 31800 46
* 8112 71
+ 31802 31609
+ 31803 31439
+ 31804 5954
* 8112 73
+ 31604 31806
+ 31807 31432
+ 31808 6166
= 31805 31809
* 8112 78
+ 31811 31621
+ 31608 31420
+ 31812 31813
+ 31814 31439
+ 31815 5630
* 8112 76
+ 31614 31817
+ 31616 31425
+ 31818 31819
+ 31820 31432
+ 31821 5792
= 31816 31822
imp 31823 46
imp 31810 31824
imp 31825 46
* 1258 880
+ 31827 31647
+ 31828 31496
* 1064 359
+ 31830 31650
+ 31499 1685
+ 31831 31832
+ 31829 31833
* 71 18363
* 73 18367
+ 31835 31836
* 76 18372
* 78 18377
+ 31838 31839
+ 31837 31840
+ 31834 31841
* 1266 880
+ 31843 31632
+ 31844 31479
* 1067 359
+ 31846 31635
+ 31482 1734
+ 31847 31848
+ 31845 31849
* 73 18363
* 71 18367
+ 31851 31852
* 78 18372
* 76 18377
+ 31854 31855
+ 31853 31856
+ 31850 31857
= 31842 31858
* 1277 880
+ 31860 31681
+ 31450 31861
+ 31862 31496
+ 31452 1756
* 1072 359
+ 31865 31685
+ 31864 31866
+ 31867 31832
+ 31863 31868
* 71 18372
* 73 18377
+ 31870 31871
* 78 18363
* 76 18367
+ 31873 31874
+ 31872 31875
+ 31876 31840
+ 31869 31877
* 1287 880
+ 31879 31663
+ 31464 31880
+ 31881 31479
+ 31466 1782
* 1076 359
+ 31884 31667
+ 31883 31885
+ 31886 31848
+ 31882 31887
* 73 18372
* 71 18377
+ 31889 31890
* 76 18363
* 78 18367
+ 31892 31893
+ 31891 31894
+ 31895 31856
+ 31888 31896
= 31878 31897
imp 31898 46
imp 31859 31899
imp 31900 46
imp 31826 31901
imp 31801 31902
imp 31782 31903
imp 31759 31904
all 31905
all 31906
all 31907
all 31908
all 31909
all 31910
all 31911
all 31912
all 31913
all 31914
all 31915
all 31916
+ 31199 31037
+ 31918 31558
+ 31216 30929
+ 31919 31920
* 1138 6328
+ 31922 31729
+ 31923 31564
+ 31921 31924
+ 31918 31547
+ 31205 30940
+ 31926 31927
* 15 6328
+ 31929 31722
+ 31930 31554
+ 31928 31931
= 31925 31932
* 24 5630
+ 31934 31037
+ 31530 31935
+ 31936 31558
+ 30940 31216
+ 31938 30929
+ 31937 31939
* 1141 6328
+ 31941 31729
+ 31535 31942
+ 31943 31564
+ 31940 31944
+ 31199 31734
+ 31530 31946
+ 31947 31547
+ 30929 31205
+ 31949 30940
+ 31948 31950
+ 31929 31741
+ 31542 31952
+ 31953 31554
+ 31951 31954
= 31945 31955
imp 31956 46
imp 31933 31957
imp 31958 46
* 882 0
+ 31960 31764
+ 31961 31587
+ 31962 5468
* 882 3
+ 31760 31964
+ 31965 31582
+ 31966 5630
= 31963 31967
* 882 10
+ 31969 31774
+ 31970 31573
+ 31971 31587
+ 31972 5144
+ 31769 25070
+ 31974 31577
+ 31975 31582
+ 31976 5306
= 31973 31977
imp 31978 46
imp 31968 31979
imp 31980 46
+ 3468 1601
+ 31982 4820
+ 3451 1609
+ 31984 4982
= 31983 31985
+ 3419 1618
+ 31987 1601
+ 31988 4496
+ 3434 1627
+ 31990 1609
+ 31991 4658
= 31989 31992
imp 31993 46
imp 31986 31994
imp 31995 46
* 3984 71
+ 31997 31806
+ 31998 31622
+ 31999 6166
* 3984 73
+ 31802 32001
+ 32002 31615
+ 32003 6328
= 32000 32004
* 3984 78
+ 32006 31817
+ 32007 31605
+ 32008 31622
+ 32009 5792
* 3984 76
+ 31811 32011
+ 32012 31610
+ 32013 31615
+ 32014 5954
= 32010 32015
imp 32016 46
imp 32005 32017
imp 32018 46
* 1258 882
+ 32020 31843
+ 32021 31682
* 1064 357
+ 32023 31846
+ 32024 1686
+ 32022 32025
* 71 17871
* 73 17875
+ 32027 32028
* 76 17880
* 78 17885
+ 32030 32031
+ 32029 32032
+ 32026 32033
* 1266 882
+ 32035 31827
+ 32036 31664
* 1067 357
+ 32038 31830
+ 32039 1735
+ 32037 32040
* 73 17871
* 71 17875
+ 32042 32043
* 78 17880
* 76 17885
+ 32045 32046
+ 32044 32047
+ 32041 32048
= 32034 32049
* 1277 882
+ 32051 31879
+ 31633 32052
+ 32053 31682
* 1072 357
+ 32055 31884
+ 1757 32056
+ 32057 1686
+ 32054 32058
* 71 17880
* 73 17885
+ 32060 32061
* 78 17871
* 76 17875
+ 32063 32064
+ 32062 32065
+ 32066 32032
+ 32059 32067
* 1287 882
+ 32069 31860
+ 31648 32070
+ 32071 31664
* 1076 357
+ 32073 31865
+ 1783 32074
+ 32075 1735
+ 32072 32076
* 73 17880
* 71 17885
+ 32078 32079
* 76 17871
* 78 17875
+ 32081 32082
+ 32080 32083
+ 32084 32047
+ 32077 32085
= 32068 32086
imp 32087 46
imp 32050 32088
imp 32089 46
imp 32019 32090
imp 31996 32091
imp 31981 32092
imp 31959 32093
all 32094
all 32095
all 32096
all 32097
all 32098
all 32099
all 32100
all 32101
all 32102
all 32103
all 32104
all 32105
all 32106
+ 31361 31199
+ 32108 31746
+ 31378 31043
+ 32109 32110
* 1138 6490
+ 32112 31929
+ 32113 31752
+ 32111 32114
+ 32108 31735
+ 31367 31054
+ 32116 32117
* 15 6490
+ 32119 31922
+ 32120 31742
+ 32118 32121
= 32115 32122
* 24 5792
+ 32124 31199
+ 31718 32125
+ 32126 31746
+ 31054 31378
+ 32128 31043
+ 32127 32129
* 1141 6490
+ 32131 31929
+ 31723 32132
+ 32133 31752
+ 32130 32134
+ 31361 31934
+ 31718 32136
+ 32137 31735
+ 31043 31367
+ 32139 31054
+ 32138 32140
+ 32119 31941
+ 31730 32142
+ 32143 31742
+ 32141 32144
= 32135 32145
imp 32146 46
imp 32123 32147
imp 32148 46
* 875 0
+ 32150 31964
+ 32151 31775
+ 32152 5630
* 875 3
+ 31960 32154
+ 32155 31770
+ 32156 5792
= 32153 32157
+ 25116 25070
+ 32159 31761
+ 32160 31775
+ 32161 5306
+ 31969 25066
+ 32163 31765
+ 32164 31770
+ 32165 5468
= 32162 32166
imp 32167 46
imp 32158 32168
imp 32169 46
+ 3414 1597
+ 32171 1601
+ 32172 4982
+ 1604 3430
+ 32174 1609
+ 32175 5144
= 32173 32176
+ 3446 1614
+ 32178 1618
+ 32179 1601
+ 32180 4658
+ 1622 3464
+ 32182 1627
+ 32183 1609
+ 32184 4820
= 32181 32185
imp 32186 46
imp 32177 32187
imp 32188 46
* 3986 71
+ 32190 32001
+ 32191 31818
+ 32192 6328
* 3986 73
+ 31997 32194
+ 32195 31812
+ 32196 6490
= 32193 32197
* 3986 78
+ 32199 32011
+ 32200 31803
+ 32201 31818
+ 32202 5954
* 3986 76
+ 32006 32204
+ 32205 31807
+ 32206 31812
+ 32207 6166
= 32203 32208
imp 32209 46
imp 32198 32210
imp 32211 46
* 1258 875
+ 32213 32035
+ 32214 31880
* 1064 354
+ 32216 1682
+ 32217 1686
+ 32215 32218
* 71 17378
* 73 17382
+ 32220 32221
* 76 17387
* 78 17392
+ 32223 32224
+ 32222 32225
+ 32219 32226
* 1266 875
+ 32228 32020
+ 32229 31861
* 1067 354
+ 32231 1731
+ 32232 1735
+ 32230 32233
* 73 17378
* 71 17382
+ 32235 32236
* 78 17387
* 76 17392
+ 32238 32239
+ 32237 32240
+ 32234 32241
= 32227 32242
* 1277 875
+ 32244 32069
+ 31828 32245
+ 32246 31880
* 1072 354
+ 32248 1759
+ 1757 32249
+ 32250 1686
+ 32247 32251
* 71 17387
* 73 17392
+ 32253 32254
* 78 17378
* 76 17382
+ 32256 32257
+ 32255 32258
+ 32259 32225
+ 32252 32260
* 1287 875
+ 32262 32051
+ 31844 32263
+ 32264 31861
* 1076 354
+ 32266 1785
+ 1783 32267
+ 32268 1735
+ 32265 32269
* 73 17387
* 71 17392
+ 32271 32272
* 76 17378
* 78 17382
+ 32274 32275
+ 32273 32276
+ 32277 32240
+ 32270 32278
= 32261 32279
imp 32280 46
imp 32243 32281
imp 32282 46
imp 32212 32283
imp 32189 32284
imp 32170 32285
imp 32149 32286
all 32287
all 32288
all 32289
all 32290
all 32291
all 32292
all 32293
all 32294
all 32295
all 32296
all 32297
all 32298
all 32299
all 32300
+ 31541 31361
+ 32302 31946
+ 31558 31205
+ 32303 32304
* 1138 6652
+ 32306 32119
+ 32307 31952
+ 32305 32308
+ 32302 31935
+ 31547 31216
+ 32310 32311
* 15 6652
+ 32313 32112
+ 32314 31942
+ 32312 32315
= 32309 32316
* 24 5954
+ 32318 31361
+ 31918 32319
+ 32320 31946
+ 31216 31558
+ 32322 31205
+ 32321 32323
* 1141 6652
+ 32325 32119
+ 31923 32326
+ 32327 31952
+ 32324 32328
+ 31541 32124
+ 31918 32330
+ 32331 31935
+ 31205 31547
+ 32333 31216
+ 32332 32334
+ 32313 32131
+ 31930 32336
+ 32337 31942
+ 32335 32338
= 32329 32339
imp 32340 46
imp 32317 32341
imp 32342 46
* 877 0
+ 32344 32154
+ 32345 31974
+ 32346 5792
+ 32150 25181
+ 32348 31970
+ 32349 5954
= 32347 32350
+ 25121 31961
+ 32352 31974
+ 32353 5468
+ 25117 31965
+ 32355 31970
+ 32356 5630
= 32354 32357
imp 32358 46
imp 32351 32359
imp 32360 46
+ 1602 5144
+ 1610 5306
= 32362 32363
+ 1620 4820
+ 1629 4982
= 32365 32366
imp 32367 46
imp 32364 32368
imp 32369 46
* 3979 71
+ 32371 32194
+ 32372 32012
+ 32373 6490
* 3979 73
+ 32190 32375
+ 32376 32007
+ 32377 6652
= 32374 32378
* 3979 78
+ 32380 32204
+ 32381 31998
+ 32382 32012
+ 32383 6166
* 3979 76
+ 32199 32385
+ 32386 32002
+ 32387 32007
+ 32388 6328
= 32384 32389
imp 32390 46
imp 32379 32391
imp 32392 46
* 1258 877
+ 32394 32228
+ 32395 32070
+ 32396 1687
* 71 16878
* 73 16881
+ 32398 32399
* 76 16886
* 78 16891
+ 32401 32402
+ 32400 32403
+ 32397 32404
* 1266 877
+ 32406 32213
+ 32407 32052
+ 32408 1736
* 73 16878
* 71 16881
+ 32410 32411
* 78 16886
* 76 16891
+ 32413 32414
+ 32412 32415
+ 32409 32416
= 32405 32417
* 1277 877
+ 32419 32262
+ 32021 32420
+ 32421 32070
+ 32422 1762
* 71 16886
* 73 16891
+ 32424 32425
* 78 16878
* 76 16881
+ 32427 32428
+ 32426 32429
+ 32430 32403
+ 32423 32431
* 1287 877
+ 32433 32244
+ 32036 32434
+ 32435 32052
+ 32436 1788
* 73 16886
* 71 16891
+ 32438 32439
* 76 16878
* 78 16881
+ 32441 32442
+ 32440 32443
+ 32444 32415
+ 32437 32445
= 32432 32446
imp 32447 46
imp 32418 32448
imp 32449 46
imp 32393 32450
imp 32370 32451
imp 32361 32452
imp 32343 32453
all 32454
all 32455
all 32456
all 32457
all 32458
all 32459
all 32460
all 32461
all 32462
all 32463
all 32464
all 32465
all 32466
all 32467
all 32468
+ 31729 31541
+ 32470 32136
+ 31746 31367
+ 32471 32472
* 1138 6814
+ 32474 32313
+ 32475 32142
+ 32473 32476
+ 32470 32125
+ 31735 31378
+ 32478 32479
* 15 6814
+ 32481 32306
+ 32482 32132
+ 32480 32483
= 32477 32484
* 24 6166
+ 32486 31541
+ 32108 32487
+ 32488 32136
+ 31378 31746
+ 32490 31367
+ 32489 32491
* 1141 6814
+ 32493 32313
+ 32113 32494
+ 32495 32142
+ 32492 32496
+ 31729 32318
+ 32108 32498
+ 32499 32125
+ 31367 31735
+ 32501 31378
+ 32500 32502
+ 32481 32325
+ 32120 32504
+ 32505 32132
+ 32503 32506
= 32497 32507
imp 32508 46
imp 32485 32509
imp 32510 46
+ 25245 25181
+ 1560 25066
+ 32512 32513
+ 32514 5954
+ 32344 25188
+ 25116 1569
+ 32516 32517
+ 32518 6166
= 32515 32519
+ 32150 1578
+ 25175 32521
+ 32522 32513
+ 32523 5630
+ 1586 32154
+ 25170 32525
+ 32526 32517
+ 32527 5792
= 32524 32528
imp 32529 46
imp 32520 32530
imp 32531 46
+ 1602 5306
+ 1610 5468
= 32533 32534
+ 1620 4982
+ 1629 5144
= 32536 32537
imp 32538 46
imp 32535 32539
imp 32540 46
* 3981 71
+ 32542 32375
+ 32543 32205
+ 32544 6652
* 3981 73
+ 32371 32546
+ 32547 32200
+ 32548 6814
= 32545 32549
* 3981 78
+ 32551 32385
+ 32552 32191
+ 32553 32205
+ 32554 6328
* 3981 76
+ 32380 32556
+ 32557 32195
+ 32558 32200
+ 32559 6490
= 32555 32560
imp 32561 46
imp 32550 32562
imp 32563 46
* 1258 3696
+ 32565 32406
+ 32262 1678
+ 32566 32567
+ 32568 1687
* 71 16415
* 73 16418
+ 32570 32571
* 76 16423
* 78 16428
+ 32573 32574
+ 32572 32575
+ 32569 32576
* 1266 3696
+ 32578 32394
+ 32244 1727
+ 32579 32580
+ 32581 1736
* 73 16415
* 71 16418
+ 32583 32584
* 78 16423
* 76 16428
+ 32586 32587
+ 32585 32588
+ 32582 32589
= 32577 32590
+ 32213 1748
* 1277 3696
+ 32593 32433
+ 32592 32594
+ 32595 32567
+ 32596 1762
* 71 16423
* 73 16428
+ 32598 32599
* 78 16415
* 76 16418
+ 32601 32602
+ 32600 32603
+ 32604 32575
+ 32597 32605
+ 32228 1774
* 1287 3696
+ 32608 32419
+ 32607 32609
+ 32610 32580
+ 32611 1788
* 73 16423
* 71 16428
+ 32613 32614
* 76 16415
* 78 16418
+ 32616 32617
+ 32615 32618
+ 32619 32588
+ 32612 32620
= 32606 32621
imp 32622 46
imp 32591 32623
imp 32624 46
imp 32564 32625
imp 32541 32626
imp 32532 32627
imp 32511 32628
all 32629
all 32630
all 32631
all 32632
all 32633
all 32634
all 32635
all 32636
all 32637
all 32638
all 32639
all 32640
all 32641
all 32642
all 32643
all 32644
+ 31929 31729
+ 32646 32330
+ 31946 31547
+ 32647 32648
* 1138 6976
+ 32650 32481
+ 32651 32336
+ 32649 32652
+ 32646 32319
+ 31935 31558
+ 32654 32655
* 15 6976
+ 32657 32474
+ 32658 32326
+ 32656 32659
= 32653 32660
* 24 6328
+ 32662 31729
+ 32302 32663
+ 32664 32330
+ 31558 31946
+ 32666 31547
+ 32665 32667
* 1141 6976
+ 32669 32481
+ 32307 32670
+ 32671 32336
+ 32668 32672
+ 31929 32486
+ 32302 32674
+ 32675 32319
+ 31547 31935
+ 32677 31558
+ 32676 32678
+ 32657 32493
+ 32314 32680
+ 32681 32326
+ 32679 32682
= 32673 32683
imp 32684 46
imp 32661 32685
imp 32686 46
+ 25239 1562
+ 32688 6166
+ 25246 1570
+ 32690 6328
= 32689 32691
+ 25126 1579
+ 32693 1562
+ 32694 5792
+ 25132 1588
+ 32696 1570
+ 32697 5954
= 32695 32698
imp 32699 46
imp 32692 32700
imp 32701 46
+ 1602 5468
+ 1610 5630
= 32703 32704
+ 1620 5144
+ 1629 5306
= 32706 32707
imp 32708 46
imp 32705 32709
imp 32710 46
* 3971 71
+ 32712 32546
+ 32713 32386
+ 32714 6814
* 3971 73
+ 32542 32716
+ 32717 32381
+ 32718 6976
= 32715 32719
* 3971 78
+ 32721 32556
+ 32722 32372
+ 32723 32386
+ 32724 6490
* 3971 76
+ 32551 32726
+ 32727 32376
+ 32728 32381
+ 32729 6652
= 32725 32730
imp 32731 46
imp 32720 32732
imp 32733 46
* 1258 3697
+ 32735 32578
+ 32736 1679
+ 32737 1687
* 71 15950
* 73 15953
+ 32739 32740
* 76 15958
* 78 15963
+ 32742 32743
+ 32741 32744
+ 32738 32745
* 1266 3697
+ 32747 32565
+ 32748 1728
+ 32749 1736
* 73 15950
* 71 15953
+ 32751 32752
* 78 15958
* 76 15963
+ 32754 32755
+ 32753 32756
+ 32750 32757
= 32746 32758
* 1277 3697
+ 32760 32608
+ 1749 32761
+ 32762 1679
+ 32763 1762
* 71 15958
* 73 15963
+ 32765 32766
* 78 15950
* 76 15953
+ 32768 32769
+ 32767 32770
+ 32771 32744
+ 32764 32772
* 1287 3697
+ 32774 32593
+ 1775 32775
+ 32776 1728
+ 32777 1788
* 73 15958
* 71 15963
+ 32779 32780
* 76 15950
* 78 15953
+ 32782 32783
+ 32781 32784
+ 32785 32756
+ 32778 32786
= 32773 32787
imp 32788 46
imp 32759 32789
imp 32790 46
imp 32734 32791
imp 32711 32792
imp 32702 32793
imp 32687 32794
all 32795
all 32796
all 32797
all 32798
all 32799
all 32800
all 32801
all 32802
all 32803
all 32804
all 32805
all 32806
all 32807
all 32808
all 32809
all 32810
all 32811
+ 32119 31929
+ 32813 32498
+ 32136 31735
+ 32814 32815
* 1138 7138
+ 32817 32657
+ 32818 32504
+ 32816 32819
+ 32813 32487
+ 32125 31746
+ 32821 32822
* 15 7138
+ 32824 32650
+ 32825 32494
+ 32823 32826
= 32820 32827
* 24 6490
+ 32829 31929
+ 32470 32830
+ 32831 32498
+ 31746 32136
+ 32833 31735
+ 32832 32834
* 1141 7138
+ 32836 32657
+ 32475 32837
+ 32838 32504
+ 32835 32839
+ 32119 32662
+ 32470 32841
+ 32842 32487
+ 31735 32125
+ 32844 31746
+ 32843 32845
+ 32824 32669
+ 32482 32847
+ 32848 32494
+ 32846 32849
= 32840 32850
imp 32851 46
imp 32828 32852
imp 32853 46
+ 25230 1558
+ 32855 1562
+ 32856 6328
+ 1565 25173
+ 32858 1570
+ 32859 6490
= 32857 32860
+ 25179 1575
+ 32862 1579
+ 32863 1562
+ 32864 5954
+ 1583 25186
+ 32866 1588
+ 32867 1570
+ 32868 6166
= 32865 32869
imp 32870 46
imp 32861 32871
imp 32872 46
+ 1602 5630
+ 1610 5792
= 32874 32875
+ 1620 5306
+ 1629 5468
= 32877 32878
imp 32879 46
imp 32876 32880
imp 32881 46
* 3973 71
+ 32883 32716
+ 32884 32557
+ 32885 6976
* 3973 73
+ 32712 32887
+ 32888 32552
+ 32889 7138
= 32886 32890
* 3973 78
+ 32892 32726
+ 32893 32543
+ 32894 32557
+ 32895 6652
* 3973 76
+ 32721 32897
+ 32898 32547
+ 32899 32552
+ 32900 6814
= 32896 32901
imp 32902 46
imp 32891 32903
imp 32904 46
* 1258 3693
+ 32906 1675
+ 32907 1679
+ 32908 1687
* 71 15488
* 73 15491
+ 32910 32911
* 76 15496
* 78 15501
+ 32913 32914
+ 32912 32915
+ 32909 32916
* 1266 3693
+ 32918 1724
+ 32919 1728
+ 32920 1736
* 73 15488
* 71 15491
+ 32922 32923
* 78 15496
* 76 15501
+ 32925 32926
+ 32924 32927
+ 32921 32928
= 32917 32929
* 1277 3693
+ 32931 1751
+ 1749 32932
+ 32933 1679
+ 32934 1762
* 71 15496
* 73 15501
+ 32936 32937
* 78 15488
* 76 15491
+ 32939 32940
+ 32938 32941
+ 32942 32915
+ 32935 32943
* 1287 3693
+ 32945 1777
+ 1775 32946
+ 32947 1728
+ 32948 1788
* 73 15496
* 71 15501
+ 32950 32951
* 76 15488
* 78 15491
+ 32953 32954
+ 32952 32955
+ 32956 32927
+ 32949 32957
= 32944 32958
imp 32959 46
imp 32930 32960
imp 32961 46
imp 32905 32962
imp 32882 32963
imp 32873 32964
imp 32854 32965
all 32966
all 32967
all 32968
all 32969
all 32970
all 32971
all 32972
all 32973
all 32974
all 32975
all 32976
all 32977
all 32978
all 32979
all 32980
all 32981
all 32982
all 32983
+ 32313 32119
+ 32985 32674
+ 32330 31935
+ 32986 32987
* 1138 7300
+ 32989 32824
+ 32990 32680
+ 32988 32991
+ 32985 32663
+ 32319 31946
+ 32993 32994
* 15 7300
+ 32996 32817
+ 32997 32670
+ 32995 32998
= 32992 32999
* 24 6652
+ 33001 32119
+ 32646 33002
+ 33003 32674
+ 31946 32330
+ 33005 31935
+ 33004 33006
* 1141 7300
+ 33008 32824
+ 32651 33009
+ 33010 32680
+ 33007 33011
+ 32313 32829
+ 32646 33013
+ 33014 32663
+ 31935 32319
+ 33016 31946
+ 33015 33017
+ 32996 32836
+ 32658 33019
+ 33020 32670
+ 33018 33021
= 33012 33022
imp 33023 46
imp 33000 33024
imp 33025 46
+ 1563 6490
+ 1571 6652
= 33027 33028
+ 1581 6166
+ 1590 6328
= 33030 33031
imp 33032 46
imp 33029 33033
imp 33034 46
+ 1602 5792
+ 1610 5954
= 33036 33037
+ 1620 5468
+ 1629 5630
= 33039 33040
imp 33041 46
imp 33038 33042
imp 33043 46
* 3966 71
+ 33045 32887
+ 33046 32727
+ 33047 7138
* 3966 73
+ 32883 33049
+ 33050 32722
+ 33051 7300
= 33048 33052
* 3966 78
+ 33054 32897
+ 33055 32713
+ 33056 32727
+ 33057 6814
* 3966 76
+ 32892 33059
+ 33060 32717
+ 33061 32722
+ 33062 6976
= 33058 33063
imp 33064 46
imp 33053 33065
imp 33066 46
* 71 15027
* 73 15030
+ 33068 33069
* 76 15035
* 78 15040
+ 33071 33072
+ 33070 33073
+ 1688 33074
* 73 15027
* 71 15030
+ 33076 33077
* 78 15035
* 76 15040
+ 33079 33080
+ 33078 33081
+ 1737 33082
= 33075 33083
* 71 15035
* 73 15040
+ 33085 33086
* 78 15027
* 76 15030
+ 33088 33089
+ 33087 33090
+ 33091 33073
+ 1763 33092
* 73 15035
* 71 15040
+ 33094 33095
* 76 15027
* 78 15030
+ 33097 33098
+ 33096 33099
+ 33100 33081
+ 1789 33101
= 33093 33102
imp 33103 46
imp 33084 33104
imp 33105 46
imp 33067 33106
imp 33044 33107
imp 33035 33108
imp 33026 33109
all 33110
all 33111
all 33112
all 33113
all 33114
all 33115
all 33116
all 33117
all 33118
all 33119
all 33120
all 33121
all 33122
all 33123
all 33124
all 33125
all 33126
all 33127
all 33128
+ 32481 32313
+ 33130 32841
+ 32498 32125
+ 33131 33132
* 1138 7462
+ 33134 32996
+ 33135 32847
+ 33133 33136
+ 33130 32830
+ 32487 32136
+ 33138 33139
* 15 7462
+ 33141 32989
+ 33142 32837
+ 33140 33143
= 33137 33144
* 24 6814
+ 33146 32313
+ 32813 33147
+ 33148 32841
+ 32136 32498
+ 33150 32125
+ 33149 33151
* 1141 7462
+ 33153 32996
+ 32818 33154
+ 33155 32847
+ 33152 33156
+ 32481 33001
+ 32813 33158
+ 33159 32830
+ 32125 32487
+ 33161 32136
+ 33160 33162
+ 33141 33008
+ 32825 33164
+ 33165 32837
+ 33163 33166
= 33157 33167
imp 33168 46
imp 33145 33169
imp 33170 46
+ 1563 6652
+ 1571 6814
= 33172 33173
+ 1581 6328
+ 1590 6490
= 33175 33176
imp 33177 46
imp 33174 33178
imp 33179 46
+ 1602 5954
+ 1610 6166
= 33181 33182
+ 1620 5630
+ 1629 5792
= 33184 33185
imp 33186 46
imp 33183 33187
imp 33188 46
* 3968 71
+ 33190 33049
+ 1638 32897
+ 33191 33192
+ 33193 7300
* 3968 73
+ 33045 33195
+ 32892 1647
+ 33196 33197
+ 33198 7462
= 33194 33199
* 3968 78
+ 33201 33059
+ 32883 1656
+ 33202 33203
+ 33204 33192
+ 33205 6976
* 3968 76
+ 33054 33207
+ 1664 32887
+ 33208 33209
+ 33210 33197
+ 33211 7138
= 33206 33212
imp 33213 46
imp 33200 33214
imp 33215 46
+ 10105 1693
+ 13689 33217
* 71 33218
+ 14124 1701
+ 13694 33220
* 73 33221
+ 33219 33222
+ 14136 1701
+ 33224 13685
+ 33225 33217
* 76 33226
+ 10105 1713
+ 33228 13682
+ 33229 33220
* 78 33230
+ 33227 33231
+ 33223 33232
+ 1688 33233
* 73 33218
* 71 33221
+ 33235 33236
* 78 33226
* 76 33230
+ 33238 33239
+ 33237 33240
+ 1737 33241
= 33234 33242
* 71 33226
* 73 33230
+ 33244 33245
* 78 33218
* 76 33221
+ 33247 33248
+ 33246 33249
+ 33250 33232
+ 1763 33251
* 73 33226
* 71 33230
+ 33253 33254
* 76 33218
* 78 33221
+ 33256 33257
+ 33255 33258
+ 33259 33240
+ 1789 33260
= 33252 33261
imp 33262 46
imp 33243 33263
imp 33264 46
imp 33216 33265
imp 33189 33266
imp 33180 33267
imp 33171 33268
all 33269
all 33270
all 33271
all 33272
all 33273
all 33274
all 33275
all 33276
all 33277
all 33278
all 33279
all 33280
all 33281
all 33282
all 33283
all 33284
all 33285
all 33286
all 33287
all 33288
+ 32657 32481
+ 33290 33013
+ 32674 32319
+ 33291 33292
* 1138 7624
+ 33294 33141
+ 33295 33019
+ 33293 33296
+ 33290 33002
+ 32663 32330
+ 33298 33299
* 15 7624
+ 33301 33134
+ 33302 33009
+ 33300 33303
= 33297 33304
* 24 6976
+ 33306 32481
+ 32985 33307
+ 33308 33013
+ 32330 32674
+ 33310 32319
+ 33309 33311
* 1141 7624
+ 33313 33141
+ 32990 33314
+ 33315 33019
+ 33312 33316
+ 32657 33146
+ 32985 33318
+ 33319 33002
+ 32319 32663
+ 33321 32330
+ 33320 33322
+ 33301 33153
+ 32997 33324
+ 33325 33009
+ 33323 33326
= 33317 33327
imp 33328 46
imp 33305 33329
imp 33330 46
+ 1563 6814
+ 1571 6976
= 33332 33333
+ 1581 6490
+ 1590 6652
= 33335 33336
imp 33337 46
imp 33334 33338
imp 33339 46
+ 1602 6166
+ 1610 6328
= 33341 33342
+ 1620 5792
+ 1629 5954
= 33344 33345
imp 33346 46
imp 33343 33347
imp 33348 46
* 3866 71
+ 33350 33195
+ 33351 1640
+ 33352 7462
* 3866 73
+ 33190 33354
+ 33355 1648
+ 33356 7624
= 33353 33357
* 3866 78
+ 33359 33207
+ 33360 1657
+ 33361 1640
+ 33362 7138
* 3866 76
+ 33201 33364
+ 33365 1666
+ 33366 1648
+ 33367 7300
= 33363 33368
imp 33369 46
imp 33358 33370
imp 33371 46
+ 10157 1694
* 71 33373
+ 10171 1702
* 73 33375
+ 33374 33376
+ 1707 10144
+ 33378 1694
* 76 33379
+ 1714 10124
+ 33381 1702
* 78 33382
+ 33380 33383
+ 33377 33384
+ 1688 33385
* 73 33373
* 71 33375
+ 33387 33388
* 78 33379
* 76 33382
+ 33390 33391
+ 33389 33392
+ 1737 33393
= 33386 33394
* 71 33379
* 73 33382
+ 33396 33397
* 78 33373
* 76 33375
+ 33399 33400
+ 33398 33401
+ 33402 33384
+ 1763 33403
* 73 33379
* 71 33382
+ 33405 33406
* 76 33373
* 78 33375
+ 33408 33409
+ 33407 33410
+ 33411 33392
+ 1789 33412
= 33404 33413
imp 33414 46
imp 33395 33415
imp 33416 46
imp 33372 33417
imp 33349 33418
imp 33340 33419
imp 33331 33420
all 33421
all 33422
all 33423
all 33424
all 33425
all 33426
all 33427
all 33428
all 33429
all 33430
all 33431
all 33432
all 33433
all 33434
all 33435
all 33436
all 33437
all 33438
all 33439
all 33440
all 33441
+ 32824 32657
+ 33443 33158
+ 32841 32487
+ 33444 33445
* 1138 7786
+ 33447 33301
+ 33448 33164
+ 33446 33449
+ 33443 33147
+ 32830 32498
+ 33451 33452
* 15 7786
+ 33454 33294
+ 33455 33154
+ 33453 33456
= 33450 33457
* 24 7138
+ 33459 32657
+ 33130 33460
+ 33461 33158
+ 32498 32841
+ 33463 32487
+ 33462 33464
* 1141 7786
+ 33466 33301
+ 33135 33467
+ 33468 33164
+ 33465 33469
+ 32824 33306
+ 33130 33471
+ 33472 33147
+ 32487 32830
+ 33474 32498
+ 33473 33475
+ 33454 33313
+ 33142 33477
+ 33478 33154
+ 33476 33479
= 33470 33480
imp 33481 46
imp 33458 33482
imp 33483 46
+ 1563 6976
+ 1571 7138
= 33485 33486
+ 1581 6652
+ 1590 6814
= 33488 33489
imp 33490 46
imp 33487 33491
imp 33492 46
+ 1602 6328
+ 1610 6490
= 33494 33495
+ 1620 5954
+ 1629 6166
= 33497 33498
imp 33499 46
imp 33496 33500
imp 33501 46
* 3876 71
+ 33503 1636
+ 33504 1640
+ 33505 7624
* 3876 73
+ 1643 33507
+ 33508 1648
+ 33509 7786
= 33506 33510
* 3876 78
+ 33512 1653
+ 33513 1657
+ 33514 1640
+ 33515 7300
* 3876 76
+ 1661 33517
+ 33518 1666
+ 33519 1648
+ 33520 7462
= 33516 33521
imp 33522 46
imp 33511 33523
imp 33524 46
+ 10140 1690
+ 33526 1694
* 71 33527
+ 10120 1698
+ 33529 1702
* 73 33530
+ 33528 33531
+ 10172 1690
+ 1707 33533
+ 33534 1694
* 76 33535
+ 10120 1715
+ 1714 33537
+ 33538 1702
* 78 33539
+ 33536 33540
+ 33532 33541
+ 1688 33542
* 73 33527
* 71 33530
+ 33544 33545
* 78 33535
* 76 33539
+ 33547 33548
+ 33546 33549
+ 1737 33550
= 33543 33551
* 71 33535
* 73 33539
+ 33553 33554
* 78 33527
* 76 33530
+ 33556 33557
+ 33555 33558
+ 33559 33541
+ 1763 33560
* 73 33535
* 71 33539
+ 33562 33563
* 76 33527
* 78 33530
+ 33565 33566
+ 33564 33567
+ 33568 33549
+ 1789 33569
= 33561 33570
imp 33571 46
imp 33552 33572
imp 33573 46
imp 33525 33574
imp 33502 33575
imp 33493 33576
imp 33484 33577
all 33578
all 33579
all 33580
all 33581
all 33582
all 33583
all 33584
all 33585
all 33586
all 33587
all 33588
all 33589
all 33590
all 33591
all 33592
all 33593
all 33594
all 33595
all 33596
all 33597
all 33598
all 33599
+ 32996 32824
+ 33601 33318
+ 33013 32663
+ 33602 33603
* 1138 7948
+ 33605 33454
+ 33606 33324
+ 33604 33607
+ 33601 33307
+ 33002 32674
+ 33609 33610
* 15 7948
+ 33612 33447
+ 33613 33314
+ 33611 33614
= 33608 33615
* 24 7300
+ 33617 32824
+ 33290 33618
+ 33619 33318
+ 32674 33013
+ 33621 32663
+ 33620 33622
* 1141 7948
+ 33624 33454
+ 33295 33625
+ 33626 33324
+ 33623 33627
+ 32996 33459
+ 33290 33629
+ 33630 33307
+ 32663 33002
+ 33632 32674
+ 33631 33633
+ 33612 33466
+ 33302 33635
+ 33636 33314
+ 33634 33637
= 33628 33638
imp 33639 46
imp 33616 33640
imp 33641 46
+ 1563 7138
+ 1571 7300
= 33643 33644
+ 1581 6814
+ 1590 6976
= 33646 33647
imp 33648 46
imp 33645 33649
imp 33650 46
+ 1602 6490
+ 1610 6652
= 33652 33653
+ 1620 6166
+ 1629 6328
= 33655 33656
imp 33657 46
imp 33654 33658
imp 33659 46
+ 1641 7786
+ 1649 7948
= 33661 33662
+ 1659 7462
+ 1668 7624
= 33664 33665
imp 33666 46
imp 33663 33667
imp 33668 46
imp 33669 1802
imp 33660 33670
imp 33651 33671
imp 33642 33672
all 33673
all 33674
all 33675
all 33676
all 33677
all 33678
all 33679
all 33680
all 33681
all 33682
all 33683
all 33684
all 33685
all 33686
all 33687
all 33688
all 33689
all 33690
all 33691
all 33692
all 33693
all 33694
all 33695
+ 33141 32996
+ 33697 33471
+ 32829 1491
+ 33158 33699
+ 33698 33700
* 1138 8161
+ 33702 33612
+ 33703 33477
+ 33701 33704
+ 33697 33460
+ 32119 1511
+ 33147 33707
+ 33706 33708
* 15 8161
+ 33710 33605
+ 33711 33467
+ 33709 33712
= 33705 33713
* 24 7462
+ 33715 32996
+ 33443 33716
+ 33717 33471
+ 33707 33158
+ 33719 33699
+ 33718 33720
* 1141 8161
+ 33722 33612
+ 33448 33723
+ 33724 33477
+ 33721 33725
+ 33141 33617
+ 33443 33727
+ 33728 33460
+ 33699 33147
+ 33730 33707
+ 33729 33731
+ 33710 33624
+ 33455 33733
+ 33734 33467
+ 33732 33735
= 33726 33736
imp 33737 46
imp 33714 33738
imp 33739 46
+ 1563 7300
+ 1571 7462
= 33741 33742
+ 1581 6976
+ 1590 7138
= 33744 33745
imp 33746 46
imp 33743 33747
imp 33748 46
+ 1602 6652
+ 1610 6814
= 33750 33751
+ 1629 6490
= 1621 33753
imp 33754 46
imp 33752 33755
imp 33756 46
+ 1641 7948
+ 1649 8161
= 33758 33759
+ 1659 7624
+ 1668 7786
= 33761 33762
imp 33763 46
imp 33760 33764
imp 33765 46
imp 33766 1802
imp 33757 33767
imp 33749 33768
imp 33740 33769
all 33770
all 33771
all 33772
all 33773
all 33774
all 33775
all 33776
all 33777
all 33778
all 33779
all 33780
all 33781
all 33782
all 33783
all 33784
all 33785
all 33786
all 33787
all 33788
all 33789
all 33790
all 33791
all 33792
all 33793
+ 33301 33141
+ 33795 33629
+ 33318 1492
+ 33796 33797
* 1138 8323
+ 33799 33710
+ 33800 33635
+ 33798 33801
+ 33795 33618
+ 33307 1512
+ 33803 33804
* 15 8323
+ 33806 33702
+ 33807 33625
+ 33805 33808
= 33802 33809
* 24 7624
+ 33811 33141
+ 33601 33812
+ 33813 33629
+ 1512 33318
+ 33815 1492
+ 33814 33816
* 1141 8323
+ 33818 33710
+ 33606 33819
+ 33820 33635
+ 33817 33821
+ 33301 33715
+ 33601 33823
+ 33824 33618
+ 1492 33307
+ 33826 1512
+ 33825 33827
+ 33806 33722
+ 33613 33829
+ 33830 33625
+ 33828 33831
= 33822 33832
imp 33833 46
imp 33810 33834
imp 33835 46
+ 1563 7462
+ 1571 7624
= 33837 33838
+ 1581 7138
+ 1590 7300
= 33840 33841
imp 33842 46
imp 33839 33843
imp 33844 46
+ 1602 6814
+ 1610 6976
= 33846 33847
imp 33848 1632
imp 33849 46
+ 1641 8161
+ 1649 8323
= 33851 33852
+ 1659 7786
+ 1668 7948
= 33854 33855
imp 33856 46
imp 33853 33857
imp 33858 46
imp 33859 1802
imp 33850 33860
imp 33845 33861
imp 33836 33862
all 33863
all 33864
all 33865
all 33866
all 33867
all 33868
all 33869
all 33870
all 33871
all 33872
all 33873
all 33874
all 33875
all 33876
all 33877
all 33878
all 33879
all 33880
all 33881
all 33882
all 33883
all 33884
all 33885
all 33886
all 33887
+ 33454 33301
+ 33889 33727
+ 32824 1488
+ 33891 1492
+ 33890 33892
* 1138 8485
+ 33894 33806
+ 33895 33733
+ 33893 33896
+ 33889 33716
+ 33459 1508
+ 33899 1512
+ 33898 33900
* 15 8485
+ 33902 33799
+ 33903 33723
+ 33901 33904
= 33897 33905
* 24 7786
+ 33907 33301
+ 33697 33908
+ 33909 33727
+ 1512 33891
+ 33911 1492
+ 33910 33912
* 1141 8485
+ 33914 33806
+ 33703 33915
+ 33916 33733
+ 33913 33917
+ 33454 33811
+ 33697 33919
+ 33920 33716
+ 1492 33899
+ 33922 1512
+ 33921 33923
+ 33902 33818
+ 33711 33925
+ 33926 33723
+ 33924 33927
= 33918 33928
imp 33929 46
imp 33906 33930
imp 33931 46
+ 1563 7624
+ 1571 7786
= 33933 33934
+ 1581 7300
+ 1590 7462
= 33936 33937
imp 33938 46
imp 33935 33939
imp 33940 46
+ 1610 7138
= 1603 33942
imp 33943 1632
imp 33944 46
+ 1641 8323
+ 1649 8485
= 33946 33947
+ 1659 7948
+ 1668 8161
= 33949 33950
imp 33951 46
imp 33948 33952
imp 33953 46
imp 33954 1802
imp 33945 33955
imp 33941 33956
imp 33932 33957
all 33958
all 33959
all 33960
all 33961
all 33962
all 33963
all 33964
all 33965
all 33966
all 33967
all 33968
all 33969
all 33970
all 33971
all 33972
all 33973
all 33974
all 33975
all 33976
all 33977
all 33978
all 33979
all 33980
all 33981
all 33982
all 33983
+ 33612 33454
+ 33985 33823
+ 33986 1493
* 1138 8647
+ 33988 33902
+ 33989 33829
+ 33987 33990
+ 33985 33812
+ 33992 1513
* 15 8647
+ 33994 33894
+ 33995 33819
+ 33993 33996
= 33991 33997
* 24 7948
+ 33999 33454
+ 33795 34000
+ 34001 33823
+ 34002 1530
* 1141 8647
+ 34004 33902
+ 33800 34005
+ 34006 33829
+ 34003 34007
+ 33612 33907
+ 33795 34009
+ 34010 33812
+ 34011 1544
+ 33994 33914
+ 33807 34013
+ 34014 33819
+ 34012 34015
= 34008 34016
imp 34017 46
imp 33998 34018
imp 34019 46
+ 1563 7786
+ 1571 7948
= 34021 34022
+ 1581 7462
+ 1590 7624
= 34024 34025
imp 34026 46
imp 34023 34027
imp 34028 46
+ 1641 8485
+ 1649 8647
= 34030 34031
+ 1659 8161
+ 1668 8323
= 34033 34034
imp 34035 46
imp 34032 34036
imp 34037 46
imp 34038 1802
imp 1634 34039
imp 34029 34040
imp 34020 34041
all 34042
all 34043
all 34044
all 34045
all 34046
all 34047
all 34048
all 34049
all 34050
all 34051
all 34052
all 34053
all 34054
all 34055
all 34056
all 34057
all 34058
all 34059
all 34060
all 34061
all 34062
all 34063
all 34064
all 34065
all 34066
all 34067
all 34068
+ 33710 33612
+ 33454 1484
+ 34070 34071
+ 34072 1493
* 1138 8809
+ 34074 33994
+ 34075 33925
+ 34073 34076
+ 33907 1504
+ 34070 34078
+ 34079 1513
* 15 8809
+ 34081 33988
+ 34082 33915
+ 34080 34083
= 34077 34084
+ 33454 1504
* 24 8161
+ 34087 33612
+ 34086 34088
+ 34089 34071
+ 34090 1530
* 1141 8809
+ 34092 33994
+ 33895 34093
+ 34094 33925
+ 34091 34095
+ 33710 33999
+ 34086 34097
+ 34098 34078
+ 34099 1544
+ 34081 34004
+ 33903 34101
+ 34102 33915
+ 34100 34103
= 34096 34104
imp 34105 46
imp 34085 34106
imp 34107 46
+ 1563 7948
+ 1571 8161
= 34109 34110
+ 1590 7786
= 1582 34112
imp 34113 46
imp 34111 34114
imp 34115 46
+ 1641 8647
+ 1649 8809
= 34117 34118
+ 1659 8323
+ 1668 8485
= 34120 34121
imp 34122 46
imp 34119 34123
imp 34124 46
imp 34125 1802
imp 1634 34126
imp 34116 34127
imp 34108 34128
all 34129
all 34130
all 34131
all 34132
all 34133
all 34134
all 34135
all 34136
all 34137
all 34138
all 34139
all 34140
all 34141
all 34142
all 34143
all 34144
all 34145
all 34146
all 34147
all 34148
all 34149
all 34150
all 34151
all 34152
all 34153
all 34154
all 34155
all 34156
+ 33806 33710
+ 34158 1485
+ 34159 1493
* 1138 8971
+ 34161 34081
+ 34162 34013
+ 34160 34163
+ 34158 1505
+ 34165 1513
* 15 8971
+ 34167 34074
+ 34168 34005
+ 34166 34169
= 34164 34170
* 24 8323
+ 34172 33710
+ 1524 34173
+ 34174 1485
+ 34175 1530
* 1141 8971
+ 34177 34081
+ 33989 34178
+ 34179 34013
+ 34176 34180
+ 33806 34087
+ 1524 34182
+ 34183 1505
+ 34184 1544
+ 34167 34092
+ 33995 34186
+ 34187 34005
+ 34185 34188
= 34181 34189
imp 34190 46
imp 34171 34191
imp 34192 46
+ 1563 8161
+ 1571 8323
= 34194 34195
imp 34196 1593
imp 34197 46
+ 1641 8809
+ 1649 8971
= 34199 34200
+ 1659 8485
+ 1668 8647
= 34202 34203
imp 34204 46
imp 34201 34205
imp 34206 46
imp 34207 1802
imp 1634 34208
imp 34198 34209
imp 34193 34210
all 34211
all 34212
all 34213
all 34214
all 34215
all 34216
all 34217
all 34218
all 34219
all 34220
all 34221
all 34222
all 34223
all 34224
all 34225
all 34226
all 34227
all 34228
all 34229
all 34230
all 34231
all 34232
all 34233
all 34234
all 34235
all 34236
all 34237
all 34238
all 34239
+ 33902 1481
+ 34241 1485
+ 34242 1493
* 1138 9133
+ 34244 34167
+ 34245 34101
+ 34243 34246
+ 34241 1505
+ 34248 1513
* 15 9133
+ 34250 34161
+ 34251 34093
+ 34249 34252
= 34247 34253
* 24 8485
+ 34255 1481
+ 1524 34256
+ 34257 1485
+ 34258 1530
* 1141 9133
+ 34260 34167
+ 34075 34261
+ 34262 34101
+ 34259 34263
+ 33902 1539
+ 1524 34265
+ 34266 1505
+ 34267 1544
+ 34250 34177
+ 34082 34269
+ 34270 34093
+ 34268 34271
= 34264 34272
imp 34273 46
imp 34254 34274
imp 34275 46
+ 1571 8485
= 1564 34277
imp 34278 1593
imp 34279 46
+ 1641 8971
+ 1649 9133
= 34281 34282
+ 1659 8647
+ 1668 8809
= 34284 34285
imp 34286 46
imp 34283 34287
imp 34288 46
imp 34289 1802
imp 1634 34290
imp 34280 34291
imp 34276 34292
all 34293
all 34294
all 34295
all 34296
all 34297
all 34298
all 34299
all 34300
all 34301
all 34302
all 34303
all 34304
all 34305
all 34306
all 34307
all 34308
all 34309
all 34310
all 34311
all 34312
all 34313
all 34314
all 34315
all 34316
all 34317
all 34318
all 34319
all 34320
all 34321
all 34322
* 1138 9295
+ 34324 34250
+ 34325 34186
+ 1494 34326
* 15 9295
+ 34328 34244
+ 34329 34178
+ 1514 34330
= 34327 34331
* 1141 9295
+ 34333 34250
+ 34162 34334
+ 34335 34186
+ 1531 34336
+ 34328 34260
+ 34168 34338
+ 34339 34178
+ 1545 34340
= 34337 34341
imp 34342 46
imp 34332 34343
imp 34344 46
+ 1641 9133
+ 1649 9295
= 34346 34347
+ 1659 8809
+ 1668 8971
= 34349 34350
imp 34351 46
imp 34348 34352
imp 34353 46
imp 34354 1802
imp 1634 34355
imp 1595 34356
imp 34345 34357
all 34358
all 34359
all 34360
all 34361
all 34362
all 34363
all 34364
all 34365
all 34366
all 34367
all 34368
all 34369
all 34370
all 34371
all 34372
all 34373
all 34374
all 34375
all 34376
all 34377
all 34378
all 34379
all 34380
all 34381
all 34382
all 34383
all 34384
all 34385
all 34386
all 34387
all 34388
* 1138 9457
+ 34390 34328
+ 34250 1499
+ 34391 34392
+ 1494 34393
* 15 9457
+ 34395 34324
+ 34260 1519
+ 34396 34397
+ 1514 34398
= 34394 34399
+ 34244 1519
* 1141 9457
+ 34402 34328
+ 34401 34403
+ 34404 34392
+ 1531 34405
+ 34250 1546
+ 34395 34333
+ 34407 34408
+ 34409 34397
+ 1545 34410
= 34406 34411
imp 34412 46
imp 34400 34413
imp 34414 46
+ 1641 9295
+ 1649 9457
= 34416 34417
+ 1668 9133
= 1660 34419
imp 34420 46
imp 34418 34421
imp 34422 46
imp 34423 1802
imp 1634 34424
imp 1595 34425
imp 34415 34426
all 34427
all 34428
all 34429
all 34430
all 34431
all 34432
all 34433
all 34434
all 34435
all 34436
all 34437
all 34438
all 34439
all 34440
all 34441
all 34442
all 34443
all 34444
all 34445
all 34446
all 34447
all 34448
all 34449
all 34450
all 34451
all 34452
all 34453
all 34454
all 34455
all 34456
all 34457
all 34458
* 1138 9619
+ 34460 34395
+ 34461 1500
+ 1494 34462
* 15 9619
+ 34464 34390
+ 34465 1520
+ 1514 34466
= 34463 34467
* 1141 9619
+ 34469 34395
+ 1533 34470
+ 34471 1500
+ 1531 34472
+ 34464 34402
+ 1547 34474
+ 34475 1520
+ 1545 34476
= 34473 34477
imp 34478 46
imp 34468 34479
imp 34480 46
+ 1641 9457
+ 1649 9619
= 34482 34483
imp 34484 1671
imp 34485 46
imp 34486 1802
imp 1634 34487
imp 1595 34488
imp 34481 34489
all 34490
all 34491
all 34492
all 34493
all 34494
all 34495
all 34496
all 34497
all 34498
all 34499
all 34500
all 34501
all 34502
all 34503
all 34504
all 34505
all 34506
all 34507
all 34508
all 34509
all 34510
all 34511
all 34512
all 34513
all 34514
all 34515
all 34516
all 34517
all 34518
all 34519
all 34520
all 34521
all 34522
* 1138 9781
+ 34524 1496
+ 34525 1500
+ 1494 34526
* 15 9781
+ 34528 1516
+ 34529 1520
+ 1514 34530
= 34527 34531
* 1141 9781
+ 34533 1496
+ 1533 34534
+ 34535 1500
+ 1531 34536
+ 34528 1548
+ 1547 34538
+ 34539 1520
+ 1545 34540
= 34537 34541
imp 34542 46
imp 34532 34543
imp 34544 46
+ 1649 9781
= 1642 34546
imp 34547 1671
imp 34548 46
imp 34549 1802
imp 1634 34550
imp 1595 34551
imp 34545 34552
all 34553
all 34554
all 34555
all 34556
all 34557
all 34558
all 34559
all 34560
all 34561
all 34562
all 34563
all 34564
all 34565
all 34566
all 34567
all 34568
all 34569
all 34570
all 34571
all 34572
all 34573
all 34574
all 34575
all 34576
all 34577
all 34578
all 34579
all 34580
all 34581
all 34582
all 34583
all 34584
all 34585
all 34586
mp 2194 3690 3690
spec 1841 3846 34588
spec 34587 3876 34589
spec 34523 3866 34590
spec 34459 3968 34591
spec 34389 3966 34592
spec 34323 3973 34593
spec 34240 3971 34594
spec 34157 3981 34595
spec 34069 3979 34596
spec 33984 3986 34597
spec 33888 3984 34598
spec 33794 8112 34599
spec 33696 604 34600
spec 33600 602 34601
spec 33442 609 34602
spec 33289 607 34603
spec 33129 327 34604
spec 32984 329 34605
spec 32812 332 34606
spec 32645 334 34607
spec 32469 0 34608
spec 32301 3 34609
spec 32107 10 34610
spec 31917 7 34611
spec 31717 341 34612
spec 31529 343 34613
spec 31349 346 34614
spec 31187 348 34615
spec 31025 217 34616
spec 30911 219 34617
spec 30776 222 34618
spec 30653 224 34619
spec 30522 1 34620
spec 30486 4 34621
spec 30451 8 34622
spec 30417 11 34623
mp 10180 34624 3690
mp 24725 34625 3690
mp 8118 34626 3690
mp 24716 34627 3690
mp 4185 30377 34628
intro 34629
mp 4188 28531 34630
intro 34631
mp 4191 27153 34632
intro 34633
mp 4194 25907 34634
intro 34635
mp 4197 24761 34636
intro 34637
mp 24727 24760 34638
intro 34639
mp 24730 24759 34640
intro 34641
mp 24733 24758 34642
intro 34643
mp 24736 24757 34644
intro 34645
mp 24739 24756 34646
intro 34647
mp 24742 24755 34648
intro 34649
mp 24745 24754 34650
intro 34651
mp 24748 24753 34652
intro 34653
mp 24751 24752 34654
intro 34655
mp 24706 24707 34656
intro 34657
mp 24176 24177 34658
intro 34659
mp 23681 23682 34660
intro 34661
mp 23142 23143 34662
intro 34663
mp 22754 22755 34664
intro 34665
mp 22211 22212 34666
intro 34667
mp 21700 21701 34668
intro 34669
mp 21136 21137 34670
intro 34671
mp 20607 20608 34672
intro 34673
mp 20023 20024 34674
intro 34675
mp 19454 19455 34676
intro 34677
mp 18872 18873 34678
intro 34679
mp 18516 18517 34680
intro 34681
mp 18027 18028 34682
intro 34683
mp 17537 17538 34684
intro 34685
mp 17033 17034 34686
intro 34687
mp 16573 16574 34688
intro 34689
mp 16108 16109 34690
intro 34691
mp 15646 15647 34692
intro 34693
mp 15174 15175 34694
intro 34695
mp 14728 14729 34696
intro 34697
mp 14279 14280 34698
intro 34699
mp 13839 13840 34700
intro 34701
mp 13404 13405 34702
intro 34703
mp 13105 13106 34704
intro 34705
mp 12793 12794 34706
intro 34707
mp 12488 12489 34708
intro 34709
mp 12177 12178 34710
intro 34711
mp 11891 11892 34712
intro 34713
mp 11602 11603 34714
intro 34715
mp 11318 11319 34716
intro 34717
mp 11031 11032 34718
intro 34719
mp 10816 10817 34720
intro 34721
mp 10598 10599 34722
intro 34723
mp 10385 10386 34724
intro 34725
intro 34726
+ 10113 10136
+ 6490 32994
+ 34728 34729
+ 10133 10116
+ 6652 32987
+ 34731 34732
= 34730 34733
+ 10136 10133
+ 34735 10136
+ 6166 33017
+ 34736 34737
+ 10116 10113
+ 34739 10116
+ 6328 33006
+ 34740 34741
= 34738 34742
imp 34743 46
imp 34734 34744
imp 34745 46
+ 10164 10109
+ 6490 32310
+ 34747 34748
+ 10150 10129
+ 6652 32303
+ 34750 34751
= 34749 34752
+ 10109 10150
+ 34754 10109
+ 6166 32332
+ 34755 34756
+ 10129 10164
+ 34758 10129
+ 6328 32321
+ 34759 34760
= 34757 34761
imp 34762 46
imp 34753 34763
imp 34764 46
* 1144 3876
+ 10139 34766
* 1144 3866
+ 34768 10143
+ 34767 34769
+ 32330 31918
+ 6490 34771
+ 34770 34772
* 1144 3846
+ 34774 10120
* 1144 3968
+ 10122 34776
+ 34775 34777
+ 32319 31918
+ 6652 34779
+ 34778 34780
= 34773 34781
+ 34777 34767
+ 34783 34769
+ 31946 32302
+ 34785 31918
+ 6166 34786
+ 34784 34787
+ 34769 34775
+ 34789 34777
+ 31935 32302
+ 34791 31918
+ 6328 34792
+ 34790 34793
= 34788 34794
imp 34795 46
imp 34782 34796
imp 34797 46
+ 12004 34774
+ 34766 10122
+ 34799 34800
+ 32498 32108
+ 6652 34802
+ 34801 34803
* 1144 3855
+ 34805 10139
+ 10120 34768
+ 34806 34807
+ 32487 32108
+ 6814 34809
+ 34808 34810
= 34804 34811
+ 34807 34799
+ 34813 34800
+ 32136 32470
+ 34815 32108
+ 6328 34816
+ 34814 34817
+ 34800 34806
+ 34819 34807
+ 32125 32470
+ 34821 32108
+ 6490 34822
+ 34820 34823
= 34818 34824
imp 34825 46
imp 34812 34826
imp 34827 46
+ 30403 30379
+ 6652 32478
+ 34829 34830
+ 30396 30386
+ 6814 32471
+ 34832 34833
= 34831 34834
+ 30379 30396
+ 34836 30379
+ 6328 32500
+ 34837 34838
+ 30386 30403
+ 34840 30386
+ 6490 32489
+ 34841 34842
= 34839 34843
imp 34844 46
imp 34835 34845
imp 34846 46
+ 10132 1037
+ 30381 34848
+ 6652 33139
+ 34849 34850
+ 10112 1043
+ 30388 34852
+ 6814 33132
+ 34853 34854
= 34851 34855
+ 34848 30388
+ 34857 34848
+ 6328 33162
+ 34858 34859
+ 34852 30381
+ 34861 34852
+ 6490 33151
+ 34862 34863
= 34860 34864
imp 34865 46
imp 34856 34866
imp 34867 46
+ 30381 34852
+ 30380 34869
+ 34870 12944
+ 30388 34848
+ 30387 34872
+ 34873 12947
= 34871 34874
+ 34848 30381
+ 34876 34852
+ 30398 34877
+ 34878 12952
+ 34852 30388
+ 34880 34848
+ 30405 34881
+ 34882 12956
= 34879 34883
imp 34884 46
imp 34875 34885
imp 34886 46
imp 34868 34887
imp 34847 34888
imp 34828 34889
+ 11997 34805
+ 34891 34775
+ 32674 32302
+ 6814 34893
+ 34892 34894
* 1144 4334
+ 34896 12004
+ 34897 34767
+ 32663 32302
+ 6976 34899
+ 34898 34900
= 34895 34901
+ 34767 34891
+ 34903 34775
+ 32330 32646
+ 34905 32302
+ 6490 34906
+ 34904 34907
+ 34775 34897
+ 34909 34767
+ 32319 32646
+ 34911 32302
+ 6652 34912
+ 34910 34913
= 34908 34914
imp 34915 46
imp 34902 34916
imp 34917 46
+ 30436 10164
+ 6814 32654
+ 34919 34920
+ 30429 10150
+ 6976 32647
+ 34922 34923
= 34921 34924
+ 10164 30429
+ 34926 10164
+ 6490 32676
+ 34927 34928
+ 10150 30436
+ 34930 10150
+ 6652 32665
+ 34931 34932
= 34929 34933
imp 34934 46
imp 34925 34935
imp 34936 46
+ 10109 1038
+ 6814 33299
+ 34938 34939
+ 10129 1044
+ 6976 33292
+ 34941 34942
= 34940 34943
+ 1038 10129
+ 34945 1038
+ 6490 33322
+ 34946 34947
+ 1044 10109
+ 34949 1044
+ 6652 33311
+ 34950 34951
= 34948 34952
imp 34953 46
imp 34944 34954
imp 34955 46
+ 10109 1044
+ 30419 34957
+ 34958 12632
+ 10129 1038
+ 30423 34960
+ 34961 12634
= 34959 34962
+ 1038 10109
+ 34964 1044
+ 30431 34965
+ 34966 12638
+ 1044 10129
+ 34968 1038
+ 30438 34969
+ 34970 12641
= 34967 34971
imp 34972 46
imp 34963 34973
imp 34974 46
imp 34956 34975
imp 34937 34976
imp 34918 34977
all 34978
+ 11709 34896
+ 34980 34806
+ 32841 32470
+ 6976 34982
+ 34981 34983
* 1144 4496
+ 34985 11997
+ 34986 34799
+ 32830 32470
+ 7138 34988
+ 34987 34989
= 34984 34990
+ 34799 34980
+ 34992 34806
+ 32498 32813
+ 34994 32470
+ 6652 34995
+ 34993 34996
+ 34806 34986
+ 34998 34799
+ 32487 32813
+ 35000 32470
+ 6814 35001
+ 34999 35002
= 34997 35003
imp 35004 46
imp 34991 35005
imp 35006 46
+ 30470 30403
+ 6976 32821
+ 35008 35009
+ 30463 30396
+ 7138 32814
+ 35011 35012
= 35010 35013
+ 30403 30463
+ 35015 30403
+ 6652 32843
+ 35016 35017
+ 30396 30470
+ 35019 30396
+ 6814 32832
+ 35020 35021
= 35018 35022
imp 35023 46
imp 35014 35024
imp 35025 46
+ 10105 1056
+ 35027 1038
+ 6976 33452
+ 35028 35029
+ 10163 1034
+ 35031 1044
+ 7138 33445
+ 35032 35033
= 35030 35034
+ 1038 35031
+ 35036 1038
+ 6652 33475
+ 35037 35038
+ 1044 35027
+ 35040 1044
+ 6814 33464
+ 35041 35042
= 35039 35043
imp 35044 46
imp 35035 35045
imp 35046 46
+ 35027 1044
+ 30453 35048
+ 35049 12318
+ 35031 1038
+ 30457 35051
+ 35052 12322
= 35050 35053
+ 1038 35027
+ 35055 1044
+ 30465 35056
+ 35057 12328
+ 1044 35031
+ 35059 1038
+ 30472 35060
+ 35061 12333
= 35058 35062
imp 35063 46
imp 35054 35064
imp 35065 46
imp 35047 35066
imp 35026 35067
imp 35007 35068
all 35069
all 35070
+ 11707 34985
+ 35072 34897
+ 33013 32646
+ 7138 35074
+ 35073 35075
* 1144 4658
+ 35077 11709
+ 35078 34891
+ 33002 32646
+ 7300 35080
+ 35079 35081
= 35076 35082
+ 34891 35072
+ 35084 34897
+ 32674 32985
+ 35086 32646
+ 6814 35087
+ 35085 35088
+ 34897 35078
+ 35090 34891
+ 32663 32985
+ 35092 32646
+ 6976 35093
+ 35091 35094
= 35089 35095
imp 35096 46
imp 35083 35097
imp 35098 46
+ 30505 30436
+ 7138 32993
+ 35100 35101
+ 30498 30429
+ 7300 32986
+ 35103 35104
= 35102 35105
+ 30436 30498
+ 35107 30436
+ 6814 33015
+ 35108 35109
+ 30429 30505
+ 35111 30429
+ 6976 33004
+ 35112 35113
= 35110 35114
imp 35115 46
imp 35106 35116
imp 35117 46
+ 7138 33610
+ 1232 35119
+ 7300 33603
+ 1236 35121
= 35120 35122
+ 6814 33633
+ 1242 35124
+ 6976 33622
+ 1248 35126
= 35125 35127
imp 35128 46
imp 35123 35129
imp 35130 46
+ 30488 1064
+ 35132 12000
+ 30492 1067
+ 35134 12006
= 35133 35135
+ 30500 1072
+ 35137 12013
+ 30507 1076
+ 35139 12019
= 35138 35140
imp 35141 46
imp 35136 35142
imp 35143 46
imp 35131 35144
imp 35118 35145
imp 35099 35146
all 35147
all 35148
all 35149
+ 11420 35077
+ 35151 34986
+ 33158 32813
+ 7300 35153
+ 35152 35154
* 1144 4820
+ 35156 11707
+ 35157 34980
+ 33147 32813
+ 7462 35159
+ 35158 35160
= 35155 35161
+ 34980 35151
+ 35163 34986
+ 32841 33130
+ 35165 32813
+ 6976 35166
+ 35164 35167
+ 34986 35157
+ 35169 34980
+ 32830 33130
+ 35171 32813
+ 7138 35172
+ 35170 35173
= 35168 35174
imp 35175 46
imp 35162 35176
imp 35177 46
+ 10120 1199
+ 30545 35179
+ 7300 33138
+ 35180 35181
+ 30462 1209
+ 30536 35183
+ 7462 33131
+ 35184 35185
= 35182 35186
+ 35179 30536
+ 35188 35179
+ 6976 33160
+ 35189 35190
+ 35183 30545
+ 35192 35183
+ 7138 33149
+ 35193 35194
= 35191 35195
imp 35196 46
imp 35187 35197
imp 35198 46
+ 33147 32841
+ 7300 35200
+ 1232 35201
+ 33158 32830
+ 7462 35203
+ 1236 35204
= 35202 35205
+ 32830 33147
+ 35207 32841
+ 6976 35208
+ 1242 35209
+ 32841 33158
+ 35211 32830
+ 7138 35212
+ 1248 35213
= 35210 35214
imp 35215 46
imp 35206 35216
imp 35217 46
+ 30523 35179
+ 35219 1064
+ 35220 30527
+ 30523 35183
+ 35222 1067
+ 35223 30532
= 35221 35224
+ 10120 1209
+ 35226 30536
+ 35227 35179
+ 35228 1072
+ 35229 30543
+ 35226 30545
+ 35231 35183
+ 35232 1076
+ 35233 30552
= 35230 35234
imp 35235 46
imp 35225 35236
imp 35237 46
imp 35218 35238
imp 35199 35239
imp 35178 35240
all 35241
all 35242
all 35243
all 35244
+ 11424 35156
+ 35246 35078
+ 33318 32985
+ 7462 35248
+ 35247 35249
* 1144 4982
+ 35251 11420
+ 35252 35072
+ 33307 32985
+ 7624 35254
+ 35253 35255
= 35250 35256
+ 35072 35246
+ 35258 35078
+ 33013 33290
+ 35260 32985
+ 7138 35261
+ 35259 35262
+ 35078 35252
+ 35264 35072
+ 33002 33290
+ 35266 32985
+ 7300 35267
+ 35265 35268
= 35263 35269
imp 35270 46
imp 35257 35271
imp 35272 46
+ 30676 1200
+ 7462 33298
+ 35274 35275
+ 30667 1210
+ 7624 33291
+ 35277 35278
= 35276 35279
+ 1200 30667
+ 35281 1200
+ 7138 33320
+ 35282 35283
+ 1210 30676
+ 35285 1210
+ 7300 33309
+ 35286 35287
= 35284 35288
imp 35289 46
imp 35280 35290
imp 35291 46
+ 33307 33013
+ 7462 35293
+ 1232 35294
+ 33318 33002
+ 7624 35296
+ 1236 35297
= 35295 35298
+ 33002 33307
+ 35300 33013
+ 7138 35301
+ 1242 35302
+ 33013 33318
+ 35304 33002
+ 7300 35305
+ 1248 35306
= 35303 35307
imp 35308 46
imp 35299 35309
imp 35310 46
+ 30654 1200
+ 35312 1064
+ 35313 30658
+ 30654 1210
+ 35315 1067
+ 35316 30663
= 35314 35317
+ 1275 30667
+ 35319 1200
+ 35320 1072
+ 35321 30674
+ 1275 30676
+ 35323 1210
+ 35324 1076
+ 35325 30683
= 35322 35326
imp 35327 46
imp 35318 35328
imp 35329 46
imp 35311 35330
imp 35292 35331
imp 35273 35332
all 35333
all 35334
all 35335
all 35336
all 35337
+ 11139 35251
+ 35339 35157
+ 33471 33130
+ 7624 35341
+ 35340 35342
* 1144 5144
+ 35344 11424
+ 35345 35151
+ 33460 33130
+ 7786 35347
+ 35346 35348
= 35343 35349
+ 35151 35339
+ 35351 35157
+ 33158 33443
+ 35353 33130
+ 7300 35354
+ 35352 35355
+ 35157 35345
+ 35357 35151
+ 33147 33443
+ 35359 33130
+ 7462 35360
+ 35358 35361
= 35356 35362
imp 35363 46
imp 35350 35364
imp 35365 46
+ 11709 1196
+ 35367 1200
+ 7624 33451
+ 35368 35369
+ 30791 1206
+ 35371 1210
+ 7786 33444
+ 35372 35373
= 35370 35374
+ 1200 35371
+ 35376 1200
+ 7300 33473
+ 35377 35378
+ 1210 35367
+ 35380 1210
+ 7462 33462
+ 35381 35382
= 35379 35383
imp 35384 46
imp 35375 35385
imp 35386 46
+ 33460 33158
+ 7624 35388
+ 1232 35389
+ 33471 33147
+ 7786 35391
+ 1236 35392
= 35390 35393
+ 33147 33460
+ 35395 33158
+ 7300 35396
+ 1242 35397
+ 33158 33471
+ 35399 33147
+ 7462 35400
+ 1248 35401
= 35398 35402
imp 35403 46
imp 35394 35404
imp 35405 46
+ 11709 1206
+ 35407 1200
+ 35408 1064
+ 35409 30782
+ 35407 1210
+ 35411 1067
+ 35412 30788
= 35410 35413
+ 1275 35371
+ 35415 1200
+ 35416 1072
+ 35417 30800
+ 1275 35367
+ 35419 1210
+ 35420 1076
+ 35421 30810
= 35418 35422
imp 35423 46
imp 35414 35424
imp 35425 46
imp 35406 35426
imp 35387 35427
imp 35366 35428
all 35429
all 35430
all 35431
all 35432
all 35433
all 35434
+ 30923 35344
+ 35436 35252
+ 33629 33290
+ 7786 35438
+ 35437 35439
* 1144 5306
+ 35441 11139
+ 35442 35246
+ 33618 33290
+ 7948 35444
+ 35443 35445
= 35440 35446
+ 35246 35436
+ 35448 35252
+ 33318 33601
+ 35450 33290
+ 7462 35451
+ 35449 35452
+ 35252 35442
+ 35454 35246
+ 33307 33601
+ 35456 33290
+ 7624 35457
+ 35455 35458
= 35453 35459
imp 35460 46
imp 35447 35461
imp 35462 46
+ 7786 33609
+ 1201 35464
+ 7948 33602
+ 1211 35466
= 35465 35467
+ 7462 33631
+ 1217 35469
+ 7624 33620
+ 1223 35471
= 35470 35472
imp 35473 46
imp 35468 35474
imp 35475 46
+ 33618 33318
+ 7786 35477
+ 1232 35478
+ 33629 33307
+ 7948 35480
+ 1236 35481
= 35479 35482
+ 33307 33618
+ 35484 33318
+ 7462 35485
+ 1242 35486
+ 33318 33629
+ 35488 33307
+ 7624 35489
+ 1248 35490
= 35487 35491
imp 35492 46
imp 35483 35493
imp 35494 46
+ 1259 30918
+ 1267 30925
= 35496 35497
+ 1278 30938
+ 1288 30948
= 35499 35500
imp 35501 46
imp 35498 35502
imp 35503 46
imp 35495 35504
imp 35476 35505
imp 35463 35506
all 35507
all 35508
all 35509
all 35510
all 35511
all 35512
all 35513
+ 31037 35441
+ 35344 1148
+ 35515 35516
+ 33727 33443
+ 7948 35518
+ 35517 35519
* 1144 5468
+ 35521 30923
+ 11139 1164
+ 35522 35523
+ 33716 33443
+ 8161 35525
+ 35524 35526
= 35520 35527
+ 35523 35515
+ 35529 35516
+ 33471 33697
+ 35531 33443
+ 7624 35532
+ 35530 35533
+ 35516 35522
+ 35535 35523
+ 33460 33697
+ 35537 33443
+ 7786 35538
+ 35536 35539
= 35534 35540
imp 35541 46
imp 35528 35542
imp 35543 46
+ 7948 33706
+ 1201 35545
+ 8161 33698
+ 1211 35547
= 35546 35548
+ 7624 33729
+ 1217 35550
+ 7786 33718
+ 1223 35552
= 35551 35553
imp 35554 46
imp 35549 35555
imp 35556 46
+ 33716 33471
+ 7948 35558
+ 1232 35559
+ 33727 33460
+ 8161 35561
+ 1236 35562
= 35560 35563
+ 33460 33716
+ 35565 33471
+ 7624 35566
+ 1242 35567
+ 33471 33727
+ 35569 33460
+ 7786 35570
+ 1248 35571
= 35568 35572
imp 35573 46
imp 35564 35574
imp 35575 46
+ 11139 1262
+ 31031 35577
+ 1259 35578
+ 11144 1148
+ 31038 35580
+ 1267 35581
= 35579 35582
+ 11135 1148
+ 35584 31050
+ 35585 35577
+ 1278 35586
+ 11139 1289
+ 35588 31060
+ 35589 35580
+ 1288 35590
= 35587 35591
imp 35592 46
imp 35583 35593
imp 35594 46
imp 35576 35595
imp 35557 35596
imp 35544 35597
all 35598
all 35599
all 35600
all 35601
all 35602
all 35603
all 35604
all 35605
+ 31199 35521
+ 35607 1149
+ 33823 33601
+ 8161 35609
+ 35608 35610
* 1144 5630
+ 35612 31037
+ 35613 1165
+ 33812 33601
+ 8323 35615
+ 35614 35616
= 35611 35617
+ 1165 35607
+ 35619 1149
+ 33629 33795
+ 35621 33601
+ 7786 35622
+ 35620 35623
+ 1149 35613
+ 35625 1165
+ 33618 33795
+ 35627 33601
+ 7948 35628
+ 35626 35629
= 35624 35630
imp 35631 46
imp 35618 35632
imp 35633 46
+ 8161 33803
+ 1201 35635
+ 8323 33796
+ 1211 35637
= 35636 35638
+ 7786 33825
+ 1217 35640
+ 7948 33814
+ 1223 35642
= 35641 35643
imp 35644 46
imp 35639 35645
imp 35646 46
+ 33812 33629
+ 8161 35648
+ 1232 35649
+ 33823 33618
+ 8323 35651
+ 1236 35652
= 35650 35653
+ 33618 33812
+ 35655 33629
+ 7786 35656
+ 1242 35657
+ 33629 33823
+ 35659 33618
+ 7948 35660
+ 1248 35661
= 35658 35662
imp 35663 46
imp 35654 35664
imp 35665 46
+ 31193 1263
+ 1259 35667
+ 31200 1271
+ 1267 35669
= 35668 35670
+ 1280 31212
+ 35672 1263
+ 1278 35673
+ 1290 31222
+ 35675 1271
+ 1288 35676
= 35674 35677
imp 35678 46
imp 35671 35679
imp 35680 46
imp 35666 35681
imp 35647 35682
imp 35634 35683
all 35684
all 35685
all 35686
all 35687
all 35688
all 35689
all 35690
all 35691
all 35692
+ 31361 1145
+ 35694 1149
+ 33919 33697
+ 8323 35696
+ 35695 35697
* 1144 5792
+ 35699 1161
+ 35700 1165
+ 33908 33697
+ 8485 35702
+ 35701 35703
= 35698 35704
+ 1165 35694
+ 35706 1149
+ 33727 33889
+ 35708 33697
+ 7948 35709
+ 35707 35710
+ 1149 35700
+ 35712 1165
+ 33716 33889
+ 35714 33697
+ 8161 35715
+ 35713 35716
= 35711 35717
imp 35718 46
imp 35705 35719
imp 35720 46
+ 8323 33898
+ 1201 35722
+ 8485 33890
+ 1211 35724
= 35723 35725
+ 7948 33921
+ 1217 35727
+ 8161 33910
+ 1223 35729
= 35728 35730
imp 35731 46
imp 35726 35732
imp 35733 46
+ 33908 33727
+ 8323 35735
+ 1232 35736
+ 33919 33716
+ 8485 35738
+ 1236 35739
= 35737 35740
+ 33716 33908
+ 35742 33727
+ 7948 35743
+ 1242 35744
+ 33727 33919
+ 35746 33716
+ 8161 35747
+ 1248 35748
= 35745 35749
imp 35750 46
imp 35741 35751
imp 35752 46
+ 31354 1161
+ 35754 1263
+ 1259 35755
+ 31361 1268
+ 35757 1271
+ 1267 35758
= 35756 35759
+ 31373 1161
+ 1280 35761
+ 35762 1263
+ 1278 35763
+ 31361 1291
+ 1290 35765
+ 35766 1271
+ 1288 35767
= 35764 35768
imp 35769 46
imp 35760 35770
imp 35771 46
imp 35753 35772
imp 35734 35773
imp 35721 35774
all 35775
all 35776
all 35777
all 35778
all 35779
all 35780
all 35781
all 35782
all 35783
all 35784
+ 34009 33795
+ 8485 35786
+ 1150 35787
+ 34000 33795
+ 8647 35789
+ 1166 35790
= 35788 35791
+ 33823 33985
+ 35793 33795
+ 8161 35794
+ 1175 35795
+ 33812 33985
+ 35797 33795
+ 8323 35798
+ 1184 35799
= 35796 35800
imp 35801 46
imp 35792 35802
imp 35803 46
+ 8485 33992
+ 1201 35805
+ 8647 33986
+ 1211 35807
= 35806 35808
+ 8161 34011
+ 1217 35810
+ 8323 34002
+ 1223 35812
= 35811 35813
imp 35814 46
imp 35809 35815
imp 35816 46
+ 34000 33823
+ 8485 35818
+ 1232 35819
+ 34009 33812
+ 8647 35821
+ 1236 35822
= 35820 35823
+ 33812 34000
+ 35825 33823
+ 8161 35826
+ 1242 35827
+ 33823 34009
+ 35829 33812
+ 8323 35830
+ 1248 35831
= 35828 35832
imp 35833 46
imp 35824 35834
imp 35835 46
imp 35836 1299
imp 35817 35837
imp 35804 35838
all 35839
all 35840
all 35841
all 35842
all 35843
all 35844
all 35845
all 35846
all 35847
all 35848
all 35849
+ 33454 1155
+ 34097 35851
+ 8647 35852
+ 1150 35853
+ 34088 35851
+ 8809 35855
+ 1166 35856
= 35854 35857
+ 33454 1176
+ 35859 34070
+ 35860 35851
+ 8323 35861
+ 1175 35862
+ 33907 1155
+ 35864 34070
+ 35865 35851
+ 8485 35866
+ 1184 35867
= 35863 35868
imp 35869 46
imp 35858 35870
imp 35871 46
+ 34070 35864
+ 8647 35873
+ 1201 35874
+ 34070 35859
+ 8809 35876
+ 1211 35877
= 35875 35878
+ 35851 34097
+ 35880 35864
+ 8323 35881
+ 1217 35882
+ 35851 34088
+ 35884 35859
+ 8485 35885
+ 1223 35886
= 35883 35887
imp 35888 46
imp 35879 35889
imp 35890 46
+ 34088 35859
+ 8647 35892
+ 1232 35893
+ 34097 35864
+ 8809 35895
+ 1236 35896
= 35894 35897
+ 35864 34088
+ 35899 35859
+ 8323 35900
+ 1242 35901
+ 35859 34097
+ 35903 35864
+ 8485 35904
+ 1248 35905
= 35902 35906
imp 35907 46
imp 35898 35908
imp 35909 46
imp 35910 1299
imp 35891 35911
imp 35872 35912
all 35913
all 35914
all 35915
all 35916
all 35917
all 35918
all 35919
all 35920
all 35921
all 35922
all 35923
all 35924
+ 34182 1156
+ 8809 35926
+ 1150 35927
+ 34173 1156
+ 8971 35929
+ 1166 35930
= 35928 35931
+ 1177 34158
+ 35933 1156
+ 8485 35934
+ 1175 35935
+ 1186 34158
+ 35937 1156
+ 8647 35938
+ 1184 35939
= 35936 35940
imp 35941 46
imp 35932 35942
imp 35943 46
+ 34158 1186
+ 8809 35945
+ 1201 35946
+ 34158 1177
+ 8971 35948
+ 1211 35949
= 35947 35950
+ 1156 34182
+ 35952 1186
+ 8485 35953
+ 1217 35954
+ 1156 34173
+ 35956 1177
+ 8647 35957
+ 1223 35958
= 35955 35959
imp 35960 46
imp 35951 35961
imp 35962 46
+ 34173 1177
+ 8809 35964
+ 1232 35965
+ 34182 1186
+ 8971 35967
+ 1236 35968
= 35966 35969
+ 1186 34173
+ 35971 1177
+ 8485 35972
+ 1242 35973
+ 1177 34182
+ 35975 1186
+ 8647 35976
+ 1248 35977
= 35974 35978
imp 35979 46
imp 35970 35980
imp 35981 46
imp 35982 1299
imp 35963 35983
imp 35944 35984
all 35985
all 35986
all 35987
all 35988
all 35989
all 35990
all 35991
all 35992
all 35993
all 35994
all 35995
all 35996
all 35997
+ 33902 1152
+ 35999 1156
+ 8971 36000
+ 1150 36001
+ 34255 1168
+ 36003 1156
+ 9133 36004
+ 1166 36005
= 36002 36006
+ 33902 1168
+ 1177 36008
+ 36009 1156
+ 8647 36010
+ 1175 36011
+ 1186 36008
+ 36013 1156
+ 8809 36014
+ 1184 36015
= 36012 36016
imp 36017 46
imp 36007 36018
imp 36019 46
+ 36008 1186
+ 8971 36021
+ 1201 36022
+ 36008 1177
+ 9133 36024
+ 1211 36025
= 36023 36026
+ 1156 35999
+ 36028 1186
+ 8647 36029
+ 1217 36030
+ 1156 36003
+ 36032 1177
+ 8809 36033
+ 1223 36034
= 36031 36035
imp 36036 46
imp 36027 36037
imp 36038 46
+ 36003 1177
+ 8971 36040
+ 1232 36041
+ 35999 1186
+ 9133 36043
+ 1236 36044
= 36042 36045
+ 1186 36003
+ 36047 1177
+ 8647 36048
+ 1242 36049
+ 1177 35999
+ 36051 1186
+ 8809 36052
+ 1248 36053
= 36050 36054
imp 36055 46
imp 36046 36056
imp 36057 46
imp 36058 1299
imp 36039 36059
imp 36020 36060
all 36061
all 36062
all 36063
all 36064
all 36065
all 36066
all 36067
all 36068
all 36069
all 36070
all 36071
all 36072
all 36073
all 36074
+ 9133 1157
+ 1150 36076
+ 9295 1170
+ 1166 36078
= 36077 36079
+ 8809 1180
+ 1175 36081
+ 8971 1188
+ 1184 36083
= 36082 36084
imp 36085 46
imp 36080 36086
imp 36087 46
+ 9133 1202
+ 1201 36089
+ 9295 1212
+ 1211 36091
= 36090 36092
+ 8809 1219
+ 1217 36094
+ 8971 1225
+ 1223 36096
= 36095 36097
imp 36098 46
imp 36093 36099
imp 36100 46
+ 9133 1233
+ 1232 36102
+ 9295 1237
+ 1236 36104
= 36103 36105
+ 8809 1244
+ 1242 36107
+ 8971 1250
+ 1248 36109
= 36108 36110
imp 36111 46
imp 36106 36112
imp 36113 46
imp 36114 1299
imp 36101 36115
imp 36088 36116
all 36117
all 36118
all 36119
all 36120
all 36121
all 36122
all 36123
all 36124
all 36125
all 36126
all 36127
all 36128
all 36129
all 36130
all 36131
+ 9295 1157
+ 1150 36133
+ 9457 1170
+ 1166 36135
= 36134 36136
+ 9133 1188
+ 1184 36138
= 1182 36139
imp 36140 46
imp 36137 36141
imp 36142 46
+ 9295 1202
+ 1201 36144
+ 9457 1212
+ 1211 36146
= 36145 36147
+ 9133 1225
+ 1223 36149
= 1221 36150
imp 36151 46
imp 36148 36152
imp 36153 46
+ 9295 1233
+ 1232 36155
+ 9457 1237
+ 1236 36157
= 36156 36158
+ 9133 1250
+ 1248 36160
= 1246 36161
imp 36162 46
imp 36159 36163
imp 36164 46
imp 36165 1299
imp 36154 36166
imp 36143 36167
all 36168
all 36169
all 36170
all 36171
all 36172
all 36173
all 36174
all 36175
all 36176
all 36177
all 36178
all 36179
all 36180
all 36181
all 36182
all 36183
+ 9457 1157
+ 1150 36185
+ 9619 1170
+ 1166 36187
= 36186 36188
imp 36189 1192
imp 36190 46
+ 9457 1202
+ 1201 36192
+ 9619 1212
+ 1211 36194
= 36193 36195
imp 36196 1229
imp 36197 46
+ 9457 1233
+ 1232 36199
+ 9619 1237
+ 1236 36201
= 36200 36202
imp 36203 1254
imp 36204 46
imp 36205 1299
imp 36198 36206
imp 36191 36207
all 36208
all 36209
all 36210
all 36211
all 36212
all 36213
all 36214
all 36215
all 36216
all 36217
all 36218
all 36219
all 36220
all 36221
all 36222
all 36223
all 36224
+ 9781 1170
+ 1166 36226
= 1159 36227
imp 36228 1192
imp 36229 46
+ 9781 1212
+ 1211 36231
= 1204 36232
imp 36233 1229
imp 36234 46
+ 9781 1237
+ 1236 36236
= 1235 36237
imp 36238 1254
imp 36239 46
imp 36240 1299
imp 36235 36241
imp 36230 36242
all 36243
all 36244
all 36245
all 36246
all 36247
all 36248
all 36249
all 36250
all 36251
all 36252
all 36253
all 36254
all 36255
all 36256
all 36257
all 36258
all 36259
all 36260
spec 1321 6652 34588
spec 36261 6490 36262
spec 36225 6328 36263
spec 36184 6166 36264
spec 36132 5954 36265
spec 36075 5792 36266
spec 35998 5630 36267
spec 35925 5468 36268
spec 35850 3846 36269
spec 35785 3876 36270
spec 35693 3866 36271
spec 35606 3968 36272
spec 35514 3966 36273
spec 35435 3973 36274
spec 35338 3971 36275
spec 35245 3981 36276
spec 35150 3979 36277
spec 35071 3986 36278
spec 34979 3984 36279
spec 34890 8112 36280
mp 34798 36281 3690
mp 34765 36282 3690
mp 34746 36283 3690
mp 10180 34727 36284
intro 36285
intro 24761
intro 36287
mp 8120 3690 36288
intro 36289
dne 36290
mp 8118 36286 36291
intro 36292
intro 24760
intro 36294
mp 8120 3690 36295
intro 36296
dne 36297
mp 61 36293 36298
intro 36299
mp 8121 3690 3690
intro 36301
intro 36302
mp 8123 3690 36303
intro 36304
dne 36305
mp 8121 36300 36306
intro 36307
intro 24759
intro 36309
mp 8123 3690 36310
intro 36311
dne 36312
mp 601 36308 36313
intro 36314
mp 8124 36315 3690
mp 10103 3690 36316
intro 36317
gen 36318
mp 8126 3690 36319
intro 36320
dne 36321
mp 9941 3690 36322
intro 36323
gen 36324
mp 8129 3690 36325
intro 36326
dne 36327
mp 9779 3690 36328
intro 36329
gen 36330
mp 8132 3690 36331
intro 36332
dne 36333
mp 9617 3690 36334
intro 36335
gen 36336
mp 8135 3690 36337
intro 36338
dne 36339
mp 9455 3690 36340
intro 36341
gen 36342
mp 8138 3690 36343
intro 36344
dne 36345
mp 9293 3690 36346
intro 36347
gen 36348
mp 8141 3690 36349
intro 36350
dne 36351
mp 9131 3690 36352
intro 36353
gen 36354
mp 8144 3690 36355
intro 36356
dne 36357
mp 8969 3690 36358
intro 36359
gen 36360
mp 8147 3690 36361
intro 36362
dne 36363
mp 8807 3690 36364
intro 36365
gen 36366
mp 8150 3690 36367
intro 36368
dne 36369
mp 8645 3690 36370
intro 36371
gen 36372
mp 8153 3690 36373
intro 36374
dne 36375
mp 8483 3690 36376
intro 36377
gen 36378
mp 8156 3690 36379
intro 36380
dne 36381
mp 8321 3690 36382
intro 36383
gen 36384
mp 8159 3690 36385
intro 36386
dne 36387
intro 36388
mp 6123 3690 3690
intro 36390
intro 36391
mp 6125 3690 36392
intro 36393
dne 36394
mp 6123 36389 36395
intro 36396
mp 6125 3690 36295
intro 36398
dne 36399
mp 61 36397 36400
intro 36401
mp 6126 3690 3690
intro 36403
intro 36404
mp 6128 3690 36405
intro 36406
dne 36407
mp 6126 36402 36408
intro 36409
mp 6128 3690 36310
intro 36411
dne 36412
mp 601 36410 36413
intro 36414
mp 6129 36415 3690
mp 8108 3690 36416
intro 36417
gen 36418
mp 6131 3690 36419
intro 36420
dne 36421
mp 7946 3690 36422
intro 36423
gen 36424
mp 6134 3690 36425
intro 36426
dne 36427
mp 7784 3690 36428
intro 36429
gen 36430
mp 6137 3690 36431
intro 36432
dne 36433
mp 7622 3690 36434
intro 36435
gen 36436
mp 6140 3690 36437
intro 36438
dne 36439
mp 7460 3690 36440
intro 36441
gen 36442
mp 6143 3690 36443
intro 36444
dne 36445
mp 7298 3690 36446
intro 36447
gen 36448
mp 6146 3690 36449
intro 36450
dne 36451
mp 7136 3690 36452
intro 36453
gen 36454
mp 6149 3690 36455
intro 36456
dne 36457
mp 6974 3690 36458
intro 36459
gen 36460
mp 6152 3690 36461
intro 36462
dne 36463
mp 6812 3690 36464
intro 36465
gen 36466
mp 6155 3690 36467
intro 36468
dne 36469
mp 6650 3690 36470
intro 36471
gen 36472
mp 6158 3690 36473
intro 36474
dne 36475
mp 6488 3690 36476
intro 36477
gen 36478
mp 6161 3690 36479
intro 36480
dne 36481
mp 6326 3690 36482
intro 36483
gen 36484
mp 6164 3690 36485
intro 36486
dne 36487
intro 36488
mp 614 3690 3690
intro 36490
intro 36491
mp 616 3690 36492
intro 36493
dne 36494
mp 614 36489 36495
intro 36496
mp 616 3690 36295
intro 36498
dne 36499
mp 61 36497 36500
intro 36501
mp 617 3690 3690
intro 36503
intro 36504
mp 619 3690 36505
intro 36506
dne 36507
mp 617 36502 36508
intro 36509
mp 619 3690 36310
intro 36511
dne 36512
mp 601 36510 36513
intro 36514
mp 620 36515 3690
mp 6114 3690 36516
intro 36517
gen 36518
mp 622 3690 36519
intro 36520
dne 36521
mp 5952 3690 36522
intro 36523
gen 36524
mp 625 3690 36525
intro 36526
dne 36527
mp 5790 3690 36528
intro 36529
gen 36530
mp 628 3690 36531
intro 36532
dne 36533
mp 5628 3690 36534
intro 36535
gen 36536
mp 631 3690 36537
intro 36538
dne 36539
mp 5466 3690 36540
intro 36541
gen 36542
mp 634 3690 36543
intro 36544
dne 36545
mp 5304 3690 36546
intro 36547
gen 36548
mp 637 3690 36549
intro 36550
dne 36551
mp 5142 3690 36552
intro 36553
gen 36554
mp 640 3690 36555
intro 36556
dne 36557
mp 4980 3690 36558
intro 36559
gen 36560
mp 643 3690 36561
intro 36562
dne 36563
mp 4818 3690 36564
intro 36565
gen 36566
mp 646 3690 36567
intro 36568
dne 36569
mp 4656 3690 36570
intro 36571
gen 36572
mp 649 3690 36573
intro 36574
dne 36575
mp 4494 3690 36576
intro 36577
gen 36578
mp 652 3690 36579
intro 36580
dne 36581
mp 4332 3690 36582
intro 36583
gen 36584
mp 655 3690 36585
intro 36586
dne 36587
intro 36588
mp 3683 3690 3690
intro 36590
intro 36591
mp 3685 3690 36592
intro 36593
dne 36594
mp 3683 36589 36595
intro 36596
mp 980 3690 3690
intro 36598
intro 36599
mp 3685 3690 36600
intro 36601
dne 36602
mp 980 36597 36603
intro 36604
mp 3686 3690 3690
intro 36606
intro 36607
mp 3688 3690 36608
intro 36609
dne 36610
mp 3686 36605 36611
intro 36612
mp 656 3690 3690
intro 36614
intro 36615
mp 3688 3690 36616
intro 36617
dne 36618
mp 656 36613 36619
intro 36620
mp 3689 36621 3690
intro 36622
= 686 328
= 330 333
imp 36625 46
imp 36624 36626
imp 36627 46
imp 36628 46
= 335 692
= 693 695
imp 36631 46
imp 36630 36632
imp 36633 46
imp 36634 46
= 696 2247
= 2248 2250
imp 36637 46
imp 36636 36638
imp 36639 46
imp 36640 46
+ 754 365
+ 386 368
+ 36642 36643
+ 36644 22532
+ 36645 15
+ 736 342
+ 404 347
+ 36647 36648
+ 36649 22538
+ 36650 24
= 36646 36651
+ 366 400
+ 706 403
+ 36653 36654
+ 36655 36643
+ 36656 22547
+ 36657 15
+ 344 382
+ 722 385
+ 36659 36660
+ 36661 36648
+ 36662 22555
+ 36663 15
= 36658 36664
imp 36665 46
imp 36652 36666
imp 36667 46
imp 36668 46
all 36669
imp 36670 46
imp 36671 46
all 36672
imp 36673 46
imp 36674 46
all 36675
imp 36676 46
imp 36677 46
all 36678
imp 36679 46
imp 36680 46
all 36681
imp 36682 46
imp 36683 46
all 36684
imp 36685 46
imp 36686 46
all 36687
imp 36688 46
imp 36689 46
all 36690
imp 36691 46
+ 36644 22423
+ 36693 15
+ 36649 22426
+ 36695 24
= 36694 36696
+ 36656 22431
+ 36698 15
+ 36662 22435
+ 36700 15
= 36699 36701
imp 36702 46
imp 36697 36703
imp 36704 46
imp 36705 46
all 36706
imp 36707 46
imp 36708 46
all 36709
imp 36710 46
imp 36711 46
all 36712
imp 36713 46
imp 36714 46
all 36715
imp 36716 46
imp 36717 46
all 36718
imp 36719 46
imp 36720 46
all 36721
imp 36722 46
imp 36723 46
all 36724
imp 36725 46
imp 36726 46
all 36727
imp 36728 46
+ 401 2387
+ 2401 2390
+ 36730 36731
+ 36732 22423
+ 36733 15
+ 383 2378
+ 2411 2381
+ 36735 36736
+ 36737 22426
+ 36738 24
= 36734 36739
+ 2388 2407
+ 349 2410
+ 36741 36742
+ 36743 36731
+ 36744 22431
+ 36745 15
+ 2379 2397
+ 369 2400
+ 36747 36748
+ 36749 36736
+ 36750 22435
+ 36751 15
= 36746 36752
imp 36753 46
imp 36740 36754
imp 36755 46
imp 36756 46
all 36757
imp 36758 46
imp 36759 46
all 36760
imp 36761 46
imp 36762 46
all 36763
imp 36764 46
imp 36765 46
all 36766
imp 36767 46
imp 36768 46
all 36769
imp 36770 46
imp 36771 46
all 36772
imp 36773 46
imp 36774 46
all 36775
imp 36776 46
imp 36777 46
all 36778
imp 36779 46
+ 458 1347
+ 1377 1373
+ 36781 36782
+ 36783 4
* 71 224
+ 36785 2541
+ 1348 1358
+ 36786 36787
+ 36788 1
= 36784 36789
+ 2533 1364
* 73 224
+ 36792 1367
+ 36791 36793
+ 36794 36782
+ 36795 11
+ 1356 2515
* 78 224
+ 36798 1355
+ 36797 36799
+ 36800 36787
+ 36801 8
= 36796 36802
imp 36803 46
imp 36790 36804
imp 36805 46
+ 512 244
+ 266 247
+ 36807 36808
+ 36809 0
+ 503 228
+ 284 231
+ 36811 36812
+ 36813 76
= 36810 36814
+ 245 280
+ 489 283
+ 36816 36817
+ 36818 36808
+ 36819 7
+ 229 262
+ 497 265
+ 36821 36822
+ 36823 36812
+ 36824 3
= 36820 36825
imp 36826 46
imp 36815 36827
imp 36828 46
imp 36829 46
imp 36806 36830
imp 36831 46
imp 36832 46
all 36833
imp 36834 46
imp 36835 46
all 36836
imp 36837 46
imp 36838 46
all 36839
imp 36840 46
imp 36841 46
all 36842
imp 36843 46
+ 551 2512
+ 2542 2538
+ 36845 36846
* 359 36847
* 334 71
+ 473 36849
+ 2513 2523
+ 36850 36851
* 327 36852
+ 36848 36853
* 334 73
+ 36855 2529
+ 464 2532
+ 36856 36857
+ 36858 36846
* 332 36859
* 334 78
+ 2521 36861
+ 450 2520
+ 36862 36863
+ 36864 36851
* 329 36865
+ 36860 36866
+ 36854 36867
+ 26322 20771
+ 3430 3433
+ 36869 36870
+ 36868 36871
* 327 36847
* 359 36852
+ 36873 36874
* 329 36859
* 332 36865
+ 36876 36877
+ 36875 36878
+ 26327 3429
+ 3450 3464
+ 36880 36881
+ 36879 36882
= 36872 36883
* 359 36859
* 327 36865
+ 36885 36886
* 329 36847
* 332 36852
+ 36888 36889
+ 36887 36890
+ 36891 36867
+ 3415 20761
+ 26317 3414
+ 36893 36894
+ 36895 36870
+ 36892 36896
* 327 36859
* 359 36865
+ 36898 36899
* 332 36847
* 329 36852
+ 36901 36902
+ 36900 36903
+ 36904 36878
+ 20766 3447
+ 26313 3466
+ 36906 36907
+ 36908 36881
+ 36905 36909
= 36897 36910
imp 36911 46
imp 36884 36912
imp 36913 46
+ 14 604
+ 23 880
= 36915 36916
+ 34 609
+ 43 602
= 36918 36919
imp 36920 46
imp 36917 36921
imp 36922 46
imp 36923 46
imp 61 36924
imp 36925 46
imp 36926 46
imp 601 36927
imp 36928 46
imp 36929 46
all 36930
imp 36931 46
imp 36932 46
all 36933
imp 36934 46
imp 36935 46
all 36936
imp 36937 46
imp 36938 46
all 36939
imp 36940 46
imp 36941 46
all 36942
imp 36943 46
imp 36944 46
all 36945
imp 36946 46
imp 36947 46
all 36948
imp 36949 46
imp 36950 46
all 36951
imp 36952 46
imp 36953 46
all 36954
imp 36955 46
imp 36956 46
all 36957
imp 36958 46
imp 36959 46
all 36960
imp 36961 46
imp 36962 46
all 36963
imp 36964 46
+ 14 341
+ 23 607
= 36966 36967
+ 34 346
+ 43 343
= 36969 36970
imp 36971 46
imp 36968 36972
imp 36973 46
imp 36974 46
imp 61 36975
imp 36976 46
imp 36977 46
imp 601 36978
imp 36979 46
imp 36980 46
all 36981
imp 36982 46
imp 36983 46
all 36984
imp 36985 46
imp 36986 46
all 36987
imp 36988 46
imp 36989 46
all 36990
imp 36991 46
imp 36992 46
all 36993
imp 36994 46
imp 36995 46
all 36996
imp 36997 46
imp 36998 46
all 36999
imp 37000 46
imp 37001 46
all 37002
imp 37003 46
imp 37004 46
all 37005
imp 37006 46
imp 37007 46
all 37008
imp 37009 46
imp 37010 46
all 37011
imp 37012 46
imp 37013 46
all 37014
imp 37015 46
+ 14 352
+ 23 348
= 37017 37018
+ 34 357
+ 43 354
= 37020 37021
imp 37022 46
imp 37019 37023
imp 37024 46
imp 37025 46
imp 61 37026
imp 37027 46
imp 37028 46
imp 601 37029
imp 37030 46
imp 37031 46
all 37032
imp 37033 46
imp 37034 46
all 37035
imp 37036 46
imp 37037 46
all 37038
imp 37039 46
imp 37040 46
all 37041
imp 37042 46
imp 37043 46
all 37044
imp 37045 46
imp 37046 46
all 37047
imp 37048 46
imp 37049 46
all 37050
imp 37051 46
imp 37052 46
all 37053
imp 37054 46
imp 37055 46
all 37056
imp 37057 46
imp 37058 46
all 37059
imp 37060 46
imp 37061 46
all 37062
imp 37063 46
imp 37064 46
all 37065
imp 37066 46
imp 37067 46
imp 37016 37068
imp 37069 46
imp 37070 46
imp 36965 37071
imp 37072 46
imp 36914 37073
imp 20231 37074
imp 36844 37075
imp 36780 37076
imp 36729 37077
imp 36692 37078
imp 36641 37079
imp 36635 37080
imp 36629 37081
imp 331 46
imp 687 37083
imp 37084 46
imp 37085 46
imp 694 46
imp 336 37087
imp 37088 46
imp 37089 46
imp 2249 46
imp 697 37091
imp 37092 46
imp 37093 46
+ 737 405
+ 37095 22006
+ 37096 15
+ 755 387
+ 37098 22012
+ 37099 24
= 37097 37100
+ 345 723
+ 37102 405
+ 37103 22021
+ 37104 15
+ 367 707
+ 37106 387
+ 37107 22029
+ 37108 15
= 37105 37109
imp 37110 46
imp 37101 37111
imp 37112 46
imp 37113 46
all 37114
imp 37115 46
imp 37116 46
all 37117
imp 37118 46
imp 37119 46
all 37120
imp 37121 46
imp 37122 46
all 37123
imp 37124 46
imp 37125 46
all 37126
imp 37127 46
imp 37128 46
all 37129
imp 37130 46
imp 37131 46
all 37132
imp 37133 46
imp 37134 46
all 37135
imp 37136 46
+ 37095 21908
+ 37138 15
+ 37098 21910
+ 37140 24
= 37139 37141
+ 37103 21914
+ 37143 15
+ 37107 21917
+ 37145 15
= 37144 37146
imp 37147 46
imp 37142 37148
imp 37149 46
imp 37150 46
all 37151
imp 37152 46
imp 37153 46
all 37154
imp 37155 46
imp 37156 46
all 37157
imp 37158 46
imp 37159 46
all 37160
imp 37161 46
imp 37162 46
all 37163
imp 37164 46
imp 37165 46
all 37166
imp 37167 46
imp 37168 46
all 37169
imp 37170 46
imp 37171 46
all 37172
imp 37173 46
+ 384 2412
+ 37175 21908
+ 37176 15
+ 402 2402
+ 37178 21910
+ 37179 24
= 37177 37180
+ 2380 370
+ 37182 2412
+ 37183 21914
+ 37184 15
+ 2389 350
+ 37186 2402
+ 37187 21917
+ 37188 15
= 37185 37189
imp 37190 46
imp 37181 37191
imp 37192 46
imp 37193 46
all 37194
imp 37195 46
imp 37196 46
all 37197
imp 37198 46
imp 37199 46
all 37200
imp 37201 46
imp 37202 46
all 37203
imp 37204 46
imp 37205 46
all 37206
imp 37207 46
imp 37208 46
all 37209
imp 37210 46
imp 37211 46
all 37212
imp 37213 46
imp 37214 46
all 37215
imp 37216 46
+ 459 1357
+ 37218 4
+ 451 1349
+ 37220 1
= 37219 37221
* 71 222
+ 37223 36792
+ 2534 37224
+ 37225 1357
+ 37226 11
* 73 222
+ 37228 36785
+ 2543 37229
+ 37230 1349
+ 37231 8
= 37227 37232
imp 37233 46
imp 37222 37234
imp 37235 46
+ 504 285
+ 37237 76
+ 513 267
+ 37239 78
= 37238 37240
+ 230 498
+ 37242 285
+ 37243 7
+ 246 490
+ 37245 267
+ 37246 10
= 37244 37247
imp 37248 46
imp 37241 37249
imp 37250 46
imp 37251 46
imp 37236 37252
imp 37253 46
imp 37254 46
all 37255
imp 37256 46
imp 37257 46
all 37258
imp 37259 46
imp 37260 46
all 37261
imp 37262 46
imp 37263 46
all 37264
imp 37265 46
+ 552 2522
* 357 37267
+ 544 2514
* 359 37269
+ 37268 37270
* 332 71
+ 37272 36855
+ 37273 465
+ 37274 2522
* 329 37275
* 332 73
+ 36849 37277
+ 37278 474
+ 37279 2514
* 327 37280
+ 37276 37281
+ 37271 37282
+ 26379 3465
+ 37283 37284
* 359 37267
* 357 37269
+ 37286 37287
* 327 37275
* 329 37280
+ 37289 37290
+ 37288 37291
+ 26373 3448
+ 37292 37293
= 37285 37294
* 357 37275
* 359 37280
+ 37296 37297
* 327 37267
* 329 37269
+ 37299 37300
+ 37298 37301
+ 37302 37282
+ 20758 26364
+ 37304 3465
+ 37303 37305
* 359 37275
* 357 37280
+ 37307 37308
* 329 37267
* 327 37269
+ 37310 37311
+ 37309 37312
+ 37313 37291
+ 20762 26368
+ 37315 3448
+ 37314 37316
= 37306 37317
imp 37318 46
imp 37295 37319
imp 37320 46
+ 14 880
+ 23 882
= 37322 37323
+ 34 602
+ 43 604
= 37325 37326
imp 37327 46
imp 37324 37328
imp 37329 46
imp 37330 46
imp 61 37331
imp 37332 46
imp 37333 46
imp 601 37334
imp 37335 46
imp 37336 46
all 37337
imp 37338 46
imp 37339 46
all 37340
imp 37341 46
imp 37342 46
all 37343
imp 37344 46
imp 37345 46
all 37346
imp 37347 46
imp 37348 46
all 37349
imp 37350 46
imp 37351 46
all 37352
imp 37353 46
imp 37354 46
all 37355
imp 37356 46
imp 37357 46
all 37358
imp 37359 46
imp 37360 46
all 37361
imp 37362 46
imp 37363 46
all 37364
imp 37365 46
imp 37366 46
all 37367
imp 37368 46
imp 37369 46
all 37370
imp 37371 46
+ 14 607
+ 23 609
= 37373 37374
+ 34 343
+ 43 341
= 37376 37377
imp 37378 46
imp 37375 37379
imp 37380 46
imp 37381 46
imp 61 37382
imp 37383 46
imp 37384 46
imp 601 37385
imp 37386 46
imp 37387 46
all 37388
imp 37389 46
imp 37390 46
all 37391
imp 37392 46
imp 37393 46
all 37394
imp 37395 46
imp 37396 46
all 37397
imp 37398 46
imp 37399 46
all 37400
imp 37401 46
imp 37402 46
all 37403
imp 37404 46
imp 37405 46
all 37406
imp 37407 46
imp 37408 46
all 37409
imp 37410 46
imp 37411 46
all 37412
imp 37413 46
imp 37414 46
all 37415
imp 37416 46
imp 37417 46
all 37418
imp 37419 46
imp 37420 46
all 37421
imp 37422 46
+ 14 348
+ 23 346
= 37424 37425
+ 34 354
+ 43 352
= 37427 37428
imp 37429 46
imp 37426 37430
imp 37431 46
imp 37432 46
imp 61 37433
imp 37434 46
imp 37435 46
imp 601 37436
imp 37437 46
imp 37438 46
all 37439
imp 37440 46
imp 37441 46
all 37442
imp 37443 46
imp 37444 46
all 37445
imp 37446 46
imp 37447 46
all 37448
imp 37449 46
imp 37450 46
all 37451
imp 37452 46
imp 37453 46
all 37454
imp 37455 46
imp 37456 46
all 37457
imp 37458 46
imp 37459 46
all 37460
imp 37461 46
imp 37462 46
all 37463
imp 37464 46
imp 37465 46
all 37466
imp 37467 46
imp 37468 46
all 37469
imp 37470 46
imp 37471 46
all 37472
imp 37473 46
imp 37474 46
imp 37423 37475
imp 37476 46
imp 37477 46
imp 37372 37478
imp 37479 46
imp 37321 37480
imp 19662 37481
imp 37266 37482
imp 37217 37483
imp 37174 37484
imp 37137 37485
imp 37094 37486
imp 37090 37487
imp 37086 37488
all 37489
= 683 685
imp 36624 46
imp 37491 37492
imp 37493 46
imp 37494 46
imp 36630 46
imp 36625 37496
imp 37497 46
imp 37498 46
imp 36636 46
imp 36631 37500
imp 37501 46
imp 37502 46
+ 24495 36660
+ 37504 21481
+ 37505 15
+ 24500 36654
+ 37507 21488
+ 37508 24
= 37506 37509
+ 36642 24490
+ 37511 36660
+ 37512 21498
+ 37513 15
+ 36647 24486
+ 37515 36654
+ 37516 21507
+ 37517 15
= 37514 37518
imp 37519 46
imp 37510 37520
imp 37521 46
imp 37522 46
all 37523
imp 37524 46
imp 37525 46
all 37526
imp 37527 46
imp 37528 46
all 37529
imp 37530 46
imp 37531 46
all 37532
imp 37533 46
imp 37534 46
all 37535
imp 37536 46
imp 37537 46
all 37538
imp 37539 46
imp 37540 46
all 37541
imp 37542 46
imp 37543 46
all 37544
imp 37545 46
+ 37504 21372
+ 37547 15
+ 37507 21376
+ 37549 24
= 37548 37550
+ 37512 21382
+ 37552 15
+ 37516 21387
+ 37554 15
= 37553 37555
imp 37556 46
imp 37551 37557
imp 37558 46
imp 37559 46
all 37560
imp 37561 46
imp 37562 46
all 37563
imp 37564 46
imp 37565 46
all 37566
imp 37567 46
imp 37568 46
all 37569
imp 37570 46
imp 37571 46
all 37572
imp 37573 46
imp 37574 46
all 37575
imp 37576 46
imp 37577 46
all 37578
imp 37579 46
imp 37580 46
all 37581
imp 37582 46
+ 36653 36748
+ 37584 21372
+ 37585 15
+ 36659 36742
+ 37587 21376
+ 37588 24
= 37586 37589
+ 36730 36648
+ 37591 36748
+ 37592 21382
+ 37593 15
+ 36735 36643
+ 37595 36742
+ 37596 21387
+ 37597 15
= 37594 37598
imp 37599 46
imp 37590 37600
imp 37601 46
imp 37602 46
all 37603
imp 37604 46
imp 37605 46
all 37606
imp 37607 46
imp 37608 46
all 37609
imp 37610 46
imp 37611 46
all 37612
imp 37613 46
imp 37614 46
all 37615
imp 37616 46
imp 37617 46
all 37618
imp 37619 46
imp 37620 46
all 37621
imp 37622 46
imp 37623 46
all 37624
imp 37625 46
+ 24327 36786
+ 37627 4
+ 24324 36781
+ 37629 1
= 37628 37630
+ 467 37223
+ 36857 37632
+ 37633 36786
+ 37634 11
* 71 219
+ 37636 449
+ 36863 37637
+ 37638 36781
+ 37639 8
= 37635 37640
imp 37641 46
imp 37631 37642
imp 37643 46
+ 24353 36822
+ 37645 3
+ 24357 36817
+ 37647 73
= 37646 37648
+ 36807 24349
+ 37650 36822
+ 37651 7
+ 36811 24346
+ 37653 36817
+ 37654 10
= 37652 37655
imp 37656 46
imp 37649 37657
imp 37658 46
imp 37659 46
imp 37644 37660
imp 37661 46
imp 37662 46
all 37663
imp 37664 46
imp 37665 46
all 37666
imp 37667 46
imp 37668 46
all 37669
imp 37670 46
imp 37671 46
all 37672
imp 37673 46
+ 24307 36850
* 354 37675
+ 24304 36845
* 357 37677
+ 37676 37678
+ 557 37272
+ 37680 24331
+ 37681 36850
* 327 37682
* 329 71
+ 543 37684
+ 37685 24336
+ 37686 36845
* 359 37687
+ 37683 37688
+ 37679 37689
+ 26415 19637
+ 37691 21288
+ 37690 37692
* 357 37675
* 354 37677
+ 37694 37695
* 359 37682
* 327 37687
+ 37697 37698
+ 37696 37699
+ 26420 20206
+ 37701 21285
+ 37700 37702
= 37693 37703
* 354 37682
* 357 37687
+ 37705 37706
* 359 37675
* 327 37677
+ 37708 37709
+ 37707 37710
+ 37711 37689
+ 26428 20766
+ 20198 37713
+ 37714 21288
+ 37712 37715
* 357 37682
* 354 37687
+ 37717 37718
* 327 37675
* 359 37677
+ 37720 37721
+ 37719 37722
+ 37723 37699
+ 26435 3415
+ 20202 37725
+ 37726 21285
+ 37724 37727
= 37716 37728
imp 37729 46
imp 37704 37730
imp 37731 46
+ 14 882
+ 23 875
= 37733 37734
+ 34 604
+ 43 880
= 37736 37737
imp 37738 46
imp 37735 37739
imp 37740 46
imp 37741 46
imp 61 37742
imp 37743 46
imp 37744 46
imp 601 37745
imp 37746 46
imp 37747 46
all 37748
imp 37749 46
imp 37750 46
all 37751
imp 37752 46
imp 37753 46
all 37754
imp 37755 46
imp 37756 46
all 37757
imp 37758 46
imp 37759 46
all 37760
imp 37761 46
imp 37762 46
all 37763
imp 37764 46
imp 37765 46
all 37766
imp 37767 46
imp 37768 46
all 37769
imp 37770 46
imp 37771 46
all 37772
imp 37773 46
imp 37774 46
all 37775
imp 37776 46
imp 37777 46
all 37778
imp 37779 46
imp 37780 46
all 37781
imp 37782 46
+ 14 609
+ 23 602
= 37784 37785
+ 34 341
+ 43 607
= 37787 37788
imp 37789 46
imp 37786 37790
imp 37791 46
imp 37792 46
imp 61 37793
imp 37794 46
imp 37795 46
imp 601 37796
imp 37797 46
imp 37798 46
all 37799
imp 37800 46
imp 37801 46
all 37802
imp 37803 46
imp 37804 46
all 37805
imp 37806 46
imp 37807 46
all 37808
imp 37809 46
imp 37810 46
all 37811
imp 37812 46
imp 37813 46
all 37814
imp 37815 46
imp 37816 46
all 37817
imp 37818 46
imp 37819 46
all 37820
imp 37821 46
imp 37822 46
all 37823
imp 37824 46
imp 37825 46
all 37826
imp 37827 46
imp 37828 46
all 37829
imp 37830 46
imp 37831 46
all 37832
imp 37833 46
+ 14 346
+ 23 343
= 37835 37836
+ 34 352
+ 43 348
= 37838 37839
imp 37840 46
imp 37837 37841
imp 37842 46
imp 37843 46
imp 61 37844
imp 37845 46
imp 37846 46
imp 601 37847
imp 37848 46
imp 37849 46
all 37850
imp 37851 46
imp 37852 46
all 37853
imp 37854 46
imp 37855 46
all 37856
imp 37857 46
imp 37858 46
all 37859
imp 37860 46
imp 37861 46
all 37862
imp 37863 46
imp 37864 46
all 37865
imp 37866 46
imp 37867 46
all 37868
imp 37869 46
imp 37870 46
all 37871
imp 37872 46
imp 37873 46
all 37874
imp 37875 46
imp 37876 46
all 37877
imp 37878 46
imp 37879 46
all 37880
imp 37881 46
imp 37882 46
all 37883
imp 37884 46
imp 37885 46
imp 37834 37886
imp 37887 46
imp 37888 46
imp 37783 37889
imp 37890 46
imp 37732 37891
imp 19085 37892
imp 37674 37893
imp 37626 37894
imp 37583 37895
imp 37546 37896
imp 37503 37897
imp 37499 37898
imp 37495 37899
all 37900
all 37901
+ 842 20763
+ 850 20759
= 37903 37904
+ 860 20774
+ 869 20769
= 37906 37907
imp 37908 46
imp 37905 37909
imp 37910 46
imp 37911 986
imp 3838 37912
imp 538 37913
imp 445 37914
imp 835 37915
imp 798 37916
imp 701 37917
imp 340 37918
imp 691 37919
all 37920
all 37921
all 37922
+ 348 15
= 37924 682
imp 37491 46
imp 37925 37926
imp 37927 46
imp 37928 46
+ 24487 24243
+ 37930 15
+ 24491 24245
+ 37932 24
= 37931 37933
+ 24497 24249
+ 37935 15
+ 24502 24252
+ 37937 15
= 37936 37938
imp 37939 46
imp 37934 37940
imp 37941 46
imp 37942 46
all 37943
imp 37944 46
imp 37945 46
all 37946
imp 37947 46
imp 37948 46
all 37949
imp 37950 46
imp 37951 46
all 37952
imp 37953 46
imp 37954 46
all 37955
imp 37956 46
imp 37957 46
all 37958
imp 37959 46
imp 37960 46
all 37961
imp 37962 46
imp 37963 46
all 37964
imp 37965 46
+ 24487 22532
+ 37967 15
+ 24491 22538
+ 37969 24
= 37968 37970
+ 24497 22547
+ 37972 15
+ 24502 22555
+ 37974 15
= 37973 37975
imp 37976 46
imp 37971 37977
imp 37978 46
imp 37979 46
all 37980
imp 37981 46
imp 37982 46
all 37983
imp 37984 46
imp 37985 46
all 37986
imp 37987 46
imp 37988 46
all 37989
imp 37990 46
imp 37991 46
all 37992
imp 37993 46
imp 37994 46
all 37995
imp 37996 46
imp 37997 46
all 37998
imp 37999 46
imp 38000 46
all 38001
imp 38002 46
+ 24347 3
+ 24350 0
= 38004 38005
+ 24355 7
+ 24359 10
= 38007 38008
imp 38009 46
imp 38006 38010
imp 38011 46
imp 38012 46
imp 24345 38013
imp 38014 46
imp 38015 46
all 38016
imp 38017 46
imp 38018 46
all 38019
imp 38020 46
imp 38021 46
all 38022
imp 38023 46
imp 38024 46
all 38025
imp 38026 46
+ 26106 15
+ 26109 24
= 38028 38029
+ 26114 15
+ 26118 15
= 38031 38032
imp 38033 46
imp 38030 38034
imp 38035 46
imp 38036 46
all 38037
imp 38038 46
imp 38039 46
all 38040
imp 38041 46
imp 38042 46
all 38043
imp 38044 46
imp 38045 46
all 38046
imp 38047 46
* 348 24305
* 352 24308
+ 38049 38050
* 357 24313
* 354 24318
+ 38052 38053
+ 38051 38054
+ 19628 21
+ 19066 38056
+ 38055 38057
* 352 24305
* 348 24308
+ 38059 38060
* 354 24313
* 357 24318
+ 38062 38063
+ 38061 38064
+ 9 19632
+ 19060 38066
+ 38065 38067
= 38058 38068
* 348 24313
* 352 24318
+ 38070 38071
* 354 24305
* 357 24308
+ 38073 38074
+ 38072 38075
+ 38076 38054
+ 39 19637
+ 19049 38078
+ 38079 38056
+ 38077 38080
* 352 24313
* 348 24318
+ 38082 38083
* 357 24305
* 354 24308
+ 38085 38086
+ 38084 38087
+ 38088 38064
+ 19642 31
+ 19054 38090
+ 38091 38066
+ 38089 38092
= 38081 38093
imp 38094 46
imp 38069 38095
imp 38096 46
+ 14 877
+ 23 3696
= 38098 38099
+ 34 882
+ 43 875
= 38101 38102
imp 38103 46
imp 38100 38104
imp 38105 46
imp 38106 46
imp 61 38107
imp 38108 46
imp 38109 46
imp 601 38110
imp 38111 46
imp 38112 46
all 38113
imp 38114 46
imp 38115 46
all 38116
imp 38117 46
imp 38118 46
all 38119
imp 38120 46
imp 38121 46
all 38122
imp 38123 46
imp 38124 46
all 38125
imp 38126 46
imp 38127 46
all 38128
imp 38129 46
imp 38130 46
all 38131
imp 38132 46
imp 38133 46
all 38134
imp 38135 46
imp 38136 46
all 38137
imp 38138 46
imp 38139 46
all 38140
imp 38141 46
imp 38142 46
all 38143
imp 38144 46
imp 38145 46
all 38146
imp 38147 46
imp 37016 46
imp 36965 38149
imp 38150 46
imp 38151 46
imp 38148 38152
imp 38153 46
imp 38097 38154
imp 38048 38155
imp 38027 38156
imp 36692 38157
imp 38003 38158
imp 37966 38159
imp 36635 38160
imp 36629 38161
imp 37929 38162
all 38163
all 38164
all 38165
all 38166
+ 346 15
= 38168 37924
imp 684 46
imp 38169 38170
imp 38171 46
imp 38172 46
+ 23968 23747
+ 38174 15
+ 23971 23749
+ 38176 24
= 38175 38177
+ 23976 23753
+ 38179 15
+ 23980 23756
+ 38181 15
= 38180 38182
imp 38183 46
imp 38178 38184
imp 38185 46
imp 38186 46
all 38187
imp 38188 46
imp 38189 46
all 38190
imp 38191 46
imp 38192 46
all 38193
imp 38194 46
imp 38195 46
all 38196
imp 38197 46
imp 38198 46
all 38199
imp 38200 46
imp 38201 46
all 38202
imp 38203 46
imp 38204 46
all 38205
imp 38206 46
imp 38207 46
all 38208
imp 38209 46
+ 23968 22006
+ 38211 15
+ 23971 22012
+ 38213 24
= 38212 38214
+ 23976 22021
+ 38216 15
+ 23980 22029
+ 38218 15
= 38217 38219
imp 38220 46
imp 38215 38221
imp 38222 46
imp 38223 46
all 38224
imp 38225 46
imp 38226 46
all 38227
imp 38228 46
imp 38229 46
all 38230
imp 38231 46
imp 38232 46
all 38233
imp 38234 46
imp 38235 46
all 38236
imp 38237 46
imp 38238 46
all 38239
imp 38240 46
imp 38241 46
all 38242
imp 38243 46
imp 38244 46
all 38245
imp 38246 46
+ 23842 3
+ 23844 0
= 38248 38249
+ 23848 7
+ 23851 10
= 38251 38252
imp 38253 46
imp 38250 38254
imp 38255 46
imp 38256 46
imp 23841 38257
imp 38258 46
imp 38259 46
all 38260
imp 38261 46
imp 38262 46
all 38263
imp 38264 46
imp 38265 46
all 38266
imp 38267 46
imp 38268 46
all 38269
imp 38270 46
+ 26159 15
+ 26161 24
= 38272 38273
+ 26165 15
+ 26168 15
= 38275 38276
imp 38277 46
imp 38274 38278
imp 38279 46
imp 38280 46
all 38281
imp 38282 46
imp 38283 46
all 38284
imp 38285 46
imp 38286 46
all 38287
imp 38288 46
imp 38289 46
all 38290
imp 38291 46
* 346 23804
* 348 23806
+ 38293 38294
* 354 23812
* 352 23817
+ 38296 38297
+ 38295 38298
+ 3819 22
+ 38299 38300
* 348 23804
* 346 23806
+ 38302 38303
* 352 23812
* 354 23817
+ 38305 38306
+ 38304 38307
+ 3810 13
+ 38308 38309
= 38301 38310
* 346 23812
* 348 23817
+ 38312 38313
* 352 23804
* 354 23806
+ 38315 38316
+ 38314 38317
+ 38318 38298
+ 3793 41
+ 38320 22
+ 38319 38321
* 348 23812
* 346 23817
+ 38323 38324
* 354 23804
* 352 23806
+ 38326 38327
+ 38325 38328
+ 38329 38307
+ 3801 32
+ 38331 13
+ 38330 38332
= 38322 38333
imp 38334 46
imp 38311 38335
imp 38336 46
+ 14 3696
+ 23 3697
= 38338 38339
+ 34 875
+ 43 877
= 38341 38342
imp 38343 46
imp 38340 38344
imp 38345 46
imp 38346 46
imp 61 38347
imp 38348 46
imp 38349 46
imp 601 38350
imp 38351 46
imp 38352 46
all 38353
imp 38354 46
imp 38355 46
all 38356
imp 38357 46
imp 38358 46
all 38359
imp 38360 46
imp 38361 46
all 38362
imp 38363 46
imp 38364 46
all 38365
imp 38366 46
imp 38367 46
all 38368
imp 38369 46
imp 38370 46
all 38371
imp 38372 46
imp 38373 46
all 38374
imp 38375 46
imp 38376 46
all 38377
imp 38378 46
imp 38379 46
all 38380
imp 38381 46
imp 38382 46
all 38383
imp 38384 46
imp 38385 46
all 38386
imp 38387 46
imp 37423 46
imp 37372 38389
imp 38390 46
imp 38391 46
imp 38388 38392
imp 38393 46
imp 38337 38394
imp 38292 38395
imp 38271 38396
imp 37137 38397
imp 38247 38398
imp 38210 38399
imp 37090 38400
imp 37086 38401
imp 38173 38402
all 38403
all 38404
all 38405
all 38406
all 38407
+ 343 15
= 38409 38168
imp 37925 46
imp 38410 38411
imp 38412 46
imp 38413 46
+ 23458 23212
+ 38415 15
+ 23462 23214
+ 38417 24
= 38416 38418
+ 23468 23218
+ 38420 15
+ 23473 23221
+ 38422 15
= 38421 38423
imp 38424 46
imp 38419 38425
imp 38426 46
imp 38427 46
all 38428
imp 38429 46
imp 38430 46
all 38431
imp 38432 46
imp 38433 46
all 38434
imp 38435 46
imp 38436 46
all 38437
imp 38438 46
imp 38439 46
all 38440
imp 38441 46
imp 38442 46
all 38443
imp 38444 46
imp 38445 46
all 38446
imp 38447 46
imp 38448 46
all 38449
imp 38450 46
+ 23458 21481
+ 38452 15
+ 23462 21488
+ 38454 24
= 38453 38455
+ 23468 21498
+ 38457 15
+ 23473 21507
+ 38459 15
= 38458 38460
imp 38461 46
imp 38456 38462
imp 38463 46
imp 38464 46
all 38465
imp 38466 46
imp 38467 46
all 38468
imp 38469 46
imp 38470 46
all 38471
imp 38472 46
imp 38473 46
all 38474
imp 38475 46
imp 38476 46
all 38477
imp 38478 46
imp 38479 46
all 38480
imp 38481 46
imp 38482 46
all 38483
imp 38484 46
imp 38485 46
all 38486
imp 38487 46
+ 23320 3
+ 23323 0
= 38489 38490
+ 23328 7
+ 23332 10
= 38492 38493
imp 38494 46
imp 38491 38495
imp 38496 46
imp 38497 46
imp 23318 38498
imp 38499 46
imp 38500 46
all 38501
imp 38502 46
imp 38503 46
all 38504
imp 38505 46
imp 38506 46
all 38507
imp 38508 46
imp 38509 46
all 38510
imp 38511 46
+ 26209 15
+ 26212 24
= 38513 38514
+ 26217 15
+ 26221 15
= 38516 38517
imp 38518 46
imp 38515 38519
imp 38520 46
imp 38521 46
all 38522
imp 38523 46
imp 38524 46
all 38525
imp 38526 46
imp 38527 46
all 38528
imp 38529 46
imp 38530 46
all 38531
imp 38532 46
* 343 23275
* 346 23278
+ 38534 38535
* 352 23284
* 348 23289
+ 38537 38538
+ 38536 38539
+ 17 3789
+ 38541 22
+ 38540 38542
* 346 23275
* 343 23278
+ 38544 38545
* 348 23284
* 352 23289
+ 38547 38548
+ 38546 38549
+ 3796 5
+ 38551 13
+ 38550 38552
= 38543 38553
* 343 23284
* 346 23289
+ 38555 38556
* 348 23275
* 352 23278
+ 38558 38559
+ 38557 38560
+ 38561 38539
+ 36 3806
+ 38563 41
+ 38564 22
+ 38562 38565
* 346 23284
* 343 23289
+ 38567 38568
* 352 23275
* 348 23278
+ 38570 38571
+ 38569 38572
+ 38573 38549
+ 3814 28
+ 38575 32
+ 38576 13
+ 38574 38577
= 38566 38578
imp 38579 46
imp 38554 38580
imp 38581 46
+ 14 3697
+ 23 3693
= 38583 38584
+ 34 877
+ 43 3696
= 38586 38587
imp 38588 46
imp 38585 38589
imp 38590 46
imp 38591 46
imp 61 38592
imp 38593 46
imp 38594 46
imp 601 38595
imp 38596 46
imp 38597 46
all 38598
imp 38599 46
imp 38600 46
all 38601
imp 38602 46
imp 38603 46
all 38604
imp 38605 46
imp 38606 46
all 38607
imp 38608 46
imp 38609 46
all 38610
imp 38611 46
imp 38612 46
all 38613
imp 38614 46
imp 38615 46
all 38616
imp 38617 46
imp 38618 46
all 38619
imp 38620 46
imp 38621 46
all 38622
imp 38623 46
imp 38624 46
all 38625
imp 38626 46
imp 38627 46
all 38628
imp 38629 46
imp 38630 46
all 38631
imp 38632 46
imp 37834 46
imp 37783 38634
imp 38635 46
imp 38636 46
imp 38633 38637
imp 38638 46
imp 38582 38639
imp 38533 38640
imp 38512 38641
imp 37546 38642
imp 38488 38643
imp 38451 38644
imp 37499 38645
imp 37495 38646
imp 38414 38647
all 38648
all 38649
all 38650
all 38651
all 38652
all 38653
+ 341 15
= 38655 38409
imp 38169 46
imp 38656 38657
imp 38658 46
imp 38659 46
+ 22938 22825
+ 38661 15
+ 22943 22827
+ 38663 24
= 38662 38664
+ 22950 22831
+ 38666 15
+ 22956 22834
+ 38668 15
= 38667 38669
imp 38670 46
imp 38665 38671
imp 38672 46
imp 38673 46
all 38674
imp 38675 46
imp 38676 46
all 38677
imp 38678 46
imp 38679 46
all 38680
imp 38681 46
imp 38682 46
all 38683
imp 38684 46
imp 38685 46
all 38686
imp 38687 46
imp 38688 46
all 38689
imp 38690 46
imp 38691 46
all 38692
imp 38693 46
imp 38694 46
all 38695
imp 38696 46
+ 22938 715
+ 38698 15
+ 22943 731
+ 38700 24
= 38699 38701
+ 22950 750
+ 38703 15
+ 22956 768
+ 38705 15
= 38704 38706
imp 38707 46
imp 38702 38708
imp 38709 46
imp 38710 46
all 38711
imp 38712 46
imp 38713 46
all 38714
imp 38715 46
imp 38716 46
all 38717
imp 38718 46
imp 38719 46
all 38720
imp 38721 46
imp 38722 46
all 38723
imp 38724 46
imp 38725 46
all 38726
imp 38727 46
imp 38728 46
all 38729
imp 38730 46
imp 38731 46
all 38732
imp 38733 46
+ 2451 3
+ 2460 0
= 38735 38736
+ 2471 7
+ 2481 10
= 38738 38739
imp 38740 46
imp 38737 38741
imp 38742 46
imp 38743 46
imp 2652 38744
imp 38745 46
imp 38746 46
all 38747
imp 38748 46
imp 38749 46
all 38750
imp 38751 46
imp 38752 46
all 38753
imp 38754 46
imp 38755 46
all 38756
imp 38757 46
* 341 22878
* 343 22882
+ 38759 38760
* 348 22888
* 346 22893
+ 38762 38763
+ 38761 38764
+ 38765 23
* 343 22878
* 341 22882
+ 38767 38768
* 346 22888
* 348 22893
+ 38770 38771
+ 38769 38772
+ 38773 14
= 38766 38774
* 341 22888
* 343 22893
+ 38776 38777
* 346 22878
* 348 22882
+ 38779 38780
+ 38778 38781
+ 38782 38764
+ 38783 43
* 343 22888
* 341 22893
+ 38785 38786
* 348 22878
* 346 22882
+ 38788 38789
+ 38787 38790
+ 38791 38772
+ 38792 34
= 38784 38793
imp 38794 46
imp 38775 38795
imp 38796 46
imp 6164 46
imp 656 46
imp 929 38799
imp 38800 46
imp 38801 46
imp 38798 38802
imp 38803 46
imp 38797 38804
imp 125 38805
imp 38758 38806
imp 798 38807
imp 38734 38808
imp 38697 38809
imp 340 38810
imp 691 38811
imp 38660 38812
all 38813
all 38814
all 38815
all 38816
all 38817
all 38818
all 38819
+ 607 15
= 38821 38655
imp 38410 46
imp 38822 38823
imp 38824 46
imp 38825 46
+ 22531 22312
+ 38827 15
+ 22537 22315
+ 38829 24
= 38828 38830
+ 22545 22320
+ 38832 15
+ 22553 22324
+ 38834 15
= 38833 38835
imp 38836 46
imp 38831 38837
imp 38838 46
imp 38839 46
all 38840
imp 38841 46
imp 38842 46
all 38843
imp 38844 46
imp 38845 46
all 38846
imp 38847 46
imp 38848 46
all 38849
imp 38850 46
imp 38851 46
all 38852
imp 38853 46
imp 38854 46
all 38855
imp 38856 46
imp 38857 46
all 38858
imp 38859 46
imp 38860 46
all 38861
imp 38862 46
+ 22531 24243
+ 38864 15
+ 22537 24245
+ 38866 24
= 38865 38867
+ 22545 24249
+ 38869 15
+ 22553 24252
+ 38871 15
= 38870 38872
imp 38873 46
imp 38868 38874
imp 38875 46
imp 38876 46
all 38877
imp 38878 46
imp 38879 46
all 38880
imp 38881 46
imp 38882 46
all 38883
imp 38884 46
imp 38885 46
all 38886
imp 38887 46
imp 38888 46
all 38889
imp 38890 46
imp 38891 46
all 38892
imp 38893 46
imp 38894 46
all 38895
imp 38896 46
imp 38897 46
all 38898
imp 38899 46
* 224 329
+ 38901 557
+ 21348 38902
+ 38903 4
+ 2615 458
+ 21344 38905
+ 38906 1
= 38904 38907
+ 21890 566
* 224 327
+ 21892 38910
+ 38909 38911
+ 38912 38902
+ 38913 11
* 359 224
+ 2623 38915
* 224 359
+ 38917 2622
+ 38916 38918
+ 38919 38905
+ 38920 8
= 38914 38921
imp 38922 46
imp 38908 38923
imp 38924 46
+ 2468 489
+ 21379 38926
+ 38927 3
+ 2478 497
+ 21384 38929
+ 38930 0
= 38928 38931
+ 2455 503
+ 38933 21375
+ 38934 38926
+ 38935 7
+ 2446 512
+ 38937 21371
+ 38938 38929
+ 38939 10
= 38936 38940
imp 38941 46
imp 38932 38942
imp 38943 46
imp 38944 46
imp 38925 38945
imp 38946 46
imp 38947 46
all 38948
imp 38949 46
imp 38950 46
all 38951
imp 38952 46
imp 38953 46
all 38954
imp 38955 46
imp 38956 46
all 38957
imp 38958 46
* 607 22378
* 341 22382
+ 38960 38961
* 346 22388
* 343 22393
+ 38963 38964
+ 38962 38965
+ 38966 23
* 341 22378
* 607 22382
+ 38968 38969
* 343 22388
* 346 22393
+ 38971 38972
+ 38970 38973
+ 38974 14
= 38967 38975
* 607 22388
* 341 22393
+ 38977 38978
* 343 22378
* 346 22382
+ 38980 38981
+ 38979 38982
+ 38983 38965
+ 38984 43
* 341 22388
* 607 22393
+ 38986 38987
* 346 22378
* 343 22382
+ 38989 38990
+ 38988 38991
+ 38992 38973
+ 38993 34
= 38985 38994
imp 38995 46
imp 38976 38996
imp 38997 46
+ 14 3691
+ 23 15800
= 38999 39000
+ 34 3697
+ 43 3693
= 39002 39003
imp 39004 46
imp 39001 39005
imp 39006 46
imp 39007 46
imp 61 39008
imp 39009 46
imp 39010 46
imp 601 39011
imp 39012 46
imp 39013 46
all 39014
imp 39015 46
imp 39016 46
all 39017
imp 39018 46
imp 39019 46
all 39020
imp 39021 46
imp 39022 46
all 39023
imp 39024 46
imp 39025 46
all 39026
imp 39027 46
imp 39028 46
all 39029
imp 39030 46
imp 39031 46
all 39032
imp 39033 46
imp 39034 46
all 39035
imp 39036 46
imp 39037 46
all 39038
imp 39039 46
imp 39040 46
all 39041
imp 39042 46
imp 39043 46
all 39044
imp 39045 46
imp 39046 46
all 39047
imp 39048 46
imp 36965 46
imp 38148 39050
imp 39051 46
imp 39052 46
imp 39049 39053
imp 39054 46
imp 38998 39055
imp 125 39056
imp 38959 39057
imp 37966 39058
imp 38900 39059
imp 38863 39060
imp 36629 39061
imp 37929 39062
imp 38826 39063
all 39064
all 39065
all 39066
all 39067
all 39068
all 39069
all 39070
all 39071
+ 609 15
= 39073 38821
imp 38656 46
imp 39074 39075
imp 39076 46
imp 39077 46
+ 22005 21802
+ 39079 15
+ 22011 21805
+ 39081 24
= 39080 39082
+ 22019 21810
+ 39084 15
+ 22027 21814
+ 39086 15
= 39085 39087
imp 39088 46
imp 39083 39089
imp 39090 46
imp 39091 46
all 39092
imp 39093 46
imp 39094 46
all 39095
imp 39096 46
imp 39097 46
all 39098
imp 39099 46
imp 39100 46
all 39101
imp 39102 46
imp 39103 46
all 39104
imp 39105 46
imp 39106 46
all 39107
imp 39108 46
imp 39109 46
all 39110
imp 39111 46
imp 39112 46
all 39113
imp 39114 46
+ 22005 23747
+ 39116 15
+ 22011 23749
+ 39118 24
= 39117 39119
+ 22019 23753
+ 39121 15
+ 22027 23756
+ 39123 15
= 39122 39124
imp 39125 46
imp 39120 39126
imp 39127 46
imp 39128 46
all 39129
imp 39130 46
imp 39131 46
all 39132
imp 39133 46
imp 39134 46
all 39135
imp 39136 46
imp 39137 46
all 39138
imp 39139 46
imp 39140 46
all 39141
imp 39142 46
imp 39143 46
all 39144
imp 39145 46
imp 39146 46
all 39147
imp 39148 46
imp 39149 46
all 39150
imp 39151 46
+ 20827 451
+ 39153 4
+ 20821 459
+ 39155 1
= 39154 39156
* 357 222
+ 39158 38915
* 222 357
+ 39160 38917
+ 39159 39161
+ 39162 451
+ 39163 11
* 357 224
+ 24315 39165
* 224 357
* 222 359
+ 39167 39168
+ 39166 39169
+ 39170 459
+ 39171 8
= 39164 39172
imp 39173 46
imp 39157 39174
imp 39175 46
+ 392 490
+ 39177 3
+ 410 498
+ 39179 0
= 39178 39180
+ 504 377
+ 39182 490
+ 39183 7
+ 513 361
+ 39185 498
+ 39186 10
= 39184 39187
imp 39188 46
imp 39181 39189
imp 39190 46
imp 39191 46
imp 39176 39192
imp 39193 46
imp 39194 46
all 39195
imp 39196 46
imp 39197 46
all 39198
imp 39199 46
imp 39200 46
all 39201
imp 39202 46
imp 39203 46
all 39204
imp 39205 46
* 609 21864
* 607 21868
+ 39207 39208
* 343 21874
* 341 21879
+ 39210 39211
+ 39209 39212
+ 39213 23
* 607 21864
* 609 21868
+ 39215 39216
* 341 21874
* 343 21879
+ 39218 39219
+ 39217 39220
+ 39221 14
= 39214 39222
* 609 21874
* 607 21879
+ 39224 39225
* 341 21864
* 343 21868
+ 39227 39228
+ 39226 39229
+ 39230 39212
+ 39231 43
* 607 21874
* 609 21879
+ 39233 39234
* 343 21864
* 341 21868
+ 39236 39237
+ 39235 39238
+ 39239 39220
+ 39240 34
= 39232 39241
imp 39242 46
imp 39223 39243
imp 39244 46
+ 14 15800
+ 23 15805
= 39246 39247
+ 34 3693
+ 43 3691
= 39249 39250
imp 39251 46
imp 39248 39252
imp 39253 46
imp 39254 46
imp 61 39255
imp 39256 46
imp 39257 46
imp 601 39258
imp 39259 46
imp 39260 46
all 39261
imp 39262 46
imp 39263 46
all 39264
imp 39265 46
imp 39266 46
all 39267
imp 39268 46
imp 39269 46
all 39270
imp 39271 46
imp 39272 46
all 39273
imp 39274 46
imp 39275 46
all 39276
imp 39277 46
imp 39278 46
all 39279
imp 39280 46
imp 39281 46
all 39282
imp 39283 46
imp 39284 46
all 39285
imp 39286 46
imp 39287 46
all 39288
imp 39289 46
imp 39290 46
all 39291
imp 39292 46
imp 39293 46
all 39294
imp 39295 46
imp 37372 46
imp 38388 39297
imp 39298 46
imp 39299 46
imp 39296 39300
imp 39301 46
imp 39245 39302
imp 125 39303
imp 39206 39304
imp 38210 39305
imp 39152 39306
imp 39115 39307
imp 37086 39308
imp 38173 39309
imp 39078 39310
all 39311
all 39312
all 39313
all 39314
all 39315
all 39316
all 39317
all 39318
all 39319
+ 602 15
= 39321 39073
imp 38822 46
imp 39322 39323
imp 39324 46
imp 39325 46
+ 21479 21249
+ 39327 15
+ 21486 21253
+ 39329 24
= 39328 39330
+ 21495 21259
+ 39332 15
+ 21504 21264
+ 39334 15
= 39333 39335
imp 39336 46
imp 39331 39337
imp 39338 46
imp 39339 46
all 39340
imp 39341 46
imp 39342 46
all 39343
imp 39344 46
imp 39345 46
all 39346
imp 39347 46
imp 39348 46
all 39349
imp 39350 46
imp 39351 46
all 39352
imp 39353 46
imp 39354 46
all 39355
imp 39356 46
imp 39357 46
all 39358
imp 39359 46
imp 39360 46
all 39361
imp 39362 46
+ 21479 23212
+ 39364 15
+ 21486 23214
+ 39366 24
= 39365 39367
+ 21495 23218
+ 39369 15
+ 21504 23221
+ 39371 15
= 39370 39372
imp 39373 46
imp 39368 39374
imp 39375 46
imp 39376 46
all 39377
imp 39378 46
imp 39379 46
all 39380
imp 39381 46
imp 39382 46
all 39383
imp 39384 46
imp 39385 46
all 39386
imp 39387 46
imp 39388 46
all 39389
imp 39390 46
imp 39391 46
all 39392
imp 39393 46
imp 39394 46
all 39395
imp 39396 46
imp 39397 46
all 39398
imp 39399 46
+ 20269 447
+ 39401 451
+ 39402 4
* 219 354
* 354 219
+ 39404 39405
+ 39406 459
+ 39407 1
= 39403 39408
* 354 222
+ 39410 464
* 222 354
+ 39412 467
+ 39411 39413
+ 39414 451
+ 39415 11
+ 472 20262
+ 20261 476
+ 39417 39418
+ 39419 459
+ 39420 8
= 39416 39421
imp 39422 46
imp 39409 39423
imp 39424 46
+ 373 486
+ 39426 490
+ 39427 3
+ 355 494
+ 39429 498
+ 39430 0
= 39428 39431
+ 412 506
+ 504 39433
+ 39434 490
+ 39435 7
+ 394 515
+ 513 39437
+ 39438 498
+ 39439 10
= 39436 39440
imp 39441 46
imp 39432 39442
imp 39443 46
imp 39444 46
imp 39425 39445
imp 39446 46
imp 39447 46
all 39448
imp 39449 46
imp 39450 46
all 39451
imp 39452 46
imp 39453 46
all 39454
imp 39455 46
imp 39456 46
all 39457
imp 39458 46
* 602 21318
* 609 21322
+ 39460 39461
* 341 21329
* 607 21335
+ 39463 39464
+ 39462 39465
+ 39466 23
* 609 21318
* 602 21322
+ 39468 39469
* 607 21329
* 341 21335
+ 39471 39472
+ 39470 39473
+ 39474 14
= 39467 39475
* 602 21329
* 609 21335
+ 39477 39478
* 607 21318
* 341 21322
+ 39480 39481
+ 39479 39482
+ 39483 39465
+ 39484 43
* 609 21329
* 602 21335
+ 39486 39487
* 341 21318
* 607 21322
+ 39489 39490
+ 39488 39491
+ 39492 39473
+ 39493 34
= 39485 39494
imp 39495 46
imp 39476 39496
imp 39497 46
+ 14 15805
+ 23 15342
= 39499 39500
+ 34 3691
+ 43 15800
= 39502 39503
imp 39504 46
imp 39501 39505
imp 39506 46
imp 39507 46
imp 61 39508
imp 39509 46
imp 39510 46
imp 601 39511
imp 39512 46
imp 39513 46
all 39514
imp 39515 46
imp 39516 46
all 39517
imp 39518 46
imp 39519 46
all 39520
imp 39521 46
imp 39522 46
all 39523
imp 39524 46
imp 39525 46
all 39526
imp 39527 46
imp 39528 46
all 39529
imp 39530 46
imp 39531 46
all 39532
imp 39533 46
imp 39534 46
all 39535
imp 39536 46
imp 39537 46
all 39538
imp 39539 46
imp 39540 46
all 39541
imp 39542 46
imp 39543 46
all 39544
imp 39545 46
imp 39546 46
all 39547
imp 39548 46
imp 37783 46
imp 38633 39550
imp 39551 46
imp 39552 46
imp 39549 39553
imp 39554 46
imp 39498 39555
imp 125 39556
imp 39459 39557
imp 38451 39558
imp 39400 39559
imp 39363 39560
imp 37495 39561
imp 38414 39562
imp 39326 39563
all 39564
all 39565
all 39566
all 39567
all 39568
all 39569
all 39570
all 39571
all 39572
all 39573
+ 604 15
= 39575 39321
imp 39074 46
imp 39576 39577
imp 39578 46
imp 39579 46
+ 20929 20721
+ 39581 15
+ 20934 20725
+ 39583 24
= 39582 39584
+ 20941 20731
+ 39586 15
+ 20947 20736
+ 39588 15
= 39587 39589
imp 39590 46
imp 39585 39591
imp 39592 46
imp 39593 46
all 39594
imp 39595 46
imp 39596 46
all 39597
imp 39598 46
imp 39599 46
all 39600
imp 39601 46
imp 39602 46
all 39603
imp 39604 46
imp 39605 46
all 39606
imp 39607 46
imp 39608 46
all 39609
imp 39610 46
imp 39611 46
all 39612
imp 39613 46
imp 39614 46
all 39615
imp 39616 46
+ 20929 22825
+ 39618 15
+ 20934 22827
+ 39620 24
= 39619 39621
+ 20941 22831
+ 39623 15
+ 20947 22834
+ 39625 15
= 39624 39626
imp 39627 46
imp 39622 39628
imp 39629 46
imp 39630 46
all 39631
imp 39632 46
imp 39633 46
all 39634
imp 39635 46
imp 39636 46
all 39637
imp 39638 46
imp 39639 46
all 39640
imp 39641 46
imp 39642 46
all 39643
imp 39644 46
imp 39645 46
all 39646
imp 39647 46
imp 39648 46
all 39649
imp 39650 46
imp 39651 46
all 39652
imp 39653 46
* 604 20795
* 602 20799
+ 39655 39656
* 607 20806
* 609 20812
+ 39658 39659
+ 39657 39660
+ 39661 23
* 602 20795
* 604 20799
+ 39663 39664
* 609 20806
* 607 20812
+ 39666 39667
+ 39665 39668
+ 39669 14
= 39662 39670
* 604 20806
* 602 20812
+ 39672 39673
* 609 20795
* 607 20799
+ 39675 39676
+ 39674 39677
+ 39678 39660
+ 39679 43
* 602 20806
* 604 20812
+ 39681 39682
* 607 20795
* 609 20799
+ 39684 39685
+ 39683 39686
+ 39687 39668
+ 39688 34
= 39680 39689
imp 39690 46
imp 39671 39691
imp 39692 46
+ 14 15342
+ 23 15277
= 39694 39695
+ 34 15800
+ 43 15805
= 39697 39698
imp 39699 46
imp 39696 39700
imp 39701 46
imp 39702 46
imp 61 39703
imp 39704 46
imp 39705 46
imp 601 39706
imp 39707 46
imp 39708 46
all 39709
imp 39710 46
imp 39711 46
all 39712
imp 39713 46
imp 39714 46
all 39715
imp 39716 46
imp 39717 46
all 39718
imp 39719 46
imp 39720 46
all 39721
imp 39722 46
imp 39723 46
all 39724
imp 39725 46
imp 39726 46
all 39727
imp 39728 46
imp 39729 46
all 39730
imp 39731 46
imp 39732 46
all 39733
imp 39734 46
imp 39735 46
all 39736
imp 39737 46
imp 39738 46
all 39739
imp 39740 46
imp 39741 46
all 39742
imp 39743 46
imp 929 46
imp 38798 39745
imp 39746 46
imp 39747 46
imp 39744 39748
imp 39749 46
imp 39693 39750
imp 125 39751
imp 538 39752
imp 38697 39753
imp 39654 39754
imp 39617 39755
imp 691 39756
imp 38660 39757
imp 39580 39758
all 39759
all 39760
all 39761
all 39762
all 39763
all 39764
all 39765
all 39766
all 39767
all 39768
all 39769
= 3996 39575
imp 39322 46
imp 39771 39772
imp 39773 46
imp 39774 46
= 683 696
imp 39776 46
imp 37925 39777
imp 39778 46
imp 39779 46
+ 20383 20161
+ 39781 15
+ 20391 20165
+ 39783 24
= 39782 39784
+ 20401 20171
+ 39786 15
+ 20411 20176
+ 39788 15
= 39787 39789
imp 39790 46
imp 39785 39791
imp 39792 46
imp 39793 46
all 39794
imp 39795 46
imp 39796 46
all 39797
imp 39798 46
imp 39799 46
all 39800
imp 39801 46
imp 39802 46
all 39803
imp 39804 46
imp 39805 46
all 39806
imp 39807 46
imp 39808 46
all 39809
imp 39810 46
imp 39811 46
all 39812
imp 39813 46
imp 39814 46
all 39815
imp 39816 46
+ 19250 360
+ 21257 39818
+ 20383 39819
+ 39820 15
+ 19240 376
+ 21262 39822
+ 20391 39823
+ 39824 24
= 39821 39825
+ 19222 391
+ 39827 21252
+ 39828 39818
+ 20401 39829
+ 39830 15
+ 19230 409
+ 39832 21248
+ 39833 39822
+ 20411 39834
+ 39835 15
= 39831 39836
imp 39837 46
imp 39826 39838
imp 39839 46
imp 39840 46
all 39841
imp 39842 46
imp 39843 46
all 39844
imp 39845 46
imp 39846 46
all 39847
imp 39848 46
imp 39849 46
all 39850
imp 39851 46
imp 39852 46
all 39853
imp 39854 46
imp 39855 46
all 39856
imp 39857 46
imp 39858 46
all 39859
imp 39860 46
imp 39861 46
all 39862
imp 39863 46
+ 22531 39819
+ 39865 15
+ 22537 39823
+ 39867 24
= 39866 39868
+ 22545 39829
+ 39870 15
+ 22553 39834
+ 39872 15
= 39871 39873
imp 39874 46
imp 39869 39875
imp 39876 46
imp 39877 46
all 39878
imp 39879 46
imp 39880 46
all 39881
imp 39882 46
imp 39883 46
all 39884
imp 39885 46
imp 39886 46
all 39887
imp 39888 46
imp 39889 46
all 39890
imp 39891 46
imp 39892 46
all 39893
imp 39894 46
imp 39895 46
all 39896
imp 39897 46
imp 39898 46
all 39899
imp 39900 46
+ 20232 19129
+ 19093 39902
* 880 39903
+ 19668 19702
+ 19088 39905
* 604 39906
+ 39904 39907
* 341 224
+ 19673 39909
+ 39910 20245
+ 39911 39902
* 609 39912
* 607 224
+ 19664 39914
+ 39915 20251
+ 39916 39905
* 602 39917
+ 39913 39918
+ 39908 39919
+ 39920 23
* 604 39903
* 880 39906
+ 39922 39923
* 602 39912
* 609 39917
+ 39925 39926
+ 39924 39927
+ 39928 14
= 39921 39929
* 880 39912
* 604 39917
+ 39931 39932
* 602 39903
* 609 39906
+ 39934 39935
+ 39933 39936
+ 39937 39919
+ 39938 43
* 604 39912
* 880 39917
+ 39940 39941
* 609 39903
* 602 39906
+ 39943 39944
+ 39942 39945
+ 39946 39927
+ 39947 34
= 39939 39948
imp 39949 46
imp 39930 39950
imp 39951 46
+ 14 15277
+ 23 8112
= 39953 39954
+ 34 15805
+ 43 15342
= 39956 39957
imp 39958 46
imp 39955 39959
imp 39960 46
imp 39961 46
imp 61 39962
imp 39963 46
imp 39964 46
imp 601 39965
imp 39966 46
imp 39967 46
all 39968
imp 39969 46
imp 39970 46
all 39971
imp 39972 46
imp 39973 46
all 39974
imp 39975 46
imp 39976 46
all 39977
imp 39978 46
imp 39979 46
all 39980
imp 39981 46
imp 39982 46
all 39983
imp 39984 46
imp 39985 46
all 39986
imp 39987 46
imp 39988 46
all 39989
imp 39990 46
imp 39991 46
all 39992
imp 39993 46
imp 39994 46
all 39995
imp 39996 46
imp 39997 46
all 39998
imp 39999 46
imp 40000 46
all 40001
imp 40002 46
= 933 38102
imp 40004 46
imp 38100 40005
imp 40006 46
imp 40007 46
imp 61 40008
imp 40009 46
imp 40010 46
imp 601 40011
imp 40012 46
imp 40013 46
all 40014
imp 40015 46
imp 40016 46
all 40017
imp 40018 46
imp 40019 46
all 40020
imp 40021 46
imp 40022 46
all 40023
imp 40024 46
imp 40025 46
all 40026
imp 40027 46
imp 40028 46
all 40029
imp 40030 46
imp 40031 46
all 40032
imp 40033 46
imp 40034 46
all 40035
imp 40036 46
imp 40037 46
all 40038
imp 40039 46
imp 40040 46
all 40041
imp 40042 46
imp 40043 46
all 40044
imp 40045 46
imp 40046 46
all 40047
imp 40048 46
imp 40049 46
imp 39049 40050
imp 40051 46
imp 40052 46
imp 40003 40053
imp 40054 46
imp 39952 40055
imp 125 40056
imp 538 40057
imp 39901 40058
imp 39864 40059
imp 39817 40060
imp 39780 40061
imp 38826 40062
imp 39775 40063
all 40064
all 40065
all 40066
all 40067
all 40068
all 40069
all 40070
all 40071
all 40072
all 40073
all 40074
all 40075
imp 39576 46
imp 3997 40077
imp 40078 46
imp 40079 46
imp 38169 698
imp 40081 46
imp 40082 46
+ 19792 19592
+ 40084 15
+ 19801 19596
+ 40086 24
= 40085 40087
+ 19812 19602
+ 40089 15
+ 19823 19607
+ 40091 15
= 40090 40092
imp 40093 46
imp 40088 40094
imp 40095 46
imp 40096 46
all 40097
imp 40098 46
imp 40099 46
all 40100
imp 40101 46
imp 40102 46
all 40103
imp 40104 46
imp 40105 46
all 40106
imp 40107 46
imp 40108 46
all 40109
imp 40110 46
imp 40111 46
all 40112
imp 40113 46
imp 40114 46
all 40115
imp 40116 46
imp 40117 46
all 40118
imp 40119 46
+ 20729 361
+ 19792 40121
+ 40122 15
+ 20734 377
+ 19801 40124
+ 40125 24
= 40123 40126
+ 392 20724
+ 40128 361
+ 19812 40129
+ 40130 15
+ 410 20720
+ 40132 377
+ 19823 40133
+ 40134 15
= 40131 40135
imp 40136 46
imp 40127 40137
imp 40138 46
imp 40139 46
all 40140
imp 40141 46
imp 40142 46
all 40143
imp 40144 46
imp 40145 46
all 40146
imp 40147 46
imp 40148 46
all 40149
imp 40150 46
imp 40151 46
all 40152
imp 40153 46
imp 40154 46
all 40155
imp 40156 46
imp 40157 46
all 40158
imp 40159 46
imp 40160 46
all 40161
imp 40162 46
+ 22005 40121
+ 40164 15
+ 22011 40124
+ 40166 24
= 40165 40167
+ 22019 40129
+ 40169 15
+ 22027 40133
+ 40171 15
= 40170 40172
imp 40173 46
imp 40168 40174
imp 40175 46
imp 40176 46
all 40177
imp 40178 46
imp 40179 46
all 40180
imp 40181 46
imp 40182 46
all 40183
imp 40184 46
imp 40185 46
all 40186
imp 40187 46
imp 40188 46
all 40189
imp 40190 46
imp 40191 46
all 40192
imp 40193 46
imp 40194 46
all 40195
imp 40196 46
imp 40197 46
all 40198
imp 40199 46
+ 19122 39909
+ 3853 40201
* 882 40202
* 341 222
+ 40204 19129
+ 3844 40205
* 880 40206
+ 40203 40207
* 609 222
+ 40209 39914
+ 40210 3901
+ 40211 40201
* 602 40212
* 607 222
+ 40214 18241
+ 40215 3910
+ 40216 40205
* 604 40217
+ 40213 40218
+ 40208 40219
+ 40220 23
* 880 40202
* 882 40206
+ 40222 40223
* 604 40212
* 602 40217
+ 40225 40226
+ 40224 40227
+ 40228 14
= 40221 40229
* 882 40212
* 880 40217
+ 40231 40232
* 604 40202
* 602 40206
+ 40234 40235
+ 40233 40236
+ 40237 40219
+ 40238 43
* 880 40212
* 882 40217
+ 40240 40241
* 602 40202
* 604 40206
+ 40243 40244
+ 40242 40245
+ 40246 40227
+ 40247 34
= 40239 40248
imp 40249 46
imp 40230 40250
imp 40251 46
+ 14 8112
+ 23 3984
= 40253 40254
+ 34 15342
+ 43 15277
= 40256 40257
imp 40258 46
imp 40255 40259
imp 40260 46
imp 40261 46
imp 61 40262
imp 40263 46
imp 40264 46
imp 601 40265
imp 40266 46
imp 40267 46
all 40268
imp 40269 46
imp 40270 46
all 40271
imp 40272 46
imp 40273 46
all 40274
imp 40275 46
imp 40276 46
all 40277
imp 40278 46
imp 40279 46
all 40280
imp 40281 46
imp 40282 46
all 40283
imp 40284 46
imp 40285 46
all 40286
imp 40287 46
imp 40288 46
all 40289
imp 40290 46
imp 40291 46
all 40292
imp 40293 46
imp 40294 46
all 40295
imp 40296 46
imp 40297 46
all 40298
imp 40299 46
imp 40300 46
all 40301
imp 40302 46
imp 38340 936
imp 40304 46
imp 40305 46
imp 61 40306
imp 40307 46
imp 40308 46
imp 601 40309
imp 40310 46
imp 40311 46
all 40312
imp 40313 46
imp 40314 46
all 40315
imp 40316 46
imp 40317 46
all 40318
imp 40319 46
imp 40320 46
all 40321
imp 40322 46
imp 40323 46
all 40324
imp 40325 46
imp 40326 46
all 40327
imp 40328 46
imp 40329 46
all 40330
imp 40331 46
imp 40332 46
all 40333
imp 40334 46
imp 40335 46
all 40336
imp 40337 46
imp 40338 46
all 40339
imp 40340 46
imp 40341 46
all 40342
imp 40343 46
imp 40344 46
all 40345
imp 40346 46
imp 40347 46
imp 39296 40348
imp 40349 46
imp 40350 46
imp 40303 40351
imp 40352 46
imp 40252 40353
imp 125 40354
imp 538 40355
imp 40200 40356
imp 40163 40357
imp 40120 40358
imp 40083 40359
imp 39078 40360
imp 40080 40361
all 40362
all 40363
all 40364
all 40365
all 40366
all 40367
all 40368
all 40369
all 40370
all 40371
all 40372
all 40373
all 40374
imp 39771 46
imp 24437 40376
imp 40377 46
imp 40378 46
= 38409 693
imp 40380 698
imp 40381 46
imp 40382 46
+ 19221 19011
+ 40384 15
+ 19229 19015
+ 40386 24
= 40385 40387
+ 19239 19021
+ 40389 15
+ 19249 19026
+ 40391 15
= 40390 40392
imp 40393 46
imp 40388 40394
imp 40395 46
imp 40396 46
all 40397
imp 40398 46
imp 40399 46
all 40400
imp 40401 46
imp 40402 46
all 40403
imp 40404 46
imp 40405 46
all 40406
imp 40407 46
imp 40408 46
all 40409
imp 40410 46
imp 40411 46
all 40412
imp 40413 46
imp 40414 46
all 40415
imp 40416 46
imp 40417 46
all 40418
imp 40419 46
+ 19604 355
+ 40421 361
+ 19221 40422
+ 40423 15
+ 19599 373
+ 40425 377
+ 19229 40426
+ 40427 24
= 40424 40428
+ 19590 394
+ 392 40430
+ 40431 361
+ 19239 40432
+ 40433 15
+ 19594 412
+ 410 40435
+ 40436 377
+ 19249 40437
+ 40438 15
= 40434 40439
imp 40440 46
imp 40429 40441
imp 40442 46
imp 40443 46
all 40444
imp 40445 46
imp 40446 46
all 40447
imp 40448 46
imp 40449 46
all 40450
imp 40451 46
imp 40452 46
all 40453
imp 40454 46
imp 40455 46
all 40456
imp 40457 46
imp 40458 46
all 40459
imp 40460 46
imp 40461 46
all 40462
imp 40463 46
imp 40464 46
all 40465
imp 40466 46
+ 21479 40422
+ 40468 15
+ 21486 40426
+ 40470 24
= 40469 40471
+ 21495 40432
+ 40473 15
+ 21504 40437
+ 40475 15
= 40474 40476
imp 40477 46
imp 40472 40478
imp 40479 46
imp 40480 46
all 40481
imp 40482 46
imp 40483 46
all 40484
imp 40485 46
imp 40486 46
all 40487
imp 40488 46
imp 40489 46
all 40490
imp 40491 46
imp 40492 46
all 40493
imp 40494 46
imp 40495 46
all 40496
imp 40497 46
imp 40498 46
all 40499
imp 40500 46
imp 40501 46
all 40502
imp 40503 46
* 609 219
+ 3840 40505
+ 40204 39914
+ 40506 40507
* 875 40508
* 602 219
+ 3872 40510
+ 40214 39909
+ 40511 40512
* 882 40513
+ 40509 40514
+ 17748 18241
* 341 219
+ 3862 40517
+ 40516 40518
+ 40519 40507
* 604 40520
+ 40209 17755
* 607 219
+ 3891 40523
+ 40522 40524
+ 40525 40512
* 880 40526
+ 40521 40527
+ 40515 40528
+ 40529 23
* 882 40508
* 875 40513
+ 40531 40532
* 880 40520
* 604 40526
+ 40534 40535
+ 40533 40536
+ 40537 14
= 40530 40538
* 875 40520
* 882 40526
+ 40540 40541
* 880 40508
* 604 40513
+ 40543 40544
+ 40542 40545
+ 40546 40528
+ 40547 43
* 882 40520
* 875 40526
+ 40549 40550
* 604 40508
* 880 40513
+ 40552 40553
+ 40551 40554
+ 40555 40536
+ 40556 34
= 40548 40557
imp 40558 46
imp 40539 40559
imp 40560 46
+ 14 3984
+ 23 3986
= 40562 40563
+ 34 15277
+ 43 8112
= 40565 40566
imp 40567 46
imp 40564 40568
imp 40569 46
imp 40570 46
imp 61 40571
imp 40572 46
imp 40573 46
imp 601 40574
imp 40575 46
imp 40576 46
all 40577
imp 40578 46
imp 40579 46
all 40580
imp 40581 46
imp 40582 46
all 40583
imp 40584 46
imp 40585 46
all 40586
imp 40587 46
imp 40588 46
all 40589
imp 40590 46
imp 40591 46
all 40592
imp 40593 46
imp 40594 46
all 40595
imp 40596 46
imp 40597 46
all 40598
imp 40599 46
imp 40600 46
all 40601
imp 40602 46
imp 40603 46
all 40604
imp 40605 46
imp 40606 46
all 40607
imp 40608 46
imp 40609 46
all 40610
imp 40611 46
= 930 38584
imp 40613 936
imp 40614 46
imp 40615 46
imp 61 40616
imp 40617 46
imp 40618 46
imp 601 40619
imp 40620 46
imp 40621 46
all 40622
imp 40623 46
imp 40624 46
all 40625
imp 40626 46
imp 40627 46
all 40628
imp 40629 46
imp 40630 46
all 40631
imp 40632 46
imp 40633 46
all 40634
imp 40635 46
imp 40636 46
all 40637
imp 40638 46
imp 40639 46
all 40640
imp 40641 46
imp 40642 46
all 40643
imp 40644 46
imp 40645 46
all 40646
imp 40647 46
imp 40648 46
all 40649
imp 40650 46
imp 40651 46
all 40652
imp 40653 46
imp 40654 46
all 40655
imp 40656 46
imp 40657 46
imp 39549 40658
imp 40659 46
imp 40660 46
imp 40612 40661
imp 40662 46
imp 40561 40663
imp 125 40664
imp 538 40665
imp 40504 40666
imp 40467 40667
imp 40420 40668
imp 40383 40669
imp 39326 40670
imp 40379 40671
all 40672
all 40673
all 40674
all 40675
all 40676
all 40677
all 40678
all 40679
all 40680
all 40681
all 40682
all 40683
all 40684
all 40685
+ 18655 3740
+ 40687 15
+ 18660 3748
+ 40689 24
= 40688 40690
+ 18667 3758
+ 40692 15
+ 18673 3767
+ 40694 15
= 40693 40695
imp 40696 46
imp 40691 40697
imp 40698 46
imp 40699 46
all 40700
imp 40701 46
imp 40702 46
all 40703
imp 40704 46
imp 40705 46
all 40706
imp 40707 46
imp 40708 46
all 40709
imp 40710 46
imp 40711 46
all 40712
imp 40713 46
imp 40714 46
all 40715
imp 40716 46
imp 40717 46
all 40718
imp 40719 46
imp 40720 46
all 40721
imp 40722 46
+ 18655 362
+ 40724 15
+ 18660 378
+ 40726 24
= 40725 40727
+ 18667 397
+ 40729 15
+ 18673 415
+ 40731 15
= 40730 40732
imp 40733 46
imp 40728 40734
imp 40735 46
imp 40736 46
all 40737
imp 40738 46
imp 40739 46
all 40740
imp 40741 46
imp 40742 46
all 40743
imp 40744 46
imp 40745 46
all 40746
imp 40747 46
imp 40748 46
all 40749
imp 40750 46
imp 40751 46
all 40752
imp 40753 46
imp 40754 46
all 40755
imp 40756 46
imp 40757 46
all 40758
imp 40759 46
+ 20929 362
+ 40761 15
+ 20934 378
+ 40763 24
= 40762 40764
+ 20941 397
+ 40766 15
+ 20947 415
+ 40768 15
= 40767 40769
imp 40770 46
imp 40765 40771
imp 40772 46
imp 40773 46
all 40774
imp 40775 46
imp 40776 46
all 40777
imp 40778 46
imp 40779 46
all 40780
imp 40781 46
imp 40782 46
all 40783
imp 40784 46
imp 40785 46
all 40786
imp 40787 46
imp 40788 46
all 40789
imp 40790 46
imp 40791 46
all 40792
imp 40793 46
imp 40794 46
all 40795
imp 40796 46
* 604 217
+ 40798 40510
+ 40799 40215
* 877 40800
* 602 217
+ 40802 17265
+ 40803 40210
* 875 40804
+ 40801 40805
* 609 217
+ 40807 40523
+ 17756 40808
+ 40809 40215
* 880 40810
* 607 217
+ 40812 40505
+ 17749 40813
+ 40814 40210
* 882 40815
+ 40811 40816
+ 40806 40817
+ 40818 23
* 875 40800
* 877 40804
+ 40820 40821
* 882 40810
* 880 40815
+ 40823 40824
+ 40822 40825
+ 40826 14
= 40819 40827
* 877 40810
* 875 40815
+ 40829 40830
* 882 40800
* 880 40804
+ 40832 40833
+ 40831 40834
+ 40835 40817
+ 40836 43
* 875 40810
* 877 40815
+ 40838 40839
* 880 40800
* 882 40804
+ 40841 40842
+ 40840 40843
+ 40844 40825
+ 40845 34
= 40837 40846
imp 40847 46
imp 40828 40848
imp 40849 46
imp 8159 46
imp 39744 981
imp 40852 46
imp 40853 46
imp 40851 40854
imp 40855 46
imp 40850 40856
imp 125 40857
imp 538 40858
imp 40797 40859
imp 40760 40860
imp 40723 40861
imp 701 40862
imp 39580 40863
imp 4001 40864
all 40865
all 40866
all 40867
all 40868
all 40869
all 40870
all 40871
all 40872
all 40873
all 40874
all 40875
all 40876
all 40877
all 40878
all 40879
= 39321 335
imp 40881 46
imp 39771 40882
imp 40883 46
imp 40884 46
+ 3755 713
+ 17188 40886
+ 18292 40887
+ 40888 15
+ 3764 729
+ 17192 40890
+ 18297 40891
+ 40892 24
= 40889 40893
+ 3743 744
+ 40895 17184
+ 40896 40886
+ 18304 40897
+ 40898 15
+ 3735 762
+ 40900 17181
+ 40901 40890
+ 18310 40902
+ 40903 15
= 40899 40904
imp 40905 46
imp 40894 40906
imp 40907 46
imp 40908 46
all 40909
imp 40910 46
imp 40911 46
all 40912
imp 40913 46
imp 40914 46
all 40915
imp 40916 46
imp 40917 46
all 40918
imp 40919 46
imp 40920 46
all 40921
imp 40922 46
imp 40923 46
all 40924
imp 40925 46
imp 40926 46
all 40927
imp 40928 46
imp 40929 46
all 40930
imp 40931 46
+ 18292 362
+ 40933 15
+ 18297 378
+ 40935 24
= 40934 40936
+ 18304 397
+ 40938 15
+ 18310 415
+ 40940 15
= 40939 40941
imp 40942 46
imp 40937 40943
imp 40944 46
imp 40945 46
all 40946
imp 40947 46
imp 40948 46
all 40949
imp 40950 46
imp 40951 46
all 40952
imp 40953 46
imp 40954 46
all 40955
imp 40956 46
imp 40957 46
all 40958
imp 40959 46
imp 40960 46
all 40961
imp 40962 46
imp 40963 46
all 40964
imp 40965 46
imp 40966 46
all 40967
imp 40968 46
+ 19799 349
+ 19237 40970
+ 40971 362
+ 40972 15
+ 19790 369
+ 19247 40974
+ 40975 378
+ 40976 24
= 40973 40977
+ 19820 383
+ 40979 19228
+ 40980 40970
+ 40981 397
+ 40982 15
+ 19809 401
+ 40984 19220
+ 40985 40974
+ 40986 415
+ 40987 15
= 40983 40988
imp 40989 46
imp 40978 40990
imp 40991 46
imp 40992 46
all 40993
imp 40994 46
imp 40995 46
all 40996
imp 40997 46
imp 40998 46
all 40999
imp 41000 46
imp 41001 46
all 41002
imp 41003 46
imp 41004 46
all 41005
imp 41006 46
imp 41007 46
all 41008
imp 41009 46
imp 41010 46
all 41011
imp 41012 46
imp 41013 46
all 41014
imp 41015 46
+ 16781 17265
+ 542 17755
+ 41017 41018
* 3696 41019
+ 40798 16775
+ 17748 551
+ 41021 41022
* 877 41023
+ 41020 41024
+ 40802 560
+ 17259 41026
+ 41027 41018
* 882 41028
+ 568 40510
+ 17253 41030
+ 41031 41022
* 875 41032
+ 41029 41033
+ 41025 41034
+ 41035 23
* 877 41019
* 3696 41023
+ 41037 41038
* 875 41028
* 882 41032
+ 41040 41041
+ 41039 41042
+ 41043 14
= 41036 41044
* 3696 41028
* 877 41032
+ 41046 41047
* 875 41019
* 882 41023
+ 41049 41050
+ 41048 41051
+ 41052 41034
+ 41053 43
* 877 41028
* 3696 41032
+ 41055 41056
* 882 41019
* 875 41023
+ 41058 41059
+ 41057 41060
+ 41061 41042
+ 41062 34
= 41054 41063
imp 41064 46
imp 41045 41065
imp 41066 46
imp 3991 46
imp 61 41068
imp 41069 46
imp 41070 46
imp 601 41071
imp 41072 46
imp 41073 46
all 41074
imp 41075 46
imp 41076 46
all 41077
imp 41078 46
imp 41079 46
all 41080
imp 41081 46
imp 41082 46
all 41083
imp 41084 46
imp 41085 46
all 41086
imp 41087 46
imp 41088 46
all 41089
imp 41090 46
imp 41091 46
all 41092
imp 41093 46
imp 41094 46
all 41095
imp 41096 46
imp 41097 46
all 41098
imp 41099 46
imp 41100 46
all 41101
imp 41102 46
imp 41103 46
all 41104
imp 41105 46
imp 41106 46
all 41107
imp 41108 46
= 608 39957
imp 41110 46
imp 39955 41111
imp 41112 46
imp 41113 46
imp 61 41114
imp 41115 46
imp 41116 46
imp 601 41117
imp 41118 46
imp 41119 46
all 41120
imp 41121 46
imp 41122 46
all 41123
imp 41124 46
imp 41125 46
all 41126
imp 41127 46
imp 41128 46
all 41129
imp 41130 46
imp 41131 46
all 41132
imp 41133 46
imp 41134 46
all 41135
imp 41136 46
imp 41137 46
all 41138
imp 41139 46
imp 41140 46
all 41141
imp 41142 46
imp 41143 46
all 41144
imp 41145 46
imp 41146 46
all 41147
imp 41148 46
imp 41149 46
all 41150
imp 41151 46
imp 41152 46
all 41153
imp 41154 46
imp 41155 981
imp 41156 46
imp 41157 46
imp 41109 41158
imp 41159 46
imp 41067 41160
imp 125 41161
imp 538 41162
imp 41016 41163
imp 40969 41164
imp 40932 41165
imp 701 41166
imp 40885 41167
imp 24441 41168
all 41169
all 41170
all 41171
all 41172
all 41173
all 41174
all 41175
all 41176
all 41177
all 41178
all 41179
all 41180
all 41181
all 41182
all 41183
all 41184
imp 3997 337
imp 41186 46
imp 41187 46
+ 16732 714
+ 17806 41189
+ 41190 15
+ 16737 730
+ 17811 41192
+ 41193 24
= 41191 41194
+ 745 16727
+ 41196 714
+ 17818 41197
+ 41198 15
+ 763 16723
+ 41200 730
+ 17824 41201
+ 41202 15
= 41199 41203
imp 41204 46
imp 41195 41205
imp 41206 46
imp 41207 46
all 41208
imp 41209 46
imp 41210 46
all 41211
imp 41212 46
imp 41213 46
all 41214
imp 41215 46
imp 41216 46
all 41217
imp 41218 46
imp 41219 46
all 41220
imp 41221 46
imp 41222 46
all 41223
imp 41224 46
imp 41225 46
all 41226
imp 41227 46
imp 41228 46
all 41229
imp 41230 46
+ 17806 362
+ 41232 15
+ 17811 378
+ 41234 24
= 41233 41235
+ 17818 397
+ 41237 15
+ 17824 415
+ 41239 15
= 41238 41240
imp 41241 46
imp 41236 41242
imp 41243 46
imp 41244 46
all 41245
imp 41246 46
imp 41247 46
all 41248
imp 41249 46
imp 41250 46
all 41251
imp 41252 46
imp 41253 46
all 41254
imp 41255 46
imp 41256 46
all 41257
imp 41258 46
imp 41259 46
all 41260
imp 41261 46
imp 41262 46
all 41263
imp 41264 46
imp 41265 46
all 41266
imp 41267 46
+ 18665 350
+ 41269 362
+ 41270 15
+ 18671 370
+ 41272 378
+ 41273 24
= 41271 41274
+ 384 18659
+ 41276 350
+ 41277 397
+ 41278 15
+ 402 18654
+ 41280 370
+ 41281 415
+ 41282 15
= 41279 41283
imp 41284 46
imp 41275 41285
imp 41286 46
imp 41287 46
all 41288
imp 41289 46
imp 41290 46
all 41291
imp 41292 46
imp 41293 46
all 41294
imp 41295 46
imp 41296 46
all 41297
imp 41298 46
imp 41299 46
all 41300
imp 41301 46
imp 41302 46
all 41303
imp 41304 46
imp 41305 46
all 41306
imp 41307 46
imp 41308 46
all 41309
imp 41310 46
+ 16776 544
* 3697 41312
+ 16783 552
* 3696 41314
+ 41313 41315
+ 16769 561
+ 41317 544
* 875 41318
+ 16763 570
+ 41320 552
* 877 41321
+ 41319 41322
+ 41316 41323
+ 41324 23
* 3696 41312
* 3697 41314
+ 41326 41327
* 877 41318
* 875 41321
+ 41329 41330
+ 41328 41331
+ 41332 14
= 41325 41333
* 3697 41318
* 3696 41321
+ 41335 41336
* 877 41312
* 875 41314
+ 41338 41339
+ 41337 41340
+ 41341 41323
+ 41342 43
* 3696 41318
* 3697 41321
+ 41344 41345
* 875 41312
* 877 41314
+ 41347 41348
+ 41346 41349
+ 41350 41331
+ 41351 34
= 41343 41352
imp 41353 46
imp 41334 41354
imp 41355 46
imp 4360 46
imp 61 41357
imp 41358 46
imp 41359 46
imp 601 41360
imp 41361 46
imp 41362 46
all 41363
imp 41364 46
imp 41365 46
all 41366
imp 41367 46
imp 41368 46
all 41369
imp 41370 46
imp 41371 46
all 41372
imp 41373 46
imp 41374 46
all 41375
imp 41376 46
imp 41377 46
all 41378
imp 41379 46
imp 41380 46
all 41381
imp 41382 46
imp 41383 46
all 41384
imp 41385 46
imp 41386 46
all 41387
imp 41388 46
imp 41389 46
all 41390
imp 41391 46
imp 41392 46
all 41393
imp 41394 46
imp 41395 46
all 41396
imp 41397 46
imp 40255 612
imp 41399 46
imp 41400 46
imp 61 41401
imp 41402 46
imp 41403 46
imp 601 41404
imp 41405 46
imp 41406 46
all 41407
imp 41408 46
imp 41409 46
all 41410
imp 41411 46
imp 41412 46
all 41413
imp 41414 46
imp 41415 46
all 41416
imp 41417 46
imp 41418 46
all 41419
imp 41420 46
imp 41421 46
all 41422
imp 41423 46
imp 41424 46
all 41425
imp 41426 46
imp 41427 46
all 41428
imp 41429 46
imp 41430 46
all 41431
imp 41432 46
imp 41433 46
all 41434
imp 41435 46
imp 41436 46
all 41437
imp 41438 46
imp 41439 46
all 41440
imp 41441 46
imp 41442 981
imp 41443 46
imp 41444 46
imp 41398 41445
imp 41446 46
imp 41356 41447
imp 125 41448
imp 538 41449
imp 41311 41450
imp 41268 41451
imp 41231 41452
imp 701 41453
imp 41188 41454
imp 23923 41455
all 41456
all 41457
all 41458
all 41459
all 41460
all 41461
all 41462
all 41463
all 41464
all 41465
all 41466
all 41467
all 41468
all 41469
all 41470
all 41471
all 41472
= 3993 330
imp 41474 337
imp 41475 46
imp 41476 46
+ 15813 710
+ 41478 714
+ 17310 41479
+ 41480 15
+ 15808 726
+ 41482 730
+ 17315 41483
+ 41484 24
= 41481 41485
+ 15797 747
+ 745 41487
+ 41488 714
+ 17322 41489
+ 41490 15
+ 15802 765
+ 763 41492
+ 41493 730
+ 17328 41494
+ 41495 15
= 41491 41496
imp 41497 46
imp 41486 41498
imp 41499 46
imp 41500 46
all 41501
imp 41502 46
imp 41503 46
all 41504
imp 41505 46
imp 41506 46
all 41507
imp 41508 46
imp 41509 46
all 41510
imp 41511 46
imp 41512 46
all 41513
imp 41514 46
imp 41515 46
all 41516
imp 41517 46
imp 41518 46
all 41519
imp 41520 46
imp 41521 46
all 41522
imp 41523 46
+ 17310 362
+ 41525 15
+ 17315 378
+ 41527 24
= 41526 41528
+ 17322 397
+ 41530 15
+ 17328 415
+ 41532 15
= 41531 41533
imp 41534 46
imp 41529 41535
imp 41536 46
imp 41537 46
all 41538
imp 41539 46
imp 41540 46
all 41541
imp 41542 46
imp 41543 46
all 41544
imp 41545 46
imp 41546 46
all 41547
imp 41548 46
imp 41549 46
all 41550
imp 41551 46
imp 41552 46
all 41553
imp 41554 46
imp 41555 46
all 41556
imp 41557 46
imp 41558 46
all 41559
imp 41560 46
+ 17821 344
+ 41562 350
+ 41563 362
+ 41564 15
+ 17815 366
+ 41566 370
+ 41567 378
+ 41568 24
= 41565 41569
+ 17804 386
+ 384 41571
+ 41572 350
+ 41573 397
+ 41574 15
+ 17809 404
+ 402 41576
+ 41577 370
+ 41578 415
+ 41579 15
= 41575 41580
imp 41581 46
imp 41570 41582
imp 41583 46
imp 41584 46
all 41585
imp 41586 46
imp 41587 46
all 41588
imp 41589 46
imp 41590 46
all 41591
imp 41592 46
imp 41593 46
all 41594
imp 41595 46
imp 41596 46
all 41597
imp 41598 46
imp 41599 46
all 41600
imp 41601 46
imp 41602 46
all 41603
imp 41604 46
imp 41605 46
all 41606
imp 41607 46
+ 16312 540
+ 41609 544
* 3693 41610
+ 547 16319
+ 41612 552
* 3697 41613
+ 41611 41614
+ 16305 557
+ 41616 561
+ 41617 544
* 877 41618
+ 565 16299
+ 41620 570
+ 41621 552
* 3696 41622
+ 41619 41623
+ 41615 41624
+ 41625 23
* 3697 41610
* 3693 41613
+ 41627 41628
* 3696 41618
* 877 41622
+ 41630 41631
+ 41629 41632
+ 41633 14
= 41626 41634
* 3693 41618
* 3697 41622
+ 41636 41637
* 3696 41610
* 877 41613
+ 41639 41640
+ 41638 41641
+ 41642 41624
+ 41643 43
* 3697 41618
* 3693 41622
+ 41645 41646
* 877 41610
* 3696 41613
+ 41648 41649
+ 41647 41650
+ 41651 41632
+ 41652 34
= 41644 41653
imp 41654 46
imp 41635 41655
imp 41656 46
imp 4522 46
imp 61 41658
imp 41659 46
imp 41660 46
imp 601 41661
imp 41662 46
imp 41663 46
all 41664
imp 41665 46
imp 41666 46
all 41667
imp 41668 46
imp 41669 46
all 41670
imp 41671 46
imp 41672 46
all 41673
imp 41674 46
imp 41675 46
all 41676
imp 41677 46
imp 41678 46
all 41679
imp 41680 46
imp 41681 46
all 41682
imp 41683 46
imp 41684 46
all 41685
imp 41686 46
imp 41687 46
all 41688
imp 41689 46
imp 41690 46
all 41691
imp 41692 46
imp 41693 46
all 41694
imp 41695 46
imp 41696 46
all 41697
imp 41698 46
= 603 40563
imp 41700 612
imp 41701 46
imp 41702 46
imp 61 41703
imp 41704 46
imp 41705 46
imp 601 41706
imp 41707 46
imp 41708 46
all 41709
imp 41710 46
imp 41711 46
all 41712
imp 41713 46
imp 41714 46
all 41715
imp 41716 46
imp 41717 46
all 41718
imp 41719 46
imp 41720 46
all 41721
imp 41722 46
imp 41723 46
all 41724
imp 41725 46
imp 41726 46
all 41727
imp 41728 46
imp 41729 46
all 41730
imp 41731 46
imp 41732 46
all 41733
imp 41734 46
imp 41735 46
all 41736
imp 41737 46
imp 41738 46
all 41739
imp 41740 46
imp 41741 46
all 41742
imp 41743 46
imp 41744 981
imp 41745 46
imp 41746 46
imp 41699 41747
imp 41748 46
imp 41657 41749
imp 125 41750
imp 538 41751
imp 41608 41752
imp 41561 41753
imp 41524 41754
imp 701 41755
imp 41477 41756
imp 23412 41757
all 41758
all 41759
all 41760
all 41761
all 41762
all 41763
all 41764
all 41765
all 41766
all 41767
all 41768
all 41769
all 41770
all 41771
all 41772
all 41773
all 41774
all 41775
+ 16821 715
+ 41777 15
+ 16826 731
+ 41779 24
= 41778 41780
+ 16833 750
+ 41782 15
+ 16839 768
+ 41784 15
= 41783 41785
imp 41786 46
imp 41781 41787
imp 41788 46
imp 41789 46
all 41790
imp 41791 46
imp 41792 46
all 41793
imp 41794 46
imp 41795 46
all 41796
imp 41797 46
imp 41798 46
all 41799
imp 41800 46
imp 41801 46
all 41802
imp 41803 46
imp 41804 46
all 41805
imp 41806 46
imp 41807 46
all 41808
imp 41809 46
imp 41810 46
all 41811
imp 41812 46
+ 16821 362
+ 41814 15
+ 16826 378
+ 41816 24
= 41815 41817
+ 16833 397
+ 41819 15
+ 16839 415
+ 41821 15
= 41820 41822
imp 41823 46
imp 41818 41824
imp 41825 46
imp 41826 46
all 41827
imp 41828 46
imp 41829 46
all 41830
imp 41831 46
imp 41832 46
all 41833
imp 41834 46
imp 41835 46
all 41836
imp 41837 46
imp 41838 46
all 41839
imp 41840 46
imp 41841 46
all 41842
imp 41843 46
imp 41844 46
all 41845
imp 41846 46
imp 41847 46
all 41848
imp 41849 46
* 3691 545
* 3693 553
+ 41851 41852
* 3696 563
* 3697 572
+ 41854 41855
+ 41853 41856
+ 41857 23
* 3693 545
* 3691 553
+ 41859 41860
* 3697 563
* 3696 572
+ 41862 41863
+ 41861 41864
+ 41865 14
= 41858 41866
* 3691 563
* 3693 572
+ 41868 41869
* 3697 545
* 3696 553
+ 41871 41872
+ 41870 41873
+ 41874 41856
+ 41875 43
* 3693 563
* 3691 572
+ 41877 41878
* 3696 545
* 3697 553
+ 41880 41881
+ 41879 41882
+ 41883 41864
+ 41884 34
= 41876 41885
imp 41886 46
imp 41867 41887
imp 41888 46
imp 4684 46
imp 61 41890
imp 41891 46
imp 41892 46
imp 601 41893
imp 41894 46
imp 41895 46
all 41896
imp 41897 46
imp 41898 46
all 41899
imp 41900 46
imp 41901 46
all 41902
imp 41903 46
imp 41904 46
all 41905
imp 41906 46
imp 41907 46
all 41908
imp 41909 46
imp 41910 46
all 41911
imp 41912 46
imp 41913 46
all 41914
imp 41915 46
imp 41916 46
all 41917
imp 41918 46
imp 41919 46
all 41920
imp 41921 46
imp 41922 46
all 41923
imp 41924 46
imp 41925 46
all 41926
imp 41927 46
imp 41928 46
all 41929
imp 41930 46
imp 41931 984
imp 41932 46
imp 41889 41933
imp 125 41934
imp 538 41935
imp 445 41936
imp 41850 41937
imp 41813 41938
imp 701 41939
imp 340 41940
imp 22913 41941
all 41942
all 41943
all 41944
all 41945
all 41946
all 41947
all 41948
all 41949
all 41950
all 41951
all 41952
all 41953
all 41954
all 41955
all 41956
all 41957
all 41958
all 41959
all 41960
= 21953 686
imp 41962 46
imp 21428 41963
imp 41964 46
imp 41965 46
+ 15897 706
+ 15441 41967
+ 41968 715
+ 41969 15
+ 15892 722
+ 15448 41971
+ 41972 731
+ 41973 24
= 41970 41974
+ 15909 736
+ 41976 15435
+ 41977 41967
+ 41978 750
+ 41979 15
+ 15903 754
+ 41981 15429
+ 41982 41971
+ 41983 768
+ 41984 15
= 41980 41985
imp 41986 46
imp 41975 41987
imp 41988 46
imp 41989 46
all 41990
imp 41991 46
imp 41992 46
all 41993
imp 41994 46
imp 41995 46
all 41996
imp 41997 46
imp 41998 46
all 41999
imp 42000 46
imp 42001 46
all 42002
imp 42003 46
imp 42004 46
all 42005
imp 42006 46
imp 42007 46
all 42008
imp 42009 46
imp 42010 46
all 42011
imp 42012 46
+ 41968 362
+ 42014 15
+ 41972 378
+ 42016 24
= 42015 42017
+ 41978 397
+ 42019 15
+ 41983 415
+ 42021 15
= 42020 42022
imp 42023 46
imp 42018 42024
imp 42025 46
imp 42026 46
all 42027
imp 42028 46
imp 42029 46
all 42030
imp 42031 46
imp 42032 46
all 42033
imp 42034 46
imp 42035 46
all 42036
imp 42037 46
imp 42038 46
all 42039
imp 42040 46
imp 42041 46
all 42042
imp 42043 46
imp 42044 46
all 42045
imp 42046 46
imp 42047 46
all 42048
imp 42049 46
* 15800 545
+ 42051 41860
+ 839 41869
+ 42052 42053
+ 42054 23
* 15800 553
+ 41851 42056
+ 41877 848
+ 42057 42058
+ 42059 14
= 42055 42060
* 15800 563
+ 42062 41878
+ 41859 857
+ 42063 42064
+ 42065 42053
+ 42066 43
* 15800 572
+ 41868 42068
+ 865 41852
+ 42069 42070
+ 42071 42058
+ 42072 34
= 42067 42073
imp 42074 46
imp 42061 42075
imp 42076 46
= 881 4842
imp 42078 46
imp 4840 42079
imp 42080 46
imp 42081 46
imp 61 42082
imp 42083 46
imp 42084 46
imp 601 42085
imp 42086 46
imp 42087 46
all 42088
imp 42089 46
imp 42090 46
all 42091
imp 42092 46
imp 42093 46
all 42094
imp 42095 46
imp 42096 46
all 42097
imp 42098 46
imp 42099 46
all 42100
imp 42101 46
imp 42102 46
all 42103
imp 42104 46
imp 42105 46
all 42106
imp 42107 46
imp 42108 46
all 42109
imp 42110 46
imp 42111 46
all 42112
imp 42113 46
imp 42114 46
all 42115
imp 42116 46
imp 42117 46
all 42118
imp 42119 46
imp 42120 46
all 42121
imp 42122 46
imp 42123 984
imp 42124 46
imp 42077 42125
imp 125 42126
imp 538 42127
imp 445 42128
imp 42050 42129
imp 42013 42130
imp 701 42131
imp 340 42132
imp 41966 42133
all 42134
all 42135
all 42136
all 42137
all 42138
all 42139
all 42140
all 42141
all 42142
all 42143
all 42144
all 42145
all 42146
all 42147
all 42148
all 42149
all 42150
all 42151
all 42152
all 42153
imp 20878 688
imp 42155 46
imp 42156 46
+ 14983 707
+ 42158 715
+ 42159 15
+ 14991 723
+ 42161 731
+ 42162 24
= 42160 42163
+ 737 14976
+ 42165 707
+ 42166 750
+ 42167 15
+ 755 14969
+ 42169 723
+ 42170 768
+ 42171 15
= 42168 42172
imp 42173 46
imp 42164 42174
imp 42175 46
imp 42176 46
all 42177
imp 42178 46
imp 42179 46
all 42180
imp 42181 46
imp 42182 46
all 42183
imp 42184 46
imp 42185 46
all 42186
imp 42187 46
imp 42188 46
all 42189
imp 42190 46
imp 42191 46
all 42192
imp 42193 46
imp 42194 46
all 42195
imp 42196 46
imp 42197 46
all 42198
imp 42199 46
+ 42158 362
+ 42201 15
+ 42161 378
+ 42203 24
= 42202 42204
+ 42166 397
+ 42206 15
+ 42170 415
+ 42208 15
= 42207 42209
imp 42210 46
imp 42205 42211
imp 42212 46
imp 42213 46
all 42214
imp 42215 46
imp 42216 46
all 42217
imp 42218 46
imp 42219 46
all 42220
imp 42221 46
imp 42222 46
all 42223
imp 42224 46
imp 42225 46
all 42226
imp 42227 46
imp 42228 46
all 42229
imp 42230 46
imp 42231 46
all 42232
imp 42233 46
imp 42234 46
all 42235
imp 42236 46
* 15805 545
+ 42238 42056
+ 42239 841
+ 42240 23
* 15805 553
+ 42051 42242
+ 42243 849
+ 42244 14
= 42241 42245
* 15805 563
+ 42247 42068
+ 42248 858
+ 42249 841
+ 42250 43
* 15805 572
+ 42062 42252
+ 42253 867
+ 42254 849
+ 42255 34
= 42251 42256
imp 42257 46
imp 42246 42258
imp 42259 46
imp 5002 885
imp 42261 46
imp 42262 46
imp 61 42263
imp 42264 46
imp 42265 46
imp 601 42266
imp 42267 46
imp 42268 46
all 42269
imp 42270 46
imp 42271 46
all 42272
imp 42273 46
imp 42274 46
all 42275
imp 42276 46
imp 42277 46
all 42278
imp 42279 46
imp 42280 46
all 42281
imp 42282 46
imp 42283 46
all 42284
imp 42285 46
imp 42286 46
all 42287
imp 42288 46
imp 42289 46
all 42290
imp 42291 46
imp 42292 46
all 42293
imp 42294 46
imp 42295 46
all 42296
imp 42297 46
imp 42298 46
all 42299
imp 42300 46
imp 42301 46
all 42302
imp 42303 46
imp 42304 984
imp 42305 46
imp 42260 42306
imp 125 42307
imp 538 42308
imp 445 42309
imp 42237 42310
imp 42200 42311
imp 701 42312
imp 340 42313
imp 42157 42314
all 42315
all 42316
all 42317
all 42318
all 42319
all 42320
all 42321
all 42322
all 42323
all 42324
all 42325
all 42326
all 42327
all 42328
all 42329
all 42330
all 42331
all 42332
all 42333
all 42334
all 42335
= 19744 683
imp 42337 688
imp 42338 46
imp 42339 46
+ 14532 703
+ 42341 707
+ 42342 715
+ 42343 15
+ 14540 719
+ 42345 723
+ 42346 731
+ 42347 24
= 42344 42348
+ 14526 739
+ 737 42350
+ 42351 707
+ 42352 750
+ 42353 15
+ 14519 757
+ 755 42355
+ 42356 723
+ 42357 768
+ 42358 15
= 42354 42359
imp 42360 46
imp 42349 42361
imp 42362 46
imp 42363 46
all 42364
imp 42365 46
imp 42366 46
all 42367
imp 42368 46
imp 42369 46
all 42370
imp 42371 46
imp 42372 46
all 42373
imp 42374 46
imp 42375 46
all 42376
imp 42377 46
imp 42378 46
all 42379
imp 42380 46
imp 42381 46
all 42382
imp 42383 46
imp 42384 46
all 42385
imp 42386 46
+ 42342 362
+ 42388 15
+ 42346 378
+ 42390 24
= 42389 42391
+ 42352 397
+ 42393 15
+ 42357 415
+ 42395 15
= 42394 42396
imp 42397 46
imp 42392 42398
imp 42399 46
imp 42400 46
all 42401
imp 42402 46
imp 42403 46
all 42404
imp 42405 46
imp 42406 46
all 42407
imp 42408 46
imp 42409 46
all 42410
imp 42411 46
imp 42412 46
all 42413
imp 42414 46
imp 42415 46
all 42416
imp 42417 46
imp 42418 46
all 42419
imp 42420 46
imp 42421 46
all 42422
imp 42423 46
* 15342 545
+ 42425 837
+ 42426 841
+ 42427 23
* 15342 553
+ 844 42429
+ 42430 849
+ 42431 14
= 42428 42432
* 15342 563
+ 42434 854
+ 42435 858
+ 42436 841
+ 42437 43
* 15342 572
+ 862 42439
+ 42440 867
+ 42441 849
+ 42442 34
= 42438 42443
imp 42444 46
imp 42433 42445
imp 42446 46
= 876 5163
imp 42448 885
imp 42449 46
imp 42450 46
imp 61 42451
imp 42452 46
imp 42453 46
imp 601 42454
imp 42455 46
imp 42456 46
all 42457
imp 42458 46
imp 42459 46
all 42460
imp 42461 46
imp 42462 46
all 42463
imp 42464 46
imp 42465 46
all 42466
imp 42467 46
imp 42468 46
all 42469
imp 42470 46
imp 42471 46
all 42472
imp 42473 46
imp 42474 46
all 42475
imp 42476 46
imp 42477 46
all 42478
imp 42479 46
imp 42480 46
all 42481
imp 42482 46
imp 42483 46
all 42484
imp 42485 46
imp 42486 46
all 42487
imp 42488 46
imp 42489 46
all 42490
imp 42491 46
imp 42492 984
imp 42493 46
imp 42447 42494
imp 125 42495
imp 538 42496
imp 445 42497
imp 42424 42498
imp 42387 42499
imp 701 42500
imp 340 42501
imp 42340 42502
all 42503
all 42504
all 42505
all 42506
all 42507
all 42508
all 42509
all 42510
all 42511
all 42512
all 42513
all 42514
all 42515
all 42516
all 42517
all 42518
all 42519
all 42520
all 42521
all 42522
all 42523
all 42524
mp 1031 3690 3690
spec 1018 327 42526
spec 42525 329 42527
spec 42336 332 42528
spec 42154 334 42529
spec 41961 217 42530
spec 41776 219 42531
spec 41473 222 42532
spec 41185 224 42533
spec 40880 71 42534
spec 40686 73 42535
spec 40375 78 42536
spec 40076 76 42537
spec 39770 0 42538
spec 39574 3 42539
spec 39320 10 42540
spec 39072 7 42541
spec 38820 352 42542
spec 38654 354 42543
spec 38408 357 42544
spec 38167 359 42545
spec 37923 1 42546
spec 37902 4 42547
spec 37490 8 42548
spec 37082 11 42549
mp 340 42550 3690
mp 701 42551 3690
mp 2256 42552 3690
mp 445 42553 3690
mp 3556 42554 3690
mp 3593 42555 3690
mp 1409 42556 3690
mp 20791 42557 3690
mp 3475 42558 3690
mp 3689 36623 42559
intro 42560
mp 2256 3690 3690
intro 42562
intro 42563
mp 3595 3690 42564
intro 42565
dne 42566
mp 2256 42561 42567
intro 42568
mp 701 3690 3690
intro 42570
intro 42571
mp 3595 3690 42572
intro 42573
dne 42574
mp 701 42569 42575
intro 42576
mp 3596 3690 3690
intro 42578
intro 42579
mp 3598 3690 42580
intro 42581
dne 42582
mp 3596 42577 42583
intro 42584
mp 340 3690 3690
intro 42586
intro 42587
mp 3598 3690 42588
intro 42589
dne 42590
mp 340 42585 42591
intro 42592
mp 3599 3690 3690
intro 42594
intro 42595
mp 3601 3690 42596
intro 42597
dne 42598
mp 3599 42593 42599
intro 42600
mp 3593 3690 3690
intro 42602
intro 42603
mp 3601 3690 42604
intro 42605
dne 42606
mp 3593 42601 42607
intro 42608
mp 3602 3690 3690
intro 42610
intro 42611
mp 3604 3690 42612
intro 42613
dne 42614
mp 3602 42609 42615
intro 42616
mp 3556 3690 3690
intro 42618
intro 42619
mp 3604 3690 42620
intro 42621
dne 42622
mp 3556 42617 42623
intro 42624
mp 3605 3690 3690
intro 42626
intro 42627
mp 3607 3690 42628
intro 42629
dne 42630
mp 3605 42625 42631
intro 42632
mp 445 3690 3690
intro 42634
intro 42635
mp 3607 3690 42636
intro 42637
dne 42638
mp 445 42633 42639
intro 42640
mp 3608 3690 3690
intro 42642
intro 42643
mp 3610 3690 42644
intro 42645
dne 42646
mp 3608 42641 42647
intro 42648
mp 3519 3690 3690
intro 42650
intro 42651
mp 3610 3690 42652
intro 42653
dne 42654
mp 3519 42649 42655
intro 42656
mp 3611 3690 3690
intro 42658
intro 42659
mp 3613 3690 42660
intro 42661
dne 42662
mp 3611 42657 42663
intro 42664
mp 3497 3690 3690
intro 42666
intro 42667
mp 3613 3690 42668
intro 42669
dne 42670
mp 3497 42665 42671
intro 42672
mp 3614 3690 3690
intro 42674
intro 42675
mp 3616 3690 42676
intro 42677
dne 42678
mp 3614 42673 42679
intro 42680
mp 3475 3690 3690
intro 42682
intro 42683
mp 3616 3690 42684
intro 42685
dne 42686
mp 3475 42681 42687
intro 42688
mp 3617 3690 3690
intro 42690
intro 42691
mp 3619 3690 42692
intro 42693
dne 42694
mp 3617 42689 42695
intro 42696
mp 1409 3690 3690
intro 42698
intro 42699
mp 3619 3690 42700
intro 42701
dne 42702
mp 1409 42697 42703
intro 42704
mp 3620 3690 3690
intro 42706
intro 42707
mp 3622 3690 42708
intro 42709
dne 42710
mp 3620 42705 42711
intro 42712
mp 3406 3690 3690
intro 42714
intro 42715
mp 3622 3690 42716
intro 42717
dne 42718
mp 3406 42713 42719
intro 42720
mp 3623 3690 3690
intro 42722
intro 42723
mp 3625 3690 42724
intro 42725
dne 42726
mp 3623 42721 42727
intro 42728
mp 3383 3690 3690
intro 42730
intro 42731
mp 3625 3690 42732
intro 42733
dne 42734
mp 3383 42729 42735
intro 42736
mp 3626 3690 3690
intro 42738
intro 42739
mp 3628 3690 42740
intro 42741
dne 42742
mp 3626 42737 42743
intro 42744
mp 3358 3690 3690
intro 42746
intro 42747
mp 3628 3690 42748
intro 42749
dne 42750
mp 3358 42745 42751
intro 42752
mp 3629 3690 3690
intro 42754
intro 42755
mp 3631 3690 42756
intro 42757
dne 42758
mp 3629 42753 42759
intro 42760
mp 3339 3690 3690
intro 42762
intro 42763
mp 3631 3690 42764
intro 42765
dne 42766
mp 3339 42761 42767
intro 42768
mp 3632 42769 3690
intro 42770
intro 42771
gen 42772
gen 42773
gen 42774
gen 42775
gen 42776
gen 42777
gen 42778
gen 42779
gen 42780
gen 42781
gen 42782
gen 42783
gen 42784
gen 42785
gen 42786
gen 42787
gen 42788
gen 42789
gen 42790
gen 42791
gen 42792
gen 42793
gen 42794
gen 42795
gen 42796
gen 42797
gen 42798
gen 42799
gen 42800
gen 42801
gen 42802
gen 42803
gen 42804
gen 42805
gen 42806
gen 42807
intro 42808
intro 42809
intro 42810
intro 42811
intro 42812
intro 42813
mp 2191 3690 3690
intro 42815
intro 42816
mp 2193 3690 42817
intro 42818
dne 42819
mp 2188 3690 3690
intro 42821
intro 42822
mp 2190 42820 42823
intro 42824
dne 42825
mp 2185 3690 3690
intro 42827
intro 42828
mp 2187 42826 42829
intro 42830
dne 42831
mp 2182 3690 3690
intro 42833
intro 42834
mp 2184 42832 42835
intro 42836
dne 42837
mp 1842 3690 3690
intro 42839
intro 42840
mp 2181 42838 42841
intro 42842
dne 42843
intro 42844
mp 3306 42814 42845
intro 42846
mp 3300 3690 3690
intro 42848
intro 42849
mp 3302 3690 42850
intro 42851
dne 42852
mp 3297 3690 3690
intro 42854
intro 42855
mp 3299 42853 42856
intro 42857
dne 42858
mp 3294 3690 3690
intro 42860
intro 42861
mp 3296 42859 42862
intro 42863
dne 42864
mp 3206 3690 3690
intro 42866
intro 42867
mp 3293 42865 42868
intro 42869
dne 42870
intro 42871
mp 3305 42847 42872
intro 42873
mp 3291 3690 3690
intro 42875
intro 42876
mp 3293 42865 42877
intro 42878
dne 42879
mp 3220 3690 3690
intro 42881
intro 42882
mp 3290 42880 42883
intro 42884
dne 42885
intro 42886
mp 3304 42874 42887
intro 42888
mp 2890 3690 3690
intro 42890
intro 42891
mp 2892 3690 42892
intro 42893
dne 42894
mp 2887 3690 3690
intro 42896
intro 42897
mp 2889 42895 42898
intro 42899
dne 42900
mp 2808 3690 3690
intro 42902
intro 42903
mp 2886 42901 42904
intro 42905
dne 42906
intro 42907
mp 2895 42889 42908
intro 42909
mp 2754 3690 3690
intro 42911
intro 42912
mp 2889 42895 42913
intro 42914
dne 42915
intro 42916
mp 2894 42910 42917
intro 42918
mp 2246 3690 3690
intro 42920
intro 42921
mp 2602 3690 42922
intro 42923
dne 42924
intro 42925
mp 2604 42919 42926
intro 42927
mp 1322 3690 3690
intro 42929
intro 42930
mp 2190 42820 42931
intro 42932
dne 42933
intro 42934
mp 2195 42928 42935
intro 42936
mp 1028 3690 3690
intro 42938
intro 42939
mp 1030 3690 42940
intro 42941
dne 42942
mp 1025 3690 3690
intro 42944
intro 42945
mp 1027 42943 42946
intro 42947
dne 42948
mp 1022 3690 3690
intro 42950
intro 42951
mp 1024 42949 42952
intro 42953
dne 42954
mp 1019 3690 3690
intro 42956
intro 42957
mp 1021 42955 42958
intro 42959
dne 42960
intro 42961
mp 1032 42937 42962"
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
