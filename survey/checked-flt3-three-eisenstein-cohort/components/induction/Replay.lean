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
  peanis_table% "v n20
z
+ 0 1
v n19
+ 3 1
= 2 4
v n18
+ 6 1
v n17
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
v n31
+ 27 28
* 18 16
* 1 19
+ 30 31
* 18 22
* 1 24
+ 33 34
+ 32 35
v n32
+ 36 37
= 29 38
+ 26 32
+ 40 26
v n29
+ 41 42
+ 35 21
+ 44 35
v n30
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
v n27
+ 27 65
v n28
+ 36 67
= 66 68
v n25
+ 41 70
v n26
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
v n23
+ 27 91
v n24
+ 36 93
= 92 94
v n21
+ 41 96
v n22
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
v n36
* 116 117
v n6
v n35
* 119 120
+ 118 121
v n4
v n34
* 123 124
v n5
v n33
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
v n15
+ 137 311
v n16
+ 153 313
= 312 314
v n13
+ 172 316
v n14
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
v n11
+ 384 385
* 19 67
* 16 65
+ 387 388
* 22 72
* 24 70
+ 390 391
+ 389 392
v n12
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
v n9
+ 404 405
* 19 72
* 16 70
+ 407 408
* 24 67
* 22 65
+ 410 411
+ 409 412
+ 413 392
v n10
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
+ 481 116
* 19 93
* 16 91
+ 483 484
* 22 98
* 24 96
+ 486 487
+ 485 488
v n8
+ 489 490
= 482 491
* 16 98
* 19 96
+ 493 494
* 22 93
* 24 91
+ 496 497
+ 495 498
+ 499 480
+ 500 126
* 19 98
* 16 96
+ 502 503
* 24 93
* 22 91
+ 505 506
+ 504 507
+ 508 488
+ 509 119
= 501 510
imp 511 11
imp 492 512
imp 513 11
imp 514 11
imp 474 515
imp 516 11
imp 517 11
all 518
imp 519 11
imp 520 11
all 521
imp 522 11
imp 523 11
all 524
imp 525 11
imp 526 11
all 527
imp 528 11
+ 394 490
* 311 123
* 313 16
+ 531 532
* 318 19
* 316 22
+ 534 535
+ 533 536
+ 530 537
+ 385 116
* 313 123
* 311 16
+ 540 541
* 316 19
* 318 22
+ 543 544
+ 542 545
+ 539 546
= 538 547
+ 415 119
* 311 19
* 313 22
+ 550 551
* 316 123
* 318 16
+ 553 554
+ 552 555
+ 556 536
+ 549 557
+ 405 126
* 313 19
* 311 22
+ 560 561
* 318 123
* 316 16
+ 563 564
+ 562 565
+ 566 545
+ 559 567
= 558 568
imp 569 11
imp 548 570
imp 571 11
imp 572 11
imp 529 573
imp 574 11
imp 575 11
imp 435 576
imp 577 11
imp 578 11
imp 338 579
imp 580 11
imp 581 11
imp 271 582
imp 583 11
imp 584 11
imp 220 585
imp 586 11
imp 587 11
imp 115 588
imp 589 11
imp 590 11
imp 90 591
imp 592 11
imp 593 11
imp 64 594
imp 595 11
imp 596 11
imp 15 597
imp 598 11
* 0 0
* 3 3
+ 600 601
* 3 6
* 0 8
+ 603 604
+ 602 605
* 6 6
* 8 8
+ 607 608
+ 606 609
+ 610 1
* 3 0
* 0 3
+ 612 613
* 0 6
* 3 8
+ 615 616
+ 614 617
* 8 6
* 6 8
+ 619 620
+ 618 621
+ 622 24
= 611 623
s 22
+ 625 24
= 626 46
imp 627 11
all 628
imp 629 11
imp 599 11
imp 630 631
imp 632 11
imp 633 11
imp 624 634
imp 635 11
imp 636 11
all 637
imp 638 11
imp 639 11
all 640
imp 641 11
imp 642 11
all 643
imp 644 11
imp 645 11
all 646
imp 647 11
imp 648 11
all 649
imp 650 11
imp 651 11
all 652
imp 653 11
imp 654 11
all 655
imp 656 11
imp 657 11
all 658
imp 659 11
imp 660 11
all 661
imp 662 11
imp 663 11
all 664
imp 665 11
imp 666 11
all 667
imp 668 11
imp 669 11
all 670
imp 671 11
imp 672 11
all 673
imp 674 11
imp 675 11
all 676
imp 677 11
imp 678 11
all 679
imp 680 11
imp 681 11
all 682
imp 683 11
imp 684 11
all 685
imp 686 11
imp 687 11
all 688
imp 689 11
imp 690 11
all 691
imp 692 11
imp 693 11
all 694
imp 695 11
imp 696 11
all 697
imp 698 11
imp 699 11
all 700
imp 701 11
imp 702 11
all 703
imp 704 11
imp 705 11
all 706
imp 707 11
imp 708 11
all 709
imp 710 11
imp 711 11
all 712
imp 713 11
imp 714 11
all 715
imp 716 11
imp 717 11
all 718
imp 719 11
imp 720 11
all 721
imp 722 11
imp 624 723
imp 599 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
all 745
all 746
all 747
all 748
all 749
all 750
all 751
all 752
all 753
= 4 7
+ 313 1
= 9 756
imp 757 11
imp 755 758
imp 759 11
imp 760 11
+ 27 46
+ 36 28
= 762 763
+ 41 67
+ 45 42
= 765 766
imp 767 11
imp 764 768
imp 769 11
imp 770 11
all 771
imp 772 11
imp 773 11
all 774
imp 775 11
imp 776 11
all 777
imp 778 11
imp 779 11
all 780
imp 781 11
imp 782 11
+ 27 72
+ 36 65
= 784 785
+ 41 93
+ 45 70
= 787 788
imp 789 11
imp 786 790
imp 791 11
imp 792 11
all 793
imp 794 11
imp 795 11
all 796
imp 797 11
imp 798 11
all 799
imp 800 11
imp 801 11
all 802
imp 803 11
imp 804 11
+ 27 98
+ 36 91
= 806 807
+ 41 0
+ 45 96
= 809 810
imp 811 11
imp 808 812
imp 813 11
imp 814 11
all 815
imp 816 11
imp 817 11
all 818
imp 819 11
imp 820 11
all 821
imp 822 11
imp 823 11
all 824
imp 825 11
+ 141 175
* 126 37
+ 144 828
+ 827 829
+ 148 183
+ 151 400
+ 831 832
+ 830 833
+ 834 1
+ 121 157
* 123 37
+ 128 837
+ 836 838
+ 132 165
+ 135 410
+ 840 841
+ 839 842
+ 843 18
= 835 844
* 119 37
+ 176 846
+ 179 125
+ 847 848
+ 849 829
+ 184 387
+ 187 134
+ 851 852
+ 853 832
+ 850 854
+ 855 1
* 116 37
+ 158 857
+ 161 143
+ 858 859
+ 860 838
+ 166 378
+ 169 150
+ 862 863
+ 864 841
+ 861 865
+ 866 1
= 856 867
imp 868 11
imp 845 869
imp 870 11
imp 871 11
all 872
imp 873 11
imp 874 11
all 875
imp 876 11
imp 877 11
all 878
imp 879 11
imp 880 11
all 881
imp 882 11
imp 883 11
all 884
imp 885 11
imp 886 11
all 887
imp 888 11
imp 889 11
all 890
imp 891 11
imp 892 11
all 893
imp 894 11
+ 229 251
+ 551 233
+ 896 897
+ 898 1
+ 241 222
* 313 24
+ 224 901
+ 900 902
+ 903 18
= 899 904
+ 247 225
+ 250 560
+ 906 907
+ 908 897
+ 909 1
+ 232 239
+ 532 242
+ 911 912
+ 913 902
+ 914 1
= 910 915
imp 916 11
imp 905 917
imp 918 11
imp 919 11
all 920
imp 921 11
imp 922 11
all 923
imp 924 11
imp 925 11
all 926
imp 927 11
imp 928 11
all 929
imp 930 11
+ 273 283
* 67 42
* 42 67
+ 933 934
+ 932 935
+ 936 19
+ 302 298
+ 284 339
+ 938 939
+ 940 16
= 937 941
* 46 67
+ 290 943
* 67 46
+ 293 945
+ 944 946
+ 947 935
+ 948 24
* 28 67
+ 276 950
* 67 28
+ 952 275
+ 951 953
+ 954 939
+ 955 22
= 949 956
imp 957 11
imp 942 958
imp 959 11
+ 833 318
+ 842 311
= 961 962
+ 854 394
+ 865 316
= 964 965
imp 966 11
imp 963 967
imp 968 11
imp 969 11
imp 960 970
imp 971 11
imp 972 11
all 973
imp 974 11
imp 975 11
all 976
imp 977 11
imp 978 11
all 979
imp 980 11
imp 981 11
all 982
imp 983 11
+ 340 350
* 93 70
* 70 93
+ 986 987
+ 985 988
+ 989 19
+ 369 365
+ 351 436
+ 991 992
+ 993 16
= 990 994
* 72 93
+ 357 996
* 93 72
+ 360 998
+ 997 999
+ 1000 988
+ 1001 24
* 65 93
+ 343 1003
* 93 65
+ 1005 342
+ 1004 1006
+ 1007 992
+ 1008 22
= 1002 1009
imp 1010 11
imp 995 1011
imp 1012 11
+ 388 407
+ 391 496
+ 1014 1015
+ 1016 415
+ 379 397
+ 382 505
+ 1018 1019
+ 1020 385
= 1017 1021
+ 408 483
+ 411 381
+ 1023 1024
+ 1025 1015
+ 1026 490
+ 398 475
+ 401 390
+ 1028 1029
+ 1030 1019
+ 1031 405
= 1027 1032
imp 1033 11
imp 1022 1034
imp 1035 11
imp 1036 11
imp 1013 1037
imp 1038 11
imp 1039 11
all 1040
imp 1041 11
imp 1042 11
all 1043
imp 1044 11
imp 1045 11
all 1046
imp 1047 11
imp 1048 11
all 1049
imp 1050 11
+ 437 447
* 0 96
* 96 0
+ 1053 1054
+ 1052 1055
+ 1056 19
+ 466 462
+ 448 600
+ 1058 1059
+ 1060 16
= 1057 1061
* 98 0
+ 454 1063
* 0 98
+ 457 1065
+ 1064 1066
+ 1067 1055
+ 1068 24
* 91 0
+ 440 1070
* 0 91
+ 1072 439
+ 1071 1073
+ 1074 1059
+ 1075 22
= 1069 1076
imp 1077 11
imp 1062 1078
imp 1079 11
+ 484 502
* 22 0
+ 487 1082
+ 1081 1083
+ 1084 119
+ 476 493
* 24 0
+ 479 1087
+ 1086 1088
+ 1089 116
= 1085 1090
* 19 0
+ 503 1092
+ 506 478
+ 1093 1094
+ 1095 1083
+ 1096 123
* 16 0
+ 494 1098
+ 497 486
+ 1099 1100
+ 1101 1088
+ 1102 126
= 1097 1103
imp 1104 11
imp 1091 1105
imp 1106 11
imp 1107 11
imp 1080 1108
imp 1109 11
imp 1110 11
all 1111
imp 1112 11
imp 1113 11
all 1114
imp 1115 11
imp 1116 11
all 1117
imp 1118 11
imp 1119 11
all 1120
imp 1121 11
+ 554 550
* 394 24
+ 535 1124
+ 1123 1125
+ 539 1126
+ 541 534
* 394 22
* 316 24
+ 1129 1130
+ 1128 1131
+ 549 1132
= 1127 1133
* 311 24
+ 544 1135
* 394 16
+ 1137 543
+ 1136 1138
+ 1139 1125
+ 559 1140
+ 490 123
* 318 24
+ 561 1143
* 394 19
+ 564 1145
+ 1144 1146
+ 1147 1131
+ 1142 1148
= 1141 1149
imp 1150 11
imp 1134 1151
imp 1152 11
imp 1153 11
imp 1122 1154
imp 1155 11
imp 1156 11
imp 1051 1157
imp 1158 11
imp 1159 11
imp 984 1160
imp 1161 11
imp 1162 11
imp 931 1163
imp 1164 11
imp 1165 11
imp 895 1166
imp 1167 11
imp 1168 11
imp 826 1169
imp 1170 11
imp 1171 11
imp 805 1172
imp 1173 11
imp 1174 11
imp 783 1175
imp 1176 11
imp 1177 11
imp 761 1178
imp 1179 11
+ 601 607
* 3 313
+ 620 1182
+ 1181 1183
* 313 313
+ 608 1185
+ 1184 1186
+ 1187 1
* 6 3
+ 1189 603
* 6 313
+ 616 1191
+ 1190 1192
* 313 8
* 8 313
+ 1194 1195
+ 1193 1196
+ 1197 67
= 1188 1198
imp 1199 11
imp 1180 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
imp 754 1230"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
+ 62 5
+ 77 1
= 78 18
imp 79 44
all 80
imp 81 44
imp 82 67
all 83
all 84
all 85
= 7 5
imp 87 44
all 88
imp 89 44
imp 90 44
all 91
s 17
+ 93 1
= 94 6
imp 95 44
all 96
imp 97 44
imp 98 58
all 99
all 100
v n20
+ 102 0
v n19
+ 104 0
= 103 105
v n18
+ 107 0
v n17
+ 109 0
= 108 110
imp 111 44
imp 106 112
imp 113 44
imp 114 44
* 0 62
s 0
* 117 17
+ 116 118
* 0 5
* 117 1
+ 120 121
+ 119 122
v n31
+ 123 124
* 117 62
* 0 17
+ 126 127
* 117 5
* 0 1
+ 129 130
+ 128 131
v n32
+ 132 133
= 125 134
+ 122 128
+ 136 122
v n29
+ 137 138
+ 131 119
+ 140 131
v n30
+ 141 142
= 139 143
imp 144 44
imp 135 145
imp 146 44
imp 147 44
all 148
imp 149 44
imp 150 44
all 151
imp 152 44
imp 153 44
all 154
imp 155 44
imp 156 44
all 157
imp 158 44
imp 159 44
v n27
+ 123 161
v n28
+ 132 163
= 162 164
v n25
+ 137 166
v n26
+ 141 168
= 167 169
imp 170 44
imp 165 171
imp 172 44
imp 173 44
all 174
imp 175 44
imp 176 44
all 177
imp 178 44
imp 179 44
all 180
imp 181 44
imp 182 44
all 183
imp 184 44
imp 185 44
v n23
+ 123 187
v n24
+ 132 189
= 188 190
v n21
+ 137 192
v n22
+ 141 194
= 193 195
imp 196 44
imp 191 197
imp 198 44
imp 199 44
all 200
imp 201 44
imp 202 44
all 203
imp 204 44
imp 205 44
all 206
imp 207 44
imp 208 44
all 209
imp 210 44
v n7
v n36
* 212 213
v n6
v n35
* 215 216
+ 214 217
v n4
v n34
* 219 220
v n5
v n33
* 222 223
+ 221 224
+ 218 225
* 62 133
* 17 124
+ 227 228
* 1 142
* 5 138
+ 230 231
+ 229 232
+ 226 233
+ 234 0
* 215 213
* 212 216
+ 236 237
* 222 220
* 219 223
+ 239 240
+ 238 241
* 17 133
* 62 124
+ 243 244
* 5 142
* 1 138
+ 246 247
+ 245 248
+ 242 249
+ 250 117
= 235 251
* 212 220
* 215 223
+ 253 254
* 222 213
* 219 216
+ 256 257
+ 255 258
+ 259 225
* 62 142
* 17 138
+ 261 262
* 5 133
* 1 124
+ 264 265
+ 263 266
+ 267 232
+ 260 268
+ 269 0
* 215 220
* 212 223
+ 271 272
* 219 213
* 222 216
+ 274 275
+ 273 276
+ 277 241
* 17 142
* 62 138
+ 279 280
* 1 133
* 5 124
+ 282 283
+ 281 284
+ 285 248
+ 278 286
+ 287 0
= 270 288
imp 289 44
imp 252 290
imp 291 44
imp 292 44
all 293
imp 294 44
imp 295 44
all 296
imp 297 44
imp 298 44
all 299
imp 300 44
imp 301 44
all 302
imp 303 44
imp 304 44
all 305
imp 306 44
imp 307 44
all 308
imp 309 44
imp 310 44
all 311
imp 312 44
imp 313 44
all 314
imp 315 44
* 102 62
* 104 17
+ 317 318
* 109 5
* 107 1
+ 320 321
+ 319 322
+ 323 0
* 104 62
* 102 17
+ 325 326
* 107 5
* 109 1
+ 328 329
+ 327 330
+ 331 117
= 324 332
* 102 5
* 104 1
+ 334 335
* 107 62
* 109 17
+ 337 338
+ 336 339
+ 340 322
+ 341 0
* 104 5
* 102 1
+ 343 344
* 109 62
* 107 17
+ 346 347
+ 345 348
+ 349 330
+ 350 0
= 342 351
imp 352 44
imp 333 353
imp 354 44
imp 355 44
all 356
imp 357 44
imp 358 44
all 359
imp 360 44
imp 361 44
all 362
imp 363 44
imp 364 44
all 365
imp 366 44
* 133 133
* 124 124
+ 368 369
* 138 142
* 142 138
+ 371 372
+ 370 373
+ 374 17
* 124 133
* 133 124
+ 376 377
* 142 142
* 138 138
+ 379 380
+ 378 381
+ 382 62
= 375 383
* 133 142
* 124 138
+ 385 386
* 142 133
* 138 124
+ 388 389
+ 387 390
+ 391 373
+ 392 1
* 124 142
* 133 138
+ 394 395
* 138 133
* 142 124
+ 397 398
+ 396 399
+ 400 381
+ 401 5
= 393 402
imp 403 44
imp 384 404
imp 405 44
v n15
+ 233 407
v n16
+ 249 409
= 408 410
v n13
+ 268 412
v n14
+ 286 414
= 413 415
imp 416 44
imp 411 417
imp 418 44
imp 419 44
imp 406 420
imp 421 44
imp 422 44
all 423
imp 424 44
imp 425 44
all 426
imp 427 44
imp 428 44
all 429
imp 430 44
imp 431 44
all 432
imp 433 44
* 163 163
* 161 161
+ 435 436
* 166 168
* 168 166
+ 438 439
+ 437 440
+ 441 17
* 161 163
* 163 161
+ 443 444
* 168 168
* 166 166
+ 446 447
+ 445 448
+ 449 62
= 442 450
* 163 168
* 161 166
+ 452 453
* 168 163
* 166 161
+ 455 456
+ 454 457
+ 458 440
+ 459 1
* 161 168
* 163 166
+ 461 462
* 166 163
* 168 161
+ 464 465
+ 463 466
+ 467 448
+ 468 5
= 460 469
imp 470 44
imp 451 471
imp 472 44
* 62 163
* 17 161
+ 474 475
* 1 168
* 5 166
+ 477 478
+ 476 479
v n11
+ 480 481
* 17 163
* 62 161
+ 483 484
* 5 168
* 1 166
+ 486 487
+ 485 488
v n12
+ 489 490
= 482 491
* 62 168
* 17 166
+ 493 494
* 5 163
* 1 161
+ 496 497
+ 495 498
+ 499 479
v n9
+ 500 501
* 17 168
* 62 166
+ 503 504
* 1 163
* 5 161
+ 506 507
+ 505 508
+ 509 488
v n10
+ 510 511
= 502 512
imp 513 44
imp 492 514
imp 515 44
imp 516 44
imp 473 517
imp 518 44
imp 519 44
all 520
imp 521 44
imp 522 44
all 523
imp 524 44
imp 525 44
all 526
imp 527 44
imp 528 44
all 529
imp 530 44
* 189 189
* 187 187
+ 532 533
* 192 194
* 194 192
+ 535 536
+ 534 537
+ 538 17
* 187 189
* 189 187
+ 540 541
* 194 194
* 192 192
+ 543 544
+ 542 545
+ 546 62
= 539 547
* 189 194
* 187 192
+ 549 550
* 194 189
* 192 187
+ 552 553
+ 551 554
+ 555 537
+ 556 1
* 187 194
* 189 192
+ 558 559
* 192 189
* 194 187
+ 561 562
+ 560 563
+ 564 545
+ 565 5
= 557 566
imp 567 44
imp 548 568
imp 569 44
* 62 189
* 17 187
+ 571 572
* 1 194
* 5 192
+ 574 575
+ 573 576
+ 577 212
* 17 189
* 62 187
+ 579 580
* 5 194
* 1 192
+ 582 583
+ 581 584
v n8
+ 585 586
= 578 587
* 62 194
* 17 192
+ 589 590
* 5 189
* 1 187
+ 592 593
+ 591 594
+ 595 576
+ 596 222
* 17 194
* 62 192
+ 598 599
* 1 189
* 5 187
+ 601 602
+ 600 603
+ 604 584
+ 605 215
= 597 606
imp 607 44
imp 588 608
imp 609 44
imp 610 44
imp 570 611
imp 612 44
imp 613 44
all 614
imp 615 44
imp 616 44
all 617
imp 618 44
imp 619 44
all 620
imp 621 44
imp 622 44
all 623
imp 624 44
+ 490 586
* 407 219
* 409 62
+ 627 628
* 414 17
* 412 5
+ 630 631
+ 629 632
+ 626 633
+ 481 212
* 409 219
* 407 62
+ 636 637
* 412 17
* 414 5
+ 639 640
+ 638 641
+ 635 642
= 634 643
+ 511 215
* 407 17
* 409 5
+ 646 647
* 412 219
* 414 62
+ 649 650
+ 648 651
+ 652 632
+ 645 653
+ 501 222
* 409 17
* 407 5
+ 656 657
* 414 219
* 412 62
+ 659 660
+ 658 661
+ 662 641
+ 655 663
= 654 664
imp 665 44
imp 644 666
imp 667 44
imp 668 44
imp 625 669
imp 670 44
imp 671 44
imp 531 672
imp 673 44
imp 674 44
imp 434 675
imp 676 44
imp 677 44
imp 367 678
imp 679 44
imp 680 44
imp 316 681
imp 682 44
imp 683 44
imp 211 684
imp 685 44
imp 686 44
imp 186 687
imp 688 44
imp 689 44
imp 160 690
imp 691 44
imp 692 44
imp 115 693
imp 694 44
* 102 102
* 104 104
+ 696 697
* 104 107
* 102 109
+ 699 700
+ 698 701
* 107 107
* 109 109
+ 703 704
+ 702 705
+ 706 0
* 104 102
* 102 104
+ 708 709
* 102 107
* 104 109
+ 711 712
+ 710 713
* 109 107
* 107 109
+ 715 716
+ 714 717
+ 718 1
= 707 719
= 7 142
imp 721 44
all 722
imp 723 44
imp 695 44
imp 724 725
imp 726 44
imp 727 44
imp 720 728
imp 729 44
imp 730 44
all 731
imp 732 44
imp 733 44
all 734
imp 735 44
imp 736 44
all 737
imp 738 44
imp 739 44
all 740
imp 741 44
imp 742 44
all 743
imp 744 44
imp 745 44
all 746
imp 747 44
imp 748 44
all 749
imp 750 44
imp 751 44
all 752
imp 753 44
imp 754 44
all 755
imp 756 44
imp 757 44
all 758
imp 759 44
imp 760 44
all 761
imp 762 44
imp 763 44
all 764
imp 765 44
imp 766 44
all 767
imp 768 44
imp 769 44
all 770
imp 771 44
imp 772 44
all 773
imp 774 44
imp 775 44
all 776
imp 777 44
imp 778 44
all 779
imp 780 44
imp 781 44
all 782
imp 783 44
imp 784 44
all 785
imp 786 44
imp 787 44
all 788
imp 789 44
imp 790 44
all 791
imp 792 44
imp 793 44
all 794
imp 795 44
imp 796 44
all 797
imp 798 44
imp 799 44
all 800
imp 801 44
imp 802 44
all 803
imp 804 44
imp 805 44
all 806
imp 807 44
imp 808 44
all 809
imp 810 44
imp 811 44
all 812
imp 813 44
imp 814 44
all 815
imp 816 44
imp 720 817
imp 695 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
imp 848 848
= 7 17
imp 850 44
all 851
imp 852 44
= 105 108
+ 409 0
= 110 855
imp 856 44
imp 854 857
imp 858 44
imp 859 44
+ 123 142
+ 132 124
= 861 862
+ 137 163
+ 141 138
= 864 865
imp 866 44
imp 863 867
imp 868 44
imp 869 44
all 870
imp 871 44
imp 872 44
all 873
imp 874 44
imp 875 44
all 876
imp 877 44
imp 878 44
all 879
imp 880 44
imp 881 44
+ 123 168
+ 132 161
= 883 884
+ 137 189
+ 141 166
= 886 887
imp 888 44
imp 885 889
imp 890 44
imp 891 44
all 892
imp 893 44
imp 894 44
all 895
imp 896 44
imp 897 44
all 898
imp 899 44
imp 900 44
all 901
imp 902 44
imp 903 44
+ 123 194
+ 132 187
= 905 906
+ 137 102
+ 141 192
= 908 909
imp 910 44
imp 907 911
imp 912 44
imp 913 44
all 914
imp 915 44
imp 916 44
all 917
imp 918 44
imp 919 44
all 920
imp 921 44
imp 922 44
all 923
imp 924 44
+ 237 271
* 222 133
+ 240 927
+ 926 928
+ 244 279
+ 247 496
+ 930 931
+ 929 932
+ 933 0
+ 217 253
* 219 133
+ 224 936
+ 935 937
+ 228 261
+ 231 506
+ 939 940
+ 938 941
+ 942 117
= 934 943
* 215 133
+ 272 945
+ 275 221
+ 946 947
+ 948 928
+ 280 483
+ 283 230
+ 950 951
+ 952 931
+ 949 953
+ 954 0
* 212 133
+ 254 956
+ 257 239
+ 957 958
+ 959 937
+ 262 474
+ 265 246
+ 961 962
+ 963 940
+ 960 964
+ 965 0
= 955 966
imp 967 44
imp 944 968
imp 969 44
imp 970 44
all 971
imp 972 44
imp 973 44
all 974
imp 975 44
imp 976 44
all 977
imp 978 44
imp 979 44
all 980
imp 981 44
imp 982 44
all 983
imp 984 44
imp 985 44
all 986
imp 987 44
imp 988 44
all 989
imp 990 44
imp 991 44
all 992
imp 993 44
+ 325 347
+ 647 329
+ 995 996
+ 997 0
+ 337 318
* 409 1
+ 320 1000
+ 999 1001
+ 1002 117
= 998 1003
+ 343 321
+ 346 656
+ 1005 1006
+ 1007 996
+ 1008 0
+ 328 335
+ 628 338
+ 1010 1011
+ 1012 1001
+ 1013 0
= 1009 1014
imp 1015 44
imp 1004 1016
imp 1017 44
imp 1018 44
all 1019
imp 1020 44
imp 1021 44
all 1022
imp 1023 44
imp 1024 44
all 1025
imp 1026 44
imp 1027 44
all 1028
imp 1029 44
+ 369 379
* 163 138
* 138 163
+ 1032 1033
+ 1031 1034
+ 1035 17
+ 398 394
+ 380 435
+ 1037 1038
+ 1039 62
= 1036 1040
* 142 163
+ 386 1042
* 163 142
+ 389 1044
+ 1043 1045
+ 1046 1034
+ 1047 1
* 124 163
+ 372 1049
* 163 124
+ 1051 371
+ 1050 1052
+ 1053 1038
+ 1054 5
= 1048 1055
imp 1056 44
imp 1041 1057
imp 1058 44
+ 932 414
+ 941 407
= 1060 1061
+ 953 490
+ 964 412
= 1063 1064
imp 1065 44
imp 1062 1066
imp 1067 44
imp 1068 44
imp 1059 1069
imp 1070 44
imp 1071 44
all 1072
imp 1073 44
imp 1074 44
all 1075
imp 1076 44
imp 1077 44
all 1078
imp 1079 44
imp 1080 44
all 1081
imp 1082 44
+ 436 446
* 189 166
* 166 189
+ 1085 1086
+ 1084 1087
+ 1088 17
+ 465 461
+ 447 532
+ 1090 1091
+ 1092 62
= 1089 1093
* 168 189
+ 453 1095
* 189 168
+ 456 1097
+ 1096 1098
+ 1099 1087
+ 1100 1
* 161 189
+ 439 1102
* 189 161
+ 1104 438
+ 1103 1105
+ 1106 1091
+ 1107 5
= 1101 1108
imp 1109 44
imp 1094 1110
imp 1111 44
+ 484 503
+ 487 592
+ 1113 1114
+ 1115 511
+ 475 493
+ 478 601
+ 1117 1118
+ 1119 481
= 1116 1120
+ 504 579
+ 507 477
+ 1122 1123
+ 1124 1114
+ 1125 586
+ 494 571
+ 497 486
+ 1127 1128
+ 1129 1118
+ 1130 501
= 1126 1131
imp 1132 44
imp 1121 1133
imp 1134 44
imp 1135 44
imp 1112 1136
imp 1137 44
imp 1138 44
all 1139
imp 1140 44
imp 1141 44
all 1142
imp 1143 44
imp 1144 44
all 1145
imp 1146 44
imp 1147 44
all 1148
imp 1149 44
+ 533 543
* 102 192
* 192 102
+ 1152 1153
+ 1151 1154
+ 1155 17
+ 562 558
+ 544 696
+ 1157 1158
+ 1159 62
= 1156 1160
* 194 102
+ 550 1162
* 102 194
+ 553 1164
+ 1163 1165
+ 1166 1154
+ 1167 1
* 187 102
+ 536 1169
* 102 187
+ 1171 535
+ 1170 1172
+ 1173 1158
+ 1174 5
= 1168 1175
imp 1176 44
imp 1161 1177
imp 1178 44
+ 580 598
* 5 102
+ 583 1181
+ 1180 1182
+ 1183 215
+ 572 589
* 1 102
+ 575 1186
+ 1185 1187
+ 1188 212
= 1184 1189
* 17 102
+ 599 1191
+ 602 574
+ 1192 1193
+ 1194 1182
+ 1195 219
* 62 102
+ 590 1197
+ 593 582
+ 1198 1199
+ 1200 1187
+ 1201 222
= 1196 1202
imp 1203 44
imp 1190 1204
imp 1205 44
imp 1206 44
imp 1179 1207
imp 1208 44
imp 1209 44
all 1210
imp 1211 44
imp 1212 44
all 1213
imp 1214 44
imp 1215 44
all 1216
imp 1217 44
imp 1218 44
all 1219
imp 1220 44
+ 650 646
* 490 1
+ 631 1223
+ 1222 1224
+ 635 1225
+ 637 630
* 490 5
* 412 1
+ 1228 1229
+ 1227 1230
+ 645 1231
= 1226 1232
* 407 1
+ 640 1234
* 490 62
+ 1236 639
+ 1235 1237
+ 1238 1224
+ 655 1239
+ 586 219
* 414 1
+ 657 1242
* 490 17
+ 660 1244
+ 1243 1245
+ 1246 1230
+ 1241 1247
= 1240 1248
imp 1249 44
imp 1233 1250
imp 1251 44
imp 1252 44
imp 1221 1253
imp 1254 44
imp 1255 44
imp 1150 1256
imp 1257 44
imp 1258 44
imp 1083 1259
imp 1260 44
imp 1261 44
imp 1030 1262
imp 1263 44
imp 1264 44
imp 994 1265
imp 1266 44
imp 1267 44
imp 925 1268
imp 1269 44
imp 1270 44
imp 904 1271
imp 1272 44
imp 1273 44
imp 882 1274
imp 1275 44
imp 1276 44
imp 860 1277
imp 1278 44
+ 697 703
* 104 409
+ 716 1281
+ 1280 1282
* 409 409
+ 704 1284
+ 1283 1285
+ 1286 0
* 107 104
+ 1288 699
* 107 409
+ 712 1290
+ 1289 1291
* 409 109
* 109 409
+ 1293 1294
+ 1292 1295
+ 1296 163
= 1287 1297
imp 1298 44
imp 1279 1299
all 1300
all 1301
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
all 1322
all 1323
all 1324
all 1325
all 1326
all 1327
imp 853 1328
all 1329
all 1330
= 7 6
imp 1332 44
all 1333
imp 1334 44
= 7 93
imp 1336 44
all 1337
imp 1338 44
imp 1339 1328
s 1
hyp
spec 1330 1341 1342
spec 1340 1 1343
spec 47 1341 1342
mp 1335 1344 1345
gen 1346
intro 1347
all 1340
imp 1330 1349
all 1350
= 7 0
imp 1352 44
all 1353
imp 1354 44
imp 1355 1328
all 1356
ind 1330
spec 91 1 1342
= 94 0
imp 1360 44
all 1361
imp 1362 44
= 94 5
imp 1364 44
all 1365
imp 1366 44
imp 52 1367
imp 1363 1368
s 62
+ 1370 1
= 1371 17
imp 1372 44
all 1373
imp 1374 44
= 1371 5
imp 1376 44
all 1377
imp 1378 44
imp 58 1379
imp 1375 1380
all 1381
spec 75 1341 1342
spec 1382 0 1383
spec 1369 1 1384
mp 1355 1385 1342
spec 52 1 1342
mp 52 1386 1387
mp 90 1359 1388
intro 1389
dne 1390
intro 1391
gen 1392
mp 1357 1358 1393
v n58
= 7 1395
imp 1396 44
all 1397
imp 1398 44
imp 1399 725
imp 1400 44
imp 1401 44
imp 720 1402
imp 1403 44
imp 1404 44
all 1405
imp 1406 44
imp 1407 44
all 1408
imp 1409 44
imp 1410 44
all 1411
imp 1412 44
imp 1413 44
all 1414
imp 1415 44
imp 1416 44
all 1417
imp 1418 44
imp 1419 44
all 1420
imp 1421 44
imp 1422 44
all 1423
imp 1424 44
imp 1425 44
all 1426
imp 1427 44
imp 1428 44
all 1429
imp 1430 44
imp 1431 44
all 1432
imp 1433 44
imp 1434 44
all 1435
imp 1436 44
imp 1437 44
all 1438
imp 1439 44
imp 1440 44
all 1441
imp 1442 44
imp 1443 44
all 1444
imp 1445 44
imp 1446 44
all 1447
imp 1448 44
imp 1449 44
all 1450
imp 1451 44
imp 1452 44
all 1453
imp 1454 44
imp 1455 44
all 1456
imp 1457 44
imp 1458 44
all 1459
imp 1460 44
imp 1461 44
all 1462
imp 1463 44
imp 1464 44
all 1465
imp 1466 44
imp 1467 44
all 1468
imp 1469 44
imp 1470 44
all 1471
imp 1472 44
imp 1473 44
all 1474
imp 1475 44
imp 1476 44
all 1477
imp 1478 44
imp 1479 44
all 1480
imp 1481 44
imp 1482 44
all 1483
imp 1484 44
imp 1485 44
all 1486
imp 1487 44
imp 1488 44
all 1489
+ 192 0
= 1491 103
imp 854 44
imp 1492 1493
imp 1494 44
imp 1495 44
+ 123 133
+ 132 223
= 1497 1498
+ 137 142
+ 141 124
= 1500 1501
imp 1502 44
imp 1499 1503
imp 1504 44
imp 1505 44
all 1506
imp 1507 44
imp 1508 44
all 1509
imp 1510 44
imp 1511 44
all 1512
imp 1513 44
imp 1514 44
all 1515
imp 1516 44
imp 1517 44
+ 123 163
+ 132 138
= 1519 1520
+ 137 168
+ 141 161
= 1522 1523
imp 1524 44
imp 1521 1525
imp 1526 44
imp 1527 44
all 1528
imp 1529 44
imp 1530 44
all 1531
imp 1532 44
imp 1533 44
all 1534
imp 1535 44
imp 1536 44
all 1537
imp 1538 44
imp 1539 44
+ 123 189
+ 132 166
= 1541 1542
+ 137 194
+ 141 187
= 1544 1545
imp 1546 44
imp 1543 1547
imp 1548 44
imp 1549 44
all 1550
imp 1551 44
imp 1552 44
all 1553
imp 1554 44
imp 1555 44
all 1556
imp 1557 44
imp 1558 44
all 1559
imp 1560 44
v n37
* 212 1562
+ 1563 236
+ 1564 958
* 62 223
+ 1566 243
+ 1567 962
+ 1565 1568
+ 1569 0
* 215 1562
+ 1571 214
+ 1572 947
* 17 223
+ 1574 227
+ 1575 951
+ 1573 1576
+ 1577 117
= 1570 1578
* 222 1562
+ 1580 274
+ 926 1581
+ 1582 958
* 5 223
+ 1584 282
+ 930 1585
+ 1586 962
+ 1583 1587
+ 1588 0
* 219 1562
+ 1590 256
+ 935 1591
+ 1592 947
* 1 223
+ 1594 264
+ 939 1595
+ 1596 951
+ 1593 1597
+ 1598 0
= 1589 1599
imp 1600 44
imp 1579 1601
imp 1602 44
imp 1603 44
all 1604
imp 1605 44
imp 1606 44
all 1607
imp 1608 44
imp 1609 44
all 1610
imp 1611 44
imp 1612 44
all 1613
imp 1614 44
imp 1615 44
all 1616
imp 1617 44
imp 1618 44
all 1619
imp 1620 44
imp 1621 44
all 1622
imp 1623 44
imp 1624 44
all 1625
imp 1626 44
* 192 62
+ 1628 326
+ 1629 1010
+ 1630 0
* 192 17
+ 317 1632
+ 1633 1005
+ 1634 117
= 1631 1635
* 192 5
+ 1637 344
+ 1638 995
+ 1639 1010
+ 1640 0
* 192 1
+ 334 1642
+ 1643 999
+ 1644 1005
+ 1645 0
= 1641 1646
imp 1647 44
imp 1636 1648
imp 1649 44
imp 1650 44
all 1651
imp 1652 44
imp 1653 44
all 1654
imp 1655 44
imp 1656 44
all 1657
imp 1658 44
imp 1659 44
all 1660
imp 1661 44
* 223 223
+ 1663 368
+ 1664 1037
+ 1665 17
* 133 223
* 223 133
+ 1667 1668
+ 1669 1031
+ 1670 62
= 1666 1671
* 223 124
+ 1673 385
* 124 223
+ 1675 388
+ 1674 1676
+ 1677 1037
+ 1678 1
* 223 142
+ 377 1680
* 142 223
+ 1682 376
+ 1681 1683
+ 1684 1031
+ 1685 5
= 1679 1686
imp 1687 44
imp 1672 1688
imp 1689 44
+ 1568 409
+ 1576 109
= 1691 1692
+ 1587 414
+ 1597 407
= 1694 1695
imp 1696 44
imp 1693 1697
imp 1698 44
imp 1699 44
imp 1690 1700
imp 1701 44
imp 1702 44
all 1703
imp 1704 44
imp 1705 44
all 1706
imp 1707 44
imp 1708 44
all 1709
imp 1710 44
imp 1711 44
all 1712
imp 1713 44
+ 1038 1090
+ 1715 17
+ 1034 1084
+ 1717 62
= 1716 1718
* 138 161
+ 1720 452
* 161 138
+ 1722 455
+ 1721 1723
+ 1724 1090
+ 1725 1
* 138 168
+ 444 1727
* 168 138
+ 1729 443
+ 1728 1730
+ 1731 1084
+ 1732 5
= 1726 1733
imp 1734 44
imp 1719 1735
imp 1736 44
+ 950 1128
+ 1738 490
+ 961 1123
+ 1740 412
= 1739 1741
+ 1113 940
+ 1743 1128
+ 1744 511
+ 1117 931
+ 1746 1123
+ 1747 481
= 1745 1748
imp 1749 44
imp 1742 1750
imp 1751 44
imp 1752 44
imp 1737 1753
imp 1754 44
imp 1755 44
all 1756
imp 1757 44
imp 1758 44
all 1759
imp 1760 44
imp 1761 44
all 1762
imp 1763 44
imp 1764 44
all 1765
imp 1766 44
+ 1091 1157
+ 1768 17
+ 1087 1151
+ 1770 62
= 1769 1771
* 166 187
+ 1773 549
* 187 166
+ 1775 552
+ 1774 1776
+ 1777 1157
+ 1778 1
* 166 194
+ 541 1780
* 194 166
+ 1782 540
+ 1781 1783
+ 1784 1151
+ 1785 5
= 1779 1786
imp 1787 44
imp 1772 1788
imp 1789 44
+ 1122 1199
+ 1791 586
+ 1127 1193
+ 1793 501
= 1792 1794
+ 1180 1118
+ 1796 1199
+ 1797 222
+ 1185 1114
+ 1799 1193
+ 1800 212
= 1798 1801
imp 1802 44
imp 1795 1803
imp 1804 44
imp 1805 44
imp 1790 1806
imp 1807 44
imp 1808 44
all 1809
imp 1810 44
imp 1811 44
all 1812
imp 1813 44
imp 1814 44
all 1815
imp 1816 44
imp 1817 44
all 1818
imp 1819 44
+ 412 501
* 409 222
* 109 219
+ 1822 1823
+ 637 640
+ 1824 1825
+ 1821 1826
* 109 222
+ 1828 636
+ 650 657
+ 1829 1830
+ 626 1831
= 1827 1832
+ 628 320
* 414 222
+ 1835 627
+ 1834 1836
+ 1837 1825
+ 635 1838
+ 346 647
* 407 222
+ 1841 659
+ 1840 1842
+ 1843 1830
+ 645 1844
= 1839 1845
imp 1846 44
imp 1833 1847
imp 1848 44
imp 1849 44
imp 1820 1850
imp 1851 44
imp 1852 44
imp 1767 1853
imp 1854 44
imp 1855 44
imp 1714 1856
imp 1857 44
imp 1858 44
imp 1662 1859
imp 1860 44
imp 1861 44
imp 1627 1862
imp 1863 44
imp 1864 44
imp 1561 1865
imp 1866 44
imp 1867 44
imp 1540 1868
imp 1869 44
imp 1870 44
imp 1518 1871
imp 1872 44
imp 1873 44
imp 1496 1874
imp 1875 44
* 192 107
+ 709 1877
+ 1158 1878
+ 1879 1280
+ 1880 0
* 192 104
+ 1882 711
+ 1154 1883
+ 1884 1289
+ 1885 1
= 1881 1886
imp 1887 817
imp 1876 1888
all 1889
+ 194 0
= 1891 1491
imp 106 44
imp 1892 1893
imp 1894 44
imp 1895 44
+ 123 223
+ 132 220
= 1897 1898
+ 137 124
+ 141 133
= 1900 1901
imp 1902 44
imp 1899 1903
imp 1904 44
imp 1905 44
all 1906
imp 1907 44
imp 1908 44
all 1909
imp 1910 44
imp 1911 44
all 1912
imp 1913 44
imp 1914 44
all 1915
imp 1916 44
imp 1917 44
+ 123 138
+ 132 142
= 1919 1920
+ 137 161
+ 141 163
= 1922 1923
imp 1924 44
imp 1921 1925
imp 1926 44
imp 1927 44
all 1928
imp 1929 44
imp 1930 44
all 1931
imp 1932 44
imp 1933 44
all 1934
imp 1935 44
imp 1936 44
all 1937
imp 1938 44
imp 1939 44
+ 123 166
+ 132 168
= 1941 1942
+ 137 187
+ 141 189
= 1944 1945
imp 1946 44
imp 1943 1947
imp 1948 44
imp 1949 44
all 1950
imp 1951 44
imp 1952 44
all 1953
imp 1954 44
imp 1955 44
all 1956
imp 1957 44
imp 1958 44
all 1959
imp 1960 44
v n38
* 212 1962
+ 1963 1571
+ 1964 276
* 62 220
+ 1966 1574
+ 1967 284
+ 1965 1968
+ 1969 0
* 215 1962
+ 1971 1563
+ 1972 258
* 17 220
+ 1974 1566
+ 1975 266
+ 1973 1976
+ 1977 117
= 1970 1978
* 222 1962
+ 1980 1590
+ 218 1981
+ 1982 276
* 5 220
+ 1984 1594
+ 229 1985
+ 1986 284
+ 1983 1987
+ 1988 0
* 219 1962
+ 1990 1580
+ 238 1991
+ 1992 258
* 1 220
+ 1994 1584
+ 245 1995
+ 1996 266
+ 1993 1997
+ 1998 0
= 1989 1999
imp 2000 44
imp 1979 2001
imp 2002 44
imp 2003 44
all 2004
imp 2005 44
imp 2006 44
all 2007
imp 2008 44
imp 2009 44
all 2010
imp 2011 44
imp 2012 44
all 2013
imp 2014 44
imp 2015 44
all 2016
imp 2017 44
imp 2018 44
all 2019
imp 2020 44
imp 2021 44
all 2022
imp 2023 44
imp 2024 44
all 2025
imp 2026 44
* 194 62
+ 2028 1632
+ 2029 345
+ 2030 0
* 194 17
+ 1628 2032
+ 2033 336
+ 2034 117
= 2031 2035
* 194 5
+ 2037 1642
+ 2038 319
+ 2039 345
+ 2040 0
* 194 1
+ 1637 2042
+ 2043 327
+ 2044 336
+ 2045 0
= 2041 2046
imp 2047 44
imp 2036 2048
imp 2049 44
imp 2050 44
all 2051
imp 2052 44
imp 2053 44
all 2054
imp 2055 44
imp 2056 44
all 2057
imp 2058 44
imp 2059 44
all 2060
imp 2061 44
* 220 220
+ 2063 1663
+ 2064 378
+ 2065 17
* 223 220
* 220 223
+ 2067 2068
+ 2069 370
+ 2070 62
= 2066 2071
* 220 133
+ 2073 1673
* 133 220
+ 2075 1675
+ 2074 2076
+ 2077 378
+ 2078 1
* 220 124
+ 1668 2080
* 124 220
+ 2082 1667
+ 2081 2083
+ 2084 370
+ 2085 5
= 2079 2086
imp 2087 44
imp 2072 2088
imp 2089 44
+ 1968 109
+ 1976 107
= 2091 2092
+ 1987 407
+ 1997 409
= 2094 2095
imp 2096 44
imp 2093 2097
imp 2098 44
imp 2099 44
imp 2090 2100
imp 2101 44
imp 2102 44
all 2103
imp 2104 44
imp 2105 44
all 2106
imp 2107 44
imp 2108 44
all 2109
imp 2110 44
imp 2111 44
all 2112
imp 2113 44
+ 381 445
+ 2115 17
+ 373 437
+ 2117 62
= 2116 2118
+ 1042 1720
+ 1044 1722
+ 2120 2121
+ 2122 445
+ 2123 1
* 142 161
+ 1033 2125
* 161 142
+ 2127 1032
+ 2126 2128
+ 2129 437
+ 2130 5
= 2124 2131
imp 2132 44
imp 2119 2133
imp 2134 44
+ 263 508
+ 2136 412
+ 281 498
+ 2138 414
= 2137 2139
+ 476 248
+ 2141 508
+ 2142 481
+ 485 232
+ 2144 498
+ 2145 490
= 2143 2146
imp 2147 44
imp 2140 2148
imp 2149 44
imp 2150 44
imp 2135 2151
imp 2152 44
imp 2153 44
all 2154
imp 2155 44
imp 2156 44
all 2157
imp 2158 44
imp 2159 44
all 2160
imp 2161 44
imp 2162 44
all 2163
imp 2164 44
+ 448 542
+ 2166 17
+ 440 534
+ 2168 62
= 2167 2169
+ 1095 1773
+ 1097 1775
+ 2171 2172
+ 2173 542
+ 2174 1
* 168 187
+ 1086 2176
* 187 168
+ 2178 1085
+ 2177 2179
+ 2180 534
+ 2181 5
= 2175 2182
imp 2183 44
imp 2170 2184
imp 2185 44
+ 495 603
+ 2187 501
+ 505 594
+ 2189 511
= 2188 2190
+ 573 488
+ 2192 603
+ 2193 222
+ 581 479
+ 2195 594
+ 2196 215
= 2194 2197
imp 2198 44
imp 2191 2199
imp 2200 44
imp 2201 44
imp 2186 2202
imp 2203 44
imp 2204 44
all 2205
imp 2206 44
imp 2207 44
all 2208
imp 2209 44
imp 2210 44
all 2211
imp 2212 44
imp 2213 44
all 2214
imp 2215 44
+ 414 511
* 109 215
* 107 222
+ 2218 2219
+ 2220 658
+ 2217 2221
* 107 215
+ 2223 1828
+ 2224 648
+ 1821 2225
= 2222 2226
+ 338 328
* 407 215
+ 2229 1822
+ 2228 2230
+ 2231 658
+ 626 2232
+ 347 320
* 409 215
+ 2235 1841
+ 2234 2236
+ 2237 648
+ 635 2238
= 2233 2239
imp 2240 44
imp 2227 2241
imp 2242 44
imp 2243 44
imp 2216 2244
imp 2245 44
imp 2246 44
imp 2165 2247
imp 2248 44
imp 2249 44
imp 2114 2250
imp 2251 44
imp 2252 44
imp 2062 2253
imp 2254 44
imp 2255 44
imp 2027 2256
imp 2257 44
imp 2258 44
imp 1961 2259
imp 2260 44
imp 2261 44
imp 1940 2262
imp 2263 44
imp 2264 44
imp 1918 2265
imp 2266 44
imp 2267 44
imp 1896 2268
imp 2269 44
* 194 104
+ 1153 2271
+ 545 2272
+ 2273 698
+ 2274 0
+ 1162 1882
+ 537 2276
+ 2277 710
+ 2278 1
= 2275 2279
imp 2280 817
imp 2270 2281
all 2282
all 2283
+ 187 0
= 2285 1891
imp 1492 44
imp 2286 2287
imp 2288 44
imp 2289 44
+ 123 220
+ 132 216
= 2291 2292
+ 137 133
+ 141 223
= 2294 2295
imp 2296 44
imp 2293 2297
imp 2298 44
imp 2299 44
all 2300
imp 2301 44
imp 2302 44
all 2303
imp 2304 44
imp 2305 44
all 2306
imp 2307 44
imp 2308 44
all 2309
imp 2310 44
imp 2311 44
v n39
* 212 2313
+ 2314 1971
+ 2315 1591
* 62 216
+ 2317 1974
+ 2318 1595
+ 2316 2319
+ 2320 0
* 215 2313
+ 2322 1963
+ 2323 1581
* 17 216
+ 2325 1966
+ 2326 1585
+ 2324 2327
+ 2328 117
= 2321 2329
* 222 2313
+ 2331 1990
+ 1564 2332
+ 2333 1591
* 5 216
+ 2335 1994
+ 1567 2336
+ 2337 1595
+ 2334 2338
+ 2339 0
* 219 2313
+ 2341 1980
+ 1572 2342
+ 2343 1581
* 1 216
+ 2345 1984
+ 1575 2346
+ 2347 1585
+ 2344 2348
+ 2349 0
= 2340 2350
imp 2351 44
imp 2330 2352
imp 2353 44
imp 2354 44
all 2355
imp 2356 44
imp 2357 44
all 2358
imp 2359 44
imp 2360 44
all 2361
imp 2362 44
imp 2363 44
all 2364
imp 2365 44
imp 2366 44
all 2367
imp 2368 44
imp 2369 44
all 2370
imp 2371 44
imp 2372 44
all 2373
imp 2374 44
imp 2375 44
all 2376
imp 2377 44
* 187 62
+ 2379 2032
+ 2380 1643
+ 2381 0
* 187 17
+ 2028 2383
+ 2384 1638
+ 2385 117
= 2382 2386
* 187 5
+ 2388 2042
+ 2389 1629
+ 2390 1643
+ 2391 0
* 187 1
+ 2037 2393
+ 2394 1633
+ 2395 1638
+ 2396 0
= 2392 2397
imp 2398 44
imp 2387 2399
imp 2400 44
imp 2401 44
all 2402
imp 2403 44
imp 2404 44
all 2405
imp 2406 44
imp 2407 44
all 2408
imp 2409 44
imp 2410 44
all 2411
imp 2412 44
* 216 216
+ 2414 2063
+ 2415 1669
+ 2416 17
* 220 216
* 216 220
+ 2418 2419
+ 2420 1664
+ 2421 62
= 2417 2422
* 216 223
+ 2424 2073
* 223 216
+ 2426 2075
+ 2425 2427
+ 2428 1669
+ 2429 1
* 216 133
+ 2068 2431
* 133 216
+ 2433 2067
+ 2432 2434
+ 2435 1664
+ 2436 5
= 2430 2437
imp 2438 44
imp 2423 2439
imp 2440 44
+ 2319 107
+ 2327 104
= 2442 2443
+ 2338 409
+ 2348 109
= 2445 2446
imp 2447 44
imp 2444 2448
imp 2449 44
imp 2450 44
imp 2441 2451
imp 2452 44
imp 2453 44
all 2454
imp 2455 44
imp 2456 44
all 2457
imp 2458 44
imp 2459 44
all 2460
imp 2461 44
imp 2462 44
all 2463
imp 2464 44
+ 1115 212
= 2466 1120
+ 1125 222
+ 1130 215
= 2468 2469
imp 2470 44
imp 2467 2471
imp 2472 44
imp 2473 44
imp 1112 2474
imp 2475 44
imp 2476 44
all 2477
imp 2478 44
imp 2479 44
all 2480
imp 2481 44
imp 2482 44
all 2483
imp 2484 44
imp 2485 44
all 2486
imp 2487 44
+ 407 481
* 107 212
+ 2490 325
+ 338 647
+ 2491 2492
+ 2489 2493
* 104 212
+ 2495 337
+ 656 320
+ 2496 2497
+ 2217 2498
= 2494 2499
+ 347 343
* 409 212
+ 2502 346
+ 2501 2503
+ 2504 2492
+ 1821 2505
+ 318 328
* 109 212
+ 2508 628
+ 2507 2509
+ 2510 2497
+ 626 2511
= 2506 2512
imp 2513 44
imp 2500 2514
imp 2515 44
imp 2516 44
imp 2488 2517
imp 2518 44
imp 2519 44
imp 1083 2520
imp 2521 44
imp 2522 44
imp 2465 2523
imp 2524 44
imp 2525 44
imp 2413 2526
imp 2527 44
imp 2528 44
imp 2378 2529
imp 2530 44
imp 2531 44
imp 903 2532
imp 2533 44
imp 2534 44
imp 882 2535
imp 2536 44
imp 2537 44
imp 2312 2538
imp 2539 44
imp 2540 44
imp 2290 2541
imp 2542 44
+ 1151 1170
+ 2544 1158
+ 2545 0
+ 1157 1163
+ 2547 1154
+ 2548 1
= 2546 2549
imp 2550 817
imp 2543 2551
all 2552
all 2553
all 2554
+ 189 0
= 2556 2285
imp 1892 44
imp 2557 2558
imp 2559 44
imp 2560 44
+ 123 216
+ 132 213
= 2562 2563
+ 137 223
+ 141 220
= 2565 2566
imp 2567 44
imp 2564 2568
imp 2569 44
imp 2570 44
all 2571
imp 2572 44
imp 2573 44
all 2574
imp 2575 44
imp 2576 44
all 2577
imp 2578 44
imp 2579 44
all 2580
imp 2581 44
imp 2582 44
v n40
* 212 2584
+ 2585 2322
+ 2586 1991
* 62 213
+ 2588 2325
+ 2589 1995
+ 2587 2590
+ 2591 0
* 215 2584
+ 2593 2314
+ 2594 1981
* 17 213
+ 2596 2317
+ 2597 1985
+ 2595 2598
+ 2599 117
= 2592 2600
* 222 2584
+ 2602 2341
+ 1964 2603
+ 2604 1991
* 5 213
+ 2606 2345
+ 1967 2607
+ 2608 1995
+ 2605 2609
+ 2610 0
* 219 2584
+ 2612 2331
+ 1972 2613
+ 2614 1981
* 1 213
+ 2616 2335
+ 1975 2617
+ 2618 1985
+ 2615 2619
+ 2620 0
= 2611 2621
imp 2622 44
imp 2601 2623
imp 2624 44
imp 2625 44
all 2626
imp 2627 44
imp 2628 44
all 2629
imp 2630 44
imp 2631 44
all 2632
imp 2633 44
imp 2634 44
all 2635
imp 2636 44
imp 2637 44
all 2638
imp 2639 44
imp 2640 44
all 2641
imp 2642 44
imp 2643 44
all 2644
imp 2645 44
imp 2646 44
all 2647
imp 2648 44
* 189 62
+ 2650 2383
+ 2651 2043
+ 2652 0
* 189 17
+ 2379 2654
+ 2655 2038
+ 2656 117
= 2653 2657
* 189 5
+ 2659 2393
+ 2660 2029
+ 2661 2043
+ 2662 0
* 189 1
+ 2388 2664
+ 2665 2033
+ 2666 2038
+ 2667 0
= 2663 2668
imp 2669 44
imp 2658 2670
imp 2671 44
imp 2672 44
all 2673
imp 2674 44
imp 2675 44
all 2676
imp 2677 44
imp 2678 44
all 2679
imp 2680 44
imp 2681 44
all 2682
imp 2683 44
* 213 213
+ 2685 2414
+ 2686 2069
+ 2687 17
* 216 213
* 213 216
+ 2689 2690
+ 2691 2064
+ 2692 62
= 2688 2693
* 213 220
+ 2695 2424
* 220 213
+ 2697 2426
+ 2696 2698
+ 2699 2069
+ 2700 1
* 213 223
+ 2419 2702
* 223 213
+ 2704 2418
+ 2703 2705
+ 2706 2064
+ 2707 5
= 2701 2708
imp 2709 44
imp 2694 2710
imp 2711 44
+ 2590 104
+ 2598 102
= 2713 2714
+ 2609 109
+ 2619 107
= 2716 2717
imp 2718 44
imp 2715 2719
imp 2720 44
imp 2721 44
imp 2712 2722
imp 2723 44
imp 2724 44
all 2725
imp 2726 44
imp 2727 44
all 2728
imp 2729 44
imp 2730 44
all 2731
imp 2732 44
imp 2733 44
all 2734
imp 2735 44
+ 480 212
+ 489 586
= 2737 2738
+ 500 222
+ 510 215
= 2740 2741
imp 2742 44
imp 2739 2743
imp 2744 44
imp 2745 44
imp 473 2746
imp 2747 44
imp 2748 44
all 2749
imp 2750 44
imp 2751 44
all 2752
imp 2753 44
imp 2754 44
all 2755
imp 2756 44
imp 2757 44
all 2758
imp 2759 44
+ 409 490
* 104 219
+ 2762 317
+ 2763 2234
+ 2761 2764
* 102 219
+ 2766 325
+ 2767 2228
+ 2489 2768
= 2765 2769
+ 318 334
+ 1823 337
+ 2771 2772
+ 2773 2234
+ 2217 2774
+ 326 343
* 107 219
+ 2777 346
+ 2776 2778
+ 2779 2228
+ 1821 2780
= 2775 2781
imp 2782 44
imp 2770 2783
imp 2784 44
imp 2785 44
imp 2760 2786
imp 2787 44
imp 2788 44
imp 434 2789
imp 2790 44
imp 2791 44
imp 2736 2792
imp 2793 44
imp 2794 44
imp 2684 2795
imp 2796 44
imp 2797 44
imp 2649 2798
imp 2799 44
imp 2800 44
imp 185 2801
imp 2802 44
imp 2803 44
imp 160 2804
imp 2805 44
imp 2806 44
imp 2583 2807
imp 2808 44
imp 2809 44
imp 2561 2810
imp 2811 44
+ 534 560
+ 2813 545
+ 2814 0
+ 542 551
+ 2816 537
+ 2817 1
= 2815 2818
imp 2819 817
imp 2812 2820
all 2821
all 2822
all 2823
all 2824
+ 166 0
= 2826 2556
imp 2286 44
imp 2827 2828
imp 2829 44
imp 2830 44
+ 123 213
+ 132 1562
= 2832 2833
+ 137 220
+ 141 216
= 2835 2836
imp 2837 44
imp 2834 2838
imp 2839 44
imp 2840 44
all 2841
imp 2842 44
imp 2843 44
all 2844
imp 2845 44
imp 2846 44
all 2847
imp 2848 44
imp 2849 44
all 2850
imp 2851 44
imp 2852 44
v n41
* 212 2854
+ 2855 2593
+ 2856 2342
* 62 1562
+ 2858 2596
+ 2859 2346
+ 2857 2860
+ 2861 0
* 215 2854
+ 2863 2585
+ 2864 2332
* 17 1562
+ 2866 2588
+ 2867 2336
+ 2865 2868
+ 2869 117
= 2862 2870
* 222 2854
+ 2872 2612
+ 2315 2873
+ 2874 2342
* 5 1562
+ 2876 2616
+ 2318 2877
+ 2878 2346
+ 2875 2879
+ 2880 0
* 219 2854
+ 2882 2602
+ 2323 2883
+ 2884 2332
* 1 1562
+ 2886 2606
+ 2326 2887
+ 2888 2336
+ 2885 2889
+ 2890 0
= 2881 2891
imp 2892 44
imp 2871 2893
imp 2894 44
imp 2895 44
all 2896
imp 2897 44
imp 2898 44
all 2899
imp 2900 44
imp 2901 44
all 2902
imp 2903 44
imp 2904 44
all 2905
imp 2906 44
imp 2907 44
all 2908
imp 2909 44
imp 2910 44
all 2911
imp 2912 44
imp 2913 44
all 2914
imp 2915 44
imp 2916 44
all 2917
imp 2918 44
* 166 62
+ 2920 2654
+ 2921 2394
+ 2922 0
* 166 17
+ 2650 2924
+ 2925 2389
+ 2926 117
= 2923 2927
* 166 5
+ 2929 2664
+ 2930 2380
+ 2931 2394
+ 2932 0
* 166 1
+ 2659 2934
+ 2935 2384
+ 2936 2389
+ 2937 0
= 2933 2938
imp 2939 44
imp 2928 2940
imp 2941 44
imp 2942 44
all 2943
imp 2944 44
imp 2945 44
all 2946
imp 2947 44
imp 2948 44
all 2949
imp 2950 44
imp 2951 44
all 2952
imp 2953 44
* 1562 1562
+ 2955 2685
+ 2956 2420
+ 2957 17
* 213 1562
* 1562 213
+ 2959 2960
+ 2961 2415
+ 2962 62
= 2958 2963
* 1562 216
+ 2965 2695
* 216 1562
+ 2967 2697
+ 2966 2968
+ 2969 2420
+ 2970 1
* 1562 220
+ 2690 2972
* 220 1562
+ 2974 2689
+ 2973 2975
+ 2976 2415
+ 2977 5
= 2971 2978
imp 2979 44
imp 2964 2980
imp 2981 44
+ 2860 102
+ 2868 192
= 2983 2984
+ 2879 107
+ 2889 104
= 2986 2987
imp 2988 44
imp 2985 2989
imp 2990 44
imp 2991 44
imp 2982 2992
imp 2993 44
imp 2994 44
all 2995
imp 2996 44
imp 2997 44
all 2998
imp 2999 44
imp 3000 44
all 3001
imp 3002 44
imp 3003 44
all 3004
imp 3005 44
+ 1587 501
= 3007 1695
imp 3008 44
imp 1693 3009
imp 3010 44
imp 3011 44
imp 1690 3012
imp 3013 44
imp 3014 44
all 3015
imp 3016 44
imp 3017 44
all 3018
imp 3019 44
imp 3020 44
all 3021
imp 3022 44
imp 3023 44
all 3024
imp 3025 44
+ 1738 212
+ 1740 586
= 3027 3028
+ 1744 222
+ 1747 215
= 3030 3031
imp 3032 44
imp 3029 3033
imp 3034 44
imp 3035 44
imp 1737 3036
imp 3037 44
imp 3038 44
all 3039
imp 3040 44
imp 3041 44
all 3042
imp 3043 44
imp 3044 44
all 3045
imp 3046 44
imp 3047 44
all 3048
imp 3049 44
+ 109 412
+ 2766 1628
+ 3052 2507
+ 3051 3053
* 192 219
+ 3055 317
+ 3056 2501
+ 2761 3057
= 3054 3058
+ 326 1637
+ 2777 325
+ 3060 3061
+ 3062 2507
+ 2489 3063
+ 414 222
+ 1632 334
+ 2762 337
+ 3066 3067
+ 3068 2501
+ 3065 3069
= 3064 3070
imp 3071 44
imp 3059 3072
imp 3073 44
imp 3074 44
imp 3050 3075
imp 3076 44
imp 3077 44
imp 3026 3078
imp 3079 44
imp 3080 44
imp 3006 3081
imp 3082 44
imp 3083 44
imp 2954 3084
imp 3085 44
imp 3086 44
imp 2919 3087
imp 3088 44
imp 3089 44
imp 1539 3090
imp 3091 44
imp 3092 44
imp 1518 3093
imp 3094 44
imp 3095 44
imp 2853 3096
imp 3097 44
imp 3098 44
imp 2831 3099
imp 3100 44
+ 1091 1781
+ 3102 1151
+ 3103 0
+ 1087 1774
+ 3105 1157
+ 3106 1
= 3104 3107
imp 3108 817
imp 3101 3109
all 3110
all 3111
all 3112
all 3113
all 3114
+ 168 0
= 3116 2826
imp 2557 44
imp 3117 3118
imp 3119 44
imp 3120 44
+ 123 1562
+ 132 1962
= 3122 3123
+ 137 216
+ 141 213
= 3125 3126
imp 3127 44
imp 3124 3128
imp 3129 44
imp 3130 44
all 3131
imp 3132 44
imp 3133 44
all 3134
imp 3135 44
imp 3136 44
all 3137
imp 3138 44
imp 3139 44
all 3140
imp 3141 44
imp 3142 44
v n42
* 212 3144
+ 3145 2863
+ 3146 2613
* 62 1962
+ 3148 2866
+ 3149 2617
+ 3147 3150
+ 3151 0
* 215 3144
+ 3153 2855
+ 3154 2603
* 17 1962
+ 3156 2858
+ 3157 2607
+ 3155 3158
+ 3159 117
= 3152 3160
* 222 3144
+ 3162 2882
+ 2586 3163
+ 3164 2613
* 5 1962
+ 3166 2886
+ 2589 3167
+ 3168 2617
+ 3165 3169
+ 3170 0
* 219 3144
+ 3172 2872
+ 2594 3173
+ 3174 2603
* 1 1962
+ 3176 2876
+ 2597 3177
+ 3178 2607
+ 3175 3179
+ 3180 0
= 3171 3181
imp 3182 44
imp 3161 3183
imp 3184 44
imp 3185 44
all 3186
imp 3187 44
imp 3188 44
all 3189
imp 3190 44
imp 3191 44
all 3192
imp 3193 44
imp 3194 44
all 3195
imp 3196 44
imp 3197 44
all 3198
imp 3199 44
imp 3200 44
all 3201
imp 3202 44
imp 3203 44
all 3204
imp 3205 44
imp 3206 44
all 3207
imp 3208 44
* 168 62
+ 3210 2924
+ 3211 2665
+ 3212 0
* 168 17
+ 2920 3214
+ 3215 2660
+ 3216 117
= 3213 3217
* 168 5
+ 3219 2934
+ 3220 2651
+ 3221 2665
+ 3222 0
* 168 1
+ 2929 3224
+ 3225 2655
+ 3226 2660
+ 3227 0
= 3223 3228
imp 3229 44
imp 3218 3230
imp 3231 44
imp 3232 44
all 3233
imp 3234 44
imp 3235 44
all 3236
imp 3237 44
imp 3238 44
all 3239
imp 3240 44
imp 3241 44
all 3242
imp 3243 44
* 1962 1962
+ 3245 2955
+ 3246 2691
+ 3247 17
* 1562 1962
* 1962 1562
+ 3249 3250
+ 3251 2686
+ 3252 62
= 3248 3253
* 1962 213
+ 3255 2965
* 213 1962
+ 3257 2967
+ 3256 3258
+ 3259 2691
+ 3260 1
* 1962 216
+ 2960 3262
* 216 1962
+ 3264 2959
+ 3263 3265
+ 3266 2686
+ 3267 5
= 3261 3268
imp 3269 44
imp 3254 3270
imp 3271 44
+ 3150 192
+ 3158 194
= 3273 3274
+ 3169 104
+ 3179 102
= 3276 3277
imp 3278 44
imp 3275 3279
imp 3280 44
imp 3281 44
imp 3272 3282
imp 3283 44
imp 3284 44
all 3285
imp 3286 44
imp 3287 44
all 3288
imp 3289 44
imp 3290 44
all 3291
imp 3292 44
imp 3293 44
all 3294
imp 3295 44
+ 1987 501
+ 1997 511
= 3297 3298
imp 3299 44
imp 2093 3300
imp 3301 44
imp 3302 44
imp 2090 3303
imp 3304 44
imp 3305 44
all 3306
imp 3307 44
imp 3308 44
all 3309
imp 3310 44
imp 3311 44
all 3312
imp 3313 44
imp 3314 44
all 3315
imp 3316 44
+ 2136 212
+ 2138 586
= 3318 3319
+ 2142 222
+ 2145 215
= 3321 3322
imp 3323 44
imp 3320 3324
imp 3325 44
imp 3326 44
imp 2135 3327
imp 3328 44
imp 3329 44
all 3330
imp 3331 44
imp 3332 44
all 3333
imp 3334 44
imp 3335 44
all 3336
imp 3337 44
imp 3338 44
all 3339
imp 3340 44
+ 107 414
+ 3055 2028
+ 3343 2776
+ 3342 3344
* 194 219
+ 3346 1628
+ 3347 2771
+ 3051 3348
= 3345 3349
+ 409 215
+ 1632 2037
+ 3352 2763
+ 3353 2776
+ 3351 3354
+ 407 222
+ 2032 1637
+ 3357 2767
+ 3358 2771
+ 3356 3359
= 3355 3360
imp 3361 44
imp 3350 3362
imp 3363 44
imp 3364 44
imp 3341 3365
imp 3366 44
imp 3367 44
imp 3317 3368
imp 3369 44
imp 3370 44
imp 3296 3371
imp 3372 44
imp 3373 44
imp 3244 3374
imp 3375 44
imp 3376 44
imp 3209 3377
imp 3378 44
imp 3379 44
imp 1939 3380
imp 3381 44
imp 3382 44
imp 1918 3383
imp 3384 44
imp 3385 44
imp 3143 3386
imp 3387 44
imp 3388 44
imp 3121 3389
imp 3390 44
+ 448 2177
+ 3392 534
+ 3393 0
+ 440 2171
+ 3395 542
+ 3396 1
= 3394 3397
imp 3398 817
imp 3391 3399
all 3400
all 3401
all 3402
all 3403
all 3404
all 3405
+ 161 0
= 3407 3116
imp 2827 44
imp 3408 3409
imp 3410 44
imp 3411 44
+ 123 1962
+ 132 2313
= 3413 3414
+ 137 213
+ 141 1562
= 3416 3417
imp 3418 44
imp 3415 3419
imp 3420 44
imp 3421 44
all 3422
imp 3423 44
imp 3424 44
all 3425
imp 3426 44
imp 3427 44
all 3428
imp 3429 44
imp 3430 44
all 3431
imp 3432 44
imp 3433 44
v n43
* 212 3435
+ 3436 3153
+ 3437 2883
* 62 2313
+ 3439 3156
+ 3440 2887
+ 3438 3441
+ 3442 0
* 215 3435
+ 3444 3145
+ 3445 2873
* 17 2313
+ 3447 3148
+ 3448 2877
+ 3446 3449
+ 3450 117
= 3443 3451
* 222 3435
+ 3453 3172
+ 2856 3454
+ 3455 2883
* 5 2313
+ 3457 3176
+ 2859 3458
+ 3459 2887
+ 3456 3460
+ 3461 0
* 219 3435
+ 3463 3162
+ 2864 3464
+ 3465 2873
* 1 2313
+ 3467 3166
+ 2867 3468
+ 3469 2877
+ 3466 3470
+ 3471 0
= 3462 3472
imp 3473 44
imp 3452 3474
imp 3475 44
imp 3476 44
all 3477
imp 3478 44
imp 3479 44
all 3480
imp 3481 44
imp 3482 44
all 3483
imp 3484 44
imp 3485 44
all 3486
imp 3487 44
imp 3488 44
all 3489
imp 3490 44
imp 3491 44
all 3492
imp 3493 44
imp 3494 44
all 3495
imp 3496 44
imp 3497 44
all 3498
imp 3499 44
* 161 62
+ 3501 3214
+ 3502 2935
+ 3503 0
* 161 17
+ 3210 3505
+ 3506 2930
+ 3507 117
= 3504 3508
* 161 5
+ 3510 3224
+ 3511 2921
+ 3512 2935
+ 3513 0
* 161 1
+ 3219 3515
+ 3516 2925
+ 3517 2930
+ 3518 0
= 3514 3519
imp 3520 44
imp 3509 3521
imp 3522 44
imp 3523 44
all 3524
imp 3525 44
imp 3526 44
all 3527
imp 3528 44
imp 3529 44
all 3530
imp 3531 44
imp 3532 44
all 3533
imp 3534 44
* 2313 2313
+ 3536 3245
+ 3537 2961
+ 3538 17
* 1962 2313
* 2313 1962
+ 3540 3541
+ 3542 2956
+ 3543 62
= 3539 3544
* 2313 1562
+ 3546 3255
* 1562 2313
+ 3548 3257
+ 3547 3549
+ 3550 2961
+ 3551 1
* 2313 213
+ 3250 3553
* 213 2313
+ 3555 3249
+ 3554 3556
+ 3557 2956
+ 3558 5
= 3552 3559
imp 3560 44
imp 3545 3561
imp 3562 44
+ 3441 194
+ 3449 187
= 3564 3565
+ 3460 102
+ 3470 192
= 3567 3568
imp 3569 44
imp 3566 3570
imp 3571 44
imp 3572 44
imp 3563 3573
imp 3574 44
imp 3575 44
all 3576
imp 3577 44
imp 3578 44
all 3579
imp 3580 44
imp 3581 44
all 3582
imp 3583 44
imp 3584 44
all 3585
imp 3586 44
+ 2319 481
= 3588 2443
+ 2338 501
+ 2348 511
= 3590 3591
imp 3592 44
imp 3589 3593
imp 3594 44
imp 3595 44
imp 2441 3596
imp 3597 44
imp 3598 44
all 3599
imp 3600 44
imp 3601 44
all 3602
imp 3603 44
imp 3604 44
all 3605
imp 3606 44
imp 3607 44
all 3608
imp 3609 44
+ 932 212
+ 941 586
= 3611 3612
+ 953 222
+ 964 215
= 3614 3615
imp 3616 44
imp 3613 3617
imp 3618 44
imp 3619 44
imp 1059 3620
imp 3621 44
imp 3622 44
all 3623
imp 3624 44
imp 3625 44
all 3626
imp 3627 44
imp 3628 44
all 3629
imp 3630 44
imp 3631 44
all 3632
imp 3633 44
+ 104 407
+ 3346 2379
+ 3636 3066
+ 3635 3637
+ 107 212
* 187 219
+ 3640 2028
+ 3641 3060
+ 3639 3642
= 3638 3643
+ 109 215
+ 2032 2388
+ 3646 3052
+ 3647 3066
+ 3645 3648
+ 409 222
+ 2383 2037
+ 3651 3056
+ 3652 3060
+ 3650 3653
= 3649 3654
imp 3655 44
imp 3644 3656
imp 3657 44
imp 3658 44
imp 3634 3659
imp 3660 44
imp 3661 44
imp 3610 3662
imp 3663 44
imp 3664 44
imp 3587 3665
imp 3666 44
imp 3667 44
imp 3535 3668
imp 3669 44
imp 3670 44
imp 3500 3671
imp 3672 44
imp 3673 44
imp 881 3674
imp 3675 44
imp 3676 44
imp 2312 3677
imp 3678 44
imp 3679 44
imp 3434 3680
imp 3681 44
imp 3682 44
imp 3412 3683
imp 3684 44
+ 1084 1103
+ 3686 1091
+ 3687 0
+ 1090 1096
+ 3689 1087
+ 3690 1
= 3688 3691
imp 3692 817
imp 3685 3693
all 3694
all 3695
all 3696
all 3697
all 3698
all 3699
all 3700
+ 163 0
= 3702 3407
imp 3117 44
imp 3703 3704
imp 3705 44
imp 3706 44
+ 123 2313
+ 132 2584
= 3708 3709
+ 137 1562
+ 141 1962
= 3711 3712
imp 3713 44
imp 3710 3714
imp 3715 44
imp 3716 44
all 3717
imp 3718 44
imp 3719 44
all 3720
imp 3721 44
imp 3722 44
all 3723
imp 3724 44
imp 3725 44
all 3726
imp 3727 44
imp 3728 44
v n44
* 212 3730
+ 3731 3444
+ 3732 3173
* 62 2584
+ 3734 3447
+ 3735 3177
+ 3733 3736
+ 3737 0
* 215 3730
+ 3739 3436
+ 3740 3163
* 17 2584
+ 3742 3439
+ 3743 3167
+ 3741 3744
+ 3745 117
= 3738 3746
* 222 3730
+ 3748 3463
+ 3146 3749
+ 3750 3173
* 5 2584
+ 3752 3467
+ 3149 3753
+ 3754 3177
+ 3751 3755
+ 3756 0
* 219 3730
+ 3758 3453
+ 3154 3759
+ 3760 3163
* 1 2584
+ 3762 3457
+ 3157 3763
+ 3764 3167
+ 3761 3765
+ 3766 0
= 3757 3767
imp 3768 44
imp 3747 3769
imp 3770 44
imp 3771 44
all 3772
imp 3773 44
imp 3774 44
all 3775
imp 3776 44
imp 3777 44
all 3778
imp 3779 44
imp 3780 44
all 3781
imp 3782 44
imp 3783 44
all 3784
imp 3785 44
imp 3786 44
all 3787
imp 3788 44
imp 3789 44
all 3790
imp 3791 44
imp 3792 44
all 3793
imp 3794 44
* 163 62
+ 3796 3505
+ 3797 3225
+ 3798 0
* 163 17
+ 3501 3800
+ 3801 3220
+ 3802 117
= 3799 3803
* 163 5
+ 3805 3515
+ 3806 3211
+ 3807 3225
+ 3808 0
* 163 1
+ 3510 3810
+ 3811 3215
+ 3812 3220
+ 3813 0
= 3809 3814
imp 3815 44
imp 3804 3816
imp 3817 44
imp 3818 44
all 3819
imp 3820 44
imp 3821 44
all 3822
imp 3823 44
imp 3824 44
all 3825
imp 3826 44
imp 3827 44
all 3828
imp 3829 44
* 2584 2584
+ 3831 3536
+ 3832 3251
+ 3833 17
* 2313 2584
* 2584 2313
+ 3835 3836
+ 3837 3246
+ 3838 62
= 3834 3839
* 2584 1962
+ 3841 3546
* 1962 2584
+ 3843 3548
+ 3842 3844
+ 3845 3251
+ 3846 1
* 2584 1562
+ 3541 3848
* 1562 2584
+ 3850 3540
+ 3849 3851
+ 3852 3246
+ 3853 5
= 3847 3854
imp 3855 44
imp 3840 3856
imp 3857 44
+ 3736 187
+ 3744 189
= 3859 3860
+ 3755 192
+ 3765 194
= 3862 3863
imp 3864 44
imp 3861 3865
imp 3866 44
imp 3867 44
imp 3858 3868
imp 3869 44
imp 3870 44
all 3871
imp 3872 44
imp 3873 44
all 3874
imp 3875 44
imp 3876 44
all 3877
imp 3878 44
imp 3879 44
all 3880
imp 3881 44
+ 2590 481
+ 2598 490
= 3883 3884
+ 2609 501
+ 2619 511
= 3886 3887
imp 3888 44
imp 3885 3889
imp 3890 44
imp 3891 44
imp 2712 3892
imp 3893 44
imp 3894 44
all 3895
imp 3896 44
imp 3897 44
all 3898
imp 3899 44
imp 3900 44
all 3901
imp 3902 44
imp 3903 44
all 3904
imp 3905 44
+ 233 212
+ 249 586
= 3907 3908
+ 268 222
+ 286 215
= 3910 3911
imp 3912 44
imp 3909 3913
imp 3914 44
imp 3915 44
imp 406 3916
imp 3917 44
imp 3918 44
all 3919
imp 3920 44
imp 3921 44
all 3922
imp 3923 44
imp 3924 44
all 3925
imp 3926 44
imp 3927 44
all 3928
imp 3929 44
+ 102 586
+ 3640 2650
+ 3932 3357
+ 3931 3933
+ 104 212
* 189 219
+ 3936 2379
+ 3937 3352
+ 3935 3938
= 3934 3939
+ 107 215
+ 2383 2659
+ 3942 3343
+ 3943 3357
+ 3941 3944
+ 109 222
+ 2654 2388
+ 3947 3347
+ 3948 3352
+ 3946 3949
= 3945 3950
imp 3951 44
imp 3940 3952
imp 3953 44
imp 3954 44
imp 3930 3955
imp 3956 44
imp 3957 44
imp 3906 3958
imp 3959 44
imp 3960 44
imp 3882 3961
imp 3962 44
imp 3963 44
imp 3830 3964
imp 3965 44
imp 3966 44
imp 3795 3967
imp 3968 44
imp 3969 44
imp 159 3970
imp 3971 44
imp 3972 44
imp 2583 3973
imp 3974 44
imp 3975 44
imp 3729 3976
imp 3977 44
imp 3978 44
imp 3707 3979
imp 3980 44
+ 437 463
+ 3982 448
+ 3983 0
+ 445 454
+ 3985 440
+ 3986 1
= 3984 3987
imp 3988 817
imp 3981 3989
all 3990
all 3991
all 3992
all 3993
all 3994
all 3995
all 3996
all 3997
+ 138 0
= 3999 3702
imp 3408 44
imp 4000 4001
imp 4002 44
imp 4003 44
+ 123 2584
+ 132 2854
= 4005 4006
+ 137 1962
+ 141 2313
= 4008 4009
imp 4010 44
imp 4007 4011
imp 4012 44
imp 4013 44
all 4014
imp 4015 44
imp 4016 44
all 4017
imp 4018 44
imp 4019 44
all 4020
imp 4021 44
imp 4022 44
all 4023
imp 4024 44
imp 4025 44
v n45
* 212 4027
+ 4028 3739
+ 4029 3464
* 62 2854
+ 4031 3742
+ 4032 3468
+ 4030 4033
+ 4034 0
* 215 4027
+ 4036 3731
+ 4037 3454
* 17 2854
+ 4039 3734
+ 4040 3458
+ 4038 4041
+ 4042 117
= 4035 4043
* 222 4027
+ 4045 3758
+ 3437 4046
+ 4047 3464
* 5 2854
+ 4049 3762
+ 3440 4050
+ 4051 3468
+ 4048 4052
+ 4053 0
* 219 4027
+ 4055 3748
+ 3445 4056
+ 4057 3454
* 1 2854
+ 4059 3752
+ 3448 4060
+ 4061 3458
+ 4058 4062
+ 4063 0
= 4054 4064
imp 4065 44
imp 4044 4066
imp 4067 44
imp 4068 44
all 4069
imp 4070 44
imp 4071 44
all 4072
imp 4073 44
imp 4074 44
all 4075
imp 4076 44
imp 4077 44
all 4078
imp 4079 44
imp 4080 44
all 4081
imp 4082 44
imp 4083 44
all 4084
imp 4085 44
imp 4086 44
all 4087
imp 4088 44
imp 4089 44
all 4090
imp 4091 44
* 138 62
+ 4093 3800
+ 4094 3516
+ 4095 0
* 138 17
+ 3796 4097
+ 4098 3511
+ 4099 117
= 4096 4100
* 138 5
+ 4102 3810
+ 4103 3502
+ 4104 3516
+ 4105 0
* 138 1
+ 3805 4107
+ 4108 3506
+ 4109 3511
+ 4110 0
= 4106 4111
imp 4112 44
imp 4101 4113
imp 4114 44
imp 4115 44
all 4116
imp 4117 44
imp 4118 44
all 4119
imp 4120 44
imp 4121 44
all 4122
imp 4123 44
imp 4124 44
all 4125
imp 4126 44
* 2854 2854
+ 4128 3831
+ 4129 3542
+ 4130 17
* 2584 2854
* 2854 2584
+ 4132 4133
+ 4134 3537
+ 4135 62
= 4131 4136
* 2854 2313
+ 4138 3841
* 2313 2854
+ 4140 3843
+ 4139 4141
+ 4142 3542
+ 4143 1
* 2854 1962
+ 3836 4145
* 1962 2854
+ 4147 3835
+ 4146 4148
+ 4149 3537
+ 4150 5
= 4144 4151
imp 4152 44
imp 4137 4153
imp 4154 44
+ 4033 189
+ 4041 166
= 4156 4157
+ 4052 412
+ 4062 187
= 4159 4160
imp 4161 44
imp 4158 4162
imp 4163 44
imp 4164 44
imp 4155 4165
imp 4166 44
imp 4167 44
all 4168
imp 4169 44
imp 4170 44
all 4171
imp 4172 44
imp 4173 44
all 4174
imp 4175 44
imp 4176 44
all 4177
imp 4178 44
+ 2860 481
+ 2868 490
= 4180 4181
+ 2879 501
+ 2889 511
= 4183 4184
imp 4185 44
imp 4182 4186
imp 4187 44
imp 4188 44
imp 2982 4189
imp 4190 44
imp 4191 44
all 4192
imp 4193 44
imp 4194 44
all 4195
imp 4196 44
imp 4197 44
all 4198
imp 4199 44
imp 4200 44
all 4201
imp 4202 44
+ 1568 212
+ 1576 586
= 4204 4205
+ 1587 222
+ 1597 215
= 4207 4208
imp 4209 44
imp 4206 4210
imp 4211 44
imp 4212 44
imp 1690 4213
imp 4214 44
imp 4215 44
all 4216
imp 4217 44
imp 4218 44
all 4219
imp 4220 44
imp 4221 44
all 4222
imp 4223 44
imp 4224 44
all 4225
imp 4226 44
+ 192 586
+ 3936 2920
+ 4229 3651
+ 4228 4230
+ 102 212
* 166 219
+ 4233 2650
+ 4234 3646
+ 4232 4235
= 4231 4236
+ 104 215
+ 2654 2929
+ 4239 3636
+ 4240 3651
+ 4238 4241
+ 2924 2659
+ 4243 3641
+ 4244 3646
+ 655 4245
= 4242 4246
imp 4247 44
imp 4237 4248
imp 4249 44
imp 4250 44
imp 4227 4251
imp 4252 44
imp 4253 44
imp 4203 4254
imp 4255 44
imp 4256 44
imp 4179 4257
imp 4258 44
imp 4259 44
imp 4127 4260
imp 4261 44
imp 4262 44
imp 4092 4263
imp 4264 44
imp 4265 44
imp 1517 4266
imp 4267 44
imp 4268 44
imp 2853 4269
imp 4270 44
imp 4271 44
imp 4026 4272
imp 4273 44
imp 4274 44
imp 4004 4275
imp 4276 44
+ 1038 1728
+ 4278 1084
+ 4279 0
+ 1034 1721
+ 4281 1090
+ 4282 1
= 4280 4283
imp 4284 817
imp 4277 4285
all 4286
all 4287
all 4288
all 4289
all 4290
all 4291
all 4292
all 4293
all 4294
+ 142 0
= 4296 3999
imp 3703 44
imp 4297 4298
imp 4299 44
imp 4300 44
+ 123 2854
+ 132 3144
= 4302 4303
+ 137 2313
+ 141 2584
= 4305 4306
imp 4307 44
imp 4304 4308
imp 4309 44
imp 4310 44
all 4311
imp 4312 44
imp 4313 44
all 4314
imp 4315 44
imp 4316 44
all 4317
imp 4318 44
imp 4319 44
all 4320
imp 4321 44
imp 4322 44
v n46
* 212 4324
+ 4325 4036
+ 4326 3759
* 62 3144
+ 4328 4039
+ 4329 3763
+ 4327 4330
+ 4331 0
* 215 4324
+ 4333 4028
+ 4334 3749
* 17 3144
+ 4336 4031
+ 4337 3753
+ 4335 4338
+ 4339 117
= 4332 4340
* 222 4324
+ 4342 4055
+ 3732 4343
+ 4344 3759
* 5 3144
+ 4346 4059
+ 3735 4347
+ 4348 3763
+ 4345 4349
+ 4350 0
* 219 4324
+ 4352 4045
+ 3740 4353
+ 4354 3749
* 1 3144
+ 4356 4049
+ 3743 4357
+ 4358 3753
+ 4355 4359
+ 4360 0
= 4351 4361
imp 4362 44
imp 4341 4363
imp 4364 44
imp 4365 44
all 4366
imp 4367 44
imp 4368 44
all 4369
imp 4370 44
imp 4371 44
all 4372
imp 4373 44
imp 4374 44
all 4375
imp 4376 44
imp 4377 44
all 4378
imp 4379 44
imp 4380 44
all 4381
imp 4382 44
imp 4383 44
all 4384
imp 4385 44
imp 4386 44
all 4387
imp 4388 44
* 142 62
+ 4390 4097
+ 4391 3811
+ 4392 0
* 142 17
+ 4093 4394
+ 4395 3806
+ 4396 117
= 4393 4397
* 142 5
+ 4399 4107
+ 4400 3797
+ 4401 3811
+ 4402 0
* 142 1
+ 4102 4404
+ 4405 3801
+ 4406 3806
+ 4407 0
= 4403 4408
imp 4409 44
imp 4398 4410
imp 4411 44
imp 4412 44
all 4413
imp 4414 44
imp 4415 44
all 4416
imp 4417 44
imp 4418 44
all 4419
imp 4420 44
imp 4421 44
all 4422
imp 4423 44
* 3144 3144
+ 4425 4128
+ 4426 3837
+ 4427 17
* 2854 3144
* 3144 2854
+ 4429 4430
+ 4431 3832
+ 4432 62
= 4428 4433
* 3144 2584
+ 4435 4138
* 2584 3144
+ 4437 4140
+ 4436 4438
+ 4439 3837
+ 4440 1
* 3144 2313
+ 4133 4442
* 2313 3144
+ 4444 4132
+ 4443 4445
+ 4446 3832
+ 4447 5
= 4441 4448
imp 4449 44
imp 4434 4450
imp 4451 44
+ 4330 166
+ 4338 168
= 4453 4454
+ 4349 412
+ 4359 414
= 4456 4457
imp 4458 44
imp 4455 4459
imp 4460 44
imp 4461 44
imp 4452 4462
imp 4463 44
imp 4464 44
all 4465
imp 4466 44
imp 4467 44
all 4468
imp 4469 44
imp 4470 44
all 4471
imp 4472 44
imp 4473 44
all 4474
imp 4475 44
+ 3150 481
+ 3158 490
= 4477 4478
+ 3169 501
+ 3179 511
= 4480 4481
imp 4482 44
imp 4479 4483
imp 4484 44
imp 4485 44
imp 3272 4486
imp 4487 44
imp 4488 44
all 4489
imp 4490 44
imp 4491 44
all 4492
imp 4493 44
imp 4494 44
all 4495
imp 4496 44
imp 4497 44
all 4498
imp 4499 44
+ 1968 212
+ 1976 586
= 4501 4502
+ 1987 222
+ 1997 215
= 4504 4505
imp 4506 44
imp 4503 4507
imp 4508 44
imp 4509 44
imp 2090 4510
imp 4511 44
imp 4512 44
all 4513
imp 4514 44
imp 4515 44
all 4516
imp 4517 44
imp 4518 44
all 4519
imp 4520 44
imp 4521 44
all 4522
imp 4523 44
+ 194 586
+ 4233 3210
+ 4526 3947
+ 4525 4527
+ 192 212
* 168 219
+ 4530 2920
+ 4531 3942
+ 4529 4532
= 4528 4533
+ 2924 3219
+ 4535 3932
+ 4536 3947
+ 645 4537
+ 3214 2929
+ 4539 3937
+ 4540 3942
+ 655 4541
= 4538 4542
imp 4543 44
imp 4534 4544
imp 4545 44
imp 4546 44
imp 4524 4547
imp 4548 44
imp 4549 44
imp 4500 4550
imp 4551 44
imp 4552 44
imp 4476 4553
imp 4554 44
imp 4555 44
imp 4424 4556
imp 4557 44
imp 4558 44
imp 4389 4559
imp 4560 44
imp 4561 44
imp 1917 4562
imp 4563 44
imp 4564 44
imp 3143 4565
imp 4566 44
imp 4567 44
imp 4323 4568
imp 4569 44
imp 4570 44
imp 4301 4571
imp 4572 44
+ 381 2126
+ 4574 437
+ 4575 0
+ 373 2120
+ 4577 445
+ 4578 1
= 4576 4579
imp 4580 817
imp 4573 4581
all 4582
all 4583
all 4584
all 4585
all 4586
all 4587
all 4588
all 4589
all 4590
all 4591
+ 124 0
= 4593 4296
imp 4000 44
imp 4594 4595
imp 4596 44
imp 4597 44
+ 123 3144
+ 132 3435
= 4599 4600
+ 137 2584
+ 141 2854
= 4602 4603
imp 4604 44
imp 4601 4605
imp 4606 44
imp 4607 44
all 4608
imp 4609 44
imp 4610 44
all 4611
imp 4612 44
imp 4613 44
all 4614
imp 4615 44
imp 4616 44
all 4617
imp 4618 44
imp 4619 44
v n47
* 212 4621
+ 4622 4333
+ 4623 4056
* 62 3435
+ 4625 4336
+ 4626 4060
+ 4624 4627
+ 4628 0
* 215 4621
+ 4630 4325
+ 4631 4046
* 17 3435
+ 4633 4328
+ 4634 4050
+ 4632 4635
+ 4636 117
= 4629 4637
* 222 4621
+ 4639 4352
+ 4029 4640
+ 4641 4056
* 5 3435
+ 4643 4356
+ 4032 4644
+ 4645 4060
+ 4642 4646
+ 4647 0
* 219 4621
+ 4649 4342
+ 4037 4650
+ 4651 4046
* 1 3435
+ 4653 4346
+ 4040 4654
+ 4655 4050
+ 4652 4656
+ 4657 0
= 4648 4658
imp 4659 44
imp 4638 4660
imp 4661 44
imp 4662 44
all 4663
imp 4664 44
imp 4665 44
all 4666
imp 4667 44
imp 4668 44
all 4669
imp 4670 44
imp 4671 44
all 4672
imp 4673 44
imp 4674 44
all 4675
imp 4676 44
imp 4677 44
all 4678
imp 4679 44
imp 4680 44
all 4681
imp 4682 44
imp 4683 44
all 4684
imp 4685 44
* 124 62
+ 4687 4394
+ 4688 4108
+ 4689 0
* 124 17
+ 4390 4691
+ 4692 4103
+ 4693 117
= 4690 4694
* 124 5
+ 4696 4404
+ 4697 4094
+ 4698 4108
+ 4699 0
* 124 1
+ 4399 4701
+ 4702 4098
+ 4703 4103
+ 4704 0
= 4700 4705
imp 4706 44
imp 4695 4707
imp 4708 44
imp 4709 44
all 4710
imp 4711 44
imp 4712 44
all 4713
imp 4714 44
imp 4715 44
all 4716
imp 4717 44
imp 4718 44
all 4719
imp 4720 44
* 3435 3435
+ 4722 4425
+ 4723 4134
+ 4724 17
* 3144 3435
* 3435 3144
+ 4726 4727
+ 4728 4129
+ 4729 62
= 4725 4730
* 3435 2854
+ 4732 4435
* 2854 3435
+ 4734 4437
+ 4733 4735
+ 4736 4134
+ 4737 1
* 3435 2584
+ 4430 4739
* 2584 3435
+ 4741 4429
+ 4740 4742
+ 4743 4129
+ 4744 5
= 4738 4745
imp 4746 44
imp 4731 4747
imp 4748 44
+ 4627 407
+ 4635 161
= 4750 4751
+ 4646 412
+ 4656 414
= 4753 4754
imp 4755 44
imp 4752 4756
imp 4757 44
imp 4758 44
imp 4749 4759
imp 4760 44
imp 4761 44
all 4762
imp 4763 44
imp 4764 44
all 4765
imp 4766 44
imp 4767 44
all 4768
imp 4769 44
imp 4770 44
all 4771
imp 4772 44
+ 3441 481
+ 3449 490
= 4774 4775
+ 3460 501
+ 3470 511
= 4777 4778
imp 4779 44
imp 4776 4780
imp 4781 44
imp 4782 44
imp 3563 4783
imp 4784 44
imp 4785 44
all 4786
imp 4787 44
imp 4788 44
all 4789
imp 4790 44
imp 4791 44
all 4792
imp 4793 44
imp 4794 44
all 4795
imp 4796 44
+ 2319 212
+ 2327 586
= 4798 4799
+ 2338 222
+ 2348 215
= 4801 4802
imp 4803 44
imp 4800 4804
imp 4805 44
imp 4806 44
imp 2441 4807
imp 4808 44
imp 4809 44
all 4810
imp 4811 44
imp 4812 44
all 4813
imp 4814 44
imp 4815 44
all 4816
imp 4817 44
imp 4818 44
all 4819
imp 4820 44
+ 187 586
+ 4530 3501
+ 4823 4243
+ 4822 4824
* 161 219
+ 4826 3210
+ 4827 4239
+ 635 4828
= 4825 4829
+ 3214 3510
+ 4831 4229
+ 4832 4243
+ 645 4833
+ 3505 3219
+ 4835 4234
+ 4836 4239
+ 655 4837
= 4834 4838
imp 4839 44
imp 4830 4840
imp 4841 44
imp 4842 44
imp 4821 4843
imp 4844 44
imp 4845 44
imp 4797 4846
imp 4847 44
imp 4848 44
imp 4773 4849
imp 4850 44
imp 4851 44
imp 4721 4852
imp 4853 44
imp 4854 44
imp 4686 4855
imp 4856 44
imp 4857 44
imp 2311 4858
imp 4859 44
imp 4860 44
imp 3434 4861
imp 4862 44
imp 4863 44
imp 4620 4864
imp 4865 44
imp 4866 44
imp 4598 4867
imp 4868 44
+ 1031 1050
+ 4870 1038
+ 4871 0
+ 1037 1043
+ 4873 1034
+ 4874 1
= 4872 4875
imp 4876 817
imp 4869 4877
all 4878
all 4879
all 4880
all 4881
all 4882
all 4883
all 4884
all 4885
all 4886
all 4887
all 4888
+ 133 0
= 4890 4593
imp 4297 44
imp 4891 4892
imp 4893 44
imp 4894 44
+ 123 3435
+ 132 3730
= 4896 4897
+ 137 2854
+ 141 3144
= 4899 4900
imp 4901 44
imp 4898 4902
imp 4903 44
imp 4904 44
all 4905
imp 4906 44
imp 4907 44
all 4908
imp 4909 44
imp 4910 44
all 4911
imp 4912 44
imp 4913 44
all 4914
imp 4915 44
imp 4916 44
v n48
* 212 4918
+ 4919 4630
+ 4920 4353
* 62 3730
+ 4922 4633
+ 4923 4357
+ 4921 4924
+ 4925 0
* 215 4918
+ 4927 4622
+ 4928 4343
* 17 3730
+ 4930 4625
+ 4931 4347
+ 4929 4932
+ 4933 117
= 4926 4934
* 222 4918
+ 4936 4649
+ 4326 4937
+ 4938 4353
* 5 3730
+ 4940 4653
+ 4329 4941
+ 4942 4357
+ 4939 4943
+ 4944 0
* 219 4918
+ 4946 4639
+ 4334 4947
+ 4948 4343
* 1 3730
+ 4950 4643
+ 4337 4951
+ 4952 4347
+ 4949 4953
+ 4954 0
= 4945 4955
imp 4956 44
imp 4935 4957
imp 4958 44
imp 4959 44
all 4960
imp 4961 44
imp 4962 44
all 4963
imp 4964 44
imp 4965 44
all 4966
imp 4967 44
imp 4968 44
all 4969
imp 4970 44
imp 4971 44
all 4972
imp 4973 44
imp 4974 44
all 4975
imp 4976 44
imp 4977 44
all 4978
imp 4979 44
imp 4980 44
all 4981
imp 4982 44
* 133 62
+ 4984 4691
+ 4985 4405
+ 4986 0
* 133 17
+ 4687 4988
+ 4989 4400
+ 4990 117
= 4987 4991
* 133 5
+ 4993 4701
+ 4994 4391
+ 4995 4405
+ 4996 0
* 133 1
+ 4696 4998
+ 4999 4395
+ 5000 4400
+ 5001 0
= 4997 5002
imp 5003 44
imp 4992 5004
imp 5005 44
imp 5006 44
all 5007
imp 5008 44
imp 5009 44
all 5010
imp 5011 44
imp 5012 44
all 5013
imp 5014 44
imp 5015 44
all 5016
imp 5017 44
* 3730 3730
+ 5019 4722
+ 5020 4431
+ 5021 17
* 3435 3730
* 3730 3435
+ 5023 5024
+ 5025 4426
+ 5026 62
= 5022 5027
* 3730 3144
+ 5029 4732
* 3144 3730
+ 5031 4734
+ 5030 5032
+ 5033 4431
+ 5034 1
* 3730 2854
+ 4727 5036
* 2854 3730
+ 5038 4726
+ 5037 5039
+ 5040 4426
+ 5041 5
= 5035 5042
imp 5043 44
imp 5028 5044
imp 5045 44
+ 4924 407
+ 4932 409
= 5047 5048
+ 4943 412
+ 4953 414
= 5050 5051
imp 5052 44
imp 5049 5053
imp 5054 44
imp 5055 44
imp 5046 5056
imp 5057 44
imp 5058 44
all 5059
imp 5060 44
imp 5061 44
all 5062
imp 5063 44
imp 5064 44
all 5065
imp 5066 44
imp 5067 44
all 5068
imp 5069 44
+ 3736 481
+ 3744 490
= 5071 5072
+ 3755 501
+ 3765 511
= 5074 5075
imp 5076 44
imp 5073 5077
imp 5078 44
imp 5079 44
imp 3858 5080
imp 5081 44
imp 5082 44
all 5083
imp 5084 44
imp 5085 44
all 5086
imp 5087 44
imp 5088 44
all 5089
imp 5090 44
imp 5091 44
all 5092
imp 5093 44
+ 2590 212
+ 2598 586
= 5095 5096
+ 2609 222
+ 2619 215
= 5098 5099
imp 5100 44
imp 5097 5101
imp 5102 44
imp 5103 44
imp 2712 5104
imp 5105 44
imp 5106 44
all 5107
imp 5108 44
imp 5109 44
all 5110
imp 5111 44
imp 5112 44
all 5113
imp 5114 44
imp 5115 44
all 5116
imp 5117 44
+ 4826 3796
+ 5119 4539
+ 626 5120
* 163 219
+ 5122 3501
+ 5123 4535
+ 635 5124
= 5121 5125
+ 3505 3805
+ 5127 4526
+ 5128 4539
+ 645 5129
+ 3800 3510
+ 5131 4531
+ 5132 4535
+ 655 5133
= 5130 5134
imp 5135 44
imp 5126 5136
imp 5137 44
imp 5138 44
imp 5118 5139
imp 5140 44
imp 5141 44
imp 5094 5142
imp 5143 44
imp 5144 44
imp 5070 5145
imp 5146 44
imp 5147 44
imp 5018 5148
imp 5149 44
imp 5150 44
imp 4983 5151
imp 5152 44
imp 5153 44
imp 2582 5154
imp 5155 44
imp 5156 44
imp 3729 5157
imp 5158 44
imp 5159 44
imp 4917 5160
imp 5161 44
imp 5162 44
imp 4895 5163
imp 5164 44
+ 370 396
+ 5166 381
+ 5167 0
+ 378 387
+ 5169 373
+ 5170 1
= 5168 5171
imp 5172 817
imp 5165 5173
all 5174
all 5175
all 5176
all 5177
all 5178
all 5179
all 5180
all 5181
all 5182
all 5183
all 5184
all 5185
+ 223 0
= 5187 4890
imp 4594 44
imp 5188 5189
imp 5190 44
imp 5191 44
+ 123 3730
+ 132 4027
= 5193 5194
+ 137 3144
+ 141 3435
= 5196 5197
imp 5198 44
imp 5195 5199
imp 5200 44
imp 5201 44
all 5202
imp 5203 44
imp 5204 44
all 5205
imp 5206 44
imp 5207 44
all 5208
imp 5209 44
imp 5210 44
all 5211
imp 5212 44
imp 5213 44
v n49
* 212 5215
+ 5216 4927
+ 5217 4650
* 62 4027
+ 5219 4930
+ 5220 4654
+ 5218 5221
+ 5222 0
* 215 5215
+ 5224 4919
+ 5225 4640
* 17 4027
+ 5227 4922
+ 5228 4644
+ 5226 5229
+ 5230 117
= 5223 5231
* 222 5215
+ 5233 4946
+ 4623 5234
+ 5235 4650
* 5 4027
+ 5237 4950
+ 4626 5238
+ 5239 4654
+ 5236 5240
+ 5241 0
* 219 5215
+ 5243 4936
+ 4631 5244
+ 5245 4640
* 1 4027
+ 5247 4940
+ 4634 5248
+ 5249 4644
+ 5246 5250
+ 5251 0
= 5242 5252
imp 5253 44
imp 5232 5254
imp 5255 44
imp 5256 44
all 5257
imp 5258 44
imp 5259 44
all 5260
imp 5261 44
imp 5262 44
all 5263
imp 5264 44
imp 5265 44
all 5266
imp 5267 44
imp 5268 44
all 5269
imp 5270 44
imp 5271 44
all 5272
imp 5273 44
imp 5274 44
all 5275
imp 5276 44
imp 5277 44
all 5278
imp 5279 44
* 223 62
+ 5281 4988
+ 320 4701
+ 5282 5283
+ 5284 0
* 223 17
+ 4984 5286
+ 4696 329
+ 5287 5288
+ 5289 117
= 5285 5290
* 223 5
+ 5292 4998
+ 4687 338
+ 5293 5294
+ 5295 5283
+ 5296 0
* 223 1
+ 4993 5298
+ 346 4691
+ 5299 5300
+ 5301 5288
+ 5302 0
= 5297 5303
imp 5304 44
imp 5291 5305
imp 5306 44
imp 5307 44
all 5308
imp 5309 44
imp 5310 44
all 5311
imp 5312 44
imp 5313 44
all 5314
imp 5315 44
imp 5316 44
all 5317
imp 5318 44
* 4027 4027
+ 5320 5019
+ 5321 4728
+ 5322 17
* 3730 4027
* 4027 3730
+ 5324 5325
+ 5326 4723
+ 5327 62
= 5323 5328
* 4027 3435
+ 5330 5029
* 3435 4027
+ 5332 5031
+ 5331 5333
+ 5334 4728
+ 5335 1
* 4027 3144
+ 5024 5337
* 3144 4027
+ 5339 5023
+ 5338 5340
+ 5341 4723
+ 5342 5
= 5336 5343
imp 5344 44
imp 5329 5345
imp 5346 44
+ 5221 407
+ 5229 409
= 5348 5349
+ 5240 412
+ 5250 414
= 5351 5352
imp 5353 44
imp 5350 5354
imp 5355 44
imp 5356 44
imp 5347 5357
imp 5358 44
imp 5359 44
all 5360
imp 5361 44
imp 5362 44
all 5363
imp 5364 44
imp 5365 44
all 5366
imp 5367 44
imp 5368 44
all 5369
imp 5370 44
+ 4033 481
+ 4041 490
= 5372 5373
+ 4052 501
+ 4062 511
= 5375 5376
imp 5377 44
imp 5374 5378
imp 5379 44
imp 5380 44
imp 4155 5381
imp 5382 44
imp 5383 44
all 5384
imp 5385 44
imp 5386 44
all 5387
imp 5388 44
imp 5389 44
all 5390
imp 5391 44
imp 5392 44
all 5393
imp 5394 44
+ 2860 212
+ 2868 586
= 5396 5397
+ 2879 222
+ 2889 215
= 5399 5400
imp 5401 44
imp 5398 5402
imp 5403 44
imp 5404 44
imp 2982 5405
imp 5406 44
imp 5407 44
all 5408
imp 5409 44
imp 5410 44
all 5411
imp 5412 44
imp 5413 44
all 5414
imp 5415 44
imp 5416 44
all 5417
imp 5418 44
+ 5122 4093
+ 3505 631
+ 5420 5421
+ 626 5422
* 138 219
+ 5424 3796
+ 639 3510
+ 5425 5426
+ 635 5427
= 5423 5428
+ 3800 4102
+ 649 3501
+ 5430 5431
+ 5432 5421
+ 645 5433
+ 4097 3805
+ 4826 660
+ 5435 5436
+ 5437 5426
+ 655 5438
= 5434 5439
imp 5440 44
imp 5429 5441
imp 5442 44
imp 5443 44
imp 5419 5444
imp 5445 44
imp 5446 44
imp 5395 5447
imp 5448 44
imp 5449 44
imp 5371 5450
imp 5451 44
imp 5452 44
imp 5319 5453
imp 5454 44
imp 5455 44
imp 5280 5456
imp 5457 44
imp 5458 44
imp 2852 5459
imp 5460 44
imp 5461 44
imp 4026 5462
imp 5463 44
imp 5464 44
imp 5214 5465
imp 5466 44
imp 5467 44
imp 5192 5468
imp 5469 44
+ 1664 1681
+ 5471 1031
+ 5472 0
+ 1669 1674
+ 5474 1037
+ 5475 1
= 5473 5476
imp 5477 817
imp 5470 5478
all 5479
all 5480
all 5481
all 5482
all 5483
all 5484
all 5485
all 5486
all 5487
all 5488
all 5489
all 5490
all 5491
+ 220 0
= 5493 5187
imp 4891 44
imp 5494 5495
imp 5496 44
imp 5497 44
+ 123 4027
+ 132 4324
= 5499 5500
+ 137 3435
+ 141 3730
= 5502 5503
imp 5504 44
imp 5501 5505
imp 5506 44
imp 5507 44
all 5508
imp 5509 44
imp 5510 44
all 5511
imp 5512 44
imp 5513 44
all 5514
imp 5515 44
imp 5516 44
all 5517
imp 5518 44
imp 5519 44
v n50
* 212 5521
+ 5522 5224
+ 5523 4947
* 62 4324
+ 5525 5227
+ 5526 4951
+ 5524 5527
+ 5528 0
* 215 5521
+ 5530 5216
+ 5531 4937
* 17 4324
+ 5533 5219
+ 5534 4941
+ 5532 5535
+ 5536 117
= 5529 5537
* 222 5521
+ 5539 5243
+ 4920 5540
+ 5541 4947
* 5 4324
+ 5543 5247
+ 4923 5544
+ 5545 4951
+ 5542 5546
+ 5547 0
* 219 5521
+ 5549 5233
+ 4928 5550
+ 5551 4937
* 1 4324
+ 5553 5237
+ 4931 5554
+ 5555 4941
+ 5552 5556
+ 5557 0
= 5548 5558
imp 5559 44
imp 5538 5560
imp 5561 44
imp 5562 44
all 5563
imp 5564 44
imp 5565 44
all 5566
imp 5567 44
imp 5568 44
all 5569
imp 5570 44
imp 5571 44
all 5572
imp 5573 44
imp 5574 44
all 5575
imp 5576 44
imp 5577 44
all 5578
imp 5579 44
imp 5580 44
all 5581
imp 5582 44
imp 5583 44
all 5584
imp 5585 44
* 220 62
+ 5587 5286
+ 5588 322
+ 5589 0
* 220 17
+ 5281 5591
+ 5592 330
+ 5593 117
= 5590 5594
* 220 5
+ 5596 5298
+ 5597 339
+ 5598 322
+ 5599 0
* 220 1
+ 5292 5601
+ 5602 348
+ 5603 330
+ 5604 0
= 5600 5605
imp 5606 44
imp 5595 5607
imp 5608 44
imp 5609 44
all 5610
imp 5611 44
imp 5612 44
all 5613
imp 5614 44
imp 5615 44
all 5616
imp 5617 44
imp 5618 44
all 5619
imp 5620 44
* 4324 4324
+ 5622 5320
+ 5623 5025
+ 5624 17
* 4027 4324
* 4324 4027
+ 5626 5627
+ 5628 5020
+ 5629 62
= 5625 5630
* 4324 3730
+ 5632 5330
* 3730 4324
+ 5634 5332
+ 5633 5635
+ 5636 5025
+ 5637 1
* 4324 3435
+ 5325 5639
* 3435 4324
+ 5641 5324
+ 5640 5642
+ 5643 5020
+ 5644 5
= 5638 5645
imp 5646 44
imp 5631 5647
imp 5648 44
+ 5527 407
+ 5535 409
= 5650 5651
+ 5546 412
+ 5556 414
= 5653 5654
imp 5655 44
imp 5652 5656
imp 5657 44
imp 5658 44
imp 5649 5659
imp 5660 44
imp 5661 44
all 5662
imp 5663 44
imp 5664 44
all 5665
imp 5666 44
imp 5667 44
all 5668
imp 5669 44
imp 5670 44
all 5671
imp 5672 44
+ 4330 481
+ 4338 490
= 5674 5675
+ 4349 501
+ 4359 511
= 5677 5678
imp 5679 44
imp 5676 5680
imp 5681 44
imp 5682 44
imp 4452 5683
imp 5684 44
imp 5685 44
all 5686
imp 5687 44
imp 5688 44
all 5689
imp 5690 44
imp 5691 44
all 5692
imp 5693 44
imp 5694 44
all 5695
imp 5696 44
+ 3150 212
+ 3158 586
= 5698 5699
+ 3169 222
+ 3179 215
= 5701 5702
imp 5703 44
imp 5700 5704
imp 5705 44
imp 5706 44
imp 3272 5707
imp 5708 44
imp 5709 44
all 5710
imp 5711 44
imp 5712 44
all 5713
imp 5714 44
imp 5715 44
all 5716
imp 5717 44
imp 5718 44
all 5719
imp 5720 44
+ 5424 4390
+ 5722 632
+ 626 5723
* 142 219
+ 5725 4093
+ 5726 641
+ 635 5727
= 5724 5728
+ 4097 4399
+ 5730 651
+ 5731 632
+ 645 5732
+ 4394 4102
+ 5734 661
+ 5735 641
+ 655 5736
= 5733 5737
imp 5738 44
imp 5729 5739
imp 5740 44
imp 5741 44
imp 5721 5742
imp 5743 44
imp 5744 44
imp 5697 5745
imp 5746 44
imp 5747 44
imp 5673 5748
imp 5749 44
imp 5750 44
imp 5621 5751
imp 5752 44
imp 5753 44
imp 5586 5754
imp 5755 44
imp 5756 44
imp 3142 5757
imp 5758 44
imp 5759 44
imp 4323 5760
imp 5761 44
imp 5762 44
imp 5520 5763
imp 5764 44
imp 5765 44
imp 5498 5766
imp 5767 44
+ 2064 2081
+ 5769 370
+ 5770 0
+ 2069 2074
+ 5772 378
+ 5773 1
= 5771 5774
imp 5775 817
imp 5768 5776
all 5777
all 5778
all 5779
all 5780
all 5781
all 5782
all 5783
all 5784
all 5785
all 5786
all 5787
all 5788
all 5789
all 5790
+ 216 0
= 5792 5493
imp 5188 44
imp 5793 5794
imp 5795 44
imp 5796 44
+ 123 4324
+ 132 4621
= 5798 5799
+ 137 3730
+ 141 4027
= 5801 5802
imp 5803 44
imp 5800 5804
imp 5805 44
imp 5806 44
all 5807
imp 5808 44
imp 5809 44
all 5810
imp 5811 44
imp 5812 44
all 5813
imp 5814 44
imp 5815 44
all 5816
imp 5817 44
imp 5818 44
v n51
* 212 5820
+ 5821 5530
+ 5822 5244
* 62 4621
+ 5824 5533
+ 5825 5248
+ 5823 5826
+ 5827 0
* 215 5820
+ 5829 5522
+ 5830 5234
* 17 4621
+ 5832 5525
+ 5833 5238
+ 5831 5834
+ 5835 117
= 5828 5836
* 222 5820
+ 5838 5549
+ 5217 5839
+ 5840 5244
* 5 4621
+ 5842 5553
+ 5220 5843
+ 5844 5248
+ 5841 5845
+ 5846 0
* 219 5820
+ 5848 5539
+ 5225 5849
+ 5850 5234
* 1 4621
+ 5852 5543
+ 5228 5853
+ 5854 5238
+ 5851 5855
+ 5856 0
= 5847 5857
imp 5858 44
imp 5837 5859
imp 5860 44
imp 5861 44
all 5862
imp 5863 44
imp 5864 44
all 5865
imp 5866 44
imp 5867 44
all 5868
imp 5869 44
imp 5870 44
all 5871
imp 5872 44
imp 5873 44
all 5874
imp 5875 44
imp 5876 44
all 5877
imp 5878 44
imp 5879 44
all 5880
imp 5881 44
imp 5882 44
all 5883
imp 5884 44
* 216 62
+ 5886 318
+ 5887 322
+ 5888 0
* 216 17
+ 325 5890
+ 5891 330
+ 5892 117
= 5889 5893
* 216 5
+ 5895 335
+ 5896 339
+ 5897 322
+ 5898 0
* 216 1
+ 343 5900
+ 5901 348
+ 5902 330
+ 5903 0
= 5899 5904
imp 5905 44
imp 5894 5906
imp 5907 44
imp 5908 44
all 5909
imp 5910 44
imp 5911 44
all 5912
imp 5913 44
imp 5914 44
all 5915
imp 5916 44
imp 5917 44
all 5918
imp 5919 44
* 4621 4621
+ 5921 5622
+ 5922 5326
+ 5923 17
* 4324 4621
* 4621 4324
+ 5925 5926
+ 5927 5321
+ 5928 62
= 5924 5929
* 4621 4027
+ 5931 5632
* 4027 4621
+ 5933 5634
+ 5932 5934
+ 5935 5326
+ 5936 1
* 4621 3730
+ 5627 5938
* 3730 4621
+ 5940 5626
+ 5939 5941
+ 5942 5321
+ 5943 5
= 5937 5944
imp 5945 44
imp 5930 5946
imp 5947 44
+ 5826 407
+ 5834 409
= 5949 5950
+ 5845 412
+ 5855 414
= 5952 5953
imp 5954 44
imp 5951 5955
imp 5956 44
imp 5957 44
imp 5948 5958
imp 5959 44
imp 5960 44
all 5961
imp 5962 44
imp 5963 44
all 5964
imp 5965 44
imp 5966 44
all 5967
imp 5968 44
imp 5969 44
all 5970
imp 5971 44
+ 4627 481
+ 4635 490
= 5973 5974
+ 4646 501
+ 4656 511
= 5976 5977
imp 5978 44
imp 5975 5979
imp 5980 44
imp 5981 44
imp 4749 5982
imp 5983 44
imp 5984 44
all 5985
imp 5986 44
imp 5987 44
all 5988
imp 5989 44
imp 5990 44
all 5991
imp 5992 44
imp 5993 44
all 5994
imp 5995 44
+ 3441 212
+ 3449 586
= 5997 5998
+ 3460 222
+ 3470 215
= 6000 6001
imp 6002 44
imp 5999 6003
imp 6004 44
imp 6005 44
imp 3563 6006
imp 6007 44
imp 6008 44
all 6009
imp 6010 44
imp 6011 44
all 6012
imp 6013 44
imp 6014 44
all 6015
imp 6016 44
imp 6017 44
all 6018
imp 6019 44
+ 627 4687
+ 6021 632
+ 626 6022
* 124 219
+ 6024 637
+ 6025 641
+ 635 6026
= 6023 6027
+ 646 4696
+ 6029 651
+ 6030 632
+ 645 6031
+ 4691 657
+ 6033 661
+ 6034 641
+ 655 6035
= 6032 6036
imp 6037 44
imp 6028 6038
imp 6039 44
imp 6040 44
imp 6020 6041
imp 6042 44
imp 6043 44
imp 5996 6044
imp 6045 44
imp 6046 44
imp 5972 6047
imp 6048 44
imp 6049 44
imp 5920 6050
imp 6051 44
imp 6052 44
imp 5885 6053
imp 6054 44
imp 6055 44
imp 3433 6056
imp 6057 44
imp 6058 44
imp 4620 6059
imp 6060 44
imp 6061 44
imp 5819 6062
imp 6063 44
imp 6064 44
imp 5797 6065
imp 6066 44
+ 2415 2432
+ 6068 1664
+ 6069 0
+ 2420 2425
+ 6071 1669
+ 6072 1
= 6070 6073
imp 6074 817
imp 6067 6075
all 6076
all 6077
all 6078
all 6079
all 6080
all 6081
all 6082
all 6083
all 6084
all 6085
all 6086
all 6087
all 6088
all 6089
all 6090
+ 213 0
= 6092 5792
imp 5494 44
imp 6093 6094
imp 6095 44
imp 6096 44
+ 123 4621
+ 132 4918
= 6098 6099
+ 137 4027
+ 141 4324
= 6101 6102
imp 6103 44
imp 6100 6104
imp 6105 44
imp 6106 44
all 6107
imp 6108 44
imp 6109 44
all 6110
imp 6111 44
imp 6112 44
all 6113
imp 6114 44
imp 6115 44
all 6116
imp 6117 44
imp 6118 44
v n52
* 212 6120
+ 6121 5829
+ 6122 5550
* 62 4918
+ 6124 5832
+ 6125 5554
+ 6123 6126
+ 6127 0
* 215 6120
+ 6129 5821
+ 6130 5540
* 17 4918
+ 6132 5824
+ 6133 5544
+ 6131 6134
+ 6135 117
= 6128 6136
* 222 6120
+ 6138 5848
+ 5523 6139
+ 6140 5550
* 5 4918
+ 6142 5852
+ 5526 6143
+ 6144 5554
+ 6141 6145
+ 6146 0
* 219 6120
+ 6148 5838
+ 5531 6149
+ 6150 5540
* 1 4918
+ 6152 5842
+ 5534 6153
+ 6154 5544
+ 6151 6155
+ 6156 0
= 6147 6157
imp 6158 44
imp 6137 6159
imp 6160 44
imp 6161 44
all 6162
imp 6163 44
imp 6164 44
all 6165
imp 6166 44
imp 6167 44
all 6168
imp 6169 44
imp 6170 44
all 6171
imp 6172 44
imp 6173 44
all 6174
imp 6175 44
imp 6176 44
all 6177
imp 6178 44
imp 6179 44
all 6180
imp 6181 44
imp 6182 44
all 6183
imp 6184 44
* 4918 4918
+ 6186 5921
+ 6187 5628
+ 6188 17
* 4621 4918
* 4918 4621
+ 6190 6191
+ 6192 5623
+ 6193 62
= 6189 6194
* 4918 4324
+ 6196 5931
* 4324 4918
+ 6198 5933
+ 6197 6199
+ 6200 5628
+ 6201 1
* 4918 4027
+ 5926 6203
* 4027 4918
+ 6205 5925
+ 6204 6206
+ 6207 5623
+ 6208 5
= 6202 6209
imp 6210 44
imp 6195 6211
imp 6212 44
+ 6126 407
+ 6134 409
= 6214 6215
+ 6145 412
+ 6155 414
= 6217 6218
imp 6219 44
imp 6216 6220
imp 6221 44
imp 6222 44
imp 6213 6223
imp 6224 44
imp 6225 44
all 6226
imp 6227 44
imp 6228 44
all 6229
imp 6230 44
imp 6231 44
all 6232
imp 6233 44
imp 6234 44
all 6235
imp 6236 44
+ 4924 481
+ 4932 490
= 6238 6239
+ 4943 501
+ 4953 511
= 6241 6242
imp 6243 44
imp 6240 6244
imp 6245 44
imp 6246 44
imp 5046 6247
imp 6248 44
imp 6249 44
all 6250
imp 6251 44
imp 6252 44
all 6253
imp 6254 44
imp 6255 44
all 6256
imp 6257 44
imp 6258 44
all 6259
imp 6260 44
+ 3736 212
+ 3744 586
= 6262 6263
+ 3755 222
+ 3765 215
= 6265 6266
imp 6267 44
imp 6264 6268
imp 6269 44
imp 6270 44
imp 3858 6271
imp 6272 44
imp 6273 44
all 6274
imp 6275 44
imp 6276 44
all 6277
imp 6278 44
imp 6279 44
all 6280
imp 6281 44
imp 6282 44
all 6283
imp 6284 44
imp 6285 669
imp 6286 44
imp 6287 44
imp 6261 6288
imp 6289 44
imp 6290 44
imp 6237 6291
imp 6292 44
imp 6293 44
imp 367 6294
imp 6295 44
imp 6296 44
imp 6185 6297
imp 6298 44
imp 6299 44
imp 3728 6300
imp 6301 44
imp 6302 44
imp 4917 6303
imp 6304 44
imp 6305 44
imp 6119 6306
imp 6307 44
imp 6308 44
imp 6097 6309
imp 6310 44
+ 2686 2703
+ 6312 2064
+ 6313 0
+ 2691 2696
+ 6315 2069
+ 6316 1
= 6314 6317
imp 6318 817
imp 6311 6319
all 6320
all 6321
all 6322
all 6323
all 6324
all 6325
all 6326
all 6327
all 6328
all 6329
all 6330
all 6331
all 6332
all 6333
all 6334
all 6335
+ 1562 0
= 6337 6092
= 5792 110
imp 6339 44
imp 6338 6340
imp 6341 44
imp 6342 44
+ 123 4918
+ 132 5215
= 6344 6345
+ 137 4324
+ 141 4621
= 6347 6348
imp 6349 44
imp 6346 6350
imp 6351 44
imp 6352 44
all 6353
imp 6354 44
imp 6355 44
all 6356
imp 6357 44
imp 6358 44
all 6359
imp 6360 44
imp 6361 44
all 6362
imp 6363 44
imp 6364 44
= 193 4009
imp 6366 44
imp 4007 6367
imp 6368 44
imp 6369 44
all 6370
imp 6371 44
imp 6372 44
all 6373
imp 6374 44
imp 6375 44
all 6376
imp 6377 44
imp 6378 44
all 6379
imp 6380 44
v n53
* 212 6382
+ 6383 6129
+ 6384 5849
* 62 5215
+ 6386 6132
+ 6387 5853
+ 6385 6388
+ 6389 0
* 215 6382
+ 6391 6121
+ 6392 5839
* 17 5215
+ 6394 6124
+ 6395 5843
+ 6393 6396
+ 6397 117
= 6390 6398
* 222 6382
+ 6400 6148
+ 5822 6401
+ 6402 5849
* 5 5215
+ 6404 6152
+ 5825 6405
+ 6406 5853
+ 6403 6407
+ 6408 0
* 219 6382
+ 6410 6138
+ 5830 6411
+ 6412 5839
* 1 5215
+ 6414 6142
+ 5833 6415
+ 6416 5843
+ 6413 6417
+ 6418 0
= 6409 6419
imp 6420 44
imp 6399 6421
imp 6422 44
imp 6423 44
all 6424
imp 6425 44
imp 6426 44
all 6427
imp 6428 44
imp 6429 44
all 6430
imp 6431 44
imp 6432 44
all 6433
imp 6434 44
imp 6435 44
all 6436
imp 6437 44
imp 6438 44
all 6439
imp 6440 44
imp 6441 44
all 6442
imp 6443 44
imp 6444 44
all 6445
imp 6446 44
* 5215 5215
+ 6448 6186
+ 6449 5927
+ 6450 17
* 4918 5215
* 5215 4918
+ 6452 6453
+ 6454 5922
+ 6455 62
= 6451 6456
* 5215 4621
+ 6458 6196
* 4621 5215
+ 6460 6198
+ 6459 6461
+ 6462 5927
+ 6463 1
* 5215 4324
+ 6191 6465
* 4324 5215
+ 6467 6190
+ 6466 6468
+ 6469 5922
+ 6470 5
= 6464 6471
imp 6472 44
imp 6457 6473
imp 6474 44
+ 6388 407
+ 6396 409
= 6476 6477
+ 6407 412
+ 6417 414
= 6479 6480
imp 6481 44
imp 6478 6482
imp 6483 44
imp 6484 44
imp 6475 6485
imp 6486 44
imp 6487 44
all 6488
imp 6489 44
imp 6490 44
all 6491
imp 6492 44
imp 6493 44
all 6494
imp 6495 44
imp 6496 44
all 6497
imp 6498 44
+ 5221 481
+ 5229 490
= 6500 6501
+ 5240 501
+ 5250 511
= 6503 6504
imp 6505 44
imp 6502 6506
imp 6507 44
imp 6508 44
imp 5347 6509
imp 6510 44
imp 6511 44
all 6512
imp 6513 44
imp 6514 44
all 6515
imp 6516 44
imp 6517 44
all 6518
imp 6519 44
imp 6520 44
all 6521
imp 6522 44
* 192 2313
* 2313 192
+ 6524 6525
+ 4129 6526
+ 6527 17
+ 3536 544
+ 4134 6529
+ 6530 62
= 6528 6531
* 2584 192
+ 4138 6533
* 192 2584
+ 4140 6535
+ 6534 6536
+ 6537 6526
+ 6538 1
* 2854 192
+ 3836 6540
* 192 2854
+ 6542 3835
+ 6541 6543
+ 6544 6529
+ 6545 5
= 6539 6546
imp 6547 44
imp 6532 6548
imp 6549 44
+ 3467 575
+ 4032 6551
+ 6552 212
+ 3457 583
+ 4040 6554
+ 6555 586
= 6553 6556
+ 3439 590
+ 6558 4050
+ 6559 6551
+ 6560 222
+ 3447 599
+ 6562 4060
+ 6563 6554
+ 6564 215
= 6561 6565
imp 6566 44
imp 6557 6567
imp 6568 44
imp 6569 44
imp 6550 6570
imp 6571 44
imp 6572 44
all 6573
imp 6574 44
imp 6575 44
all 6576
imp 6577 44
imp 6578 44
all 6579
imp 6580 44
imp 6581 44
all 6582
imp 6583 44
imp 6584 669
imp 6585 44
imp 6586 44
imp 6523 6587
imp 6588 44
imp 6589 44
imp 6499 6590
imp 6591 44
imp 6592 44
imp 367 6593
imp 6594 44
imp 6595 44
imp 6447 6596
imp 6597 44
imp 6598 44
imp 6381 6599
imp 6600 44
imp 6601 44
imp 5214 6602
imp 6603 44
imp 6604 44
imp 6365 6605
imp 6606 44
imp 6607 44
imp 6343 6608
imp 6609 44
* 1562 109
+ 2690 6611
+ 2956 6612
+ 2414 704
+ 6613 6614
+ 6615 0
* 213 109
+ 2965 6617
+ 2961 6618
* 109 216
* 216 109
+ 6620 6621
+ 6619 6622
+ 6623 1
= 6616 6624
imp 6625 817
imp 6610 6626
all 6627
all 6628
all 6629
all 6630
all 6631
all 6632
all 6633
all 6634
all 6635
all 6636
all 6637
all 6638
all 6639
all 6640
all 6641
all 6642
all 6643
+ 1962 0
= 6645 6337
imp 6646 112
imp 6647 44
imp 6648 44
+ 123 5215
+ 132 5521
= 6650 6651
+ 137 4621
+ 141 4918
= 6653 6654
imp 6655 44
imp 6652 6656
imp 6657 44
imp 6658 44
all 6659
imp 6660 44
imp 6661 44
all 6662
imp 6663 44
imp 6664 44
all 6665
imp 6666 44
imp 6667 44
all 6668
imp 6669 44
imp 6670 44
imp 4304 197
imp 6672 44
imp 6673 44
all 6674
imp 6675 44
imp 6676 44
all 6677
imp 6678 44
imp 6679 44
all 6680
imp 6681 44
imp 6682 44
all 6683
imp 6684 44
v n54
* 212 6686
+ 6687 6391
+ 6688 6149
* 62 5521
+ 6690 6394
+ 6691 6153
+ 6689 6692
+ 6693 0
* 215 6686
+ 6695 6383
+ 6696 6139
* 17 5521
+ 6698 6386
+ 6699 6143
+ 6697 6700
+ 6701 117
= 6694 6702
* 222 6686
+ 6704 6410
+ 6122 6705
+ 6706 6149
* 5 5521
+ 6708 6414
+ 6125 6709
+ 6710 6153
+ 6707 6711
+ 6712 0
* 219 6686
+ 6714 6400
+ 6130 6715
+ 6716 6139
* 1 5521
+ 6718 6404
+ 6133 6719
+ 6720 6143
+ 6717 6721
+ 6722 0
= 6713 6723
imp 6724 44
imp 6703 6725
imp 6726 44
imp 6727 44
all 6728
imp 6729 44
imp 6730 44
all 6731
imp 6732 44
imp 6733 44
all 6734
imp 6735 44
imp 6736 44
all 6737
imp 6738 44
imp 6739 44
all 6740
imp 6741 44
imp 6742 44
all 6743
imp 6744 44
imp 6745 44
all 6746
imp 6747 44
imp 6748 44
all 6749
imp 6750 44
* 5521 5521
+ 6752 6448
+ 6753 6192
+ 6754 17
* 5215 5521
* 5521 5215
+ 6756 6757
+ 6758 6187
+ 6759 62
= 6755 6760
* 5521 4918
+ 6762 6458
* 4918 5521
+ 6764 6460
+ 6763 6765
+ 6766 6192
+ 6767 1
* 5521 4621
+ 6453 6769
* 4621 5521
+ 6771 6452
+ 6770 6772
+ 6773 6187
+ 6774 5
= 6768 6775
imp 6776 44
imp 6761 6777
imp 6778 44
+ 6692 407
+ 6700 409
= 6780 6781
+ 6711 412
+ 6721 414
= 6783 6784
imp 6785 44
imp 6782 6786
imp 6787 44
imp 6788 44
imp 6779 6789
imp 6790 44
imp 6791 44
all 6792
imp 6793 44
imp 6794 44
all 6795
imp 6796 44
imp 6797 44
all 6798
imp 6799 44
imp 6800 44
all 6801
imp 6802 44
+ 5527 481
+ 5535 490
= 6804 6805
+ 5546 501
+ 5556 511
= 6807 6808
imp 6809 44
imp 6806 6810
imp 6811 44
imp 6812 44
imp 5649 6813
imp 6814 44
imp 6815 44
all 6816
imp 6817 44
imp 6818 44
all 6819
imp 6820 44
imp 6821 44
all 6822
imp 6823 44
imp 6824 44
all 6825
imp 6826 44
+ 4426 537
+ 6828 17
+ 4431 545
+ 6830 62
= 6829 6831
* 3144 194
+ 6833 6540
* 194 3144
+ 6835 6542
+ 6834 6836
+ 6837 537
+ 6838 1
* 2854 194
* 3144 192
+ 6840 6841
* 192 3144
* 194 2854
+ 6843 6844
+ 6842 6845
+ 6846 545
+ 6847 5
= 6839 6848
imp 6849 44
imp 6832 6850
imp 6851 44
+ 4329 576
+ 6853 212
+ 4337 584
+ 6855 586
= 6854 6856
+ 591 4347
+ 6858 576
+ 6859 222
+ 600 4357
+ 6861 584
+ 6862 215
= 6860 6863
imp 6864 44
imp 6857 6865
imp 6866 44
imp 6867 44
imp 6852 6868
imp 6869 44
imp 6870 44
all 6871
imp 6872 44
imp 6873 44
all 6874
imp 6875 44
imp 6876 44
all 6877
imp 6878 44
imp 6879 44
all 6880
imp 6881 44
imp 6882 669
imp 6883 44
imp 6884 44
imp 6827 6885
imp 6886 44
imp 6887 44
imp 6803 6888
imp 6889 44
imp 6890 44
imp 367 6891
imp 6892 44
imp 6893 44
imp 6751 6894
imp 6895 44
imp 6896 44
imp 6685 6897
imp 6898 44
imp 6899 44
imp 5520 6900
imp 6901 44
imp 6902 44
imp 6671 6903
imp 6904 44
imp 6905 44
imp 6649 6906
imp 6907 44
* 1562 107
* 1962 109
+ 6909 6910
+ 3246 6911
+ 6912 705
+ 6913 0
* 1962 107
+ 6915 6611
+ 3251 6916
+ 6917 717
+ 6918 1
= 6914 6919
imp 6920 817
imp 6908 6921
all 6922
all 6923
all 6924
all 6925
all 6926
all 6927
all 6928
all 6929
all 6930
all 6931
all 6932
all 6933
all 6934
all 6935
all 6936
all 6937
all 6938
all 6939
+ 2313 0
= 6941 105
imp 6942 112
imp 6943 44
imp 6944 44
+ 123 5521
+ 132 5820
= 6946 6947
+ 137 4918
+ 141 5215
= 6949 6950
imp 6951 44
imp 6948 6952
imp 6953 44
imp 6954 44
all 6955
imp 6956 44
imp 6957 44
all 6958
imp 6959 44
imp 6960 44
all 6961
imp 6962 44
imp 6963 44
all 6964
imp 6965 44
imp 6966 44
= 188 4600
imp 6968 197
imp 6969 44
imp 6970 44
all 6971
imp 6972 44
imp 6973 44
all 6974
imp 6975 44
imp 6976 44
all 6977
imp 6978 44
imp 6979 44
all 6980
imp 6981 44
v n55
* 212 6983
+ 6984 6695
+ 6985 6411
* 62 5820
+ 6987 6698
+ 6988 6415
+ 6986 6989
+ 6990 0
* 215 6983
+ 6992 6687
+ 6993 6401
* 17 5820
+ 6995 6690
+ 6996 6405
+ 6994 6997
+ 6998 117
= 6991 6999
* 222 6983
+ 7001 6714
+ 6384 7002
+ 7003 6411
* 5 5820
+ 7005 6718
+ 6387 7006
+ 7007 6415
+ 7004 7008
+ 7009 0
* 219 6983
+ 7011 6704
+ 6392 7012
+ 7013 6401
* 1 5820
+ 7015 6708
+ 6395 7016
+ 7017 6405
+ 7014 7018
+ 7019 0
= 7010 7020
imp 7021 44
imp 7000 7022
imp 7023 44
imp 7024 44
all 7025
imp 7026 44
imp 7027 44
all 7028
imp 7029 44
imp 7030 44
all 7031
imp 7032 44
imp 7033 44
all 7034
imp 7035 44
imp 7036 44
all 7037
imp 7038 44
imp 7039 44
all 7040
imp 7041 44
imp 7042 44
all 7043
imp 7044 44
imp 7045 44
all 7046
imp 7047 44
* 5820 5820
+ 7049 6752
+ 7050 6454
+ 7051 17
* 5521 5820
* 5820 5521
+ 7053 7054
+ 7055 6449
+ 7056 62
= 7052 7057
* 5820 5215
+ 7059 6762
* 5215 5820
+ 7061 6764
+ 7060 7062
+ 7063 6454
+ 7064 1
* 5820 4918
+ 6757 7066
* 4918 5820
+ 7068 6756
+ 7067 7069
+ 7070 6449
+ 7071 5
= 7065 7072
imp 7073 44
imp 7058 7074
imp 7075 44
+ 6989 407
+ 6997 409
= 7077 7078
+ 7008 412
+ 7018 414
= 7080 7081
imp 7082 44
imp 7079 7083
imp 7084 44
imp 7085 44
imp 7076 7086
imp 7087 44
imp 7088 44
all 7089
imp 7090 44
imp 7091 44
all 7092
imp 7093 44
imp 7094 44
all 7095
imp 7096 44
imp 7097 44
all 7098
imp 7099 44
+ 5826 481
+ 5834 490
= 7101 7102
+ 5845 501
+ 5855 511
= 7104 7105
imp 7106 44
imp 7103 7107
imp 7108 44
imp 7109 44
imp 5948 7110
imp 7111 44
imp 7112 44
all 7113
imp 7114 44
imp 7115 44
all 7116
imp 7117 44
imp 7118 44
all 7119
imp 7120 44
imp 7121 44
all 7122
imp 7123 44
+ 4722 533
+ 7125 537
+ 7126 17
* 187 3435
* 3435 187
+ 7128 7129
+ 7130 545
+ 7131 62
= 7127 7132
* 3435 194
+ 7134 550
* 194 3435
+ 7136 553
+ 7135 7137
+ 7138 537
+ 7139 1
* 3435 192
+ 558 7141
* 192 3435
+ 7143 562
+ 7142 7144
+ 7145 545
+ 7146 5
= 7140 7147
imp 7148 44
imp 7133 7149
imp 7150 44
+ 4625 572
+ 7152 576
+ 7153 212
+ 4633 580
+ 7155 584
+ 7156 586
= 7154 7157
+ 4643 593
+ 591 7159
+ 7160 576
+ 7161 222
+ 4653 602
+ 600 7163
+ 7164 584
+ 7165 215
= 7162 7166
imp 7167 44
imp 7158 7168
imp 7169 44
imp 7170 44
imp 7151 7171
imp 7172 44
imp 7173 44
all 7174
imp 7175 44
imp 7176 44
all 7177
imp 7178 44
imp 7179 44
all 7180
imp 7181 44
imp 7182 44
all 7183
imp 7184 44
imp 7185 669
imp 7186 44
imp 7187 44
imp 7124 7188
imp 7189 44
imp 7190 44
imp 7100 7191
imp 7192 44
imp 7193 44
imp 367 7194
imp 7195 44
imp 7196 44
imp 7048 7197
imp 7198 44
imp 7199 44
imp 6982 7200
imp 7201 44
imp 7202 44
imp 5819 7203
imp 7204 44
imp 7205 44
imp 6967 7206
imp 7207 44
imp 7208 44
imp 6945 7209
imp 7210 44
+ 3536 697
* 2313 109
+ 699 7213
+ 7212 7214
+ 7215 705
+ 7216 0
* 104 2313
* 2313 104
+ 7218 7219
* 2313 107
+ 7221 712
+ 7220 7222
+ 7223 717
+ 7224 1
= 7217 7225
imp 7226 817
imp 7211 7227
all 7228
all 7229
all 7230
all 7231
all 7232
all 7233
all 7234
all 7235
all 7236
all 7237
all 7238
all 7239
all 7240
all 7241
all 7242
all 7243
all 7244
all 7245
all 7246
+ 123 5820
+ 132 6120
= 7248 7249
+ 137 5215
+ 141 5521
= 7251 7252
imp 7253 44
imp 7250 7254
imp 7255 44
imp 7256 44
all 7257
imp 7258 44
imp 7259 44
all 7260
imp 7261 44
imp 7262 44
all 7263
imp 7264 44
imp 7265 44
all 7266
imp 7267 44
imp 7268 44
v n56
* 212 7270
+ 7271 6992
+ 7272 6715
* 62 6120
+ 7274 6995
+ 7275 6719
+ 7273 7276
+ 7277 0
* 215 7270
+ 7279 6984
+ 7280 6705
* 17 6120
+ 7282 6987
+ 7283 6709
+ 7281 7284
+ 7285 117
= 7278 7286
* 222 7270
+ 7288 7011
+ 6688 7289
+ 7290 6715
* 5 6120
+ 7292 7015
+ 6691 7293
+ 7294 6719
+ 7291 7295
+ 7296 0
* 219 7270
+ 7298 7001
+ 6696 7299
+ 7300 6705
* 1 6120
+ 7302 7005
+ 6699 7303
+ 7304 6709
+ 7301 7305
+ 7306 0
= 7297 7307
imp 7308 44
imp 7287 7309
imp 7310 44
imp 7311 44
all 7312
imp 7313 44
imp 7314 44
all 7315
imp 7316 44
imp 7317 44
all 7318
imp 7319 44
imp 7320 44
all 7321
imp 7322 44
imp 7323 44
all 7324
imp 7325 44
imp 7326 44
all 7327
imp 7328 44
imp 7329 44
all 7330
imp 7331 44
imp 7332 44
all 7333
imp 7334 44
* 6120 6120
+ 7336 7049
+ 7337 6758
+ 7338 17
* 5820 6120
* 6120 5820
+ 7340 7341
+ 7342 6753
+ 7343 62
= 7339 7344
* 6120 5521
+ 7346 7059
* 5521 6120
+ 7348 7061
+ 7347 7349
+ 7350 6758
+ 7351 1
* 6120 5215
+ 7054 7353
* 5215 6120
+ 7355 7053
+ 7354 7356
+ 7357 6753
+ 7358 5
= 7352 7359
imp 7360 44
imp 7345 7361
imp 7362 44
+ 7276 407
+ 7284 409
= 7364 7365
+ 7295 412
+ 7305 414
= 7367 7368
imp 7369 44
imp 7366 7370
imp 7371 44
imp 7372 44
imp 7363 7373
imp 7374 44
imp 7375 44
all 7376
imp 7377 44
imp 7378 44
all 7379
imp 7380 44
imp 7381 44
all 7382
imp 7383 44
imp 7384 44
all 7385
imp 7386 44
+ 6126 481
+ 6134 490
= 7388 7389
+ 6145 501
+ 6155 511
= 7391 7392
imp 7393 44
imp 7390 7394
imp 7395 44
imp 7396 44
imp 6213 7397
imp 7398 44
imp 7399 44
all 7400
imp 7401 44
imp 7402 44
all 7403
imp 7404 44
imp 7405 44
all 7406
imp 7407 44
imp 7408 44
all 7409
imp 7410 44
imp 7411 672
imp 7412 44
imp 7413 44
imp 7387 7414
imp 7415 44
imp 7416 44
imp 367 7417
imp 7418 44
imp 7419 44
imp 7335 7420
imp 7421 44
imp 7422 44
imp 211 7423
imp 7424 44
imp 7425 44
imp 6119 7426
imp 7427 44
imp 7428 44
imp 7269 7429
imp 7430 44
imp 7431 44
imp 115 7432
imp 7433 44
imp 7434 818
all 7435
all 7436
all 7437
all 7438
all 7439
all 7440
all 7441
all 7442
all 7443
all 7444
all 7445
all 7446
all 7447
all 7448
all 7449
all 7450
all 7451
all 7452
all 7453
all 7454
+ 123 6120
+ 132 6382
= 7456 7457
+ 137 5521
+ 141 5820
= 7459 7460
imp 7461 44
imp 7458 7462
imp 7463 44
imp 7464 44
all 7465
imp 7466 44
imp 7467 44
all 7468
imp 7469 44
imp 7470 44
all 7471
imp 7472 44
imp 7473 44
all 7474
imp 7475 44
imp 7476 44
= 167 6348
imp 7478 44
imp 6346 7479
imp 7480 44
imp 7481 44
all 7482
imp 7483 44
imp 7484 44
all 7485
imp 7486 44
imp 7487 44
all 7488
imp 7489 44
imp 7490 44
all 7491
imp 7492 44
imp 7493 44
v n57
* 212 7495
+ 7496 7279
+ 7497 7012
* 62 6382
+ 7499 7282
+ 7015 231
+ 7500 7501
+ 7498 7502
+ 7503 0
* 215 7495
+ 7505 7271
+ 7506 7002
* 17 6382
+ 7508 7274
+ 7005 247
+ 7509 7510
+ 7507 7511
+ 7512 117
= 7504 7513
* 222 7495
+ 7515 7298
+ 6985 7516
+ 7517 7012
+ 6987 262
* 5 6382
+ 7520 7302
+ 7519 7521
+ 7522 7501
+ 7518 7523
+ 7524 0
* 219 7495
+ 7526 7288
+ 6993 7527
+ 7528 7002
+ 6995 280
* 1 6382
+ 7531 7292
+ 7530 7532
+ 7533 7510
+ 7529 7534
+ 7535 0
= 7525 7536
imp 7537 44
imp 7514 7538
imp 7539 44
imp 7540 44
all 7541
imp 7542 44
imp 7543 44
all 7544
imp 7545 44
imp 7546 44
all 7547
imp 7548 44
imp 7549 44
all 7550
imp 7551 44
imp 7552 44
all 7553
imp 7554 44
imp 7555 44
all 7556
imp 7557 44
imp 7558 44
all 7559
imp 7560 44
imp 7561 44
all 7562
imp 7563 44
* 6382 6382
+ 7565 7336
+ 7566 7055
+ 7567 17
* 6120 6382
* 6382 6120
+ 7569 7570
+ 7571 7050
+ 7572 62
= 7568 7573
* 6382 5820
+ 7575 7346
* 5820 6382
+ 7577 7348
+ 7576 7578
+ 7579 7055
+ 7580 1
* 6382 5521
+ 7341 7582
* 5521 6382
+ 7584 7340
+ 7583 7585
+ 7586 7050
+ 7587 5
= 7581 7588
imp 7589 44
imp 7574 7590
imp 7591 44
+ 7500 7016
+ 7593 407
+ 7509 7006
+ 7595 409
= 7594 7596
+ 6988 7521
+ 7598 7016
+ 7599 412
+ 6996 7532
+ 7601 7006
+ 7602 414
= 7600 7603
imp 7604 44
imp 7597 7605
imp 7606 44
imp 7607 44
imp 7592 7608
imp 7609 44
imp 7610 44
all 7611
imp 7612 44
imp 7613 44
all 7614
imp 7615 44
imp 7616 44
all 7617
imp 7618 44
imp 7619 44
all 7620
imp 7621 44
* 166 4621
* 4621 166
+ 7623 7624
+ 6449 7625
+ 7626 17
+ 5921 447
+ 6454 7628
+ 7629 62
= 7627 7630
* 4918 166
+ 6458 7632
* 166 4918
+ 6460 7634
+ 7633 7635
+ 7636 7625
+ 7637 1
* 5215 166
+ 6191 7639
* 166 5215
+ 7641 6190
+ 7640 7642
+ 7643 7628
+ 7644 5
= 7638 7645
imp 7646 44
imp 7631 7647
imp 7648 44
+ 5852 478
+ 6387 7650
+ 7651 481
+ 5842 487
+ 6395 7653
+ 7654 490
= 7652 7655
+ 5824 494
+ 7657 6405
+ 7658 7650
+ 7659 501
+ 5832 504
+ 7661 6415
+ 7662 7653
+ 7663 511
= 7660 7664
imp 7665 44
imp 7656 7666
imp 7667 44
imp 7668 44
imp 7649 7669
imp 7670 44
imp 7671 44
all 7672
imp 7673 44
imp 7674 44
all 7675
imp 7676 44
imp 7677 44
all 7678
imp 7679 44
imp 7680 44
all 7681
imp 7682 44
imp 7683 672
imp 7684 44
imp 7685 44
imp 7622 7686
imp 7687 44
imp 7688 44
imp 367 7689
imp 7690 44
imp 7691 44
imp 7564 7692
imp 7693 44
imp 7694 44
imp 211 7695
imp 7696 44
imp 7697 44
imp 7494 7698
imp 7699 44
imp 7700 44
imp 7477 7701
imp 7702 44
imp 7703 44
imp 115 7704
imp 7705 44
imp 7706 818
all 7707
all 7708
all 7709
all 7710
all 7711
all 7712
all 7713
all 7714
all 7715
all 7716
all 7717
all 7718
all 7719
all 7720
all 7721
all 7722
all 7723
all 7724
all 7725
all 7726
all 7727
+ 123 6382
+ 132 6686
= 7729 7730
+ 137 5820
+ 141 6120
= 7732 7733
imp 7734 44
imp 7731 7735
imp 7736 44
imp 7737 44
all 7738
imp 7739 44
imp 7740 44
all 7741
imp 7742 44
imp 7743 44
all 7744
imp 7745 44
imp 7746 44
all 7747
imp 7748 44
imp 7749 44
imp 6652 171
imp 7751 44
imp 7752 44
all 7753
imp 7754 44
imp 7755 44
all 7756
imp 7757 44
imp 7758 44
all 7759
imp 7760 44
imp 7761 44
all 7762
imp 7763 44
imp 7764 44
* 212 1395
+ 7766 7505
+ 7767 7299
* 62 6686
+ 7769 7508
+ 7770 232
+ 7768 7771
+ 7772 0
* 215 1395
+ 7774 7496
+ 7775 7289
* 17 6686
+ 7777 7499
+ 7778 248
+ 7776 7779
+ 7780 117
= 7773 7781
* 222 1395
+ 7783 7526
+ 7272 7784
+ 7785 7299
* 5 6686
+ 7787 7531
+ 263 7788
+ 7789 232
+ 7786 7790
+ 7791 0
* 219 1395
+ 7793 7515
+ 7280 7794
+ 7795 7289
* 1 6686
+ 7797 7520
+ 281 7798
+ 7799 248
+ 7796 7800
+ 7801 0
= 7792 7802
imp 7803 44
imp 7782 7804
imp 7805 44
imp 7806 44
all 7807
imp 7808 44
imp 7809 44
all 7810
imp 7811 44
imp 7812 44
all 7813
imp 7814 44
imp 7815 44
all 7816
imp 7817 44
imp 7818 44
all 7819
imp 7820 44
imp 7821 44
all 7822
imp 7823 44
imp 7824 44
all 7825
imp 7826 44
imp 7827 44
all 7828
imp 7829 44
* 6686 6686
+ 7831 7565
+ 7832 7342
+ 7833 17
* 6382 6686
* 6686 6382
+ 7835 7836
+ 7837 7337
+ 7838 62
= 7834 7839
* 6686 6120
+ 7841 7575
* 6120 6686
+ 7843 7577
+ 7842 7844
+ 7845 7342
+ 7846 1
* 6686 5820
+ 7570 7848
* 5820 6686
+ 7850 7569
+ 7849 7851
+ 7852 7337
+ 7853 5
= 7847 7854
imp 7855 44
imp 7840 7856
imp 7857 44
+ 7770 7303
+ 7859 407
+ 7778 7293
+ 7861 409
= 7860 7862
+ 7275 7788
+ 7864 7303
+ 7865 412
+ 7283 7798
+ 7867 7293
+ 7868 414
= 7866 7869
imp 7870 44
imp 7863 7871
imp 7872 44
imp 7873 44
imp 7858 7874
imp 7875 44
imp 7876 44
all 7877
imp 7878 44
imp 7879 44
all 7880
imp 7881 44
imp 7882 44
all 7883
imp 7884 44
imp 7885 44
all 7886
imp 7887 44
+ 6753 440
+ 7889 17
+ 6758 448
+ 7891 62
= 7890 7892
* 5521 168
+ 7894 7639
* 168 5521
+ 7896 7641
+ 7895 7897
+ 7898 440
+ 7899 1
* 5215 168
* 5521 166
+ 7901 7902
* 166 5521
* 168 5215
+ 7904 7905
+ 7903 7906
+ 7907 448
+ 7908 5
= 7900 7909
imp 7910 44
imp 7893 7911
imp 7912 44
+ 6691 479
+ 7914 481
+ 6699 488
+ 7916 490
= 7915 7917
+ 495 6709
+ 7919 479
+ 7920 501
+ 505 6719
+ 7922 488
+ 7923 511
= 7921 7924
imp 7925 44
imp 7918 7926
imp 7927 44
imp 7928 44
imp 7913 7929
imp 7930 44
imp 7931 44
all 7932
imp 7933 44
imp 7934 44
all 7935
imp 7936 44
imp 7937 44
all 7938
imp 7939 44
imp 7940 44
all 7941
imp 7942 44
imp 7943 672
imp 7944 44
imp 7945 44
imp 7888 7946
imp 7947 44
imp 7948 44
imp 367 7949
imp 7950 44
imp 7951 44
imp 7830 7952
imp 7953 44
imp 7954 44
imp 211 7955
imp 7956 44
imp 7957 44
imp 7765 7958
imp 7959 44
imp 7960 44
imp 7750 7961
imp 7962 44
imp 7963 44
imp 115 7964
imp 7965 44
imp 7966 818
all 7967
all 7968
all 7969
all 7970
all 7971
all 7972
all 7973
all 7974
all 7975
all 7976
all 7977
all 7978
all 7979
all 7980
all 7981
all 7982
all 7983
all 7984
all 7985
all 7986
all 7987
all 7988
+ 123 6686
+ 132 6983
= 7990 7991
+ 137 6120
+ 141 6382
= 7993 7994
imp 7995 44
imp 7992 7996
imp 7997 44
imp 7998 44
all 7999
imp 8000 44
imp 8001 44
all 8002
imp 8003 44
imp 8004 44
all 8005
imp 8006 44
imp 8007 44
all 8008
imp 8009 44
imp 8010 44
= 162 6947
imp 8012 171
imp 8013 44
imp 8014 44
all 8015
imp 8016 44
imp 8017 44
all 8018
imp 8019 44
imp 8020 44
all 8021
imp 8022 44
imp 8023 44
all 8024
imp 8025 44
imp 8026 44
v n59
* 212 8028
+ 8029 7774
+ 8030 7527
* 62 6983
+ 8032 228
+ 8033 232
+ 8031 8034
+ 8035 0
* 215 8028
+ 8037 7766
+ 8038 7516
* 17 6983
+ 8040 244
+ 8041 248
+ 8039 8042
+ 8043 117
= 8036 8044
* 222 8028
+ 8046 7793
+ 7497 8047
+ 8048 7527
* 5 6983
+ 8050 265
+ 263 8051
+ 8052 232
+ 8049 8053
+ 8054 0
* 219 8028
+ 8056 7783
+ 7506 8057
+ 8058 7516
* 1 6983
+ 8060 283
+ 281 8061
+ 8062 248
+ 8059 8063
+ 8064 0
= 8055 8065
imp 8066 44
imp 8045 8067
imp 8068 44
imp 8069 44
all 8070
imp 8071 44
imp 8072 44
all 8073
imp 8074 44
imp 8075 44
all 8076
imp 8077 44
imp 8078 44
all 8079
imp 8080 44
imp 8081 44
all 8082
imp 8083 44
imp 8084 44
all 8085
imp 8086 44
imp 8087 44
all 8088
imp 8089 44
imp 8090 44
all 8091
imp 8092 44
* 6983 6983
+ 8094 7831
+ 8095 7571
+ 8096 17
* 6686 6983
* 6983 6686
+ 8098 8099
+ 8100 7566
+ 8101 62
= 8097 8102
* 6983 6382
+ 8104 7841
* 6382 6983
+ 8106 7843
+ 8105 8107
+ 8108 7571
+ 8109 1
* 6983 6120
+ 7836 8111
* 6120 6983
+ 8113 7835
+ 8112 8114
+ 8115 7566
+ 8116 5
= 8110 8117
imp 8118 44
imp 8103 8119
imp 8120 44
+ 8032 7777
+ 8122 7532
+ 8123 407
+ 8040 7769
+ 8125 7521
+ 8126 409
= 8124 8127
+ 8050 7797
+ 7500 8129
+ 8130 7532
+ 8131 412
+ 8060 7787
+ 7509 8133
+ 8134 7521
+ 8135 414
= 8132 8136
imp 8137 44
imp 8128 8138
imp 8139 44
imp 8140 44
imp 8121 8141
imp 8142 44
imp 8143 44
all 8144
imp 8145 44
imp 8146 44
all 8147
imp 8148 44
imp 8149 44
all 8150
imp 8151 44
imp 8152 44
all 8153
imp 8154 44
+ 7049 436
+ 8156 440
+ 8157 17
* 161 5820
* 5820 161
+ 8159 8160
+ 8161 448
+ 8162 62
= 8158 8163
* 5820 168
+ 8165 453
* 168 5820
+ 8167 456
+ 8166 8168
+ 8169 440
+ 8170 1
* 5820 166
+ 461 8172
* 166 5820
+ 8174 465
+ 8173 8175
+ 8176 448
+ 8177 5
= 8171 8178
imp 8179 44
imp 8164 8180
imp 8181 44
+ 6987 475
+ 8183 479
+ 8184 481
+ 6995 484
+ 8186 488
+ 8187 490
= 8185 8188
+ 7005 497
+ 495 8190
+ 8191 479
+ 8192 501
+ 7015 507
+ 505 8194
+ 8195 488
+ 8196 511
= 8193 8197
imp 8198 44
imp 8189 8199
imp 8200 44
imp 8201 44
imp 8182 8202
imp 8203 44
imp 8204 44
all 8205
imp 8206 44
imp 8207 44
all 8208
imp 8209 44
imp 8210 44
all 8211
imp 8212 44
imp 8213 44
all 8214
imp 8215 44
imp 8216 672
imp 8217 44
imp 8218 44
imp 8155 8219
imp 8220 44
imp 8221 44
imp 367 8222
imp 8223 44
imp 8224 44
imp 8093 8225
imp 8226 44
imp 8227 44
imp 211 8228
imp 8229 44
imp 8230 44
imp 8027 8231
imp 8232 44
imp 8233 44
imp 8011 8234
imp 8235 44
imp 8236 44
imp 115 8237
imp 8238 44
imp 8239 818
all 8240
all 8241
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
+ 123 6983
+ 132 7270
= 8264 8265
+ 137 6382
+ 141 6686
= 8267 8268
imp 8269 44
imp 8266 8270
imp 8271 44
imp 8272 44
all 8273
imp 8274 44
imp 8275 44
all 8276
imp 8277 44
imp 8278 44
all 8279
imp 8280 44
imp 8281 44
all 8282
imp 8283 44
imp 8284 44
v n60
* 212 8286
+ 8287 8037
+ 8288 7794
+ 8289 233
+ 8290 0
* 215 8286
+ 8292 8029
+ 8293 7784
+ 8294 249
+ 8295 117
= 8291 8296
* 222 8286
+ 8298 8056
+ 7767 8299
+ 8300 7794
+ 8301 268
+ 8302 0
* 219 8286
+ 8304 8046
+ 7775 8305
+ 8306 7784
+ 8307 286
+ 8308 0
= 8303 8309
imp 8310 44
imp 8297 8311
imp 8312 44
imp 8313 44
all 8314
imp 8315 44
imp 8316 44
all 8317
imp 8318 44
imp 8319 44
all 8320
imp 8321 44
imp 8322 44
all 8323
imp 8324 44
imp 8325 44
all 8326
imp 8327 44
imp 8328 44
all 8329
imp 8330 44
imp 8331 44
all 8332
imp 8333 44
imp 8334 44
all 8335
imp 8336 44
* 7270 7270
+ 8338 8094
+ 8339 7837
+ 8340 17
* 6983 7270
* 7270 6983
+ 8342 8343
+ 8344 7832
+ 8345 62
= 8341 8346
* 7270 6686
+ 8348 8104
* 6686 7270
+ 8350 8106
+ 8349 8351
+ 8352 7837
+ 8353 1
* 7270 6382
+ 8099 8355
* 6382 7270
+ 8357 8098
+ 8356 8358
+ 8359 7832
+ 8360 5
= 8354 8361
imp 8362 44
imp 8347 8363
imp 8364 44
* 62 7270
+ 8366 8040
+ 8367 7798
+ 8368 407
* 17 7270
+ 8370 8032
+ 8371 7788
+ 8372 409
= 8369 8373
* 5 7270
+ 8375 8060
+ 7770 8376
+ 8377 7798
+ 8378 412
* 1 7270
+ 8380 8050
+ 7778 8381
+ 8382 7788
+ 8383 414
= 8379 8384
imp 8385 44
imp 8374 8386
imp 8387 44
imp 8388 44
imp 8365 8389
imp 8390 44
imp 8391 44
all 8392
imp 8393 44
imp 8394 44
all 8395
imp 8396 44
imp 8397 44
all 8398
imp 8399 44
imp 8400 44
all 8401
imp 8402 44
imp 8403 675
imp 8404 44
imp 8405 44
imp 367 8406
imp 8407 44
imp 8408 44
imp 8337 8409
imp 8410 44
imp 8411 44
imp 211 8412
imp 8413 44
imp 8414 44
imp 186 8415
imp 8416 44
imp 8417 44
imp 8285 8418
imp 8419 44
imp 8420 44
imp 115 8421
imp 8422 44
imp 8423 818
all 8424
all 8425
all 8426
all 8427
all 8428
all 8429
all 8430
all 8431
all 8432
all 8433
all 8434
all 8435
all 8436
all 8437
all 8438
all 8439
all 8440
all 8441
all 8442
all 8443
all 8444
all 8445
all 8446
all 8447
+ 123 7270
+ 132 7495
= 8449 8450
+ 141 6983
= 139 8452
imp 8453 44
imp 8451 8454
imp 8455 44
imp 8456 44
all 8457
imp 8458 44
imp 8459 44
all 8460
imp 8461 44
imp 8462 44
all 8463
imp 8464 44
imp 8465 44
all 8466
imp 8467 44
imp 8468 44
v n61
* 212 8470
+ 8471 8292
+ 8056 224
+ 8472 8473
+ 8474 233
+ 8475 0
* 215 8470
+ 8477 8287
+ 8046 240
+ 8478 8479
+ 8480 249
+ 8481 117
= 8476 8482
+ 8029 254
* 222 8470
+ 8485 8304
+ 8484 8486
+ 8487 8473
+ 8488 268
+ 8489 0
+ 8037 272
* 219 8470
+ 8492 8298
+ 8491 8493
+ 8494 8479
+ 8495 286
+ 8496 0
= 8490 8497
imp 8498 44
imp 8483 8499
imp 8500 44
imp 8501 44
all 8502
imp 8503 44
imp 8504 44
all 8505
imp 8506 44
imp 8507 44
all 8508
imp 8509 44
imp 8510 44
all 8511
imp 8512 44
imp 8513 44
all 8514
imp 8515 44
imp 8516 44
all 8517
imp 8518 44
imp 8519 44
all 8520
imp 8521 44
imp 8522 44
all 8523
imp 8524 44
* 7495 7495
+ 8526 8338
* 138 6983
* 6983 138
+ 8528 8529
+ 8527 8530
+ 8531 17
* 7270 7495
* 7495 7270
+ 8533 8534
+ 8094 380
+ 8535 8536
+ 8537 62
= 8532 8538
* 7495 6983
* 7270 138
+ 8540 8541
* 6983 7495
* 138 7270
+ 8543 8544
+ 8542 8545
+ 8546 8530
+ 8547 1
* 7495 138
+ 8343 8549
* 138 7495
+ 8551 8342
+ 8550 8552
+ 8553 8536
+ 8554 5
= 8548 8555
imp 8556 44
imp 8539 8557
imp 8558 44
* 62 7495
+ 8560 8370
+ 8060 231
+ 8561 8562
+ 8563 407
* 17 7495
+ 8565 8366
+ 8050 247
+ 8566 8567
+ 8568 409
= 8564 8569
+ 8032 262
* 5 7495
+ 8572 8380
+ 8571 8573
+ 8574 8562
+ 8575 412
+ 8040 280
* 1 7495
+ 8578 8375
+ 8577 8579
+ 8580 8567
+ 8581 414
= 8576 8582
imp 8583 44
imp 8570 8584
imp 8585 44
imp 8586 44
imp 8559 8587
imp 8588 44
imp 8589 44
all 8590
imp 8591 44
imp 8592 44
all 8593
imp 8594 44
imp 8595 44
all 8596
imp 8597 44
imp 8598 44
all 8599
imp 8600 44
imp 8601 675
imp 8602 44
imp 8603 44
imp 367 8604
imp 8605 44
imp 8606 44
imp 8525 8607
imp 8608 44
imp 8609 44
imp 211 8610
imp 8611 44
imp 8612 44
imp 186 8613
imp 8614 44
imp 8615 44
imp 8469 8616
imp 8617 44
imp 8618 44
imp 115 8619
imp 8620 44
imp 8621 818
all 8622
all 8623
all 8624
all 8625
all 8626
all 8627
all 8628
all 8629
all 8630
all 8631
all 8632
all 8633
all 8634
all 8635
all 8636
all 8637
all 8638
all 8639
all 8640
all 8641
all 8642
all 8643
all 8644
all 8645
all 8646
+ 123 7495
+ 132 1395
= 8648 8649
imp 8650 145
imp 8651 44
imp 8652 44
all 8653
imp 8654 44
imp 8655 44
all 8656
imp 8657 44
imp 8658 44
all 8659
imp 8660 44
imp 8661 44
all 8662
imp 8663 44
imp 8664 44
v n62
* 212 8666
+ 8667 8477
+ 8668 225
+ 8669 233
+ 8670 0
* 215 8666
+ 8672 8471
+ 8673 241
+ 8674 249
+ 8675 117
= 8671 8676
* 222 8666
+ 8678 8492
+ 255 8679
+ 8680 225
+ 8681 268
+ 8682 0
* 219 8666
+ 8684 8485
+ 273 8685
+ 8686 241
+ 8687 286
+ 8688 0
= 8683 8689
imp 8690 44
imp 8677 8691
imp 8692 44
imp 8693 44
all 8694
imp 8695 44
imp 8696 44
all 8697
imp 8698 44
imp 8699 44
all 8700
imp 8701 44
imp 8702 44
all 8703
imp 8704 44
imp 8705 44
all 8706
imp 8707 44
imp 8708 44
all 8709
imp 8710 44
imp 8711 44
all 8712
imp 8713 44
imp 8714 44
all 8715
imp 8716 44
* 1395 1395
+ 8718 8526
+ 8719 373
+ 8720 17
* 7495 1395
* 1395 7495
+ 8722 8723
+ 8724 381
+ 8725 62
= 8721 8726
* 1395 142
+ 8728 8549
* 142 1395
+ 8730 8551
+ 8729 8731
+ 8732 373
+ 8733 1
* 7495 142
* 1395 138
+ 8735 8736
* 138 1395
* 142 7495
+ 8738 8739
+ 8737 8740
+ 8741 381
+ 8742 5
= 8734 8743
imp 8744 44
imp 8727 8745
imp 8746 44
* 62 1395
+ 8748 8565
+ 8749 232
+ 8750 407
* 17 1395
+ 8752 8560
+ 8753 248
+ 8754 409
= 8751 8755
* 5 1395
+ 8757 8578
+ 263 8758
+ 8759 232
+ 8760 412
* 1 1395
+ 8762 8572
+ 281 8763
+ 8764 248
+ 8765 414
= 8761 8766
imp 8767 44
imp 8756 8768
imp 8769 44
imp 8770 44
imp 8747 8771
imp 8772 44
imp 8773 44
all 8774
imp 8775 44
imp 8776 44
all 8777
imp 8778 44
imp 8779 44
all 8780
imp 8781 44
imp 8782 44
all 8783
imp 8784 44
imp 8785 675
imp 8786 44
imp 8787 44
imp 367 8788
imp 8789 44
imp 8790 44
imp 8717 8791
imp 8792 44
imp 8793 44
imp 211 8794
imp 8795 44
imp 8796 44
imp 186 8797
imp 8798 44
imp 8799 44
imp 8665 8800
imp 8801 44
imp 8802 44
imp 115 8803
imp 8804 44
imp 8805 818
all 8806
all 8807
all 8808
all 8809
all 8810
all 8811
all 8812
all 8813
all 8814
all 8815
all 8816
all 8817
all 8818
all 8819
all 8820
all 8821
all 8822
all 8823
all 8824
all 8825
all 8826
all 8827
all 8828
all 8829
all 8830
all 8831
+ 132 8028
= 125 8833
imp 8834 145
imp 8835 44
imp 8836 44
all 8837
imp 8838 44
imp 8839 44
all 8840
imp 8841 44
imp 8842 44
all 8843
imp 8844 44
imp 8845 44
all 8846
imp 8847 44
imp 8848 44
v n63
* 212 8850
+ 8851 217
+ 8852 225
+ 8853 233
+ 8854 0
* 215 8850
+ 8856 237
+ 8857 241
+ 8858 249
+ 8859 117
= 8855 8860
* 222 8850
+ 8862 257
+ 255 8863
+ 8864 225
+ 8865 268
+ 8866 0
* 219 8850
+ 8868 275
+ 273 8869
+ 8870 241
+ 8871 286
+ 8872 0
= 8867 8873
imp 8874 44
imp 8861 8875
imp 8876 44
imp 8877 44
all 8878
imp 8879 44
imp 8880 44
all 8881
imp 8882 44
imp 8883 44
all 8884
imp 8885 44
imp 8886 44
all 8887
imp 8888 44
imp 8889 44
all 8890
imp 8891 44
imp 8892 44
all 8893
imp 8894 44
imp 8895 44
all 8896
imp 8897 44
imp 8898 44
all 8899
imp 8900 44
* 8028 8028
+ 8902 369
+ 8903 373
+ 8904 17
* 124 8028
* 8028 124
+ 8906 8907
+ 8908 381
+ 8909 62
= 8905 8910
* 8028 142
+ 8912 386
* 142 8028
+ 8914 389
+ 8913 8915
+ 8916 373
+ 8917 1
* 8028 138
+ 394 8919
* 138 8028
+ 8921 398
+ 8920 8922
+ 8923 381
+ 8924 5
= 8918 8925
imp 8926 44
imp 8911 8927
imp 8928 44
* 62 8028
+ 8930 228
+ 8931 232
+ 8932 407
* 17 8028
+ 8934 244
+ 8935 248
+ 8936 409
= 8933 8937
* 5 8028
+ 8939 265
+ 263 8940
+ 8941 232
+ 8942 412
* 1 8028
+ 8944 283
+ 281 8945
+ 8946 248
+ 8947 414
= 8943 8948
imp 8949 44
imp 8938 8950
imp 8951 44
imp 8952 44
imp 8929 8953
imp 8954 44
imp 8955 44
all 8956
imp 8957 44
imp 8958 44
all 8959
imp 8960 44
imp 8961 44
all 8962
imp 8963 44
imp 8964 44
all 8965
imp 8966 44
imp 8967 675
imp 8968 44
imp 8969 44
imp 367 8970
imp 8971 44
imp 8972 44
imp 8901 8973
imp 8974 44
imp 8975 44
imp 211 8976
imp 8977 44
imp 8978 44
imp 186 8979
imp 8980 44
imp 8981 44
imp 8849 8982
imp 8983 44
imp 8984 44
imp 115 8985
imp 8986 44
imp 8987 818
all 8988
all 8989
all 8990
all 8991
all 8992
all 8993
all 8994
all 8995
all 8996
all 8997
all 8998
all 8999
all 9000
all 9001
all 9002
all 9003
all 9004
all 9005
all 9006
all 9007
all 9008
all 9009
all 9010
all 9011
all 9012
all 9013
all 9014
mp 848 1342 1342
spec 847 161 9016
spec 9015 168 9017
spec 8832 166 9018
spec 8647 189 9019
spec 8448 187 9020
spec 8263 194 9021
spec 7989 192 9022
spec 7728 102 9023
spec 7455 104 9024
spec 7247 107 9025
spec 6940 109 9026
spec 6644 409 9027
spec 6336 407 9028
spec 6091 414 9029
spec 5791 412 9030
spec 5492 490 9031
spec 5186 481 9032
spec 4889 511 9033
spec 4592 501 9034
spec 4295 586 9035
spec 3998 212 9036
spec 3701 215 9037
spec 3406 222 9038
spec 3115 219 9039
spec 2825 62 9040
spec 2555 17 9041
spec 2284 5 9042
spec 1890 1 9043
spec 819 163 9044
mp 1279 9045 1342
mp 1298 9046 1342
+ 1797 219
= 9048 1801
imp 9049 44
imp 1795 9050
imp 9051 44
imp 9052 44
imp 1790 9053
imp 9054 44
imp 9055 44
all 9056
imp 9057 44
imp 9058 44
all 9059
imp 9060 44
imp 9061 44
all 9062
imp 9063 44
imp 9064 44
all 9065
imp 9066 44
+ 637 1242
+ 1824 9068
+ 1821 9069
+ 650 1234
+ 1829 9071
+ 626 9072
= 9070 9073
+ 628 329
+ 9075 1836
+ 9076 9068
+ 635 9077
+ 346 1000
+ 9079 1842
+ 9080 9071
+ 645 9081
= 9078 9082
imp 9083 44
imp 9074 9084
imp 9085 44
imp 9086 44
imp 9067 9087
imp 9088 44
imp 9089 44
imp 1767 9090
imp 9091 44
imp 9092 44
imp 1714 9093
imp 9094 44
imp 9095 44
imp 1662 9096
imp 9097 44
imp 9098 44
imp 1627 9099
imp 9100 44
imp 9101 44
imp 1561 9102
imp 9103 44
imp 9104 44
imp 1540 9105
imp 9106 44
imp 9107 44
imp 1518 9108
imp 9109 44
imp 9110 44
imp 1496 9111
imp 9112 44
+ 1885 5
= 1881 9114
imp 9115 44
imp 9113 9116
+ 2193 219
+ 2196 222
= 9118 9119
imp 9120 44
imp 2191 9121
imp 9122 44
imp 9123 44
imp 2186 9124
imp 9125 44
imp 9126 44
all 9127
imp 9128 44
imp 9129 44
all 9130
imp 9131 44
imp 9132 44
all 9133
imp 9134 44
imp 9135 44
all 9136
imp 9137 44
+ 647 1234
+ 2220 9139
+ 2217 9140
+ 657 1000
+ 2224 9142
+ 1821 9143
= 9141 9144
+ 322 2230
+ 9146 9139
+ 626 9147
+ 330 2236
+ 9149 9142
+ 635 9150
= 9148 9151
imp 9152 44
imp 9145 9153
imp 9154 44
imp 9155 44
imp 9138 9156
imp 9157 44
imp 9158 44
imp 2165 9159
imp 9160 44
imp 9161 44
imp 2114 9162
imp 9163 44
imp 9164 44
imp 2062 9165
imp 9166 44
imp 9167 44
imp 2027 9168
imp 9169 44
imp 9170 44
imp 1961 9171
imp 9172 44
imp 9173 44
imp 1940 9174
imp 9175 44
imp 9176 44
imp 1918 9177
imp 9178 44
imp 9179 44
imp 1896 9180
imp 9181 44
+ 2278 17
= 2275 9183
imp 9184 44
imp 9182 9185
all 9186
+ 1115 215
= 9188 1120
+ 1125 219
+ 1130 222
= 9190 9191
imp 9192 44
imp 9189 9193
imp 9194 44
imp 9195 44
imp 1112 9196
imp 9197 44
imp 9198 44
all 9199
imp 9200 44
imp 9201 44
all 9202
imp 9203 44
imp 9204 44
all 9205
imp 9206 44
imp 9207 44
all 9208
imp 9209 44
+ 2490 318
+ 9211 1001
+ 2489 9212
+ 2495 347
+ 9214 996
+ 2217 9215
= 9213 9216
+ 2502 338
+ 1010 9218
+ 9219 1001
+ 1821 9220
+ 2508 656
+ 1005 9222
+ 9223 996
+ 626 9224
= 9221 9225
imp 9226 44
imp 9217 9227
imp 9228 44
imp 9229 44
imp 9210 9230
imp 9231 44
imp 9232 44
imp 1083 9233
imp 9234 44
imp 9235 44
imp 2465 9236
imp 9237 44
imp 9238 44
imp 2413 9239
imp 9240 44
imp 9241 44
imp 2378 9242
imp 9243 44
imp 9244 44
imp 903 9245
imp 9246 44
imp 9247 44
imp 882 9248
imp 9249 44
imp 9250 44
imp 2312 9251
imp 9252 44
imp 9253 44
imp 2290 9254
imp 9255 44
+ 2548 62
= 2546 9257
imp 9258 44
imp 9256 9259
all 9260
all 9261
+ 480 215
+ 489 212
= 9263 9264
+ 500 219
+ 510 222
= 9266 9267
imp 9268 44
imp 9265 9269
imp 9270 44
imp 9271 44
imp 473 9272
imp 9273 44
imp 9274 44
all 9275
imp 9276 44
imp 9277 44
all 9278
imp 9279 44
imp 9280 44
all 9281
imp 9282 44
imp 9283 44
all 9284
imp 9285 44
+ 2761 331
+ 2489 323
= 9287 9288
+ 2217 350
+ 1821 341
= 9290 9291
imp 9292 44
imp 9289 9293
imp 9294 44
imp 9295 44
imp 9286 9296
imp 9297 44
imp 9298 44
imp 434 9299
imp 9300 44
imp 9301 44
imp 2736 9302
imp 9303 44
imp 9304 44
imp 2684 9305
imp 9306 44
imp 9307 44
imp 2649 9308
imp 9309 44
imp 9310 44
imp 185 9311
imp 9312 44
imp 9313 44
imp 160 9314
imp 9315 44
imp 9316 44
imp 2583 9317
imp 9318 44
imp 9319 44
imp 2561 9320
imp 9321 44
+ 2817 219
= 2815 9323
imp 9324 44
imp 9322 9325
all 9326
all 9327
all 9328
+ 1587 586
= 9330 1695
imp 9331 44
imp 1693 9332
imp 9333 44
imp 9334 44
imp 1690 9335
imp 9336 44
imp 9337 44
all 9338
imp 9339 44
imp 9340 44
all 9341
imp 9342 44
imp 9343 44
all 9344
imp 9345 44
imp 9346 44
all 9347
imp 9348 44
+ 1738 215
+ 1740 212
= 9350 9351
+ 1744 219
+ 1747 222
= 9353 9354
imp 9355 44
imp 9352 9356
imp 9357 44
imp 9358 44
imp 1737 9359
imp 9360 44
imp 9361 44
all 9362
imp 9363 44
imp 9364 44
all 9365
imp 9366 44
imp 9367 44
all 9368
imp 9369 44
imp 9370 44
all 9371
imp 9372 44
+ 3051 1634
+ 2761 1630
= 9374 9375
+ 2489 1645
+ 414 219
+ 9378 1640
= 9377 9379
imp 9380 44
imp 9376 9381
imp 9382 44
imp 9383 44
imp 9373 9384
imp 9385 44
imp 9386 44
imp 9349 9387
imp 9388 44
imp 9389 44
imp 3006 9390
imp 9391 44
imp 9392 44
imp 2954 9393
imp 9394 44
imp 9395 44
imp 2919 9396
imp 9397 44
imp 9398 44
imp 1539 9399
imp 9400 44
imp 9401 44
imp 1518 9402
imp 9403 44
imp 9404 44
imp 2853 9405
imp 9406 44
imp 9407 44
imp 2831 9408
imp 9409 44
+ 3106 222
= 3104 9411
imp 9412 44
imp 9410 9413
all 9414
all 9415
all 9416
all 9417
+ 1987 586
+ 1997 501
= 9419 9420
imp 9421 44
imp 2093 9422
imp 9423 44
imp 9424 44
imp 2090 9425
imp 9426 44
imp 9427 44
all 9428
imp 9429 44
imp 9430 44
all 9431
imp 9432 44
imp 9433 44
all 9434
imp 9435 44
imp 9436 44
all 9437
imp 9438 44
+ 2136 215
+ 2138 212
= 9440 9441
+ 2142 219
+ 2145 222
= 9443 9444
imp 9445 44
imp 9442 9446
imp 9447 44
imp 9448 44
imp 2135 9449
imp 9450 44
imp 9451 44
all 9452
imp 9453 44
imp 9454 44
all 9455
imp 9456 44
imp 9457 44
all 9458
imp 9459 44
imp 9460 44
all 9461
imp 9462 44
+ 3342 2034
+ 3051 2030
= 9464 9465
+ 3650 2045
+ 407 219
+ 9468 2040
= 9467 9469
imp 9470 44
imp 9466 9471
imp 9472 44
imp 9473 44
imp 9463 9474
imp 9475 44
imp 9476 44
imp 9439 9477
imp 9478 44
imp 9479 44
imp 3296 9480
imp 9481 44
imp 9482 44
imp 3244 9483
imp 9484 44
imp 9485 44
imp 3209 9486
imp 9487 44
imp 9488 44
imp 1939 9489
imp 9490 44
imp 9491 44
imp 1918 9492
imp 9493 44
imp 9494 44
imp 3143 9495
imp 9496 44
imp 9497 44
imp 3121 9498
imp 9499 44
+ 3396 215
= 3394 9501
imp 9502 44
imp 9500 9503
all 9504
all 9505
all 9506
all 9507
all 9508
+ 2319 511
= 9510 2443
+ 2338 586
+ 2348 501
= 9512 9513
imp 9514 44
imp 9511 9515
imp 9516 44
imp 9517 44
imp 2441 9518
imp 9519 44
imp 9520 44
all 9521
imp 9522 44
imp 9523 44
all 9524
imp 9525 44
imp 9526 44
all 9527
imp 9528 44
imp 9529 44
all 9530
imp 9531 44
+ 932 215
+ 941 212
= 9533 9534
+ 953 219
+ 964 222
= 9536 9537
imp 9538 44
imp 9535 9539
imp 9540 44
imp 9541 44
imp 1059 9542
imp 9543 44
imp 9544 44
all 9545
imp 9546 44
imp 9547 44
all 9548
imp 9549 44
imp 9550 44
all 9551
imp 9552 44
imp 9553 44
all 9554
imp 9555 44
+ 3635 2385
+ 3941 2381
= 9557 9558
+ 3946 2396
+ 409 219
+ 9561 2391
= 9560 9562
imp 9563 44
imp 9559 9564
imp 9565 44
imp 9566 44
imp 9556 9567
imp 9568 44
imp 9569 44
imp 9532 9570
imp 9571 44
imp 9572 44
imp 3587 9573
imp 9574 44
imp 9575 44
imp 3535 9576
imp 9577 44
imp 9578 44
imp 3500 9579
imp 9580 44
imp 9581 44
imp 881 9582
imp 9583 44
imp 9584 44
imp 2312 9585
imp 9586 44
imp 9587 44
imp 3434 9588
imp 9589 44
imp 9590 44
imp 3412 9591
imp 9592 44
+ 3690 212
= 3688 9594
imp 9595 44
imp 9593 9596
all 9597
all 9598
all 9599
all 9600
all 9601
all 9602
+ 2590 511
+ 2598 481
= 9604 9605
+ 2609 586
+ 2619 501
= 9607 9608
imp 9609 44
imp 9606 9610
imp 9611 44
imp 9612 44
imp 2712 9613
imp 9614 44
imp 9615 44
all 9616
imp 9617 44
imp 9618 44
all 9619
imp 9620 44
imp 9621 44
all 9622
imp 9623 44
imp 9624 44
all 9625
imp 9626 44
+ 233 215
+ 249 212
= 9628 9629
+ 268 219
+ 286 222
= 9631 9632
imp 9633 44
imp 9630 9634
imp 9635 44
imp 9636 44
imp 406 9637
imp 9638 44
imp 9639 44
all 9640
imp 9641 44
imp 9642 44
all 9643
imp 9644 44
imp 9645 44
all 9646
imp 9647 44
imp 9648 44
all 9649
imp 9650 44
+ 4232 2656
+ 4238 2652
= 9652 9653
+ 107 222
+ 9655 2667
+ 109 219
+ 9657 2662
= 9656 9658
imp 9659 44
imp 9654 9660
imp 9661 44
imp 9662 44
imp 9651 9663
imp 9664 44
imp 9665 44
imp 9627 9666
imp 9667 44
imp 9668 44
imp 3882 9669
imp 9670 44
imp 9671 44
imp 3830 9672
imp 9673 44
imp 9674 44
imp 3795 9675
imp 9676 44
imp 9677 44
imp 159 9678
imp 9679 44
imp 9680 44
imp 2583 9681
imp 9682 44
imp 9683 44
imp 3729 9684
imp 9685 44
imp 9686 44
imp 3707 9687
imp 9688 44
+ 3986 586
= 3984 9690
imp 9691 44
imp 9689 9692
all 9693
all 9694
all 9695
all 9696
all 9697
all 9698
all 9699
+ 4052 490
= 9701 4160
imp 9702 44
imp 4158 9703
imp 9704 44
imp 9705 44
imp 4155 9706
imp 9707 44
imp 9708 44
all 9709
imp 9710 44
imp 9711 44
all 9712
imp 9713 44
imp 9714 44
all 9715
imp 9716 44
imp 9717 44
all 9718
imp 9719 44
+ 2860 511
+ 2868 481
= 9721 9722
+ 2879 586
+ 2889 501
= 9724 9725
imp 9726 44
imp 9723 9727
imp 9728 44
imp 9729 44
imp 2982 9730
imp 9731 44
imp 9732 44
all 9733
imp 9734 44
imp 9735 44
all 9736
imp 9737 44
imp 9738 44
all 9739
imp 9740 44
imp 9741 44
all 9742
imp 9743 44
+ 1568 215
+ 1576 212
= 9745 9746
+ 1587 219
+ 1597 222
= 9748 9749
imp 9750 44
imp 9747 9751
imp 9752 44
imp 9753 44
imp 1690 9754
imp 9755 44
imp 9756 44
all 9757
imp 9758 44
imp 9759 44
all 9760
imp 9761 44
imp 9762 44
all 9763
imp 9764 44
imp 9765 44
all 9766
imp 9767 44
+ 4529 2926
+ 102 215
+ 9770 2922
= 9769 9771
+ 104 222
+ 9773 2937
+ 1241 2932
= 9774 9775
imp 9776 44
imp 9772 9777
imp 9778 44
imp 9779 44
imp 9768 9780
imp 9781 44
imp 9782 44
imp 9744 9783
imp 9784 44
imp 9785 44
imp 9720 9786
imp 9787 44
imp 9788 44
imp 4127 9789
imp 9790 44
imp 9791 44
imp 4092 9792
imp 9793 44
imp 9794 44
imp 1517 9795
imp 9796 44
imp 9797 44
imp 2853 9798
imp 9799 44
imp 9800 44
imp 4026 9801
imp 9802 44
imp 9803 44
imp 4004 9804
imp 9805 44
+ 4282 501
= 4280 9807
imp 9808 44
imp 9806 9809
all 9810
all 9811
all 9812
all 9813
all 9814
all 9815
all 9816
all 9817
+ 4349 490
+ 4359 412
= 9819 9820
imp 9821 44
imp 4455 9822
imp 9823 44
imp 9824 44
imp 4452 9825
imp 9826 44
imp 9827 44
all 9828
imp 9829 44
imp 9830 44
all 9831
imp 9832 44
imp 9833 44
all 9834
imp 9835 44
imp 9836 44
all 9837
imp 9838 44
+ 3150 511
+ 3158 481
= 9840 9841
+ 3169 586
+ 3179 501
= 9843 9844
imp 9845 44
imp 9842 9846
imp 9847 44
imp 9848 44
imp 3272 9849
imp 9850 44
imp 9851 44
all 9852
imp 9853 44
imp 9854 44
all 9855
imp 9856 44
imp 9857 44
all 9858
imp 9859 44
imp 9860 44
all 9861
imp 9862 44
+ 1968 215
+ 1976 212
= 9864 9865
+ 1987 219
+ 1997 222
= 9867 9868
imp 9869 44
imp 9866 9870
imp 9871 44
imp 9872 44
imp 2090 9873
imp 9874 44
imp 9875 44
all 9876
imp 9877 44
imp 9878 44
all 9879
imp 9880 44
imp 9881 44
all 9882
imp 9883 44
imp 9884 44
all 9885
imp 9886 44
+ 194 212
+ 9888 3216
+ 192 215
+ 9890 3212
= 9889 9891
+ 655 3227
+ 1241 3222
= 9893 9894
imp 9895 44
imp 9892 9896
imp 9897 44
imp 9898 44
imp 9887 9899
imp 9900 44
imp 9901 44
imp 9863 9902
imp 9903 44
imp 9904 44
imp 9839 9905
imp 9906 44
imp 9907 44
imp 4424 9908
imp 9909 44
imp 9910 44
imp 4389 9911
imp 9912 44
imp 9913 44
imp 1917 9914
imp 9915 44
imp 9916 44
imp 3143 9917
imp 9918 44
imp 9919 44
imp 4323 9920
imp 9921 44
imp 9922 44
imp 4301 9923
imp 9924 44
+ 4578 511
= 4576 9926
imp 9927 44
imp 9925 9928
all 9929
all 9930
all 9931
all 9932
all 9933
all 9934
all 9935
all 9936
all 9937
+ 4627 414
= 9939 4751
+ 4646 490
+ 4656 412
= 9941 9942
imp 9943 44
imp 9940 9944
imp 9945 44
imp 9946 44
imp 4749 9947
imp 9948 44
imp 9949 44
all 9950
imp 9951 44
imp 9952 44
all 9953
imp 9954 44
imp 9955 44
all 9956
imp 9957 44
imp 9958 44
all 9959
imp 9960 44
+ 3441 511
+ 3449 481
= 9962 9963
+ 3460 586
+ 3470 501
= 9965 9966
imp 9967 44
imp 9964 9968
imp 9969 44
imp 9970 44
imp 3563 9971
imp 9972 44
imp 9973 44
all 9974
imp 9975 44
imp 9976 44
all 9977
imp 9978 44
imp 9979 44
all 9980
imp 9981 44
imp 9982 44
all 9983
imp 9984 44
+ 2319 215
+ 2327 212
= 9986 9987
+ 2338 219
+ 2348 222
= 9989 9990
imp 9991 44
imp 9988 9992
imp 9993 44
imp 9994 44
imp 2441 9995
imp 9996 44
imp 9997 44
all 9998
imp 9999 44
imp 10000 44
all 10001
imp 10002 44
imp 10003 44
all 10004
imp 10005 44
imp 10006 44
all 10007
imp 10008 44
+ 187 212
+ 10010 3507
+ 645 3503
= 10011 10012
+ 655 3518
+ 1241 3513
= 10014 10015
imp 10016 44
imp 10013 10017
imp 10018 44
imp 10019 44
imp 10009 10020
imp 10021 44
imp 10022 44
imp 9985 10023
imp 10024 44
imp 10025 44
imp 9961 10026
imp 10027 44
imp 10028 44
imp 4721 10029
imp 10030 44
imp 10031 44
imp 4686 10032
imp 10033 44
imp 10034 44
imp 2311 10035
imp 10036 44
imp 10037 44
imp 3434 10038
imp 10039 44
imp 10040 44
imp 4620 10041
imp 10042 44
imp 10043 44
imp 4598 10044
imp 10045 44
+ 4874 481
= 4872 10047
imp 10048 44
imp 10046 10049
all 10050
all 10051
all 10052
all 10053
all 10054
all 10055
all 10056
all 10057
all 10058
all 10059
+ 4924 414
+ 4932 407
= 10061 10062
+ 4943 490
+ 4953 412
= 10064 10065
imp 10066 44
imp 10063 10067
imp 10068 44
imp 10069 44
imp 5046 10070
imp 10071 44
imp 10072 44
all 10073
imp 10074 44
imp 10075 44
all 10076
imp 10077 44
imp 10078 44
all 10079
imp 10080 44
imp 10081 44
all 10082
imp 10083 44
+ 3736 511
+ 3744 481
= 10085 10086
+ 3755 586
+ 3765 501
= 10088 10089
imp 10090 44
imp 10087 10091
imp 10092 44
imp 10093 44
imp 3858 10094
imp 10095 44
imp 10096 44
all 10097
imp 10098 44
imp 10099 44
all 10100
imp 10101 44
imp 10102 44
all 10103
imp 10104 44
imp 10105 44
all 10106
imp 10107 44
+ 2590 215
+ 2598 212
= 10109 10110
+ 2609 219
+ 2619 222
= 10112 10113
imp 10114 44
imp 10111 10115
imp 10116 44
imp 10117 44
imp 2712 10118
imp 10119 44
imp 10120 44
all 10121
imp 10122 44
imp 10123 44
all 10124
imp 10125 44
imp 10126 44
all 10127
imp 10128 44
imp 10129 44
all 10130
imp 10131 44
+ 635 3802
+ 645 3798
= 10133 10134
+ 655 3813
+ 1241 3808
= 10136 10137
imp 10138 44
imp 10135 10139
imp 10140 44
imp 10141 44
imp 10132 10142
imp 10143 44
imp 10144 44
imp 10108 10145
imp 10146 44
imp 10147 44
imp 10084 10148
imp 10149 44
imp 10150 44
imp 5018 10151
imp 10152 44
imp 10153 44
imp 4983 10154
imp 10155 44
imp 10156 44
imp 2582 10157
imp 10158 44
imp 10159 44
imp 3729 10160
imp 10161 44
imp 10162 44
imp 4917 10163
imp 10164 44
imp 10165 44
imp 4895 10166
imp 10167 44
+ 5170 490
= 5168 10169
imp 10170 44
imp 10168 10171
all 10172
all 10173
all 10174
all 10175
all 10176
all 10177
all 10178
all 10179
all 10180
all 10181
all 10182
+ 647 4701
+ 5282 10184
+ 10185 0
+ 4696 1000
+ 5287 10187
+ 10188 117
= 10186 10189
+ 4687 656
+ 5293 10191
+ 10192 10184
+ 10193 0
+ 628 4691
+ 5299 10195
+ 10196 10187
+ 10197 0
= 10194 10198
imp 10199 44
imp 10190 10200
imp 10201 44
imp 10202 44
all 10203
imp 10204 44
imp 10205 44
all 10206
imp 10207 44
imp 10208 44
all 10209
imp 10210 44
imp 10211 44
all 10212
imp 10213 44
+ 5221 414
+ 5229 407
= 10215 10216
+ 5240 490
+ 5250 412
= 10218 10219
imp 10220 44
imp 10217 10221
imp 10222 44
imp 10223 44
imp 5347 10224
imp 10225 44
imp 10226 44
all 10227
imp 10228 44
imp 10229 44
all 10230
imp 10231 44
imp 10232 44
all 10233
imp 10234 44
imp 10235 44
all 10236
imp 10237 44
+ 4033 511
+ 4041 481
= 10239 10240
+ 4052 586
+ 4062 501
= 10242 10243
imp 10244 44
imp 10241 10245
imp 10246 44
imp 10247 44
imp 4155 10248
imp 10249 44
imp 10250 44
all 10251
imp 10252 44
imp 10253 44
all 10254
imp 10255 44
imp 10256 44
all 10257
imp 10258 44
imp 10259 44
all 10260
imp 10261 44
+ 2860 215
+ 2868 212
= 10263 10264
+ 2879 219
+ 2889 222
= 10266 10267
imp 10268 44
imp 10265 10269
imp 10270 44
imp 10271 44
imp 2982 10272
imp 10273 44
imp 10274 44
all 10275
imp 10276 44
imp 10277 44
all 10278
imp 10279 44
imp 10280 44
all 10281
imp 10282 44
imp 10283 44
all 10284
imp 10285 44
+ 3510 1223
+ 4098 10287
+ 635 10288
+ 1228 3515
+ 4094 10290
+ 645 10291
= 10289 10292
+ 1236 3505
+ 4108 10294
+ 10295 10287
+ 655 10296
+ 3501 1244
+ 4103 10298
+ 10299 10290
+ 1241 10300
= 10297 10301
imp 10302 44
imp 10293 10303
imp 10304 44
imp 10305 44
imp 10286 10306
imp 10307 44
imp 10308 44
imp 10262 10309
imp 10310 44
imp 10311 44
imp 10238 10312
imp 10313 44
imp 10314 44
imp 10214 10315
imp 10316 44
imp 10317 44
imp 5280 10318
imp 10319 44
imp 10320 44
imp 2852 10321
imp 10322 44
imp 10323 44
imp 4026 10324
imp 10325 44
imp 10326 44
imp 5214 10327
imp 10328 44
imp 10329 44
imp 5192 10330
imp 10331 44
+ 5475 412
= 5473 10333
imp 10334 44
imp 10332 10335
all 10336
all 10337
all 10338
all 10339
all 10340
all 10341
all 10342
all 10343
all 10344
all 10345
all 10346
all 10347
+ 5588 996
+ 10349 0
+ 5592 1001
+ 10351 117
= 10350 10352
+ 5597 1006
+ 10354 996
+ 10355 0
+ 5602 1011
+ 10357 1001
+ 10358 0
= 10356 10359
imp 10360 44
imp 10353 10361
imp 10362 44
imp 10363 44
all 10364
imp 10365 44
imp 10366 44
all 10367
imp 10368 44
imp 10369 44
all 10370
imp 10371 44
imp 10372 44
all 10373
imp 10374 44
+ 5527 414
+ 5535 407
= 10376 10377
+ 5546 490
+ 5556 412
= 10379 10380
imp 10381 44
imp 10378 10382
imp 10383 44
imp 10384 44
imp 5649 10385
imp 10386 44
imp 10387 44
all 10388
imp 10389 44
imp 10390 44
all 10391
imp 10392 44
imp 10393 44
all 10394
imp 10395 44
imp 10396 44
all 10397
imp 10398 44
+ 4330 511
+ 4338 481
= 10400 10401
+ 4349 586
+ 4359 501
= 10403 10404
imp 10405 44
imp 10402 10406
imp 10407 44
imp 10408 44
imp 4452 10409
imp 10410 44
imp 10411 44
all 10412
imp 10413 44
imp 10414 44
all 10415
imp 10416 44
imp 10417 44
all 10418
imp 10419 44
imp 10420 44
all 10421
imp 10422 44
+ 3150 215
+ 3158 212
= 10424 10425
+ 3169 219
+ 3179 222
= 10427 10428
imp 10429 44
imp 10426 10430
imp 10431 44
imp 10432 44
imp 3272 10433
imp 10434 44
imp 10435 44
all 10436
imp 10437 44
imp 10438 44
all 10439
imp 10440 44
imp 10441 44
all 10442
imp 10443 44
imp 10444 44
all 10445
imp 10446 44
+ 4395 1224
+ 635 10448
+ 4391 1230
+ 645 10450
= 10449 10451
+ 4405 1237
+ 10453 1224
+ 655 10454
+ 4400 1245
+ 10456 1230
+ 1241 10457
= 10455 10458
imp 10459 44
imp 10452 10460
imp 10461 44
imp 10462 44
imp 10447 10463
imp 10464 44
imp 10465 44
imp 10423 10466
imp 10467 44
imp 10468 44
imp 10399 10469
imp 10470 44
imp 10471 44
imp 10375 10472
imp 10473 44
imp 10474 44
imp 5586 10475
imp 10476 44
imp 10477 44
imp 3142 10478
imp 10479 44
imp 10480 44
imp 4323 10481
imp 10482 44
imp 10483 44
imp 5520 10484
imp 10485 44
imp 10486 44
imp 5498 10487
imp 10488 44
+ 5773 414
= 5771 10490
imp 10491 44
imp 10489 10492
all 10493
all 10494
all 10495
all 10496
all 10497
all 10498
all 10499
all 10500
all 10501
all 10502
all 10503
all 10504
all 10505
+ 5886 347
+ 10507 996
+ 10508 0
+ 337 5890
+ 10510 1001
+ 10511 117
= 10509 10512
+ 5895 321
+ 10514 1006
+ 10515 996
+ 10516 0
+ 328 5900
+ 10518 1011
+ 10519 1001
+ 10520 0
= 10517 10521
imp 10522 44
imp 10513 10523
imp 10524 44
imp 10525 44
all 10526
imp 10527 44
imp 10528 44
all 10529
imp 10530 44
imp 10531 44
all 10532
imp 10533 44
imp 10534 44
all 10535
imp 10536 44
+ 5826 414
+ 5834 407
= 10538 10539
+ 5845 490
+ 5855 412
= 10541 10542
imp 10543 44
imp 10540 10544
imp 10545 44
imp 10546 44
imp 5948 10547
imp 10548 44
imp 10549 44
all 10550
imp 10551 44
imp 10552 44
all 10553
imp 10554 44
imp 10555 44
all 10556
imp 10557 44
imp 10558 44
all 10559
imp 10560 44
+ 4627 511
+ 4635 481
= 10562 10563
+ 4646 586
+ 4656 501
= 10565 10566
imp 10567 44
imp 10564 10568
imp 10569 44
imp 10570 44
imp 4749 10571
imp 10572 44
imp 10573 44
all 10574
imp 10575 44
imp 10576 44
all 10577
imp 10578 44
imp 10579 44
all 10580
imp 10581 44
imp 10582 44
all 10583
imp 10584 44
+ 3441 215
+ 3449 212
= 10586 10587
+ 3460 219
+ 3470 222
= 10589 10590
imp 10591 44
imp 10588 10592
imp 10593 44
imp 10594 44
imp 3563 10595
imp 10596 44
imp 10597 44
all 10598
imp 10599 44
imp 10600 44
all 10601
imp 10602 44
imp 10603 44
all 10604
imp 10605 44
imp 10606 44
all 10607
imp 10608 44
+ 650 4691
+ 10610 1224
+ 635 10611
+ 4687 630
+ 10613 1230
+ 645 10614
= 10612 10615
+ 640 4701
+ 10617 1237
+ 10618 1224
+ 655 10619
+ 4696 1242
+ 10621 1245
+ 10622 1230
+ 1241 10623
= 10620 10624
imp 10625 44
imp 10616 10626
imp 10627 44
imp 10628 44
imp 10609 10629
imp 10630 44
imp 10631 44
imp 10585 10632
imp 10633 44
imp 10634 44
imp 10561 10635
imp 10636 44
imp 10637 44
imp 10537 10638
imp 10639 44
imp 10640 44
imp 5885 10641
imp 10642 44
imp 10643 44
imp 3433 10644
imp 10645 44
imp 10646 44
imp 4620 10647
imp 10648 44
imp 10649 44
imp 5819 10650
imp 10651 44
imp 10652 44
imp 5797 10653
imp 10654 44
+ 6072 407
= 6070 10656
imp 10657 44
imp 10655 10658
all 10659
all 10660
all 10661
all 10662
all 10663
all 10664
all 10665
all 10666
all 10667
all 10668
all 10669
all 10670
all 10671
all 10672
+ 6126 414
+ 6134 407
= 10674 10675
+ 6145 490
+ 6155 412
= 10677 10678
imp 10679 44
imp 10676 10680
imp 10681 44
imp 10682 44
imp 6213 10683
imp 10684 44
imp 10685 44
all 10686
imp 10687 44
imp 10688 44
all 10689
imp 10690 44
imp 10691 44
all 10692
imp 10693 44
imp 10694 44
all 10695
imp 10696 44
+ 4924 511
+ 4932 481
= 10698 10699
+ 4943 586
+ 4953 501
= 10701 10702
imp 10703 44
imp 10700 10704
imp 10705 44
imp 10706 44
imp 5046 10707
imp 10708 44
imp 10709 44
all 10710
imp 10711 44
imp 10712 44
all 10713
imp 10714 44
imp 10715 44
all 10716
imp 10717 44
imp 10718 44
all 10719
imp 10720 44
+ 3736 215
+ 3744 212
= 10722 10723
+ 3755 219
+ 3765 222
= 10725 10726
imp 10727 44
imp 10724 10728
imp 10729 44
imp 10730 44
imp 3858 10731
imp 10732 44
imp 10733 44
all 10734
imp 10735 44
imp 10736 44
all 10737
imp 10738 44
imp 10739 44
all 10740
imp 10741 44
imp 10742 44
all 10743
imp 10744 44
imp 10745 1253
imp 10746 44
imp 10747 44
imp 10721 10748
imp 10749 44
imp 10750 44
imp 10697 10751
imp 10752 44
imp 10753 44
imp 1030 10754
imp 10755 44
imp 10756 44
imp 6185 10757
imp 10758 44
imp 10759 44
imp 3728 10760
imp 10761 44
imp 10762 44
imp 4917 10763
imp 10764 44
imp 10765 44
imp 6119 10766
imp 10767 44
imp 10768 44
imp 6097 10769
imp 10770 44
+ 6316 409
= 6314 10772
imp 10773 44
imp 10771 10774
all 10775
all 10776
all 10777
all 10778
all 10779
all 10780
all 10781
all 10782
all 10783
all 10784
all 10785
all 10786
all 10787
all 10788
all 10789
= 5792 855
imp 10791 44
imp 6338 10792
imp 10793 44
imp 10794 44
= 908 4009
imp 10796 44
imp 4007 10797
imp 10798 44
imp 10799 44
all 10800
imp 10801 44
imp 10802 44
all 10803
imp 10804 44
imp 10805 44
all 10806
imp 10807 44
imp 10808 44
all 10809
imp 10810 44
+ 6388 414
+ 6396 407
= 10812 10813
+ 6407 490
+ 6417 412
= 10815 10816
imp 10817 44
imp 10814 10818
imp 10819 44
imp 10820 44
imp 6475 10821
imp 10822 44
imp 10823 44
all 10824
imp 10825 44
imp 10826 44
all 10827
imp 10828 44
imp 10829 44
all 10830
imp 10831 44
imp 10832 44
all 10833
imp 10834 44
+ 5221 511
+ 5229 481
= 10836 10837
+ 5240 586
+ 5250 501
= 10839 10840
imp 10841 44
imp 10838 10842
imp 10843 44
imp 10844 44
imp 5347 10845
imp 10846 44
imp 10847 44
all 10848
imp 10849 44
imp 10850 44
all 10851
imp 10852 44
imp 10853 44
all 10854
imp 10855 44
imp 10856 44
all 10857
imp 10858 44
* 102 2313
* 2313 102
+ 10860 10861
+ 4129 10862
+ 10863 17
+ 3536 696
+ 4134 10865
+ 10866 62
= 10864 10867
* 2584 102
+ 4138 10869
* 102 2584
+ 4140 10871
+ 10870 10872
+ 10873 10862
+ 10874 1
* 2854 102
+ 3836 10876
* 102 2854
+ 10878 3835
+ 10877 10879
+ 10880 10865
+ 10881 5
= 10875 10882
imp 10883 44
imp 10868 10884
imp 10885 44
+ 3467 1181
+ 4032 10887
+ 10888 215
+ 3457 1186
+ 4040 10890
+ 10891 212
= 10889 10892
+ 3439 1191
+ 10894 4050
+ 10895 10887
+ 10896 219
+ 3447 1197
+ 10898 4060
+ 10899 10890
+ 10900 222
= 10897 10901
imp 10902 44
imp 10893 10903
imp 10904 44
imp 10905 44
imp 10886 10906
imp 10907 44
imp 10908 44
all 10909
imp 10910 44
imp 10911 44
all 10912
imp 10913 44
imp 10914 44
all 10915
imp 10916 44
imp 10917 44
all 10918
imp 10919 44
imp 10920 1253
imp 10921 44
imp 10922 44
imp 10859 10923
imp 10924 44
imp 10925 44
imp 10835 10926
imp 10927 44
imp 10928 44
imp 1030 10929
imp 10930 44
imp 10931 44
imp 6447 10932
imp 10933 44
imp 10934 44
imp 10811 10935
imp 10936 44
imp 10937 44
imp 5214 10938
imp 10939 44
imp 10940 44
imp 6365 10941
imp 10942 44
imp 10943 44
imp 10795 10944
imp 10945 44
* 1562 409
+ 2690 10947
+ 2956 10948
+ 2414 1284
+ 10949 10950
+ 10951 0
* 213 409
+ 2965 10953
+ 2961 10954
* 409 216
* 216 409
+ 10956 10957
+ 10955 10958
+ 10959 109
= 10952 10960
imp 10961 44
imp 10946 10962
all 10963
all 10964
all 10965
all 10966
all 10967
all 10968
all 10969
all 10970
all 10971
all 10972
all 10973
all 10974
all 10975
all 10976
all 10977
all 10978
imp 6646 857
imp 10980 44
imp 10981 44
imp 4304 911
imp 10983 44
imp 10984 44
all 10985
imp 10986 44
imp 10987 44
all 10988
imp 10989 44
imp 10990 44
all 10991
imp 10992 44
imp 10993 44
all 10994
imp 10995 44
+ 6692 414
+ 6700 407
= 10997 10998
+ 6711 490
+ 6721 412
= 11000 11001
imp 11002 44
imp 10999 11003
imp 11004 44
imp 11005 44
imp 6779 11006
imp 11007 44
imp 11008 44
all 11009
imp 11010 44
imp 11011 44
all 11012
imp 11013 44
imp 11014 44
all 11015
imp 11016 44
imp 11017 44
all 11018
imp 11019 44
+ 5527 511
+ 5535 481
= 11021 11022
+ 5546 586
+ 5556 501
= 11024 11025
imp 11026 44
imp 11023 11027
imp 11028 44
imp 11029 44
imp 5649 11030
imp 11031 44
imp 11032 44
all 11033
imp 11034 44
imp 11035 44
all 11036
imp 11037 44
imp 11038 44
all 11039
imp 11040 44
imp 11041 44
all 11042
imp 11043 44
+ 4426 1154
+ 11045 17
+ 4431 1158
+ 11047 62
= 11046 11048
+ 6841 10876
+ 6843 10878
+ 11050 11051
+ 11052 1154
+ 11053 1
* 3144 102
+ 6540 11055
* 102 3144
+ 11057 6542
+ 11056 11058
+ 11059 1158
+ 11060 5
= 11054 11061
imp 11062 44
imp 11049 11063
imp 11064 44
+ 4329 1182
+ 11066 215
+ 4337 1187
+ 11068 212
= 11067 11069
+ 1192 4347
+ 11071 1182
+ 11072 219
+ 1198 4357
+ 11074 1187
+ 11075 222
= 11073 11076
imp 11077 44
imp 11070 11078
imp 11079 44
imp 11080 44
imp 11065 11081
imp 11082 44
imp 11083 44
all 11084
imp 11085 44
imp 11086 44
all 11087
imp 11088 44
imp 11089 44
all 11090
imp 11091 44
imp 11092 44
all 11093
imp 11094 44
imp 11095 1253
imp 11096 44
imp 11097 44
imp 11044 11098
imp 11099 44
imp 11100 44
imp 11020 11101
imp 11102 44
imp 11103 44
imp 1030 11104
imp 11105 44
imp 11106 44
imp 6751 11107
imp 11108 44
imp 11109 44
imp 10996 11110
imp 11111 44
imp 11112 44
imp 5520 11113
imp 11114 44
imp 11115 44
imp 6671 11116
imp 11117 44
imp 11118 44
imp 10982 11119
imp 11120 44
* 1962 409
+ 6611 11122
+ 3246 11123
+ 11124 1285
+ 11125 0
+ 6910 10947
+ 3251 11127
+ 11128 1295
+ 11129 107
= 11126 11130
imp 11131 44
imp 11121 11132
all 11133
all 11134
all 11135
all 11136
all 11137
all 11138
all 11139
all 11140
all 11141
all 11142
all 11143
all 11144
all 11145
all 11146
all 11147
all 11148
all 11149
= 6941 108
imp 11151 857
imp 11152 44
imp 11153 44
= 905 4600
imp 11155 911
imp 11156 44
imp 11157 44
all 11158
imp 11159 44
imp 11160 44
all 11161
imp 11162 44
imp 11163 44
all 11164
imp 11165 44
imp 11166 44
all 11167
imp 11168 44
+ 6989 414
+ 6997 407
= 11170 11171
+ 7008 490
+ 7018 412
= 11173 11174
imp 11175 44
imp 11172 11176
imp 11177 44
imp 11178 44
imp 7076 11179
imp 11180 44
imp 11181 44
all 11182
imp 11183 44
imp 11184 44
all 11185
imp 11186 44
imp 11187 44
all 11188
imp 11189 44
imp 11190 44
all 11191
imp 11192 44
+ 5826 511
+ 5834 481
= 11194 11195
+ 5845 586
+ 5855 501
= 11197 11198
imp 11199 44
imp 11196 11200
imp 11201 44
imp 11202 44
imp 5948 11203
imp 11204 44
imp 11205 44
all 11206
imp 11207 44
imp 11208 44
all 11209
imp 11210 44
imp 11211 44
all 11212
imp 11213 44
imp 11214 44
all 11215
imp 11216 44
+ 4722 543
+ 11218 1154
+ 11219 17
+ 7136 7134
+ 11221 1158
+ 11222 62
= 11220 11223
+ 7141 1162
+ 7143 1164
+ 11225 11226
+ 11227 1154
+ 11228 1
* 3435 102
+ 536 11230
* 102 3435
+ 11232 535
+ 11231 11233
+ 11234 1158
+ 11235 5
= 11229 11236
imp 11237 44
imp 11224 11238
imp 11239 44
+ 4625 598
+ 11241 1182
+ 11242 215
+ 4633 589
+ 11244 1187
+ 11245 212
= 11243 11246
+ 4643 574
+ 1192 11248
+ 11249 1182
+ 11250 219
+ 4653 582
+ 1198 11252
+ 11253 1187
+ 11254 222
= 11251 11255
imp 11256 44
imp 11247 11257
imp 11258 44
imp 11259 44
imp 11240 11260
imp 11261 44
imp 11262 44
all 11263
imp 11264 44
imp 11265 44
all 11266
imp 11267 44
imp 11268 44
all 11269
imp 11270 44
imp 11271 44
all 11272
imp 11273 44
imp 11274 1253
imp 11275 44
imp 11276 44
imp 11217 11277
imp 11278 44
imp 11279 44
imp 11193 11280
imp 11281 44
imp 11282 44
imp 1030 11283
imp 11284 44
imp 11285 44
imp 7048 11286
imp 11287 44
imp 11288 44
imp 11169 11289
imp 11290 44
imp 11291 44
imp 5819 11292
imp 11293 44
imp 11294 44
imp 6967 11295
imp 11296 44
imp 11297 44
imp 11154 11298
imp 11299 44
+ 3536 703
* 2313 409
+ 716 11302
+ 11301 11303
+ 11304 1285
+ 11305 0
* 107 2313
+ 11307 7221
+ 7213 1290
+ 11308 11309
+ 11310 1295
+ 11311 104
= 11306 11312
imp 11313 44
imp 11300 11314
all 11315
all 11316
all 11317
all 11318
all 11319
all 11320
all 11321
all 11322
all 11323
all 11324
all 11325
all 11326
all 11327
all 11328
all 11329
all 11330
all 11331
all 11332
+ 7276 414
+ 7284 407
= 11334 11335
+ 7295 490
+ 7305 412
= 11337 11338
imp 11339 44
imp 11336 11340
imp 11341 44
imp 11342 44
imp 7363 11343
imp 11344 44
imp 11345 44
all 11346
imp 11347 44
imp 11348 44
all 11349
imp 11350 44
imp 11351 44
all 11352
imp 11353 44
imp 11354 44
all 11355
imp 11356 44
+ 6126 511
+ 6134 481
= 11358 11359
+ 6145 586
+ 6155 501
= 11361 11362
imp 11363 44
imp 11360 11364
imp 11365 44
imp 11366 44
imp 6213 11367
imp 11368 44
imp 11369 44
all 11370
imp 11371 44
imp 11372 44
all 11373
imp 11374 44
imp 11375 44
all 11376
imp 11377 44
imp 11378 44
all 11379
imp 11380 44
imp 11381 1256
imp 11382 44
imp 11383 44
imp 11357 11384
imp 11385 44
imp 11386 44
imp 1030 11387
imp 11388 44
imp 11389 44
imp 7335 11390
imp 11391 44
imp 11392 44
imp 925 11393
imp 11394 44
imp 11395 44
imp 6119 11396
imp 11397 44
imp 11398 44
imp 7269 11399
imp 11400 44
imp 11401 44
imp 860 11402
imp 11403 44
+ 1296 102
= 1287 11405
imp 11406 44
imp 11404 11407
all 11408
all 11409
all 11410
all 11411
all 11412
all 11413
all 11414
all 11415
all 11416
all 11417
all 11418
all 11419
all 11420
all 11421
all 11422
all 11423
all 11424
all 11425
all 11426
= 886 6348
imp 11428 44
imp 6346 11429
imp 11430 44
imp 11431 44
all 11432
imp 11433 44
imp 11434 44
all 11435
imp 11436 44
imp 11437 44
all 11438
imp 11439 44
imp 11440 44
all 11441
imp 11442 44
imp 11443 44
+ 7015 496
+ 7500 11445
+ 7498 11446
+ 11447 0
+ 7005 506
+ 7509 11449
+ 7507 11450
+ 11451 117
= 11448 11452
+ 6987 483
+ 11454 7521
+ 11455 11445
+ 7518 11456
+ 11457 0
+ 6995 474
+ 11459 7532
+ 11460 11449
+ 7529 11461
+ 11462 0
= 11458 11463
imp 11464 44
imp 11453 11465
imp 11466 44
imp 11467 44
all 11468
imp 11469 44
imp 11470 44
all 11471
imp 11472 44
imp 11473 44
all 11474
imp 11475 44
imp 11476 44
all 11477
imp 11478 44
imp 11479 44
all 11480
imp 11481 44
imp 11482 44
all 11483
imp 11484 44
imp 11485 44
all 11486
imp 11487 44
imp 11488 44
all 11489
imp 11490 44
+ 7593 414
+ 7595 407
= 11492 11493
+ 7599 490
+ 7602 412
= 11495 11496
imp 11497 44
imp 11494 11498
imp 11499 44
imp 11500 44
imp 7592 11501
imp 11502 44
imp 11503 44
all 11504
imp 11505 44
imp 11506 44
all 11507
imp 11508 44
imp 11509 44
all 11510
imp 11511 44
imp 11512 44
all 11513
imp 11514 44
* 189 4621
* 4621 189
+ 11516 11517
+ 6449 11518
+ 11519 17
+ 5921 532
+ 6454 11521
+ 11522 62
= 11520 11523
* 4918 189
+ 6458 11525
* 189 4918
+ 6460 11527
+ 11526 11528
+ 11529 11518
+ 11530 1
* 5215 189
+ 6191 11532
* 189 5215
+ 11534 6190
+ 11533 11535
+ 11536 11521
+ 11537 5
= 11531 11538
imp 11539 44
imp 11524 11540
imp 11541 44
+ 5852 592
+ 6387 11543
+ 11544 511
+ 5842 601
+ 6395 11546
+ 11547 481
= 11545 11548
+ 5824 579
+ 11550 6405
+ 11551 11543
+ 11552 586
+ 5832 571
+ 11554 6415
+ 11555 11546
+ 11556 501
= 11553 11557
imp 11558 44
imp 11549 11559
imp 11560 44
imp 11561 44
imp 11542 11562
imp 11563 44
imp 11564 44
all 11565
imp 11566 44
imp 11567 44
all 11568
imp 11569 44
imp 11570 44
all 11571
imp 11572 44
imp 11573 44
all 11574
imp 11575 44
imp 11576 1256
imp 11577 44
imp 11578 44
imp 11515 11579
imp 11580 44
imp 11581 44
imp 1030 11582
imp 11583 44
imp 11584 44
imp 11491 11585
imp 11586 44
imp 11587 44
imp 925 11588
imp 11589 44
imp 11590 44
imp 11444 11591
imp 11592 44
imp 11593 44
imp 7477 11594
imp 11595 44
imp 11596 44
imp 860 11597
imp 11598 44
+ 1296 192
= 1287 11600
imp 11601 44
imp 11599 11602
all 11603
all 11604
all 11605
all 11606
all 11607
all 11608
all 11609
all 11610
all 11611
all 11612
all 11613
all 11614
all 11615
all 11616
all 11617
all 11618
all 11619
all 11620
all 11621
all 11622
imp 6652 889
imp 11624 44
imp 11625 44
all 11626
imp 11627 44
imp 11628 44
all 11629
imp 11630 44
imp 11631 44
all 11632
imp 11633 44
imp 11634 44
all 11635
imp 11636 44
imp 11637 44
+ 7770 931
+ 7768 11639
+ 11640 0
+ 7778 940
+ 7776 11642
+ 11643 117
= 11641 11644
+ 950 7788
+ 11646 931
+ 7786 11647
+ 11648 0
+ 961 7798
+ 11650 940
+ 7796 11651
+ 11652 0
= 11649 11653
imp 11654 44
imp 11645 11655
imp 11656 44
imp 11657 44
all 11658
imp 11659 44
imp 11660 44
all 11661
imp 11662 44
imp 11663 44
all 11664
imp 11665 44
imp 11666 44
all 11667
imp 11668 44
imp 11669 44
all 11670
imp 11671 44
imp 11672 44
all 11673
imp 11674 44
imp 11675 44
all 11676
imp 11677 44
imp 11678 44
all 11679
imp 11680 44
+ 7859 414
+ 7861 407
= 11682 11683
+ 7865 490
+ 7868 412
= 11685 11686
imp 11687 44
imp 11684 11688
imp 11689 44
imp 11690 44
imp 7858 11691
imp 11692 44
imp 11693 44
all 11694
imp 11695 44
imp 11696 44
all 11697
imp 11698 44
imp 11699 44
all 11700
imp 11701 44
imp 11702 44
all 11703
imp 11704 44
+ 6753 1087
+ 11706 17
+ 6758 1091
+ 11708 62
= 11707 11709
+ 7902 11532
+ 7904 11534
+ 11711 11712
+ 11713 1087
+ 11714 1
* 5521 189
+ 7639 11716
* 189 5521
+ 11718 7641
+ 11717 11719
+ 11720 1091
+ 11721 5
= 11715 11722
imp 11723 44
imp 11710 11724
imp 11725 44
+ 6691 1114
+ 11727 511
+ 6699 1118
+ 11729 481
= 11728 11730
+ 1122 6709
+ 11732 1114
+ 11733 586
+ 1127 6719
+ 11735 1118
+ 11736 501
= 11734 11737
imp 11738 44
imp 11731 11739
imp 11740 44
imp 11741 44
imp 11726 11742
imp 11743 44
imp 11744 44
all 11745
imp 11746 44
imp 11747 44
all 11748
imp 11749 44
imp 11750 44
all 11751
imp 11752 44
imp 11753 44
all 11754
imp 11755 44
imp 11756 1256
imp 11757 44
imp 11758 44
imp 11705 11759
imp 11760 44
imp 11761 44
imp 1030 11762
imp 11763 44
imp 11764 44
imp 11681 11765
imp 11766 44
imp 11767 44
imp 925 11768
imp 11769 44
imp 11770 44
imp 11638 11771
imp 11772 44
imp 11773 44
imp 7750 11774
imp 11775 44
imp 11776 44
imp 860 11777
imp 11778 44
+ 1296 194
= 1287 11780
imp 11781 44
imp 11779 11782
all 11783
all 11784
all 11785
all 11786
all 11787
all 11788
all 11789
all 11790
all 11791
all 11792
all 11793
all 11794
all 11795
all 11796
all 11797
all 11798
all 11799
all 11800
all 11801
all 11802
all 11803
= 883 6947
imp 11805 889
imp 11806 44
imp 11807 44
all 11808
imp 11809 44
imp 11810 44
all 11811
imp 11812 44
imp 11813 44
all 11814
imp 11815 44
imp 11816 44
all 11817
imp 11818 44
imp 11819 44
+ 8032 279
+ 11821 931
+ 8031 11822
+ 11823 0
+ 8040 261
+ 11825 940
+ 8039 11826
+ 11827 117
= 11824 11828
+ 8050 230
+ 950 11830
+ 11831 931
+ 8049 11832
+ 11833 0
+ 8060 246
+ 961 11835
+ 11836 940
+ 8059 11837
+ 11838 0
= 11834 11839
imp 11840 44
imp 11829 11841
imp 11842 44
imp 11843 44
all 11844
imp 11845 44
imp 11846 44
all 11847
imp 11848 44
imp 11849 44
all 11850
imp 11851 44
imp 11852 44
all 11853
imp 11854 44
imp 11855 44
all 11856
imp 11857 44
imp 11858 44
all 11859
imp 11860 44
imp 11861 44
all 11862
imp 11863 44
imp 11864 44
all 11865
imp 11866 44
+ 8123 414
+ 8126 407
= 11868 11869
+ 8131 490
+ 8135 412
= 11871 11872
imp 11873 44
imp 11870 11874
imp 11875 44
imp 11876 44
imp 8121 11877
imp 11878 44
imp 11879 44
all 11880
imp 11881 44
imp 11882 44
all 11883
imp 11884 44
imp 11885 44
all 11886
imp 11887 44
imp 11888 44
all 11889
imp 11890 44
+ 7049 446
+ 11892 1087
+ 11893 17
+ 8167 8165
+ 11895 1091
+ 11896 62
= 11894 11897
+ 8172 1095
+ 8174 1097
+ 11899 11900
+ 11901 1087
+ 11902 1
* 5820 189
+ 439 11904
* 189 5820
+ 11906 438
+ 11905 11907
+ 11908 1091
+ 11909 5
= 11903 11910
imp 11911 44
imp 11898 11912
imp 11913 44
+ 6987 503
+ 11915 1114
+ 11916 511
+ 6995 493
+ 11918 1118
+ 11919 481
= 11917 11920
+ 7005 477
+ 1122 11922
+ 11923 1114
+ 11924 586
+ 7015 486
+ 1127 11926
+ 11927 1118
+ 11928 501
= 11925 11929
imp 11930 44
imp 11921 11931
imp 11932 44
imp 11933 44
imp 11914 11934
imp 11935 44
imp 11936 44
all 11937
imp 11938 44
imp 11939 44
all 11940
imp 11941 44
imp 11942 44
all 11943
imp 11944 44
imp 11945 44
all 11946
imp 11947 44
imp 11948 1256
imp 11949 44
imp 11950 44
imp 11891 11951
imp 11952 44
imp 11953 44
imp 1030 11954
imp 11955 44
imp 11956 44
imp 11867 11957
imp 11958 44
imp 11959 44
imp 925 11960
imp 11961 44
imp 11962 44
imp 11820 11963
imp 11964 44
imp 11965 44
imp 8011 11966
imp 11967 44
imp 11968 44
imp 860 11969
imp 11970 44
+ 1296 187
= 1287 11972
imp 11973 44
imp 11971 11974
all 11975
all 11976
all 11977
all 11978
all 11979
all 11980
all 11981
all 11982
all 11983
all 11984
all 11985
all 11986
all 11987
all 11988
all 11989
all 11990
all 11991
all 11992
all 11993
all 11994
all 11995
all 11996
+ 8289 932
+ 11998 0
+ 8294 941
+ 12000 117
= 11999 12001
+ 8301 953
+ 12003 0
+ 8307 964
+ 12005 0
= 12004 12006
imp 12007 44
imp 12002 12008
imp 12009 44
imp 12010 44
all 12011
imp 12012 44
imp 12013 44
all 12014
imp 12015 44
imp 12016 44
all 12017
imp 12018 44
imp 12019 44
all 12020
imp 12021 44
imp 12022 44
all 12023
imp 12024 44
imp 12025 44
all 12026
imp 12027 44
imp 12028 44
all 12029
imp 12030 44
imp 12031 44
all 12032
imp 12033 44
+ 8368 414
+ 8372 407
= 12035 12036
+ 8378 490
+ 8383 412
= 12038 12039
imp 12040 44
imp 12037 12041
imp 12042 44
imp 12043 44
imp 8365 12044
imp 12045 44
imp 12046 44
all 12047
imp 12048 44
imp 12049 44
all 12050
imp 12051 44
imp 12052 44
all 12053
imp 12054 44
imp 12055 44
all 12056
imp 12057 44
imp 12058 1259
imp 12059 44
imp 12060 44
imp 1030 12061
imp 12062 44
imp 12063 44
imp 12034 12064
imp 12065 44
imp 12066 44
imp 925 12067
imp 12068 44
imp 12069 44
imp 904 12070
imp 12071 44
imp 12072 44
imp 8285 12073
imp 12074 44
imp 12075 44
imp 860 12076
imp 12077 44
+ 1296 189
= 1287 12079
imp 12080 44
imp 12078 12081
all 12082
all 12083
all 12084
all 12085
all 12086
all 12087
all 12088
all 12089
all 12090
all 12091
all 12092
all 12093
all 12094
all 12095
all 12096
all 12097
all 12098
all 12099
all 12100
all 12101
all 12102
all 12103
all 12104
= 864 8452
imp 12106 44
imp 8451 12107
imp 12108 44
imp 12109 44
all 12110
imp 12111 44
imp 12112 44
all 12113
imp 12114 44
imp 12115 44
all 12116
imp 12117 44
imp 12118 44
all 12119
imp 12120 44
imp 12121 44
+ 8056 927
+ 8472 12123
+ 12124 932
+ 12125 0
+ 8046 936
+ 8478 12127
+ 12128 941
+ 12129 117
= 12126 12130
+ 8029 945
+ 12132 8486
+ 12133 12123
+ 12134 953
+ 12135 0
+ 8037 956
+ 12137 8493
+ 12138 12127
+ 12139 964
+ 12140 0
= 12136 12141
imp 12142 44
imp 12131 12143
imp 12144 44
imp 12145 44
all 12146
imp 12147 44
imp 12148 44
all 12149
imp 12150 44
imp 12151 44
all 12152
imp 12153 44
imp 12154 44
all 12155
imp 12156 44
imp 12157 44
all 12158
imp 12159 44
imp 12160 44
all 12161
imp 12162 44
imp 12163 44
all 12164
imp 12165 44
imp 12166 44
all 12167
imp 12168 44
* 163 6983
* 6983 163
+ 12170 12171
+ 8527 12172
+ 12173 17
+ 8094 435
+ 8535 12175
+ 12176 62
= 12174 12177
* 7270 163
+ 8540 12179
* 163 7270
+ 8543 12181
+ 12180 12182
+ 12183 12172
+ 12184 1
* 7495 163
+ 8343 12186
* 163 7495
+ 12188 8342
+ 12187 12189
+ 12190 12175
+ 12191 5
= 12185 12192
imp 12193 44
imp 12178 12194
imp 12195 44
+ 8060 496
+ 8561 12197
+ 12198 414
+ 8050 506
+ 8566 12200
+ 12201 407
= 12199 12202
+ 8032 483
+ 12204 8573
+ 12205 12197
+ 12206 490
+ 8040 474
+ 12208 8579
+ 12209 12200
+ 12210 412
= 12207 12211
imp 12212 44
imp 12203 12213
imp 12214 44
imp 12215 44
imp 12196 12216
imp 12217 44
imp 12218 44
all 12219
imp 12220 44
imp 12221 44
all 12222
imp 12223 44
imp 12224 44
all 12225
imp 12226 44
imp 12227 44
all 12228
imp 12229 44
imp 12230 1259
imp 12231 44
imp 12232 44
imp 1030 12233
imp 12234 44
imp 12235 44
imp 12169 12236
imp 12237 44
imp 12238 44
imp 925 12239
imp 12240 44
imp 12241 44
imp 904 12242
imp 12243 44
imp 12244 44
imp 12122 12245
imp 12246 44
imp 12247 44
imp 860 12248
imp 12249 44
+ 1296 166
= 1287 12251
imp 12252 44
imp 12250 12253
all 12254
all 12255
all 12256
all 12257
all 12258
all 12259
all 12260
all 12261
all 12262
all 12263
all 12264
all 12265
all 12266
all 12267
all 12268
all 12269
all 12270
all 12271
all 12272
all 12273
all 12274
all 12275
all 12276
all 12277
imp 8650 867
imp 12279 44
imp 12280 44
all 12281
imp 12282 44
imp 12283 44
all 12284
imp 12285 44
imp 12286 44
all 12287
imp 12288 44
imp 12289 44
all 12290
imp 12291 44
imp 12292 44
+ 8668 928
+ 12294 932
+ 12295 0
+ 8673 937
+ 12297 941
+ 12298 117
= 12296 12299
+ 946 8679
+ 12301 928
+ 12302 953
+ 12303 0
+ 957 8685
+ 12305 937
+ 12306 964
+ 12307 0
= 12304 12308
imp 12309 44
imp 12300 12310
imp 12311 44
imp 12312 44
all 12313
imp 12314 44
imp 12315 44
all 12316
imp 12317 44
imp 12318 44
all 12319
imp 12320 44
imp 12321 44
all 12322
imp 12323 44
imp 12324 44
all 12325
imp 12326 44
imp 12327 44
all 12328
imp 12329 44
imp 12330 44
all 12331
imp 12332 44
imp 12333 44
all 12334
imp 12335 44
+ 8719 1034
+ 12337 17
+ 8724 1038
+ 12339 62
= 12338 12340
+ 8736 12186
+ 8738 12188
+ 12342 12343
+ 12344 1034
+ 12345 1
* 1395 163
+ 8549 12347
* 163 1395
+ 12349 8551
+ 12348 12350
+ 12351 1038
+ 12352 5
= 12346 12353
imp 12354 44
imp 12341 12355
imp 12356 44
+ 8749 931
+ 12358 414
+ 8753 940
+ 12360 407
= 12359 12361
+ 950 8758
+ 12363 931
+ 12364 490
+ 961 8763
+ 12366 940
+ 12367 412
= 12365 12368
imp 12369 44
imp 12362 12370
imp 12371 44
imp 12372 44
imp 12357 12373
imp 12374 44
imp 12375 44
all 12376
imp 12377 44
imp 12378 44
all 12379
imp 12380 44
imp 12381 44
all 12382
imp 12383 44
imp 12384 44
all 12385
imp 12386 44
imp 12387 1259
imp 12388 44
imp 12389 44
imp 1030 12390
imp 12391 44
imp 12392 44
imp 12336 12393
imp 12394 44
imp 12395 44
imp 925 12396
imp 12397 44
imp 12398 44
imp 904 12399
imp 12400 44
imp 12401 44
imp 12293 12402
imp 12403 44
imp 12404 44
imp 860 12405
imp 12406 44
+ 1296 168
= 1287 12408
imp 12409 44
imp 12407 12410
all 12411
all 12412
all 12413
all 12414
all 12415
all 12416
all 12417
all 12418
all 12419
all 12420
all 12421
all 12422
all 12423
all 12424
all 12425
all 12426
all 12427
all 12428
all 12429
all 12430
all 12431
all 12432
all 12433
all 12434
all 12435
= 861 8833
imp 12437 867
imp 12438 44
imp 12439 44
all 12440
imp 12441 44
imp 12442 44
all 12443
imp 12444 44
imp 12445 44
all 12446
imp 12447 44
imp 12448 44
all 12449
imp 12450 44
imp 12451 44
+ 8851 271
+ 12453 928
+ 12454 932
+ 12455 0
+ 8856 253
+ 12457 937
+ 12458 941
+ 12459 117
= 12456 12460
+ 8862 221
+ 946 12462
+ 12463 928
+ 12464 953
+ 12465 0
+ 8868 239
+ 957 12467
+ 12468 937
+ 12469 964
+ 12470 0
= 12466 12471
imp 12472 44
imp 12461 12473
imp 12474 44
imp 12475 44
all 12476
imp 12477 44
imp 12478 44
all 12479
imp 12480 44
imp 12481 44
all 12482
imp 12483 44
imp 12484 44
all 12485
imp 12486 44
imp 12487 44
all 12488
imp 12489 44
imp 12490 44
all 12491
imp 12492 44
imp 12493 44
all 12494
imp 12495 44
imp 12496 44
all 12497
imp 12498 44
+ 8902 379
+ 12500 1034
+ 12501 17
+ 8914 8912
+ 12503 1038
+ 12504 62
= 12502 12505
+ 8919 1042
+ 8921 1044
+ 12507 12508
+ 12509 1034
+ 12510 1
* 8028 163
+ 372 12512
* 163 8028
+ 12514 371
+ 12513 12515
+ 12516 1038
+ 12517 5
= 12511 12518
imp 12519 44
imp 12506 12520
imp 12521 44
+ 8930 279
+ 12523 931
+ 12524 414
+ 8934 261
+ 12526 940
+ 12527 407
= 12525 12528
+ 8939 230
+ 950 12530
+ 12531 931
+ 12532 490
+ 8944 246
+ 961 12534
+ 12535 940
+ 12536 412
= 12533 12537
imp 12538 44
imp 12529 12539
imp 12540 44
imp 12541 44
imp 12522 12542
imp 12543 44
imp 12544 44
all 12545
imp 12546 44
imp 12547 44
all 12548
imp 12549 44
imp 12550 44
all 12551
imp 12552 44
imp 12553 44
all 12554
imp 12555 44
imp 12556 1259
imp 12557 44
imp 12558 44
imp 1030 12559
imp 12560 44
imp 12561 44
imp 12499 12562
imp 12563 44
imp 12564 44
imp 925 12565
imp 12566 44
imp 12567 44
imp 904 12568
imp 12569 44
imp 12570 44
imp 12452 12571
imp 12572 44
imp 12573 44
imp 860 12574
imp 12575 44
+ 1296 161
= 1287 12577
imp 12578 44
imp 12576 12579
all 12580
all 12581
all 12582
all 12583
all 12584
all 12585
all 12586
all 12587
all 12588
all 12589
all 12590
all 12591
all 12592
all 12593
all 12594
all 12595
all 12596
all 12597
all 12598
all 12599
all 12600
all 12601
all 12602
all 12603
all 12604
all 12605
= 7 8028
imp 12607 44
all 12608
imp 12609 44
imp 12610 1328
spec 12611 1 1342
mp 1399 12612 1342
spec 1327 163 12613
spec 12606 161 12614
spec 12436 168 12615
spec 12278 166 12616
spec 12105 189 12617
spec 11997 187 12618
spec 11804 194 12619
spec 11623 192 12620
spec 11427 102 12621
spec 11333 104 12622
spec 11150 107 12623
spec 10979 109 12624
spec 10790 409 12625
spec 10673 407 12626
spec 10506 414 12627
spec 10348 412 12628
spec 10183 490 12629
spec 10060 481 12630
spec 9938 511 12631
spec 9818 501 12632
spec 9700 586 12633
spec 9603 212 12634
spec 9509 215 12635
spec 9418 222 12636
spec 9329 219 12637
spec 9262 62 12638
spec 9187 17 12639
spec 9117 5 12640
mp 695 12641 1342
mp 720 12642 1342
intro 12643
mp 695 1342 1342
intro 12645
intro 12646
mp 1400 1342 12647
intro 12648
dne 12649
mp 695 12644 12650
intro 12651
mp 1399 1342 1342
intro 12653
intro 12654
mp 1400 1342 12655
intro 12656
dne 12657
mp 1399 12652 12658
intro 12659
mp 1401 1342 1342
intro 12661
intro 12662
mp 1403 1342 12663
intro 12664
dne 12665
mp 1401 12660 12666
intro 12667
mp 720 1342 1342
intro 12669
intro 12670
mp 1403 1342 12671
intro 12672
dne 12673
mp 720 12668 12674
intro 12675
mp 1404 12676 1342
mp 44 1342 12677
intro 12678
gen 12679
mp 1406 1342 12680
intro 12681
dne 12682
mp 44 1342 12683
intro 12684
gen 12685
mp 1409 1342 12686
intro 12687
dne 12688
mp 44 1342 12689
intro 12690
gen 12691
mp 1412 1342 12692
intro 12693
dne 12694
mp 44 1342 12695
intro 12696
gen 12697
mp 1415 1342 12698
intro 12699
dne 12700
mp 44 1342 12701
intro 12702
gen 12703
mp 1418 1342 12704
intro 12705
dne 12706
mp 44 1342 12707
intro 12708
gen 12709
mp 1421 1342 12710
intro 12711
dne 12712
mp 44 1342 12713
intro 12714
gen 12715
mp 1424 1342 12716
intro 12717
dne 12718
mp 44 1342 12719
intro 12720
gen 12721
mp 1427 1342 12722
intro 12723
dne 12724
mp 44 1342 12725
intro 12726
gen 12727
mp 1430 1342 12728
intro 12729
dne 12730
mp 44 1342 12731
intro 12732
gen 12733
mp 1433 1342 12734
intro 12735
dne 12736
mp 44 1342 12737
intro 12738
gen 12739
mp 1436 1342 12740
intro 12741
dne 12742
mp 44 1342 12743
intro 12744
gen 12745
mp 1439 1342 12746
intro 12747
dne 12748
mp 44 1342 12749
intro 12750
gen 12751
mp 1442 1342 12752
intro 12753
dne 12754
mp 44 1342 12755
intro 12756
gen 12757
mp 1445 1342 12758
intro 12759
dne 12760
mp 44 1342 12761
intro 12762
gen 12763
mp 1448 1342 12764
intro 12765
dne 12766
mp 44 1342 12767
intro 12768
gen 12769
mp 1451 1342 12770
intro 12771
dne 12772
mp 44 1342 12773
intro 12774
gen 12775
mp 1454 1342 12776
intro 12777
dne 12778
mp 44 1342 12779
intro 12780
gen 12781
mp 1457 1342 12782
intro 12783
dne 12784
mp 44 1342 12785
intro 12786
gen 12787
mp 1460 1342 12788
intro 12789
dne 12790
mp 44 1342 12791
intro 12792
gen 12793
mp 1463 1342 12794
intro 12795
dne 12796
mp 44 1342 12797
intro 12798
gen 12799
mp 1466 1342 12800
intro 12801
dne 12802
mp 44 1342 12803
intro 12804
gen 12805
mp 1469 1342 12806
intro 12807
dne 12808
mp 44 1342 12809
intro 12810
gen 12811
mp 1472 1342 12812
intro 12813
dne 12814
mp 44 1342 12815
intro 12816
gen 12817
mp 1475 1342 12818
intro 12819
dne 12820
mp 44 1342 12821
intro 12822
gen 12823
mp 1478 1342 12824
intro 12825
dne 12826
mp 44 1342 12827
intro 12828
gen 12829
mp 1481 1342 12830
intro 12831
dne 12832
mp 44 1342 12833
intro 12834
gen 12835
mp 1484 1342 12836
intro 12837
dne 12838
mp 44 1342 12839
intro 12840
gen 12841
mp 1487 1342 12842
intro 12843
dne 12844
mp 44 1342 12845
intro 12846
gen 12847
mp 1490 9047 12848
intro 12849
dne 12850
intro 12851
intro 12852
gen 12853
gen 12854
gen 12855
gen 12856
gen 12857
gen 12858
gen 12859
gen 12860
gen 12861
gen 12862
gen 12863
gen 12864
gen 12865
gen 12866
gen 12867
gen 12868
gen 12869
gen 12870
gen 12871
gen 12872
gen 12873
gen 12874
gen 12875
gen 12876
gen 12877
gen 12878
gen 12879
gen 12880
intro 12881
= 7 62
imp 12883 44
all 12884
imp 12885 44
= 7 219
imp 12887 44
all 12888
imp 12889 44
imp 12890 1328
spec 12891 1 1342
= 25 62
imp 12893 44
all 12894
imp 12895 44
= 94 62
imp 12897 44
all 12898
imp 12899 44
imp 71 1367
imp 12900 12901
spec 1382 5 1383
spec 12902 17 12903
mp 853 12904 1342
= 94 1370
imp 12906 44
all 12907
imp 12908 44
= 1371 6
imp 12910 44
all 12911
imp 12912 44
imp 12913 71
spec 100 5 1342
spec 12914 17 12915
mp 12909 12916 1342
mp 12896 12905 12917
mp 12886 12892 12918
intro 12919
gen 12920
mp 1330 12882 12921
intro 12922
gen 12923
intro 12924
gen 12925
mp 1351 1394 12926
mp 1331 1348 12927
intro 12928
intro 12929
intro 1342
mp 849 12930 12931
intro 12932
+ 17 117
+ 12934 1
+ 5 117
= 12935 12936
imp 12937 44
all 12938
imp 12939 44
+ 219 5
+ 12941 1
= 12942 18
imp 12943 44
all 12944
imp 12945 44
+ 219 1
= 12947 17
imp 12948 44
all 12949
imp 12950 44
imp 12946 12951
all 12952
spec 85 5 1342
spec 12953 1 12954
spec 83 117 12955
= 94 12936
imp 12957 44
all 12958
imp 12959 44
= 12935 93
imp 12961 44
all 12962
imp 12963 44
+ 62 117
+ 12965 1
= 12966 1370
imp 12967 44
all 12968
imp 12969 44
= 12966 5
imp 12971 44
all 12972
imp 12973 44
imp 1379 12974
imp 12970 12975
+ 1 117
+ 219 117
+ 12978 1
= 12979 17
imp 12980 44
all 12981
imp 12982 44
= 12979 5
imp 12984 44
all 12985
imp 12986 44
imp 58 12987
imp 12983 12988
all 12989
spec 75 12936 1342
spec 12990 6 12991
spec 12976 12977 12992
= 12936 6
= 12934 1
imp 12995 12974
spec 60 12936 1342
spec 12996 6 12997
+ 117 5
= 1 93
= 93 1
= 25 37
spec 15 5 1342
spec 13002 117 13003
= 1 12934
+ 5 0
s 13006
+ 17 0
s 13008
= 13009 1341
add0 5
law 13011
refl 13007
law 13013
subst 13010 13006 5 13012 13014
addS 5 0
law 13016
subst 12995 13007 6 13015 13017
refl 12936
law 13019
subst 13005 12936 6 13018 13020
subst 13001 12936 12999 13004 13021
refl 6
law 13023
subst 13000 6 12999 13022 13024
subst 12995 12999 6 13025 13004
mp 12994 12998 13026
mp 12964 12993 13027
= 7 12936
imp 13029 44
all 13030
imp 13031 44
= 1371 93
imp 13033 44
all 13034
imp 13035 44
imp 1367 1379
imp 13036 13037
s 219
+ 13039 1
= 13040 17
imp 13041 44
all 13042
imp 13043 44
= 13040 5
imp 13045 44
all 13046
imp 13047 44
imp 58 13048
imp 13044 13049
all 13050
spec 75 6 1342
spec 13051 1341 13052
spec 13038 12977 13053
mp 98 13054 1342
= 1341 12977
= 6 1
imp 13057 1367
spec 60 1341 1342
spec 13058 12977 13059
+ 117 1
= 1 12936
spec 15 1 1342
spec 14 117 13063
refl 12977
law 13065
subst 13062 12977 13061 13064 13066
= 12936 1
+ 1 0
s 13069
= 13007 1341
add0 1
law 13072
refl 13070
law 13074
subst 13071 13069 1 13073 13075
addS 1 0
law 13077
subst 13068 13070 1341 13076 13078
subst 13062 12977 1341 13079 13066
subst 13057 12977 13061 13064 13080
subst 13057 13061 12977 13067 13081
mp 13056 13060 13082
mp 13032 13055 13083
mp 12960 13028 13084
mp 12940 12956 13085
intro 13086
gen 13087
gen 13088
mp 101 12933 13089
intro 13090
= 1341 0
nz 1
law 13093
+ 5 1341
= 13095 13006
+ 1 6
= 13097 13069
= 6 0
imp 13098 13099
+ 1 93
= 13101 13
= 93 5
imp 13102 13103
all 13104
spec 41 1341 1342
spec 13105 0 13106
spec 13100 5 13107
+ 17 6
= 13109 1
+ 93 5
= 13111 1
= 1 13008
refl 13006
law 13114
subst 13113 13006 5 13012 13115
subst 13112 5 13006 13116 1342
+ 117 13
= 1 13111
+ 12999 1
+ 117 17
+ 13121 5
= 13122 1
+ 117 8
+ 117 18
= 13125 13061
spec 13002 1 13003
refl 13124
law 13128
subst 13126 8 13 13127 13129
+ 13121 1
+ 117 25
= 13131 13132
= 13120 13124
all 13134
spec 23 117 1342
spec 13135 5 13136
spec 13133 1 13137
subst 13123 13124 13118 13130 13138
= 13111 13
refl 7
law 13141
subst 13140 6 12999 13022 13142
subst 13112 13120 13118 13139 13143
subst 13119 7 13118 13144 13142
+ 5 13061
+ 17 12999
= 13147 1
+ 17 13061
= 13149 13132
+ 62 8
+ 5 63
= 13151 13152
all 13153
spec 29 5 1342
spec 13154 117 13155
spec 13150 1 13156
subst 13148 13124 13118 13130 13157
= 13109 25
refl 13095
law 13160
subst 13159 1341 13061 13081 13161
subst 13110 13146 13118 13158 13162
subst 13110 13118 7 13145 13163
subst 13110 7 13006 13117 13164
mp 13096 13108 13165
mp 13092 13094 13166
mp 44 1342 13167
intro 13168
gen 13169
mp 89 1342 13170
intro 13171
dne 13172
intro 13173
gen 13174
mp 92 13091 13175
intro 13176
= 12947 62
imp 13178 44
all 13179
imp 13180 44
spec 13179 1 1342
+ 63 5
= 13183 18
= 12942 63
= 12941 62
imp 13185 13186
+ 222 17
+ 13188 1
= 13189 8
= 13188 5
imp 13190 13191
all 13192
spec 35 63 1342
spec 13193 17 13194
spec 13187 5 13195
+ 12941 17
= 13197 1
+ 5 62
+ 1 13199
+ 219 17
+ 13201 5
= 1 13202
= 13202 1
+ 13199 1
+ 17 219
+ 13206 5
= 13207 1
+ 1 62
+ 5 13209
spec 13154 1 13155
spec 27 62 13211
+ 17 12941
= 13213 25
+ 1 219
= 12947 13215
spec 15 62 1342
spec 13216 1 13217
refl 13152
law 13219
subst 13214 63 13209 13218 13220
+ 13206 1
+ 17 12947
= 13222 13223
= 78 13151
all 13225
spec 23 5 1342
spec 13226 62 13227
spec 13224 1 13228
subst 13208 13152 13210 13221 13229
subst 13208 13210 13200 13212 13230
= 13202 13
spec 13216 5 13217
refl 78
law 13234
subst 13232 77 13199 13233 13235
subst 13204 13205 13200 13231 13236
subst 13203 78 13200 13237 13235
+ 13209 5
+ 5 219
+ 13240 17
= 13241 1
+ 1 77
+ 5 13201
= 13244 8
refl 13243
law 13246
subst 13245 77 13199 13233 13247
+ 13240 1
+ 5 12947
= 13249 13250
spec 23 1 1342
spec 22 62 13252
spec 13251 5 13253
subst 13242 13243 13200 13248 13254
= 13197 37
refl 13183
law 13257
subst 13256 63 13209 13218 13258
subst 13198 13239 13200 13255 13259
subst 13198 13200 78 13238 13260
subst 13198 78 18 1342 13261
mp 13184 13196 13262
mp 64 13182 13263
intro 13264
mp 13181 1342 13265
intro 13266
gen 13267
mp 81 1342 13268
intro 13269
dne 13270
intro 13271
gen 13272
gen 13273
gen 13274
mp 86 13177 13275
intro 13276
+ 222 1
= 13278 62
imp 13279 44
all 13280
imp 13281 44
+ 219 8
= 13283 17
spec 13280 8 1342
+ 222 18
= 13286 1
= 1 62
= 1 12941
refl 63
law 13290
subst 13289 63 17 1342 13291
refl 17
law 13293
subst 13288 17 63 13292 13294
= 13286 13
= 1 219
= 1 13188
refl 12941
law 13299
subst 13298 12941 62 1342 13300
refl 62
law 13302
subst 13297 62 12941 13301 13303
+ 1 13240
+ 13188 5
= 1 13306
= 13306 1
+ 17 222
+ 13309 5
= 13310 1
+ 5 13215
spec 27 219 13211
+ 222 5
+ 17 13314
= 13315 25
+ 1 222
= 13278 13317
spec 15 219 1342
spec 13318 1 13319
refl 13250
law 13321
subst 13316 12947 13215 13320 13322
+ 13309 1
+ 17 13278
= 13324 13325
spec 13226 219 13227
spec 13326 1 13327
subst 13311 13250 13312 13323 13328
subst 13311 13312 13305 13313 13329
= 13306 13
spec 13318 5 13319
refl 12942
law 13333
subst 13331 12941 13240 13332 13334
subst 13308 13249 13305 13330 13335
subst 13307 12942 13305 13336 13334
+ 219 13
+ 5 17
+ 222 13339
= 13340 1
+ 1 12941
+ 5 13188
= 13343 8
refl 13342
law 13345
subst 13344 12941 13240 13332 13346
+ 222 8
+ 5 13278
= 13348 13349
+ 215 8
+ 215 1
+ 5 13352
= 13351 13353
all 13354
spec 29 219 1342
spec 13355 1 13356
spec 13350 5 13357
subst 13341 13342 13305 13347 13358
= 13286 13278
refl 13283
law 13361
subst 13360 8 13 13127 13362
subst 13287 13338 13305 13359 13363
subst 13287 13305 12942 13337 13364
subst 13296 12941 62 13304 13365
subst 13287 63 17 13295 13366
mp 13284 13285 13367
intro 13368
mp 13282 1342 13369
intro 13370
gen 13371
mp 66 1342 13372
intro 13373
dne 13374
mp 12951 1342 13375
intro 13376
gen 13377
mp 66 1342 13378
intro 13379
dne 13380
intro 13381
intro 13382
gen 13383
gen 13384
gen 13385
mp 76 13277 13386
intro 13387
= 13006 1
spec 56 0 1342
= 13008 1
subst 13391 5 1 1342 13012
mp 13389 13390 13392
intro 13393
intro 13394
gen 13395
gen 13396
mp 61 13388 13397
intro 13398
spec 50 1 1342
spec 3 1 1342
mp 3 13400 13401
intro 13402
gen 13403
mp 53 13399 13404
intro 13405
= 13069 1
spec 45 0 1342
mp 13407 13408 13073
intro 13409
gen 13410
mp 48 13406 13411
intro 13412
= 63 25
= 62 17
imp 13414 13415
= 12947 8
= 219 5
imp 13417 13418
all 13419
spec 35 17 1342
spec 13420 5 13421
spec 13416 1 13422
= 77 1
= 13199 1
spec 14 5 13063
subst 13425 13 8 13426 1342
= 63 13209
spec 15 17 1342
spec 13428 1 13429
subst 13424 37 8 13427 13430
mp 31 13423 13431
intro 13432
gen 13433
gen 13434
gen 13435
mp 42 13413 13436
intro 13437
+ 17 1341
= 13439 13095
imp 13440 32
imp 33 13441
all 13442
= 13006 13069
imp 13444 54
ind 33
= 17 1
subst 13391 13069 1 13073 1342
subst 13447 13006 1 13448 13116
intro 13449
mp 13445 13446 13450
s 25
= 13452 9
inj 25 8
law 13454
s 77
= 13456 1
+ 62 6
= 13458 1
addS 5 1
law 13460
subst 13459 13095 9 13461 1342
= 1 13458
addS 17 1
law 13464
refl 13439
law 13466
subst 13463 13439 13452 13465 13467
subst 13457 13439 9 13462 13468
mp 13453 13455 13469
mp 31 1342 13470
intro 13471
intro 13472
gen 13473
mp 13443 13451 13474
gen 13475
gen 13476
mp 36 13438 13477
intro 13478
+ 62 18
= 13480 1
+ 62 17
+ 13482 5
= 13483 1
+ 13339 1
+ 17 62
+ 13486 1
+ 17 63
= 13487 13488
spec 13226 17 13227
spec 13489 1 13490
= 13483 13
spec 13428 5 13429
refl 19
law 13494
subst 13492 18 13339 13493 13495
subst 13484 13485 26 13491 13496
= 1 13483
+ 13482 1
+ 62 25
= 13499 13500
= 12942 13283
all 13502
spec 23 17 1342
spec 13503 5 13504
spec 13501 1 13505
subst 13498 19 20 13506 13495
subst 13481 19 26 13497 13507
gen 13508
gen 13509
gen 13510
mp 30 13479 13511
intro 13512
+ 18 1341
+ 17 13095
= 13514 13515
imp 21 13516
all 13517
+ 8 0
+ 5 13069
= 13519 13520
ind 21
+ 18 0
= 13523 1
= 18 25
= 1 13006
refl 13069
law 13527
subst 13526 13069 1 13073 13528
refl 8
law 13530
subst 13525 1 13069 13529 13531
add0 8
law 13533
subst 13524 8 13520 13532 13534
mp 13521 13522 13535
+ 13482 6
= 13537 1
s 19
s 13483
= 13540 1
s 20
s 13480
= 13543 1
+ 17 9
s 18
+ 62 13546
= 13547 63
= 1 13109
subst 13549 13095 9 13461 13161
refl 13545
law 13551
subst 13548 9 13095 13550 13552
= 1 13547
addS 17 8
law 13555
subst 13554 13545 13542 13556 13552
subst 13544 13545 13515 13553 13557
= 13540 1341
refl 13539
law 13560
subst 13559 19 20 1342 13561
subst 13541 13542 13515 13558 13562
addS 18 1
law 13564
subst 13538 13539 13515 13563 13565
intro 13566
gen 13567
mp 13518 13536 13568
gen 13569
gen 13570
mp 24 13513 13571
intro 13572
+ 1341 5
= 13095 13574
imp 14 13575
all 13576
= 13069 2
ind 14
+ 0 5
= 1 13580
refl 2
law 13582
subst 13581 2 1 13401 13583
subst 13389 1 2 13584 13073
mp 13578 13579 13585
= 13546 1
s 13
+ 6 17
= 1 13589
spec 11 1 1342
spec 10 5 13591
refl 13574
law 13593
subst 13590 13574 13588 13592 13594
= 13546 1341
refl 9
law 13597
subst 13596 8 13 1342 13598
subst 13587 13588 13574 13595 13599
subst 13110 9 13574 13600 13461
intro 13601
gen 13602
mp 13577 13586 13603
gen 13604
mp 16 13573 13605
intro 13606
+ 6 1341
s 13095
= 13608 13609
imp 10 13610
all 13611
+ 1341 0
= 13613 13070
ind 10
+ 6 0
= 13616 1
= 6 1341
refl 1341
law 13619
subst 13618 1 13069 13529 13620
add0 1341
law 13622
subst 13617 1341 13070 13621 13623
mp 13614 13615 13624
+ 93 6
= 13626 1
s 7
s 13111
= 13629 1
s 9
s 13546
= 13632 1341
refl 13631
law 13634
subst 13633 9 13095 13550 13635
= 13629 1341
refl 13628
law 13638
subst 13637 7 9 1342 13639
subst 13630 13631 13609 13636 13640
addS 6 1
law 13642
subst 13627 13628 13609 13641 13643
intro 13644
gen 13645
mp 13612 13625 13646
gen 13647
mp 12 13607 13648
intro 13649
+ 0 1341
= 13651 1341
imp 3 13652
all 13653
+ 0 0
= 13655 0
ind 3
add0 0
law 13658
mp 13656 13657 13659
+ 0 6
= 13661 1
s 2
s 13580
= 13664 1341
refl 13663
law 13666
subst 13665 2 1 1342 13667
addS 0 1
law 13669
subst 13662 13663 1341 13668 13670
intro 13671
gen 13672
mp 13654 13660 13673
mp 4 13650 13674"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((((n8 + 0) = (n9 + 0)) → (((n10 + 0) = (n11 + 0)) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n1) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n0)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n3) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n5) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n4)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n7) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n9) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n8)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n11) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + (((n33 * n4) + (n34 * n5)) + ((n36 * n6) + (n35 * n7)))) + 0) = (((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + (((n34 * n4) + (n33 * n5)) + ((n35 * n6) + (n36 * n7)))) + (Nat.succ 0))) → ((((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + ((((n33 * n6) + (n34 * n7)) + ((n35 * n4) + (n36 * n5))) + ((n36 * n6) + (n35 * n7)))) + 0) = ((((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + ((((n34 * n6) + (n33 * n7)) + ((n36 * n4) + (n35 * n5))) + ((n35 * n6) + (n36 * n7)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((n12 * n29) + (n13 * n30)) + ((n15 * n31) + (n14 * n32))) + 0) = ((((n13 * n29) + (n12 * n30)) + ((n14 * n31) + (n15 * n32))) + (Nat.succ 0))) → (((((((n12 * n31) + (n13 * n32)) + ((n14 * n29) + (n15 * n30))) + ((n15 * n31) + (n14 * n32))) + 0) = (((((n13 * n31) + (n12 * n32)) + ((n15 * n29) + (n14 * n30))) + ((n14 * n31) + (n15 * n32))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n30) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n29)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n32) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n31)) → False)) → False) → ((((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + n17) = ((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + n16)) → (((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + n19) = (((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n30) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n29)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n32) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n31)) → False)) → False) → ((((((((n29 * n4) + (n30 * n5)) + ((n32 * n6) + (n31 * n7))) + n21) = ((((n30 * n4) + (n29 * n5)) + ((n31 * n6) + (n32 * n7))) + n20)) → (((((((n29 * n6) + (n30 * n7)) + ((n31 * n4) + (n32 * n5))) + ((n32 * n6) + (n31 * n7))) + n23) = (((((n30 * n6) + (n29 * n7)) + ((n32 * n4) + (n31 * n5))) + ((n31 * n6) + (n32 * n7))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n30) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n29)) → (((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n32) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n31)) → False)) → False) → ((((((((n29 * n8) + (n30 * n9)) + ((n32 * n10) + (n31 * n11))) + n25) = ((((n30 * n8) + (n29 * n9)) + ((n31 * n10) + (n32 * n11))) + n24)) → (((((((n29 * n10) + (n30 * n11)) + ((n31 * n8) + (n32 * n9))) + ((n32 * n10) + (n31 * n11))) + n27) = (((((n30 * n10) + (n29 * n11)) + ((n32 * n8) + (n31 * n9))) + ((n31 * n10) + (n32 * n11))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n16 + n20) + (((n13 * n24) + (n12 * n25)) + ((n14 * n26) + (n15 * n27)))) = ((n17 + n21) + (((n12 * n24) + (n13 * n25)) + ((n15 * n26) + (n14 * n27))))) → ((((n18 + n22) + ((((n13 * n26) + (n12 * n27)) + ((n15 * n24) + (n14 * n25))) + ((n14 * n26) + (n15 * n27)))) = ((n19 + n23) + ((((n12 * n26) + (n13 * n27)) + ((n14 * n24) + (n15 * n25))) + ((n15 * n26) + (n14 * n27))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n8 * n8) + (n9 * n9)) + ((n9 * n10) + (n8 * n11))) + ((n10 * n10) + (n11 * n11))) + 0) = (((((n9 * n8) + (n8 * n9)) + ((n8 * n10) + (n9 * n11))) + ((n11 * n10) + (n10 * n11))) + n28)) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((∀ n37 : Nat, (((∀ n38 : Nat, (((∀ n39 : Nat, (((∀ n40 : Nat, (((∀ n41 : Nat, (((∀ n42 : Nat, (((∀ n43 : Nat, (((∀ n44 : Nat, (((∀ n45 : Nat, (((∀ n46 : Nat, (((∀ n47 : Nat, (((∀ n48 : Nat, (((∀ n49 : Nat, (((∀ n50 : Nat, (((∀ n51 : Nat, (((∀ n52 : Nat, (((∀ n53 : Nat, (((∀ n54 : Nat, (((∀ n55 : Nat, (((∀ n56 : Nat, (((∀ n57 : Nat, (((((((((n37 * n37) + (n38 * n38)) + ((n38 * n39) + (n37 * n40))) + ((n39 * n39) + (n40 * n40))) + 0) = (((((n38 * n37) + (n37 * n38)) + ((n37 * n39) + (n38 * n40))) + ((n40 * n39) + (n39 * n40))) + n57)) → (((((∀ n58 : Nat, ((((Nat.succ n57) + n58) = n28) → False)) → False) → ((((((((n37 + 0) = (n38 + 0)) → (((n39 + 0) = (n40 + 0)) → False)) → False) → False) → ((((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n30) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n29)) → (((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n32) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n34) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n33)) → (((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n36) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n35)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n38) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n37)) → (((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n40) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n39)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, (((∀ n62 : Nat, (((∀ n63 : Nat, (((∀ n64 : Nat, (((∀ n65 : Nat, (((((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + (((n62 * n33) + (n63 * n34)) + ((n65 * n35) + (n64 * n36)))) + 0) = (((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + (((n63 * n33) + (n62 * n34)) + ((n64 * n35) + (n65 * n36)))) + (Nat.succ 0))) → ((((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + ((((n62 * n35) + (n63 * n36)) + ((n64 * n33) + (n65 * n34))) + ((n65 * n35) + (n64 * n36)))) + 0) = ((((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + ((((n63 * n35) + (n62 * n36)) + ((n65 * n33) + (n64 * n34))) + ((n64 * n35) + (n65 * n36)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((n41 * n58) + (n42 * n59)) + ((n44 * n60) + (n43 * n61))) + 0) = ((((n42 * n58) + (n41 * n59)) + ((n43 * n60) + (n44 * n61))) + (Nat.succ 0))) → (((((((n41 * n60) + (n42 * n61)) + ((n43 * n58) + (n44 * n59))) + ((n44 * n60) + (n43 * n61))) + 0) = (((((n42 * n60) + (n41 * n61)) + ((n44 * n58) + (n43 * n59))) + ((n43 * n60) + (n44 * n61))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((((n29 * n29) + (n30 * n30)) + ((n32 * n31) + (n31 * n32))) + n59) = ((((n30 * n29) + (n29 * n30)) + ((n31 * n31) + (n32 * n32))) + n58)) → (((((((n29 * n31) + (n30 * n32)) + ((n31 * n29) + (n32 * n30))) + ((n32 * n31) + (n31 * n32))) + n61) = (((((n30 * n31) + (n29 * n32)) + ((n32 * n29) + (n31 * n30))) + ((n31 * n31) + (n32 * n32))) + n60)) → False)) → False) → ((((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + n46) = ((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + n45)) → (((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + n48) = (((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + n47)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((((n33 * n33) + (n34 * n34)) + ((n36 * n35) + (n35 * n36))) + n59) = ((((n34 * n33) + (n33 * n34)) + ((n35 * n35) + (n36 * n36))) + n58)) → (((((((n33 * n35) + (n34 * n36)) + ((n35 * n33) + (n36 * n34))) + ((n36 * n35) + (n35 * n36))) + n61) = (((((n34 * n35) + (n33 * n36)) + ((n36 * n33) + (n35 * n34))) + ((n35 * n35) + (n36 * n36))) + n60)) → False)) → False) → ((((((((n58 * n33) + (n59 * n34)) + ((n61 * n35) + (n60 * n36))) + n50) = ((((n59 * n33) + (n58 * n34)) + ((n60 * n35) + (n61 * n36))) + n49)) → (((((((n58 * n35) + (n59 * n36)) + ((n60 * n33) + (n61 * n34))) + ((n61 * n35) + (n60 * n36))) + n52) = (((((n59 * n35) + (n58 * n36)) + ((n61 * n33) + (n60 * n34))) + ((n60 * n35) + (n61 * n36))) + n51)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n58 : Nat, (((∀ n59 : Nat, (((∀ n60 : Nat, (((∀ n61 : Nat, ((((((((((n37 * n37) + (n38 * n38)) + ((n40 * n39) + (n39 * n40))) + n59) = ((((n38 * n37) + (n37 * n38)) + ((n39 * n39) + (n40 * n40))) + n58)) → (((((((n37 * n39) + (n38 * n40)) + ((n39 * n37) + (n40 * n38))) + ((n40 * n39) + (n39 * n40))) + n61) = (((((n38 * n39) + (n37 * n40)) + ((n40 * n37) + (n39 * n38))) + ((n39 * n39) + (n40 * n40))) + n60)) → False)) → False) → ((((((((n58 * n37) + (n59 * n38)) + ((n61 * n39) + (n60 * n40))) + n54) = ((((n59 * n37) + (n58 * n38)) + ((n60 * n39) + (n61 * n40))) + n53)) → (((((((n58 * n39) + (n59 * n40)) + ((n60 * n37) + (n61 * n38))) + ((n61 * n39) + (n60 * n40))) + n56) = (((((n59 * n39) + (n58 * n40)) + ((n61 * n37) + (n60 * n38))) + ((n60 * n39) + (n61 * n40))) + n55)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n45 + n49) + (((n42 * n53) + (n41 * n54)) + ((n43 * n55) + (n44 * n56)))) = ((n46 + n50) + (((n41 * n53) + (n42 * n54)) + ((n44 * n55) + (n43 * n56))))) → ((((n47 + n51) + ((((n42 * n55) + (n41 * n56)) + ((n44 * n53) + (n43 * n54))) + ((n43 * n55) + (n44 * n56)))) = ((n48 + n52) + ((((n41 * n55) + (n42 * n56)) + ((n43 * n53) + (n44 * n54))) + ((n44 * n55) + (n43 * n56))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((((n9 + 0) = (n10 + 0)) → (((n11 + 0) = (n12 + 0)) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n2) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n1)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n4) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n6) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n5)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n8) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n10) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n9)) → (((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n12) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((∀ n36 : Nat, (((((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + (((n33 * n5) + (n34 * n6)) + ((n36 * n7) + (n35 * n8)))) + 0) = (((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + (((n34 * n5) + (n33 * n6)) + ((n35 * n7) + (n36 * n8)))) + (Nat.succ 0))) → ((((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + ((((n33 * n7) + (n34 * n8)) + ((n35 * n5) + (n36 * n6))) + ((n36 * n7) + (n35 * n8)))) + 0) = ((((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + ((((n34 * n7) + (n33 * n8)) + ((n36 * n5) + (n35 * n6))) + ((n35 * n7) + (n36 * n8)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((n13 * n29) + (n14 * n30)) + ((n16 * n31) + (n15 * n32))) + 0) = ((((n14 * n29) + (n13 * n30)) + ((n15 * n31) + (n16 * n32))) + (Nat.succ 0))) → (((((((n13 * n31) + (n14 * n32)) + ((n15 * n29) + (n16 * n30))) + ((n16 * n31) + (n15 * n32))) + 0) = (((((n14 * n31) + (n13 * n32)) + ((n16 * n29) + (n15 * n30))) + ((n15 * n31) + (n16 * n32))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n1 * n1) + (n2 * n2)) + ((n4 * n3) + (n3 * n4))) + n30) = ((((n2 * n1) + (n1 * n2)) + ((n3 * n3) + (n4 * n4))) + n29)) → (((((((n1 * n3) + (n2 * n4)) + ((n3 * n1) + (n4 * n2))) + ((n4 * n3) + (n3 * n4))) + n32) = (((((n2 * n3) + (n1 * n4)) + ((n4 * n1) + (n3 * n2))) + ((n3 * n3) + (n4 * n4))) + n31)) → False)) → False) → ((((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + n18) = ((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + n17)) → (((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + n20) = (((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n5 * n5) + (n6 * n6)) + ((n8 * n7) + (n7 * n8))) + n30) = ((((n6 * n5) + (n5 * n6)) + ((n7 * n7) + (n8 * n8))) + n29)) → (((((((n5 * n7) + (n6 * n8)) + ((n7 * n5) + (n8 * n6))) + ((n8 * n7) + (n7 * n8))) + n32) = (((((n6 * n7) + (n5 * n8)) + ((n8 * n5) + (n7 * n6))) + ((n7 * n7) + (n8 * n8))) + n31)) → False)) → False) → ((((((((n29 * n5) + (n30 * n6)) + ((n32 * n7) + (n31 * n8))) + n22) = ((((n30 * n5) + (n29 * n6)) + ((n31 * n7) + (n32 * n8))) + n21)) → (((((((n29 * n7) + (n30 * n8)) + ((n31 * n5) + (n32 * n6))) + ((n32 * n7) + (n31 * n8))) + n24) = (((((n30 * n7) + (n29 * n8)) + ((n32 * n5) + (n31 * n6))) + ((n31 * n7) + (n32 * n8))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((((((((n9 * n9) + (n10 * n10)) + ((n12 * n11) + (n11 * n12))) + n30) = ((((n10 * n9) + (n9 * n10)) + ((n11 * n11) + (n12 * n12))) + n29)) → (((((((n9 * n11) + (n10 * n12)) + ((n11 * n9) + (n12 * n10))) + ((n12 * n11) + (n11 * n12))) + n32) = (((((n10 * n11) + (n9 * n12)) + ((n12 * n9) + (n11 * n10))) + ((n11 * n11) + (n12 * n12))) + n31)) → False)) → False) → ((((((((n29 * n9) + (n30 * n10)) + ((n32 * n11) + (n31 * n12))) + n26) = ((((n30 * n9) + (n29 * n10)) + ((n31 * n11) + (n32 * n12))) + n25)) → (((((((n29 * n11) + (n30 * n12)) + ((n31 * n9) + (n32 * n10))) + ((n32 * n11) + (n31 * n12))) + n28) = (((((n30 * n11) + (n29 * n12)) + ((n32 * n9) + (n31 * n10))) + ((n31 * n11) + (n32 * n12))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n17 + n21) + (((n14 * n25) + (n13 * n26)) + ((n15 * n27) + (n16 * n28)))) = ((n18 + n22) + (((n13 * n25) + (n14 * n26)) + ((n16 * n27) + (n15 * n28))))) → ((((n19 + n23) + ((((n14 * n27) + (n13 * n28)) + ((n16 * n25) + (n15 * n26))) + ((n15 * n27) + (n16 * n28)))) = ((n20 + n24) + ((((n13 * n27) + (n14 * n28)) + ((n15 * n25) + (n16 * n26))) + ((n16 * n27) + (n15 * n28))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 * n9) + (n10 * n10)) + ((n10 * n11) + (n9 * n12))) + ((n11 * n11) + (n12 * n12))) + 0) = (((((n10 * n9) + (n9 * n10)) + ((n9 * n11) + (n10 * n12))) + ((n12 * n11) + (n11 * n12))) + n0)) → False)))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((n8 + 0) = (n9 + 0)) ∧ ((n10 + 0) = (n11 + 0))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n1) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n0)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n3) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n2))))))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n5) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n4)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n7) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n6))))))) → False) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n9) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n8)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n11) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n10))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + (((n33 * n4) + (n34 * n5)) + ((n36 * n6) + (n35 * n7)))) + 0) = (((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + (((n34 * n4) + (n33 * n5)) + ((n35 * n6) + (n36 * n7)))) + (Nat.succ 0))) ∧ (((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + ((((n33 * n6) + (n34 * n7)) + ((n35 * n4) + (n36 * n5))) + ((n36 * n6) + (n35 * n7)))) + 0) = ((((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + ((((n34 * n6) + (n33 * n7)) + ((n36 * n4) + (n35 * n5))) + ((n35 * n6) + (n36 * n7)))) + 0))))))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((n12 * n29) + (n13 * n30)) + ((n15 * n31) + (n14 * n32))) + 0) = ((((n13 * n29) + (n12 * n30)) + ((n14 * n31) + (n15 * n32))) + (Nat.succ 0))) ∧ ((((((n12 * n31) + (n13 * n32)) + ((n14 * n29) + (n15 * n30))) + ((n15 * n31) + (n14 * n32))) + 0) = (((((n13 * n31) + (n12 * n32)) + ((n15 * n29) + (n14 * n30))) + ((n14 * n31) + (n15 * n32))) + 0))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n30) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n29)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n32) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n31))) ∧ ((((((n29 * n0) + (n30 * n1)) + ((n32 * n2) + (n31 * n3))) + n17) = ((((n30 * n0) + (n29 * n1)) + ((n31 * n2) + (n32 * n3))) + n16)) ∧ ((((((n29 * n2) + (n30 * n3)) + ((n31 * n0) + (n32 * n1))) + ((n32 * n2) + (n31 * n3))) + n19) = (((((n30 * n2) + (n29 * n3)) + ((n32 * n0) + (n31 * n1))) + ((n31 * n2) + (n32 * n3))) + n18)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n30) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n29)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n32) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n31))) ∧ ((((((n29 * n4) + (n30 * n5)) + ((n32 * n6) + (n31 * n7))) + n21) = ((((n30 * n4) + (n29 * n5)) + ((n31 * n6) + (n32 * n7))) + n20)) ∧ ((((((n29 * n6) + (n30 * n7)) + ((n31 * n4) + (n32 * n5))) + ((n32 * n6) + (n31 * n7))) + n23) = (((((n30 * n6) + (n29 * n7)) + ((n32 * n4) + (n31 * n5))) + ((n31 * n6) + (n32 * n7))) + n22)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n8 * n8) + (n9 * n9)) + ((n11 * n10) + (n10 * n11))) + n30) = ((((n9 * n8) + (n8 * n9)) + ((n10 * n10) + (n11 * n11))) + n29)) ∧ ((((((n8 * n10) + (n9 * n11)) + ((n10 * n8) + (n11 * n9))) + ((n11 * n10) + (n10 * n11))) + n32) = (((((n9 * n10) + (n8 * n11)) + ((n11 * n8) + (n10 * n9))) + ((n10 * n10) + (n11 * n11))) + n31))) ∧ ((((((n29 * n8) + (n30 * n9)) + ((n32 * n10) + (n31 * n11))) + n25) = ((((n30 * n8) + (n29 * n9)) + ((n31 * n10) + (n32 * n11))) + n24)) ∧ ((((((n29 * n10) + (n30 * n11)) + ((n31 * n8) + (n32 * n9))) + ((n32 * n10) + (n31 * n11))) + n27) = (((((n30 * n10) + (n29 * n11)) + ((n32 * n8) + (n31 * n9))) + ((n31 * n10) + (n32 * n11))) + n26)))))))) ∧ ((((n16 + n20) + (((n13 * n24) + (n12 * n25)) + ((n14 * n26) + (n15 * n27)))) = ((n17 + n21) + (((n12 * n24) + (n13 * n25)) + ((n15 * n26) + (n14 * n27))))) ∧ (((n18 + n22) + ((((n13 * n26) + (n12 * n27)) + ((n15 * n24) + (n14 * n25))) + ((n14 * n26) + (n15 * n27)))) = ((n19 + n23) + ((((n12 * n26) + (n13 * n27)) + ((n14 * n24) + (n15 * n25))) + ((n15 * n26) + (n14 * n27))))))))))))))) → (((((((n8 * n8) + (n9 * n9)) + ((n9 * n10) + (n8 * n11))) + ((n10 * n10) + (n11 * n11))) + 0) = (((((n9 * n8) + (n8 * n9)) + ((n8 * n10) + (n9 * n11))) + ((n11 * n10) + (n10 * n11))) + n28)) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (∃ n37 : Nat, (∃ n38 : Nat, (∃ n39 : Nat, (∃ n40 : Nat, (∃ n41 : Nat, (∃ n42 : Nat, (∃ n43 : Nat, (∃ n44 : Nat, (∃ n45 : Nat, (∃ n46 : Nat, (∃ n47 : Nat, (∃ n48 : Nat, (∃ n49 : Nat, (∃ n50 : Nat, (∃ n51 : Nat, (∃ n52 : Nat, (∃ n53 : Nat, (∃ n54 : Nat, (∃ n55 : Nat, (∃ n56 : Nat, (∃ n57 : Nat, (((((((n37 * n37) + (n38 * n38)) + ((n38 * n39) + (n37 * n40))) + ((n39 * n39) + (n40 * n40))) + 0) = (((((n38 * n37) + (n37 * n38)) + ((n37 * n39) + (n38 * n40))) + ((n40 * n39) + (n39 * n40))) + n57)) ∧ ((∃ n58 : Nat, (((Nat.succ n57) + n58) = n28)) ∧ (((((n37 + 0) = (n38 + 0)) ∧ ((n39 + 0) = (n40 + 0))) → False) ∧ (((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n30) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n29)) ∧ ((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n32) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n31))))))) → False) ∧ (((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n34) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n33)) ∧ ((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n36) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n35))))))) → False) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((0 * n58) + ((Nat.succ 0) * n59)) + ((0 * n60) + ((Nat.succ 0) * n61))) + n38) = (((((Nat.succ 0) * n58) + (0 * n59)) + (((Nat.succ 0) * n60) + (0 * n61))) + n37)) ∧ ((((((0 * n60) + ((Nat.succ 0) * n61)) + (((Nat.succ 0) * n58) + (0 * n59))) + ((0 * n60) + ((Nat.succ 0) * n61))) + n40) = ((((((Nat.succ 0) * n60) + (0 * n61)) + ((0 * n58) + ((Nat.succ 0) * n59))) + (((Nat.succ 0) * n60) + (0 * n61))) + n39))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (∃ n62 : Nat, (∃ n63 : Nat, (∃ n64 : Nat, (∃ n65 : Nat, (((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + (((n62 * n33) + (n63 * n34)) + ((n65 * n35) + (n64 * n36)))) + 0) = (((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + (((n63 * n33) + (n62 * n34)) + ((n64 * n35) + (n65 * n36)))) + (Nat.succ 0))) ∧ (((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + ((((n62 * n35) + (n63 * n36)) + ((n64 * n33) + (n65 * n34))) + ((n65 * n35) + (n64 * n36)))) + 0) = ((((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + ((((n63 * n35) + (n62 * n36)) + ((n65 * n33) + (n64 * n34))) + ((n64 * n35) + (n65 * n36)))) + 0))))))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, ((((((n41 * n58) + (n42 * n59)) + ((n44 * n60) + (n43 * n61))) + 0) = ((((n42 * n58) + (n41 * n59)) + ((n43 * n60) + (n44 * n61))) + (Nat.succ 0))) ∧ ((((((n41 * n60) + (n42 * n61)) + ((n43 * n58) + (n44 * n59))) + ((n44 * n60) + (n43 * n61))) + 0) = (((((n42 * n60) + (n41 * n61)) + ((n44 * n58) + (n43 * n59))) + ((n43 * n60) + (n44 * n61))) + 0))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (((((((n29 * n29) + (n30 * n30)) + ((n32 * n31) + (n31 * n32))) + n59) = ((((n30 * n29) + (n29 * n30)) + ((n31 * n31) + (n32 * n32))) + n58)) ∧ ((((((n29 * n31) + (n30 * n32)) + ((n31 * n29) + (n32 * n30))) + ((n32 * n31) + (n31 * n32))) + n61) = (((((n30 * n31) + (n29 * n32)) + ((n32 * n29) + (n31 * n30))) + ((n31 * n31) + (n32 * n32))) + n60))) ∧ ((((((n58 * n29) + (n59 * n30)) + ((n61 * n31) + (n60 * n32))) + n46) = ((((n59 * n29) + (n58 * n30)) + ((n60 * n31) + (n61 * n32))) + n45)) ∧ ((((((n58 * n31) + (n59 * n32)) + ((n60 * n29) + (n61 * n30))) + ((n61 * n31) + (n60 * n32))) + n48) = (((((n59 * n31) + (n58 * n32)) + ((n61 * n29) + (n60 * n30))) + ((n60 * n31) + (n61 * n32))) + n47)))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (((((((n33 * n33) + (n34 * n34)) + ((n36 * n35) + (n35 * n36))) + n59) = ((((n34 * n33) + (n33 * n34)) + ((n35 * n35) + (n36 * n36))) + n58)) ∧ ((((((n33 * n35) + (n34 * n36)) + ((n35 * n33) + (n36 * n34))) + ((n36 * n35) + (n35 * n36))) + n61) = (((((n34 * n35) + (n33 * n36)) + ((n36 * n33) + (n35 * n34))) + ((n35 * n35) + (n36 * n36))) + n60))) ∧ ((((((n58 * n33) + (n59 * n34)) + ((n61 * n35) + (n60 * n36))) + n50) = ((((n59 * n33) + (n58 * n34)) + ((n60 * n35) + (n61 * n36))) + n49)) ∧ ((((((n58 * n35) + (n59 * n36)) + ((n60 * n33) + (n61 * n34))) + ((n61 * n35) + (n60 * n36))) + n52) = (((((n59 * n35) + (n58 * n36)) + ((n61 * n33) + (n60 * n34))) + ((n60 * n35) + (n61 * n36))) + n51)))))))) ∧ ((∃ n58 : Nat, (∃ n59 : Nat, (∃ n60 : Nat, (∃ n61 : Nat, (((((((n37 * n37) + (n38 * n38)) + ((n40 * n39) + (n39 * n40))) + n59) = ((((n38 * n37) + (n37 * n38)) + ((n39 * n39) + (n40 * n40))) + n58)) ∧ ((((((n37 * n39) + (n38 * n40)) + ((n39 * n37) + (n40 * n38))) + ((n40 * n39) + (n39 * n40))) + n61) = (((((n38 * n39) + (n37 * n40)) + ((n40 * n37) + (n39 * n38))) + ((n39 * n39) + (n40 * n40))) + n60))) ∧ ((((((n58 * n37) + (n59 * n38)) + ((n61 * n39) + (n60 * n40))) + n54) = ((((n59 * n37) + (n58 * n38)) + ((n60 * n39) + (n61 * n40))) + n53)) ∧ ((((((n58 * n39) + (n59 * n40)) + ((n60 * n37) + (n61 * n38))) + ((n61 * n39) + (n60 * n40))) + n56) = (((((n59 * n39) + (n58 * n40)) + ((n61 * n37) + (n60 * n38))) + ((n60 * n39) + (n61 * n40))) + n55)))))))) ∧ ((((n45 + n49) + (((n42 * n53) + (n41 * n54)) + ((n43 * n55) + (n44 * n56)))) = ((n46 + n50) + (((n41 * n53) + (n42 * n54)) + ((n44 * n55) + (n43 * n56))))) ∧ (((n47 + n51) + ((((n42 * n55) + (n41 * n56)) + ((n44 * n53) + (n43 * n54))) + ((n43 * n55) + (n44 * n56)))) = ((n48 + n52) + ((((n41 * n55) + (n42 * n56)) + ((n43 * n53) + (n44 * n54))) + ((n44 * n55) + (n43 * n56))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((((((n9 + 0) = (n10 + 0)) ∧ ((n11 + 0) = (n12 + 0))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n2) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n1)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n4) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n3))))))) → False) ∧ (((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n6) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n5)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n8) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n7))))))) → False) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((0 * n29) + ((Nat.succ 0) * n30)) + ((0 * n31) + ((Nat.succ 0) * n32))) + n10) = (((((Nat.succ 0) * n29) + (0 * n30)) + (((Nat.succ 0) * n31) + (0 * n32))) + n9)) ∧ ((((((0 * n31) + ((Nat.succ 0) * n32)) + (((Nat.succ 0) * n29) + (0 * n30))) + ((0 * n31) + ((Nat.succ 0) * n32))) + n12) = ((((((Nat.succ 0) * n31) + (0 * n32)) + ((0 * n29) + ((Nat.succ 0) * n30))) + (((Nat.succ 0) * n31) + (0 * n32))) + n11))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (∃ n36 : Nat, (((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + (((n33 * n5) + (n34 * n6)) + ((n36 * n7) + (n35 * n8)))) + 0) = (((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + (((n34 * n5) + (n33 * n6)) + ((n35 * n7) + (n36 * n8)))) + (Nat.succ 0))) ∧ (((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + ((((n33 * n7) + (n34 * n8)) + ((n35 * n5) + (n36 * n6))) + ((n36 * n7) + (n35 * n8)))) + 0) = ((((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + ((((n34 * n7) + (n33 * n8)) + ((n36 * n5) + (n35 * n6))) + ((n35 * n7) + (n36 * n8)))) + 0))))))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((((((n13 * n29) + (n14 * n30)) + ((n16 * n31) + (n15 * n32))) + 0) = ((((n14 * n29) + (n13 * n30)) + ((n15 * n31) + (n16 * n32))) + (Nat.succ 0))) ∧ ((((((n13 * n31) + (n14 * n32)) + ((n15 * n29) + (n16 * n30))) + ((n16 * n31) + (n15 * n32))) + 0) = (((((n14 * n31) + (n13 * n32)) + ((n16 * n29) + (n15 * n30))) + ((n15 * n31) + (n16 * n32))) + 0))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n1 * n1) + (n2 * n2)) + ((n4 * n3) + (n3 * n4))) + n30) = ((((n2 * n1) + (n1 * n2)) + ((n3 * n3) + (n4 * n4))) + n29)) ∧ ((((((n1 * n3) + (n2 * n4)) + ((n3 * n1) + (n4 * n2))) + ((n4 * n3) + (n3 * n4))) + n32) = (((((n2 * n3) + (n1 * n4)) + ((n4 * n1) + (n3 * n2))) + ((n3 * n3) + (n4 * n4))) + n31))) ∧ ((((((n29 * n1) + (n30 * n2)) + ((n32 * n3) + (n31 * n4))) + n18) = ((((n30 * n1) + (n29 * n2)) + ((n31 * n3) + (n32 * n4))) + n17)) ∧ ((((((n29 * n3) + (n30 * n4)) + ((n31 * n1) + (n32 * n2))) + ((n32 * n3) + (n31 * n4))) + n20) = (((((n30 * n3) + (n29 * n4)) + ((n32 * n1) + (n31 * n2))) + ((n31 * n3) + (n32 * n4))) + n19)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n5 * n5) + (n6 * n6)) + ((n8 * n7) + (n7 * n8))) + n30) = ((((n6 * n5) + (n5 * n6)) + ((n7 * n7) + (n8 * n8))) + n29)) ∧ ((((((n5 * n7) + (n6 * n8)) + ((n7 * n5) + (n8 * n6))) + ((n8 * n7) + (n7 * n8))) + n32) = (((((n6 * n7) + (n5 * n8)) + ((n8 * n5) + (n7 * n6))) + ((n7 * n7) + (n8 * n8))) + n31))) ∧ ((((((n29 * n5) + (n30 * n6)) + ((n32 * n7) + (n31 * n8))) + n22) = ((((n30 * n5) + (n29 * n6)) + ((n31 * n7) + (n32 * n8))) + n21)) ∧ ((((((n29 * n7) + (n30 * n8)) + ((n31 * n5) + (n32 * n6))) + ((n32 * n7) + (n31 * n8))) + n24) = (((((n30 * n7) + (n29 * n8)) + ((n32 * n5) + (n31 * n6))) + ((n31 * n7) + (n32 * n8))) + n23)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((((((n9 * n9) + (n10 * n10)) + ((n12 * n11) + (n11 * n12))) + n30) = ((((n10 * n9) + (n9 * n10)) + ((n11 * n11) + (n12 * n12))) + n29)) ∧ ((((((n9 * n11) + (n10 * n12)) + ((n11 * n9) + (n12 * n10))) + ((n12 * n11) + (n11 * n12))) + n32) = (((((n10 * n11) + (n9 * n12)) + ((n12 * n9) + (n11 * n10))) + ((n11 * n11) + (n12 * n12))) + n31))) ∧ ((((((n29 * n9) + (n30 * n10)) + ((n32 * n11) + (n31 * n12))) + n26) = ((((n30 * n9) + (n29 * n10)) + ((n31 * n11) + (n32 * n12))) + n25)) ∧ ((((((n29 * n11) + (n30 * n12)) + ((n31 * n9) + (n32 * n10))) + ((n32 * n11) + (n31 * n12))) + n28) = (((((n30 * n11) + (n29 * n12)) + ((n32 * n9) + (n31 * n10))) + ((n31 * n11) + (n32 * n12))) + n27)))))))) ∧ ((((n17 + n21) + (((n14 * n25) + (n13 * n26)) + ((n15 * n27) + (n16 * n28)))) = ((n18 + n22) + (((n13 * n25) + (n14 * n26)) + ((n16 * n27) + (n15 * n28))))) ∧ (((n19 + n23) + ((((n14 * n27) + (n13 * n28)) + ((n16 * n25) + (n15 * n26))) + ((n15 * n27) + (n16 * n28)))) = ((n20 + n24) + ((((n13 * n27) + (n14 * n28)) + ((n15 * n25) + (n16 * n26))) + ((n16 * n27) + (n15 * n28))))))))))))))) → (((((((n9 * n9) + (n10 * n10)) + ((n10 * n11) + (n9 * n12))) + ((n11 * n11) + (n12 * n12))) + 0) = (((((n10 * n9) + (n9 * n10)) + ((n9 * n11) + (n10 * n12))) + ((n12 * n11) + (n11 * n12))) + n0)) → False)))))))))))))))))))))))))))))))) :=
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
