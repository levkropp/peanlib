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
  peanis_table% "v n2
z
s 1
s 2
s 3
v n1
* 4 5
+ 0 6
v n0
* 4 8
+ 1 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
imp 15 12
all 16
imp 17 12
imp 18 12
+ 2 9
= 7 20
imp 21 12
all 22
imp 23 12
imp 24 12
all 25
imp 26 12
imp 27 12
+ 3 9
= 7 29
imp 30 12
all 31
imp 32 12
imp 33 12
all 34
imp 35 12
imp 28 36
imp 19 37
all 38
v n3
+ 40 6
+ 0 1
+ 42 9
= 41 43
imp 44 12
all 45
imp 46 12
imp 47 12
all 48
imp 49 12
imp 50 12
+ 0 2
+ 52 9
= 41 53
imp 54 12
all 55
imp 56 12
imp 57 12
all 58
imp 59 12
imp 60 12
+ 0 3
+ 62 9
= 41 63
imp 64 12
all 65
imp 66 12
imp 67 12
all 68
imp 69 12
imp 61 70
imp 51 71
all 72
all 73
v n11
v n9
+ 75 76
+ 77 6
v n10
v n8
+ 79 80
+ 81 40
+ 82 9
= 78 83
imp 84 12
all 85
imp 86 12
imp 87 12
all 88
imp 89 12
v n7
v n5
+ 91 92
+ 93 6
v n6
v n4
+ 95 96
+ 97 0
+ 98 9
= 94 99
imp 100 12
all 101
imp 102 12
imp 103 12
all 104
imp 105 12
* 75 91
* 79 95
+ 107 108
* 80 92
* 76 96
+ 110 111
+ 109 112
* 75 92
* 79 96
+ 114 115
* 76 91
* 80 95
+ 117 118
+ 116 119
+ 120 112
+ 113 121
+ 122 6
* 79 91
* 75 95
+ 124 125
* 76 92
* 80 96
+ 127 128
+ 126 129
* 79 92
* 75 96
+ 131 132
* 80 91
* 76 95
+ 134 135
+ 133 136
+ 137 129
+ 130 138
* 40 0
+ 139 140
+ 141 9
= 123 142
imp 143 12
all 144
imp 145 12
imp 146 12
all 147
imp 148 12
imp 106 149
imp 90 150
all 151
all 152
all 153
all 154
all 155
all 156
all 157
all 158
all 159
all 160
* 95 40
* 91 0
+ 162 163
+ 129 164
* 76 40
* 80 0
+ 166 167
* 91 92
* 95 96
+ 169 170
+ 168 171
+ 172 164
+ 165 173
+ 174 6
* 91 40
* 95 0
+ 176 177
+ 112 178
* 80 40
* 76 0
+ 180 181
* 95 92
* 91 96
+ 183 184
+ 182 185
+ 186 178
+ 179 187
+ 188 1
+ 189 9
= 175 190
imp 191 12
all 192
imp 193 12
imp 194 12
all 195
imp 196 12
+ 76 91
+ 198 6
+ 80 95
+ 200 1
+ 201 9
= 199 202
imp 203 12
all 204
imp 205 12
imp 206 12
all 207
imp 208 12
imp 209 12
+ 92 40
+ 211 6
+ 96 0
+ 213 1
+ 214 9
= 212 215
imp 216 12
all 217
imp 218 12
imp 219 12
all 220
imp 221 12
imp 210 222
imp 197 223
all 224
all 225
all 226
all 227
all 228
all 229
all 230
all 231
* 1 40
* 2 0
+ 233 234
* 1 5
* 2 8
+ 236 237
+ 235 238
+ 239 130
* 2 40
* 1 0
+ 241 242
* 2 5
* 1 8
+ 244 245
+ 243 246
+ 247 113
= 240 248
+ 238 243
+ 250 238
+ 251 138
+ 246 235
+ 253 246
+ 254 121
= 252 255
imp 256 12
imp 249 257
imp 258 12
imp 259 12
all 260
imp 261 12
imp 262 12
all 263
imp 264 12
imp 265 12
all 266
imp 267 12
imp 268 12
all 269
imp 270 12
+ 239 79
+ 247 75
= 272 273
+ 251 80
+ 254 76
= 275 276
imp 277 12
imp 274 278
imp 279 12
imp 280 12
all 281
imp 282 12
imp 283 12
all 284
imp 285 12
imp 286 12
all 287
imp 288 12
imp 289 12
all 290
imp 291 12
imp 292 12
+ 239 95
+ 247 91
= 294 295
+ 251 96
+ 254 92
= 297 298
imp 299 12
imp 296 300
imp 301 12
imp 302 12
all 303
imp 304 12
imp 305 12
all 306
imp 307 12
imp 308 12
all 309
imp 310 12
imp 311 12
all 312
imp 313 12
imp 293 314
imp 271 315
all 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
imp 324 12
imp 232 325
imp 326 12
imp 327 12
imp 161 328
imp 329 12
imp 330 12
imp 74 331
imp 332 12
imp 333 12
imp 39 334
imp 335 12"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
imp 178 113
all 270
all 271
s 51
s 273
= 7 274
imp 275 89
all 276
imp 277 89
= 1 51
imp 279 89
= 1 273
imp 280 281
imp 197 282
imp 278 283
all 284
* 274 5
+ 17 286
* 274 1
+ 0 288
= 287 289
imp 290 89
all 291
imp 292 89
imp 293 89
all 294
imp 295 89
imp 296 89
+ 51 288
= 287 298
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 305 89
+ 273 288
= 287 307
imp 308 89
all 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 306 314
imp 297 315
all 316
v n5
* 318 5
+ 132 319
* 318 1
+ 117 321
= 320 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
+ 117 319
+ 17 321
= 330 331
imp 332 89
all 333
imp 334 89
imp 335 89
all 336
imp 337 89
= 320 331
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 338 345
imp 329 346
all 347
all 348
all 349
all 350
* 132 5
+ 117 352
* 132 1
+ 17 354
= 353 355
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
+ 17 352
+ 117 354
= 363 364
imp 365 89
all 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 362 371
all 372
all 373
all 374
+ 138 319
+ 117 17
+ 377 321
= 376 378
imp 379 89
all 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 329 385
all 386
all 387
all 388
all 389
+ 117 286
+ 17 0
+ 392 288
= 391 393
imp 394 89
all 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
+ 17 51
+ 402 288
= 391 403
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 410 89
+ 17 273
+ 412 288
= 391 413
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 411 420
imp 401 421
all 422
all 423
+ 17 132
+ 425 319
+ 17 117
+ 427 321
= 426 428
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 329
all 436
all 437
all 438
all 439
+ 132 5
= 441 377
v n6
v n7
* 444 5
+ 443 445
+ 318 17
* 444 1
+ 447 448
= 446 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
+ 132 445
+ 377 448
= 457 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 456 465
imp 442 466
all 467
all 468
all 469
all 470
all 471
all 472
imp 329 435
all 474
all 475
all 476
all 477
* 443 5
+ 318 479
+ 132 117
* 443 1
+ 481 482
= 480 483
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
+ 117 479
+ 17 482
= 491 492
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
+ 138 482
= 480 500
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 499 507
imp 490 508
all 509
all 510
all 511
all 512
all 513
+ 132 482
= 480 515
imp 516 89
all 517
imp 518 89
imp 519 89
all 520
imp 521 89
+ 318 117
+ 523 479
= 524 500
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 499 531
imp 522 532
all 533
all 534
all 535
all 536
all 537
v n8
* 539 5
+ 444 540
+ 443 117
* 539 1
+ 542 543
= 541 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
+ 318 540
+ 138 543
= 552 553
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
+ 444 318
+ 561 540
+ 443 132
+ 563 377
+ 564 543
= 562 565
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 560 572
imp 551 573
all 574
all 575
all 576
all 577
all 578
all 579
all 580
+ 151 319
* 117 17
+ 583 321
= 582 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 329 591
all 592
all 593
all 594
all 595
* 17 132
+ 597 319
* 17 117
+ 599 321
= 598 600
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 329 607
all 608
all 609
all 610
all 611
* 318 117
+ 613 479
+ 151 482
= 614 615
imp 616 89
all 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 499 622
imp 522 623
all 624
all 625
all 626
all 627
all 628
+ 17 153
* 117 1
+ 17 631
= 630 632
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
all 639
all 640
* 444 318
* 443 132
+ 642 643
+ 644 540
* 443 318
* 444 132
+ 646 647
+ 648 583
+ 649 543
= 645 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 560 657
imp 551 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
+ 392 354
= 353 667
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
+ 117 0
+ 675 354
= 363 676
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 674 683
all 684
all 685
all 686
* 132 117
* 0 17
+ 688 689
+ 690 352
* 0 117
+ 692 151
+ 693 0
+ 694 354
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
all 702
all 703
all 704
v n11
v n9
+ 706 707
+ 708 286
v n10
+ 710 539
+ 711 117
+ 712 288
= 709 713
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
+ 561 286
+ 563 17
+ 722 288
= 721 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
* 706 444
* 710 443
+ 731 732
* 539 318
* 707 132
+ 734 735
+ 733 736
* 706 318
* 710 132
+ 738 739
* 707 444
* 539 443
+ 741 742
+ 740 743
+ 744 736
+ 737 745
+ 746 286
* 710 444
* 706 443
+ 748 749
* 707 318
* 539 132
+ 751 752
+ 750 753
* 710 318
* 706 132
+ 755 756
* 539 444
* 707 443
+ 758 759
+ 757 760
+ 761 753
+ 754 762
+ 763 583
+ 764 288
= 747 765
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 730 772
imp 720 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
= 25 69
imp 785 89
all 786
imp 787 89
imp 225 788
all 789
all 790
= 70 5
imp 792 89
all 793
imp 794 89
imp 197 113
imp 795 796
all 797
all 798
= 8 0
imp 800 89
all 801
imp 802 89
imp 803 196
all 804
= 631 17
imp 806 89
all 807
imp 808 89
= 631 18
imp 810 89
all 811
imp 812 89
= 631 5
imp 814 89
all 815
imp 816 89
imp 813 817
imp 809 818
all 819
all 820
all 821
imp 813 809
imp 817 823
all 824
all 825
all 826
+ 0 631
= 630 828
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 835 795
all 836
all 837
imp 795 835
all 839
all 840
+ 377 354
= 353 842
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 817
imp 817 849
imp 851 89
imp 850 852
imp 853 89
all 854
all 855
all 856
+ 427 1
= 858 5
imp 859 89
all 860
imp 861 89
imp 191 862
imp 362 863
all 864
all 865
all 866
= 7 17
imp 868 89
all 869
imp 870 89
imp 205 871
all 872
all 873
+ 5 117
= 174 875
imp 876 89
all 877
imp 878 89
imp 879 113
imp 362 880
all 881
all 882
all 883
= 174 117
imp 885 89
all 886
imp 887 89
imp 255 109
imp 888 889
imp 362 890
all 891
all 892
all 893
+ 318 286
+ 481 288
= 895 896
imp 897 89
all 898
imp 899 89
imp 900 89
all 901
imp 902 89
+ 138 288
= 895 904
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
+ 17 288
= 391 912
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 911 919
imp 903 920
all 921
all 922
all 923
all 924
* 443 117
* 444 17
+ 926 927
+ 753 928
* 707 117
* 539 17
+ 930 931
+ 932 644
+ 933 928
+ 929 934
+ 935 286
* 444 117
* 443 17
+ 937 938
+ 736 939
* 539 117
* 707 17
+ 941 942
+ 943 648
+ 944 939
+ 940 945
+ 946 0
+ 947 288
= 936 948
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
+ 707 444
+ 956 286
+ 539 443
+ 958 0
+ 959 288
= 957 960
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
+ 523 286
+ 138 0
+ 970 288
= 969 971
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 968 978
imp 955 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
+ 444 132
+ 443 318
= 989 990
= 118 18
+ 444 117
+ 993 133
+ 443 17
+ 318 5
+ 995 996
= 994 997
imp 992 998
imp 991 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
* 51 17
+ 692 1009
* 0 5
+ 1011 55
+ 1010 1012
+ 1013 443
* 51 117
+ 1015 689
* 51 5
+ 1017 48
+ 1016 1018
+ 1019 444
= 1014 1020
+ 1012 1016
+ 1022 1012
+ 1023 132
+ 1018 1010
+ 1025 1018
+ 1026 318
= 1024 1027
imp 1028 89
imp 1021 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 978
all 1044
all 1045
all 1046
all 1047
= 447 481
+ 318 1
= 1050 441
imp 992 1051
imp 1049 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
imp 978 1043
all 1060
all 1061
all 1062
all 1063
+ 1013 754
+ 1019 737
= 1065 1066
+ 1023 762
+ 1026 745
= 1068 1069
imp 1070 89
imp 1067 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
+ 1013 710
+ 1019 706
= 1086 1087
+ 1023 539
+ 1026 707
= 1089 1090
imp 1091 89
imp 1088 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1107 1043
imp 1085 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
imp 1117 89
imp 988 1118
imp 1119 89
imp 1120 89
imp 784 1121
imp 1122 89
imp 1123 89
imp 424 1124
imp 1125 89
hyp
mp 317 1127 1127
mp 424 1127 1127
mp 784 1127 1127
mp 988 1127 1127
mp 1117 1131 1127
intro 1132
mp 1120 1130 1133
intro 1134
mp 1123 1129 1135
intro 1136
mp 1126 1128 1137
intro 1138
intro 1139
+ 563 286
+ 447 0
+ 1142 288
= 1141 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
+ 1013 444
+ 1019 539
= 1151 1152
+ 1026 443
= 1024 1154
imp 1155 89
imp 1153 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1150 1170
+ 993 286
+ 995 0
+ 1173 288
= 1172 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
+ 1013 539
+ 1019 707
= 1182 1183
imp 1184 1029
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1181 1198
all 1199
+ 539 117
+ 1201 286
= 1202 971
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
+ 1019 710
= 1014 1210
imp 1211 1029
imp 1212 89
imp 1213 89
all 1214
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
imp 1209 1225
all 1226
all 1227
spec 1063 117 1127
spec 1228 17 1229
spec 1200 5 1230
spec 1171 1 1231
mp 978 1232 1127
intro 1233
intro 1234
mp 968 1127 1127
mp 978 1235 1236
mp 1108 1127 1237
intro 1238
+ 711 286
+ 707 17
+ 1241 0
+ 1242 288
= 1240 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
+ 1013 706
v n12
+ 1019 1252
= 1251 1253
+ 1026 710
= 1024 1255
imp 1256 89
imp 1254 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1250 1271
+ 706 117
+ 1273 286
+ 710 17
+ 1275 0
+ 1276 288
= 1274 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
+ 1013 1252
v n13
+ 1019 1286
= 1285 1287
imp 1288 1029
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1284 1302
all 1303
+ 1252 117
+ 1305 286
= 1306 971
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
v n14
+ 1019 1314
= 1014 1315
imp 1316 1029
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1313 1330
all 1331
all 1332
spec 1063 444 1127
spec 1333 443 1334
spec 1304 318 1335
spec 1272 132 1336
mp 967 1337 1127
mp 1106 1127 1338
intro 1339
dne 1340
intro 1341
mp 1108 1127 1342
intro 1343
mp 968 1239 1344
intro 1345
dne 1346
intro 1347
+ 732 751
+ 647 931
+ 1349 1350
+ 739 942
+ 742 642
+ 1352 1353
+ 1354 1350
+ 1351 1355
+ 1356 286
+ 759 755
+ 752 927
+ 1358 1359
* 710 17
+ 735 1361
* 444 443
+ 1363 734
+ 1362 1364
+ 1365 1359
+ 1360 1366
+ 1367 0
+ 1368 288
= 1357 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
+ 956 0
+ 1377 288
= 1240 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1386 1150
imp 1376 1387
+ 733 943
* 706 117
+ 1390 1361
+ 1391 743
+ 1392 943
+ 1389 1393
+ 1394 286
+ 750 932
* 710 117
* 706 17
+ 1397 1398
+ 1399 760
+ 1400 932
+ 1396 1401
+ 1402 0
+ 1403 288
= 1395 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
+ 711 0
+ 1412 288
= 709 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1421 1181
imp 1411 1422
all 1423
* 1252 539
+ 1425 756
+ 930 1361
+ 1426 1427
* 1252 117
+ 1429 1398
* 710 539
+ 1431 735
+ 1430 1432
+ 1433 1427
+ 1428 1434
+ 1435 286
* 706 539
* 1252 132
+ 1437 1438
+ 1397 942
+ 1439 1440
* 1252 17
+ 1390 1442
* 707 539
+ 1444 739
+ 1443 1445
+ 1446 1440
+ 1441 1447
+ 1448 0
+ 1449 288
= 1436 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
+ 1252 710
+ 1458 286
+ 708 0
+ 1460 288
= 1459 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1469 1209
imp 1457 1470
all 1471
all 1472
* 1286 318
+ 1474 1438
+ 1475 1399
* 1286 117
+ 1477 1442
+ 1478 740
+ 1479 1399
+ 1476 1480
+ 1481 286
* 1252 318
* 1286 132
+ 1483 1484
+ 1485 1391
* 1286 17
+ 1429 1487
+ 1488 757
+ 1489 1391
+ 1486 1490
+ 1491 0
+ 1492 288
= 1482 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
+ 1286 706
+ 1501 286
+ 1458 0
+ 1503 288
= 1502 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1512 978
imp 1500 1513
all 1514
all 1515
all 1516
* 1314 318
+ 1518 1484
+ 926 1442
+ 1519 1520
* 1314 117
+ 1522 1487
+ 1483 643
+ 1523 1524
+ 1525 1520
+ 1521 1526
+ 1527 286
* 1314 132
+ 1474 1529
+ 1429 938
+ 1530 1531
* 1314 17
+ 1477 1533
+ 646 1438
+ 1534 1535
+ 1536 1531
+ 1532 1537
+ 1538 0
+ 1539 288
= 1528 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
+ 1314 1252
+ 1548 286
+ 1286 443
+ 1550 0
+ 1551 288
= 1549 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1560 978
imp 1547 1561
all 1562
all 1563
all 1564
all 1565
v n15
* 1567 318
+ 1568 1529
+ 1569 928
* 1567 117
+ 1571 1533
+ 1572 644
+ 1573 928
+ 1570 1574
+ 1575 286
* 1567 132
+ 1518 1577
+ 1578 939
* 1567 17
+ 1522 1580
+ 1581 648
+ 1582 939
+ 1579 1583
+ 1584 0
+ 1585 288
= 1576 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
+ 1567 444
+ 1594 286
+ 1314 443
+ 1596 0
+ 1597 288
= 1595 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1606 978
imp 1593 1607
all 1608
all 1609
all 1610
all 1611
all 1612
v n16
* 1614 318
+ 1615 752
+ 1616 928
* 1614 117
+ 1618 931
+ 1619 644
+ 1620 928
+ 1617 1621
+ 1622 286
* 1614 132
+ 734 1624
+ 1625 939
* 1614 17
+ 941 1627
+ 1628 648
+ 1629 939
+ 1626 1630
+ 1631 0
+ 1632 288
= 1623 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
+ 1614 444
+ 1641 286
= 1642 960
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1650 978
imp 1640 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
spec 987 444 1127
spec 1658 443 1659
spec 1613 318 1660
spec 1566 132 1661
spec 1517 117 1662
spec 1473 17 1663
spec 1424 5 1664
spec 1388 1 1665
mp 955 1666 1127
mp 979 1348 1667
intro 1668
* 1252 444
+ 1437 1670
+ 1671 1349
+ 1013 1672
+ 1425 731
+ 1674 1358
+ 1019 1675
= 1673 1676
* 1252 443
+ 1678 738
+ 1431 741
+ 1679 1680
+ 1681 1358
+ 1026 1682
= 1024 1683
imp 1684 89
imp 1677 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
+ 647 941
+ 1349 1700
+ 739 930
+ 1702 1353
+ 1703 1700
+ 1701 1704
+ 1705 286
+ 752 937
+ 1358 1707
+ 1708 17
+ 1709 0
+ 1710 288
= 1706 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1699 1718
+ 479 448
* 318 17
+ 688 1721
+ 1720 1722
+ 319 354
+ 1723 1724
* 1252 707
* 1286 539
+ 1726 1727
+ 1728 733
+ 1013 1729
* 1286 707
+ 1731 1425
+ 1732 750
+ 1019 1733
= 1730 1734
imp 1735 1029
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
+ 737 117
+ 1750 286
+ 754 17
+ 1752 0
+ 1753 288
= 1751 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1749 1761
all 1762
+ 445 482
+ 613 151
+ 1764 1765
+ 352 321
+ 1766 1767
* 1314 710
+ 1769 1731
+ 1770 1671
+ 1019 1771
= 1014 1772
imp 1773 1029
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
+ 1675 117
+ 1788 286
= 1789 971
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1787 1796
all 1797
all 1798
+ 928 1724
+ 939 1767
spec 1047 1801 1127
spec 1799 1800 1802
spec 1763 1768 1803
spec 1719 1725 1804
mp 1085 1805 1127
mp 955 1669 1806
intro 1807
gen 1808
gen 1809
gen 1810
gen 1811
gen 1812
gen 1813
gen 1814
gen 1815
mp 1117 1140 1816
intro 1817
+ 1023 318
= 1819 1154
imp 1820 89
imp 1153 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
+ 1023 443
+ 1026 444
= 1836 1837
imp 1838 89
imp 1184 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
* 0 993
+ 1854 1009
+ 1855 1012
+ 1856 444
* 51 993
+ 1858 689
+ 1859 1018
+ 1860 539
= 1857 1861
+ 1012 1859
+ 1863 1012
+ 1864 318
+ 1018 1855
+ 1866 1018
+ 1867 443
= 1865 1868
imp 1869 89
imp 1862 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
spec 1851 133 1127
* 0 995
+ 1883 1858
+ 1884 1012
+ 1885 443
* 51 995
+ 1887 1854
+ 1888 1018
+ 1889 444
= 1886 1890
+ 1012 1888
+ 1892 1012
+ 1893 132
+ 1018 1884
+ 1895 1018
+ 1896 318
= 1894 1897
imp 1898 89
imp 1891 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
spec 1879 996 1127
* 0 996
+ 1909 1887
+ 689 55
+ 1910 1911
+ 1912 318
* 51 996
+ 1914 1883
+ 1009 48
+ 1915 1916
+ 1917 443
= 1913 1918
+ 1911 1915
+ 1920 1911
+ 1921 117
+ 1916 1910
+ 1923 1916
+ 1924 132
= 1922 1925
imp 1926 89
imp 1919 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
spec 1905 5 1127
* 0 133
+ 1934 1914
+ 1935 1012
+ 1936 132
* 51 133
+ 1938 1909
+ 1939 1018
+ 1940 318
= 1937 1941
+ 1012 1939
+ 1943 1012
+ 1944 17
+ 1018 1935
+ 1946 1018
+ 1947 117
= 1945 1948
imp 1949 89
imp 1942 1950
imp 1951 89
spec 1930 1 1127
+ 689 1017
+ 1910 1954
+ 1955 318
= 1956 1
+ 132 318
+ 5 1958
+ 1 1959
+ 1009 1011
+ 1915 1961
+ 1962 443
= 1 1963
= 1963 1
+ 5 132
+ 1 1966
+ 1967 318
+ 17 318
+ 5 1969
+ 1970 443
= 1971 1
+ 1966 318
+ 1 1973
+ 1969 443
+ 5 1975
= 1976 8
+ 1969 1
+ 17 1050
= 1978 1979
+ 117 8
= 164 1981
all 1982
spec 23 5 1127
spec 1983 132 1984
spec 1980 318 1985
refl 1974
law 1987
subst 1977 1973 1959 1986 1988
+ 1970 1
+ 5 1978
= 1990 1991
spec 23 1 1127
spec 22 1966 1993
spec 1992 318 1994
subst 1972 1974 1960 1989 1995
+ 1 443
= 1963 1997
= 1962 1
+ 1 132
+ 2000 5
+ 5 318
+ 2002 17
= 2003 1
+ 1 441
+ 5 447
= 2006 8
+ 1 318
= 1050 2008
spec 15 132 1127
spec 2009 5 2010
refl 2005
law 2012
subst 2007 441 1966 2011 2013
+ 2002 1
+ 5 1050
= 2015 2016
spec 22 132 1993
spec 2017 5 2018
subst 2004 2005 1967 2014 2019
+ 2000 1018
+ 2002 1961
= 2022 2015
= 1961 1
+ 5 0
add0 5
law 2026
+ 5 48
+ 17 1011
= 2029 25
spec 49 1 1127
refl 2028
law 2032
subst 2030 48 0 2031 2033
+ 1 1011
= 1961 2035
spec 56 5 1127
refl 1018
law 2038
subst 2036 1017 5 2037 2039
subst 2024 2028 2025 2034 2040
subst 2024 2025 5 2027 2041
refl 2021
law 2043
subst 2023 1018 5 2042 2044
+ 1 1961
= 1962 2046
= 1915 1
+ 2000 0
add0 2000
law 2050
+ 2000 1909
+ 2002 1883
= 2053 2015
= 1883 1
* 0 2002
spec 49 2002 1127
= 1883 48
+ 443 1
= 2059 1997
spec 15 318 1127
spec 2060 5 2061
refl 1909
law 2063
subst 2058 996 2002 2062 2064
subst 2055 2056 0 2057 2065
refl 2052
law 2067
subst 2054 1909 0 2066 2068
+ 1 1883
= 1915 2070
= 1914 1
* 51 2000
* 51 2002
= 2074 1
* 51 132
+ 55 2076
* 51 318
+ 1017 2078
= 2079 1
+ 1 2076
+ 5 2078
= 2082 8
spec 56 132 1127
refl 2081
law 2085
subst 2083 2076 132 2084 2086
+ 1 2078
= 2079 2088
spec 56 1 1127
refl 2077
law 2091
subst 2089 55 1 2090 2092
subst 2080 2081 2000 2087 2093
* 51 8
+ 1017 55
= 2095 2096
all 2097
spec 74 51 1127
spec 2098 1 2099
spec 2097 132 2100
subst 2075 2077 2000 2094 2101
= 1914 55
spec 2009 1 2010
refl 1938
law 2105
subst 2103 133 2000 2104 2106
subst 2072 2073 2000 2102 2107
refl 1939
law 2109
subst 2071 1938 2000 2108 2110
subst 2048 2052 2049 2069 2111
subst 2048 2049 2000 2051 2112
refl 1940
law 2114
subst 2047 1939 2000 2113 2115
subst 1999 2021 2001 2045 2116
subst 1999 2001 1967 2020 2117
refl 1941
law 2119
subst 1998 1940 1967 2118 2120
subst 1965 1968 1960 1996 2121
subst 1964 1941 1960 2122 2120
+ 1 2002
+ 2124 132
+ 17 443
+ 5 2126
+ 2127 318
= 2128 1
+ 2002 132
+ 1 2130
+ 2126 318
+ 5 2132
= 2133 8
= 2132 1
+ 318 132
+ 5 2136
+ 17 990
= 2138 25
spec 2060 132 2061
refl 2137
law 2141
subst 2139 2136 1958 2140 2142
+ 2126 1
+ 17 2059
= 2144 2145
spec 1983 318 1984
spec 2146 132 2147
subst 2135 2137 1959 2143 2148
refl 2131
law 2150
subst 2134 2130 1959 2149 2151
+ 2127 1
+ 5 2144
= 2153 2154
spec 22 2002 1993
spec 2155 132 2156
subst 2129 2131 1960 2152 2157
= 1956 2008
= 1955 1
+ 2126 5
= 2161 1
+ 5 2008
+ 5 118
= 1981 2164
all 2165
spec 34 5 1127
spec 2166 1 2167
spec 32 318 2168
+ 443 5
+ 17 2170
= 2171 25
spec 2060 1 2061
refl 2016
law 2174
subst 2172 1050 2008 2173 2175
spec 2146 1 2147
subst 2162 2016 2163 2176 2177
subst 2162 2163 2124 2169 2178
+ 2002 1012
+ 2126 1954
= 2181 2144
= 1954 1
spec 3 1 1127
+ 0 55
+ 0 1017
= 2186 2
refl 2185
law 2188
subst 2187 55 1 2090 2189
+ 1 1017
= 1954 2191
spec 49 5 1127
refl 1012
law 2194
subst 2192 1011 0 2193 2195
subst 2183 2185 2 2190 2196
subst 2183 2 1 2184 2197
refl 2180
law 2199
subst 2182 1012 1 2198 2200
+ 1 1954
= 1955 2202
= 1910 1
+ 0 2002
spec 3 2002 1127
+ 0 1914
+ 0 1887
= 2208 2
= 1887 1
* 51 2126
= 2211 1
* 51 443
+ 1009 2213
= 2214 1
+ 17 2213
= 2216 25
spec 56 318 1127
refl 2082
law 2219
subst 2217 2078 318 2218 2220
+ 1 2213
= 2214 2222
refl 2079
law 2224
subst 2223 1017 5 2037 2225
subst 2215 2082 2002 2221 2226
* 51 25
+ 1009 55
= 2228 2229
spec 2098 5 2099
spec 2230 318 2231
subst 2212 2079 2002 2227 2232
= 1887 55
refl 1914
law 2235
subst 2234 996 2002 2062 2236
subst 2210 2074 2002 2233 2237
refl 2207
law 2239
subst 2209 1914 2002 2238 2240
+ 1 1887
= 1910 2242
= 1909 1
* 0 2000
spec 49 2000 1127
= 1909 48
refl 1934
law 2248
subst 2247 133 2000 2104 2249
subst 2244 2245 0 2246 2250
refl 1935
law 2252
subst 2243 1934 0 2251 2253
subst 2204 2207 2205 2241 2254
subst 2204 2205 2002 2206 2255
refl 1936
law 2257
subst 2203 1935 2002 2256 2258
subst 2160 2180 2015 2201 2259
subst 2160 2015 2124 2179 2260
refl 1937
law 2262
subst 2159 1936 2124 2261 2263
subst 1957 2125 1960 2158 2264
subst 1957 1960 1941 2123 2265
mp 1942 1127 2266
+ 1011 288
+ 132 2268
+ 2269 17
+ 286 48
+ 318 2271
+ 2272 117
= 2270 2273
+ 1944 2272
+ 1947 2269
= 2275 2276
+ 1954 1915
+ 2278 1954
* 274 17
+ 2280 1011
+ 443 2281
+ 2279 2282
+ 1961 1910
+ 2284 1961
+ 689 286
+ 318 2286
+ 2285 2287
= 2283 2288
+ 2287 1
+ 2282 132
= 2290 2291
+ 2279 1
+ 2285 132
= 2293 2294
imp 2292 2295
imp 2289 2296
+ 1010 1888
+ 2298 1010
* 274 117
+ 2300 689
+ 444 2301
+ 2299 2302
+ 1016 1884
+ 2304 1016
+ 692 2280
+ 443 2306
+ 2305 2307
= 2303 2308
+ 2307 1
+ 2302 5
= 2310 2311
+ 2299 1
+ 2305 5
= 2313 2314
imp 2312 2315
imp 2309 2316
all 2317
* 0 132
+ 2319 1015
+ 539 132
* 0 2321
+ 1858 2322
+ 2320 2323
+ 2324 2320
+ 2325 17
+ 2076 692
* 51 2321
+ 1854 2328
+ 2327 2329
+ 2330 2327
+ 2319 2300
+ 444 2332
+ 2331 2333
= 2326 2334
+ 2333 1
= 2336 18
+ 2325 1
+ 2331 5
= 2338 2339
imp 2337 2340
imp 2335 2341
all 2342
all 2343
* 0 318
+ 2345 2076
+ 707 318
* 0 2347
+ 2328 2348
+ 2346 2349
+ 2350 2346
+ 2351 17
+ 2078 2319
* 51 2347
+ 2322 2354
+ 2353 2355
+ 2356 2353
+ 2357 117
= 2352 2358
+ 2351 1
+ 2357 5
= 2360 2361
imp 992 2362
imp 2359 2363
all 2364
all 2365
all 2366
* 0 443
+ 2368 2078
+ 710 443
* 0 2370
+ 2354 2371
+ 2369 2372
+ 2373 2369
+ 2374 17
= 2375 481
+ 2374 1
= 2377 441
imp 992 2378
imp 2376 2379
all 2380
all 2381
all 2382
all 2383
spec 1058 1944 1127
spec 2384 1947 2385
spec 2367 2269 2386
spec 2344 2272 2387
spec 2318 117 2388
spec 2297 17 2389
= 2283 1
+ 5 1959
+ 5 2392
+ 1 2393
+ 1 2394
+ 1 2395
= 1 2288
= 2288 1
+ 5 2002
+ 5 2399
+ 1 2000
+ 1 2401
+ 2400 2402
+ 17 2126
+ 17 2404
+ 2405 2400
= 2406 1
+ 1 2392
+ 1 2408
+ 1 2409
+ 5 2410
+ 318 443
+ 17 2412
+ 17 2413
+ 5 2414
+ 5 2415
+ 5 2416
+ 17 2417
= 2418 1
+ 5 2409
+ 1 2420
+ 17 2416
+ 5 2422
= 2423 8
= 2422 1
+ 5 2408
+ 1 2426
+ 17 2415
+ 5 2428
= 2429 8
spec 32 2392 2168
refl 2427
law 2432
subst 2430 2426 2394 2431 2433
spec 32 2408 2168
subst 2425 2427 2395 2434 2435
refl 2421
law 2437
subst 2424 2420 2395 2436 2438
spec 32 2409 2168
subst 2419 2421 2396 2439 2440
+ 2399 2402
+ 5 2442
+ 2404 2400
+ 17 2444
= 2445 25
= 2444 1
+ 1 1960
+ 1 2448
+ 5 2449
+ 5 2413
+ 5 2451
+ 5 2452
+ 17 2453
= 2454 1
+ 5 2448
+ 1 2456
+ 17 2452
+ 5 2458
= 2459 8
= 2458 1
+ 5 1960
+ 1 2462
+ 17 2451
+ 5 2464
= 2465 8
spec 32 1959 2168
refl 2463
law 2468
subst 2466 2462 2408 2467 2469
spec 32 1960 2168
subst 2461 2463 2409 2470 2471
refl 2457
law 2473
subst 2460 2456 2409 2472 2474
spec 32 2448 2168
subst 2455 2457 2410 2475 2476
+ 2002 2402
+ 5 2478
+ 2126 2400
+ 17 2480
= 2481 25
= 2480 1
+ 1 1958
+ 1 2484
+ 1 2485
+ 5 2486
+ 5 2412
+ 5 2488
+ 5 2489
+ 17 2490
= 2491 1
+ 5 2485
+ 1 2493
+ 17 2489
+ 5 2495
= 2496 8
= 2495 1
+ 5 2484
+ 1 2499
+ 17 2488
+ 5 2501
= 2502 8
spec 32 1958 2168
refl 2500
law 2505
subst 2503 2499 1960 2504 2506
spec 32 2484 2168
subst 2498 2500 2448 2507 2508
refl 2494
law 2510
subst 2497 2493 2448 2509 2511
spec 32 2485 2168
subst 2492 2494 2449 2512 2513
+ 318 2402
+ 5 2515
+ 443 2400
+ 17 2517
= 2518 25
= 2517 1
+ 318 2401
+ 1 2521
+ 443 2399
+ 5 2523
= 2524 8
= 2523 1
+ 318 2000
+ 1 2527
+ 443 2002
+ 5 2529
= 2530 8
= 2529 1
+ 1 2136
+ 5 990
= 2534 8
refl 2533
law 2536
subst 2535 2136 1958 2140 2537
+ 443 8
+ 5 2059
= 2539 2540
+ 444 8
+ 444 1
+ 5 2543
= 2542 2544
all 2545
spec 34 318 1127
spec 2546 1 2547
spec 2541 132 2548
subst 2532 2533 2484 2538 2549
refl 2528
law 2551
subst 2531 2527 2484 2550 2552
spec 2541 2000 2548
subst 2526 2528 2485 2553 2554
refl 2522
law 2556
subst 2525 2521 2485 2555 2557
spec 2541 2401 2548
subst 2520 2522 2486 2558 2559
refl 2516
law 2561
subst 2519 2515 2486 2560 2562
spec 2146 2402 2147
subst 2483 2516 2487 2563 2564
subst 2483 2487 2449 2514 2565
refl 2479
law 2567
subst 2482 2478 2449 2566 2568
+ 2404 1
+ 17 2144
= 2570 2571
spec 1983 2002 1984
spec 2572 2402 2573
subst 2447 2479 2450 2569 2574
subst 2447 2450 2410 2477 2575
refl 2443
law 2577
subst 2446 2442 2410 2576 2578
+ 2405 1
+ 17 2570
= 2580 2581
spec 1983 2399 1984
spec 2582 2402 2583
subst 2407 2443 2411 2579 2584
subst 2407 2411 2396 2441 2585
+ 2400 2269
+ 2405 2287
= 2588 2580
= 2287 1
+ 1 1
+ 1 2591
+ 132 2592
+ 5 5
+ 5 2594
+ 318 2595
= 2596 1
+ 132 2591
+ 1 2598
+ 318 2594
+ 5 2600
= 2601 8
= 2600 1
+ 1 133
+ 5 996
= 2605 8
refl 2604
law 2607
subst 2606 133 2000 2104 2608
+ 318 8
= 2610 2016
all 2541
spec 34 132 1127
spec 2612 1 2613
spec 2611 1 2614
subst 2603 2604 2401 2609 2615
refl 2599
law 2617
subst 2602 2598 2401 2616 2618
spec 2611 2591 2614
subst 2597 2599 2402 2619 2620
= 2287 1050
= 2286 1
+ 0 2592
spec 3 2592 1127
+ 0 286
= 2626 2
= 286 1
+ 51 51
+ 51 2629
* 2630 1
* 2630 5
= 2632 1
* 2629 1
+ 55 2634
* 2629 5
+ 1017 2636
= 2637 1
+ 1 2634
+ 5 2636
= 2640 8
= 2636 1
+ 55 55
+ 1017 1017
= 2644 1
+ 1 55
+ 5 1017
= 2647 8
refl 2646
law 2649
subst 2648 55 1 2090 2650
= 2644 2191
refl 2643
law 2653
subst 2652 55 1 2090 2654
subst 2645 2646 2591 2651 2655
= 2634 2643
+ 51 5
* 2658 1
+ 55 59
= 2659 2660
all 2661
spec 80 51 1127
spec 2662 51 2663
spec 2657 1 2664
subst 2642 2643 2591 2656 2665
refl 2639
law 2667
subst 2641 2634 2591 2666 2668
+ 1 2636
= 2637 2670
refl 2635
law 2672
subst 2671 55 1 2090 2673
subst 2638 2639 2592 2669 2674
= 2631 2635
spec 2662 2629 2663
spec 2676 1 2677
subst 2633 2635 2592 2675 2678
= 286 64
= 274 1
+ 2629 51
+ 2629 1
+ 51 221
= 2683 2684
+ 2658 1
+ 51 8
= 2686 2687
all 2688
spec 23 51 1127
spec 2689 51 2690
spec 2685 51 2691
s 2629
= 1 2682
= 2682 1
+ 2629 0
s 2696
= 2697 198
add0 2629
law 2699
refl 2697
law 2701
subst 2698 2696 2629 2700 2702
addS 2629 0
law 2704
subst 2695 2697 2693 2703 2705
refl 2682
law 2707
subst 2694 2682 2693 2706 2708
= 274 198
= 1 2629
= 2629 1
+ 51 0
s 2713
= 2714 198
add0 51
law 2716
refl 2714
law 2718
subst 2715 2713 51 2717 2719
addS 51 0
law 2721
subst 2712 2714 273 2720 2722
refl 2629
law 2724
subst 2711 2629 273 2723 2725
refl 274
law 2727
subst 2710 273 2629 2726 2728
subst 2681 2693 2682 2709 2729
subst 2681 2682 2630 2692 2730
refl 288
law 2732
subst 2680 274 2630 2731 2733
subst 2628 2631 2592 2679 2734
refl 289
law 2736
subst 2627 288 2592 2735 2737
+ 1 286
= 2286 2739
refl 2268
law 2741
subst 2740 1011 0 2193 2742
subst 2623 289 2624 2738 2743
subst 2623 2624 2592 2625 2744
refl 2269
law 2746
subst 2622 2268 2592 2745 2747
subst 2590 2593 2402 2621 2748
refl 2587
law 2750
subst 2589 2269 2402 2749 2751
+ 1 2287
= 2288 2753
= 2285 1
+ 2399 5
+ 2404 17
= 2757 1
+ 2002 5
+ 5 2759
+ 2126 17
+ 17 2761
= 2762 25
= 2761 1
+ 17 995
= 2765 25
refl 2605
law 2767
subst 2766 996 2002 2062 2768
spec 2146 5 2147
subst 2764 2605 2399 2769 2770
refl 2760
law 2772
subst 2763 2759 2399 2771 2773
spec 2572 5 2573
subst 2758 2760 2400 2774 2775
+ 2399 1018
+ 2404 1961
= 2778 2570
refl 2777
law 2780
subst 2779 1018 5 2042 2781
= 2285 2046
= 2284 1
+ 5 1935
+ 17 1910
= 2786 25
refl 2785
law 2788
subst 2787 1935 2002 2256 2789
+ 1 1910
= 2284 2791
refl 1946
law 2793
subst 2792 1018 5 2042 2794
subst 2784 2785 2399 2790 2795
refl 1947
law 2797
subst 2783 1946 2399 2796 2798
subst 2755 2777 2756 2782 2799
subst 2755 2756 2400 2776 2800
refl 2276
law 2802
subst 2754 1947 2400 2801 2803
subst 2398 2587 2403 2752 2804
subst 2398 2403 2396 2586 2805
subst 2397 2276 2396 2806 2803
+ 2402 2400
+ 2400 2405
= 2809 1
+ 2401 2400
+ 1 2811
+ 2399 2405
+ 5 2813
= 2814 8
= 2813 1
+ 2000 2400
+ 1 2817
+ 2002 2405
+ 5 2819
= 2820 8
= 2819 1
+ 132 2400
+ 1 2823
+ 318 2405
+ 5 2825
= 2826 8
= 2825 1
+ 132 2399
+ 5 2829
+ 318 2404
+ 17 2831
= 2832 25
= 2831 1
+ 132 2002
+ 5 2835
+ 318 2126
+ 17 2837
= 2838 25
+ 318 25
= 2840 1979
spec 2612 5 2613
spec 2841 318 2842
refl 2836
law 2844
subst 2839 2835 1959 2843 2845
spec 2841 2002 2842
subst 2834 2836 2392 2846 2847
refl 2830
law 2849
subst 2833 2829 2392 2848 2850
spec 2841 2399 2842
subst 2828 2830 2393 2851 2852
refl 2824
law 2854
subst 2827 2823 2393 2853 2855
spec 2017 2400 2018
subst 2822 2824 2394 2856 2857
refl 2818
law 2859
subst 2821 2817 2394 2858 2860
+ 2399 1
+ 5 2015
= 2862 2863
spec 22 2000 1993
spec 2864 2400 2865
subst 2816 2818 2395 2861 2866
refl 2812
law 2868
subst 2815 2811 2395 2867 2869
+ 2400 1
+ 5 2862
= 2871 2872
spec 22 2401 1993
spec 2873 2400 2874
subst 2810 2812 2396 2870 2875
+ 2402 2272
+ 2400 2282
= 2878 2871
= 2282 1
+ 17 17
+ 17 2881
+ 443 2882
= 2883 1
+ 443 2881
+ 17 2885
= 2886 25
= 2885 1
+ 443 25
= 2889 2145
spec 2546 5 2547
spec 2890 5 2891
subst 2888 2605 2399 2769 2892
refl 2601
law 2894
subst 2887 2600 2399 2893 2895
spec 2890 2594 2891
subst 2884 2601 2400 2896 2897
= 2282 2059
= 2281 1
+ 2595 0
add0 2595
law 2902
+ 2595 48
+ 2882 1011
+ 2882 1
= 2905 2906
refl 2904
law 2908
subst 2907 48 0 2031 2909
= 2281 2035
= 2280 1
* 2630 17
= 2913 1
* 2629 17
+ 1009 2915
= 2916 1
+ 17 2915
= 2918 25
= 2915 1
+ 1009 1009
= 2921 1
+ 17 1009
= 2923 25
refl 2647
law 2925
subst 2924 1017 5 2037 2926
+ 1 1009
= 2921 2928
refl 2644
law 2930
subst 2929 1017 5 2037 2931
subst 2922 2647 2594 2927 2932
spec 2657 5 2664
subst 2920 2644 2594 2933 2934
refl 2640
law 2936
subst 2919 2636 2594 2935 2937
+ 1 2915
= 2916 2939
refl 2637
law 2941
subst 2940 1017 5 2037 2942
subst 2917 2640 2595 2938 2943
spec 2676 5 2677
subst 2914 2637 2595 2944 2945
* 1 17
= 2280 2947
refl 286
law 2949
subst 2948 274 2630 2731 2950
subst 2912 2632 2595 2946 2951
refl 2271
law 2953
subst 2911 286 2595 2952 2954
subst 2900 2904 2901 2910 2955
subst 2900 2901 2595 2903 2956
refl 2272
law 2958
subst 2899 2271 2595 2957 2959
subst 2880 2596 2400 2898 2960
refl 2877
law 2962
subst 2879 2272 2400 2961 2963
+ 1 2282
= 2283 2965
= 2279 1
+ 2401 1
= 2756 1
+ 2000 1
+ 1 2970
= 2760 8
= 2759 1
spec 2017 1 2018
subst 2973 2604 2401 2609 2974
refl 2971
law 2976
subst 2972 2970 2401 2975 2977
spec 2864 1 2865
subst 2969 2971 2402 2978 2979
+ 2401 1012
+ 2399 1954
= 2982 2862
refl 2981
law 2984
subst 2983 1012 1 2198 2985
= 2279 2202
= 2278 1
+ 1 1939
+ 5 1915
= 2990 8
refl 2989
law 2992
subst 2991 1939 2000 2113 2993
+ 1 1915
= 2278 2995
refl 1943
law 2997
subst 2996 1012 1 2198 2998
subst 2988 2989 2401 2994 2999
refl 1944
law 3001
subst 2987 1943 2401 3000 3002
subst 2967 2981 2968 2986 3003
subst 2967 2968 2402 2980 3004
refl 2275
law 3006
subst 2966 1944 2402 3005 3007
subst 2391 2877 2808 2964 3008
subst 2391 2808 2396 2876 3009
subst 2391 2396 2276 2807 3010
mp 2277 2390 3011
+ 2287 117
= 3013 1
+ 523 0
+ 3015 286
= 3016 1
+ 563 2280
= 3018 1
+ 117 318
+ 5 3020
+ 5 3021
+ 5 3022
= 1 2291
= 2291 1
+ 2400 117
+ 2405 132
= 3027 1
+ 2399 117
+ 5 3029
+ 2404 132
+ 17 3031
= 3032 25
= 3031 1
+ 2002 117
+ 5 3035
+ 2126 132
+ 17 3037
= 3038 25
= 3037 1
+ 5 523
+ 17 563
= 3042 25
spec 2060 117 2061
refl 3041
law 3045
subst 3043 523 3020 3044 3046
spec 2146 117 2147
subst 3040 3041 3021 3047 3048
refl 3036
law 3050
subst 3039 3035 3021 3049 3051
spec 2572 117 2573
subst 3034 3036 3022 3052 3053
refl 3030
law 3055
subst 3033 3029 3022 3054 3056
spec 2582 117 2583
subst 3028 3030 3023 3057 3058
= 2291 2000
refl 2273
law 3061
subst 3060 2272 2400 2961 3062
subst 3025 3026 3023 3059 3063
subst 3024 2273 3023 3064 3062
+ 3020 2595
+ 132 443
+ 3067 2882
= 3068 1
+ 117 2400
+ 132 2405
= 3071 1
+ 117 2399
+ 5 3073
+ 132 2404
+ 17 3075
= 3076 25
= 3075 1
+ 117 2002
+ 5 3079
+ 132 2126
+ 17 3081
= 3082 25
+ 132 25
+ 17 133
= 3084 3085
all 2611
spec 34 117 1127
spec 3087 5 3088
spec 3086 318 3089
refl 3080
law 3091
subst 3083 3079 3021 3090 3092
spec 3086 2002 3089
subst 3078 3080 3022 3093 3094
refl 3074
law 3096
subst 3077 3073 3022 3095 3097
spec 3086 2399 3089
subst 3072 3074 3023 3098 3099
+ 117 2596
+ 132 2883
= 3102 133
refl 3101
law 3104
subst 3103 2596 2400 2898 3105
+ 3067 1
+ 132 2059
= 3107 3108
+ 996 1
= 3110 2610
all 3111
spec 23 117 1127
spec 3112 318 3113
spec 3109 2595 3114
subst 3069 3101 3070 3106 3115
subst 3069 3070 3023 3100 3116
+ 3020 286
+ 3067 2280
= 3119 3107
refl 3118
law 3121
subst 3120 286 2595 2952 3122
+ 1 2280
= 3018 3124
refl 969
law 3126
subst 3125 523 3020 3044 3127
subst 3019 3118 3066 3123 3128
subst 3019 3066 3023 3117 3129
subst 3019 3023 2273 3065 3130
= 1 3018
subst 3132 969 971 1127 3127
subst 3017 969 2273 3131 3133
+ 1 425
+ 1 3135
+ 1 3136
= 1 3016
+ 425 2592
= 3066 1
+ 17 2402
= 3070 1
+ 17 2401
+ 1 3143
= 3074 8
= 3073 1
+ 17 2000
+ 1 3147
= 3080 8
+ 132 8
+ 5 133
= 3150 3151
all 3152
spec 34 17 1127
spec 3153 1 3154
spec 2165 132 3155
refl 3148
law 3157
subst 3149 3147 3135 3156 3158
spec 2165 2000 3155
subst 3146 3148 3136 3159 3160
refl 3144
law 3162
subst 3145 3143 3136 3161 3163
spec 2165 2401 3155
subst 3142 3144 3137 3164 3165
+ 17 2593
= 3101 118
refl 3167
law 3169
subst 3168 2593 2402 2621 3170
+ 3020 1
+ 117 1050
= 3172 3173
+ 441 1
= 3175 3150
all 3176
spec 23 17 1127
spec 3177 132 3178
spec 3174 2592 3179
subst 3140 3167 3141 3171 3180
subst 3140 3141 3137 3166 3181
+ 425 288
= 3118 3172
refl 3183
law 3185
subst 3184 288 2592 2735 3186
= 3016 2739
= 3015 1
+ 425 0
add0 425
law 3191
+ 1 0
= 3015 3193
spec 2009 17 2010
refl 970
law 3196
subst 3194 138 425 3195 3197
subst 3189 3190 425 3192 3198
refl 971
law 3200
subst 3188 970 425 3199 3201
subst 3017 3183 3139 3187 3202
subst 3017 3139 3137 3182 3203
subst 3138 971 3137 3204 3201
+ 2402 17
= 3026 1
+ 2401 17
+ 1 3208
= 3030 8
= 3029 1
+ 2000 17
+ 1 3212
= 3036 8
= 3035 1
+ 1 138
= 3041 8
refl 3216
law 3218
subst 3217 138 425 3195 3219
spec 2017 17 2018
subst 3215 3216 3135 3220 3221
refl 3213
law 3223
subst 3214 3212 3135 3222 3224
spec 2864 17 2865
subst 3211 3213 3136 3225 3226
refl 3209
law 3228
subst 3210 3208 3136 3227 3229
spec 2873 17 2874
subst 3207 3209 3137 3230 3231
+ 1 117
= 3013 3233
refl 2270
law 3235
subst 3234 2269 2402 2749 3236
subst 3014 3206 3137 3232 3237
subst 3014 3137 971 3205 3238
subst 3014 971 2273 3134 3239
mp 2274 3012 3240
mp 1949 2267 3241
intro 3242
mp 1952 1953 3243
intro 3244
mp 1932 1933 3245
intro 3246
mp 1907 1908 3247
intro 3248
mp 1881 1882 3249
intro 3250
mp 1853 1127 3251
intro 3252
gen 3253
mp 974 1127 3254
intro 3255
dne 3256
mp 1835 1127 3257
intro 3258
gen 3259
mp 977 1127 3260
intro 3261
dne 3262
intro 3263
gen 3264
gen 3265
gen 3266
gen 3267
mp 1064 1818 3268
intro 3269
+ 1050 377
+ 441 377
= 3271 3272
+ 2170 1
+ 447 1
= 3274 3275
= 2170 447
imp 3276 3277
+ 444 17
+ 3279 1
= 3280 8
= 3279 5
imp 3281 3282
all 3283
spec 40 1050 1127
spec 3284 441 3285
spec 3278 377 3286
mp 3273 3287 1127
intro 3288
+ 2170 481
= 3290 1
+ 447 118
+ 542 441
= 3293 1
+ 481 18
+ 2136 377
= 3296 1
+ 117 132
+ 17 3298
+ 5 3299
+ 447 481
= 1 3301
= 3301 1
+ 1966 427
+ 1969 3298
= 3305 1
+ 132 427
+ 5 3307
+ 318 3298
+ 17 3309
= 3310 25
= 3309 1
+ 17 481
+ 117 2136
= 3314 118
spec 2009 117 2010
refl 3313
law 3317
subst 3315 481 3298 3316 3318
+ 318 118
= 3320 3173
spec 2612 17 2613
spec 3321 117 3322
subst 3312 3313 3299 3319 3323
refl 3308
law 3325
subst 3311 3307 3299 3324 3326
spec 1980 427 1985
subst 3306 3308 3300 3327 3328
+ 1966 377
+ 1969 481
= 3331 1978
= 133 2000
spec 15 117 1127
spec 3333 17 3334
refl 3330
law 3336
subst 3332 377 427 3335 3337
+ 1 481
= 3301 3339
refl 3272
law 3341
subst 3340 441 1966 2011 3342
subst 3303 3330 3304 3338 3343
subst 3303 3304 3300 3329 3344
subst 3302 3272 3300 3345 3342
+ 5 17
+ 3298 3347
+ 1958 427
= 3349 1
+ 5 425
+ 117 3351
+ 17 3020
+ 132 3353
= 3354 1
+ 117 425
+ 5 3356
+ 132 3020
+ 17 3358
= 3359 25
+ 132 118
+ 117 133
= 3361 3362
spec 3087 17 3088
spec 3363 132 3364
refl 3357
law 3366
subst 3360 3356 3299 3365 3367
spec 3086 425 3089
subst 3355 3357 3300 3368 3369
+ 132 3347
+ 117 3371
+ 318 427
+ 132 3373
= 3374 133
= 3373 1
+ 5 138
+ 17 523
= 3378 25
refl 3377
law 3380
subst 3379 138 425 3195 3381
spec 2841 17 2842
subst 3376 3377 3351 3382 3383
refl 3372
law 3385
subst 3375 3371 3351 3384 3386
+ 1958 1
+ 132 1050
= 3388 3389
spec 3112 132 3113
spec 3390 3347 3391
subst 3350 3372 3352 3387 3392
subst 3350 3352 3300 3370 3393
+ 3298 18
+ 1958 377
= 3396 3388
= 118 3233
spec 15 17 1127
spec 3398 5 3399
refl 3395
law 3401
subst 3397 18 3347 3400 3402
+ 1 377
= 3296 3404
refl 3295
law 3406
subst 3405 481 3298 3316 3407
subst 3297 3395 3348 3403 3408
subst 3297 3348 3300 3394 3409
subst 3297 3300 3272 3346 3410
= 2005 3296
= 1 542
refl 447
law 3414
subst 3413 447 481 1127 3415
+ 2136 1
= 3417 3296
= 1 441
refl 118
law 3420
subst 3419 118 18 1127 3421
subst 3418 18 118 3422 3407
subst 3412 481 447 3416 3423
subst 3294 3295 3272 3411 3424
+ 1 3353
= 1 3293
+ 1969 3233
+ 117 443
+ 3429 1966
= 3430 1
+ 1 3020
+ 17 3432
spec 2165 3020 3155
+ 318 3233
+ 17 3435
+ 443 1966
+ 117 3437
= 3438 118
= 3437 1
+ 1 523
+ 5 563
= 3442 8
refl 3441
law 3444
subst 3443 523 3020 3044 3445
spec 2541 117 2548
subst 3440 3441 3432 3446 3447
refl 3436
law 3449
subst 3439 3435 3432 3448 3450
+ 3429 1
+ 117 2059
= 3452 3453
spec 3177 318 3178
spec 3454 3233 3455
subst 3431 3436 3433 3451 3456
subst 3431 3433 3426 3434 3457
+ 1969 118
+ 3429 441
= 3460 3452
spec 3333 1 3334
refl 3459
law 3463
subst 3461 118 3233 3462 3464
= 3293 2005
spec 2060 17 2061
refl 3292
law 3468
subst 3466 447 1969 3467 3469
subst 3294 3459 3428 3465 3470
subst 3294 3428 3426 3458 3471
subst 3427 3292 3426 3472 3469
+ 2008 427
+ 5 443
+ 3475 3298
= 3476 1
+ 1 3373
+ 443 3298
+ 5 3479
= 3480 8
= 3479 1
+ 117 563
= 3483 118
refl 3378
law 3485
subst 3484 523 3020 3044 3486
+ 443 118
= 3488 3453
spec 2546 17 2547
spec 3489 117 3490
subst 3482 3378 3353 3487 3491
refl 3478
law 3493
subst 3481 3373 3353 3492 3494
+ 3475 1
= 3496 2540
spec 22 318 1993
spec 3497 427 3498
subst 3477 3478 3426 3495 3499
+ 2008 377
+ 3475 481
= 3502 3496
refl 3501
law 3504
subst 3503 377 427 3335 3505
= 3290 3339
refl 3271
law 3508
subst 3507 1050 2008 2173 3509
subst 3291 3501 3474 3506 3510
subst 3291 3474 3426 3500 3511
subst 3291 3426 3292 3473 3512
subst 3291 3292 3272 3425 3513
mp 3273 3289 3514
intro 3515
intro 3516
gen 3517
gen 3518
gen 3519
gen 3520
gen 3521
gen 3522
mp 1059 3270 3523
intro 3524
+ 3015 288
= 1141 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
+ 563 0
+ 3534 288
= 721 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
+ 958 286
+ 561 0
+ 3544 288
= 3543 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
+ 2346 1010
+ 1010 2353
+ 3554 1010
+ 3553 3555
+ 3556 286
+ 2353 1016
+ 1016 2346
+ 3559 1016
+ 3558 3560
+ 3561 0
+ 3562 288
= 3557 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
+ 1013 1023
+ 3571 563
+ 1019 1026
+ 3573 561
= 3572 3574
+ 2320 1954
+ 1954 2327
+ 3577 1954
+ 3576 3578
+ 3579 561
+ 2327 1961
+ 1961 2320
+ 3582 1961
+ 3581 3583
+ 3584 958
= 3580 3585
+ 2369 2320
+ 2213 2345
+ 2320 3588
+ 3589 2320
+ 3587 3590
+ 3591 286
+ 3588 2327
+ 2327 2369
+ 3594 2327
+ 3593 3595
+ 3596 17
+ 3597 288
= 3592 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
+ 956 17
+ 3606 288
= 1240 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3605 3614
imp 3586 3615
+ 3556 5
+ 3561 956
= 3617 3618
* 0 444
+ 3620 2213
+ 3621 2346
* 51 444
+ 3623 2368
+ 2346 3624
+ 3625 2346
+ 3622 3626
+ 3627 286
+ 3624 2353
+ 2353 3621
+ 3630 2353
+ 3629 3631
+ 3632 17
+ 3633 288
= 3628 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
+ 377 288
= 709 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3641 3649
imp 3619 3650
all 3651
+ 3591 5
= 3653 3597
* 0 539
+ 3655 3623
+ 3656 2369
* 51 539
+ 3658 3620
+ 2369 3659
+ 3660 2369
+ 3657 3661
+ 3662 286
+ 3659 3588
+ 3588 3656
+ 3665 3588
+ 3664 3666
+ 3667 17
+ 3668 288
= 3663 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
+ 132 286
= 3677 3642
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3676 3684
imp 3654 3685
all 3686
all 3687
+ 3627 5
= 3689 377
* 0 707
+ 3691 3658
+ 3692 3621
* 51 707
+ 3694 3655
+ 3621 3695
+ 3696 3621
+ 3693 3697
+ 3698 286
+ 447 288
= 3699 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 3684
imp 3690 3708
all 3709
all 3710
all 3711
+ 443 286
= 3713 3700
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 3684
imp 442 3721
all 3722
all 3723
all 3724
all 3725
spec 472 274 1127
spec 3726 3571 3727
spec 3712 3573 3728
spec 3688 561 3729
spec 3652 563 3730
spec 3616 0 3731
+ 3576 444
+ 3581 539
= 3733 3734
+ 3578 1
+ 3583 443
= 3736 3737
+ 3579 2543
= 3739 3585
imp 3738 3740
imp 3735 3741
+ 3553 539
+ 3558 707
= 3743 3744
+ 3555 1
+ 3560 5
= 3746 3747
+ 539 1
+ 3556 3749
+ 707 5
+ 3561 3751
= 3750 3752
imp 3748 3753
imp 3745 3754
all 3755
+ 3587 707
+ 3593 710
= 3757 3758
+ 3590 1
= 3760 18
+ 707 1
+ 3591 3762
+ 3593 17
+ 710 5
+ 3764 3765
= 3763 3766
imp 3761 3767
imp 3759 3768
all 3769
all 3770
+ 3622 710
+ 3629 706
= 3772 3773
+ 3622 117
+ 710 1
+ 3775 3776
+ 3629 17
+ 706 5
+ 3778 3779
= 3777 3780
imp 992 3781
imp 3774 3782
all 3783
all 3784
all 3785
+ 3657 132
+ 3664 1252
= 3787 3788
+ 3657 117
+ 3790 133
+ 3664 17
+ 1252 5
+ 3792 3793
= 3791 3794
imp 992 3795
imp 3789 3796
all 3797
all 3798
all 3799
all 3800
+ 3693 132
+ 3695 3624
+ 3803 318
= 3802 3804
+ 3693 117
+ 3806 133
+ 3803 17
+ 3808 996
= 3807 3809
imp 992 3810
imp 3805 3811
all 3812
all 3813
all 3814
all 3815
all 3816
* 0 710
+ 3818 3694
+ 3819 3656
+ 3820 132
= 3821 990
+ 3820 117
+ 3823 133
= 3824 997
imp 992 3825
imp 3822 3826
all 3827
all 3828
all 3829
all 3830
all 3831
all 3832
spec 1007 1013 1127
spec 3833 1019 3834
spec 3817 444 3835
spec 3801 443 3836
spec 3786 1023 3837
spec 3771 1026 3838
spec 3756 318 3839
spec 3742 132 3840
mp 1021 3841 1127
mp 1028 3842 1127
mp 3575 3732 3843
+ 2306 286
+ 2301 0
+ 3846 288
= 3845 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
+ 2268 3573
+ 2271 3571
= 3855 3856
+ 2286 3584
+ 2281 3579
= 3858 3859
+ 2332 286
* 274 132
+ 3862 692
+ 3863 17
+ 3864 288
= 3861 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 3605
imp 3860 3873
+ 2306 5
+ 2301 3556
= 3875 3876
+ 2345 3862
+ 3878 286
* 274 318
+ 3880 2319
+ 3881 17
+ 3882 288
= 3879 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
= 3628 3642
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3890 3897
imp 3877 3898
all 3899
+ 2332 5
= 3901 3864
+ 2368 3880
+ 3903 286
* 274 443
+ 3905 2345
+ 3906 17
+ 3907 288
= 3904 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 3684
imp 3902 3916
all 3917
all 3918
+ 3878 5
= 3920 377
+ 3620 3905
+ 3922 286
= 3923 3700
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 3684
imp 3921 3931
all 3932
all 3933
all 3934
spec 3726 2268 3727
spec 3935 2271 3936
spec 3919 3571 3937
spec 3900 3573 3938
spec 3874 0 3939
= 3858 1
+ 5 427
+ 5 3942
+ 5 3943
+ 1 3944
+ 1 3945
+ 1 3946
= 1 3859
= 3859 1
+ 1 427
+ 1 3950
+ 1 3951
+ 2595 3952
+ 5 3298
+ 5 3954
+ 5 3955
+ 2882 3956
= 3957 1
+ 1 3943
+ 1 3959
+ 1 3960
+ 5 3961
+ 17 3299
+ 5 3963
+ 5 3964
+ 5 3965
+ 17 3966
= 3967 1
+ 5 3960
+ 1 3969
+ 17 3965
+ 5 3971
= 3972 8
= 3971 1
+ 5 3959
+ 1 3975
+ 17 3964
+ 5 3977
= 3978 8
spec 32 3943 2168
refl 3976
law 3981
subst 3979 3975 3945 3980 3982
spec 32 3959 2168
subst 3974 3976 3946 3983 3984
refl 3970
law 3986
subst 3973 3969 3946 3985 3987
spec 32 3960 2168
subst 3968 3970 3947 3988 3989
+ 2594 3952
+ 5 3991
+ 2881 3956
+ 17 3993
= 3994 25
= 3993 1
+ 1 3942
+ 1 3997
+ 1 3998
+ 5 3999
+ 5 3300
+ 5 4001
+ 17 4002
= 4003 1
+ 5 3998
+ 1 4005
+ 17 4001
+ 5 4007
= 4008 8
= 4007 1
+ 5 3997
+ 1 4011
+ 17 3300
+ 5 4013
= 4014 8
spec 32 3942 2168
refl 4012
law 4017
subst 4015 4011 3959 4016 4018
spec 32 3997 2168
subst 4010 4012 3960 4019 4020
refl 4006
law 4022
subst 4009 4005 3960 4021 4023
spec 32 3998 2168
subst 4004 4006 3961 4024 4025
+ 5 3952
+ 5 4027
+ 17 3956
+ 17 4029
= 4030 25
= 4029 1
+ 5 3951
+ 1 4033
+ 17 3955
+ 5 4035
= 4036 8
= 4035 1
+ 5 3950
+ 1 4039
+ 17 3954
+ 5 4041
= 4042 8
spec 32 427 2168
refl 4040
law 4045
subst 4043 4039 3997 4044 4046
spec 32 3950 2168
subst 4038 4040 3998 4047 4048
refl 4034
law 4050
subst 4037 4033 3998 4049 4051
spec 32 3951 2168
subst 4032 4034 3999 4052 4053
refl 4028
law 4055
subst 4031 4027 3999 4054 4056
+ 2881 1
+ 17 25
= 4058 4059
spec 1983 5 1984
spec 4060 3952 4061
subst 3996 4028 4000 4057 4062
subst 3996 4000 3961 4026 4063
refl 3992
law 4065
subst 3995 3991 3961 4064 4066
+ 17 4058
= 2906 4068
spec 1983 2594 1984
spec 4069 3952 4070
subst 3958 3992 3962 4067 4071
subst 3958 3962 3947 3990 4072
+ 2595 3571
+ 2882 3579
= 4075 2906
= 3579 1
+ 1 3233
+ 42 4078
+ 5 1966
+ 875 4080
= 4081 1
+ 17 4078
+ 1 4083
+ 117 4080
+ 5 4085
= 4086 8
= 4085 1
+ 17 3233
+ 1 4089
+ 117 1966
+ 5 4091
= 4092 8
spec 2165 117 3155
refl 4090
law 4095
subst 4093 4089 3950 4094 4096
spec 2165 3233 3155
subst 4088 4090 3951 4097 4098
refl 4084
law 4100
subst 4087 4083 3951 4099 4101
+ 875 1
= 4103 2164
spec 22 17 1993
spec 4104 4078 4105
subst 4082 4084 3952 4102 4106
+ 42 1023
+ 875 3578
= 4109 4103
= 3578 1
+ 3233 1
+ 1966 5
= 4113 1
+ 1 118
+ 5 441
= 4116 8
refl 4115
law 4118
subst 4117 118 3233 3462 4119
+ 1966 1
= 4121 3151
spec 22 117 1993
spec 4122 1 4123
subst 4114 4115 4078 4120 4124
+ 3233 1012
+ 1966 1954
= 4127 4121
refl 4126
law 4129
subst 4128 1012 1 2198 4130
= 3578 2202
= 3577 1
+ 1 1016
+ 5 2327
= 4135 8
= 2327 1
add0 117
law 4138
+ 117 689
+ 132 692
= 4141 133
spec 49 17 1127
refl 4140
law 4144
subst 4142 689 0 4143 4145
+ 1 692
= 2327 4147
spec 56 117 1127
refl 1016
law 4150
subst 4148 1015 117 4149 4151
subst 4137 4140 675 4146 4152
subst 4137 675 117 4139 4153
refl 4134
law 4155
subst 4136 1016 117 4154 4156
+ 1 2327
= 3577 4158
refl 1022
law 4160
subst 4159 1012 1 2198 4161
subst 4133 4134 3233 4157 4162
refl 1023
law 4164
subst 4132 1022 3233 4163 4165
subst 4111 4126 4112 4131 4166
subst 4111 4112 4078 4125 4167
refl 4108
law 4169
subst 4110 1023 4078 4168 4170
+ 1 3578
= 3579 4172
= 3576 1
spec 3398 1 3399
+ 17 1012
+ 117 1954
= 4177 118
refl 4176
law 4179
subst 4178 1012 1 2198 4180
= 3576 2202
= 2320 1
+ 0 17
spec 3 17 1127
+ 0 1009
+ 0 1015
= 4187 2
spec 56 17 1127
refl 4186
law 4190
subst 4188 1009 17 4189 4191
+ 1 1015
= 2320 4193
spec 49 117 1127
refl 1010
law 4196
subst 4194 692 0 4195 4197
subst 4183 4186 4184 4192 4198
subst 4183 4184 17 4185 4199
refl 1013
law 4201
subst 4182 1010 17 4200 4202
subst 4174 4176 25 4181 4203
subst 4174 25 42 4175 4204
refl 3571
law 4206
subst 4173 1013 42 4205 4207
subst 4077 4108 4079 4171 4208
subst 4077 4079 3952 4107 4209
refl 4074
law 4211
subst 4076 3571 3952 4210 4212
+ 1 3579
= 3859 4214
refl 3856
law 4216
subst 4215 2271 2595 2957 4217
subst 3949 4074 3953 4213 4218
subst 3949 3953 3947 4073 4219
subst 3948 3856 3947 4220 4217
+ 2592 3944
+ 17 3963
+ 2595 4223
= 4224 1
+ 2591 3944
+ 1 4226
+ 2594 4223
+ 5 4228
= 4229 8
+ 2594 1
+ 5 8
= 4231 4232
spec 22 1 1993
spec 4233 3944 4234
refl 4227
law 4236
subst 4230 4226 3946 4235 4237
+ 2595 1
+ 5 4231
= 4239 4240
spec 22 2591 1993
spec 4241 3944 4242
subst 4225 4227 3947 4238 4243
+ 2592 3573
+ 2595 3584
= 4246 4239
= 3584 1
+ 5 3347
+ 875 4249
+ 17 427
+ 425 4251
= 4252 1
+ 117 4249
+ 5 4254
+ 132 4251
+ 17 4256
= 4257 25
= 4256 1
+ 117 3347
+ 5 4260
+ 17 3307
= 4262 25
= 3307 1
+ 5 377
= 3313 25
refl 4265
law 4267
subst 4266 377 427 3335 4268
spec 3086 17 3089
subst 4264 4265 3942 4269 4270
refl 4261
law 4272
subst 4263 4260 3942 4271 4273
spec 3086 3347 3089
subst 4259 4261 3943 4274 4275
refl 4255
law 4277
subst 4258 4254 3943 4276 4278
+ 425 1
= 4280 3085
spec 1983 117 1984
spec 4281 4249 4282
subst 4253 4255 3944 4279 4283
+ 875 1026
+ 425 3583
= 4286 4280
= 3583 1
+ 3347 5
+ 427 17
= 4290 1
+ 5 18
+ 17 377
= 4293 25
refl 4292
law 4295
subst 4294 18 3347 3400 4296
+ 17 118
= 858 4298
spec 1983 17 1984
spec 4299 5 4300
subst 4291 4292 4249 4297 4301
+ 3347 1018
+ 427 1961
= 4304 858
refl 4303
law 4306
subst 4305 1018 5 2042 4307
= 3583 2046
= 3582 1
+ 5 1010
+ 17 2320
= 4312 25
refl 4311
law 4314
subst 4313 1010 17 4200 4315
+ 1 2320
= 3582 4317
refl 1025
law 4319
subst 4318 1018 5 2042 4320
subst 4310 4311 3347 4316 4321
refl 1026
law 4323
subst 4309 1025 3347 4322 4324
subst 4288 4303 4289 4308 4325
subst 4288 4289 4249 4302 4326
refl 4285
law 4328
subst 4287 1026 4249 4327 4329
+ 1 3583
= 3584 4331
= 3581 1
spec 3333 5 3334
+ 117 1018
+ 132 1961
= 4336 133
refl 4335
law 4338
subst 4337 1018 5 2042 4339
= 3581 2046
refl 1019
law 4342
subst 4341 1016 117 4154 4343
subst 4333 4335 140 4340 4344
subst 4333 140 875 4334 4345
refl 3573
law 4347
subst 4332 1019 875 4346 4348
subst 4248 4285 4250 4330 4349
subst 4248 4250 3944 4284 4350
refl 4245
law 4352
subst 4247 3573 3944 4351 4353
+ 1 3584
= 3858 4355
refl 3855
law 4357
subst 4356 2268 2592 2745 4358
subst 3941 4245 4222 4354 4359
subst 3941 4222 3947 4244 4360
subst 3941 3947 3856 4221 4361
mp 3857 3940 4362
+ 2301 286
+ 2306 0
+ 4365 288
= 4364 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
+ 3863 286
= 4374 393
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
+ 3863 0
+ 4382 288
= 287 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4381 4390
+ 675 288
= 287 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 400 4399
all 4400
spec 686 274 1127
spec 4401 2271 4402
spec 4391 2268 4403
+ 3862 689
+ 4405 286
+ 2319 2280
+ 4407 0
+ 4408 288
= 4406 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
all 4373
spec 704 274 1127
spec 4417 5 4418
spec 4416 1 4419
mp 4373 4404 4420
mp 3854 4363 4421
mp 3570 3844 4422
intro 4423
mp 1028 1127 1127
intro 4425
intro 4426
mp 1030 1127 4427
intro 4428
dne 4429
mp 1028 4424 4430
intro 4431
mp 1021 1127 1127
intro 4433
intro 4434
mp 1030 1127 4435
intro 4436
dne 4437
mp 1021 4432 4438
intro 4439
mp 1031 4440 1127
mp 967 1127 4441
intro 4442
gen 4443
mp 1033 1127 4444
intro 4445
dne 4446
mp 3552 1127 4447
intro 4448
gen 4449
mp 1036 1127 4450
intro 4451
dne 4452
mp 3542 1127 4453
intro 4454
gen 4455
mp 1039 1127 4456
intro 4457
dne 4458
mp 3533 1127 4459
intro 4460
gen 4461
mp 1042 1127 4462
intro 4463
dne 4464
intro 4465
gen 4466
gen 4467
gen 4468
gen 4469
mp 1048 3525 4470
intro 4471
+ 2321 996
= 4473 1
+ 989 118
+ 539 318
+ 4476 441
= 4477 1
+ 990 118
+ 444 443
+ 4480 441
= 4481 1
+ 990 18
+ 4480 377
= 4484 1
+ 993 995
= 1 4486
= 4486 1
+ 2126 2002
+ 117 444
+ 4490 2126
= 4491 1
+ 117 25
= 4493 4298
spec 3153 5 3154
spec 4494 2412 4495
+ 17 2529
+ 444 2126
+ 117 4498
= 4499 118
= 4498 1
+ 17 4480
= 4502 25
+ 1 444
= 2543 4504
spec 15 443 1127
spec 4505 318 4506
refl 2534
law 4508
subst 4503 990 2412 4507 4509
+ 444 25
+ 17 2543
= 4511 4512
+ 539 8
+ 5 3749
= 4514 4515
all 4516
spec 34 443 1127
spec 4517 5 4518
spec 4513 318 4519
subst 4501 2534 2488 4510 4520
refl 4497
law 4522
subst 4500 2529 2488 4521 4523
+ 4490 1
+ 117 2543
= 4525 4526
spec 3177 443 3178
spec 4527 2002 4528
subst 4492 4497 2501 4524 4529
subst 4492 2501 2451 4496 4530
+ 2126 996
+ 4490 995
= 4533 4525
refl 4532
law 4535
subst 4534 996 2002 2062 4536
+ 1 995
= 4486 4538
spec 4505 17 4506
refl 997
law 4541
subst 4539 995 2126 4540 4542
subst 4488 4532 4489 4537 4543
subst 4488 4489 2451 4531 4544
subst 4487 997 2451 4545 4542
+ 2412 3347
+ 443 444
+ 4548 427
= 4549 1
+ 318 2127
+ 17 4490
+ 443 4552
= 4553 1
+ 5 2837
+ 443 4490
+ 17 4556
= 4557 25
spec 3489 443 3490
refl 4555
law 4560
subst 4558 2837 2413 4559 4561
spec 2890 2126 2891
subst 4554 4555 2451 4562 4563
+ 443 3347
+ 318 4565
+ 444 427
+ 443 4567
= 4568 2059
= 4567 1
+ 5 995
+ 17 993
= 4572 25
refl 4571
law 4574
subst 4573 995 2126 4540 4575
spec 4513 17 4519
subst 4570 4571 2127 4576 4577
refl 4566
law 4579
subst 4569 4565 2127 4578 4580
+ 4548 1
+ 443 2543
= 4582 4583
+ 444 5
+ 4585 1
= 4586 2542
all 4587
spec 23 318 1127
spec 4588 443 4589
spec 4584 3347 4590
subst 4550 4566 4551 4581 4591
subst 4550 4551 2451 4564 4592
+ 2412 18
+ 4548 377
= 4595 4582
refl 4594
law 4597
subst 4596 18 3347 3400 4598
= 4484 3404
refl 4483
law 4601
subst 4600 990 2412 4507 4602
subst 4485 4594 4547 4599 4603
subst 4485 4547 2451 4593 4604
subst 4485 2451 997 4546 4605
+ 4480 1
= 4607 4484
subst 4608 18 118 3422 4602
subst 4482 4483 997 4606 4609
= 2005 4481
= 1 4476
refl 989
law 4613
subst 4612 989 990 1127 4614
refl 4479
law 4616
subst 4611 990 989 4615 4617
subst 4478 4479 997 4610 4618
+ 132 444
+ 117 4620
+ 1 4621
= 1 4477
+ 4620 3233
+ 318 539
+ 4625 1966
= 4626 1
+ 1 4490
+ 132 4628
+ 132 539
+ 5 4630
+ 318 4631
= 4632 1
+ 132 4490
+ 1 4634
+ 318 4630
+ 5 4636
= 4637 8
+ 318 133
= 4639 3389
spec 2612 117 2613
spec 4640 444 4641
refl 4635
law 4643
subst 4638 4634 4621 4642 4644
spec 2611 4490 2614
subst 4633 4635 4622 4645 4646
+ 444 3233
+ 132 4648
+ 539 1966
+ 318 4650
= 4651 1050
= 4650 1
+ 1 993
+ 5 2321
= 4655 8
+ 1 539
= 3749 4657
spec 15 444 1127
spec 4658 117 4659
refl 4654
law 4661
subst 4656 993 4490 4660 4662
+ 707 8
+ 5 3762
= 4664 4665
all 4666
spec 34 444 1127
spec 4667 1 4668
spec 4516 117 4669
subst 4653 4654 4628 4663 4670
refl 4649
law 4672
subst 4652 4648 4628 4671 4673
+ 4625 1
+ 318 3749
= 4675 4676
= 3274 2539
all 4678
spec 23 132 1127
spec 4679 444 4680
spec 4677 3233 4681
subst 4627 4649 4629 4674 4682
subst 4627 4629 4622 4647 4683
+ 4620 118
+ 4625 441
= 4686 4675
refl 4685
law 4688
subst 4687 118 3233 3462 4689
= 4477 2005
spec 4658 132 4659
refl 4475
law 4693
subst 4691 989 4620 4692 4694
subst 4478 4685 4624 4690 4695
subst 4478 4624 4622 4684 4696
subst 4623 4475 4622 4697 4694
+ 4490 2000
+ 4630 2002
= 4700 1
+ 1 4620
+ 117 4702
spec 3087 1 3088
spec 3152 4620 4704
+ 444 2000
+ 117 4706
+ 539 2002
+ 132 4708
= 4709 133
= 4708 1
+ 1 989
+ 5 4476
= 4713 8
refl 4712
law 4715
subst 4714 989 4620 4692 4716
spec 4516 132 4669
subst 4711 4712 4702 4717 4718
refl 4707
law 4720
subst 4710 4706 4702 4719 4721
+ 4630 1
+ 132 3749
= 4723 4724
spec 3112 444 3113
spec 4725 2000 4726
subst 4701 4707 4703 4722 4727
subst 4701 4703 4622 4705 4728
+ 4490 133
+ 4630 996
= 4731 4723
refl 4730
law 4733
subst 4732 133 2000 2104 4734
+ 1 996
= 4473 4736
refl 994
law 4738
subst 4737 993 4490 4660 4739
subst 4474 4730 4699 4735 4740
subst 4474 4699 4622 4729 4741
subst 4474 4622 4475 4698 4742
subst 4474 4475 997 4619 4743
intro 4744
intro 4745
gen 4746
gen 4747
gen 4748
gen 4749
gen 4750
gen 4751
gen 4752
gen 4753
mp 1008 4472 4754
intro 4755
+ 958 51
+ 4757 288
= 957 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
+ 958 273
+ 4767 288
= 957 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4766 4775
imp 968 4776
imp 978 89
+ 138 51
+ 4779 288
= 969 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
+ 138 273
+ 4789 288
= 969 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4788 4797
imp 4778 4798
= 0 51
= 221 51
imp 4801 89
all 4802
imp 4803 89
= 0 1
imp 4805 89
imp 225 4806
spec 194 0 1127
spec 4807 51 4808
= 2713 51
spec 4802 0 1127
mp 4810 4811 2717
intro 4812
mp 4804 4809 4813
= 221 274
imp 4815 89
all 4816
imp 4817 89
+ 273 1
= 4819 274
imp 4820 89
all 4821
imp 4822 89
+ 51 286
= 4824 289
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
= 4824 912
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
= 51 1
imp 278 4839
imp 4823 4840
imp 4838 4841
= 174 274
imp 4843 89
all 4844
imp 4845 89
imp 278 109
imp 4846 4847
imp 919 4848
all 4849
spec 893 274 1127
spec 4850 51 4851
spec 4842 0 4852
* 273 273
+ 4854 286
= 4855 289
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
+ 4854 288
= 4824 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
= 4855 912
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 4838
imp 4870 4878
+ 117 288
= 4824 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 919 4838
imp 4887 4888
all 4889
= 3677 4880
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
= 3677 912
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 919 4904
imp 4897 4905
all 4906
all 4907
spec 350 274 1127
spec 4908 51 4909
spec 4890 4854 4910
spec 4879 0 4911
= 4855 298
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 287 4863
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4877 4926
= 287 4880
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 919 4934
all 4935
spec 374 274 1127
spec 4936 4854 4937
spec 4927 51 4938
refl 51
law 4940
s 274
= 4942 1
+ 51 2630
= 1 4854
= 4854 1
* 2629 2629
= 4947 1
+ 2629 2629
spec 2685 2629 2691
* 51 2629
+ 4951 4951
= 4952 1
+ 2629 4951
= 4954 2683
= 4951 1
* 51 51
+ 4957 4957
= 4958 1
+ 51 4957
= 4960 221
spec 56 51 1127
refl 4960
law 4963
subst 4961 4957 51 4962 4964
+ 1 4957
= 4958 4966
refl 4958
law 4968
subst 4967 4957 51 4962 4969
subst 4959 4960 2629 4965 4970
* 51 221
+ 4957 55
= 4972 4973
spec 2098 51 2099
spec 4974 51 4975
subst 4956 4958 2629 4971 4976
refl 4954
law 4978
subst 4955 4951 2629 4977 4979
+ 1 4951
= 4952 4981
refl 4952
law 4983
subst 4982 4951 2629 4977 4984
subst 4953 4954 4949 4980 4985
spec 2657 2629 2664
subst 4948 4952 4949 4986 4987
subst 4948 4949 4944 4950 4988
* 2629 273
= 4990 2634
refl 4990
law 4992
subst 4991 273 2629 2726 4993
* 1 273
= 4854 4995
refl 4854
law 4997
subst 4996 273 2629 2726 4998
subst 4946 4990 4947 4994 4999
subst 4946 4947 4944 4989 5000
subst 4945 4854 4944 5001 4998
+ 2630 51
= 5003 1
+ 51 2682
= 5005 221
refl 5005
law 5007
subst 5006 2682 2630 2692 5008
+ 2630 1
+ 51 2683
= 5010 5011
spec 2689 2629 2690
spec 5012 51 5013
subst 5004 5005 4944 5009 5014
s 2630
= 1 5003
+ 2630 0
s 5018
= 5019 198
add0 2630
law 5021
refl 5019
law 5023
subst 5020 5018 2630 5022 5024
addS 2630 0
law 5026
subst 5004 5019 5016 5025 5027
refl 5003
law 5029
subst 5017 5003 5016 5028 5030
= 4942 198
refl 4942
law 5033
subst 5032 274 2630 2731 5034
subst 4943 5016 5003 5031 5035
subst 4943 5003 4944 5015 5036
subst 4943 4944 4854 5002 5037
* 274 0
+ 4942 5039
= 5040 298
imp 5041 89
all 5042
imp 5043 89
+ 4942 286
= 5045 298
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
spec 5050 0 1127
* 274 51
+ 51 5052
= 5040 5053
spec 5042 51 1127
= 5040 1
= 1 5053
= 5053 221
= 5052 1
* 2630 51
= 5060 1
* 2629 51
+ 4957 5062
= 5063 1
+ 51 5062
= 5065 221
= 5062 1
spec 2657 51 2664
subst 5067 4958 2629 4971 5068
refl 5065
law 5070
subst 5066 5062 2629 5069 5071
+ 1 5062
= 5063 5073
refl 5063
law 5075
subst 5074 4957 51 4962 5076
subst 5064 5065 2630 5072 5077
spec 2676 51 2677
subst 5061 5063 2630 5078 5079
= 5052 52
refl 5052
law 5082
subst 5081 274 2630 2731 5083
subst 5059 5060 2630 5080 5084
refl 5053
law 5086
subst 5058 5052 2630 5085 5087
subst 5057 5053 4944 5088 5087
+ 4944 0
add0 4944
law 5091
+ 4944 5039
+ 4944 1
= 5093 5094
= 5039 1
* 2630 0
mul0 2630
law 5098
* 1 0
= 5039 5100
refl 5039
law 5102
subst 5101 274 2630 2731 5103
subst 5096 5097 0 5099 5104
refl 5093
law 5106
subst 5095 5039 0 5105 5107
+ 1 5039
= 5040 5109
refl 5040
law 5111
subst 5110 4942 4944 5037 5112
subst 5056 5093 5090 5108 5113
subst 5056 5090 4944 5092 5114
subst 5056 4944 5053 5089 5115
mp 5054 5055 5116
intro 5117
mp 5044 5051 5118
intro 5119
subst 305 4942 4854 5038 5120
subst 4877 51 51 4941 5121
mp 4919 4939 5122
mp 4870 4912 5123
+ 946 4854
+ 5125 288
= 936 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
+ 735 1397
+ 5134 1364
+ 5135 1707
+ 1708 5136
+ 5137 4854
+ 5138 288
= 1706 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
+ 5137 17
+ 5147 288
= 1706 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 4877
imp 5146 5156
+ 763 117
+ 5158 288
= 747 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
+ 763 17
+ 5167 288
= 747 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 919
imp 5166 5176
all 5177
+ 1675 1682
+ 5179 286
= 5180 896
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
= 5180 904
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 919
imp 5187 5195
all 5196
all 5197
+ 1800 1725
+ 1801 1768
spec 924 5200 1127
spec 5198 5199 5201
spec 5178 4854 5202
spec 5157 0 5203
+ 956 273
+ 5205 288
= 1240 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
+ 523 17
+ 5214 288
= 1141 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
* 273 17
+ 5137 5223
+ 5224 288
= 1706 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5222 5232
imp 5213 5233
+ 708 117
+ 5235 288
= 1459 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
+ 989 17
+ 5244 288
= 3543 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
+ 759 739
+ 1674 5253
+ 1678 756
+ 5255 1680
+ 5256 5253
+ 5254 5257
+ 5258 286
+ 732 735
+ 1671 5260
+ 749 1438
+ 1444 748
+ 5262 5263
+ 5264 5260
+ 5261 5265
+ 5266 583
+ 5267 288
= 5259 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5252 5275
imp 5243 5276
all 5277
all 5278
+ 1458 117
+ 5280 288
= 1502 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
+ 2347 286
+ 2321 17
+ 5290 288
= 5289 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
+ 1732 757
* 706 707
+ 5300 1431
+ 1475 5301
+ 5302 757
+ 5299 5303
+ 5304 286
+ 1728 740
* 710 707
+ 5307 1437
+ 1485 5308
+ 5309 740
+ 5306 5310
+ 5311 583
+ 5312 288
= 5305 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5298 5320
imp 5288 5321
all 5322
all 5323
all 5324
+ 1501 117
+ 5326 288
= 1549 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
+ 710 318
+ 5335 286
= 5336 723
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
* 1286 443
+ 1769 5344
+ 738 1438
+ 5345 5346
* 1252 710
+ 5348 749
+ 1519 5349
+ 5350 5346
+ 5347 5351
+ 5352 286
* 1286 710
* 1314 443
+ 5354 5355
+ 1483 756
+ 5356 5357
* 706 710
+ 5359 1678
+ 1530 5360
+ 5361 5357
+ 5358 5362
+ 5363 583
+ 5364 288
= 5353 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5343 5372
imp 5334 5373
all 5374
all 5375
all 5376
all 5377
+ 1567 1286
+ 5379 286
+ 1548 117
+ 5381 288
= 5380 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
* 1567 444
+ 5390 5355
+ 5391 1485
* 1286 444
+ 5393 1678
+ 1569 5394
+ 5395 1485
+ 5392 5396
+ 5397 286
* 1314 444
* 1567 443
+ 5399 5400
+ 5401 1475
+ 1670 5344
+ 1578 5403
+ 5404 1475
+ 5402 5405
+ 5406 583
+ 5407 288
= 5398 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 730 5415
imp 5389 5416
all 5417
all 5418
all 5419
all 5420
all 5421
+ 1614 1314
+ 5423 286
+ 1567 539
+ 5425 117
+ 5426 288
= 5424 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
* 1614 444
+ 5435 5400
+ 734 1529
+ 5436 5437
+ 1615 1577
+ 5399 742
+ 5439 5440
+ 5441 5437
+ 5438 5442
+ 5443 286
* 1614 443
+ 5390 5445
+ 1518 752
+ 5446 5447
+ 1568 1624
+ 758 5355
+ 5449 5450
+ 5451 5447
+ 5448 5452
+ 5453 583
+ 5454 288
= 5444 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 730 5462
imp 5434 5463
all 5464
all 5465
all 5466
all 5467
all 5468
all 5469
v n17
+ 5471 707
+ 5472 286
+ 1614 539
+ 5474 117
+ 5475 288
= 5473 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
* 5471 444
+ 5484 5445
+ 5485 736
* 5471 318
+ 5487 1624
+ 5488 743
+ 5489 736
+ 5486 5490
+ 5491 286
* 5471 443
+ 5435 5493
+ 5494 753
* 5471 132
+ 1615 5496
+ 5497 760
+ 5498 753
+ 5495 5499
+ 5500 583
+ 5501 288
= 5492 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 730 5509
imp 5483 5510
all 5511
all 5512
all 5513
all 5514
all 5515
all 5516
all 5517
v n18
+ 5519 707
+ 5520 286
= 5521 713
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
* 5519 444
+ 5529 732
+ 5530 736
* 5519 318
+ 5532 739
+ 5533 743
+ 5534 736
+ 5531 5535
+ 5536 286
* 5519 443
+ 748 5538
+ 5539 753
* 5519 132
+ 755 5541
+ 5542 760
+ 5543 753
+ 5540 5544
+ 5545 583
+ 5546 288
= 5537 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 730 5554
imp 5528 5555
all 5556
all 5557
all 5558
all 5559
all 5560
all 5561
all 5562
all 5563
spec 783 444 1127
spec 5564 443 5565
spec 5518 318 5566
spec 5470 132 5567
spec 5422 117 5568
spec 5378 17 5569
spec 5325 5 5570
spec 5279 1 5571
spec 775 273 5572
spec 5234 273 5573
mp 4775 5574 1127
mp 4797 5575 1127
mp 5133 5204 5576
mp 955 5577 1127
mp 4862 5124 5578
mp 4831 4853 5579
+ 273 51
= 5581 274
spec 4821 51 1127
= 5581 1
= 1 274
subst 5585 274 2630 2731 2728
+ 1 51
= 5581 5587
refl 5581
law 5589
subst 5588 273 2629 2726 5590
subst 5584 2682 2630 2692 5591
subst 5584 2630 274 5586 5592
mp 5582 5583 5593
intro 5594
mp 4823 5580 5595
+ 51 273
= 5597 274
spec 4816 273 1127
= 5597 1
= 5597 221
refl 5597
law 5602
subst 5601 273 2629 2726 5603
subst 5600 2630 274 5586 5604
mp 5598 5599 5605
intro 5606
mp 4818 5596 5607
subst 279 51 0 5608 4941
mp 4800 4814 5609
intro 5610
dne 5611
intro 5612
mp 4788 1127 1127
mp 4797 5613 5614
mp 979 1127 5615
intro 5616
= 0 273
= 221 273
imp 5619 89
all 5620
imp 5621 89
spec 4807 273 4808
= 2629 273
spec 5620 51 1127
refl 273
law 5626
subst 281 273 2629 2726 5627
mp 5624 5625 5628
intro 5629
mp 5622 5623 5630
+ 274 1
= 5632 274
imp 5633 89
all 5634
imp 5635 89
+ 273 286
= 5637 289
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
= 5637 912
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
= 273 1
imp 278 5652
imp 5636 5653
imp 5651 5654
spec 4850 273 4851
spec 5655 0 5656
* 273 51
+ 5658 286
= 5659 289
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
+ 5658 288
= 5637 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
= 5659 912
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 5651
imp 5674 5682
= 5637 4880
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 919 5651
imp 5690 5691
all 5692
spec 4908 273 4909
spec 5693 5658 5694
spec 5683 0 5695
= 5659 307
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
= 287 5667
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5681 5710
spec 4936 5658 4937
spec 5711 273 5712
= 1 5658
= 5658 1
= 5658 52
refl 5658
law 5717
subst 5716 273 2629 2726 5718
subst 5715 5062 2629 5069 5719
subst 5714 5658 2629 5720 5718
subst 5652 2629 5658 5721 2726
+ 273 5039
= 5723 307
imp 5724 89
all 5725
imp 5726 89
= 5637 307
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
spec 5732 0 1127
= 5723 5723
spec 5725 0 1127
refl 5723
law 5736
mp 5734 5735 5737
intro 5738
mp 5727 5733 5739
intro 5740
subst 314 273 5658 5722 5741
subst 5681 273 273 5627 5742
mp 5703 5713 5743
mp 5674 5696 5744
+ 946 5658
+ 5746 288
= 936 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
+ 5137 5658
+ 5755 288
= 1706 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5155 5681
imp 5763 5764
spec 5178 5658 5202
spec 5765 0 5766
spec 5234 51 5573
mp 4775 5768 1127
mp 4787 5769 1127
mp 5754 5767 5770
mp 955 5771 1127
mp 5666 5745 5772
mp 5644 5657 5773
+ 274 0
= 5775 274
spec 5634 0 1127
= 5775 1
= 5775 3193
refl 5775
law 5780
subst 5779 274 2630 2731 5781
subst 5778 5018 2630 5022 5782
subst 5778 2630 274 5586 5783
mp 5776 5777 5784
intro 5785
mp 5636 5774 5786
mp 4818 5787 5607
subst 281 273 0 5788 5627
mp 5618 5631 5789
intro 5790
dne 5791
mp 979 1127 5792
intro 5793
mp 4788 5617 5794
intro 5795
dne 5796
intro 5797
mp 4778 1127 1127
mp 4798 5798 5799
mp 979 1127 5800
intro 5801
intro 1127
mp 979 1127 5803
intro 5804
mp 4778 5802 5805
intro 5806
dne 5807
intro 5808
= 1141 393
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
= 1141 403
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
= 1141 413
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5825 5832
imp 5817 5833
spec 423 140 1127
spec 5834 25 5835
mp 4799 5809 5836
intro 5837
mp 4766 1127 1127
mp 4775 5838 5839
mp 979 1127 5840
intro 5841
* 51 273
+ 5843 286
= 5844 289
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
+ 5843 288
= 5637 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
= 5844 912
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 5651
imp 5859 5867
spec 5693 5843 5694
spec 5868 0 5869
= 5844 307
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
= 287 5852
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5866 5884
spec 4936 5843 4937
spec 5885 273 5886
= 1 5843
= 5843 1
= 5843 55
refl 5843
law 5891
subst 5890 273 2629 2726 5892
subst 5889 4951 2629 4977 5893
subst 5888 5843 2629 5894 5892
subst 5652 2629 5843 5895 2726
subst 314 273 5843 5896 5741
subst 5866 273 273 5627 5897
mp 5877 5887 5898
mp 5859 5870 5899
+ 946 5843
+ 5901 288
= 936 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
+ 5137 5843
+ 5910 288
= 1706 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5155 5866
imp 5918 5919
spec 5178 5843 5202
spec 5920 0 5921
+ 956 51
+ 5923 288
= 1240 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
+ 5137 1009
+ 5932 288
= 1706 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5222 5940
imp 5931 5941
spec 775 51 5572
spec 5942 273 5943
mp 4765 5944 1127
mp 4797 5945 1127
mp 5909 5922 5946
mp 955 5947 1127
mp 5851 5900 5948
mp 5644 5657 5949
mp 5636 5950 5786
mp 4818 5951 5607
subst 281 273 0 5952 5627
mp 5618 5631 5953
intro 5954
dne 5955
intro 5956
mp 4797 5957 5614
mp 979 1127 5958
intro 5959
+ 4957 286
= 5961 289
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
+ 4957 288
= 4824 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
= 5961 912
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 4838
imp 5976 5984
spec 4890 4957 4910
spec 5985 0 5986
= 5961 298
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
= 287 5969
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 5983 6001
spec 4936 4957 4937
spec 6002 51 6003
= 1 4957
refl 4957
law 6006
subst 6005 4957 51 4962 6007
+ 51 5039
= 6009 298
imp 6010 89
all 6011
imp 6012 89
= 4824 298
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
spec 6018 0 1127
= 6009 6009
spec 6011 0 1127
refl 6009
law 6022
mp 6020 6021 6023
intro 6024
mp 6013 6019 6025
intro 6026
subst 305 51 4957 6008 6027
subst 5983 51 51 4941 6028
mp 5994 6004 6029
mp 5976 5987 6030
+ 946 4957
+ 6032 288
= 936 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
+ 5137 4957
+ 6041 288
= 1706 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 5155 5983
imp 6049 6050
spec 5178 4957 5202
spec 6051 0 6052
spec 5942 51 5943
mp 4765 6054 1127
mp 4787 6055 1127
mp 6040 6053 6056
mp 955 6057 1127
mp 5968 6031 6058
mp 4831 4853 6059
mp 4823 6060 5595
mp 4818 6061 5607
subst 279 51 0 6062 4941
mp 4800 4814 6063
intro 6064
dne 6065
mp 979 1127 6066
intro 6067
mp 4788 5960 6068
intro 6069
dne 6070
intro 6071
mp 4798 6072 5799
mp 979 1127 6073
intro 6074
mp 4778 6075 5805
intro 6076
dne 6077
intro 6078
mp 4799 6079 5836
mp 979 1127 6080
intro 6081
mp 4766 5842 6082
intro 6083
dne 6084
intro 6085
mp 4776 6086 1236
mp 979 1127 6087
intro 6088
mp 967 1127 1127
intro 6090
dne 6091
intro 6092
mp 979 1127 6093
intro 6094
mp 968 6089 6095
intro 6096
dne 6097
intro 6098
= 1240 393
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
= 1240 403
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
= 1240 413
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6115 6122
imp 6107 6123
spec 423 561 1127
spec 6124 563 6125
mp 4777 6099 6126
intro 6127
gen 6128
gen 6129
gen 6130
gen 6131
gen 6132
gen 6133
gen 6134
gen 6135
mp 988 4756 6136
intro 6137
+ 481 286
= 6139 904
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
+ 425 286
+ 427 288
= 6147 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 4897
+ 1969 286
= 6157 6148
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
= 895 4880
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6164 6171
all 6172
all 6156
all 6174
spec 439 274 1127
spec 6175 5 6176
spec 6173 1 6177
spec 6156 17 6178
+ 318 288
= 6139 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
+ 2136 286
+ 443 288
= 6188 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
= 3713 912
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
= 6188 912
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6203 6210
imp 6196 6211
+ 990 286
= 6213 4880
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
= 6213 912
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 919 6227
imp 6220 6228
all 6229
spec 4908 18 4909
spec 6230 117 6231
spec 6212 25 6232
= 287 6189
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6203 6240
spec 4936 117 4937
spec 6241 18 6242
mp 903 6243 1127
mp 6187 6233 6244
mp 911 6245 1127
mp 6146 6179 6246
intro 6247
intro 6248
gen 6249
gen 6250
gen 6251
gen 6252
mp 925 6138 6253
intro 6254
= 8 117
imp 6256 89
all 6257
imp 6258 89
= 17 1
imp 6259 6260
imp 126 6261
spec 219 5 1127
spec 6262 1 6263
+ 233 1
= 6265 1966
imp 6266 89
all 6267
imp 6268 89
imp 6269 126
imp 345 6270
= 174 2002
imp 6272 89
all 6273
imp 6274 89
imp 6275 113
imp 499 6276
all 6277
spec 883 17 1127
spec 6278 5 6279
spec 6271 1 6280
mp 362 6281 1127
= 118 875
imp 6283 89
all 6284
imp 6285 89
= 6265 132
imp 6287 89
all 6288
imp 6289 89
= 133 5
imp 6291 89
all 6292
imp 6293 89
= 6265 5
imp 6295 89
all 6296
imp 6297 89
imp 6294 6298
imp 6290 6299
s 132
+ 6301 1
= 6302 17
imp 6303 89
all 6304
imp 6305 89
= 6302 5
imp 6307 89
all 6308
imp 6309 89
imp 113 6310
imp 6306 6311
all 6312
spec 130 6 1127
spec 6313 17 6314
spec 6300 42 6315
mp 888 6316 1127
= 25 42
spec 6284 1 1127
mp 6318 6319 4175
intro 6320
mp 6286 6317 6321
mp 879 6282 6322
mp 113 6264 6323
= 7 427
imp 6325 89
all 6326
imp 6327 89
= 174 1966
imp 6329 89
all 6330
imp 6331 89
imp 6332 113
imp 338 6333
spec 6278 1 6279
spec 6334 5 6335
+ 17 319
+ 132 321
= 6337 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 345 6345
+ 17 479
+ 117 482
= 6347 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 499 6355
all 6356
spec 374 17 1127
spec 6357 5 6358
spec 6346 1 6359
mp 362 6360 1127
mp 371 6336 6361
= 118 427
imp 6363 89
all 6364
imp 6365 89
= 174 132
imp 6367 89
all 6368
imp 6369 89
imp 6294 191
imp 6370 6371
= 6265 17
imp 6373 89
all 6374
imp 6375 89
imp 113 6298
imp 6376 6377
all 6378
spec 130 198 1127
spec 6379 17 6380
spec 6372 3347 6381
mp 255 6382 1127
= 18 3347
spec 6364 5 1127
mp 6384 6385 3400
intro 6386
mp 6366 6383 6387
mp 6328 6362 6388
mp 209 6324 6389
intro 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
mp 894 6255 6396
intro 6397
= 174 17
imp 6399 89
all 6400
imp 6401 89
spec 186 5 1127
= 4103 17
imp 6404 89
all 6405
imp 6406 89
= 6265 425
imp 6408 89
all 6409
imp 6410 89
= 4280 5
imp 6412 89
all 6413
imp 6414 89
imp 6415 6298
imp 6411 6416
spec 6313 42 6314
spec 6417 5 6418
mp 879 6419 1127
imp 191 6415
imp 338 6421
= 1978 5
imp 6423 89
all 6424
imp 6425 89
imp 191 6426
imp 499 6427
all 6428
spec 866 17 1127
spec 6429 1 6430
spec 6422 5 6431
mp 371 6432 6361
imp 126 89
imp 6434 255
spec 873 5 1127
spec 6435 1 6436
mp 205 6437 1127
mp 871 6433 6438
mp 6407 6420 6439
mp 6402 6403 6440
intro 6441
dne 6442
intro 6443
intro 6444
gen 6445
gen 6446
gen 6447
mp 884 6398 6448
intro 6449
= 1 5
imp 6451 89
spec 215 1 1127
spec 214 5 6453
imp 6434 6259
spec 211 5 1127
spec 6455 1 6456
mp 205 6457 1127
mp 209 6454 6458
imp 6260 126
spec 115 5 1127
spec 6460 1 6461
refl 1
law 6463
subst 6451 1 5 1127 6464
mp 109 6462 6465
mp 113 1127 6466
intro 6467
mp 6452 6459 6468
intro 6469
gen 6470
gen 6471
mp 874 6450 6472
intro 6473
= 25 173
imp 6475 89
all 6476
imp 6477 89
= 118 233
imp 6479 89
all 6480
imp 6481 89
imp 6298 126
imp 6482 6483
= 133 17
imp 6485 89
all 6486
imp 6487 89
imp 113 6294
imp 6488 6489
all 6490
spec 130 5 1127
spec 6491 6 6492
spec 6484 1 6493
spec 107 5 1127
mp 6478 6494 6495
mp 191 6496 1127
+ 3298 1
= 6498 17
imp 6499 89
all 6500
imp 6501 89
= 164 17
imp 6503 89
all 6504
imp 6505 89
= 6498 140
imp 6507 89
all 6508
imp 6509 89
= 3388 138
imp 6511 89
all 6512
imp 6513 89
= 139 5
imp 6515 89
all 6516
imp 6517 89
= 3388 5
imp 6519 89
all 6520
imp 6521 89
imp 6518 6522
imp 6514 6523
+ 2412 1
= 6525 17
imp 6526 89
all 6527
imp 6528 89
= 6525 5
imp 6530 89
all 6531
imp 6532 89
imp 113 6533
imp 6529 6534
all 6535
spec 130 427 1127
spec 6536 25 6537
spec 6524 5 6538
= 118 117
imp 6540 89
all 6541
imp 6542 89
= 133 132
imp 6544 89
all 6545
imp 6546 89
= 1050 5
imp 6548 89
all 6549
imp 6550 89
= 3388 441
imp 6552 89
all 6553
imp 6554 89
imp 6551 6555
imp 6547 6556
= 1050 318
imp 6558 89
all 6559
imp 6560 89
= 3275 996
imp 6562 89
all 6563
imp 6564 89
imp 113 6565
imp 6561 6566
all 6567
= 2059 117
imp 6569 89
all 6570
imp 6571 89
+ 995 1
= 6573 140
imp 6574 89
all 6575
imp 6576 89
imp 113 6577
imp 6572 6578
all 6579
all 6580
spec 149 17 1127
spec 6581 17 6582
spec 6568 117 6583
spec 6557 1 6584
spec 97 17 1127
mp 6543 6585 6586
= 354 5
imp 6588 89
all 6589
imp 6590 89
= 321 5
imp 6592 89
all 6593
imp 6594 89
imp 197 6551
imp 6595 6596
spec 798 117 1127
spec 6597 1 6598
+ 138 321
= 320 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 6591
imp 6591 6607
imp 6609 89
imp 6608 6610
+ 447 482
= 480 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 6595
imp 6595 6619
imp 6621 89
imp 6620 6622
imp 6623 89
+ 117 445
= 6625 458
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
= 482 5
imp 6633 89
all 6634
imp 6635 89
imp 6632 6636
imp 6636 6632
imp 6638 89
imp 6637 6639
imp 6640 89
all 6641
spec 856 117 1127
spec 6642 17 6643
spec 6624 1 6644
mp 6608 1127 1127
intro 6646
intro 6647
mp 6611 6645 6648
intro 6649
dne 6650
= 480 492
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
= 1 140
refl 25
law 6660
subst 6659 25 5 1127 6661
subst 6658 5 25 6662 1127
mp 6607 6651 6663
mp 6591 6599 6664
mp 197 6665 1127
mp 6294 6587 6666
mp 6510 6539 6667
= 140 1
imp 6669 6518
spec 115 25 1127
spec 6670 5 6671
mp 110 6672 1127
mp 6506 6668 6673
intro 6674
= 117 1
imp 6676 89
imp 6310 6677
spec 194 17 1127
spec 6678 5 6679
mp 6376 6680 1127
= 675 1
= 675 118
subst 6451 1 0 1127 6464
refl 392
law 6685
subst 6683 0 1 6684 6686
subst 6682 25 5 1127 6687
= 1 675
add0 17
law 6690
subst 6689 392 17 6691 6686
subst 6676 392 5 6688 6692
mp 37 6681 6693
intro 6694
mp 197 6675 6695
mp 6502 1127 6696
intro 6697
gen 6698
mp 112 6497 6699
intro 6700
dne 6701
intro 6702
intro 6703
gen 6704
gen 6705
gen 6706
mp 867 6474 6707
intro 6708
+ 0 354
= 363 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
+ 0 321
= 6337 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 6591
spec 837 17 1127
spec 6726 1 6727
+ 377 352
= 6729 676
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
+ 427 319
+ 392 321
= 6737 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
= 330 6718
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6745 6752
+ 425 479
+ 427 482
= 6754 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
+ 132 479
= 6763 6348
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6762 6770
all 6771
+ 425 445
+ 427 448
= 6773 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
+ 117 448
= 457 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6781 6789
all 6790
all 6791
spec 439 17 1127
spec 6792 1 6793
spec 6772 0 6794
spec 6753 5 6795
+ 481 319
= 6797 331
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
= 1 392
refl 2025
law 6806
subst 6805 2025 5 2027 6807
refl 8
law 6809
spec 6346 8 6359
mp 849 6811 1127
subst 6345 8 8 6810 6812
subst 6804 5 2025 6808 6813
mp 6736 6796 6814
mp 6717 6728 6815
intro 6816
mp 850 1127 6817
= 6729 364
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
+ 481 321
= 6337 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6804 6833
spec 6357 8 6358
spec 6834 5 6835
+ 132 0
+ 6837 321
= 6337 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6752 6745
imp 6770 6762
all 6847
imp 6789 6781
all 6849
all 6850
spec 477 17 1127
spec 6851 1 6852
spec 6848 0 6853
spec 6846 5 6854
imp 6591 6725
spec 840 17 1127
spec 6856 1 6857
mp 817 6858 1127
mp 6717 6855 6859
subst 6845 8 8 6810 6860
subst 6804 2025 5 2027 6861
mp 6825 6836 6862
intro 6863
mp 851 6818 6864
intro 6865
gen 6866
gen 6867
gen 6868
mp 857 6709 6869
intro 6870
= 353 6710
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
* 117 0
+ 17 6879
= 6880 828
imp 6881 89
all 6882
imp 6883 89
spec 6876 0 1127
* 17 0
+ 5 6886
+ 0 70
= 6887 6888
spec 6882 1 1127
= 6880 1
= 153 1
+ 0 153
= 1 6893
= 6893 1
+ 0 2947
spec 3 2947 1127
= 6893 2
* 1 117
= 631 6899
spec 66 17 1127
spec 6900 1 6901
refl 6888
law 6903
subst 6898 70 2947 6902 6904
subst 6895 6896 2947 6897 6905
subst 6894 6888 2947 6906 6904
subst 6892 2947 6888 6907 6902
= 1 153
refl 70
law 6910
subst 6909 70 5 1127 6911
subst 6260 70 6888 6908 6912
= 6880 25
mul0 17
law 6915
refl 6887
law 6917
subst 6914 6886 0 6916 6918
subst 6891 2025 5 2027 6919
subst 6891 5 6888 6913 6920
mp 6889 6890 6921
intro 6922
mp 6884 6885 6923
intro 6924
mp 6878 1127 6925
intro 6926
gen 6927
mp 794 1127 6928
intro 6929
dne 6930
intro 6931
gen 6932
gen 6933
mp 841 6871 6934
intro 6935
= 354 117
imp 6937 89
all 6938
imp 6939 89
+ 117 151
= 354 6941
imp 6942 89
all 6943
imp 6944 89
= 354 151
imp 6946 89
all 6947
imp 6948 89
= 321 441
imp 6950 89
all 6951
imp 6952 89
= 321 132
imp 6954 89
all 6955
imp 6956 89
imp 6953 6957
imp 6595 6958
= 482 18
imp 6960 89
all 6961
imp 6962 89
= 482 17
imp 6964 89
all 6965
imp 6966 89
imp 6963 6967
imp 6636 6968
all 6969
spec 826 117 1127
spec 6970 17 6971
spec 6959 153 6972
= 153 153
spec 6947 5 1127
refl 153
law 6976
mp 6974 6975 6977
intro 6978
mp 6949 6973 6979
= 631 630
spec 6943 1 1127
= 352 1
= 1 6941
refl 630
law 6985
subst 6984 630 828 1127 6986
+ 0 352
= 1 6988
= 6988 1
+ 0 6899
spec 3 6899 1127
= 6988 2
* 1 132
= 354 6994
spec 66 117 1127
spec 6995 1 6996
refl 828
law 6998
subst 6993 631 6899 6997 6999
subst 6990 6991 6899 6992 7000
subst 6989 828 6899 7001 6999
subst 6983 6899 828 7002 6997
subst 6983 828 630 6987 7003
mp 6981 6982 7004
intro 7005
mp 6945 6980 7006
mp 6940 1127 7007
intro 7008
gen 7009
mp 831 1127 7010
intro 7011
dne 7012
mp 809 1127 7013
intro 7014
gen 7015
mp 834 1127 7016
intro 7017
dne 7018
intro 7019
gen 7020
gen 7021
mp 838 6936 7022
intro 7023
= 631 3347
imp 7025 89
all 7026
imp 7027 89
= 354 17
imp 7029 89
all 7030
imp 7031 89
= 354 18
imp 7033 89
all 7034
imp 7035 89
imp 7036 6591
imp 7032 7037
= 321 17
imp 7039 89
all 7040
imp 7041 89
= 321 18
imp 7043 89
all 7044
imp 7045 89
imp 7046 6595
imp 7042 7047
all 7048
spec 821 17 1127
spec 7049 1 7050
spec 7038 5 7051
mp 817 7052 1127
spec 15 5 1127
spec 6318 1 7054
subst 6591 8 13 7055 1127
mp 7028 7053 7056
intro 7057
intro 7058
gen 7059
gen 7060
gen 7061
mp 827 7024 7062
intro 7063
= 354 377
imp 7065 89
all 7066
= 321 117
imp 7068 89
all 7069
imp 7070 89
+ 481 1
= 7072 132
imp 7073 89
all 7074
imp 7075 89
= 17 0
= 1 117
refl 17
law 7079
subst 7078 17 0 1127 7080
spec 92 132 1127
subst 6636 0 17 7081 7082
intro 7083
= 118 0
imp 7085 89
all 7086
imp 7087 89
spec 804 17 1127
+ 0 132
= 6498 7090
imp 7091 89
all 7092
imp 7093 89
+ 0 5
= 3175 7095
imp 7096 89
all 7097
imp 7098 89
= 133 0
imp 7100 89
all 7101
imp 7102 89
imp 7099 7103
= 3110 18
imp 7105 89
all 7106
imp 7107 89
= 1050 17
imp 7109 89
all 7110
imp 7111 89
imp 7108 7112
all 7113
spec 171 17 1127
spec 7114 0 7115
spec 7104 117 7116
= 7072 7090
imp 7118 89
all 7119
imp 7120 89
= 6498 481
imp 7122 89
all 7123
imp 7124 89
= 3388 2136
imp 7126 89
all 7127
imp 7128 89
= 3417 5
imp 7130 89
all 7131
imp 7132 89
imp 7133 6522
imp 7129 7134
+ 0 117
spec 6536 377 6537
spec 7135 7136 7137
= 427 377
= 3298 1
imp 7140 6522
spec 115 427 1127
spec 7141 377 7142
= 1 481
refl 377
law 7145
subst 7144 377 427 3335 7146
mp 7139 7143 7147
mp 7125 7138 7148
= 133 7090
imp 7150 89
all 7151
imp 7152 89
= 3417 318
imp 7154 89
all 7155
imp 7156 89
imp 6551 7133
imp 7157 7158
+ 990 1
= 7160 17
imp 7161 89
all 7162
imp 7163 89
= 7160 5
imp 7165 89
all 7166
imp 7167 89
imp 113 7168
imp 7164 7169
all 7170
spec 130 377 1127
spec 7171 117 7172
spec 7159 7136 7173
mp 7076 7174 1127
= 117 7136
= 132 1
imp 7177 6551
spec 115 117 1127
spec 7178 7136 7179
= 1 7090
spec 3 117 1127
refl 7136
law 7183
subst 7181 7136 117 7182 7184
mp 7176 7180 7185
mp 7153 7175 7186
mp 7121 7149 7187
mp 7094 7117 7188
mp 7088 7089 7189
mp 7077 7084 7190
intro 7191
+ 319 1
= 7193 132
imp 7194 89
all 7195
imp 7196 89
= 7072 319
imp 7198 89
all 7199
imp 7200 89
= 3417 938
imp 7202 89
all 7203
imp 7204 89
+ 938 1
= 7206 5
imp 7207 89
all 7208
imp 7209 89
imp 7210 7133
imp 7205 7211
spec 7171 354 7172
spec 7212 117 7213
= 377 354
= 481 1
imp 7216 7133
spec 115 377 1127
spec 7217 354 7218
= 1 319
refl 354
law 7221
subst 7220 354 377 1127 7222
mp 7215 7219 7223
mp 7201 7214 7224
+ 1721 1
= 7226 132
imp 7227 89
all 7228
imp 7229 89
= 7193 1721
imp 7231 89
all 7232
imp 7233 89
= 7206 926
imp 7235 89
all 7236
imp 7237 89
+ 926 1
= 7239 5
imp 7240 89
all 7241
imp 7242 89
imp 7243 7210
imp 7238 7244
+ 937 1
= 7246 17
imp 7247 89
all 7248
imp 7249 89
= 7246 5
imp 7251 89
all 7252
imp 7253 89
imp 113 7254
imp 7250 7255
all 7256
spec 130 354 1127
spec 7257 352 7258
spec 7245 117 7259
= 2059 443
imp 7261 89
all 7262
imp 7263 89
= 7206 479
imp 7265 89
all 7266
imp 7267 89
imp 113 7268
imp 7264 7269
= 2543 444
imp 7271 89
all 7272
imp 7273 89
+ 927 1
= 7275 445
imp 7276 89
all 7277
imp 7278 89
imp 113 7279
imp 7274 7280
all 7281
= 3749 117
imp 7283 89
all 7284
imp 7285 89
+ 931 1
= 7287 153
imp 7288 89
all 7289
imp 7290 89
imp 113 7291
imp 7286 7292
all 7293
all 7294
spec 162 132 1127
spec 7295 132 7296
spec 7282 1 7297
spec 7270 5 7298
spec 97 132 1127
mp 6561 7299 7300
mp 209 7301 6458
mp 7234 7260 7302
= 352 117
= 1721 1
imp 7305 7243
spec 115 352 1127
spec 7306 117 7307
mp 7304 7308 1127
mp 7230 7303 7309
mp 7197 7225 7310
mp 7076 7192 7311
mp 7071 1127 7312
intro 7313
= 482 132
imp 7315 89
all 7316
imp 7317 89
spec 7316 1 1127
= 6338 481
+ 1 479
= 7321 2000
= 479 132
imp 7322 7323
+ 1 927
= 7325 13
= 927 5
imp 7326 7327
all 7328
spec 46 321 1127
spec 7329 117 7330
spec 7324 132 7331
= 480 1
+ 1721 321
+ 926 479
= 7335 1
* 318 25
* 443 140
= 7338 1
= 7338 482
refl 7337
law 7341
subst 7340 25 5 1127 7342
subst 7339 319 481 1127 7343
= 1 7338
* 443 118
+ 926 482
= 7346 7347
* 444 8
+ 445 448
= 7349 7350
all 7351
spec 74 318 1127
spec 7352 17 7353
spec 7348 1 7354
subst 7345 7337 7334 7355 7342
subst 7336 7337 481 7344 7356
= 480 7321
= 1 926
refl 1721
law 7360
subst 7359 1721 132 1127 7361
refl 6338
law 7363
subst 7358 132 1721 7362 7364
subst 7333 7334 481 7357 7365
mp 7320 7332 7366
mp 7068 7319 7367
intro 7368
mp 7318 1127 7369
intro 7370
gen 7371
mp 112 1127 7372
intro 7373
dne 7374
mp 7071 1127 7375
intro 7376
mp 205 7314 7377
intro 7378
dne 7379
mp 7071 1127 7380
intro 7381
gen 7382
mp 7067 1127 7383
intro 7384
dne 7385
mp 7032 1127 7386
intro 7387
gen 7388
mp 808 1127 7389
intro 7390
dne 7391
intro 7392
intro 7393
gen 7394
gen 7395
gen 7396
mp 822 7064 7397
intro 7398
spec 219 1 1127
spec 218 0 7400
mp 803 7401 1127
spec 102 1 1127
mp 102 7402 7403
intro 7404
gen 7405
mp 805 7399 7406
intro 7407
+ 153 1
= 7409 17
imp 7410 89
all 7411
imp 7412 89
= 118 153
imp 7414 89
all 7415
imp 7416 89
= 133 151
imp 7418 89
all 7419
imp 7420 89
= 152 5
imp 7422 89
all 7423
imp 7424 89
imp 7425 6294
imp 7421 7426
imp 113 6551
imp 7112 7428
all 7429
spec 130 17 1127
spec 7430 70 7431
spec 7427 5 7432
= 133 352
imp 7434 89
all 7435
imp 7436 89
imp 225 7437
spec 790 17 1127
spec 7438 1 7439
imp 4806 225
imp 102 7441
spec 215 0 1127
spec 7442 1 7443
mp 102 7444 7403
refl 0
law 7446
subst 196 0 1 1127 7447
mp 196 1127 7448
intro 7449
mp 4806 7445 7450
mp 225 7440 7451
mp 7417 7433 7452
imp 6892 7425
spec 115 70 1127
spec 7454 5 7455
mp 792 7456 1127
mp 7413 7453 7457
intro 7458
= 5 0
= 153 631
subst 7461 1 0 1127 6911
subst 6892 6886 0 6916 7462
subst 6260 70 0 7463 6912
mp 7460 1127 7464
intro 7465
mp 197 7459 7466
mp 122 1127 7467
intro 7468
gen 7469
mp 794 1127 7470
intro 7471
dne 7472
intro 7473
intro 7474
gen 7475
gen 7476
mp 799 7408 7477
intro 7478
* 17 51
+ 7480 1
= 7481 69
imp 7482 89
all 7483
imp 7484 89
= 25 7480
imp 7486 89
all 7487
imp 7488 89
* 117 51
= 118 7490
imp 7491 89
all 7492
imp 7493 89
+ 7490 1
= 7495 5
imp 7496 89
all 7497
imp 7498 89
imp 7499 126
imp 7494 7500
* 5 51
spec 6491 7502 6492
spec 7501 59 7503
= 5 7502
spec 6460 7502 6461
= 1 7480
spec 53 5 1127
refl 7502
law 7509
subst 7507 7502 5 7508 7510
mp 7505 7506 7511
mp 7489 7504 7512
= 25 17
imp 7514 89
all 7515
imp 7516 89
= 7495 153
imp 7518 89
all 7519
imp 7520 89
imp 225 7521
imp 6543 7522
= 152 352
imp 7524 89
all 7525
imp 7526 89
imp 113 7527
imp 6547 7528
all 7529
= 1050 117
imp 7531 89
all 7532
imp 7533 89
= 7226 153
imp 7535 89
all 7536
imp 7537 89
imp 113 7538
imp 7534 7539
all 7540
all 7541
spec 162 5 1127
spec 7542 5 7543
spec 7530 51 7544
spec 7523 1 7545
spec 97 5 1127
mp 7517 7546 7547
mp 225 7548 1127
mp 7485 7513 7549
intro 7550
gen 7551
gen 7552
mp 791 7479 7553
intro 7554
* 708 561
* 711 563
+ 7556 7557
* 0 753
* 274 736
+ 7559 7560
+ 7558 7561
+ 7562 286
* 711 561
* 708 563
+ 7564 7565
* 274 753
* 0 736
+ 7567 7568
+ 7566 7569
+ 7570 583
+ 7571 288
= 7563 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
* 956 523
* 958 138
+ 7580 7581
* 0 939
* 274 928
+ 7583 7584
+ 7582 7585
+ 7586 946
* 958 523
* 956 138
+ 7588 7589
* 274 939
* 0 928
+ 7591 7592
+ 7590 7593
+ 7594 935
= 7587 7595
+ 7557 7580
* 0 1707
* 274 1700
+ 7598 7599
+ 7597 7600
+ 7601 5137
* 956 563
* 711 523
+ 7603 7604
* 274 1707
* 0 1700
+ 7606 7607
+ 7605 7608
+ 7609 1705
= 7602 7610
* 1458 958
+ 7612 7556
* 0 1349
* 274 1358
+ 7614 7615
+ 7613 7616
+ 7617 286
* 708 958
* 1458 561
+ 7619 7620
* 274 1349
* 0 1358
+ 7622 7623
+ 7621 7624
+ 7625 17
+ 7626 288
= 7618 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
+ 749 1483
+ 7635 5263
+ 7636 1349
+ 1672 7637
+ 7638 17
+ 7639 288
= 5180 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7634 7647
imp 7611 7648
+ 7562 5
+ 7570 746
= 7650 7651
* 1501 956
+ 7653 7612
* 0 733
* 274 750
+ 7655 7656
+ 7654 7657
+ 7658 286
* 1458 956
* 1501 958
+ 7660 7661
* 274 733
* 0 750
+ 7663 7664
+ 7662 7665
+ 7666 17
+ 7667 288
= 7659 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
+ 5394 5301
+ 7676 750
+ 1733 7677
+ 7678 286
= 7679 3642
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7675 7686
imp 7652 7687
all 7688
+ 7617 5
= 7690 7626
* 1548 711
+ 7692 7653
* 0 1674
* 274 1671
+ 7694 7695
+ 7693 7696
+ 7697 286
* 1501 711
* 1548 956
+ 7699 7700
* 274 1674
* 0 1671
+ 7702 7703
+ 7701 7704
+ 7705 17
+ 7706 288
= 7698 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 3684
imp 7691 7715
all 7716
all 7717
+ 7658 5
= 7719 377
* 5379 708
+ 7721 7692
* 0 1732
* 274 1728
+ 7723 7724
+ 7722 7725
+ 7726 286
= 7727 3700
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 3684
imp 7720 7735
all 7736
all 7737
all 7738
spec 3726 7586 3727
spec 7739 7594 7740
spec 7718 935 7741
spec 7689 946 7742
spec 7649 59 7743
= 7602 1
* 17 443
* 17 444
* 17 539
* 17 707
* 117 443
* 117 444
* 117 539
* 117 707
* 132 443
* 132 444
* 132 539
* 132 707
* 318 443
* 318 444
* 318 539
* 318 707
+ 7760 7761
+ 7759 7762
+ 7758 7763
+ 7757 7764
+ 7756 7765
+ 7755 7766
+ 7754 7767
+ 7753 7768
+ 7752 7769
+ 7751 7770
+ 7751 7771
+ 7751 7772
+ 7750 7773
+ 7750 7774
+ 7750 7775
+ 7749 7776
+ 7748 7777
+ 7747 7778
+ 7747 7779
+ 7747 7780
+ 7746 7781
+ 7746 7782
+ 7746 7783
= 1 7610
= 7610 1
+ 7758 7760
+ 7757 7787
+ 7755 7788
+ 7752 7789
+ 7751 7790
+ 7751 7791
+ 7751 7792
+ 7750 7793
+ 7749 7794
+ 7747 7795
+ 7746 7796
+ 7746 7797
+ 7746 7798
+ 7759 7761
+ 7756 7800
+ 7754 7801
+ 7753 7802
+ 7750 7803
+ 7750 7804
+ 7748 7805
+ 7747 7806
+ 7747 7807
+ 7799 7808
* 117 710
* 318 710
* 443 444
* 443 707
+ 7812 7813
+ 7811 7814
+ 7760 7815
+ 7757 7816
+ 7756 7817
+ 7756 7818
+ 7756 7819
+ 7755 7820
+ 7810 7821
+ 7752 7822
+ 7751 7823
+ 7751 7824
+ 7751 7825
* 132 710
* 443 539
* 443 710
+ 7828 7829
+ 7761 7830
+ 7759 7831
+ 7827 7832
+ 7755 7833
+ 7755 7834
+ 7753 7835
+ 7752 7836
+ 7752 7837
+ 7826 7838
= 7839 1
+ 7798 7808
+ 7746 7841
+ 7825 7838
+ 7751 7843
+ 7751 1
= 7844 7845
= 7843 1
+ 7797 7808
+ 7746 7848
+ 7824 7838
+ 7751 7850
= 7851 7845
= 7850 1
+ 7796 7808
+ 7746 7854
+ 7823 7838
+ 7751 7856
= 7857 7845
= 7856 1
+ 7795 7808
+ 7747 7860
+ 7822 7838
+ 7752 7862
+ 7752 1
= 7863 7864
= 7862 1
+ 7748 7776
+ 7747 7867
+ 7747 7868
+ 7749 7869
+ 7813 7829
+ 7828 7871
+ 7812 7872
+ 7811 7873
+ 7761 7874
+ 7760 7875
+ 7759 7876
+ 7827 7877
+ 7757 7878
+ 7756 7879
+ 7756 7880
+ 7756 7881
+ 7755 7882
+ 7755 7883
+ 7755 7884
+ 7753 7885
+ 7752 7886
+ 7752 7887
+ 7810 7888
= 7889 1
+ 7749 7868
+ 7747 7891
+ 7810 7887
+ 7752 7893
= 7894 7864
= 7893 1
+ 7749 7867
+ 7747 7897
+ 7810 7886
+ 7752 7899
= 7900 7864
+ 7753 1
+ 7810 7902
+ 7810 1
+ 7753 7904
= 7903 7905
* 132 706
+ 7907 8
+ 7907 1
+ 5 7909
= 7908 7910
all 7911
spec 34 7749 1127
spec 7912 7748 7913
spec 7906 7776 7914
refl 7898
law 7916
subst 7901 7897 7778 7915 7917
+ 7810 7864
+ 7752 7904
= 7919 7920
spec 7912 7747 7913
spec 7921 7867 7922
subst 7896 7898 7779 7918 7923
refl 7892
law 7925
subst 7895 7891 7779 7924 7926
spec 7921 7868 7922
subst 7890 7892 7780 7927 7928
+ 7794 7808
+ 7749 7930
+ 7821 7838
+ 7810 7932
= 7933 7904
= 7932 1
+ 7748 7775
+ 7747 7936
+ 7747 7937
+ 7750 7938
+ 7753 7884
+ 7752 7940
+ 7752 7941
+ 7755 7942
= 7943 1
+ 7750 7937
+ 7747 7945
+ 7755 7941
+ 7752 7947
= 7948 7864
= 7947 1
+ 7750 7936
+ 7747 7951
+ 7755 7940
+ 7752 7953
= 7954 7864
+ 7755 7902
+ 7755 1
+ 7753 7957
= 7956 7958
+ 7760 8
+ 7760 1
+ 5 7961
= 7960 7962
all 7963
spec 34 7750 1127
spec 7964 7748 7965
spec 7959 7775 7966
refl 7952
law 7968
subst 7955 7951 7867 7967 7969
+ 7755 7864
+ 7752 7957
= 7971 7972
spec 7964 7747 7965
spec 7973 7936 7974
subst 7950 7952 7868 7970 7975
refl 7946
law 7977
subst 7949 7945 7868 7976 7978
spec 7973 7937 7974
subst 7944 7946 7869 7979 7980
+ 7793 7808
+ 7750 7982
+ 7820 7838
+ 7755 7984
= 7985 7957
= 7984 1
+ 7750 7772
+ 7750 7988
+ 7748 7989
+ 7747 7990
+ 7747 7991
+ 7751 7992
+ 7755 7881
+ 7755 7994
+ 7753 7995
+ 7752 7996
+ 7752 7997
+ 7756 7998
= 7999 1
+ 7751 7991
+ 7747 8001
+ 7756 7997
+ 7752 8003
= 8004 7864
= 8003 1
+ 7751 7990
+ 7747 8007
+ 7756 7996
+ 7752 8009
= 8010 7864
= 8009 1
+ 7751 7989
+ 7748 8013
+ 7756 7995
+ 7753 8015
= 8016 7902
= 8015 1
+ 7751 7988
+ 7750 8019
+ 7756 7994
+ 7755 8021
= 8022 7957
+ 7756 7957
+ 7756 1
+ 7755 8025
= 8024 8026
+ 7761 8
+ 7761 1
+ 5 8029
= 8028 8030
all 8031
spec 34 7751 1127
spec 8032 7750 8033
spec 8027 7772 8034
refl 8020
law 8036
subst 8023 8019 7774 8035 8037
spec 8027 7988 8034
subst 8018 8020 7775 8038 8039
refl 8014
law 8041
subst 8017 8013 7775 8040 8042
+ 7756 7902
+ 7753 8025
= 8044 8045
spec 8032 7748 8033
spec 8046 7989 8047
subst 8012 8014 7936 8043 8048
refl 8008
law 8050
subst 8011 8007 7936 8049 8051
+ 7756 7864
+ 7752 8025
= 8053 8054
spec 8032 7747 8033
spec 8055 7990 8056
subst 8006 8008 7937 8052 8057
refl 8002
law 8059
subst 8005 8001 7937 8058 8060
spec 8055 7991 8056
subst 8000 8002 7938 8061 8062
+ 7792 7808
+ 7751 8064
+ 7819 7838
+ 7756 8066
= 8067 8025
= 8066 1
+ 7750 7771
+ 7750 8070
+ 7748 8071
+ 7747 8072
+ 7747 8073
+ 7751 8074
+ 7755 7880
+ 7755 8076
+ 7753 8077
+ 7752 8078
+ 7752 8079
+ 7756 8080
= 8081 1
+ 7751 8073
+ 7747 8083
+ 7756 8079
+ 7752 8085
= 8086 7864
= 8085 1
+ 7751 8072
+ 7747 8089
+ 7756 8078
+ 7752 8091
= 8092 7864
= 8091 1
+ 7751 8071
+ 7748 8095
+ 7756 8077
+ 7753 8097
= 8098 7902
= 8097 1
+ 7751 8070
+ 7750 8101
+ 7756 8076
+ 7755 8103
= 8104 7957
spec 8027 7771 8034
refl 8102
law 8107
subst 8105 8101 7988 8106 8108
spec 8027 8070 8034
subst 8100 8102 7989 8109 8110
refl 8096
law 8112
subst 8099 8095 7989 8111 8113
spec 8046 8071 8047
subst 8094 8096 7990 8114 8115
refl 8090
law 8117
subst 8093 8089 7990 8116 8118
spec 8055 8072 8056
subst 8088 8090 7991 8119 8120
refl 8084
law 8122
subst 8087 8083 7991 8121 8123
spec 8055 8073 8056
subst 8082 8084 7992 8124 8125
+ 7791 7808
+ 7751 8127
+ 7818 7838
+ 7756 8129
= 8130 8025
= 8129 1
+ 7750 7770
+ 7750 8133
+ 7748 8134
+ 7747 8135
+ 7747 8136
+ 7751 8137
+ 7755 7879
+ 7755 8139
+ 7753 8140
+ 7752 8141
+ 7752 8142
+ 7756 8143
= 8144 1
+ 7751 8136
+ 7747 8146
+ 7756 8142
+ 7752 8148
= 8149 7864
= 8148 1
+ 7751 8135
+ 7747 8152
+ 7756 8141
+ 7752 8154
= 8155 7864
= 8154 1
+ 7751 8134
+ 7748 8158
+ 7756 8140
+ 7753 8160
= 8161 7902
= 8160 1
+ 7751 8133
+ 7750 8164
+ 7756 8139
+ 7755 8166
= 8167 7957
spec 8027 7770 8034
refl 8165
law 8170
subst 8168 8164 8070 8169 8171
spec 8027 8133 8034
subst 8163 8165 8071 8172 8173
refl 8159
law 8175
subst 8162 8158 8071 8174 8176
spec 8046 8134 8047
subst 8157 8159 8072 8177 8178
refl 8153
law 8180
subst 8156 8152 8072 8179 8181
spec 8055 8135 8056
subst 8151 8153 8073 8182 8183
refl 8147
law 8185
subst 8150 8146 8073 8184 8186
spec 8055 8136 8056
subst 8145 8147 8074 8187 8188
+ 7790 7808
+ 7751 8190
+ 7817 7838
+ 7756 8192
= 8193 8025
= 8192 1
+ 7750 7769
+ 7750 8196
+ 7748 8197
+ 7747 8198
+ 7747 8199
+ 7752 8200
+ 7755 7878
+ 7755 8202
+ 7753 8203
+ 7752 8204
+ 7752 8205
+ 7757 8206
= 8207 1
+ 7752 8199
+ 7747 8209
+ 7757 8205
+ 7752 8211
= 8212 7864
= 8211 1
+ 7752 8198
+ 7747 8215
+ 7757 8204
+ 7752 8217
= 8218 7864
= 8217 1
+ 7752 8197
+ 7748 8221
+ 7757 8203
+ 7753 8223
= 8224 7902
= 8223 1
+ 7752 8196
+ 7750 8227
+ 7757 8202
+ 7755 8229
= 8230 7957
+ 7757 7957
+ 7757 1
+ 7755 8233
= 8232 8234
+ 7811 8
+ 7811 1
+ 5 8237
= 8236 8238
all 8239
spec 34 7752 1127
spec 8240 7750 8241
spec 8235 7769 8242
refl 8228
law 8244
subst 8231 8227 8133 8243 8245
spec 8235 8196 8242
subst 8226 8228 8134 8246 8247
refl 8222
law 8249
subst 8225 8221 8134 8248 8250
+ 7757 7902
+ 7753 8233
= 8252 8253
spec 8240 7748 8241
spec 8254 8197 8255
subst 8220 8222 8135 8251 8256
refl 8216
law 8258
subst 8219 8215 8135 8257 8259
+ 7757 7864
+ 7752 8233
= 8261 8262
spec 8240 7747 8241
spec 8263 8198 8264
subst 8214 8216 8136 8260 8265
refl 8210
law 8267
subst 8213 8209 8136 8266 8268
spec 8263 8199 8264
subst 8208 8210 8137 8269 8270
+ 7789 7808
+ 7752 8272
+ 7816 7838
+ 7757 8274
= 8275 8233
= 8274 1
+ 7754 7766
+ 7753 8278
+ 7750 8279
+ 7750 8280
+ 7748 8281
+ 7747 8282
+ 7747 8283
+ 7755 8284
+ 7759 7875
+ 7827 8286
+ 7755 8287
+ 7755 8288
+ 7753 8289
+ 7752 8290
+ 7752 8291
+ 7760 8292
= 8293 1
+ 7755 8283
+ 7747 8295
+ 7760 8291
+ 7752 8297
= 8298 7864
= 8297 1
+ 7755 8282
+ 7747 8301
+ 7760 8290
+ 7752 8303
= 8304 7864
= 8303 1
+ 7755 8281
+ 7748 8307
+ 7760 8289
+ 7753 8309
= 8310 7902
= 8309 1
+ 7755 8280
+ 7750 8313
+ 7760 8288
+ 7755 8315
= 8316 7957
= 8315 1
+ 7755 8279
+ 7750 8319
+ 7760 8287
+ 7755 8321
= 8322 7957
= 8321 1
+ 7755 8278
+ 7753 8325
+ 7760 8286
+ 7827 8327
+ 7827 1
= 8328 8329
+ 7759 1
+ 7760 8331
+ 7759 7961
= 8332 8333
+ 7813 8
+ 7813 1
+ 5 8336
= 8335 8337
all 8338
spec 34 7755 1127
spec 8339 7754 8340
spec 8334 7766 8341
refl 8326
law 8343
subst 8330 8325 7768 8342 8344
+ 7760 8329
+ 7827 7961
= 8346 8347
spec 8339 7753 8340
spec 8348 8278 8349
subst 8324 8326 7769 8345 8350
refl 8320
law 8352
subst 8323 8319 7769 8351 8353
+ 7760 7957
+ 7755 7961
= 8355 8356
spec 8339 7750 8340
spec 8357 8279 8358
subst 8318 8320 8196 8354 8359
refl 8314
law 8361
subst 8317 8313 8196 8360 8362
spec 8357 8280 8358
subst 8312 8314 8197 8363 8364
refl 8308
law 8366
subst 8311 8307 8197 8365 8367
+ 7760 7902
+ 7753 7961
= 8369 8370
spec 8339 7748 8340
spec 8371 8281 8372
subst 8306 8308 8198 8368 8373
refl 8302
law 8375
subst 8305 8301 8198 8374 8376
+ 7760 7864
+ 7752 7961
= 8378 8379
spec 8339 7747 8340
spec 8380 8282 8381
subst 8300 8302 8199 8377 8382
refl 8296
law 8384
subst 8299 8295 8199 8383 8385
spec 8380 8283 8381
subst 8294 8296 8200 8386 8387
+ 7788 7808
+ 7755 8389
+ 7815 7838
+ 7760 8391
= 8392 7961
= 8391 1
+ 7756 7764
+ 7754 8395
+ 7753 8396
+ 7750 8397
+ 7750 8398
+ 7748 8399
+ 7747 8400
+ 7747 8401
+ 7757 8402
+ 7761 7873
+ 7759 8404
+ 7827 8405
+ 7755 8406
+ 7755 8407
+ 7753 8408
+ 7752 8409
+ 7752 8410
+ 7811 8411
= 8412 1
+ 7757 8401
+ 7747 8414
+ 7811 8410
+ 7752 8416
= 8417 7864
= 8416 1
+ 7757 8400
+ 7747 8420
+ 7811 8409
+ 7752 8422
= 8423 7864
= 8422 1
+ 7757 8399
+ 7748 8426
+ 7811 8408
+ 7753 8428
= 8429 7902
= 8428 1
+ 7757 8398
+ 7750 8432
+ 7811 8407
+ 7755 8434
= 8435 7957
= 8434 1
+ 7757 8397
+ 7750 8438
+ 7811 8406
+ 7755 8440
= 8441 7957
= 8440 1
+ 7757 8396
+ 7753 8444
+ 7811 8405
+ 7827 8446
= 8447 8329
= 8446 1
+ 7757 8395
+ 7754 8450
+ 7811 8404
+ 7759 8452
= 8453 8331
+ 7811 8029
+ 7761 8237
= 8455 8456
* 443 706
+ 8458 8
+ 8458 1
+ 5 8460
= 8459 8461
all 8462
spec 34 7757 1127
spec 8463 7756 8464
spec 8457 7764 8465
refl 8451
law 8467
subst 8454 8450 7766 8466 8468
+ 7811 8331
+ 7759 8237
= 8470 8471
spec 8463 7754 8464
spec 8472 8395 8473
subst 8449 8451 8278 8469 8474
refl 8445
law 8476
subst 8448 8444 8278 8475 8477
+ 7811 8329
+ 7827 8237
= 8479 8480
spec 8463 7753 8464
spec 8481 8396 8482
subst 8443 8445 8279 8478 8483
refl 8439
law 8485
subst 8442 8438 8279 8484 8486
+ 7811 7957
+ 7755 8237
= 8488 8489
spec 8463 7750 8464
spec 8490 8397 8491
subst 8437 8439 8280 8487 8492
refl 8433
law 8494
subst 8436 8432 8280 8493 8495
spec 8490 8398 8491
subst 8431 8433 8281 8496 8497
refl 8427
law 8499
subst 8430 8426 8281 8498 8500
+ 7811 7902
+ 7753 8237
= 8502 8503
spec 8463 7748 8464
spec 8504 8399 8505
subst 8425 8427 8282 8501 8506
refl 8421
law 8508
subst 8424 8420 8282 8507 8509
+ 7811 7864
+ 7752 8237
= 8511 8512
spec 8463 7747 8464
spec 8513 8400 8514
subst 8419 8421 8283 8510 8515
refl 8415
law 8517
subst 8418 8414 8283 8516 8518
spec 8513 8401 8514
subst 8413 8415 8284 8519 8520
+ 7787 7808
+ 7757 8522
+ 7814 7838
+ 7811 8524
= 8525 8237
= 8524 1
+ 7756 7763
+ 7754 8528
+ 7753 8529
+ 7750 8530
+ 7750 8531
+ 7748 8532
+ 7747 8533
+ 7747 8534
+ 7758 8535
+ 7761 7872
+ 7759 8537
+ 7827 8538
+ 7755 8539
+ 7755 8540
+ 7753 8541
+ 7752 8542
+ 7752 8543
+ 7812 8544
= 8545 1
+ 7758 8534
+ 7747 8547
+ 7812 8543
+ 7752 8549
= 8550 7864
= 8549 1
+ 7758 8533
+ 7747 8553
+ 7812 8542
+ 7752 8555
= 8556 7864
= 8555 1
+ 7758 8532
+ 7748 8559
+ 7812 8541
+ 7753 8561
= 8562 7902
= 8561 1
+ 7758 8531
+ 7750 8565
+ 7812 8540
+ 7755 8567
= 8568 7957
= 8567 1
+ 7758 8530
+ 7750 8571
+ 7812 8539
+ 7755 8573
= 8574 7957
= 8573 1
+ 7758 8529
+ 7753 8577
+ 7812 8538
+ 7827 8579
= 8580 8329
= 8579 1
+ 7758 8528
+ 7754 8583
+ 7812 8537
+ 7759 8585
= 8586 8331
+ 7812 8029
+ 7812 1
+ 7761 8589
= 8588 8590
* 444 539
+ 8592 8
+ 8592 1
+ 5 8594
= 8593 8595
all 8596
spec 34 7758 1127
spec 8597 7756 8598
spec 8591 7763 8599
refl 8584
law 8601
subst 8587 8583 8395 8600 8602
+ 7812 8331
+ 7759 8589
= 8604 8605
spec 8597 7754 8598
spec 8606 8528 8607
subst 8582 8584 8396 8603 8608
refl 8578
law 8610
subst 8581 8577 8396 8609 8611
+ 7812 8329
+ 7827 8589
= 8613 8614
spec 8597 7753 8598
spec 8615 8529 8616
subst 8576 8578 8397 8612 8617
refl 8572
law 8619
subst 8575 8571 8397 8618 8620
+ 7812 7957
+ 7755 8589
= 8622 8623
spec 8597 7750 8598
spec 8624 8530 8625
subst 8570 8572 8398 8621 8626
refl 8566
law 8628
subst 8569 8565 8398 8627 8629
spec 8624 8531 8625
subst 8564 8566 8399 8630 8631
refl 8560
law 8633
subst 8563 8559 8399 8632 8634
+ 7812 7902
+ 7753 8589
= 8636 8637
spec 8597 7748 8598
spec 8638 8532 8639
subst 8558 8560 8400 8635 8640
refl 8554
law 8642
subst 8557 8553 8400 8641 8643
+ 7812 7864
+ 7752 8589
= 8645 8646
spec 8597 7747 8598
spec 8647 8533 8648
subst 8552 8554 8401 8644 8649
refl 8548
law 8651
subst 8551 8547 8401 8650 8652
spec 8647 8534 8648
subst 8546 8548 8402 8653 8654
+ 7760 7808
+ 7758 8656
+ 7813 7838
+ 7812 8658
= 8659 8589
= 8658 1
+ 7760 7807
+ 7747 8662
+ 7813 7837
+ 7752 8664
= 8665 7864
= 8664 1
+ 7760 7806
+ 7747 8668
+ 7813 7836
+ 7752 8670
= 8671 7864
= 8670 1
+ 7760 7805
+ 7748 8674
+ 7813 7835
+ 7753 8676
= 8677 7902
= 8676 1
+ 7760 7804
+ 7750 8680
+ 7813 7834
+ 7755 8682
= 8683 7957
= 8682 1
+ 7760 7803
+ 7750 8686
+ 7813 7833
+ 7755 8688
= 8689 7957
= 8688 1
+ 7760 7802
+ 7753 8692
+ 7813 7832
+ 7827 8694
= 8695 8329
= 8694 1
+ 7760 7801
+ 7754 8698
+ 7813 7831
+ 7759 8700
= 8701 8331
= 8700 1
+ 7760 7800
+ 7756 8704
+ 7813 7830
+ 7761 8706
= 8707 8029
+ 7828 1
+ 7813 8709
+ 7828 8336
= 8710 8711
* 444 710
+ 8713 8
+ 8713 1
+ 5 8715
= 8714 8716
all 8717
spec 34 7760 1127
spec 8718 7759 8719
spec 8712 7761 8720
refl 8705
law 8722
subst 8708 8704 7763 8721 8723
+ 7813 8029
+ 7761 8336
= 8725 8726
spec 8718 7756 8719
spec 8727 7800 8728
subst 8703 8705 8528 8724 8729
refl 8699
law 8731
subst 8702 8698 8528 8730 8732
+ 7813 8331
+ 7759 8336
= 8734 8735
spec 8718 7754 8719
spec 8736 7801 8737
subst 8697 8699 8529 8733 8738
refl 8693
law 8740
subst 8696 8692 8529 8739 8741
+ 7813 8329
+ 7827 8336
= 8743 8744
spec 8718 7753 8719
spec 8745 7802 8746
subst 8691 8693 8530 8742 8747
refl 8687
law 8749
subst 8690 8686 8530 8748 8750
+ 7813 7957
+ 7755 8336
= 8752 8753
spec 8718 7750 8719
spec 8754 7803 8755
subst 8685 8687 8531 8751 8756
refl 8681
law 8758
subst 8684 8680 8531 8757 8759
spec 8754 7804 8755
subst 8679 8681 8532 8760 8761
refl 8675
law 8763
subst 8678 8674 8532 8762 8764
+ 7813 7902
+ 7753 8336
= 8766 8767
spec 8718 7748 8719
spec 8768 7805 8769
subst 8673 8675 8533 8765 8770
refl 8669
law 8772
subst 8672 8668 8533 8771 8773
+ 7813 7864
+ 7752 8336
= 8775 8776
spec 8718 7747 8719
spec 8777 7806 8778
subst 8667 8669 8534 8774 8779
refl 8663
law 8781
subst 8666 8662 8534 8780 8782
spec 8777 7807 8778
subst 8661 8663 8535 8783 8784
refl 8657
law 8786
subst 8660 8656 8535 8785 8787
+ 7814 1
+ 7812 8336
= 8789 8790
+ 8592 5
+ 8792 1
= 8793 8593
all 8794
spec 23 7758 1127
spec 8795 7760 8796
spec 8791 7808 8797
subst 8527 8657 8536 8788 8798
subst 8527 8536 8402 8655 8799
refl 8523
law 8801
subst 8526 8522 8402 8800 8802
+ 7815 1
+ 7811 8789
= 8804 8805
+ 8458 5
+ 8807 1
= 8808 8459
all 8809
spec 23 7757 1127
spec 8810 7787 8811
spec 8806 7808 8812
subst 8394 8523 8403 8803 8813
subst 8394 8403 8284 8521 8814
refl 8390
law 8816
subst 8393 8389 8284 8815 8817
+ 7816 1
+ 7760 8804
= 8819 8820
+ 7813 5
+ 8822 1
= 8823 8335
all 8824
spec 23 7755 1127
spec 8825 7788 8826
spec 8821 7808 8827
subst 8277 8390 8285 8818 8828
subst 8277 8285 8200 8388 8829
refl 8273
law 8831
subst 8276 8272 8200 8830 8832
+ 7817 1
+ 7757 8819
= 8834 8835
+ 7811 5
+ 8837 1
= 8838 8236
all 8839
spec 23 7752 1127
spec 8840 7789 8841
spec 8836 7808 8842
subst 8195 8273 8201 8833 8843
subst 8195 8201 8137 8271 8844
refl 8191
law 8846
subst 8194 8190 8137 8845 8847
+ 7818 1
+ 7756 8834
= 8849 8850
+ 7761 5
+ 8852 1
= 8853 8028
all 8854
spec 23 7751 1127
spec 8855 7790 8856
spec 8851 7808 8857
subst 8132 8191 8138 8848 8858
subst 8132 8138 8074 8189 8859
refl 8128
law 8861
subst 8131 8127 8074 8860 8862
+ 7819 1
+ 7756 8849
= 8864 8865
spec 8855 7791 8856
spec 8866 7808 8867
subst 8069 8128 8075 8863 8868
subst 8069 8075 7992 8126 8869
refl 8065
law 8871
subst 8068 8064 7992 8870 8872
+ 7820 1
+ 7756 8864
= 8874 8875
spec 8855 7792 8856
spec 8876 7808 8877
subst 7987 8065 7993 8873 8878
subst 7987 7993 7938 8063 8879
refl 7983
law 8881
subst 7986 7982 7938 8880 8882
+ 7821 1
+ 7755 8874
= 8884 8885
+ 7760 5
+ 8887 1
= 8888 7960
all 8889
spec 23 7750 1127
spec 8890 7793 8891
spec 8886 7808 8892
subst 7935 7983 7939 8883 8893
subst 7935 7939 7869 7981 8894
refl 7931
law 8896
subst 7934 7930 7869 8895 8897
+ 7822 1
+ 7810 8884
= 8899 8900
+ 7907 5
+ 8902 1
= 8903 7908
all 8904
spec 23 7749 1127
spec 8905 7794 8906
spec 8901 7808 8907
subst 7866 7931 7870 8898 8908
subst 7866 7870 7780 7929 8909
refl 7861
law 8911
subst 7865 7860 7780 8910 8912
+ 7823 1
+ 7752 8899
= 8914 8915
+ 7757 5
+ 8917 1
+ 7757 8
= 8918 8919
all 8920
spec 23 7747 1127
spec 8921 7795 8922
spec 8916 7808 8923
subst 7859 7861 7781 8913 8924
refl 7855
law 8926
subst 7858 7854 7781 8925 8927
+ 7824 1
+ 7751 8914
= 8929 8930
+ 7756 5
+ 8932 1
+ 7756 8
= 8933 8934
all 8935
spec 23 7746 1127
spec 8936 7796 8937
spec 8931 7808 8938
subst 7853 7855 7782 8928 8939
refl 7849
law 8941
subst 7852 7848 7782 8940 8942
+ 7825 1
+ 7751 8929
= 8944 8945
spec 8936 7797 8937
spec 8946 7808 8947
subst 7847 7849 7783 8943 8948
refl 7842
law 8950
subst 7846 7841 7783 8949 8951
+ 7826 1
+ 7751 8944
= 8953 8954
spec 8936 7798 8937
spec 8955 7808 8956
subst 7840 7842 7784 8952 8957
+ 7799 935
+ 7826 1705
= 8960 8953
= 1705 1
+ 7756 7761
+ 7750 8963
+ 7747 8964
+ 7754 7759
+ 7753 8966
+ 7750 8967
+ 7748 8968
+ 7747 8969
+ 8965 8970
+ 7761 7829
+ 7755 8972
+ 7752 8973
+ 7759 7828
+ 7827 8975
+ 7755 8976
+ 7753 8977
+ 7752 8978
+ 8974 8979
= 8980 1
+ 8964 8970
+ 7747 8982
+ 8973 8979
+ 7752 8984
= 8985 7864
= 8984 1
+ 7748 7804
+ 7747 8988
+ 7750 8989
+ 7753 7834
+ 7752 8991
+ 7755 8992
= 8993 1
+ 7750 8988
+ 7747 8995
+ 7755 8991
+ 7752 8997
= 8998 7864
spec 7959 7804 7966
refl 8996
law 9001
subst 8999 8995 7806 9000 9002
spec 7973 8988 7974
subst 8994 8996 7807 9003 9004
+ 8963 8970
+ 7750 9006
+ 8972 8979
+ 7755 9008
= 9009 7957
= 9008 1
+ 7754 7800
+ 7753 9012
+ 7750 9013
+ 7748 9014
+ 7747 9015
+ 7756 9016
+ 7759 7830
+ 7827 9018
+ 7755 9019
+ 7753 9020
+ 7752 9021
+ 7761 9022
= 9023 1
+ 7756 9015
+ 7747 9025
+ 7761 9021
+ 7752 9027
= 9028 7864
= 9027 1
+ 7756 9014
+ 7748 9031
+ 7761 9020
+ 7753 9033
= 9034 7902
= 9033 1
+ 7756 9013
+ 7750 9037
+ 7761 9019
+ 7755 9039
= 9040 7957
= 9039 1
+ 7756 9012
+ 7753 9043
+ 7761 9018
+ 7827 9045
= 9046 8329
+ 7761 8331
+ 7759 8029
= 9048 9049
+ 7829 8
+ 7829 1
+ 5 9052
= 9051 9053
all 9054
spec 34 7756 1127
spec 9055 7754 9056
spec 9050 7800 9057
refl 9044
law 9059
subst 9047 9043 7802 9058 9060
+ 7761 8329
+ 7827 8029
= 9062 9063
spec 9055 7753 9056
spec 9064 9012 9065
subst 9042 9044 7803 9061 9066
refl 9038
law 9068
subst 9041 9037 7803 9067 9069
+ 7761 7957
+ 7755 8029
= 9071 9072
spec 9055 7750 9056
spec 9073 9013 9074
subst 9036 9038 7804 9070 9075
refl 9032
law 9077
subst 9035 9031 7804 9076 9078
+ 7761 7902
+ 7753 8029
= 9080 9081
spec 9055 7748 9056
spec 9082 9014 9083
subst 9030 9032 8988 9079 9084
refl 9026
law 9086
subst 9029 9025 8988 9085 9087
+ 7761 7864
+ 7752 8029
= 9089 9090
spec 9055 7747 9056
spec 9091 9015 9092
subst 9024 9026 8989 9088 9093
+ 7761 8970
+ 7756 9095
+ 7829 8979
+ 7761 9097
= 9098 8029
= 9097 1
+ 7761 8969
+ 7747 9101
+ 7829 8978
+ 7752 9103
= 9104 7864
= 9103 1
+ 7761 8968
+ 7748 9107
+ 7829 8977
+ 7753 9109
= 9110 7902
= 9109 1
+ 7761 8967
+ 7750 9113
+ 7829 8976
+ 7755 9115
= 9116 7957
= 9115 1
+ 7761 8966
+ 7753 9119
+ 7829 8975
+ 7827 9121
= 9122 8329
= 9121 1
+ 7761 7759
+ 7754 9125
+ 7829 7828
+ 7759 9127
= 9128 8331
+ 1 7829
= 9052 9130
spec 15 7761 1127
spec 9131 7759 9132
refl 9126
law 9134
subst 9129 9125 7800 9133 9135
+ 7829 8331
+ 7759 9052
= 9137 9138
* 444 706
+ 9140 8
+ 9140 1
+ 5 9142
= 9141 9143
all 9144
spec 34 7761 1127
spec 9145 7754 9146
spec 9139 7759 9147
subst 9124 9126 9012 9136 9148
refl 9120
law 9150
subst 9123 9119 9012 9149 9151
+ 7829 8329
+ 7827 9052
= 9153 9154
spec 9145 7753 9146
spec 9155 8966 9156
subst 9118 9120 9013 9152 9157
refl 9114
law 9159
subst 9117 9113 9013 9158 9160
+ 7829 7957
+ 7755 9052
= 9162 9163
spec 9145 7750 9146
spec 9164 8967 9165
subst 9112 9114 9014 9161 9166
refl 9108
law 9168
subst 9111 9107 9014 9167 9169
+ 7829 7902
+ 7753 9052
= 9171 9172
spec 9145 7748 9146
spec 9173 8968 9174
subst 9106 9108 9015 9170 9175
refl 9102
law 9177
subst 9105 9101 9015 9176 9178
+ 7829 7864
+ 7752 9052
= 9180 9181
spec 9145 7747 9146
spec 9182 8969 9183
subst 9100 9102 9016 9179 9184
refl 9096
law 9186
subst 9099 9095 9016 9185 9187
+ 8972 1
+ 7761 9052
= 9189 9190
+ 7829 5
+ 9192 1
= 9193 9051
all 9194
spec 23 7756 1127
spec 9195 7761 9196
spec 9191 8970 9197
subst 9011 9096 9017 9188 9198
subst 9011 9017 8989 9094 9199
refl 9007
law 9201
subst 9010 9006 8989 9200 9202
+ 8973 1
+ 7755 9189
= 9204 9205
spec 8890 8963 8891
spec 9206 8970 9207
subst 8987 9007 8990 9203 9208
subst 8987 8990 7807 9005 9209
refl 8983
law 9211
subst 8986 8982 7807 9210 9212
+ 8974 1
+ 7752 9204
= 9214 9215
spec 8921 8964 8922
spec 9216 8970 9217
subst 8981 8983 7808 9213 9218
+ 8965 934
+ 8974 1704
= 9221 9214
= 1704 1
+ 7748 8967
+ 7747 7750
+ 9224 9225
+ 7753 8976
+ 7752 7755
+ 9227 9228
= 9229 1
+ 7747 8968
+ 7748 9231
+ 7753 7864
+ 7752 7902
= 9233 9234
+ 7827 8
+ 5 8329
= 9236 9237
all 9238
spec 34 7748 1127
spec 9239 7747 9240
spec 9235 8968 9241
+ 8967 9225
+ 7748 9243
+ 8976 9228
+ 7753 9245
= 9246 7902
= 9245 1
+ 7750 8966
+ 7747 9249
+ 7753 9250
+ 7755 8975
+ 7752 9252
+ 7827 9253
= 9254 1
+ 7753 9249
+ 7747 9256
+ 7827 9252
+ 7752 9258
= 9259 7864
+ 7827 7957
+ 7755 8329
= 9261 9262
* 318 706
+ 9264 8
+ 9264 1
+ 5 9266
= 9265 9267
all 9268
spec 34 7753 1127
spec 9269 7750 9270
spec 9263 8966 9271
refl 9257
law 9273
subst 9260 9256 8968 9272 9274
+ 7827 7864
+ 7752 8329
= 9276 9277
spec 9269 7747 9270
spec 9278 9249 9279
subst 9255 9257 9231 9275 9280
+ 8966 9225
+ 7753 9282
+ 8975 9228
+ 7827 9284
= 9285 8329
= 9284 1
+ 7750 7759
+ 7747 9288
+ 7754 9289
+ 7755 7828
+ 7752 9291
+ 7759 9292
= 9293 1
+ 7754 9288
+ 7747 9295
+ 7759 9291
+ 7752 9297
= 9298 7864
+ 7759 7957
+ 7755 8331
= 9300 9301
+ 7828 8
+ 5 8709
= 9303 9304
all 9305
spec 34 7754 1127
spec 9306 7750 9307
spec 9302 7759 9308
refl 9296
law 9310
subst 9299 9295 9249 9309 9311
+ 7759 7864
+ 7752 8331
= 9313 9314
spec 9306 7747 9307
spec 9315 9288 9316
subst 9294 9296 9250 9312 9317
+ 7759 9225
+ 7754 9319
+ 7828 9228
+ 7759 9321
= 9322 8331
= 9321 1
+ 7759 7750
+ 7747 9325
+ 7828 7755
+ 7752 9327
= 9328 7864
+ 1 7828
= 8709 9330
spec 15 7759 1127
spec 9331 7750 9332
refl 9326
law 9334
subst 9329 9325 9288 9333 9335
+ 7828 7864
+ 7752 8709
= 9337 9338
* 444 707
+ 9340 8
+ 9340 1
+ 5 9342
= 9341 9343
all 9344
spec 34 7759 1127
spec 9345 7747 9346
spec 9339 7750 9347
subst 9324 9326 9289 9336 9348
refl 9320
law 9350
subst 9323 9319 9289 9349 9351
+ 8975 1
+ 7759 8709
= 9353 9354
+ 7828 5
+ 9356 1
= 9357 9303
all 9358
spec 23 7754 1127
spec 9359 7759 9360
spec 9355 9225 9361
subst 9287 9320 9290 9352 9362
subst 9287 9290 9250 9318 9363
refl 9283
law 9365
subst 9286 9282 9250 9364 9366
+ 8976 1
+ 7827 9353
= 9368 9369
+ 9264 5
+ 9371 1
= 9372 9265
all 9373
spec 23 7753 1127
spec 9374 8966 9375
spec 9370 9225 9376
subst 9248 9283 9251 9367 9377
subst 9248 9251 9231 9281 9378
refl 9244
law 9380
subst 9247 9243 9231 9379 9381
+ 9227 1
+ 7753 9368
= 9383 9384
+ 7827 5
+ 9386 1
= 9387 9236
all 9388
spec 23 7748 1127
spec 9389 8967 9390
spec 9385 9225 9391
subst 9230 9244 9232 9382 9392
subst 9230 9232 8970 9242 9393
+ 9224 928
+ 9227 1700
= 9396 9383
= 1700 1
+ 7750 7747
+ 1 7755
= 7957 9400
spec 15 7750 1127
spec 9401 7747 9402
+ 7750 927
+ 7755 941
= 9405 7957
* 1 539
= 543 9407
spec 66 444 1127
spec 9408 17 9409
refl 9404
law 9411
subst 9406 927 7747 9410 9412
+ 1 941
= 1700 9414
* 1 444
= 448 9416
spec 66 443 1127
spec 9417 117 9418
refl 928
law 9420
subst 9415 926 7750 9419 9421
subst 9398 9404 9399 9413 9422
subst 9398 9399 9225 9403 9423
refl 9395
law 9425
subst 9397 928 9225 9424 9426
+ 1 1700
= 1704 9428
= 1703 1
+ 7748 7753
+ 9431 8966
+ 7753 7827
+ 9433 1
+ 7753 8329
= 9434 9435
spec 9389 7753 9390
spec 9436 8966 9437
+ 9431 644
+ 9433 1353
= 9440 9434
= 1353 1
+ 7759 7754
spec 9331 7754 9332
+ 7759 643
+ 7828 642
= 9446 8709
spec 9417 132 9418
refl 9445
law 9449
subst 9447 643 7754 9448 9450
+ 1 642
= 1353 9452
spec 9408 318 9409
refl 644
law 9455
subst 9453 642 7759 9454 9456
subst 9442 9445 9443 9451 9457
subst 9442 9443 8966 9444 9458
refl 9439
law 9460
subst 9441 644 8966 9459 9461
+ 1 1353
= 1703 9463
= 1702 1
+ 7753 7748
+ 1 7827
= 8329 9467
spec 15 7753 1127
spec 9468 7748 9469
+ 7753 931
+ 7827 930
= 9472 8329
* 707 1
* 1 707
= 9474 9475
spec 66 539 1127
spec 9476 17 9477
refl 9471
law 9479
subst 9473 931 7748 9478 9480
+ 1 930
= 1702 9482
* 710 1
* 1 710
= 9484 9485
spec 66 707 1127
spec 9486 117 9487
refl 932
law 9489
subst 9483 930 7753 9488 9490
subst 9465 9471 9466 9481 9491
subst 9465 9466 9431 9470 9492
refl 933
law 9494
subst 9464 932 9431 9493 9495
subst 9430 9439 9432 9462 9496
subst 9430 9432 9224 9438 9497
refl 934
law 9499
subst 9429 933 9224 9498 9500
subst 9223 9395 9226 9427 9501
subst 9223 9226 8970 9394 9502
refl 9220
law 9504
subst 9222 934 8970 9503 9505
+ 1 1704
= 1705 9507
= 1701 1
+ 8963 9225
+ 8972 9228
= 9511 1
+ 7750 7761
+ 7747 9513
+ 7756 9514
+ 7755 7829
+ 7752 9516
+ 7761 9517
= 9518 1
+ 7756 9513
+ 7747 9520
+ 7761 9516
+ 7752 9522
= 9523 7864
spec 9073 7761 9074
refl 9521
law 9526
subst 9524 9520 8964 9525 9527
spec 9091 9513 9092
subst 9519 9521 8965 9528 9529
+ 7761 9225
+ 7756 9531
+ 7829 9228
+ 7761 9533
= 9534 8029
= 9533 1
+ 7761 7750
+ 7747 9537
+ 7829 7755
+ 7752 9539
= 9540 7864
spec 9131 7750 9132
refl 9538
law 9543
subst 9541 9537 9513 9542 9544
spec 9182 7750 9183
subst 9536 9538 9514 9545 9546
refl 9532
law 9548
subst 9535 9531 9514 9547 9549
spec 9191 9225 9197
subst 9512 9532 9515 9550 9551
subst 9512 9515 8965 9530 9552
+ 8963 928
+ 8972 1700
= 9555 9189
refl 9554
law 9557
subst 9556 928 9225 9424 9558
= 1701 9428
= 1349 1
+ 7761 7756
spec 9131 7756 9132
+ 7761 752
+ 7829 751
= 9565 9052
spec 9476 132 9477
refl 9564
law 9568
subst 9566 752 7756 9567 9569
+ 1 751
= 1349 9571
spec 9486 318 9487
refl 753
law 9574
subst 9572 751 7761 9573 9575
subst 9561 9564 9562 9570 9576
subst 9561 9562 8963 9563 9577
refl 929
law 9579
subst 9560 753 8963 9578 9580
subst 9509 9554 9510 9559 9581
subst 9509 9510 8965 9553 9582
refl 935
law 9584
subst 9508 929 8965 9583 9585
subst 8962 9220 8971 9506 9586
subst 8962 8971 7808 9219 9587
refl 8959
law 9589
subst 8961 935 7808 9588 9590
+ 1 1705
= 7610 9592
= 7609 1
+ 7750 7790
+ 7749 9595
+ 7747 9596
+ 7751 7751
+ 7751 9598
+ 7746 9599
+ 7746 9600
+ 7746 9601
+ 9597 9602
+ 7755 7817
+ 7810 9604
+ 7752 9605
+ 7756 7756
+ 7756 9607
+ 7751 9608
+ 7751 9609
+ 7751 9610
+ 9606 9611
= 9612 1
+ 7746 7795
+ 7746 9614
+ 7746 9615
+ 7747 9616
+ 7751 7822
+ 7751 9618
+ 7751 9619
+ 7752 9620
= 9621 1
+ 7747 9615
+ 7746 9623
+ 7752 9619
+ 7751 9625
= 9626 7845
= 9625 1
+ 7747 9614
+ 7746 9629
+ 7752 9618
+ 7751 9631
= 9632 7845
+ 7752 7845
+ 7751 7864
= 9634 9635
+ 5 8233
= 8919 9637
all 9638
spec 34 7747 1127
spec 9639 7746 9640
spec 9636 7795 9641
refl 9630
law 9643
subst 9633 9629 7797 9642 9644
spec 9636 9614 9641
subst 9628 9630 7798 9645 9646
refl 9624
law 9648
subst 9627 9623 7798 9647 9649
spec 9636 9615 9641
subst 9622 9624 7799 9650 9651
+ 9596 9602
+ 7747 9653
+ 9605 9611
+ 7752 9655
= 9656 7864
= 9655 1
+ 7746 7794
+ 7746 9659
+ 7746 9660
+ 7749 9661
+ 7751 7821
+ 7751 9663
+ 7751 9664
+ 7810 9665
= 9666 1
+ 7749 9660
+ 7746 9668
+ 7810 9664
+ 7751 9670
= 9671 7845
= 9670 1
+ 7749 9659
+ 7746 9674
+ 7810 9663
+ 7751 9676
= 9677 7845
+ 7810 7845
+ 7751 7904
= 9679 9680
spec 7912 7746 7913
spec 9681 7794 9682
refl 9675
law 9684
subst 9678 9674 9614 9683 9685
spec 9681 9659 9682
subst 9673 9675 9615 9686 9687
refl 9669
law 9689
subst 9672 9668 9615 9688 9690
spec 9681 9660 9682
subst 9667 9669 9616 9691 9692
+ 9595 9602
+ 7749 9694
+ 9604 9611
+ 7810 9696
= 9697 7904
= 9696 1
+ 7746 7793
+ 7746 9700
+ 7746 9701
+ 7750 9702
+ 7751 7820
+ 7751 9704
+ 7751 9705
+ 7755 9706
= 9707 1
+ 7750 9701
+ 7746 9709
+ 7755 9705
+ 7751 9711
= 9712 7845
= 9711 1
+ 7750 9700
+ 7746 9715
+ 7755 9704
+ 7751 9717
= 9718 7845
+ 7755 7845
+ 7751 7957
= 9720 9721
spec 7964 7746 7965
spec 9722 7793 9723
refl 9716
law 9725
subst 9719 9715 9659 9724 9726
spec 9722 9700 9723
subst 9714 9716 9660 9727 9728
refl 9710
law 9730
subst 9713 9709 9660 9729 9731
spec 9722 9701 9723
subst 9708 9710 9661 9732 9733
+ 7790 9602
+ 7750 9735
+ 7817 9611
+ 7755 9737
= 9738 7957
= 9737 1
+ 7751 7789
+ 7751 9741
+ 7751 9742
+ 7746 9743
+ 7746 9744
+ 7746 9745
+ 7752 9746
+ 7756 7816
+ 7756 9748
+ 7756 9749
+ 7751 9750
+ 7751 9751
+ 7751 9752
+ 7757 9753
= 9754 1
+ 7752 9745
+ 7746 9756
+ 7757 9752
+ 7751 9758
= 9759 7845
= 9758 1
+ 7752 9744
+ 7746 9762
+ 7757 9751
+ 7751 9764
= 9765 7845
= 9764 1
+ 7752 9743
+ 7746 9768
+ 7757 9750
+ 7751 9770
= 9771 7845
= 9770 1
+ 7752 9742
+ 7751 9774
+ 7757 9749
+ 7756 9776
= 9777 8025
= 9776 1
+ 7752 9741
+ 7751 9780
+ 7757 9748
+ 7756 9782
= 9783 8025
+ 7757 8025
+ 7756 8233
= 9785 9786
spec 8240 7751 8241
spec 9787 7789 9788
refl 9781
law 9790
subst 9784 9780 7791 9789 9791
spec 9787 9741 9788
subst 9779 9781 7792 9792 9793
refl 9775
law 9795
subst 9778 9774 7792 9794 9796
spec 9787 9742 9788
subst 9773 9775 7793 9797 9798
refl 9769
law 9800
subst 9772 9768 7793 9799 9801
+ 7757 7845
+ 7751 8233
= 9803 9804
spec 8240 7746 8241
spec 9805 9743 9806
subst 9767 9769 9700 9802 9807
refl 9763
law 9809
subst 9766 9762 9700 9808 9810
spec 9805 9744 9806
subst 9761 9763 9701 9811 9812
refl 9757
law 9814
subst 9760 9756 9701 9813 9815
spec 9805 9745 9806
subst 9755 9757 9702 9816 9817
+ 7789 9602
+ 7752 9819
+ 7816 9611
+ 7757 9821
= 9822 8233
= 9821 1
+ 7751 7788
+ 7751 9825
+ 7751 9826
+ 7746 9827
+ 7746 9828
+ 7746 9829
+ 7755 9830
+ 7756 7815
+ 7756 9832
+ 7756 9833
+ 7751 9834
+ 7751 9835
+ 7751 9836
+ 7760 9837
= 9838 1
+ 7755 9829
+ 7746 9840
+ 7760 9836
+ 7751 9842
= 9843 7845
= 9842 1
+ 7755 9828
+ 7746 9846
+ 7760 9835
+ 7751 9848
= 9849 7845
= 9848 1
+ 7755 9827
+ 7746 9852
+ 7760 9834
+ 7751 9854
= 9855 7845
= 9854 1
+ 7755 9826
+ 7751 9858
+ 7760 9833
+ 7756 9860
= 9861 8025
= 9860 1
+ 7755 9825
+ 7751 9864
+ 7760 9832
+ 7756 9866
= 9867 8025
+ 7760 8025
+ 7756 7961
= 9869 9870
spec 8339 7751 8340
spec 9871 7788 9872
refl 9865
law 9874
subst 9868 9864 9741 9873 9875
spec 9871 9825 9872
subst 9863 9865 9742 9876 9877
refl 9859
law 9879
subst 9862 9858 9742 9878 9880
spec 9871 9826 9872
subst 9857 9859 9743 9881 9882
refl 9853
law 9884
subst 9856 9852 9743 9883 9885
+ 7760 7845
+ 7751 7961
= 9887 9888
spec 8339 7746 8340
spec 9889 9827 9890
subst 9851 9853 9744 9886 9891
refl 9847
law 9893
subst 9850 9846 9744 9892 9894
spec 9889 9828 9890
subst 9845 9847 9745 9895 9896
refl 9841
law 9898
subst 9844 9840 9745 9897 9899
spec 9889 9829 9890
subst 9839 9841 9746 9900 9901
+ 7788 9602
+ 7755 9903
+ 7815 9611
+ 7760 9905
= 9906 7961
= 9905 1
+ 7751 7787
+ 7751 9909
+ 7751 9910
+ 7746 9911
+ 7746 9912
+ 7746 9913
+ 7757 9914
+ 7756 7814
+ 7756 9916
+ 7756 9917
+ 7751 9918
+ 7751 9919
+ 7751 9920
+ 7811 9921
= 9922 1
+ 7757 9913
+ 7746 9924
+ 7811 9920
+ 7751 9926
= 9927 7845
= 9926 1
+ 7757 9912
+ 7746 9930
+ 7811 9919
+ 7751 9932
= 9933 7845
= 9932 1
+ 7757 9911
+ 7746 9936
+ 7811 9918
+ 7751 9938
= 9939 7845
= 9938 1
+ 7757 9910
+ 7751 9942
+ 7811 9917
+ 7756 9944
= 9945 8025
= 9944 1
+ 7757 9909
+ 7751 9948
+ 7811 9916
+ 7756 9950
= 9951 8025
+ 7811 8025
+ 7756 8237
= 9953 9954
spec 8463 7751 8464
spec 9955 7787 9956
refl 9949
law 9958
subst 9952 9948 9825 9957 9959
spec 9955 9909 9956
subst 9947 9949 9826 9960 9961
refl 9943
law 9963
subst 9946 9942 9826 9962 9964
spec 9955 9910 9956
subst 9941 9943 9827 9965 9966
refl 9937
law 9968
subst 9940 9936 9827 9967 9969
+ 7811 7845
+ 7751 8237
= 9971 9972
spec 8463 7746 8464
spec 9973 9911 9974
subst 9935 9937 9828 9970 9975
refl 9931
law 9977
subst 9934 9930 9828 9976 9978
spec 9973 9912 9974
subst 9929 9931 9829 9979 9980
refl 9925
law 9982
subst 9928 9924 9829 9981 9983
spec 9973 9913 9974
subst 9923 9925 9830 9984 9985
+ 7787 9602
+ 7757 9987
+ 7814 9611
+ 7811 9989
= 9990 8237
= 9989 1
+ 7751 7760
+ 7751 9993
+ 7751 9994
+ 7746 9995
+ 7746 9996
+ 7746 9997
+ 7758 9998
+ 7756 7813
+ 7756 10000
+ 7756 10001
+ 7751 10002
+ 7751 10003
+ 7751 10004
+ 7812 10005
= 10006 1
+ 7758 9997
+ 7746 10008
+ 7812 10004
+ 7751 10010
= 10011 7845
= 10010 1
+ 7758 9996
+ 7746 10014
+ 7812 10003
+ 7751 10016
= 10017 7845
= 10016 1
+ 7758 9995
+ 7746 10020
+ 7812 10002
+ 7751 10022
= 10023 7845
= 10022 1
+ 7758 9994
+ 7751 10026
+ 7812 10001
+ 7756 10028
= 10029 8025
= 10028 1
+ 7758 9993
+ 7751 10032
+ 7812 10000
+ 7756 10034
= 10035 8025
+ 7812 8025
+ 7756 8589
= 10037 10038
spec 8597 7751 8598
spec 10039 7760 10040
refl 10033
law 10042
subst 10036 10032 9909 10041 10043
spec 10039 9993 10040
subst 10031 10033 9910 10044 10045
refl 10027
law 10047
subst 10030 10026 9910 10046 10048
spec 10039 9994 10040
subst 10025 10027 9911 10049 10050
refl 10021
law 10052
subst 10024 10020 9911 10051 10053
+ 7812 7845
+ 7751 8589
= 10055 10056
spec 8597 7746 8598
spec 10057 9995 10058
subst 10019 10021 9912 10054 10059
refl 10015
law 10061
subst 10018 10014 9912 10060 10062
spec 10057 9996 10058
subst 10013 10015 9913 10063 10064
refl 10009
law 10066
subst 10012 10008 9913 10065 10067
spec 10057 9997 10058
subst 10007 10009 9914 10068 10069
+ 7760 9602
+ 7758 10071
+ 7813 9611
+ 7812 10073
= 10074 8589
= 10073 1
+ 7760 9601
+ 7746 10077
+ 7813 9610
+ 7751 10079
= 10080 7845
= 10079 1
+ 7760 9600
+ 7746 10083
+ 7813 9609
+ 7751 10085
= 10086 7845
= 10085 1
+ 7760 9599
+ 7746 10089
+ 7813 9608
+ 7751 10091
= 10092 7845
= 10091 1
+ 7760 9598
+ 7751 10095
+ 7813 9607
+ 7756 10097
= 10098 8025
= 10097 1
+ 7760 7751
+ 7751 10101
+ 7813 7756
+ 7756 10103
= 10104 8025
+ 1 7813
= 8336 10106
spec 15 7760 1127
spec 10107 7751 10108
refl 10102
law 10110
subst 10105 10101 9993 10109 10111
+ 7813 8025
+ 7756 8336
= 10113 10114
spec 8718 7751 8719
spec 10115 7751 10116
subst 10100 10102 9994 10112 10117
refl 10096
law 10119
subst 10099 10095 9994 10118 10120
spec 10115 9598 10116
subst 10094 10096 9995 10121 10122
refl 10090
law 10124
subst 10093 10089 9995 10123 10125
+ 7813 7845
+ 7751 8336
= 10127 10128
spec 8718 7746 8719
spec 10129 9599 10130
subst 10088 10090 9996 10126 10131
refl 10084
law 10133
subst 10087 10083 9996 10132 10134
spec 10129 9600 10130
subst 10082 10084 9997 10135 10136
refl 10078
law 10138
subst 10081 10077 9997 10137 10139
spec 10129 9601 10130
subst 10076 10078 9998 10140 10141
refl 10072
law 10143
subst 10075 10071 9998 10142 10144
spec 8791 9602 8797
subst 9992 10072 9999 10145 10146
subst 9992 9999 9914 10070 10147
refl 9988
law 10149
subst 9991 9987 9914 10148 10150
spec 8806 9602 8812
subst 9908 9988 9915 10151 10152
subst 9908 9915 9830 9986 10153
refl 9904
law 10155
subst 9907 9903 9830 10154 10156
spec 8821 9602 8827
subst 9824 9904 9831 10157 10158
subst 9824 9831 9746 9902 10159
refl 9820
law 10161
subst 9823 9819 9746 10160 10162
spec 8836 9602 8842
subst 9740 9820 9747 10163 10164
subst 9740 9747 9702 9818 10165
refl 9736
law 10167
subst 9739 9735 9702 10166 10168
+ 9604 1
+ 7755 8834
= 10170 10171
spec 8890 7790 8891
spec 10172 9602 10173
subst 9699 9736 9703 10169 10174
subst 9699 9703 9661 9734 10175
refl 9695
law 10177
subst 9698 9694 9661 10176 10178
+ 9605 1
+ 7810 10170
= 10180 10181
spec 8905 9595 8906
spec 10182 9602 10183
subst 9658 9695 9662 10179 10184
subst 9658 9662 9616 9693 10185
refl 9654
law 10187
subst 9657 9653 9616 10186 10188
+ 9606 1
+ 7752 10180
= 10190 10191
spec 8921 9596 8922
spec 10192 9602 10193
subst 9613 9654 9617 10189 10194
subst 9613 9617 7799 9652 10195
+ 9597 7593
+ 9606 7608
= 10198 10190
= 7608 1
+ 9602 0
add0 9602
law 10202
+ 9602 7592
+ 9611 7607
+ 9611 1
= 10205 10206
= 7607 1
* 0 9225
spec 49 9225 1127
= 7607 48
refl 7592
law 10212
subst 10211 928 9225 9424 10213
subst 10208 10209 0 10210 10214
refl 10204
law 10216
subst 10207 7592 0 10215 10217
+ 1 7607
= 7608 10219
= 7606 1
+ 7746 7751
* 2630 10222
+ 7751 7756
* 2630 10224
= 10225 1
+ 7746 9598
+ 7746 10227
+ 10222 10228
+ 7751 9607
+ 7751 10230
+ 10224 10231
= 10232 1
+ 7751 10228
+ 7746 10234
+ 7756 10231
+ 7751 10236
= 10237 7845
= 10236 1
+ 7751 10227
+ 7746 10240
+ 7756 10230
+ 7751 10242
= 10243 7845
+ 7756 7845
+ 7751 8025
= 10245 10246
spec 8032 7746 8033
spec 10247 9598 10248
refl 10241
law 10250
subst 10244 10240 9600 10249 10251
spec 10247 10227 10248
subst 10239 10241 9601 10252 10253
refl 10235
law 10255
subst 10238 10234 9601 10254 10256
+ 10224 1
= 10258 10246
spec 8936 7751 8937
spec 10259 10228 10260
subst 10233 10235 9602 10257 10261
* 51 10222
* 2629 10222
+ 10263 10264
* 51 10224
* 2629 10224
+ 10266 10267
= 10268 1
+ 10222 10264
+ 10224 10267
= 10271 10258
= 10267 1
+ 10222 10222
+ 10224 10224
= 10275 1
+ 7751 10222
+ 7746 10277
+ 7756 10224
+ 7751 10279
= 10280 7845
spec 10247 7751 10248
refl 10278
law 10283
subst 10281 10277 10227 10282 10284
spec 10259 10222 10260
subst 10276 10278 10228 10285 10286
+ 10263 10263
+ 10266 10266
= 10289 1
+ 10222 10263
+ 10224 10266
= 10292 10258
= 10266 1
* 51 7746
* 51 7751
+ 10295 10296
* 51 7756
+ 10296 10298
= 10299 1
+ 7746 10296
+ 7751 10298
= 10302 7845
spec 56 7751 1127
refl 10301
law 10305
subst 10303 10296 7751 10304 10306
+ 1 10298
= 10299 10308
spec 56 7746 1127
refl 10297
law 10311
subst 10309 10295 7746 10310 10312
subst 10300 10301 10222 10307 10313
* 51 7845
+ 10296 55
= 10315 10316
spec 2098 7746 2099
spec 10317 7751 10318
subst 10294 10297 10222 10314 10319
refl 10291
law 10321
subst 10293 10263 10222 10320 10322
+ 1 10266
= 10289 10324
refl 10288
law 10326
subst 10325 10263 10222 10320 10327
subst 10290 10291 10274 10323 10328
spec 2657 10222 2664
subst 10273 10288 10274 10329 10330
subst 10273 10274 10228 10287 10331
refl 10270
law 10333
subst 10272 10264 10228 10332 10334
+ 1 10267
= 10268 10336
refl 10265
law 10338
subst 10337 10263 10222 10320 10339
subst 10269 10270 10229 10335 10340
spec 2676 10222 2677
subst 10226 10265 10229 10341 10342
subst 10226 10229 9602 10262 10343
* 2630 939
* 2630 1707
= 10346 2631
= 1707 1
+ 7751 7746
+ 1 7756
= 8025 10350
spec 15 7751 1127
spec 10351 7746 10352
+ 7751 938
+ 7756 937
= 10355 8025
spec 9417 17 9418
refl 10354
law 10358
subst 10356 938 7746 10357 10359
+ 1 937
= 1707 10361
spec 9408 117 9409
refl 939
law 10364
subst 10362 937 7751 10363 10365
subst 10348 10354 10349 10360 10366
subst 10348 10349 10222 10353 10367
refl 10345
law 10369
subst 10347 939 10222 10368 10370
* 1 1707
= 7606 10372
refl 7591
law 10374
subst 10373 274 2630 2731 10375
subst 10221 10345 10223 10371 10376
subst 10221 10223 9602 10344 10377
refl 7593
law 10379
subst 10220 7591 9602 10378 10380
subst 10200 10204 10201 10218 10381
subst 10200 10201 9602 10203 10382
refl 10197
law 10384
subst 10199 7593 9602 10383 10385
+ 1 7608
= 7609 10387
= 7605 1
+ 7752 7787
+ 7750 10390
+ 7755 7757
+ 7749 10392
+ 7747 10393
+ 10391 10394
+ 7757 7814
+ 7755 10396
+ 7760 7811
+ 7810 10398
+ 7752 10399
+ 10397 10400
= 10401 1
+ 7749 7790
+ 7747 10403
+ 7750 10404
+ 7810 7817
+ 7752 10406
+ 7755 10407
= 10408 1
+ 7750 10403
+ 7747 10410
+ 7755 10406
+ 7752 10412
= 10413 7864
+ 7755 7904
+ 7810 7957
= 10415 10416
spec 7964 7749 7965
spec 10417 7790 10418
refl 10411
law 10420
subst 10414 10410 9596 10419 10421
spec 7973 10403 7974
subst 10409 10411 9597 10422 10423
+ 10390 10394
+ 7750 10425
+ 10396 10400
+ 7755 10427
= 10428 7957
= 10427 1
+ 7749 7789
+ 7747 10431
+ 7752 10432
+ 7810 7816
+ 7752 10434
+ 7757 10435
= 10436 1
+ 7752 10431
+ 7747 10438
+ 7757 10434
+ 7752 10440
= 10441 7864
+ 7757 7904
+ 7810 8233
= 10443 10444
spec 8240 7749 8241
spec 10445 7789 10446
refl 10439
law 10448
subst 10442 10438 10403 10447 10449
spec 8263 10431 8264
subst 10437 10439 10404 10450 10451
+ 7787 10394
+ 7752 10453
+ 7814 10400
+ 7757 10455
= 10456 8233
= 10455 1
+ 7757 7760
+ 7755 10459
+ 7749 10460
+ 7747 10461
+ 7758 10462
+ 7811 7813
+ 7760 10464
+ 7810 10465
+ 7752 10466
+ 7812 10467
= 10468 1
+ 7758 10461
+ 7747 10470
+ 7812 10466
+ 7752 10472
= 10473 7864
= 10472 1
+ 7758 10460
+ 7749 10476
+ 7812 10465
+ 7810 10478
= 10479 7904
= 10478 1
+ 7758 10459
+ 7755 10482
+ 7812 10464
+ 7760 10484
= 10485 7961
+ 7812 8237
+ 7811 8589
= 10487 10488
spec 8597 7757 8598
spec 10489 7760 10490
refl 10483
law 10492
subst 10486 10482 7788 10491 10493
+ 7812 7961
+ 7760 8589
= 10495 10496
spec 8597 7755 8598
spec 10497 10459 10498
subst 10481 10483 7789 10494 10499
refl 10477
law 10501
subst 10480 10476 7789 10500 10502
+ 7812 7904
+ 7810 8589
= 10504 10505
spec 8597 7749 8598
spec 10506 10460 10507
subst 10475 10477 10431 10503 10508
refl 10471
law 10510
subst 10474 10470 10431 10509 10511
spec 8647 10461 8648
subst 10469 10471 10432 10512 10513
+ 7760 10394
+ 7758 10515
+ 7813 10400
+ 7812 10517
= 10518 8589
= 10517 1
+ 7760 10393
+ 7747 10521
+ 7813 10399
+ 7752 10523
= 10524 7864
= 10523 1
+ 7760 10392
+ 7749 10527
+ 7813 10398
+ 7810 10529
= 10530 7904
= 10529 1
+ 7760 7757
+ 7755 10533
+ 7813 7811
+ 7760 10535
= 10536 7961
spec 10107 7757 10108
refl 10534
law 10539
subst 10537 10533 10459 10538 10540
+ 7813 7961
+ 7760 8336
= 10542 10543
spec 8718 7755 8719
spec 10544 7757 10545
subst 10532 10534 10460 10541 10546
refl 10528
law 10548
subst 10531 10527 10460 10547 10549
+ 7813 7904
+ 7810 8336
= 10551 10552
spec 8718 7749 8719
spec 10553 10392 10554
subst 10526 10528 10461 10550 10555
refl 10522
law 10557
subst 10525 10521 10461 10556 10558
spec 8777 10393 8778
subst 10520 10522 10462 10559 10560
refl 10516
law 10562
subst 10519 10515 10462 10561 10563
spec 8791 10394 8797
subst 10458 10516 10463 10564 10565
subst 10458 10463 10432 10514 10566
refl 10454
law 10568
subst 10457 10453 10432 10567 10569
+ 10396 1
+ 7757 8789
= 10571 10572
spec 8840 7787 8841
spec 10573 10394 10574
subst 10430 10454 10433 10570 10575
subst 10430 10433 10404 10452 10576
refl 10426
law 10578
subst 10429 10425 10404 10577 10579
+ 10397 1
+ 7755 10571
= 10581 10582
spec 8890 10390 8891
spec 10583 10394 10584
subst 10402 10426 10405 10580 10585
subst 10402 10405 9597 10424 10586
+ 10391 7589
+ 10397 7604
= 10589 10581
= 7604 1
+ 444 707
* 10592 425
+ 539 710
* 10594 3020
= 10595 1
+ 7747 7755
+ 7749 7757
+ 10597 10598
+ 7752 7760
+ 7810 7811
+ 10600 10601
= 10602 1
+ 7755 10598
+ 7747 10604
+ 7760 10601
+ 7752 10606
= 10607 7864
+ 7760 7904
+ 7810 7961
= 10609 10610
spec 8339 7749 8340
spec 10611 7757 10612
refl 10605
law 10614
subst 10608 10604 10393 10613 10615
+ 10600 1
= 10617 8379
spec 8921 7755 8922
spec 10618 10598 10619
subst 10603 10605 10394 10616 10620
* 444 425
* 707 425
+ 10622 10623
* 539 3020
* 710 3020
+ 10625 10626
= 10627 1
+ 10597 10623
+ 10600 10626
= 10630 10617
= 10626 1
+ 942 735
+ 1397 755
= 10634 1
+ 7749 735
+ 7810 755
= 10637 7904
spec 9486 132 9487
refl 10636
law 10640
subst 10638 735 7757 10639 10641
+ 1 755
= 10634 10643
spec 9486 17 9487
refl 10633
law 10646
subst 10644 942 7749 10645 10647
subst 10635 10636 10598 10642 10648
* 710 118
+ 1397 9484
= 10650 10651
* 706 8
* 706 5
* 706 1
+ 10654 10655
= 10653 10656
all 10657
spec 74 707 1127
spec 10658 17 10659
spec 10652 132 10660
subst 10632 10633 10598 10649 10661
refl 10629
law 10663
subst 10631 10623 10598 10662 10664
+ 1 10626
= 10627 10666
= 10625 1
+ 927 647
+ 941 734
= 10670 1
+ 7747 647
+ 7752 734
= 10673 7864
spec 9408 132 9409
refl 10672
law 10676
subst 10674 647 7755 10675 10677
+ 1 734
= 10670 10679
refl 10669
law 10681
subst 10680 927 7747 9410 10682
subst 10671 10672 10597 10678 10683
* 539 118
+ 941 543
= 10685 10686
* 707 8
* 707 5
+ 10689 9474
= 10688 10690
all 10691
spec 74 444 1127
spec 10692 17 10693
spec 10687 132 10694
subst 10668 10669 10597 10684 10695
refl 10624
law 10697
subst 10667 10622 10597 10696 10698
subst 10628 10629 10599 10665 10699
* 10594 1
+ 543 9484
= 10701 10702
* 3751 1
+ 9474 59
= 10704 10705
all 10706
spec 80 444 1127
spec 10707 707 10708
spec 10703 425 10709
subst 10596 10624 10599 10700 10710
subst 10596 10599 10394 10621 10711
* 10592 138
* 10594 523
= 10714 10701
refl 10713
law 10716
subst 10715 138 425 3195 10717
* 1 523
= 7604 10719
+ 1 710
= 3776 10721
spec 15 707 1127
spec 10722 444 10723
refl 7589
law 10725
subst 10720 956 10592 10724 10726
subst 10591 10713 10593 10718 10727
subst 10591 10593 10394 10712 10728
refl 10588
law 10730
subst 10590 7589 10394 10729 10731
+ 1 7604
= 7605 10733
= 7603 1
+ 443 539
* 10736 3020
* 10592 3067
= 10738 1
+ 7750 7758
+ 10740 10600
+ 7755 7812
+ 7757 7813
+ 10742 10743
= 10744 1
+ 7758 10600
+ 7750 10746
+ 7812 10743
+ 7755 10748
= 10749 7957
+ 7812 8233
+ 7757 8589
= 10751 10752
spec 8597 7752 8598
spec 10753 7760 10754
refl 10747
law 10756
subst 10750 10746 10390 10755 10757
+ 10742 1
= 10759 8623
spec 8890 7758 8891
spec 10760 10600 10761
subst 10745 10747 10391 10758 10762
* 443 3020
+ 10764 10625
* 444 3067
* 707 3067
+ 10766 10767
= 10768 1
+ 10740 10625
+ 10742 10767
= 10771 10759
= 10767 1
+ 735 759
= 10774 1
+ 7757 759
= 10776 8233
spec 9476 318 9477
refl 10673
law 10779
subst 10777 734 7760 10778 10780
+ 1 759
= 10774 10782
spec 9476 117 9477
refl 10670
law 10785
subst 10783 941 7752 10784 10786
subst 10775 10673 10600 10781 10787
* 707 133
+ 735 9474
= 10789 10790
* 710 8
* 710 5
+ 10793 9484
= 10792 10794
all 10795
spec 74 539 1127
spec 10796 117 10797
spec 10791 318 10798
subst 10773 10670 10600 10788 10799
refl 10770
law 10801
subst 10772 10625 10600 10800 10802
+ 1 10767
= 10768 10804
= 10766 1
+ 926 646
+ 647 1363
= 10808 1
+ 7750 646
+ 7755 1363
= 10811 7957
spec 9417 318 9418
refl 10810
law 10814
subst 10812 646 7758 10813 10815
+ 1 1363
= 10808 10817
refl 10807
law 10819
subst 10818 926 7750 9419 10820
subst 10809 10810 10740 10816 10821
* 444 133
+ 647 448
= 10823 10824
* 539 8
+ 540 543
= 10826 10827
all 10828
spec 74 443 1127
spec 10829 117 10830
spec 10825 318 10831
subst 10806 10807 10740 10822 10832
refl 10765
law 10834
subst 10805 10764 10740 10833 10835
subst 10769 10770 10741 10803 10836
* 10592 1
+ 448 9474
= 10838 10839
+ 539 5
* 10841 1
+ 543 59
= 10842 10843
all 10844
spec 80 443 1127
spec 10845 539 10846
spec 10840 3020 10847
subst 10739 10765 10741 10837 10848
subst 10739 10741 10391 10763 10849
* 10736 523
* 10592 563
= 10852 10838
refl 10851
law 10854
subst 10853 523 3020 3044 10855
* 1 563
= 7603 10857
+ 1 707
= 3762 10859
spec 15 539 1127
spec 10860 443 10861
refl 7588
law 10863
subst 10858 958 10736 10862 10864
subst 10735 10851 10737 10856 10865
subst 10735 10737 10391 10850 10866
refl 7590
law 10868
subst 10734 7588 10391 10867 10869
subst 10389 10588 10395 10732 10870
subst 10389 10395 9597 10587 10871
refl 7594
law 10873
subst 10388 7590 9597 10872 10874
subst 9594 10197 9603 10386 10875
subst 9594 9603 7799 10196 10876
refl 7595
law 10878
subst 9593 7594 7799 10877 10879
subst 7786 8959 7809 9591 10880
subst 7786 7809 7784 8958 10881
subst 7785 7595 7784 10882 10879
+ 7751 7803
+ 7750 10884
+ 7750 10885
+ 7750 10886
+ 7748 10887
+ 7747 10888
+ 7747 10889
+ 7747 10890
+ 7746 10891
+ 7749 7792
+ 7746 10893
+ 7746 10894
+ 10892 10895
+ 7756 7833
+ 7755 10897
+ 7755 10898
+ 7755 10899
+ 7753 10900
+ 7752 10901
+ 7752 10902
+ 7752 10903
+ 7751 10904
+ 7810 7819
+ 7751 10906
+ 7751 10907
+ 10905 10908
= 10909 1
+ 10891 10895
+ 7746 10911
+ 10904 10908
+ 7751 10913
= 10914 7845
= 10913 1
+ 7746 7780
+ 7746 10917
+ 7747 10918
+ 7810 7885
+ 7753 10920
+ 7752 10921
+ 7752 10922
+ 7751 10923
+ 7751 10924
+ 7752 10925
= 10926 1
+ 7747 10917
+ 7746 10928
+ 7752 10924
+ 7751 10930
= 10931 7845
spec 9636 7780 9641
refl 10929
law 10934
subst 10932 10928 7782 10933 10935
spec 9636 10917 9641
subst 10927 10929 7783 10936 10937
+ 10890 10895
+ 7747 10939
+ 10903 10908
+ 7752 10941
= 10942 7864
= 10941 1
+ 7746 7779
+ 7746 10945
+ 7747 10946
+ 7751 10922
+ 7751 10948
+ 7752 10949
= 10950 1
+ 7747 10945
+ 7746 10952
+ 7752 10948
+ 7751 10954
= 10955 7845
spec 9636 7779 9641
refl 10953
law 10958
subst 10956 10952 10917 10957 10959
spec 9636 10945 9641
subst 10951 10953 10918 10960 10961
+ 10889 10895
+ 7747 10963
+ 10902 10908
+ 7752 10965
= 10966 7864
= 10965 1
+ 7746 7778
+ 7746 10969
+ 7747 10970
+ 7751 10921
+ 7751 10972
+ 7752 10973
= 10974 1
+ 7747 10969
+ 7746 10976
+ 7752 10972
+ 7751 10978
= 10979 7845
spec 9636 7778 9641
refl 10977
law 10982
subst 10980 10976 10945 10981 10983
spec 9636 10969 9641
subst 10975 10977 10946 10984 10985
+ 10888 10895
+ 7747 10987
+ 10901 10908
+ 7752 10989
= 10990 7864
= 10989 1
+ 7746 7777
+ 7746 10993
+ 7748 10994
+ 7751 10920
+ 7751 10996
+ 7753 10997
= 10998 1
+ 7748 10993
+ 7746 11000
+ 7753 10996
+ 7751 11002
= 11003 7845
+ 7753 7845
+ 7751 7902
= 11005 11006
spec 9239 7746 9240
spec 11007 7777 11008
refl 11001
law 11010
subst 11004 11000 10969 11009 11011
spec 11007 10993 11008
subst 10999 11001 10970 11012 11013
+ 10887 10895
+ 7748 11015
+ 10900 10908
+ 7753 11017
= 11018 7902
= 11017 1
+ 7749 7775
+ 7746 11021
+ 7746 11022
+ 7750 11023
+ 7810 7884
+ 7751 11025
+ 7751 11026
+ 7755 11027
= 11028 1
+ 7750 11022
+ 7746 11030
+ 7755 11026
+ 7751 11032
= 11033 7845
= 11032 1
+ 7750 11021
+ 7746 11036
+ 7755 11025
+ 7751 11038
= 11039 7845
spec 10417 7775 10418
refl 11037
law 11042
subst 11040 11036 7777 11041 11043
spec 9722 11021 9723
subst 11035 11037 10993 11044 11045
refl 11031
law 11047
subst 11034 11030 10993 11046 11048
spec 9722 11022 9723
subst 11029 11031 10994 11049 11050
+ 10886 10895
+ 7750 11052
+ 10899 10908
+ 7755 11054
= 11055 7957
= 11054 1
+ 7749 7774
+ 7746 11058
+ 7746 11059
+ 7750 11060
+ 7810 7883
+ 7751 11062
+ 7751 11063
+ 7755 11064
= 11065 1
+ 7750 11059
+ 7746 11067
+ 7755 11063
+ 7751 11069
= 11070 7845
= 11069 1
+ 7750 11058
+ 7746 11073
+ 7755 11062
+ 7751 11075
= 11076 7845
spec 10417 7774 10418
refl 11074
law 11079
subst 11077 11073 11021 11078 11080
spec 9722 11058 9723
subst 11072 11074 11022 11081 11082
refl 11068
law 11084
subst 11071 11067 11022 11083 11085
spec 9722 11059 9723
subst 11066 11068 11023 11086 11087
+ 10885 10895
+ 7750 11089
+ 10898 10908
+ 7755 11091
= 11092 7957
= 11091 1
+ 7749 7773
+ 7746 11095
+ 7746 11096
+ 7750 11097
+ 7810 7882
+ 7751 11099
+ 7751 11100
+ 7755 11101
= 11102 1
+ 7750 11096
+ 7746 11104
+ 7755 11100
+ 7751 11106
= 11107 7845
= 11106 1
+ 7750 11095
+ 7746 11110
+ 7755 11099
+ 7751 11112
= 11113 7845
spec 10417 7773 10418
refl 11111
law 11116
subst 11114 11110 11058 11115 11117
spec 9722 11095 9723
subst 11109 11111 11059 11118 11119
refl 11105
law 11121
subst 11108 11104 11059 11120 11122
spec 9722 11096 9723
subst 11103 11105 11060 11123 11124
+ 10884 10895
+ 7750 11126
+ 10897 10908
+ 7755 11128
= 11129 7957
= 11128 1
+ 7749 7772
+ 7746 11132
+ 7746 11133
+ 7751 11134
+ 7810 7881
+ 7751 11136
+ 7751 11137
+ 7756 11138
= 11139 1
+ 7751 11133
+ 7746 11141
+ 7756 11137
+ 7751 11143
= 11144 7845
= 11143 1
+ 7751 11132
+ 7746 11147
+ 7756 11136
+ 7751 11149
= 11150 7845
+ 7756 7904
+ 7810 8025
= 11152 11153
spec 8032 7749 8033
spec 11154 7772 11155
refl 11148
law 11157
subst 11151 11147 11095 11156 11158
spec 10247 11132 10248
subst 11146 11148 11096 11159 11160
refl 11142
law 11162
subst 11145 11141 11096 11161 11163
spec 10247 11133 10248
subst 11140 11142 11097 11164 11165
+ 7803 10895
+ 7751 11167
+ 7833 10908
+ 7756 11169
= 11170 8025
= 11169 1
+ 7752 7768
+ 7751 11173
+ 7751 11174
+ 7749 11175
+ 7746 11176
+ 7746 11177
+ 7753 11178
+ 7757 7877
+ 7756 11180
+ 7756 11181
+ 7810 11182
+ 7751 11183
+ 7751 11184
+ 7827 11185
= 11186 1
+ 7753 11177
+ 7746 11188
+ 7827 11184
+ 7751 11190
= 11191 7845
= 11190 1
+ 7753 11176
+ 7746 11194
+ 7827 11183
+ 7751 11196
= 11197 7845
= 11196 1
+ 7753 11175
+ 7749 11200
+ 7827 11182
+ 7810 11202
= 11203 7904
= 11202 1
+ 7753 11174
+ 7751 11206
+ 7827 11181
+ 7756 11208
= 11209 8025
= 11208 1
+ 7753 11173
+ 7751 11212
+ 7827 11180
+ 7756 11214
= 11215 8025
+ 7827 8233
+ 7757 8329
= 11217 11218
spec 9269 7752 9270
spec 11219 7768 11220
refl 11213
law 11222
subst 11216 11212 7770 11221 11223
+ 7827 8025
+ 7756 8329
= 11225 11226
spec 9269 7751 9270
spec 11227 11173 11228
subst 11211 11213 7771 11224 11229
refl 11207
law 11231
subst 11210 11206 7771 11230 11232
spec 11227 11174 11228
subst 11205 11207 7772 11233 11234
refl 11201
law 11236
subst 11204 11200 7772 11235 11237
+ 7827 7904
+ 7810 8329
= 11239 11240
spec 9269 7749 9270
spec 11241 11175 11242
subst 11199 11201 11132 11238 11243
refl 11195
law 11245
subst 11198 11194 11132 11244 11246
+ 7827 7845
+ 7751 8329
= 11248 11249
spec 9269 7746 9270
spec 11250 11176 11251
subst 11193 11195 11133 11247 11252
refl 11189
law 11254
subst 11192 11188 11133 11253 11255
spec 11250 11177 11251
subst 11187 11189 11134 11256 11257
+ 7802 10895
+ 7753 11259
+ 7832 10908
+ 7827 11261
= 11262 8329
= 11261 1
+ 7752 7767
+ 7751 11265
+ 7751 11266
+ 7749 11267
+ 7746 11268
+ 7746 11269
+ 7754 11270
+ 7757 7876
+ 7756 11272
+ 7756 11273
+ 7810 11274
+ 7751 11275
+ 7751 11276
+ 7759 11277
= 11278 1
+ 7754 11269
+ 7746 11280
+ 7759 11276
+ 7751 11282
= 11283 7845
= 11282 1
+ 7754 11268
+ 7746 11286
+ 7759 11275
+ 7751 11288
= 11289 7845
= 11288 1
+ 7754 11267
+ 7749 11292
+ 7759 11274
+ 7810 11294
= 11295 7904
= 11294 1
+ 7754 11266
+ 7751 11298
+ 7759 11273
+ 7756 11300
= 11301 8025
= 11300 1
+ 7754 11265
+ 7751 11304
+ 7759 11272
+ 7756 11306
= 11307 8025
+ 7759 8233
+ 7757 8331
= 11309 11310
spec 9306 7752 9307
spec 11311 7767 11312
refl 11305
law 11314
subst 11308 11304 11173 11313 11315
+ 7759 8025
+ 7756 8331
= 11317 11318
spec 9306 7751 9307
spec 11319 11265 11320
subst 11303 11305 11174 11316 11321
refl 11299
law 11323
subst 11302 11298 11174 11322 11324
spec 11319 11266 11320
subst 11297 11299 11175 11325 11326
refl 11293
law 11328
subst 11296 11292 11175 11327 11329
+ 7759 7904
+ 7810 8331
= 11331 11332
spec 9306 7749 9307
spec 11333 11267 11334
subst 11291 11293 11176 11330 11335
refl 11287
law 11337
subst 11290 11286 11176 11336 11338
+ 7759 7845
+ 7751 8331
= 11340 11341
spec 9306 7746 9307
spec 11342 11268 11343
subst 11285 11287 11177 11339 11344
refl 11281
law 11346
subst 11284 11280 11177 11345 11347
spec 11342 11269 11343
subst 11279 11281 11178 11348 11349
+ 7801 10895
+ 7754 11351
+ 7831 10908
+ 7759 11353
= 11354 8331
= 11353 1
+ 7755 7765
+ 7752 11357
+ 7751 11358
+ 7751 11359
+ 7749 11360
+ 7746 11361
+ 7746 11362
+ 7756 11363
+ 7760 7874
+ 7757 11365
+ 7756 11366
+ 7756 11367
+ 7810 11368
+ 7751 11369
+ 7751 11370
+ 7761 11371
= 11372 1
+ 7756 11362
+ 7746 11374
+ 7761 11370
+ 7751 11376
= 11377 7845
= 11376 1
+ 7756 11361
+ 7746 11380
+ 7761 11369
+ 7751 11382
= 11383 7845
= 11382 1
+ 7756 11360
+ 7749 11386
+ 7761 11368
+ 7810 11388
= 11389 7904
= 11388 1
+ 7756 11359
+ 7751 11392
+ 7761 11367
+ 7756 11394
= 11395 8025
= 11394 1
+ 7756 11358
+ 7751 11398
+ 7761 11366
+ 7756 11400
= 11401 8025
= 11400 1
+ 7756 11357
+ 7752 11404
+ 7761 11365
+ 7757 11406
= 11407 8233
+ 7761 7961
+ 7760 8029
= 11409 11410
spec 9055 7755 9056
spec 11411 7765 11412
refl 11405
law 11414
subst 11408 11404 7767 11413 11415
+ 7761 8233
+ 7757 8029
= 11417 11418
spec 9055 7752 9056
spec 11419 11357 11420
subst 11403 11405 11265 11416 11421
refl 11399
law 11423
subst 11402 11398 11265 11422 11424
+ 7761 8025
+ 7756 8029
= 11426 11427
spec 9055 7751 9056
spec 11428 11358 11429
subst 11397 11399 11266 11425 11430
refl 11393
law 11432
subst 11396 11392 11266 11431 11433
spec 11428 11359 11429
subst 11391 11393 11267 11434 11435
refl 11387
law 11437
subst 11390 11386 11267 11436 11438
+ 7761 7904
+ 7810 8029
= 11440 11441
spec 9055 7749 9056
spec 11442 11360 11443
subst 11385 11387 11268 11439 11444
refl 11381
law 11446
subst 11384 11380 11268 11445 11447
+ 7761 7845
+ 7751 8029
= 11449 11450
spec 9055 7746 9056
spec 11451 11361 11452
subst 11379 11381 11269 11448 11453
refl 11375
law 11455
subst 11378 11374 11269 11454 11456
spec 11451 11362 11452
subst 11373 11375 11270 11457 11458
+ 7800 10895
+ 7756 11460
+ 7830 10908
+ 7761 11462
= 11463 8029
= 11462 1
+ 7758 7762
+ 7757 11466
+ 7755 11467
+ 7752 11468
+ 7751 11469
+ 7751 11470
+ 7749 11471
+ 7746 11472
+ 7746 11473
+ 7759 11474
+ 7812 7871
+ 7811 11476
+ 7760 11477
+ 7757 11478
+ 7756 11479
+ 7756 11480
+ 7810 11481
+ 7751 11482
+ 7751 11483
+ 7828 11484
= 11485 1
+ 7759 11473
+ 7746 11487
+ 7828 11483
+ 7751 11489
= 11490 7845
= 11489 1
+ 7759 11472
+ 7746 11493
+ 7828 11482
+ 7751 11495
= 11496 7845
= 11495 1
+ 7759 11471
+ 7749 11499
+ 7828 11481
+ 7810 11501
= 11502 7904
= 11501 1
+ 7759 11470
+ 7751 11505
+ 7828 11480
+ 7756 11507
= 11508 8025
= 11507 1
+ 7759 11469
+ 7751 11511
+ 7828 11479
+ 7756 11513
= 11514 8025
= 11513 1
+ 7759 11468
+ 7752 11517
+ 7828 11478
+ 7757 11519
= 11520 8233
= 11519 1
+ 7759 11467
+ 7755 11523
+ 7828 11477
+ 7760 11525
= 11526 7961
= 11525 1
+ 7759 11466
+ 7757 11529
+ 7828 11476
+ 7811 11531
= 11532 8237
+ 7828 8589
+ 7812 8709
= 11534 11535
spec 9345 7758 9346
spec 11536 7762 11537
refl 11530
law 11539
subst 11533 11529 7764 11538 11540
+ 7828 8237
+ 7811 8709
= 11542 11543
spec 9345 7757 9346
spec 11544 11466 11545
subst 11528 11530 7765 11541 11546
refl 11524
law 11548
subst 11527 11523 7765 11547 11549
+ 7828 7961
+ 7760 8709
= 11551 11552
spec 9345 7755 9346
spec 11553 11467 11554
subst 11522 11524 11357 11550 11555
refl 11518
law 11557
subst 11521 11517 11357 11556 11558
+ 7828 8233
+ 7757 8709
= 11560 11561
spec 9345 7752 9346
spec 11562 11468 11563
subst 11516 11518 11358 11559 11564
refl 11512
law 11566
subst 11515 11511 11358 11565 11567
+ 7828 8025
+ 7756 8709
= 11569 11570
spec 9345 7751 9346
spec 11571 11469 11572
subst 11510 11512 11359 11568 11573
refl 11506
law 11575
subst 11509 11505 11359 11574 11576
spec 11571 11470 11572
subst 11504 11506 11360 11577 11578
refl 11500
law 11580
subst 11503 11499 11360 11579 11581
+ 7828 7904
+ 7810 8709
= 11583 11584
spec 9345 7749 9346
spec 11585 11471 11586
subst 11498 11500 11361 11582 11587
refl 11494
law 11589
subst 11497 11493 11361 11588 11590
+ 7828 7845
+ 7751 8709
= 11592 11593
spec 9345 7746 9346
spec 11594 11472 11595
subst 11492 11494 11362 11591 11596
refl 11488
law 11598
subst 11491 11487 11362 11597 11599
spec 11594 11473 11595
subst 11486 11488 11363 11600 11601
+ 7761 10895
+ 7759 11603
+ 7829 10908
+ 7828 11605
= 11606 8709
= 11605 1
+ 7761 10894
+ 7746 11609
+ 7829 10907
+ 7751 11611
= 11612 7845
= 11611 1
+ 7761 10893
+ 7746 11615
+ 7829 10906
+ 7751 11617
= 11618 7845
= 11617 1
+ 7761 7792
+ 7749 11621
+ 7829 7819
+ 7810 11623
= 11624 7904
= 11623 1
+ 7761 7791
+ 7751 11627
+ 7829 7818
+ 7756 11629
= 11630 8025
= 11629 1
+ 7761 7790
+ 7751 11633
+ 7829 7817
+ 7756 11635
= 11636 8025
= 11635 1
+ 7761 7789
+ 7752 11639
+ 7829 7816
+ 7757 11641
= 11642 8233
= 11641 1
+ 7761 7788
+ 7755 11645
+ 7829 7815
+ 7760 11647
= 11648 7961
= 11647 1
+ 7761 7787
+ 7757 11651
+ 7829 7814
+ 7811 11653
= 11654 8237
= 11653 1
+ 7761 7760
+ 7758 11657
+ 7829 7813
+ 7812 11659
= 11660 8589
spec 9131 7760 9132
refl 11658
law 11663
subst 11661 11657 7762 11662 11664
+ 7829 8589
+ 7812 9052
= 11666 11667
spec 9145 7758 9146
spec 11668 7760 11669
subst 11656 11658 11466 11665 11670
refl 11652
law 11672
subst 11655 11651 11466 11671 11673
+ 7829 8237
+ 7811 9052
= 11675 11676
spec 9145 7757 9146
spec 11677 7787 11678
subst 11650 11652 11467 11674 11679
refl 11646
law 11681
subst 11649 11645 11467 11680 11682
+ 7829 7961
+ 7760 9052
= 11684 11685
spec 9145 7755 9146
spec 11686 7788 11687
subst 11644 11646 11468 11683 11688
refl 11640
law 11690
subst 11643 11639 11468 11689 11691
+ 7829 8233
+ 7757 9052
= 11693 11694
spec 9145 7752 9146
spec 11695 7789 11696
subst 11638 11640 11469 11692 11697
refl 11634
law 11699
subst 11637 11633 11469 11698 11700
+ 7829 8025
+ 7756 9052
= 11702 11703
spec 9145 7751 9146
spec 11704 7790 11705
subst 11632 11634 11470 11701 11706
refl 11628
law 11708
subst 11631 11627 11470 11707 11709
spec 11704 7791 11705
subst 11626 11628 11471 11710 11711
refl 11622
law 11713
subst 11625 11621 11471 11712 11714
+ 7829 7904
+ 7810 9052
= 11716 11717
spec 9145 7749 9146
spec 11718 7792 11719
subst 11620 11622 11472 11715 11720
refl 11616
law 11722
subst 11619 11615 11472 11721 11723
+ 7829 7845
+ 7751 9052
= 11725 11726
spec 9145 7746 9146
spec 11727 10893 11728
subst 11614 11616 11473 11724 11729
refl 11610
law 11731
subst 11613 11609 11473 11730 11732
spec 11727 10894 11728
subst 11608 11610 11474 11733 11734
refl 11604
law 11736
subst 11607 11603 11474 11735 11737
+ 7830 1
+ 7828 9052
= 11739 11740
+ 9340 5
+ 11742 1
= 11743 9341
all 11744
spec 23 7759 1127
spec 11745 7761 11746
spec 11741 10895 11747
subst 11465 11604 11475 11738 11748
subst 11465 11475 11363 11602 11749
refl 11461
law 11751
subst 11464 11460 11363 11750 11752
+ 7831 1
+ 7761 11739
= 11754 11755
spec 9195 7800 9196
spec 11756 10895 11757
subst 11356 11461 11364 11753 11758
subst 11356 11364 11270 11459 11759
refl 11352
law 11761
subst 11355 11351 11270 11760 11762
+ 7832 1
+ 7759 11754
= 11764 11765
spec 9359 7801 9360
spec 11766 10895 11767
subst 11264 11352 11271 11763 11768
subst 11264 11271 11178 11350 11769
refl 11260
law 11771
subst 11263 11259 11178 11770 11772
+ 7833 1
+ 7827 11764
= 11774 11775
spec 9374 7802 9375
spec 11776 10895 11777
subst 11172 11260 11179 11773 11778
subst 11172 11179 11134 11258 11779
refl 11168
law 11781
subst 11171 11167 11134 11780 11782
+ 10897 1
+ 7756 11774
= 11784 11785
spec 8855 7803 8856
spec 11786 10895 11787
subst 11131 11168 11135 11783 11788
subst 11131 11135 11097 11166 11789
refl 11127
law 11791
subst 11130 11126 11097 11790 11792
+ 10898 1
+ 7755 11784
= 11794 11795
spec 8890 10884 8891
spec 11796 10895 11797
subst 11094 11127 11098 11793 11798
subst 11094 11098 11060 11125 11799
refl 11090
law 11801
subst 11093 11089 11060 11800 11802
+ 10899 1
+ 7755 11794
= 11804 11805
spec 8890 10885 8891
spec 11806 10895 11807
subst 11057 11090 11061 11803 11808
subst 11057 11061 11023 11088 11809
refl 11053
law 11811
subst 11056 11052 11023 11810 11812
+ 10900 1
+ 7755 11804
= 11814 11815
spec 8890 10886 8891
spec 11816 10895 11817
subst 11020 11053 11024 11813 11818
subst 11020 11024 10994 11051 11819
refl 11016
law 11821
subst 11019 11015 10994 11820 11822
+ 10901 1
+ 7753 11814
= 11824 11825
spec 9389 10887 9390
spec 11826 10895 11827
subst 10992 11016 10995 11823 11828
subst 10992 10995 10970 11014 11829
refl 10988
law 11831
subst 10991 10987 10970 11830 11832
+ 10902 1
+ 7752 11824
= 11834 11835
spec 8921 10888 8922
spec 11836 10895 11837
subst 10968 10988 10971 11833 11838
subst 10968 10971 10946 10986 11839
refl 10964
law 11841
subst 10967 10963 10946 11840 11842
+ 10903 1
+ 7752 11834
= 11844 11845
spec 8921 10889 8922
spec 11846 10895 11847
subst 10944 10964 10947 11843 11848
subst 10944 10947 10918 10962 11849
refl 10940
law 11851
subst 10943 10939 10918 11850 11852
+ 10904 1
+ 7752 11844
= 11854 11855
spec 8921 10890 8922
spec 11856 10895 11857
subst 10916 10940 10919 11853 11858
subst 10916 10919 7783 10938 11859
refl 10912
law 11861
subst 10915 10911 7783 11860 11862
+ 10905 1
+ 7751 11854
= 11864 11865
spec 8936 10891 8937
spec 11866 10895 11867
subst 10910 10912 7784 11863 11868
+ 10892 946
+ 10905 5137
= 11871 11864
= 5137 1
+ 7751 10459
+ 7746 11874
+ 7755 7758
+ 7752 11876
+ 7751 11877
+ 7749 11878
+ 7746 11879
+ 11875 11880
+ 7756 10464
+ 7751 11882
+ 7760 7812
+ 7757 11884
+ 7756 11885
+ 7810 11886
+ 7751 11887
+ 11883 11888
= 11889 1
+ 11874 11880
+ 7746 11891
+ 11882 11888
+ 7751 11893
= 11894 7845
= 11893 1
+ 7749 7791
+ 7746 11897
+ 7751 11898
+ 7810 7818
+ 7751 11900
+ 7756 11901
= 11902 1
+ 7751 11897
+ 7746 11904
+ 7756 11900
+ 7751 11906
= 11907 7845
spec 11154 7791 11155
refl 11905
law 11910
subst 11908 11904 10893 11909 11911
spec 10247 11897 10248
subst 11903 11905 10894 11912 11913
+ 10459 11880
+ 7751 11915
+ 10464 11888
+ 7756 11917
= 11918 8025
= 11917 1
+ 7755 7787
+ 7752 11921
+ 7751 11922
+ 7749 11923
+ 7746 11924
+ 7757 11925
+ 7760 7814
+ 7757 11927
+ 7756 11928
+ 7810 11929
+ 7751 11930
+ 7811 11931
= 11932 1
+ 7757 11924
+ 7746 11934
+ 7811 11930
+ 7751 11936
= 11937 7845
= 11936 1
+ 7757 11923
+ 7749 11940
+ 7811 11929
+ 7810 11942
= 11943 7904
= 11942 1
+ 7757 11922
+ 7751 11946
+ 7811 11928
+ 7756 11948
= 11949 8025
= 11948 1
+ 7757 11921
+ 7752 11952
+ 7811 11927
+ 7757 11954
= 11955 8233
+ 7811 7961
+ 7760 8237
= 11957 11958
spec 8463 7755 8464
spec 11959 7787 11960
refl 11953
law 11962
subst 11956 11952 7789 11961 11963
+ 7811 8233
+ 7757 8237
= 11965 11966
spec 8463 7752 8464
spec 11967 11921 11968
subst 11951 11953 7790 11964 11969
refl 11947
law 11971
subst 11950 11946 7790 11970 11972
spec 9955 11922 9956
subst 11945 11947 7791 11973 11974
refl 11941
law 11976
subst 11944 11940 7791 11975 11977
+ 7811 7904
+ 7810 8237
= 11979 11980
spec 8463 7749 8464
spec 11981 11923 11982
subst 11939 11941 11897 11978 11983
refl 11935
law 11985
subst 11938 11934 11897 11984 11986
spec 9973 11924 9974
subst 11933 11935 11898 11987 11988
+ 7760 11880
+ 7757 11990
+ 7813 11888
+ 7811 11992
= 11993 8237
= 11992 1
+ 7760 11879
+ 7746 11996
+ 7813 11887
+ 7751 11998
= 11999 7845
= 11998 1
+ 7760 11878
+ 7749 12002
+ 7813 11886
+ 7810 12004
= 12005 7904
= 12004 1
+ 7760 11877
+ 7751 12008
+ 7813 11885
+ 7756 12010
= 12011 8025
= 12010 1
+ 7760 11876
+ 7752 12014
+ 7813 11884
+ 7757 12016
= 12017 8233
= 12016 1
+ 7760 7758
+ 7755 12020
+ 7813 7812
+ 7760 12022
= 12023 7961
spec 10107 7758 10108
refl 12021
law 12026
subst 12024 12020 7787 12025 12027
spec 10544 7758 10545
subst 12019 12021 11921 12028 12029
refl 12015
law 12031
subst 12018 12014 11921 12030 12032
+ 7813 8233
+ 7757 8336
= 12034 12035
spec 8718 7752 8719
spec 12036 11876 12037
subst 12013 12015 11922 12033 12038
refl 12009
law 12040
subst 12012 12008 11922 12039 12041
spec 10115 11877 10116
subst 12007 12009 11923 12042 12043
refl 12003
law 12045
subst 12006 12002 11923 12044 12046
spec 10553 11878 10554
subst 12001 12003 11924 12047 12048
refl 11997
law 12050
subst 12000 11996 11924 12049 12051
spec 10129 11879 10130
subst 11995 11997 11925 12052 12053
refl 11991
law 12055
subst 11994 11990 11925 12054 12056
+ 10464 1
+ 7811 8336
= 12058 12059
spec 8810 7760 8811
spec 12060 11880 12061
subst 11920 11991 11926 12057 12062
subst 11920 11926 11898 11989 12063
refl 11916
law 12065
subst 11919 11915 11898 12064 12066
+ 11882 1
+ 7756 12058
= 12068 12069
spec 8855 10459 8856
spec 12070 11880 12071
subst 11896 11916 11899 12067 12072
subst 11896 11899 10894 11914 12073
refl 11892
law 12075
subst 11895 11891 10894 12074 12076
+ 11883 1
+ 7751 12068
= 12078 12079
spec 8936 11874 8937
spec 12080 11880 12081
subst 11890 11892 10895 12077 12082
+ 11875 945
+ 11883 5136
= 12085 12078
= 5136 1
+ 7749 11877
+ 12088 10222
+ 7810 11885
+ 12090 10224
= 12091 1
+ 7746 11878
+ 7749 12093
spec 9681 11878 9682
+ 11877 10222
+ 7749 12096
+ 11885 10224
+ 7810 12098
= 12099 7904
= 12098 1
+ 7751 11876
+ 7746 12102
+ 7752 12103
+ 7756 11884
+ 7751 12105
+ 7757 12106
= 12107 1
+ 7752 12102
+ 7746 12109
+ 7757 12105
+ 7751 12111
= 12112 7845
spec 9787 11876 9788
refl 12110
law 12115
subst 12113 12109 11878 12114 12116
spec 9805 12102 9806
subst 12108 12110 12093 12117 12118
+ 11876 10222
+ 7752 12120
+ 11884 10224
+ 7757 12122
= 12123 8233
= 12122 1
+ 7751 7758
+ 7746 12126
+ 7755 12127
+ 7756 7812
+ 7751 12129
+ 7760 12130
= 12131 1
+ 7755 12126
+ 7746 12133
+ 7760 12129
+ 7751 12135
= 12136 7845
spec 9871 7758 9872
refl 12134
law 12139
subst 12137 12133 12102 12138 12140
spec 9889 12126 9890
subst 12132 12134 12103 12141 12142
+ 7758 10222
+ 7755 12144
+ 7812 10224
+ 7760 12146
= 12147 7961
= 12146 1
+ 7758 7751
+ 7746 12150
+ 7812 7756
+ 7751 12152
= 12153 7845
+ 1 7812
= 8589 12155
spec 15 7758 1127
spec 12156 7751 12157
refl 12151
law 12159
subst 12154 12150 12126 12158 12160
spec 10057 7751 10058
subst 12149 12151 12127 12161 12162
refl 12145
law 12164
subst 12148 12144 12127 12163 12165
+ 11884 1
= 12167 10496
spec 8825 7758 8826
spec 12168 10222 12169
subst 12125 12145 12128 12166 12170
subst 12125 12128 12103 12143 12171
refl 12121
law 12173
subst 12124 12120 12103 12172 12174
+ 11885 1
+ 7757 12167
= 12176 12177
spec 8840 11876 8841
spec 12178 10222 12179
subst 12101 12121 12104 12175 12180
subst 12101 12104 12093 12119 12181
refl 12097
law 12183
subst 12100 12096 12093 12182 12184
+ 12090 1
+ 7810 12176
= 12186 12187
spec 8905 11877 8906
spec 12188 10222 12189
subst 12092 12097 12094 12185 12190
subst 12092 12094 11880 12095 12191
+ 12088 939
+ 12090 1707
= 12194 12186
refl 12193
law 12196
subst 12195 939 10222 10368 12197
+ 1 1707
= 5136 12199
= 5135 1
+ 7749 7752
+ 12202 11876
+ 7810 7757
+ 12204 1
= 12205 10444
spec 8905 7752 8906
spec 12206 11876 12207
+ 12202 648
+ 12204 1364
= 12210 12205
= 1364 1
+ 7758 7755
spec 12156 7755 12157
+ 7758 647
+ 7812 734
= 12216 8589
refl 12215
law 12218
subst 12217 647 7755 10675 12219
= 1364 10679
refl 648
law 12222
subst 12221 646 7758 10813 12223
subst 12212 12215 12213 12220 12224
subst 12212 12213 11876 12214 12225
refl 12209
law 12227
subst 12211 648 11876 12226 12228
+ 1 1364
= 5135 12230
= 5134 1
+ 7752 7749
+ 1 7757
= 8233 12234
spec 15 7752 1127
spec 12235 7749 12236
+ 7752 942
+ 7757 1397
= 12239 8233
refl 12238
law 12241
subst 12240 942 7749 10645 12242
+ 1 1397
= 5134 12244
refl 943
law 12246
subst 12245 941 7752 10784 12247
subst 12232 12238 12233 12243 12248
subst 12232 12233 12202 12237 12249
refl 944
law 12251
subst 12231 943 12202 12250 12252
subst 12201 12209 12203 12229 12253
subst 12201 12203 12088 12208 12254
refl 945
law 12256
subst 12200 944 12088 12255 12257
subst 12087 12193 12089 12198 12258
subst 12087 12089 11880 12192 12259
refl 12084
law 12261
subst 12086 945 11880 12260 12262
+ 1 5136
= 5137 12264
= 1708 1
+ 10459 10222
+ 10464 10224
= 12268 1
+ 7746 9993
+ 7757 12270
+ 7751 10000
+ 7811 12272
= 12273 1
+ 7757 9993
+ 7746 12275
+ 7811 10000
+ 7751 12277
= 12278 7845
spec 9955 7760 9956
refl 12276
law 12281
subst 12279 12275 11874 12280 12282
spec 9973 9993 9974
subst 12274 12276 11875 12283 12284
+ 7760 10222
+ 7757 12286
+ 7813 10224
+ 7811 12288
= 12289 8237
= 12288 1
+ 7746 10101
+ 7751 10103
= 12293 7845
refl 12292
law 12295
subst 12294 10101 9993 10109 12296
spec 10129 7751 10130
subst 12291 12292 12270 12297 12298
refl 12287
law 12300
subst 12290 12286 12270 12299 12301
spec 12060 10222 12061
subst 12269 12287 12271 12302 12303
subst 12269 12271 11875 12285 12304
+ 10459 939
+ 10464 1707
= 12307 12058
refl 12306
law 12309
subst 12308 939 10222 10368 12310
= 1708 12199
= 1358 1
+ 7760 735
+ 7813 755
= 12315 8336
refl 12314
law 12317
subst 12316 735 7757 10639 12318
= 1358 10643
refl 736
law 12321
subst 12320 734 7760 10778 12322
subst 12313 12314 10533 12319 12323
subst 12313 10533 10459 10538 12324
refl 940
law 12326
subst 12312 736 10459 12325 12327
subst 12266 12306 12267 12311 12328
subst 12266 12267 11875 12305 12329
refl 946
law 12331
subst 12265 940 11875 12330 12332
subst 11873 12084 11881 12263 12333
subst 11873 11881 10895 12083 12334
refl 11870
law 12336
subst 11872 946 10895 12335 12337
+ 1 5137
= 7602 12339
= 7601 1
+ 7748 10884
+ 7746 12342
+ 7750 7750
+ 7750 12344
+ 7747 12345
+ 7747 12346
+ 7747 12347
+ 12343 12348
+ 7753 10897
+ 7751 12350
+ 7755 7755
+ 7755 12352
+ 7752 12353
+ 7752 12354
+ 7752 12355
+ 12351 12356
= 12357 1
+ 12342 12348
+ 7746 12359
+ 12350 12356
+ 7751 12361
= 12362 7845
= 12361 1
+ 7747 10887
+ 7747 12365
+ 7747 12366
+ 7748 12367
+ 7752 10900
+ 7752 12369
+ 7752 12370
+ 7753 12371
= 12372 1
+ 7748 12366
+ 7747 12374
+ 7753 12370
+ 7752 12376
= 12377 7864
= 12376 1
+ 7748 12365
+ 7747 12380
+ 7753 12369
+ 7752 12382
= 12383 7864
spec 9235 10887 9241
refl 12381
law 12386
subst 12384 12380 10889 12385 12387
spec 9235 12365 9241
subst 12379 12381 10890 12388 12389
refl 12375
law 12391
subst 12378 12374 10890 12390 12392
spec 9235 12366 9241
subst 12373 12375 10891 12393 12394
+ 10884 12348
+ 7748 12396
+ 10897 12356
+ 7753 12398
= 12399 7902
= 12398 1
+ 7750 7805
+ 7747 12402
+ 7747 12403
+ 7747 12404
+ 7751 12405
+ 7755 7835
+ 7752 12407
+ 7752 12408
+ 7752 12409
+ 7756 12410
= 12411 1
+ 7751 12404
+ 7747 12413
+ 7756 12409
+ 7752 12415
= 12416 7864
= 12415 1
+ 7751 12403
+ 7747 12419
+ 7756 12408
+ 7752 12421
= 12422 7864
= 12421 1
+ 7751 12402
+ 7747 12425
+ 7756 12407
+ 7752 12427
= 12428 7864
= 12427 1
+ 7751 7805
+ 7750 12431
+ 7756 7835
+ 7755 12433
= 12434 7957
= 12433 1
+ 7751 7804
+ 7750 12437
+ 7756 7834
+ 7755 12439
= 12440 7957
spec 8027 7803 8034
refl 12438
law 12443
subst 12441 12437 10885 12442 12444
spec 8027 7804 8034
subst 12436 12438 10886 12445 12446
refl 12432
law 12448
subst 12435 12431 10886 12447 12449
spec 8027 7805 8034
subst 12430 12432 10887 12450 12451
refl 12426
law 12453
subst 12429 12425 10887 12452 12454
spec 8055 12402 8056
subst 12424 12426 12365 12455 12456
refl 12420
law 12458
subst 12423 12419 12365 12457 12459
spec 8055 12403 8056
subst 12418 12420 12366 12460 12461
refl 12414
law 12463
subst 12417 12413 12366 12462 12464
spec 8055 12404 8056
subst 12412 12414 12367 12465 12466
+ 7803 12348
+ 7751 12468
+ 7833 12356
+ 7756 12470
= 12471 8025
= 12470 1
+ 7750 7802
+ 7750 12474
+ 7750 12475
+ 7747 12476
+ 7747 12477
+ 7747 12478
+ 7753 12479
+ 7755 7832
+ 7755 12481
+ 7755 12482
+ 7752 12483
+ 7752 12484
+ 7752 12485
+ 7827 12486
= 12487 1
+ 7753 12478
+ 7747 12489
+ 7827 12485
+ 7752 12491
= 12492 7864
= 12491 1
+ 7753 12477
+ 7747 12495
+ 7827 12484
+ 7752 12497
= 12498 7864
= 12497 1
+ 7753 12476
+ 7747 12501
+ 7827 12483
+ 7752 12503
= 12504 7864
= 12503 1
+ 7753 12475
+ 7750 12507
+ 7827 12482
+ 7755 12509
= 12510 7957
= 12509 1
+ 7753 12474
+ 7750 12513
+ 7827 12481
+ 7755 12515
= 12516 7957
spec 9263 7802 9271
refl 12514
law 12519
subst 12517 12513 7804 12518 12520
spec 9263 12474 9271
subst 12512 12514 7805 12521 12522
refl 12508
law 12524
subst 12511 12507 7805 12523 12525
spec 9263 12475 9271
subst 12506 12508 12402 12526 12527
refl 12502
law 12529
subst 12505 12501 12402 12528 12530
spec 9278 12476 9279
subst 12500 12502 12403 12531 12532
refl 12496
law 12534
subst 12499 12495 12403 12533 12535
spec 9278 12477 9279
subst 12494 12496 12404 12536 12537
refl 12490
law 12539
subst 12493 12489 12404 12538 12540
spec 9278 12478 9279
subst 12488 12490 12405 12541 12542
+ 7802 12348
+ 7753 12544
+ 7832 12356
+ 7827 12546
= 12547 8329
= 12546 1
+ 7750 7801
+ 7750 12550
+ 7750 12551
+ 7747 12552
+ 7747 12553
+ 7747 12554
+ 7754 12555
+ 7755 7831
+ 7755 12557
+ 7755 12558
+ 7752 12559
+ 7752 12560
+ 7752 12561
+ 7759 12562
= 12563 1
+ 7754 12554
+ 7747 12565
+ 7759 12561
+ 7752 12567
= 12568 7864
= 12567 1
+ 7754 12553
+ 7747 12571
+ 7759 12560
+ 7752 12573
= 12574 7864
= 12573 1
+ 7754 12552
+ 7747 12577
+ 7759 12559
+ 7752 12579
= 12580 7864
= 12579 1
+ 7754 12551
+ 7750 12583
+ 7759 12558
+ 7755 12585
= 12586 7957
= 12585 1
+ 7754 12550
+ 7750 12589
+ 7759 12557
+ 7755 12591
= 12592 7957
spec 9302 7801 9308
refl 12590
law 12595
subst 12593 12589 12474 12594 12596
spec 9302 12550 9308
subst 12588 12590 12475 12597 12598
refl 12584
law 12600
subst 12587 12583 12475 12599 12601
spec 9302 12551 9308
subst 12582 12584 12476 12602 12603
refl 12578
law 12605
subst 12581 12577 12476 12604 12606
spec 9315 12552 9316
subst 12576 12578 12477 12607 12608
refl 12572
law 12610
subst 12575 12571 12477 12609 12611
spec 9315 12553 9316
subst 12570 12572 12478 12612 12613
refl 12566
law 12615
subst 12569 12565 12478 12614 12616
spec 9315 12554 9316
subst 12564 12566 12479 12617 12618
+ 7801 12348
+ 7754 12620
+ 7831 12356
+ 7759 12622
= 12623 8331
= 12622 1
+ 7750 7800
+ 7750 12626
+ 7750 12627
+ 7747 12628
+ 7747 12629
+ 7747 12630
+ 7756 12631
+ 7755 7830
+ 7755 12633
+ 7755 12634
+ 7752 12635
+ 7752 12636
+ 7752 12637
+ 7761 12638
= 12639 1
+ 7756 12630
+ 7747 12641
+ 7761 12637
+ 7752 12643
= 12644 7864
= 12643 1
+ 7756 12629
+ 7747 12647
+ 7761 12636
+ 7752 12649
= 12650 7864
= 12649 1
+ 7756 12628
+ 7747 12653
+ 7761 12635
+ 7752 12655
= 12656 7864
= 12655 1
+ 7756 12627
+ 7750 12659
+ 7761 12634
+ 7755 12661
= 12662 7957
= 12661 1
+ 7756 12626
+ 7750 12665
+ 7761 12633
+ 7755 12667
= 12668 7957
spec 9073 7800 9074
refl 12666
law 12671
subst 12669 12665 12550 12670 12672
spec 9073 12626 9074
subst 12664 12666 12551 12673 12674
refl 12660
law 12676
subst 12663 12659 12551 12675 12677
spec 9073 12627 9074
subst 12658 12660 12552 12678 12679
refl 12654
law 12681
subst 12657 12653 12552 12680 12682
spec 9091 12628 9092
subst 12652 12654 12553 12683 12684
refl 12648
law 12686
subst 12651 12647 12553 12685 12687
spec 9091 12629 9092
subst 12646 12648 12554 12688 12689
refl 12642
law 12691
subst 12645 12641 12554 12690 12692
spec 9091 12630 9092
subst 12640 12642 12555 12693 12694
+ 7800 12348
+ 7756 12696
+ 7830 12356
+ 7761 12698
= 12699 8029
= 12698 1
+ 7750 9513
+ 7750 12702
+ 7747 12703
+ 7747 12704
+ 7747 12705
+ 7759 12706
+ 7755 9516
+ 7755 12708
+ 7752 12709
+ 7752 12710
+ 7752 12711
+ 7828 12712
= 12713 1
+ 7759 12705
+ 7747 12715
+ 7828 12711
+ 7752 12717
= 12718 7864
= 12717 1
+ 7759 12704
+ 7747 12721
+ 7828 12710
+ 7752 12723
= 12724 7864
= 12723 1
+ 7759 12703
+ 7747 12727
+ 7828 12709
+ 7752 12729
= 12730 7864
= 12729 1
+ 7759 12702
+ 7750 12733
+ 7828 12708
+ 7755 12735
= 12736 7957
= 12735 1
+ 7759 9513
+ 7750 12739
+ 7828 9516
+ 7755 12741
= 12742 7957
+ 7828 7957
+ 7755 8709
= 12744 12745
spec 9345 7750 9346
spec 12746 7761 12747
refl 12740
law 12749
subst 12743 12739 12626 12748 12750
spec 12746 9513 12747
subst 12738 12740 12627 12751 12752
refl 12734
law 12754
subst 12737 12733 12627 12753 12755
spec 12746 12702 12747
subst 12732 12734 12628 12756 12757
refl 12728
law 12759
subst 12731 12727 12628 12758 12760
spec 9339 12703 9347
subst 12726 12728 12629 12761 12762
refl 12722
law 12764
subst 12725 12721 12629 12763 12765
spec 9339 12704 9347
subst 12720 12722 12630 12766 12767
refl 12716
law 12769
subst 12719 12715 12630 12768 12770
spec 9339 12705 9347
subst 12714 12716 12631 12771 12772
+ 7761 12348
+ 7759 12774
+ 7829 12356
+ 7828 12776
= 12777 8709
= 12776 1
+ 7761 12347
+ 7747 12780
+ 7829 12355
+ 7752 12782
= 12783 7864
= 12782 1
+ 7761 12346
+ 7747 12786
+ 7829 12354
+ 7752 12788
= 12789 7864
= 12788 1
+ 7761 12345
+ 7747 12792
+ 7829 12353
+ 7752 12794
= 12795 7864
= 12794 1
+ 7761 12344
+ 7750 12798
+ 7829 12352
+ 7755 12800
= 12801 7957
= 12800 1
+ 7750 9537
+ 7755 9539
= 12805 7957
refl 12804
law 12807
subst 12806 9537 9513 9542 12808
spec 9164 7750 9165
subst 12803 12804 12702 12809 12810
refl 12799
law 12812
subst 12802 12798 12702 12811 12813
spec 9164 12344 9165
subst 12797 12799 12703 12814 12815
refl 12793
law 12817
subst 12796 12792 12703 12816 12818
spec 9182 12345 9183
subst 12791 12793 12704 12819 12820
refl 12787
law 12822
subst 12790 12786 12704 12821 12823
spec 9182 12346 9183
subst 12785 12787 12705 12824 12825
refl 12781
law 12827
subst 12784 12780 12705 12826 12828
spec 9182 12347 9183
subst 12779 12781 12706 12829 12830
refl 12775
law 12832
subst 12778 12774 12706 12831 12833
spec 11741 12348 11747
subst 12701 12775 12707 12834 12835
subst 12701 12707 12631 12773 12836
refl 12697
law 12838
subst 12700 12696 12631 12837 12839
spec 11756 12348 11757
subst 12625 12697 12632 12840 12841
subst 12625 12632 12555 12695 12842
refl 12621
law 12844
subst 12624 12620 12555 12843 12845
spec 11766 12348 11767
subst 12549 12621 12556 12846 12847
subst 12549 12556 12479 12619 12848
refl 12545
law 12850
subst 12548 12544 12479 12849 12851
spec 11776 12348 11777
subst 12473 12545 12480 12852 12853
subst 12473 12480 12405 12543 12854
refl 12469
law 12856
subst 12472 12468 12405 12855 12857
spec 11786 12348 11787
subst 12401 12469 12406 12858 12859
subst 12401 12406 12367 12467 12860
refl 12397
law 12862
subst 12400 12396 12367 12861 12863
+ 12350 1
+ 7753 11784
= 12865 12866
spec 9389 10884 9390
spec 12867 12348 12868
subst 12364 12397 12368 12864 12869
subst 12364 12368 10891 12395 12870
refl 12360
law 12872
subst 12363 12359 10891 12871 12873
+ 12351 1
+ 7751 12865
= 12875 12876
spec 8936 12342 8937
spec 12877 12348 12878
subst 12358 12360 10892 12874 12879
+ 12343 7585
+ 12351 7600
= 12882 12875
= 7600 1
+ 0 12348
spec 3 12348 1127
+ 0 7584
+ 0 7599
= 12888 2
= 7599 1
* 2630 9225
* 2630 9228
= 12892 1
+ 7747 12344
+ 7747 12894
+ 9225 12895
+ 7752 12352
+ 7752 12897
+ 9228 12898
= 12899 1
+ 7750 12895
+ 7747 12901
+ 7755 12898
+ 7752 12903
= 12904 7864
= 12903 1
+ 7750 12894
+ 7747 12907
+ 7755 12897
+ 7752 12909
= 12910 7864
spec 7973 12344 7974
refl 12908
law 12913
subst 12911 12907 12346 12912 12914
spec 7973 12894 7974
subst 12906 12908 12347 12915 12916
refl 12902
law 12918
subst 12905 12901 12347 12917 12919
+ 9228 1
= 12921 7972
spec 8921 7750 8922
spec 12922 12895 12923
subst 12900 12902 12348 12920 12924
* 51 9225
* 2629 9225
+ 12926 12927
* 51 9228
* 2629 9228
+ 12929 12930
= 12931 1
+ 9225 12927
+ 9228 12930
= 12934 12921
= 12930 1
+ 9225 9225
+ 9228 9228
= 12938 1
+ 7750 9225
+ 7747 12940
+ 7755 9228
+ 7752 12942
= 12943 7864
spec 7973 7750 7974
refl 12941
law 12946
subst 12944 12940 12894 12945 12947
spec 12922 9225 12923
subst 12939 12941 12895 12948 12949
+ 12926 12926
+ 12929 12929
= 12952 1
+ 9225 12926
+ 9228 12929
= 12955 12921
= 12929 1
* 51 7747
* 51 7750
+ 12958 12959
* 51 7752
* 51 7755
+ 12961 12962
= 12963 1
+ 7747 12959
+ 7752 12962
= 12966 7864
spec 56 7750 1127
refl 12965
law 12969
subst 12967 12959 7750 12968 12970
+ 1 12962
= 12963 12972
spec 56 7747 1127
refl 12960
law 12975
subst 12973 12958 7747 12974 12976
subst 12964 12965 9225 12971 12977
* 51 7864
+ 12961 55
= 12979 12980
spec 2098 7747 2099
spec 12981 7750 12982
subst 12957 12960 9225 12978 12983
refl 12954
law 12985
subst 12956 12926 9225 12984 12986
+ 1 12929
= 12952 12988
refl 12951
law 12990
subst 12989 12926 9225 12984 12991
subst 12953 12954 12937 12987 12992
spec 2657 9225 2664
subst 12936 12951 12937 12993 12994
subst 12936 12937 12895 12950 12995
refl 12933
law 12997
subst 12935 12927 12895 12996 12998
+ 1 12930
= 12931 13000
refl 12928
law 13002
subst 13001 12926 9225 12984 13003
subst 12932 12933 12896 12999 13004
spec 2676 9225 2677
subst 12893 12928 12896 13005 13006
subst 12893 12896 12348 12925 13007
* 2630 928
* 2630 1700
= 13010 2631
refl 13009
law 13012
subst 13011 928 9225 9424 13013
* 1 1700
= 7599 13015
refl 7584
law 13017
subst 13016 274 2630 2731 13018
subst 12890 13009 12891 13014 13019
subst 12890 12891 12348 13008 13020
refl 12887
law 13022
subst 12889 7584 12348 13021 13023
+ 1 7599
= 7600 13025
= 7598 1
* 0 10222
spec 49 10222 1127
= 7598 48
refl 7583
law 13031
subst 13030 939 10222 10368 13032
subst 13027 13028 0 13029 13033
refl 7585
law 13035
subst 13026 7583 0 13034 13036
subst 12884 12887 12885 13024 13037
subst 12884 12885 12348 12886 13038
refl 12881
law 13040
subst 12883 7585 12348 13039 13041
+ 1 7600
= 7601 13043
= 7597 1
+ 7753 7800
+ 7751 13046
+ 7754 7756
+ 7748 13048
+ 7746 13049
+ 13047 13050
+ 7827 7830
+ 7756 13052
+ 13053 13047
= 13054 1
+ 7748 7803
+ 7746 13056
+ 7751 13057
+ 7753 7833
+ 7751 13059
+ 7756 13060
= 13061 1
+ 7751 13056
+ 7746 13063
+ 7756 13059
+ 7751 13065
= 13066 7845
spec 8046 7803 8047
refl 13064
law 13069
subst 13067 13063 12342 13068 13070
spec 10247 13056 10248
subst 13062 13064 12343 13071 13072
+ 13046 13050
+ 7751 13074
+ 13052 13047
+ 7756 13076
= 13077 8025
= 13076 1
+ 7748 7802
+ 7746 13080
+ 7753 13081
+ 7753 7832
+ 7751 13083
+ 7827 13084
= 13085 1
+ 7753 13080
+ 7746 13087
+ 7827 13083
+ 7751 13089
= 13090 7845
+ 7827 7902
= 13092 9435
spec 9269 7748 9270
spec 13093 7802 13094
refl 13088
law 13096
subst 13091 13087 13056 13095 13097
spec 11250 13080 11251
subst 13086 13088 13057 13098 13099
+ 7800 13050
+ 7753 13101
+ 7830 13047
+ 7827 13103
= 13104 8329
= 13103 1
+ 7754 8963
+ 7748 13107
+ 7746 13108
+ 7759 13109
+ 7759 8972
+ 7753 13111
+ 7751 13112
+ 7828 13113
= 13114 1
+ 7759 13108
+ 7746 13116
+ 7828 13112
+ 7751 13118
= 13119 7845
= 13118 1
+ 7759 13107
+ 7748 13122
+ 7828 13111
+ 7753 13124
= 13125 7902
= 13124 1
+ 7759 8963
+ 7754 13128
+ 7828 8972
+ 7759 13130
= 13131 8331
+ 7828 8029
+ 7761 8709
= 13133 13134
spec 9345 7756 9346
spec 13135 7761 13136
refl 13129
law 13138
subst 13132 13128 7801 13137 13139
+ 7828 8331
= 13141 9354
spec 9345 7754 9346
spec 13142 8963 13143
subst 13127 13129 7802 13140 13144
refl 13123
law 13146
subst 13126 13122 7802 13145 13147
+ 7828 7902
+ 7753 8709
= 13149 13150
spec 9345 7748 9346
spec 13151 13107 13152
subst 13121 13123 13080 13148 13153
refl 13117
law 13155
subst 13120 13116 13080 13154 13156
spec 11594 13108 11595
subst 13115 13117 13081 13157 13158
+ 7761 13050
+ 7759 13160
+ 7829 13047
+ 7828 13162
= 13163 8709
= 13162 1
+ 7761 13049
+ 7746 13166
+ 7829 13046
+ 7751 13168
= 13169 7845
= 13168 1
+ 7761 13048
+ 7748 13172
+ 7829 7800
+ 7753 13174
= 13175 7902
= 13174 1
+ 7754 9562
+ 7829 7761
+ 7759 13179
= 13180 8331
refl 13178
law 13182
subst 13181 9562 8963 9563 13183
spec 9139 7756 9147
subst 13177 13178 13107 13184 13185
refl 13173
law 13187
subst 13176 13172 13107 13186 13188
spec 9173 13048 9174
subst 13171 13173 13108 13189 13190
refl 13167
law 13192
subst 13170 13166 13108 13191 13193
spec 11727 13049 11728
subst 13165 13167 13109 13194 13195
refl 13161
law 13197
subst 13164 13160 13109 13196 13198
spec 11741 13050 11747
subst 13106 13161 13110 13199 13200
subst 13106 13110 13081 13159 13201
refl 13102
law 13203
subst 13105 13101 13081 13202 13204
+ 13052 1
+ 7827 11739
= 13206 13207
spec 9374 7800 9375
spec 13208 13050 13209
subst 13079 13102 13082 13205 13210
subst 13079 13082 13057 13100 13211
refl 13075
law 13213
subst 13078 13074 13057 13212 13214
+ 13053 1
+ 7756 13206
= 13216 13217
spec 8855 13046 8856
spec 13218 13050 13219
subst 13055 13075 13058 13215 13220
subst 13055 13058 12343 13073 13221
+ 13047 7581
+ 13053 7580
= 13224 13216
= 7580 1
* 10736 425
* 10592 3020
= 13228 1
+ 7746 7754
+ 7748 7756
+ 13230 13231
+ 7751 7759
+ 7753 7761
+ 13233 13234
= 13235 1
+ 7754 13231
+ 7746 13237
+ 7759 13234
+ 7751 13239
= 13240 7845
+ 7759 7902
+ 7753 8331
= 13242 13243
spec 9306 7748 9307
spec 13244 7756 13245
refl 13238
law 13247
subst 13241 13237 13049 13246 13248
+ 13233 1
= 13250 11341
spec 8936 7754 8937
spec 13251 13231 13252
subst 13236 13238 13050 13249 13253
* 443 425
* 539 425
+ 13255 13256
* 444 3020
* 707 3020
+ 13258 13259
= 13260 1
+ 13230 13256
+ 13233 13259
= 13263 13250
= 13259 1
+ 931 752
+ 930 751
= 13267 1
+ 7748 752
+ 7753 751
= 13270 7902
refl 13269
law 13272
subst 13271 752 7756 9567 13273
= 13267 9571
refl 13266
law 13276
subst 13275 931 7748 9478 13277
subst 13268 13269 13231 13274 13278
* 707 118
+ 930 9474
= 13280 13281
spec 10796 17 10797
spec 13282 132 13283
subst 13265 13266 13231 13279 13284
refl 13262
law 13286
subst 13264 13256 13231 13285 13287
+ 1 13259
= 13260 13289
= 13258 1
+ 938 643
+ 937 642
= 13293 1
+ 7746 643
+ 7751 642
= 13296 7845
refl 13295
law 13298
subst 13297 643 7754 9448 13299
= 13293 9452
refl 13292
law 13302
subst 13301 938 7746 10357 13303
subst 13294 13295 13230 13300 13304
* 444 118
+ 937 448
= 13306 13307
spec 10829 17 10830
spec 13308 132 13309
subst 13291 13292 13230 13305 13310
refl 13257
law 13312
subst 13290 13255 13230 13311 13313
subst 13261 13262 13232 13288 13314
spec 10840 425 10847
subst 13229 13257 13232 13315 13316
subst 13229 13232 13050 13254 13317
* 10736 138
* 10592 523
= 13320 10838
refl 13319
law 13322
subst 13321 138 425 3195 13323
= 7580 10719
refl 7581
law 13326
subst 13325 958 10736 10862 13327
subst 13226 13319 13227 13324 13328
subst 13226 13227 13050 13318 13329
refl 13223
law 13331
subst 13225 7581 13050 13330 13332
+ 1 7580
= 7597 13334
= 7557 1
* 10594 3067
= 13337 1
+ 7756 7828
+ 7827 7829
+ 13339 13340
= 13341 1
+ 7828 13340
+ 7756 13343
= 13344 8025
+ 7828 8329
+ 7827 8709
= 13346 13347
spec 9345 7753 9346
spec 13348 7761 13349
refl 13240
law 13351
subst 13345 13239 13046 13350 13352
+ 13339 1
= 13354 11570
spec 8855 7759 8856
spec 13355 13234 13356
subst 13342 13240 13047 13353 13357
* 539 3067
* 710 3067
+ 13359 13360
= 13361 1
+ 13339 13360
= 13363 13354
= 13360 1
+ 739 732
= 13366 1
+ 7827 732
= 13368 8329
refl 13270
law 13370
subst 13369 751 7761 9573 13371
+ 1 732
= 13366 13373
refl 13267
law 13375
subst 13374 930 7753 9488 13376
subst 13367 13270 13234 13372 13377
* 710 133
+ 739 9484
= 13379 13380
spec 10658 117 10659
spec 13381 318 13382
subst 13365 13267 13234 13378 13383
refl 13263
law 13385
subst 13364 13259 13234 13384 13386
+ 1 13360
= 13361 13388
= 13359 1
+ 752 742
= 13391 1
+ 7756 742
= 13393 8025
refl 13296
law 13395
subst 13394 642 7759 9454 13396
+ 1 742
= 13391 13398
refl 13293
law 13400
subst 13399 937 7751 10363 13401
subst 13392 13296 13233 13397 13402
* 539 133
+ 752 543
= 13404 13405
spec 10692 117 10693
spec 13406 318 13407
subst 13390 13293 13233 13403 13408
refl 13260
law 13410
subst 13389 13258 13233 13409 13411
subst 13362 13263 13235 13387 13412
spec 10703 3020 10709
subst 13338 13260 13235 13413 13414
subst 13338 13235 13047 13358 13415
* 10594 563
= 13417 10701
refl 13320
law 13419
subst 13418 523 3020 3044 13420
= 7557 10857
refl 7580
law 13423
subst 13422 956 10592 10724 13424
subst 13336 13320 13228 13421 13425
subst 13336 13228 13047 13416 13426
refl 7582
law 13428
subst 13335 7580 13047 13427 13429
subst 13045 13223 13051 13333 13430
subst 13045 13051 12343 13222 13431
refl 7586
law 13433
subst 13044 7582 12343 13432 13434
subst 12341 12881 12349 13042 13435
subst 12341 12349 10892 12880 13436
refl 7587
law 13438
subst 12340 7586 10892 13437 13439
subst 7745 11870 10896 12338 13440
subst 7745 10896 7784 11869 13441
subst 7745 7784 7595 10883 13442
mp 7596 7744 13443
+ 583 0
+ 13445 286
+ 583 288
= 13446 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
+ 7570 13445
+ 13455 288
= 7563 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
+ 688 0
+ 7625 13464
+ 13465 288
= 7618 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
+ 13464 286
= 13474 912
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 7634
imp 13473 13482
+ 7666 117
+ 13484 288
= 7659 13485
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 919 7675
imp 13492 13493
all 13494
+ 59 0
= 7698 896
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
= 7698 904
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 919 13510
imp 13503 13511
all 13512
all 13513
imp 919 911
imp 903 13515
all 13516
all 13517
all 13518
spec 513 274 1127
spec 13519 7586 13520
spec 13514 7594 13521
spec 13495 13496 13522
spec 13483 59 13523
+ 7561 286
+ 7569 0
+ 13526 288
= 13525 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
+ 7558 286
+ 7566 583
+ 13536 288
= 13535 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
+ 7613 286
+ 7621 688
+ 13546 288
= 13545 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
+ 7616 286
+ 7624 17
+ 13556 288
= 13555 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
+ 688 17
+ 7625 13565
+ 13566 288
= 7618 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13564 13574
imp 13554 13575
+ 7654 286
+ 7662 117
+ 13578 288
= 13577 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
+ 7657 286
+ 7665 17
+ 13588 288
= 13587 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
+ 7666 377
+ 13597 288
= 7659 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13596 13605
imp 13586 13606
all 13607
+ 7693 286
+ 7701 117
+ 13610 288
= 13609 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
+ 7696 286
= 13619 904
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
+ 7701 132
+ 13627 377
+ 13628 288
= 7698 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13626 13636
imp 13618 13637
all 13638
all 13639
+ 7722 286
* 1548 708
* 5379 711
+ 13642 13643
+ 13644 117
+ 13645 288
= 13641 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
+ 7722 318
+ 13654 286
+ 13644 132
+ 13656 377
+ 13657 288
= 13655 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 911 13665
imp 13653 13666
all 13667
all 13668
all 13669
* 5423 1458
+ 13671 7721
+ 13672 286
+ 542 288
= 13673 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
+ 13672 318
+ 13682 286
+ 564 288
= 13683 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 911 13691
imp 13681 13692
all 13693
all 13694
all 13695
all 13696
+ 444 286
= 13698 13674
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
= 721 13684
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 911 13712
imp 13705 13713
all 13714
all 13715
all 13716
all 13717
all 13718
spec 580 274 1127
spec 13719 7582 13720
spec 13697 7590 13721
spec 13670 7585 13722
spec 13640 7593 13723
spec 13608 59 13724
spec 13576 0 13725
+ 708 132
+ 13727 288
= 1459 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
+ 561 17
+ 13736 288
= 3543 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
+ 7621 151
+ 13745 288
= 13545 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13744 13753
imp 13735 13754
+ 958 17
+ 13756 288
= 957 13757
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
+ 7662 583
+ 13765 288
= 13577 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13764 13773
imp 5288 13774
all 13775
= 1240 904
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
* 1501 132
+ 7692 13784
+ 13785 286
* 1548 132
+ 7699 13787
+ 13788 583
+ 13789 288
= 13786 13790
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13783 13797
imp 5334 13798
all 13799
all 13800
* 5379 318
+ 13802 13787
+ 13803 286
* 1548 318
* 5379 132
+ 13805 13806
+ 13807 583
+ 13808 288
= 13804 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 911 13816
imp 5389 13817
all 13818
all 13819
all 13820
= 5424 13674
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
* 5423 318
+ 13829 643
+ 13830 286
* 5423 132
+ 646 13832
+ 13833 583
+ 13834 288
= 13831 13835
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 911 13842
imp 13828 13843
all 13844
all 13845
all 13846
all 13847
+ 644 286
+ 649 288
= 13849 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 911 13857
imp 13705 13858
all 13859
all 13860
all 13861
all 13862
all 13863
spec 665 274 1127
spec 13864 956 13865
spec 13848 958 13866
spec 13821 523 13867
spec 13801 138 13868
spec 13776 5 13869
spec 13755 1 13870
mp 720 13871 1127
mp 730 13872 1127
mp 13544 13726 13873
+ 7569 286
+ 7561 0
+ 13876 288
= 13875 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
+ 7624 286
= 13885 393
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
+ 7624 0
+ 13893 288
= 287 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13892 13901
spec 4401 7593 4402
spec 13902 7585 13903
+ 7622 689
+ 13905 286
+ 7614 2280
+ 13907 0
+ 13908 288
= 13906 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
spec 4417 939 4418
spec 13916 928 13917
mp 13884 13904 13918
mp 13534 13874 13919
mp 13463 13524 13920
refl 59
law 13922
+ 688 288
= 287 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
= 69 1
+ 69 0
= 1 13933
= 13933 1
+ 64 0
add0 64
law 13937
= 13933 3193
= 70 2947
spec 66 5 1127
spec 13940 1 13941
refl 13496
law 13943
subst 13939 59 64 13942 13944
subst 13935 13936 64 13938 13945
subst 13934 13496 64 13946 13944
subst 13932 64 13496 13947 13942
= 287 912
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
spec 640 274 1127
spec 13955 59 13956
subst 13931 59 13496 13948 13957
subst 13481 59 59 13923 13958
mp 13454 13921 13959
mp 7579 13444 13960
intro 13961
intro 13962
gen 13963
gen 13964
gen 13965
gen 13966
gen 13967
gen 13968
gen 13969
gen 13970
gen 13971
gen 13972
mp 784 7555 13973
intro 13974
+ 583 1011
+ 13976 153
+ 689 153
+ 13978 0
+ 13979 631
= 13977 13980
imp 13981 89
all 13982
imp 13983 89
spec 700 1 1127
+ 69 48
+ 13986 70
+ 1011 70
+ 13988 0
+ 13989 69
= 13987 13990
spec 13982 5 1127
= 13977 1
* 5 17
+ 2947 13994
+ 13979 583
= 1 13996
= 13996 1
+ 2947 69
* 5 117
+ 14000 583
+ 14000 1
= 14001 14002
spec 6900 5 6901
refl 13999
law 14005
subst 14003 69 13994 14004 14006
+ 1 583
= 13996 14008
= 13979 1
+ 2947 0
add0 2947
law 14012
= 13979 3193
= 13978 1
+ 1 153
= 13978 14016
refl 13988
law 14018
subst 14017 1011 0 2193 14019
subst 14015 6888 6896 6905 14020
subst 14015 6896 2947 6897 14021
refl 13989
law 14023
subst 14014 13988 2947 14022 14024
subst 14010 14011 2947 14013 14025
refl 13990
law 14027
subst 14009 13989 2947 14026 14028
subst 13998 13999 13995 14007 14029
subst 13997 13990 13995 14030 14028
+ 13994 2947
+ 599 1
+ 1 599
= 14033 14034
spec 15 13994 1127
spec 14035 2947 14036
+ 13994 70
+ 599 153
= 14039 14033
refl 14038
law 14041
subst 14040 70 2947 6902 14042
= 13977 14016
= 13976 1
+ 13994 0
add0 13994
law 14047
+ 13994 48
+ 599 1011
= 14050 14033
refl 14049
law 14052
subst 14051 48 0 2031 14053
= 13976 2035
refl 13986
law 14056
subst 14055 69 13994 14004 14057
subst 14045 14049 14046 14054 14058
subst 14045 14046 13994 14048 14059
refl 13987
law 14061
subst 14044 13986 13994 14060 14062
subst 13993 14038 14032 14043 14063
subst 13993 14032 13995 14037 14064
subst 13993 13995 13990 14031 14065
mp 13991 13992 14066
intro 14067
mp 13984 13985 14068
intro 14069
gen 14070
gen 14071
gen 14072
mp 705 13975 14073
intro 14074
add0 1
law 14076
spec 6346 3193 6359
mp 674 14078 1127
subst 6345 3193 1 14077 14079
subst 338 5 2025 6808 14080
intro 14081
gen 14082
gen 14083
gen 14084
mp 687 14075 14085
intro 14086
* 542 138
+ 14088 643
+ 14089 540
= 14090 650
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
+ 14089 543
= 645 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
+ 1353 10689
* 989 523
+ 14107 642
+ 14108 9474
= 14106 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
+ 14108 10689
+ 17 9474
= 14117 14118
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
= 14106 14118
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14125 14132
imp 14116 14133
+ 1722 59
+ 743 10793
+ 117 9484
= 14136 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
+ 117 10793
+ 17 9484
= 14145 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
= 14136 14146
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14153 14160
imp 14144 14161
all 14162
* 441 25
+ 14164 151
+ 132 10654
+ 117 10655
= 14166 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
+ 117 10654
+ 17 10655
= 14175 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
= 14166 14176
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14183 14190
imp 14174 14191
all 14192
all 14193
spec 350 443 1127
spec 14194 1765 14195
spec 14163 14165 14196
spec 14134 14135 14197
+ 643 540
+ 643 543
= 14199 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
+ 642 540
+ 14088 543
= 14208 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
+ 742 10689
+ 14107 9474
= 14217 14218
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
+ 642 10689
= 14226 14118
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
+ 14107 17
+ 14234 9474
= 14106 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14233 14242
imp 14225 14243
+ 741 10793
* 4476 563
+ 14246 9484
= 14245 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
+ 741 117
+ 14255 10793
+ 14246 17
+ 14257 9484
= 14256 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14153 14265
imp 14254 14266
all 14267
+ 1431 10654
+ 132 10655
= 14269 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
+ 1431 117
+ 14278 10654
+ 138 10655
= 14279 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14183 14287
imp 14277 14288
all 14289
all 14290
* 1252 5
+ 318 14292
* 1252 1
+ 132 14294
= 14293 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
+ 117 14292
+ 17 14294
= 14303 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
+ 523 14292
+ 138 14294
= 14312 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14311 14320
imp 14302 14321
all 14322
all 14323
all 14324
spec 537 443 1127
spec 14325 613 14326
spec 14291 14164 14327
spec 14268 151 14328
spec 14244 151 14329
+ 539 10689
+ 989 9474
= 14331 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
+ 443 10689
= 14340 14118
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
* 989 17
+ 14348 9474
= 14217 14349
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14347 14356
imp 14339 14357
+ 707 10793
+ 4476 9484
= 14359 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
+ 930 10793
* 4476 17
+ 14369 9484
= 14368 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14153 14377
imp 14367 14378
all 14379
+ 710 10654
= 14381 14270
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
+ 1397 10654
+ 151 10655
= 14389 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14183 14397
imp 14388 14398
all 14399
all 14400
+ 613 14292
+ 151 14294
= 14402 14403
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14311 14410
imp 14302 14411
all 14412
all 14413
all 14414
spec 628 443 1127
spec 14415 318 14416
spec 14401 441 14417
spec 14380 117 14418
spec 14358 25 14419
mp 551 14420 1127
mp 560 14421 1127
mp 14216 14330 14422
+ 17 10689
= 14424 14118
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
spec 640 443 1127
spec 14431 151 14432
mp 14207 14423 14433
mp 14105 14198 14434
refl 14135
law 14436
+ 1364 688
+ 14438 9474
= 14424 14439
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
* 132 25
* 441 17
+ 14447 14448
+ 14449 59
* 318 140
* 447 117
+ 14451 14452
+ 14453 69
= 14454 1
+ 597 597
+ 13994 14456
+ 6994 14457
+ 64 14458
* 447 140
+ 14460 613
= 1 14461
= 14461 1
+ 13994 597
+ 6994 14464
+ 64 14465
+ 14466 597
* 5 318
* 117 318
+ 599 14469
+ 14468 14470
+ 13994 14471
+ 14472 14469
= 14473 1
+ 14465 597
+ 64 14475
+ 14471 14469
+ 13994 14477
+ 13994 1
= 14478 14479
= 14477 1
+ 14464 597
+ 6994 14482
+ 14470 14469
+ 14468 14484
+ 14468 1
= 14485 14486
+ 14470 1
+ 14469 1
+ 599 14489
= 14488 14490
* 117 132
+ 14492 5
+ 14493 1
+ 14492 8
= 14494 14495
all 14496
spec 23 13994 1127
spec 14497 597 14498
spec 14491 597 14499
refl 14483
law 14501
subst 14487 14482 14457 14500 14502
+ 14471 1
+ 14468 14488
= 14504 14505
+ 7746 5
+ 14507 1
+ 7746 8
= 14508 14509
all 14510
spec 23 6994 1127
spec 14511 14464 14512
spec 14506 597 14513
subst 14481 14483 14458 14503 14514
refl 14476
law 14516
subst 14480 14475 14458 14515 14517
+ 14472 1
+ 13994 14504
= 14519 14520
+ 599 5
+ 14522 1
+ 599 8
= 14523 14524
all 14525
spec 23 64 1127
spec 14526 14465 14527
spec 14521 597 14528
subst 14474 14476 14459 14518 14529
+ 14466 151
+ 14472 613
= 14532 14519
* 1 318
= 321 14534
spec 66 132 1127
spec 14535 17 14536
refl 14531
law 14538
subst 14533 151 597 14537 14539
+ 1 613
= 14461 14541
= 14460 1
* 1966 42
* 1969 875
= 14545 1
+ 64 13994
+ 6994 597
+ 14547 14548
+ 13994 599
+ 14468 14469
+ 14550 14551
= 14552 1
+ 13994 14548
+ 64 14554
+ 599 14551
+ 13994 14556
= 14557 14479
+ 599 14486
+ 14468 14033
= 14559 14560
+ 14492 1
+ 5 14562
= 14495 14563
all 14564
spec 34 13994 1127
spec 14565 6994 14566
spec 14561 597 14567
refl 14555
law 14569
subst 14558 14554 14465 14568 14570
+ 14550 1
+ 13994 14033
= 14572 14573
spec 14526 13994 14527
spec 14574 14548 14575
subst 14553 14555 14466 14571 14576
* 5 42
* 132 42
+ 14578 14579
* 17 875
* 318 875
+ 14581 14582
= 14583 1
+ 14547 14579
+ 14550 14582
= 14586 14572
= 14582 1
+ 354 151
+ 319 613
= 14590 1
+ 6994 151
+ 14468 613
= 14593 14486
refl 14592
law 14595
subst 14594 151 597 14537 14596
= 14590 14541
spec 14535 1 14536
refl 14589
law 14600
subst 14598 354 6994 14599 14601
subst 14591 14592 14548 14597 14602
* 318 8
+ 319 321
= 14604 14605
* 443 8
+ 479 482
= 14607 14608
all 14609
spec 74 132 1127
spec 14610 1 14611
spec 14606 17 14612
subst 14588 14589 14548 14603 14613
refl 14585
law 14615
subst 14587 14579 14548 14614 14616
+ 1 14582
= 14583 14618
= 14581 1
+ 59 13994
+ 69 599
= 14622 14034
refl 14621
law 14624
subst 14623 59 64 13942 14625
* 117 8
+ 153 631
= 14627 14628
all 14629
spec 74 5 1127
spec 14630 1 14631
spec 72 17 14632
subst 14620 14621 14547 14626 14633
refl 14580
law 14635
subst 14619 14578 14547 14634 14636
subst 14584 14585 14549 14617 14637
* 1969 1
+ 70 321
= 14639 14640
* 140 1
+ 631 59
= 14642 14643
all 14644
spec 80 5 1127
spec 14645 132 14646
spec 14641 42 14647
subst 14546 14580 14549 14638 14648
subst 14546 14549 14466 14577 14649
* 1966 25
* 1969 140
= 14652 14639
refl 14651
law 14654
subst 14653 25 42 4175 14655
* 1 140
= 14460 14657
refl 14164
law 14659
subst 14658 441 1966 2011 14660
subst 14543 14651 14544 14656 14661
subst 14543 14544 14466 14650 14662
refl 14165
law 14664
subst 14542 14164 14466 14663 14665
subst 14463 14531 14467 14540 14666
subst 14463 14467 14459 14530 14667
subst 14462 14165 14459 14668 14665
+ 14458 64
+ 14469 14469
+ 599 14671
+ 14468 14672
+ 14673 13994
= 14674 1
+ 64 14457
+ 6994 14676
+ 14468 14479
+ 13994 14486
= 14678 14679
+ 7746 1
+ 5 14681
= 14509 14682
all 14683
spec 34 6994 1127
spec 14684 64 14685
spec 14680 14457 14686
+ 14457 64
+ 6994 14688
+ 14672 13994
+ 14468 14690
= 14691 14486
= 14690 1
+ 64 14456
+ 13994 14694
+ 599 14479
= 14696 14573
spec 14565 64 14566
spec 14697 14456 14698
+ 14456 64
+ 13994 14700
+ 14671 13994
+ 599 14702
= 14703 14033
= 14702 1
+ 64 597
+ 597 14706
+ 14469 14479
+ 13994 14489
= 14708 14709
+ 7754 8
+ 7754 1
+ 5 14712
= 14711 14713
all 14714
spec 34 597 1127
spec 14715 64 14716
spec 14710 597 14717
+ 597 64
+ 597 14719
+ 14469 13994
+ 14469 14721
= 14722 14489
+ 1 14469
= 14489 14724
spec 15 597 1127
spec 14725 64 14726
refl 14720
law 14728
subst 14723 14719 14706 14727 14729
+ 14671 1
+ 14469 14489
= 14731 14732
+ 7754 5
+ 14734 1
= 14735 14711
all 14736
spec 23 597 1127
spec 14737 597 14738
spec 14733 64 14739
subst 14705 14720 14707 14730 14740
subst 14705 14707 14694 14718 14741
refl 14701
law 14743
subst 14704 14700 14694 14742 14744
+ 14672 1
+ 599 14731
= 14746 14747
spec 14497 14456 14498
spec 14748 64 14749
subst 14693 14701 14695 14745 14750
subst 14693 14695 14676 14699 14751
refl 14689
law 14753
subst 14692 14688 14676 14752 14754
+ 14673 1
+ 14468 14746
= 14756 14757
spec 14511 14457 14512
spec 14758 64 14759
subst 14675 14689 14677 14755 14760
subst 14675 14677 14459 14687 14761
+ 14458 59
+ 14673 69
= 14764 14756
refl 14763
law 14766
subst 14765 59 64 13942 14767
+ 1 69
= 14454 14769
= 14453 1
+ 14548 14464
+ 14551 14470
= 14773 1
+ 597 14464
+ 6994 14775
+ 14469 14470
+ 14468 14777
= 14778 14486
+ 14469 14033
= 14780 14490
spec 14715 13994 14716
spec 14781 597 14782
refl 14776
law 14784
subst 14779 14775 14457 14783 14785
+ 14551 1
+ 14468 14489
= 14787 14788
spec 14511 597 14512
spec 14789 14464 14790
subst 14774 14776 14458 14786 14791
+ 14548 14448
+ 14551 14452
= 14794 14787
= 14452 1
* 1966 17
* 1969 117
= 14798 1
+ 13994 151
+ 599 613
= 14801 14033
refl 14800
law 14803
subst 14802 151 597 14537 14804
spec 14641 17 14647
subst 14799 14800 14464 14805 14806
= 14452 6899
refl 14448
law 14809
subst 14808 441 1966 2011 14810
subst 14796 14797 14464 14807 14811
refl 14793
law 14813
subst 14795 14448 14464 14812 14814
+ 1 14452
= 14453 14816
= 14451 1
= 14451 321
refl 14447
law 14820
subst 14819 25 42 4175 14821
subst 14818 14579 14548 14614 14822
refl 14449
law 14824
subst 14817 14447 14548 14823 14825
subst 14771 14793 14772 14815 14826
subst 14771 14772 14458 14792 14827
refl 14450
law 14829
subst 14770 14449 14458 14828 14830
subst 14455 14763 14670 14768 14831
subst 14455 14670 14459 14762 14832
subst 14455 14459 14165 14669 14833
+ 649 540
* 443 138
* 542 132
+ 14836 14837
+ 14838 583
+ 14839 543
= 14835 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
+ 14438 10689
= 14848 14118
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 14446
+ 17 10793
= 14857 14137
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14153 14864
all 14865
spec 374 443 1127
spec 14866 14135 14867
spec 14856 14450 14868
+ 583 540
+ 583 543
= 14870 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
+ 648 540
+ 14838 543
= 14879 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
+ 1364 10689
* 444 523
* 989 318
+ 14889 14890
+ 14891 9474
= 14888 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
+ 688 10689
= 14900 14118
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
+ 14891 17
+ 14908 9474
= 14848 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14907 14916
imp 14899 14917
+ 760 10793
* 539 563
* 4476 443
+ 14920 14921
+ 14922 9484
= 14919 14923
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
+ 760 117
+ 14931 10793
+ 14922 17
+ 14933 9484
= 14932 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14153 14941
imp 14930 14942
all 14943
+ 5263 10654
= 14945 14270
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
+ 5263 117
+ 14953 10654
= 14954 14280
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14183 14961
imp 14952 14962
all 14963
all 14964
spec 14325 1722 14326
spec 14965 14449 14966
spec 14944 59 14967
spec 14918 59 14968
+ 647 540
+ 14837 543
= 14970 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
+ 646 540
+ 14836 543
= 14979 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
+ 1363 10689
+ 14889 9474
= 14988 14989
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
+ 734 10689
= 14997 14118
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
+ 14889 17
+ 15005 9474
= 14888 15006
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15004 15013
imp 14996 15014
+ 758 10793
+ 14920 9484
= 15016 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
+ 758 117
+ 15025 10793
+ 14920 17
+ 15027 9484
= 15026 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 14153 15035
imp 15024 15036
all 15037
+ 1444 10654
= 15039 14270
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
+ 1444 117
+ 15047 10654
= 15048 14280
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 14183 15055
imp 15046 15056
all 15057
all 15058
spec 14325 688 14326
spec 15059 14447 15060
spec 15038 1721 15061
spec 15015 14448 15062
+ 443 540
+ 443 543
= 15064 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
+ 444 10689
+ 444 9474
= 15073 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
+ 927 9474
= 14988 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 14347 15089
imp 15081 15090
+ 539 10793
+ 539 9484
= 15092 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
+ 941 10793
+ 931 9484
= 15101 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 14153 15109
imp 15100 15110
all 15111
+ 707 10654
= 15113 14270
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
+ 930 10654
= 15121 14390
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 14183 15128
imp 15120 15129
all 15130
all 15131
spec 14415 132 14416
spec 15132 132 15133
spec 15112 117 15134
spec 15091 25 15135
spec 14431 132 14432
mp 15072 15136 15137
mp 560 15138 1127
mp 14987 15063 15139
+ 132 540
+ 132 543
= 15141 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
+ 318 10689
= 15150 14118
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
= 14997 14349
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15157 15164
imp 14339 15165
spec 14380 17 14418
spec 15166 17 15167
mp 551 15168 1127
spec 14431 17 14432
mp 15149 15169 15170
mp 14978 15140 15171
mp 14887 14969 15172
spec 14431 59 14432
mp 14878 15173 15174
mp 14847 14869 15175
subst 14446 14450 14165 14834 15176
subst 14125 14135 14135 14437 15177
mp 14097 14435 15178
intro 15179
intro 15180
gen 15181
gen 15182
gen 15183
gen 15184
gen 15185
gen 15186
gen 15187
mp 666 14087 15188
intro 15189
+ 5 70
= 6887 15191
imp 15192 89
all 15193
imp 15194 89
spec 637 0 1127
* 5 0
+ 1 15197
= 15198 15198
spec 15193 0 1127
refl 15198
law 15201
mp 15199 15200 15202
intro 15203
mp 15195 15196 15204
intro 15205
gen 15206
gen 15207
mp 641 15190 15208
intro 15209
+ 688 479
= 15211 615
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
+ 688 482
= 614 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
+ 643 445
* 318 132
+ 15228 448
= 15227 15229
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
+ 15228 445
+ 17 448
= 15237 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
= 15227 15238
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15245 15252
imp 15236 15253
+ 117 543
= 14208 15255
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
+ 117 540
+ 17 543
= 15263 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
= 14208 15264
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15271 15278
imp 15262 15279
all 15280
+ 132 10689
+ 117 9474
= 15282 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
+ 117 10689
= 15291 14118
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
= 15282 14118
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15298 15305
imp 15290 15306
all 15307
all 15308
spec 350 132 1127
spec 15309 153 15310
spec 15281 69 15311
spec 15254 70 15312
+ 318 448
= 446 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
+ 938 445
+ 1721 448
= 15322 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15321 15330
= 541 15255
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
+ 927 540
= 15339 14871
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15338 15346
all 15347
+ 151 10689
+ 583 9474
= 15349 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 15290 15357
all 15358
all 15359
spec 595 132 1127
spec 15360 117 15361
spec 15348 17 15362
spec 15331 5 15363
mp 522 15364 1127
mp 15226 15313 15365
+ 597 445
+ 599 448
= 15367 15368
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 6789 15375
= 552 15255
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
* 17 318
+ 15384 540
+ 599 543
= 15385 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15383 15393
all 15394
+ 597 10689
+ 599 9474
= 15396 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15290 15404
all 15405
all 15406
spec 611 132 1127
spec 15407 5 15408
spec 15395 1 15409
spec 15376 17 15410
mp 499 15411 1127
mp 15218 15366 15412
intro 15413
intro 15414
gen 15415
gen 15416
gen 15417
gen 15418
gen 15419
mp 629 15210 15420
intro 15421
+ 14469 479
+ 14492 482
= 15423 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
+ 7754 445
* 132 318
+ 15433 448
= 15432 15434
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
* 443 583
+ 14469 15442
= 15443 15424
imp 15444 89
all 15445
imp 15446 89
spec 15439 69 1127
* 318 69
+ 597 15449
* 318 70
+ 599 15451
= 15450 15452
spec 15445 70 1127
= 15443 1
* 17 320
+ 318 938
* 117 15457
= 15458 1
* 17 322
* 117 6763
= 15461 1
* 1 15384
+ 15463 599
* 443 153
+ 14492 15465
= 1 15466
= 15466 1
+ 599 15463
+ 1 14492
= 14562 15470
spec 15 599 1127
spec 15471 15463 15472
= 15466 14562
= 15465 1
* 318 2947
* 443 14000
= 15477 1
* 1 1721
* 5 926
= 15480 59
* 1 443
= 482 15482
spec 66 318 1127
spec 15483 17 15484
refl 15479
law 15486
subst 15481 1721 15384 15485 15487
* 14534 17
* 5 443
* 15490 1
* 5 482
= 15491 15492
spec 86 1 1127
spec 85 318 15494
spec 15493 17 15495
* 321 17
* 479 117
= 15498 6899
spec 15483 1 15484
refl 15497
law 15501
subst 15499 321 14534 15500 15502
= 1 15498
* 479 1
* 443 59
= 15505 15506
* 445 1
* 444 59
= 15508 15509
all 15510
spec 86 318 1127
spec 15511 1 15512
spec 15507 17 15513
subst 15504 15497 15476 15514 15502
subst 15478 15497 15489 15503 15515
subst 15478 15489 15479 15496 15516
subst 15478 15479 15463 15488 15517
= 15465 482
refl 15451
law 15520
subst 15519 70 2947 6902 15521
subst 15475 15476 15463 15518 15522
refl 15452
law 15524
subst 15474 15451 15463 15523 15525
subst 15468 15469 15464 15473 15526
subst 15467 15452 15464 15527 15525
+ 14534 117
* 17 15529
+ 15490 132
* 117 15531
= 15532 1
* 17 14534
+ 15534 599
* 117 15490
+ 15536 14492
= 15537 15470
= 15536 1
* 2947 318
* 14000 1
* 5 631
= 15541 15542
spec 85 17 15494
spec 15543 318 15544
* 70 318
* 153 443
= 15547 15482
refl 15546
law 15549
subst 15548 70 2947 6902 15550
= 1 15547
* 153 1
* 117 59
= 15553 15554
* 352 1
* 132 59
= 15556 15557
all 15558
spec 86 17 1127
spec 15559 1 15560
spec 15555 318 15561
subst 15552 15546 15534 15562 15550
subst 15539 15546 15540 15551 15563
subst 15539 15540 15463 15545 15564
refl 15535
law 15566
subst 15538 15534 15463 15565 15567
+ 15490 1
* 117 15569
+ 15536 631
= 15570 15571
* 132 8
+ 352 354
= 15573 15574
all 15575
spec 74 17 1127
spec 15576 14534 15577
spec 15572 117 15578
subst 15533 15535 15464 15568 15579
= 15461 631
= 6763 1
+ 117 14534
spec 3333 14534 3334
= 6763 133
refl 322
law 15586
subst 15585 321 14534 15500 15587
subst 15582 15583 15529 15584 15588
refl 15460
law 15590
subst 15581 322 15529 15589 15591
subst 15462 15530 15464 15580 15592
subst 15462 15464 15452 15528 15593
= 15458 631
refl 15456
law 15596
subst 15595 320 322 1127 15597
subst 15459 15460 15452 15594 15598
* 5 15384
+ 15600 597
= 1 15458
+ 14468 132
* 17 15603
+ 7746 318
* 117 15605
= 15606 1
* 17 14468
+ 15608 597
* 117 7746
+ 15610 14469
= 15611 14724
= 15610 1
* 13994 318
* 599 1
* 17 631
= 15615 15616
all 15555
spec 86 5 1127
spec 15618 17 15619
spec 15617 318 15620
* 69 318
* 583 443
= 15623 15482
refl 15622
law 15625
subst 15624 69 13994 14004 15626
= 1 15623
* 583 1
* 117 70
= 15629 15630
spec 15559 5 15560
spec 15631 318 15632
subst 15628 15622 15608 15633 15626
subst 15613 15622 15614 15627 15634
subst 15613 15614 15600 15621 15635
refl 15609
law 15637
subst 15612 15608 15600 15636 15638
* 117 14681
+ 15610 631
= 15640 15641
spec 15576 14468 15577
spec 15642 132 15643
subst 15607 15609 15601 15639 15644
= 15457 1
+ 132 14468
spec 2009 14468 2010
= 15457 1050
spec 15483 5 15484
refl 320
law 15651
subst 15649 319 14468 15650 15652
subst 15646 15647 15603 15648 15653
subst 15595 320 15603 15654 15597
subst 15459 15604 15601 15645 15655
subst 15602 15456 15601 15656 15597
+ 597 15600
spec 14725 15600 14726
= 15443 14489
= 15442 1
* 318 13994
* 443 599
= 15663 1
* 5 1721
* 17 926
= 15666 70
refl 15665
law 15668
subst 15667 1721 15384 15485 15669
* 14468 17
* 7746 1
* 17 482
= 15672 15673
spec 15618 318 15619
spec 15674 17 15675
* 319 17
* 938 117
= 15678 6899
refl 15677
law 15680
subst 15679 319 14468 15650 15681
= 1 15678
* 938 1
* 443 70
= 15684 15685
spec 15511 5 15512
spec 15686 17 15687
subst 15683 15677 15662 15688 15681
subst 15664 15677 15671 15682 15689
subst 15664 15671 15665 15676 15690
subst 15664 15665 15600 15670 15691
= 15442 482
refl 15449
law 15694
subst 15693 69 13994 14004 15695
subst 15661 15662 15600 15692 15696
refl 15450
law 15698
subst 15660 15449 15600 15697 15699
subst 15455 15658 15601 15659 15700
subst 15455 15601 15456 15657 15701
subst 15455 15456 15452 15599 15702
mp 15453 15454 15703
intro 15704
mp 15447 15448 15705
intro 15706
mp 15441 1127 15707
intro 15708
gen 15709
mp 325 1127 15710
intro 15711
dne 15712
mp 15431 1127 15713
intro 15714
gen 15715
mp 328 1127 15716
intro 15717
dne 15718
intro 15719
gen 15720
gen 15721
gen 15722
gen 15723
mp 612 15422 15724
intro 15725
+ 613 15442
= 15727 15219
imp 15728 89
all 15729
imp 15730 89
spec 15234 69 1127
+ 151 15449
+ 583 15451
= 15733 15734
spec 15729 70 1127
= 15727 1
* 320 17
* 15457 117
= 15739 1
* 322 17
* 6763 117
= 15742 1
+ 688 15465
= 1 15744
= 15744 1
+ 1 15465
= 15744 15747
spec 6995 17 6996
refl 15734
law 15750
subst 15748 583 599 15749 15751
subst 15746 15452 15469 15526 15752
subst 15746 15469 15464 15473 15753
subst 15745 15734 15464 15754 15751
* 15529 17
* 15531 117
= 15757 1
+ 15489 583
* 15490 117
+ 15760 688
= 15761 1
+ 15463 583
* 5 7750
+ 15764 688
+ 15764 1
= 15765 15766
refl 15763
law 15768
subst 15767 583 599 15749 15769
+ 1 688
= 15761 15771
= 15760 1
subst 15773 15479 15463 15488 15496
refl 15759
law 15775
subst 15772 15489 15463 15774 15776
subst 15762 15763 15464 15770 15777
* 15531 1
+ 15491 354
= 15779 15780
+ 7747 5
* 15782 1
* 7747 1
+ 15784 59
= 15783 15785
all 15786
spec 80 14534 1127
spec 15787 117 15788
spec 15781 17 15789
subst 15758 15759 15464 15778 15790
= 15742 6899
refl 15741
law 15793
subst 15792 322 15529 15589 15794
subst 15743 15756 15464 15791 15795
subst 15743 15464 15734 15755 15796
= 15739 6899
refl 15738
law 15799
subst 15798 320 322 1127 15800
subst 15740 15741 15734 15797 15801
= 1 15739
* 15603 17
* 15605 117
= 15805 1
+ 15671 151
* 7746 117
+ 15808 613
= 15809 1
+ 15600 151
* 17 7750
+ 15812 613
+ 15812 1
= 15813 15814
refl 15811
law 15816
subst 15815 151 597 14537 15817
= 15809 14541
= 15808 1
subst 15820 15665 15600 15670 15676
refl 15807
law 15822
subst 15819 15671 15600 15821 15823
subst 15810 15811 15601 15818 15824
* 15605 1
+ 15672 321
= 15826 15827
+ 7751 5
* 15829 1
* 7751 1
+ 15831 59
= 15830 15832
all 15833
spec 80 14468 1127
spec 15834 132 15835
spec 15828 17 15836
subst 15806 15807 15601 15825 15837
subst 15798 320 15603 15654 15800
subst 15740 15804 15601 15838 15839
subst 15803 15738 15601 15840 15800
+ 1 15442
= 15727 15842
refl 15733
law 15844
subst 15843 151 597 14537 15845
subst 15737 15450 15658 15700 15846
subst 15737 15658 15601 15659 15847
subst 15737 15601 15738 15841 15848
subst 15737 15738 15734 15802 15849
mp 15735 15736 15850
intro 15851
mp 15731 15732 15852
intro 15853
mp 15236 1127 15854
intro 15855
gen 15856
mp 325 1127 15857
intro 15858
dne 15859
mp 15226 1127 15860
intro 15861
gen 15862
mp 328 1127 15863
intro 15864
dne 15865
intro 15866
gen 15867
gen 15868
gen 15869
gen 15870
mp 596 15726 15871
intro 15872
+ 958 10689
= 15874 14118
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
+ 441 25
+ 138 8
+ 447 140
= 15884 1
+ 1 3351
+ 523 18
= 1 15887
= 15887 1
+ 425 13
+ 3020 3347
= 15891 1
+ 17 1967
+ 117 1970
= 15894 1
+ 17 1966
+ 1 15896
+ 117 1969
+ 5 15898
= 15899 8
spec 4494 132 4495
refl 15897
law 15902
subst 15900 15896 3351 15901 15903
spec 2165 1966 3155
subst 15895 15897 15886 15904 15905
+ 132 13
+ 17 15907
+ 318 3347
+ 117 15909
= 15910 118
= 15909 1
spec 2611 5 2614
subst 15912 2005 1967 2014 15913
refl 15908
law 15915
subst 15911 15907 1967 15914 15916
spec 3174 13 3179
subst 15892 15908 15893 15917 15918
subst 15892 15893 15886 15906 15919
+ 425 8
+ 3020 18
= 15922 3172
refl 15921
law 15924
subst 15923 8 13 7055 15925
+ 1 18
= 15887 15927
refl 15883
law 15929
subst 15928 138 425 3195 15930
subst 15889 15921 15890 15926 15931
subst 15889 15890 15886 15920 15932
subst 15888 15883 15886 15933 15930
+ 1966 42
+ 1969 875
= 15936 1
+ 5 3135
spec 32 425 2168
+ 132 42
+ 5 15940
+ 318 875
+ 17 15942
= 15943 25
= 15942 1
spec 2611 17 2614
subst 15945 3216 3135 3220 15946
refl 15941
law 15948
subst 15944 15940 3135 15947 15949
spec 1980 42 1985
subst 15937 15941 15938 15950 15951
subst 15937 15938 15886 15939 15952
+ 1966 25
+ 1969 140
= 15955 1978
refl 15954
law 15957
subst 15956 25 42 4175 15958
+ 1 140
= 15884 15960
refl 15882
law 15962
subst 15961 441 1966 2011 15963
subst 15885 15954 15935 15959 15964
subst 15885 15935 15886 15953 15965
subst 15885 15886 15883 15934 15966
+ 989 523
+ 15968 9474
= 14424 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
refl 523
law 15977
+ 5244 9474
= 15874 15979
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 14347 15986
imp 14339 15987
+ 707 117
+ 15989 10793
+ 4476 17
+ 15991 9484
= 15990 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 14153 15999
imp 14367 16000
all 16001
+ 710 117
+ 16003 10654
= 16004 14280
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 14183 16011
imp 14388 16012
all 16013
all 16014
spec 14325 318 14326
spec 16015 441 16016
spec 16002 117 16017
spec 15988 25 16018
mp 551 16019 1127
mp 560 16020 1127
subst 15976 523 523 15978 16021
subst 15881 15882 15883 15967 16022
intro 16023
intro 16024
gen 16025
gen 16026
gen 16027
gen 16028
gen 16029
gen 16030
gen 16031
mp 581 15873 16032
intro 16033
+ 481 479
= 16035 500
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
= 524 483
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
+ 563 445
+ 2136 448
= 16050 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
+ 2136 445
= 16059 15238
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
= 16050 15238
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16066 16073
imp 16058 16074
= 562 15255
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
= 562 15264
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
imp 15271 16089
imp 16082 16090
all 16091
spec 15309 140 15310
spec 16092 18 16093
spec 16075 25 16094
+ 995 445
= 16096 449
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 15321 16103
+ 3279 540
+ 377 543
= 16105 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 15338 16113
all 16114
+ 138 10689
+ 377 9474
= 16116 16117
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 15290 16124
all 16125
all 16126
spec 389 132 1127
spec 16127 117 16128
spec 16115 17 16129
spec 16104 5 16130
mp 522 16131 1127
mp 16049 16095 16132
+ 1969 540
+ 427 543
= 16134 16135
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 15383 16142
all 16143
+ 425 10689
+ 427 9474
= 16145 16146
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 15290 16153
all 16154
all 16155
spec 477 132 1127
spec 16156 5 16157
spec 16144 1 16158
spec 6849 17 16159
mp 499 16160 1127
mp 16042 16133 16161
intro 16162
intro 16163
gen 16164
gen 16165
gen 16166
gen 16167
gen 16168
mp 538 16034 16169
intro 16170
= 446 16051
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
= 446 15238
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16066 16185
imp 16178 16186
= 541 15264
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 15271 16194
imp 15338 16195
all 16196
spec 15309 117 15310
spec 16197 18 16198
spec 16187 25 16199
mp 490 16200 1127
mp 16042 16201 16161
intro 16202
intro 16203
gen 16204
gen 16205
gen 16206
gen 16207
gen 16208
mp 514 16171 16209
intro 16210
+ 3020 479
+ 3298 482
= 16212 16213
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
+ 3067 445
+ 1958 448
= 16221 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
+ 3020 938
= 16230 16213
imp 16231 89
all 16232
imp 16233 89
spec 16227 5 1127
spec 16232 1 1127
= 16230 1
+ 17 320
+ 117 15457
= 16239 1
+ 17 322
+ 117 6763
= 16242 1
+ 14534 427
+ 3298 479
= 1 16245
= 16245 1
+ 427 14534
+ 3298 15490
= 16249 1
+ 17 15529
+ 117 15569
+ 15490 118
= 16252 16253
spec 3153 14534 3154
spec 16254 117 16255
+ 17 15583
+ 132 15490
+ 117 16258
= 16259 118
refl 16257
law 16261
subst 16260 15583 15529 15584 16262
= 6498 3362
spec 3177 117 3178
spec 16264 14534 16265
subst 16250 16257 16251 16263 16266
subst 16250 16251 16244 16256 16267
= 16245 6498
refl 428
law 16270
subst 16269 321 14534 15500 16271
subst 16247 16248 16244 16268 16272
subst 16246 428 16244 16273 16271
= 16242 118
refl 16241
law 16276
subst 16275 322 15529 15589 16277
subst 16243 16251 16244 16256 16278
subst 16243 16244 428 16274 16279
= 16239 118
refl 16238
law 16282
subst 16281 320 322 1127 16283
subst 16240 16241 428 16280 16284
+ 14468 425
= 1 16239
+ 17 15603
+ 117 14681
+ 7746 118
= 16289 16290
spec 3153 14468 3154
spec 16291 132 16292
subst 16281 320 15603 15654 16283
subst 16240 16288 16286 16293 16294
subst 16287 16238 16286 16295 16283
+ 425 14468
+ 3020 7746
= 16298 1
+ 17 15647
+ 318 7746
+ 117 16301
= 16302 118
refl 16300
law 16304
subst 16303 15647 15603 15648 16305
spec 3174 14468 3179
subst 16299 16300 16288 16306 16307
subst 16299 16288 16286 16293 16308
= 16230 3172
refl 426
law 16311
subst 16310 319 14468 15650 16312
subst 16237 16297 16286 16309 16313
subst 16237 16286 16238 16296 16314
subst 16237 16238 428 16285 16315
mp 429 16236 16316
intro 16317
mp 16234 16235 16318
intro 16319
mp 16229 1127 16320
intro 16321
gen 16322
mp 325 1127 16323
intro 16324
dne 16325
mp 16220 1127 16326
intro 16327
gen 16328
mp 328 1127 16329
intro 16330
dne 16331
intro 16332
gen 16333
gen 16334
gen 16335
gen 16336
mp 478 16211 16337
intro 16338
+ 318 377
+ 16340 448
= 16059 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
+ 3313 543
= 16134 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
+ 481 543
= 552 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16356 16364
+ 2126 10689
= 16366 16146
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
= 14340 15283
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16373 16380
all 16381
+ 425 10793
+ 427 9484
= 16383 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
+ 132 10793
= 16392 14137
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16391 16399
all 16400
all 16401
spec 439 318 1127
spec 16402 17 16403
spec 16382 8 16404
spec 16365 117 16405
+ 990 540
= 16407 15264
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
+ 118 5
+ 441 17
= 16416 1
+ 1 875
+ 132 18
= 1 16419
= 16419 1
+ 117 13
= 3371 1
= 3377 8
refl 15960
law 16425
subst 16424 140 875 4334 16426
spec 3152 5 4704
subst 16423 15960 16418 16427 16428
= 16419 133
refl 1981
law 16431
subst 16430 8 13 7055 16432
subst 16421 16422 16418 16429 16433
subst 16420 1981 16418 16434 16432
+ 3233 5
+ 1966 17
= 16437 1
spec 4122 5 4123
subst 16438 15960 16418 16427 16439
= 16416 42
refl 16415
law 16442
subst 16441 118 3233 3462 16443
subst 16417 16436 16418 16440 16444
subst 16417 16418 1981 16435 16445
+ 17 540
+ 542 132
+ 16448 543
= 16447 16449
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
+ 542 17
+ 16457 543
= 16105 16458
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 551 16465
= 14331 15283
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
+ 539 17
+ 16474 10689
= 16475 16117
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16473 16482
all 16483
+ 138 10793
+ 377 9484
= 16485 16486
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16399 16493
all 16494
all 16495
spec 389 318 1127
spec 16496 132 16497
spec 16484 118 16498
spec 16466 5 16499
mp 456 16500 1127
subst 16456 441 377 1127 16501
subst 16414 16415 1981 16446 16502
mp 16348 16406 16503
intro 16504
intro 16505
gen 16506
gen 16507
gen 16508
gen 16509
gen 16510
gen 16511
mp 473 16339 16512
intro 16513
= 15457 515
imp 16515 89
all 16516
imp 16517 89
spec 15319 5 1127
spec 16516 1 1127
= 16238 16241
+ 1 15457
+ 1 6763
= 16522 16523
= 15457 6763
imp 16524 16525
+ 443 937
+ 1 16527
= 16528 13
= 16527 5
imp 16529 16530
all 16531
spec 46 320 1127
spec 16532 322 16533
spec 16526 17 16534
= 1 16242
subst 16536 16241 16244 16279 16277
subst 16247 16244 16241 16537 16273
subst 16237 428 16241 16538 1127
= 1 16230
subst 16540 426 16286 16314 16312
subst 16240 16286 426 16541 16295
subst 16240 426 16241 16539 16542
mp 16521 16535 16543
mp 323 16520 16544
intro 16545
mp 16518 16519 16546
intro 16547
mp 15321 1127 16548
intro 16549
gen 16550
mp 431 1127 16551
intro 16552
dne 16553
mp 522 1127 16554
intro 16555
gen 16556
mp 434 1127 16557
intro 16558
dne 16559
intro 16560
gen 16561
gen 16562
gen 16563
gen 16564
mp 440 16514 16565
intro 16566
= 391 289
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
= 391 298
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
= 391 307
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16583 16590
imp 16575 16591
= 5637 393
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
= 3677 307
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 5651 4904
imp 16606 16607
= 895 912
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 919 16615
imp 6171 16616
all 16617
spec 4908 5 4909
spec 16618 273 16619
spec 16608 3193 16620
mp 16590 16621 1127
+ 273 0
+ 16623 286
= 16624 393
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
+ 16623 288
= 5637 16632
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
= 16624 912
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 16646 5651
imp 16639 16647
spec 5693 16623 5694
spec 16648 3193 16649
= 1 16623
= 16623 1
= 16623 3193
refl 16623
law 16654
subst 16653 273 2629 2726 16655
subst 16652 2696 2629 2700 16656
subst 16651 16623 2629 16657 16655
subst 5652 2629 16623 16658 2726
subst 314 273 273 5627 5741
subst 5651 273 16623 16659 16660
mp 16639 16650 16661
+ 392 286
= 16663 16632
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
+ 675 286
= 16671 912
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 4399
spec 4936 3193 4937
spec 16679 16623 16680
+ 377 286
+ 273 17
+ 16683 288
= 16682 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16590 16691
+ 138 286
= 16693 3642
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 4897 16700
all 16701
all 16702
spec 389 274 1127
spec 16703 1 16704
spec 16702 273 16705
spec 16692 0 16706
mp 314 16707 1127
mp 16670 16681 16708
mp 16631 16662 16709
mp 16599 16622 16710
mp 400 1127 16711
intro 16712
dne 16713
intro 16714
intro 16715
mp 306 1127 1127
mp 314 16716 16717
mp 422 1127 16718
intro 16719
= 5637 403
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
spec 16608 5587 16620
mp 16590 16728 1127
+ 2629 286
= 16730 403
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
+ 2629 288
= 5637 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
= 16730 912
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 5651
imp 16745 16753
spec 5693 2629 5694
spec 16754 5587 16755
subst 5651 273 2629 2726 16660
mp 16745 16756 16757
+ 402 286
= 16759 16738
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
+ 117 51
+ 16767 286
= 16768 912
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
+ 16767 288
= 287 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16775 16783
spec 4936 5587 4937
spec 16784 2629 16785
+ 51 17
+ 16787 288
= 16682 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16582 16795
spec 16702 51 16705
spec 16796 51 16797
mp 305 16798 1127
mp 16766 16786 16799
mp 16737 16758 16800
mp 16727 16729 16801
mp 410 1127 16802
intro 16803
dne 16804
intro 16805
intro 16806
mp 422 1127 16807
intro 16808
mp 306 16720 16809
intro 16810
dne 16811
intro 16812
mp 297 1127 1127
mp 315 16813 16814
mp 422 1127 16815
intro 16816
= 5637 413
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
+ 1 273
spec 16608 16825 16620
mp 16590 16826 1127
+ 0 273
+ 16828 286
= 16829 413
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
+ 16828 288
= 5637 16837
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
= 16829 912
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16851 5651
imp 16844 16852
spec 5693 16828 5694
spec 16853 16825 16854
= 1 16828
= 16828 1
+ 0 2629
spec 3 2629 1127
= 16828 2
refl 16828
law 16861
subst 16860 273 2629 2726 16862
subst 16857 16858 2629 16859 16863
subst 16856 16828 2629 16864 16862
subst 5652 2629 16828 16865 2726
subst 5651 273 16828 16866 16660
mp 16844 16855 16867
+ 412 286
= 16869 16837
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
+ 117 273
+ 16877 286
= 16878 912
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
+ 16877 288
= 287 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16885 16893
spec 4936 16825 4937
spec 16894 16828 16895
+ 4184 288
= 16682 16897
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16574 16904
spec 16702 0 16705
spec 16905 273 16906
mp 296 16907 1127
mp 16876 16896 16908
mp 16836 16868 16909
mp 16824 16827 16910
intro 16911
intro 16912
mp 422 1127 16913
intro 16914
mp 297 16817 16915
intro 16916
dne 16917
intro 16918
spec 316 1 1127
mp 316 16919 16920
intro 16921
mp 16583 1127 1127
mp 16590 16922 16923
mp 422 1127 16924
intro 16925
= 4824 413
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
= 3677 298
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 4838 4904
imp 16940 16941
spec 16618 51 16619
spec 16942 16825 16943
mp 16582 16944 1127
+ 273 273
+ 16946 286
= 16947 413
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
+ 16946 288
= 4824 16955
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
= 16947 912
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 4838
imp 16962 16970
spec 4890 16946 4910
spec 16971 16825 16972
= 1 16946
= 16946 1
+ 2629 273
= 16976 2683
refl 16976
law 16978
subst 16977 273 2629 2726 16979
= 16946 16825
refl 16946
law 16982
subst 16981 273 2629 2726 16983
subst 16975 16976 4949 16980 16984
subst 16975 4949 4944 4950 16985
subst 16974 16946 4944 16986 16983
subst 4943 4944 16946 16987 5037
+ 4942 288
= 287 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
= 5053 16989
imp 16997 89
all 16998
imp 16999 89
= 4824 16989
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
spec 17005 51 1127
= 5053 5040
spec 16998 0 1127
= 5053 1
= 1 5040
subst 17010 5040 4944 5115 5112
subst 17009 4944 5040 17011 5088
mp 17007 17008 17012
intro 17013
mp 17000 17006 17014
intro 17015
subst 16996 51 51 4941 17016
subst 4838 4942 16946 16988 17017
mp 16962 16973 17018
= 16869 16955
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
spec 16894 16946 16895
spec 16692 273 16706
mp 314 17028 1127
mp 17026 17027 17029
mp 16954 17019 17030
mp 16933 16945 17031
intro 17032
intro 17033
intro 17034
mp 314 17035 16717
mp 422 1127 17036
intro 17037
= 4824 393
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
spec 16942 3193 16943
mp 16582 17046 1127
+ 2713 286
= 17048 393
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
+ 2713 288
= 4824 17056
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
= 17048 912
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 4838
imp 17063 17071
spec 4890 2713 4910
spec 17072 3193 17073
= 1 2713
refl 2713
law 17076
subst 17075 2713 51 2717 17077
subst 305 51 51 4941 6027
subst 4838 51 2713 17078 17079
mp 17063 17074 17080
= 16663 17056
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
all 17086
imp 17087 89
spec 16679 2713 16680
spec 16796 0 16797
mp 305 17090 1127
mp 17088 17089 17091
mp 17055 17081 17092
mp 17045 17047 17093
mp 400 1127 17094
intro 17095
dne 17096
intro 17097
mp 422 1127 17098
intro 17099
mp 306 17038 17100
intro 17101
dne 17102
intro 17103
mp 315 17104 16814
mp 422 1127 17105
intro 17106
= 4824 403
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
spec 16942 5587 16943
mp 16582 17115 1127
+ 0 51
+ 17117 286
= 17118 403
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
+ 17117 288
= 4824 17126
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
= 17118 912
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 4838
imp 17133 17141
spec 4890 17117 4910
spec 17142 5587 17143
= 1 17117
spec 3 51 1127
refl 17117
law 17147
subst 17145 17117 51 17146 17148
subst 4838 51 17117 17149 17079
mp 17133 17144 17150
= 16759 17126
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
spec 16784 17117 16785
spec 16905 51 16906
mp 296 17160 1127
mp 17158 17159 17161
mp 17125 17151 17162
mp 17114 17116 17163
mp 410 1127 17164
intro 17165
dne 17166
intro 17167
intro 17168
mp 422 1127 17169
intro 17170
mp 297 17107 17171
intro 17172
dne 17173
intro 17174
mp 316 17175 16920
mp 422 1127 17176
intro 17177
mp 16583 16926 17178
intro 17179
dne 17180
intro 17181
mp 16575 1127 1127
mp 16591 17182 17183
mp 422 1127 17184
intro 17185
= 2626 403
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
= 3677 289
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
= 2626 912
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 17207 4904
imp 17200 17208
spec 16618 0 16619
spec 17209 5587 17210
mp 16574 17211 1127
+ 5581 286
= 17213 403
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
+ 5581 288
= 2626 17221
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
= 17213 912
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 17235 17207
imp 17228 17236
= 2626 4880
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 919 17207
imp 17244 17245
all 17246
spec 4908 0 4909
spec 17247 5581 17248
spec 17237 5587 17249
= 1 5581
subst 17251 5581 2630 5592 5590
subst 2681 2630 5581 17252 2731
+ 274 288
= 287 17254
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
+ 0 5052
= 17262 17254
imp 17263 89
all 17264
imp 17265 89
= 2626 17254
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
spec 17271 51 1127
+ 274 5039
= 17262 17273
spec 17264 0 1127
= 17262 1
= 1 17273
= 17273 1
+ 2630 5039
= 17279 5010
refl 17279
law 17281
subst 17280 5039 0 5105 17282
= 17273 5109
refl 17273
law 17285
subst 17284 274 2630 2731 17286
subst 17278 17279 5018 17283 17287
subst 17278 5018 2630 5022 17288
subst 17277 17273 2630 17289 17286
+ 0 2630
spec 3 2630 1127
= 17262 2
refl 17262
law 17294
subst 17293 5052 2630 5085 17295
subst 17276 17291 2630 17292 17296
subst 17276 2630 17273 17290 17297
mp 17274 17275 17298
intro 17299
mp 17266 17272 17300
intro 17301
subst 17261 0 0 7447 17302
subst 17207 274 5581 17253 17303
mp 17228 17250 17304
= 16759 17221
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
spec 16784 5581 16785
spec 16692 51 16706
mp 314 17314 1127
mp 17312 17313 17315
mp 17220 17305 17316
mp 17193 17212 17317
mp 410 1127 17318
intro 17319
dne 17320
intro 17321
intro 17322
intro 17323
mp 314 17324 16717
mp 422 1127 17325
intro 17326
= 2626 413
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
spec 17209 16825 17210
mp 16574 17335 1127
+ 5597 286
= 17337 413
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
+ 5597 288
= 2626 17345
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
= 17337 912
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 17359 17207
imp 17352 17360
spec 17247 5597 17248
spec 17361 16825 17362
= 1 5597
subst 17364 5597 2630 5604 5603
subst 2681 2630 5597 17365 2731
subst 17207 274 5597 17366 17303
mp 17352 17363 17367
= 16869 17345
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
spec 16894 5597 16895
spec 16796 273 16797
mp 305 17377 1127
mp 17375 17376 17378
mp 17344 17368 17379
mp 17334 17336 17380
intro 17381
intro 17382
mp 422 1127 17383
intro 17384
mp 306 17327 17385
intro 17386
dne 17387
intro 17388
mp 315 17389 16814
mp 422 1127 17390
intro 17391
= 2626 393
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
spec 17209 3193 17210
mp 16574 17400 1127
+ 0 0
+ 17402 286
= 17403 393
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
+ 17402 288
= 2626 17411
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
= 17403 912
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 17207
imp 17418 17426
spec 17247 17402 17248
spec 17427 3193 17428
= 1 17402
add0 0
law 17431
refl 17402
law 17433
subst 17430 17402 0 17432 17434
+ 0 5039
= 17436 289
imp 17437 89
all 17438
imp 17439 89
= 2626 289
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
spec 17445 0 1127
= 17436 17436
spec 17438 0 1127
refl 17436
law 17449
mp 17447 17448 17450
intro 17451
mp 17440 17446 17452
intro 17453
subst 296 0 0 7447 17454
subst 17207 0 17402 17435 17455
mp 17418 17429 17456
= 16663 17411
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
spec 16679 17402 16680
spec 16905 0 16906
mp 296 17466 1127
mp 17464 17465 17467
mp 17410 17457 17468
mp 17399 17401 17469
mp 400 1127 17470
intro 17471
dne 17472
intro 17473
mp 422 1127 17474
intro 17475
mp 297 17392 17476
intro 17477
dne 17478
intro 17479
mp 316 17480 16920
mp 422 1127 17481
intro 17482
mp 16575 17186 17483
intro 17484
dne 17485
intro 17486
spec 316 5 1127
mp 16592 17487 17488
gen 17489
gen 17490
mp 424 16567 17491
intro 17492
+ 523 938
= 17494 483
imp 17495 89
all 17496
imp 17497 89
spec 16056 5 1127
spec 17496 1 1127
= 17494 1
+ 320 17
+ 15457 117
= 17503 1
+ 322 17
+ 6763 117
= 17506 1
= 1 16035
= 16035 1
= 16035 7321
refl 378
law 17511
subst 17510 377 427 3335 17512
subst 17509 428 16248 16272 17513
subst 17509 16248 16244 16268 17514
subst 17508 378 16244 17515 17512
+ 15529 17
+ 15531 117
= 17518 1
+ 14534 377
+ 15490 481
= 17521 15569
refl 17520
law 17523
subst 17522 377 427 3335 17524
+ 15531 1
+ 15490 133
= 17526 17527
+ 15782 1
+ 7747 8
= 17529 17530
all 17531
spec 23 14534 1127
spec 17532 117 17533
spec 17528 17 17534
subst 17519 17520 16244 17525 17535
= 17506 3233
refl 17505
law 17538
subst 17537 322 15529 15589 17539
subst 17507 17517 16244 17536 17540
subst 17507 16244 378 17516 17541
= 17503 3233
refl 17502
law 17544
subst 17543 320 322 1127 17545
subst 17504 17505 378 17542 17546
= 1 17503
+ 15603 17
+ 15605 117
= 17550 1
+ 14468 138
+ 7746 523
= 17553 14681
refl 17552
law 17555
subst 17554 138 425 3195 17556
+ 15605 1
+ 7746 1050
= 17558 17559
+ 15829 1
+ 7751 8
= 17561 17562
all 17563
spec 23 14468 1127
spec 17564 132 17565
spec 17560 17 17566
subst 17551 17552 16286 17557 17567
subst 17543 320 15603 15654 17545
subst 17504 17549 16286 17568 17569
subst 17548 17502 16286 17570 17545
+ 1 938
= 17494 17572
refl 376
law 17574
subst 17573 138 425 3195 17575
subst 17501 426 16297 16313 17576
subst 17501 16297 16286 16309 17577
subst 17501 16286 17502 17571 17578
subst 17501 17502 378 17547 17579
mp 379 17500 17580
intro 17581
mp 17498 17499 17582
intro 17583
mp 16058 1127 17584
intro 17585
gen 17586
mp 325 1127 17587
intro 17588
dne 17589
mp 16049 1127 17590
intro 17591
gen 17592
mp 328 1127 17593
intro 17594
dne 17595
intro 17596
gen 17597
gen 17598
gen 17599
gen 17600
mp 390 17493 17601
intro 17602
= 330 6338
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
+ 318 482
= 6763 17611
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
spec 17616 1 1127
= 355 353
spec 17605 5 1127
+ 132 1721
= 1 17622
refl 353
law 17624
subst 17623 353 355 1127 17625
mp 17620 17621 17626
intro 17627
mp 17607 17619 17628
intro 17629
mp 17618 1127 17630
intro 17631
gen 17632
mp 358 1127 17633
intro 17634
dne 17635
mp 17610 1127 17636
intro 17637
gen 17638
mp 361 1127 17639
intro 17640
dne 17641
intro 17642
gen 17643
gen 17644
gen 17645
mp 375 17603 17646
intro 17647
= 480 6348
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
+ 132 448
= 446 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
+ 318 445
= 17664 17656
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
+ 318 543
= 541 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
+ 443 9474
= 14331 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
* 539 138
+ 444 17687
= 17688 17671
imp 17689 89
all 17690
imp 17691 89
spec 17684 140 1127
* 444 140
+ 443 17694
* 444 25
+ 132 17696
= 17695 17697
spec 17690 25 1127
= 17688 1
+ 16527 445
+ 444 752
+ 17702 931
= 17703 1
+ 318 927
+ 17705 445
+ 443 941
+ 17707 931
= 17708 1
+ 17664 927
+ 443 931
+ 17711 941
= 17712 1
+ 17656 927
+ 552 941
= 17715 1
+ 7747 132
+ 9416 17717
* 539 140
+ 318 17719
= 1 17720
= 17720 1
+ 9416 7747
+ 132 17723
* 5 539
+ 17725 7752
+ 318 17726
= 17727 1
+ 132 7747
+ 9416 17729
+ 318 7752
+ 17725 17731
+ 17725 1
= 17732 17733
spec 2009 7747 2010
refl 17730
law 17736
subst 17734 17729 17717 17735 17737
+ 318 17733
+ 17725 1050
= 17739 17740
spec 2612 9416 2613
spec 17741 7747 17742
subst 17728 17730 17718 17738 17743
= 17720 1050
= 17719 1
* 444 42
* 539 875
= 17748 1
+ 448 927
+ 540 941
= 17751 1
+ 9416 927
+ 17725 941
= 17754 17733
refl 17753
law 17756
subst 17755 927 7747 9410 17757
= 17751 9414
spec 9408 1 9409
refl 17750
law 17761
subst 17759 448 9416 17760 17762
subst 17752 17753 17723 17758 17763
spec 10692 1 10693
spec 10828 17 17765
subst 17749 17750 17723 17764 17766
= 17719 543
refl 17696
law 17769
subst 17768 25 42 4175 17770
subst 17746 17747 17723 17767 17771
refl 17697
law 17773
subst 17745 17696 17723 17772 17774
subst 17722 17724 17718 17744 17775
subst 17721 17697 17718 17776 17774
+ 9416 132
+ 17778 7747
+ 17725 318
+ 17780 7752
= 17781 1
+ 17780 1
= 17783 17740
+ 7749 5
+ 17785 1
+ 7749 8
= 17786 17787
all 17788
spec 23 9416 1127
spec 17789 132 17790
spec 17784 7747 17791
subst 17782 17730 17718 17738 17792
+ 17778 927
+ 17780 941
= 17795 17783
refl 17794
law 17797
subst 17796 927 7747 9410 17798
= 17715 9414
= 552 1
+ 132 9416
spec 2009 9416 2010
= 552 1050
refl 17656
law 17805
subst 17804 448 9416 17760 17806
subst 17801 17802 17778 17803 17807
refl 17714
law 17809
subst 17800 17656 17778 17808 17810
subst 17716 17794 17779 17799 17811
subst 17716 17779 17718 17793 17812
subst 17716 17718 17697 17777 17813
= 17712 9414
refl 17710
law 17816
subst 17815 17664 17656 1127 17817
subst 17713 17714 17697 17814 17818
* 5 444
+ 7747 318
+ 17820 17821
= 1 17712
+ 17820 318
+ 17824 7747
+ 7748 443
+ 17826 7752
= 17827 1
+ 318 7747
+ 17820 17829
+ 443 7752
+ 7748 17831
+ 7748 1
= 17832 17833
spec 2060 7747 2061
refl 17830
law 17836
subst 17834 17829 17821 17835 17837
+ 17826 1
+ 7748 2059
= 17839 17840
+ 7753 5
+ 17842 1
+ 7753 8
= 17843 17844
all 17845
spec 23 17820 1127
spec 17846 318 17847
spec 17841 7747 17848
subst 17828 17830 17822 17838 17849
+ 17824 927
+ 17826 941
= 17852 17839
refl 17851
law 17854
subst 17853 927 7747 9410 17855
= 17711 1
+ 318 17820
spec 2060 17820 2061
= 17711 2059
spec 9408 5 9409
refl 17664
law 17862
subst 17860 445 17820 17861 17863
subst 17857 17858 17824 17859 17864
subst 17815 17664 17824 17865 17817
subst 17713 17851 17825 17856 17866
subst 17713 17825 17822 17850 17867
subst 17823 17710 17822 17868 17817
+ 17821 17820
+ 7752 443
+ 17871 7748
= 17872 1
+ 7747 17824
+ 7752 17833
+ 7748 7864
= 17875 17876
spec 9639 17820 9640
spec 17877 318 17878
+ 7747 17858
+ 443 7748
+ 7752 17881
= 17882 7864
refl 17880
law 17884
subst 17883 17858 17824 17859 17885
+ 17871 1
+ 7752 2059
= 17887 17888
spec 8921 318 8922
spec 17889 17820 17890
subst 17873 17880 17874 17886 17891
subst 17873 17874 17822 17879 17892
+ 17821 445
+ 17871 931
= 17895 17887
refl 17894
law 17897
subst 17896 445 17820 17861 17898
+ 1 931
= 17708 17900
= 17707 1
= 17707 2059
refl 17705
law 17904
subst 17903 927 7747 9410 17905
subst 17902 17829 17821 17835 17906
refl 17706
law 17908
subst 17901 17705 17821 17907 17909
subst 17709 17894 17870 17899 17910
subst 17709 17870 17822 17893 17911
subst 17709 17822 17710 17869 17912
subst 17709 17710 17697 17819 17913
= 17703 17900
refl 17701
law 17916
subst 17915 16527 17705 1127 17917
subst 17704 17706 17697 17914 17918
+ 7751 443
+ 17820 17920
= 1 17703
+ 17920 17820
+ 7756 444
+ 17924 7748
= 17925 1
+ 17820 443
+ 7751 17927
+ 7756 17833
+ 7748 8025
= 17929 17930
spec 8032 17820 8033
spec 17931 443 17932
+ 443 17820
+ 7751 17934
+ 444 7748
+ 7756 17936
= 17937 8025
spec 4505 17820 4506
refl 17935
law 17940
subst 17938 17934 17927 17939 17941
+ 17924 1
+ 7756 2543
= 17943 17944
spec 8855 443 8856
spec 17945 17820 17946
subst 17926 17935 17928 17942 17947
subst 17926 17928 17921 17933 17948
+ 17920 445
+ 17924 931
= 17951 17943
refl 17950
law 17953
subst 17952 445 17820 17861 17954
= 17702 1
+ 443 7751
spec 4505 7751 4506
= 17702 2543
refl 16527
law 17960
subst 17959 937 7751 10363 17961
subst 17956 17957 17920 17958 17962
subst 17915 16527 17920 17963 17917
subst 17704 17950 17923 17955 17964
subst 17704 17923 17921 17949 17965
subst 17922 17701 17921 17966 17917
+ 17820 7751
+ 443 17968
+ 444 13231
= 17970 1
+ 17820 17957
+ 444 7756
+ 7748 17973
= 17974 17833
refl 17972
law 17976
subst 17975 17957 17920 17958 17977
+ 444 17833
+ 7748 2543
= 17979 17980
spec 4517 17820 4518
spec 17981 7751 17982
subst 17971 17972 17921 17978 17983
= 17688 2543
= 17687 1
* 444 875
= 13256 1
+ 445 937
= 13266 1
+ 17820 937
= 13269 17833
refl 17991
law 17993
subst 17992 937 7751 10363 17994
+ 1 752
= 13266 17996
refl 17989
law 17998
subst 17997 445 17820 17861 17999
subst 17990 17991 17968 17995 18000
* 539 25
+ 931 543
= 18002 18003
spec 10692 5 10693
spec 18004 117 18005
subst 17988 17989 17968 18001 18006
= 17687 543
refl 17694
law 18009
subst 18008 140 875 4334 18010
subst 17986 17987 17968 18007 18011
refl 17695
law 18013
subst 17985 17694 17968 18012 18014
subst 17700 17969 17921 17984 18015
subst 17700 17921 17701 17967 18016
subst 17700 17701 17697 17919 18017
mp 17698 17699 18018
intro 18019
mp 17692 17693 18020
intro 18021
mp 17686 1127 18022
intro 18023
gen 18024
mp 17667 1127 18025
intro 18026
dne 18027
mp 17678 1127 18028
intro 18029
gen 18030
mp 17670 1127 18031
intro 18032
dne 18033
mp 17663 1127 18034
intro 18035
gen 18036
mp 325 1127 18037
intro 18038
dne 18039
mp 17655 1127 18040
intro 18041
gen 18042
mp 328 1127 18043
intro 18044
dne 18045
intro 18046
intro 18047
gen 18048
gen 18049
gen 18050
gen 18051
mp 351 17648 18052
intro 18053
+ 286 1
= 18055 17
imp 18056 89
imp 278 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
spec 268 1 1127
spec 267 274 18065
mp 4818 18066 5607
imp 17200 89
imp 16940 89
imp 18069 16606
imp 18068 18070
+ 117 5039
= 18072 307
imp 18073 89
all 18074
imp 18075 89
spec 16604 0 1127
+ 17 5039
= 18078 5637
spec 18074 5 1127
= 18072 1
+ 2280 5
= 18082 1
+ 286 273
+ 2280 273
= 18085 1
+ 51 2595
+ 51 18087
+ 273 2280
= 1 18089
= 18089 1
+ 2629 2595
spec 2685 2595 2691
+ 2629 2280
= 18094 2683
refl 16730
law 18096
subst 18095 286 2595 2952 18097
= 18089 3124
refl 5637
law 18100
subst 18099 273 2629 2726 18101
subst 18091 16730 18092 18098 18102
subst 18091 18092 18088 18093 18103
subst 18090 5637 18088 18104 18101
+ 2595 2629
+ 2882 2629
= 18107 1
+ 51 2594
+ 51 18109
+ 5 18110
+ 51 2881
+ 51 18112
+ 17 18113
= 18114 1
+ 5 18109
+ 51 18116
+ 17 18112
+ 51 18118
= 18119 221
+ 17 221
+ 51 25
= 18121 18122
spec 2166 51 2167
spec 18123 2594 18124
refl 18117
law 18126
subst 18120 18116 18087 18125 18127
spec 18123 18109 18124
subst 18115 18117 18088 18128 18129
+ 2594 2629
+ 5 18131
+ 2881 2629
+ 17 18133
= 18134 25
= 18133 1
+ 51 2658
+ 5 18137
+ 51 16787
+ 17 18139
= 18140 1
+ 5 2658
+ 51 18142
+ 17 16787
+ 51 18144
= 18145 221
spec 18123 5 18124
refl 18143
law 18148
subst 18146 18142 18109 18147 18149
spec 18123 2658 18124
subst 18141 18143 18110 18150 18151
+ 5 2629
+ 5 18153
+ 17 2629
+ 17 18155
= 18156 25
= 18155 1
+ 5 51
+ 51 18159
+ 51 402
= 18161 221
spec 6318 51 7054
refl 18160
law 18164
subst 18162 18159 2658 18163 18165
spec 18123 51 18124
subst 18158 18160 18137 18166 18167
refl 18154
law 18169
subst 18157 18153 18137 18168 18170
spec 4060 2629 4061
subst 18136 18154 18138 18171 18172
subst 18136 18138 18110 18152 18173
refl 18132
law 18175
subst 18135 18131 18110 18174 18176
spec 4069 2629 4070
subst 18108 18132 18111 18177 18178
subst 18108 18111 18088 18130 18179
+ 2595 273
+ 2882 273
= 18182 2906
refl 18181
law 18184
subst 18183 273 2629 2726 18185
= 18085 16825
refl 18084
law 18188
subst 18187 286 2595 2952 18189
subst 18086 18181 18106 18186 18190
subst 18086 18106 18088 18180 18191
subst 18086 18088 5637 18105 18192
+ 2280 1
= 18194 18085
subst 6451 1 273 1127 6464
subst 18195 273 1 18196 18189
subst 18083 18084 5637 18193 18197
= 1 18082
refl 18055
law 18200
subst 18199 18055 17 1127 18201
subst 6676 18055 5637 18198 18202
= 18072 118
refl 18078
law 18205
subst 18204 5039 0 5105 18206
subst 18081 392 17 6691 18207
subst 18081 17 5637 18203 18208
mp 18079 18080 18209
intro 18210
mp 18076 18077 18211
intro 18212
intro 18213
intro 18214
intro 18215
mp 280 1127 1127
mp 281 18216 18217
mp 18071 1127 18218
intro 18219
= 18072 298
imp 18221 89
all 18222
imp 18223 89
spec 16938 0 1127
= 18078 4824
spec 18222 5 1127
+ 286 51
+ 2280 51
= 18229 1
+ 51 2280
= 1 18231
= 18231 221
refl 4824
law 18234
subst 18233 286 2595 2952 18235
subst 18232 4824 18087 18236 18235
+ 2595 51
+ 2882 51
= 18239 1
+ 2594 51
+ 5 18241
+ 2881 51
+ 17 18243
= 18244 25
= 18243 1
+ 5 18159
+ 17 402
= 18248 25
refl 18247
law 18250
subst 18249 18159 2658 18163 18251
spec 4060 51 4061
subst 18246 18247 18142 18252 18253
subst 18246 18142 18109 18147 18254
refl 18242
law 18256
subst 18245 18241 18109 18255 18257
spec 4069 51 4070
subst 18240 18242 18116 18258 18259
subst 18240 18116 18087 18125 18260
= 18229 5587
refl 18228
law 18263
subst 18262 286 2595 2952 18264
subst 18230 18238 18087 18261 18265
subst 18230 18087 4824 18237 18266
= 18194 18229
subst 6451 1 51 1127 6464
subst 18268 51 1 18269 18264
subst 18083 18228 4824 18267 18270
subst 6676 18055 4824 18271 18202
subst 18081 17 4824 18272 18208
mp 18226 18227 18273
intro 18274
mp 18224 18225 18275
intro 18276
mp 16940 1127 18277
intro 18278
dne 18279
intro 18280
intro 18281
mp 18071 1127 18282
intro 18283
mp 280 18220 18284
intro 18285
dne 18286
intro 18287
mp 197 1127 1127
mp 282 18288 18289
mp 18071 1127 18290
intro 18291
= 18072 289
imp 18293 89
all 18294
imp 18295 89
spec 17198 0 1127
= 18078 2626
spec 18294 5 1127
+ 286 0
+ 2280 0
= 18301 1
+ 0 2280
= 1 18303
= 18303 1
+ 0 2595
spec 3 2595 1127
= 18303 2
refl 2626
law 18309
subst 18308 286 2595 2952 18310
subst 18305 18306 2595 18307 18311
subst 18304 2626 2595 18312 18310
= 18301 3193
refl 18300
law 18315
subst 18314 286 2595 2952 18316
subst 18302 2901 2595 2903 18317
subst 18302 2595 2626 18313 18318
= 18194 18301
subst 18320 0 1 6684 18316
subst 18083 18300 2626 18319 18321
subst 6676 18055 2626 18322 18202
subst 18081 17 2626 18323 18208
mp 18298 18299 18324
intro 18325
mp 18296 18297 18326
intro 18327
mp 17200 1127 18328
intro 18329
dne 18330
intro 18331
mp 18071 1127 18332
intro 18333
mp 197 18292 18334
intro 18335
dne 18336
intro 18337
spec 284 1 1127
mp 278 18339 1127
mp 283 18338 18340
intro 18341
mp 18056 1127 1127
intro 18343
intro 18344
mp 18058 1127 18345
intro 18346
dne 18347
mp 18056 18342 18348
intro 18349
mp 278 1127 1127
intro 18351
intro 18352
mp 18058 1127 18353
intro 18354
dne 18355
mp 278 18350 18356
intro 18357
mp 18059 18358 1127
mp 18071 1127 18359
intro 18360
gen 18361
mp 18061 1127 18362
intro 18363
dne 18364
mp 16592 1127 18365
intro 18366
gen 18367
mp 18064 18067 18368
intro 18369
dne 18370
gen 18371
mp 317 18054 18372
intro 18373
= 4819 5
imp 18375 89
all 18376
imp 18377 89
= 8 273
imp 18379 89
all 18380
imp 18381 89
spec 218 273 7400
spec 271 1 1127
spec 270 273 18384
mp 278 18385 1127
mp 18382 18383 18386
imp 4839 89
imp 18388 18378
imp 225 18389
spec 215 51 1127
spec 18390 1 18391
mp 225 18392 7451
subst 279 51 1 1127 4941
mp 279 1127 18394
intro 18395
mp 18388 18393 18396
mp 18378 18387 18397
intro 18398
intro 18399
mp 283 1127 18400
intro 18401
mp 279 1127 1127
intro 18403
dne 18404
intro 18405
intro 18406
mp 283 1127 18407
intro 18408
mp 280 18402 18409
intro 18410
dne 18411
mp 283 1127 18412
intro 18413
mp 196 1127 1127
intro 18415
dne 18416
intro 18417
mp 283 1127 18418
intro 18419
mp 197 18414 18420
intro 18421
dne 18422
intro 18423
gen 18424
mp 285 18374 18425
intro 18426
+ 402 1
= 18428 18159
imp 18429 89
all 18430
imp 18431 89
= 3175 18
imp 18433 89
all 18434
imp 18435 89
imp 18436 6488
all 18437
spec 171 5 1127
spec 18438 1 18439
spec 169 51 18440
= 174 18159
imp 18442 89
all 18443
imp 18444 89
= 18428 173
imp 18446 89
all 18447
imp 18448 89
+ 16767 1
= 18450 233
imp 18451 89
all 18452
imp 18453 89
= 18450 5
imp 18455 89
all 18456
imp 18457 89
imp 6298 18458
imp 18454 18459
+ 132 51
+ 18461 1
= 18462 17
imp 18463 89
all 18464
imp 18465 89
= 18462 5
imp 18467 89
all 18468
imp 18469 89
imp 113 18470
imp 18466 18471
all 18472
spec 130 18159 1127
spec 18473 6 18474
spec 18460 5587 18475
= 18159 6
= 402 1
imp 18478 18458
spec 115 18159 1127
spec 18479 6 18480
= 1 173
= 173 1
= 1 402
s 2025
s 392
= 18486 198
refl 18485
law 18488
subst 18487 2025 5 2027 18489
addS 5 0
law 18491
subst 18478 18485 6 18490 18492
refl 18159
law 18494
subst 18484 18159 6 18493 18495
subst 18483 18159 2658 18163 18496
refl 6
law 18498
subst 18482 6 2658 18497 18499
subst 18478 2658 6 18500 18163
mp 18477 18481 18501
mp 18449 18476 18502
= 7 18159
imp 18504 89
all 18505
imp 18506 89
= 6265 173
imp 18508 89
all 18509
imp 18510 89
imp 191 6298
imp 18511 18512
spec 6313 198 6314
spec 18513 5587 18514
mp 178 18515 1127
= 198 5587
= 6 1
imp 18518 191
spec 115 198 1127
spec 18519 5587 18520
= 1 18159
spec 15 1 1127
spec 14 51 18523
refl 5587
law 18525
subst 18522 5587 221 18524 18526
= 18159 1
s 3193
= 18485 198
refl 18529
law 18531
subst 18530 3193 1 14077 18532
addS 1 0
law 18534
subst 18528 18529 198 18533 18535
subst 18522 5587 198 18536 18526
subst 18518 5587 221 18524 18537
subst 18518 221 5587 18527 18538
mp 18517 18521 18539
mp 18507 18516 18540
mp 18445 18503 18541
mp 18432 18441 18542
intro 18543
gen 18544
gen 18545
mp 272 18427 18546
intro 18547
spec 226 1 1127
mp 225 18549 1127
= 7 132
imp 18551 89
all 18552
imp 18553 89
= 7409 132
imp 18555 89
imp 18554 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
= 256 318
imp 18565 89
imp 255 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
= 1 17
refl 5
law 18576
subst 18575 5 198 1127 18577
= 7 173
imp 18579 89
all 18580
imp 18581 89
* 173 1
+ 18583 5
= 18584 132
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 18582 18589
imp 18590 89
imp 18591 89
all 18592
spec 250 1 1127
spec 249 17 18594
= 7 6301
imp 18596 89
all 18597
imp 18598 89
* 233 5
+ 18600 1
= 18601 318
imp 18602 89
imp 18599 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
s 318
= 7 18612
imp 18613 89
all 18614
imp 18615 89
* 6301 5
+ 18617 1
= 18618 443
imp 18619 89
imp 18616 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
spec 18626 1 1127
= 174 233
imp 18630 89
all 18631
imp 18632 89
imp 18633 18586
imp 18634 89
spec 18606 5 1127
mp 18633 1127 1127
mp 18585 18637 1127
intro 18638
mp 18635 18636 18639
intro 18640
mp 18608 18629 18641
intro 18642
mp 18628 1127 18643
intro 18644
gen 18645
mp 18587 1127 18646
intro 18647
dne 18648
intro 18649
mp 18588 1127 1127
intro 18651
intro 18652
mp 18590 1127 18653
intro 18654
dne 18655
mp 18588 18650 18656
intro 18657
mp 18582 1127 1127
intro 18659
intro 18660
mp 18590 1127 18661
intro 18662
dne 18663
mp 18582 18658 18664
intro 18665
mp 18591 18666 1127
mp 18611 1127 18667
intro 18668
gen 18669
mp 18593 18595 18670
intro 18671
dne 18672
subst 18574 198 5 18578 18673
mp 18564 1127 18674
intro 18675
gen 18676
mp 201 18550 18677
intro 18678
dne 18679
intro 18680
gen 18681
gen 18682
mp 269 18548 18683
intro 18684
= 239 173
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 237 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 249 18695
all 18696
= 18584 0
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18582 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
ind 249
+ 58 0
= 18709 0
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
imp 231 18714
imp 18715 89
spec 18705 0 1127
spec 231 1 1127
mp 231 1127 18718
* 198 0
+ 18720 0
= 18721 0
spec 18711 0 1127
* 6 0
+ 18724 0
= 18725 1
mul0 198
law 18727
add0 18720
law 18729
subst 18726 18720 0 18728 18730
mp 18722 18723 18731
intro 18732
mp 18713 18719 18733
intro 18734
mp 18716 18717 18735
intro 18736
mp 18707 18708 18737
* 6301 1
+ 18739 5
= 18740 233
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
imp 18599 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
mp 243 1127 1127
intro 18751
intro 18752
mp 245 1127 18753
intro 18754
dne 18755
* 18612 1
+ 18757 5
= 18758 6301
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 18616 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
= 6 233
imp 18769 89
s 173
+ 18771 1
= 18772 6301
imp 18773 89
all 18774
imp 18775 89
+ 18739 173
= 18777 233
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 18776 18782
imp 18783 89
spec 18766 6 1127
= 174 6301
imp 18786 89
all 18787
imp 18788 89
imp 18483 89
s 233
+ 18791 1
= 18792 5
imp 18793 89
all 18794
imp 18795 89
imp 18790 18796
imp 6298 18797
spec 215 6 1127
spec 18798 233 18799
mp 18789 18800 1127
mp 18770 18801 1127
mp 18776 1127 18802
+ 238 6
= 18804 173
spec 18779 1 1127
+ 18617 173
= 18807 1
s 239
+ 18617 17
s 18810
= 18811 198
refl 18809
law 18813
subst 18812 239 17 1127 18814
addS 238 5
law 18816
subst 18808 18809 173 18815 18817
mp 18805 18806 18818
intro 18819
mp 18781 18803 18820
intro 18821
mp 18784 18785 18822
intro 18823
mp 18768 1127 18824
intro 18825
= 221 6301
imp 18827 89
all 18828
imp 18829 89
+ 18739 0
= 18831 233
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 18830 18836
imp 18837 89
spec 18766 0 1127
spec 231 117 1127
mp 18830 1127 18840
* 233 198
+ 18842 0
= 18843 173
spec 18833 198 1127
* 6301 6
+ 18846 0
= 18847 1
+ 238 233
+ 18617 6301
= 18850 1
+ 64 1
+ 64 173
= 18852 18853
= 1 6301
subst 18482 6 233 1127 18499
refl 233
law 18857
subst 18855 233 6 18856 18858
+ 58 6
refl 18860
law 18861
subst 18854 6 233 18859 18862
subst 18851 18804 173 18818 18863
mulS 233 1
law 18865
add0 18842
law 18867
subst 18848 18842 18849 18866 18868
subst 18848 18849 173 18864 18869
mp 18844 18845 18870
intro 18871
mp 18835 18841 18872
intro 18873
mp 18838 18839 18874
intro 18875
mp 18768 1127 18876
intro 18877
mp 18770 18826 18878
intro 18879
dne 18880
mp 18768 1127 18881
intro 18882
gen 18883
mp 242 18756 18884
intro 18885
dne 18886
intro 18887
mp 237 1127 1127
intro 18889
intro 18890
mp 245 1127 18891
intro 18892
dne 18893
mp 237 18888 18894
mp 18750 1127 18895
intro 18896
gen 18897
mp 248 1127 18898
intro 18899
dne 18900
intro 18901
gen 18902
mp 18697 18738 18903
gen 18904
mp 251 18685 18905
intro 18906
imp 102 231
spec 180 0 1127
spec 18908 1 18909
mp 102 18910 7403
gen 18911
mp 232 18907 18912
intro 18913
spec 203 1 1127
spec 4807 1 4808
mp 225 18916 1127
mp 4805 18917 6684
intro 18918
mp 197 18915 18919
intro 18920
gen 18921
mp 227 18914 18922
intro 18923
spec 6313 1 6314
spec 6378 5 18925
imp 6260 89
imp 18927 6298
imp 126 18928
spec 215 5 1127
spec 18929 1 18930
mp 113 18931 1127
mp 192 18932 1127
mp 191 18926 18933
mp 209 18934 1127
mp 6402 6403 18935
intro 18936
dne 18937
intro 18938
intro 18939
gen 18940
gen 18941
mp 220 18924 18942
intro 18943
mp 197 18915 1127
= 6302 117
imp 18946 89
all 18947
imp 18948 89
spec 18947 1 1127
+ 6301 5
= 18951 1
= 1 138
refl 140
law 18954
subst 18953 140 17 1127 18955
subst 7078 17 140 18956 7080
= 18951 133
+ 51 3233
+ 117 198
+ 132 6
= 1 18961
= 18961 1
+ 117 221
+ 132 2658
= 18965 1
+ 51 118
+ 51 441
= 18968 221
refl 18967
law 18970
subst 18969 118 3233 3462 18971
+ 132 221
+ 51 133
= 18973 18974
spec 3087 51 3088
spec 18975 1 18976
subst 18966 18967 18959 18972 18977
= 18961 133
refl 18960
law 18980
subst 18979 198 221 18538 18981
subst 18963 18964 18959 18978 18982
subst 18962 18960 18959 18983 18981
+ 51 117
+ 18985 1
+ 51 132
+ 18987 5
= 18988 1
+ 18987 1
= 18990 18974
spec 2689 117 2690
spec 18991 1 18992
subst 18989 18967 18959 18972 18993
= 18951 13
= 6301 1
spec 3333 51 3334
= 1 18461
= 18461 1
s 675
s 6837
= 19001 198
refl 19000
law 19003
subst 19002 675 117 4139 19004
addS 117 0
law 19006
subst 18999 19000 233 19005 19007
refl 16767
law 19009
subst 18998 16767 233 19008 19010
subst 18996 16767 18985 18997 19011
refl 6265
law 19013
subst 18995 233 18985 19012 19014
subst 18952 18986 18959 18994 19015
subst 18952 18959 18960 18984 19016
subst 18958 198 5 18578 19017
subst 18952 140 17 18957 19018
mp 6373 18950 19019
intro 19020
mp 18949 1127 19021
intro 19022
gen 19023
mp 201 18945 19024
intro 19025
dne 19026
mp 6376 1127 19027
intro 19028
= 117 118
subst 19030 0 1 6684 6692
subst 6676 25 5 1127 19031
mp 37 1127 19032
intro 19033
dne 19034
mp 6376 1127 19035
intro 19036
mp 197 19029 19037
intro 19038
dne 19039
mp 6376 1127 19040
intro 19041
gen 19042
mp 112 1127 19043
intro 19044
dne 19045
intro 19046
intro 19047
gen 19048
gen 19049
mp 216 18944 19050
intro 19051
imp 191 89
= 8 173
imp 19054 89
all 19055
imp 19056 89
imp 19053 19057
all 19058
imp 211 19059
all 19060
imp 102 89
imp 19062 803
all 19063
ind 211
mp 102 1127 7403
intro 19066
dne 19067
intro 19068
gen 19069
mp 19064 19065 19070
= 25 233
imp 19072 89
all 19073
imp 19074 89
= 8 6301
imp 19076 89
all 19077
imp 19078 89
spec 180 1 1127
spec 179 17 19080
imp 6294 89
= 8 132
imp 19083 89
all 19084
imp 19085 89
imp 19082 19086
spec 19087 1 1127
= 6302 6
imp 19089 89
all 19090
imp 19091 89
imp 6294 19092
spec 180 17 1127
spec 19093 1 19094
mp 126 19095 1127
subst 6310 198 5 18578 19096
mp 6376 1127 19097
intro 19098
mp 6434 19088 19099
mp 6259 19081 19100
subst 19079 198 5 18578 19101
mp 19075 1127 19102
intro 19103
gen 19104
mp 201 18945 19105
intro 19106
dne 19107
mp 19057 1127 19108
intro 19109
= 8 233
imp 19111 89
all 19112
imp 19113 89
spec 102 6 1127
subst 19114 0 1 6684 19115
mp 19057 1127 19116
intro 19117
mp 197 19110 19118
intro 19119
dne 19120
intro 19121
gen 19122
intro 19123
gen 19124
mp 19061 19071 19125
mp 212 19052 19126
intro 19127
= 198 0
imp 19129 89
= 6 198
imp 19131 89
all 19132
imp 19133 89
imp 19130 19134
imp 203 19135
all 19136
= 0 0
imp 19138 89
= 0 198
imp 19140 89
all 19141
imp 19142 89
imp 19139 19143
ind 203
mp 19138 1127 7447
intro 19146
dne 19147
intro 19148
mp 19144 19145 19149
= 198 198
spec 19132 1 1127
refl 198
law 19153
mp 19151 19152 19154
intro 19155
intro 19156
intro 19157
gen 19158
mp 19137 19150 19159
mp 204 19128 19160
intro 19161
mp 191 18926 1127
spec 115 1 1127
spec 114 5 19164
subst 18575 5 1 1127 18577
mp 6451 19165 19166
mp 209 19163 19167
mp 6402 6403 19168
intro 19169
intro 19170
gen 19171
gen 19172
mp 195 19162 19173
intro 19174
nz 1
law 19176
+ 5 198
= 19178 2025
+ 1 6
= 19180 3193
= 6 0
imp 19181 19182
+ 1 173
= 19184 13
= 173 5
imp 19185 19186
all 19187
spec 46 198 1127
spec 19188 0 19189
spec 19183 5 19190
+ 17 6
= 19192 1
+ 173 5
= 19194 1
subst 19195 5 2025 6808 1127
+ 51 13
= 1 19194
+ 16787 5
= 19199 1
+ 51 18
= 19201 221
refl 2687
law 19203
subst 19202 8 13 7055 19204
+ 16787 1
= 19206 18122
spec 2689 5 2690
spec 19207 1 19208
subst 19200 2687 19197 19205 19209
= 19194 13
refl 7
law 19212
subst 19211 6 2658 18497 19213
subst 19195 2686 19197 19210 19214
subst 19198 7 19197 19215 19213
+ 5 221
+ 17 2658
= 19218 1
spec 18123 1 18124
subst 19219 2687 19197 19205 19220
= 19192 25
refl 19178
law 19223
subst 19222 198 221 18538 19224
subst 19193 19217 19197 19221 19225
subst 19193 19197 7 19216 19226
subst 19193 7 2025 19196 19227
mp 19179 19191 19228
mp 19129 19177 19229
mp 89 1127 19230
intro 19231
gen 19232
mp 184 1127 19233
intro 19234
dne 19235
intro 19236
gen 19237
mp 187 19175 19238
intro 19239
spec 18509 1 1127
+ 233 5
= 19242 198
subst 18575 5 25 6662 18577
= 19242 1
+ 51 42
s 25
s 140
= 1 19248
= 19248 1
+ 42 51
+ 875 51
= 19252 1
+ 1 16787
= 19217 2687
spec 34 1 1127
spec 33 51 19256
spec 19255 17 19257
+ 1 402
+ 5 16767
= 19260 8
spec 3398 51 3399
refl 19259
law 19263
subst 19261 402 16787 19262 19264
spec 4104 51 4105
subst 19253 19259 19254 19265 19266
subst 19253 19254 19246 19258 19267
s 42
= 1 19252
+ 42 0
s 19271
+ 875 0
s 19273
= 19274 198
add0 42
law 19276
refl 19272
law 19278
subst 19275 19271 42 19277 19279
addS 42 0
law 19281
subst 19253 19272 19269 19280 19282
refl 19251
law 19284
subst 19270 19251 19269 19283 19285
= 19248 198
refl 19247
law 19288
subst 19287 25 42 4175 19289
subst 19250 19269 19251 19286 19290
subst 19250 19251 19246 19268 19291
subst 19249 19247 19246 19292 19289
+ 18985 5
= 19294 1
+ 51 140
= 19296 221
refl 18122
law 19298
subst 19297 25 42 4175 19299
= 18986 18967
spec 2689 17 2690
spec 19301 1 19302
subst 19295 18122 19246 19300 19303
= 19242 13
= 233 1
= 1 16767
= 16767 1
= 19000 198
refl 18486
law 19310
subst 19309 392 17 6691 19311
addS 17 0
law 19313
subst 19308 18486 173 19312 19314
refl 402
law 19316
subst 19307 402 173 19315 19317
subst 19306 402 16787 19262 19318
refl 174
law 19320
subst 19305 173 16787 19319 19321
subst 19245 19206 19246 19304 19322
subst 19245 19246 19247 19293 19323
subst 19243 25 5 19244 19324
mp 175 19241 19325
intro 19326
mp 18511 1127 19327
intro 19328
gen 19329
mp 112 1127 19330
intro 19331
dne 19332
intro 19333
gen 19334
gen 19335
mp 181 19240 19336
intro 19337
spec 135 1 1127
= 16415 18
= 3175 118
= 441 117
imp 19341 19342
= 3275 8
= 447 5
imp 19344 19345
all 19346
spec 40 118 1127
spec 19347 17 19348
spec 19343 5 19349
+ 138 5
= 1 19351
= 19351 1
+ 425 5
= 19354 1
+ 5 3233
spec 32 117 2168
+ 17 441
= 19358 25
refl 2164
law 19360
subst 19359 118 3233 3462 19361
spec 4281 1 4282
subst 19355 2164 19356 19362 19363
subst 19355 19356 16418 19357 19364
= 19351 13
refl 164
law 19367
subst 19366 140 875 4334 19368
subst 19353 4103 16418 19365 19369
subst 19352 164 16418 19370 19368
subst 16417 16418 164 19371 16445
subst 16417 164 18 1127 19372
mp 19340 19350 19373
mp 119 19339 19374
intro 19375
mp 137 1127 19376
intro 19377
gen 19378
mp 167 1127 19379
intro 19380
dne 19381
intro 19382
gen 19383
gen 19384
gen 19385
mp 172 19338 19386
intro 19387
+ 613 1
= 19389 151
imp 19390 89
all 19391
imp 19392 89
+ 643 1
= 19394 613
imp 19395 89
all 19396
imp 19397 89
+ 14000 354
+ 613 19399
= 19400 151
spec 19396 19399 1127
+ 643 14719
= 19403 6899
= 1 318
= 1 995
refl 996
law 19407
subst 19406 996 132 1127 19408
refl 132
law 19410
subst 19405 132 996 19409 19411
* 995 5
+ 597 19413
+ 643 19414
* 995 1
= 19415 19416
subst 3419 118 17 1127 3421
subst 7078 17 118 19418 7080
= 19415 1
+ 14000 14469
+ 14534 19421
+ 64 19422
* 996 118
* 995 441
= 1 19425
= 19425 1
* 2002 3233
* 2126 1966
= 19429 1
+ 64 14000
+ 14534 14469
+ 19431 19432
+ 15490 7754
+ 14464 19434
= 19435 1
+ 14000 19432
+ 64 19437
+ 597 19434
+ 13994 19439
= 19440 14479
+ 597 15569
+ 597 1
+ 15490 19443
= 19442 19444
+ 14469 8
+ 5 14489
= 19446 19447
all 19448
spec 34 14000 1127
spec 19449 14534 19450
spec 19445 14469 19451
refl 19438
law 19453
subst 19441 19437 19422 19452 19454
+ 14464 1
+ 13994 19443
= 19456 19457
spec 14526 14000 14527
spec 19458 19432 19459
subst 19436 19438 19423 19455 19460
* 5 3233
* 318 3233
+ 19462 19463
* 17 1966
* 443 1966
+ 19465 19466
= 19467 1
+ 19431 19463
+ 14464 19466
= 19470 19456
= 19466 1
+ 321 613
+ 479 643
= 19474 1
+ 14534 613
+ 15490 643
= 19477 15569
spec 15483 117 15484
refl 19476
law 19480
subst 19478 613 14469 19479 19481
+ 1 643
= 19474 19483
refl 19473
law 19485
subst 19484 321 14534 15500 19486
subst 19475 19476 19432 19482 19487
spec 7352 1 7353
spec 14609 117 19489
subst 19472 19473 19432 19488 19490
refl 19469
law 19492
subst 19471 19463 19432 19491 19493
+ 1 19466
= 19467 19495
= 19465 1
+ 59 14000
+ 69 597
+ 1 597
= 19499 19500
refl 19498
law 19502
subst 19501 59 64 13942 19503
spec 72 117 14632
subst 19497 19498 19431 19504 19505
refl 19464
law 19507
subst 19496 19462 19431 19506 19508
subst 19468 19469 19433 19494 19509
* 2126 1
+ 70 482
= 19511 19512
spec 14645 318 14646
spec 19513 3233 19514
subst 19430 19464 19433 19510 19515
subst 19430 19433 19423 19461 19516
* 2002 118
* 2126 441
= 19519 19511
refl 19518
law 19521
subst 19520 118 3233 3462 19522
* 1 441
= 19425 19524
refl 19424
law 19526
subst 19525 996 2002 2062 19527
subst 19427 19518 19428 19523 19528
subst 19427 19428 19423 19517 19529
subst 19426 19424 19423 19530 19527
+ 14534 14000
+ 64 19532
+ 14469 19533
+ 15490 597
+ 13994 19535
+ 7754 19536
= 19537 1
+ 14469 19532
+ 64 19539
+ 7754 19535
+ 13994 19541
= 19542 14479
= 19541 1
+ 14469 14000
+ 14534 19545
+ 7754 597
+ 15490 19547
= 19548 15569
+ 1 7754
= 14712 19550
spec 15 14469 1127
spec 19551 14000 19552
refl 19546
law 19554
subst 19549 19545 19421 19553 19555
+ 7754 15569
+ 15490 14712
= 19557 19558
+ 7759 8
+ 5 8331
= 19560 19561
all 19562
spec 34 14469 1127
spec 19563 14534 19564
spec 19559 14000 19565
subst 19544 19546 19422 19556 19566
refl 19540
law 19568
subst 19543 19539 19422 19567 19569
+ 7754 14479
+ 13994 14712
= 19571 19572
spec 19563 64 19564
spec 19573 19532 19574
subst 19538 19540 19423 19570 19575
* 996 1
+ 14000 19577
+ 14469 19578
+ 7754 19414
= 19580 14712
= 19414 1
+ 64 14534
+ 14000 19583
+ 13994 15490
+ 597 19585
= 19586 1
+ 14000 14534
+ 64 19588
+ 597 15490
+ 13994 19590
= 19591 14479
= 19443 19500
spec 15 14000 1127
spec 19593 14534 19594
refl 19589
law 19596
subst 19592 19588 19532 19595 19597
+ 597 14479
= 19599 19457
spec 19449 64 19450
spec 19600 14534 19601
subst 19587 19589 19533 19598 19602
= 19414 19443
= 19413 1
* 2002 1
* 2126 5
= 19607 1
+ 59 321
+ 69 479
= 19610 1
+ 64 321
+ 13994 479
= 19613 14479
refl 19612
law 19615
subst 19614 321 14534 15500 19616
= 19610 7321
refl 19609
law 19619
subst 19618 59 64 13942 19620
subst 19611 19612 19583 19617 19621
spec 19513 1 19514
subst 19608 19609 19583 19622 19623
= 19413 64
refl 19577
law 19626
subst 19625 996 2002 2062 19627
subst 19605 19606 19583 19624 19628
refl 19578
law 19630
subst 19604 19577 19583 19629 19631
subst 19582 19584 19533 19603 19632
refl 19579
law 19634
subst 19581 19578 19533 19633 19635
+ 1 19414
= 19415 19637
+ 613 19578
refl 19639
law 19640
subst 19638 613 14469 19479 19641
subst 19420 19579 19534 19636 19642
subst 19420 19534 19423 19576 19643
subst 19420 19423 19424 19531 19644
subst 19417 118 17 19419 19645
subst 19404 996 132 19412 19646
mp 19401 19402 19647
intro 19648
mp 19398 1127 19649
intro 19650
gen 19651
mp 121 1127 19652
intro 19653
dne 19654
mp 19393 1127 19655
intro 19656
gen 19657
mp 136 1127 19658
intro 19659
dne 19660
intro 19661
intro 19662
gen 19663
gen 19664
gen 19665
gen 19666
mp 163 19388 19667
intro 19668
+ 523 1
= 19670 138
imp 19671 89
all 19672
imp 19673 89
+ 563 1
= 19675 523
imp 19676 89
all 19677
imp 19678 89
+ 523 8
= 19680 138
spec 19677 8 1127
+ 563 18
= 19683 3233
= 19683 6573
= 19683 1
+ 1 3021
+ 996 118
+ 995 441
= 1 19689
= 19689 1
+ 2002 3233
+ 2126 1966
= 19693 1
+ 5 3432
spec 32 3020 2168
+ 5 3435
+ 17 3437
= 19698 25
refl 19697
law 19700
subst 19699 3435 3432 3448 19701
spec 2146 3233 2147
subst 19694 19697 19695 19702 19703
subst 19694 19695 19687 19696 19704
+ 2002 118
+ 2126 441
= 19707 2144
refl 19706
law 19709
subst 19708 118 3233 3462 19710
= 19689 2005
refl 19688
law 19713
subst 19712 996 2002 2062 19714
subst 19691 19706 19692 19711 19715
subst 19691 19692 19687 19705 19716
subst 19690 19688 19687 19717 19714
+ 3020 13
+ 3067 3347
= 19720 1
+ 117 2124
+ 132 2127
= 19723 1
+ 1 3079
+ 5 3081
= 19726 8
refl 19725
law 19728
subst 19727 3079 3021 3090 19729
spec 3152 2002 4704
subst 19724 19725 19687 19730 19731
+ 318 13
+ 117 19733
+ 132 4565
= 19735 133
= 4565 1
= 4571 8
refl 4736
law 19739
subst 19738 996 2002 2062 19740
spec 2541 5 2548
subst 19737 4736 2124 19741 19742
refl 19734
law 19744
subst 19736 19733 2124 19743 19745
spec 3109 13 3114
subst 19721 19734 19722 19746 19747
subst 19721 19722 19687 19732 19748
+ 3020 8
+ 3067 18
= 19751 3107
refl 19750
law 19753
subst 19752 8 13 7055 19754
= 19683 15927
refl 19680
law 19757
subst 19756 523 3020 3044 19758
subst 19686 19750 19719 19755 19759
subst 19686 19719 19687 19749 19760
subst 19686 19687 19688 19718 19761
subst 19685 118 17 19419 19762
subst 19684 996 132 19412 19763
mp 19681 19682 19764
intro 19765
mp 19679 1127 19766
intro 19767
gen 19768
mp 121 1127 19769
intro 19770
dne 19771
mp 19674 1127 19772
intro 19773
gen 19774
mp 136 1127 19775
intro 19776
dne 19777
intro 19778
intro 19779
gen 19780
gen 19781
gen 19782
gen 19783
mp 150 19669 19784
intro 19785
= 3150 17
spec 7532 8 1127
+ 318 18
= 19789 1
= 19789 13
= 1 132
= 1 447
refl 441
law 19794
subst 19793 441 117 1127 19795
refl 117
law 19797
subst 19792 117 441 19796 19798
+ 447 5
= 1 19800
= 19800 1
+ 1969 5
= 19803 1
+ 5 2000
spec 32 132 2168
+ 17 996
= 19807 25
refl 3151
law 19809
subst 19808 133 2000 2104 19810
spec 1980 1 1985
subst 19804 3151 19805 19811 19812
subst 19804 19805 1967 19806 19813
= 19800 13
refl 3175
law 19816
subst 19815 441 1966 2011 19817
subst 19802 4121 1967 19814 19818
subst 19801 3175 1967 19819 19817
= 19789 1050
refl 3150
law 19822
subst 19821 8 13 7055 19823
subst 19790 15907 1967 15914 19824
subst 19790 1967 3175 19820 19825
subst 19791 441 117 19799 19826
subst 19790 118 17 19419 19827
mp 19787 19788 19828
intro 19829
mp 7534 1127 19830
intro 19831
gen 19832
mp 121 1127 19833
intro 19834
dne 19835
mp 6488 1127 19836
intro 19837
gen 19838
mp 121 1127 19839
intro 19840
dne 19841
intro 19842
intro 19843
gen 19844
gen 19845
gen 19846
mp 131 19786 19847
intro 19848
= 2025 1
spec 111 0 1127
= 392 1
subst 19852 5 1 1127 2027
mp 19850 19851 19853
intro 19854
intro 19855
gen 19856
gen 19857
mp 116 19849 19858
intro 19859
= 5587 198
spec 105 51 1127
= 1 6
subst 19863 198 221 18538 19154
subst 18528 221 198 19864 18524
mp 19861 19862 19865
intro 19866
gen 19867
mp 108 19860 19868
intro 19869
spec 100 1 1127
mp 3 19871 2184
intro 19872
gen 19873
mp 103 19870 19874
intro 19875
= 3193 1
spec 95 0 1127
mp 19877 19878 14077
intro 19879
gen 19880
mp 98 19876 19881
intro 19882
= 5100 0
spec 90 0 1127
mul0 1
law 19886
mp 19884 19885 19887
intro 19888
gen 19889
mp 93 19883 19890
intro 19891
* 69 198
* 5 198
* 17 19894
= 19893 19895
imp 84 19896
all 19897
* 59 0
* 5 5100
= 19899 19900
ind 84
* 69 0
= 19903 1
= 6886 70
= 1 15197
refl 5100
law 19907
subst 19906 5100 0 19887 19908
refl 15197
law 19910
subst 19905 0 5100 19909 19911
= 1 6886
mul0 5
law 19914
subst 19913 15197 0 19915 19911
subst 4805 15197 19900 19912 19916
mul0 59
law 19918
subst 19904 0 19900 19917 19919
mp 19901 19902 19920
* 583 6
= 19922 1
+ 82 69
* 583 5
+ 19925 583
= 19926 1
+ 83 69
* 117 69
+ 19929 583
= 19930 1
+ 59 5
* 17 19932
+ 69 17
* 117 19934
= 19935 631
* 17 6
= 1 19937
mulS 5 1
law 19939
refl 19894
law 19941
subst 19938 19894 19932 19940 19942
refl 19933
law 19944
subst 19936 19932 19894 19943 19945
= 1 19935
* 117 256
+ 19929 631
= 19948 19949
spec 15576 59 15577
spec 19950 5 19951
subst 19947 19933 19928 19952 19945
subst 19931 19933 19895 19946 19953
= 19926 14008
refl 19924
law 19956
subst 19955 82 83 1127 19957
subst 19927 19928 19895 19954 19958
mulS 69 1
law 19960
subst 19923 19924 19895 19959 19961
intro 19962
gen 19963
mp 19898 19921 19964
gen 19965
gen 19966
mp 87 19892 19967
intro 19968
* 377 5
= 19970 1
* 1 18
* 5 377
= 19973 1
+ 2947 64
+ 14000 13994
= 19976 1
+ 70 64
+ 153 13994
= 19979 7409
spec 66 1 1127
spec 65 5 19981
refl 19978
law 19983
subst 19980 64 59 19982 19984
+ 1 13994
= 19976 19986
spec 65 17 19981
refl 19975
law 19989
subst 19987 2947 70 19988 19990
subst 19977 19978 77 19985 19991
* 5 118
+ 14000 59
= 19993 19994
spec 74 1 1127
spec 73 17 19996
spec 19995 5 19997
subst 19974 19975 77 19992 19998
* 377 1
* 1 377
= 20000 20001
spec 66 18 1127
spec 20002 1 20003
subst 19971 19972 77 19999 20004
gen 20005
gen 20006
gen 20007
mp 81 19969 20008
intro 20009
* 17 19178
* 17 198
+ 69 20012
= 20011 20013
imp 72 20014
all 20015
* 5 3193
+ 59 15197
= 20017 20018
ind 72
* 17 2025
= 20021 1
= 13933 256
subst 20023 0 15197 19916 13944
add0 59
law 20025
subst 13934 13496 59 20026 13944
subst 13932 13496 20018 20024 20027
= 20021 70
refl 20017
law 20030
subst 20029 3193 1 14077 20031
subst 20022 59 20018 20028 20032
mp 20019 20020 20033
* 117 19192
= 20035 1
* 17 9
s 18
* 117 20038
= 20039 1
+ 68 17
* 117 18
+ 20042 117
= 20043 1
+ 71 17
+ 583 153
+ 20046 117
= 20047 1
+ 70 17
+ 69 20049
+ 153 117
+ 583 20051
+ 583 1
= 20052 20053
* 117 6
= 1 20055
mulS 17 1
law 20057
refl 20012
law 20059
subst 20056 20012 20049 20058 20060
refl 20050
law 20062
subst 20054 20049 20012 20061 20063
+ 20046 1
+ 583 7409
= 20065 20066
+ 688 5
+ 20068 1
+ 688 8
= 20069 20070
all 20071
spec 23 69 1127
spec 20072 70 20073
spec 20067 17 20074
subst 20048 20050 20013 20064 20075
= 20043 3233
refl 20041
law 20078
subst 20077 68 71 1127 20079
subst 20044 20045 20013 20076 20080
mulS 17 8
law 20082
subst 20040 20041 20013 20081 20083
= 20035 631
addS 5 1
law 20086
refl 20011
law 20088
subst 20085 19178 9 20087 20089
subst 20036 20037 20013 20084 20090
intro 20091
gen 20092
mp 20016 20034 20093
gen 20094
gen 20095
mp 75 20010 20096
intro 20097
* 198 5
= 19894 20099
imp 65 20100
all 20101
= 5100 48
ind 65
= 15197 1
= 1 1011
refl 48
law 20107
subst 20106 48 0 2031 20108
subst 20105 0 48 20109 19887
mp 20103 20104 20110
= 19937 1
= 19934 1
+ 64 5
* 6 17
= 1 20115
spec 62 1 1127
spec 61 5 20117
refl 20099
law 20119
subst 20116 20099 20114 20118 20120
= 19934 42
refl 19932
law 20123
subst 20122 59 64 1127 20124
subst 20113 20114 20099 20121 20125
subst 20112 19932 20099 20126 19940
intro 20127
gen 20128
mp 20102 20111 20129
gen 20130
mp 67 20098 20131
intro 20132
* 6 198
+ 19894 198
= 20134 20135
imp 61 20136
all 20137
+ 5100 0
= 18720 20139
ind 61
= 18724 1
+ 15197 0
= 1 20143
add0 5100
law 20145
refl 20139
law 20147
subst 20144 20139 5100 20146 20148
subst 4805 5100 20139 20149 19909
subst 20142 0 20139 20150 18728
mp 20140 20141 20151
* 173 6
= 20153 1
* 173 5
+ 20155 173
= 20156 1
+ 60 6
+ 69 5
+ 20159 173
= 20160 1
+ 60 5
s 20162
+ 20159 17
s 20164
= 20165 1
+ 19932 1
s 20167
+ 19934 5
s 20169
= 20170 1
+ 19932 198
+ 19934 6
= 20173 19180
refl 20172
law 20175
subst 20174 19932 19894 19943 20176
= 1 20173
addS 19932 1
law 20179
subst 20178 20172 20168 20180 20176
subst 20171 20172 20135 20177 20181
= 20165 198
+ 20159 1
+ 256 5
= 20184 20185
+ 583 5
+ 20187 1
+ 20053 5
= 20188 20189
all 20190
spec 29 59 1127
spec 20191 1 20192
spec 20186 5 20193
refl 20163
law 20195
subst 20183 20162 20167 20194 20196
subst 20166 20168 20135 20182 20197
addS 60 5
law 20199
subst 20161 20163 20135 20198 20200
= 20156 19184
subst 20202 58 60 1127 18862
subst 20157 20158 20135 20201 20203
mulS 6 1
law 20205
subst 20154 18860 20135 20204 20206
intro 20207
gen 20208
mp 20138 20152 20209
gen 20210
mp 63 20133 20211
intro 20212
* 51 198
= 20214 198
imp 56 20215
all 20216
* 51 0
= 20218 0
ind 56
mul0 51
law 20221
mp 20219 20220 20222
* 51 6
= 20224 1
+ 55 51
+ 1017 51
= 20227 1
+ 55 0
s 20229
+ 1017 0
s 20231
= 20232 1
s 55
s 1017
= 20235 198
refl 20234
law 20237
subst 20236 55 1 1127 20238
= 20232 198
add0 55
law 20241
refl 20230
law 20243
subst 20240 20229 55 20242 20244
subst 20233 20234 198 20239 20245
addS 55 0
law 20247
subst 20228 20230 198 20246 20248
mulS 51 1
law 20250
subst 20225 20226 198 20249 20251
intro 20252
gen 20253
mp 20217 20223 20254
mp 57 20213 20255
intro 20256
= 7502 1
+ 5100 1
+ 15197 5
= 20260 1
= 20260 13
refl 20259
law 20263
subst 20262 5100 0 19887 20264
subst 20261 2 1 2184 20265
mulS 1 0
law 20267
subst 20258 20259 1 20266 20268
gen 20269
mp 54 20257 20270
intro 20271
* 0 198
= 20273 0
imp 49 20274
all 20275
* 0 0
= 20277 0
ind 49
mul0 0
law 20280
mp 20278 20279 20281
* 0 6
= 20283 1
+ 48 0
+ 1011 0
= 20286 1
add0 48
law 20288
subst 20287 48 0 1127 20289
mulS 0 1
law 20291
subst 20284 20285 0 20290 20292
intro 20293
gen 20294
mp 20276 20282 20295
mp 50 20272 20296
intro 20297
= 118 25
= 117 17
imp 20299 20300
= 133 8
= 132 5
imp 20302 20303
all 20304
spec 40 17 1127
spec 20305 5 20306
spec 20301 1 20307
= 875 1
spec 14 5 18523
subst 20309 13 8 20310 1127
subst 6669 42 8 20311 4175
mp 36 20308 20312
intro 20313
gen 20314
gen 20315
gen 20316
mp 47 20298 20317
intro 20318
+ 17 198
= 20320 19178
imp 20321 37
imp 38 20322
all 20323
= 2025 3193
imp 20325 109
ind 38
subst 19852 3193 1 14077 1127
subst 6260 2025 1 20328 6808
intro 20329
mp 20326 20327 20330
= 19247 9
inj 25 8
law 20333
+ 117 6
= 20335 1
subst 20336 19178 9 20087 1127
= 1 20335
addS 17 1
law 20339
refl 20320
law 20341
subst 20338 20320 19247 20340 20342
subst 19250 20320 9 20337 20343
mp 20332 20334 20344
mp 36 1127 20345
intro 20346
intro 20347
gen 20348
mp 20324 20331 20349
gen 20350
gen 20351
mp 41 20319 20352
intro 20353
+ 117 18
= 20355 1
+ 377 5
= 20357 1
+ 3347 1
spec 4299 1 4300
= 20357 13
refl 19
law 20362
subst 20361 18 3347 3400 20363
subst 20358 20359 31 20360 20364
= 1 20357
+ 377 1
= 20367 4493
spec 3177 5 3178
spec 20368 1 20369
subst 20366 19 20 20370 20363
subst 20356 19 31 20365 20371
gen 20372
gen 20373
gen 20374
mp 35 20354 20375
intro 20376
+ 17 13
+ 140 17
= 1 20379
spec 3177 1 3178
spec 1982 5 20381
refl 26
law 20383
subst 20380 26 20378 20382 20384
= 20355 118
refl 20
law 20387
subst 20386 8 13 7055 20388
subst 20356 20378 26 20385 20389
subst 20358 20 26 20390 20370
gen 20391
gen 20392
gen 20393
mp 30 20377 20394
intro 20395
+ 18 198
+ 17 19178
= 20397 20398
imp 21 20399
all 20400
+ 8 0
+ 5 3193
= 20402 20403
ind 21
+ 18 0
= 20406 1
= 18 25
= 1 2025
refl 3193
law 20410
subst 20409 3193 1 14077 20411
subst 20408 1 3193 20412 6810
add0 8
law 20414
subst 20407 8 20403 20413 20415
mp 20404 20405 20416
+ 377 6
= 20418 1
s 19
s 20357
= 20421 1
s 20
s 20355
= 20424 1
+ 17 9
+ 117 20038
= 20427 118
= 1 19192
subst 20429 19178 9 20087 19224
refl 20426
law 20431
subst 20428 9 19178 20430 20432
= 1 20427
addS 17 8
law 20435
subst 20434 20426 20423 20436 20432
subst 20425 20426 20398 20433 20437
= 20421 198
refl 20420
law 20440
subst 20439 19 20 1127 20441
subst 20422 20423 20398 20438 20442
addS 18 1
law 20444
subst 20419 20420 20398 20443 20445
intro 20446
gen 20447
mp 20401 20417 20448
gen 20449
gen 20450
mp 24 20396 20451
intro 20452
+ 198 5
= 19178 20454
imp 14 20455
all 20456
= 3193 2
ind 14
= 1 7095
refl 2
law 20461
subst 20460 2 1 2184 20462
subst 19850 1 2 20463 14077
mp 20458 20459 20464
= 20038 1
s 13
+ 6 17
= 1 20468
spec 11 1 1127
spec 10 5 20470
refl 20454
law 20472
subst 20469 20454 20467 20471 20473
= 20038 198
refl 9
law 20476
subst 20475 8 13 1127 20477
subst 20466 20467 20454 20474 20478
subst 19193 9 20454 20479 20087
intro 20480
gen 20481
mp 20457 20465 20482
gen 20483
mp 16 20453 20484
intro 20485
+ 6 198
s 19178
= 20487 20488
imp 10 20489
all 20490
+ 198 0
= 20492 18529
ind 10
+ 6 0
= 20495 1
subst 19131 1 3193 20412 19154
add0 198
law 20498
subst 20496 198 18529 20497 20499
mp 20493 20494 20500
+ 173 6
= 20502 1
s 7
s 19194
= 20505 1
s 9
s 20038
= 20508 198
refl 20507
law 20510
subst 20509 9 19178 20430 20511
= 20505 198
refl 20504
law 20514
subst 20513 7 9 1127 20515
subst 20506 20507 20488 20512 20516
addS 6 1
law 20518
subst 20503 20504 20488 20517 20519
intro 20520
gen 20521
mp 20491 20501 20522
gen 20523
mp 12 20486 20524
intro 20525
+ 0 198
= 20527 198
imp 3 20528
all 20529
= 17402 0
ind 3
mp 20531 20532 17432
+ 0 6
= 20534 1
s 2
s 7095
= 20537 198
refl 20536
law 20539
subst 20538 2 1 1127 20540
addS 0 1
law 20542
subst 20535 20536 198 20541 20543
intro 20544
gen 20545
mp 20530 20533 20546
mp 4 20526 20547"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n5 + n7) + n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + (n8 * n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n1 + n3) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n5 + n7) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + (((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7)))) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + (((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))))) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) = ((n1 + (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n5 + n7) + n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + (n8 * n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))) → (((∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n1 + n3) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))) → False) → (∃ n8 : Nat, (∃ n9 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = (((n5 + n7) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + (((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7)))) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + (((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))))) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7)))) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7)))))))))) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2))))))) → False) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6))))))))))))))))))))) :=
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
