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
  peanis_table% "v n15
v n3
* 0 1
v n14
v n2
* 3 4
+ 2 5
v n12
v n1
* 7 8
v n13
v n0
* 10 11
+ 9 12
+ 6 13
v n10
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
v n11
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
v n8
+ 34 35
* 3 8
* 0 11
+ 37 38
* 7 1
* 10 4
+ 40 41
+ 39 42
+ 43 22
v n9
+ 44 45
= 36 46
bot
imp 47 48
imp 26 49
imp 50 48
imp 51 48
all 52
imp 53 48
imp 54 48
all 55
imp 56 48
imp 57 48
all 58
imp 59 48
imp 60 48
all 61
imp 62 48
v n6
+ 14 64
v n7
+ 23 66
= 65 67
v n4
+ 34 69
v n5
+ 44 71
= 70 72
imp 73 48
imp 68 74
imp 75 48
imp 76 48
all 77
imp 78 48
imp 79 48
all 80
imp 81 48
imp 82 48
all 83
imp 84 48
imp 85 48
all 86
imp 87 48
+ 15 66
+ 14 89
+ 24 64
+ 23 91
= 90 92
+ 35 71
+ 34 94
+ 45 69
+ 44 96
= 95 97
imp 98 48
imp 93 99
imp 100 48
imp 101 48
all 102
imp 103 48
imp 104 48
all 105
imp 106 48
imp 107 48
all 108
imp 109 48
imp 110 48
all 111
imp 112 48
imp 88 113
imp 63 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126
v n19
* 66 128
v n18
* 64 130
+ 129 131
v n17
* 69 133
v n16
* 71 135
+ 134 136
+ 132 137
* 1 0
* 4 3
+ 139 140
* 11 10
* 8 7
+ 142 143
+ 141 144
+ 138 145
z
+ 146 147
* 64 128
* 66 130
+ 149 150
* 71 133
* 69 135
+ 152 153
+ 151 154
* 4 0
* 1 3
+ 156 157
* 8 10
* 11 7
+ 159 160
+ 158 161
+ 155 162
s 147
+ 163 164
= 148 165
* 66 133
* 64 135
+ 167 168
* 71 128
* 69 130
+ 170 171
+ 169 172
+ 173 137
* 1 10
* 4 7
+ 175 176
* 8 0
* 11 3
+ 178 179
+ 177 180
+ 181 144
+ 174 182
+ 183 147
* 64 133
* 66 135
+ 185 186
* 69 128
* 71 130
+ 188 189
+ 187 190
+ 191 154
* 4 10
* 1 7
+ 193 194
* 11 0
* 8 3
+ 196 197
+ 195 198
+ 199 161
+ 192 200
+ 201 147
= 184 202
imp 203 48
imp 166 204
imp 205 48
imp 206 48
all 207
imp 208 48
imp 209 48
all 210
imp 211 48
imp 212 48
all 213
imp 214 48
imp 215 48
all 216
imp 217 48
imp 218 48
all 219
imp 220 48
imp 221 48
all 222
imp 223 48
imp 224 48
all 225
imp 226 48
imp 227 48
all 228
imp 229 48
* 24 128
* 15 130
+ 231 232
* 35 133
* 45 135
+ 234 235
+ 233 236
* 66 237
* 15 128
* 24 130
+ 239 240
* 45 133
* 35 135
+ 242 243
+ 241 244
* 64 245
+ 238 246
* 24 133
* 15 135
+ 248 249
* 45 128
* 35 130
+ 251 252
+ 250 253
+ 254 236
* 69 255
* 15 133
* 24 135
+ 257 258
* 35 128
* 45 130
+ 260 261
+ 259 262
+ 263 244
* 71 264
+ 256 265
+ 247 266
* 24 0
* 15 3
+ 268 269
* 35 10
* 45 7
+ 271 272
+ 270 273
* 1 274
* 15 0
* 24 3
+ 276 277
* 45 10
* 35 7
+ 279 280
+ 278 281
* 4 282
+ 275 283
* 24 10
* 15 7
+ 285 286
* 45 0
* 35 3
+ 288 289
+ 287 290
+ 291 273
* 11 292
* 15 10
* 24 7
+ 294 295
* 35 0
* 45 3
+ 297 298
+ 296 299
+ 300 281
* 8 301
+ 293 302
+ 284 303
+ 267 304
+ 305 15
* 64 237
* 66 245
+ 307 308
* 71 255
* 69 264
+ 310 311
+ 309 312
* 4 274
* 1 282
+ 314 315
* 8 292
* 11 301
+ 317 318
+ 316 319
+ 313 320
+ 321 24
= 306 322
* 66 255
* 64 264
+ 324 325
* 71 237
* 69 245
+ 327 328
+ 326 329
+ 330 266
* 1 292
* 4 301
+ 332 333
* 8 274
* 11 282
+ 335 336
+ 334 337
+ 338 303
+ 331 339
+ 340 35
* 64 255
* 66 264
+ 342 343
* 69 237
* 71 245
+ 345 346
+ 344 347
+ 348 312
* 4 292
* 1 301
+ 350 351
* 11 274
* 8 282
+ 353 354
+ 352 355
+ 356 319
+ 349 357
+ 358 45
= 341 359
imp 360 48
imp 323 361
imp 362 48
imp 363 48
all 364
imp 365 48
imp 366 48
all 367
imp 368 48
imp 369 48
all 370
imp 371 48
imp 372 48
all 373
imp 374 48
imp 375 48
all 376
imp 377 48
imp 378 48
all 379
imp 380 48
imp 381 48
all 382
imp 383 48
imp 384 48
all 385
imp 386 48
imp 230 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
* 66 1
* 64 4
+ 401 402
* 69 8
* 71 11
+ 404 405
+ 403 406
* 147 24
* 164 15
+ 408 409
* 147 45
* 147 35
+ 411 412
+ 410 413
+ 3 414
+ 407 415
* 64 1
* 66 4
+ 417 418
* 71 8
* 69 11
+ 420 421
+ 419 422
* 164 24
* 147 15
+ 424 425
+ 426 413
+ 0 427
+ 423 428
= 416 429
* 66 8
* 64 11
+ 431 432
* 71 1
* 69 4
+ 434 435
+ 433 436
+ 437 406
* 164 35
+ 411 439
+ 408 425
+ 440 441
+ 442 413
+ 7 443
+ 438 444
* 64 8
* 66 11
+ 446 447
* 69 1
* 71 4
+ 449 450
+ 448 451
+ 452 422
* 164 45
+ 454 412
+ 455 441
+ 456 413
+ 10 457
+ 453 458
= 445 459
imp 460 48
imp 430 461
imp 462 48
imp 463 48
all 464
imp 465 48
imp 466 48
all 467
imp 468 48
imp 469 48
all 470
imp 471 48
imp 472 48
all 473
imp 474 48
+ 441 455
+ 3 476
+ 407 477
+ 441 440
+ 0 479
+ 423 480
= 478 481
+ 413 410
+ 483 455
+ 7 484
+ 438 485
+ 413 426
+ 487 440
+ 10 488
+ 453 489
= 486 490
imp 491 48
imp 482 492
imp 493 48
imp 494 48
all 495
imp 496 48
imp 497 48
all 498
imp 499 48
imp 500 48
all 501
imp 502 48
imp 503 48
all 504
imp 505 48
+ 407 164
+ 423 147
= 507 508
+ 438 147
+ 453 164
= 510 511
imp 512 48
imp 509 513
imp 514 48
imp 515 48
all 516
imp 517 48
imp 518 48
all 519
imp 520 48
imp 521 48
all 522
imp 523 48
imp 524 48
all 525
imp 526 48
imp 506 527
imp 475 528
imp 230 529
all 530
all 531
all 532
all 533
all 534
all 535
all 536
all 537
all 538
all 539
all 540
all 541
+ 426 440
+ 3 543
+ 407 544
+ 410 455
+ 0 546
+ 423 547
= 545 548
+ 455 426
+ 550 440
+ 7 551
+ 438 552
+ 440 410
+ 554 455
+ 10 555
+ 453 556
= 553 557
imp 558 48
imp 549 559
imp 560 48
imp 561 48
all 562
imp 563 48
imp 564 48
all 565
imp 566 48
imp 567 48
all 568
imp 569 48
imp 570 48
all 571
imp 572 48
imp 573 527
imp 475 574
imp 230 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
all 584
all 585
all 586
all 587
imp 506 574
imp 230 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
imp 602 48
imp 588 603
imp 604 48
imp 605 48
imp 542 606
imp 607 48
imp 608 48
imp 400 609
imp 610 48
imp 611 48
imp 127 612
imp 613 48
* 1 4
= 615 147
* 8 11
= 617 147
imp 618 48
imp 616 619
imp 620 48
+ 407 3
+ 423 0
= 622 623
+ 438 7
+ 453 10
= 625 626
imp 627 48
imp 624 628
imp 629 48
imp 630 48
all 631
imp 632 48
imp 633 48
all 634
imp 635 48
imp 636 48
all 637
imp 638 48
imp 639 48
all 640
imp 641 48
+ 407 15
+ 423 24
= 643 644
+ 438 35
+ 453 45
= 646 647
imp 648 48
imp 645 649
imp 650 48
imp 651 48
all 652
imp 653 48
imp 654 48
all 655
imp 656 48
imp 657 48
all 658
imp 659 48
imp 660 48
all 661
imp 662 48
+ 146 15
+ 163 24
= 664 665
+ 183 35
+ 201 45
= 667 668
imp 669 48
imp 666 670
imp 671 48
imp 672 48
all 673
imp 674 48
imp 675 48
all 676
imp 677 48
imp 678 48
all 679
imp 680 48
imp 681 48
all 682
imp 683 48
imp 684 48
all 685
imp 686 48
imp 687 48
all 688
imp 689 48
imp 690 48
all 691
imp 692 48
imp 693 48
all 694
imp 695 48
imp 696 48
imp 663 697
imp 698 48
imp 699 48
imp 642 700
imp 701 48
imp 702 48
imp 621 703
imp 704 48
imp 705 48
all 706
imp 707 48
imp 708 48
all 709
imp 710 48
imp 711 48
all 712
imp 713 48
imp 714 48
all 715
imp 716 48
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
+ 407 147
+ 423 164
= 726 727
+ 453 147
= 510 729
imp 730 48
imp 728 731
imp 732 48
imp 733 48
all 734
imp 735 48
imp 736 48
all 737
imp 738 48
imp 739 48
all 740
imp 741 48
imp 742 48
all 743
imp 744 48
imp 745 230
imp 696 746
all 747
all 748
all 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
all 757
all 758
* 1 24
* 4 15
+ 760 761
* 11 45
* 8 35
+ 763 764
+ 762 765
+ 138 766
+ 767 147
* 4 24
* 1 15
+ 769 770
* 8 45
* 11 35
+ 772 773
+ 771 774
+ 155 775
+ 776 164
= 768 777
* 1 45
* 4 35
+ 779 780
* 8 24
* 11 15
+ 782 783
+ 781 784
+ 785 765
+ 174 786
+ 787 147
* 4 45
* 1 35
+ 789 790
* 11 24
* 8 15
+ 792 793
+ 791 794
+ 795 774
+ 192 796
+ 797 147
= 788 798
imp 799 48
imp 778 800
imp 801 48
imp 802 48
all 803
imp 804 48
imp 805 48
all 806
imp 807 48
imp 808 48
all 809
imp 810 48
imp 811 48
all 812
imp 813 48
imp 814 48
all 815
imp 816 48
imp 817 48
all 818
imp 819 48
imp 820 48
all 821
imp 822 48
imp 823 48
all 824
imp 825 48
* 0 24
* 3 15
+ 827 828
* 7 45
* 10 35
+ 830 831
+ 829 832
* 1 833
* 3 24
* 0 15
+ 835 836
* 10 45
* 7 35
+ 838 839
+ 837 840
* 4 841
+ 834 842
* 0 45
* 3 35
+ 844 845
* 10 24
* 7 15
+ 847 848
+ 846 849
+ 850 832
* 11 851
* 3 45
* 0 35
+ 853 854
* 7 24
* 10 15
+ 856 857
+ 855 858
+ 859 840
* 8 860
+ 852 861
+ 843 862
+ 138 863
+ 864 147
* 4 833
* 1 841
+ 866 867
* 8 851
* 11 860
+ 869 870
+ 868 871
+ 155 872
+ 873 164
= 865 874
* 1 851
* 4 860
+ 876 877
* 8 833
* 11 841
+ 879 880
+ 878 881
+ 882 862
+ 174 883
+ 884 147
* 4 851
* 1 860
+ 886 887
* 11 833
* 8 841
+ 889 890
+ 888 891
+ 892 871
+ 192 893
+ 894 147
= 885 895
imp 896 48
imp 875 897
imp 898 48
imp 899 48
all 900
imp 901 48
imp 902 48
all 903
imp 904 48
imp 905 48
all 906
imp 907 48
imp 908 48
all 909
imp 910 48
imp 911 48
all 912
imp 913 48
imp 914 48
all 915
imp 916 48
imp 917 48
all 918
imp 919 48
imp 920 48
all 921
imp 922 48
imp 826 923
imp 230 924
all 925
all 926
all 927
all 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
all 936
imp 937 48
imp 759 938
imp 939 48
imp 940 48
imp 725 941
imp 942 48
+ 24 147
+ 15 147
= 944 945
+ 45 147
+ 35 147
= 947 948
imp 949 48
imp 946 950
imp 951 48
imp 952 48
* 24 66
* 15 64
+ 954 955
* 35 71
* 45 69
+ 957 958
+ 956 959
* 15 1
* 24 4
+ 961 962
* 45 8
* 35 11
+ 964 965
+ 963 966
+ 960 967
* 15 66
* 24 64
+ 969 970
* 45 71
* 35 69
+ 972 973
+ 971 974
* 24 1
* 15 4
+ 976 977
* 35 8
* 45 11
+ 979 980
+ 978 981
+ 975 982
= 968 983
* 24 71
* 15 69
+ 985 986
* 45 66
* 35 64
+ 988 989
+ 987 990
+ 991 959
* 15 8
* 24 11
+ 993 994
* 35 1
* 45 4
+ 996 997
+ 995 998
+ 999 966
+ 992 1000
* 15 71
* 24 69
+ 1002 1003
* 35 66
* 45 64
+ 1005 1006
+ 1004 1007
+ 1008 974
* 24 8
* 15 11
+ 1010 1011
* 45 1
* 35 4
+ 1013 1014
+ 1012 1015
+ 1016 981
+ 1009 1017
= 1001 1018
imp 1019 48
imp 984 1020
imp 1021 48
+ 66 4
+ 64 1
= 1023 1024
+ 71 11
+ 69 8
= 1026 1027
imp 1028 48
imp 1025 1029
imp 1030 48
imp 1022 1031
imp 953 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
+ 66 147
+ 64 147
= 1046 1047
+ 71 147
+ 69 147
= 1049 1050
imp 1051 48
imp 1048 1052
imp 1053 48
imp 1054 48
+ 1 147
+ 4 147
= 1056 1057
+ 8 147
+ 11 147
= 1059 1060
imp 1061 48
imp 1058 1062
imp 1063 48
imp 1064 48
= 726 508
imp 1066 731
imp 1067 48
imp 1068 48
imp 1065 1069
imp 1055 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
all 1078
imp 745 1065
all 1080
all 1081
all 1082
all 1083
+ 4 164
= 1056 1085
imp 1086 1062
imp 1087 48
imp 1088 48
+ 1 164
= 1090 1057
imp 1091 1062
imp 1092 48
imp 1093 48
+ 11 164
= 1059 1095
imp 1096 48
imp 1058 1097
imp 1098 48
imp 1099 48
+ 8 164
= 1101 1060
imp 1102 48
imp 1058 1103
imp 1104 48
imp 1105 48
imp 1086 1097
imp 1107 48
imp 1108 48
imp 1091 1103
imp 1110 48
imp 1109 1111
imp 1106 1112
imp 1100 1113
imp 1094 1114
imp 1089 1115
imp 745 1116
all 1117
all 1118
all 1119
all 1120
imp 1121 48
imp 1084 1122
imp 1123 48
imp 1124 48
imp 1079 1125
imp 1126 48
imp 1127 48
imp 1045 1128
imp 1129 48
s 164
s 1131
* 1132 8
+ 4 1133
* 1132 11
+ 147 1135
= 1134 1136
imp 1137 48
all 1138
imp 1139 48
imp 1140 48
all 1141
imp 1142 48
imp 1143 48
+ 164 1135
= 1134 1145
imp 1146 48
all 1147
imp 1148 48
imp 1149 48
all 1150
imp 1151 48
imp 1152 48
+ 1131 1135
= 1134 1154
imp 1155 48
all 1156
imp 1157 48
imp 1158 48
all 1159
imp 1160 48
imp 1153 1161
imp 1144 1162
all 1163
+ 1 1133
+ 1057 1135
= 1165 1166
imp 1167 48
all 1168
imp 1169 48
imp 1170 48
all 1171
imp 1172 48
imp 1173 48
+ 1085 1135
= 1165 1175
imp 1176 48
all 1177
imp 1178 48
imp 1179 48
all 1180
imp 1181 48
imp 1182 48
+ 4 1131
+ 1184 1135
= 1165 1185
imp 1186 48
all 1187
imp 1188 48
imp 1189 48
all 1190
imp 1191 48
imp 1183 1192
imp 1174 1193
all 1194
all 1195
+ 24 45
+ 1197 1133
+ 15 35
+ 1199 1
+ 1200 1135
= 1198 1201
imp 1202 48
all 1203
imp 1204 48
imp 1205 48
all 1206
imp 1207 48
+ 66 71
+ 1209 1133
+ 64 69
+ 1211 4
+ 1212 1135
= 1210 1213
imp 1214 48
all 1215
imp 1216 48
imp 1217 48
all 1218
imp 1219 48
+ 960 992
+ 1221 1133
+ 975 1009
+ 1223 615
+ 1224 1135
= 1222 1225
imp 1226 48
all 1227
imp 1228 48
imp 1229 48
all 1230
imp 1231 48
imp 1220 1232
imp 1208 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
+ 974 419
* 66 71
* 64 69
+ 1246 1247
+ 1015 1248
+ 1249 419
+ 1245 1250
+ 1251 1133
+ 959 403
* 64 71
* 66 69
+ 1254 1255
+ 998 1256
+ 1257 403
+ 1253 1258
+ 1259 147
+ 1260 1135
= 1252 1261
imp 1262 48
all 1263
imp 1264 48
imp 1265 48
all 1266
imp 1267 48
+ 45 66
+ 1269 1133
+ 35 64
+ 1271 147
+ 1272 1135
= 1270 1273
imp 1274 48
all 1275
imp 1276 48
imp 1277 48
all 1278
imp 1279 48
imp 1280 48
+ 71 1
+ 1282 1133
+ 69 4
+ 1284 147
+ 1285 1135
= 1283 1286
imp 1287 48
all 1288
imp 1289 48
imp 1290 48
all 1291
imp 1292 48
imp 1281 1293
imp 1268 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
* 147 1
* 164 4
+ 1304 1305
* 147 8
* 164 11
+ 1307 1308
+ 1306 1309
+ 1310 975
* 164 1
* 147 4
+ 1312 1313
* 164 8
* 147 11
+ 1315 1316
+ 1314 1317
+ 1318 960
= 1311 1319
+ 1309 1314
+ 1321 1309
+ 1322 1009
+ 1317 1306
+ 1324 1317
+ 1325 992
= 1323 1326
imp 1327 48
imp 1320 1328
imp 1329 48
imp 1330 48
all 1331
imp 1332 48
imp 1333 48
all 1334
imp 1335 48
imp 1336 48
all 1337
imp 1338 48
imp 1339 48
all 1340
imp 1341 48
+ 1310 15
+ 1318 24
= 1343 1344
+ 1322 35
+ 1325 45
= 1346 1347
imp 1348 48
imp 1345 1349
imp 1350 48
imp 1351 48
all 1352
imp 1353 48
imp 1354 48
all 1355
imp 1356 48
imp 1357 48
all 1358
imp 1359 48
imp 1360 48
all 1361
imp 1362 48
imp 1363 48
+ 1310 64
+ 1318 66
= 1365 1366
+ 1322 69
+ 1325 71
= 1368 1369
imp 1370 48
imp 1367 1371
imp 1372 48
imp 1373 48
all 1374
imp 1375 48
imp 1376 48
all 1377
imp 1378 48
imp 1379 48
all 1380
imp 1381 48
imp 1382 48
all 1383
imp 1384 48
imp 1364 1385
imp 1342 1386
all 1387
all 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
imp 1395 48
imp 1303 1396
imp 1397 48
imp 1398 48
imp 1244 1399
imp 1400 48
imp 1401 48
imp 1196 1402
imp 1403 48
imp 1404 48
imp 1164 1405
imp 1406 48
+ 982 64
+ 967 66
= 1408 1409
+ 1017 69
+ 1000 71
= 1411 1412
imp 1413 48
imp 1410 1414
imp 1415 48
imp 1416 48
all 1417
imp 1418 48
imp 1419 48
all 1420
imp 1421 48
imp 1422 48
all 1423
imp 1424 48
imp 1425 48
all 1426
imp 1427 48
imp 1428 88
imp 63 1429
all 1430
all 1431
all 1432
all 1433
all 1434
all 1435
all 1436
all 1437
all 1438
all 1439
all 1440
all 1441
* 128 1
* 130 4
+ 1443 1444
* 135 8
* 133 11
+ 1446 1447
+ 1445 1448
+ 1449 3
* 130 1
* 128 4
+ 1451 1452
* 133 8
* 135 11
+ 1454 1455
+ 1453 1456
+ 1457 0
= 1450 1458
* 128 8
* 130 11
+ 1460 1461
* 133 1
* 135 4
+ 1463 1464
+ 1462 1465
+ 1466 1448
+ 1467 7
* 130 8
* 128 11
+ 1469 1470
* 135 1
* 133 4
+ 1472 1473
+ 1471 1474
+ 1475 1456
+ 1476 10
= 1468 1477
imp 1478 48
imp 1459 1479
imp 1480 48
imp 1481 48
all 1482
imp 1483 48
imp 1484 48
all 1485
imp 1486 48
imp 1487 48
all 1488
imp 1489 48
imp 1490 48
all 1491
imp 1492 48
+ 1449 15
+ 1457 24
= 1494 1495
+ 1467 35
+ 1476 45
= 1497 1498
imp 1499 48
imp 1496 1500
imp 1501 48
imp 1502 48
all 1503
imp 1504 48
imp 1505 48
all 1506
imp 1507 48
imp 1508 48
all 1509
imp 1510 48
imp 1511 48
all 1512
imp 1513 48
+ 1449 64
+ 1457 66
= 1515 1516
+ 1467 69
+ 1476 71
= 1518 1519
imp 1520 48
imp 1517 1521
imp 1522 48
imp 1523 48
all 1524
imp 1525 48
imp 1526 48
all 1527
imp 1528 48
imp 1529 48
all 1530
imp 1531 48
imp 1532 48
all 1533
imp 1534 48
imp 696 1535
imp 1514 1536
imp 1493 1537
all 1538
all 1539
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
all 1552
all 1553
* 66 0
* 64 3
+ 1555 1556
* 69 10
* 71 7
+ 1558 1559
+ 1557 1560
+ 1561 766
+ 1562 147
* 64 0
* 66 3
+ 1564 1565
* 71 10
* 69 7
+ 1567 1568
+ 1566 1569
+ 1570 775
+ 1571 164
= 1563 1572
* 66 10
* 64 7
+ 1574 1575
* 71 0
* 69 3
+ 1577 1578
+ 1576 1579
+ 1580 1560
+ 1581 786
+ 1582 147
* 64 10
* 66 7
+ 1584 1585
* 69 0
* 71 3
+ 1587 1588
+ 1586 1589
+ 1590 1569
+ 1591 796
+ 1592 147
= 1583 1593
imp 1594 48
imp 1573 1595
imp 1596 48
imp 1597 48
all 1598
imp 1599 48
imp 1600 48
all 1601
imp 1602 48
imp 1603 48
all 1604
imp 1605 48
imp 1606 48
all 1607
imp 1608 48
imp 1609 48
all 1610
imp 1611 48
imp 1612 48
all 1613
imp 1614 48
imp 1615 48
all 1616
imp 1617 48
imp 1618 48
all 1619
imp 1620 48
* 66 24
* 64 15
+ 1622 1623
* 69 45
* 71 35
+ 1625 1626
+ 1624 1627
+ 1628 145
+ 1629 147
* 64 24
* 66 15
+ 1631 1632
* 71 45
* 69 35
+ 1634 1635
+ 1633 1636
+ 1637 162
+ 1638 164
= 1630 1639
* 66 45
* 64 35
+ 1641 1642
* 71 24
* 69 15
+ 1644 1645
+ 1643 1646
+ 1647 1627
+ 1648 182
+ 1649 147
* 64 45
* 66 35
+ 1651 1652
* 69 24
* 71 15
+ 1654 1655
+ 1653 1656
+ 1657 1636
+ 1658 200
+ 1659 147
= 1650 1660
imp 1661 48
imp 1640 1662
imp 1663 48
imp 1664 48
all 1665
imp 1666 48
imp 1667 48
all 1668
imp 1669 48
imp 1670 48
all 1671
imp 1672 48
imp 1673 48
all 1674
imp 1675 48
imp 1676 48
all 1677
imp 1678 48
imp 1679 48
all 1680
imp 1681 48
imp 1682 48
all 1683
imp 1684 48
imp 1685 48
all 1686
imp 1687 48
imp 1621 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
imp 63 826
imp 1621 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1710
* 1 128
* 4 130
+ 1712 1713
* 11 133
* 8 135
+ 1715 1716
+ 1714 1717
+ 1561 1718
+ 1719 147
* 4 128
* 1 130
+ 1721 1722
* 8 133
* 11 135
+ 1724 1725
+ 1723 1726
+ 1570 1727
+ 1728 164
= 1720 1729
* 1 133
* 4 135
+ 1731 1732
* 8 128
* 11 130
+ 1734 1735
+ 1733 1736
+ 1737 1717
+ 1581 1738
+ 1739 147
* 4 133
* 1 135
+ 1741 1742
* 11 128
* 8 130
+ 1744 1745
+ 1743 1746
+ 1747 1726
+ 1591 1748
+ 1749 147
= 1740 1750
imp 1751 48
imp 1730 1752
imp 1753 48
imp 1754 48
all 1755
imp 1756 48
imp 1757 48
all 1758
imp 1759 48
imp 1760 48
all 1761
imp 1762 48
imp 1763 48
all 1764
imp 1765 48
imp 1766 48
all 1767
imp 1768 48
imp 1769 48
all 1770
imp 1771 48
imp 1772 48
all 1773
imp 1774 48
imp 1775 48
all 1776
imp 1777 48
imp 88 1778
imp 1621 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
+ 14 975
+ 23 960
= 1793 1794
+ 34 1009
+ 44 992
= 1796 1797
imp 1798 48
imp 1795 1799
imp 1800 48
imp 1801 48
all 1802
imp 1803 48
imp 1804 48
all 1805
imp 1806 48
imp 1807 48
all 1808
imp 1809 48
imp 1810 48
all 1811
imp 1812 48
imp 1813 88
imp 230 1814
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
imp 1827 48
imp 1792 1828
imp 1829 48
imp 1830 48
imp 1711 1831
imp 1832 48
imp 1833 48
imp 1697 1834
imp 1835 48
imp 1836 48
imp 1554 1837
imp 1838 48
imp 1839 48
imp 1442 1840
imp 1841 48
+ 982 164
+ 967 147
= 1843 1844
+ 1017 147
+ 1000 164
= 1846 1847
imp 1848 48
imp 1845 1849
imp 1850 48
imp 1851 48
all 1852
imp 1853 48
imp 1854 48
all 1855
imp 1856 48
imp 1857 48
all 1858
imp 1859 48
imp 1860 48
all 1861
imp 1862 48
imp 1385 48
+ 982 147
+ 967 164
= 1865 1866
+ 1000 147
= 1846 1868
imp 1869 48
imp 1867 1870
imp 1871 48
imp 1872 48
all 1873
imp 1874 48
imp 1875 48
all 1876
imp 1877 48
imp 1878 48
all 1879
imp 1880 48
imp 1881 48
all 1882
imp 1883 48
imp 1864 1884
imp 1428 1885
imp 1863 1886
all 1887
all 1888
all 1889
all 1890
all 1891
all 1892
all 1893
all 1894
v n23
* 66 1896
v n22
* 64 1898
+ 1897 1899
v n21
* 69 1901
v n20
* 71 1903
+ 1902 1904
+ 1900 1905
+ 1906 1718
+ 1907 147
* 64 1896
* 66 1898
+ 1909 1910
* 71 1901
* 69 1903
+ 1912 1913
+ 1911 1914
+ 1915 1727
+ 1916 164
= 1908 1917
* 66 1901
* 64 1903
+ 1919 1920
* 71 1896
* 69 1898
+ 1922 1923
+ 1921 1924
+ 1925 1905
+ 1926 1738
+ 1927 147
* 64 1901
* 66 1903
+ 1929 1930
* 69 1896
* 71 1898
+ 1932 1933
+ 1931 1934
+ 1935 1914
+ 1936 1748
+ 1937 147
= 1928 1938
imp 1939 48
imp 1918 1940
imp 1941 48
imp 1942 48
all 1943
imp 1944 48
imp 1945 48
all 1946
imp 1947 48
imp 1948 48
all 1949
imp 1950 48
imp 1951 48
all 1952
imp 1953 48
imp 1954 48
all 1955
imp 1956 48
imp 1957 48
all 1958
imp 1959 48
imp 1960 48
all 1961
imp 1962 48
imp 1963 48
all 1964
imp 1965 48
* 147 0
* 164 3
+ 1967 1968
* 147 10
* 147 7
+ 1970 1971
+ 1969 1972
+ 130 1973
+ 982 1974
* 164 0
* 147 3
+ 1976 1977
+ 1978 1972
+ 128 1979
+ 967 1980
= 1975 1981
* 164 7
+ 1970 1983
+ 1967 1977
+ 1984 1985
+ 1986 1972
+ 135 1987
+ 1017 1988
* 164 10
+ 1990 1971
+ 1991 1985
+ 1992 1972
+ 133 1993
+ 1000 1994
= 1989 1995
imp 1996 48
imp 1982 1997
imp 1998 48
imp 1999 48
all 2000
imp 2001 48
imp 2002 48
all 2003
imp 2004 48
imp 2005 48
all 2006
imp 2007 48
imp 2008 48
all 2009
imp 2010 48
+ 1985 1991
+ 130 2012
+ 407 2013
+ 1985 1984
+ 128 2015
+ 423 2016
= 2014 2017
+ 1972 1969
+ 2019 1991
+ 135 2020
+ 438 2021
+ 1972 1978
+ 2023 1984
+ 133 2024
+ 453 2025
= 2022 2026
imp 2027 48
imp 2018 2028
imp 2029 48
imp 2030 48
all 2031
imp 2032 48
imp 2033 48
all 2034
imp 2035 48
imp 2036 48
all 2037
imp 2038 48
imp 2039 48
all 2040
imp 2041 48
imp 1864 1621
imp 2042 2043
imp 2011 2044
imp 1966 2045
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
all 2056
all 2057
all 2058
all 2059
all 2060
all 2061
+ 1978 1984
+ 130 2063
+ 407 2064
+ 1969 1991
+ 128 2066
+ 423 2067
= 2065 2068
+ 1991 1978
+ 2070 1984
+ 135 2071
+ 438 2072
+ 1984 1969
+ 2074 1991
+ 133 2075
+ 453 2076
= 2073 2077
imp 2078 48
imp 2069 2079
imp 2080 48
imp 2081 48
all 2082
imp 2083 48
imp 2084 48
all 2085
imp 2086 48
imp 2087 48
all 2088
imp 2089 48
imp 2090 48
all 2091
imp 2092 48
imp 2093 2043
imp 2011 2094
imp 1966 2095
all 2096
all 2097
all 2098
all 2099
all 2100
all 2101
all 2102
all 2103
all 2104
all 2105
all 2106
all 2107
all 2108
all 2109
all 2110
all 2111
+ 982 2013
+ 967 2016
= 2113 2114
+ 1017 2021
+ 1000 2025
= 2116 2117
imp 2118 48
imp 2115 2119
imp 2120 48
imp 2121 48
all 2122
imp 2123 48
imp 2124 48
all 2125
imp 2126 48
imp 2127 48
all 2128
imp 2129 48
imp 2130 48
all 2131
imp 2132 48
imp 2133 2094
imp 1966 2134
all 2135
all 2136
all 2137
all 2138
all 2139
all 2140
all 2141
all 2142
all 2143
all 2144
all 2145
all 2146
all 2147
all 2148
all 2149
all 2150
imp 2151 48
imp 2112 2152
imp 2153 48
imp 2154 48
imp 2062 2155
imp 2156 48
imp 2157 48
imp 1895 2158
imp 2159 48
imp 1842 2160
imp 1407 2161
imp 1130 2162
imp 943 2163
imp 614 2164"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 5 1
= 25 5
bot
imp 86 87
all 88
imp 89 87
imp 85 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 87
all 97
imp 98 87
= 95 5
imp 100 87
all 101
imp 102 87
imp 90 103
imp 99 104
all 105
all 106
all 107
= 7 5
imp 109 87
all 110
imp 111 87
imp 112 87
all 113
s 17
+ 115 1
= 116 5
imp 117 87
all 118
imp 119 87
imp 85 87
imp 120 121
all 122
all 123
s 51
s 125
* 126 5
+ 17 127
* 126 1
+ 0 129
= 128 130
imp 131 87
all 132
imp 133 87
imp 134 87
all 135
imp 136 87
imp 137 87
+ 51 129
= 128 139
imp 140 87
all 141
imp 142 87
imp 143 87
all 144
imp 145 87
imp 146 87
+ 125 129
= 128 148
imp 149 87
all 150
imp 151 87
imp 152 87
all 153
imp 154 87
imp 147 155
imp 138 156
all 157
+ 94 127
+ 17 0
+ 160 129
= 159 161
imp 162 87
all 163
imp 164 87
imp 165 87
all 166
imp 167 87
imp 168 87
+ 17 51
+ 170 129
= 159 171
imp 172 87
all 173
imp 174 87
imp 175 87
all 176
imp 177 87
imp 178 87
+ 17 125
+ 180 129
= 159 181
imp 182 87
all 183
imp 184 87
imp 185 87
all 186
imp 187 87
imp 179 188
imp 169 189
all 190
all 191
v n11
v n9
+ 193 194
+ 195 127
v n10
v n8
+ 197 198
+ 199 94
+ 200 129
= 196 201
imp 202 87
all 203
imp 204 87
imp 205 87
all 206
imp 207 87
v n7
v n5
+ 209 210
+ 211 127
v n6
v n4
+ 213 214
+ 215 17
+ 216 129
= 212 217
imp 218 87
all 219
imp 220 87
imp 221 87
all 222
imp 223 87
* 193 209
* 197 213
+ 225 226
* 198 210
* 194 214
+ 228 229
+ 227 230
* 193 210
* 197 214
+ 232 233
* 194 209
* 198 213
+ 235 236
+ 234 237
+ 238 230
+ 231 239
+ 240 127
* 197 209
* 193 213
+ 242 243
* 194 210
* 198 214
+ 245 246
+ 244 247
* 197 210
* 193 214
+ 249 250
* 198 209
* 194 213
+ 252 253
+ 251 254
+ 255 247
+ 248 256
* 94 17
+ 257 258
+ 259 129
= 241 260
imp 261 87
all 262
imp 263 87
imp 264 87
all 265
imp 266 87
imp 224 267
imp 208 268
all 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
* 213 94
* 209 17
+ 280 281
+ 247 282
* 194 94
* 198 17
+ 284 285
* 209 210
* 213 214
+ 287 288
+ 286 289
+ 290 282
+ 283 291
+ 292 127
* 209 94
* 213 17
+ 294 295
+ 230 296
* 198 94
* 194 17
+ 298 299
* 213 210
* 209 214
+ 301 302
+ 300 303
+ 304 296
+ 297 305
+ 306 0
+ 307 129
= 293 308
imp 309 87
all 310
imp 311 87
imp 312 87
all 313
imp 314 87
+ 194 209
+ 316 127
+ 198 213
+ 318 0
+ 319 129
= 317 320
imp 321 87
all 322
imp 323 87
imp 324 87
all 325
imp 326 87
imp 327 87
+ 210 94
+ 329 127
+ 214 17
+ 331 0
+ 332 129
= 330 333
imp 334 87
all 335
imp 336 87
imp 337 87
all 338
imp 339 87
imp 328 340
imp 315 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
* 0 94
* 51 17
+ 351 352
* 0 5
* 51 1
+ 354 355
+ 353 356
+ 357 248
* 51 94
* 0 17
+ 359 360
* 51 5
+ 362 48
+ 361 363
+ 364 231
= 358 365
+ 356 361
+ 367 356
+ 368 256
+ 363 353
+ 370 363
+ 371 239
= 369 372
imp 373 87
imp 366 374
imp 375 87
imp 376 87
all 377
imp 378 87
imp 379 87
all 380
imp 381 87
imp 382 87
all 383
imp 384 87
imp 385 87
all 386
imp 387 87
+ 357 197
+ 364 193
= 389 390
+ 368 198
+ 371 194
= 392 393
imp 394 87
imp 391 395
imp 396 87
imp 397 87
all 398
imp 399 87
imp 400 87
all 401
imp 402 87
imp 403 87
all 404
imp 405 87
imp 406 87
all 407
imp 408 87
imp 409 87
+ 357 213
+ 364 209
= 411 412
+ 368 214
+ 371 210
= 414 415
imp 416 87
imp 413 417
imp 418 87
imp 419 87
all 420
imp 421 87
imp 422 87
all 423
imp 424 87
imp 425 87
all 426
imp 427 87
imp 428 87
all 429
imp 430 87
imp 410 431
imp 388 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
imp 441 87
imp 350 442
imp 443 87
imp 444 87
imp 279 445
imp 446 87
imp 447 87
imp 192 448
imp 449 87
imp 450 87
imp 158 451
imp 452 87
imp 453 441
+ 210 17
+ 214 94
= 455 456
= 95 18
+ 210 1
+ 214 5
= 459 460
imp 458 461
imp 457 462
all 463
all 464
all 465
all 466
all 467
all 468
+ 193 213
+ 197 209
= 470 471
+ 194 214
+ 198 210
= 473 474
imp 475 87
imp 472 476
imp 477 87
+ 209 17
+ 213 94
= 479 480
imp 461 87
imp 481 482
imp 483 87
+ 193 17
+ 197 94
= 485 486
+ 194 1
+ 198 5
= 488 489
imp 490 87
imp 487 491
imp 492 87
imp 484 493
imp 478 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504
all 505
all 506
v n15
* 508 94
v n14
* 510 17
+ 509 511
v n12
* 513 5
v n13
* 515 1
+ 514 516
+ 512 517
+ 518 197
* 510 94
* 508 17
+ 520 521
* 515 5
* 513 1
+ 523 524
+ 522 525
+ 526 193
= 519 527
* 508 5
* 510 1
+ 529 530
* 515 94
* 513 17
+ 532 533
+ 531 534
+ 535 517
+ 536 198
* 510 5
* 508 1
+ 538 539
* 513 94
* 515 17
+ 541 542
+ 540 543
+ 544 525
+ 545 194
= 537 546
imp 547 87
imp 528 548
imp 549 87
imp 550 87
all 551
imp 552 87
imp 553 87
all 554
imp 555 87
imp 556 87
all 557
imp 558 87
imp 559 87
all 560
imp 561 87
+ 518 213
+ 526 209
= 563 564
+ 536 214
+ 545 210
= 566 567
imp 568 87
imp 565 569
imp 570 87
imp 571 87
all 572
imp 573 87
imp 574 87
all 575
imp 576 87
imp 577 87
all 578
imp 579 87
imp 580 87
all 581
imp 582 87
imp 484 583
imp 562 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596
* 214 5
* 210 1
+ 598 599
+ 296 600
+ 601 213
* 210 5
* 214 1
+ 603 604
+ 282 605
+ 606 209
= 602 607
* 209 5
* 213 1
+ 609 610
* 210 94
* 214 17
+ 612 613
+ 611 614
+ 615 600
+ 616 214
* 213 5
* 209 1
+ 618 619
* 214 94
* 210 17
+ 621 622
+ 620 623
+ 624 605
+ 625 210
= 617 626
imp 627 87
imp 608 628
imp 629 87
imp 630 87
all 631
imp 632 87
imp 633 87
all 634
imp 635 87
imp 636 87
all 637
imp 638 87
imp 639 87
all 640
imp 641 87
all 642
all 643
all 644
all 645
+ 5 17
+ 1 94
= 647 648
imp 458 649
all 650
all 651
all 652
all 653
+ 94 213
+ 17 209
= 655 656
+ 5 214
+ 1 210
= 658 659
imp 660 87
imp 657 661
imp 662 87
imp 484 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
+ 193 0
+ 197 0
= 673 674
+ 194 0
+ 198 0
= 676 677
imp 678 87
imp 675 679
imp 680 87
imp 681 87
* 197 94
* 193 17
+ 683 684
* 194 5
* 198 1
+ 686 687
+ 685 688
+ 231 689
* 193 94
* 197 17
+ 691 692
* 198 5
* 194 1
+ 694 695
+ 693 696
+ 248 697
= 690 698
* 197 5
* 193 1
+ 700 701
+ 702 300
+ 703 688
+ 239 704
* 193 5
* 197 1
+ 706 707
+ 708 286
+ 709 696
+ 256 710
= 705 711
imp 712 87
imp 699 713
imp 714 87
imp 715 484
imp 682 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
all 727
all 728
+ 209 0
+ 213 0
= 730 731
+ 210 0
+ 214 0
= 733 734
imp 735 87
imp 732 736
imp 737 87
imp 738 87
+ 94 0
= 740 160
+ 5 0
+ 1 0
= 742 743
imp 744 87
imp 741 745
imp 746 87
imp 747 87
+ 601 0
+ 606 0
= 749 750
+ 616 0
+ 625 0
= 752 753
imp 754 87
imp 751 755
imp 756 87
imp 757 87
imp 748 758
imp 739 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
+ 606 51
= 749 769
imp 770 755
imp 771 87
imp 772 87
all 773
imp 774 87
imp 775 87
all 776
imp 777 87
imp 778 87
all 779
imp 780 87
imp 781 87
all 782
imp 783 87
imp 784 748
all 785
all 786
all 787
all 788
= 740 170
imp 790 745
imp 791 87
imp 792 87
+ 94 51
= 794 160
imp 795 745
imp 796 87
imp 797 87
+ 1 51
= 742 799
imp 800 87
imp 741 801
imp 802 87
imp 803 87
+ 5 51
= 805 743
imp 806 87
imp 741 807
imp 808 87
imp 809 87
imp 790 801
imp 811 87
imp 812 87
imp 795 807
imp 814 87
imp 813 815
imp 810 816
imp 804 817
imp 798 818
imp 793 819
imp 784 820
all 821
all 822
all 823
all 824
imp 825 87
imp 789 826
imp 827 87
imp 828 87
imp 768 829
imp 830 87
imp 831 87
imp 729 832
imp 833 87
imp 834 729
+ 0 0
+ 51 0
= 836 837
= 837 836
imp 839 87
imp 838 840
imp 841 87
imp 842 87
+ 209 214
+ 213 210
= 844 845
+ 209 94
+ 214 1
+ 847 848
+ 213 17
+ 210 5
+ 850 851
= 849 852
imp 458 853
imp 846 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
* 455 5
* 456 1
+ 864 865
* 94 5
+ 867 67
+ 600 868
+ 866 869
* 456 5
* 455 1
+ 871 872
* 94 1
+ 66 874
+ 605 875
+ 873 876
= 870 877
all 878
all 879
all 880
all 881
all 882
all 883
+ 211 17
* 885 5
+ 215 94
* 887 1
+ 886 888
+ 620 600
+ 890 868
+ 889 891
* 887 5
* 885 1
+ 893 894
+ 611 605
+ 896 875
+ 895 897
= 892 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
= 18 95
imp 458 908
all 909
all 910
all 911
all 912
+ 515 197
+ 316 214
+ 914 915
+ 25 193
+ 916 917
+ 513 198
+ 919 213
+ 329 5
+ 920 921
+ 918 922
+ 513 193
+ 318 210
+ 924 925
+ 94 5
+ 927 197
+ 926 928
+ 515 194
+ 930 209
+ 331 1
+ 931 932
+ 929 933
= 923 934
all 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
+ 515 193
+ 950 17
+ 194 213
+ 951 952
+ 1 214
+ 954 209
+ 953 955
+ 513 197
+ 957 198
+ 958 921
+ 956 959
+ 957 94
+ 198 209
+ 961 962
+ 5 210
+ 964 213
+ 963 965
+ 950 194
+ 967 932
+ 966 968
= 960 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
all 983
+ 329 1
* 209 985
+ 331 5
* 213 987
+ 986 988
+ 303 282
+ 990 611
+ 989 991
* 213 985
* 209 987
+ 993 994
+ 289 296
+ 996 620
+ 995 997
= 992 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
* 614 5
* 623 1
+ 1008 1009
* 214 868
* 210 875
+ 1011 1012
+ 1010 1013
* 623 5
* 614 1
+ 1015 1016
* 210 868
* 214 875
+ 1018 1019
+ 1017 1020
= 1014 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
* 210 95
* 214 18
+ 1029 1030
+ 623 605
+ 1031 1032
* 214 95
* 210 18
+ 1034 1035
+ 614 600
+ 1036 1037
= 1033 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
* 231 94
* 248 17
+ 1046 1047
* 256 5
* 239 1
+ 1049 1050
+ 1048 1051
* 197 601
* 193 606
+ 1053 1054
* 194 616
* 198 625
+ 1056 1057
+ 1055 1058
+ 1052 1059
* 248 94
* 231 17
+ 1061 1062
* 239 5
* 256 1
+ 1064 1065
+ 1063 1066
* 193 601
* 197 606
+ 1068 1069
* 198 616
* 194 625
+ 1071 1072
+ 1070 1073
+ 1067 1074
= 1060 1075
* 231 5
* 248 1
+ 1077 1078
* 239 94
* 256 17
+ 1080 1081
+ 1079 1082
+ 1083 1051
* 197 616
* 193 625
+ 1085 1086
* 198 601
* 194 606
+ 1088 1089
+ 1087 1090
+ 1091 1058
+ 1084 1092
* 248 5
* 231 1
+ 1094 1095
* 256 94
* 239 17
+ 1097 1098
+ 1096 1099
+ 1100 1066
* 193 616
* 197 625
+ 1102 1103
* 194 601
* 198 606
+ 1105 1106
+ 1104 1107
+ 1108 1073
+ 1101 1109
= 1093 1110
imp 1111 87
imp 1076 1112
imp 1113 87
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
= 876 869
imp 457 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
= 601 606
imp 458 1135
imp 846 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
+ 508 197
+ 510 193
= 1146 1147
+ 515 198
+ 513 194
= 1149 1150
imp 1151 87
imp 1148 1152
imp 1153 87
* 508 209
* 510 213
+ 1155 1156
* 513 210
* 515 214
+ 1158 1159
+ 1157 1160
+ 1161 689
* 510 209
* 508 213
+ 1163 1164
* 515 210
* 513 214
+ 1166 1167
+ 1165 1168
+ 1169 697
= 1162 1170
* 508 210
* 510 214
+ 1172 1173
* 515 209
* 513 213
+ 1175 1176
+ 1174 1177
+ 1178 1160
+ 1179 704
* 510 210
* 508 214
+ 1181 1182
* 513 209
* 515 213
+ 1184 1185
+ 1183 1186
+ 1187 1168
+ 1188 710
= 1180 1189
imp 1190 87
imp 1171 1191
imp 1192 87
imp 484 1193
imp 1154 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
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
* 17 209
* 94 213
+ 1212 1213
* 5 210
* 1 214
+ 1215 1216
+ 1214 1217
+ 601 1218
* 94 209
* 17 213
+ 1220 1221
* 1 210
* 5 214
+ 1223 1224
+ 1222 1225
+ 606 1226
= 1219 1227
* 17 210
* 94 214
+ 1229 1230
* 1 209
* 5 213
+ 1232 1233
+ 1231 1234
+ 1235 1217
+ 616 1236
* 94 210
* 17 214
+ 1238 1239
* 5 209
* 1 213
+ 1241 1242
+ 1240 1243
+ 1244 1225
+ 625 1245
= 1237 1246
imp 1247 87
imp 1228 1248
imp 1249 87
all 1250
all 1251
all 1252
all 1253
all 1254
all 1255
all 1256
all 1257
+ 94 17
+ 17 94
= 1259 1260
imp 14 87
imp 1261 1262
imp 1263 87
all 1264
all 1265
all 1266
all 1267
* 94 51
* 17 0
+ 1269 1270
* 1 0
* 5 0
+ 1272 1273
+ 1271 1274
+ 1275 17
* 17 51
* 94 0
+ 1277 1278
+ 1273 1272
+ 1279 1280
+ 1281 94
= 1276 1282
+ 1278 1270
* 5 51
+ 1285 1272
+ 1284 1286
+ 1287 1274
+ 1288 1
+ 1270 1278
+ 52 1273
+ 1290 1291
+ 1292 1280
+ 1293 5
= 1289 1294
imp 1295 87
imp 1283 1296
imp 1297 87
all 1298
all 1299
all 1300
all 1301
+ 697 213
+ 689 209
= 1303 1304
+ 710 214
+ 704 210
= 1306 1307
imp 1308 87
imp 1305 1309
imp 1310 87
imp 1311 87
all 1312
imp 1313 87
imp 1314 87
all 1315
imp 1316 87
imp 1317 87
all 1318
imp 1319 87
imp 1320 87
all 1321
imp 1322 87
imp 1323 583
imp 562 1324
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
all 1336
v n19
* 1338 94
v n18
* 1340 17
+ 1339 1341
v n16
* 1343 5
v n17
* 1345 1
+ 1344 1346
+ 1342 1347
+ 1348 510
* 1340 94
* 1338 17
+ 1350 1351
* 1345 5
* 1343 1
+ 1353 1354
+ 1352 1355
+ 1356 508
= 1349 1357
* 1338 5
* 1340 1
+ 1359 1360
* 1345 94
* 1343 17
+ 1362 1363
+ 1361 1364
+ 1365 1347
+ 1366 513
* 1340 5
* 1338 1
+ 1368 1369
* 1343 94
* 1345 17
+ 1371 1372
+ 1370 1373
+ 1374 1355
+ 1375 515
= 1367 1376
imp 1377 87
imp 1358 1378
imp 1379 87
imp 1380 87
all 1381
imp 1382 87
imp 1383 87
all 1384
imp 1385 87
imp 1386 87
all 1387
imp 1388 87
imp 1389 87
all 1390
imp 1391 87
+ 1348 197
+ 1356 193
= 1393 1394
+ 1366 198
+ 1375 194
= 1396 1397
imp 1398 87
imp 1395 1399
imp 1400 87
imp 1401 87
all 1402
imp 1403 87
imp 1404 87
all 1405
imp 1406 87
imp 1407 87
all 1408
imp 1409 87
imp 1410 87
all 1411
imp 1412 87
* 209 1338
* 213 1340
+ 1414 1415
* 214 1345
* 210 1343
+ 1417 1418
+ 1416 1419
* 94 508
* 17 510
+ 1421 1422
* 1 515
* 5 513
+ 1424 1425
+ 1423 1426
+ 1420 1427
+ 1428 197
* 213 1338
* 209 1340
+ 1430 1431
* 210 1345
* 214 1343
+ 1433 1434
+ 1432 1435
* 17 508
* 94 510
+ 1437 1438
* 5 515
* 1 513
+ 1440 1441
+ 1439 1442
+ 1436 1443
+ 1444 193
= 1429 1445
* 209 1345
* 213 1343
+ 1447 1448
* 210 1338
* 214 1340
+ 1450 1451
+ 1449 1452
+ 1453 1419
* 94 515
* 17 513
+ 1455 1456
* 5 508
* 1 510
+ 1458 1459
+ 1457 1460
+ 1461 1426
+ 1454 1462
+ 1463 198
* 213 1345
* 209 1343
+ 1465 1466
* 214 1338
* 210 1340
+ 1468 1469
+ 1467 1470
+ 1471 1435
* 17 515
* 94 513
+ 1473 1474
* 1 508
* 5 510
+ 1476 1477
+ 1475 1478
+ 1479 1442
+ 1472 1480
+ 1481 194
= 1464 1482
imp 1483 87
imp 1446 1484
imp 1485 87
imp 1486 87
all 1487
imp 1488 87
imp 1489 87
all 1490
imp 1491 87
imp 1492 87
all 1493
imp 1494 87
imp 1495 87
all 1496
imp 1497 87
imp 1498 87
all 1499
imp 1500 87
imp 1501 87
all 1502
imp 1503 87
imp 1504 87
all 1505
imp 1506 87
imp 1507 87
all 1508
imp 1509 87
+ 1348 213
+ 1356 209
= 1511 1512
+ 1366 214
+ 1375 210
= 1514 1515
imp 1516 87
imp 1513 1517
imp 1518 87
imp 1519 87
all 1520
imp 1521 87
imp 1522 87
all 1523
imp 1524 87
imp 1525 87
all 1526
imp 1527 87
imp 1528 87
all 1529
imp 1530 87
imp 1510 1531
imp 1413 1532
imp 1392 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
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
* 209 508
* 213 510
+ 1551 1552
* 214 515
* 210 513
+ 1554 1555
+ 1553 1556
* 94 193
* 17 197
+ 1558 1559
* 1 194
* 5 198
+ 1561 1562
+ 1560 1563
+ 1557 1564
+ 1565 0
* 213 508
* 209 510
+ 1567 1568
* 210 515
* 214 513
+ 1570 1571
+ 1569 1572
* 17 193
* 94 197
+ 1574 1575
* 5 194
* 1 198
+ 1577 1578
+ 1576 1579
+ 1573 1580
+ 1581 51
= 1566 1582
* 209 515
* 213 513
+ 1584 1585
* 210 508
* 214 510
+ 1587 1588
+ 1586 1589
+ 1590 1556
* 94 194
* 17 198
+ 1592 1593
* 5 193
* 1 197
+ 1595 1596
+ 1594 1597
+ 1598 1563
+ 1591 1599
+ 1600 0
* 213 515
* 209 513
+ 1602 1603
* 214 508
* 210 510
+ 1605 1606
+ 1604 1607
+ 1608 1572
* 17 194
* 94 198
+ 1610 1611
* 1 193
* 5 197
+ 1613 1614
+ 1612 1615
+ 1616 1579
+ 1609 1617
+ 1618 0
= 1601 1619
imp 1620 87
imp 1583 1621
imp 1622 87
imp 1623 87
all 1624
imp 1625 87
imp 1626 87
all 1627
imp 1628 87
imp 1629 87
all 1630
imp 1631 87
imp 1632 87
all 1633
imp 1634 87
imp 1635 87
all 1636
imp 1637 87
imp 1638 87
all 1639
imp 1640 87
imp 1641 87
all 1642
imp 1643 87
imp 1644 87
all 1645
imp 1646 87
* 209 193
* 213 197
+ 1648 1649
* 214 194
* 210 198
+ 1651 1652
+ 1650 1653
+ 1654 1427
+ 1655 0
* 213 193
* 209 197
+ 1657 1658
* 210 194
* 214 198
+ 1660 1661
+ 1659 1662
+ 1663 1443
+ 1664 51
= 1656 1665
* 209 194
* 213 198
+ 1667 1668
* 210 193
* 214 197
+ 1670 1671
+ 1669 1672
+ 1673 1653
+ 1674 1462
+ 1675 0
* 213 194
* 209 198
+ 1677 1678
* 214 193
* 210 197
+ 1680 1681
+ 1679 1682
+ 1683 1662
+ 1684 1480
+ 1685 0
= 1676 1686
imp 1687 87
imp 1666 1688
imp 1689 87
imp 1690 87
all 1691
imp 1692 87
imp 1693 87
all 1694
imp 1695 87
imp 1696 87
all 1697
imp 1698 87
imp 1699 87
all 1700
imp 1701 87
imp 1702 87
all 1703
imp 1704 87
imp 1705 87
all 1706
imp 1707 87
imp 1708 87
all 1709
imp 1710 87
imp 1711 87
all 1712
imp 1713 87
imp 1647 1714
all 1715
all 1716
all 1717
all 1718
all 1719
all 1720
all 1721
all 1722
+ 1420 1564
+ 1724 0
+ 1436 1580
+ 1726 51
= 1725 1727
+ 1454 1599
+ 1729 0
+ 1472 1617
+ 1731 0
= 1730 1732
imp 1733 87
imp 1728 1734
imp 1735 87
imp 1736 87
all 1737
imp 1738 87
imp 1739 87
all 1740
imp 1741 87
imp 1742 87
all 1743
imp 1744 87
imp 1745 87
all 1746
imp 1747 87
imp 1748 87
all 1749
imp 1750 87
imp 1751 87
all 1752
imp 1753 87
imp 1754 87
all 1755
imp 1756 87
imp 1757 87
all 1758
imp 1759 87
imp 562 1760
imp 1647 1761
all 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
* 94 1338
* 17 1340
+ 1775 1776
* 1 1345
* 5 1343
+ 1778 1779
+ 1777 1780
+ 1557 1781
+ 1782 0
* 17 1338
* 94 1340
+ 1784 1785
* 5 1345
* 1 1343
+ 1787 1788
+ 1786 1789
+ 1573 1790
+ 1791 51
= 1783 1792
* 94 1345
* 17 1343
+ 1794 1795
* 5 1338
* 1 1340
+ 1797 1798
+ 1796 1799
+ 1800 1780
+ 1591 1801
+ 1802 0
* 17 1345
* 94 1343
+ 1804 1805
* 1 1338
* 5 1340
+ 1807 1808
+ 1806 1809
+ 1810 1789
+ 1609 1811
+ 1812 0
= 1803 1813
imp 1814 87
imp 1793 1815
imp 1816 87
imp 1817 87
all 1818
imp 1819 87
imp 1820 87
all 1821
imp 1822 87
imp 1823 87
all 1824
imp 1825 87
imp 1826 87
all 1827
imp 1828 87
imp 1829 87
all 1830
imp 1831 87
imp 1832 87
all 1833
imp 1834 87
imp 1835 87
all 1836
imp 1837 87
imp 1838 87
all 1839
imp 1840 87
imp 583 1841
imp 1647 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
all 1850
all 1851
all 1852
all 1853
all 1854
+ 1428 0
+ 1444 51
= 1856 1857
+ 1463 0
+ 1481 0
= 1859 1860
imp 1861 87
imp 1858 1862
imp 1863 87
imp 1864 87
all 1865
imp 1866 87
imp 1867 87
all 1868
imp 1869 87
imp 1870 87
all 1871
imp 1872 87
imp 1873 87
all 1874
imp 1875 87
imp 1876 87
all 1877
imp 1878 87
imp 1879 87
all 1880
imp 1881 87
imp 1882 87
all 1883
imp 1884 87
imp 1885 87
all 1886
imp 1887 87
+ 518 248
+ 526 231
= 1889 1890
+ 536 256
+ 545 239
= 1892 1893
imp 1894 87
imp 1891 1895
imp 1896 87
imp 1897 87
all 1898
imp 1899 87
imp 1900 87
all 1901
imp 1902 87
imp 1903 87
all 1904
imp 1905 87
imp 1906 87
all 1907
imp 1908 87
imp 1909 583
imp 1888 1910
all 1911
all 1912
all 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
imp 1923 87
imp 1855 1924
imp 1925 87
imp 1926 87
imp 1774 1927
imp 1928 87
imp 1929 87
imp 1723 1930
imp 1931 87
imp 1932 87
imp 1550 1933
imp 1934 87
imp 1935 87
imp 1337 1936
imp 1937 87
imp 1938 1337
+ 697 51
+ 689 0
= 1940 1941
+ 710 0
+ 704 51
= 1943 1944
imp 1945 87
imp 1942 1946
imp 1947 87
imp 1948 87
all 1949
imp 1950 87
imp 1951 87
all 1952
imp 1953 87
imp 1954 87
all 1955
imp 1956 87
imp 1957 87
all 1958
imp 1959 87
imp 431 87
+ 697 0
+ 689 51
= 1962 1963
+ 704 0
= 1943 1965
imp 1966 87
imp 1964 1967
imp 1968 87
imp 1969 87
all 1970
imp 1971 87
imp 1972 87
all 1973
imp 1974 87
imp 1975 87
all 1976
imp 1977 87
imp 1978 87
all 1979
imp 1980 87
imp 1961 1981
imp 1323 1982
imp 1960 1983
all 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
all 1991
imp 1938 1992
imp 453 1993
imp 834 1994
= 258 0
= 56 0
imp 1997 87
imp 1996 1998
imp 1999 87
+ 601 510
+ 606 508
= 2001 2002
+ 616 513
+ 625 515
= 2004 2005
imp 2006 87
imp 2003 2007
imp 2008 87
imp 2009 87
all 2010
imp 2011 87
imp 2012 87
all 2013
imp 2014 87
imp 2015 87
all 2016
imp 2017 87
imp 2018 87
all 2019
imp 2020 87
+ 601 197
+ 606 193
= 2022 2023
+ 616 198
+ 625 194
= 2025 2026
imp 2027 87
imp 2024 2028
imp 2029 87
imp 2030 87
all 2031
imp 2032 87
imp 2033 87
all 2034
imp 2035 87
imp 2036 87
all 2037
imp 2038 87
imp 2039 87
all 2040
imp 2041 87
imp 1510 87
imp 2042 2043
imp 2044 87
imp 2045 87
imp 2021 2046
imp 2047 87
imp 2048 87
imp 2000 2049
imp 2050 87
imp 2051 87
all 2052
imp 2053 87
imp 2054 87
all 2055
imp 2056 87
imp 2057 87
all 2058
imp 2059 87
imp 2060 87
all 2061
imp 2062 87
all 2063
all 2064
all 2065
all 2066
all 2067
all 2068
all 2069
all 2070
imp 784 1888
imp 1510 2072
all 2073
all 2074
all 2075
all 2076
all 2077
all 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
* 508 193
* 510 197
+ 2086 2087
* 513 194
* 515 198
+ 2089 2090
+ 2088 2091
* 94 2092
* 510 193
* 508 197
+ 2094 2095
* 515 194
* 513 198
+ 2097 2098
+ 2096 2099
* 17 2100
+ 2093 2101
* 508 194
* 510 198
+ 2103 2104
* 515 193
* 513 197
+ 2106 2107
+ 2105 2108
+ 2109 2091
* 1 2110
* 510 194
* 508 198
+ 2112 2113
* 513 193
* 515 197
+ 2115 2116
+ 2114 2117
+ 2118 2099
* 5 2119
+ 2111 2120
+ 2102 2121
+ 1420 2122
+ 2123 0
* 17 2092
* 94 2100
+ 2125 2126
* 5 2110
* 1 2119
+ 2128 2129
+ 2127 2130
+ 1436 2131
+ 2132 51
= 2124 2133
* 94 2110
* 17 2119
+ 2135 2136
* 5 2092
* 1 2100
+ 2138 2139
+ 2137 2140
+ 2141 2121
+ 1454 2142
+ 2143 0
* 17 2110
* 94 2119
+ 2145 2146
* 1 2092
* 5 2100
+ 2148 2149
+ 2147 2150
+ 2151 2130
+ 1472 2152
+ 2153 0
= 2144 2154
imp 2155 87
imp 2134 2156
imp 2157 87
imp 2158 87
all 2159
imp 2160 87
imp 2161 87
all 2162
imp 2163 87
imp 2164 87
all 2165
imp 2166 87
imp 2167 87
all 2168
imp 2169 87
imp 2170 87
all 2171
imp 2172 87
imp 2173 87
all 2174
imp 2175 87
imp 2176 87
all 2177
imp 2178 87
imp 2179 87
all 2180
imp 2181 87
imp 1760 2182
imp 1888 2183
all 2184
all 2185
all 2186
all 2187
all 2188
all 2189
all 2190
all 2191
all 2192
all 2193
all 2194
all 2195
imp 2196 87
imp 2085 2197
imp 2198 87
imp 2199 87
imp 2071 2200
imp 2201 87
imp 2202 2071
+ 518 471
+ 526 470
= 2204 2205
+ 536 474
+ 545 473
= 2207 2208
imp 2209 87
imp 2206 2210
imp 2211 87
imp 2212 87
all 2213
imp 2214 87
imp 2215 87
all 2216
imp 2217 87
imp 2218 87
all 2219
imp 2220 87
imp 2221 87
all 2222
imp 2223 87
imp 583 2224
imp 562 2225
all 2226
all 2227
all 2228
all 2229
all 2230
all 2231
all 2232
all 2233
all 2234
all 2235
all 2236
all 2237
* 193 1338
* 197 1340
+ 2239 2240
* 198 1345
* 194 1343
+ 2242 2243
+ 2241 2244
* 209 2245
* 197 1338
* 193 1340
+ 2247 2248
* 194 1345
* 198 1343
+ 2250 2251
+ 2249 2252
* 213 2253
+ 2246 2254
* 193 1345
* 197 1343
+ 2256 2257
* 194 1338
* 198 1340
+ 2259 2260
+ 2258 2261
+ 2262 2244
* 214 2263
* 197 1345
* 193 1343
+ 2265 2266
* 198 1338
* 194 1340
+ 2268 2269
+ 2267 2270
+ 2271 2252
* 210 2272
+ 2264 2273
+ 2255 2274
* 193 508
* 197 510
+ 2276 2277
* 198 515
* 194 513
+ 2279 2280
+ 2278 2281
* 94 2282
* 197 508
* 193 510
+ 2284 2285
* 194 515
* 198 513
+ 2287 2288
+ 2286 2289
* 17 2290
+ 2283 2291
* 193 515
* 197 513
+ 2293 2294
* 194 508
* 198 510
+ 2296 2297
+ 2295 2298
+ 2299 2281
* 1 2300
* 197 515
* 193 513
+ 2302 2303
* 198 508
* 194 510
+ 2305 2306
+ 2304 2307
+ 2308 2289
* 5 2309
+ 2301 2310
+ 2292 2311
+ 2275 2312
+ 2313 197
* 213 2245
* 209 2253
+ 2315 2316
* 210 2263
* 214 2272
+ 2318 2319
+ 2317 2320
* 17 2282
* 94 2290
+ 2322 2323
* 5 2300
* 1 2309
+ 2325 2326
+ 2324 2327
+ 2321 2328
+ 2329 193
= 2314 2330
* 209 2263
* 213 2272
+ 2332 2333
* 210 2245
* 214 2253
+ 2335 2336
+ 2334 2337
+ 2338 2274
* 94 2300
* 17 2309
+ 2340 2341
* 5 2282
* 1 2290
+ 2343 2344
+ 2342 2345
+ 2346 2311
+ 2339 2347
+ 2348 198
* 213 2263
* 209 2272
+ 2350 2351
* 214 2245
* 210 2253
+ 2353 2354
+ 2352 2355
+ 2356 2320
* 17 2300
* 94 2309
+ 2358 2359
* 1 2282
* 5 2290
+ 2361 2362
+ 2360 2363
+ 2364 2327
+ 2357 2365
+ 2366 194
= 2349 2367
imp 2368 87
imp 2331 2369
imp 2370 87
imp 2371 87
all 2372
imp 2373 87
imp 2374 87
all 2375
imp 2376 87
imp 2377 87
all 2378
imp 2379 87
imp 2380 87
all 2381
imp 2382 87
imp 2383 87
all 2384
imp 2385 87
imp 2386 87
all 2387
imp 2388 87
imp 2389 87
all 2390
imp 2391 87
imp 2392 87
all 2393
imp 2394 87
imp 1888 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
all 2404
all 2405
all 2406
all 2407
* 0 193
* 51 197
+ 2409 2410
* 0 194
* 0 198
+ 2412 2413
+ 2411 2414
+ 510 2415
+ 601 2416
* 51 193
* 0 197
+ 2418 2419
+ 2420 2414
+ 508 2421
+ 606 2422
= 2417 2423
* 51 198
+ 2412 2425
+ 2409 2419
+ 2426 2427
+ 2428 2414
+ 513 2429
+ 616 2430
* 51 194
+ 2432 2413
+ 2433 2427
+ 2434 2414
+ 515 2435
+ 625 2436
= 2431 2437
imp 2438 87
imp 2424 2439
imp 2440 87
imp 2441 87
all 2442
imp 2443 87
imp 2444 87
all 2445
imp 2446 87
imp 2447 87
all 2448
imp 2449 87
imp 2450 87
all 2451
imp 2452 87
+ 2427 2433
+ 510 2454
+ 601 2455
+ 2427 2426
+ 508 2457
+ 606 2458
= 2456 2459
+ 2414 2411
+ 2461 2433
+ 513 2462
+ 616 2463
+ 2414 2420
+ 2465 2426
+ 515 2466
+ 625 2467
= 2464 2468
imp 2469 87
imp 2460 2470
imp 2471 87
imp 2472 87
all 2473
imp 2474 87
imp 2475 87
all 2476
imp 2477 87
imp 2478 87
all 2479
imp 2480 87
imp 2481 87
all 2482
imp 2483 87
+ 601 51
= 2485 750
+ 625 51
= 752 2487
imp 2488 87
imp 2486 2489
imp 2490 87
imp 2491 87
all 2492
imp 2493 87
imp 2494 87
all 2495
imp 2496 87
imp 2497 87
all 2498
imp 2499 87
imp 2500 87
all 2501
imp 2502 87
imp 2484 2503
imp 2453 2504
imp 1888 2505
all 2506
all 2507
all 2508
all 2509
all 2510
all 2511
all 2512
all 2513
all 2514
all 2515
all 2516
all 2517
+ 2420 2426
+ 510 2519
+ 601 2520
+ 2411 2433
+ 508 2522
+ 606 2523
= 2521 2524
+ 2433 2420
+ 2526 2426
+ 513 2527
+ 616 2528
+ 2426 2411
+ 2530 2433
+ 515 2531
+ 625 2532
= 2529 2533
imp 2534 87
imp 2525 2535
imp 2536 87
imp 2537 87
all 2538
imp 2539 87
imp 2540 87
all 2541
imp 2542 87
imp 2543 87
all 2544
imp 2545 87
imp 2546 87
all 2547
imp 2548 87
imp 2549 2503
imp 2453 2550
imp 1888 2551
all 2552
all 2553
all 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
all 2561
all 2562
all 2563
imp 2484 2550
imp 1888 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
all 2573
all 2574
all 2575
all 2576
all 2577
imp 2578 87
imp 2564 2579
imp 2580 87
imp 2581 87
imp 2518 2582
imp 2583 87
imp 2584 87
imp 2408 2585
imp 2586 87
imp 2587 87
imp 2238 2588
imp 2589 87
imp 2590 2518
imp 2202 2085
v n23
* 209 2593
v n22
* 213 2595
+ 2594 2596
v n21
* 214 2598
v n20
* 210 2600
+ 2599 2601
+ 2597 2602
+ 2603 1781
+ 2604 0
* 213 2593
* 209 2595
+ 2606 2607
* 210 2598
* 214 2600
+ 2609 2610
+ 2608 2611
+ 2612 1790
+ 2613 51
= 2605 2614
* 209 2598
* 213 2600
+ 2616 2617
* 210 2593
* 214 2595
+ 2619 2620
+ 2618 2621
+ 2622 2602
+ 2623 1801
+ 2624 0
* 213 2598
* 209 2600
+ 2626 2627
* 214 2593
* 210 2595
+ 2629 2630
+ 2628 2631
+ 2632 2611
+ 2633 1811
+ 2634 0
= 2625 2635
imp 2636 87
imp 2615 2637
imp 2638 87
imp 2639 87
all 2640
imp 2641 87
imp 2642 87
all 2643
imp 2644 87
imp 2645 87
all 2646
imp 2647 87
imp 2648 87
all 2649
imp 2650 87
imp 2651 87
all 2652
imp 2653 87
imp 2654 87
all 2655
imp 2656 87
imp 2657 87
all 2658
imp 2659 87
imp 2660 87
all 2661
imp 2662 87
* 0 508
* 51 510
+ 2664 2665
* 0 515
* 0 513
+ 2667 2668
+ 2666 2669
+ 1340 2670
+ 697 2671
* 51 508
* 0 510
+ 2673 2674
+ 2675 2669
+ 1338 2676
+ 689 2677
= 2672 2678
* 51 513
+ 2667 2680
+ 2664 2674
+ 2681 2682
+ 2683 2669
+ 1343 2684
+ 710 2685
* 51 515
+ 2687 2668
+ 2688 2682
+ 2689 2669
+ 1345 2690
+ 704 2691
= 2686 2692
imp 2693 87
imp 2679 2694
imp 2695 87
imp 2696 87
all 2697
imp 2698 87
imp 2699 87
all 2700
imp 2701 87
imp 2702 87
all 2703
imp 2704 87
imp 2705 87
all 2706
imp 2707 87
+ 2682 2688
+ 1340 2709
+ 601 2710
+ 2682 2681
+ 1338 2712
+ 606 2713
= 2711 2714
+ 2669 2666
+ 2716 2688
+ 1343 2717
+ 616 2718
+ 2669 2675
+ 2720 2681
+ 1345 2721
+ 625 2722
= 2719 2723
imp 2724 87
imp 2715 2725
imp 2726 87
imp 2727 87
all 2728
imp 2729 87
imp 2730 87
all 2731
imp 2732 87
imp 2733 87
all 2734
imp 2735 87
imp 2736 87
all 2737
imp 2738 87
imp 1961 1647
imp 2739 2740
imp 2708 2741
imp 2663 2742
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
all 2754
all 2755
all 2756
all 2757
all 2758
imp 1938 2759
imp 453 2760
imp 834 2761
imp 2202 2762
imp 2590 2763
imp 2590 2564
+ 2675 2681
+ 1340 2766
+ 601 2767
+ 2666 2688
+ 1338 2769
+ 606 2770
= 2768 2771
+ 2688 2675
+ 2773 2681
+ 1343 2774
+ 616 2775
+ 2681 2666
+ 2777 2688
+ 1345 2778
+ 625 2779
= 2776 2780
imp 2781 87
imp 2772 2782
imp 2783 87
imp 2784 87
all 2785
imp 2786 87
imp 2787 87
all 2788
imp 2789 87
imp 2790 87
all 2791
imp 2792 87
imp 2793 87
all 2794
imp 2795 87
imp 2796 2740
imp 2708 2797
imp 2663 2798
all 2799
all 2800
all 2801
all 2802
all 2803
all 2804
all 2805
all 2806
all 2807
all 2808
all 2809
all 2810
all 2811
all 2812
all 2813
all 2814
imp 1938 2815
imp 453 2816
imp 834 2817
imp 2202 2818
imp 2590 2819
imp 2590 2578
+ 697 2710
+ 689 2713
= 2822 2823
+ 710 2718
+ 704 2722
= 2825 2826
imp 2827 87
imp 2824 2828
imp 2829 87
imp 2830 87
all 2831
imp 2832 87
imp 2833 87
all 2834
imp 2835 87
imp 2836 87
all 2837
imp 2838 87
imp 2839 87
all 2840
imp 2841 87
imp 2842 2797
imp 2663 2843
all 2844
all 2845
all 2846
all 2847
all 2848
all 2849
all 2850
all 2851
all 2852
all 2853
all 2854
all 2855
all 2856
all 2857
all 2858
all 2859
imp 1938 2860
imp 453 2861
imp 834 2862
imp 2202 2863
imp 2590 2864
imp 2860 87
imp 2815 2866
imp 2867 87
imp 2868 87
imp 2759 2869
imp 2870 87
hyp
mp 834 2872 2872
mp 453 2873 2872
mp 1938 2874 2872
mp 1992 2872 2875
mp 2590 2872 2872
mp 2202 2877 2872
mp 834 2878 2872
mp 453 2879 2872
mp 1938 2880 2872
mp 2759 2872 2881
mp 2815 2872 2881
mp 2860 2883 2881
intro 2884
mp 2868 2882 2885
intro 2886
mp 2871 2876 2887
intro 2888
intro 2889
intro 2890
intro 2891
intro 2892
intro 2893
intro 2894
+ 601 508
+ 606 1343
= 2896 2897
+ 616 515
+ 625 510
= 2899 2900
imp 2901 87
imp 2898 2902
imp 2903 87
imp 2904 87
all 2905
imp 2906 87
imp 2907 87
all 2908
imp 2909 87
imp 2910 87
all 2911
imp 2912 87
imp 2913 87
all 2914
imp 2915 87
+ 601 193
+ 606 513
= 2917 2918
+ 625 197
= 2025 2920
imp 2921 87
imp 2919 2922
imp 2923 87
imp 2924 87
all 2925
imp 2926 87
imp 2927 87
all 2928
imp 2929 87
imp 2930 87
all 2931
imp 2932 87
imp 2933 87
all 2934
imp 2935 87
+ 2627 1430
+ 1451 1433
+ 2937 2938
+ 1805 1437
+ 1459 1425
+ 2940 2941
+ 2939 2942
+ 2943 197
+ 2617 1414
+ 1469 1417
+ 2945 2946
+ 1795 1421
+ 1477 1441
+ 2948 2949
+ 2947 2950
+ 2951 193
= 2944 2952
+ 1431 1465
+ 2601 1468
+ 2954 2955
+ 2956 2938
+ 1438 1456
+ 1779 1476
+ 2958 2959
+ 2960 2941
+ 2957 2961
+ 2962 198
+ 1415 1447
+ 2610 1450
+ 2964 2965
+ 2966 2946
+ 1422 1474
+ 1788 1458
+ 2968 2969
+ 2970 2949
+ 2967 2971
+ 2972 194
= 2963 2973
imp 2974 87
imp 2953 2975
imp 2976 87
imp 2977 87
all 2978
imp 2979 87
imp 2980 87
all 2981
imp 2982 87
imp 2983 87
all 2984
imp 2985 87
imp 2986 87
all 2987
imp 2988 87
imp 2989 87
all 2990
imp 2991 87
imp 2992 87
all 2993
imp 2994 87
imp 2995 87
all 2996
imp 2997 87
imp 2998 87
all 2999
imp 3000 87
imp 3001 87
imp 2936 3002
imp 3003 87
imp 3004 87
imp 2916 3005
imp 3006 87
imp 3007 87
imp 2000 3008
imp 3009 87
imp 3010 87
all 3011
imp 3012 87
imp 3013 87
all 3014
imp 3015 87
imp 3016 87
all 3017
imp 3018 87
imp 3019 87
all 3020
imp 3021 87
+ 601 1343
+ 606 1345
= 3023 3024
+ 616 510
+ 625 508
= 3026 3027
imp 3028 87
imp 3025 3029
imp 3030 87
imp 3031 87
all 3032
imp 3033 87
imp 3034 87
all 3035
imp 3036 87
imp 3037 87
all 3038
imp 3039 87
imp 3040 87
all 3041
imp 3042 87
+ 601 513
+ 606 515
= 3044 3045
imp 3046 2028
imp 3047 87
imp 3048 87
all 3049
imp 3050 87
imp 3051 87
all 3052
imp 3053 87
imp 3054 87
all 3055
imp 3056 87
imp 3057 87
all 3058
imp 3059 87
+ 2618 1470
+ 1796 1426
+ 3061 3062
+ 3063 197
+ 2628 1452
+ 1806 1442
+ 3065 3066
+ 3067 193
= 3064 3068
+ 1416 2611
+ 3070 1470
+ 1457 1789
+ 3072 1426
+ 3071 3073
+ 3074 198
+ 1432 2602
+ 3076 1452
+ 1475 1780
+ 3078 1442
+ 3077 3079
+ 3080 194
= 3075 3081
imp 3082 87
imp 3069 3083
imp 3084 87
imp 3085 87
all 3086
imp 3087 87
imp 3088 87
all 3089
imp 3090 87
imp 3091 87
all 3092
imp 3093 87
imp 3094 87
all 3095
imp 3096 87
imp 3097 87
all 3098
imp 3099 87
imp 3100 87
all 3101
imp 3102 87
imp 3103 87
all 3104
imp 3105 87
imp 3106 87
all 3107
imp 3108 87
imp 3109 87
imp 3060 3110
imp 3111 87
imp 3112 87
imp 3043 3113
imp 3114 87
imp 3115 87
imp 2000 3116
imp 3117 87
imp 3118 87
all 3119
imp 3120 87
imp 3121 87
all 3122
imp 3123 87
imp 3124 87
all 3125
imp 3126 87
imp 3127 87
all 3128
imp 3129 87
all 3130
+ 601 1345
+ 606 1340
= 3132 3133
+ 616 508
+ 625 1343
= 3135 3136
imp 3137 87
imp 3134 3138
imp 3139 87
imp 3140 87
all 3141
imp 3142 87
imp 3143 87
all 3144
imp 3145 87
imp 3146 87
all 3147
imp 3148 87
imp 3149 87
all 3150
imp 3151 87
+ 606 510
= 2022 3153
imp 3154 2028
imp 3155 87
imp 3156 87
all 3157
imp 3158 87
imp 3159 87
all 3160
imp 3161 87
imp 3162 87
all 3163
imp 3164 87
imp 3165 87
all 3166
imp 3167 87
+ 2607 2626
+ 3169 2965
+ 1785 1422
+ 3171 1426
+ 3170 3172
+ 3173 197
+ 2596 2616
+ 3175 2955
+ 1776 1438
+ 3177 1442
+ 3176 3178
+ 3179 193
= 3174 3180
+ 2630 2599
+ 2937 3182
+ 3183 2965
+ 1808 1459
+ 1457 3185
+ 3186 1426
+ 3184 3187
+ 3188 198
+ 2620 2609
+ 2945 3190
+ 3191 2955
+ 1798 1477
+ 1475 3193
+ 3194 1442
+ 3192 3195
+ 3196 194
= 3189 3197
imp 3198 87
imp 3181 3199
imp 3200 87
imp 3201 87
all 3202
imp 3203 87
imp 3204 87
all 3205
imp 3206 87
imp 3207 87
all 3208
imp 3209 87
imp 3210 87
all 3211
imp 3212 87
imp 3213 87
all 3214
imp 3215 87
imp 3216 87
all 3217
imp 3218 87
imp 3219 87
all 3220
imp 3221 87
imp 3222 87
all 3223
imp 3224 87
imp 3225 87
imp 3168 3226
imp 3227 87
imp 3228 87
imp 3152 3229
imp 3230 87
imp 3231 87
imp 2000 3232
imp 3233 87
imp 3234 87
all 3235
imp 3236 87
imp 3237 87
all 3238
imp 3239 87
imp 3240 87
all 3241
imp 3242 87
imp 3243 87
all 3244
imp 3245 87
all 3246
all 3247
+ 601 1340
+ 606 1338
= 3249 3250
+ 616 1343
+ 625 1345
= 3252 3253
imp 3254 87
imp 3251 3255
imp 3256 87
imp 3257 87
all 3258
imp 3259 87
imp 3260 87
all 3261
imp 3262 87
imp 3263 87
all 3264
imp 3265 87
imp 3266 87
all 3267
imp 3268 87
+ 2603 1427
+ 3270 197
+ 2612 1443
+ 3272 193
= 3271 3273
+ 2623 1462
+ 3275 198
+ 2633 1480
+ 3277 194
= 3276 3278
imp 3279 87
imp 3274 3280
imp 3281 87
imp 3282 87
all 3283
imp 3284 87
imp 3285 87
all 3286
imp 3287 87
imp 3288 87
all 3289
imp 3290 87
imp 3291 87
all 3292
imp 3293 87
imp 3294 87
all 3295
imp 3296 87
imp 3297 87
all 3298
imp 3299 87
imp 3300 87
all 3301
imp 3302 87
imp 3303 87
all 3304
imp 3305 87
imp 3306 87
imp 2042 3307
imp 3308 87
imp 3309 87
imp 3269 3310
imp 3311 87
imp 3312 87
imp 2000 3313
imp 3314 87
imp 3315 87
all 3316
imp 3317 87
imp 3318 87
all 3319
imp 3320 87
imp 3321 87
all 3322
imp 3323 87
imp 3324 87
all 3325
imp 3326 87
all 3327
all 3328
all 3329
+ 601 1338
+ 606 2600
= 3331 3332
+ 625 1340
= 2004 3334
imp 3335 87
imp 3333 3336
imp 3337 87
imp 3338 87
all 3339
imp 3340 87
imp 3341 87
all 3342
imp 3343 87
imp 3344 87
all 3345
imp 3346 87
imp 3347 87
all 3348
imp 3349 87
v n24
* 209 3351
+ 3352 2606
+ 2620 1418
+ 3353 3354
+ 3355 1427
+ 3356 197
* 213 3351
+ 3358 2594
+ 2630 1434
+ 3359 3360
+ 3361 1443
+ 3362 193
= 3357 3363
+ 2607 1448
* 210 3351
+ 3366 2629
+ 3365 3367
+ 3368 3354
+ 3369 1462
+ 3370 198
+ 2596 1466
* 214 3351
+ 3373 2619
+ 3372 3374
+ 3375 3360
+ 3376 1480
+ 3377 194
= 3371 3378
imp 3379 87
imp 3364 3380
imp 3381 87
imp 3382 87
all 3383
imp 3384 87
imp 3385 87
all 3386
imp 3387 87
imp 3388 87
all 3389
imp 3390 87
imp 3391 87
all 3392
imp 3393 87
imp 3394 87
all 3395
imp 3396 87
imp 3397 87
all 3398
imp 3399 87
imp 3400 87
all 3401
imp 3402 87
imp 3403 87
all 3404
imp 3405 87
imp 3406 87
imp 2042 3407
imp 3408 87
imp 3409 87
imp 3350 3410
imp 3411 87
imp 3412 87
imp 2000 3413
imp 3414 87
imp 3415 87
all 3416
imp 3417 87
imp 3418 87
all 3419
imp 3420 87
imp 3421 87
all 3422
imp 3423 87
imp 3424 87
all 3425
imp 3426 87
all 3427
all 3428
all 3429
all 3430
+ 601 2600
+ 606 2598
= 3432 3433
imp 3434 2007
imp 3435 87
imp 3436 87
all 3437
imp 3438 87
imp 3439 87
all 3440
imp 3441 87
imp 3442 87
all 3443
imp 3444 87
imp 3445 87
all 3446
imp 3447 87
v n25
* 209 3449
+ 3450 3358
+ 3451 1419
+ 3452 1427
+ 3453 197
* 213 3449
+ 3455 3352
+ 3456 1435
+ 3457 1443
+ 3458 193
= 3454 3459
* 210 3449
+ 3461 3373
+ 1449 3462
+ 3463 1419
+ 3464 1462
+ 3465 198
* 214 3449
+ 3467 3366
+ 1467 3468
+ 3469 1435
+ 3470 1480
+ 3471 194
= 3466 3472
imp 3473 87
imp 3460 3474
imp 3475 87
imp 3476 87
all 3477
imp 3478 87
imp 3479 87
all 3480
imp 3481 87
imp 3482 87
all 3483
imp 3484 87
imp 3485 87
all 3486
imp 3487 87
imp 3488 87
all 3489
imp 3490 87
imp 3491 87
all 3492
imp 3493 87
imp 3494 87
all 3495
imp 3496 87
imp 3497 87
all 3498
imp 3499 87
imp 3500 87
imp 2042 3501
imp 3502 87
imp 3503 87
imp 3448 3504
imp 3505 87
imp 3506 87
imp 2000 3507
imp 3508 87
imp 3509 87
all 3510
imp 3511 87
imp 3512 87
all 3513
imp 3514 87
imp 3515 87
all 3516
imp 3517 87
imp 3518 87
all 3519
imp 3520 87
all 3521
all 3522
all 3523
all 3524
all 3525
+ 606 2595
= 2001 3527
imp 3528 2007
imp 3529 87
imp 3530 87
all 3531
imp 3532 87
imp 3533 87
all 3534
imp 3535 87
imp 3536 87
all 3537
imp 3538 87
imp 3539 87
all 3540
imp 3541 87
v n26
* 209 3543
+ 3544 1415
+ 3545 1419
+ 3546 1427
+ 3547 197
* 213 3543
+ 3549 1431
+ 3550 1435
+ 3551 1443
+ 3552 193
= 3548 3553
* 210 3543
+ 3555 1451
+ 1449 3556
+ 3557 1419
+ 3558 1462
+ 3559 198
* 214 3543
+ 3561 1469
+ 1467 3562
+ 3563 1435
+ 3564 1480
+ 3565 194
= 3560 3566
imp 3567 87
imp 3554 3568
imp 3569 87
imp 3570 87
all 3571
imp 3572 87
imp 3573 87
all 3574
imp 3575 87
imp 3576 87
all 3577
imp 3578 87
imp 3579 87
all 3580
imp 3581 87
imp 3582 87
all 3583
imp 3584 87
imp 3585 87
all 3586
imp 3587 87
imp 3588 87
all 3589
imp 3590 87
imp 3591 87
all 3592
imp 3593 87
imp 3594 87
imp 2042 3595
imp 3596 87
imp 3597 87
imp 3542 3598
imp 3599 87
imp 3600 87
imp 2000 3601
imp 3602 87
imp 3603 87
all 3604
imp 3605 87
imp 3606 87
all 3607
imp 3608 87
imp 3609 87
all 3610
imp 3611 87
imp 3612 87
all 3613
imp 3614 87
all 3615
all 3616
all 3617
all 3618
all 3619
all 3620
mp 2202 2872 2872
spec 2070 209 3622
spec 3621 213 3623
spec 3526 210 3624
spec 3431 214 3625
spec 3330 94 3626
spec 3248 17 3627
spec 3131 5 3628
spec 3022 1 3629
+ 1466 1567
+ 1588 1570
+ 3631 3632
+ 1474 1574
+ 1596 1577
+ 3634 3635
+ 3633 3636
+ 3637 0
+ 1448 1551
+ 1606 1554
+ 3639 3640
+ 1456 1558
+ 1614 1561
+ 3642 3643
+ 3641 3644
+ 3645 51
= 3638 3646
+ 1568 1602
+ 1418 1605
+ 3648 3649
+ 3650 3632
+ 1575 1610
+ 1425 1613
+ 3652 3653
+ 3654 3635
+ 3651 3655
+ 3656 0
+ 1552 1584
+ 1434 1587
+ 3658 3659
+ 3660 3640
+ 1559 1592
+ 1441 1595
+ 3662 3663
+ 3664 3643
+ 3661 3665
+ 3666 0
= 3657 3667
imp 3668 87
imp 3647 3669
imp 3670 87
imp 3671 87
all 3672
imp 3673 87
imp 3674 87
all 3675
imp 3676 87
imp 3677 87
all 3678
imp 3679 87
imp 3680 87
all 3681
imp 3682 87
imp 3683 87
all 3684
imp 3685 87
imp 3686 87
all 3687
imp 3688 87
imp 3689 87
all 3690
imp 3691 87
imp 3692 87
all 3693
imp 3694 87
+ 1449 1607
+ 1457 1615
+ 3696 3697
+ 3698 0
+ 1467 1589
+ 1475 1597
+ 3700 3701
+ 3702 51
= 3699 3703
+ 1553 1435
+ 3705 1607
+ 1560 1442
+ 3707 1615
+ 3706 3708
+ 3709 0
+ 1569 1419
+ 3711 1589
+ 1576 1426
+ 3713 1597
+ 3712 3714
+ 3715 0
= 3710 3716
imp 3717 87
imp 3704 3718
imp 3719 87
imp 3720 87
all 3721
imp 3722 87
imp 3723 87
all 3724
imp 3725 87
imp 3726 87
all 3727
imp 3728 87
imp 3729 87
all 3730
imp 3731 87
imp 3732 87
all 3733
imp 3734 87
imp 3735 87
all 3736
imp 3737 87
imp 3738 87
all 3739
imp 3740 87
imp 3741 87
all 3742
imp 3743 87
+ 2954 3659
+ 1438 1473
+ 3746 3663
+ 3745 3747
+ 3748 0
+ 2964 3649
+ 1422 1455
+ 3751 3653
+ 3750 3752
+ 3753 51
= 3749 3754
+ 3631 2946
+ 3756 3659
+ 1477 1424
+ 3634 3758
+ 3759 3663
+ 3757 3760
+ 3761 0
+ 3639 2938
+ 3763 3649
+ 1459 1440
+ 3642 3765
+ 3766 3653
+ 3764 3767
+ 3768 0
= 3762 3769
imp 3770 87
imp 3755 3771
imp 3772 87
imp 3773 87
all 3774
imp 3775 87
imp 3776 87
all 3777
imp 3778 87
imp 3779 87
all 3780
imp 3781 87
imp 3782 87
all 3783
imp 3784 87
imp 3785 87
all 3786
imp 3787 87
imp 3788 87
all 3789
imp 3790 87
imp 3791 87
all 3792
imp 3793 87
imp 3794 87
all 3795
imp 3796 87
* 0 1338
* 0 1340
+ 3798 3799
* 51 1345
* 0 1343
+ 3801 3802
+ 3800 3803
+ 2595 3804
+ 601 3805
* 0 1345
* 51 1343
+ 3807 3808
+ 3800 3809
+ 2593 3810
+ 606 3811
= 3806 3812
+ 3807 3802
* 51 1340
+ 3798 3815
+ 3814 3816
+ 3817 3803
+ 2600 3818
+ 616 3819
* 51 1338
+ 3821 3799
+ 3814 3822
+ 3823 3809
+ 2598 3824
+ 625 3825
= 3820 3826
imp 3827 87
imp 3813 3828
imp 3829 87
imp 3830 87
all 3831
imp 3832 87
imp 3833 87
all 3834
imp 3835 87
imp 3836 87
all 3837
imp 3838 87
imp 3839 87
all 3840
imp 3841 87
+ 3822 3809
+ 2595 3843
+ 601 3844
+ 3816 3803
+ 2593 3846
+ 606 3847
= 3845 3848
+ 3803 3822
+ 3850 3809
+ 2600 3851
+ 616 3852
+ 3809 3816
+ 3854 3803
+ 2598 3855
+ 625 3856
= 3853 3857
imp 3858 87
imp 3849 3859
imp 3860 87
imp 3861 87
all 3862
imp 3863 87
imp 3864 87
all 3865
imp 3866 87
imp 3867 87
all 3868
imp 3869 87
imp 3870 87
all 3871
imp 3872 87
+ 2940 3765
+ 2939 3874
+ 3875 193
+ 2948 3758
+ 2947 3877
+ 3878 513
= 3876 3879
+ 3746 2959
+ 3881 3765
+ 2957 3882
+ 3883 198
+ 3751 2969
+ 3885 3758
+ 2967 3886
+ 3887 197
= 3884 3888
imp 3889 87
imp 3880 3890
imp 3891 87
imp 3892 87
all 3893
imp 3894 87
imp 3895 87
all 3896
imp 3897 87
imp 3898 87
all 3899
imp 3900 87
imp 3901 87
all 3902
imp 3903 87
imp 3904 87
all 3905
imp 3906 87
imp 3907 87
all 3908
imp 3909 87
imp 3910 87
all 3911
imp 3912 87
imp 3913 87
all 3914
imp 3915 87
+ 298 281
+ 598 610
+ 3917 3918
+ 3919 0
+ 294 285
+ 618 604
+ 3921 3922
+ 3923 51
= 3920 3924
+ 694 619
+ 280 613
+ 3926 3927
+ 3928 3918
+ 3929 0
+ 609 687
+ 621 295
+ 3931 3932
+ 3933 3922
+ 3934 0
= 3930 3935
imp 3936 87
imp 3925 3937
imp 3938 87
imp 3939 87
all 3940
imp 3941 87
imp 3942 87
all 3943
imp 3944 87
imp 3945 87
all 3946
imp 3947 87
imp 3948 87
all 3949
imp 3950 87
+ 3875 0
+ 3878 51
= 3952 3953
+ 3883 0
+ 3887 0
= 3955 3956
imp 3957 87
imp 3954 3958
imp 3959 87
imp 3960 87
all 3961
imp 3962 87
imp 3963 87
all 3964
imp 3965 87
imp 3966 87
all 3967
imp 3968 87
imp 3969 87
all 3970
imp 3971 87
imp 3972 87
all 3973
imp 3974 87
imp 3975 87
all 3976
imp 3977 87
imp 3978 87
all 3979
imp 3980 87
imp 3981 87
all 3982
imp 3983 87
imp 3951 3984
imp 3916 3985
+ 1796 1478
+ 3061 3987
+ 3988 513
+ 1806 1460
+ 3065 3990
+ 3991 515
= 3989 3992
+ 1423 1789
+ 3994 1478
+ 3071 3995
+ 3996 198
+ 1439 1780
+ 3998 1460
+ 3077 3999
+ 4000 194
= 3997 4001
imp 4002 87
imp 3993 4003
imp 4004 87
imp 4005 87
all 4006
imp 4007 87
imp 4008 87
all 4009
imp 4010 87
imp 4011 87
all 4012
imp 4013 87
imp 4014 87
all 4015
imp 4016 87
imp 4017 87
all 4018
imp 4019 87
imp 4020 87
all 4021
imp 4022 87
imp 4023 87
all 4024
imp 4025 87
imp 4026 87
all 4027
imp 4028 87
+ 286 600
+ 4030 0
+ 300 605
+ 4032 51
= 4031 4033
+ 688 614
+ 4035 600
+ 4036 0
+ 696 623
+ 4038 605
+ 4039 0
= 4037 4040
imp 4041 87
imp 4034 4042
imp 4043 87
imp 4044 87
all 4045
imp 4046 87
imp 4047 87
all 4048
imp 4049 87
imp 4050 87
all 4051
imp 4052 87
imp 4053 87
all 4054
imp 4055 87
+ 3988 0
+ 3991 51
= 4057 4058
+ 3996 0
+ 4000 0
= 4060 4061
imp 4062 87
imp 4059 4063
imp 4064 87
imp 4065 87
all 4066
imp 4067 87
imp 4068 87
all 4069
imp 4070 87
imp 4071 87
all 4072
imp 4073 87
imp 4074 87
all 4075
imp 4076 87
imp 4077 87
all 4078
imp 4079 87
imp 4080 87
all 4081
imp 4082 87
imp 4083 87
all 4084
imp 4085 87
imp 4086 87
all 4087
imp 4088 87
imp 4056 4089
imp 4029 4090
all 4091
+ 1785 1804
+ 4093 2969
+ 3170 4094
+ 4095 197
+ 1776 1794
+ 4097 2959
+ 3176 4098
+ 4099 510
= 4096 4100
+ 1808 1778
+ 2940 4102
+ 4103 2969
+ 3184 4104
+ 4105 198
+ 1798 1787
+ 2948 4107
+ 4108 2959
+ 3192 4109
+ 4110 194
= 4106 4111
imp 4112 87
imp 4101 4113
imp 4114 87
imp 4115 87
all 4116
imp 4117 87
imp 4118 87
all 4119
imp 4120 87
imp 4121 87
all 4122
imp 4123 87
imp 4124 87
all 4125
imp 4126 87
imp 4127 87
all 4128
imp 4129 87
imp 4130 87
all 4131
imp 4132 87
imp 4133 87
all 4134
imp 4135 87
imp 4136 87
all 4137
imp 4138 87
+ 683 295
+ 4140 600
+ 4141 0
+ 280 692
+ 4143 605
+ 4144 51
= 4142 4145
+ 700 610
+ 4147 614
+ 4148 600
+ 4149 0
+ 618 707
+ 4151 623
+ 4152 605
+ 4153 0
= 4150 4154
imp 4155 87
imp 4146 4156
imp 4157 87
imp 4158 87
all 4159
imp 4160 87
imp 4161 87
all 4162
imp 4163 87
imp 4164 87
all 4165
imp 4166 87
imp 4167 87
all 4168
imp 4169 87
+ 4095 0
+ 4099 51
= 4171 4172
+ 4105 0
+ 4110 0
= 4174 4175
imp 4176 87
imp 4173 4177
imp 4178 87
imp 4179 87
all 4180
imp 4181 87
imp 4182 87
all 4183
imp 4184 87
imp 4185 87
all 4186
imp 4187 87
imp 4188 87
all 4189
imp 4190 87
imp 4191 87
all 4192
imp 4193 87
imp 4194 87
all 4195
imp 4196 87
imp 4197 87
all 4198
imp 4199 87
imp 4200 87
all 4201
imp 4202 87
imp 4170 4203
imp 4139 4204
all 4205
all 4206
+ 2604 197
+ 2613 193
= 4208 4209
+ 2624 198
+ 2634 194
= 4211 4212
imp 4213 87
imp 4210 4214
imp 4215 87
imp 4216 87
all 4217
imp 4218 87
imp 4219 87
all 4220
imp 4221 87
imp 4222 87
all 4223
imp 4224 87
imp 4225 87
all 4226
imp 4227 87
imp 4228 87
all 4229
imp 4230 87
imp 4231 87
all 4232
imp 4233 87
imp 4234 87
all 4235
imp 4236 87
imp 4237 87
all 4238
imp 4239 87
imp 784 2663
imp 4240 4241
all 4242
all 4243
all 4244
+ 3353 3190
* 94 2600
+ 4247 1784
+ 1798 1425
+ 4248 4249
+ 4246 4250
+ 4251 197
+ 3359 3182
* 17 2600
+ 4254 1775
+ 1808 1441
+ 4255 4256
+ 4253 4257
+ 4258 193
= 4252 4259
+ 3169 3367
+ 4261 3190
+ 1785 1456
* 5 2600
+ 4264 1807
+ 4263 4265
+ 4266 4249
+ 4262 4267
+ 4268 198
+ 3175 3374
+ 4270 3182
+ 1776 1474
* 1 2600
+ 4273 1797
+ 4272 4274
+ 4275 4256
+ 4271 4276
+ 4277 194
= 4269 4278
imp 4279 87
imp 4260 4280
imp 4281 87
imp 4282 87
all 4283
imp 4284 87
imp 4285 87
all 4286
imp 4287 87
imp 4288 87
all 4289
imp 4290 87
imp 4291 87
all 4292
imp 4293 87
imp 4294 87
all 4295
imp 4296 87
imp 4297 87
all 4298
imp 4299 87
imp 4300 87
all 4301
imp 4302 87
imp 4303 87
all 4304
imp 4305 87
+ 4251 0
+ 4258 51
= 4307 4308
+ 4268 0
+ 4277 0
= 4310 4311
imp 4312 87
imp 4309 4313
imp 4314 87
imp 4315 87
all 4316
imp 4317 87
imp 4318 87
all 4319
imp 4320 87
imp 4321 87
all 4322
imp 4323 87
imp 4324 87
all 4325
imp 4326 87
imp 4327 87
all 4328
imp 4329 87
imp 4330 87
all 4331
imp 4332 87
imp 4333 87
all 4334
imp 4335 87
imp 4336 87
all 4337
imp 4338 87
imp 784 4339
imp 4306 4340
all 4341
all 4342
all 4343
all 4344
+ 3451 2631
* 94 2598
+ 4347 4254
+ 4348 1426
+ 4346 4349
+ 4350 197
+ 3456 2621
* 17 2598
+ 4353 4247
+ 4354 1442
+ 4352 4355
+ 4356 193
= 4351 4357
+ 2597 3462
+ 4359 2631
* 5 2598
+ 4361 4273
+ 1457 4362
+ 4363 1426
+ 4360 4364
+ 4365 198
+ 2608 3468
+ 4367 2621
* 1 2598
+ 4369 4264
+ 1475 4370
+ 4371 1442
+ 4368 4372
+ 4373 194
= 4366 4374
imp 4375 87
imp 4358 4376
imp 4377 87
imp 4378 87
all 4379
imp 4380 87
imp 4381 87
all 4382
imp 4383 87
imp 4384 87
all 4385
imp 4386 87
imp 4387 87
all 4388
imp 4389 87
imp 4390 87
all 4391
imp 4392 87
imp 4393 87
all 4394
imp 4395 87
imp 4396 87
all 4397
imp 4398 87
imp 4399 87
all 4400
imp 4401 87
+ 4350 0
+ 4356 51
= 4403 4404
+ 4365 0
+ 4373 0
= 4406 4407
imp 4408 87
imp 4405 4409
imp 4410 87
imp 4411 87
all 4412
imp 4413 87
imp 4414 87
all 4415
imp 4416 87
imp 4417 87
all 4418
imp 4419 87
imp 4420 87
all 4421
imp 4422 87
imp 4423 87
all 4424
imp 4425 87
imp 4426 87
all 4427
imp 4428 87
imp 4429 87
all 4430
imp 4431 87
imp 4432 87
all 4433
imp 4434 87
imp 784 4435
imp 4402 4436
all 4437
all 4438
all 4439
all 4440
all 4441
+ 3544 3455
+ 4443 3374
* 94 2595
+ 4445 1422
+ 4446 1426
+ 4444 4447
+ 4448 197
+ 3549 3450
+ 4450 3367
* 17 2595
+ 4452 1438
+ 4453 1442
+ 4451 4454
+ 4455 193
= 4449 4456
+ 3555 3467
+ 3353 4458
+ 4459 3374
* 5 2595
+ 4461 1459
+ 1457 4462
+ 4463 1426
+ 4460 4464
+ 4465 198
+ 3561 3461
+ 3359 4467
+ 4468 3367
* 1 2595
+ 4470 1477
+ 1475 4471
+ 4472 1442
+ 4469 4473
+ 4474 194
= 4466 4475
imp 4476 87
imp 4457 4477
imp 4478 87
imp 4479 87
all 4480
imp 4481 87
imp 4482 87
all 4483
imp 4484 87
imp 4485 87
all 4486
imp 4487 87
imp 4488 87
all 4489
imp 4490 87
imp 4491 87
all 4492
imp 4493 87
imp 4494 87
all 4495
imp 4496 87
imp 4497 87
all 4498
imp 4499 87
imp 4500 87
all 4501
imp 4502 87
+ 4448 0
+ 4455 51
= 4504 4505
+ 4465 0
+ 4474 0
= 4507 4508
imp 4509 87
imp 4506 4510
imp 4511 87
imp 4512 87
all 4513
imp 4514 87
imp 4515 87
all 4516
imp 4517 87
imp 4518 87
all 4519
imp 4520 87
imp 4521 87
all 4522
imp 4523 87
imp 4524 87
all 4525
imp 4526 87
imp 4527 87
all 4528
imp 4529 87
imp 4530 87
all 4531
imp 4532 87
imp 4533 87
all 4534
imp 4535 87
imp 784 4536
imp 4503 4537
all 4538
all 4539
all 4540
all 4541
all 4542
all 4543
v n27
* 209 4545
+ 4546 3549
+ 4547 3468
+ 4548 1427
+ 4549 197
* 213 4545
+ 4551 3544
+ 4552 3462
+ 4553 1443
+ 4554 193
= 4550 4555
* 210 4545
+ 4557 3561
+ 3451 4558
+ 4559 3468
+ 4560 1462
+ 4561 198
* 214 4545
+ 4563 3555
+ 3456 4564
+ 4565 3462
+ 4566 1480
+ 4567 194
= 4562 4568
imp 4569 87
imp 4556 4570
imp 4571 87
imp 4572 87
all 4573
imp 4574 87
imp 4575 87
all 4576
imp 4577 87
imp 4578 87
all 4579
imp 4580 87
imp 4581 87
all 4582
imp 4583 87
imp 4584 87
all 4585
imp 4586 87
imp 4587 87
all 4588
imp 4589 87
imp 4590 87
all 4591
imp 4592 87
imp 4593 87
all 4594
imp 4595 87
+ 4549 0
+ 4554 51
= 4597 4598
+ 4561 0
+ 4567 0
= 4600 4601
imp 4602 87
imp 4599 4603
imp 4604 87
imp 4605 87
all 4606
imp 4607 87
imp 4608 87
all 4609
imp 4610 87
imp 4611 87
all 4612
imp 4613 87
imp 4614 87
all 4615
imp 4616 87
imp 4617 87
all 4618
imp 4619 87
imp 4620 87
all 4621
imp 4622 87
imp 4623 87
all 4624
imp 4625 87
imp 4626 87
all 4627
imp 4628 87
imp 784 4629
imp 4596 4630
all 4631
all 4632
all 4633
all 4634
all 4635
all 4636
all 4637
v n28
* 209 4639
+ 4640 4551
+ 3561 1418
+ 4641 4642
+ 4643 1427
+ 4644 197
* 213 4639
+ 4646 4546
+ 3555 1434
+ 4647 4648
+ 4649 1443
+ 4650 193
= 4645 4651
+ 3544 1448
* 210 4639
+ 4654 4563
+ 4653 4655
+ 4656 4642
+ 4657 1462
+ 4658 198
+ 3549 1466
* 214 4639
+ 4661 4557
+ 4660 4662
+ 4663 4648
+ 4664 1480
+ 4665 194
= 4659 4666
imp 4667 87
imp 4652 4668
imp 4669 87
imp 4670 87
all 4671
imp 4672 87
imp 4673 87
all 4674
imp 4675 87
imp 4676 87
all 4677
imp 4678 87
imp 4679 87
all 4680
imp 4681 87
imp 4682 87
all 4683
imp 4684 87
imp 4685 87
all 4686
imp 4687 87
imp 4688 87
all 4689
imp 4690 87
imp 4691 87
all 4692
imp 4693 87
+ 4644 0
+ 4650 51
= 4695 4696
+ 4658 0
+ 4665 0
= 4698 4699
imp 4700 87
imp 4697 4701
imp 4702 87
imp 4703 87
all 4704
imp 4705 87
imp 4706 87
all 4707
imp 4708 87
imp 4709 87
all 4710
imp 4711 87
imp 4712 87
all 4713
imp 4714 87
imp 4715 87
all 4716
imp 4717 87
imp 4718 87
all 4719
imp 4720 87
imp 4721 87
all 4722
imp 4723 87
imp 4724 87
all 4725
imp 4726 87
imp 784 4727
imp 4694 4728
all 4729
all 4730
all 4731
all 4732
all 4733
all 4734
all 4735
all 4736
v n29
* 209 4738
+ 4739 4646
+ 4740 1419
+ 4741 1427
+ 4742 197
* 213 4738
+ 4744 4640
+ 4745 1435
+ 4746 1443
+ 4747 193
= 4743 4748
* 210 4738
+ 4750 4661
+ 1449 4751
+ 4752 1419
+ 4753 1462
+ 4754 198
* 214 4738
+ 4756 4654
+ 1467 4757
+ 4758 1435
+ 4759 1480
+ 4760 194
= 4755 4761
imp 4762 87
imp 4749 4763
imp 4764 87
imp 4765 87
all 4766
imp 4767 87
imp 4768 87
all 4769
imp 4770 87
imp 4771 87
all 4772
imp 4773 87
imp 4774 87
all 4775
imp 4776 87
imp 4777 87
all 4778
imp 4779 87
imp 4780 87
all 4781
imp 4782 87
imp 4783 87
all 4784
imp 4785 87
imp 4786 87
all 4787
imp 4788 87
+ 4742 0
+ 4747 51
= 4790 4791
+ 4754 0
+ 4760 0
= 4793 4794
imp 4795 87
imp 4792 4796
imp 4797 87
imp 4798 87
all 4799
imp 4800 87
imp 4801 87
all 4802
imp 4803 87
imp 4804 87
all 4805
imp 4806 87
imp 4807 87
all 4808
imp 4809 87
imp 4810 87
all 4811
imp 4812 87
imp 4813 87
all 4814
imp 4815 87
imp 4816 87
all 4817
imp 4818 87
imp 4819 87
all 4820
imp 4821 87
imp 784 4822
imp 4789 4823
all 4824
all 4825
all 4826
all 4827
all 4828
all 4829
all 4830
all 4831
all 4832
v n30
* 209 4834
+ 4835 1415
+ 4836 1419
+ 4837 1427
+ 4838 197
* 213 4834
+ 4840 1431
+ 4841 1435
+ 4842 1443
+ 4843 193
= 4839 4844
* 210 4834
+ 4846 1451
+ 1449 4847
+ 4848 1419
+ 4849 1462
+ 4850 198
* 214 4834
+ 4852 1469
+ 1467 4853
+ 4854 1435
+ 4855 1480
+ 4856 194
= 4851 4857
imp 4858 87
imp 4845 4859
imp 4860 87
imp 4861 87
all 4862
imp 4863 87
imp 4864 87
all 4865
imp 4866 87
imp 4867 87
all 4868
imp 4869 87
imp 4870 87
all 4871
imp 4872 87
imp 4873 87
all 4874
imp 4875 87
imp 4876 87
all 4877
imp 4878 87
imp 4879 87
all 4880
imp 4881 87
imp 4882 87
all 4883
imp 4884 87
+ 4838 0
+ 4843 51
= 4886 4887
+ 4850 0
+ 4856 0
= 4889 4890
imp 4891 87
imp 4888 4892
imp 4893 87
imp 4894 87
all 4895
imp 4896 87
imp 4897 87
all 4898
imp 4899 87
imp 4900 87
all 4901
imp 4902 87
imp 4903 87
all 4904
imp 4905 87
imp 4906 87
all 4907
imp 4908 87
imp 4909 87
all 4910
imp 4911 87
imp 4912 87
all 4913
imp 4914 87
imp 4915 87
all 4916
imp 4917 87
imp 784 4918
imp 4885 4919
all 4920
all 4921
all 4922
all 4923
all 4924
all 4925
all 4926
all 4927
all 4928
all 4929
spec 2084 193 3622
spec 4930 197 4931
spec 4833 194 4932
spec 4737 198 4933
spec 4638 209 4934
spec 4544 213 4935
spec 4442 210 4936
spec 4345 214 4937
spec 4245 94 4938
spec 4207 17 4939
spec 4092 5 4940
spec 3986 1 4941
mp 1510 4942 2872
mp 784 4943 2872
intro 4944
+ 603 610
+ 3917 4946
+ 4947 51
+ 618 599
+ 3921 4949
+ 4950 0
= 4948 4951
+ 280 622
+ 3926 4953
+ 4954 4946
+ 4955 0
+ 612 295
+ 3931 4957
+ 4958 4949
+ 4959 51
= 4956 4960
imp 4961 87
imp 4952 4962
imp 4963 87
imp 4964 87
all 4965
imp 4966 87
imp 4967 87
all 4968
imp 4969 87
imp 4970 87
all 4971
imp 4972 87
imp 4973 87
all 4974
imp 4975 87
+ 4947 193
+ 4950 513
= 4977 4978
+ 4955 214
+ 4959 197
= 4980 4981
imp 4982 87
imp 4979 4983
imp 4984 87
imp 4985 87
all 4986
imp 4987 87
imp 4988 87
all 4989
imp 4990 87
imp 4991 87
all 4992
imp 4993 87
imp 4994 87
all 4995
imp 4996 87
+ 357 193
+ 364 513
= 4998 4999
+ 371 197
= 414 5001
imp 5002 87
imp 5000 5003
imp 5004 87
imp 5005 87
all 5006
imp 5007 87
imp 5008 87
all 5009
imp 5010 87
imp 5011 87
all 5012
imp 5013 87
imp 5014 87
all 5015
imp 5016 87
imp 5017 87
+ 4947 0
+ 4950 51
= 5019 5020
+ 4959 0
= 4956 5022
imp 5023 87
imp 5021 5024
imp 5025 87
imp 5026 87
all 5027
imp 5028 87
imp 5029 87
all 5030
imp 5031 87
imp 5032 87
all 5033
imp 5034 87
imp 5035 87
all 5036
imp 5037 87
imp 5018 5038
imp 4997 5039
imp 4976 5040
+ 286 620
+ 5042 51
+ 300 611
+ 5044 0
= 5043 5045
+ 688 296
+ 5047 620
+ 5048 0
+ 696 282
+ 5050 611
+ 5051 51
= 5049 5052
imp 5053 87
imp 5046 5054
imp 5055 87
imp 5056 87
all 5057
imp 5058 87
imp 5059 87
all 5060
imp 5061 87
imp 5062 87
all 5063
imp 5064 87
imp 5065 87
all 5066
imp 5067 87
+ 5042 513
+ 5044 515
= 5069 5070
+ 5048 214
+ 5051 210
= 5072 5073
imp 5074 87
imp 5071 5075
imp 5076 87
imp 5077 87
all 5078
imp 5079 87
imp 5080 87
all 5081
imp 5082 87
imp 5083 87
all 5084
imp 5085 87
imp 5086 87
all 5087
imp 5088 87
+ 357 513
+ 364 515
= 5090 5091
imp 5092 417
imp 5093 87
imp 5094 87
all 5095
imp 5096 87
imp 5097 87
all 5098
imp 5099 87
imp 5100 87
all 5101
imp 5102 87
imp 5103 87
all 5104
imp 5105 87
imp 5106 87
+ 5042 0
+ 5044 51
= 5108 5109
+ 5051 0
= 5049 5111
imp 5112 87
imp 5110 5113
imp 5114 87
imp 5115 87
all 5116
imp 5117 87
imp 5118 87
all 5119
imp 5120 87
imp 5121 87
all 5122
imp 5123 87
imp 5124 87
all 5125
imp 5126 87
imp 5107 5127
imp 5089 5128
imp 5068 5129
all 5130
+ 683 299
+ 5132 3931
+ 5133 51
+ 284 692
+ 5135 3926
+ 5136 0
= 5134 5137
+ 700 695
+ 5139 3917
+ 5140 3931
+ 5141 0
+ 686 707
+ 5143 3921
+ 5144 3926
+ 5145 51
= 5142 5146
imp 5147 87
imp 5138 5148
imp 5149 87
imp 5150 87
all 5151
imp 5152 87
imp 5153 87
all 5154
imp 5155 87
imp 5156 87
all 5157
imp 5158 87
imp 5159 87
all 5160
imp 5161 87
+ 5133 213
+ 5136 510
= 5163 5164
+ 5141 214
+ 5145 210
= 5166 5167
imp 5168 87
imp 5165 5169
imp 5170 87
imp 5171 87
all 5172
imp 5173 87
imp 5174 87
all 5175
imp 5176 87
imp 5177 87
all 5178
imp 5179 87
imp 5180 87
all 5181
imp 5182 87
+ 364 510
= 411 5184
imp 5185 417
imp 5186 87
imp 5187 87
all 5188
imp 5189 87
imp 5190 87
all 5191
imp 5192 87
imp 5193 87
all 5194
imp 5195 87
imp 5196 87
all 5197
imp 5198 87
imp 5199 87
+ 5133 0
+ 5136 51
= 5201 5202
+ 5145 0
= 5142 5204
imp 5205 87
imp 5203 5206
imp 5207 87
imp 5208 87
all 5209
imp 5210 87
imp 5211 87
all 5212
imp 5213 87
imp 5214 87
all 5215
imp 5216 87
imp 5217 87
all 5218
imp 5219 87
imp 5200 5220
imp 5183 5221
imp 5162 5222
all 5223
all 5224
+ 541 684
+ 694 707
+ 5226 5227
+ 5228 51
+ 691 533
+ 700 687
+ 5230 5231
+ 5232 0
= 5229 5233
+ 514 701
+ 683 285
+ 5235 5236
+ 5237 5227
+ 5238 0
+ 706 524
+ 298 692
+ 5240 5241
+ 5242 5231
+ 5243 51
= 5239 5244
imp 5245 87
imp 5234 5246
imp 5247 87
imp 5248 87
all 5249
imp 5250 87
imp 5251 87
all 5252
imp 5253 87
imp 5254 87
all 5255
imp 5256 87
imp 5257 87
all 5258
imp 5259 87
+ 5228 213
+ 5232 209
= 5261 5262
+ 5238 214
+ 5243 210
= 5264 5265
imp 5266 87
imp 5263 5267
imp 5268 87
imp 5269 87
all 5270
imp 5271 87
imp 5272 87
all 5273
imp 5274 87
imp 5275 87
all 5276
imp 5277 87
imp 5278 87
all 5279
imp 5280 87
+ 5228 0
+ 5232 51
= 5282 5283
+ 5243 0
= 5239 5285
imp 5286 87
imp 5284 5287
imp 5288 87
imp 5289 87
all 5290
imp 5291 87
imp 5292 87
all 5293
imp 5294 87
imp 5295 87
all 5296
imp 5297 87
imp 5298 87
all 5299
imp 5300 87
imp 1961 5301
imp 5281 5302
imp 5260 5303
all 5304
all 5305
all 5306
all 5307
+ 534 696
+ 5309 51
+ 543 688
+ 5311 0
= 5310 5312
+ 525 286
+ 5314 696
+ 5315 0
+ 517 300
+ 5317 688
+ 5318 51
= 5316 5319
imp 5320 87
imp 5313 5321
imp 5322 87
imp 5323 87
all 5324
imp 5325 87
imp 5326 87
all 5327
imp 5328 87
imp 5329 87
all 5330
imp 5331 87
imp 5332 87
all 5333
imp 5334 87
+ 5309 213
+ 5311 209
= 5336 5337
+ 5315 214
+ 5318 210
= 5339 5340
imp 5341 87
imp 5338 5342
imp 5343 87
imp 5344 87
all 5345
imp 5346 87
imp 5347 87
all 5348
imp 5349 87
imp 5350 87
all 5351
imp 5352 87
imp 5353 87
all 5354
imp 5355 87
+ 5309 0
+ 5311 51
= 5357 5358
+ 5318 0
= 5316 5360
imp 5361 87
imp 5359 5362
imp 5363 87
imp 5364 87
all 5365
imp 5366 87
imp 5367 87
all 5368
imp 5369 87
imp 5370 87
all 5371
imp 5372 87
imp 5373 87
all 5374
imp 5375 87
imp 1961 5376
imp 5356 5377
imp 5335 5378
all 5379
all 5380
all 5381
all 5382
all 5383
+ 520 692
+ 5385 696
+ 5386 51
+ 683 511
+ 5388 688
+ 5389 0
= 5387 5390
+ 538 707
+ 5392 286
+ 5393 696
+ 5394 0
+ 700 530
+ 5396 300
+ 5397 688
+ 5398 51
= 5395 5399
imp 5400 87
imp 5391 5401
imp 5402 87
imp 5403 87
all 5404
imp 5405 87
imp 5406 87
all 5407
imp 5408 87
imp 5409 87
all 5410
imp 5411 87
imp 5412 87
all 5413
imp 5414 87
+ 5386 213
+ 5389 209
= 5416 5417
+ 5394 214
+ 5398 210
= 5419 5420
imp 5421 87
imp 5418 5422
imp 5423 87
imp 5424 87
all 5425
imp 5426 87
imp 5427 87
all 5428
imp 5429 87
imp 5430 87
all 5431
imp 5432 87
imp 5433 87
all 5434
imp 5435 87
+ 5386 0
+ 5389 51
= 5437 5438
+ 5398 0
= 5395 5440
imp 5441 87
imp 5439 5442
imp 5443 87
imp 5444 87
all 5445
imp 5446 87
imp 5447 87
all 5448
imp 5449 87
imp 5450 87
all 5451
imp 5452 87
imp 5453 87
all 5454
imp 5455 87
imp 1961 5456
imp 5436 5457
imp 5415 5458
all 5459
all 5460
all 5461
all 5462
all 5463
all 5464
spec 1991 94 2875
spec 5465 17 5466
spec 5384 5 5467
spec 5308 1 5468
spec 1987 209 5469
spec 5225 213 5470
spec 5131 210 5471
spec 5041 214 5472
mp 2503 5473 2872
mp 2042 5474 2872
mp 410 5475 2872
mp 784 4945 5476
intro 5477
* 94 2593
+ 5479 4452
+ 5480 4370
+ 4548 5481
+ 5482 0
* 17 2593
+ 5484 4445
+ 5485 4362
+ 4553 5486
+ 5487 51
= 5483 5488
* 5 2593
+ 5490 4470
+ 4348 5491
+ 5492 4370
+ 4560 5493
+ 5494 0
* 1 2593
+ 5496 4461
+ 4354 5497
+ 5498 4362
+ 4566 5499
+ 5500 0
= 5495 5501
imp 5502 87
imp 5489 5503
imp 5504 87
imp 5505 87
all 5506
imp 5507 87
imp 5508 87
all 5509
imp 5510 87
imp 5511 87
all 5512
imp 5513 87
imp 5514 87
all 5515
imp 5516 87
imp 5517 87
all 5518
imp 5519 87
imp 5520 87
all 5521
imp 5522 87
imp 5523 87
all 5524
imp 5525 87
imp 5526 87
all 5527
imp 5528 87
+ 4641 4467
* 94 3351
+ 5531 5484
+ 4470 4361
+ 5532 5533
+ 5530 5534
+ 5535 0
+ 4647 4458
* 17 3351
+ 5538 5479
+ 4461 4369
+ 5539 5540
+ 5537 5541
+ 5542 51
= 5536 5543
+ 4443 4655
+ 5545 4467
+ 4445 4353
* 5 3351
+ 5548 5496
+ 5547 5549
+ 5550 5533
+ 5546 5551
+ 5552 0
+ 4450 4662
+ 5554 4458
+ 4452 4347
* 1 3351
+ 5557 5490
+ 5556 5558
+ 5559 5540
+ 5555 5560
+ 5561 0
= 5553 5562
imp 5563 87
imp 5544 5564
imp 5565 87
imp 5566 87
all 5567
imp 5568 87
imp 5569 87
all 5570
imp 5571 87
imp 5572 87
all 5573
imp 5574 87
imp 5575 87
all 5576
imp 5577 87
imp 5578 87
all 5579
imp 5580 87
imp 5581 87
all 5582
imp 5583 87
imp 5584 87
all 5585
imp 5586 87
imp 5587 87
all 5588
imp 5589 87
* 0 2600
+ 5591 3798
+ 3815 3807
+ 5592 5593
+ 2593 5594
+ 3919 5595
+ 3799 3801
+ 5592 5597
+ 3351 5598
+ 3923 5599
= 5596 5600
+ 3799 3807
+ 5591 3821
+ 5602 5603
+ 5604 5593
+ 2598 5605
+ 3929 5606
* 51 2600
+ 5608 3798
+ 5602 5609
+ 5610 5597
+ 2595 5611
+ 3934 5612
= 5607 5613
imp 5614 87
imp 5601 5615
imp 5616 87
imp 5617 87
all 5618
imp 5619 87
imp 5620 87
all 5621
imp 5622 87
imp 5623 87
all 5624
imp 5625 87
imp 5626 87
all 5627
imp 5628 87
+ 5609 5597
+ 2593 5630
+ 3919 5631
+ 5603 5593
+ 3351 5633
+ 3923 5634
= 5632 5635
+ 5593 5609
+ 5637 5597
+ 2598 5638
+ 3929 5639
+ 5597 5603
+ 5641 5593
+ 2595 5642
+ 3934 5643
= 5640 5644
imp 5645 87
imp 5636 5646
imp 5647 87
imp 5648 87
all 5649
imp 5650 87
imp 5651 87
all 5652
imp 5653 87
imp 5654 87
all 5655
imp 5656 87
imp 5657 87
all 5658
imp 5659 87
+ 3919 51
+ 3923 0
= 5661 5662
+ 3934 51
= 3930 5664
imp 5665 87
imp 5663 5666
imp 5667 87
imp 5668 87
all 5669
imp 5670 87
imp 5671 87
all 5672
imp 5673 87
imp 5674 87
all 5675
imp 5676 87
imp 5677 87
all 5678
imp 5679 87
imp 5660 5680
imp 5629 5681
imp 5590 5682
+ 4740 4564
* 94 3449
+ 5685 5538
+ 5686 5497
+ 5684 5687
+ 5688 0
+ 4745 4558
* 17 3449
+ 5691 5531
+ 5692 5491
+ 5690 5693
+ 5694 51
= 5689 5695
+ 4547 4751
+ 5697 4564
* 5 3449
+ 5699 5557
+ 5480 5700
+ 5701 5497
+ 5698 5702
+ 5703 0
+ 4552 4757
+ 5705 4558
* 1 3449
+ 5707 5548
+ 5485 5708
+ 5709 5491
+ 5706 5710
+ 5711 0
= 5704 5712
imp 5713 87
imp 5696 5714
imp 5715 87
imp 5716 87
all 5717
imp 5718 87
imp 5719 87
all 5720
imp 5721 87
imp 5722 87
all 5723
imp 5724 87
imp 5725 87
all 5726
imp 5727 87
imp 5728 87
all 5729
imp 5730 87
imp 5731 87
all 5732
imp 5733 87
imp 5734 87
all 5735
imp 5736 87
imp 5737 87
all 5738
imp 5739 87
* 0 2598
+ 5741 5591
+ 5742 3822
+ 3351 5743
+ 4030 5744
+ 5742 3816
+ 3449 5746
+ 4032 5747
= 5745 5748
+ 5741 5608
+ 3800 5750
+ 5751 3822
+ 2595 5752
+ 4036 5753
* 51 2598
+ 5755 5591
+ 3800 5756
+ 5757 3816
+ 2593 5758
+ 4039 5759
= 5754 5760
imp 5761 87
imp 5749 5762
imp 5763 87
imp 5764 87
all 5765
imp 5766 87
imp 5767 87
all 5768
imp 5769 87
imp 5770 87
all 5771
imp 5772 87
imp 5773 87
all 5774
imp 5775 87
+ 5756 3816
+ 3351 5777
+ 4030 5778
+ 5750 3822
+ 3449 5780
+ 4032 5781
= 5779 5782
+ 3822 5756
+ 5784 3816
+ 2595 5785
+ 4036 5786
+ 3816 5750
+ 5788 3822
+ 2593 5789
+ 4039 5790
= 5787 5791
imp 5792 87
imp 5783 5793
imp 5794 87
imp 5795 87
all 5796
imp 5797 87
imp 5798 87
all 5799
imp 5800 87
imp 5801 87
all 5802
imp 5803 87
imp 5804 87
all 5805
imp 5806 87
+ 4030 51
+ 4032 0
= 5808 5809
+ 4039 51
= 4037 5811
imp 5812 87
imp 5810 5813
imp 5814 87
imp 5815 87
all 5816
imp 5817 87
imp 5818 87
all 5819
imp 5820 87
imp 5821 87
all 5822
imp 5823 87
imp 5824 87
all 5825
imp 5826 87
imp 5807 5827
imp 5776 5828
imp 5740 5829
all 5830
+ 4835 4744
+ 5832 4662
* 94 3543
+ 5834 5691
+ 5835 5558
+ 5833 5836
+ 5837 0
+ 4840 4739
+ 5839 4655
* 17 3543
+ 5841 5685
+ 5842 5549
+ 5840 5843
+ 5844 51
= 5838 5845
+ 4846 4756
+ 4641 5847
+ 5848 4662
* 5 3543
+ 5850 5707
+ 5532 5851
+ 5852 5558
+ 5849 5853
+ 5854 0
+ 4852 4750
+ 4647 5856
+ 5857 4655
* 1 3543
+ 5859 5699
+ 5539 5860
+ 5861 5549
+ 5858 5862
+ 5863 0
= 5855 5864
imp 5865 87
imp 5846 5866
imp 5867 87
imp 5868 87
all 5869
imp 5870 87
imp 5871 87
all 5872
imp 5873 87
imp 5874 87
all 5875
imp 5876 87
imp 5877 87
all 5878
imp 5879 87
imp 5880 87
all 5881
imp 5882 87
imp 5883 87
all 5884
imp 5885 87
imp 5886 87
all 5887
imp 5888 87
imp 5889 87
all 5890
imp 5891 87
* 0 2595
+ 5893 5741
+ 5894 5609
+ 3449 5895
+ 4141 5896
+ 5894 5603
+ 3543 5898
+ 4144 5899
= 5897 5900
+ 5893 5755
+ 5592 5902
+ 5903 5609
+ 2593 5904
+ 4149 5905
* 51 2595
+ 5907 5741
+ 5592 5908
+ 5909 5603
+ 3351 5910
+ 4153 5911
= 5906 5912
imp 5913 87
imp 5901 5914
imp 5915 87
imp 5916 87
all 5917
imp 5918 87
imp 5919 87
all 5920
imp 5921 87
imp 5922 87
all 5923
imp 5924 87
imp 5925 87
all 5926
imp 5927 87
+ 5908 5603
+ 3449 5929
+ 4141 5930
+ 5902 5609
+ 3543 5932
+ 4144 5933
= 5931 5934
+ 5609 5908
+ 5936 5603
+ 2593 5937
+ 4149 5938
+ 5603 5902
+ 5940 5609
+ 3351 5941
+ 4153 5942
= 5939 5943
imp 5944 87
imp 5935 5945
imp 5946 87
imp 5947 87
all 5948
imp 5949 87
imp 5950 87
all 5951
imp 5952 87
imp 5953 87
all 5954
imp 5955 87
imp 5956 87
all 5957
imp 5958 87
+ 4141 51
+ 4144 0
= 5960 5961
+ 4153 51
= 4150 5963
imp 5964 87
imp 5962 5965
imp 5966 87
imp 5967 87
all 5968
imp 5969 87
imp 5970 87
all 5971
imp 5972 87
imp 5973 87
all 5974
imp 5975 87
imp 5976 87
all 5977
imp 5978 87
imp 5959 5979
imp 5928 5980
imp 5892 5981
all 5982
all 5983
v n31
* 209 5985
+ 5986 4840
+ 5987 4757
* 94 4545
+ 5989 5841
+ 5990 5708
+ 5988 5991
+ 5992 0
* 213 5985
+ 5994 4835
+ 5995 4751
* 17 4545
+ 5997 5834
+ 5998 5700
+ 5996 5999
+ 6000 51
= 5993 6001
* 210 5985
+ 6003 4852
+ 4740 6004
+ 6005 4757
* 5 4545
+ 6007 5859
+ 5686 6008
+ 6009 5708
+ 6006 6010
+ 6011 0
* 214 5985
+ 6013 4846
+ 4745 6014
+ 6015 4751
* 1 4545
+ 6017 5850
+ 5692 6018
+ 6019 5700
+ 6016 6020
+ 6021 0
= 6012 6022
imp 6023 87
imp 6002 6024
imp 6025 87
imp 6026 87
all 6027
imp 6028 87
imp 6029 87
all 6030
imp 6031 87
imp 6032 87
all 6033
imp 6034 87
imp 6035 87
all 6036
imp 6037 87
imp 6038 87
all 6039
imp 6040 87
imp 6041 87
all 6042
imp 6043 87
imp 6044 87
all 6045
imp 6046 87
imp 6047 87
all 6048
imp 6049 87
* 0 2593
+ 6051 5893
+ 6052 5756
+ 3543 6053
+ 601 6054
+ 6052 5750
+ 4545 6056
+ 606 6057
= 6055 6058
+ 6051 5907
+ 5742 6060
+ 6061 5756
+ 3351 6062
+ 616 6063
* 51 2593
+ 6065 5893
+ 5742 6066
+ 6067 5750
+ 3449 6068
+ 625 6069
= 6064 6070
imp 6071 87
imp 6059 6072
imp 6073 87
imp 6074 87
all 6075
imp 6076 87
imp 6077 87
all 6078
imp 6079 87
imp 6080 87
all 6081
imp 6082 87
imp 6083 87
all 6084
imp 6085 87
+ 6066 5750
+ 3543 6087
+ 601 6088
+ 6060 5756
+ 4545 6090
+ 606 6091
= 6089 6092
+ 5756 6066
+ 6094 5750
+ 3351 6095
+ 616 6096
+ 5750 6060
+ 6098 5756
+ 3449 6099
+ 625 6100
= 6097 6101
imp 6102 87
imp 6093 6103
imp 6104 87
imp 6105 87
all 6106
imp 6107 87
imp 6108 87
all 6109
imp 6110 87
imp 6111 87
all 6112
imp 6113 87
imp 6114 87
all 6115
imp 6116 87
imp 6117 2503
imp 6086 6118
imp 6050 6119
all 6120
all 6121
all 6122
v n32
* 209 6124
+ 6125 5994
+ 6126 5856
* 94 4639
+ 6128 5997
+ 5859 1425
+ 6129 6130
+ 6127 6131
+ 6132 0
* 213 6124
+ 6134 5986
+ 6135 5847
* 17 4639
+ 6137 5989
+ 5850 1441
+ 6138 6139
+ 6136 6140
+ 6141 51
= 6133 6142
* 210 6124
+ 6144 6013
+ 5832 6145
+ 6146 5856
+ 5834 1456
* 5 4639
+ 6149 6017
+ 6148 6150
+ 6151 6130
+ 6147 6152
+ 6153 0
* 214 6124
+ 6155 6003
+ 5839 6156
+ 6157 5847
+ 5841 1474
* 1 4639
+ 6160 6007
+ 6159 6161
+ 6162 6139
+ 6158 6163
+ 6164 0
= 6154 6165
imp 6166 87
imp 6143 6167
imp 6168 87
imp 6169 87
all 6170
imp 6171 87
imp 6172 87
all 6173
imp 6174 87
imp 6175 87
all 6176
imp 6177 87
imp 6178 87
all 6179
imp 6180 87
imp 6181 87
all 6182
imp 6183 87
imp 6184 87
all 6185
imp 6186 87
imp 6187 87
all 6188
imp 6189 87
imp 6190 87
all 6191
imp 6192 87
* 0 3351
+ 6194 6051
+ 5907 2413
+ 6195 6196
+ 4545 6197
+ 601 6198
+ 5893 2425
+ 6195 6200
+ 4639 6201
+ 606 6202
= 6199 6203
+ 5893 2413
+ 6194 6065
+ 6205 6206
+ 6207 6196
+ 3449 6208
+ 616 6209
* 51 3351
+ 6211 6051
+ 6205 6212
+ 6213 6200
+ 3543 6214
+ 625 6215
= 6210 6216
imp 6217 87
imp 6204 6218
imp 6219 87
imp 6220 87
all 6221
imp 6222 87
imp 6223 87
all 6224
imp 6225 87
imp 6226 87
all 6227
imp 6228 87
imp 6229 87
all 6230
imp 6231 87
+ 6212 6200
+ 4545 6233
+ 601 6234
+ 6206 6196
+ 4639 6236
+ 606 6237
= 6235 6238
+ 6196 6212
+ 6240 6200
+ 3449 6241
+ 616 6242
+ 6200 6206
+ 6244 6196
+ 3543 6245
+ 625 6246
= 6243 6247
imp 6248 87
imp 6239 6249
imp 6250 87
imp 6251 87
all 6252
imp 6253 87
imp 6254 87
all 6255
imp 6256 87
imp 6257 87
all 6258
imp 6259 87
imp 6260 87
all 6261
imp 6262 87
imp 6263 2503
imp 6232 6264
imp 6193 6265
all 6266
all 6267
all 6268
all 6269
v n33
* 209 6271
+ 6272 6134
+ 6273 6014
* 94 4738
+ 6275 6137
+ 6276 1426
+ 6274 6277
+ 6278 0
* 213 6271
+ 6280 6125
+ 6281 6004
* 17 4738
+ 6283 6128
+ 6284 1442
+ 6282 6285
+ 6286 51
= 6279 6287
* 210 6271
+ 6289 6155
+ 5987 6290
+ 6291 6014
* 5 4738
+ 6293 6160
+ 1457 6294
+ 6295 1426
+ 6292 6296
+ 6297 0
* 214 6271
+ 6299 6144
+ 5995 6300
+ 6301 6004
* 1 4738
+ 6303 6149
+ 1475 6304
+ 6305 1442
+ 6302 6306
+ 6307 0
= 6298 6308
imp 6309 87
imp 6288 6310
imp 6311 87
imp 6312 87
all 6313
imp 6314 87
imp 6315 87
all 6316
imp 6317 87
imp 6318 87
all 6319
imp 6320 87
imp 6321 87
all 6322
imp 6323 87
imp 6324 87
all 6325
imp 6326 87
imp 6327 87
all 6328
imp 6329 87
imp 6330 87
all 6331
imp 6332 87
imp 6333 87
all 6334
imp 6335 87
* 0 3449
+ 6337 6194
+ 6338 2433
+ 4639 6339
+ 601 6340
+ 6338 2426
+ 4738 6342
+ 606 6343
= 6341 6344
+ 6337 6211
+ 2414 6346
+ 6347 2433
+ 3543 6348
+ 616 6349
* 51 3449
+ 6351 6194
+ 2414 6352
+ 6353 2426
+ 4545 6354
+ 625 6355
= 6350 6356
imp 6357 87
imp 6345 6358
imp 6359 87
imp 6360 87
all 6361
imp 6362 87
imp 6363 87
all 6364
imp 6365 87
imp 6366 87
all 6367
imp 6368 87
imp 6369 87
all 6370
imp 6371 87
+ 6352 2426
+ 4639 6373
+ 601 6374
+ 6346 2433
+ 4738 6376
+ 606 6377
= 6375 6378
+ 2433 6352
+ 6380 2426
+ 3543 6381
+ 616 6382
+ 2426 6346
+ 6384 2433
+ 4545 6385
+ 625 6386
= 6383 6387
imp 6388 87
imp 6379 6389
imp 6390 87
imp 6391 87
all 6392
imp 6393 87
imp 6394 87
all 6395
imp 6396 87
imp 6397 87
all 6398
imp 6399 87
imp 6400 87
all 6401
imp 6402 87
imp 6403 2503
imp 6372 6404
imp 6336 6405
all 6406
all 6407
all 6408
all 6409
all 6410
v n34
* 209 6412
+ 6413 6280
+ 6414 6156
* 94 4834
+ 6416 1422
+ 6417 1426
+ 6415 6418
+ 6419 0
* 213 6412
+ 6421 6272
+ 6422 6145
* 17 4834
+ 6424 1438
+ 6425 1442
+ 6423 6426
+ 6427 51
= 6420 6428
* 210 6412
+ 6430 6299
+ 6126 6431
+ 6432 6156
* 5 4834
+ 6434 1459
+ 1457 6435
+ 6436 1426
+ 6433 6437
+ 6438 0
* 214 6412
+ 6440 6289
+ 6135 6441
+ 6442 6145
* 1 4834
+ 6444 1477
+ 1475 6445
+ 6446 1442
+ 6443 6447
+ 6448 0
= 6439 6449
imp 6450 87
imp 6429 6451
imp 6452 87
imp 6453 87
all 6454
imp 6455 87
imp 6456 87
all 6457
imp 6458 87
imp 6459 87
all 6460
imp 6461 87
imp 6462 87
all 6463
imp 6464 87
imp 6465 87
all 6466
imp 6467 87
imp 6468 87
all 6469
imp 6470 87
imp 6471 87
all 6472
imp 6473 87
imp 6474 87
all 6475
imp 6476 87
* 0 3543
+ 6478 2419
+ 6479 2433
+ 4738 6480
+ 601 6481
+ 6479 2426
+ 4834 6483
+ 606 6484
= 6482 6485
+ 6478 2410
+ 2414 6487
+ 6488 2433
+ 4545 6489
+ 616 6490
* 51 3543
+ 6492 2419
+ 2414 6493
+ 6494 2426
+ 4639 6495
+ 625 6496
= 6491 6497
imp 6498 87
imp 6486 6499
imp 6500 87
imp 6501 87
all 6502
imp 6503 87
imp 6504 87
all 6505
imp 6506 87
imp 6507 87
all 6508
imp 6509 87
imp 6510 87
all 6511
imp 6512 87
+ 6493 2426
+ 4738 6514
+ 601 6515
+ 6487 2433
+ 4834 6517
+ 606 6518
= 6516 6519
+ 2433 6493
+ 6521 2426
+ 4545 6522
+ 616 6523
+ 2426 6487
+ 6525 2433
+ 4639 6526
+ 625 6527
= 6524 6528
imp 6529 87
imp 6520 6530
imp 6531 87
imp 6532 87
all 6533
imp 6534 87
imp 6535 87
all 6536
imp 6537 87
imp 6538 87
all 6539
imp 6540 87
imp 6541 87
all 6542
imp 6543 87
imp 6544 2503
imp 6513 6545
imp 6477 6546
all 6547
all 6548
all 6549
all 6550
all 6551
all 6552
v n35
* 209 6554
+ 6555 6421
+ 6556 6300
+ 6557 1427
+ 6558 0
* 213 6554
+ 6560 6413
+ 6561 6290
+ 6562 1443
+ 6563 51
= 6559 6564
* 210 6554
+ 6566 6440
+ 6273 6567
+ 6568 6300
+ 6569 1462
+ 6570 0
* 214 6554
+ 6572 6430
+ 6281 6573
+ 6574 6290
+ 6575 1480
+ 6576 0
= 6571 6577
imp 6578 87
imp 6565 6579
imp 6580 87
imp 6581 87
all 6582
imp 6583 87
imp 6584 87
all 6585
imp 6586 87
imp 6587 87
all 6588
imp 6589 87
imp 6590 87
all 6591
imp 6592 87
imp 6593 87
all 6594
imp 6595 87
imp 6596 87
all 6597
imp 6598 87
imp 6599 87
all 6600
imp 6601 87
imp 6602 87
all 6603
imp 6604 87
+ 4834 2454
+ 601 6606
+ 5985 2457
+ 606 6608
= 6607 6609
+ 4639 2462
+ 616 6611
+ 4738 2466
+ 625 6613
= 6612 6614
imp 6615 87
imp 6610 6616
imp 6617 87
imp 6618 87
all 6619
imp 6620 87
imp 6621 87
all 6622
imp 6623 87
imp 6624 87
all 6625
imp 6626 87
imp 6627 87
all 6628
imp 6629 87
+ 4834 2519
+ 601 6631
+ 5985 2522
+ 606 6633
= 6632 6634
+ 4639 2527
+ 616 6636
+ 4738 2531
+ 625 6638
= 6637 6639
imp 6640 87
imp 6635 6641
imp 6642 87
imp 6643 87
all 6644
imp 6645 87
imp 6646 87
all 6647
imp 6648 87
imp 6649 87
all 6650
imp 6651 87
imp 6652 87
all 6653
imp 6654 87
imp 6655 2503
imp 6630 6656
imp 6605 6657
all 6658
all 6659
all 6660
all 6661
all 6662
all 6663
all 6664
v n36
* 209 6666
+ 6667 6560
+ 6440 1418
+ 6668 6669
+ 6670 1427
+ 6671 0
* 213 6666
+ 6673 6555
+ 6430 1434
+ 6674 6675
+ 6676 1443
+ 6677 51
= 6672 6678
+ 6413 1448
* 210 6666
+ 6681 6572
+ 6680 6682
+ 6683 6669
+ 6684 1462
+ 6685 0
+ 6421 1466
* 214 6666
+ 6688 6566
+ 6687 6689
+ 6690 6675
+ 6691 1480
+ 6692 0
= 6686 6693
imp 6694 87
imp 6679 6695
imp 6696 87
imp 6697 87
all 6698
imp 6699 87
imp 6700 87
all 6701
imp 6702 87
imp 6703 87
all 6704
imp 6705 87
imp 6706 87
all 6707
imp 6708 87
imp 6709 87
all 6710
imp 6711 87
imp 6712 87
all 6713
imp 6714 87
imp 6715 87
all 6716
imp 6717 87
imp 6718 87
all 6719
imp 6720 87
+ 5985 2454
+ 601 6722
+ 6124 2457
+ 606 6724
= 6723 6725
+ 4834 2466
+ 625 6727
= 2464 6728
imp 6729 87
imp 6726 6730
imp 6731 87
imp 6732 87
all 6733
imp 6734 87
imp 6735 87
all 6736
imp 6737 87
imp 6738 87
all 6739
imp 6740 87
imp 6741 87
all 6742
imp 6743 87
+ 5985 2519
+ 601 6745
+ 6124 2522
+ 606 6747
= 6746 6748
+ 4834 2531
+ 625 6750
= 2529 6751
imp 6752 87
imp 6749 6753
imp 6754 87
imp 6755 87
all 6756
imp 6757 87
imp 6758 87
all 6759
imp 6760 87
imp 6761 87
all 6762
imp 6763 87
imp 6764 87
all 6765
imp 6766 87
imp 6767 2503
imp 6744 6768
imp 6721 6769
all 6770
all 6771
all 6772
all 6773
all 6774
all 6775
all 6776
all 6777
v n37
* 209 6779
+ 6780 6673
+ 6781 1419
+ 6782 1427
+ 6783 0
* 213 6779
+ 6785 6667
+ 6786 1435
+ 6787 1443
+ 6788 51
= 6784 6789
* 210 6779
+ 6791 6688
+ 1449 6792
+ 6793 1419
+ 6794 1462
+ 6795 0
* 214 6779
+ 6797 6681
+ 1467 6798
+ 6799 1435
+ 6800 1480
+ 6801 0
= 6796 6802
imp 6803 87
imp 6790 6804
imp 6805 87
imp 6806 87
all 6807
imp 6808 87
imp 6809 87
all 6810
imp 6811 87
imp 6812 87
all 6813
imp 6814 87
imp 6815 87
all 6816
imp 6817 87
imp 6818 87
all 6819
imp 6820 87
imp 6821 87
all 6822
imp 6823 87
imp 6824 87
all 6825
imp 6826 87
imp 6827 87
all 6828
imp 6829 87
+ 6124 2454
+ 601 6831
+ 6271 2457
+ 606 6833
= 6832 6834
imp 6835 2470
imp 6836 87
imp 6837 87
all 6838
imp 6839 87
imp 6840 87
all 6841
imp 6842 87
imp 6843 87
all 6844
imp 6845 87
imp 6846 87
all 6847
imp 6848 87
+ 6124 2519
+ 601 6850
+ 6271 2522
+ 606 6852
= 6851 6853
imp 6854 2535
imp 6855 87
imp 6856 87
all 6857
imp 6858 87
imp 6859 87
all 6860
imp 6861 87
imp 6862 87
all 6863
imp 6864 87
imp 6865 87
all 6866
imp 6867 87
imp 6868 2503
imp 6849 6869
imp 6830 6870
all 6871
all 6872
all 6873
all 6874
all 6875
all 6876
all 6877
all 6878
all 6879
v n38
* 209 6881
+ 6882 1415
+ 6883 1419
+ 6884 1427
+ 6885 0
* 213 6881
+ 6887 1431
+ 6888 1435
+ 6889 1443
+ 6890 51
= 6886 6891
* 210 6881
+ 6893 1451
+ 1449 6894
+ 6895 1419
+ 6896 1462
+ 6897 0
* 214 6881
+ 6899 1469
+ 1467 6900
+ 6901 1435
+ 6902 1480
+ 6903 0
= 6898 6904
imp 6905 87
imp 6892 6906
imp 6907 87
imp 6908 87
all 6909
imp 6910 87
imp 6911 87
all 6912
imp 6913 87
imp 6914 87
all 6915
imp 6916 87
imp 6917 87
all 6918
imp 6919 87
imp 6920 87
all 6921
imp 6922 87
imp 6923 87
all 6924
imp 6925 87
imp 6926 87
all 6927
imp 6928 87
imp 6929 87
all 6930
imp 6931 87
+ 6412 2457
+ 606 6933
= 2456 6934
imp 6935 2470
imp 6936 87
imp 6937 87
all 6938
imp 6939 87
imp 6940 87
all 6941
imp 6942 87
imp 6943 87
all 6944
imp 6945 87
imp 6946 87
all 6947
imp 6948 87
+ 6412 2522
+ 606 6950
= 2521 6951
imp 6952 2535
imp 6953 87
imp 6954 87
all 6955
imp 6956 87
imp 6957 87
all 6958
imp 6959 87
imp 6960 87
all 6961
imp 6962 87
imp 6963 87
all 6964
imp 6965 87
imp 6966 2503
imp 6949 6967
imp 6932 6968
all 6969
all 6970
all 6971
all 6972
all 6973
all 6974
all 6975
all 6976
all 6977
all 6978
spec 2577 1338 2877
spec 6979 1340 6980
spec 6880 1345 6981
spec 6778 1343 6982
spec 6665 508 6983
spec 6553 510 6984
spec 6411 515 6985
spec 6270 513 6986
spec 6123 94 6987
spec 5984 17 6988
spec 5831 5 6989
spec 5683 1 6990
mp 5529 6991 2872
mp 3842 6992 2872
mp 3873 6993 2872
mp 2503 5478 6994
intro 6995
+ 697 3844
+ 689 3847
= 6997 6998
+ 710 3852
+ 704 3856
= 7000 7001
imp 7002 87
imp 6999 7003
imp 7004 87
imp 7005 87
all 7006
imp 7007 87
imp 7008 87
all 7009
imp 7010 87
imp 7011 87
all 7012
imp 7013 87
imp 7014 87
all 7015
imp 7016 87
+ 4955 194
= 7018 4981
imp 7019 87
imp 4979 7020
imp 7021 87
imp 7022 87
all 7023
imp 7024 87
imp 7025 87
all 7026
imp 7027 87
imp 7028 87
all 7029
imp 7030 87
imp 7031 87
all 7032
imp 7033 87
+ 5226 5143
+ 7035 5631
+ 5230 5139
+ 7037 5634
= 7036 7038
+ 5235 5132
+ 7040 5143
+ 7041 214
+ 5240 5135
+ 7043 5139
+ 7044 5643
= 7042 7045
imp 7046 87
imp 7039 7047
imp 7048 87
imp 7049 87
all 7050
imp 7051 87
imp 7052 87
all 7053
imp 7054 87
imp 7055 87
all 7056
imp 7057 87
imp 7058 87
all 7059
imp 7060 87
+ 4947 5631
+ 4950 5634
= 7062 7063
+ 4959 5643
= 4980 7065
imp 7066 87
imp 7064 7067
imp 7068 87
imp 7069 87
all 7070
imp 7071 87
imp 7072 87
all 7073
imp 7074 87
imp 7075 87
all 7076
imp 7077 87
imp 7078 87
all 7079
imp 7080 87
imp 7061 7081
imp 7034 7082
+ 5048 197
+ 5051 193
= 7084 7085
imp 7086 87
imp 5071 7087
imp 7088 87
imp 7089 87
all 7090
imp 7091 87
imp 7092 87
all 7093
imp 7094 87
imp 7095 87
all 7096
imp 7097 87
imp 7098 87
all 7099
imp 7100 87
+ 534 702
+ 7102 5778
+ 543 708
+ 7104 5781
= 7103 7105
+ 525 693
+ 7107 702
+ 7108 214
+ 517 685
+ 7110 708
+ 7111 210
= 7109 7112
imp 7113 87
imp 7106 7114
imp 7115 87
imp 7116 87
all 7117
imp 7118 87
imp 7119 87
all 7120
imp 7121 87
imp 7122 87
all 7123
imp 7124 87
imp 7125 87
all 7126
imp 7127 87
+ 5042 5778
+ 5044 5781
= 7129 7130
imp 7131 5075
imp 7132 87
imp 7133 87
all 7134
imp 7135 87
imp 7136 87
all 7137
imp 7138 87
imp 7139 87
all 7140
imp 7141 87
imp 7142 87
all 7143
imp 7144 87
imp 7128 7145
imp 7101 7146
all 7147
+ 5133 515
= 7149 5164
+ 5141 193
+ 5145 513
= 7151 7152
imp 7153 87
imp 7150 7154
imp 7155 87
imp 7156 87
all 7157
imp 7158 87
imp 7159 87
all 7160
imp 7161 87
imp 7162 87
all 7163
imp 7164 87
imp 7165 87
all 7166
imp 7167 87
+ 520 542
+ 7169 5240
+ 7170 213
+ 532 511
+ 7172 5235
+ 7173 5933
= 7171 7174
+ 538 516
+ 7176 5226
+ 7177 5240
+ 7178 214
+ 523 530
+ 7180 5230
+ 7181 5235
+ 7182 210
= 7179 7183
imp 7184 87
imp 7175 7185
imp 7186 87
imp 7187 87
all 7188
imp 7189 87
imp 7190 87
all 7191
imp 7192 87
imp 7193 87
all 7194
imp 7195 87
imp 7196 87
all 7197
imp 7198 87
+ 5136 5933
= 5163 7200
imp 7201 5169
imp 7202 87
imp 7203 87
all 7204
imp 7205 87
imp 7206 87
all 7207
imp 7208 87
imp 7209 87
all 7210
imp 7211 87
imp 7212 87
all 7213
imp 7214 87
imp 7199 7215
imp 7168 7216
all 7217
all 7218
+ 697 510
+ 689 508
= 7220 7221
+ 710 513
+ 704 515
= 7223 7224
imp 7225 87
imp 7222 7226
imp 7227 87
imp 7228 87
all 7229
imp 7230 87
imp 7231 87
all 7232
imp 7233 87
imp 7234 87
all 7235
imp 7236 87
imp 7237 87
all 7238
imp 7239 87
imp 583 1323
imp 7240 7241
all 7242
all 7243
all 7244
+ 7035 508
+ 7037 1343
= 7246 7247
+ 7041 198
+ 7044 510
= 7249 7250
imp 7251 87
imp 7248 7252
imp 7253 87
imp 7254 87
all 7255
imp 7256 87
imp 7257 87
all 7258
imp 7259 87
imp 7260 87
all 7261
imp 7262 87
imp 7263 87
all 7264
imp 7265 87
+ 1371 521
+ 694 530
+ 7267 7268
+ 7269 213
+ 509 1363
+ 538 687
+ 7271 7272
+ 7273 209
= 7270 7274
+ 1344 539
+ 520 285
+ 7276 7277
+ 7278 7268
+ 7279 214
+ 529 1354
+ 298 511
+ 7281 7282
+ 7283 7272
+ 7284 210
= 7280 7285
imp 7286 87
imp 7275 7287
imp 7288 87
imp 7289 87
all 7290
imp 7291 87
imp 7292 87
all 7293
imp 7294 87
imp 7295 87
all 7296
imp 7297 87
imp 7298 87
all 7299
imp 7300 87
+ 7035 213
+ 7037 209
= 7302 7303
+ 7044 210
= 7042 7305
imp 7306 87
imp 7304 7307
imp 7308 87
imp 7309 87
all 7310
imp 7311 87
imp 7312 87
all 7313
imp 7314 87
imp 7315 87
all 7316
imp 7317 87
imp 7318 87
all 7319
imp 7320 87
imp 7301 7321
imp 7266 7322
all 7323
all 7324
all 7325
all 7326
+ 7102 1343
+ 7104 1345
= 7328 7329
+ 7108 198
+ 7111 194
= 7331 7332
imp 7333 87
imp 7330 7334
imp 7335 87
imp 7336 87
all 7337
imp 7338 87
imp 7339 87
all 7340
imp 7341 87
imp 7342 87
all 7343
imp 7344 87
imp 7345 87
all 7346
imp 7347 87
+ 1364 696
+ 7349 213
+ 1373 688
+ 7351 209
= 7350 7352
+ 1355 286
+ 7354 696
+ 7355 214
+ 1347 300
+ 7357 688
+ 7358 210
= 7356 7359
imp 7360 87
imp 7353 7361
imp 7362 87
imp 7363 87
all 7364
imp 7365 87
imp 7366 87
all 7367
imp 7368 87
imp 7369 87
all 7370
imp 7371 87
imp 7372 87
all 7373
imp 7374 87
+ 7102 213
+ 7104 209
= 7376 7377
imp 7378 7114
imp 7379 87
imp 7380 87
all 7381
imp 7382 87
imp 7383 87
all 7384
imp 7385 87
imp 7386 87
all 7387
imp 7388 87
imp 7389 87
all 7390
imp 7391 87
imp 7375 7392
imp 7348 7393
all 7394
all 7395
all 7396
all 7397
all 7398
+ 7170 197
+ 7173 1340
= 7400 7401
+ 7178 198
+ 7182 194
= 7403 7404
imp 7405 87
imp 7402 7406
imp 7407 87
imp 7408 87
all 7409
imp 7410 87
imp 7411 87
all 7412
imp 7413 87
imp 7414 87
all 7415
imp 7416 87
imp 7417 87
all 7418
imp 7419 87
+ 1350 692
+ 7421 696
+ 7422 213
+ 683 1341
+ 7424 688
+ 7425 209
= 7423 7426
+ 1368 707
+ 7428 286
+ 7429 696
+ 7430 214
+ 700 1360
+ 7432 300
+ 7433 688
+ 7434 210
= 7431 7435
imp 7436 87
imp 7427 7437
imp 7438 87
imp 7439 87
all 7440
imp 7441 87
imp 7442 87
all 7443
imp 7444 87
imp 7445 87
all 7446
imp 7447 87
imp 7448 87
all 7449
imp 7450 87
+ 7173 209
= 7171 7452
imp 7453 7185
imp 7454 87
imp 7455 87
all 7456
imp 7457 87
imp 7458 87
all 7459
imp 7460 87
imp 7461 87
all 7462
imp 7463 87
imp 7464 87
all 7465
imp 7466 87
imp 7451 7467
imp 7420 7468
all 7469
all 7470
all 7471
all 7472
all 7473
all 7474
+ 514 530
+ 7267 7476
+ 7477 197
+ 538 524
+ 7271 7479
+ 7480 193
= 7478 7481
+ 520 533
+ 7276 7483
+ 7484 7476
+ 7485 198
+ 541 511
+ 7281 7487
+ 7488 7479
+ 7489 194
= 7486 7490
imp 7491 87
imp 7482 7492
imp 7493 87
imp 7494 87
all 7495
imp 7496 87
imp 7497 87
all 7498
imp 7499 87
imp 7500 87
all 7501
imp 7502 87
imp 7503 87
all 7504
imp 7505 87
+ 7477 213
+ 7480 209
= 7507 7508
+ 7485 214
+ 7489 210
= 7510 7511
imp 7512 87
imp 7509 7513
imp 7514 87
imp 7515 87
all 7516
imp 7517 87
imp 7518 87
all 7519
imp 7520 87
imp 7521 87
all 7522
imp 7523 87
imp 7524 87
all 7525
imp 7526 87
imp 1323 7527
imp 7506 7528
all 7529
all 7530
all 7531
all 7532
all 7533
all 7534
all 7535
all 7536
+ 1364 517
+ 7538 197
+ 1373 525
+ 7540 193
= 7539 7541
+ 1355 534
+ 7543 517
+ 7544 198
+ 1347 543
+ 7546 525
+ 7547 194
= 7545 7548
imp 7549 87
imp 7542 7550
imp 7551 87
imp 7552 87
all 7553
imp 7554 87
imp 7555 87
all 7556
imp 7557 87
imp 7558 87
all 7559
imp 7560 87
imp 7561 87
all 7562
imp 7563 87
+ 7538 213
+ 7540 209
= 7565 7566
+ 7544 214
+ 7547 210
= 7568 7569
imp 7570 87
imp 7567 7571
imp 7572 87
imp 7573 87
all 7574
imp 7575 87
imp 7576 87
all 7577
imp 7578 87
imp 7579 87
all 7580
imp 7581 87
imp 7582 87
all 7583
imp 7584 87
imp 1323 7585
imp 7564 7586
all 7587
all 7588
all 7589
all 7590
all 7591
all 7592
all 7593
all 7594
all 7595
+ 1350 511
+ 7597 517
+ 7598 197
+ 520 1341
+ 7600 525
+ 7601 193
= 7599 7602
+ 1368 530
+ 7604 534
+ 7605 517
+ 7606 198
+ 538 1360
+ 7608 543
+ 7609 525
+ 7610 194
= 7607 7611
imp 7612 87
imp 7603 7613
imp 7614 87
imp 7615 87
all 7616
imp 7617 87
imp 7618 87
all 7619
imp 7620 87
imp 7621 87
all 7622
imp 7623 87
imp 7624 87
all 7625
imp 7626 87
+ 7598 213
+ 7601 209
= 7628 7629
+ 7606 214
+ 7610 210
= 7631 7632
imp 7633 87
imp 7630 7634
imp 7635 87
imp 7636 87
all 7637
imp 7638 87
imp 7639 87
all 7640
imp 7641 87
imp 7642 87
all 7643
imp 7644 87
imp 7645 87
all 7646
imp 7647 87
imp 1323 7648
imp 7627 7649
all 7650
all 7651
all 7652
all 7653
all 7654
all 7655
all 7656
all 7657
all 7658
all 7659
mp 1938 2872 2872
spec 1336 94 7661
spec 7660 17 7662
spec 7596 5 7663
spec 7537 1 7664
spec 1332 209 7665
spec 7475 213 7666
spec 7399 210 7667
spec 7327 214 7668
spec 7245 2770 7669
spec 7219 2767 7670
spec 7148 2779 7671
spec 7083 2775 7672
mp 2042 7673 2872
mp 7017 7674 2872
mp 3873 6996 7675
intro 7676
+ 518 3805
+ 526 3811
= 7678 7679
+ 536 3819
+ 545 3825
= 7681 7682
imp 7683 87
imp 7680 7684
imp 7685 87
imp 7686 87
all 7687
imp 7688 87
imp 7689 87
all 7690
imp 7691 87
imp 7692 87
all 7693
imp 7694 87
imp 7695 87
all 7696
imp 7697 87
+ 4947 508
+ 4950 1343
= 7699 7700
+ 4955 515
+ 4959 510
= 7702 7703
imp 7704 87
imp 7701 7705
imp 7706 87
imp 7707 87
all 7708
imp 7709 87
imp 7710 87
all 7711
imp 7712 87
imp 7713 87
all 7714
imp 7715 87
imp 7716 87
all 7717
imp 7718 87
+ 7267 7180
+ 7720 5595
+ 7271 7176
+ 7722 5599
= 7721 7723
+ 7276 7169
+ 7725 7180
+ 7726 214
+ 7281 7172
+ 7728 7176
+ 7729 5612
= 7727 7730
imp 7731 87
imp 7724 7732
imp 7733 87
imp 7734 87
all 7735
imp 7736 87
imp 7737 87
all 7738
imp 7739 87
imp 7740 87
all 7741
imp 7742 87
imp 7743 87
all 7744
imp 7745 87
+ 4947 5595
+ 4950 5599
= 7747 7748
+ 4959 5612
= 4980 7750
imp 7751 87
imp 7749 7752
imp 7753 87
imp 7754 87
all 7755
imp 7756 87
imp 7757 87
all 7758
imp 7759 87
imp 7760 87
all 7761
imp 7762 87
imp 7763 87
all 7764
imp 7765 87
imp 7746 7766
imp 7719 7767
+ 5042 1343
+ 5044 1345
= 7769 7770
+ 5048 510
+ 5051 508
= 7772 7773
imp 7774 87
imp 7771 7775
imp 7776 87
imp 7777 87
all 7778
imp 7779 87
imp 7780 87
all 7781
imp 7782 87
imp 7783 87
all 7784
imp 7785 87
imp 7786 87
all 7787
imp 7788 87
+ 1364 540
+ 7790 5744
+ 1373 531
+ 7792 5747
= 7791 7793
+ 1355 512
+ 7795 540
+ 7796 214
+ 1347 522
+ 7798 531
+ 7799 210
= 7797 7800
imp 7801 87
imp 7794 7802
imp 7803 87
imp 7804 87
all 7805
imp 7806 87
imp 7807 87
all 7808
imp 7809 87
imp 7810 87
all 7811
imp 7812 87
imp 7813 87
all 7814
imp 7815 87
+ 5042 5744
+ 5044 5747
= 7817 7818
imp 7819 5075
imp 7820 87
imp 7821 87
all 7822
imp 7823 87
imp 7824 87
all 7825
imp 7826 87
imp 7827 87
all 7828
imp 7829 87
imp 7830 87
all 7831
imp 7832 87
imp 7816 7833
imp 7789 7834
all 7835
+ 5133 1345
+ 5136 1340
= 7837 7838
+ 5141 508
+ 5145 1343
= 7840 7841
imp 7842 87
imp 7839 7843
imp 7844 87
imp 7845 87
all 7846
imp 7847 87
imp 7848 87
all 7849
imp 7850 87
imp 7851 87
all 7852
imp 7853 87
imp 7854 87
all 7855
imp 7856 87
+ 1350 1372
+ 7858 7281
+ 7859 213
+ 1362 1341
+ 7861 7276
+ 7862 5899
= 7860 7863
+ 1368 1346
+ 7865 7267
+ 7866 7281
+ 7867 214
+ 1353 1360
+ 7869 7271
+ 7870 7276
+ 7871 210
= 7868 7872
imp 7873 87
imp 7864 7874
imp 7875 87
imp 7876 87
all 7877
imp 7878 87
imp 7879 87
all 7880
imp 7881 87
imp 7882 87
all 7883
imp 7884 87
imp 7885 87
all 7886
imp 7887 87
+ 5136 5899
= 5163 7889
imp 7890 5169
imp 7891 87
imp 7892 87
all 7893
imp 7894 87
imp 7895 87
all 7896
imp 7897 87
imp 7898 87
all 7899
imp 7900 87
imp 7901 87
all 7902
imp 7903 87
imp 7888 7904
imp 7857 7905
all 7906
all 7907
+ 697 1340
+ 689 1338
= 7909 7910
+ 710 1343
+ 704 1345
= 7912 7913
imp 7914 87
imp 7911 7915
imp 7916 87
imp 7917 87
all 7918
imp 7919 87
imp 7920 87
all 7921
imp 7922 87
imp 7923 87
all 7924
imp 7925 87
imp 7926 87
all 7927
imp 7928 87
imp 1531 1323
imp 7929 7930
all 7931
all 7932
all 7933
+ 7035 1338
+ 7037 2600
= 7935 7936
+ 7044 1340
= 7249 7938
imp 7939 87
imp 7937 7940
imp 7941 87
imp 7942 87
all 7943
imp 7944 87
imp 7945 87
all 7946
imp 7947 87
imp 7948 87
all 7949
imp 7950 87
imp 7951 87
all 7952
imp 7953 87
* 2600 94
+ 7955 1351
+ 694 1360
+ 7956 7957
+ 7958 213
* 2600 17
+ 1339 7960
+ 1368 687
+ 7961 7962
+ 7963 209
= 7959 7964
* 2600 5
+ 7966 1369
+ 1350 285
+ 7967 7968
+ 7969 7957
+ 7970 214
* 2600 1
+ 1359 7972
+ 298 1341
+ 7973 7974
+ 7975 7962
+ 7976 210
= 7971 7977
imp 7978 87
imp 7965 7979
imp 7980 87
imp 7981 87
all 7982
imp 7983 87
imp 7984 87
all 7985
imp 7986 87
imp 7987 87
all 7988
imp 7989 87
imp 7990 87
all 7991
imp 7992 87
imp 7993 7321
imp 7954 7994
all 7995
all 7996
all 7997
all 7998
+ 7102 2600
+ 7104 2598
= 8000 8001
imp 8002 7334
imp 8003 87
imp 8004 87
all 8005
imp 8006 87
imp 8007 87
all 8008
imp 8009 87
imp 8010 87
all 8011
imp 8012 87
imp 8013 87
all 8014
imp 8015 87
* 2598 94
+ 8017 7960
+ 8018 696
+ 8019 213
* 2598 17
+ 7955 8021
+ 8022 688
+ 8023 209
= 8020 8024
* 2598 5
+ 8026 7972
+ 8027 286
+ 8028 696
+ 8029 214
* 2598 1
+ 7966 8031
+ 8032 300
+ 8033 688
+ 8034 210
= 8030 8035
imp 8036 87
imp 8025 8037
imp 8038 87
imp 8039 87
all 8040
imp 8041 87
imp 8042 87
all 8043
imp 8044 87
imp 8045 87
all 8046
imp 8047 87
imp 8048 87
all 8049
imp 8050 87
imp 8051 7392
imp 8016 8052
all 8053
all 8054
all 8055
all 8056
all 8057
+ 7173 2595
= 7400 8059
imp 8060 7406
imp 8061 87
imp 8062 87
all 8063
imp 8064 87
imp 8065 87
all 8066
imp 8067 87
imp 8068 87
all 8069
imp 8070 87
imp 8071 87
all 8072
imp 8073 87
* 2595 94
+ 8075 692
+ 8076 696
+ 8077 213
* 2595 17
+ 683 8079
+ 8080 688
+ 8081 209
= 8078 8082
* 2595 5
+ 8084 707
+ 8085 286
+ 8086 696
+ 8087 214
* 2595 1
+ 700 8089
+ 8090 300
+ 8091 688
+ 8092 210
= 8088 8093
imp 8094 87
imp 8083 8095
imp 8096 87
imp 8097 87
all 8098
imp 8099 87
imp 8100 87
all 8101
imp 8102 87
imp 8103 87
all 8104
imp 8105 87
imp 8106 87
all 8107
imp 8108 87
imp 8109 7467
imp 8074 8110
all 8111
all 8112
all 8113
all 8114
all 8115
all 8116
spec 1332 193 7665
spec 8117 197 8118
spec 8058 194 8119
spec 7999 198 8120
spec 7934 2713 8121
spec 7908 2710 8122
spec 7836 2722 8123
spec 7768 2718 8124
mp 2021 8125 2872
mp 7698 8126 2872
mp 3842 7677 8127
intro 8128
mp 1510 2872 2872
intro 8130
intro 8131
mp 2044 2872 8132
intro 8133
dne 8134
mp 1510 8129 8135
intro 8136
mp 2042 2872 2872
intro 8138
intro 8139
mp 2044 2872 8140
intro 8141
dne 8142
mp 2042 8137 8143
intro 8144
mp 2045 2872 2872
intro 8146
intro 8147
mp 2047 2872 8148
intro 8149
dne 8150
mp 2045 8145 8151
intro 8152
mp 2021 2872 2872
intro 8154
intro 8155
mp 2047 2872 8156
intro 8157
dne 8158
mp 2021 8153 8159
intro 8160
mp 2048 2872 2872
intro 8162
intro 8163
mp 2050 2872 8164
intro 8165
dne 8166
mp 2048 8161 8167
intro 8168
mp 2000 2872 2872
intro 8170
intro 8171
mp 2050 2872 8172
intro 8173
dne 8174
mp 2000 8169 8175
intro 8176
mp 2051 8177 2872
mp 1888 2872 8178
intro 8179
gen 8180
mp 2053 2872 8181
intro 8182
dne 8183
mp 3797 2872 8184
intro 8185
gen 8186
mp 2056 2872 8187
intro 8188
dne 8189
mp 3744 2872 8190
intro 8191
gen 8192
mp 2059 2872 8193
intro 8194
dne 8195
mp 3695 2872 8196
intro 8197
gen 8198
mp 2062 3630 8199
intro 8200
dne 8201
intro 8202
intro 8203
intro 8204
intro 8205
gen 8206
gen 8207
gen 8208
gen 8209
gen 8210
gen 8211
gen 8212
gen 8213
gen 8214
gen 8215
gen 8216
gen 8217
gen 8218
gen 8219
gen 8220
gen 8221
intro 8222
intro 8223
intro 8224
intro 8225
intro 8226
mp 2865 2895 8227
intro 8228
mp 2587 2872 2872
intro 8230
intro 8231
mp 2589 2872 8232
intro 8233
dne 8234
mp 2584 2872 2872
intro 8236
intro 8237
mp 2586 8235 8238
intro 8239
dne 8240
mp 2581 2872 2872
intro 8242
intro 8243
mp 2583 8241 8244
intro 8245
dne 8246
mp 2578 2872 2872
intro 8248
intro 8249
mp 2580 8247 8250
intro 8251
dne 8252
intro 8253
mp 2821 8229 8254
intro 8255
+ 3816 3814
+ 2595 8257
+ 601 8258
+ 3822 3814
+ 2593 8260
+ 606 8261
= 8259 8262
+ 3809 3800
+ 8264 3814
+ 2600 8265
+ 616 8266
+ 3803 3800
+ 8268 3814
+ 2598 8269
+ 625 8270
= 8267 8271
imp 8272 87
imp 8263 8273
imp 8274 87
imp 8275 87
all 8276
imp 8277 87
imp 8278 87
all 8279
imp 8280 87
imp 8281 87
all 8282
imp 8283 87
imp 8284 87
all 8285
imp 8286 87
+ 5603 5602
+ 2593 8288
+ 3919 8289
+ 5609 5602
+ 3351 8291
+ 3923 8292
= 8290 8293
+ 5597 5592
+ 8295 5602
+ 2598 8296
+ 3929 8297
+ 5593 5592
+ 8299 5602
+ 2595 8300
+ 3934 8301
= 8298 8302
imp 8303 87
imp 8294 8304
imp 8305 87
imp 8306 87
all 8307
imp 8308 87
imp 8309 87
all 8310
imp 8311 87
imp 8312 87
all 8313
imp 8314 87
imp 8315 87
all 8316
imp 8317 87
imp 8318 5681
imp 5590 8319
+ 5750 3800
+ 3351 8321
+ 4030 8322
+ 5756 3800
+ 3449 8324
+ 4032 8325
= 8323 8326
+ 3816 5742
+ 8328 3800
+ 2595 8329
+ 4036 8330
+ 3822 5742
+ 8332 3800
+ 2593 8333
+ 4039 8334
= 8331 8335
imp 8336 87
imp 8327 8337
imp 8338 87
imp 8339 87
all 8340
imp 8341 87
imp 8342 87
all 8343
imp 8344 87
imp 8345 87
all 8346
imp 8347 87
imp 8348 87
all 8349
imp 8350 87
imp 8351 5828
imp 5740 8352
all 8353
+ 5902 5592
+ 3449 8355
+ 4141 8356
+ 5908 5592
+ 3543 8358
+ 4144 8359
= 8357 8360
+ 5603 5894
+ 8362 5592
+ 2593 8363
+ 4149 8364
+ 5609 5894
+ 8366 5592
+ 3351 8367
+ 4153 8368
= 8365 8369
imp 8370 87
imp 8361 8371
imp 8372 87
imp 8373 87
all 8374
imp 8375 87
imp 8376 87
all 8377
imp 8378 87
imp 8379 87
all 8380
imp 8381 87
imp 8382 87
all 8383
imp 8384 87
imp 8385 5980
imp 5892 8386
all 8387
all 8388
+ 6060 5742
+ 3543 8390
+ 601 8391
+ 6066 5742
+ 4545 8393
+ 606 8394
= 8392 8395
+ 5750 6052
+ 8397 5742
+ 3351 8398
+ 616 8399
+ 5756 6052
+ 8401 5742
+ 3449 8402
+ 625 8403
= 8400 8404
imp 8405 87
imp 8396 8406
imp 8407 87
imp 8408 87
all 8409
imp 8410 87
imp 8411 87
all 8412
imp 8413 87
imp 8414 87
all 8415
imp 8416 87
imp 8417 87
all 8418
imp 8419 87
imp 8420 6118
imp 6050 8421
all 8422
all 8423
all 8424
+ 6206 6205
+ 4545 8426
+ 601 8427
+ 6212 6205
+ 4639 8429
+ 606 8430
= 8428 8431
+ 6200 6195
+ 8433 6205
+ 3449 8434
+ 616 8435
+ 6196 6195
+ 8437 6205
+ 3543 8438
+ 625 8439
= 8436 8440
imp 8441 87
imp 8432 8442
imp 8443 87
imp 8444 87
all 8445
imp 8446 87
imp 8447 87
all 8448
imp 8449 87
imp 8450 87
all 8451
imp 8452 87
imp 8453 87
all 8454
imp 8455 87
imp 8456 6264
imp 6193 8457
all 8458
all 8459
all 8460
all 8461
+ 6346 2414
+ 4639 8463
+ 601 8464
+ 6352 2414
+ 4738 8466
+ 606 8467
= 8465 8468
+ 2426 6338
+ 8470 2414
+ 3543 8471
+ 616 8472
+ 2433 6338
+ 8474 2414
+ 4545 8475
+ 625 8476
= 8473 8477
imp 8478 87
imp 8469 8479
imp 8480 87
imp 8481 87
all 8482
imp 8483 87
imp 8484 87
all 8485
imp 8486 87
imp 8487 87
all 8488
imp 8489 87
imp 8490 87
all 8491
imp 8492 87
imp 8493 6404
imp 6336 8494
all 8495
all 8496
all 8497
all 8498
all 8499
+ 6487 2414
+ 4738 8501
+ 601 8502
+ 6493 2414
+ 4834 8504
+ 606 8505
= 8503 8506
+ 2426 6479
+ 8508 2414
+ 4545 8509
+ 616 8510
+ 2433 6479
+ 8512 2414
+ 4639 8513
+ 625 8514
= 8511 8515
imp 8516 87
imp 8507 8517
imp 8518 87
imp 8519 87
all 8520
imp 8521 87
imp 8522 87
all 8523
imp 8524 87
imp 8525 87
all 8526
imp 8527 87
imp 8528 87
all 8529
imp 8530 87
imp 8531 6545
imp 6477 8532
all 8533
all 8534
all 8535
all 8536
all 8537
all 8538
+ 4834 2415
+ 601 8540
+ 5985 2421
+ 606 8542
= 8541 8543
+ 4639 2429
+ 616 8545
+ 4738 2435
+ 625 8547
= 8546 8548
imp 8549 87
imp 8544 8550
imp 8551 87
imp 8552 87
all 8553
imp 8554 87
imp 8555 87
all 8556
imp 8557 87
imp 8558 87
all 8559
imp 8560 87
imp 8561 87
all 8562
imp 8563 87
imp 8564 6656
imp 6605 8565
all 8566
all 8567
all 8568
all 8569
all 8570
all 8571
all 8572
+ 5985 2415
+ 601 8574
+ 6124 2421
+ 606 8576
= 8575 8577
+ 4834 2435
+ 625 8579
= 2431 8580
imp 8581 87
imp 8578 8582
imp 8583 87
imp 8584 87
all 8585
imp 8586 87
imp 8587 87
all 8588
imp 8589 87
imp 8590 87
all 8591
imp 8592 87
imp 8593 87
all 8594
imp 8595 87
imp 8596 6768
imp 6721 8597
all 8598
all 8599
all 8600
all 8601
all 8602
all 8603
all 8604
all 8605
+ 6124 2415
+ 601 8607
+ 6271 2421
+ 606 8609
= 8608 8610
imp 8611 2439
imp 8612 87
imp 8613 87
all 8614
imp 8615 87
imp 8616 87
all 8617
imp 8618 87
imp 8619 87
all 8620
imp 8621 87
imp 8622 87
all 8623
imp 8624 87
imp 8625 6869
imp 6830 8626
all 8627
all 8628
all 8629
all 8630
all 8631
all 8632
all 8633
all 8634
all 8635
+ 6412 2421
+ 606 8637
= 2417 8638
imp 8639 2439
imp 8640 87
imp 8641 87
all 8642
imp 8643 87
imp 8644 87
all 8645
imp 8646 87
imp 8647 87
all 8648
imp 8649 87
imp 8650 87
all 8651
imp 8652 87
imp 8653 6967
imp 6932 8654
all 8655
all 8656
all 8657
all 8658
all 8659
all 8660
all 8661
all 8662
all 8663
all 8664
spec 2563 1338 2877
spec 8665 1340 8666
spec 8636 1345 8667
spec 8606 1343 8668
spec 8573 508 8669
spec 8539 510 8670
spec 8500 515 8671
spec 8462 513 8672
spec 8425 94 8673
spec 8389 17 8674
spec 8354 5 8675
spec 8320 1 8676
mp 5529 8677 2872
mp 8287 8678 2872
mp 3873 8679 2872
mp 2503 5478 8680
intro 8681
mp 3873 8682 7675
intro 8683
+ 518 8258
+ 526 8261
= 8685 8686
+ 536 8266
+ 545 8270
= 8688 8689
imp 8690 87
imp 8687 8691
imp 8692 87
imp 8693 87
all 8694
imp 8695 87
imp 8696 87
all 8697
imp 8698 87
imp 8699 87
all 8700
imp 8701 87
imp 8702 87
all 8703
imp 8704 87
+ 7720 8289
+ 7722 8292
= 8706 8707
+ 7729 8301
= 7727 8709
imp 8710 87
imp 8708 8711
imp 8712 87
imp 8713 87
all 8714
imp 8715 87
imp 8716 87
all 8717
imp 8718 87
imp 8719 87
all 8720
imp 8721 87
imp 8722 87
all 8723
imp 8724 87
+ 4947 8289
+ 4950 8292
= 8726 8727
+ 4959 8301
= 4980 8729
imp 8730 87
imp 8728 8731
imp 8732 87
imp 8733 87
all 8734
imp 8735 87
imp 8736 87
all 8737
imp 8738 87
imp 8739 87
all 8740
imp 8741 87
imp 8742 87
all 8743
imp 8744 87
imp 8725 8745
imp 7719 8746
+ 7790 8322
+ 7792 8325
= 8748 8749
imp 8750 7802
imp 8751 87
imp 8752 87
all 8753
imp 8754 87
imp 8755 87
all 8756
imp 8757 87
imp 8758 87
all 8759
imp 8760 87
imp 8761 87
all 8762
imp 8763 87
+ 5042 8322
+ 5044 8325
= 8765 8766
imp 8767 5075
imp 8768 87
imp 8769 87
all 8770
imp 8771 87
imp 8772 87
all 8773
imp 8774 87
imp 8775 87
all 8776
imp 8777 87
imp 8778 87
all 8779
imp 8780 87
imp 8764 8781
imp 7789 8782
all 8783
+ 7862 8359
= 7860 8785
imp 8786 7874
imp 8787 87
imp 8788 87
all 8789
imp 8790 87
imp 8791 87
all 8792
imp 8793 87
imp 8794 87
all 8795
imp 8796 87
imp 8797 87
all 8798
imp 8799 87
+ 5136 8359
= 5163 8801
imp 8802 5169
imp 8803 87
imp 8804 87
all 8805
imp 8806 87
imp 8807 87
all 8808
imp 8809 87
imp 8810 87
all 8811
imp 8812 87
imp 8813 87
all 8814
imp 8815 87
imp 8800 8816
imp 7857 8817
all 8818
all 8819
spec 7934 2677 8121
spec 8820 2671 8821
spec 8784 2691 8822
spec 8747 2685 8823
mp 2021 8824 2872
mp 8705 8825 2872
mp 8287 8684 8826
intro 8827
mp 1510 8828 8135
intro 8829
mp 2042 8830 8143
intro 8831
mp 2045 8832 8151
intro 8833
mp 2021 8834 8159
intro 8835
mp 2048 8836 8167
intro 8837
mp 2000 8838 8175
intro 8839
mp 2051 8840 2872
mp 1888 2872 8841
intro 8842
gen 8843
mp 2053 2872 8844
intro 8845
dne 8846
mp 3797 2872 8847
intro 8848
gen 8849
mp 2056 2872 8850
intro 8851
dne 8852
mp 3744 2872 8853
intro 8854
gen 8855
mp 2059 2872 8856
intro 8857
dne 8858
mp 3695 2872 8859
intro 8860
gen 8861
mp 2062 3630 8862
intro 8863
dne 8864
intro 8865
intro 8866
intro 8867
intro 8868
gen 8869
gen 8870
gen 8871
gen 8872
gen 8873
gen 8874
gen 8875
gen 8876
gen 8877
gen 8878
gen 8879
gen 8880
gen 8881
gen 8882
gen 8883
gen 8884
intro 8885
intro 8886
intro 8887
intro 8888
intro 8889
mp 2820 8256 8890
intro 8891
mp 2564 2872 2872
intro 8893
intro 8894
mp 2580 8247 8895
intro 8896
dne 8897
intro 8898
mp 2765 8892 8899
intro 8900
imp 5629 5680
imp 8318 8902
imp 5590 8903
imp 5776 5827
imp 8351 8905
imp 5740 8906
all 8907
imp 5928 5979
imp 8385 8909
imp 5892 8910
all 8911
all 8912
imp 6086 2503
imp 8420 8914
imp 6050 8915
all 8916
all 8917
all 8918
imp 6232 2503
imp 8456 8920
imp 6193 8921
all 8922
all 8923
all 8924
all 8925
imp 6372 2503
imp 8493 8927
imp 6336 8928
all 8929
all 8930
all 8931
all 8932
all 8933
imp 6513 2503
imp 8531 8935
imp 6477 8936
all 8937
all 8938
all 8939
all 8940
all 8941
all 8942
imp 6630 2503
imp 8564 8944
imp 6605 8945
all 8946
all 8947
all 8948
all 8949
all 8950
all 8951
all 8952
imp 6744 2503
imp 8596 8954
imp 6721 8955
all 8956
all 8957
all 8958
all 8959
all 8960
all 8961
all 8962
all 8963
imp 6849 2503
imp 8625 8965
imp 6830 8966
all 8967
all 8968
all 8969
all 8970
all 8971
all 8972
all 8973
all 8974
all 8975
imp 6949 2503
imp 8653 8977
imp 6932 8978
all 8979
all 8980
all 8981
all 8982
all 8983
all 8984
all 8985
all 8986
all 8987
all 8988
spec 2517 1338 2877
spec 8989 1340 8990
spec 8976 1345 8991
spec 8964 1343 8992
spec 8953 508 8993
spec 8943 510 8994
spec 8934 515 8995
spec 8926 513 8996
spec 8919 94 8997
spec 8913 17 8998
spec 8908 5 8999
spec 8904 1 9000
mp 5529 9001 2872
mp 8287 9002 2872
mp 3842 9003 2872
mp 2503 5478 9004
intro 9005
+ 697 3805
+ 689 3811
= 9007 9008
+ 710 3819
+ 704 3825
= 9010 9011
imp 9012 87
imp 9009 9013
imp 9014 87
imp 9015 87
all 9016
imp 9017 87
imp 9018 87
all 9019
imp 9020 87
imp 9021 87
all 9022
imp 9023 87
imp 9024 87
all 9025
imp 9026 87
+ 7035 5595
+ 7037 5599
= 9028 9029
+ 7044 5612
= 7042 9031
imp 9032 87
imp 9030 9033
imp 9034 87
imp 9035 87
all 9036
imp 9037 87
imp 9038 87
all 9039
imp 9040 87
imp 9041 87
all 9042
imp 9043 87
imp 9044 87
all 9045
imp 9046 87
imp 9047 7766
imp 7034 9048
+ 7102 5744
+ 7104 5747
= 9050 9051
imp 9052 7114
imp 9053 87
imp 9054 87
all 9055
imp 9056 87
imp 9057 87
all 9058
imp 9059 87
imp 9060 87
all 9061
imp 9062 87
imp 9063 87
all 9064
imp 9065 87
imp 9066 7833
imp 7101 9067
all 9068
+ 7173 5899
= 7171 9070
imp 9071 7185
imp 9072 87
imp 9073 87
all 9074
imp 9075 87
imp 9076 87
all 9077
imp 9078 87
imp 9079 87
all 9080
imp 9081 87
imp 9082 87
all 9083
imp 9084 87
imp 9085 7904
imp 7168 9086
all 9087
all 9088
spec 7245 2713 7669
spec 9089 2710 9090
spec 9069 2722 9091
spec 9049 2718 9092
mp 2042 9093 2872
mp 9027 9094 2872
mp 3842 9006 9095
intro 9096
mp 8287 9097 8826
intro 9098
mp 1510 9099 8135
intro 9100
mp 2042 9101 8143
intro 9102
mp 2045 9103 8151
intro 9104
mp 2021 9105 8159
intro 9106
mp 2048 9107 8167
intro 9108
mp 2000 9109 8175
intro 9110
mp 2051 9111 2872
mp 1888 2872 9112
intro 9113
gen 9114
mp 2053 2872 9115
intro 9116
dne 9117
mp 3797 2872 9118
intro 9119
gen 9120
mp 2056 2872 9121
intro 9122
dne 9123
mp 3744 2872 9124
intro 9125
gen 9126
mp 2059 2872 9127
intro 9128
dne 9129
mp 3695 2872 9130
intro 9131
gen 9132
mp 2062 3630 9133
intro 9134
dne 9135
intro 9136
intro 9137
intro 9138
intro 9139
gen 9140
gen 9141
gen 9142
gen 9143
gen 9144
gen 9145
gen 9146
gen 9147
gen 9148
gen 9149
gen 9150
gen 9151
gen 9152
gen 9153
gen 9154
gen 9155
intro 9156
intro 9157
intro 9158
intro 9159
intro 9160
mp 2764 8901 9161
intro 9162
mp 2199 2872 2872
intro 9164
intro 9165
mp 2201 2872 9166
intro 9167
dne 9168
mp 2085 2872 2872
intro 9170
intro 9171
mp 2198 9169 9172
intro 9173
dne 9174
intro 9175
mp 2592 9163 9176
intro 9177
mp 2518 2872 2872
intro 9179
intro 9180
mp 2583 8241 9181
intro 9182
dne 9183
intro 9184
mp 2591 9178 9185
intro 9186
mp 2071 2872 2872
intro 9188
intro 9189
mp 2201 2872 9190
intro 9191
dne 9192
intro 9193
mp 2203 9187 9194
intro 9195
+ 7035 0
+ 7037 51
= 9197 9198
+ 7041 0
+ 7044 0
= 9200 9201
imp 9202 87
imp 9199 9203
imp 9204 87
imp 9205 87
all 9206
imp 9207 87
imp 9208 87
all 9209
imp 9210 87
imp 9211 87
all 9212
imp 9213 87
imp 9214 87
all 9215
imp 9216 87
+ 7102 0
+ 7104 51
= 9218 9219
+ 7108 0
+ 7111 0
= 9221 9222
imp 9223 87
imp 9220 9224
imp 9225 87
imp 9226 87
all 9227
imp 9228 87
imp 9229 87
all 9230
imp 9231 87
imp 9232 87
all 9233
imp 9234 87
imp 9235 87
all 9236
imp 9237 87
+ 7170 0
+ 7173 51
= 9239 9240
+ 7178 0
+ 7182 0
= 9242 9243
imp 9244 87
imp 9241 9245
imp 9246 87
imp 9247 87
all 9248
imp 9249 87
imp 9250 87
all 9251
imp 9252 87
imp 9253 87
all 9254
imp 9255 87
imp 9256 87
all 9257
imp 9258 87
+ 518 0
+ 526 51
= 9260 9261
+ 536 0
+ 545 0
= 9263 9264
imp 9265 87
imp 9262 9266
imp 9267 87
imp 9268 87
all 9269
imp 9270 87
imp 9271 87
all 9272
imp 9273 87
imp 9274 87
all 9275
imp 9276 87
imp 9277 87
all 9278
imp 9279 87
+ 357 510
+ 364 508
= 9281 9282
+ 368 513
+ 371 515
= 9284 9285
imp 9286 87
imp 9283 9287
imp 9288 87
imp 9289 87
all 9290
imp 9291 87
imp 9292 87
all 9293
imp 9294 87
imp 9295 87
all 9296
imp 9297 87
imp 9298 87
all 9299
imp 9300 87
imp 9301 87
imp 9302 431
+ 7720 0
+ 7722 51
= 9304 9305
+ 7726 0
+ 7729 0
= 9307 9308
imp 9309 87
imp 9306 9310
imp 9311 87
imp 9312 87
all 9313
imp 9314 87
imp 9315 87
all 9316
imp 9317 87
imp 9318 87
all 9319
imp 9320 87
imp 9321 87
all 9322
imp 9323 87
+ 7790 0
+ 7792 51
= 9325 9326
+ 7796 0
+ 7799 0
= 9328 9329
imp 9330 87
imp 9327 9331
imp 9332 87
imp 9333 87
all 9334
imp 9335 87
imp 9336 87
all 9337
imp 9338 87
imp 9339 87
all 9340
imp 9341 87
imp 9342 87
all 9343
imp 9344 87
+ 7859 0
+ 7862 51
= 9346 9347
+ 7867 0
+ 7871 0
= 9349 9350
imp 9351 87
imp 9348 9352
imp 9353 87
imp 9354 87
all 9355
imp 9356 87
imp 9357 87
all 9358
imp 9359 87
imp 9360 87
all 9361
imp 9362 87
imp 9363 87
all 9364
imp 9365 87
+ 1348 0
+ 1356 51
= 9367 9368
+ 1366 0
+ 1375 0
= 9370 9371
imp 9372 87
imp 9369 9373
imp 9374 87
imp 9375 87
all 9376
imp 9377 87
imp 9378 87
all 9379
imp 9380 87
imp 9381 87
all 9382
imp 9383 87
imp 9384 87
all 9385
imp 9386 87
* 1340 213
+ 9388 1372
+ 9389 7281
+ 9390 0
* 1345 213
+ 9392 1341
+ 9393 7276
+ 9394 51
= 9391 9395
* 1343 213
+ 9397 521
+ 7865 9398
+ 9399 7281
+ 9400 0
+ 1164 1363
+ 7869 9402
+ 9403 7276
+ 9404 0
= 9401 9405
imp 9406 87
imp 9396 9407
imp 9408 87
imp 9409 87
all 9410
imp 9411 87
imp 9412 87
all 9413
imp 9414 87
imp 9415 87
all 9416
imp 9417 87
spec 9385 94 2872
* 1345 210
* 1343 214
+ 9420 9421
+ 9422 540
+ 9423 0
* 1343 210
* 1345 214
+ 9425 9426
+ 9427 531
+ 9428 51
= 9424 9429
+ 1355 1174
+ 9431 540
+ 9432 0
+ 1347 1183
+ 9434 531
+ 9435 0
= 9433 9436
imp 9437 87
imp 9430 9438
imp 9439 87
imp 9440 87
all 9441
imp 9442 87
imp 9443 87
all 9444
imp 9445 87
spec 9416 17 2872
+ 9421 509
+ 542 530
+ 9448 9449
+ 9450 0
+ 1182 1371
+ 511 516
+ 9452 9453
+ 9454 51
= 9451 9455
+ 1363 539
+ 1173 532
+ 9457 9458
+ 9459 9449
+ 9460 0
+ 521 1354
+ 1159 520
+ 9462 9463
+ 9464 9453
+ 9465 0
= 9461 9466
imp 9467 87
imp 9456 9468
imp 9469 87
imp 9470 87
all 9471
imp 9472 87
spec 9444 5 2872
spec 9471 1 2872
* 0 518
* 51 526
+ 9476 9477
* 0 536
* 51 545
+ 9479 9480
+ 9478 9481
* 51 51
* 0 0
+ 9483 9484
* 51 0
+ 9486 9484
+ 9485 9487
+ 9482 9488
* 51 518
* 0 526
+ 9490 9491
* 51 536
* 0 545
+ 9493 9494
+ 9492 9495
* 0 51
+ 9497 9486
+ 9484 9486
+ 9498 9499
+ 9496 9500
= 9489 9501
+ 9481 9492
+ 9503 9481
+ 9487 9498
+ 9505 9487
+ 9504 9506
+ 9495 9478
+ 9508 9495
+ 9499 9485
+ 9510 9499
+ 9509 9511
= 9507 9512
imp 9513 87
imp 9502 9514
imp 9515 87
+ 542 538
+ 9448 9517
* 0 9518
+ 511 523
+ 9452 9520
* 51 9521
+ 9519 9522
+ 1363 529
+ 9524 9458
+ 9525 9517
* 0 9526
+ 521 1344
+ 9528 9463
+ 9529 9520
* 51 9530
+ 9527 9531
+ 9523 9532
+ 9486 48
+ 9485 9534
+ 9533 9535
* 51 9518
* 0 9521
+ 9537 9538
* 51 9526
* 0 9530
+ 9540 9541
+ 9539 9542
+ 9484 355
+ 9498 9544
+ 9543 9545
= 9536 9546
+ 9532 9539
+ 9548 9532
+ 9534 9498
+ 9550 9534
+ 9549 9551
+ 9542 9523
+ 9553 9542
+ 9544 9485
+ 9555 9544
+ 9554 9556
= 9552 9557
imp 9558 87
imp 9547 9559
imp 9560 87
+ 9518 0
+ 9521 51
= 9562 9563
+ 9526 1
+ 9530 0
= 9565 9566
imp 9567 87
imp 9564 9568
imp 9569 87
imp 9561 9570
imp 843 9571
+ 9422 522
* 0 9573
+ 9427 512
* 51 9575
+ 9574 9576
+ 1364 1174
+ 9578 522
* 0 9579
+ 1373 1183
+ 9581 512
* 51 9582
+ 9580 9583
+ 9577 9584
+ 9485 363
+ 9585 9586
* 51 9573
* 0 9575
+ 9588 9589
* 51 9579
* 0 9582
+ 9591 9592
+ 9590 9593
+ 9498 356
+ 9594 9595
= 9587 9596
+ 9584 9590
+ 9598 9584
+ 363 9498
+ 9600 363
+ 9599 9601
+ 9593 9577
+ 9603 9593
+ 356 9485
+ 9605 356
+ 9604 9606
= 9602 9607
imp 9608 87
imp 9597 9609
imp 9610 87
+ 9573 0
+ 9575 51
= 9612 9613
+ 9579 1
+ 9582 5
= 9615 9616
imp 9617 87
imp 9614 9618
imp 9619 87
imp 9611 9620
imp 843 9621
all 9622
+ 9388 9420
+ 9624 9452
* 0 9625
* 1340 210
+ 9392 9627
+ 9628 9448
* 51 9629
+ 9626 9630
* 1340 214
+ 9632 1362
+ 9397 1172
+ 9633 9634
+ 9635 9452
* 0 9636
+ 9426 1350
+ 1164 9425
+ 9638 9639
+ 9640 9448
* 51 9641
+ 9637 9642
+ 9631 9643
+ 9483 360
+ 9645 363
+ 9644 9646
* 51 9625
* 0 9629
+ 9648 9649
* 51 9636
* 0 9641
+ 9651 9652
+ 9650 9653
+ 9497 352
+ 9655 356
+ 9654 9656
= 9647 9657
+ 9643 9650
+ 9659 9643
+ 363 9655
+ 9661 363
+ 9660 9662
+ 9653 9631
+ 9664 9653
+ 356 9645
+ 9666 356
+ 9665 9667
= 9663 9668
imp 9669 87
imp 9658 9670
imp 9671 87
+ 9625 17
+ 9629 51
= 9673 9674
+ 9636 1
+ 9641 5
= 9676 9677
imp 9678 87
imp 9675 9679
imp 9680 87
imp 9672 9681
imp 843 9682
all 9683
all 9684
* 1338 209
+ 9686 9388
+ 9687 9427
* 0 9688
* 1340 209
* 1338 213
+ 9690 9691
+ 9692 9422
* 51 9693
+ 9689 9694
* 1338 210
+ 9696 9632
* 1345 209
+ 9698 9397
+ 9697 9699
+ 9700 9427
* 0 9701
* 1338 214
+ 9627 9703
* 1343 209
+ 9705 9392
+ 9704 9706
+ 9707 9422
* 51 9708
+ 9702 9709
+ 9695 9710
+ 9711 364
* 51 9688
* 0 9693
+ 9713 9714
* 51 9701
* 0 9708
+ 9716 9717
+ 9715 9718
+ 9719 357
= 9712 9720
+ 9710 9715
+ 9722 9710
+ 9723 371
+ 9718 9695
+ 9725 9718
+ 9726 368
= 9724 9727
imp 9728 87
imp 9721 9729
imp 9730 87
+ 9688 17
+ 9693 94
= 9732 9733
+ 9701 1
+ 9708 5
= 9735 9736
imp 9737 87
imp 9734 9738
imp 9739 87
imp 9731 9740
imp 843 9741
all 9742
all 9743
all 9744
* 2600 198
+ 9746 9686
+ 9747 9628
* 0 9748
* 1338 198
* 2600 209
+ 9750 9751
+ 9752 9624
* 51 9753
+ 9749 9754
* 2600 213
+ 9756 9696
* 1340 198
+ 9758 9698
+ 9757 9759
+ 9760 9628
* 0 9761
* 51 214
+ 9762 9763
+ 9755 9764
+ 9765 364
* 51 9748
* 0 9753
+ 9767 9768
* 51 9761
* 0 214
+ 9770 9771
+ 9769 9772
+ 9773 357
= 9766 9774
+ 9764 9769
+ 9776 9764
+ 9777 371
+ 9772 9755
+ 9779 9772
+ 9780 368
= 9778 9781
imp 9782 87
imp 9775 9783
imp 9784 87
+ 9748 17
+ 9753 94
= 9786 9787
+ 9761 1
= 9789 460
imp 9790 87
imp 9788 9791
imp 9792 87
imp 9785 9793
imp 843 9794
all 9795
all 9796
all 9797
all 9798
* 2598 194
+ 9800 9746
+ 9801 9692
* 0 9802
* 2600 194
* 2598 198
+ 9804 9805
+ 9806 9687
* 51 9807
+ 9803 9808
* 0 210
+ 9810 9763
+ 9809 9811
+ 9812 364
* 51 9802
* 0 9807
+ 9814 9815
* 51 210
+ 9817 9771
+ 9816 9818
+ 9819 357
= 9813 9820
+ 9811 9816
+ 9822 9811
+ 9823 371
+ 9818 9809
+ 9825 9818
+ 9826 368
= 9824 9827
imp 9828 87
imp 9821 9829
imp 9830 87
+ 9802 17
+ 9807 94
= 9832 9833
imp 9834 482
imp 9835 87
imp 9831 9836
imp 843 9837
all 9838
all 9839
all 9840
all 9841
all 9842
* 2595 197
+ 9844 9800
+ 9845 9752
* 0 9846
* 51 213
+ 9847 9848
+ 9849 9811
+ 9850 364
* 51 9846
* 0 213
+ 9852 9853
+ 9854 9818
+ 9855 357
= 9851 9856
+ 9811 9854
+ 9858 9811
+ 9859 371
+ 9818 9849
+ 9861 9818
+ 9862 368
= 9860 9863
imp 9864 87
imp 9857 9865
imp 9866 87
+ 9846 17
= 9868 480
imp 9869 482
imp 9870 87
imp 9867 9871
imp 843 9872
all 9873
all 9874
all 9875
all 9876
all 9877
all 9878
* 0 209
+ 9880 9848
+ 9881 9811
+ 9882 364
* 51 209
+ 9884 9853
+ 9885 9818
+ 9886 357
= 9883 9887
+ 9811 9885
+ 9889 9811
+ 9890 371
+ 9818 9881
+ 9892 9818
+ 9893 368
= 9891 9894
imp 9895 87
imp 9888 9896
imp 9897 87
imp 9898 484
imp 843 9899
all 9900
all 9901
all 9902
all 9903
all 9904
all 9905
all 9906
= 837 677
imp 9908 87
imp 838 9909
imp 9910 87
imp 9911 87
+ 228 9763
+ 9881 9913
+ 362 687
+ 361 9915
+ 9914 9916
+ 9817 246
+ 9885 9918
+ 694 355
+ 353 9920
+ 9919 9921
= 9917 9922
+ 9884 236
+ 9811 9924
+ 9925 9913
+ 298 352
+ 363 9927
+ 9928 9915
+ 9926 9929
+ 252 9848
+ 9818 9931
+ 9932 9918
+ 359 285
+ 356 9934
+ 9935 9920
+ 9933 9936
= 9930 9937
imp 9938 87
imp 9923 9939
imp 9940 87
imp 9941 484
imp 9912 9942
all 9943
all 9944
all 9945
all 9946
all 9947
all 9948
all 9949
all 9950
imp 838 679
imp 9952 87
imp 9953 87
+ 9881 230
+ 361 688
+ 9955 9956
+ 9885 247
+ 353 696
+ 9958 9959
= 9957 9960
+ 9811 237
+ 9962 230
+ 363 300
+ 9964 688
+ 9963 9965
+ 9818 254
+ 9967 247
+ 356 286
+ 9969 696
+ 9968 9970
= 9966 9971
imp 9972 87
imp 9961 9973
imp 9974 87
imp 9975 484
imp 9954 9976
all 9977
all 9978
all 9979
all 9980
all 9981
all 9982
all 9983
all 9984
all 9985
= 836 674
imp 9987 679
imp 9988 87
imp 9989 87
+ 9880 226
+ 9991 230
+ 683 360
+ 9993 688
+ 9992 9994
+ 242 9853
+ 9996 247
+ 351 692
+ 9998 696
+ 9997 9999
= 9995 10000
+ 9810 233
+ 10002 237
+ 10003 230
+ 700 48
+ 10005 300
+ 10006 688
+ 10004 10007
+ 249 9771
+ 10009 254
+ 10010 247
+ 354 707
+ 10012 286
+ 10013 696
+ 10011 10014
= 10008 10015
imp 10016 87
imp 10001 10017
imp 10018 87
imp 10019 484
imp 9990 10020
all 10021
all 10022
all 10023
all 10024
all 10025
all 10026
all 10027
all 10028
all 10029
all 10030
spec 728 0 2873
spec 10031 51 10032
spec 9986 51 10033
spec 9951 0 10034
spec 9907 518 10035
spec 9879 526 10036
spec 9843 536 10037
spec 9799 545 10038
spec 9745 51 10039
spec 9685 0 10040
spec 9623 0 10041
spec 9572 0 10042
mp 843 10043 2872
+ 2666 2681
* 10045 94
+ 2675 2688
* 10047 17
+ 10046 10048
+ 2688 2666
+ 10050 2688
* 10051 5
+ 2681 2675
+ 10053 2681
* 10054 1
+ 10052 10055
+ 10049 10056
+ 10057 9488
* 10047 94
* 10045 17
+ 10059 10060
* 10054 5
* 10051 1
+ 10062 10063
+ 10061 10064
+ 10065 9500
= 10058 10066
* 10045 5
* 10047 1
+ 10068 10069
* 10054 94
* 10051 17
+ 10071 10072
+ 10070 10073
+ 10074 10056
+ 10075 9506
* 10047 5
* 10045 1
+ 10077 10078
* 10051 94
* 10054 17
+ 10080 10081
+ 10079 10082
+ 10083 10064
+ 10084 9511
= 10076 10085
imp 10086 87
imp 10067 10087
imp 10088 87
+ 9482 10065
+ 9496 10057
= 10090 10091
+ 9504 10084
+ 9509 10075
= 10093 10094
imp 10095 87
imp 10092 10096
imp 10097 87
+ 3808 2664
+ 2665 2667
+ 10099 10100
* 10101 214
+ 3802 2673
+ 2674 2687
+ 10103 10104
* 10105 94
+ 10102 10106
+ 10104 10099
+ 10108 10104
* 10109 17
+ 10100 10103
+ 10111 10100
* 10112 5
+ 10110 10113
+ 10107 10114
+ 9533 10115
* 10105 214
* 10101 94
+ 10117 10118
* 10112 17
* 10109 5
+ 10120 10121
+ 10119 10122
+ 9543 10123
= 10116 10124
* 10101 17
* 10105 5
+ 10126 10127
* 10112 214
* 10109 94
+ 10129 10130
+ 10128 10131
+ 10132 10114
+ 9549 10133
* 10105 17
* 10101 5
+ 10135 10136
* 10109 214
* 10112 94
+ 10138 10139
+ 10137 10140
+ 10141 10122
+ 9554 10142
= 10134 10143
imp 10144 87
imp 10125 10145
imp 10146 87
+ 10123 9488
+ 10115 9500
= 10148 10149
+ 10142 1
+ 10133 9511
= 10151 10152
imp 10153 87
imp 10150 10154
imp 10155 87
+ 9533 9488
+ 9543 9500
= 10157 10158
+ 9549 1
+ 9554 9511
= 10160 10161
imp 10162 87
imp 10159 10163
imp 10164 87
imp 10156 10165
imp 10147 10166
+ 3803 2675
* 10168 210
+ 3809 2666
* 10170 214
+ 10169 10171
+ 2666 3803
+ 10173 2666
* 10174 94
+ 2675 3809
+ 10176 2675
* 10177 17
+ 10175 10178
+ 10172 10179
+ 9585 10180
* 10170 210
* 10168 214
+ 10182 10183
* 10177 94
* 10174 17
+ 10185 10186
+ 10184 10187
+ 9594 10188
= 10181 10189
* 10168 94
* 10170 17
+ 10191 10192
* 10177 210
* 10174 214
+ 10194 10195
+ 10193 10196
+ 10197 10179
+ 9599 10198
* 10170 94
* 10168 17
+ 10200 10201
* 10174 210
* 10177 214
+ 10203 10204
+ 10202 10205
+ 10206 10187
+ 9604 10207
= 10199 10208
imp 10209 87
imp 10190 10210
imp 10211 87
+ 10188 9488
+ 10180 9500
= 10213 10214
+ 10207 1
+ 10198 5
= 10216 10217
imp 10218 87
imp 10215 10219
imp 10220 87
+ 9585 9488
+ 9594 9500
= 10222 10223
+ 9599 1
+ 9604 5
= 10225 10226
imp 10227 87
imp 10224 10228
imp 10229 87
imp 10221 10230
imp 10212 10231
all 10232
+ 5593 10099
* 10234 213
+ 5597 10103
* 10236 210
+ 10235 10237
+ 10103 5593
+ 10239 10103
* 10240 214
+ 10099 5597
+ 10242 10099
* 10243 94
+ 10241 10244
+ 10238 10245
+ 9644 10246
* 10236 213
* 10234 210
+ 10248 10249
* 10243 214
* 10240 94
+ 10251 10252
+ 10250 10253
+ 9654 10254
= 10247 10255
* 10234 214
* 10236 94
+ 10257 10258
* 10243 213
* 10240 210
+ 10260 10261
+ 10259 10262
+ 10263 10245
+ 9660 10264
* 10236 214
* 10234 94
+ 10266 10267
* 10240 213
* 10243 210
+ 10269 10270
+ 10268 10271
+ 10272 10253
+ 9665 10273
= 10265 10274
imp 10275 87
imp 10256 10276
imp 10277 87
+ 10254 17
+ 10246 9500
= 10279 10280
+ 10273 1
+ 10264 5
= 10282 10283
imp 10284 87
imp 10281 10285
imp 10286 87
+ 9644 17
+ 9654 9500
= 10288 10289
+ 9660 1
+ 9665 5
= 10291 10292
imp 10293 87
imp 10290 10294
imp 10295 87
imp 10287 10296
imp 10278 10297
all 10298
all 10299
+ 3822 3803
* 10301 209
+ 3816 3809
* 10303 213
+ 10302 10304
+ 3809 3822
+ 10306 3809
* 10307 210
+ 3803 3816
+ 10309 3803
* 10310 214
+ 10308 10311
+ 10305 10312
+ 9711 10313
* 10303 209
* 10301 213
+ 10315 10316
* 10310 210
* 10307 214
+ 10318 10319
+ 10317 10320
+ 9719 10321
= 10314 10322
* 10301 210
* 10303 214
+ 10324 10325
* 10310 209
* 10307 213
+ 10327 10328
+ 10326 10329
+ 10330 10312
+ 9723 10331
* 10303 210
* 10301 214
+ 10333 10334
* 10307 209
* 10310 213
+ 10336 10337
+ 10335 10338
+ 10339 10320
+ 9726 10340
= 10332 10341
imp 10342 87
imp 10323 10343
imp 10344 87
+ 10321 17
+ 10313 94
= 10346 10347
+ 10340 1
+ 10331 5
= 10349 10350
imp 10351 87
imp 10348 10352
imp 10353 87
+ 9711 17
+ 9719 94
= 10355 10356
+ 9723 1
+ 9726 5
= 10358 10359
imp 10360 87
imp 10357 10361
imp 10362 87
imp 10354 10363
imp 10345 10364
all 10365
all 10366
all 10367
* 2600 210
+ 9691 10369
* 1345 198
+ 10371 9690
+ 10370 10372
+ 10373 9624
* 51 10374
+ 9762 10375
+ 9755 10376
+ 5609 5593
* 10378 198
+ 5603 5597
* 10380 209
+ 10379 10381
+ 5597 5609
+ 10383 5597
* 10384 213
+ 5593 5603
+ 10386 5593
* 10387 210
+ 10385 10388
+ 10382 10389
+ 10377 10390
* 0 10374
+ 9770 10392
+ 9769 10393
* 10380 198
* 10378 209
+ 10395 10396
* 10387 213
* 10384 210
+ 10398 10399
+ 10397 10400
+ 10394 10401
= 10391 10402
+ 10376 9769
+ 10404 10376
+ 10405 214
+ 10393 9755
+ 10407 10393
* 10380 213
* 10378 210
+ 10409 10410
* 10384 198
* 10387 209
+ 10412 10413
+ 10411 10414
+ 10415 10400
+ 10408 10416
= 10406 10417
imp 10418 87
imp 10403 10419
imp 10420 87
+ 10401 17
+ 10390 94
= 10422 10423
+ 10416 1
= 10425 460
imp 10426 87
imp 10424 10427
imp 10428 87
+ 10377 17
+ 10394 94
= 10430 10431
+ 10405 1
+ 10408 5
= 10433 10434
imp 10435 87
imp 10432 10436
imp 10437 87
imp 10429 10438
imp 10421 10439
all 10440
all 10441
all 10442
all 10443
* 2598 209
+ 10445 9756
* 1338 194
+ 10447 9758
+ 10446 10448
+ 10449 9692
* 0 10450
* 2598 213
+ 9751 10452
* 1340 194
+ 10454 9750
+ 10453 10455
+ 10456 9687
* 51 10457
+ 10451 10458
+ 9809 10459
+ 5756 3822
* 10461 194
+ 5750 3816
* 10463 198
+ 10462 10464
+ 3816 5756
+ 10466 3816
* 10467 209
+ 3822 5750
+ 10469 3822
* 10470 213
+ 10468 10471
+ 10465 10472
+ 10460 10473
* 51 10450
* 0 10457
+ 10475 10476
+ 9816 10477
* 10463 194
* 10461 198
+ 10479 10480
* 10470 209
* 10467 213
+ 10482 10483
+ 10481 10484
+ 10478 10485
= 10474 10486
+ 10459 9816
+ 10488 10459
+ 10489 214
+ 10477 9809
+ 10491 10477
+ 10492 210
= 10490 10493
imp 10494 87
imp 10487 10495
imp 10496 87
+ 10485 17
+ 10473 94
= 10498 10499
imp 10500 482
imp 10501 87
+ 10460 17
+ 10478 94
= 10503 10504
+ 10489 1
+ 10492 5
= 10506 10507
imp 10508 87
imp 10505 10509
imp 10510 87
imp 10502 10511
imp 10497 10512
all 10513
all 10514
all 10515
all 10516
all 10517
* 2598 197
* 2595 194
+ 10519 10520
+ 10521 9747
* 51 10522
+ 9847 10523
* 2595 198
+ 10525 10445
* 2600 197
+ 10527 10447
+ 10526 10528
+ 10529 9752
* 0 10530
* 2595 209
+ 9805 10532
* 1338 197
+ 10534 9804
+ 10533 10535
+ 10536 9747
* 51 10537
+ 10531 10538
+ 10524 10539
+ 10540 213
* 0 10522
+ 9852 10542
* 51 10530
* 0 10537
+ 10544 10545
+ 10543 10546
+ 5902 5603
* 10548 197
+ 5908 5609
* 10550 194
+ 10549 10551
+ 5609 5902
+ 10553 5609
* 10554 198
+ 5603 5908
+ 10556 5603
* 10557 209
+ 10555 10558
+ 10552 10559
+ 10547 10560
= 10541 10561
+ 10539 10543
+ 10563 10539
+ 10564 214
+ 10546 10524
+ 10566 10546
+ 10567 210
= 10565 10568
imp 10569 87
imp 10562 10570
imp 10571 87
+ 10560 17
= 10573 480
imp 10574 482
imp 10575 87
+ 10540 17
+ 10547 94
= 10577 10578
+ 10564 1
+ 10567 5
= 10580 10581
imp 10582 87
imp 10579 10583
imp 10584 87
imp 10576 10585
imp 10572 10586
all 10587
all 10588
all 10589
all 10590
all 10591
all 10592
* 2593 193
+ 10594 9844
+ 10595 9806
* 0 10596
* 2595 193
* 2593 197
+ 10598 10599
+ 10600 9801
* 51 10601
+ 10597 10602
* 2593 194
+ 10604 10525
* 2598 193
+ 10606 10527
+ 10605 10607
+ 10608 9806
* 0 10609
* 2593 198
+ 10520 10611
* 2600 193
+ 10613 10519
+ 10612 10614
+ 10615 9801
* 51 10616
+ 10610 10617
+ 10603 10618
+ 10619 213
* 51 10596
* 0 10601
+ 10621 10622
* 51 10609
* 0 10616
+ 10624 10625
+ 10623 10626
+ 10627 209
= 10620 10628
+ 10618 10623
+ 10630 10618
+ 10631 214
+ 10626 10603
+ 10633 10626
+ 10634 210
= 10632 10635
imp 10636 87
imp 10629 10637
imp 10638 87
+ 10619 17
+ 10627 94
= 10640 10641
+ 10631 1
+ 10634 5
= 10643 10644
imp 10645 87
imp 10642 10646
imp 10647 87
imp 484 10648
imp 10639 10649
all 10650
all 10651
all 10652
all 10653
all 10654
all 10655
all 10656
* 3351 513
+ 10658 10594
+ 10659 10521
* 0 10660
* 2593 513
* 3351 193
+ 10662 10663
+ 10664 9845
* 51 10665
+ 10661 10666
* 3351 197
+ 10668 10604
* 2595 513
+ 10670 10606
+ 10669 10671
+ 10672 10521
* 0 10673
* 3351 194
+ 10599 10675
* 2598 513
+ 10677 10598
+ 10676 10678
+ 10679 9845
* 51 10680
+ 10674 10681
+ 10667 10682
+ 10683 213
* 51 10660
* 0 10665
+ 10685 10686
* 51 10673
* 0 10680
+ 10688 10689
+ 10687 10690
+ 10691 209
= 10684 10692
+ 10682 10687
+ 10694 10682
+ 10695 214
= 10696 474
imp 10697 87
imp 10693 10698
imp 10699 87
+ 10683 17
+ 10691 94
= 10701 10702
+ 10695 1
= 10704 489
imp 10705 87
imp 10703 10706
imp 10707 87
imp 484 10708
imp 10700 10709
all 10710
all 10711
all 10712
all 10713
all 10714
all 10715
all 10716
all 10717
* 3449 515
+ 10719 10658
+ 10720 10600
* 0 10721
* 3351 515
* 3449 513
+ 10723 10724
+ 10725 10595
* 51 10726
+ 10722 10727
* 3449 193
+ 10729 10668
* 2593 515
+ 10731 10670
+ 10730 10732
+ 10733 10600
* 0 10734
* 3449 197
+ 10663 10736
* 2595 515
+ 10738 10662
+ 10737 10739
+ 10740 10595
* 51 10741
+ 10735 10742
+ 10728 10743
+ 10744 213
* 51 10721
* 0 10726
+ 10746 10747
* 51 10734
* 0 10741
+ 10749 10750
+ 10748 10751
+ 10752 209
= 10745 10753
imp 10754 476
imp 10755 87
+ 10744 17
+ 10752 94
= 10757 10758
imp 10759 491
imp 10760 87
imp 484 10761
imp 10756 10762
all 10763
all 10764
all 10765
all 10766
all 10767
all 10768
all 10769
all 10770
all 10771
* 3543 510
+ 10773 10719
+ 10774 10664
* 0 10775
* 3449 510
* 3543 515
+ 10777 10778
+ 10779 10659
* 51 10780
+ 10776 10781
* 3543 513
+ 10783 10729
* 3351 510
+ 10785 10731
+ 10784 10786
+ 10787 10664
* 0 10788
* 3543 193
+ 10724 10790
* 2593 510
+ 10792 10723
+ 10791 10793
+ 10794 10659
* 51 10795
+ 10789 10796
+ 10782 10797
+ 10798 213
= 10799 471
imp 10800 476
imp 10801 87
+ 10798 17
= 10803 486
imp 10804 491
imp 10805 87
imp 484 10806
imp 10802 10807
all 10808
all 10809
all 10810
all 10811
all 10812
all 10813
all 10814
all 10815
all 10816
all 10817
spec 506 9482 2872
spec 10818 9496 10819
spec 10772 9504 10820
spec 10718 9509 10821
spec 10657 10057 10822
spec 10593 10065 10823
spec 10518 10075 10824
spec 10444 10084 10825
spec 10368 9500 10826
spec 10300 9488 10827
spec 10233 9511 10828
spec 10167 9506 10829
+ 10057 9496
+ 10065 9482
= 10831 10832
+ 10075 9509
+ 10084 9504
= 10834 10835
imp 10836 87
imp 10833 10837
imp 10838 87
+ 10123 9543
+ 10115 9533
= 10840 10841
+ 10133 9549
= 10151 10843
imp 10844 87
imp 10842 10845
imp 10846 87
+ 1 10142
= 10134 10848
imp 10849 87
imp 10125 10850
imp 10851 87
imp 10847 10852
+ 10188 9594
+ 10180 9585
= 10854 10855
imp 10856 10219
imp 10857 87
+ 5 10198
+ 1 10207
= 10859 10860
imp 10861 87
imp 10190 10862
imp 10863 87
imp 10858 10864
all 10865
+ 10246 9644
= 10279 10867
imp 10868 10285
imp 10869 87
+ 17 10254
= 10247 10871
+ 5 10264
+ 1 10273
= 10873 10874
imp 10875 87
imp 10872 10876
imp 10877 87
imp 10870 10878
all 10879
all 10880
+ 94 10313
+ 17 10321
= 10882 10883
+ 5 10331
+ 1 10340
= 10885 10886
imp 10887 87
imp 10884 10888
imp 10889 87
imp 10354 10890
all 10891
all 10892
all 10893
+ 94 10390
+ 17 10401
= 10895 10896
+ 1 10416
= 658 10898
imp 10899 87
imp 10897 10900
imp 10901 87
imp 10429 10902
all 10903
all 10904
all 10905
all 10906
+ 94 10473
+ 17 10485
= 10908 10909
imp 10910 661
imp 10911 87
imp 10502 10912
all 10913
all 10914
all 10915
all 10916
all 10917
+ 17 10560
= 655 10919
imp 10920 661
imp 10921 87
imp 10576 10922
all 10923
all 10924
all 10925
all 10926
all 10927
all 10928
spec 671 10057 2872
spec 10929 10065 10930
spec 10918 10075 10931
spec 10907 10084 10932
spec 10894 9482 10933
spec 10881 9496 10934
spec 10866 9504 10935
spec 10853 9509 10936
* 10109 1
+ 10120 10938
+ 10119 10939
* 51 9450
* 0 9454
+ 10941 10942
* 51 9460
* 0 9465
+ 10944 10945
+ 10943 10946
+ 10940 10947
* 10112 1
+ 10110 10949
+ 10107 10950
* 0 9450
* 51 9454
+ 10952 10953
* 0 9460
* 51 9465
+ 10955 10956
+ 10954 10957
+ 10951 10958
= 10948 10959
* 10101 1
+ 10135 10961
+ 10962 10140
+ 10963 10939
+ 10946 10954
+ 10965 10946
+ 10964 10966
* 10105 1
+ 10126 10968
+ 10969 10131
+ 10970 10950
+ 10957 10943
+ 10972 10957
+ 10971 10973
= 10967 10974
imp 10975 87
imp 10960 10976
imp 10977 87
* 10177 5
* 10174 1
+ 10979 10980
+ 10184 10981
* 51 9423
* 0 9428
+ 10983 10984
* 51 9432
* 0 9435
+ 10986 10987
+ 10985 10988
+ 10982 10989
* 10174 5
* 10177 1
+ 10991 10992
+ 10172 10993
* 0 9423
* 51 9428
+ 10995 10996
* 0 9432
* 51 9435
+ 10998 10999
+ 10997 11000
+ 10994 11001
= 10990 11002
* 10170 5
* 10168 1
+ 11004 11005
+ 11006 10205
+ 11007 10981
+ 10988 10997
+ 11009 10988
+ 11008 11010
* 10168 5
* 10170 1
+ 11012 11013
+ 11014 10196
+ 11015 10993
+ 11000 10985
+ 11017 11000
+ 11016 11018
= 11011 11019
imp 11020 87
imp 11003 11021
imp 11022 87
all 11023
* 10234 17
+ 10248 11025
* 10243 5
* 10240 1
+ 11027 11028
+ 11026 11029
* 51 9390
* 0 9394
+ 11031 11032
* 51 9400
* 0 9404
+ 11034 11035
+ 11033 11036
+ 11030 11037
* 10236 17
+ 10235 11039
* 10240 5
* 10243 1
+ 11041 11042
+ 11040 11043
* 0 9390
* 51 9394
+ 11045 11046
* 0 9400
* 51 9404
+ 11048 11049
+ 11047 11050
+ 11044 11051
= 11038 11052
* 10236 5
* 10234 1
+ 11054 11055
* 10243 17
+ 10269 11057
+ 11056 11058
+ 11059 11029
+ 11036 11047
+ 11061 11036
+ 11060 11062
* 10234 5
* 10236 1
+ 11064 11065
* 10240 17
+ 10260 11067
+ 11066 11068
+ 11069 11043
+ 11050 11033
+ 11071 11050
+ 11070 11072
= 11063 11073
imp 11074 87
imp 11053 11075
imp 11076 87
all 11077
all 11078
* 10303 94
* 10301 17
+ 11080 11081
* 10310 5
* 10307 1
+ 11083 11084
+ 11082 11085
* 51 1348
* 0 1356
+ 11087 11088
* 51 1366
* 0 1375
+ 11090 11091
+ 11089 11092
+ 11086 11093
* 10301 94
* 10303 17
+ 11095 11096
* 10307 5
* 10310 1
+ 11098 11099
+ 11097 11100
* 0 1348
* 51 1356
+ 11102 11103
* 0 1366
* 51 1375
+ 11105 11106
+ 11104 11107
+ 11101 11108
= 11094 11109
* 10303 5
* 10301 1
+ 11111 11112
* 10307 94
* 10310 17
+ 11114 11115
+ 11113 11116
+ 11117 11085
+ 11092 11104
+ 11119 11092
+ 11118 11120
* 10301 5
* 10303 1
+ 11122 11123
* 10310 94
* 10307 17
+ 11125 11126
+ 11124 11127
+ 11128 11100
+ 11107 11089
+ 11130 11107
+ 11129 11131
= 11121 11132
imp 11133 87
imp 11110 11134
imp 11135 87
all 11136
all 11137
all 11138
+ 3799 9763
+ 5603 11140
* 11141 94
+ 3815 9771
+ 5609 11143
* 11144 17
+ 11142 11145
+ 11143 5603
+ 11147 11143
* 11148 5
+ 11140 5609
+ 11150 11140
* 11151 1
+ 11149 11152
+ 11146 11153
+ 598 1360
+ 7956 11155
* 51 11156
+ 1368 604
+ 7961 11158
* 0 11159
+ 11157 11160
+ 1350 613
+ 7967 11162
+ 11163 11155
* 51 11164
+ 621 1341
+ 7973 11166
+ 11167 11158
* 0 11168
+ 11165 11169
+ 11161 11170
+ 11154 11171
* 11144 94
* 11141 17
+ 11173 11174
* 11151 5
* 11148 1
+ 11176 11177
+ 11175 11178
* 0 11156
* 51 11159
+ 11180 11181
* 0 11164
* 51 11168
+ 11183 11184
+ 11182 11185
+ 11179 11186
= 11172 11187
* 11141 5
* 11144 1
+ 11189 11190
* 11151 94
* 11148 17
+ 11192 11193
+ 11191 11194
+ 11195 11153
+ 11170 11182
+ 11197 11170
+ 11196 11198
* 11144 5
* 11141 1
+ 11200 11201
* 11148 94
* 11151 17
+ 11203 11204
+ 11202 11205
+ 11206 11178
+ 11185 11161
+ 11208 11185
+ 11207 11209
= 11199 11210
imp 11211 87
imp 11188 11212
imp 11213 87
all 11214
all 11215
all 11216
all 11217
+ 5750 9811
* 11219 94
+ 5756 9818
* 11221 17
+ 11220 11222
+ 9818 5750
+ 11224 9818
* 11225 5
+ 9811 5756
+ 11227 9811
* 11228 1
+ 11226 11229
+ 11223 11230
+ 8018 600
* 51 11232
+ 8022 605
* 0 11234
+ 11233 11235
+ 8027 614
+ 11237 600
* 51 11238
+ 8032 623
+ 11240 605
* 0 11241
+ 11239 11242
+ 11236 11243
+ 11231 11244
* 11221 94
* 11219 17
+ 11246 11247
* 11228 5
* 11225 1
+ 11249 11250
+ 11248 11251
* 0 11232
* 51 11234
+ 11253 11254
* 0 11238
* 51 11241
+ 11256 11257
+ 11255 11258
+ 11252 11259
= 11245 11260
* 11219 5
* 11221 1
+ 11262 11263
* 11228 94
* 11225 17
+ 11265 11266
+ 11264 11267
+ 11268 11230
+ 11243 11255
+ 11270 11243
+ 11269 11271
* 11221 5
* 11219 1
+ 11273 11274
* 11225 94
* 11228 17
+ 11276 11277
+ 11275 11278
+ 11279 11251
+ 11258 11236
+ 11281 11258
+ 11280 11282
= 11272 11283
imp 11284 87
imp 11261 11285
imp 11286 87
all 11287
all 11288
all 11289
all 11290
all 11291
+ 5893 9848
+ 11293 9811
* 11294 94
+ 5907 9853
+ 11296 9818
* 11297 17
+ 11295 11298
+ 9818 11293
+ 11300 9818
* 11301 5
+ 9811 11296
+ 11303 9811
* 11304 1
+ 11302 11305
+ 11299 11306
+ 8075 295
+ 11308 600
* 51 11309
+ 280 8079
+ 11311 605
* 0 11312
+ 11310 11313
+ 8084 610
+ 11315 614
+ 11316 600
* 51 11317
+ 618 8089
+ 11319 623
+ 11320 605
* 0 11321
+ 11318 11322
+ 11314 11323
+ 11307 11324
* 11297 94
* 11294 17
+ 11326 11327
* 11304 5
* 11301 1
+ 11329 11330
+ 11328 11331
* 0 11309
* 51 11312
+ 11333 11334
* 0 11317
* 51 11321
+ 11336 11337
+ 11335 11338
+ 11332 11339
= 11325 11340
* 11294 5
* 11297 1
+ 11342 11343
* 11304 94
* 11301 17
+ 11345 11346
+ 11344 11347
+ 11348 11306
+ 11323 11335
+ 11350 11323
+ 11349 11351
* 11297 5
* 11294 1
+ 11353 11354
* 11301 94
* 11304 17
+ 11356 11357
+ 11355 11358
+ 11359 11331
+ 11338 11314
+ 11361 11338
+ 11360 11362
= 11352 11363
imp 11364 87
imp 11341 11365
imp 11366 87
all 11367
all 11368
all 11369
all 11370
all 11371
all 11372
* 9882 94
* 9886 17
+ 11374 11375
* 9893 5
* 9890 1
+ 11377 11378
+ 11376 11379
* 51 601
* 0 606
+ 11381 11382
* 51 616
* 0 625
+ 11384 11385
+ 11383 11386
+ 11380 11387
* 9886 94
* 9882 17
+ 11389 11390
* 9890 5
* 9893 1
+ 11392 11393
+ 11391 11394
* 0 601
* 51 606
+ 11396 11397
* 0 616
* 51 625
+ 11399 11400
+ 11398 11401
+ 11395 11402
= 11388 11403
* 9882 5
* 9886 1
+ 11405 11406
* 9890 94
* 9893 17
+ 11408 11409
+ 11407 11410
+ 11411 11379
+ 11386 11398
+ 11413 11386
+ 11412 11414
* 9886 5
* 9882 1
+ 11416 11417
* 9893 94
* 9890 17
+ 11419 11420
+ 11418 11421
+ 11422 11394
+ 11401 11383
+ 11424 11401
+ 11423 11425
= 11415 11426
imp 11427 87
imp 11404 11428
imp 11429 87
all 11430
all 11431
all 11432
all 11433
all 11434
all 11435
all 11436
* 9914 94
* 9919 17
+ 11438 11439
* 9933 5
* 9926 1
+ 11441 11442
+ 11440 11443
+ 11384 1057
+ 11383 11445
+ 11444 11446
* 9919 94
* 9914 17
+ 11448 11449
* 9926 5
* 9933 1
+ 11451 11452
+ 11450 11453
+ 1071 11400
+ 11398 11455
+ 11454 11456
= 11447 11457
* 9914 5
* 9919 1
+ 11459 11460
* 9926 94
* 9933 17
+ 11462 11463
+ 11461 11464
+ 11465 11443
+ 1088 11397
+ 11386 11467
+ 11468 11445
+ 11466 11469
* 9919 5
* 9914 1
+ 11471 11472
* 9933 94
* 9926 17
+ 11474 11475
+ 11473 11476
+ 11477 11453
+ 11381 1106
+ 11401 11479
+ 11480 11455
+ 11478 11481
= 11470 11482
imp 11483 87
imp 11458 11484
imp 11485 87
all 11486
all 11487
all 11488
all 11489
all 11490
all 11491
all 11492
all 11493
* 9955 94
* 9958 17
+ 11495 11496
* 9968 5
* 9963 1
+ 11498 11499
+ 11497 11500
+ 11383 1058
+ 11501 11502
* 9958 94
* 9955 17
+ 11504 11505
* 9963 5
* 9968 1
+ 11507 11508
+ 11506 11509
+ 11398 1073
+ 11510 11511
= 11503 11512
* 9955 5
* 9958 1
+ 11514 11515
* 9963 94
* 9968 17
+ 11517 11518
+ 11516 11519
+ 11520 11500
+ 11386 1090
+ 11522 1058
+ 11521 11523
* 9958 5
* 9955 1
+ 11525 11526
* 9968 94
* 9963 17
+ 11528 11529
+ 11527 11530
+ 11531 11509
+ 11401 1107
+ 11533 1073
+ 11532 11534
= 11524 11535
imp 11536 87
imp 11513 11537
imp 11538 87
all 11539
all 11540
all 11541
all 11542
all 11543
all 11544
all 11545
all 11546
all 11547
* 9992 94
* 9997 17
+ 11549 11550
* 10011 5
* 10004 1
+ 11552 11553
+ 11551 11554
+ 1053 11382
+ 11556 1058
+ 11555 11557
* 9997 94
* 9992 17
+ 11559 11560
* 10004 5
* 10011 1
+ 11562 11563
+ 11561 11564
+ 11396 1069
+ 11566 1073
+ 11565 11567
= 11558 11568
* 9992 5
* 9997 1
+ 11570 11571
* 10004 94
* 10011 17
+ 11573 11574
+ 11572 11575
+ 11576 11554
+ 1085 11385
+ 11578 1090
+ 11579 1058
+ 11577 11580
* 9997 5
* 9992 1
+ 11582 11583
* 10011 94
* 10004 17
+ 11585 11586
+ 11584 11587
+ 11588 11564
+ 11399 1103
+ 11590 1107
+ 11591 1073
+ 11589 11592
= 11581 11593
imp 11594 87
imp 11569 11595
imp 11596 87
all 11597
all 11598
all 11599
all 11600
all 11601
all 11602
all 11603
all 11604
all 11605
all 11606
spec 1125 0 2872
spec 11607 51 11608
spec 11548 51 11609
spec 11494 0 11610
spec 11437 508 11611
spec 11373 510 11612
spec 11292 515 11613
spec 11218 513 11614
spec 11139 94 11615
spec 11079 17 11616
spec 11024 5 11617
spec 10978 1 11618
mp 10839 10937 11619
mp 10098 10830 11620
* 508 0
* 510 51
+ 11622 11623
* 513 51
* 515 0
+ 11625 11626
+ 11624 11627
* 11628 94
* 510 0
* 508 51
+ 11630 11631
* 515 51
* 513 0
+ 11633 11634
+ 11632 11635
* 11636 17
+ 11629 11637
+ 11623 11622
+ 11634 11633
+ 11639 11640
+ 11641 11635
* 11642 5
+ 11631 11630
+ 11626 11625
+ 11644 11645
+ 11646 11627
* 11647 1
+ 11643 11648
+ 11638 11649
+ 11650 9488
* 11636 94
* 11628 17
+ 11652 11653
* 11647 5
* 11642 1
+ 11655 11656
+ 11654 11657
+ 11658 9500
= 11651 11659
* 11628 5
* 11636 1
+ 11661 11662
* 11647 94
* 11642 17
+ 11664 11665
+ 11663 11666
+ 11667 11649
+ 11668 9506
* 11636 5
* 11628 1
+ 11670 11671
* 11642 94
* 11647 17
+ 11673 11674
+ 11672 11675
+ 11676 11657
+ 11677 9511
= 11669 11678
imp 11679 87
imp 11660 11680
imp 11681 87
+ 10057 11658
+ 10065 11650
= 11683 11684
+ 10075 11677
+ 10084 11668
= 11686 11687
imp 11688 87
imp 11685 11689
imp 11690 87
* 1343 51
+ 11622 11692
+ 11623 11626
+ 11693 11694
* 11695 214
* 1343 0
+ 11697 11631
+ 11633 11630
+ 11698 11699
* 11700 94
+ 11696 11701
+ 11692 11622
+ 11630 11633
+ 11703 11704
+ 11705 11699
* 11706 17
+ 11631 11697
+ 11626 11623
+ 11708 11709
+ 11710 11694
* 11711 5
+ 11707 11712
+ 11702 11713
+ 10123 11714
* 11700 214
* 11695 94
+ 11716 11717
* 11711 17
* 11706 5
+ 11719 11720
+ 11718 11721
+ 10115 11722
= 11715 11723
* 11695 17
* 11700 5
+ 11725 11726
* 11711 214
* 11706 94
+ 11728 11729
+ 11727 11730
+ 11731 11713
+ 10142 11732
* 11700 17
* 11695 5
+ 11734 11735
* 11706 214
* 11711 94
+ 11737 11738
+ 11736 11739
+ 11740 11721
+ 10133 11741
= 11733 11742
imp 11743 87
imp 11724 11744
imp 11745 87
+ 11722 9488
+ 11714 9500
= 11747 11748
+ 11741 1
+ 11732 9511
= 11750 11751
imp 11752 87
imp 11749 11753
imp 11754 87
imp 11755 10156
imp 11746 11756
* 1345 51
+ 11697 11758
+ 11759 11644
* 11760 210
* 1345 0
+ 11762 11692
+ 11763 11639
* 11764 214
+ 11761 11765
+ 11758 11697
+ 11767 11624
+ 11768 11639
* 11769 94
+ 11692 11762
+ 11771 11632
+ 11772 11644
* 11773 17
+ 11770 11774
+ 11766 11775
+ 10188 11776
* 11764 210
* 11760 214
+ 11778 11779
* 11773 94
* 11769 17
+ 11781 11782
+ 11780 11783
+ 10180 11784
= 11777 11785
* 11760 94
* 11764 17
+ 11787 11788
* 11773 210
* 11769 214
+ 11790 11791
+ 11789 11792
+ 11793 11775
+ 10207 11794
* 11764 94
* 11760 17
+ 11796 11797
* 11769 210
* 11773 214
+ 11799 11800
+ 11798 11801
+ 11802 11783
+ 10198 11803
= 11795 11804
imp 11805 87
imp 11786 11806
imp 11807 87
+ 11784 9488
+ 11776 9500
= 11809 11810
+ 11803 1
+ 11794 5
= 11812 11813
imp 11814 87
imp 11811 11815
imp 11816 87
imp 11817 10221
imp 11808 11818
all 11819
* 1340 51
+ 11762 11821
+ 11822 11703
* 11823 213
* 1340 0
+ 11825 11758
+ 11826 11708
* 11827 210
+ 11824 11828
+ 11821 11762
+ 11830 11698
+ 11831 11708
* 11832 214
+ 11758 11825
+ 11834 11693
+ 11835 11703
* 11836 94
+ 11833 11837
+ 11829 11838
+ 10254 11839
* 11827 213
* 11823 210
+ 11841 11842
* 11836 214
* 11832 94
+ 11844 11845
+ 11843 11846
+ 10246 11847
= 11840 11848
* 11823 214
* 11827 94
+ 11850 11851
* 11836 213
* 11832 210
+ 11853 11854
+ 11852 11855
+ 11856 11838
+ 10273 11857
* 11827 214
* 11823 94
+ 11859 11860
* 11832 213
* 11836 210
+ 11862 11863
+ 11861 11864
+ 11865 11846
+ 10264 11866
= 11858 11867
imp 11868 87
imp 11849 11869
imp 11870 87
+ 11847 17
+ 11839 9500
= 11872 11873
+ 11866 1
+ 11857 5
= 11875 11876
imp 11877 87
imp 11874 11878
imp 11879 87
imp 11880 10287
imp 11871 11881
all 11882
all 11883
* 1338 51
+ 11825 11885
+ 11886 11767
* 11887 209
* 1338 0
+ 11889 11821
+ 11890 11771
* 11891 213
+ 11888 11892
+ 11885 11825
+ 11894 11763
+ 11895 11771
* 11896 210
+ 11821 11889
+ 11898 11759
+ 11899 11767
* 11900 214
+ 11897 11901
+ 11893 11902
+ 10321 11903
* 11891 209
* 11887 213
+ 11905 11906
* 11900 210
* 11896 214
+ 11908 11909
+ 11907 11910
+ 10313 11911
= 11904 11912
* 11887 210
* 11891 214
+ 11914 11915
* 11900 209
* 11896 213
+ 11917 11918
+ 11916 11919
+ 11920 11902
+ 10340 11921
* 11891 210
* 11887 214
+ 11923 11924
* 11896 209
* 11900 213
+ 11926 11927
+ 11925 11928
+ 11929 11910
+ 10331 11930
= 11922 11931
imp 11932 87
imp 11913 11933
imp 11934 87
+ 11911 17
+ 11903 94
= 11936 11937
+ 11930 1
+ 11921 5
= 11939 11940
imp 11941 87
imp 11938 11942
imp 11943 87
imp 11944 10354
imp 11935 11945
all 11946
all 11947
all 11948
* 2600 51
+ 11889 11950
+ 11951 11830
* 11952 198
* 2600 0
+ 11954 11885
+ 11955 11834
* 11956 209
+ 11953 11957
+ 11950 11889
+ 11959 11826
+ 11960 11834
* 11961 213
+ 11885 11954
+ 11963 11822
+ 11964 11830
* 11965 210
+ 11962 11966
+ 11958 11967
+ 10401 11968
* 11956 198
* 11952 209
+ 11970 11971
* 11965 213
* 11961 210
+ 11973 11974
+ 11972 11975
+ 10390 11976
= 11969 11977
+ 10416 214
* 10378 213
* 10380 210
+ 11980 11981
* 10387 198
* 10384 209
+ 11983 11984
+ 11982 11985
+ 11986 10389
* 11956 213
* 11952 210
+ 11988 11989
* 11961 198
* 11965 209
+ 11991 11992
+ 11990 11993
+ 11994 11975
+ 11987 11995
= 11979 11996
imp 11997 87
imp 11978 11998
imp 11999 87
+ 11976 17
+ 11968 94
= 12001 12002
+ 11995 1
= 12004 460
imp 12005 87
imp 12003 12006
imp 12007 87
+ 11987 5
= 10425 12009
imp 12010 87
imp 10424 12011
imp 12012 87
imp 12008 12013
imp 12000 12014
all 12015
all 12016
all 12017
all 12018
* 2598 51
+ 11954 12020
+ 12021 11894
* 12022 194
* 2598 0
+ 12024 11950
+ 12025 11898
* 12026 198
+ 12023 12027
+ 12020 11954
+ 12029 11890
+ 12030 11898
* 12031 209
+ 11950 12024
+ 12033 11886
+ 12034 11894
* 12035 213
+ 12032 12036
+ 12028 12037
+ 10485 12038
* 12026 194
* 12022 198
+ 12040 12041
* 12035 209
* 12031 213
+ 12043 12044
+ 12042 12045
+ 10473 12046
= 12039 12047
* 10463 209
* 10461 213
+ 12049 12050
* 10467 194
* 10470 198
+ 12052 12053
+ 12051 12054
+ 12055 10484
+ 12056 214
* 10461 209
* 10463 213
+ 12058 12059
* 10470 194
* 10467 198
+ 12061 12062
+ 12060 12063
+ 12064 10472
+ 12065 210
= 12057 12066
imp 12067 87
imp 12048 12068
imp 12069 87
+ 12046 17
+ 12038 94
= 12071 12072
imp 12073 482
imp 12074 87
+ 12056 1
+ 12065 5
= 12076 12077
imp 12078 87
imp 10500 12079
imp 12080 87
imp 12075 12081
imp 12070 12082
all 12083
all 12084
all 12085
all 12086
all 12087
+ 10560 213
* 10550 197
* 10548 194
+ 12090 12091
* 10557 198
* 10554 209
+ 12093 12094
+ 12092 12095
* 2595 0
+ 12097 12020
+ 12098 11963
* 12099 197
* 2595 51
+ 12024 12101
+ 12102 11959
* 12103 194
+ 12100 12104
+ 12020 12097
+ 12106 11951
+ 12107 11959
* 12108 198
+ 12101 12024
+ 12110 11955
+ 12111 11963
* 12112 209
+ 12109 12113
+ 12105 12114
+ 12096 12115
= 12089 12116
* 10548 198
* 10550 209
+ 12118 12119
* 10557 197
* 10554 194
+ 12121 12122
+ 12120 12123
+ 12124 10559
+ 12125 214
* 10550 198
* 10548 209
+ 12127 12128
* 10554 197
* 10557 194
+ 12130 12131
+ 12129 12132
+ 12133 12095
+ 12134 210
= 12126 12135
imp 12136 87
imp 12117 12137
imp 12138 87
+ 12115 17
= 12140 480
imp 12141 482
imp 12142 87
+ 12096 94
= 10573 12144
+ 12125 1
+ 12134 5
= 12146 12147
imp 12148 87
imp 12145 12149
imp 12150 87
imp 12143 12151
imp 12139 12152
all 12153
all 12154
all 12155
all 12156
all 12157
all 12158
+ 6060 5750
* 12160 193
+ 6066 5756
* 12162 197
+ 12161 12163
+ 5756 6060
+ 12165 5756
* 12166 194
+ 5750 6066
+ 12168 5750
* 12169 198
+ 12167 12170
+ 12164 12171
+ 12172 213
* 12162 193
* 12160 197
+ 12174 12175
* 12169 194
* 12166 198
+ 12177 12178
+ 12176 12179
+ 12180 209
= 12173 12181
* 12160 194
* 12162 198
+ 12183 12184
* 12169 193
* 12166 197
+ 12186 12187
+ 12185 12188
+ 12189 12171
+ 12190 214
* 12162 194
* 12160 198
+ 12192 12193
* 12166 193
* 12169 197
+ 12195 12196
+ 12194 12197
+ 12198 12179
+ 12199 210
= 12191 12200
imp 12201 87
imp 12182 12202
imp 12203 87
+ 12172 17
+ 12180 94
= 12205 12206
+ 12190 1
+ 12199 5
= 12208 12209
imp 12210 87
imp 12207 12211
imp 12212 87
imp 484 12213
imp 12204 12214
all 12215
all 12216
all 12217
all 12218
all 12219
all 12220
all 12221
+ 6206 5902
* 12223 513
+ 6212 5908
* 12225 193
+ 12224 12226
+ 5908 6206
+ 12228 5908
* 12229 197
+ 5902 6212
+ 12231 5902
* 12232 194
+ 12230 12233
+ 12227 12234
+ 12235 213
* 12225 513
* 12223 193
+ 12237 12238
* 12232 197
* 12229 194
+ 12240 12241
+ 12239 12242
+ 12243 209
= 12236 12244
* 12223 197
* 12225 194
+ 12246 12247
* 12232 513
* 12229 193
+ 12249 12250
+ 12248 12251
+ 12252 12234
+ 12253 214
= 12254 474
imp 12255 87
imp 12245 12256
imp 12257 87
+ 12235 17
+ 12243 94
= 12259 12260
+ 12253 1
= 12262 489
imp 12263 87
imp 12261 12264
imp 12265 87
imp 484 12266
imp 12258 12267
all 12268
all 12269
all 12270
all 12271
all 12272
all 12273
all 12274
all 12275
+ 6346 6060
* 12277 515
+ 6352 6066
* 12279 513
+ 12278 12280
+ 6066 6346
+ 12282 6066
* 12283 193
+ 6060 6352
+ 12285 6060
* 12286 197
+ 12284 12287
+ 12281 12288
+ 12289 213
* 12279 515
* 12277 513
+ 12291 12292
* 12286 193
* 12283 197
+ 12294 12295
+ 12293 12296
+ 12297 209
= 12290 12298
imp 12299 476
imp 12300 87
+ 12289 17
+ 12297 94
= 12302 12303
imp 12304 491
imp 12305 87
imp 484 12306
imp 12301 12307
all 12308
all 12309
all 12310
all 12311
all 12312
all 12313
all 12314
all 12315
all 12316
+ 6478 6351
+ 12318 6206
* 12319 510
+ 6492 6337
+ 12321 6212
* 12322 515
+ 12320 12323
+ 6212 12318
+ 12325 6212
* 12326 513
+ 6206 12321
+ 12328 6206
* 12329 193
+ 12327 12330
+ 12324 12331
+ 12332 213
= 12333 471
imp 12334 476
imp 12335 87
+ 12332 17
= 12337 486
imp 12338 491
imp 12339 87
imp 484 12340
imp 12336 12341
all 12342
all 12343
all 12344
all 12345
all 12346
all 12347
all 12348
all 12349
all 12350
all 12351
spec 506 10057 2872
spec 12352 10065 12353
spec 12317 10075 12354
spec 12276 10084 12355
spec 12222 11650 12356
spec 12159 11658 12357
spec 12088 11668 12358
spec 12019 11677 12359
spec 11949 9500 12360
spec 11884 9488 12361
spec 11820 9511 12362
spec 11757 9506 12363
+ 10045 11636
+ 10047 11628
= 12365 12366
+ 10054 11642
+ 10051 11647
= 12368 12369
imp 12370 87
imp 12367 12371
imp 12372 87
+ 10105 11695
+ 10101 11700
= 12374 12375
+ 10109 11711
+ 10112 11706
= 12377 12378
imp 12379 87
imp 12376 12380
imp 12381 87
+ 94 214
= 456 12383
= 25 647
imp 12385 87
imp 12384 12386
imp 12387 87
* 11711 1
+ 11707 12389
+ 11702 12390
+ 10123 12391
* 11706 1
+ 11719 12393
+ 11718 12394
+ 10115 12395
= 12392 12396
* 11700 1
+ 11725 12398
+ 12399 11730
+ 12400 12390
+ 10142 12401
* 11695 1
+ 11734 12403
+ 12404 11739
+ 12405 12394
+ 10133 12406
= 12402 12407
imp 12408 87
imp 12397 12409
imp 12410 87
imp 12388 12411
imp 12382 12412
+ 10170 11760
+ 10168 11764
= 12414 12415
+ 10174 11773
+ 10177 11769
= 12417 12418
imp 12419 87
imp 12416 12420
imp 12421 87
+ 210 214
+ 214 210
= 12423 12424
imp 458 87
imp 12425 12426
imp 12427 87
* 11769 5
* 11773 1
+ 12429 12430
+ 11766 12431
+ 10188 12432
* 11773 5
* 11769 1
+ 12434 12435
+ 11780 12436
+ 10180 12437
= 12433 12438
* 11760 5
* 11764 1
+ 12440 12441
+ 12442 11792
+ 12443 12431
+ 10207 12444
* 11764 5
* 11760 1
+ 12446 12447
+ 12448 11801
+ 12449 12436
+ 10198 12450
= 12445 12451
imp 12452 87
imp 12439 12453
imp 12454 87
imp 12428 12455
imp 12422 12456
all 12457
+ 10236 11823
+ 10234 11827
= 12459 12460
+ 10240 11836
+ 10243 11832
= 12462 12463
imp 12464 87
imp 12461 12465
imp 12466 87
+ 210 213
= 850 12468
= 848 927
imp 12470 87
imp 12469 12471
imp 12472 87
* 11827 17
+ 11824 12474
* 11832 5
* 11836 1
+ 12476 12477
+ 12475 12478
+ 10254 12479
* 11823 17
+ 11841 12481
* 11836 5
* 11832 1
+ 12483 12484
+ 12482 12485
+ 10246 12486
= 12480 12487
* 11823 5
* 11827 1
+ 12489 12490
* 11832 17
+ 11853 12492
+ 12491 12493
+ 12494 12478
+ 10273 12495
* 11827 5
* 11823 1
+ 12497 12498
* 11836 17
+ 11862 12500
+ 12499 12501
+ 12502 12485
+ 10264 12503
= 12496 12504
imp 12505 87
imp 12488 12506
imp 12507 87
imp 12473 12508
imp 12467 12509
all 12510
all 12511
+ 10303 11887
+ 10301 11891
= 12513 12514
+ 10307 11900
+ 10310 11896
= 12516 12517
imp 12518 87
imp 12515 12519
imp 12520 87
* 11887 94
* 11891 17
+ 12522 12523
* 11896 5
* 11900 1
+ 12525 12526
+ 12524 12527
+ 10321 12528
* 11891 94
* 11887 17
+ 12530 12531
* 11900 5
* 11896 1
+ 12533 12534
+ 12532 12535
+ 10313 12536
= 12529 12537
* 11887 5
* 11891 1
+ 12539 12540
* 11900 94
* 11896 17
+ 12542 12543
+ 12541 12544
+ 12545 12527
+ 10340 12546
* 11891 5
* 11887 1
+ 12548 12549
* 11896 94
* 11900 17
+ 12551 12552
+ 12550 12553
+ 12554 12535
+ 10331 12555
= 12547 12556
imp 12557 87
imp 12538 12558
imp 12559 87
imp 484 12560
imp 12521 12561
all 12562
all 12563
all 12564
+ 10380 11952
+ 10378 11956
= 12566 12567
+ 10384 11965
+ 10387 11961
= 12569 12570
imp 12571 87
imp 12568 12572
imp 12573 87
+ 198 17
= 12575 847
+ 213 1
= 12577 460
imp 12578 87
imp 12576 12579
imp 12580 87
* 10384 214
+ 10398 12582
+ 10397 12583
* 11952 94
* 11956 17
+ 12585 12586
* 11961 5
* 11965 1
+ 12588 12589
+ 12587 12590
+ 12584 12591
* 10387 214
+ 10385 12593
+ 10382 12594
* 11956 94
* 11952 17
+ 12596 12597
* 11965 5
* 11961 1
+ 12599 12600
+ 12598 12601
+ 12595 12602
= 12592 12603
* 10378 214
+ 10409 12605
+ 12606 10414
+ 12607 12583
* 11952 5
* 11956 1
+ 12609 12610
* 11965 94
* 11961 17
+ 12612 12613
+ 12611 12614
+ 12615 12590
+ 12608 12616
* 10380 214
+ 11980 12618
+ 12619 11985
+ 12620 12594
* 11956 5
* 11952 1
+ 12622 12623
* 11961 94
* 11965 17
+ 12625 12626
+ 12624 12627
+ 12628 12601
+ 12621 12629
= 12617 12630
imp 12631 87
imp 12604 12632
imp 12633 87
imp 12581 12634
imp 12574 12635
all 12636
all 12637
all 12638
all 12639
+ 10463 12022
+ 10461 12026
= 12641 12642
+ 10467 12035
+ 10470 12031
= 12644 12645
imp 12646 87
imp 12643 12647
imp 12648 87
+ 194 17
+ 198 94
= 12650 12651
imp 12652 482
imp 12653 87
* 10470 210
* 10467 214
+ 12655 12656
+ 10481 12657
* 12022 94
* 12026 17
+ 12659 12660
* 12031 5
* 12035 1
+ 12662 12663
+ 12661 12664
+ 12658 12665
* 10467 210
* 10470 214
+ 12667 12668
+ 10465 12669
* 12026 94
* 12022 17
+ 12671 12672
* 12035 5
* 12031 1
+ 12674 12675
+ 12673 12676
+ 12670 12677
= 12666 12678
* 10463 210
* 10461 214
+ 12680 12681
+ 12682 12054
+ 12683 12657
* 12022 5
* 12026 1
+ 12685 12686
* 12035 94
* 12031 17
+ 12688 12689
+ 12687 12690
+ 12691 12664
+ 12684 12692
* 10461 210
* 10463 214
+ 12694 12695
+ 12696 12063
+ 12697 12669
* 12026 5
* 12022 1
+ 12699 12700
* 12031 94
* 12035 17
+ 12702 12703
+ 12701 12704
+ 12705 12676
+ 12698 12706
= 12693 12707
imp 12708 87
imp 12679 12709
imp 12710 87
imp 12654 12711
imp 12649 12712
all 12713
all 12714
all 12715
all 12716
all 12717
+ 10548 12103
+ 10550 12099
= 12719 12720
+ 10557 12108
+ 10554 12112
= 12722 12723
imp 12724 87
imp 12721 12725
imp 12726 87
+ 197 17
= 12728 480
imp 12729 482
imp 12730 87
* 10550 213
+ 10549 12732
* 10554 210
* 10557 214
+ 12734 12735
+ 12733 12736
* 12103 94
* 12099 17
+ 12738 12739
* 12112 5
* 12108 1
+ 12741 12742
+ 12740 12743
+ 12737 12744
* 10548 213
+ 12090 12746
* 10557 210
* 10554 214
+ 12748 12749
+ 12747 12750
* 12099 94
* 12103 17
+ 12752 12753
* 12108 5
* 12112 1
+ 12755 12756
+ 12754 12757
+ 12751 12758
= 12745 12759
* 10548 210
* 10550 214
+ 12761 12762
* 10554 213
+ 12121 12764
+ 12763 12765
+ 12766 12736
* 12103 5
* 12099 1
+ 12768 12769
* 12108 94
* 12112 17
+ 12771 12772
+ 12770 12773
+ 12774 12743
+ 12767 12775
* 10550 210
* 10548 214
+ 12777 12778
* 10557 213
+ 12130 12780
+ 12779 12781
+ 12782 12750
* 12099 5
* 12103 1
+ 12784 12785
* 12112 94
* 12108 17
+ 12787 12788
+ 12786 12789
+ 12790 12757
+ 12783 12791
= 12776 12792
imp 12793 87
imp 12760 12794
imp 12795 87
imp 12731 12796
imp 12727 12797
all 12798
all 12799
all 12800
all 12801
all 12802
all 12803
* 2593 51
+ 12097 12805
+ 12806 12029
+ 12160 12807
* 2593 0
+ 12809 12101
+ 12810 12033
+ 12162 12811
= 12808 12812
+ 12101 12809
+ 12814 12021
+ 12815 12029
+ 12169 12816
+ 12805 12097
+ 12818 12025
+ 12819 12033
+ 12166 12820
= 12817 12821
imp 12822 87
imp 12813 12823
imp 12824 87
* 12160 209
* 12162 213
+ 12826 12827
* 12166 210
* 12169 214
+ 12829 12830
+ 12828 12831
* 12807 94
* 12811 17
+ 12833 12834
* 12820 5
* 12816 1
+ 12836 12837
+ 12835 12838
+ 12832 12839
* 12162 209
* 12160 213
+ 12841 12842
* 12169 210
* 12166 214
+ 12844 12845
+ 12843 12846
* 12811 94
* 12807 17
+ 12848 12849
* 12816 5
* 12820 1
+ 12851 12852
+ 12850 12853
+ 12847 12854
= 12840 12855
* 12160 210
* 12162 214
+ 12857 12858
* 12169 209
* 12166 213
+ 12860 12861
+ 12859 12862
+ 12863 12831
* 12807 5
* 12811 1
+ 12865 12866
* 12816 94
* 12820 17
+ 12868 12869
+ 12867 12870
+ 12871 12838
+ 12864 12872
* 12162 210
* 12160 214
+ 12874 12875
* 12166 209
* 12169 213
+ 12877 12878
+ 12876 12879
+ 12880 12846
* 12811 5
* 12807 1
+ 12882 12883
* 12820 94
* 12816 17
+ 12885 12886
+ 12884 12887
+ 12888 12853
+ 12881 12889
= 12873 12890
imp 12891 87
imp 12856 12892
imp 12893 87
imp 484 12894
imp 12825 12895
all 12896
all 12897
all 12898
all 12899
all 12900
all 12901
all 12902
* 3351 51
+ 12809 12904
+ 12905 12110
+ 12223 12906
* 3351 0
+ 12908 12805
+ 12909 12106
+ 12225 12910
= 12907 12911
+ 12232 198
+ 12904 12809
+ 12914 12098
+ 12915 12106
+ 12229 12916
= 12913 12917
imp 12918 87
imp 12912 12919
imp 12920 87
* 12223 209
* 12225 213
+ 12922 12923
* 12229 210
* 12232 214
+ 12925 12926
+ 12924 12927
* 12906 94
* 12910 17
+ 12929 12930
* 12916 5
+ 12932 687
+ 12931 12933
+ 12928 12934
* 12225 209
* 12223 213
+ 12936 12937
* 12232 210
* 12229 214
+ 12939 12940
+ 12938 12941
* 12910 94
* 12906 17
+ 12943 12944
* 12916 1
+ 694 12946
+ 12945 12947
+ 12942 12948
= 12935 12949
* 12223 210
* 12225 214
+ 12951 12952
* 12232 209
* 12229 213
+ 12954 12955
+ 12953 12956
+ 12957 12927
* 12906 5
* 12910 1
+ 12959 12960
* 12916 17
+ 298 12962
+ 12961 12963
+ 12964 12933
+ 12958 12965
* 12225 210
* 12223 214
+ 12967 12968
* 12229 209
* 12232 213
+ 12970 12971
+ 12969 12972
+ 12973 12941
* 12910 5
* 12906 1
+ 12975 12976
* 12916 94
+ 12978 285
+ 12977 12979
+ 12980 12947
+ 12974 12981
= 12966 12982
imp 12983 87
imp 12950 12984
imp 12985 87
imp 484 12986
imp 12921 12987
all 12988
all 12989
all 12990
all 12991
all 12992
all 12993
all 12994
all 12995
* 3449 51
+ 12908 12997
+ 12998 12818
+ 12277 12999
* 3449 0
+ 13001 12904
+ 13002 12814
+ 12279 13003
= 13000 13004
+ 12286 198
+ 12283 194
= 13006 13007
imp 13008 87
imp 13005 13009
imp 13010 87
* 12277 209
* 12279 213
+ 13012 13013
* 12283 210
* 12286 214
+ 13015 13016
+ 13014 13017
* 12999 94
* 13003 17
+ 13019 13020
+ 13021 688
+ 13018 13022
* 12279 209
* 12277 213
+ 13024 13025
* 12286 210
* 12283 214
+ 13027 13028
+ 13026 13029
* 13003 94
* 12999 17
+ 13031 13032
+ 13033 696
+ 13030 13034
= 13023 13035
* 12277 210
* 12279 214
+ 13037 13038
* 12286 209
* 12283 213
+ 13040 13041
+ 13039 13042
+ 13043 13017
* 12999 5
* 13003 1
+ 13045 13046
+ 13047 300
+ 13048 688
+ 13044 13049
* 12279 210
* 12277 214
+ 13051 13052
* 12283 209
* 12286 213
+ 13054 13055
+ 13053 13056
+ 13057 13029
* 13003 5
* 12999 1
+ 13059 13060
+ 13061 286
+ 13062 696
+ 13058 13063
= 13050 13064
imp 13065 87
imp 13036 13066
imp 13067 87
imp 484 13068
imp 13011 13069
all 13070
all 13071
all 13072
all 13073
all 13074
all 13075
all 13076
all 13077
all 13078
+ 12319 197
* 3543 0
+ 13081 12997
+ 12805 12908
+ 13082 13083
+ 12322 13084
= 13080 13085
+ 12329 198
+ 12326 194
= 13087 13088
imp 13089 87
imp 13086 13090
imp 13091 87
* 12319 209
* 12322 213
+ 13093 13094
* 12326 210
* 12329 214
+ 13096 13097
+ 13095 13098
* 13084 17
+ 683 13100
+ 13101 688
+ 13099 13102
* 12322 209
* 12319 213
+ 13104 13105
* 12329 210
* 12326 214
+ 13107 13108
+ 13106 13109
* 13084 94
+ 13111 692
+ 13112 696
+ 13110 13113
= 13103 13114
* 12319 210
* 12322 214
+ 13116 13117
* 12329 209
* 12326 213
+ 13119 13120
+ 13118 13121
+ 13122 13098
* 13084 1
+ 700 13124
+ 13125 300
+ 13126 688
+ 13123 13127
* 12322 210
* 12319 214
+ 13129 13130
* 12326 209
* 12329 213
+ 13132 13133
+ 13131 13134
+ 13135 13109
* 13084 5
+ 13137 707
+ 13138 286
+ 13139 696
+ 13136 13140
= 13128 13141
imp 13142 87
imp 13115 13143
imp 13144 87
imp 484 13145
imp 13092 13146
all 13147
all 13148
all 13149
all 13150
all 13151
all 13152
all 13153
all 13154
all 13155
all 13156
* 0 4545
+ 13158 6492
+ 13159 6346
+ 13160 197
* 51 4545
+ 13162 6478
+ 13163 6352
+ 13164 193
= 13161 13165
+ 6346 13163
+ 13167 6346
+ 13168 198
+ 6352 13159
+ 13170 6352
+ 13171 194
= 13169 13172
imp 13173 87
imp 13166 13174
imp 13175 87
* 13160 209
* 13164 213
+ 13177 13178
* 13171 210
* 13168 214
+ 13180 13181
+ 13179 13182
+ 13183 689
* 13164 209
* 13160 213
+ 13185 13186
* 13168 210
* 13171 214
+ 13188 13189
+ 13187 13190
+ 13191 697
= 13184 13192
* 13160 210
* 13164 214
+ 13194 13195
* 13168 209
* 13171 213
+ 13197 13198
+ 13196 13199
+ 13200 13182
+ 13201 704
* 13164 210
* 13160 214
+ 13203 13204
* 13171 209
* 13168 213
+ 13206 13207
+ 13205 13208
+ 13209 13190
+ 13210 710
= 13202 13211
imp 13212 87
imp 13193 13213
imp 13214 87
imp 484 13215
imp 13176 13216
all 13217
all 13218
all 13219
all 13220
all 13221
all 13222
all 13223
all 13224
all 13225
all 13226
all 13227
* 0 4639
+ 13229 13162
+ 13230 12318
+ 13231 197
* 51 4639
+ 13233 13158
+ 13234 12321
+ 13235 193
= 13232 13236
+ 12318 13234
+ 13238 12318
+ 13239 198
= 13240 1150
imp 13241 87
imp 13237 13242
imp 13243 87
* 13231 209
* 13235 213
+ 13245 13246
* 13239 214
+ 1158 13248
+ 13247 13249
+ 13250 689
* 13235 209
* 13231 213
+ 13252 13253
* 13239 210
+ 13255 1167
+ 13254 13256
+ 13257 697
= 13251 13258
* 13231 210
* 13235 214
+ 13260 13261
* 13239 209
+ 13263 1176
+ 13262 13264
+ 13265 13249
+ 13266 704
* 13235 210
* 13231 214
+ 13268 13269
* 13239 213
+ 1184 13271
+ 13270 13272
+ 13273 13256
+ 13274 710
= 13267 13275
imp 13276 87
imp 13259 13277
imp 13278 87
imp 484 13279
imp 13244 13280
all 13281
all 13282
all 13283
all 13284
all 13285
all 13286
all 13287
all 13288
all 13289
all 13290
all 13291
all 13292
* 0 4738
+ 13294 13233
+ 13295 13159
+ 13296 197
* 51 4738
+ 13298 13229
+ 13299 13163
+ 13300 193
= 13297 13301
imp 13302 1152
imp 13303 87
* 13296 209
* 13300 213
+ 13305 13306
+ 13307 1160
+ 13308 689
* 13300 209
* 13296 213
+ 13310 13311
+ 13312 1168
+ 13313 697
= 13309 13314
* 13296 210
* 13300 214
+ 13316 13317
+ 13318 1177
+ 13319 1160
+ 13320 704
* 13300 210
* 13296 214
+ 13322 13323
+ 13324 1186
+ 13325 1168
+ 13326 710
= 13321 13327
imp 13328 87
imp 13315 13329
imp 13330 87
imp 484 13331
imp 13304 13332
all 13333
all 13334
all 13335
all 13336
all 13337
all 13338
all 13339
all 13340
all 13341
all 13342
all 13343
all 13344
all 13345
* 0 4834
+ 13347 13298
+ 13348 13230
+ 13349 197
= 13350 1147
imp 13351 1152
imp 13352 87
* 13349 209
+ 13354 1156
+ 13355 1160
+ 13356 689
* 13349 213
+ 1163 13358
+ 13359 1168
+ 13360 697
= 13357 13361
* 13349 210
+ 13363 1173
+ 13364 1177
+ 13365 1160
+ 13366 704
* 13349 214
+ 1181 13368
+ 13369 1186
+ 13370 1168
+ 13371 710
= 13367 13372
imp 13373 87
imp 13362 13374
imp 13375 87
imp 484 13376
imp 13353 13377
all 13378
all 13379
all 13380
all 13381
all 13382
all 13383
all 13384
all 13385
all 13386
all 13387
all 13388
all 13389
all 13390
all 13391
spec 1210 10045 2872
spec 13392 10047 13393
spec 13346 10054 13394
spec 13293 10051 13395
spec 13228 11628 13396
spec 13157 11636 13397
spec 13079 11647 13398
spec 12996 11642 13399
spec 12903 94 13400
spec 12804 17 13401
spec 12718 5 13402
spec 12640 1 13403
spec 12565 94 13404
spec 12512 17 13405
spec 12458 5 13406
spec 12413 1 13407
+ 2674 355
+ 10103 13409
+ 11623 1272
+ 11693 13411
+ 13410 13412
+ 2665 48
+ 10099 13414
+ 52 11630
+ 11698 13416
+ 13415 13417
= 13413 13418
+ 13409 10099
+ 13420 13409
+ 1272 11623
+ 11708 13422
+ 13423 13411
+ 13421 13424
+ 13414 10103
+ 13426 13414
+ 11630 52
+ 11703 13428
+ 13429 13416
+ 13427 13430
= 13425 13431
imp 13432 87
imp 13419 13433
imp 13434 87
+ 3809 356
+ 11759 1286
+ 13436 13437
+ 3803 363
+ 11763 1291
+ 13439 13440
= 13438 13441
+ 356 3803
+ 13443 356
+ 1272 1285
+ 11771 13445
+ 13446 1286
+ 13444 13447
+ 363 3809
+ 13449 363
+ 1273 52
+ 11767 13451
+ 13452 1291
+ 13450 13453
= 13448 13454
imp 13455 87
imp 13442 13456
imp 13457 87
all 13458
+ 3799 352
+ 13460 356
+ 1270 11821
+ 13462 1286
+ 13461 13463
+ 3815 360
+ 13465 363
+ 11825 1277
+ 13467 1291
+ 13466 13468
= 13464 13469
+ 356 13465
+ 13471 356
+ 1277 11825
+ 13473 13445
+ 13474 1286
+ 13472 13475
+ 363 13460
+ 13477 363
+ 11821 1270
+ 13479 13451
+ 13480 1291
+ 13478 13481
= 13476 13482
imp 13483 87
imp 13470 13484
imp 13485 87
all 13486
all 13487
+ 1270 1269
+ 13489 1286
+ 357 13490
+ 1278 1277
+ 13492 1291
+ 364 13493
= 13491 13494
+ 1279 13445
+ 13496 1286
+ 368 13497
+ 1271 13451
+ 13499 1291
+ 371 13500
= 13498 13501
imp 13502 87
imp 13495 13503
imp 13504 87
all 13505
all 13506
all 13507
+ 598 355
+ 353 13509
+ 1285 1216
+ 13489 13511
+ 13510 13512
+ 362 604
+ 361 13514
+ 52 1224
+ 13492 13516
+ 13515 13517
= 13513 13518
+ 359 613
+ 356 13520
+ 13521 13509
+ 1277 1230
+ 13523 13445
+ 13524 13511
+ 13522 13525
+ 621 352
+ 363 13527
+ 13528 13514
+ 1269 1239
+ 13530 13451
+ 13531 13516
+ 13529 13532
= 13526 13533
imp 13534 87
imp 13519 13535
imp 13536 87
all 13537
all 13538
all 13539
all 13540
+ 353 600
+ 13489 1217
+ 13542 13543
+ 361 605
+ 13492 1225
+ 13545 13546
= 13544 13547
+ 356 614
+ 13549 600
+ 1231 13445
+ 13551 1217
+ 13550 13552
+ 363 623
+ 13554 605
+ 1240 13451
+ 13556 1225
+ 13555 13557
= 13553 13558
imp 13559 87
imp 13548 13560
imp 13561 87
all 13562
all 13563
all 13564
all 13565
all 13566
+ 351 295
+ 13568 600
+ 1270 1213
+ 13570 1217
+ 13569 13571
+ 280 360
+ 13573 605
+ 1278 1221
+ 13575 1225
+ 13574 13576
= 13572 13577
+ 354 610
+ 13579 614
+ 13580 600
+ 1272 1233
+ 1231 13582
+ 13583 1217
+ 13581 13584
+ 618 48
+ 13586 623
+ 13587 605
+ 1273 1242
+ 1240 13589
+ 13590 1225
+ 13588 13591
= 13585 13592
imp 13593 87
imp 13578 13594
imp 13595 87
all 13596
all 13597
all 13598
all 13599
all 13600
all 13601
spec 1257 0 2872
spec 13602 51 13603
spec 13567 51 13604
spec 13541 0 13605
spec 13508 508 13606
spec 13488 510 13607
spec 13459 515 13608
spec 13435 513 13609
mp 12373 13408 13610
= 25 42
imp 13612 87
imp 12384 13613
imp 13614 87
imp 12425 1262
imp 13616 87
all 13617
+ 17 213
= 850 13619
imp 13620 1262
imp 13621 87
all 13622
all 13623
spec 1267 94 2872
spec 13624 17 13625
spec 13618 5 13626
spec 13615 1 13627
mp 1264 13611 13628
mp 11691 12364 13629
* 508 357
* 510 364
+ 13631 13632
* 513 368
* 515 371
+ 13634 13635
+ 13633 13636
+ 13637 9488
* 510 357
* 508 364
+ 13639 13640
* 515 368
* 513 371
+ 13642 13643
+ 13641 13644
+ 13645 9500
= 13638 13646
* 508 368
* 510 371
+ 13648 13649
* 515 357
* 513 364
+ 13651 13652
+ 13650 13653
+ 13654 13636
+ 13655 9506
* 510 368
* 508 371
+ 13657 13658
* 513 357
* 515 364
+ 13660 13661
+ 13659 13662
+ 13663 13644
+ 13664 9511
= 13656 13665
imp 13666 87
imp 13647 13667
imp 13668 87
+ 11650 13645
+ 11658 13637
= 13670 13671
+ 11668 13664
+ 11677 13655
= 13673 13674
imp 13675 87
imp 13672 13676
imp 13677 87
+ 9771 359
+ 360 362
+ 13679 13680
* 508 13681
+ 9763 351
+ 352 354
+ 13683 13684
* 1343 13685
+ 13682 13686
+ 13680 13683
+ 13688 13680
* 510 13689
+ 13684 13679
+ 13691 13684
* 515 13692
+ 13690 13693
+ 13687 13694
+ 11722 13695
* 1343 13681
* 508 13685
+ 13697 13698
* 515 13689
* 510 13692
+ 13700 13701
+ 13699 13702
+ 11714 13703
= 13696 13704
* 508 13689
* 1343 13692
+ 13706 13707
* 515 13681
* 510 13685
+ 13709 13710
+ 13708 13711
+ 13712 13694
+ 11741 13713
* 1343 13689
* 508 13692
+ 13715 13716
* 510 13681
* 515 13685
+ 13718 13719
+ 13717 13720
+ 13721 13702
+ 11732 13722
= 13714 13723
imp 13724 87
imp 13705 13725
imp 13726 87
+ 13703 9488
+ 13695 9500
= 13728 13729
+ 13722 1
+ 13713 9511
= 13731 13732
imp 13733 87
imp 13730 13734
imp 13735 87
imp 13736 11755
imp 13727 13737
+ 9811 353
* 1343 13739
+ 9818 361
* 1345 13741
+ 13740 13742
+ 353 9818
+ 13744 353
* 508 13745
+ 361 9811
+ 13747 361
* 510 13748
+ 13746 13749
+ 13743 13750
+ 11784 13751
* 1345 13739
* 1343 13741
+ 13753 13754
* 510 13745
* 508 13748
+ 13756 13757
+ 13755 13758
+ 11776 13759
= 13752 13760
* 1343 13745
* 1345 13748
+ 13762 13763
* 510 13739
* 508 13741
+ 13765 13766
+ 13764 13767
+ 13768 13750
+ 11803 13769
* 1345 13745
* 1343 13748
+ 13771 13772
* 508 13739
* 510 13741
+ 13774 13775
+ 13773 13776
+ 13777 13758
+ 11794 13778
= 13770 13779
imp 13780 87
imp 13761 13781
imp 13782 87
+ 13759 9488
+ 13751 9500
= 13784 13785
+ 13778 1
+ 13769 5
= 13787 13788
imp 13789 87
imp 13786 13790
imp 13791 87
imp 13792 11817
imp 13783 13793
all 13794
+ 9853 9817
+ 13796 13679
* 1345 13797
+ 9848 9810
+ 13799 13683
* 1340 13800
+ 13798 13801
+ 13679 13799
+ 13803 13679
* 1343 13804
+ 13683 13796
+ 13806 13683
* 508 13807
+ 13805 13808
+ 13802 13809
+ 11847 13810
* 1340 13797
* 1345 13800
+ 13812 13813
* 508 13804
* 1343 13807
+ 13815 13816
+ 13814 13817
+ 11839 13818
= 13811 13819
* 1345 13804
* 1340 13807
+ 13821 13822
* 508 13797
* 1343 13800
+ 13824 13825
+ 13823 13826
+ 13827 13809
+ 11866 13828
* 1340 13804
* 1345 13807
+ 13830 13831
* 1343 13797
* 508 13800
+ 13833 13834
+ 13832 13835
+ 13836 13817
+ 11857 13837
= 13829 13838
imp 13839 87
imp 13820 13840
imp 13841 87
+ 13818 17
+ 13810 9500
= 13843 13844
+ 13837 1
+ 13828 5
= 13846 13847
imp 13848 87
imp 13845 13849
imp 13850 87
imp 13851 11880
imp 13842 13852
all 13853
all 13854
* 1340 9882
* 1338 9886
+ 13856 13857
* 1345 9890
* 1343 9893
+ 13859 13860
+ 13858 13861
+ 11911 13862
* 1338 9882
* 1340 9886
+ 13864 13865
* 1343 9890
* 1345 9893
+ 13867 13868
+ 13866 13869
+ 11903 13870
= 13863 13871
* 1340 9890
* 1338 9893
+ 13873 13874
* 1343 9882
* 1345 9886
+ 13876 13877
+ 13875 13878
+ 13879 13861
+ 11930 13880
* 1338 9890
* 1340 9893
+ 13882 13883
* 1345 9882
* 1343 9886
+ 13885 13886
+ 13884 13887
+ 13888 13869
+ 11921 13889
= 13881 13890
imp 13891 87
imp 13872 13892
imp 13893 87
+ 13870 17
+ 13862 94
= 13895 13896
+ 13889 1
+ 13880 5
= 13898 13899
imp 13900 87
imp 13897 13901
imp 13902 87
imp 13903 11944
imp 13894 13904
all 13905
all 13906
all 13907
+ 2413 9884
+ 13909 13796
* 1338 13910
+ 2425 9880
+ 13912 13799
* 2600 13913
+ 13911 13914
+ 13796 13912
+ 13916 13796
* 1340 13917
+ 13799 13909
+ 13919 13799
* 1345 13920
+ 13918 13921
+ 13915 13922
+ 11976 13923
* 2600 13910
* 1338 13913
+ 13925 13926
* 1345 13917
* 1340 13920
+ 13928 13929
+ 13927 13930
+ 11968 13931
= 13924 13932
+ 11995 214
* 11952 213
* 11956 210
+ 13935 13936
* 11965 198
* 11961 209
+ 13938 13939
+ 13937 13940
+ 13941 11967
* 2600 13917
* 1338 13920
+ 13943 13944
* 1340 13910
* 1345 13913
+ 13946 13947
+ 13945 13948
+ 13949 13930
+ 13942 13950
= 13934 13951
imp 13952 87
imp 13933 13953
imp 13954 87
+ 13931 17
+ 13923 94
= 13956 13957
+ 13950 1
= 13959 460
imp 13960 87
imp 13958 13961
imp 13962 87
+ 13942 5
= 12004 13964
imp 13965 87
imp 12003 13966
imp 13967 87
imp 13963 13968
imp 13955 13969
all 13970
all 13971
all 13972
all 13973
+ 2426 9881
* 2600 13975
+ 2433 9885
* 2598 13977
+ 13976 13978
+ 9881 2433
+ 13980 9881
* 1338 13981
+ 9885 2426
+ 13983 9885
* 1340 13984
+ 13982 13985
+ 13979 13986
+ 12046 13987
* 2598 13975
* 2600 13977
+ 13989 13990
* 1340 13981
* 1338 13984
+ 13992 13993
+ 13991 13994
+ 12038 13995
= 13988 13996
* 12026 209
* 12022 213
+ 13998 13999
* 12031 194
* 12035 198
+ 14001 14002
+ 14000 14003
+ 14004 12045
+ 14005 214
* 12022 209
* 12026 213
+ 14007 14008
* 12035 194
* 12031 198
+ 14010 14011
+ 14009 14012
+ 14013 12037
+ 14014 210
= 14006 14015
imp 14016 87
imp 13997 14017
imp 14018 87
+ 13995 17
+ 13987 94
= 14020 14021
imp 14022 482
imp 14023 87
+ 14005 1
+ 14014 5
= 14025 14026
imp 14027 87
imp 12073 14028
imp 14029 87
imp 14024 14030
imp 14019 14031
all 14032
all 14033
all 14034
all 14035
all 14036
+ 12115 213
* 12103 197
* 12099 194
+ 14039 14040
* 12112 198
* 12108 209
+ 14042 14043
+ 14041 14044
+ 2419 2432
+ 14046 13909
* 2595 14047
+ 2410 2412
+ 14049 13912
* 2598 14050
+ 14048 14051
+ 13909 14049
+ 14053 13909
* 1338 14054
+ 13912 14046
+ 14056 13912
* 2600 14057
+ 14055 14058
+ 14052 14059
+ 14045 14060
= 14038 14061
* 12099 198
* 12103 209
+ 14063 14064
* 12112 197
* 12108 194
+ 14066 14067
+ 14065 14068
+ 14069 12114
+ 14070 214
* 12103 198
* 12099 209
+ 14072 14073
* 12108 197
* 12112 194
+ 14075 14076
+ 14074 14077
+ 14078 14044
+ 14079 210
= 14071 14080
imp 14081 87
imp 14062 14082
imp 14083 87
+ 14060 17
= 14085 480
imp 14086 482
imp 14087 87
+ 14045 94
= 12140 14089
+ 14070 1
+ 14079 5
= 14091 14092
imp 14093 87
imp 14090 14094
imp 14095 87
imp 14088 14096
imp 14084 14097
all 14098
all 14099
all 14100
all 14101
all 14102
all 14103
* 12811 193
* 12807 197
+ 14105 14106
* 12816 194
* 12820 198
+ 14108 14109
+ 14107 14110
+ 14111 213
* 12807 193
* 12811 197
+ 14113 14114
* 12820 194
* 12816 198
+ 14116 14117
+ 14115 14118
+ 14119 209
= 14112 14120
* 12811 194
* 12807 198
+ 14122 14123
* 12820 193
* 12816 197
+ 14125 14126
+ 14124 14127
+ 14128 14110
+ 14129 214
* 12807 194
* 12811 198
+ 14131 14132
* 12816 193
* 12820 197
+ 14134 14135
+ 14133 14136
+ 14137 14118
+ 14138 210
= 14130 14139
imp 14140 87
imp 14121 14141
imp 14142 87
+ 14111 17
+ 14119 94
= 14144 14145
+ 14129 1
+ 14138 5
= 14147 14148
imp 14149 87
imp 14146 14150
imp 14151 87
imp 484 14152
imp 14143 14153
all 14154
all 14155
all 14156
all 14157
all 14158
all 14159
all 14160
* 12910 513
* 12906 193
+ 14162 14163
+ 13083 12102
+ 14165 12110
* 14166 197
* 12916 194
+ 14167 14168
+ 14164 14169
+ 14170 213
* 12906 513
* 12910 193
+ 14172 14173
* 12916 197
* 14166 194
+ 14175 14176
+ 14174 14177
+ 14178 209
= 14171 14179
* 12910 197
* 12906 194
+ 14181 14182
* 12916 513
* 14166 193
+ 14184 14185
+ 14183 14186
+ 14187 14169
+ 14188 214
= 14189 474
imp 14190 87
imp 14180 14191
imp 14192 87
+ 14170 17
+ 14178 94
= 14194 14195
+ 14188 1
= 14197 489
imp 14198 87
imp 14196 14199
imp 14200 87
imp 484 14201
imp 14193 14202
all 14203
all 14204
all 14205
all 14206
all 14207
all 14208
all 14209
all 14210
* 13003 515
* 12999 513
+ 14212 14213
+ 12904 13001
+ 14215 12806
+ 14216 12818
* 14217 193
+ 12997 12908
+ 14219 12810
+ 14220 12814
* 14221 197
+ 14218 14222
+ 14214 14223
+ 14224 213
* 12999 515
* 13003 513
+ 14226 14227
* 14221 193
* 14217 197
+ 14229 14230
+ 14228 14231
+ 14232 209
= 14225 14233
imp 14234 476
imp 14235 87
+ 14224 17
+ 14232 94
= 14237 14238
imp 14239 491
imp 14240 87
imp 484 14241
imp 14236 14242
all 14243
all 14244
all 14245
all 14246
all 14247
all 14248
all 14249
all 14250
all 14251
* 13084 510
* 3543 51
+ 13001 14254
+ 14255 12914
* 14256 515
+ 14253 14257
+ 12997 13081
+ 14259 12905
+ 14260 12914
* 14261 513
+ 14254 13001
+ 14263 12909
+ 14264 13083
* 14265 193
+ 14262 14266
+ 14258 14267
+ 14268 213
= 14269 471
imp 14270 476
imp 14271 87
+ 14268 17
= 14273 486
imp 14274 491
imp 14275 87
imp 484 14276
imp 14272 14277
all 14278
all 14279
all 14280
all 14281
all 14282
all 14283
all 14284
all 14285
all 14286
all 14287
spec 506 11650 2872
spec 14288 11658 14289
spec 14252 11668 14290
spec 14211 11677 14291
spec 14161 13637 14292
spec 14104 13645 14293
spec 14037 13655 14294
spec 13974 13664 14295
spec 13908 9500 14296
spec 13855 9488 14297
spec 13795 9511 14298
spec 13738 9506 14299
+ 360 355
+ 13679 14301
* 508 14302
+ 352 48
+ 13683 14304
* 1343 14305
+ 14303 14306
+ 14301 13683
+ 14308 14301
* 510 14309
+ 14304 13679
+ 14311 14304
* 515 14312
+ 14310 14313
+ 14307 14314
+ 12395 14315
* 1343 14302
* 508 14305
+ 14317 14318
* 515 14309
* 510 14312
+ 14320 14321
+ 14319 14322
+ 12391 14323
= 14316 14324
* 508 14309
* 1343 14312
+ 14326 14327
* 515 14302
* 510 14305
+ 14329 14330
+ 14328 14331
+ 14332 14314
+ 12406 14333
* 1343 14309
* 508 14312
+ 14335 14336
* 510 14302
* 515 14305
+ 14338 14339
+ 14337 14340
+ 14341 14322
+ 12401 14342
= 14334 14343
imp 14344 87
imp 14325 14345
imp 14346 87
+ 9811 356
* 1343 14348
+ 9818 363
* 1345 14350
+ 14349 14351
+ 356 9818
+ 14353 356
* 508 14354
+ 363 9811
+ 14356 363
* 510 14357
+ 14355 14358
+ 14352 14359
+ 12437 14360
* 1345 14348
* 1343 14350
+ 14362 14363
* 510 14354
* 508 14357
+ 14365 14366
+ 14364 14367
+ 12432 14368
= 14361 14369
* 1343 14354
* 1345 14357
+ 14371 14372
* 510 14348
* 508 14350
+ 14374 14375
+ 14373 14376
+ 14377 14359
+ 12450 14378
* 1345 14354
* 1343 14357
+ 14380 14381
* 508 14348
* 510 14350
+ 14383 14384
+ 14382 14385
+ 14386 14367
+ 12444 14387
= 14379 14388
imp 14389 87
imp 14370 14390
imp 14391 87
all 14392
+ 9853 352
+ 14394 356
* 1345 14395
+ 9848 360
+ 14397 363
* 1340 14398
+ 14396 14399
+ 356 14397
+ 14401 356
* 1343 14402
+ 363 14394
+ 14404 363
* 508 14405
+ 14403 14406
+ 14400 14407
+ 12486 14408
* 1340 14395
* 1345 14398
+ 14410 14411
* 508 14402
* 1343 14405
+ 14413 14414
+ 14412 14415
+ 12479 14416
= 14409 14417
* 1345 14402
* 1340 14405
+ 14419 14420
* 508 14395
* 1343 14398
+ 14422 14423
+ 14421 14424
+ 14425 14407
+ 12503 14426
* 1340 14402
* 1345 14405
+ 14428 14429
* 1343 14395
* 508 14398
+ 14431 14432
+ 14430 14433
+ 14434 14415
+ 12495 14435
= 14427 14436
imp 14437 87
imp 14418 14438
imp 14439 87
all 14440
all 14441
* 1340 357
* 1338 364
+ 14443 14444
* 1345 368
* 1343 371
+ 14446 14447
+ 14445 14448
+ 12536 14449
* 1338 357
* 1340 364
+ 14451 14452
* 1343 368
* 1345 371
+ 14454 14455
+ 14453 14456
+ 12528 14457
= 14450 14458
* 1340 368
* 1338 371
+ 14460 14461
* 1343 357
* 1345 364
+ 14463 14464
+ 14462 14465
+ 14466 14448
+ 12555 14467
* 1338 368
* 1340 371
+ 14469 14470
* 1345 357
* 1343 364
+ 14472 14473
+ 14471 14474
+ 14475 14456
+ 12546 14476
= 14468 14477
imp 14478 87
imp 14459 14479
imp 14480 87
all 14481
all 14482
all 14483
+ 11758 9632
+ 11955 14485
* 14486 94
+ 11821 9426
+ 11951 14488
* 14489 17
+ 14487 14490
* 2600 214
+ 11885 14492
+ 14493 11822
+ 14494 14488
* 14495 5
+ 11950 9703
+ 14497 11826
+ 14498 14485
* 14499 1
+ 14496 14500
+ 14491 14501
* 1338 13510
* 2600 13515
+ 14503 14504
* 1340 13522
* 1345 13529
+ 14506 14507
+ 14505 14508
+ 14502 14509
* 14489 94
* 14486 17
+ 14511 14512
* 14499 5
* 14495 1
+ 14514 14515
+ 14513 14516
* 2600 13510
* 1338 13515
+ 14518 14519
* 1345 13522
* 1340 13529
+ 14521 14522
+ 14520 14523
+ 14517 14524
= 14510 14525
* 14486 5
* 14489 1
+ 14527 14528
* 14499 94
* 14495 17
+ 14530 14531
+ 14529 14532
+ 14533 14501
* 1338 13522
* 2600 13529
+ 14535 14536
* 1345 13510
* 1340 13515
+ 14538 14539
+ 14537 14540
+ 14541 14508
+ 14534 14542
* 14489 5
* 14486 1
+ 14544 14545
* 14495 94
* 14499 17
+ 14547 14548
+ 14546 14549
+ 14550 14516
* 2600 13522
* 1338 13529
+ 14552 14553
* 1340 13510
* 1345 13515
+ 14555 14556
+ 14554 14557
+ 14558 14523
+ 14551 14559
= 14543 14560
imp 14561 87
imp 14526 14562
imp 14563 87
all 14564
all 14565
all 14566
all 14567
+ 12025 9704
* 14569 94
+ 12021 9697
* 14571 17
+ 14570 14572
* 2598 214
+ 10369 14574
+ 14575 11886
+ 14576 9697
* 14577 5
* 2598 210
+ 14579 14492
+ 14580 11890
+ 14581 9704
* 14582 1
+ 14578 14583
+ 14573 14584
* 2600 13542
* 2598 13545
+ 14586 14587
* 1338 13550
* 1340 13555
+ 14589 14590
+ 14588 14591
+ 14585 14592
* 14571 94
* 14569 17
+ 14594 14595
* 14582 5
* 14577 1
+ 14597 14598
+ 14596 14599
* 2598 13542
* 2600 13545
+ 14601 14602
* 1340 13550
* 1338 13555
+ 14604 14605
+ 14603 14606
+ 14600 14607
= 14593 14608
* 14569 5
* 14571 1
+ 14610 14611
* 14582 94
* 14577 17
+ 14613 14614
+ 14612 14615
+ 14616 14584
* 2600 13550
* 2598 13555
+ 14618 14619
* 1340 13542
* 1338 13545
+ 14621 14622
+ 14620 14623
+ 14624 14591
+ 14617 14625
* 14571 5
* 14569 1
+ 14627 14628
* 14577 94
* 14582 17
+ 14630 14631
+ 14629 14632
+ 14633 14599
* 2598 13550
* 2600 13555
+ 14635 14636
* 1338 13542
* 1340 13545
+ 14638 14639
+ 14637 14640
+ 14641 14606
+ 14634 14642
= 14626 14643
imp 14644 87
imp 14609 14645
imp 14646 87
all 14647
all 14648
all 14649
all 14650
all 14651
+ 12097 10452
+ 9696 14492
+ 14653 14654
* 14655 94
* 2595 213
+ 12024 14657
+ 10369 9703
+ 14658 14659
* 14660 17
+ 14656 14661
* 2595 214
+ 14579 14663
+ 11889 9756
+ 14664 14665
+ 14666 14659
* 14667 5
* 2595 210
+ 14669 14574
+ 11954 9691
+ 14670 14671
+ 14672 14654
* 14673 1
+ 14668 14674
+ 14662 14675
* 2598 13569
* 2595 13574
+ 14677 14678
* 2600 13581
* 1338 13588
+ 14680 14681
+ 14679 14682
+ 14676 14683
* 14660 94
* 14655 17
+ 14685 14686
* 14673 5
* 14667 1
+ 14688 14689
+ 14687 14690
* 2595 13569
* 2598 13574
+ 14692 14693
* 1338 13581
* 2600 13588
+ 14695 14696
+ 14694 14697
+ 14691 14698
= 14684 14699
* 14655 5
* 14660 1
+ 14701 14702
* 14673 94
* 14667 17
+ 14704 14705
+ 14703 14706
+ 14707 14675
* 2598 13581
* 2595 13588
+ 14709 14710
* 1338 13569
* 2600 13574
+ 14712 14713
+ 14711 14714
+ 14715 14682
+ 14708 14716
* 14660 5
* 14655 1
+ 14718 14719
* 14667 94
* 14673 17
+ 14721 14722
+ 14720 14723
+ 14724 14690
* 2595 13581
* 2598 13588
+ 14726 14727
* 2600 13569
* 1338 13574
+ 14729 14730
+ 14728 14731
+ 14732 14697
+ 14725 14733
= 14717 14734
imp 14735 87
imp 14700 14736
imp 14737 87
all 14738
all 14739
all 14740
all 14741
all 14742
all 14743
* 2593 209
+ 14745 14657
+ 14746 14575
* 14747 94
* 2593 213
+ 10532 14749
+ 14750 14580
* 14751 17
+ 14748 14752
* 2593 214
+ 14669 14754
+ 14755 10453
+ 14756 14580
* 14757 5
* 2593 210
+ 14759 14663
+ 14760 10446
+ 14761 14575
* 14762 1
+ 14758 14763
+ 14753 14764
* 2595 601
* 2593 606
+ 14766 14767
* 2598 616
* 2600 625
+ 14769 14770
+ 14768 14771
+ 14765 14772
* 14751 94
* 14747 17
+ 14774 14775
* 14762 5
* 14757 1
+ 14777 14778
+ 14776 14779
* 2593 601
* 2595 606
+ 14781 14782
* 2600 616
* 2598 625
+ 14784 14785
+ 14783 14786
+ 14780 14787
= 14773 14788
* 14747 5
* 14751 1
+ 14790 14791
* 14762 94
* 14757 17
+ 14793 14794
+ 14792 14795
+ 14796 14764
* 2595 616
* 2593 625
+ 14798 14799
* 2600 601
* 2598 606
+ 14801 14802
+ 14800 14803
+ 14804 14771
+ 14797 14805
* 14751 5
* 14747 1
+ 14807 14808
* 14757 94
* 14762 17
+ 14810 14811
+ 14809 14812
+ 14813 14779
* 2593 616
* 2595 625
+ 14815 14816
* 2598 601
* 2600 606
+ 14818 14819
+ 14817 14820
+ 14821 14786
+ 14814 14822
= 14806 14823
imp 14824 87
imp 14789 14825
imp 14826 87
all 14827
all 14828
all 14829
all 14830
all 14831
all 14832
all 14833
* 3351 209
+ 14835 14749
+ 228 14663
+ 14836 14837
* 14838 94
* 3351 213
+ 14745 14840
+ 14669 246
+ 14841 14842
* 14843 17
+ 14839 14844
* 3351 214
+ 14759 14846
+ 252 14657
+ 14847 14848
+ 14849 14842
* 14850 5
* 3351 210
+ 14852 14754
+ 10532 236
+ 14853 14854
+ 14855 14837
* 14856 1
+ 14851 14857
+ 14845 14858
* 3351 606
+ 14781 14860
+ 14798 1057
+ 14861 14862
+ 14859 14863
* 14843 94
* 14838 17
+ 14865 14866
* 14856 5
* 14850 1
+ 14868 14869
+ 14867 14870
* 3351 601
+ 14872 14767
+ 1071 14816
+ 14873 14874
+ 14871 14875
= 14864 14876
* 14838 5
* 14843 1
+ 14878 14879
* 14856 94
* 14850 17
+ 14881 14882
+ 14880 14883
+ 14884 14858
* 3351 625
+ 14815 14886
+ 1088 14782
+ 14887 14888
+ 14889 14862
+ 14885 14890
* 14843 5
* 14838 1
+ 14892 14893
* 14850 94
* 14856 17
+ 14895 14896
+ 14894 14897
+ 14898 14870
* 3351 616
+ 14900 14799
+ 14766 1106
+ 14901 14902
+ 14903 14874
+ 14899 14904
= 14891 14905
imp 14906 87
imp 14877 14907
imp 14908 87
all 14909
all 14910
all 14911
all 14912
all 14913
all 14914
all 14915
all 14916
* 3449 209
+ 14918 14840
+ 14919 230
* 14920 94
* 3449 213
+ 14835 14922
+ 14923 247
* 14924 17
+ 14921 14925
* 3449 214
+ 14852 14927
+ 14928 254
+ 14929 247
* 14930 5
* 3449 210
+ 14932 14846
+ 14933 237
+ 14934 230
* 14935 1
+ 14931 14936
+ 14926 14937
* 3449 606
+ 14872 14939
+ 14940 1058
+ 14938 14941
* 14924 94
* 14920 17
+ 14943 14944
* 14935 5
* 14930 1
+ 14946 14947
+ 14945 14948
* 3449 601
+ 14950 14860
+ 14951 1073
+ 14949 14952
= 14942 14953
* 14920 5
* 14924 1
+ 14955 14956
* 14935 94
* 14930 17
+ 14958 14959
+ 14957 14960
+ 14961 14937
* 3449 625
+ 14900 14963
+ 14964 1090
+ 14965 1058
+ 14962 14966
* 14924 5
* 14920 1
+ 14968 14969
* 14930 94
* 14935 17
+ 14971 14972
+ 14970 14973
+ 14974 14948
* 3449 616
+ 14976 14886
+ 14977 1107
+ 14978 1073
+ 14975 14979
= 14967 14980
imp 14981 87
imp 14954 14982
imp 14983 87
all 14984
all 14985
all 14986
all 14987
all 14988
all 14989
all 14990
all 14991
all 14992
* 3543 209
+ 14994 226
+ 14995 230
* 14996 94
* 3543 213
+ 242 14998
+ 14999 247
* 15000 17
+ 14997 15001
* 3543 214
+ 249 15003
+ 15004 254
+ 15005 247
* 15006 5
* 3543 210
+ 15008 233
+ 15009 237
+ 15010 230
* 15011 1
+ 15007 15012
+ 15002 15013
* 3543 606
+ 1053 15015
+ 15016 1058
+ 15014 15017
* 15000 94
* 14996 17
+ 15019 15020
* 15011 5
* 15006 1
+ 15022 15023
+ 15021 15024
* 3543 601
+ 15026 1069
+ 15027 1073
+ 15025 15028
= 15018 15029
* 14996 5
* 15000 1
+ 15031 15032
* 15011 94
* 15006 17
+ 15034 15035
+ 15033 15036
+ 15037 15013
* 3543 625
+ 1085 15039
+ 15040 1090
+ 15041 1058
+ 15038 15042
* 15000 5
* 14996 1
+ 15044 15045
* 15006 94
* 15011 17
+ 15047 15048
+ 15046 15049
+ 15050 15024
* 3543 616
+ 15052 1103
+ 15053 1107
+ 15054 1073
+ 15051 15055
= 15043 15056
imp 15057 87
imp 15030 15058
imp 15059 87
all 15060
all 15061
all 15062
all 15063
all 15064
all 15065
all 15066
all 15067
all 15068
all 15069
spec 1125 508 2872
spec 15070 510 15071
spec 14993 515 15072
spec 14917 513 15073
spec 14834 0 15074
spec 14744 51 15075
spec 14652 51 15076
spec 14568 0 15077
spec 14484 94 15078
spec 14442 17 15079
spec 14393 5 15080
spec 14347 1 15081
mp 13678 14300 15082
+ 1161 9488
+ 1169 9500
= 15084 15085
+ 1179 9506
+ 1188 9511
= 15087 15088
imp 15089 87
imp 15086 15090
imp 15091 87
+ 13637 1169
+ 13645 1161
= 15093 15094
+ 13655 1188
+ 13664 1179
= 15096 15097
imp 15098 87
imp 15095 15099
imp 15100 87
+ 2113 9705
+ 1156 1166
+ 15102 15103
+ 13703 15104
* 1343 198
+ 15106 1155
+ 1185 1181
+ 15107 15108
+ 13695 15109
= 15105 15110
+ 2090 1163
+ 9639 15112
+ 15113 15103
+ 13722 15114
+ 2104 1175
+ 9634 15116
+ 15117 15108
+ 13713 15118
= 15115 15119
imp 15120 87
imp 15111 15121
imp 15122 87
+ 15109 9488
+ 15104 9500
= 15124 15125
+ 15118 1
+ 15114 9511
= 15127 15128
imp 15129 87
imp 15126 15130
imp 15131 87
imp 15132 13736
imp 15123 15133
* 1343 194
+ 15135 10371
+ 15136 1157
+ 13759 15137
* 1345 194
+ 15139 15106
+ 15140 1165
+ 13751 15141
= 15138 15142
+ 9706 2114
+ 15144 1157
+ 13778 15145
+ 9699 2105
+ 15147 1165
+ 13769 15148
= 15146 15149
imp 15150 87
imp 15143 15151
imp 15152 87
+ 15141 9488
+ 15137 9500
= 15154 15155
+ 15148 1
+ 15145 5
= 15157 15158
imp 15159 87
imp 15156 15160
imp 15161 87
imp 15162 13792
imp 15153 15163
all 15164
* 1345 197
+ 15166 10454
+ 15167 15107
+ 13818 15168
* 1340 197
+ 15170 15139
+ 15171 15102
+ 13810 15172
= 15169 15173
+ 2095 15135
+ 10372 15175
+ 15176 15107
+ 13837 15177
* 1343 197
+ 15179 2103
+ 9759 15180
+ 15181 15102
+ 13828 15182
= 15178 15183
imp 15184 87
imp 15174 15185
imp 15186 87
+ 15172 17
+ 15168 9500
= 15188 15189
+ 15182 1
+ 15177 5
= 15191 15192
imp 15193 87
imp 15190 15194
imp 15195 87
imp 15196 13851
imp 15187 15197
all 15198
all 15199
* 1340 193
+ 15201 10534
+ 15202 15140
+ 13870 15203
* 1338 193
+ 15205 15170
+ 15206 15136
+ 13862 15207
= 15204 15208
* 1343 193
+ 15210 15166
+ 10455 15211
+ 15212 15140
+ 13889 15213
* 1345 193
+ 15215 15179
+ 10448 15216
+ 15217 15136
+ 13880 15218
= 15214 15219
imp 15220 87
imp 15209 15221
imp 15222 87
+ 15207 17
+ 15203 94
= 15224 15225
+ 15218 1
+ 15213 5
= 15227 15228
imp 15229 87
imp 15226 15230
imp 15231 87
imp 15232 13903
imp 15223 15233
all 15234
all 15235
all 15236
* 1338 513
+ 15238 10613
+ 15239 15171
+ 13931 15240
* 2600 513
+ 15242 15205
+ 15243 15167
+ 13923 15244
= 15241 15245
+ 13950 214
* 1338 13917
* 2600 13920
+ 15248 15249
* 1345 13910
* 1340 13913
+ 15251 15252
+ 15250 15253
+ 15254 13922
* 1340 513
+ 15256 15215
+ 10528 15257
+ 15258 15167
+ 15255 15259
= 15247 15260
imp 15261 87
imp 15246 15262
imp 15263 87
+ 15244 17
+ 15240 94
= 15265 15266
+ 15259 1
= 15268 460
imp 15269 87
imp 15267 15270
imp 15271 87
+ 15255 5
= 13959 15273
imp 15274 87
imp 13958 15275
imp 15276 87
imp 15272 15277
imp 15264 15278
all 15279
all 15280
all 15281
all 15282
* 2600 515
+ 15284 10677
+ 15285 15206
+ 13995 15286
* 2598 515
+ 15288 15242
+ 15289 15202
+ 13987 15290
= 15287 15291
* 2598 13981
* 2600 13984
+ 15293 15294
* 1338 13975
* 1340 13977
+ 15296 15297
+ 15295 15298
+ 15299 13994
+ 15300 214
* 2600 13981
* 2598 13984
+ 15302 15303
* 1340 13975
* 1338 13977
+ 15305 15306
+ 15304 15307
+ 15308 13986
+ 15309 210
= 15301 15310
imp 15311 87
imp 15292 15312
imp 15313 87
+ 15290 17
+ 15286 94
= 15315 15316
imp 15317 482
imp 15318 87
+ 15300 1
+ 15309 5
= 15320 15321
imp 15322 87
imp 14022 15323
imp 15324 87
imp 15319 15325
imp 15314 15326
all 15327
all 15328
all 15329
all 15330
all 15331
+ 14060 213
* 2598 14047
* 2595 14050
+ 15334 15335
* 2600 14054
* 1338 14057
+ 15337 15338
+ 15336 15339
* 2595 510
+ 15341 15288
+ 15342 15239
+ 15340 15343
= 15333 15344
* 2595 14054
* 2598 14057
+ 15346 15347
* 2600 14047
* 1338 14050
+ 15349 15350
+ 15348 15351
+ 15352 14059
+ 15353 214
* 2598 14054
* 2595 14057
+ 15355 15356
* 1338 14047
* 2600 14050
+ 15358 15359
+ 15357 15360
+ 15361 15339
+ 15362 210
= 15354 15363
imp 15364 87
imp 15345 15365
imp 15366 87
+ 15343 17
= 15368 480
imp 15369 482
imp 15370 87
+ 15340 94
= 14085 15372
+ 15353 1
+ 15362 5
= 15374 15375
imp 15376 87
imp 15373 15377
imp 15378 87
imp 15371 15379
imp 15367 15380
all 15381
all 15382
all 15383
all 15384
all 15385
all 15386
+ 2411 2426
* 2593 15388
+ 2420 2433
* 2595 15390
+ 15389 15391
+ 2426 2420
+ 15393 2426
* 2600 15394
+ 2433 2411
+ 15396 2433
* 2598 15397
+ 15395 15398
+ 15392 15399
+ 15400 213
* 2595 15388
* 2593 15390
+ 15402 15403
* 2598 15394
* 2600 15397
+ 15405 15406
+ 15404 15407
+ 15408 209
= 15401 15409
* 2593 15394
* 2595 15397
+ 15411 15412
* 2598 15388
* 2600 15390
+ 15414 15415
+ 15413 15416
+ 15417 15399
+ 15418 214
* 2595 15394
* 2593 15397
+ 15420 15421
* 2600 15388
* 2598 15390
+ 15423 15424
+ 15422 15425
+ 15426 15407
+ 15427 210
= 15419 15428
imp 15429 87
imp 15410 15430
imp 15431 87
+ 15400 17
+ 15408 94
= 15433 15434
+ 15418 1
+ 15427 5
= 15436 15437
imp 15438 87
imp 15435 15439
imp 15440 87
imp 484 15441
imp 15432 15442
all 15443
all 15444
all 15445
all 15446
all 15447
all 15448
all 15449
+ 2668 2418
+ 15451 14046
* 3351 15452
+ 2680 2409
+ 15454 14049
* 2593 15455
+ 15453 15456
+ 14046 15454
+ 15458 14046
* 2598 15459
+ 14049 15451
+ 15461 14049
* 2595 15462
+ 15460 15463
+ 15457 15464
+ 15465 213
* 2593 15452
* 3351 15455
+ 15467 15468
* 2595 15459
* 2598 15462
+ 15470 15471
+ 15469 15472
+ 15473 209
= 15466 15474
* 3351 15459
* 2593 15462
+ 15476 15477
* 2595 15452
* 2598 15455
+ 15479 15480
+ 15478 15481
+ 15482 15464
+ 15483 214
= 15484 474
imp 15485 87
imp 15475 15486
imp 15487 87
+ 15465 17
+ 15473 94
= 15489 15490
+ 15483 1
= 15492 489
imp 15493 87
imp 15491 15494
imp 15495 87
imp 484 15496
imp 15488 15497
all 15498
all 15499
all 15500
all 15501
all 15502
all 15503
all 15504
all 15505
+ 2681 2411
* 3449 15507
+ 2688 2420
* 3351 15509
+ 15508 15510
+ 2411 2688
+ 15512 2411
* 2595 15513
+ 2420 2681
+ 15515 2420
* 2593 15516
+ 15514 15517
+ 15511 15518
+ 15519 213
* 3351 15507
* 3449 15509
+ 15521 15522
* 2593 15513
* 2595 15516
+ 15524 15525
+ 15523 15526
+ 15527 209
= 15520 15528
imp 15529 476
imp 15530 87
+ 15519 17
+ 15527 94
= 15532 15533
imp 15534 491
imp 15535 87
imp 484 15536
imp 15531 15537
all 15538
all 15539
all 15540
all 15541
all 15542
all 15543
all 15544
all 15545
all 15546
+ 10104 15451
* 3543 15548
+ 10100 15454
* 3449 15550
+ 15549 15551
+ 15451 10100
+ 15553 15451
* 2593 15554
+ 15454 10104
+ 15556 15454
* 3351 15557
+ 15555 15558
+ 15552 15559
+ 15560 213
= 15561 471
imp 15562 476
imp 15563 87
+ 15560 17
= 15565 486
imp 15566 491
imp 15567 87
imp 484 15568
imp 15564 15569
all 15570
all 15571
all 15572
all 15573
all 15574
all 15575
all 15576
all 15577
all 15578
all 15579
spec 506 13637 2872
spec 15580 13645 15581
spec 15547 13655 15582
spec 15506 13664 15583
spec 15450 1161 15584
spec 15387 1169 15585
spec 15332 1179 15586
spec 15283 1188 15587
spec 15237 9500 15588
spec 15200 9488 15589
spec 15165 9511 15590
spec 15134 9506 15591
+ 508 510
+ 510 508
= 15593 15594
+ 515 513
+ 513 515
= 15596 15597
imp 15598 87
imp 15595 15599
imp 15600 87
+ 1343 508
+ 508 1343
= 15602 15603
+ 510 515
+ 515 510
= 15605 15606
imp 15607 87
imp 15604 15608
imp 15609 87
+ 13681 209
+ 13685 198
= 15611 15612
+ 13689 1
+ 13692 213
= 15614 15615
imp 15616 87
imp 15613 15617
imp 15618 87
+ 1156 516
+ 15102 15620
+ 13703 15621
+ 1185 530
+ 15107 15623
+ 13695 15624
= 15622 15625
+ 1164 1354
+ 15627 15112
+ 15628 15620
+ 13722 15629
+ 9397 539
+ 15631 15116
+ 15632 15623
+ 13713 15633
= 15630 15634
imp 15635 87
imp 15626 15636
imp 15637 87
imp 15619 15638
imp 15610 15639
+ 1345 1343
+ 1343 1345
= 15641 15642
imp 15595 87
imp 15643 15644
imp 15645 87
+ 13739 198
+ 13741 194
= 15647 15648
+ 13745 1
+ 13748 5
= 15650 15651
imp 15652 87
imp 15649 15653
imp 15654 87
+ 15136 531
+ 13759 15656
+ 15140 540
+ 13751 15658
= 15657 15659
+ 1347 2114
+ 15661 531
+ 13778 15662
+ 1355 2105
+ 15664 540
+ 13769 15665
= 15663 15666
imp 15667 87
imp 15660 15668
imp 15669 87
imp 15655 15670
imp 15646 15671
all 15672
+ 1340 1345
+ 1345 1340
= 15674 15675
imp 15604 87
imp 15676 15677
imp 15678 87
+ 13797 17
+ 13800 197
= 15680 15681
+ 13804 1
+ 13807 5
= 15683 15684
imp 15685 87
imp 15682 15686
imp 15687 87
+ 15166 1341
+ 15689 7276
+ 13818 15690
+ 15170 1372
+ 15692 7281
+ 13810 15693
= 15691 15694
+ 2095 1363
+ 7869 15696
+ 15697 7276
+ 13837 15698
+ 15179 521
+ 7865 15700
+ 15701 7281
+ 13828 15702
= 15699 15703
imp 15704 87
imp 15695 15705
imp 15706 87
imp 15688 15707
imp 15679 15708
all 15709
all 15710
+ 1338 1340
+ 1340 1338
= 15712 15713
imp 15643 87
imp 15714 15715
imp 15716 87
+ 9882 17
+ 9886 94
= 15718 15719
+ 9890 1
+ 9893 5
= 15721 15722
imp 15723 87
imp 15720 15724
imp 15725 87
+ 13870 1356
+ 13862 1348
= 15727 15728
+ 13889 1375
+ 13880 1366
= 15730 15731
imp 15732 87
imp 15729 15733
imp 15734 87
imp 15726 15735
imp 15717 15736
all 15737
all 15738
all 15739
+ 2600 1338
+ 1338 2600
= 15741 15742
imp 15676 87
imp 15743 15744
imp 15745 87
+ 13910 17
+ 13913 94
= 15747 15748
+ 13917 1
= 15750 460
imp 15751 87
imp 15749 15752
imp 15753 87
+ 13928 9632
+ 13927 15755
+ 7961 7865
+ 15756 15757
+ 13918 9426
+ 13915 15759
+ 7956 7869
+ 15760 15761
= 15758 15762
+ 13943 9703
+ 15764 13948
+ 15765 15755
+ 7973 7861
+ 15767 7865
+ 15766 15768
+ 15248 14492
+ 15770 15253
+ 15771 15759
+ 7967 7858
+ 15773 7869
+ 15772 15774
= 15769 15775
imp 15776 87
imp 15763 15777
imp 15778 87
imp 15754 15779
imp 15746 15780
all 15781
all 15782
all 15783
all 15784
+ 2598 2600
+ 2600 2598
= 15786 15787
imp 15714 87
imp 15788 15789
imp 15790 87
+ 13975 17
+ 13977 94
= 15792 15793
imp 15794 482
imp 15795 87
+ 13991 9704
+ 8022 1361
+ 15797 15798
+ 13979 9697
+ 8018 1370
+ 15800 15801
= 15799 15802
+ 14580 15298
+ 15804 9704
+ 8032 1352
+ 15806 1361
+ 15805 15807
+ 14575 15307
+ 15809 9697
+ 8027 1342
+ 15811 1370
+ 15810 15812
= 15808 15813
imp 15814 87
imp 15803 15815
imp 15816 87
imp 15796 15817
imp 15791 15818
all 15819
all 15820
all 15821
all 15822
all 15823
+ 2595 2598
+ 2598 2595
= 15825 15826
imp 15743 87
imp 15827 15828
imp 15829 87
+ 14047 17
= 15831 480
imp 15832 482
imp 15833 87
+ 14048 10452
+ 15835 14654
+ 8017 8079
+ 15837 7967
+ 15836 15838
+ 15334 14657
+ 15840 14659
+ 8075 8021
+ 15842 7973
+ 15841 15843
= 15839 15844
+ 15349 9691
+ 14670 15846
+ 15847 14654
+ 8026 8089
+ 15849 7961
+ 15850 7967
+ 15848 15851
+ 15358 9756
+ 14664 15853
+ 15854 14659
+ 8084 8031
+ 15856 7956
+ 15857 7973
+ 15855 15858
= 15852 15859
imp 15860 87
imp 15845 15861
imp 15862 87
imp 15834 15863
imp 15830 15864
all 15865
all 15866
all 15867
all 15868
all 15869
all 15870
+ 2593 2595
+ 2595 2593
= 15872 15873
imp 15788 87
imp 15874 15875
imp 15876 87
* 2593 17
+ 8075 15878
+ 15879 8027
+ 14747 15880
* 2593 94
+ 15882 8079
+ 15883 8032
+ 14751 15884
= 15881 15885
* 2593 1
+ 8084 15887
+ 15888 8022
+ 15889 8027
+ 14762 15890
* 2593 5
+ 15892 8089
+ 15893 8018
+ 15894 8032
+ 14757 15895
= 15891 15896
imp 15897 87
imp 15886 15898
imp 15899 87
imp 484 15900
imp 15877 15901
all 15902
all 15903
all 15904
all 15905
all 15906
all 15907
all 15908
+ 3351 2593
+ 2593 3351
= 15910 15911
+ 2595 198
= 15913 15826
imp 15914 87
imp 15912 15915
imp 15916 87
+ 14836 14664
* 3351 17
+ 15882 15919
+ 8084 687
+ 15920 15921
+ 15918 15922
+ 14841 14670
* 3351 94
+ 15925 15878
+ 694 8089
+ 15926 15927
+ 15924 15928
= 15923 15929
+ 10532 10452
+ 14853 15931
+ 15932 14664
* 3351 1
+ 15892 15934
+ 298 8079
+ 15935 15936
+ 15937 15921
+ 15933 15938
+ 10445 14657
+ 14847 15940
+ 15941 14670
* 3351 5
+ 15943 15887
+ 8075 285
+ 15944 15945
+ 15946 15927
+ 15942 15947
= 15939 15948
imp 15949 87
imp 15930 15950
imp 15951 87
imp 484 15952
imp 15917 15953
all 15954
all 15955
all 15956
all 15957
all 15958
all 15959
all 15960
all 15961
+ 3449 3351
+ 3351 3449
= 15963 15964
+ 2593 198
+ 2595 194
= 15966 15967
imp 15968 87
imp 15965 15969
imp 15970 87
+ 14919 14755
* 3449 17
+ 15925 15973
+ 15974 688
+ 15972 15975
+ 14923 14760
* 3449 94
+ 15978 15919
+ 15979 696
+ 15977 15980
= 15976 15981
+ 14933 14746
+ 15983 14755
* 3449 1
+ 15943 15985
+ 15986 300
+ 15987 688
+ 15984 15988
+ 14928 14750
+ 15990 14760
* 3449 5
+ 15992 15934
+ 15993 286
+ 15994 696
+ 15991 15995
= 15989 15996
imp 15997 87
imp 15982 15998
imp 15999 87
imp 484 16000
imp 15971 16001
all 16002
all 16003
all 16004
all 16005
all 16006
all 16007
all 16008
all 16009
all 16010
+ 3543 197
+ 3449 3543
= 16012 16013
+ 3351 198
+ 2593 194
= 16015 16016
imp 16017 87
imp 16014 16018
imp 16019 87
+ 14994 14922
+ 16021 14847
* 3543 17
+ 683 16023
+ 16024 688
+ 16022 16025
+ 14918 14998
+ 16027 14853
* 3543 94
+ 16029 692
+ 16030 696
+ 16028 16031
= 16026 16032
+ 15008 14927
+ 16034 14836
+ 16035 14847
* 3543 1
+ 700 16037
+ 16038 300
+ 16039 688
+ 16036 16040
+ 14932 15003
+ 16042 14841
+ 16043 14853
* 3543 5
+ 16045 707
+ 16046 286
+ 16047 696
+ 16044 16048
= 16041 16049
imp 16050 87
imp 16033 16051
imp 16052 87
imp 484 16053
imp 16020 16054
all 16055
all 16056
all 16057
all 16058
all 16059
all 16060
all 16061
all 16062
all 16063
all 16064
+ 4545 197
+ 3543 193
= 16066 16067
+ 3449 198
+ 3351 194
= 16069 16070
imp 16071 87
imp 16068 16072
imp 16073 87
* 4545 209
+ 16075 14998
+ 16076 14928
+ 16077 689
* 4545 213
+ 14994 16079
+ 16080 14933
+ 16081 697
= 16078 16082
* 4545 210
+ 16084 15003
+ 16085 14919
+ 16086 14928
+ 16087 704
* 4545 214
+ 15008 16089
+ 16090 14923
+ 16091 14933
+ 16092 710
= 16088 16093
imp 16094 87
imp 16083 16095
imp 16096 87
imp 484 16097
imp 16074 16098
all 16099
all 16100
all 16101
all 16102
all 16103
all 16104
all 16105
all 16106
all 16107
all 16108
all 16109
+ 4639 197
+ 4545 193
= 16111 16112
+ 3543 198
= 16114 1150
imp 16115 87
imp 16113 16116
imp 16117 87
* 4639 209
+ 16119 16079
+ 1158 15003
+ 16120 16121
+ 16122 689
* 4639 213
+ 16075 16124
+ 15008 1167
+ 16125 16126
+ 16127 697
= 16123 16128
* 4639 210
+ 16130 16089
+ 14994 1176
+ 16131 16132
+ 16133 16121
+ 16134 704
* 4639 214
+ 16084 16136
+ 1184 14998
+ 16137 16138
+ 16139 16126
+ 16140 710
= 16135 16141
imp 16142 87
imp 16129 16143
imp 16144 87
imp 484 16145
imp 16118 16146
all 16147
all 16148
all 16149
all 16150
all 16151
all 16152
all 16153
all 16154
all 16155
all 16156
all 16157
all 16158
+ 4738 197
+ 4639 193
= 16160 16161
imp 16162 1152
imp 16163 87
* 4738 209
+ 16165 16124
+ 16166 1160
+ 16167 689
* 4738 213
+ 16119 16169
+ 16170 1168
+ 16171 697
= 16168 16172
* 4738 210
+ 16174 16136
+ 16175 1177
+ 16176 1160
+ 16177 704
* 4738 214
+ 16130 16179
+ 16180 1186
+ 16181 1168
+ 16182 710
= 16178 16183
imp 16184 87
imp 16173 16185
imp 16186 87
imp 484 16187
imp 16164 16188
all 16189
all 16190
all 16191
all 16192
all 16193
all 16194
all 16195
all 16196
all 16197
all 16198
all 16199
all 16200
all 16201
+ 4834 197
= 16203 1147
imp 16204 1152
imp 16205 87
* 4834 209
+ 16207 1156
+ 16208 1160
+ 16209 689
* 4834 213
+ 1163 16211
+ 16212 1168
+ 16213 697
= 16210 16214
* 4834 210
+ 16216 1173
+ 16217 1177
+ 16218 1160
+ 16219 704
* 4834 214
+ 1181 16221
+ 16222 1186
+ 16223 1168
+ 16224 710
= 16220 16225
imp 16226 87
imp 16215 16227
imp 16228 87
imp 484 16229
imp 16206 16230
all 16231
all 16232
all 16233
all 16234
all 16235
all 16236
all 16237
all 16238
all 16239
all 16240
all 16241
all 16242
all 16243
all 16244
spec 1210 508 2872
spec 16245 510 16246
spec 16202 515 16247
spec 16159 513 16248
spec 16110 508 16249
spec 16065 510 16250
spec 16011 515 16251
spec 15962 513 16252
spec 15909 357 16253
spec 15871 364 16254
spec 15824 368 16255
spec 15785 371 16256
spec 15740 209 16257
spec 15711 213 16258
spec 15673 210 16259
spec 15640 214 16260
+ 510 1
+ 1 510
= 16262 16263
imp 16264 87
imp 15604 16265
imp 16266 87
imp 15643 1262
imp 16268 87
all 16269
+ 1340 17
+ 17 1340
= 16271 16272
imp 16273 1262
imp 16274 87
all 16275
all 16276
spec 1267 508 2872
spec 16277 510 16278
spec 16270 515 16279
spec 16267 513 16280
mp 15601 16261 16281
mp 419 16282 2872
mp 15101 15592 16283
+ 0 9488
+ 51 9500
= 16285 16286
+ 51 9506
+ 0 9511
= 16288 16289
imp 16290 87
imp 16287 16291
imp 16292 87
+ 1161 51
+ 1169 0
= 16294 16295
+ 1179 0
+ 1188 51
= 16297 16298
imp 16299 87
imp 16296 16300
imp 16301 87
+ 15109 51
+ 15104 0
= 16303 16304
+ 15118 0
+ 15114 51
= 16306 16307
imp 16308 87
imp 16305 16309
imp 16310 87
+ 51 1
= 16312 16289
imp 16313 87
imp 16287 16314
imp 16315 87
imp 16316 15132
imp 16311 16317
+ 15141 51
+ 15137 0
= 16319 16320
+ 15148 0
+ 15145 51
= 16322 16323
imp 16324 87
imp 16321 16325
imp 16326 87
+ 0 5
= 16312 16328
imp 16329 87
imp 16287 16330
imp 16331 87
imp 16332 15162
imp 16327 16333
all 16334
+ 15172 51
+ 15168 0
= 16336 16337
+ 15182 0
+ 15177 51
= 16339 16340
imp 16341 87
imp 16338 16342
imp 16343 87
+ 0 17
= 16345 16286
imp 16346 16330
imp 16347 87
imp 16348 15196
imp 16344 16349
all 16350
all 16351
+ 15207 51
+ 15203 0
= 16353 16354
+ 15218 0
+ 15213 51
= 16356 16357
imp 16358 87
imp 16355 16359
imp 16360 87
+ 51 94
= 16345 16362
imp 16363 16330
imp 16364 87
imp 16365 15232
imp 16361 16366
all 16367
all 16368
all 16369
+ 15244 51
+ 15240 0
= 16371 16372
+ 15259 214
* 1345 513
+ 16375 15201
+ 10535 16376
+ 16377 15171
+ 16378 51
= 16374 16379
imp 16380 87
imp 16373 16381
imp 16382 87
= 16312 460
imp 16384 87
imp 16363 16385
imp 16386 87
+ 16378 5
= 15268 16388
imp 16389 87
imp 15267 16390
imp 16391 87
imp 16387 16392
imp 16383 16393
all 16394
all 16395
all 16396
all 16397
+ 15290 51
+ 15286 0
= 16399 16400
* 1338 515
+ 16402 15256
+ 10607 16403
+ 16404 15202
+ 16405 214
* 1340 515
+ 16407 15238
+ 10614 16408
+ 16409 15206
+ 16410 210
= 16406 16411
imp 16412 87
imp 16401 16413
imp 16414 87
imp 16363 482
imp 16416 87
+ 16405 1
+ 16410 5
= 16418 16419
imp 16420 87
imp 15317 16421
imp 16422 87
imp 16417 16423
imp 16415 16424
all 16425
all 16426
all 16427
all 16428
all 16429
+ 15343 213
* 2598 510
+ 16432 10738
+ 16433 15243
+ 16434 0
= 16431 16435
* 2600 510
+ 16437 16402
+ 10671 16438
+ 16439 15239
+ 16440 214
* 1338 510
+ 16442 15284
+ 10678 16443
+ 16444 15243
+ 16445 210
= 16441 16446
imp 16447 87
imp 16436 16448
imp 16449 87
= 16345 480
imp 16451 482
imp 16452 87
+ 16434 94
= 15368 16454
+ 16440 1
+ 16445 5
= 16456 16457
imp 16458 87
imp 16455 16459
imp 16460 87
imp 16453 16461
imp 16450 16462
all 16463
all 16464
all 16465
all 16466
all 16467
all 16468
* 2593 508
+ 16470 15341
+ 16471 15285
+ 16472 213
* 2595 508
+ 16474 10792
+ 16475 15289
+ 16476 209
= 16473 16477
* 2598 508
+ 16479 16437
+ 10732 16480
+ 16481 15285
+ 16482 214
* 2600 508
+ 16484 16432
+ 10739 16485
+ 16486 15289
+ 16487 210
= 16483 16488
imp 16489 87
imp 16478 16490
imp 16491 87
+ 16472 17
+ 16476 94
= 16493 16494
+ 16482 1
+ 16487 5
= 16496 16497
imp 16498 87
imp 16495 16499
imp 16500 87
imp 484 16501
imp 16492 16502
all 16503
all 16504
all 16505
all 16506
all 16507
all 16508
all 16509
* 3351 1343
+ 16511 16470
+ 16512 16433
+ 16513 213
* 2593 1343
* 3351 508
+ 16515 16516
+ 16517 15342
+ 16518 209
= 16514 16519
* 2595 1343
+ 16521 16479
+ 10786 16522
+ 16523 16433
+ 16524 214
= 16525 474
imp 16526 87
imp 16520 16527
imp 16528 87
+ 16513 17
+ 16518 94
= 16530 16531
+ 16524 1
= 16533 489
imp 16534 87
imp 16532 16535
imp 16536 87
imp 484 16537
imp 16529 16538
all 16539
all 16540
all 16541
all 16542
all 16543
all 16544
all 16545
all 16546
* 3449 1345
+ 16548 16511
+ 16549 16475
+ 16550 213
* 3351 1345
* 3449 1343
+ 16552 16553
+ 16554 16471
+ 16555 209
= 16551 16556
imp 16557 476
imp 16558 87
+ 16550 17
+ 16555 94
= 16560 16561
imp 16562 491
imp 16563 87
imp 484 16564
imp 16559 16565
all 16566
all 16567
all 16568
all 16569
all 16570
all 16571
all 16572
all 16573
all 16574
* 3543 1340
+ 16576 16548
+ 16577 16517
+ 16578 213
= 16579 471
imp 16580 476
imp 16581 87
+ 16578 17
= 16583 486
imp 16584 491
imp 16585 87
imp 484 16586
imp 16582 16587
all 16588
all 16589
all 16590
all 16591
all 16592
all 16593
all 16594
all 16595
all 16596
all 16597
spec 506 1161 2872
spec 16598 1169 16599
spec 16575 1179 16600
spec 16547 1188 16601
spec 16510 0 16602
spec 16469 51 16603
spec 16430 51 16604
spec 16398 0 16605
spec 16370 9500 16606
spec 16352 9488 16607
spec 16335 9511 16608
spec 16318 9506 16609
mp 16302 16610 2872
+ 9500 51
+ 9488 0
= 16612 16613
+ 9511 0
+ 9506 51
= 16615 16616
imp 16617 87
imp 16614 16618
imp 16619 87
+ 9511 1
= 16621 16616
imp 16622 87
imp 16614 16623
imp 16624 87
+ 1 9511
= 16288 16626
imp 16627 87
imp 16287 16628
imp 16629 87
imp 16625 16630
+ 9506 5
= 16621 16632
imp 16633 87
imp 16614 16634
imp 16635 87
+ 5 9506
= 16637 16626
imp 16638 87
imp 16287 16639
imp 16640 87
imp 16636 16641
all 16642
+ 9500 17
= 16644 16613
imp 16645 16634
imp 16646 87
+ 17 9500
= 16285 16648
imp 16649 16639
imp 16650 87
imp 16647 16651
all 16652
all 16653
+ 9488 94
= 16644 16655
imp 16656 16634
imp 16657 87
+ 94 9488
= 16659 16648
imp 16660 16639
imp 16661 87
imp 16658 16662
all 16663
all 16664
all 16665
= 16621 460
imp 16667 87
imp 16656 16668
imp 16669 87
= 658 16626
imp 16671 87
imp 16660 16672
imp 16673 87
imp 16670 16674
all 16675
all 16676
all 16677
all 16678
imp 16656 482
imp 16680 87
imp 16660 661
imp 16682 87
imp 16681 16683
all 16684
all 16685
all 16686
all 16687
all 16688
= 16644 480
imp 16690 482
imp 16691 87
= 655 16648
imp 16693 661
imp 16694 87
imp 16692 16695
all 16696
all 16697
all 16698
all 16699
all 16700
all 16701
spec 671 9500 2872
spec 16702 9488 16703
spec 16689 9511 16704
spec 16679 9506 16705
spec 16666 0 16706
spec 16654 51 16707
spec 16643 51 16708
spec 16631 0 16709
+ 1272 9486
+ 9498 16711
+ 16712 51
+ 9486 1272
+ 9485 16714
+ 16715 0
= 16713 16716
+ 9483 1272
+ 9499 16718
+ 16719 16711
+ 16720 1
+ 52 9486
+ 9487 16722
+ 16723 16714
+ 16724 51
= 16721 16725
imp 16726 87
imp 16717 16727
imp 16728 87
+ 9498 1274
+ 16730 51
+ 9485 1280
+ 16732 0
= 16731 16733
+ 9499 1286
+ 16735 1274
+ 16736 1
+ 9487 1291
+ 16738 1280
+ 16739 5
= 16737 16740
imp 16741 87
imp 16734 16742
imp 16743 87
all 16744
+ 9497 1270
+ 16746 1274
+ 16747 17
+ 1277 9484
+ 16749 1280
+ 16750 0
= 16748 16751
+ 9484 1270
+ 16753 1286
+ 16754 1274
+ 16755 1
+ 1270 9484
+ 16757 1291
+ 16758 1280
+ 16759 5
= 16756 16760
imp 16761 87
imp 16752 16762
imp 16763 87
all 16764
all 16765
spec 1301 0 2872
spec 16766 51 16767
spec 16745 51 16768
spec 16729 0 16769
mp 16620 16710 16770
mp 16293 16611 16771
mp 15092 16284 16772
mp 13669 15083 16773
mp 11682 13630 16774
mp 10089 11621 16775
mp 9516 10044 16776
mp 9268 9475 16777
intro 16778
mp 9473 9474 16779
intro 16780
mp 9446 9447 16781
intro 16782
mp 9418 9419 16783
intro 16784
mp 9387 2872 16785
intro 16786
gen 16787
mp 421 2872 16788
intro 16789
dne 16790
mp 9366 2872 16791
intro 16792
gen 16793
mp 424 2872 16794
intro 16795
dne 16796
mp 9345 2872 16797
intro 16798
gen 16799
mp 427 2872 16800
intro 16801
dne 16802
mp 9324 2872 16803
intro 16804
gen 16805
mp 430 2872 16806
intro 16807
dne 16808
intro 16809
mp 9302 2872 2872
mp 431 16810 16811
mp 9280 2872 16812
intro 16813
+ 357 508
+ 364 1343
= 16815 16816
+ 368 515
+ 371 510
= 16818 16819
imp 16820 87
imp 16817 16821
imp 16822 87
imp 16823 87
all 16824
imp 16825 87
imp 16826 87
all 16827
imp 16828 87
imp 16829 87
all 16830
imp 16831 87
imp 16832 87
all 16833
imp 16834 87
+ 7720 193
+ 7722 513
= 16836 16837
+ 7729 197
= 7727 16839
imp 16840 87
imp 16838 16841
imp 16842 87
imp 16843 87
all 16844
imp 16845 87
imp 16846 87
all 16847
imp 16848 87
imp 16849 87
all 16850
imp 16851 87
imp 16852 87
all 16853
imp 16854 87
imp 16855 5017
imp 16835 16856
+ 357 1343
+ 364 1345
= 16858 16859
+ 368 510
+ 371 508
= 16861 16862
imp 16863 87
imp 16860 16864
imp 16865 87
imp 16866 87
all 16867
imp 16868 87
imp 16869 87
all 16870
imp 16871 87
imp 16872 87
all 16873
imp 16874 87
imp 16875 87
all 16876
imp 16877 87
+ 7790 513
+ 7792 515
= 16879 16880
imp 16881 7802
imp 16882 87
imp 16883 87
all 16884
imp 16885 87
imp 16886 87
all 16887
imp 16888 87
imp 16889 87
all 16890
imp 16891 87
imp 16892 87
all 16893
imp 16894 87
imp 16895 5106
imp 16878 16896
all 16897
+ 357 1345
+ 364 1340
= 16899 16900
+ 368 508
+ 371 1343
= 16902 16903
imp 16904 87
imp 16901 16905
imp 16906 87
imp 16907 87
all 16908
imp 16909 87
imp 16910 87
all 16911
imp 16912 87
imp 16913 87
all 16914
imp 16915 87
imp 16916 87
all 16917
imp 16918 87
+ 7862 510
= 7860 16920
imp 16921 7874
imp 16922 87
imp 16923 87
all 16924
imp 16925 87
imp 16926 87
all 16927
imp 16928 87
imp 16929 87
all 16930
imp 16931 87
imp 16932 87
all 16933
imp 16934 87
imp 16935 5199
imp 16919 16936
all 16937
all 16938
+ 357 1340
+ 364 1338
= 16940 16941
+ 368 1343
+ 371 1345
= 16943 16944
imp 16945 87
imp 16942 16946
imp 16947 87
imp 16948 87
all 16949
imp 16950 87
imp 16951 87
all 16952
imp 16953 87
imp 16954 87
all 16955
imp 16956 87
imp 16957 87
all 16958
imp 16959 87
imp 1531 431
imp 16960 16961
all 16962
all 16963
all 16964
+ 357 1338
+ 364 2600
= 16966 16967
+ 371 1340
= 392 16969
imp 16970 87
imp 16968 16971
imp 16972 87
imp 16973 87
all 16974
imp 16975 87
imp 16976 87
all 16977
imp 16978 87
imp 16979 87
all 16980
imp 16981 87
imp 16982 87
all 16983
imp 16984 87
imp 7993 431
imp 16985 16986
all 16987
all 16988
all 16989
all 16990
+ 357 2600
+ 364 2598
= 16992 16993
imp 16994 395
imp 16995 87
imp 16996 87
all 16997
imp 16998 87
imp 16999 87
all 17000
imp 17001 87
imp 17002 87
all 17003
imp 17004 87
imp 17005 87
all 17006
imp 17007 87
imp 8051 431
imp 17008 17009
all 17010
all 17011
all 17012
all 17013
all 17014
+ 364 2595
= 389 17016
imp 17017 395
imp 17018 87
imp 17019 87
all 17020
imp 17021 87
imp 17022 87
all 17023
imp 17024 87
imp 17025 87
all 17026
imp 17027 87
imp 17028 87
all 17029
imp 17030 87
imp 8109 431
imp 17031 17032
all 17033
all 17034
all 17035
all 17036
all 17037
all 17038
imp 1323 431
imp 409 17040
all 17041
all 17042
all 17043
all 17044
all 17045
all 17046
all 17047
+ 514 355
+ 353 17049
+ 17050 197
+ 362 524
+ 361 17052
+ 17053 193
= 17051 17054
+ 359 533
+ 356 17056
+ 17057 17049
+ 17058 198
+ 541 352
+ 363 17060
+ 17061 17052
+ 17062 194
= 17059 17063
imp 17064 87
imp 17055 17065
imp 17066 87
imp 17067 87
all 17068
imp 17069 87
imp 17070 87
all 17071
imp 17072 87
imp 17073 87
all 17074
imp 17075 87
imp 17076 87
all 17077
imp 17078 87
+ 17050 213
+ 17053 209
= 17080 17081
+ 17058 214
+ 17062 210
= 17083 17084
imp 17085 87
imp 17082 17086
imp 17087 87
imp 17088 87
all 17089
imp 17090 87
imp 17091 87
all 17092
imp 17093 87
imp 17094 87
all 17095
imp 17096 87
imp 17097 87
all 17098
imp 17099 87
imp 1323 17100
imp 17079 17101
all 17102
all 17103
all 17104
all 17105
all 17106
all 17107
all 17108
all 17109
+ 353 517
+ 17111 197
+ 361 525
+ 17113 193
= 17112 17114
+ 356 534
+ 17116 517
+ 17117 198
+ 363 543
+ 17119 525
+ 17120 194
= 17118 17121
imp 17122 87
imp 17115 17123
imp 17124 87
imp 17125 87
all 17126
imp 17127 87
imp 17128 87
all 17129
imp 17130 87
imp 17131 87
all 17132
imp 17133 87
imp 17134 87
all 17135
imp 17136 87
+ 17111 213
+ 17113 209
= 17138 17139
+ 17117 214
+ 17120 210
= 17141 17142
imp 17143 87
imp 17140 17144
imp 17145 87
imp 17146 87
all 17147
imp 17148 87
imp 17149 87
all 17150
imp 17151 87
imp 17152 87
all 17153
imp 17154 87
imp 17155 87
all 17156
imp 17157 87
imp 1323 17158
imp 17137 17159
all 17160
all 17161
all 17162
all 17163
all 17164
all 17165
all 17166
all 17167
all 17168
+ 351 511
+ 17170 517
+ 17171 197
+ 520 360
+ 17173 525
+ 17174 193
= 17172 17175
+ 354 530
+ 17177 534
+ 17178 517
+ 17179 198
+ 538 48
+ 17181 543
+ 17182 525
+ 17183 194
= 17180 17184
imp 17185 87
imp 17176 17186
imp 17187 87
imp 17188 87
all 17189
imp 17190 87
imp 17191 87
all 17192
imp 17193 87
imp 17194 87
all 17195
imp 17196 87
imp 17197 87
all 17198
imp 17199 87
+ 17171 213
+ 17174 209
= 17201 17202
+ 17179 214
+ 17183 210
= 17204 17205
imp 17206 87
imp 17203 17207
imp 17208 87
imp 17209 87
all 17210
imp 17211 87
imp 17212 87
all 17213
imp 17214 87
imp 17215 87
all 17216
imp 17217 87
imp 17218 87
all 17219
imp 17220 87
imp 1323 17221
imp 17200 17222
all 17223
all 17224
all 17225
all 17226
all 17227
all 17228
all 17229
all 17230
all 17231
all 17232
spec 1336 0 7661
spec 17233 51 17234
spec 17169 51 17235
spec 17110 0 17236
spec 17048 193 17237
spec 17039 197 17238
spec 17015 194 17239
spec 16991 198 17240
spec 16965 209 17241
spec 16939 213 17242
spec 16898 210 17243
spec 16857 214 17244
mp 9301 17245 2872
mp 562 17246 2872
mp 409 2872 17247
intro 17248
dne 17249
mp 9280 2872 17250
intro 17251
mp 9302 16814 17252
intro 17253
dne 17254
intro 17255
+ 357 1169
+ 364 1161
= 17257 17258
+ 368 1188
+ 371 1179
= 17260 17261
imp 17262 87
imp 17259 17263
imp 17264 87
imp 17265 87
all 17266
imp 17267 87
imp 17268 87
all 17269
imp 17270 87
imp 17271 87
all 17272
imp 17273 87
imp 17274 87
all 17275
imp 17276 87
+ 1156 1159
+ 15102 17278
+ 357 17279
+ 1185 1173
+ 15107 17281
+ 364 17282
= 17280 17283
+ 1164 9421
+ 17285 15112
+ 17286 17278
+ 368 17287
+ 9397 1182
+ 17289 15116
+ 17290 17281
+ 371 17291
= 17288 17292
imp 17293 87
imp 17284 17294
imp 17295 87
imp 17296 87
all 17297
imp 17298 87
imp 17299 87
all 17300
imp 17301 87
imp 17302 87
all 17303
imp 17304 87
imp 17305 87
all 17306
imp 17307 87
imp 16835 87
+ 357 209
+ 364 198
= 17310 17311
+ 371 213
= 414 17313
imp 17314 87
imp 17312 17315
imp 17316 87
imp 17317 87
all 17318
imp 17319 87
imp 17320 87
all 17321
imp 17322 87
imp 17323 87
all 17324
imp 17325 87
imp 17326 87
all 17327
imp 17328 87
imp 17309 17329
imp 17308 17330
+ 15136 1174
+ 357 17332
+ 15140 1183
+ 364 17334
= 17333 17335
+ 9427 2114
+ 17337 1174
+ 368 17338
+ 9422 2105
+ 17340 1183
+ 371 17341
= 17339 17342
imp 17343 87
imp 17336 17344
imp 17345 87
imp 17346 87
all 17347
imp 17348 87
imp 17349 87
all 17350
imp 17351 87
imp 17352 87
all 17353
imp 17354 87
imp 17355 87
all 17356
imp 17357 87
imp 16878 87
+ 357 198
+ 364 194
= 17360 17361
imp 17362 417
imp 17363 87
imp 17364 87
all 17365
imp 17366 87
imp 17367 87
all 17368
imp 17369 87
imp 17370 87
all 17371
imp 17372 87
imp 17373 87
all 17374
imp 17375 87
imp 17359 17376
imp 17358 17377
all 17378
+ 15166 9388
+ 9425 1182
+ 17380 17381
+ 357 17382
+ 15170 9392
+ 1172 9421
+ 17384 17385
+ 364 17386
= 17383 17387
+ 9420 9632
+ 2095 9397
+ 17389 17390
+ 17391 17381
+ 368 17392
+ 9627 9426
+ 15179 1164
+ 17394 17395
+ 17396 17385
+ 371 17397
= 17393 17398
imp 17399 87
imp 17388 17400
imp 17401 87
imp 17402 87
all 17403
imp 17404 87
imp 17405 87
all 17406
imp 17407 87
imp 17408 87
all 17409
imp 17410 87
imp 17411 87
all 17412
imp 17413 87
imp 16919 87
+ 364 197
= 411 17416
imp 17417 417
imp 17418 87
imp 17419 87
all 17420
imp 17421 87
imp 17422 87
all 17423
imp 17424 87
imp 17425 87
all 17426
imp 17427 87
imp 17428 87
all 17429
imp 17430 87
imp 17415 17431
imp 17414 17432
all 17433
all 17434
+ 357 9693
+ 364 9688
= 17436 17437
+ 368 9708
+ 371 9701
= 17439 17440
imp 17441 87
imp 17438 17442
imp 17443 87
imp 17444 87
all 17445
imp 17446 87
imp 17447 87
all 17448
imp 17449 87
imp 17450 87
all 17451
imp 17452 87
imp 17453 87
all 17454
imp 17455 87
imp 16960 87
imp 17457 431
imp 17456 17458
all 17459
all 17460
all 17461
+ 9686 9756
+ 9627 246
+ 17463 17464
+ 357 17465
+ 9751 9691
+ 228 9632
+ 17467 17468
+ 364 17469
= 17466 17470
+ 252 9388
+ 14654 17472
+ 17473 17464
+ 368 17474
+ 9690 236
+ 14659 17476
+ 17477 17468
+ 371 17478
= 17475 17479
imp 17480 87
imp 17471 17481
imp 17482 87
imp 17483 87
all 17484
imp 17485 87
imp 17486 87
all 17487
imp 17488 87
imp 17489 87
all 17490
imp 17491 87
imp 17492 87
all 17493
imp 17494 87
imp 16985 87
imp 17496 431
imp 17495 17497
all 17498
all 17499
all 17500
all 17501
+ 10453 247
+ 357 17503
+ 10446 230
+ 364 17505
= 17504 17506
+ 14575 254
+ 17508 247
+ 368 17509
+ 14580 237
+ 17511 230
+ 371 17512
= 17510 17513
imp 17514 87
imp 17507 17515
imp 17516 87
imp 17517 87
all 17518
imp 17519 87
imp 17520 87
all 17521
imp 17522 87
imp 17523 87
all 17524
imp 17525 87
imp 17526 87
all 17527
imp 17528 87
imp 17008 87
imp 17530 431
imp 17529 17531
all 17532
all 17533
all 17534
all 17535
all 17536
+ 242 14657
+ 17538 247
+ 357 17539
+ 10532 226
+ 17541 230
+ 364 17542
= 17540 17543
+ 249 14663
+ 17545 254
+ 17546 247
+ 368 17547
+ 14669 233
+ 17549 237
+ 17550 230
+ 371 17551
= 17548 17552
imp 17553 87
imp 17544 17554
imp 17555 87
imp 17556 87
all 17557
imp 17558 87
imp 17559 87
all 17560
imp 17561 87
imp 17562 87
all 17563
imp 17564 87
imp 17565 87
all 17566
imp 17567 87
imp 17031 87
imp 17569 431
imp 17568 17570
all 17571
all 17572
all 17573
all 17574
all 17575
all 17576
mp 453 2872 2872
spec 440 193 17578
spec 17577 197 17579
spec 17537 194 17580
spec 17502 198 17581
spec 17462 94 17582
spec 17435 17 17583
spec 17379 5 17584
spec 17331 1 17585
+ 0 689
+ 51 697
= 17587 17588
+ 51 704
+ 0 710
= 17590 17591
imp 17592 87
imp 17589 17593
imp 17594 87
+ 357 51
+ 364 0
= 17596 17597
+ 368 0
+ 371 51
= 17599 17600
imp 17601 87
imp 17598 17602
imp 17603 87
imp 17604 87
all 17605
imp 17606 87
imp 17607 87
all 17608
imp 17609 87
imp 17610 87
all 17611
imp 17612 87
imp 17613 87
all 17614
imp 17615 87
+ 250 541
+ 692 686
+ 17617 17618
+ 0 17619
+ 1167 691
+ 299 700
+ 17621 17622
+ 51 17623
= 17620 17624
+ 533 706
+ 233 284
+ 17626 17627
+ 17628 17622
+ 0 17629
= 16312 17630
imp 17631 87
imp 17625 17632
imp 17633 87
+ 357 15104
+ 364 15109
= 17635 17636
+ 371 15118
= 414 17638
imp 17639 87
imp 17637 17640
imp 17641 87
imp 17642 87
all 17643
imp 17644 87
imp 17645 87
all 17646
imp 17647 87
imp 17648 87
all 17649
imp 17650 87
imp 17651 87
all 17652
imp 17653 87
imp 17634 17654
imp 17616 17655
+ 1160 693
+ 0 17657
+ 1168 685
+ 51 17659
= 17658 17660
imp 17661 16330
imp 17662 87
+ 357 15137
+ 364 15141
= 17664 17665
imp 17666 417
imp 17667 87
imp 17668 87
all 17669
imp 17670 87
imp 17671 87
all 17672
imp 17673 87
imp 17674 87
all 17675
imp 17676 87
imp 17677 87
all 17678
imp 17679 87
imp 17663 17680
imp 17616 17681
all 17682
+ 15103 17617
+ 51 17684
= 16345 17685
imp 17686 16330
imp 17687 87
+ 364 15172
= 411 17689
imp 17690 417
imp 17691 87
imp 17692 87
all 17693
imp 17694 87
imp 17695 87
all 17696
imp 17697 87
imp 17698 87
all 17699
imp 17700 87
imp 17701 87
all 17702
imp 17703 87
imp 17688 17704
imp 17616 17705
all 17706
all 17707
imp 16365 431
imp 17616 17709
all 17710
all 17711
all 17712
= 392 17600
imp 17714 87
imp 17598 17715
imp 17716 87
imp 17717 87
all 17718
imp 17719 87
imp 17720 87
all 17721
imp 17722 87
imp 17723 87
all 17724
imp 17725 87
imp 17726 87
all 17727
imp 17728 87
imp 16387 431
imp 17729 17730
all 17731
all 17732
all 17733
all 17734
imp 17598 395
imp 17736 87
imp 17737 87
all 17738
imp 17739 87
imp 17740 87
all 17741
imp 17742 87
imp 17743 87
all 17744
imp 17745 87
imp 17746 87
all 17747
imp 17748 87
imp 16417 431
imp 17749 17750
all 17751
all 17752
all 17753
all 17754
all 17755
= 389 17597
imp 17757 395
imp 17758 87
imp 17759 87
all 17760
imp 17761 87
imp 17762 87
all 17763
imp 17764 87
imp 17765 87
all 17766
imp 17767 87
imp 17768 87
all 17769
imp 17770 87
imp 16453 431
imp 17771 17772
all 17773
all 17774
all 17775
all 17776
all 17777
all 17778
imp 484 431
imp 409 17780
all 17781
all 17782
all 17783
all 17784
all 17785
all 17786
all 17787
imp 484 17100
imp 17079 17789
all 17790
all 17791
all 17792
all 17793
all 17794
all 17795
all 17796
all 17797
imp 484 17158
imp 17137 17799
all 17800
all 17801
all 17802
all 17803
all 17804
all 17805
all 17806
all 17807
all 17808
imp 484 17221
imp 17200 17810
all 17811
all 17812
all 17813
all 17814
all 17815
all 17816
all 17817
all 17818
all 17819
all 17820
spec 596 0 2872
spec 17821 51 17822
spec 17809 51 17823
spec 17798 0 17824
spec 17788 0 17825
spec 17779 51 17826
spec 17756 51 17827
spec 17735 0 17828
spec 17713 697 17829
spec 17708 689 17830
spec 17683 710 17831
spec 17656 704 17832
+ 13510 51
+ 13515 0
= 17834 17835
+ 13522 214
+ 13529 51
= 17837 17838
imp 17839 87
imp 17836 17840
imp 17841 87
imp 17842 87
all 17843
imp 17844 87
imp 17845 87
all 17846
imp 17847 87
imp 17848 87
all 17849
imp 17850 87
imp 17851 87
all 17852
imp 17853 87
+ 13542 51
+ 13545 0
= 17855 17856
+ 13550 214
+ 13555 210
= 17858 17859
imp 17860 87
imp 17857 17861
imp 17862 87
imp 17863 87
all 17864
imp 17865 87
imp 17866 87
all 17867
imp 17868 87
imp 17869 87
all 17870
imp 17871 87
imp 17872 87
all 17873
imp 17874 87
all 17875
+ 13569 213
+ 13574 0
= 17877 17878
+ 13581 214
+ 13588 210
= 17880 17881
imp 17882 87
imp 17879 17883
imp 17884 87
imp 17885 87
all 17886
imp 17887 87
imp 17888 87
all 17889
imp 17890 87
imp 17891 87
all 17892
imp 17893 87
imp 17894 87
all 17895
imp 17896 87
all 17897
all 17898
spec 645 0 2872
spec 17899 51 17900
spec 17876 51 17901
spec 17854 0 17902
mp 17616 17833 17903
+ 17623 51
+ 17619 0
= 17905 17906
+ 17629 1
+ 684 514
+ 229 683
+ 17909 17910
+ 17911 17618
+ 17912 51
= 17908 17913
imp 17914 87
imp 17907 17915
imp 17916 87
+ 51 17912
+ 1 17629
= 17918 17919
imp 17920 87
imp 17625 17921
imp 17922 87
imp 17917 17923
+ 17659 51
+ 17657 0
= 17925 17926
+ 534 234
+ 17928 685
+ 17929 1
+ 543 251
+ 17931 693
+ 17932 5
= 17930 17933
imp 17934 87
imp 17927 17935
imp 17936 87
+ 5 17932
+ 1 17929
= 17938 17939
imp 17940 87
imp 17661 17941
imp 17942 87
imp 17937 17943
all 17944
+ 17684 17
+ 15108 17621
+ 17947 0
= 17946 17948
+ 1176 232
+ 9458 17950
+ 17951 17617
+ 17952 1
+ 243 1158
+ 9463 17954
+ 17955 17621
+ 17956 5
= 17953 17957
imp 17958 87
imp 17949 17959
imp 17960 87
+ 0 17947
+ 17 17684
= 17962 17963
+ 5 17956
+ 1 17952
= 17965 17966
imp 17967 87
imp 17964 17968
imp 17969 87
imp 17961 17970
all 17971
all 17972
+ 1161 17
+ 1169 94
= 17974 17975
+ 1179 1
+ 1188 5
= 17977 17978
imp 17979 87
imp 17976 17980
imp 17981 87
+ 94 1169
+ 17 1161
= 17983 17984
+ 5 1188
+ 1 1179
= 17986 17987
imp 17988 87
imp 17985 17989
imp 17990 87
imp 17982 17991
all 17992
all 17993
all 17994
+ 15109 17
+ 15104 94
= 17996 17997
= 15127 460
imp 17999 87
imp 17998 18000
imp 18001 87
+ 94 15104
+ 17 15109
= 18003 18004
+ 1 15118
= 658 18006
imp 18007 87
imp 18005 18008
imp 18009 87
imp 18002 18010
all 18011
all 18012
all 18013
all 18014
+ 15141 17
+ 15137 94
= 18016 18017
imp 18018 482
imp 18019 87
+ 94 15137
+ 17 15141
= 18021 18022
imp 18023 661
imp 18024 87
imp 18020 18025
all 18026
all 18027
all 18028
all 18029
all 18030
= 15188 480
imp 18032 482
imp 18033 87
+ 17 15172
= 655 18035
imp 18036 661
imp 18037 87
imp 18034 18038
all 18039
all 18040
all 18041
all 18042
all 18043
all 18044
spec 671 697 2872
spec 18045 689 18046
spec 18031 710 18047
spec 18015 704 18048
spec 17995 0 18049
spec 17973 51 18050
spec 17945 51 18051
spec 17924 0 18052
mp 1948 18053 2872
mp 17595 17904 18054
mp 17277 17586 18055
mp 9303 17256 18056
mp 9280 2872 18057
intro 18058
gen 18059
mp 1950 2872 18060
intro 18061
dne 18062
mp 9259 2872 18063
intro 18064
gen 18065
mp 1953 2872 18066
intro 18067
dne 18068
mp 9238 2872 18069
intro 18070
gen 18071
mp 1956 2872 18072
intro 18073
dne 18074
mp 9217 2872 18075
intro 18076
gen 18077
mp 1959 2872 18078
intro 18079
dne 18080
intro 18081
intro 18082
intro 18083
gen 18084
gen 18085
gen 18086
gen 18087
gen 18088
gen 18089
gen 18090
gen 18091
intro 18092
intro 18093
intro 18094
mp 1995 9196 18095
intro 18096
mp 1337 2872 2872
intro 18098
intro 18099
mp 1937 2872 18100
intro 18101
dne 18102
intro 18103
mp 1939 18097 18104
intro 18105
* 214 51
+ 18107 1278
+ 1273 1270
+ 18108 18109
+ 18110 94
= 18111 1
* 214 0
+ 1269 18113
+ 1270 1273
+ 18114 18115
+ 18116 214
= 1 18117
= 18117 954
= 18116 1
add0 17
law 18121
+ 17 1280
+ 94 18115
= 18124 95
= 18115 1
add0 0
law 18127
+ 0 1272
+ 0 1273
= 18130 2
mul0 1
law 18132
refl 18129
law 18134
subst 18131 1272 0 18133 18135
+ 1 1273
= 18115 18137
mul0 5
law 18139
refl 1280
law 18141
subst 18138 1273 0 18140 18142
subst 18126 18129 836 18136 18143
subst 18126 836 0 18128 18144
refl 18123
law 18146
subst 18125 1280 0 18145 18147
+ 1 18115
= 18116 18149
= 18114 1
+ 17 1278
+ 94 18113
= 18153 95
mul0 94
law 18155
refl 18152
law 18157
subst 18154 1278 0 18156 18158
+ 1 18113
= 18114 18160
spec 53 17 2872
refl 1279
law 18163
subst 18161 1277 17 18162 18164
subst 18151 18152 160 18159 18165
subst 18151 160 17 18122 18166
refl 1281
law 18168
subst 18150 1279 17 18167 18169
subst 18120 18123 160 18148 18170
subst 18120 160 17 18122 18171
refl 1282
law 18173
subst 18119 1281 17 18172 18174
subst 18118 1282 1260 18175 18174
= 848 954
spec 15 94 2872
spec 18177 17 18178
= 18111 648
= 18110 1
add0 94
law 18182
+ 94 1274
+ 214 18109
= 18185 848
= 18109 1
+ 0 1270
= 18188 2
refl 18130
law 18190
subst 18189 1273 0 18140 18191
+ 1 1270
= 18109 18193
refl 1274
law 18195
subst 18194 1272 0 18133 18196
subst 18187 18130 836 18192 18197
subst 18187 836 0 18128 18198
refl 18184
law 18200
subst 18186 1274 0 18199 18201
+ 1 18109
= 18110 18203
= 18108 1
+ 94 1270
+ 214 1278
= 18207 848
mul0 17
law 18209
refl 18206
law 18211
subst 18208 1270 0 18210 18212
+ 1 1278
= 18108 18214
spec 53 94 2872
refl 1271
law 18217
subst 18215 1269 94 18216 18218
subst 18205 18206 740 18213 18219
subst 18205 740 94 18183 18220
refl 1275
law 18222
subst 18204 1271 94 18221 18223
subst 18181 18184 740 18202 18224
subst 18181 740 94 18183 18225
refl 1276
law 18227
subst 18180 1275 94 18226 18228
subst 18112 1259 1260 18179 18229
subst 18112 1260 1282 18176 18230
mp 1283 2872 18231
+ 18113 1278
+ 1277 1273
+ 18233 18234
+ 18235 18109
+ 18236 5
= 18237 1
+ 1278 18113
+ 1285 1270
+ 18239 18240
+ 18241 18115
+ 18242 17
= 1 18243
= 18243 42
= 18242 1
add0 1
law 18247
+ 1 1280
+ 5 18115
= 18250 8
refl 18249
law 18252
subst 18251 1280 0 18145 18253
= 18242 18149
= 18241 1
spec 3 1 2872
+ 0 1291
+ 0 18240
= 18259 2
= 18240 1
+ 5 1270
= 18262 8
refl 18137
law 18264
subst 18263 1273 0 18140 18265
= 18240 18193
spec 53 1 2872
refl 1291
law 18269
subst 18267 52 1 18268 18270
subst 18261 18137 743 18266 18271
subst 18261 743 1 18248 18272
refl 18258
law 18274
subst 18260 1291 1 18273 18275
+ 1 18240
= 18241 18277
= 18239 1
+ 0 1278
+ 0 18113
= 18281 2
refl 18280
law 18283
subst 18282 1278 0 18156 18284
= 18239 18160
refl 1290
law 18287
subst 18286 1270 0 18210 18288
subst 18279 18280 836 18285 18289
subst 18279 836 0 18128 18290
refl 1292
law 18292
subst 18278 1290 0 18291 18293
subst 18256 18258 2 18276 18294
subst 18256 2 1 18257 18295
refl 1293
law 18297
subst 18255 1292 1 18296 18298
subst 18246 18249 743 18254 18299
subst 18246 743 1 18248 18300
refl 1294
law 18302
subst 18245 1293 1 18301 18303
subst 18244 1294 13 18304 18303
spec 15 5 2872
spec 13612 1 18306
= 18237 13
= 18236 1
add0 5
law 18310
+ 5 1274
+ 17 18109
= 18313 25
refl 18312
law 18315
subst 18314 1274 0 18199 18316
= 18236 18203
= 18235 1
spec 3 5 2872
+ 0 1286
+ 0 18234
= 18322 2
= 18234 1
+ 5 1272
+ 17 1273
= 18326 25
refl 18325
law 18328
subst 18327 1272 0 18133 18329
= 18234 18137
spec 53 5 2872
refl 1286
law 18333
subst 18331 1285 5 18332 18334
subst 18324 18325 742 18330 18335
subst 18324 742 5 18311 18336
refl 18321
law 18338
subst 18323 1286 5 18337 18339
+ 1 18234
= 18235 18341
= 18233 1
= 18280 2
refl 18188
law 18345
subst 18344 1270 0 18210 18346
= 18233 18214
refl 1284
law 18349
subst 18348 1278 0 18156 18350
subst 18343 18188 836 18347 18351
subst 18343 836 0 18128 18352
refl 1287
law 18354
subst 18342 1284 0 18353 18355
subst 18319 18321 16328 18340 18356
subst 18319 16328 5 18320 18357
refl 1288
law 18359
subst 18318 1287 5 18358 18360
subst 18309 18312 742 18317 18361
subst 18309 742 5 18311 18362
refl 1289
law 18364
subst 18308 1288 5 18363 18365
subst 18238 8 13 18307 18366
subst 18238 13 1294 18305 18367
mp 1295 18232 18368
intro 18369
gen 18370
gen 18371
gen 18372
gen 18373
mp 1302 18106 18374
intro 18375
mp 1261 2872 18179
mp 14 18377 18307
intro 18378
gen 18379
gen 18380
gen 18381
gen 18382
mp 1268 18376 18383
intro 18384
+ 246 294
+ 622 618
+ 18386 18387
* 214 209
+ 1611 18389
+ 1221 1215
+ 18390 18391
+ 18388 18392
= 18393 1
+ 1213 1220
+ 1212 18395
+ 1221 18396
+ 1215 18397
+ 1224 18398
+ 1223 18399
+ 1216 18400
+ 302 298
+ 295 603
+ 18402 18403
+ 1661 1220
+ 1233 1229
+ 18405 18406
+ 18404 18407
= 1 18408
= 18408 1
+ 1215 1214
+ 1216 18411
+ 1221 1220
+ 1224 18413
+ 1223 18414
+ 18412 18415
+ 1221 18390
+ 1215 18417
+ 1220 1661
+ 1229 18419
+ 1233 18420
+ 18418 18421
= 18422 1
+ 18411 18415
+ 1216 18424
+ 18417 18421
+ 1215 18426
+ 1215 1
= 18427 18428
= 18426 1
+ 1224 18397
+ 1223 18431
+ 1215 18432
+ 18389 1661
+ 1611 18434
+ 1220 18435
+ 1229 18436
+ 1233 18437
+ 1221 18438
= 18439 1
+ 1215 18431
+ 1223 18441
+ 1221 18437
+ 1233 18443
+ 1233 1
= 18444 18445
+ 1229 1
+ 1221 18447
+ 1221 1
+ 1229 18449
= 18448 18450
+ 1220 8
+ 1220 1
+ 5 18453
= 18452 18454
all 18455
spec 34 1215 2872
spec 18456 1224 18457
spec 18451 18397 18458
refl 18442
law 18460
subst 18446 18441 18399 18459 18461
+ 1221 18445
+ 1233 18449
= 18463 18464
spec 18456 1223 18457
spec 18465 18431 18466
subst 18440 18442 18400 18462 18467
+ 1214 18415
+ 1215 18469
+ 18390 18421
+ 1221 18471
= 18472 18449
= 18471 1
+ 1221 18395
+ 1224 18475
+ 1223 18476
+ 1212 18477
+ 1220 18434
+ 1229 18479
+ 1233 18480
+ 1611 18481
= 18482 1
+ 1212 18476
+ 1223 18484
+ 1611 18480
+ 1233 18486
= 18487 18445
= 18486 1
+ 1212 18475
+ 1224 18490
+ 1611 18479
+ 1229 18492
= 18493 18447
+ 1611 18453
+ 1611 1
+ 1220 18496
= 18495 18497
+ 1651 8
+ 1651 1
+ 5 18500
= 18499 18501
all 18502
spec 34 1212 2872
spec 18503 1221 18504
spec 18498 18395 18505
refl 18491
law 18507
subst 18494 18490 18397 18506 18508
+ 1611 18447
+ 1229 18496
= 18510 18511
spec 18503 1224 18504
spec 18512 18475 18513
subst 18489 18491 18431 18509 18514
refl 18485
law 18516
subst 18488 18484 18431 18515 18517
+ 1611 18445
+ 1233 18496
= 18519 18520
spec 18503 1223 18504
spec 18521 18476 18522
subst 18483 18485 18432 18518 18523
+ 1213 18415
+ 1212 18525
+ 18389 18421
+ 1611 18527
= 18528 18496
= 18527 1
+ 1213 18414
+ 1223 18531
+ 18389 18420
+ 1233 18533
= 18534 18445
= 18533 1
+ 1213 18413
+ 1224 18537
+ 18389 18419
+ 1229 18539
= 18540 18447
+ 18389 18453
+ 18389 1
+ 1220 18543
= 18542 18544
+ 1652 8
+ 1652 1
+ 5 18547
= 18546 18548
all 18549
spec 34 1213 2872
spec 18550 1221 18551
spec 18545 1220 18552
refl 18538
law 18554
subst 18541 18537 18475 18553 18555
+ 18389 18447
+ 1229 18543
= 18557 18558
spec 18550 1224 18551
spec 18559 18413 18560
subst 18536 18538 18476 18556 18561
refl 18532
law 18563
subst 18535 18531 18476 18562 18564
+ 18389 18445
+ 1233 18543
= 18566 18567
spec 18550 1223 18551
spec 18568 18414 18569
subst 18530 18532 18477 18565 18570
refl 18526
law 18572
subst 18529 18525 18477 18571 18573
+ 18390 1
+ 1611 18543
= 18575 18576
+ 1651 5
+ 18578 1
= 18579 18499
all 18580
spec 23 1212 2872
spec 18581 1213 18582
spec 18577 18415 18583
subst 18474 18526 18478 18574 18584
subst 18474 18478 18432 18524 18585
refl 18470
law 18587
subst 18473 18469 18432 18586 18588
+ 18417 1
+ 1221 18575
= 18590 18591
+ 1220 5
+ 18593 1
= 18594 18452
all 18595
spec 23 1215 2872
spec 18596 1214 18597
spec 18592 18415 18598
subst 18430 18470 18433 18589 18599
subst 18430 18433 18400 18468 18600
refl 18425
law 18602
subst 18429 18424 18400 18601 18603
+ 18418 1
+ 1215 18590
= 18605 18606
+ 1221 5
+ 18608 1
+ 1221 8
= 18609 18610
all 18611
spec 23 1216 2872
spec 18612 18411 18613
spec 18607 18415 18614
subst 18423 18425 18401 18604 18615
+ 18412 1226
+ 18418 18407
= 18618 18605
= 18407 1
+ 18413 1225
+ 18419 18406
= 18622 1
+ 1224 1220
+ 1223 18624
+ 1221 18625
+ 1229 1661
+ 1233 18627
+ 1220 18628
= 18629 1
+ 1221 18624
+ 1223 18631
+ 1220 18627
+ 1233 18633
= 18634 18445
+ 1220 18447
+ 1229 18453
= 18636 18637
+ 1661 8
+ 1661 1
+ 5 18640
= 18639 18641
all 18642
spec 34 1221 2872
spec 18643 1224 18644
spec 18638 1220 18645
refl 18632
law 18647
subst 18635 18631 18414 18646 18648
+ 1220 18445
+ 1233 18453
= 18650 18651
spec 18643 1223 18644
spec 18652 18624 18653
subst 18630 18632 18415 18649 18654
+ 1220 1225
+ 1221 18656
+ 1661 18406
+ 1220 18658
= 18659 18453
= 18658 1
+ 1220 1224
+ 1223 18662
+ 1661 1229
+ 1233 18664
= 18665 18445
+ 1 1661
= 18640 18667
spec 15 1220 2872
spec 18668 1224 18669
refl 18663
law 18671
subst 18666 18662 18624 18670 18672
+ 1661 18445
+ 1233 18640
= 18674 18675
+ 1660 8
+ 1660 1
+ 5 18678
= 18677 18679
all 18680
spec 34 1220 2872
spec 18681 1223 18682
spec 18676 1224 18683
subst 18661 18663 18625 18673 18684
refl 18657
law 18686
subst 18660 18656 18625 18685 18687
+ 18419 1
+ 1220 18640
= 18689 18690
+ 1661 5
+ 18692 1
= 18693 18639
all 18694
spec 23 1221 2872
spec 18695 1220 18696
spec 18691 1225 18697
subst 18623 18657 18626 18688 18698
subst 18623 18626 18415 18655 18699
+ 1 18406
= 18407 18701
spec 18668 1221 18669
refl 1226
law 18704
subst 18702 1222 18413 18703 18705
subst 18620 18621 18415 18700 18706
refl 18617
law 18708
subst 18619 1226 18415 18707 18709
+ 1 18407
= 18408 18711
= 18404 1
+ 1216 1215
+ 1214 18714
+ 1215 1221
+ 18390 18716
= 18717 1
+ 1215 1213
+ 1216 18719
+ 1212 18720
+ 1221 18389
+ 1215 18722
+ 1611 18723
= 18724 1
+ 1212 18719
+ 1216 18726
+ 1611 18722
+ 1215 18728
= 18729 18428
+ 1611 18449
+ 1221 18496
= 18731 18732
spec 18503 1215 18504
spec 18733 1213 18734
refl 18727
law 18736
subst 18730 18726 18411 18735 18737
+ 1611 18428
+ 1215 18496
= 18739 18740
spec 18503 1216 18504
spec 18741 18719 18742
subst 18725 18727 18412 18738 18743
+ 1213 18714
+ 1212 18745
+ 18389 18716
+ 1611 18747
= 18748 18496
= 18747 1
+ 1213 1215
+ 1216 18751
+ 18389 1221
+ 1215 18753
= 18754 18428
+ 1 18389
= 18543 18756
spec 15 1213 2872
spec 18757 1215 18758
refl 18752
law 18760
subst 18755 18751 18719 18759 18761
+ 18389 18428
+ 1215 18543
= 18763 18764
spec 18550 1216 18551
spec 18765 1215 18766
subst 18750 18752 18720 18762 18767
refl 18746
law 18769
subst 18749 18745 18720 18768 18770
spec 18577 18714 18583
subst 18718 18746 18721 18771 18772
subst 18718 18721 18412 18744 18773
+ 1214 605
+ 18390 18403
= 18776 18575
= 18403 1
+ 1 1221
= 18449 18779
spec 15 1215 2872
spec 18780 1216 18781
+ 1215 604
+ 1221 603
= 18784 18449
= 599 1223
spec 63 214 2872
spec 18786 1 18787
refl 18783
law 18789
subst 18785 604 1216 18788 18790
+ 1 603
= 18403 18792
= 610 1242
spec 63 210 2872
spec 18794 5 18795
refl 605
law 18797
subst 18793 603 1215 18796 18798
subst 18778 18783 1217 18791 18799
subst 18778 1217 18714 18782 18800
refl 18775
law 18802
subst 18777 605 18714 18801 18803
+ 1 18403
= 18404 18805
= 18402 1
+ 1213 1212
spec 18757 1212 18758
+ 1213 281
+ 18389 298
= 18811 18543
= 687 1578
spec 63 209 2872
spec 18813 17 18814
refl 18810
law 18816
subst 18812 281 1212 18815 18817
+ 1 298
= 18402 18819
= 619 1232
spec 63 213 2872
spec 18821 94 18822
refl 282
law 18824
subst 18820 280 1213 18823 18825
subst 18807 18810 18808 18818 18826
subst 18807 18808 1214 18809 18827
refl 606
law 18829
subst 18806 282 1214 18828 18830
subst 18713 18775 18715 18804 18831
subst 18713 18715 18412 18774 18832
refl 1227
law 18834
subst 18712 606 18412 18833 18835
subst 18410 18617 18416 18710 18836
subst 18410 18416 18401 18616 18837
subst 18409 1227 18401 18838 18835
+ 18415 18412
+ 18421 18418
= 18841 1
+ 1216 18399
+ 1223 18843
+ 1233 18428
+ 1215 18445
= 18845 18846
+ 1212 8
+ 1212 1
+ 5 18849
= 18848 18850
all 18851
spec 34 1223 2872
spec 18852 1216 18853
spec 18847 18399 18854
+ 18414 18412
+ 1223 18856
+ 18420 18418
+ 1233 18858
= 18859 18445
= 18858 1
+ 1216 18398
+ 1224 18862
+ 1229 18428
+ 1215 18447
= 18864 18865
+ 1213 8
+ 1213 1
+ 5 18868
= 18867 18869
all 18870
spec 34 1224 2872
spec 18871 1216 18872
spec 18866 18398 18873
+ 18413 18412
+ 1224 18875
+ 18419 18418
+ 1229 18877
= 18878 18447
= 18877 1
+ 1215 18396
+ 1216 18881
+ 1221 18882
+ 1221 18435
+ 1215 18884
+ 1220 18885
= 18886 1
+ 1221 18881
+ 1216 18888
+ 1220 18884
+ 1215 18890
= 18891 18428
+ 1220 18449
+ 1221 18453
= 18893 18894
spec 18643 1215 18644
spec 18895 18396 18896
refl 18889
law 18898
subst 18892 18888 18398 18897 18899
+ 1220 18428
+ 1215 18453
= 18901 18902
spec 18643 1216 18644
spec 18903 18881 18904
subst 18887 18889 18862 18900 18905
+ 1220 18412
+ 1221 18907
+ 1661 18418
+ 1220 18909
= 18910 18453
= 18909 1
+ 1220 18411
+ 1216 18913
+ 1661 18417
+ 1215 18915
= 18916 18428
= 18915 1
+ 1220 1214
+ 1215 18919
+ 1661 18390
+ 1221 18921
= 18922 18449
= 18921 1
+ 1220 1213
+ 1212 18925
+ 1661 18389
+ 1611 18927
= 18928 18496
spec 18668 1213 18669
refl 18926
law 18931
subst 18929 18925 18395 18930 18932
+ 1661 18496
+ 1611 18640
= 18934 18935
spec 18681 1212 18682
spec 18936 1213 18937
subst 18924 18926 18396 18933 18938
refl 18920
law 18940
subst 18923 18919 18396 18939 18941
+ 1661 18449
+ 1221 18640
= 18943 18944
spec 18681 1215 18682
spec 18945 1214 18946
subst 18918 18920 18881 18942 18947
refl 18914
law 18949
subst 18917 18913 18881 18948 18950
+ 1661 18428
+ 1215 18640
= 18952 18953
spec 18681 1216 18682
spec 18954 18411 18955
subst 18912 18914 18882 18951 18956
refl 18908
law 18958
subst 18911 18907 18882 18957 18959
spec 18691 18412 18697
subst 18880 18908 18883 18960 18961
subst 18880 18883 18862 18906 18962
refl 18876
law 18964
subst 18879 18875 18862 18963 18965
+ 18420 1
+ 1229 18689
= 18967 18968
+ 1213 5
+ 18970 1
= 18971 18867
all 18972
spec 23 1224 2872
spec 18973 18413 18974
spec 18969 18412 18975
subst 18861 18876 18863 18966 18976
subst 18861 18863 18843 18874 18977
refl 18857
law 18979
subst 18860 18856 18843 18978 18980
+ 18421 1
+ 1233 18967
= 18982 18983
+ 1212 5
+ 18985 1
= 18986 18848
all 18987
spec 23 1223 2872
spec 18988 18414 18989
spec 18984 18412 18990
subst 18842 18857 18844 18981 18991
subst 18842 18844 18401 18855 18992
+ 18415 1218
+ 18421 18392
= 18995 18982
= 18392 1
= 18392 18575
refl 1218
law 18999
subst 18998 1217 18714 18782 19000
subst 18997 18715 18412 18774 19001
refl 18994
law 19003
subst 18996 1218 18412 19002 19004
+ 1 18392
= 18393 19006
= 18388 1
+ 18413 600
+ 18419 18387
= 19010 18689
= 18387 1
+ 1224 1223
+ 1 1229
= 18447 19014
spec 15 1224 2872
spec 19015 1223 19016
+ 1224 599
+ 1229 618
= 19019 18447
spec 18794 1 18795
refl 19018
law 19022
subst 19020 599 1223 19021 19023
+ 1 618
= 18387 19025
spec 18786 5 18787
refl 600
law 19028
subst 19026 598 1224 19027 19029
subst 19012 19018 19013 19024 19030
subst 19012 19013 1225 19017 19031
refl 19009
law 19033
subst 19011 600 1225 19032 19034
+ 1 18387
= 18388 19036
= 18386 1
+ 1220 295
+ 1661 294
= 19040 18640
spec 18821 17 18822
refl 19039
law 19043
subst 19041 295 1221 19042 19044
+ 1 294
= 18386 19046
spec 18813 94 18814
refl 296
law 19049
subst 19047 294 1220 19048 19050
subst 19038 19039 1222 19045 19051
subst 19038 1222 18413 18703 19052
refl 601
law 19054
subst 19037 296 18413 19053 19055
subst 19008 19009 18621 19035 19056
subst 19008 18621 18415 18700 19057
refl 1219
law 19059
subst 19007 601 18415 19058 19060
subst 18394 18994 18840 19005 19061
subst 18394 18840 18401 18993 19062
subst 18394 18401 1227 18839 19063
mp 1228 2872 19064
+ 285 609
+ 288 612
+ 19066 19067
+ 19068 18387
* 214 210
+ 1213 19070
+ 1562 1212
+ 19071 19072
+ 19073 18391
+ 19069 19074
= 19075 1
+ 1230 1238
+ 1229 19077
+ 1239 19078
+ 1241 19079
+ 1233 19080
+ 1215 19081
+ 1224 19082
+ 1232 19083
+ 1242 19084
+ 1223 19085
+ 1216 19086
+ 281 694
* 210 214
+ 19089 280
+ 19088 19090
+ 19091 18403
* 214 213
+ 19093 1238
+ 1593 1241
+ 19094 19095
+ 19096 18406
+ 19092 19097
= 1 19098
= 19098 1
+ 1233 1231
+ 1215 19101
+ 1232 19102
+ 1216 19103
+ 1239 1238
+ 1241 19105
+ 1224 19106
+ 1242 19107
+ 1223 19108
+ 19104 19109
+ 1212 19071
+ 1221 19111
+ 1562 19112
+ 1215 19113
+ 1238 19093
+ 1593 19115
+ 1229 19116
+ 1241 19117
+ 1233 19118
+ 19114 19119
= 19120 1
+ 19103 19109
+ 1216 19122
+ 19113 19119
+ 1215 19124
= 19125 18428
= 19124 1
+ 1242 19083
+ 1223 19128
+ 1232 19129
+ 19070 19093
+ 1213 19131
+ 1238 19132
+ 1593 19133
+ 1212 19134
+ 1221 19135
+ 1229 19136
+ 1241 19137
+ 1233 19138
+ 1562 19139
= 19140 1
+ 1232 19128
+ 1223 19142
+ 1562 19138
+ 1233 19144
= 19145 18445
+ 1241 1
+ 1562 19147
+ 1562 1
+ 1241 19149
= 19148 19150
+ 1610 8
+ 1610 1
+ 5 19153
= 19152 19154
all 19155
spec 34 1232 2872
spec 19156 1242 19157
spec 19151 19083 19158
refl 19143
law 19160
subst 19146 19142 19085 19159 19161
+ 1562 18445
+ 1233 19149
= 19163 19164
spec 19156 1223 19157
spec 19165 19128 19166
subst 19141 19143 19086 19162 19167
+ 19102 19109
+ 1232 19169
+ 19112 19119
+ 1562 19171
= 19172 19149
= 19171 1
+ 1224 19081
+ 1242 19175
+ 1223 19176
+ 1215 19177
+ 1229 19135
+ 1241 19179
+ 1233 19180
+ 1221 19181
= 19182 1
+ 1215 19176
+ 1223 19184
+ 1221 19180
+ 1233 19186
= 19187 18445
= 19186 1
+ 1215 19175
+ 1242 19190
+ 1221 19179
+ 1241 19192
= 19193 19147
spec 18451 19081 18458
refl 19191
law 19196
subst 19194 19190 19083 19195 19197
+ 1221 19147
+ 1241 18449
= 19199 19200
spec 18456 1242 18457
spec 19201 19175 19202
subst 19189 19191 19128 19198 19203
refl 19185
law 19205
subst 19188 19184 19128 19204 19206
spec 18465 19176 18466
subst 19183 19185 19129 19207 19208
+ 19101 19109
+ 1215 19210
+ 19111 19119
+ 1221 19212
= 19213 18449
= 19212 1
+ 1224 19080
+ 1242 19216
+ 1223 19217
+ 1233 19218
+ 1229 19134
+ 1241 19220
+ 1233 19221
+ 1212 19222
= 19223 1
+ 1233 19217
+ 1223 19225
+ 1212 19221
+ 1233 19227
= 19228 18445
= 19227 1
+ 1233 19216
+ 1242 19231
+ 1212 19220
+ 1241 19233
= 19234 19147
+ 1212 18447
+ 1229 18849
= 19236 19237
+ 1611 8
+ 5 18496
= 19239 19240
all 19241
spec 34 1233 2872
spec 19242 1224 19243
spec 19238 19080 19244
refl 19232
law 19246
subst 19235 19231 19175 19245 19247
+ 1212 19147
+ 1241 18849
= 19249 19250
spec 19242 1242 19243
spec 19251 19216 19252
subst 19230 19232 19176 19248 19253
refl 19226
law 19255
subst 19229 19225 19176 19254 19256
+ 1212 18445
+ 1233 18849
= 19258 19259
spec 19242 1223 19243
spec 19260 19217 19261
subst 19224 19226 19177 19257 19262
+ 1231 19109
+ 1233 19264
+ 19071 19119
+ 1212 19266
= 19267 18849
= 19266 1
+ 1239 19077
+ 1241 19270
+ 1224 19271
+ 1242 19272
+ 1223 19273
+ 1229 19274
+ 1238 19131
+ 1593 19276
+ 1229 19277
+ 1241 19278
+ 1233 19279
+ 1213 19280
= 19281 1
+ 1229 19273
+ 1223 19283
+ 1213 19279
+ 1233 19285
= 19286 18445
= 19285 1
+ 1229 19272
+ 1242 19289
+ 1213 19278
+ 1241 19291
= 19292 19147
= 19291 1
+ 1229 19271
+ 1224 19295
+ 1213 19277
+ 1229 19297
= 19298 18447
= 19297 1
+ 1229 19270
+ 1241 19301
+ 1213 19276
+ 1593 19303
+ 1593 1
= 19304 19305
+ 1238 1
+ 1213 19307
+ 1238 18868
= 19308 19309
+ 18389 8
+ 5 18543
= 19311 19312
all 19313
spec 34 1229 2872
spec 19314 1239 19315
spec 19310 19077 19316
refl 19302
law 19318
subst 19306 19301 19079 19317 19319
+ 1213 19305
+ 1593 18868
= 19321 19322
spec 19314 1241 19315
spec 19323 19270 19324
subst 19300 19302 19080 19320 19325
refl 19296
law 19327
subst 19299 19295 19080 19326 19328
+ 1213 18447
+ 1229 18868
= 19330 19331
spec 19314 1224 19315
spec 19332 19271 19333
subst 19294 19296 19216 19329 19334
refl 19290
law 19336
subst 19293 19289 19216 19335 19337
+ 1213 19147
+ 1241 18868
= 19339 19340
spec 19314 1242 19315
spec 19341 19272 19342
subst 19288 19290 19217 19338 19343
refl 19284
law 19345
subst 19287 19283 19217 19344 19346
+ 1213 18445
+ 1233 18868
= 19348 19349
spec 19314 1223 19315
spec 19350 19273 19351
subst 19282 19284 19218 19347 19352
+ 1230 19109
+ 1229 19354
+ 19070 19119
+ 1213 19356
= 19357 18868
= 19356 1
+ 1230 19108
+ 1223 19360
+ 19070 19118
+ 1233 19362
= 19363 18445
= 19362 1
+ 1230 19107
+ 1242 19366
+ 19070 19117
+ 1241 19368
= 19369 19147
= 19368 1
+ 1230 19106
+ 1224 19372
+ 19070 19116
+ 1229 19374
= 19375 18447
= 19374 1
+ 1230 19105
+ 1241 19378
+ 19070 19115
+ 1593 19380
= 19381 19305
+ 19070 19307
+ 19070 1
+ 1238 19384
= 19383 19385
* 210 213
+ 19387 8
+ 19387 1
+ 5 19389
= 19388 19390
all 19391
spec 34 1230 2872
spec 19392 1239 19393
spec 19386 1238 19394
refl 19379
law 19396
subst 19382 19378 19270 19395 19397
+ 19070 19305
+ 1593 19384
= 19399 19400
spec 19392 1241 19393
spec 19401 19105 19402
subst 19377 19379 19271 19398 19403
refl 19373
law 19405
subst 19376 19372 19271 19404 19406
+ 19070 18447
+ 1229 19384
= 19408 19409
spec 19392 1224 19393
spec 19410 19106 19411
subst 19371 19373 19272 19407 19412
refl 19367
law 19414
subst 19370 19366 19272 19413 19415
+ 19070 19147
+ 1241 19384
= 19417 19418
spec 19392 1242 19393
spec 19419 19107 19420
subst 19365 19367 19273 19416 19421
refl 19361
law 19423
subst 19364 19360 19273 19422 19424
+ 19070 18445
+ 1233 19384
= 19426 19427
spec 19392 1223 19393
spec 19428 19108 19429
subst 19359 19361 19274 19425 19430
refl 19355
law 19432
subst 19358 19354 19274 19431 19433
+ 19071 1
+ 1213 19384
= 19435 19436
+ 18389 5
+ 19438 1
= 19439 19311
all 19440
spec 23 1229 2872
spec 19441 1230 19442
spec 19437 19109 19443
subst 19269 19355 19275 19434 19444
subst 19269 19275 19218 19353 19445
refl 19265
law 19447
subst 19268 19264 19218 19446 19448
+ 19111 1
+ 1212 19435
= 19450 19451
+ 1611 5
+ 19453 1
= 19454 19239
all 19455
spec 23 1233 2872
spec 19456 1231 19457
spec 19452 19109 19458
subst 19215 19265 19219 19449 19459
subst 19215 19219 19177 19263 19460
refl 19211
law 19462
subst 19214 19210 19177 19461 19463
+ 19112 1
+ 1221 19450
= 19465 19466
spec 18596 19101 18597
spec 19467 19109 19468
subst 19174 19211 19178 19464 19469
subst 19174 19178 19129 19209 19470
refl 19170
law 19472
subst 19173 19169 19129 19471 19473
+ 19113 1
+ 1562 19465
= 19475 19476
+ 1610 5
+ 19478 1
= 19479 19152
all 19480
spec 23 1232 2872
spec 19481 19102 19482
spec 19477 19109 19483
subst 19127 19170 19130 19474 19484
subst 19127 19130 19086 19168 19485
refl 19123
law 19487
subst 19126 19122 19086 19486 19488
+ 19114 1
+ 1215 19475
= 19490 19491
spec 18612 19103 18613
spec 19492 19109 19493
subst 19121 19123 19087 19489 19494
+ 19104 1245
+ 19114 19097
= 19497 19490
= 19097 1
+ 1242 19106
+ 19500 1225
+ 1241 19116
+ 19502 18406
= 19503 1
+ 1223 19107
+ 1242 19505
+ 1241 18445
+ 1233 19147
= 19507 19508
+ 1593 8
+ 5 19305
= 19510 19511
all 19512
spec 34 1242 2872
spec 19513 1223 19514
spec 19509 19107 19515
+ 19106 1225
+ 1242 19517
+ 19116 18406
+ 1241 19519
= 19520 19147
= 19519 1
+ 1224 19105
+ 1223 19523
+ 1241 19524
+ 1229 19115
+ 1233 19526
+ 1593 19527
= 19528 1
+ 1241 19523
+ 1223 19530
+ 1593 19526
+ 1233 19532
= 19533 18445
+ 1593 18447
+ 1229 19305
= 19535 19536
+ 1592 8
+ 1592 1
+ 5 19539
= 19538 19540
all 19541
spec 34 1241 2872
spec 19542 1224 19543
spec 19537 19105 19544
refl 19531
law 19546
subst 19534 19530 19107 19545 19547
+ 1593 18445
+ 1233 19305
= 19549 19550
spec 19542 1223 19543
spec 19551 19523 19552
subst 19529 19531 19505 19548 19553
+ 19105 1225
+ 1241 19555
+ 19115 18406
+ 1593 19557
= 19558 19305
= 19557 1
+ 1224 1238
+ 1223 19561
+ 1239 19562
+ 1229 19093
+ 1233 19564
+ 1238 19565
= 19566 1
+ 1239 19561
+ 1223 19568
+ 1238 19564
+ 1233 19570
= 19571 18445
+ 1238 18447
+ 1229 19307
= 19573 19574
+ 19093 8
+ 19093 1
+ 5 19577
= 19576 19578
all 19579
spec 34 1239 2872
spec 19580 1224 19581
spec 19575 1238 19582
refl 19569
law 19584
subst 19572 19568 19523 19583 19585
+ 1238 18445
+ 1233 19307
= 19587 19588
spec 19580 1223 19581
spec 19589 19561 19590
subst 19567 19569 19524 19586 19591
+ 1238 1225
+ 1239 19593
+ 19093 18406
+ 1238 19595
= 19596 19307
= 19595 1
+ 1238 1224
+ 1223 19599
+ 19093 1229
+ 1233 19601
= 19602 18445
+ 1 19093
= 19577 19604
spec 15 1238 2872
spec 19605 1224 19606
refl 19600
law 19608
subst 19603 19599 19561 19607 19609
+ 19093 18445
+ 1233 19577
= 19611 19612
* 210 209
+ 19614 8
+ 19614 1
+ 5 19616
= 19615 19617
all 19618
spec 34 1238 2872
spec 19619 1223 19620
spec 19613 1224 19621
subst 19598 19600 19562 19610 19622
refl 19594
law 19624
subst 19597 19593 19562 19623 19625
+ 19115 1
+ 1238 19577
= 19627 19628
+ 19093 5
+ 19630 1
= 19631 19576
all 19632
spec 23 1239 2872
spec 19633 1238 19634
spec 19629 1225 19635
subst 19560 19594 19563 19626 19636
subst 19560 19563 19524 19592 19637
refl 19556
law 19639
subst 19559 19555 19524 19638 19640
+ 19116 1
+ 1593 19627
= 19642 19643
+ 1592 5
+ 19645 1
= 19646 19538
all 19647
spec 23 1241 2872
spec 19648 19105 19649
spec 19644 1225 19650
subst 19522 19556 19525 19641 19651
subst 19522 19525 19505 19554 19652
refl 19518
law 19654
subst 19521 19517 19505 19653 19655
+ 19502 1
+ 1241 19642
= 19657 19658
+ 1593 5
+ 19660 1
= 19661 19510
all 19662
spec 23 1242 2872
spec 19663 19106 19664
spec 19659 1225 19665
subst 19504 19518 19506 19656 19666
subst 19504 19506 19109 19516 19667
= 19097 18701
= 19096 1
+ 1242 1241
+ 19105 19671
+ 1241 1593
+ 19115 19673
= 19674 1
+ 1241 1238
+ 1242 19676
+ 1239 19677
+ 1593 19093
+ 1241 19679
+ 1238 19680
= 19681 1
+ 1239 19676
+ 1242 19683
+ 1238 19679
+ 1241 19685
= 19686 19147
+ 1238 19305
+ 1593 19307
= 19688 19689
spec 19580 1241 19581
spec 19690 1238 19691
refl 19684
law 19693
subst 19687 19683 19106 19692 19694
+ 1238 19147
+ 1241 19307
= 19696 19697
spec 19580 1242 19581
spec 19698 19676 19699
subst 19682 19684 19500 19695 19700
+ 1238 19671
+ 1239 19702
+ 19093 19673
+ 1238 19704
= 19705 19307
= 19704 1
+ 1238 1241
+ 1242 19708
+ 19093 1593
+ 1241 19710
= 19711 19147
spec 19605 1241 19606
refl 19709
law 19714
subst 19712 19708 19676 19713 19715
+ 19093 19147
+ 1241 19577
= 19717 19718
spec 19619 1242 19620
spec 19719 1241 19720
subst 19707 19709 19677 19716 19721
refl 19703
law 19723
subst 19706 19702 19677 19722 19724
spec 19629 19671 19635
subst 19675 19703 19678 19725 19726
subst 19675 19678 19500 19701 19727
+ 19105 1243
+ 19115 19095
= 19730 19627
+ 1 1593
= 19305 19732
spec 15 1241 2872
spec 19733 1242 19734
refl 19729
law 19736
subst 19731 1243 19671 19735 19737
+ 1 19095
= 19096 19739
spec 19605 1239 19606
refl 1244
law 19742
subst 19740 1240 19105 19741 19743
subst 19670 19729 19672 19738 19744
subst 19670 19672 19500 19728 19745
refl 1245
law 19747
subst 19669 1244 19500 19746 19748
subst 19499 19501 19109 19668 19749
refl 19496
law 19751
subst 19498 1245 19109 19750 19752
+ 1 19097
= 19098 19754
= 19092 1
+ 1232 19101
+ 19757 18714
+ 1562 19111
+ 19759 18716
= 19760 1
+ 1216 19102
+ 1232 19762
+ 1562 18428
+ 1215 19149
= 19764 19765
spec 19156 1216 19157
spec 19766 19102 19767
+ 19101 18714
+ 1232 19769
+ 19111 18716
+ 1562 19771
= 19772 19149
= 19771 1
+ 1215 1231
+ 1216 19775
+ 1233 19776
+ 1221 19071
+ 1215 19778
+ 1212 19779
= 19780 1
+ 1233 19775
+ 1216 19782
+ 1212 19778
+ 1215 19784
= 19785 18428
+ 1212 18449
+ 1221 18849
= 19787 19788
spec 19242 1215 19243
spec 19789 1231 19790
refl 19783
law 19792
subst 19786 19782 19102 19791 19793
+ 1212 18428
+ 1215 18849
= 19795 19796
spec 19242 1216 19243
spec 19797 19775 19798
subst 19781 19783 19762 19794 19799
+ 1231 18714
+ 1233 19801
+ 19071 18716
+ 1212 19803
= 19804 18849
= 19803 1
+ 1215 1230
+ 1216 19807
+ 1229 19808
+ 1221 19070
+ 1215 19810
+ 1213 19811
= 19812 1
+ 1229 19807
+ 1216 19814
+ 1213 19810
+ 1215 19816
= 19817 18428
+ 1213 18449
+ 1221 18868
= 19819 19820
spec 19314 1215 19315
spec 19821 1230 19822
refl 19815
law 19824
subst 19818 19814 19775 19823 19825
+ 1213 18428
+ 1215 18868
= 19827 19828
spec 19314 1216 19315
spec 19829 19807 19830
subst 19813 19815 19776 19826 19831
+ 1230 18714
+ 1229 19833
+ 19070 18716
+ 1213 19835
= 19836 18868
= 19835 1
+ 1230 1215
+ 1216 19839
+ 19070 1221
+ 1215 19841
= 19842 18428
+ 1 19070
= 19384 19844
spec 15 1230 2872
spec 19845 1215 19846
refl 19840
law 19848
subst 19843 19839 19807 19847 19849
+ 19070 18428
+ 1215 19384
= 19851 19852
spec 19392 1216 19393
spec 19853 1215 19854
subst 19838 19840 19808 19850 19855
refl 19834
law 19857
subst 19837 19833 19808 19856 19858
spec 19437 18714 19443
subst 19806 19834 19809 19859 19860
subst 19806 19809 19776 19832 19861
refl 19802
law 19863
subst 19805 19801 19776 19862 19864
spec 19452 18714 19458
subst 19774 19802 19777 19865 19866
subst 19774 19777 19762 19800 19867
refl 19770
law 19869
subst 19773 19769 19762 19868 19870
+ 19759 1
+ 1562 19450
= 19872 19873
spec 19481 19101 19482
spec 19874 18714 19875
subst 19761 19770 19763 19871 19876
subst 19761 19763 19104 19768 19877
+ 19757 605
+ 19759 18403
= 19880 19872
refl 19879
law 19882
subst 19881 605 18714 18801 19883
= 19092 18805
= 19091 1
+ 1234 1231
+ 19072 1
+ 1562 18849
= 19888 19889
spec 19481 1233 19482
spec 19890 1231 19891
+ 1234 623
+ 19072 19090
= 19894 19888
= 19090 1
+ 1230 1229
spec 19845 1229 19846
+ 1230 622
+ 19070 280
= 19900 19384
spec 18794 17 18795
refl 19899
law 19903
subst 19901 622 1229 19902 19904
+ 1 280
= 19090 19906
spec 18786 94 18787
refl 623
law 19909
subst 19907 621 1230 19908 19910
subst 19896 19899 19897 19905 19911
subst 19896 19897 1231 19898 19912
refl 19893
law 19914
subst 19895 623 1231 19913 19915
+ 1 19090
= 19091 19917
= 19088 1
+ 1233 1232
+ 1 1212
= 18849 19921
spec 15 1233 2872
spec 19922 1232 19923
+ 1233 619
+ 1212 694
= 19926 18849
spec 18813 1 18814
refl 19925
law 19929
subst 19927 619 1232 19928 19930
+ 1 694
= 19088 19932
spec 18821 5 18822
refl 620
law 19935
subst 19933 618 1233 19934 19936
subst 19919 19925 19920 19931 19937
subst 19919 19920 1234 19924 19938
refl 624
law 19940
subst 19918 620 1234 19939 19941
subst 19886 19893 19887 19916 19942
subst 19886 19887 19757 19892 19943
refl 625
law 19945
subst 19885 624 19757 19944 19946
subst 19756 19879 19758 19884 19947
subst 19756 19758 19104 19878 19948
refl 1246
law 19950
subst 19755 625 19104 19949 19951
subst 19100 19496 19110 19753 19952
subst 19100 19110 19087 19495 19953
subst 19099 1246 19087 19954 19951
+ 19109 19104
+ 19119 19114
= 19957 1
+ 1216 19085
+ 1223 19959
spec 18847 19085 18854
+ 19108 19104
+ 1223 19962
+ 19118 19114
+ 1233 19964
= 19965 18445
= 19964 1
+ 1216 19084
+ 1242 19968
+ 1241 18428
+ 1215 19147
= 19970 19971
spec 19513 1216 19514
spec 19972 19084 19973
+ 19107 19104
+ 1242 19975
+ 19117 19114
+ 1241 19977
= 19978 19147
= 19977 1
+ 1232 19082
+ 1216 19981
+ 1224 19982
+ 1562 19136
+ 1215 19984
+ 1229 19985
= 19986 1
+ 1224 19981
+ 1216 19988
+ 1229 19984
+ 1215 19990
= 19991 18428
+ 1229 19149
+ 1562 18447
= 19993 19994
spec 18871 1232 18872
spec 19995 19082 19996
refl 19989
law 19998
subst 19992 19988 19084 19997 19999
spec 18866 19981 18873
subst 19987 19989 19968 20000 20001
+ 19106 19104
+ 1224 20003
+ 19116 19114
+ 1229 20005
= 20006 18447
= 20005 1
+ 1233 19079
+ 1215 20009
+ 1232 20010
+ 1216 20011
+ 1241 20012
+ 1212 19133
+ 1221 20014
+ 1562 20015
+ 1215 20016
+ 1593 20017
= 20018 1
+ 1241 20011
+ 1216 20020
+ 1593 20016
+ 1215 20022
= 20023 18428
= 20022 1
+ 1241 20010
+ 1232 20026
+ 1593 20015
+ 1562 20028
= 20029 19149
= 20028 1
+ 1241 20009
+ 1215 20032
+ 1593 20014
+ 1221 20034
= 20035 18449
+ 1593 18849
+ 1212 19305
= 20037 20038
spec 19542 1233 19543
spec 20039 19079 20040
refl 20033
law 20042
subst 20036 20032 19081 20041 20043
+ 1593 18449
+ 1221 19305
= 20045 20046
spec 19542 1215 19543
spec 20047 20009 20048
subst 20031 20033 19082 20044 20049
refl 20027
law 20051
subst 20030 20026 19082 20050 20052
+ 1593 19149
+ 1562 19305
= 20054 20055
spec 19542 1232 19543
spec 20056 20010 20057
subst 20025 20027 19981 20053 20058
refl 20021
law 20060
subst 20024 20020 19981 20059 20061
+ 1593 18428
+ 1215 19305
= 20063 20064
spec 19542 1216 19543
spec 20065 20011 20066
subst 20019 20021 19982 20062 20067
+ 19105 19104
+ 1241 20069
+ 19115 19114
+ 1593 20071
= 20072 19305
= 20071 1
+ 1233 19078
+ 1215 20075
+ 1232 20076
+ 1216 20077
+ 1239 20078
+ 1212 19132
+ 1221 20080
+ 1562 20081
+ 1215 20082
+ 1238 20083
= 20084 1
+ 1239 20077
+ 1216 20086
+ 1238 20082
+ 1215 20088
= 20089 18428
= 20088 1
+ 1239 20076
+ 1232 20092
+ 1238 20081
+ 1562 20094
= 20095 19149
= 20094 1
+ 1239 20075
+ 1215 20098
+ 1238 20080
+ 1221 20100
= 20101 18449
+ 1238 18849
+ 1212 19307
= 20103 20104
spec 19580 1233 19581
spec 20105 19078 20106
refl 20099
law 20108
subst 20102 20098 20009 20107 20109
+ 1238 18449
+ 1221 19307
= 20111 20112
spec 19580 1215 19581
spec 20113 20075 20114
subst 20097 20099 20010 20110 20115
refl 20093
law 20117
subst 20096 20092 20010 20116 20118
+ 1238 19149
+ 1562 19307
= 20120 20121
spec 19580 1232 19581
spec 20122 20076 20123
subst 20091 20093 20011 20119 20124
refl 20087
law 20126
subst 20090 20086 20011 20125 20127
+ 1238 18428
+ 1215 19307
= 20129 20130
spec 19580 1216 19581
spec 20131 20077 20132
subst 20085 20087 20012 20128 20133
+ 1238 19104
+ 1239 20135
+ 19093 19114
+ 1238 20137
= 20138 19307
= 20137 1
+ 1238 19103
+ 1216 20141
+ 19093 19113
+ 1215 20143
= 20144 18428
= 20143 1
+ 1238 19102
+ 1232 20147
+ 19093 19112
+ 1562 20149
= 20150 19149
= 20149 1
+ 1238 19101
+ 1215 20153
+ 19093 19111
+ 1221 20155
= 20156 18449
= 20155 1
+ 1238 1231
+ 1233 20159
+ 19093 19071
+ 1212 20161
= 20162 18849
= 20161 1
+ 1238 1230
+ 1229 20165
+ 19093 19070
+ 1213 20167
= 20168 18868
spec 19605 1230 19606
refl 20166
law 20171
subst 20169 20165 19077 20170 20172
+ 19093 18868
+ 1213 19577
= 20174 20175
spec 19619 1229 19620
spec 20176 1230 20177
subst 20164 20166 19078 20173 20178
refl 20160
law 20180
subst 20163 20159 19078 20179 20181
+ 19093 18849
+ 1212 19577
= 20183 20184
spec 19619 1233 19620
spec 20185 1231 20186
subst 20158 20160 20075 20182 20187
refl 20154
law 20189
subst 20157 20153 20075 20188 20190
+ 19093 18449
+ 1221 19577
= 20192 20193
spec 19619 1215 19620
spec 20194 19101 20195
subst 20152 20154 20076 20191 20196
refl 20148
law 20198
subst 20151 20147 20076 20197 20199
+ 19093 19149
+ 1562 19577
= 20201 20202
spec 19619 1232 19620
spec 20203 19102 20204
subst 20146 20148 20077 20200 20205
refl 20142
law 20207
subst 20145 20141 20077 20206 20208
+ 19093 18428
+ 1215 19577
= 20210 20211
spec 19619 1216 19620
spec 20212 19103 20213
subst 20140 20142 20078 20209 20214
refl 20136
law 20216
subst 20139 20135 20078 20215 20217
spec 19629 19104 19635
subst 20074 20136 20079 20218 20219
subst 20074 20079 20012 20134 20220
refl 20070
law 20222
subst 20073 20069 20012 20221 20223
spec 19644 19104 19650
subst 20008 20070 20013 20224 20225
subst 20008 20013 19982 20068 20226
refl 20004
law 20228
subst 20007 20003 19982 20227 20229
+ 19117 1
+ 1229 19642
= 20231 20232
spec 18973 19106 18974
spec 20233 19104 20234
subst 19980 20004 19983 20230 20235
subst 19980 19983 19968 20002 20236
refl 19976
law 20238
subst 19979 19975 19968 20237 20239
+ 19118 1
+ 1241 20231
= 20241 20242
spec 19663 19107 19664
spec 20243 19104 20244
subst 19967 19976 19969 20240 20245
subst 19967 19969 19959 19974 20246
refl 19963
law 20248
subst 19966 19962 19959 20247 20249
+ 19119 1
+ 1233 20241
= 20251 20252
spec 18988 19108 18989
spec 20253 19104 20254
subst 19958 19963 19960 20250 20255
subst 19958 19960 19087 19961 20256
+ 19109 1236
+ 19119 19074
= 20259 20251
= 19074 1
+ 19757 1217
+ 19759 18391
= 20263 19872
refl 20262
law 20265
subst 20264 1217 18714 18782 20266
+ 1 18391
= 19074 20268
= 19073 1
+ 1233 1230
+ 1232 20271
+ 1229 20272
+ 1212 19070
+ 1562 20274
+ 1213 20275
= 20276 1
+ 1229 20271
+ 1232 20278
+ 1213 20274
+ 1562 20280
= 20281 19149
+ 1213 18849
+ 1212 18868
= 20283 20284
spec 19314 1233 19315
spec 20285 1230 20286
refl 20279
law 20288
subst 20282 20278 19101 20287 20289
+ 1213 19149
+ 1562 18868
= 20291 20292
spec 19314 1232 19315
spec 20293 20271 20294
subst 20277 20279 19757 20290 20295
+ 1230 1234
+ 1229 20297
+ 19070 19072
+ 1213 20299
= 20300 18868
= 20299 1
+ 1230 1233
+ 1232 20303
+ 19070 1212
+ 1562 20305
= 20306 19149
spec 19845 1233 19846
refl 20304
law 20309
subst 20307 20303 20271 20308 20310
+ 19070 19149
+ 1562 19384
= 20312 20313
spec 19392 1232 19393
spec 20314 1233 20315
subst 20302 20304 20272 20311 20316
refl 20298
law 20318
subst 20301 20297 20272 20317 20319
spec 19437 1234 19443
subst 20270 20298 20273 20320 20321
subst 20270 20273 19757 20296 20322
refl 1236
law 20324
subst 20269 1235 19757 20323 20325
subst 20261 20262 19758 20267 20326
subst 20261 19758 19104 19878 20327
refl 20258
law 20329
subst 20260 1236 19104 20328 20330
+ 1 19074
= 19075 20332
= 19069 1
+ 19500 600
+ 19502 18387
= 20336 19657
refl 20335
law 20338
subst 20337 600 1225 19032 20339
= 19069 19036
= 19068 1
+ 19671 19105
+ 19673 1
+ 1241 19305
= 20344 20345
spec 19663 1241 19664
spec 20346 19105 20347
+ 19671 614
+ 19673 19067
= 20350 20344
= 19067 1
+ 1238 613
+ 19093 612
= 20354 19577
spec 18786 17 18787
refl 20353
law 20357
subst 20355 613 1239 20356 20358
+ 1 612
= 19067 20360
spec 18794 94 18795
refl 614
law 20363
subst 20361 612 1238 20362 20364
subst 20352 20353 1240 20359 20365
subst 20352 1240 19105 19741 20366
refl 20349
law 20368
subst 20351 614 19105 20367 20369
+ 1 19067
= 19068 20371
= 19066 1
+ 1241 610
+ 1593 609
= 20375 19305
spec 18821 1 18822
refl 20374
law 20378
subst 20376 610 1242 20377 20379
+ 1 609
= 19066 20381
spec 18813 5 18814
refl 611
law 20384
subst 20382 609 1241 20383 20385
subst 20373 20374 1243 20380 20386
subst 20373 1243 19671 19735 20387
refl 615
law 20389
subst 20372 611 19671 20388 20390
subst 20342 20349 20343 20370 20391
subst 20342 20343 19500 20348 20392
refl 616
law 20394
subst 20341 615 19500 20393 20395
subst 20334 20335 19501 20340 20396
subst 20334 19501 19109 19668 20397
refl 1237
law 20399
subst 20333 616 19109 20398 20400
subst 19076 20258 19956 20331 20401
subst 19076 19956 19087 20257 20402
subst 19076 19087 1246 19955 20403
mp 1247 19065 20404
intro 20405
gen 20406
gen 20407
gen 20408
gen 20409
gen 20410
gen 20411
gen 20412
gen 20413
mp 1258 18385 20414
intro 20415
+ 1160 688
+ 1168 696
= 20417 20418
+ 1157 685
+ 1165 693
= 20420 20421
+ 15107 17617
+ 15102 17621
= 20423 20424
+ 15108 1
+ 15103 17622
= 20426 20427
+ 17617 1
+ 15109 20429
+ 15104 17623
= 20430 20431
imp 20428 20432
imp 20425 20433
+ 15140 1160
+ 15136 1168
= 20435 20436
+ 1165 1
+ 1157 5
= 20438 20439
+ 1160 1
+ 15141 20441
+ 1168 5
+ 15137 20443
= 20442 20444
imp 20440 20445
imp 20437 20446
all 20447
+ 15171 15108
+ 15167 15103
= 20449 20450
+ 15102 1
= 20452 18
+ 15172 20426
+ 15167 17
+ 15103 5
+ 20455 20456
= 20454 20457
imp 20453 20458
imp 20451 20459
all 20460
all 20461
+ 15206 1165
+ 15202 1157
= 20463 20464
+ 15206 94
+ 20466 20438
+ 15202 17
+ 20468 20439
= 20467 20469
imp 458 20470
imp 20465 20471
all 20472
all 20473
all 20474
+ 15243 214
+ 15239 15107
= 20476 20477
+ 15243 94
+ 20479 848
+ 15239 17
+ 15107 5
+ 20481 20482
= 20480 20483
imp 458 20484
imp 20478 20485
all 20486
all 20487
all 20488
all 20489
+ 15289 214
+ 15285 210
= 20491 20492
+ 15289 94
+ 20494 848
+ 15285 17
+ 20496 851
= 20495 20497
imp 458 20498
imp 20493 20499
all 20500
all 20501
all 20502
all 20503
all 20504
+ 15342 214
= 20506 845
+ 15342 94
+ 20508 848
= 20509 852
imp 458 20510
imp 20507 20511
all 20512
all 20513
all 20514
all 20515
all 20516
all 20517
spec 862 1157 2872
spec 20518 1165 20519
spec 20505 693 20520
spec 20490 685 20521
spec 20475 1160 20522
spec 20462 1168 20523
spec 20448 696 20524
spec 20434 688 20525
+ 1343 193
+ 508 513
= 20527 20528
+ 198 1
= 20530 844
+ 250 524
+ 15107 20532
+ 1167 701
+ 15102 20534
= 20533 20535
imp 20531 20536
imp 20529 20537
+ 1345 513
+ 1343 515
= 20539 20540
+ 15140 517
+ 15136 525
= 20542 20543
imp 490 20544
imp 20541 20545
all 20546
+ 1340 515
+ 1345 510
= 20548 20549
+ 197 1
= 20551 18
+ 15692 7180
+ 15689 7176
= 20553 20554
imp 20552 20555
imp 20550 20556
all 20557
all 20558
+ 1338 510
+ 1340 508
= 20560 20561
+ 1342 540
+ 1352 531
= 20563 20564
imp 458 20565
imp 20562 20566
all 20567
all 20568
all 20569
+ 2600 214
+ 1338 1343
= 20571 20572
+ 598 1354
+ 7956 20574
+ 1344 604
+ 7961 20576
= 20575 20577
imp 458 20578
imp 20573 20579
all 20580
all 20581
all 20582
all 20583
+ 2598 214
+ 2600 210
= 20585 20586
= 11232 11234
imp 458 20588
imp 20587 20589
all 20590
all 20591
all 20592
all 20593
all 20594
+ 2595 214
= 20596 845
= 11309 11312
imp 458 20598
imp 20597 20599
all 20600
all 20601
all 20602
all 20603
all 20604
all 20605
spec 1144 508 2872
spec 20606 510 20607
spec 20595 193 20608
spec 20584 197 20609
spec 20570 209 20610
spec 20559 213 20611
spec 20547 94 20612
spec 20538 17 20613
mp 1148 20614 2872
mp 481 20615 2872
mp 20422 20526 20616
= 20418 20417
+ 15103 1
+ 15108 17618
= 20619 20620
= 20620 20619
imp 20621 20622
+ 1157 1
+ 1165 5
= 20624 20625
= 20625 20624
imp 20626 20627
all 20628
+ 15107 1
= 20630 18
= 18 20630
imp 20631 20632
all 20633
all 20634
spec 912 1168 2872
spec 20635 1160 20636
spec 20629 688 20637
spec 20623 696 20638
+ 510 194
= 20640 914
= 12577 455
+ 299 707
+ 15103 20643
+ 692 695
+ 15108 20645
= 20644 20646
imp 20642 20647
imp 20641 20648
+ 209 1
+ 213 5
= 20650 20651
+ 1157 702
+ 1165 708
= 20653 20654
imp 20652 20655
imp 1148 20656
all 20657
= 20530 18
+ 15106 521
+ 20660 5240
+ 2113 1363
+ 20662 5235
= 20661 20663
imp 20659 20664
imp 20529 20665
all 20666
all 20667
= 7538 7540
imp 458 20669
imp 20541 20670
all 20671
all 20672
all 20673
+ 1340 214
= 20675 20549
+ 598 530
+ 7858 20677
+ 538 604
+ 7861 20679
= 20678 20680
imp 458 20681
imp 20676 20682
all 20683
all 20684
all 20685
all 20686
+ 1338 214
+ 1340 210
= 20688 20689
+ 1342 600
+ 1352 605
= 20691 20692
imp 458 20693
imp 20690 20694
all 20695
all 20696
all 20697
all 20698
all 20699
= 20571 845
+ 7955 295
+ 20702 600
+ 280 7960
+ 20704 605
= 20703 20705
imp 458 20706
imp 20701 20707
all 20708
all 20709
all 20710
all 20711
all 20712
all 20713
spec 1144 515 2872
spec 20714 513 20715
spec 20700 194 20716
spec 20687 198 20717
spec 20674 210 20718
spec 20668 214 20719
spec 20658 5 20720
spec 20649 1 20721
mp 1151 20722 2872
mp 461 20723 2872
mp 20618 20639 20724
mp 20419 20617 20725
mp 1171 2872 20726
+ 1178 703
+ 1187 709
= 20728 20729
+ 15117 17911
+ 15113 17628
= 20731 20732
+ 17911 1
+ 15118 20734
+ 15114 17629
= 20735 20736
imp 20428 20737
imp 20733 20738
+ 15147 17931
+ 15144 17928
= 20740 20741
+ 17931 1
+ 15148 20743
+ 17928 5
+ 15145 20745
= 20744 20746
imp 20440 20747
imp 20742 20748
all 20749
+ 15181 17955
+ 15176 17951
= 20751 20752
+ 17955 1
+ 15182 20754
+ 15176 17
+ 17951 5
+ 20756 20757
= 20755 20758
imp 20453 20759
imp 20753 20760
all 20761
all 20762
+ 15217 1187
+ 15212 1178
= 20764 20765
+ 15217 94
+ 1187 1
+ 20767 20768
+ 15212 17
+ 1178 5
+ 20770 20771
= 20769 20772
imp 458 20773
imp 20766 20774
all 20775
all 20776
all 20777
+ 15258 214
+ 16377 15117
= 20779 20780
+ 15258 94
+ 20782 848
+ 16377 17
+ 15117 5
+ 20784 20785
= 20783 20786
imp 458 20787
imp 20781 20788
all 20789
all 20790
all 20791
all 20792
+ 16404 214
+ 16409 210
= 20794 20795
+ 16404 94
+ 20797 848
+ 16409 17
+ 20799 851
= 20798 20800
imp 458 20801
imp 20796 20802
all 20803
all 20804
all 20805
all 20806
all 20807
+ 16439 214
= 20809 845
+ 16439 94
+ 20811 848
= 20812 852
imp 458 20813
imp 20810 20814
all 20815
all 20816
all 20817
all 20818
all 20819
all 20820
spec 862 1178 2872
spec 20821 1187 20822
spec 20808 709 20823
spec 20793 703 20824
spec 20778 1160 20825
spec 20763 1168 20826
spec 20750 696 20827
spec 20739 688 20828
+ 1177 300
+ 1186 286
= 20830 20831
+ 1174 702
+ 1183 708
= 20833 20834
+ 9634 17909
+ 9639 17626
= 20836 20837
+ 15116 1
+ 15112 17627
= 20839 20840
+ 17909 1
+ 15117 20842
= 20843 20732
imp 20841 20844
imp 20838 20845
+ 9699 543
+ 9706 534
= 20847 20848
+ 2105 1
+ 2114 5
= 20850 20851
+ 543 1
+ 15147 20853
+ 534 5
+ 15144 20855
= 20854 20856
imp 20852 20857
imp 20849 20858
all 20859
+ 9759 9463
+ 10372 9458
= 20861 20862
+ 15180 1
= 20864 18
+ 9463 1
+ 15181 20866
+ 10372 17
+ 9458 5
+ 20868 20869
= 20867 20870
imp 20865 20871
imp 20863 20872
all 20873
all 20874
+ 10448 1183
+ 10455 1174
= 20876 20877
+ 10448 94
+ 1183 1
+ 20879 20880
+ 10455 17
+ 1174 5
+ 20882 20883
= 20881 20884
imp 458 20885
imp 20878 20886
all 20887
all 20888
all 20889
+ 10528 214
+ 10535 9634
= 20891 20892
+ 10528 94
+ 20894 848
+ 10535 17
+ 9634 5
+ 20896 20897
= 20895 20898
imp 458 20899
imp 20893 20900
all 20901
all 20902
all 20903
all 20904
+ 10607 214
+ 10614 210
= 20906 20907
+ 10607 94
+ 20909 848
+ 10614 17
+ 20911 851
= 20910 20912
imp 458 20913
imp 20908 20914
all 20915
all 20916
all 20917
all 20918
all 20919
+ 10671 214
= 20921 845
+ 10671 94
+ 20923 848
= 20924 852
imp 458 20925
imp 20922 20926
all 20927
all 20928
all 20929
all 20930
all 20931
all 20932
spec 862 1174 2872
spec 20933 1183 20934
spec 20920 708 20935
spec 20905 702 20936
spec 20890 1177 20937
spec 20875 1186 20938
spec 20860 286 20939
spec 20846 300 20940
+ 684 524
+ 9634 20942
+ 533 701
+ 9639 20944
= 20943 20945
imp 20642 20946
imp 20529 20947
+ 9699 517
+ 9706 525
= 20949 20950
imp 20652 20951
imp 20541 20952
all 20953
+ 9758 1372
+ 20955 7180
+ 10371 1341
+ 20957 7176
= 20956 20958
imp 20659 20959
imp 20550 20960
all 20961
all 20962
spec 20570 210 20610
spec 20963 214 20964
spec 20954 5 20965
spec 20948 1 20966
mp 1148 20967 2872
mp 461 20968 2872
mp 20835 20941 20969
+ 229 707
+ 15116 20971
+ 233 695
+ 15112 20973
= 20972 20974
imp 20531 20975
imp 20641 20976
+ 2105 702
+ 2114 708
= 20978 20979
imp 490 20980
imp 1148 20981
all 20982
+ 15700 5240
+ 15696 5235
= 20984 20985
imp 20552 20986
imp 20529 20987
all 20988
all 20989
spec 20674 209 20718
spec 20990 213 20991
spec 20983 94 20992
spec 20977 17 20993
mp 1151 20994 2872
mp 481 20995 2872
mp 20832 20970 20996
mp 20730 20829 20997
mp 20419 20998 20725
mp 1190 20727 20999
intro 21000
intro 21001
mp 461 2872 2872
intro 21003
intro 21004
mp 483 2872 21005
intro 21006
dne 21007
mp 461 21002 21008
intro 21009
mp 481 2872 2872
intro 21011
intro 21012
mp 483 2872 21013
intro 21014
dne 21015
mp 481 21010 21016
intro 21017
mp 484 21018 2872
intro 21019
mp 1151 2872 2872
intro 21021
intro 21022
mp 1153 2872 21023
intro 21024
dne 21025
mp 1151 21020 21026
intro 21027
mp 1148 2872 2872
intro 21029
intro 21030
mp 1153 2872 21031
intro 21032
dne 21033
mp 1148 21028 21034
intro 21035
mp 1154 21036 2872
intro 21037
intro 21038
gen 21039
gen 21040
gen 21041
gen 21042
gen 21043
gen 21044
gen 21045
gen 21046
gen 21047
gen 21048
gen 21049
gen 21050
gen 21051
gen 21052
gen 21053
gen 21054
mp 1211 20416 21055
intro 21056
= 1037 1032
+ 296 623
+ 282 614
= 21059 21060
+ 18386 19090
+ 18402 19067
= 21062 21063
+ 19067 1
+ 19090 18403
= 21065 21066
+ 18386 1
= 21068 18404
imp 21067 21069
imp 21064 21070
+ 247 303
+ 230 289
= 21072 21073
+ 289 1
+ 303 5
= 21075 21076
+ 247 1
+ 230 5
= 21078 21079
imp 21077 21080
imp 21074 21081
all 21082
+ 226 245
+ 21084 17
+ 253 249
+ 236 287
+ 21086 21087
= 21085 21088
+ 21087 1
= 21090 18
+ 21084 1
+ 21086 5
= 21092 21093
imp 21091 21094
imp 21089 21095
all 21096
all 21097
+ 227 17
+ 244 94
= 21099 21100
+ 227 1
+ 244 5
= 21102 21103
imp 458 21104
imp 21101 21105
all 21106
all 21107
all 21108
+ 2098 225
+ 21110 17
= 21111 456
+ 21110 1
= 21113 460
imp 458 21114
imp 21112 21115
all 21116
all 21117
all 21118
all 21119
spec 468 296 2872
spec 21120 282 21121
spec 21109 614 21122
spec 21098 623 21123
spec 21083 605 21124
spec 21071 600 21125
+ 209 213
= 474 21127
+ 246 619
+ 19089 610
+ 21129 21130
+ 302 687
+ 288 599
+ 21132 21133
= 21131 21134
imp 21128 21135
= 952 962
+ 688 620
+ 696 611
= 21138 21139
imp 21137 21140
all 21141
+ 194 198
= 12728 21143
+ 66 687
+ 5139 21145
+ 694 67
+ 5143 21147
= 21146 21148
imp 21144 21149
all 21150
all 21151
+ 708 875
+ 702 868
= 21153 21154
imp 487 21155
all 21156
all 21157
all 21158
+ 513 17
= 21160 456
+ 514 604
+ 21162 875
+ 598 524
+ 21164 868
= 21163 21165
imp 21161 21166
all 21167
all 21168
all 21169
all 21170
spec 1133 209 2872
spec 21171 213 21172
spec 21159 210 21173
spec 21152 214 21174
spec 21142 94 21175
spec 21136 17 21176
mp 846 21177 2872
mp 21061 21126 21178
+ 1240 600
+ 1231 605
= 21180 21181
+ 614 1231
+ 623 1240
= 21183 21184
+ 19067 19071
+ 19090 19094
= 21186 21187
+ 19094 1
+ 19071 18403
= 21189 21190
imp 21191 21067
imp 21188 21192
+ 18389 19387
+ 289 21194
+ 19614 19093
+ 303 21196
= 21195 21197
+ 21196 1
+ 21194 5
= 21199 21200
imp 21201 21077
imp 21198 21202
all 21203
+ 21087 17
* 209 213
+ 21206 228
+ 1668 19614
+ 21207 21208
= 21205 21209
+ 21208 1
= 21211 18
+ 21207 5
= 21090 21213
imp 21212 21214
imp 21210 21215
all 21216
all 21217
+ 237 17
+ 254 94
= 21219 21220
+ 237 1
+ 254 5
= 21222 21223
imp 458 21224
imp 21221 21225
all 21226
all 21227
all 21228
* 197 198
+ 21230 235
+ 21231 17
= 21232 456
+ 21231 1
= 21234 460
imp 458 21235
imp 21233 21236
all 21237
all 21238
all 21239
all 21240
spec 468 614 2872
spec 21241 623 21242
spec 21229 1240 21243
spec 21218 1231 21244
spec 21204 605 21245
spec 21193 600 21246
= 21186 1
= 1 21187
= 21187 1
+ 1231 19105
+ 19071 19115
= 21252 1
+ 1229 19378
+ 1213 19380
= 21255 18868
refl 21254
law 21257
subst 21256 19378 19270 19395 21258
spec 19437 19105 19443
subst 21253 21254 19301 21259 21260
subst 21253 19301 19079 19317 21261
+ 1231 1240
+ 19071 19094
= 21264 19435
refl 21263
law 21266
subst 21265 1240 19105 19741 21267
+ 1 19094
= 21187 21269
refl 21184
law 21271
subst 21270 623 1231 19913 21272
subst 21250 21263 21251 21268 21273
subst 21250 21251 19079 21262 21274
subst 21249 21184 19079 21275 21272
+ 19105 1231
+ 19115 19071
= 21278 1
+ 1239 20159
+ 1238 20161
= 21281 19307
refl 21280
law 21283
subst 21282 20159 19078 20179 21284
spec 19629 1231 19635
subst 21279 21280 19079 21285 21286
+ 1 19071
= 21186 21288
refl 21183
law 21290
subst 21289 614 19105 20367 21291
subst 21248 21277 19079 21287 21292
subst 21248 19079 21184 21276 21293
mp 21185 21247 21294
+ 1217 600
+ 1225 605
= 21296 21297
+ 1240 1225
+ 1231 1217
= 21299 21300
+ 19094 18406
+ 19071 18391
= 21302 21303
+ 18391 1
+ 18406 18403
= 21305 21306
imp 21307 21191
imp 21304 21308
+ 21196 1214
+ 21194 1222
= 21310 21311
+ 1222 1
+ 1214 5
= 21313 21314
imp 21315 21201
imp 21312 21316
all 21317
+ 21208 17
* 213 209
+ 1652 21320
+ 21321 18405
= 21319 21322
+ 18405 1
= 21324 18
+ 21321 5
= 21211 21326
imp 21325 21327
imp 21323 21328
all 21329
all 21330
+ 1669 17
+ 1679 94
= 21332 21333
+ 1669 1
+ 1679 5
= 21335 21336
imp 458 21337
imp 21334 21338
all 21339
all 21340
all 21341
* 198 197
+ 21343 1667
+ 21344 17
= 21345 456
+ 21344 1
= 21347 460
imp 458 21348
imp 21346 21349
all 21350
all 21351
all 21352
all 21353
spec 468 1240 2872
spec 21354 1231 21355
spec 21342 1217 21356
spec 21331 1225 21357
spec 21318 605 21358
spec 21309 600 21359
= 460 1259
+ 19093 874
+ 1233 67
+ 21362 21363
+ 1213 604
+ 1221 56
+ 21365 21366
= 21364 21367
imp 21361 21368
= 850 12423
+ 66 604
+ 4949 21371
+ 598 67
+ 4946 21373
= 21372 21374
imp 21370 21375
all 21376
all 21377
+ 611 875
+ 620 868
= 21379 21380
imp 481 21381
all 21382
all 21383
all 21384
= 12575 456
+ 694 604
+ 21387 875
+ 598 687
+ 21389 868
= 21388 21390
imp 21386 21391
all 21392
all 21393
all 21394
all 21395
spec 1133 94 2872
spec 21396 17 21397
spec 21385 5 21398
spec 21378 1 21399
spec 1129 210 21400
spec 21369 214 21401
mp 458 21402 2872
mp 21301 21360 21403
+ 18391 18387
= 21405 1
+ 1224 1215
+ 1223 21407
+ 1216 21408
= 1 21306
= 21306 1
+ 1225 18714
+ 18406 18716
= 21413 1
+ 1216 21407
+ 1223 21415
spec 18847 21407 18854
+ 1224 18714
+ 1223 21418
+ 1229 18716
+ 1233 21420
= 21421 18445
spec 18866 1215 18873
refl 21419
law 21424
subst 21422 21418 21415 21423 21425
+ 18406 1
+ 1233 18447
= 21427 21428
spec 18988 1224 18989
spec 21429 18714 21430
subst 21414 21419 21416 21426 21431
subst 21414 21416 21409 21417 21432
= 21306 21427
refl 21297
law 21435
subst 21434 605 18714 18801 21436
subst 21411 21412 21409 21433 21437
subst 21410 21297 21409 21438 21436
+ 18714 1225
+ 18716 18406
= 21441 1
+ 1215 1225
+ 1216 21443
+ 1221 18406
+ 1215 21445
= 21446 18428
= 21445 1
+ 1215 1224
+ 1223 21449
+ 1221 1229
+ 1233 21451
= 21452 18445
spec 18780 1224 18781
refl 21450
law 21455
subst 21453 21449 21407 21454 21456
spec 18465 1224 18466
subst 21448 21450 21408 21457 21458
refl 21444
law 21460
subst 21447 21443 21408 21459 21461
+ 18716 1
+ 1215 18449
= 21463 21464
spec 18612 1215 18613
spec 21465 1225 21466
subst 21442 21444 21409 21462 21467
+ 18714 600
+ 18716 18387
= 21470 21463
refl 21469
law 21472
subst 21471 600 1225 19032 21473
= 21405 19036
refl 21296
law 21476
subst 21475 1217 18714 18782 21477
subst 21406 21469 21440 21474 21478
subst 21406 21440 21409 21468 21479
subst 21406 21409 21297 21439 21480
mp 21298 21404 21481
mp 21182 21295 21482
mp 21058 21179 21483
intro 21484
intro 21485
gen 21486
gen 21487
gen 21488
gen 21489
gen 21490
gen 21491
gen 21492
gen 21493
mp 1145 21057 21494
intro 21495
+ 258 598
+ 18403 21497
= 21498 1
* 480 17
* 12423 5
+ 21500 21501
= 21502 1
+ 871 865
* 12423 17
+ 21505 21501
= 21506 1
* 480 5
+ 21505 21508
= 21509 1
* 1 17
* 5 94
+ 21512 1224
+ 1223 21513
+ 21511 21514
+ 613 867
+ 18387 21516
= 1 21517
= 21517 1
+ 21511 21512
+ 1225 21520
+ 21512 1239
+ 18406 21522
= 21523 1
+ 21511 21513
+ 1223 21525
+ 21512 1
+ 1233 21527
+ 21512 18445
= 21528 21529
spec 18852 21511 18853
spec 21530 21513 21531
+ 1224 21520
+ 1223 21533
+ 1229 21522
+ 1233 21535
= 21536 18445
= 21535 1
+ 1224 21512
+ 21511 21539
+ 1229 1239
+ 21512 21541
= 21542 21527
spec 19015 21512 19016
refl 21540
law 21545
subst 21543 21539 21513 21544 21546
+ 1229 21527
+ 21512 18447
= 21548 21549
spec 18871 21511 18872
spec 21550 21512 21551
subst 21538 21540 21525 21547 21552
refl 21534
law 21554
subst 21537 21533 21525 21553 21555
spec 21429 21520 21430
subst 21524 21534 21526 21556 21557
subst 21524 21526 21515 21532 21558
+ 1225 868
+ 18406 21516
= 21561 21427
= 21516 1
+ 21512 21511
+ 1239 1
+ 1 1239
= 21565 21566
spec 15 21512 2872
spec 21567 21511 21568
+ 21512 67
+ 1239 867
= 21571 21565
* 1 94
= 874 21573
spec 63 17 2872
spec 21574 1 21575
refl 21570
law 21577
subst 21572 67 21511 21576 21578
+ 1 867
= 21516 21580
= 604 1216
spec 63 94 2872
spec 21582 5 21583
refl 868
law 21585
subst 21581 867 21512 21584 21586
subst 21563 21570 21564 21579 21587
subst 21563 21564 21520 21569 21588
refl 21560
law 21590
subst 21562 868 21520 21589 21591
+ 1 21516
= 21517 21593
refl 869
law 21595
subst 21594 600 1225 19032 21596
subst 21519 21560 21521 21592 21597
subst 21519 21521 21515 21559 21598
subst 21518 869 21515 21599 21596
+ 21511 1223
+ 21513 21601
+ 1239 1229
+ 21512 1233
+ 21603 21604
= 21605 1
+ 21511 1225
+ 21512 21607
+ 21512 18406
+ 1239 21609
= 21610 1
+ 21512 1225
+ 21511 21612
+ 1239 18406
+ 21512 21614
= 21615 21527
+ 1239 18445
+ 1233 21565
= 21617 21618
+ 1238 8
+ 5 19307
= 21620 21621
all 21622
spec 34 21512 2872
spec 21623 1223 21624
spec 21619 1224 21625
refl 21613
law 21627
subst 21616 21612 21514 21626 21628
+ 1239 21527
+ 21512 21565
= 21630 21631
spec 21623 21511 21624
spec 21632 1225 21633
subst 21611 21613 21515 21629 21634
+ 1224 21601
+ 21512 21636
+ 1229 21604
+ 1239 21638
= 21639 21565
= 21638 1
+ 21511 19013
+ 1229 1233
+ 21512 21643
= 21644 21527
refl 21642
law 21646
subst 21645 19013 1225 19017 21647
spec 21550 1223 21551
subst 21641 21642 21607 21648 21649
refl 21637
law 21651
subst 21640 21636 21607 21650 21652
+ 21603 1
+ 1239 18447
= 21654 21655
+ 1238 5
+ 21657 1
= 21658 21620
all 21659
spec 23 21512 2872
spec 21660 1224 21661
spec 21656 21601 21662
subst 21606 21637 21608 21653 21663
subst 21606 21608 21515 21635 21664
+ 21513 872
+ 21603 21508
= 21667 21654
= 21508 1
+ 17 210
* 21670 1
* 655 5
= 21672 1
+ 67 599
+ 867 618
= 21675 1
+ 21511 599
+ 21512 618
= 21678 21527
refl 21677
law 21680
subst 21679 599 1223 19021 21681
= 21675 19025
refl 21674
law 21684
subst 21683 67 21511 21576 21685
subst 21676 21677 21601 21682 21686
* 655 1
+ 874 610
= 21688 21689
* 460 1
+ 604 56
= 21691 21692
all 21693
spec 77 17 2872
spec 21694 210 21695
spec 21690 1 21696
subst 21673 21674 21601 21687 21697
= 21508 61
+ 1 213
= 12577 21700
spec 15 210 2872
spec 21701 17 21702
refl 872
law 21704
subst 21699 455 21670 21703 21705
subst 21669 21671 21601 21698 21706
refl 21666
law 21708
subst 21668 872 21601 21707 21709
+ 1 21508
= 21509 21711
= 21505 1
* 12383 5
* 12424 17
= 21715 1
+ 867 598
+ 613 622
= 21718 1
+ 21512 598
+ 1239 622
= 21721 21565
refl 21720
law 21723
subst 21722 598 1224 19027 21724
+ 1 622
= 21718 21726
refl 21717
law 21728
subst 21727 867 21512 21584 21729
subst 21719 21720 21513 21725 21730
* 12424 1
+ 604 599
= 21732 21733
* 851 1
+ 599 56
= 21735 21736
all 21737
spec 77 94 2872
spec 21738 214 21739
spec 21734 5 21740
subst 21716 21717 21513 21731 21741
= 21505 21511
= 459 659
spec 15 214 2872
spec 21744 94 21745
refl 871
law 21747
subst 21743 456 12383 21746 21748
subst 21713 21714 21513 21742 21749
refl 873
law 21751
subst 21712 871 21513 21750 21752
subst 21510 21666 21602 21710 21753
subst 21510 21602 21515 21665 21754
subst 21510 21515 869 21600 21755
+ 21505 61
= 21506 21757
= 1 480
refl 455
law 21760
subst 21759 455 456 2872 21761
refl 21504
law 21763
subst 21758 456 455 21762 21764
subst 21507 873 869 21756 21765
+ 21511 21501
= 21502 21767
refl 866
law 21769
subst 21768 455 456 2872 21770
subst 21503 21504 869 21766 21771
* 5 17
+ 21773 1215
+ 1216 21774
+ 21573 21775
= 1 21502
+ 21573 1216
+ 21774 21778
* 17 94
+ 21780 1221
+ 21781 21407
= 21782 1
+ 21573 18714
+ 21773 21784
+ 1224 18716
+ 21780 21786
= 21787 1
+ 21773 18714
+ 21573 21789
+ 21780 18716
+ 1224 21791
+ 1224 1
= 21792 21793
+ 21780 18428
+ 21780 1
+ 1215 21796
= 21795 21797
+ 1230 8
+ 1230 1
+ 5 21800
= 21799 21801
all 21802
spec 34 21773 2872
spec 21803 1216 21804
spec 21798 1215 21805
refl 21790
law 21807
subst 21794 21789 21775 21806 21808
+ 21780 21793
+ 1224 21796
= 21810 21811
spec 21803 21573 21804
spec 21812 18714 21813
subst 21788 21790 21776 21809 21814
+ 1215 21778
+ 21773 21816
+ 1221 21407
+ 21780 21818
= 21819 21796
= 21818 1
+ 21573 1217
+ 1224 18391
= 21823 21793
refl 21822
law 21825
subst 21824 1217 18714 18782 21826
+ 1221 21793
+ 1224 18449
= 21828 21829
spec 18456 21573 18457
spec 21830 1216 21831
subst 21821 21822 21784 21827 21832
refl 21817
law 21834
subst 21820 21816 21784 21833 21835
+ 21781 1
+ 21780 18449
= 21837 21838
+ 1230 5
+ 21840 1
= 21841 21799
all 21842
spec 23 21773 2872
spec 21843 1215 21844
spec 21839 21778 21845
subst 21783 21817 21785 21836 21846
subst 21783 21785 21776 21815 21847
+ 21774 865
+ 21781 21501
= 21850 21837
= 21501 1
* 12383 1
* 12424 5
= 21854 1
+ 874 604
+ 598 603
= 21857 1
+ 21573 604
+ 1224 603
= 21860 21793
refl 21859
law 21862
subst 21861 604 1216 18788 21863
= 21857 18792
spec 21582 1 21583
refl 21856
law 21867
subst 21865 874 21573 21866 21868
subst 21858 21859 21778 21864 21869
spec 21734 1 21740
subst 21855 21856 21778 21870 21871
= 21501 61
refl 865
law 21874
subst 21873 456 12383 21746 21875
subst 21852 21853 21778 21872 21876
refl 21849
law 21878
subst 21851 865 21778 21877 21879
+ 1 21501
= 21502 21881
= 21500 1
* 21670 5
* 655 17
= 21885 1
+ 66 603
+ 258 295
= 21888 1
+ 21773 603
+ 21780 295
= 21891 21796
refl 21890
law 21893
subst 21892 603 1215 18796 21894
+ 1 295
= 21888 21896
spec 21574 5 21575
refl 21887
law 21899
subst 21897 66 21773 21898 21900
subst 21889 21890 21774 21895 21901
spec 21690 5 21696
subst 21886 21887 21774 21902 21903
= 21500 21511
refl 864
law 21906
subst 21905 455 21670 21703 21907
subst 21883 21884 21774 21904 21908
subst 21882 864 21774 21909 21770
subst 21503 21849 21779 21880 21910
subst 21503 21779 21776 21848 21911
subst 21777 866 21776 21912 21770
+ 21573 21773
+ 18714 21914
+ 1224 21780
+ 18716 21916
= 21917 1
+ 21573 21774
+ 1216 21919
+ 1215 21793
+ 1224 18428
= 21921 21922
+ 5 18449
= 18610 21924
all 21925
spec 34 1216 2872
spec 21926 21573 21927
spec 21923 21774 21928
+ 1215 21914
+ 1216 21930
+ 1221 21916
+ 1215 21932
= 21933 18428
= 21932 1
+ 1215 21773
+ 21573 21936
+ 1221 21780
+ 1224 21938
= 21939 21793
spec 18780 21773 18781
refl 21937
law 21942
subst 21940 21936 21774 21941 21943
spec 21830 21773 21831
subst 21935 21937 21919 21944 21945
refl 21931
law 21947
subst 21934 21930 21919 21946 21948
spec 21465 21914 21466
subst 21918 21931 21920 21949 21950
subst 21918 21920 21776 21929 21951
+ 18714 875
+ 18716 21497
= 21954 21463
= 21497 1
+ 21773 21573
+ 1 21780
= 21796 21958
spec 15 21773 2872
spec 21959 21573 21960
+ 21773 874
+ 21780 598
= 21963 21796
refl 21962
law 21965
subst 21964 874 21573 21866 21966
+ 1 598
= 21497 21968
refl 875
law 21970
subst 21969 66 21773 21898 21971
subst 21956 21962 21957 21967 21972
subst 21956 21957 21914 21961 21973
refl 21953
law 21975
subst 21955 875 21914 21974 21976
+ 1 21497
= 21498 21978
refl 876
law 21980
subst 21979 605 18714 18801 21981
subst 21499 21953 21915 21977 21982
subst 21499 21915 21776 21952 21983
subst 21499 21776 866 21913 21984
subst 21499 866 869 21772 21985
intro 21986
gen 21987
gen 21988
gen 21989
gen 21990
gen 21991
gen 21992
mp 1134 21496 21993
intro 21994
+ 21110 21086
* 21996 214
* 193 198
+ 21998 1184
+ 21999 21084
* 22000 94
+ 21997 22001
* 194 198
+ 22003 242
+ 17954 22004
+ 22005 21084
* 22006 17
+ 17950 21231
+ 22008 21086
* 22009 5
+ 22007 22010
+ 22002 22011
* 193 18388
* 513 18404
+ 22013 22014
* 197 19069
* 194 19092
+ 22016 22017
+ 22015 22018
+ 22012 22019
= 22020 1
* 1 1661
* 1 1651
* 1 1671
* 1 1680
* 1 1652
* 1 1660
* 1 1681
* 1 1670
* 1 1668
* 1 1677
* 1 1678
* 1 1667
* 5 1661
* 5 1651
* 5 1671
* 5 1680
* 5 1652
* 5 1660
* 5 1681
* 5 1670
* 5 1668
* 5 1677
* 5 1678
* 5 1667
* 17 1661
* 17 1651
* 17 1652
* 17 1660
* 17 1649
* 17 1657
* 17 1658
* 17 1648
* 94 1661
* 94 1651
* 94 1652
* 94 1660
* 94 1649
* 94 1657
* 94 1658
* 94 1648
+ 22060 22061
+ 22059 22062
+ 22058 22063
+ 22057 22064
+ 22056 22065
+ 22055 22066
+ 22054 22067
+ 22053 22068
+ 22052 22069
+ 22051 22070
+ 22050 22071
+ 22049 22072
+ 22048 22073
+ 22047 22074
+ 22046 22075
+ 22045 22076
+ 22044 22077
+ 22043 22078
+ 22042 22079
+ 22041 22080
+ 22040 22081
+ 22039 22082
+ 22038 22083
+ 22037 22084
+ 22036 22085
+ 22035 22086
+ 22034 22087
+ 22033 22088
+ 22032 22089
+ 22031 22090
+ 22030 22091
+ 22029 22092
+ 22028 22093
+ 22027 22094
+ 22026 22095
+ 22025 22096
+ 22024 22097
+ 22023 22098
+ 22022 22099
* 22000 214
* 21996 94
+ 22101 22102
* 22009 17
* 22006 5
+ 22104 22105
+ 22103 22106
* 513 18388
* 193 18404
+ 22108 22109
* 194 19069
* 197 19092
+ 22111 22112
+ 22110 22113
+ 22107 22114
= 1 22115
= 22115 1
+ 22059 22060
+ 22057 22118
+ 22054 22119
+ 22053 22120
+ 22050 22121
+ 22048 22122
+ 22047 22123
+ 22045 22124
+ 22042 22125
+ 22041 22126
+ 22038 22127
+ 22036 22128
+ 22035 22129
+ 22032 22130
+ 22031 22131
+ 22028 22132
+ 22027 22133
+ 22025 22134
+ 22022 22135
+ 22058 22061
+ 22056 22137
+ 22055 22138
+ 22052 22139
+ 22051 22140
+ 22049 22141
+ 22046 22142
+ 22044 22143
+ 22043 22144
+ 22040 22145
+ 22039 22146
+ 22037 22147
+ 22034 22148
+ 22033 22149
+ 22030 22150
+ 22029 22151
+ 22026 22152
+ 22024 22153
+ 22023 22154
+ 22136 22155
* 5 1555
* 5 1649
* 5 1657
* 5 1658
* 198 194
* 5 22161
* 17 1681
* 17 1670
* 17 1677
* 17 1585
* 17 1667
* 17 21343
* 94 1681
* 94 1677
* 94 2288
* 214 1660
* 214 1649
* 214 1603
* 198 193
* 214 22175
+ 22174 22176
+ 22173 22177
+ 22172 22178
+ 22171 22179
+ 22061 22180
+ 22170 22181
+ 22169 22182
+ 22168 22183
+ 22167 22184
+ 22166 22185
+ 22165 22186
+ 22164 22187
+ 22163 22188
+ 22162 22189
+ 22160 22190
+ 22159 22191
+ 22158 22192
+ 22157 22193
+ 22039 22194
* 5 1585
* 5 21343
* 17 1555
* 17 22161
* 94 1603
* 94 22175
* 214 1681
* 214 1677
* 214 1648
* 214 2288
+ 22204 22205
+ 22203 22206
+ 22202 22207
+ 22201 22208
+ 22200 22209
+ 22058 22210
+ 22057 22211
+ 22199 22212
+ 22052 22213
+ 22051 22214
+ 22050 22215
+ 22198 22216
+ 22049 22217
+ 22197 22218
+ 22045 22219
+ 22196 22220
+ 22043 22221
+ 22041 22222
+ 22040 22223
+ 22195 22224
= 22225 1
+ 22135 22155
+ 22022 22227
+ 22194 22224
+ 22039 22229
+ 22039 1
= 22230 22231
= 22229 1
+ 22024 22096
+ 22023 22234
+ 22025 22235
+ 22176 22205
+ 22174 22237
+ 22204 22238
+ 22173 22239
+ 22203 22240
+ 22202 22241
+ 22172 22242
+ 22171 22243
+ 22201 22244
+ 22200 22245
+ 22061 22246
+ 22058 22247
+ 22170 22248
+ 22169 22249
+ 22057 22250
+ 22168 22251
+ 22199 22252
+ 22052 22253
+ 22167 22254
+ 22166 22255
+ 22051 22256
+ 22050 22257
+ 22165 22258
+ 22198 22259
+ 22164 22260
+ 22163 22261
+ 22049 22262
+ 22197 22263
+ 22162 22264
+ 22160 22265
+ 22045 22266
+ 22196 22267
+ 22159 22268
+ 22158 22269
+ 22043 22270
+ 22041 22271
+ 22040 22272
+ 22157 22273
= 22274 1
+ 22025 22234
+ 22023 22276
+ 22157 22272
+ 22040 22278
+ 22040 1
= 22279 22280
+ 22041 1
+ 22157 22282
+ 22157 1
+ 22041 22284
= 22283 22285
* 17 1602
+ 22287 8
+ 22287 1
+ 5 22289
= 22288 22290
all 22291
spec 34 22025 2872
spec 22292 22024 22293
spec 22286 22096 22294
refl 22277
law 22296
subst 22281 22276 22098 22295 22297
+ 22157 22280
+ 22040 22284
= 22299 22300
spec 22292 22023 22293
spec 22301 22234 22302
subst 22275 22277 22099 22298 22303
+ 22134 22155
+ 22025 22305
+ 22193 22224
+ 22157 22307
= 22308 22284
= 22307 1
+ 22026 22094
+ 22024 22311
+ 22023 22312
+ 22027 22313
+ 22043 22269
+ 22041 22315
+ 22040 22316
+ 22158 22317
= 22318 1
+ 22027 22312
+ 22023 22320
+ 22158 22316
+ 22040 22322
= 22323 22280
= 22322 1
+ 22027 22311
+ 22024 22326
+ 22158 22315
+ 22041 22328
= 22329 22282
+ 22043 1
+ 22158 22331
+ 22158 1
+ 22043 22333
= 22332 22334
+ 22053 8
+ 22053 1
+ 5 22337
= 22336 22338
all 22339
spec 34 22027 2872
spec 22340 22026 22341
spec 22335 22094 22342
refl 22327
law 22344
subst 22330 22326 22096 22343 22345
+ 22158 22282
+ 22041 22333
= 22347 22348
spec 22340 22024 22341
spec 22349 22311 22350
subst 22325 22327 22234 22346 22351
refl 22321
law 22353
subst 22324 22320 22234 22352 22354
+ 22158 22280
+ 22040 22333
= 22356 22357
spec 22340 22023 22341
spec 22358 22312 22359
subst 22319 22321 22235 22355 22360
+ 22133 22155
+ 22027 22362
+ 22192 22224
+ 22158 22364
= 22365 22333
= 22364 1
+ 22026 22093
+ 22024 22368
+ 22023 22369
+ 22028 22370
+ 22043 22268
+ 22041 22372
+ 22040 22373
+ 22159 22374
= 22375 1
+ 22028 22369
+ 22023 22377
+ 22159 22373
+ 22040 22379
= 22380 22280
= 22379 1
+ 22028 22368
+ 22024 22383
+ 22159 22372
+ 22041 22385
= 22386 22282
+ 22159 22331
+ 22159 1
+ 22043 22389
= 22388 22390
* 17 1603
+ 22392 8
+ 22392 1
+ 5 22394
= 22393 22395
all 22396
spec 34 22028 2872
spec 22397 22026 22398
spec 22391 22093 22399
refl 22384
law 22401
subst 22387 22383 22311 22400 22402
+ 22159 22282
+ 22041 22389
= 22404 22405
spec 22397 22024 22398
spec 22406 22368 22407
subst 22382 22384 22312 22403 22408
refl 22378
law 22410
subst 22381 22377 22312 22409 22411
+ 22159 22280
+ 22040 22389
= 22413 22414
spec 22397 22023 22398
spec 22415 22369 22416
subst 22376 22378 22313 22412 22417
+ 22132 22155
+ 22028 22419
+ 22191 22224
+ 22159 22421
= 22422 22389
= 22421 1
+ 22030 22090
+ 22029 22425
+ 22026 22426
+ 22024 22427
+ 22023 22428
+ 22031 22429
+ 22045 22265
+ 22196 22431
+ 22043 22432
+ 22041 22433
+ 22040 22434
+ 22160 22435
= 22436 1
+ 22031 22428
+ 22023 22438
+ 22160 22434
+ 22040 22440
= 22441 22280
= 22440 1
+ 22031 22427
+ 22024 22444
+ 22160 22433
+ 22041 22446
= 22447 22282
= 22446 1
+ 22031 22426
+ 22026 22450
+ 22160 22432
+ 22043 22452
= 22453 22331
= 22452 1
+ 22031 22425
+ 22029 22456
+ 22160 22431
+ 22196 22458
+ 22196 1
= 22459 22460
+ 22045 1
+ 22160 22462
+ 22160 1
+ 22045 22464
= 22463 22465
* 17 22175
+ 22467 8
+ 22467 1
+ 5 22469
= 22468 22470
all 22471
spec 34 22031 2872
spec 22472 22030 22473
spec 22466 22090 22474
refl 22457
law 22476
subst 22461 22456 22092 22475 22477
+ 22160 22460
+ 22196 22464
= 22479 22480
spec 22472 22029 22473
spec 22481 22425 22482
subst 22455 22457 22093 22478 22483
refl 22451
law 22485
subst 22454 22450 22093 22484 22486
+ 22160 22331
+ 22043 22464
= 22488 22489
spec 22472 22026 22473
spec 22490 22426 22491
subst 22449 22451 22368 22487 22492
refl 22445
law 22494
subst 22448 22444 22368 22493 22495
+ 22160 22282
+ 22041 22464
= 22497 22498
spec 22472 22024 22473
spec 22499 22427 22500
subst 22443 22445 22369 22496 22501
refl 22439
law 22503
subst 22442 22438 22369 22502 22504
+ 22160 22280
+ 22040 22464
= 22506 22507
spec 22472 22023 22473
spec 22508 22428 22509
subst 22437 22439 22370 22505 22510
+ 22131 22155
+ 22031 22512
+ 22190 22224
+ 22160 22514
= 22515 22464
= 22514 1
+ 22030 22089
+ 22029 22518
+ 22026 22519
+ 22024 22520
+ 22023 22521
+ 22032 22522
+ 22045 22264
+ 22196 22524
+ 22043 22525
+ 22041 22526
+ 22040 22527
+ 22162 22528
= 22529 1
+ 22032 22521
+ 22023 22531
+ 22162 22527
+ 22040 22533
= 22534 22280
= 22533 1
+ 22032 22520
+ 22024 22537
+ 22162 22526
+ 22041 22539
= 22540 22282
= 22539 1
+ 22032 22519
+ 22026 22543
+ 22162 22525
+ 22043 22545
= 22546 22331
= 22545 1
+ 22032 22518
+ 22029 22549
+ 22162 22524
+ 22196 22551
= 22552 22460
+ 22162 22462
+ 22162 1
+ 22045 22555
= 22554 22556
* 194 197
* 17 22558
+ 22559 8
+ 22559 1
+ 5 22561
= 22560 22562
all 22563
spec 34 22032 2872
spec 22564 22030 22565
spec 22557 22089 22566
refl 22550
law 22568
subst 22553 22549 22425 22567 22569
+ 22162 22460
+ 22196 22555
= 22571 22572
spec 22564 22029 22565
spec 22573 22518 22574
subst 22548 22550 22426 22570 22575
refl 22544
law 22577
subst 22547 22543 22426 22576 22578
+ 22162 22331
+ 22043 22555
= 22580 22581
spec 22564 22026 22565
spec 22582 22519 22583
subst 22542 22544 22427 22579 22584
refl 22538
law 22586
subst 22541 22537 22427 22585 22587
+ 22162 22282
+ 22041 22555
= 22589 22590
spec 22564 22024 22565
spec 22591 22520 22592
subst 22536 22538 22428 22588 22593
refl 22532
law 22595
subst 22535 22531 22428 22594 22596
+ 22162 22280
+ 22040 22555
= 22598 22599
spec 22564 22023 22565
spec 22600 22521 22601
subst 22530 22532 22429 22597 22602
+ 22130 22155
+ 22032 22604
+ 22189 22224
+ 22162 22606
= 22607 22555
= 22606 1
+ 22034 22086
+ 22033 22610
+ 22030 22611
+ 22029 22612
+ 22026 22613
+ 22024 22614
+ 22023 22615
+ 22035 22616
+ 22049 22261
+ 22197 22618
+ 22045 22619
+ 22196 22620
+ 22043 22621
+ 22041 22622
+ 22040 22623
+ 22163 22624
= 22625 1
+ 22035 22615
+ 22023 22627
+ 22163 22623
+ 22040 22629
= 22630 22280
= 22629 1
+ 22035 22614
+ 22024 22633
+ 22163 22622
+ 22041 22635
= 22636 22282
= 22635 1
+ 22035 22613
+ 22026 22639
+ 22163 22621
+ 22043 22641
= 22642 22331
= 22641 1
+ 22035 22612
+ 22029 22645
+ 22163 22620
+ 22196 22647
= 22648 22460
= 22647 1
+ 22035 22611
+ 22030 22651
+ 22163 22619
+ 22045 22653
= 22654 22462
= 22653 1
+ 22035 22610
+ 22033 22657
+ 22163 22618
+ 22197 22659
+ 22197 1
= 22660 22661
+ 22049 1
+ 22163 22663
+ 22163 1
+ 22049 22665
= 22664 22666
+ 22059 8
+ 22059 1
+ 5 22669
= 22668 22670
all 22671
spec 34 22035 2872
spec 22672 22034 22673
spec 22667 22086 22674
refl 22658
law 22676
subst 22662 22657 22088 22675 22677
+ 22163 22661
+ 22197 22665
= 22679 22680
spec 22672 22033 22673
spec 22681 22610 22682
subst 22656 22658 22089 22678 22683
refl 22652
law 22685
subst 22655 22651 22089 22684 22686
+ 22163 22462
+ 22045 22665
= 22688 22689
spec 22672 22030 22673
spec 22690 22611 22691
subst 22650 22652 22518 22687 22692
refl 22646
law 22694
subst 22649 22645 22518 22693 22695
+ 22163 22460
+ 22196 22665
= 22697 22698
spec 22672 22029 22673
spec 22699 22612 22700
subst 22644 22646 22519 22696 22701
refl 22640
law 22703
subst 22643 22639 22519 22702 22704
+ 22163 22331
+ 22043 22665
= 22706 22707
spec 22672 22026 22673
spec 22708 22613 22709
subst 22638 22640 22520 22705 22710
refl 22634
law 22712
subst 22637 22633 22520 22711 22713
+ 22163 22282
+ 22041 22665
= 22715 22716
spec 22672 22024 22673
spec 22717 22614 22718
subst 22632 22634 22521 22714 22719
refl 22628
law 22721
subst 22631 22627 22521 22720 22722
+ 22163 22280
+ 22040 22665
= 22724 22725
spec 22672 22023 22673
spec 22726 22615 22727
subst 22626 22628 22522 22723 22728
+ 22129 22155
+ 22035 22730
+ 22188 22224
+ 22163 22732
= 22733 22665
= 22732 1
+ 22034 22085
+ 22033 22736
+ 22030 22737
+ 22029 22738
+ 22026 22739
+ 22024 22740
+ 22023 22741
+ 22036 22742
+ 22049 22260
+ 22197 22744
+ 22045 22745
+ 22196 22746
+ 22043 22747
+ 22041 22748
+ 22040 22749
+ 22164 22750
= 22751 1
+ 22036 22741
+ 22023 22753
+ 22164 22749
+ 22040 22755
= 22756 22280
= 22755 1
+ 22036 22740
+ 22024 22759
+ 22164 22748
+ 22041 22761
= 22762 22282
= 22761 1
+ 22036 22739
+ 22026 22765
+ 22164 22747
+ 22043 22767
= 22768 22331
= 22767 1
+ 22036 22738
+ 22029 22771
+ 22164 22746
+ 22196 22773
= 22774 22460
= 22773 1
+ 22036 22737
+ 22030 22777
+ 22164 22745
+ 22045 22779
= 22780 22462
= 22779 1
+ 22036 22736
+ 22033 22783
+ 22164 22744
+ 22197 22785
= 22786 22661
+ 22164 22663
+ 22164 1
+ 22049 22789
= 22788 22790
* 94 1585
+ 22792 8
+ 22792 1
+ 5 22794
= 22793 22795
all 22796
spec 34 22036 2872
spec 22797 22034 22798
spec 22791 22085 22799
refl 22784
law 22801
subst 22787 22783 22610 22800 22802
+ 22164 22661
+ 22197 22789
= 22804 22805
spec 22797 22033 22798
spec 22806 22736 22807
subst 22782 22784 22611 22803 22808
refl 22778
law 22810
subst 22781 22777 22611 22809 22811
+ 22164 22462
+ 22045 22789
= 22813 22814
spec 22797 22030 22798
spec 22815 22737 22816
subst 22776 22778 22612 22812 22817
refl 22772
law 22819
subst 22775 22771 22612 22818 22820
+ 22164 22460
+ 22196 22789
= 22822 22823
spec 22797 22029 22798
spec 22824 22738 22825
subst 22770 22772 22613 22821 22826
refl 22766
law 22828
subst 22769 22765 22613 22827 22829
+ 22164 22331
+ 22043 22789
= 22831 22832
spec 22797 22026 22798
spec 22833 22739 22834
subst 22764 22766 22614 22830 22835
refl 22760
law 22837
subst 22763 22759 22614 22836 22838
+ 22164 22282
+ 22041 22789
= 22840 22841
spec 22797 22024 22798
spec 22842 22740 22843
subst 22758 22760 22615 22839 22844
refl 22754
law 22846
subst 22757 22753 22615 22845 22847
+ 22164 22280
+ 22040 22789
= 22849 22850
spec 22797 22023 22798
spec 22851 22741 22852
subst 22752 22754 22616 22848 22853
+ 22128 22155
+ 22036 22855
+ 22187 22224
+ 22164 22857
= 22858 22789
= 22857 1
+ 22037 22083
+ 22034 22861
+ 22033 22862
+ 22030 22863
+ 22029 22864
+ 22026 22865
+ 22024 22866
+ 22023 22867
+ 22038 22868
+ 22198 22258
+ 22049 22870
+ 22197 22871
+ 22045 22872
+ 22196 22873
+ 22043 22874
+ 22041 22875
+ 22040 22876
+ 22165 22877
= 22878 1
+ 22038 22867
+ 22023 22880
+ 22165 22876
+ 22040 22882
= 22883 22280
= 22882 1
+ 22038 22866
+ 22024 22886
+ 22165 22875
+ 22041 22888
= 22889 22282
= 22888 1
+ 22038 22865
+ 22026 22892
+ 22165 22874
+ 22043 22894
= 22895 22331
= 22894 1
+ 22038 22864
+ 22029 22898
+ 22165 22873
+ 22196 22900
= 22901 22460
= 22900 1
+ 22038 22863
+ 22030 22904
+ 22165 22872
+ 22045 22906
= 22907 22462
= 22906 1
+ 22038 22862
+ 22033 22910
+ 22165 22871
+ 22197 22912
= 22913 22661
= 22912 1
+ 22038 22861
+ 22034 22916
+ 22165 22870
+ 22049 22918
= 22919 22663
+ 22198 1
+ 22165 22921
+ 22165 1
+ 22198 22923
= 22922 22924
+ 22060 8
+ 22060 1
+ 5 22927
= 22926 22928
all 22929
spec 34 22038 2872
spec 22930 22037 22931
spec 22925 22083 22932
refl 22917
law 22934
subst 22920 22916 22085 22933 22935
+ 22165 22663
+ 22049 22923
= 22937 22938
spec 22930 22034 22931
spec 22939 22861 22940
subst 22915 22917 22736 22936 22941
refl 22911
law 22943
subst 22914 22910 22736 22942 22944
+ 22165 22661
+ 22197 22923
= 22946 22947
spec 22930 22033 22931
spec 22948 22862 22949
subst 22909 22911 22737 22945 22950
refl 22905
law 22952
subst 22908 22904 22737 22951 22953
+ 22165 22462
+ 22045 22923
= 22955 22956
spec 22930 22030 22931
spec 22957 22863 22958
subst 22903 22905 22738 22954 22959
refl 22899
law 22961
subst 22902 22898 22738 22960 22962
+ 22165 22460
+ 22196 22923
= 22964 22965
spec 22930 22029 22931
spec 22966 22864 22967
subst 22897 22899 22739 22963 22968
refl 22893
law 22970
subst 22896 22892 22739 22969 22971
+ 22165 22331
+ 22043 22923
= 22973 22974
spec 22930 22026 22931
spec 22975 22865 22976
subst 22891 22893 22740 22972 22977
refl 22887
law 22979
subst 22890 22886 22740 22978 22980
+ 22165 22282
+ 22041 22923
= 22982 22983
spec 22930 22024 22931
spec 22984 22866 22985
subst 22885 22887 22741 22981 22986
refl 22881
law 22988
subst 22884 22880 22741 22987 22989
+ 22165 22280
+ 22040 22923
= 22991 22992
spec 22930 22023 22931
spec 22993 22867 22994
subst 22879 22881 22742 22990 22995
+ 22127 22155
+ 22038 22997
+ 22186 22224
+ 22165 22999
= 23000 22923
= 22999 1
+ 22040 22080
+ 22039 23003
+ 22037 23004
+ 22034 23005
+ 22033 23006
+ 22030 23007
+ 22029 23008
+ 22026 23009
+ 22024 23010
+ 22023 23011
+ 22041 23012
+ 22051 22255
+ 22050 23014
+ 22198 23015
+ 22049 23016
+ 22197 23017
+ 22045 23018
+ 22196 23019
+ 22043 23020
+ 22041 23021
+ 22040 23022
+ 22166 23023
= 23024 1
+ 22041 23011
+ 22023 23026
+ 22166 23022
+ 22040 23028
= 23029 22280
= 23028 1
+ 22041 23010
+ 22024 23032
+ 22166 23021
+ 22041 23034
= 23035 22282
= 23034 1
+ 22041 23009
+ 22026 23038
+ 22166 23020
+ 22043 23040
= 23041 22331
= 23040 1
+ 22041 23008
+ 22029 23044
+ 22166 23019
+ 22196 23046
= 23047 22460
= 23046 1
+ 22041 23007
+ 22030 23050
+ 22166 23018
+ 22045 23052
= 23053 22462
= 23052 1
+ 22041 23006
+ 22033 23056
+ 22166 23017
+ 22197 23058
= 23059 22661
= 23058 1
+ 22041 23005
+ 22034 23062
+ 22166 23016
+ 22049 23064
= 23065 22663
= 23064 1
+ 22041 23004
+ 22037 23068
+ 22166 23015
+ 22198 23070
= 23071 22921
= 23070 1
+ 22041 23003
+ 22039 23074
+ 22166 23014
+ 22050 23076
+ 22050 1
= 23077 23078
+ 22051 1
+ 22166 23080
+ 22166 1
+ 22051 23082
= 23081 23083
* 94 1584
+ 23085 8
+ 23085 1
+ 5 23087
= 23086 23088
all 23089
spec 34 22041 2872
spec 23090 22040 23091
spec 23084 22080 23092
refl 23075
law 23094
subst 23079 23074 22082 23093 23095
+ 22166 23078
+ 22050 23082
= 23097 23098
spec 23090 22039 23091
spec 23099 23003 23100
subst 23073 23075 22083 23096 23101
refl 23069
law 23103
subst 23072 23068 22083 23102 23104
+ 22166 22921
+ 22198 23082
= 23106 23107
spec 23090 22037 23091
spec 23108 23004 23109
subst 23067 23069 22861 23105 23110
refl 23063
law 23112
subst 23066 23062 22861 23111 23113
+ 22166 22663
+ 22049 23082
= 23115 23116
spec 23090 22034 23091
spec 23117 23005 23118
subst 23061 23063 22862 23114 23119
refl 23057
law 23121
subst 23060 23056 22862 23120 23122
+ 22166 22661
+ 22197 23082
= 23124 23125
spec 23090 22033 23091
spec 23126 23006 23127
subst 23055 23057 22863 23123 23128
refl 23051
law 23130
subst 23054 23050 22863 23129 23131
+ 22166 22462
+ 22045 23082
= 23133 23134
spec 23090 22030 23091
spec 23135 23007 23136
subst 23049 23051 22864 23132 23137
refl 23045
law 23139
subst 23048 23044 22864 23138 23140
+ 22166 22460
+ 22196 23082
= 23142 23143
spec 23090 22029 23091
spec 23144 23008 23145
subst 23043 23045 22865 23141 23146
refl 23039
law 23148
subst 23042 23038 22865 23147 23149
+ 22166 22331
+ 22043 23082
= 23151 23152
spec 23090 22026 23091
spec 23153 23009 23154
subst 23037 23039 22866 23150 23155
refl 23033
law 23157
subst 23036 23032 22866 23156 23158
+ 22166 22282
+ 22041 23082
= 23160 23161
spec 23090 22024 23091
spec 23162 23010 23163
subst 23031 23033 22867 23159 23164
refl 23027
law 23166
subst 23030 23026 22867 23165 23167
+ 22166 22280
+ 22040 23082
= 23169 23170
spec 23090 22023 23091
spec 23171 23011 23172
subst 23025 23027 22868 23168 23173
+ 22126 22155
+ 22041 23175
+ 22185 22224
+ 22166 23177
= 23178 23082
= 23177 1
+ 22040 22079
+ 22039 23181
+ 22037 23182
+ 22034 23183
+ 22033 23184
+ 22030 23185
+ 22029 23186
+ 22026 23187
+ 22024 23188
+ 22023 23189
+ 22042 23190
+ 22051 22254
+ 22050 23192
+ 22198 23193
+ 22049 23194
+ 22197 23195
+ 22045 23196
+ 22196 23197
+ 22043 23198
+ 22041 23199
+ 22040 23200
+ 22167 23201
= 23202 1
+ 22042 23189
+ 22023 23204
+ 22167 23200
+ 22040 23206
= 23207 22280
= 23206 1
+ 22042 23188
+ 22024 23210
+ 22167 23199
+ 22041 23212
= 23213 22282
= 23212 1
+ 22042 23187
+ 22026 23216
+ 22167 23198
+ 22043 23218
= 23219 22331
= 23218 1
+ 22042 23186
+ 22029 23222
+ 22167 23197
+ 22196 23224
= 23225 22460
= 23224 1
+ 22042 23185
+ 22030 23228
+ 22167 23196
+ 22045 23230
= 23231 22462
= 23230 1
+ 22042 23184
+ 22033 23234
+ 22167 23195
+ 22197 23236
= 23237 22661
= 23236 1
+ 22042 23183
+ 22034 23240
+ 22167 23194
+ 22049 23242
= 23243 22663
= 23242 1
+ 22042 23182
+ 22037 23246
+ 22167 23193
+ 22198 23248
= 23249 22921
= 23248 1
+ 22042 23181
+ 22039 23252
+ 22167 23192
+ 22050 23254
= 23255 23078
+ 22167 23080
+ 22167 1
+ 22051 23258
= 23257 23259
* 94 21343
+ 23261 8
+ 23261 1
+ 5 23263
= 23262 23264
all 23265
spec 34 22042 2872
spec 23266 22040 23267
spec 23260 22079 23268
refl 23253
law 23270
subst 23256 23252 23003 23269 23271
+ 22167 23078
+ 22050 23258
= 23273 23274
spec 23266 22039 23267
spec 23275 23181 23276
subst 23251 23253 23004 23272 23277
refl 23247
law 23279
subst 23250 23246 23004 23278 23280
+ 22167 22921
+ 22198 23258
= 23282 23283
spec 23266 22037 23267
spec 23284 23182 23285
subst 23245 23247 23005 23281 23286
refl 23241
law 23288
subst 23244 23240 23005 23287 23289
+ 22167 22663
+ 22049 23258
= 23291 23292
spec 23266 22034 23267
spec 23293 23183 23294
subst 23239 23241 23006 23290 23295
refl 23235
law 23297
subst 23238 23234 23006 23296 23298
+ 22167 22661
+ 22197 23258
= 23300 23301
spec 23266 22033 23267
spec 23302 23184 23303
subst 23233 23235 23007 23299 23304
refl 23229
law 23306
subst 23232 23228 23007 23305 23307
+ 22167 22462
+ 22045 23258
= 23309 23310
spec 23266 22030 23267
spec 23311 23185 23312
subst 23227 23229 23008 23308 23313
refl 23223
law 23315
subst 23226 23222 23008 23314 23316
+ 22167 22460
+ 22196 23258
= 23318 23319
spec 23266 22029 23267
spec 23320 23186 23321
subst 23221 23223 23009 23317 23322
refl 23217
law 23324
subst 23220 23216 23009 23323 23325
+ 22167 22331
+ 22043 23258
= 23327 23328
spec 23266 22026 23267
spec 23329 23187 23330
subst 23215 23217 23010 23326 23331
refl 23211
law 23333
subst 23214 23210 23010 23332 23334
+ 22167 22282
+ 22041 23258
= 23336 23337
spec 23266 22024 23267
spec 23338 23188 23339
subst 23209 23211 23011 23335 23340
refl 23205
law 23342
subst 23208 23204 23011 23341 23343
+ 22167 22280
+ 22040 23258
= 23345 23346
spec 23266 22023 23267
spec 23347 23189 23348
subst 23203 23205 23012 23344 23349
+ 22125 22155
+ 22042 23351
+ 22184 22224
+ 22167 23353
= 23354 23258
= 23353 1
+ 22044 22076
+ 22043 23357
+ 22040 23358
+ 22039 23359
+ 22037 23360
+ 22034 23361
+ 22033 23362
+ 22030 23363
+ 22029 23364
+ 22026 23365
+ 22024 23366
+ 22023 23367
+ 22045 23368
+ 22199 22251
+ 22052 23370
+ 22051 23371
+ 22050 23372
+ 22198 23373
+ 22049 23374
+ 22197 23375
+ 22045 23376
+ 22196 23377
+ 22043 23378
+ 22041 23379
+ 22040 23380
+ 22168 23381
= 23382 1
+ 22045 23367
+ 22023 23384
+ 22168 23380
+ 22040 23386
= 23387 22280
= 23386 1
+ 22045 23366
+ 22024 23390
+ 22168 23379
+ 22041 23392
= 23393 22282
= 23392 1
+ 22045 23365
+ 22026 23396
+ 22168 23378
+ 22043 23398
= 23399 22331
= 23398 1
+ 22045 23364
+ 22029 23402
+ 22168 23377
+ 22196 23404
= 23405 22460
= 23404 1
+ 22045 23363
+ 22030 23408
+ 22168 23376
+ 22045 23410
= 23411 22462
= 23410 1
+ 22045 23362
+ 22033 23414
+ 22168 23375
+ 22197 23416
= 23417 22661
= 23416 1
+ 22045 23361
+ 22034 23420
+ 22168 23374
+ 22049 23422
= 23423 22663
= 23422 1
+ 22045 23360
+ 22037 23426
+ 22168 23373
+ 22198 23428
= 23429 22921
= 23428 1
+ 22045 23359
+ 22039 23432
+ 22168 23372
+ 22050 23434
= 23435 23078
= 23434 1
+ 22045 23358
+ 22040 23438
+ 22168 23371
+ 22051 23440
= 23441 23080
= 23440 1
+ 22045 23357
+ 22043 23444
+ 22168 23370
+ 22052 23446
+ 22052 1
= 23447 23448
+ 22199 1
+ 22168 23450
+ 22168 1
+ 22199 23452
= 23451 23453
* 194 193
* 94 23455
+ 23456 8
+ 23456 1
+ 5 23458
= 23457 23459
all 23460
spec 34 22045 2872
spec 23461 22044 23462
spec 23454 22076 23463
refl 23445
law 23465
subst 23449 23444 22078 23464 23466
+ 22168 23448
+ 22052 23452
= 23468 23469
spec 23461 22043 23462
spec 23470 23357 23471
subst 23443 23445 22079 23467 23472
refl 23439
law 23474
subst 23442 23438 22079 23473 23475
+ 22168 23080
+ 22051 23452
= 23477 23478
spec 23461 22040 23462
spec 23479 23358 23480
subst 23437 23439 23181 23476 23481
refl 23433
law 23483
subst 23436 23432 23181 23482 23484
+ 22168 23078
+ 22050 23452
= 23486 23487
spec 23461 22039 23462
spec 23488 23359 23489
subst 23431 23433 23182 23485 23490
refl 23427
law 23492
subst 23430 23426 23182 23491 23493
+ 22168 22921
+ 22198 23452
= 23495 23496
spec 23461 22037 23462
spec 23497 23360 23498
subst 23425 23427 23183 23494 23499
refl 23421
law 23501
subst 23424 23420 23183 23500 23502
+ 22168 22663
+ 22049 23452
= 23504 23505
spec 23461 22034 23462
spec 23506 23361 23507
subst 23419 23421 23184 23503 23508
refl 23415
law 23510
subst 23418 23414 23184 23509 23511
+ 22168 22661
+ 22197 23452
= 23513 23514
spec 23461 22033 23462
spec 23515 23362 23516
subst 23413 23415 23185 23512 23517
refl 23409
law 23519
subst 23412 23408 23185 23518 23520
+ 22168 22462
+ 22045 23452
= 23522 23523
spec 23461 22030 23462
spec 23524 23363 23525
subst 23407 23409 23186 23521 23526
refl 23403
law 23528
subst 23406 23402 23186 23527 23529
+ 22168 22460
+ 22196 23452
= 23531 23532
spec 23461 22029 23462
spec 23533 23364 23534
subst 23401 23403 23187 23530 23535
refl 23397
law 23537
subst 23400 23396 23187 23536 23538
+ 22168 22331
+ 22043 23452
= 23540 23541
spec 23461 22026 23462
spec 23542 23365 23543
subst 23395 23397 23188 23539 23544
refl 23391
law 23546
subst 23394 23390 23188 23545 23547
+ 22168 22282
+ 22041 23452
= 23549 23550
spec 23461 22024 23462
spec 23551 23366 23552
subst 23389 23391 23189 23548 23553
refl 23385
law 23555
subst 23388 23384 23189 23554 23556
+ 22168 22280
+ 22040 23452
= 23558 23559
spec 23461 22023 23462
spec 23560 23367 23561
subst 23383 23385 23190 23557 23562
+ 22124 22155
+ 22045 23564
+ 22183 22224
+ 22168 23566
= 23567 23452
= 23566 1
+ 22046 22074
+ 22044 23570
+ 22043 23571
+ 22040 23572
+ 22039 23573
+ 22037 23574
+ 22034 23575
+ 22033 23576
+ 22030 23577
+ 22029 23578
+ 22026 23579
+ 22024 23580
+ 22023 23581
+ 22047 23582
+ 22057 22249
+ 22199 23584
+ 22052 23585
+ 22051 23586
+ 22050 23587
+ 22198 23588
+ 22049 23589
+ 22197 23590
+ 22045 23591
+ 22196 23592
+ 22043 23593
+ 22041 23594
+ 22040 23595
+ 22169 23596
= 23597 1
+ 22047 23581
+ 22023 23599
+ 22169 23595
+ 22040 23601
= 23602 22280
= 23601 1
+ 22047 23580
+ 22024 23605
+ 22169 23594
+ 22041 23607
= 23608 22282
= 23607 1
+ 22047 23579
+ 22026 23611
+ 22169 23593
+ 22043 23613
= 23614 22331
= 23613 1
+ 22047 23578
+ 22029 23617
+ 22169 23592
+ 22196 23619
= 23620 22460
= 23619 1
+ 22047 23577
+ 22030 23623
+ 22169 23591
+ 22045 23625
= 23626 22462
= 23625 1
+ 22047 23576
+ 22033 23629
+ 22169 23590
+ 22197 23631
= 23632 22661
= 23631 1
+ 22047 23575
+ 22034 23635
+ 22169 23589
+ 22049 23637
= 23638 22663
= 23637 1
+ 22047 23574
+ 22037 23641
+ 22169 23588
+ 22198 23643
= 23644 22921
= 23643 1
+ 22047 23573
+ 22039 23647
+ 22169 23587
+ 22050 23649
= 23650 23078
= 23649 1
+ 22047 23572
+ 22040 23653
+ 22169 23586
+ 22051 23655
= 23656 23080
= 23655 1
+ 22047 23571
+ 22043 23659
+ 22169 23585
+ 22052 23661
= 23662 23448
= 23661 1
+ 22047 23570
+ 22044 23665
+ 22169 23584
+ 22199 23667
= 23668 23450
+ 22057 1
+ 22169 23670
+ 22169 1
+ 22057 23672
= 23671 23673
* 214 1657
+ 23675 8
+ 23675 1
+ 5 23677
= 23676 23678
all 23679
spec 34 22047 2872
spec 23680 22046 23681
spec 23674 22074 23682
refl 23666
law 23684
subst 23669 23665 22076 23683 23685
+ 22169 23450
+ 22199 23672
= 23687 23688
spec 23680 22044 23681
spec 23689 23570 23690
subst 23664 23666 23357 23686 23691
refl 23660
law 23693
subst 23663 23659 23357 23692 23694
+ 22169 23448
+ 22052 23672
= 23696 23697
spec 23680 22043 23681
spec 23698 23571 23699
subst 23658 23660 23358 23695 23700
refl 23654
law 23702
subst 23657 23653 23358 23701 23703
+ 22169 23080
+ 22051 23672
= 23705 23706
spec 23680 22040 23681
spec 23707 23572 23708
subst 23652 23654 23359 23704 23709
refl 23648
law 23711
subst 23651 23647 23359 23710 23712
+ 22169 23078
+ 22050 23672
= 23714 23715
spec 23680 22039 23681
spec 23716 23573 23717
subst 23646 23648 23360 23713 23718
refl 23642
law 23720
subst 23645 23641 23360 23719 23721
+ 22169 22921
+ 22198 23672
= 23723 23724
spec 23680 22037 23681
spec 23725 23574 23726
subst 23640 23642 23361 23722 23727
refl 23636
law 23729
subst 23639 23635 23361 23728 23730
+ 22169 22663
+ 22049 23672
= 23732 23733
spec 23680 22034 23681
spec 23734 23575 23735
subst 23634 23636 23362 23731 23736
refl 23630
law 23738
subst 23633 23629 23362 23737 23739
+ 22169 22661
+ 22197 23672
= 23741 23742
spec 23680 22033 23681
spec 23743 23576 23744
subst 23628 23630 23363 23740 23745
refl 23624
law 23747
subst 23627 23623 23363 23746 23748
+ 22169 22462
+ 22045 23672
= 23750 23751
spec 23680 22030 23681
spec 23752 23577 23753
subst 23622 23624 23364 23749 23754
refl 23618
law 23756
subst 23621 23617 23364 23755 23757
+ 22169 22460
+ 22196 23672
= 23759 23760
spec 23680 22029 23681
spec 23761 23578 23762
subst 23616 23618 23365 23758 23763
refl 23612
law 23765
subst 23615 23611 23365 23764 23766
+ 22169 22331
+ 22043 23672
= 23768 23769
spec 23680 22026 23681
spec 23770 23579 23771
subst 23610 23612 23366 23767 23772
refl 23606
law 23774
subst 23609 23605 23366 23773 23775
+ 22169 22282
+ 22041 23672
= 23777 23778
spec 23680 22024 23681
spec 23779 23580 23780
subst 23604 23606 23367 23776 23781
refl 23600
law 23783
subst 23603 23599 23367 23782 23784
+ 22169 22280
+ 22040 23672
= 23786 23787
spec 23680 22023 23681
spec 23788 23581 23789
subst 23598 23600 23368 23785 23790
+ 22123 22155
+ 22047 23792
+ 22182 22224
+ 22169 23794
= 23795 23672
= 23794 1
+ 22046 22073
+ 22044 23798
+ 22043 23799
+ 22040 23800
+ 22039 23801
+ 22037 23802
+ 22034 23803
+ 22033 23804
+ 22030 23805
+ 22029 23806
+ 22026 23807
+ 22024 23808
+ 22023 23809
+ 22048 23810
+ 22057 22248
+ 22199 23812
+ 22052 23813
+ 22051 23814
+ 22050 23815
+ 22198 23816
+ 22049 23817
+ 22197 23818
+ 22045 23819
+ 22196 23820
+ 22043 23821
+ 22041 23822
+ 22040 23823
+ 22170 23824
= 23825 1
+ 22048 23809
+ 22023 23827
+ 22170 23823
+ 22040 23829
= 23830 22280
= 23829 1
+ 22048 23808
+ 22024 23833
+ 22170 23822
+ 22041 23835
= 23836 22282
= 23835 1
+ 22048 23807
+ 22026 23839
+ 22170 23821
+ 22043 23841
= 23842 22331
= 23841 1
+ 22048 23806
+ 22029 23845
+ 22170 23820
+ 22196 23847
= 23848 22460
= 23847 1
+ 22048 23805
+ 22030 23851
+ 22170 23819
+ 22045 23853
= 23854 22462
= 23853 1
+ 22048 23804
+ 22033 23857
+ 22170 23818
+ 22197 23859
= 23860 22661
= 23859 1
+ 22048 23803
+ 22034 23863
+ 22170 23817
+ 22049 23865
= 23866 22663
= 23865 1
+ 22048 23802
+ 22037 23869
+ 22170 23816
+ 22198 23871
= 23872 22921
= 23871 1
+ 22048 23801
+ 22039 23875
+ 22170 23815
+ 22050 23877
= 23878 23078
= 23877 1
+ 22048 23800
+ 22040 23881
+ 22170 23814
+ 22051 23883
= 23884 23080
= 23883 1
+ 22048 23799
+ 22043 23887
+ 22170 23813
+ 22052 23889
= 23890 23448
= 23889 1
+ 22048 23798
+ 22044 23893
+ 22170 23812
+ 22199 23895
= 23896 23450
+ 22170 23670
+ 22170 1
+ 22057 23899
= 23898 23900
* 214 1658
+ 23902 8
+ 23902 1
+ 5 23904
= 23903 23905
all 23906
spec 34 22048 2872
spec 23907 22046 23908
spec 23901 22073 23909
refl 23894
law 23911
subst 23897 23893 23570 23910 23912
+ 22170 23450
+ 22199 23899
= 23914 23915
spec 23907 22044 23908
spec 23916 23798 23917
subst 23892 23894 23571 23913 23918
refl 23888
law 23920
subst 23891 23887 23571 23919 23921
+ 22170 23448
+ 22052 23899
= 23923 23924
spec 23907 22043 23908
spec 23925 23799 23926
subst 23886 23888 23572 23922 23927
refl 23882
law 23929
subst 23885 23881 23572 23928 23930
+ 22170 23080
+ 22051 23899
= 23932 23933
spec 23907 22040 23908
spec 23934 23800 23935
subst 23880 23882 23573 23931 23936
refl 23876
law 23938
subst 23879 23875 23573 23937 23939
+ 22170 23078
+ 22050 23899
= 23941 23942
spec 23907 22039 23908
spec 23943 23801 23944
subst 23874 23876 23574 23940 23945
refl 23870
law 23947
subst 23873 23869 23574 23946 23948
+ 22170 22921
+ 22198 23899
= 23950 23951
spec 23907 22037 23908
spec 23952 23802 23953
subst 23868 23870 23575 23949 23954
refl 23864
law 23956
subst 23867 23863 23575 23955 23957
+ 22170 22663
+ 22049 23899
= 23959 23960
spec 23907 22034 23908
spec 23961 23803 23962
subst 23862 23864 23576 23958 23963
refl 23858
law 23965
subst 23861 23857 23576 23964 23966
+ 22170 22661
+ 22197 23899
= 23968 23969
spec 23907 22033 23908
spec 23970 23804 23971
subst 23856 23858 23577 23967 23972
refl 23852
law 23974
subst 23855 23851 23577 23973 23975
+ 22170 22462
+ 22045 23899
= 23977 23978
spec 23907 22030 23908
spec 23979 23805 23980
subst 23850 23852 23578 23976 23981
refl 23846
law 23983
subst 23849 23845 23578 23982 23984
+ 22170 22460
+ 22196 23899
= 23986 23987
spec 23907 22029 23908
spec 23988 23806 23989
subst 23844 23846 23579 23985 23990
refl 23840
law 23992
subst 23843 23839 23579 23991 23993
+ 22170 22331
+ 22043 23899
= 23995 23996
spec 23907 22026 23908
spec 23997 23807 23998
subst 23838 23840 23580 23994 23999
refl 23834
law 24001
subst 23837 23833 23580 24000 24002
+ 22170 22282
+ 22041 23899
= 24004 24005
spec 23907 22024 23908
spec 24006 23808 24007
subst 23832 23834 23581 24003 24008
refl 23828
law 24010
subst 23831 23827 23581 24009 24011
+ 22170 22280
+ 22040 23899
= 24013 24014
spec 23907 22023 23908
spec 24015 23809 24016
subst 23826 23828 23582 24012 24017
+ 22122 22155
+ 22048 24019
+ 22181 22224
+ 22170 24021
= 24022 23899
= 24021 1
+ 22049 22071
+ 22046 24025
+ 22044 24026
+ 22043 24027
+ 22040 24028
+ 22039 24029
+ 22037 24030
+ 22034 24031
+ 22033 24032
+ 22030 24033
+ 22029 24034
+ 22026 24035
+ 22024 24036
+ 22023 24037
+ 22050 24038
+ 22058 22246
+ 22057 24040
+ 22199 24041
+ 22052 24042
+ 22051 24043
+ 22050 24044
+ 22198 24045
+ 22049 24046
+ 22197 24047
+ 22045 24048
+ 22196 24049
+ 22043 24050
+ 22041 24051
+ 22040 24052
+ 22061 24053
= 24054 1
+ 22050 24037
+ 22023 24056
+ 22061 24052
+ 22040 24058
= 24059 22280
= 24058 1
+ 22050 24036
+ 22024 24062
+ 22061 24051
+ 22041 24064
= 24065 22282
= 24064 1
+ 22050 24035
+ 22026 24068
+ 22061 24050
+ 22043 24070
= 24071 22331
= 24070 1
+ 22050 24034
+ 22029 24074
+ 22061 24049
+ 22196 24076
= 24077 22460
= 24076 1
+ 22050 24033
+ 22030 24080
+ 22061 24048
+ 22045 24082
= 24083 22462
= 24082 1
+ 22050 24032
+ 22033 24086
+ 22061 24047
+ 22197 24088
= 24089 22661
= 24088 1
+ 22050 24031
+ 22034 24092
+ 22061 24046
+ 22049 24094
= 24095 22663
= 24094 1
+ 22050 24030
+ 22037 24098
+ 22061 24045
+ 22198 24100
= 24101 22921
= 24100 1
+ 22050 24029
+ 22039 24104
+ 22061 24044
+ 22050 24106
= 24107 23078
= 24106 1
+ 22050 24028
+ 22040 24110
+ 22061 24043
+ 22051 24112
= 24113 23080
= 24112 1
+ 22050 24027
+ 22043 24116
+ 22061 24042
+ 22052 24118
= 24119 23448
= 24118 1
+ 22050 24026
+ 22044 24122
+ 22061 24041
+ 22199 24124
= 24125 23450
= 24124 1
+ 22050 24025
+ 22046 24128
+ 22061 24040
+ 22057 24130
= 24131 23670
+ 22058 1
+ 22061 24133
+ 22061 1
+ 22058 24135
= 24134 24136
+ 22205 8
+ 22205 1
+ 5 24139
= 24138 24140
all 24141
spec 34 22050 2872
spec 24142 22049 24143
spec 24137 22071 24144
refl 24129
law 24146
subst 24132 24128 22073 24145 24147
+ 22061 23670
+ 22057 24135
= 24149 24150
spec 24142 22046 24143
spec 24151 24025 24152
subst 24127 24129 23798 24148 24153
refl 24123
law 24155
subst 24126 24122 23798 24154 24156
+ 22061 23450
+ 22199 24135
= 24158 24159
spec 24142 22044 24143
spec 24160 24026 24161
subst 24121 24123 23799 24157 24162
refl 24117
law 24164
subst 24120 24116 23799 24163 24165
+ 22061 23448
+ 22052 24135
= 24167 24168
spec 24142 22043 24143
spec 24169 24027 24170
subst 24115 24117 23800 24166 24171
refl 24111
law 24173
subst 24114 24110 23800 24172 24174
+ 22061 23080
+ 22051 24135
= 24176 24177
spec 24142 22040 24143
spec 24178 24028 24179
subst 24109 24111 23801 24175 24180
refl 24105
law 24182
subst 24108 24104 23801 24181 24183
+ 22061 23078
+ 22050 24135
= 24185 24186
spec 24142 22039 24143
spec 24187 24029 24188
subst 24103 24105 23802 24184 24189
refl 24099
law 24191
subst 24102 24098 23802 24190 24192
+ 22061 22921
+ 22198 24135
= 24194 24195
spec 24142 22037 24143
spec 24196 24030 24197
subst 24097 24099 23803 24193 24198
refl 24093
law 24200
subst 24096 24092 23803 24199 24201
+ 22061 22663
+ 22049 24135
= 24203 24204
spec 24142 22034 24143
spec 24205 24031 24206
subst 24091 24093 23804 24202 24207
refl 24087
law 24209
subst 24090 24086 23804 24208 24210
+ 22061 22661
+ 22197 24135
= 24212 24213
spec 24142 22033 24143
spec 24214 24032 24215
subst 24085 24087 23805 24211 24216
refl 24081
law 24218
subst 24084 24080 23805 24217 24219
+ 22061 22462
+ 22045 24135
= 24221 24222
spec 24142 22030 24143
spec 24223 24033 24224
subst 24079 24081 23806 24220 24225
refl 24075
law 24227
subst 24078 24074 23806 24226 24228
+ 22061 22460
+ 22196 24135
= 24230 24231
spec 24142 22029 24143
spec 24232 24034 24233
subst 24073 24075 23807 24229 24234
refl 24069
law 24236
subst 24072 24068 23807 24235 24237
+ 22061 22331
+ 22043 24135
= 24239 24240
spec 24142 22026 24143
spec 24241 24035 24242
subst 24067 24069 23808 24238 24243
refl 24063
law 24245
subst 24066 24062 23808 24244 24246
+ 22061 22282
+ 22041 24135
= 24248 24249
spec 24142 22024 24143
spec 24250 24036 24251
subst 24061 24063 23809 24247 24252
refl 24057
law 24254
subst 24060 24056 23809 24253 24255
+ 22061 22280
+ 22040 24135
= 24257 24258
spec 24142 22023 24143
spec 24259 24037 24260
subst 24055 24057 23810 24256 24261
+ 22121 22155
+ 22050 24263
+ 22180 22224
+ 22061 24265
= 24266 24135
= 24265 1
+ 22052 22068
+ 22051 24269
+ 22049 24270
+ 22046 24271
+ 22044 24272
+ 22043 24273
+ 22040 24274
+ 22039 24275
+ 22037 24276
+ 22034 24277
+ 22033 24278
+ 22030 24279
+ 22029 24280
+ 22026 24281
+ 22024 24282
+ 22023 24283
+ 22053 24284
+ 22201 22243
+ 22200 24286
+ 22058 24287
+ 22057 24288
+ 22199 24289
+ 22052 24290
+ 22051 24291
+ 22050 24292
+ 22198 24293
+ 22049 24294
+ 22197 24295
+ 22045 24296
+ 22196 24297
+ 22043 24298
+ 22041 24299
+ 22040 24300
+ 22171 24301
= 24302 1
+ 22053 24283
+ 22023 24304
+ 22171 24300
+ 22040 24306
= 24307 22280
= 24306 1
+ 22053 24282
+ 22024 24310
+ 22171 24299
+ 22041 24312
= 24313 22282
= 24312 1
+ 22053 24281
+ 22026 24316
+ 22171 24298
+ 22043 24318
= 24319 22331
= 24318 1
+ 22053 24280
+ 22029 24322
+ 22171 24297
+ 22196 24324
= 24325 22460
= 24324 1
+ 22053 24279
+ 22030 24328
+ 22171 24296
+ 22045 24330
= 24331 22462
= 24330 1
+ 22053 24278
+ 22033 24334
+ 22171 24295
+ 22197 24336
= 24337 22661
= 24336 1
+ 22053 24277
+ 22034 24340
+ 22171 24294
+ 22049 24342
= 24343 22663
= 24342 1
+ 22053 24276
+ 22037 24346
+ 22171 24293
+ 22198 24348
= 24349 22921
= 24348 1
+ 22053 24275
+ 22039 24352
+ 22171 24292
+ 22050 24354
= 24355 23078
= 24354 1
+ 22053 24274
+ 22040 24358
+ 22171 24291
+ 22051 24360
= 24361 23080
= 24360 1
+ 22053 24273
+ 22043 24364
+ 22171 24290
+ 22052 24366
= 24367 23448
= 24366 1
+ 22053 24272
+ 22044 24370
+ 22171 24289
+ 22199 24372
= 24373 23450
= 24372 1
+ 22053 24271
+ 22046 24376
+ 22171 24288
+ 22057 24378
= 24379 23670
= 24378 1
+ 22053 24270
+ 22049 24382
+ 22171 24287
+ 22058 24384
= 24385 24133
= 24384 1
+ 22053 24269
+ 22051 24388
+ 22171 24286
+ 22200 24390
+ 22200 1
= 24391 24392
+ 22201 1
+ 22171 24394
+ 22171 1
+ 22201 24396
= 24395 24397
* 214 2287
+ 24399 8
+ 24399 1
+ 5 24401
= 24400 24402
all 24403
spec 34 22053 2872
spec 24404 22052 24405
spec 24398 22068 24406
refl 24389
law 24408
subst 24393 24388 22070 24407 24409
+ 22171 24392
+ 22200 24396
= 24411 24412
spec 24404 22051 24405
spec 24413 24269 24414
subst 24387 24389 22071 24410 24415
refl 24383
law 24417
subst 24386 24382 22071 24416 24418
+ 22171 24133
+ 22058 24396
= 24420 24421
spec 24404 22049 24405
spec 24422 24270 24423
subst 24381 24383 24025 24419 24424
refl 24377
law 24426
subst 24380 24376 24025 24425 24427
+ 22171 23670
+ 22057 24396
= 24429 24430
spec 24404 22046 24405
spec 24431 24271 24432
subst 24375 24377 24026 24428 24433
refl 24371
law 24435
subst 24374 24370 24026 24434 24436
+ 22171 23450
+ 22199 24396
= 24438 24439
spec 24404 22044 24405
spec 24440 24272 24441
subst 24369 24371 24027 24437 24442
refl 24365
law 24444
subst 24368 24364 24027 24443 24445
+ 22171 23448
+ 22052 24396
= 24447 24448
spec 24404 22043 24405
spec 24449 24273 24450
subst 24363 24365 24028 24446 24451
refl 24359
law 24453
subst 24362 24358 24028 24452 24454
+ 22171 23080
+ 22051 24396
= 24456 24457
spec 24404 22040 24405
spec 24458 24274 24459
subst 24357 24359 24029 24455 24460
refl 24353
law 24462
subst 24356 24352 24029 24461 24463
+ 22171 23078
+ 22050 24396
= 24465 24466
spec 24404 22039 24405
spec 24467 24275 24468
subst 24351 24353 24030 24464 24469
refl 24347
law 24471
subst 24350 24346 24030 24470 24472
+ 22171 22921
+ 22198 24396
= 24474 24475
spec 24404 22037 24405
spec 24476 24276 24477
subst 24345 24347 24031 24473 24478
refl 24341
law 24480
subst 24344 24340 24031 24479 24481
+ 22171 22663
+ 22049 24396
= 24483 24484
spec 24404 22034 24405
spec 24485 24277 24486
subst 24339 24341 24032 24482 24487
refl 24335
law 24489
subst 24338 24334 24032 24488 24490
+ 22171 22661
+ 22197 24396
= 24492 24493
spec 24404 22033 24405
spec 24494 24278 24495
subst 24333 24335 24033 24491 24496
refl 24329
law 24498
subst 24332 24328 24033 24497 24499
+ 22171 22462
+ 22045 24396
= 24501 24502
spec 24404 22030 24405
spec 24503 24279 24504
subst 24327 24329 24034 24500 24505
refl 24323
law 24507
subst 24326 24322 24034 24506 24508
+ 22171 22460
+ 22196 24396
= 24510 24511
spec 24404 22029 24405
spec 24512 24280 24513
subst 24321 24323 24035 24509 24514
refl 24317
law 24516
subst 24320 24316 24035 24515 24517
+ 22171 22331
+ 22043 24396
= 24519 24520
spec 24404 22026 24405
spec 24521 24281 24522
subst 24315 24317 24036 24518 24523
refl 24311
law 24525
subst 24314 24310 24036 24524 24526
+ 22171 22282
+ 22041 24396
= 24528 24529
spec 24404 22024 24405
spec 24530 24282 24531
subst 24309 24311 24037 24527 24532
refl 24305
law 24534
subst 24308 24304 24037 24533 24535
+ 22171 22280
+ 22040 24396
= 24537 24538
spec 24404 22023 24405
spec 24539 24283 24540
subst 24303 24305 24038 24536 24541
+ 22120 22155
+ 22053 24543
+ 22179 22224
+ 22171 24545
= 24546 24396
= 24545 1
+ 22052 22067
+ 22051 24549
+ 22049 24550
+ 22046 24551
+ 22044 24552
+ 22043 24553
+ 22040 24554
+ 22039 24555
+ 22037 24556
+ 22034 24557
+ 22033 24558
+ 22030 24559
+ 22029 24560
+ 22026 24561
+ 22024 24562
+ 22023 24563
+ 22054 24564
+ 22201 22242
+ 22200 24566
+ 22058 24567
+ 22057 24568
+ 22199 24569
+ 22052 24570
+ 22051 24571
+ 22050 24572
+ 22198 24573
+ 22049 24574
+ 22197 24575
+ 22045 24576
+ 22196 24577
+ 22043 24578
+ 22041 24579
+ 22040 24580
+ 22172 24581
= 24582 1
+ 22054 24563
+ 22023 24584
+ 22172 24580
+ 22040 24586
= 24587 22280
= 24586 1
+ 22054 24562
+ 22024 24590
+ 22172 24579
+ 22041 24592
= 24593 22282
= 24592 1
+ 22054 24561
+ 22026 24596
+ 22172 24578
+ 22043 24598
= 24599 22331
= 24598 1
+ 22054 24560
+ 22029 24602
+ 22172 24577
+ 22196 24604
= 24605 22460
= 24604 1
+ 22054 24559
+ 22030 24608
+ 22172 24576
+ 22045 24610
= 24611 22462
= 24610 1
+ 22054 24558
+ 22033 24614
+ 22172 24575
+ 22197 24616
= 24617 22661
= 24616 1
+ 22054 24557
+ 22034 24620
+ 22172 24574
+ 22049 24622
= 24623 22663
= 24622 1
+ 22054 24556
+ 22037 24626
+ 22172 24573
+ 22198 24628
= 24629 22921
= 24628 1
+ 22054 24555
+ 22039 24632
+ 22172 24572
+ 22050 24634
= 24635 23078
= 24634 1
+ 22054 24554
+ 22040 24638
+ 22172 24571
+ 22051 24640
= 24641 23080
= 24640 1
+ 22054 24553
+ 22043 24644
+ 22172 24570
+ 22052 24646
= 24647 23448
= 24646 1
+ 22054 24552
+ 22044 24650
+ 22172 24569
+ 22199 24652
= 24653 23450
= 24652 1
+ 22054 24551
+ 22046 24656
+ 22172 24568
+ 22057 24658
= 24659 23670
= 24658 1
+ 22054 24550
+ 22049 24662
+ 22172 24567
+ 22058 24664
= 24665 24133
= 24664 1
+ 22054 24549
+ 22051 24668
+ 22172 24566
+ 22200 24670
= 24671 24392
+ 22172 24394
+ 22172 1
+ 22201 24674
= 24673 24675
* 210 1649
+ 24677 8
+ 24677 1
+ 5 24679
= 24678 24680
all 24681
spec 34 22054 2872
spec 24682 22052 24683
spec 24676 22067 24684
refl 24669
law 24686
subst 24672 24668 24269 24685 24687
+ 22172 24392
+ 22200 24674
= 24689 24690
spec 24682 22051 24683
spec 24691 24549 24692
subst 24667 24669 24270 24688 24693
refl 24663
law 24695
subst 24666 24662 24270 24694 24696
+ 22172 24133
+ 22058 24674
= 24698 24699
spec 24682 22049 24683
spec 24700 24550 24701
subst 24661 24663 24271 24697 24702
refl 24657
law 24704
subst 24660 24656 24271 24703 24705
+ 22172 23670
+ 22057 24674
= 24707 24708
spec 24682 22046 24683
spec 24709 24551 24710
subst 24655 24657 24272 24706 24711
refl 24651
law 24713
subst 24654 24650 24272 24712 24714
+ 22172 23450
+ 22199 24674
= 24716 24717
spec 24682 22044 24683
spec 24718 24552 24719
subst 24649 24651 24273 24715 24720
refl 24645
law 24722
subst 24648 24644 24273 24721 24723
+ 22172 23448
+ 22052 24674
= 24725 24726
spec 24682 22043 24683
spec 24727 24553 24728
subst 24643 24645 24274 24724 24729
refl 24639
law 24731
subst 24642 24638 24274 24730 24732
+ 22172 23080
+ 22051 24674
= 24734 24735
spec 24682 22040 24683
spec 24736 24554 24737
subst 24637 24639 24275 24733 24738
refl 24633
law 24740
subst 24636 24632 24275 24739 24741
+ 22172 23078
+ 22050 24674
= 24743 24744
spec 24682 22039 24683
spec 24745 24555 24746
subst 24631 24633 24276 24742 24747
refl 24627
law 24749
subst 24630 24626 24276 24748 24750
+ 22172 22921
+ 22198 24674
= 24752 24753
spec 24682 22037 24683
spec 24754 24556 24755
subst 24625 24627 24277 24751 24756
refl 24621
law 24758
subst 24624 24620 24277 24757 24759
+ 22172 22663
+ 22049 24674
= 24761 24762
spec 24682 22034 24683
spec 24763 24557 24764
subst 24619 24621 24278 24760 24765
refl 24615
law 24767
subst 24618 24614 24278 24766 24768
+ 22172 22661
+ 22197 24674
= 24770 24771
spec 24682 22033 24683
spec 24772 24558 24773
subst 24613 24615 24279 24769 24774
refl 24609
law 24776
subst 24612 24608 24279 24775 24777
+ 22172 22462
+ 22045 24674
= 24779 24780
spec 24682 22030 24683
spec 24781 24559 24782
subst 24607 24609 24280 24778 24783
refl 24603
law 24785
subst 24606 24602 24280 24784 24786
+ 22172 22460
+ 22196 24674
= 24788 24789
spec 24682 22029 24683
spec 24790 24560 24791
subst 24601 24603 24281 24787 24792
refl 24597
law 24794
subst 24600 24596 24281 24793 24795
+ 22172 22331
+ 22043 24674
= 24797 24798
spec 24682 22026 24683
spec 24799 24561 24800
subst 24595 24597 24282 24796 24801
refl 24591
law 24803
subst 24594 24590 24282 24802 24804
+ 22172 22282
+ 22041 24674
= 24806 24807
spec 24682 22024 24683
spec 24808 24562 24809
subst 24589 24591 24283 24805 24810
refl 24585
law 24812
subst 24588 24584 24283 24811 24813
+ 22172 22280
+ 22040 24674
= 24815 24816
spec 24682 22023 24683
spec 24817 24563 24818
subst 24583 24585 24284 24814 24819
+ 22119 22155
+ 22054 24821
+ 22178 22224
+ 22172 24823
= 24824 24674
= 24823 1
+ 22056 22064
+ 22055 24827
+ 22052 24828
+ 22051 24829
+ 22049 24830
+ 22046 24831
+ 22044 24832
+ 22043 24833
+ 22040 24834
+ 22039 24835
+ 22037 24836
+ 22034 24837
+ 22033 24838
+ 22030 24839
+ 22029 24840
+ 22026 24841
+ 22024 24842
+ 22023 24843
+ 22057 24844
+ 22203 22239
+ 22202 24846
+ 22201 24847
+ 22200 24848
+ 22058 24849
+ 22057 24850
+ 22199 24851
+ 22052 24852
+ 22051 24853
+ 22050 24854
+ 22198 24855
+ 22049 24856
+ 22197 24857
+ 22045 24858
+ 22196 24859
+ 22043 24860
+ 22041 24861
+ 22040 24862
+ 22173 24863
= 24864 1
+ 22057 24843
+ 22023 24866
+ 22173 24862
+ 22040 24868
= 24869 22280
= 24868 1
+ 22057 24842
+ 22024 24872
+ 22173 24861
+ 22041 24874
= 24875 22282
= 24874 1
+ 22057 24841
+ 22026 24878
+ 22173 24860
+ 22043 24880
= 24881 22331
= 24880 1
+ 22057 24840
+ 22029 24884
+ 22173 24859
+ 22196 24886
= 24887 22460
= 24886 1
+ 22057 24839
+ 22030 24890
+ 22173 24858
+ 22045 24892
= 24893 22462
= 24892 1
+ 22057 24838
+ 22033 24896
+ 22173 24857
+ 22197 24898
= 24899 22661
= 24898 1
+ 22057 24837
+ 22034 24902
+ 22173 24856
+ 22049 24904
= 24905 22663
= 24904 1
+ 22057 24836
+ 22037 24908
+ 22173 24855
+ 22198 24910
= 24911 22921
= 24910 1
+ 22057 24835
+ 22039 24914
+ 22173 24854
+ 22050 24916
= 24917 23078
= 24916 1
+ 22057 24834
+ 22040 24920
+ 22173 24853
+ 22051 24922
= 24923 23080
= 24922 1
+ 22057 24833
+ 22043 24926
+ 22173 24852
+ 22052 24928
= 24929 23448
= 24928 1
+ 22057 24832
+ 22044 24932
+ 22173 24851
+ 22199 24934
= 24935 23450
= 24934 1
+ 22057 24831
+ 22046 24938
+ 22173 24850
+ 22057 24940
= 24941 23670
= 24940 1
+ 22057 24830
+ 22049 24944
+ 22173 24849
+ 22058 24946
= 24947 24133
= 24946 1
+ 22057 24829
+ 22051 24950
+ 22173 24848
+ 22200 24952
= 24953 24392
= 24952 1
+ 22057 24828
+ 22052 24956
+ 22173 24847
+ 22201 24958
= 24959 24394
= 24958 1
+ 22057 24827
+ 22055 24962
+ 22173 24846
+ 22202 24964
+ 22202 1
= 24965 24966
+ 22203 1
+ 22173 24968
+ 22173 1
+ 22203 24970
= 24969 24971
* 210 1648
+ 24973 8
+ 24973 1
+ 5 24975
= 24974 24976
all 24977
spec 34 22057 2872
spec 24978 22056 24979
spec 24972 22064 24980
refl 24963
law 24982
subst 24967 24962 22066 24981 24983
+ 22173 24966
+ 22202 24970
= 24985 24986
spec 24978 22055 24979
spec 24987 24827 24988
subst 24961 24963 22067 24984 24989
refl 24957
law 24991
subst 24960 24956 22067 24990 24992
+ 22173 24394
+ 22201 24970
= 24994 24995
spec 24978 22052 24979
spec 24996 24828 24997
subst 24955 24957 24549 24993 24998
refl 24951
law 25000
subst 24954 24950 24549 24999 25001
+ 22173 24392
+ 22200 24970
= 25003 25004
spec 24978 22051 24979
spec 25005 24829 25006
subst 24949 24951 24550 25002 25007
refl 24945
law 25009
subst 24948 24944 24550 25008 25010
+ 22173 24133
+ 22058 24970
= 25012 25013
spec 24978 22049 24979
spec 25014 24830 25015
subst 24943 24945 24551 25011 25016
refl 24939
law 25018
subst 24942 24938 24551 25017 25019
+ 22173 23670
+ 22057 24970
= 25021 25022
spec 24978 22046 24979
spec 25023 24831 25024
subst 24937 24939 24552 25020 25025
refl 24933
law 25027
subst 24936 24932 24552 25026 25028
+ 22173 23450
+ 22199 24970
= 25030 25031
spec 24978 22044 24979
spec 25032 24832 25033
subst 24931 24933 24553 25029 25034
refl 24927
law 25036
subst 24930 24926 24553 25035 25037
+ 22173 23448
+ 22052 24970
= 25039 25040
spec 24978 22043 24979
spec 25041 24833 25042
subst 24925 24927 24554 25038 25043
refl 24921
law 25045
subst 24924 24920 24554 25044 25046
+ 22173 23080
+ 22051 24970
= 25048 25049
spec 24978 22040 24979
spec 25050 24834 25051
subst 24919 24921 24555 25047 25052
refl 24915
law 25054
subst 24918 24914 24555 25053 25055
+ 22173 23078
+ 22050 24970
= 25057 25058
spec 24978 22039 24979
spec 25059 24835 25060
subst 24913 24915 24556 25056 25061
refl 24909
law 25063
subst 24912 24908 24556 25062 25064
+ 22173 22921
+ 22198 24970
= 25066 25067
spec 24978 22037 24979
spec 25068 24836 25069
subst 24907 24909 24557 25065 25070
refl 24903
law 25072
subst 24906 24902 24557 25071 25073
+ 22173 22663
+ 22049 24970
= 25075 25076
spec 24978 22034 24979
spec 25077 24837 25078
subst 24901 24903 24558 25074 25079
refl 24897
law 25081
subst 24900 24896 24558 25080 25082
+ 22173 22661
+ 22197 24970
= 25084 25085
spec 24978 22033 24979
spec 25086 24838 25087
subst 24895 24897 24559 25083 25088
refl 24891
law 25090
subst 24894 24890 24559 25089 25091
+ 22173 22462
+ 22045 24970
= 25093 25094
spec 24978 22030 24979
spec 25095 24839 25096
subst 24889 24891 24560 25092 25097
refl 24885
law 25099
subst 24888 24884 24560 25098 25100
+ 22173 22460
+ 22196 24970
= 25102 25103
spec 24978 22029 24979
spec 25104 24840 25105
subst 24883 24885 24561 25101 25106
refl 24879
law 25108
subst 24882 24878 24561 25107 25109
+ 22173 22331
+ 22043 24970
= 25111 25112
spec 24978 22026 24979
spec 25113 24841 25114
subst 24877 24879 24562 25110 25115
refl 24873
law 25117
subst 24876 24872 24562 25116 25118
+ 22173 22282
+ 22041 24970
= 25120 25121
spec 24978 22024 24979
spec 25122 24842 25123
subst 24871 24873 24563 25119 25124
refl 24867
law 25126
subst 24870 24866 24563 25125 25127
+ 22173 22280
+ 22040 24970
= 25129 25130
spec 24978 22023 24979
spec 25131 24843 25132
subst 24865 24867 24564 25128 25133
+ 22118 22155
+ 22057 25135
+ 22177 22224
+ 22173 25137
= 25138 24970
= 25137 1
+ 22058 22062
+ 22056 25141
+ 22055 25142
+ 22052 25143
+ 22051 25144
+ 22049 25145
+ 22046 25146
+ 22044 25147
+ 22043 25148
+ 22040 25149
+ 22039 25150
+ 22037 25151
+ 22034 25152
+ 22033 25153
+ 22030 25154
+ 22029 25155
+ 22026 25156
+ 22024 25157
+ 22023 25158
+ 22059 25159
+ 22204 22237
+ 22203 25161
+ 22202 25162
+ 22201 25163
+ 22200 25164
+ 22058 25165
+ 22057 25166
+ 22199 25167
+ 22052 25168
+ 22051 25169
+ 22050 25170
+ 22198 25171
+ 22049 25172
+ 22197 25173
+ 22045 25174
+ 22196 25175
+ 22043 25176
+ 22041 25177
+ 22040 25178
+ 22174 25179
= 25180 1
+ 22059 25158
+ 22023 25182
+ 22174 25178
+ 22040 25184
= 25185 22280
= 25184 1
+ 22059 25157
+ 22024 25188
+ 22174 25177
+ 22041 25190
= 25191 22282
= 25190 1
+ 22059 25156
+ 22026 25194
+ 22174 25176
+ 22043 25196
= 25197 22331
= 25196 1
+ 22059 25155
+ 22029 25200
+ 22174 25175
+ 22196 25202
= 25203 22460
= 25202 1
+ 22059 25154
+ 22030 25206
+ 22174 25174
+ 22045 25208
= 25209 22462
= 25208 1
+ 22059 25153
+ 22033 25212
+ 22174 25173
+ 22197 25214
= 25215 22661
= 25214 1
+ 22059 25152
+ 22034 25218
+ 22174 25172
+ 22049 25220
= 25221 22663
= 25220 1
+ 22059 25151
+ 22037 25224
+ 22174 25171
+ 22198 25226
= 25227 22921
= 25226 1
+ 22059 25150
+ 22039 25230
+ 22174 25170
+ 22050 25232
= 25233 23078
= 25232 1
+ 22059 25149
+ 22040 25236
+ 22174 25169
+ 22051 25238
= 25239 23080
= 25238 1
+ 22059 25148
+ 22043 25242
+ 22174 25168
+ 22052 25244
= 25245 23448
= 25244 1
+ 22059 25147
+ 22044 25248
+ 22174 25167
+ 22199 25250
= 25251 23450
= 25250 1
+ 22059 25146
+ 22046 25254
+ 22174 25166
+ 22057 25256
= 25257 23670
= 25256 1
+ 22059 25145
+ 22049 25260
+ 22174 25165
+ 22058 25262
= 25263 24133
= 25262 1
+ 22059 25144
+ 22051 25266
+ 22174 25164
+ 22200 25268
= 25269 24392
= 25268 1
+ 22059 25143
+ 22052 25272
+ 22174 25163
+ 22201 25274
= 25275 24394
= 25274 1
+ 22059 25142
+ 22055 25278
+ 22174 25162
+ 22202 25280
= 25281 24966
= 25280 1
+ 22059 25141
+ 22056 25284
+ 22174 25161
+ 22203 25286
= 25287 24968
+ 22204 1
+ 22174 25289
+ 22174 1
+ 22204 25291
= 25290 25292
* 210 2279
+ 25294 8
+ 25294 1
+ 5 25296
= 25295 25297
all 25298
spec 34 22059 2872
spec 25299 22058 25300
spec 25293 22062 25301
refl 25285
law 25303
subst 25288 25284 22064 25302 25304
+ 22174 24968
+ 22203 25291
= 25306 25307
spec 25299 22056 25300
spec 25308 25141 25309
subst 25283 25285 24827 25305 25310
refl 25279
law 25312
subst 25282 25278 24827 25311 25313
+ 22174 24966
+ 22202 25291
= 25315 25316
spec 25299 22055 25300
spec 25317 25142 25318
subst 25277 25279 24828 25314 25319
refl 25273
law 25321
subst 25276 25272 24828 25320 25322
+ 22174 24394
+ 22201 25291
= 25324 25325
spec 25299 22052 25300
spec 25326 25143 25327
subst 25271 25273 24829 25323 25328
refl 25267
law 25330
subst 25270 25266 24829 25329 25331
+ 22174 24392
+ 22200 25291
= 25333 25334
spec 25299 22051 25300
spec 25335 25144 25336
subst 25265 25267 24830 25332 25337
refl 25261
law 25339
subst 25264 25260 24830 25338 25340
+ 22174 24133
+ 22058 25291
= 25342 25343
spec 25299 22049 25300
spec 25344 25145 25345
subst 25259 25261 24831 25341 25346
refl 25255
law 25348
subst 25258 25254 24831 25347 25349
+ 22174 23670
+ 22057 25291
= 25351 25352
spec 25299 22046 25300
spec 25353 25146 25354
subst 25253 25255 24832 25350 25355
refl 25249
law 25357
subst 25252 25248 24832 25356 25358
+ 22174 23450
+ 22199 25291
= 25360 25361
spec 25299 22044 25300
spec 25362 25147 25363
subst 25247 25249 24833 25359 25364
refl 25243
law 25366
subst 25246 25242 24833 25365 25367
+ 22174 23448
+ 22052 25291
= 25369 25370
spec 25299 22043 25300
spec 25371 25148 25372
subst 25241 25243 24834 25368 25373
refl 25237
law 25375
subst 25240 25236 24834 25374 25376
+ 22174 23080
+ 22051 25291
= 25378 25379
spec 25299 22040 25300
spec 25380 25149 25381
subst 25235 25237 24835 25377 25382
refl 25231
law 25384
subst 25234 25230 24835 25383 25385
+ 22174 23078
+ 22050 25291
= 25387 25388
spec 25299 22039 25300
spec 25389 25150 25390
subst 25229 25231 24836 25386 25391
refl 25225
law 25393
subst 25228 25224 24836 25392 25394
+ 22174 22921
+ 22198 25291
= 25396 25397
spec 25299 22037 25300
spec 25398 25151 25399
subst 25223 25225 24837 25395 25400
refl 25219
law 25402
subst 25222 25218 24837 25401 25403
+ 22174 22663
+ 22049 25291
= 25405 25406
spec 25299 22034 25300
spec 25407 25152 25408
subst 25217 25219 24838 25404 25409
refl 25213
law 25411
subst 25216 25212 24838 25410 25412
+ 22174 22661
+ 22197 25291
= 25414 25415
spec 25299 22033 25300
spec 25416 25153 25417
subst 25211 25213 24839 25413 25418
refl 25207
law 25420
subst 25210 25206 24839 25419 25421
+ 22174 22462
+ 22045 25291
= 25423 25424
spec 25299 22030 25300
spec 25425 25154 25426
subst 25205 25207 24840 25422 25427
refl 25201
law 25429
subst 25204 25200 24840 25428 25430
+ 22174 22460
+ 22196 25291
= 25432 25433
spec 25299 22029 25300
spec 25434 25155 25435
subst 25199 25201 24841 25431 25436
refl 25195
law 25438
subst 25198 25194 24841 25437 25439
+ 22174 22331
+ 22043 25291
= 25441 25442
spec 25299 22026 25300
spec 25443 25156 25444
subst 25193 25195 24842 25440 25445
refl 25189
law 25447
subst 25192 25188 24842 25446 25448
+ 22174 22282
+ 22041 25291
= 25450 25451
spec 25299 22024 25300
spec 25452 25157 25453
subst 25187 25189 24843 25449 25454
refl 25183
law 25456
subst 25186 25182 24843 25455 25457
+ 22174 22280
+ 22040 25291
= 25459 25460
spec 25299 22023 25300
spec 25461 25158 25462
subst 25181 25183 24844 25458 25463
+ 22060 22155
+ 22059 25465
+ 22176 22224
+ 22174 25467
= 25468 25291
= 25467 1
+ 22060 22154
+ 22023 25471
+ 22176 22223
+ 22040 25473
= 25474 22280
= 25473 1
+ 22060 22153
+ 22024 25477
+ 22176 22222
+ 22041 25479
= 25480 22282
= 25479 1
+ 22060 22152
+ 22026 25483
+ 22176 22221
+ 22043 25485
= 25486 22331
= 25485 1
+ 22060 22151
+ 22029 25489
+ 22176 22220
+ 22196 25491
= 25492 22460
= 25491 1
+ 22060 22150
+ 22030 25495
+ 22176 22219
+ 22045 25497
= 25498 22462
= 25497 1
+ 22060 22149
+ 22033 25501
+ 22176 22218
+ 22197 25503
= 25504 22661
= 25503 1
+ 22060 22148
+ 22034 25507
+ 22176 22217
+ 22049 25509
= 25510 22663
= 25509 1
+ 22060 22147
+ 22037 25513
+ 22176 22216
+ 22198 25515
= 25516 22921
= 25515 1
+ 22060 22146
+ 22039 25519
+ 22176 22215
+ 22050 25521
= 25522 23078
= 25521 1
+ 22060 22145
+ 22040 25525
+ 22176 22214
+ 22051 25527
= 25528 23080
= 25527 1
+ 22060 22144
+ 22043 25531
+ 22176 22213
+ 22052 25533
= 25534 23448
= 25533 1
+ 22060 22143
+ 22044 25537
+ 22176 22212
+ 22199 25539
= 25540 23450
= 25539 1
+ 22060 22142
+ 22046 25543
+ 22176 22211
+ 22057 25545
= 25546 23670
= 25545 1
+ 22060 22141
+ 22049 25549
+ 22176 22210
+ 22058 25551
= 25552 24133
= 25551 1
+ 22060 22140
+ 22051 25555
+ 22176 22209
+ 22200 25557
= 25558 24392
= 25557 1
+ 22060 22139
+ 22052 25561
+ 22176 22208
+ 22201 25563
= 25564 24394
= 25563 1
+ 22060 22138
+ 22055 25567
+ 22176 22207
+ 22202 25569
= 25570 24966
= 25569 1
+ 22060 22137
+ 22056 25573
+ 22176 22206
+ 22203 25575
= 25576 24968
+ 22176 25289
+ 22176 1
+ 22204 25579
= 25578 25580
* 210 2280
+ 25582 8
+ 25582 1
+ 5 25584
= 25583 25585
all 25586
spec 34 22060 2872
spec 25587 22058 25588
spec 25581 22061 25589
refl 25574
law 25591
subst 25577 25573 25141 25590 25592
+ 22176 24968
+ 22203 25579
= 25594 25595
spec 25587 22056 25588
spec 25596 22137 25597
subst 25572 25574 25142 25593 25598
refl 25568
law 25600
subst 25571 25567 25142 25599 25601
+ 22176 24966
+ 22202 25579
= 25603 25604
spec 25587 22055 25588
spec 25605 22138 25606
subst 25566 25568 25143 25602 25607
refl 25562
law 25609
subst 25565 25561 25143 25608 25610
+ 22176 24394
+ 22201 25579
= 25612 25613
spec 25587 22052 25588
spec 25614 22139 25615
subst 25560 25562 25144 25611 25616
refl 25556
law 25618
subst 25559 25555 25144 25617 25619
+ 22176 24392
+ 22200 25579
= 25621 25622
spec 25587 22051 25588
spec 25623 22140 25624
subst 25554 25556 25145 25620 25625
refl 25550
law 25627
subst 25553 25549 25145 25626 25628
+ 22176 24133
+ 22058 25579
= 25630 25631
spec 25587 22049 25588
spec 25632 22141 25633
subst 25548 25550 25146 25629 25634
refl 25544
law 25636
subst 25547 25543 25146 25635 25637
+ 22176 23670
+ 22057 25579
= 25639 25640
spec 25587 22046 25588
spec 25641 22142 25642
subst 25542 25544 25147 25638 25643
refl 25538
law 25645
subst 25541 25537 25147 25644 25646
+ 22176 23450
+ 22199 25579
= 25648 25649
spec 25587 22044 25588
spec 25650 22143 25651
subst 25536 25538 25148 25647 25652
refl 25532
law 25654
subst 25535 25531 25148 25653 25655
+ 22176 23448
+ 22052 25579
= 25657 25658
spec 25587 22043 25588
spec 25659 22144 25660
subst 25530 25532 25149 25656 25661
refl 25526
law 25663
subst 25529 25525 25149 25662 25664
+ 22176 23080
+ 22051 25579
= 25666 25667
spec 25587 22040 25588
spec 25668 22145 25669
subst 25524 25526 25150 25665 25670
refl 25520
law 25672
subst 25523 25519 25150 25671 25673
+ 22176 23078
+ 22050 25579
= 25675 25676
spec 25587 22039 25588
spec 25677 22146 25678
subst 25518 25520 25151 25674 25679
refl 25514
law 25681
subst 25517 25513 25151 25680 25682
+ 22176 22921
+ 22198 25579
= 25684 25685
spec 25587 22037 25588
spec 25686 22147 25687
subst 25512 25514 25152 25683 25688
refl 25508
law 25690
subst 25511 25507 25152 25689 25691
+ 22176 22663
+ 22049 25579
= 25693 25694
spec 25587 22034 25588
spec 25695 22148 25696
subst 25506 25508 25153 25692 25697
refl 25502
law 25699
subst 25505 25501 25153 25698 25700
+ 22176 22661
+ 22197 25579
= 25702 25703
spec 25587 22033 25588
spec 25704 22149 25705
subst 25500 25502 25154 25701 25706
refl 25496
law 25708
subst 25499 25495 25154 25707 25709
+ 22176 22462
+ 22045 25579
= 25711 25712
spec 25587 22030 25588
spec 25713 22150 25714
subst 25494 25496 25155 25710 25715
refl 25490
law 25717
subst 25493 25489 25155 25716 25718
+ 22176 22460
+ 22196 25579
= 25720 25721
spec 25587 22029 25588
spec 25722 22151 25723
subst 25488 25490 25156 25719 25724
refl 25484
law 25726
subst 25487 25483 25156 25725 25727
+ 22176 22331
+ 22043 25579
= 25729 25730
spec 25587 22026 25588
spec 25731 22152 25732
subst 25482 25484 25157 25728 25733
refl 25478
law 25735
subst 25481 25477 25157 25734 25736
+ 22176 22282
+ 22041 25579
= 25738 25739
spec 25587 22024 25588
spec 25740 22153 25741
subst 25476 25478 25158 25737 25742
refl 25472
law 25744
subst 25475 25471 25158 25743 25745
+ 22176 22280
+ 22040 25579
= 25747 25748
spec 25587 22023 25588
spec 25749 22154 25750
subst 25470 25472 25159 25746 25751
refl 25466
law 25753
subst 25469 25465 25159 25752 25754
+ 22177 1
+ 22174 25579
= 25756 25757
+ 25294 5
+ 25759 1
= 25760 25295
all 25761
spec 23 22059 2872
spec 25762 22060 25763
spec 25758 22155 25764
subst 25140 25466 25160 25755 25765
subst 25140 25160 24844 25464 25766
refl 25136
law 25768
subst 25139 25135 24844 25767 25769
+ 22178 1
+ 22173 25756
= 25771 25772
+ 24973 5
+ 25774 1
= 25775 24974
all 25776
spec 23 22057 2872
spec 25777 22118 25778
spec 25773 22155 25779
subst 24826 25136 24845 25770 25780
subst 24826 24845 24564 25134 25781
refl 24822
law 25783
subst 24825 24821 24564 25782 25784
+ 22179 1
+ 22172 25771
= 25786 25787
+ 24677 5
+ 25789 1
= 25790 24678
all 25791
spec 23 22054 2872
spec 25792 22119 25793
spec 25788 22155 25794
subst 24548 24822 24565 25785 25795
subst 24548 24565 24284 24820 25796
refl 24544
law 25798
subst 24547 24543 24284 25797 25799
+ 22180 1
+ 22171 25786
= 25801 25802
+ 24399 5
+ 25804 1
= 25805 24400
all 25806
spec 23 22053 2872
spec 25807 22120 25808
spec 25803 22155 25809
subst 24268 24544 24285 25800 25810
subst 24268 24285 24038 24542 25811
refl 24264
law 25813
subst 24267 24263 24038 25812 25814
+ 22181 1
+ 22061 25801
= 25816 25817
+ 22205 5
+ 25819 1
= 25820 24138
all 25821
spec 23 22050 2872
spec 25822 22121 25823
spec 25818 22155 25824
subst 24024 24264 24039 25815 25825
subst 24024 24039 23810 24262 25826
refl 24020
law 25828
subst 24023 24019 23810 25827 25829
+ 22182 1
+ 22170 25816
= 25831 25832
+ 23902 5
+ 25834 1
= 25835 23903
all 25836
spec 23 22048 2872
spec 25837 22122 25838
spec 25833 22155 25839
subst 23797 24020 23811 25830 25840
subst 23797 23811 23582 24018 25841
refl 23793
law 25843
subst 23796 23792 23582 25842 25844
+ 22183 1
+ 22169 25831
= 25846 25847
+ 23675 5
+ 25849 1
= 25850 23676
all 25851
spec 23 22047 2872
spec 25852 22123 25853
spec 25848 22155 25854
subst 23569 23793 23583 25845 25855
subst 23569 23583 23368 23791 25856
refl 23565
law 25858
subst 23568 23564 23368 25857 25859
+ 22184 1
+ 22168 25846
= 25861 25862
+ 23456 5
+ 25864 1
= 25865 23457
all 25866
spec 23 22045 2872
spec 25867 22124 25868
spec 25863 22155 25869
subst 23356 23565 23369 25860 25870
subst 23356 23369 23190 23563 25871
refl 23352
law 25873
subst 23355 23351 23190 25872 25874
+ 22185 1
+ 22167 25861
= 25876 25877
+ 23261 5
+ 25879 1
= 25880 23262
all 25881
spec 23 22042 2872
spec 25882 22125 25883
spec 25878 22155 25884
subst 23180 23352 23191 25875 25885
subst 23180 23191 23012 23350 25886
refl 23176
law 25888
subst 23179 23175 23012 25887 25889
+ 22186 1
+ 22166 25876
= 25891 25892
+ 23085 5
+ 25894 1
= 25895 23086
all 25896
spec 23 22041 2872
spec 25897 22126 25898
spec 25893 22155 25899
subst 23002 23176 23013 25890 25900
subst 23002 23013 22868 23174 25901
refl 22998
law 25903
subst 23001 22997 22868 25902 25904
+ 22187 1
+ 22165 25891
= 25906 25907
+ 22060 5
+ 25909 1
= 25910 22926
all 25911
spec 23 22038 2872
spec 25912 22127 25913
spec 25908 22155 25914
subst 22860 22998 22869 25905 25915
subst 22860 22869 22742 22996 25916
refl 22856
law 25918
subst 22859 22855 22742 25917 25919
+ 22188 1
+ 22164 25906
= 25921 25922
+ 22792 5
+ 25924 1
= 25925 22793
all 25926
spec 23 22036 2872
spec 25927 22128 25928
spec 25923 22155 25929
subst 22735 22856 22743 25920 25930
subst 22735 22743 22616 22854 25931
refl 22731
law 25933
subst 22734 22730 22616 25932 25934
+ 22189 1
+ 22163 25921
= 25936 25937
+ 22059 5
+ 25939 1
= 25940 22668
all 25941
spec 23 22035 2872
spec 25942 22129 25943
spec 25938 22155 25944
subst 22609 22731 22617 25935 25945
subst 22609 22617 22522 22729 25946
refl 22605
law 25948
subst 22608 22604 22522 25947 25949
+ 22190 1
+ 22162 25936
= 25951 25952
+ 22559 5
+ 25954 1
= 25955 22560
all 25956
spec 23 22032 2872
spec 25957 22130 25958
spec 25953 22155 25959
subst 22517 22605 22523 25950 25960
subst 22517 22523 22429 22603 25961
refl 22513
law 25963
subst 22516 22512 22429 25962 25964
+ 22191 1
+ 22160 25951
= 25966 25967
+ 22467 5
+ 25969 1
= 25970 22468
all 25971
spec 23 22031 2872
spec 25972 22131 25973
spec 25968 22155 25974
subst 22424 22513 22430 25965 25975
subst 22424 22430 22370 22511 25976
refl 22420
law 25978
subst 22423 22419 22370 25977 25979
+ 22192 1
+ 22159 25966
= 25981 25982
+ 22392 5
+ 25984 1
= 25985 22393
all 25986
spec 23 22028 2872
spec 25987 22132 25988
spec 25983 22155 25989
subst 22367 22420 22371 25980 25990
subst 22367 22371 22313 22418 25991
refl 22363
law 25993
subst 22366 22362 22313 25992 25994
+ 22193 1
+ 22158 25981
= 25996 25997
+ 22053 5
+ 25999 1
= 26000 22336
all 26001
spec 23 22027 2872
spec 26002 22133 26003
spec 25998 22155 26004
subst 22310 22363 22314 25995 26005
subst 22310 22314 22235 22361 26006
refl 22306
law 26008
subst 22309 22305 22235 26007 26009
+ 22194 1
+ 22157 25996
= 26011 26012
+ 22287 5
+ 26014 1
= 26015 22288
all 26016
spec 23 22025 2872
spec 26017 22134 26018
spec 26013 22155 26019
subst 22233 22306 22236 26010 26020
subst 22233 22236 22099 22304 26021
refl 22228
law 26023
subst 22232 22227 22099 26022 26024
+ 22195 1
+ 22039 26011
= 26026 26027
+ 22050 5
+ 26029 1
+ 22050 8
= 26030 26031
all 26032
spec 23 22022 2872
spec 26033 22135 26034
spec 26028 22155 26035
subst 22226 22228 22100 26025 26036
+ 22136 1074
+ 22195 22114
= 26039 26026
= 22114 1
+ 22052 22137
+ 22051 26042
+ 22040 26043
+ 22037 26044
+ 22029 26045
+ 22024 26046
+ 22055 22056
+ 22049 26048
+ 22046 26049
+ 22044 26050
+ 22043 26051
+ 22039 26052
+ 22034 26053
+ 22033 26054
+ 22030 26055
+ 22026 26056
+ 22023 26057
+ 26047 26058
+ 22201 22206
+ 22200 26060
+ 22051 26061
+ 22198 26062
+ 22196 26063
+ 22041 26064
+ 22202 22203
+ 22058 26066
+ 22057 26067
+ 22199 26068
+ 22052 26069
+ 22050 26070
+ 22049 26071
+ 22197 26072
+ 22045 26073
+ 22043 26074
+ 22040 26075
+ 26065 26076
= 26077 1
+ 22023 22153
+ 22024 26079
+ 22041 22280
+ 22040 22282
= 26081 26082
+ 22166 8
+ 5 23082
= 26084 26085
all 26086
spec 34 22024 2872
spec 26087 22023 26088
spec 26083 22153 26089
+ 26046 26058
+ 22024 26091
+ 26064 26076
+ 22041 26093
= 26094 22282
= 26093 1
+ 22026 22151
+ 22023 26097
+ 22029 26098
+ 22043 22220
+ 22040 26100
+ 22196 26101
= 26102 1
+ 22029 26097
+ 22023 26104
+ 22196 26100
+ 22040 26106
= 26107 22280
+ 22196 22331
+ 22043 22460
= 26109 26110
* 17 1584
+ 26112 8
+ 26112 1
+ 5 26114
= 26113 26115
all 26116
spec 34 22029 2872
spec 26117 22026 26118
spec 26111 22151 26119
refl 26105
law 26121
subst 26108 26104 22153 26120 26122
+ 22196 22280
+ 22040 22460
= 26124 26125
spec 26117 22023 26118
spec 26126 26097 26127
subst 26103 26105 26079 26123 26128
+ 26045 26058
+ 22029 26130
+ 26063 26076
+ 22196 26132
= 26133 22460
= 26132 1
+ 22034 22147
+ 22033 26136
+ 22030 26137
+ 22026 26138
+ 22023 26139
+ 22037 26140
+ 22049 22216
+ 22197 26142
+ 22045 26143
+ 22043 26144
+ 22040 26145
+ 22198 26146
= 26147 1
+ 22037 26139
+ 22023 26149
+ 22198 26145
+ 22040 26151
= 26152 22280
= 26151 1
+ 22037 26138
+ 22026 26155
+ 22198 26144
+ 22043 26157
= 26158 22331
= 26157 1
+ 22037 26137
+ 22030 26161
+ 22198 26143
+ 22045 26163
= 26164 22462
= 26163 1
+ 22037 26136
+ 22033 26167
+ 22198 26142
+ 22197 26169
= 26170 22661
+ 22198 22663
+ 22049 22921
= 26172 26173
* 94 1602
+ 26175 8
+ 26175 1
+ 5 26177
= 26176 26178
all 26179
spec 34 22037 2872
spec 26180 22034 26181
spec 26174 22147 26182
refl 26168
law 26184
subst 26171 26167 22149 26183 26185
+ 22198 22661
+ 22197 22921
= 26187 26188
spec 26180 22033 26181
spec 26189 26136 26190
subst 26166 26168 22150 26186 26191
refl 26162
law 26193
subst 26165 26161 22150 26192 26194
+ 22198 22462
+ 22045 22921
= 26196 26197
spec 26180 22030 26181
spec 26198 26137 26199
subst 26160 26162 22151 26195 26200
refl 26156
law 26202
subst 26159 26155 22151 26201 26203
+ 22198 22331
+ 22043 22921
= 26205 26206
spec 26180 22026 26181
spec 26207 26138 26208
subst 26154 26156 26097 26204 26209
refl 26150
law 26211
subst 26153 26149 26097 26210 26212
+ 22198 22280
+ 22040 22921
= 26214 26215
spec 26180 22023 26181
spec 26216 26139 26217
subst 26148 26150 26098 26213 26218
+ 26044 26058
+ 22037 26220
+ 26062 26076
+ 22198 26222
= 26223 22921
= 26222 1
+ 22039 22145
+ 22034 26226
+ 22033 26227
+ 22030 26228
+ 22026 26229
+ 22023 26230
+ 22040 26231
+ 22050 22214
+ 22049 26233
+ 22197 26234
+ 22045 26235
+ 22043 26236
+ 22040 26237
+ 22051 26238
= 26239 1
+ 22040 26230
+ 22023 26241
+ 22051 26237
+ 22040 26243
= 26244 22280
= 26243 1
+ 22040 26229
+ 22026 26247
+ 22051 26236
+ 22043 26249
= 26250 22331
= 26249 1
+ 22040 26228
+ 22030 26253
+ 22051 26235
+ 22045 26255
= 26256 22462
= 26255 1
+ 22040 26227
+ 22033 26259
+ 22051 26234
+ 22197 26261
= 26262 22661
= 26261 1
+ 22040 26226
+ 22034 26265
+ 22051 26233
+ 22049 26267
= 26268 22663
+ 22051 23078
+ 22050 23080
= 26270 26271
+ 22200 8
+ 5 24392
= 26273 26274
all 26275
spec 34 22040 2872
spec 26276 22039 26277
spec 26272 22145 26278
refl 26266
law 26280
subst 26269 26265 22147 26279 26281
+ 22051 22663
+ 22049 23080
= 26283 26284
spec 26276 22034 26277
spec 26285 26226 26286
subst 26264 26266 26136 26282 26287
refl 26260
law 26289
subst 26263 26259 26136 26288 26290
+ 22051 22661
+ 22197 23080
= 26292 26293
spec 26276 22033 26277
spec 26294 26227 26295
subst 26258 26260 26137 26291 26296
refl 26254
law 26298
subst 26257 26253 26137 26297 26299
+ 22051 22462
+ 22045 23080
= 26301 26302
spec 26276 22030 26277
spec 26303 26228 26304
subst 26252 26254 26138 26300 26305
refl 26248
law 26307
subst 26251 26247 26138 26306 26308
+ 22051 22331
+ 22043 23080
= 26310 26311
spec 26276 22026 26277
spec 26312 26229 26313
subst 26246 26248 26139 26309 26314
refl 26242
law 26316
subst 26245 26241 26139 26315 26317
+ 22051 22280
+ 22040 23080
= 26319 26320
spec 26276 22023 26277
spec 26321 26230 26322
subst 26240 26242 26140 26318 26323
+ 26043 26058
+ 22040 26325
+ 26061 26076
+ 22051 26327
= 26328 23080
= 26327 1
+ 22049 22140
+ 22046 26331
+ 22044 26332
+ 22043 26333
+ 22039 26334
+ 22034 26335
+ 22033 26336
+ 22030 26337
+ 22026 26338
+ 22023 26339
+ 22051 26340
+ 22058 22209
+ 22057 26342
+ 22199 26343
+ 22052 26344
+ 22050 26345
+ 22049 26346
+ 22197 26347
+ 22045 26348
+ 22043 26349
+ 22040 26350
+ 22200 26351
= 26352 1
+ 22051 26339
+ 22023 26354
+ 22200 26350
+ 22040 26356
= 26357 22280
= 26356 1
+ 22051 26338
+ 22026 26360
+ 22200 26349
+ 22043 26362
= 26363 22331
= 26362 1
+ 22051 26337
+ 22030 26366
+ 22200 26348
+ 22045 26368
= 26369 22462
= 26368 1
+ 22051 26336
+ 22033 26372
+ 22200 26347
+ 22197 26374
= 26375 22661
= 26374 1
+ 22051 26335
+ 22034 26378
+ 22200 26346
+ 22049 26380
= 26381 22663
= 26380 1
+ 22051 26334
+ 22039 26384
+ 22200 26345
+ 22050 26386
= 26387 23078
= 26386 1
+ 22051 26333
+ 22043 26390
+ 22200 26344
+ 22052 26392
= 26393 23448
= 26392 1
+ 22051 26332
+ 22044 26396
+ 22200 26343
+ 22199 26398
= 26399 23450
= 26398 1
+ 22051 26331
+ 22046 26402
+ 22200 26342
+ 22057 26404
= 26405 23670
+ 22200 24133
+ 22058 24392
= 26407 26408
* 214 2279
+ 26410 8
+ 26410 1
+ 5 26412
= 26411 26413
all 26414
spec 34 22051 2872
spec 26415 22049 26416
spec 26409 22140 26417
refl 26403
law 26419
subst 26406 26402 22142 26418 26420
+ 22200 23670
+ 22057 24392
= 26422 26423
spec 26415 22046 26416
spec 26424 26331 26425
subst 26401 26403 22143 26421 26426
refl 26397
law 26428
subst 26400 26396 22143 26427 26429
+ 22200 23450
+ 22199 24392
= 26431 26432
spec 26415 22044 26416
spec 26433 26332 26434
subst 26395 26397 22144 26430 26435
refl 26391
law 26437
subst 26394 26390 22144 26436 26438
+ 22200 23448
+ 22052 24392
= 26440 26441
spec 26415 22043 26416
spec 26442 26333 26443
subst 26389 26391 22145 26439 26444
refl 26385
law 26446
subst 26388 26384 22145 26445 26447
+ 22200 23078
+ 22050 24392
= 26449 26450
spec 26415 22039 26416
spec 26451 26334 26452
subst 26383 26385 26226 26448 26453
refl 26379
law 26455
subst 26382 26378 26226 26454 26456
+ 22200 22663
+ 22049 24392
= 26458 26459
spec 26415 22034 26416
spec 26460 26335 26461
subst 26377 26379 26227 26457 26462
refl 26373
law 26464
subst 26376 26372 26227 26463 26465
+ 22200 22661
+ 22197 24392
= 26467 26468
spec 26415 22033 26416
spec 26469 26336 26470
subst 26371 26373 26228 26466 26471
refl 26367
law 26473
subst 26370 26366 26228 26472 26474
+ 22200 22462
+ 22045 24392
= 26476 26477
spec 26415 22030 26416
spec 26478 26337 26479
subst 26365 26367 26229 26475 26480
refl 26361
law 26482
subst 26364 26360 26229 26481 26483
+ 22200 22331
+ 22043 24392
= 26485 26486
spec 26415 22026 26416
spec 26487 26338 26488
subst 26359 26361 26230 26484 26489
refl 26355
law 26491
subst 26358 26354 26230 26490 26492
+ 22200 22280
+ 22040 24392
= 26494 26495
spec 26415 22023 26416
spec 26496 26339 26497
subst 26353 26355 26231 26493 26498
+ 26042 26058
+ 22051 26500
+ 26060 26076
+ 22200 26502
= 26503 24392
= 26502 1
+ 22049 22139
+ 22046 26506
+ 22044 26507
+ 22043 26508
+ 22039 26509
+ 22034 26510
+ 22033 26511
+ 22030 26512
+ 22026 26513
+ 22023 26514
+ 22052 26515
+ 22058 22208
+ 22057 26517
+ 22199 26518
+ 22052 26519
+ 22050 26520
+ 22049 26521
+ 22197 26522
+ 22045 26523
+ 22043 26524
+ 22040 26525
+ 22201 26526
= 26527 1
+ 22052 26514
+ 22023 26529
+ 22201 26525
+ 22040 26531
= 26532 22280
= 26531 1
+ 22052 26513
+ 22026 26535
+ 22201 26524
+ 22043 26537
= 26538 22331
= 26537 1
+ 22052 26512
+ 22030 26541
+ 22201 26523
+ 22045 26543
= 26544 22462
= 26543 1
+ 22052 26511
+ 22033 26547
+ 22201 26522
+ 22197 26549
= 26550 22661
= 26549 1
+ 22052 26510
+ 22034 26553
+ 22201 26521
+ 22049 26555
= 26556 22663
= 26555 1
+ 22052 26509
+ 22039 26559
+ 22201 26520
+ 22050 26561
= 26562 23078
= 26561 1
+ 22052 26508
+ 22043 26565
+ 22201 26519
+ 22052 26567
= 26568 23448
= 26567 1
+ 22052 26507
+ 22044 26571
+ 22201 26518
+ 22199 26573
= 26574 23450
= 26573 1
+ 22052 26506
+ 22046 26577
+ 22201 26517
+ 22057 26579
= 26580 23670
+ 22201 24133
+ 22058 24394
= 26582 26583
* 214 2280
+ 26585 8
+ 26585 1
+ 5 26587
= 26586 26588
all 26589
spec 34 22052 2872
spec 26590 22049 26591
spec 26584 22139 26592
refl 26578
law 26594
subst 26581 26577 26331 26593 26595
+ 22201 23670
+ 22057 24394
= 26597 26598
spec 26590 22046 26591
spec 26599 26506 26600
subst 26576 26578 26332 26596 26601
refl 26572
law 26603
subst 26575 26571 26332 26602 26604
+ 22201 23450
+ 22199 24394
= 26606 26607
spec 26590 22044 26591
spec 26608 26507 26609
subst 26570 26572 26333 26605 26610
refl 26566
law 26612
subst 26569 26565 26333 26611 26613
+ 22201 23448
+ 22052 24394
= 26615 26616
spec 26590 22043 26591
spec 26617 26508 26618
subst 26564 26566 26334 26614 26619
refl 26560
law 26621
subst 26563 26559 26334 26620 26622
+ 22201 23078
+ 22050 24394
= 26624 26625
spec 26590 22039 26591
spec 26626 26509 26627
subst 26558 26560 26335 26623 26628
refl 26554
law 26630
subst 26557 26553 26335 26629 26631
+ 22201 22663
+ 22049 24394
= 26633 26634
spec 26590 22034 26591
spec 26635 26510 26636
subst 26552 26554 26336 26632 26637
refl 26548
law 26639
subst 26551 26547 26336 26638 26640
+ 22201 22661
+ 22197 24394
= 26642 26643
spec 26590 22033 26591
spec 26644 26511 26645
subst 26546 26548 26337 26641 26646
refl 26542
law 26648
subst 26545 26541 26337 26647 26649
+ 22201 22462
+ 22045 24394
= 26651 26652
spec 26590 22030 26591
spec 26653 26512 26654
subst 26540 26542 26338 26650 26655
refl 26536
law 26657
subst 26539 26535 26338 26656 26658
+ 22201 22331
+ 22043 24394
= 26660 26661
spec 26590 22026 26591
spec 26662 26513 26663
subst 26534 26536 26339 26659 26664
refl 26530
law 26666
subst 26533 26529 26339 26665 26667
+ 22201 22280
+ 22040 24394
= 26669 26670
spec 26590 22023 26591
spec 26671 26514 26672
subst 26528 26530 26340 26668 26673
+ 22137 26058
+ 22052 26675
+ 22206 26076
+ 22201 26677
= 26678 24394
= 26677 1
+ 22056 22061
+ 22055 26681
+ 22049 26682
+ 22046 26683
+ 22044 26684
+ 22043 26685
+ 22039 26686
+ 22034 26687
+ 22033 26688
+ 22030 26689
+ 22026 26690
+ 22023 26691
+ 22058 26692
+ 22203 22205
+ 22202 26694
+ 22058 26695
+ 22057 26696
+ 22199 26697
+ 22052 26698
+ 22050 26699
+ 22049 26700
+ 22197 26701
+ 22045 26702
+ 22043 26703
+ 22040 26704
+ 22204 26705
= 26706 1
+ 22058 26691
+ 22023 26708
+ 22204 26704
+ 22040 26710
= 26711 22280
= 26710 1
+ 22058 26690
+ 22026 26714
+ 22204 26703
+ 22043 26716
= 26717 22331
= 26716 1
+ 22058 26689
+ 22030 26720
+ 22204 26702
+ 22045 26722
= 26723 22462
= 26722 1
+ 22058 26688
+ 22033 26726
+ 22204 26701
+ 22197 26728
= 26729 22661
= 26728 1
+ 22058 26687
+ 22034 26732
+ 22204 26700
+ 22049 26734
= 26735 22663
= 26734 1
+ 22058 26686
+ 22039 26738
+ 22204 26699
+ 22050 26740
= 26741 23078
= 26740 1
+ 22058 26685
+ 22043 26744
+ 22204 26698
+ 22052 26746
= 26747 23448
= 26746 1
+ 22058 26684
+ 22044 26750
+ 22204 26697
+ 22199 26752
= 26753 23450
= 26752 1
+ 22058 26683
+ 22046 26756
+ 22204 26696
+ 22057 26758
= 26759 23670
= 26758 1
+ 22058 26682
+ 22049 26762
+ 22204 26695
+ 22058 26764
= 26765 24133
= 26764 1
+ 22058 26681
+ 22055 26768
+ 22204 26694
+ 22202 26770
= 26771 24966
+ 22204 24968
+ 22203 25289
= 26773 26774
* 210 2288
+ 26776 8
+ 26776 1
+ 5 26778
= 26777 26779
all 26780
spec 34 22058 2872
spec 26781 22056 26782
spec 26775 22061 26783
refl 26769
law 26785
subst 26772 26768 22138 26784 26786
+ 22204 24966
+ 22202 25289
= 26788 26789
spec 26781 22055 26782
spec 26790 26681 26791
subst 26767 26769 22139 26787 26792
refl 26763
law 26794
subst 26766 26762 22139 26793 26795
+ 22204 24133
+ 22058 25289
= 26797 26798
spec 26781 22049 26782
spec 26799 26682 26800
subst 26761 26763 26506 26796 26801
refl 26757
law 26803
subst 26760 26756 26506 26802 26804
+ 22204 23670
+ 22057 25289
= 26806 26807
spec 26781 22046 26782
spec 26808 26683 26809
subst 26755 26757 26507 26805 26810
refl 26751
law 26812
subst 26754 26750 26507 26811 26813
+ 22204 23450
+ 22199 25289
= 26815 26816
spec 26781 22044 26782
spec 26817 26684 26818
subst 26749 26751 26508 26814 26819
refl 26745
law 26821
subst 26748 26744 26508 26820 26822
+ 22204 23448
+ 22052 25289
= 26824 26825
spec 26781 22043 26782
spec 26826 26685 26827
subst 26743 26745 26509 26823 26828
refl 26739
law 26830
subst 26742 26738 26509 26829 26831
+ 22204 23078
+ 22050 25289
= 26833 26834
spec 26781 22039 26782
spec 26835 26686 26836
subst 26737 26739 26510 26832 26837
refl 26733
law 26839
subst 26736 26732 26510 26838 26840
+ 22204 22663
+ 22049 25289
= 26842 26843
spec 26781 22034 26782
spec 26844 26687 26845
subst 26731 26733 26511 26841 26846
refl 26727
law 26848
subst 26730 26726 26511 26847 26849
+ 22204 22661
+ 22197 25289
= 26851 26852
spec 26781 22033 26782
spec 26853 26688 26854
subst 26725 26727 26512 26850 26855
refl 26721
law 26857
subst 26724 26720 26512 26856 26858
+ 22204 22462
+ 22045 25289
= 26860 26861
spec 26781 22030 26782
spec 26862 26689 26863
subst 26719 26721 26513 26859 26864
refl 26715
law 26866
subst 26718 26714 26513 26865 26867
+ 22204 22331
+ 22043 25289
= 26869 26870
spec 26781 22026 26782
spec 26871 26690 26872
subst 26713 26715 26514 26868 26873
refl 26709
law 26875
subst 26712 26708 26514 26874 26876
+ 22204 22280
+ 22040 25289
= 26878 26879
spec 26781 22023 26782
spec 26880 26691 26881
subst 26707 26709 26515 26877 26882
+ 22061 26058
+ 22058 26884
+ 22205 26076
+ 22204 26886
= 26887 25289
= 26886 1
+ 22061 26057
+ 22023 26890
+ 22205 26075
+ 22040 26892
= 26893 22280
= 26892 1
+ 22061 26056
+ 22026 26896
+ 22205 26074
+ 22043 26898
= 26899 22331
= 26898 1
+ 22061 26055
+ 22030 26902
+ 22205 26073
+ 22045 26904
= 26905 22462
= 26904 1
+ 22061 26054
+ 22033 26908
+ 22205 26072
+ 22197 26910
= 26911 22661
= 26910 1
+ 22061 26053
+ 22034 26914
+ 22205 26071
+ 22049 26916
= 26917 22663
= 26916 1
+ 22061 26052
+ 22039 26920
+ 22205 26070
+ 22050 26922
= 26923 23078
= 26922 1
+ 22061 26051
+ 22043 26926
+ 22205 26069
+ 22052 26928
= 26929 23448
= 26928 1
+ 22061 26050
+ 22044 26932
+ 22205 26068
+ 22199 26934
= 26935 23450
= 26934 1
+ 22061 26049
+ 22046 26938
+ 22205 26067
+ 22057 26940
= 26941 23670
= 26940 1
+ 22061 26048
+ 22049 26944
+ 22205 26066
+ 22058 26946
= 26947 24133
= 26946 1
+ 22061 22056
+ 22055 26950
+ 22205 22203
+ 22202 26952
= 26953 24966
+ 1 22205
= 24139 26955
spec 15 22061 2872
spec 26956 22056 26957
refl 26951
law 26959
subst 26954 26950 26681 26958 26960
+ 22205 24966
+ 22202 24139
= 26962 26963
* 210 2287
+ 26965 8
+ 26965 1
+ 5 26967
= 26966 26968
all 26969
spec 34 22061 2872
spec 26970 22055 26971
spec 26964 22056 26972
subst 26949 26951 26682 26961 26973
refl 26945
law 26975
subst 26948 26944 26682 26974 26976
+ 22205 24133
+ 22058 24139
= 26978 26979
spec 26970 22049 26971
spec 26980 26048 26981
subst 26943 26945 26683 26977 26982
refl 26939
law 26984
subst 26942 26938 26683 26983 26985
+ 22205 23670
+ 22057 24139
= 26987 26988
spec 26970 22046 26971
spec 26989 26049 26990
subst 26937 26939 26684 26986 26991
refl 26933
law 26993
subst 26936 26932 26684 26992 26994
+ 22205 23450
+ 22199 24139
= 26996 26997
spec 26970 22044 26971
spec 26998 26050 26999
subst 26931 26933 26685 26995 27000
refl 26927
law 27002
subst 26930 26926 26685 27001 27003
+ 22205 23448
+ 22052 24139
= 27005 27006
spec 26970 22043 26971
spec 27007 26051 27008
subst 26925 26927 26686 27004 27009
refl 26921
law 27011
subst 26924 26920 26686 27010 27012
+ 22205 23078
+ 22050 24139
= 27014 27015
spec 26970 22039 26971
spec 27016 26052 27017
subst 26919 26921 26687 27013 27018
refl 26915
law 27020
subst 26918 26914 26687 27019 27021
+ 22205 22663
+ 22049 24139
= 27023 27024
spec 26970 22034 26971
spec 27025 26053 27026
subst 26913 26915 26688 27022 27027
refl 26909
law 27029
subst 26912 26908 26688 27028 27030
+ 22205 22661
+ 22197 24139
= 27032 27033
spec 26970 22033 26971
spec 27034 26054 27035
subst 26907 26909 26689 27031 27036
refl 26903
law 27038
subst 26906 26902 26689 27037 27039
+ 22205 22462
+ 22045 24139
= 27041 27042
spec 26970 22030 26971
spec 27043 26055 27044
subst 26901 26903 26690 27040 27045
refl 26897
law 27047
subst 26900 26896 26690 27046 27048
+ 22205 22331
+ 22043 24139
= 27050 27051
spec 26970 22026 26971
spec 27052 26056 27053
subst 26895 26897 26691 27049 27054
refl 26891
law 27056
subst 26894 26890 26691 27055 27057
+ 22205 22280
+ 22040 24139
= 27059 27060
spec 26970 22023 26971
spec 27061 26057 27062
subst 26889 26891 26692 27058 27063
refl 26885
law 27065
subst 26888 26884 26692 27064 27066
+ 22206 1
+ 22204 24139
= 27068 27069
+ 26776 5
+ 27071 1
= 27072 26777
all 27073
spec 23 22058 2872
spec 27074 22061 27075
spec 27070 26058 27076
subst 26680 26885 26693 27067 27077
subst 26680 26693 26515 26883 27078
refl 26676
law 27080
subst 26679 26675 26515 27079 27081
+ 26060 1
+ 22201 27068
= 27083 27084
+ 26585 5
+ 27086 1
= 27087 26586
all 27088
spec 23 22052 2872
spec 27089 22137 27090
spec 27085 26058 27091
subst 26505 26676 26516 27082 27092
subst 26505 26516 26340 26674 27093
refl 26501
law 27095
subst 26504 26500 26340 27094 27096
+ 26061 1
+ 22200 27083
= 27098 27099
+ 26410 5
+ 27101 1
= 27102 26411
all 27103
spec 23 22051 2872
spec 27104 26042 27105
spec 27100 26058 27106
subst 26330 26501 26341 27097 27107
subst 26330 26341 26231 26499 27108
refl 26326
law 27110
subst 26329 26325 26231 27109 27111
+ 26062 1
+ 22051 27098
= 27113 27114
+ 22200 5
+ 27116 1
= 27117 26273
all 27118
spec 23 22040 2872
spec 27119 26043 27120
spec 27115 26058 27121
subst 26225 26326 26232 27112 27122
subst 26225 26232 26140 26324 27123
refl 26221
law 27125
subst 26224 26220 26140 27124 27126
+ 26063 1
+ 22198 27113
= 27128 27129
+ 26175 5
+ 27131 1
= 27132 26176
all 27133
spec 23 22037 2872
spec 27134 26044 27135
spec 27130 26058 27136
subst 26135 26221 26141 27127 27137
subst 26135 26141 26098 26219 27138
refl 26131
law 27140
subst 26134 26130 26098 27139 27141
+ 26064 1
+ 22196 27128
= 27143 27144
+ 26112 5
+ 27146 1
= 27147 26113
all 27148
spec 23 22029 2872
spec 27149 26045 27150
spec 27145 26058 27151
subst 26096 26131 26099 27142 27152
subst 26096 26099 26079 26129 27153
refl 26092
law 27155
subst 26095 26091 26079 27154 27156
+ 26065 1
+ 22041 27143
= 27158 27159
+ 22166 5
+ 27161 1
= 27162 26084
all 27163
spec 23 22024 2872
spec 27164 26046 27165
spec 27160 26058 27166
subst 26078 26092 26080 27157 27167
subst 26078 26080 22155 26090 27168
+ 26047 1073
+ 26065 22113
= 27171 27158
= 22113 1
+ 22046 22056
+ 22044 27174
+ 22034 27175
+ 22030 27176
+ 22026 27177
+ 22049 22055
+ 22043 27179
+ 22039 27180
+ 22033 27181
+ 22023 27182
+ 27178 27183
+ 22057 22203
+ 22199 27185
+ 22049 27186
+ 22045 27187
+ 22043 27188
+ 22058 22202
+ 22052 27190
+ 22050 27191
+ 22197 27192
+ 22040 27193
+ 27189 27194
= 27195 1
+ 22023 26056
+ 22026 27197
+ 22043 22280
+ 22040 22331
= 27199 27200
+ 22052 8
+ 5 23448
= 27202 27203
all 27204
spec 34 22026 2872
spec 27205 22023 27206
spec 27201 26056 27207
+ 27177 27183
+ 22026 27209
+ 27188 27194
+ 22043 27211
= 27212 22331
= 27211 1
+ 22023 26055
+ 22030 27215
+ 22045 22280
+ 22040 22462
= 27217 27218
+ 22168 8
+ 5 23452
= 27220 27221
all 27222
spec 34 22030 2872
spec 27223 22023 27224
spec 27219 26055 27225
+ 27176 27183
+ 22030 27227
+ 27187 27194
+ 22045 27229
= 27230 22462
= 27229 1
+ 22033 26053
+ 22023 27233
+ 22034 27234
+ 22197 26071
+ 22040 27236
+ 22049 27237
= 27238 1
+ 22034 27233
+ 22023 27240
+ 22049 27236
+ 22040 27242
= 27243 22280
+ 22049 22661
+ 22197 22663
= 27245 27246
+ 22058 8
+ 5 24133
= 27248 27249
all 27250
spec 34 22034 2872
spec 27251 22033 27252
spec 27247 26053 27253
refl 27241
law 27255
subst 27244 27240 26055 27254 27256
+ 22049 22280
+ 22040 22663
= 27258 27259
spec 27251 22023 27252
spec 27260 27233 27261
subst 27239 27241 27215 27257 27262
+ 27175 27183
+ 22034 27264
+ 27186 27194
+ 22049 27266
= 27267 22663
= 27266 1
+ 22043 26050
+ 22039 27270
+ 22033 27271
+ 22023 27272
+ 22044 27273
+ 22052 26068
+ 22050 27275
+ 22197 27276
+ 22040 27277
+ 22199 27278
= 27279 1
+ 22044 27272
+ 22023 27281
+ 22199 27277
+ 22040 27283
= 27284 22280
= 27283 1
+ 22044 27271
+ 22033 27287
+ 22199 27276
+ 22197 27289
= 27290 22661
= 27289 1
+ 22044 27270
+ 22039 27293
+ 22199 27275
+ 22050 27295
= 27296 23078
+ 22199 23448
+ 22052 23450
= 27298 27299
* 94 22558
+ 27301 8
+ 27301 1
+ 5 27303
= 27302 27304
all 27305
spec 34 22044 2872
spec 27306 22043 27307
spec 27300 26050 27308
refl 27294
law 27310
subst 27297 27293 26052 27309 27311
+ 22199 23078
+ 22050 23450
= 27313 27314
spec 27306 22039 27307
spec 27315 27270 27316
subst 27292 27294 26053 27312 27317
refl 27288
law 27319
subst 27291 27287 26053 27318 27320
+ 22199 22661
+ 22197 23450
= 27322 27323
spec 27306 22033 27307
spec 27324 27271 27325
subst 27286 27288 27233 27321 27326
refl 27282
law 27328
subst 27285 27281 27233 27327 27329
+ 22199 22280
+ 22040 23450
= 27331 27332
spec 27306 22023 27307
spec 27333 27272 27334
subst 27280 27282 27234 27330 27335
+ 27174 27183
+ 22044 27337
+ 27185 27194
+ 22199 27339
= 27340 23450
= 27339 1
+ 22043 26049
+ 22039 27343
+ 22033 27344
+ 22023 27345
+ 22046 27346
+ 22052 26067
+ 22050 27348
+ 22197 27349
+ 22040 27350
+ 22057 27351
= 27352 1
+ 22046 27345
+ 22023 27354
+ 22057 27350
+ 22040 27356
= 27357 22280
= 27356 1
+ 22046 27344
+ 22033 27360
+ 22057 27349
+ 22197 27362
= 27363 22661
= 27362 1
+ 22046 27343
+ 22039 27366
+ 22057 27348
+ 22050 27368
= 27369 23078
+ 22057 23448
+ 22052 23670
= 27371 27372
+ 22173 8
+ 5 24970
= 27374 27375
all 27376
spec 34 22046 2872
spec 27377 22043 27378
spec 27373 26049 27379
refl 27367
law 27381
subst 27370 27366 27270 27380 27382
+ 22057 23078
+ 22050 23670
= 27384 27385
spec 27377 22039 27378
spec 27386 27343 27387
subst 27365 27367 27271 27383 27388
refl 27361
law 27390
subst 27364 27360 27271 27389 27391
+ 22057 22661
+ 22197 23670
= 27393 27394
spec 27377 22033 27378
spec 27395 27344 27396
subst 27359 27361 27272 27392 27397
refl 27355
law 27399
subst 27358 27354 27272 27398 27400
+ 22057 22280
+ 22040 23670
= 27402 27403
spec 27377 22023 27378
spec 27404 27345 27405
subst 27353 27355 27273 27401 27406
+ 22056 27183
+ 22046 27408
+ 22203 27194
+ 22057 27410
= 27411 23670
= 27410 1
+ 22056 27182
+ 22023 27414
+ 22203 27193
+ 22040 27416
= 27417 22280
= 27416 1
+ 22056 27181
+ 22033 27420
+ 22203 27192
+ 22197 27422
= 27423 22661
= 27422 1
+ 22056 27180
+ 22039 27426
+ 22203 27191
+ 22050 27428
= 27429 23078
= 27428 1
+ 22056 27179
+ 22043 27432
+ 22203 27190
+ 22052 27434
= 27435 23448
= 27434 1
+ 22056 22055
+ 22049 27438
+ 22203 22202
+ 22058 27440
= 27441 24133
+ 1 22203
= 24968 27443
spec 15 22056 2872
spec 27444 22055 27445
refl 27439
law 27447
subst 27442 27438 26048 27446 27448
+ 22203 24133
+ 22058 24968
= 27450 27451
* 210 1658
+ 27453 8
+ 27453 1
+ 5 27455
= 27454 27456
all 27457
spec 34 22056 2872
spec 27458 22049 27459
spec 27452 22055 27460
subst 27437 27439 26049 27449 27461
refl 27433
law 27463
subst 27436 27432 26049 27462 27464
+ 22203 23448
+ 22052 24968
= 27466 27467
spec 27458 22043 27459
spec 27468 27179 27469
subst 27431 27433 27343 27465 27470
refl 27427
law 27472
subst 27430 27426 27343 27471 27473
+ 22203 23078
+ 22050 24968
= 27475 27476
spec 27458 22039 27459
spec 27477 27180 27478
subst 27425 27427 27344 27474 27479
refl 27421
law 27481
subst 27424 27420 27344 27480 27482
+ 22203 22661
+ 22197 24968
= 27484 27485
spec 27458 22033 27459
spec 27486 27181 27487
subst 27419 27421 27345 27483 27488
refl 27415
law 27490
subst 27418 27414 27345 27489 27491
+ 22203 22280
+ 22040 24968
= 27493 27494
spec 27458 22023 27459
spec 27495 27182 27496
subst 27413 27415 27346 27492 27497
refl 27409
law 27499
subst 27412 27408 27346 27498 27500
+ 27185 1
+ 22057 24968
= 27502 27503
+ 22173 5
+ 27505 1
= 27506 27374
all 27507
spec 23 22046 2872
spec 27508 22056 27509
spec 27504 27183 27510
subst 27342 27409 27347 27501 27511
subst 27342 27347 27273 27407 27512
refl 27338
law 27514
subst 27341 27337 27273 27513 27515
+ 27186 1
+ 22199 27502
= 27517 27518
+ 27301 5
+ 27520 1
= 27521 27302
all 27522
spec 23 22044 2872
spec 27523 27174 27524
spec 27519 27183 27525
subst 27269 27338 27274 27516 27526
subst 27269 27274 27234 27336 27527
refl 27265
law 27529
subst 27268 27264 27234 27528 27530
+ 27187 1
+ 22049 27517
= 27532 27533
+ 22058 5
+ 27535 1
= 27536 27248
all 27537
spec 23 22034 2872
spec 27538 27175 27539
spec 27534 27183 27540
subst 27232 27265 27235 27531 27541
subst 27232 27235 27215 27263 27542
refl 27228
law 27544
subst 27231 27227 27215 27543 27545
+ 27188 1
+ 22045 27532
= 27547 27548
+ 22168 5
+ 27550 1
= 27551 27220
all 27552
spec 23 22030 2872
spec 27553 27176 27554
spec 27549 27183 27555
subst 27214 27228 27216 27546 27556
subst 27214 27216 27197 27226 27557
refl 27210
law 27559
subst 27213 27209 27197 27558 27560
+ 27189 1
+ 22043 27547
= 27562 27563
+ 22052 5
+ 27565 1
= 27566 27202
all 27567
spec 23 22026 2872
spec 27568 27177 27569
spec 27564 27183 27570
subst 27196 27210 27198 27561 27571
subst 27196 27198 26058 27208 27572
+ 27178 1072
+ 27189 22112
= 27575 27562
= 22112 1
* 194 19104
* 197 19114
= 27579 1
* 194 1216
* 194 19103
+ 27581 27582
* 197 1215
* 197 19113
+ 27584 27585
= 27586 1
+ 22023 27582
+ 22040 27585
= 27589 22280
= 27585 1
* 194 1232
* 194 19102
+ 27592 27593
* 197 1562
* 197 19112
+ 27595 27596
= 27597 1
+ 22033 27593
+ 22197 27596
= 27600 22661
= 27596 1
* 194 1215
* 194 19101
+ 27603 27604
* 197 1221
* 197 19111
+ 27606 27607
= 27608 1
+ 22039 27604
+ 22050 27607
= 27611 23078
= 27607 1
* 194 1233
* 194 1231
+ 27614 27615
* 197 1212
* 197 19071
+ 27617 27618
= 27619 1
+ 22043 27615
+ 22052 27618
= 27622 23448
= 27618 1
* 194 1229
* 194 1230
+ 27625 27626
* 197 1213
* 197 19070
+ 27628 27629
= 27630 1
+ 22049 27626
+ 22058 27629
= 27633 24133
= 27629 1
* 94 229
* 214 249
= 27637 604
= 707 1596
spec 63 194 2872
spec 27639 214 27640
refl 27636
law 27642
subst 27638 229 1651 27641 27643
* 1592 214
* 1671 1
* 214 707
= 27646 27647
* 603 1
* 210 56
= 27649 27650
all 27651
spec 83 94 2872
spec 27652 194 27653
spec 27648 214 27654
* 284 214
* 233 210
= 27657 1223
spec 27639 94 27640
refl 27656
law 27660
subst 27658 284 1592 27659 27661
= 1 27657
* 233 1
* 197 604
= 27664 27665
* 706 1
* 193 56
= 27667 27668
all 27669
spec 83 194 2872
spec 27670 94 27671
spec 27666 214 27672
subst 27663 27656 27626 27673 27661
subst 27635 27656 27645 27662 27674
subst 27635 27645 27636 27655 27675
subst 27635 27636 22055 27644 27676
refl 27632
law 27678
subst 27634 27626 22055 27677 27679
+ 1 27629
= 27630 27681
= 27628 1
* 17 245
* 94 226
= 27685 874
spec 27639 210 27640
refl 27684
law 27688
subst 27686 245 1660 27687 27689
* 1610 210
* 1575 1
* 94 707
= 27692 27693
* 598 1
* 214 56
= 27695 27696
all 27697
spec 83 17 2872
spec 27698 194 27699
spec 27694 210 27700
* 299 210
* 683 213
= 27703 1242
spec 27639 17 27640
refl 27702
law 27706
subst 27704 299 1610 27705 27707
= 1 27703
* 683 1
* 197 874
= 27710 27711
spec 27670 17 27671
spec 27712 210 27713
subst 27709 27702 27625 27714 27707
subst 27683 27702 27691 27708 27715
subst 27683 27691 27684 27701 27716
subst 27683 27684 22049 27690 27717
refl 27627
law 27719
subst 27682 27625 22049 27718 27720
subst 27631 27632 27179 27680 27721
* 197 18868
+ 27628 707
= 27723 27724
* 193 8
+ 706 701
= 27726 27727
all 27728
spec 71 194 2872
spec 27729 1229 27730
spec 27725 1230 27731
subst 27624 27627 27179 27722 27732
refl 27621
law 27734
subst 27623 27615 27179 27733 27735
+ 1 27618
= 27619 27737
= 27617 1
* 5 253
* 17 242
= 27741 67
spec 27639 213 27640
refl 27740
law 27744
subst 27742 253 1677 27743 27745
* 1577 213
* 1559 1
* 17 707
= 27748 27749
* 867 1
* 94 56
= 27751 27752
all 27753
spec 83 5 2872
spec 27754 194 27755
spec 27750 213 27756
* 686 213
* 692 209
= 27759 1232
spec 27639 5 27640
refl 27758
law 27762
subst 27760 686 1577 27761 27763
= 1 27759
* 692 1
* 197 67
= 27766 27767
spec 27670 5 27671
spec 27768 213 27769
subst 27765 27758 27614 27770 27763
subst 27739 27758 27747 27764 27771
subst 27739 27747 27740 27757 27772
subst 27739 27740 22043 27746 27773
refl 27616
law 27775
subst 27738 27614 22043 27774 27776
subst 27620 27621 27180 27736 27777
* 197 18849
+ 27617 707
= 27779 27780
spec 27729 1233 27730
spec 27781 1231 27782
subst 27613 27616 27180 27778 27783
refl 27610
law 27785
subst 27612 27604 27180 27784 27786
+ 1 27607
= 27608 27788
= 27606 1
* 5 245
* 17 226
= 27792 67
refl 27791
law 27794
subst 27793 245 1660 27687 27795
* 1577 210
spec 27750 210 27756
* 686 210
* 692 213
= 27800 1242
refl 27799
law 27802
subst 27801 686 1577 27761 27803
= 1 27800
spec 27768 210 27769
subst 27805 27799 27603 27806 27803
subst 27790 27799 27797 27804 27807
subst 27790 27797 27791 27798 27808
subst 27790 27791 22039 27796 27809
refl 27605
law 27811
subst 27789 27603 22039 27810 27812
subst 27609 27610 27181 27787 27813
* 197 18449
+ 27606 707
= 27815 27816
spec 27729 1215 27730
spec 27817 19101 27818
subst 27602 27605 27181 27814 27819
refl 27599
law 27821
subst 27601 27593 27181 27820 27822
+ 1 27596
= 27597 27824
= 27595 1
* 1 235
* 5 21230
= 27828 56
spec 27639 209 27640
refl 27827
law 27831
subst 27829 235 1667 27830 27832
* 1561 209
* 1614 1
* 5 707
= 27835 27836
spec 83 1 2872
spec 82 194 27838
spec 27837 209 27839
* 695 209
* 700 198
= 27842 1578
spec 27639 1 27640
refl 27841
law 27845
subst 27843 695 1561 27844 27846
= 1 27842
* 700 1
* 197 56
= 27849 27850
spec 27670 1 27671
spec 27851 209 27852
subst 27848 27841 27592 27853 27846
subst 27826 27841 27834 27847 27854
subst 27826 27834 27827 27840 27855
subst 27826 27827 22033 27833 27856
refl 27594
law 27858
subst 27825 27592 22033 27857 27859
subst 27598 27599 27182 27823 27860
* 197 19149
+ 27595 707
= 27862 27863
spec 27729 1232 27730
spec 27864 19102 27865
subst 27591 27594 27182 27861 27866
refl 27588
law 27868
subst 27590 27582 27182 27867 27869
+ 1 27585
= 27586 27871
= 27584 1
* 1 229
* 5 249
= 27875 56
refl 27874
law 27877
subst 27876 229 1651 27641 27878
* 1561 214
spec 27837 214 27839
* 695 214
* 700 210
= 27883 1223
refl 27882
law 27885
subst 27884 695 1561 27844 27886
= 1 27883
spec 27851 214 27852
subst 27888 27882 27581 27889 27886
subst 27873 27882 27880 27887 27890
subst 27873 27880 27874 27881 27891
subst 27873 27874 22023 27879 27892
refl 27583
law 27894
subst 27872 27581 22023 27893 27895
subst 27587 27588 27183 27870 27896
* 197 18428
+ 27584 707
= 27898 27899
spec 27729 1216 27730
spec 27900 19103 27901
subst 27580 27583 27183 27897 27902
= 22112 707
refl 1072
law 27905
subst 27904 625 19104 19949 27906
subst 27577 27578 27183 27903 27907
refl 27574
law 27909
subst 27576 1072 27183 27908 27910
+ 1 22112
= 22113 27912
= 22111 1
* 198 19109
* 194 19119
= 27916 1
* 198 1223
* 198 19108
+ 27918 27919
* 194 19118
+ 27614 27921
= 27922 1
+ 22026 27919
+ 22043 27921
= 27925 22331
= 27921 1
* 198 1242
* 198 19107
+ 27928 27929
* 194 1241
* 194 19117
+ 27931 27932
= 27933 1
+ 22030 27929
+ 22045 27932
= 27936 22462
= 27932 1
* 198 1224
* 198 19106
+ 27939 27940
* 194 19116
+ 27625 27942
= 27943 1
+ 22034 27940
+ 22049 27942
= 27946 22663
= 27942 1
* 198 1241
* 198 19105
+ 27949 27950
* 194 1593
* 194 19115
+ 27952 27953
= 27954 1
+ 22044 27950
+ 22199 27953
= 27957 23450
= 27953 1
* 198 1239
* 198 1238
+ 27960 27961
* 194 1238
* 194 19093
+ 27963 27964
= 27965 1
+ 22046 27961
+ 22057 27964
= 27968 23670
= 27964 1
* 94 228
* 214 253
= 27972 604
= 695 1561
spec 63 198 2872
spec 27974 210 27975
refl 27971
law 27977
subst 27973 228 1652 27976 27978
* 1611 210
* 1651 1
* 214 695
= 27981 27982
spec 27652 198 27653
spec 27983 210 27984
* 298 210
* 229 213
= 27987 1242
spec 27974 94 27975
refl 27986
law 27990
subst 27988 298 1611 27989 27991
= 1 27987
* 229 1
* 194 604
= 27994 27995
all 27851
spec 83 198 2872
spec 27997 94 27998
spec 27996 210 27999
subst 27993 27986 27961 28000 27991
subst 27970 27986 27980 27992 28001
subst 27970 27980 27971 27985 28002
subst 27970 27971 22056 27979 28003
refl 27967
law 28005
subst 27969 27961 22056 28004 28006
+ 1 27964
= 27965 28008
= 27963 1
* 17 246
* 94 245
= 28012 874
spec 27974 214 27975
refl 28011
law 28015
subst 28013 246 1661 28014 28016
* 1593 214
* 1592 1
* 94 695
= 28019 28020
spec 27698 198 27699
spec 28021 214 28022
* 285 214
* 284 210
= 28025 1223
spec 27974 17 27975
refl 28024
law 28028
subst 28026 285 1593 28027 28029
= 1 28025
* 284 1
* 194 874
= 28032 28033
spec 27997 17 27998
spec 28034 214 28035
subst 28031 28024 27960 28036 28029
subst 28010 28024 28018 28030 28037
subst 28010 28018 28011 28023 28038
subst 28010 28011 22046 28017 28039
refl 27962
law 28041
subst 28009 27960 22046 28040 28042
subst 27966 27967 27174 28007 28043
* 194 19307
+ 27963 695
= 28045 28046
* 197 8
+ 700 707
= 28048 28049
all 28050
spec 71 198 2872
spec 28051 1239 28052
spec 28047 1238 28053
subst 27959 27962 27174 28044 28054
refl 27956
law 28056
subst 27958 27950 27174 28055 28057
+ 1 27953
= 27954 28059
= 27952 1
* 5 252
* 17 22003
= 28063 67
spec 27974 209 27975
refl 28062
law 28066
subst 28064 252 1678 28065 28067
* 1562 209
* 1610 1
* 17 695
= 28070 28071
spec 27754 198 27755
spec 28072 209 28073
* 694 209
* 299 198
= 28076 1578
spec 27974 5 27975
refl 28075
law 28079
subst 28077 694 1562 28078 28080
= 1 28076
* 299 1
* 194 67
= 28083 28084
spec 27997 5 27998
spec 28085 209 28086
subst 28082 28075 27949 28087 28080
subst 28061 28075 28069 28081 28088
subst 28061 28069 28062 28074 28089
subst 28061 28062 22044 28068 28090
refl 27951
law 28092
subst 28060 27949 22044 28091 28093
subst 27955 27956 27175 28058 28094
* 194 19305
+ 27952 695
= 28096 28097
spec 28051 1241 28052
spec 28098 19105 28099
subst 27948 27951 27175 28095 28100
refl 27945
law 28102
subst 27947 27940 27175 28101 28103
+ 1 27942
= 27943 28105
= 27625 1
* 5 246
= 27684 67
refl 28108
law 28110
subst 28109 246 1661 28014 28111
* 1562 214
spec 28072 214 28073
* 694 214
= 27702 1223
refl 28115
law 28117
subst 28116 694 1562 28078 28118
= 1 27702
spec 28085 214 28086
subst 28120 28115 27939 28121 28118
subst 28107 28115 28113 28119 28122
subst 28107 28113 28108 28114 28123
subst 28107 28108 22034 28112 28124
refl 27941
law 28126
subst 28106 27939 22034 28125 28127
subst 27944 27945 27176 28104 28128
* 194 18447
+ 27625 695
= 28130 28131
spec 28051 1224 28052
spec 28132 19106 28133
subst 27938 27941 27176 28129 28134
refl 27935
law 28136
subst 27937 27929 27176 28135 28137
+ 1 27932
= 27933 28139
= 27931 1
* 1 236
* 5 235
= 28143 56
spec 27974 213 27975
refl 28142
law 28146
subst 28144 236 1668 28145 28147
* 1578 213
* 1577 1
* 5 695
= 28150 28151
spec 82 198 27838
spec 28152 213 28153
* 687 213
* 686 209
= 28156 1232
spec 27974 1 27975
refl 28155
law 28159
subst 28157 687 1578 28158 28160
= 1 28156
* 686 1
* 194 56
= 28163 28164
spec 27997 1 27998
spec 28165 213 28166
subst 28162 28155 27928 28167 28160
subst 28141 28155 28149 28161 28168
subst 28141 28149 28142 28154 28169
subst 28141 28142 22030 28148 28170
refl 27930
law 28172
subst 28140 27928 22030 28171 28173
subst 27934 27935 27177 28138 28174
* 194 19147
+ 27931 695
= 28176 28177
spec 28051 1242 28052
spec 28178 19107 28179
subst 27927 27930 27177 28175 28180
refl 27924
law 28182
subst 27926 27919 27177 28181 28183
+ 1 27921
= 27922 28185
= 27614 1
* 1 228
= 27740 56
refl 28188
law 28190
subst 28189 228 1652 27976 28191
* 1578 210
spec 28152 210 28153
* 687 210
= 27758 1242
refl 28195
law 28197
subst 28196 687 1578 28158 28198
= 1 27758
spec 28165 210 28166
subst 28200 28195 27918 28201 28198
subst 28187 28195 28193 28199 28202
subst 28187 28193 28188 28194 28203
subst 28187 28188 22026 28192 28204
refl 27920
law 28206
subst 28186 27918 22026 28205 28207
subst 27923 27924 27178 28184 28208
* 194 18445
+ 27614 695
= 28210 28211
spec 28051 1223 28052
spec 28212 19108 28213
subst 27917 27920 27178 28209 28214
= 22111 695
refl 1071
law 28217
subst 28216 616 19109 20398 28218
subst 27914 27915 27178 28215 28219
refl 1073
law 28221
subst 27913 1071 27178 28220 28222
subst 27173 27574 27184 27911 28223
subst 27173 27184 26058 27573 28224
refl 27170
law 28226
subst 27172 1073 26058 28225 28227
+ 1 22113
= 22114 28229
= 22110 1
+ 22051 22061
+ 22037 28232
+ 22029 28233
+ 22052 22058
+ 22040 28235
+ 22024 28236
+ 28234 28237
+ 22200 22205
+ 22198 28239
+ 22196 28240
+ 22201 22204
+ 22051 28242
+ 22041 28243
+ 28241 28244
= 28245 1
+ 22024 26045
+ 22029 28247
+ 22196 22282
+ 22041 22460
= 28249 28250
spec 26117 22024 26118
spec 28251 26045 28252
+ 28233 28237
+ 22029 28254
+ 28240 28244
+ 22196 28256
= 28257 22460
= 28256 1
+ 22024 26044
+ 22037 28260
+ 22198 22282
+ 22041 22921
= 28262 28263
spec 26180 22024 26181
spec 28264 26044 28265
+ 28232 28237
+ 22037 28267
+ 28239 28244
+ 22198 28269
= 28270 22921
= 28269 1
+ 22040 26042
+ 22024 28273
+ 22051 28274
+ 22051 26060
+ 22041 28276
+ 22200 28277
= 28278 1
+ 22051 28273
+ 22024 28280
+ 22200 28276
+ 22041 28282
= 28283 22282
+ 22200 23080
+ 22051 24392
= 28285 28286
spec 26415 22040 26416
spec 28287 26042 28288
refl 28281
law 28290
subst 28284 28280 26044 28289 28291
+ 22200 22282
+ 22041 24392
= 28293 28294
spec 26415 22024 26416
spec 28295 28273 28296
subst 28279 28281 28260 28292 28297
+ 22061 28237
+ 22051 28299
+ 22205 28244
+ 22200 28301
= 28302 24392
= 28301 1
+ 22061 28236
+ 22024 28305
+ 22205 28243
+ 22041 28307
= 28308 22282
= 28307 1
+ 22061 28235
+ 22040 28311
+ 22205 28242
+ 22051 28313
= 28314 23080
= 28313 1
+ 22061 22058
+ 22052 28317
+ 22205 22204
+ 22201 28319
= 28320 24394
spec 26956 22058 26957
refl 28318
law 28323
subst 28321 28317 22137 28322 28324
+ 22205 24394
+ 22201 24139
= 28326 28327
spec 26970 22052 26971
spec 28328 22058 28329
subst 28316 28318 26042 28325 28330
refl 28312
law 28332
subst 28315 28311 26042 28331 28333
+ 22205 23080
+ 22051 24139
= 28335 28336
spec 26970 22040 26971
spec 28337 28235 28338
subst 28310 28312 28273 28334 28339
refl 28306
law 28341
subst 28309 28305 28273 28340 28342
+ 22205 22282
+ 22041 24139
= 28344 28345
spec 26970 22024 26971
spec 28346 28236 28347
subst 28304 28306 28274 28343 28348
refl 28300
law 28350
subst 28303 28299 28274 28349 28351
+ 28239 1
+ 22200 24139
= 28353 28354
spec 27104 22061 27105
spec 28355 28237 28356
subst 28272 28300 28275 28352 28357
subst 28272 28275 28260 28298 28358
refl 28268
law 28360
subst 28271 28267 28260 28359 28361
+ 28240 1
+ 22198 28353
= 28363 28364
spec 27134 28232 27135
spec 28365 28237 28366
subst 28259 28268 28261 28362 28367
subst 28259 28261 28247 28266 28368
refl 28255
law 28370
subst 28258 28254 28247 28369 28371
+ 28241 1
+ 22196 28363
= 28373 28374
spec 27149 28233 27150
spec 28375 28237 28376
subst 28246 28255 28248 28372 28377
subst 28246 28248 26047 28253 28378
+ 28234 1069
+ 28241 22109
= 28381 28373
= 22109 1
* 197 18412
* 193 18418
= 28385 1
* 197 1216
* 197 18411
+ 28387 28388
* 193 1215
* 193 18417
+ 28390 28391
= 28392 1
+ 22024 28388
+ 22041 28391
= 28395 22282
= 28391 1
* 197 1214
+ 27584 28398
* 193 1221
* 193 18390
+ 28400 28401
= 28402 1
+ 22040 28398
+ 22051 28401
= 28405 23080
= 28401 1
+ 27617 27628
* 193 1611
* 193 18389
+ 28409 28410
= 28411 1
+ 22052 27628
+ 22201 28410
= 28414 24394
= 28410 1
* 214 225
= 28417 604
= 701 1613
spec 63 197 2872
spec 28419 213 28420
refl 27685
law 28422
subst 28418 226 1649 28421 28423
* 1575 213
* 1680 1
* 214 701
= 28426 28427
spec 27652 197 27653
spec 28428 213 28429
* 250 209
= 28431 1232
spec 28419 94 28420
refl 27703
law 28434
subst 28432 683 1575 28433 28435
= 1 28431
* 250 1
* 193 604
= 28438 28439
* 514 1
* 513 56
= 28441 28442
all 28443
spec 83 197 2872
spec 28444 94 28445
spec 28440 213 28446
subst 28437 27703 27628 28447 28435
subst 28416 27703 28425 28436 28448
subst 28416 28425 27685 28430 28449
subst 28416 27685 22058 28424 28450
refl 28413
law 28452
subst 28415 27628 22058 28451 28453
+ 1 28410
= 28411 28455
= 28409 1
* 94 21998
= 28458 874
spec 28419 209 28420
refl 27741
law 28461
subst 28459 242 1658 28460 28462
* 1559 209
* 1558 1
* 94 701
= 28465 28466
spec 27698 197 27699
spec 28467 209 28468
* 691 198
= 28470 1578
spec 28419 17 28420
refl 27759
law 28473
subst 28471 692 1559 28472 28474
= 1 28470
* 691 1
* 193 874
= 28477 28478
spec 28444 17 28445
spec 28479 209 28480
subst 28476 27759 27617 28481 28474
subst 28457 27759 28464 28475 28482
subst 28457 28464 27741 28469 28483
subst 28457 27741 22052 28463 28484
refl 28408
law 28486
subst 28456 27617 22052 28485 28487
subst 28412 28413 28235 28454 28488
* 193 18496
+ 28409 701
= 28490 28491
* 513 8
+ 514 524
= 28493 28494
all 28495
spec 71 197 2872
spec 28496 1212 28497
spec 28492 1213 28498
subst 28407 28408 28235 28489 28499
refl 28404
law 28501
subst 28406 28398 28235 28500 28502
+ 1 28401
= 28402 28504
= 28400 1
* 17 243
= 28507 67
spec 28419 210 28420
refl 27875
law 28510
subst 28508 249 1681 28509 28511
* 1614 210
* 1574 1
* 17 701
= 28514 28515
spec 27754 197 27755
spec 28516 210 28517
* 684 213
= 28519 1242
spec 28419 5 28420
refl 27883
law 28522
subst 28520 700 1614 28521 28523
= 1 28519
* 684 1
* 193 67
= 28526 28527
spec 28444 5 28445
spec 28528 210 28529
subst 28525 27883 27584 28530 28523
subst 28506 27883 28513 28524 28531
subst 28506 28513 27875 28518 28532
subst 28506 27875 22040 28512 28533
refl 28399
law 28535
subst 28505 27584 22040 28534 28536
subst 28403 28404 28236 28503 28537
* 193 18449
+ 28400 701
= 28539 28540
spec 28496 1215 28497
spec 28541 1214 28542
subst 28397 28399 28236 28538 28543
refl 28394
law 28545
subst 28396 28388 28236 28544 28546
+ 1 28391
= 28392 28548
= 28390 1
* 1 233
* 5 232
= 28552 56
spec 28419 214 28420
refl 28551
law 28555
subst 28553 233 1671 28554 28556
* 1596 214
* 1595 1
* 5 701
= 28559 28560
spec 82 197 27838
spec 28561 214 28562
* 707 214
* 706 210
= 28565 1223
spec 28419 1 28420
refl 28564
law 28568
subst 28566 707 1596 28567 28569
= 1 28565
spec 28444 1 28445
spec 27669 214 28572
subst 28571 28564 28387 28573 28569
subst 28550 28564 28558 28570 28574
subst 28550 28558 28551 28563 28575
subst 28550 28551 22024 28557 28576
refl 28389
law 28578
subst 28549 28387 22024 28577 28579
subst 28393 28394 28237 28547 28580
* 193 18428
+ 28390 701
= 28582 28583
spec 28496 1216 28497
spec 28584 18411 28585
subst 28386 28389 28237 28581 28586
= 22109 701
refl 1069
law 28589
subst 28588 606 18412 18833 28590
subst 28383 28384 28237 28587 28591
refl 28380
law 28593
subst 28382 1069 28237 28592 28594
+ 1 22109
= 22110 28596
= 22108 1
* 193 18415
* 513 18421
= 28600 1
* 193 1223
* 193 18414
+ 28602 28603
* 513 1233
* 513 18420
+ 28605 28606
= 28607 1
+ 22029 28603
+ 22196 28606
= 28610 22460
= 28606 1
* 193 1224
* 193 18413
+ 28613 28614
* 513 1229
* 513 18419
+ 28616 28617
= 28618 1
+ 22037 28614
+ 22198 28617
= 28621 22921
= 28617 1
* 193 1220
+ 28400 28624
* 513 1220
* 513 1661
+ 28626 28627
= 28628 1
+ 22051 28624
+ 22200 28627
= 28631 24392
= 28627 1
* 94 225
* 214 2098
= 28635 604
= 524 1441
spec 63 193 2872
spec 28637 209 28638
refl 28634
law 28640
subst 28636 225 1648 28639 28641
* 1558 209
* 1571 1
* 214 524
= 28644 28645
spec 27652 193 27653
spec 28646 209 28647
* 691 209
* 1167 198
= 28650 1578
spec 28637 94 28638
refl 28649
law 28653
subst 28651 691 1558 28652 28654
= 1 28650
* 1167 1
* 513 604
= 28657 28658
* 523 1
* 515 56
= 28660 28661
all 28662
spec 83 193 2872
spec 28663 94 28664
spec 28659 209 28665
subst 28656 28649 28624 28666 28654
subst 28633 28649 28643 28655 28667
subst 28633 28643 28634 28648 28668
subst 28633 28634 22061 28642 28669
refl 28630
law 28671
subst 28632 28624 22061 28670 28672
+ 1 28627
= 28628 28674
= 28626 1
* 94 1184
= 28677 874
spec 28637 213 28638
refl 28507
law 28680
subst 28678 243 1657 28679 28681
* 1574 213
* 1474 1
* 94 524
= 28684 28685
spec 27698 193 27699
spec 28686 213 28687
* 541 209
= 28689 1232
spec 28637 17 28638
refl 28519
law 28692
subst 28690 684 1574 28691 28693
= 1 28689
* 541 1
* 513 874
= 28696 28697
spec 28663 17 28664
spec 28698 213 28699
subst 28695 28519 28400 28700 28693
subst 28676 28519 28683 28694 28701
subst 28676 28683 28507 28688 28702
subst 28676 28507 22051 28682 28703
refl 28625
law 28705
subst 28675 28400 22051 28704 28706
subst 28629 28630 28232 28673 28707
* 513 18453
+ 28626 524
= 28709 28710
* 515 8
+ 523 516
= 28712 28713
all 28714
spec 71 193 2872
spec 28715 1221 28716
spec 28711 1220 28717
subst 28623 28625 28232 28708 28718
refl 28620
law 28720
subst 28622 28614 28232 28719 28721
+ 1 28617
= 28618 28723
= 28616 1
* 5 250
* 17 1158
= 28727 67
spec 28637 214 28638
refl 28726
law 28730
subst 28728 250 1680 28729 28731
* 1595 214
* 1456 1
* 17 524
= 28734 28735
spec 27754 193 27755
spec 28736 214 28737
* 706 214
* 533 210
= 28740 1223
spec 28637 5 28638
refl 28739
law 28743
subst 28741 706 1595 28742 28744
= 1 28740
* 533 1
* 513 67
= 28747 28748
spec 28663 5 28664
spec 28749 214 28750
subst 28746 28739 28613 28751 28744
subst 28725 28739 28733 28745 28752
subst 28725 28733 28726 28738 28753
subst 28725 28726 22037 28732 28754
refl 28615
law 28756
subst 28724 28613 22037 28755 28757
subst 28619 28620 28233 28722 28758
* 513 18447
+ 28616 524
= 28760 28761
spec 28715 1224 28716
spec 28762 18413 28763
subst 28612 28615 28233 28759 28764
refl 28609
law 28766
subst 28611 28603 28233 28765 28767
+ 1 28606
= 28607 28769
= 28605 1
* 1 232
* 5 1176
= 28773 56
spec 28637 210 28638
refl 28772
law 28776
subst 28774 232 1670 28775 28777
* 1613 210
* 1425 1
* 5 524
= 28780 28781
spec 82 193 27838
spec 28782 210 28783
* 701 210
* 514 213
= 28786 1242
spec 28637 1 28638
refl 28785
law 28789
subst 28787 701 1613 28788 28790
= 1 28786
spec 28663 1 28664
spec 28443 210 28793
subst 28792 28785 28602 28794 28790
subst 28771 28785 28779 28791 28795
subst 28771 28779 28772 28784 28796
subst 28771 28772 22029 28778 28797
refl 28604
law 28799
subst 28770 28602 22029 28798 28800
subst 28608 28609 28234 28768 28801
* 513 18445
+ 28605 524
= 28803 28804
spec 28715 1223 28716
spec 28805 18414 28806
subst 28601 28604 28234 28802 28807
= 22108 524
refl 1068
law 28810
subst 28809 601 18415 19058 28811
subst 28598 28599 28234 28808 28812
refl 1070
law 28814
subst 28597 1068 28234 28813 28815
subst 28231 28380 28238 28595 28816
subst 28231 28238 26047 28379 28817
refl 1074
law 28819
subst 28230 1070 26047 28818 28820
subst 26041 27170 26059 28228 28821
subst 26041 26059 22155 27169 28822
refl 26038
law 28824
subst 26040 1074 22155 28823 28825
+ 1 22114
= 22115 28827
= 22107 1
+ 22042 22045
+ 22041 28830
+ 22038 28831
+ 22036 28832
+ 22035 28833
+ 22032 28834
+ 22031 28835
+ 22028 28836
+ 22027 28837
+ 22025 28838
+ 22022 28839
+ 22124 28840
+ 22167 22168
+ 22166 28842
+ 22165 28843
+ 22164 28844
+ 22163 28845
+ 22162 28846
+ 22160 28847
+ 22159 28848
+ 22158 28849
+ 22157 28850
+ 22039 28851
+ 22183 28852
= 28853 1
+ 22045 22123
+ 22042 28855
+ 22041 28856
+ 22038 28857
+ 22036 28858
+ 22035 28859
+ 22032 28860
+ 22031 28861
+ 22028 28862
+ 22027 28863
+ 22025 28864
+ 22022 28865
+ 22047 28866
+ 22168 22182
+ 22167 28868
+ 22166 28869
+ 22165 28870
+ 22164 28871
+ 22163 28872
+ 22162 28873
+ 22160 28874
+ 22159 28875
+ 22158 28876
+ 22157 28877
+ 22039 28878
+ 22169 28879
= 28880 1
+ 22047 28865
+ 22022 28882
+ 22169 28878
+ 22039 28884
= 28885 22231
= 28884 1
+ 22047 28864
+ 22025 28888
+ 22169 28877
+ 22157 28890
= 28891 22284
= 28890 1
+ 22047 28863
+ 22027 28894
+ 22169 28876
+ 22158 28896
= 28897 22333
= 28896 1
+ 22047 28862
+ 22028 28900
+ 22169 28875
+ 22159 28902
= 28903 22389
= 28902 1
+ 22047 28861
+ 22031 28906
+ 22169 28874
+ 22160 28908
= 28909 22464
= 28908 1
+ 22047 28860
+ 22032 28912
+ 22169 28873
+ 22162 28914
= 28915 22555
= 28914 1
+ 22047 28859
+ 22035 28918
+ 22169 28872
+ 22163 28920
= 28921 22665
= 28920 1
+ 22047 28858
+ 22036 28924
+ 22169 28871
+ 22164 28926
= 28927 22789
= 28926 1
+ 22047 28857
+ 22038 28930
+ 22169 28870
+ 22165 28932
= 28933 22923
= 28932 1
+ 22047 28856
+ 22041 28936
+ 22169 28869
+ 22166 28938
= 28939 23082
= 28938 1
+ 22047 28855
+ 22042 28942
+ 22169 28868
+ 22167 28944
= 28945 23258
+ 22169 23452
+ 22168 23672
= 28947 28948
spec 23680 22045 23681
spec 28949 22123 28950
refl 28943
law 28952
subst 28946 28942 22125 28951 28953
+ 22169 23258
+ 22167 23672
= 28955 28956
spec 23680 22042 23681
spec 28957 28855 28958
subst 28941 28943 22126 28954 28959
refl 28937
law 28961
subst 28940 28936 22126 28960 28962
+ 22169 23082
+ 22166 23672
= 28964 28965
spec 23680 22041 23681
spec 28966 28856 28967
subst 28935 28937 22127 28963 28968
refl 28931
law 28970
subst 28934 28930 22127 28969 28971
+ 22169 22923
+ 22165 23672
= 28973 28974
spec 23680 22038 23681
spec 28975 28857 28976
subst 28929 28931 22128 28972 28977
refl 28925
law 28979
subst 28928 28924 22128 28978 28980
+ 22169 22789
+ 22164 23672
= 28982 28983
spec 23680 22036 23681
spec 28984 28858 28985
subst 28923 28925 22129 28981 28986
refl 28919
law 28988
subst 28922 28918 22129 28987 28989
+ 22169 22665
+ 22163 23672
= 28991 28992
spec 23680 22035 23681
spec 28993 28859 28994
subst 28917 28919 22130 28990 28995
refl 28913
law 28997
subst 28916 28912 22130 28996 28998
+ 22169 22555
+ 22162 23672
= 29000 29001
spec 23680 22032 23681
spec 29002 28860 29003
subst 28911 28913 22131 28999 29004
refl 28907
law 29006
subst 28910 28906 22131 29005 29007
+ 22169 22464
+ 22160 23672
= 29009 29010
spec 23680 22031 23681
spec 29011 28861 29012
subst 28905 28907 22132 29008 29013
refl 28901
law 29015
subst 28904 28900 22132 29014 29016
+ 22169 22389
+ 22159 23672
= 29018 29019
spec 23680 22028 23681
spec 29020 28862 29021
subst 28899 28901 22133 29017 29022
refl 28895
law 29024
subst 28898 28894 22133 29023 29025
+ 22169 22333
+ 22158 23672
= 29027 29028
spec 23680 22027 23681
spec 29029 28863 29030
subst 28893 28895 22134 29026 29031
refl 28889
law 29033
subst 28892 28888 22134 29032 29034
+ 22169 22284
+ 22157 23672
= 29036 29037
spec 23680 22025 23681
spec 29038 28864 29039
subst 28887 28889 22135 29035 29040
refl 28883
law 29042
subst 28886 28882 22135 29041 29043
+ 22169 22231
+ 22039 23672
= 29045 29046
spec 23680 22022 23681
spec 29047 28865 29048
subst 28881 28883 22136 29044 29049
+ 22123 28840
+ 22047 29051
+ 22182 28852
+ 22169 29053
= 29054 23672
= 29053 1
+ 22045 22122
+ 22042 29057
+ 22041 29058
+ 22038 29059
+ 22036 29060
+ 22035 29061
+ 22032 29062
+ 22031 29063
+ 22028 29064
+ 22027 29065
+ 22025 29066
+ 22022 29067
+ 22048 29068
+ 22168 22181
+ 22167 29070
+ 22166 29071
+ 22165 29072
+ 22164 29073
+ 22163 29074
+ 22162 29075
+ 22160 29076
+ 22159 29077
+ 22158 29078
+ 22157 29079
+ 22039 29080
+ 22170 29081
= 29082 1
+ 22048 29067
+ 22022 29084
+ 22170 29080
+ 22039 29086
= 29087 22231
= 29086 1
+ 22048 29066
+ 22025 29090
+ 22170 29079
+ 22157 29092
= 29093 22284
= 29092 1
+ 22048 29065
+ 22027 29096
+ 22170 29078
+ 22158 29098
= 29099 22333
= 29098 1
+ 22048 29064
+ 22028 29102
+ 22170 29077
+ 22159 29104
= 29105 22389
= 29104 1
+ 22048 29063
+ 22031 29108
+ 22170 29076
+ 22160 29110
= 29111 22464
= 29110 1
+ 22048 29062
+ 22032 29114
+ 22170 29075
+ 22162 29116
= 29117 22555
= 29116 1
+ 22048 29061
+ 22035 29120
+ 22170 29074
+ 22163 29122
= 29123 22665
= 29122 1
+ 22048 29060
+ 22036 29126
+ 22170 29073
+ 22164 29128
= 29129 22789
= 29128 1
+ 22048 29059
+ 22038 29132
+ 22170 29072
+ 22165 29134
= 29135 22923
= 29134 1
+ 22048 29058
+ 22041 29138
+ 22170 29071
+ 22166 29140
= 29141 23082
= 29140 1
+ 22048 29057
+ 22042 29144
+ 22170 29070
+ 22167 29146
= 29147 23258
+ 22170 23452
+ 22168 23899
= 29149 29150
spec 23907 22045 23908
spec 29151 22122 29152
refl 29145
law 29154
subst 29148 29144 28855 29153 29155
+ 22170 23258
+ 22167 23899
= 29157 29158
spec 23907 22042 23908
spec 29159 29057 29160
subst 29143 29145 28856 29156 29161
refl 29139
law 29163
subst 29142 29138 28856 29162 29164
+ 22170 23082
+ 22166 23899
= 29166 29167
spec 23907 22041 23908
spec 29168 29058 29169
subst 29137 29139 28857 29165 29170
refl 29133
law 29172
subst 29136 29132 28857 29171 29173
+ 22170 22923
+ 22165 23899
= 29175 29176
spec 23907 22038 23908
spec 29177 29059 29178
subst 29131 29133 28858 29174 29179
refl 29127
law 29181
subst 29130 29126 28858 29180 29182
+ 22170 22789
+ 22164 23899
= 29184 29185
spec 23907 22036 23908
spec 29186 29060 29187
subst 29125 29127 28859 29183 29188
refl 29121
law 29190
subst 29124 29120 28859 29189 29191
+ 22170 22665
+ 22163 23899
= 29193 29194
spec 23907 22035 23908
spec 29195 29061 29196
subst 29119 29121 28860 29192 29197
refl 29115
law 29199
subst 29118 29114 28860 29198 29200
+ 22170 22555
+ 22162 23899
= 29202 29203
spec 23907 22032 23908
spec 29204 29062 29205
subst 29113 29115 28861 29201 29206
refl 29109
law 29208
subst 29112 29108 28861 29207 29209
+ 22170 22464
+ 22160 23899
= 29211 29212
spec 23907 22031 23908
spec 29213 29063 29214
subst 29107 29109 28862 29210 29215
refl 29103
law 29217
subst 29106 29102 28862 29216 29218
+ 22170 22389
+ 22159 23899
= 29220 29221
spec 23907 22028 23908
spec 29222 29064 29223
subst 29101 29103 28863 29219 29224
refl 29097
law 29226
subst 29100 29096 28863 29225 29227
+ 22170 22333
+ 22158 23899
= 29229 29230
spec 23907 22027 23908
spec 29231 29065 29232
subst 29095 29097 28864 29228 29233
refl 29091
law 29235
subst 29094 29090 28864 29234 29236
+ 22170 22284
+ 22157 23899
= 29238 29239
spec 23907 22025 23908
spec 29240 29066 29241
subst 29089 29091 28865 29237 29242
refl 29085
law 29244
subst 29088 29084 28865 29243 29245
+ 22170 22231
+ 22039 23899
= 29247 29248
spec 23907 22022 23908
spec 29249 29067 29250
subst 29083 29085 28866 29246 29251
+ 22122 28840
+ 22048 29253
+ 22181 28852
+ 22170 29255
= 29256 23899
= 29255 1
+ 22045 22121
+ 22042 29259
+ 22041 29260
+ 22038 29261
+ 22036 29262
+ 22035 29263
+ 22032 29264
+ 22031 29265
+ 22028 29266
+ 22027 29267
+ 22025 29268
+ 22022 29269
+ 22050 29270
+ 22168 22180
+ 22167 29272
+ 22166 29273
+ 22165 29274
+ 22164 29275
+ 22163 29276
+ 22162 29277
+ 22160 29278
+ 22159 29279
+ 22158 29280
+ 22157 29281
+ 22039 29282
+ 22061 29283
= 29284 1
+ 22050 29269
+ 22022 29286
+ 22061 29282
+ 22039 29288
= 29289 22231
= 29288 1
+ 22050 29268
+ 22025 29292
+ 22061 29281
+ 22157 29294
= 29295 22284
= 29294 1
+ 22050 29267
+ 22027 29298
+ 22061 29280
+ 22158 29300
= 29301 22333
= 29300 1
+ 22050 29266
+ 22028 29304
+ 22061 29279
+ 22159 29306
= 29307 22389
= 29306 1
+ 22050 29265
+ 22031 29310
+ 22061 29278
+ 22160 29312
= 29313 22464
= 29312 1
+ 22050 29264
+ 22032 29316
+ 22061 29277
+ 22162 29318
= 29319 22555
= 29318 1
+ 22050 29263
+ 22035 29322
+ 22061 29276
+ 22163 29324
= 29325 22665
= 29324 1
+ 22050 29262
+ 22036 29328
+ 22061 29275
+ 22164 29330
= 29331 22789
= 29330 1
+ 22050 29261
+ 22038 29334
+ 22061 29274
+ 22165 29336
= 29337 22923
= 29336 1
+ 22050 29260
+ 22041 29340
+ 22061 29273
+ 22166 29342
= 29343 23082
= 29342 1
+ 22050 29259
+ 22042 29346
+ 22061 29272
+ 22167 29348
= 29349 23258
+ 22061 23452
+ 22168 24135
= 29351 29352
spec 24142 22045 24143
spec 29353 22121 29354
refl 29347
law 29356
subst 29350 29346 29057 29355 29357
+ 22061 23258
+ 22167 24135
= 29359 29360
spec 24142 22042 24143
spec 29361 29259 29362
subst 29345 29347 29058 29358 29363
refl 29341
law 29365
subst 29344 29340 29058 29364 29366
+ 22061 23082
+ 22166 24135
= 29368 29369
spec 24142 22041 24143
spec 29370 29260 29371
subst 29339 29341 29059 29367 29372
refl 29335
law 29374
subst 29338 29334 29059 29373 29375
+ 22061 22923
+ 22165 24135
= 29377 29378
spec 24142 22038 24143
spec 29379 29261 29380
subst 29333 29335 29060 29376 29381
refl 29329
law 29383
subst 29332 29328 29060 29382 29384
+ 22061 22789
+ 22164 24135
= 29386 29387
spec 24142 22036 24143
spec 29388 29262 29389
subst 29327 29329 29061 29385 29390
refl 29323
law 29392
subst 29326 29322 29061 29391 29393
+ 22061 22665
+ 22163 24135
= 29395 29396
spec 24142 22035 24143
spec 29397 29263 29398
subst 29321 29323 29062 29394 29399
refl 29317
law 29401
subst 29320 29316 29062 29400 29402
+ 22061 22555
+ 22162 24135
= 29404 29405
spec 24142 22032 24143
spec 29406 29264 29407
subst 29315 29317 29063 29403 29408
refl 29311
law 29410
subst 29314 29310 29063 29409 29411
+ 22061 22464
+ 22160 24135
= 29413 29414
spec 24142 22031 24143
spec 29415 29265 29416
subst 29309 29311 29064 29412 29417
refl 29305
law 29419
subst 29308 29304 29064 29418 29420
+ 22061 22389
+ 22159 24135
= 29422 29423
spec 24142 22028 24143
spec 29424 29266 29425
subst 29303 29305 29065 29421 29426
refl 29299
law 29428
subst 29302 29298 29065 29427 29429
+ 22061 22333
+ 22158 24135
= 29431 29432
spec 24142 22027 24143
spec 29433 29267 29434
subst 29297 29299 29066 29430 29435
refl 29293
law 29437
subst 29296 29292 29066 29436 29438
+ 22061 22284
+ 22157 24135
= 29440 29441
spec 24142 22025 24143
spec 29442 29268 29443
subst 29291 29293 29067 29439 29444
refl 29287
law 29446
subst 29290 29286 29067 29445 29447
+ 22061 22231
+ 22039 24135
= 29449 29450
spec 24142 22022 24143
spec 29451 29269 29452
subst 29285 29287 29068 29448 29453
+ 22121 28840
+ 22050 29455
+ 22180 28852
+ 22061 29457
= 29458 24135
= 29457 1
+ 22045 22120
+ 22042 29461
+ 22041 29462
+ 22038 29463
+ 22036 29464
+ 22035 29465
+ 22032 29466
+ 22031 29467
+ 22028 29468
+ 22027 29469
+ 22025 29470
+ 22022 29471
+ 22053 29472
+ 22168 22179
+ 22167 29474
+ 22166 29475
+ 22165 29476
+ 22164 29477
+ 22163 29478
+ 22162 29479
+ 22160 29480
+ 22159 29481
+ 22158 29482
+ 22157 29483
+ 22039 29484
+ 22171 29485
= 29486 1
+ 22053 29471
+ 22022 29488
+ 22171 29484
+ 22039 29490
= 29491 22231
= 29490 1
+ 22053 29470
+ 22025 29494
+ 22171 29483
+ 22157 29496
= 29497 22284
= 29496 1
+ 22053 29469
+ 22027 29500
+ 22171 29482
+ 22158 29502
= 29503 22333
= 29502 1
+ 22053 29468
+ 22028 29506
+ 22171 29481
+ 22159 29508
= 29509 22389
= 29508 1
+ 22053 29467
+ 22031 29512
+ 22171 29480
+ 22160 29514
= 29515 22464
= 29514 1
+ 22053 29466
+ 22032 29518
+ 22171 29479
+ 22162 29520
= 29521 22555
= 29520 1
+ 22053 29465
+ 22035 29524
+ 22171 29478
+ 22163 29526
= 29527 22665
= 29526 1
+ 22053 29464
+ 22036 29530
+ 22171 29477
+ 22164 29532
= 29533 22789
= 29532 1
+ 22053 29463
+ 22038 29536
+ 22171 29476
+ 22165 29538
= 29539 22923
= 29538 1
+ 22053 29462
+ 22041 29542
+ 22171 29475
+ 22166 29544
= 29545 23082
= 29544 1
+ 22053 29461
+ 22042 29548
+ 22171 29474
+ 22167 29550
= 29551 23258
+ 22171 23452
+ 22168 24396
= 29553 29554
spec 24404 22045 24405
spec 29555 22120 29556
refl 29549
law 29558
subst 29552 29548 29259 29557 29559
+ 22171 23258
+ 22167 24396
= 29561 29562
spec 24404 22042 24405
spec 29563 29461 29564
subst 29547 29549 29260 29560 29565
refl 29543
law 29567
subst 29546 29542 29260 29566 29568
+ 22171 23082
+ 22166 24396
= 29570 29571
spec 24404 22041 24405
spec 29572 29462 29573
subst 29541 29543 29261 29569 29574
refl 29537
law 29576
subst 29540 29536 29261 29575 29577
+ 22171 22923
+ 22165 24396
= 29579 29580
spec 24404 22038 24405
spec 29581 29463 29582
subst 29535 29537 29262 29578 29583
refl 29531
law 29585
subst 29534 29530 29262 29584 29586
+ 22171 22789
+ 22164 24396
= 29588 29589
spec 24404 22036 24405
spec 29590 29464 29591
subst 29529 29531 29263 29587 29592
refl 29525
law 29594
subst 29528 29524 29263 29593 29595
+ 22171 22665
+ 22163 24396
= 29597 29598
spec 24404 22035 24405
spec 29599 29465 29600
subst 29523 29525 29264 29596 29601
refl 29519
law 29603
subst 29522 29518 29264 29602 29604
+ 22171 22555
+ 22162 24396
= 29606 29607
spec 24404 22032 24405
spec 29608 29466 29609
subst 29517 29519 29265 29605 29610
refl 29513
law 29612
subst 29516 29512 29265 29611 29613
+ 22171 22464
+ 22160 24396
= 29615 29616
spec 24404 22031 24405
spec 29617 29467 29618
subst 29511 29513 29266 29614 29619
refl 29507
law 29621
subst 29510 29506 29266 29620 29622
+ 22171 22389
+ 22159 24396
= 29624 29625
spec 24404 22028 24405
spec 29626 29468 29627
subst 29505 29507 29267 29623 29628
refl 29501
law 29630
subst 29504 29500 29267 29629 29631
+ 22171 22333
+ 22158 24396
= 29633 29634
spec 24404 22027 24405
spec 29635 29469 29636
subst 29499 29501 29268 29632 29637
refl 29495
law 29639
subst 29498 29494 29268 29638 29640
+ 22171 22284
+ 22157 24396
= 29642 29643
spec 24404 22025 24405
spec 29644 29470 29645
subst 29493 29495 29269 29641 29646
refl 29489
law 29648
subst 29492 29488 29269 29647 29649
+ 22171 22231
+ 22039 24396
= 29651 29652
spec 24404 22022 24405
spec 29653 29471 29654
subst 29487 29489 29270 29650 29655
+ 22120 28840
+ 22053 29657
+ 22179 28852
+ 22171 29659
= 29660 24396
= 29659 1
+ 22045 22119
+ 22042 29663
+ 22041 29664
+ 22038 29665
+ 22036 29666
+ 22035 29667
+ 22032 29668
+ 22031 29669
+ 22028 29670
+ 22027 29671
+ 22025 29672
+ 22022 29673
+ 22054 29674
+ 22168 22178
+ 22167 29676
+ 22166 29677
+ 22165 29678
+ 22164 29679
+ 22163 29680
+ 22162 29681
+ 22160 29682
+ 22159 29683
+ 22158 29684
+ 22157 29685
+ 22039 29686
+ 22172 29687
= 29688 1
+ 22054 29673
+ 22022 29690
+ 22172 29686
+ 22039 29692
= 29693 22231
= 29692 1
+ 22054 29672
+ 22025 29696
+ 22172 29685
+ 22157 29698
= 29699 22284
= 29698 1
+ 22054 29671
+ 22027 29702
+ 22172 29684
+ 22158 29704
= 29705 22333
= 29704 1
+ 22054 29670
+ 22028 29708
+ 22172 29683
+ 22159 29710
= 29711 22389
= 29710 1
+ 22054 29669
+ 22031 29714
+ 22172 29682
+ 22160 29716
= 29717 22464
= 29716 1
+ 22054 29668
+ 22032 29720
+ 22172 29681
+ 22162 29722
= 29723 22555
= 29722 1
+ 22054 29667
+ 22035 29726
+ 22172 29680
+ 22163 29728
= 29729 22665
= 29728 1
+ 22054 29666
+ 22036 29732
+ 22172 29679
+ 22164 29734
= 29735 22789
= 29734 1
+ 22054 29665
+ 22038 29738
+ 22172 29678
+ 22165 29740
= 29741 22923
= 29740 1
+ 22054 29664
+ 22041 29744
+ 22172 29677
+ 22166 29746
= 29747 23082
= 29746 1
+ 22054 29663
+ 22042 29750
+ 22172 29676
+ 22167 29752
= 29753 23258
+ 22172 23452
+ 22168 24674
= 29755 29756
spec 24682 22045 24683
spec 29757 22119 29758
refl 29751
law 29760
subst 29754 29750 29461 29759 29761
+ 22172 23258
+ 22167 24674
= 29763 29764
spec 24682 22042 24683
spec 29765 29663 29766
subst 29749 29751 29462 29762 29767
refl 29745
law 29769
subst 29748 29744 29462 29768 29770
+ 22172 23082
+ 22166 24674
= 29772 29773
spec 24682 22041 24683
spec 29774 29664 29775
subst 29743 29745 29463 29771 29776
refl 29739
law 29778
subst 29742 29738 29463 29777 29779
+ 22172 22923
+ 22165 24674
= 29781 29782
spec 24682 22038 24683
spec 29783 29665 29784
subst 29737 29739 29464 29780 29785
refl 29733
law 29787
subst 29736 29732 29464 29786 29788
+ 22172 22789
+ 22164 24674
= 29790 29791
spec 24682 22036 24683
spec 29792 29666 29793
subst 29731 29733 29465 29789 29794
refl 29727
law 29796
subst 29730 29726 29465 29795 29797
+ 22172 22665
+ 22163 24674
= 29799 29800
spec 24682 22035 24683
spec 29801 29667 29802
subst 29725 29727 29466 29798 29803
refl 29721
law 29805
subst 29724 29720 29466 29804 29806
+ 22172 22555
+ 22162 24674
= 29808 29809
spec 24682 22032 24683
spec 29810 29668 29811
subst 29719 29721 29467 29807 29812
refl 29715
law 29814
subst 29718 29714 29467 29813 29815
+ 22172 22464
+ 22160 24674
= 29817 29818
spec 24682 22031 24683
spec 29819 29669 29820
subst 29713 29715 29468 29816 29821
refl 29709
law 29823
subst 29712 29708 29468 29822 29824
+ 22172 22389
+ 22159 24674
= 29826 29827
spec 24682 22028 24683
spec 29828 29670 29829
subst 29707 29709 29469 29825 29830
refl 29703
law 29832
subst 29706 29702 29469 29831 29833
+ 22172 22333
+ 22158 24674
= 29835 29836
spec 24682 22027 24683
spec 29837 29671 29838
subst 29701 29703 29470 29834 29839
refl 29697
law 29841
subst 29700 29696 29470 29840 29842
+ 22172 22284
+ 22157 24674
= 29844 29845
spec 24682 22025 24683
spec 29846 29672 29847
subst 29695 29697 29471 29843 29848
refl 29691
law 29850
subst 29694 29690 29471 29849 29851
+ 22172 22231
+ 22039 24674
= 29853 29854
spec 24682 22022 24683
spec 29855 29673 29856
subst 29689 29691 29472 29852 29857
+ 22119 28840
+ 22054 29859
+ 22178 28852
+ 22172 29861
= 29862 24674
= 29861 1
+ 22045 22118
+ 22042 29865
+ 22041 29866
+ 22038 29867
+ 22036 29868
+ 22035 29869
+ 22032 29870
+ 22031 29871
+ 22028 29872
+ 22027 29873
+ 22025 29874
+ 22022 29875
+ 22057 29876
+ 22168 22177
+ 22167 29878
+ 22166 29879
+ 22165 29880
+ 22164 29881
+ 22163 29882
+ 22162 29883
+ 22160 29884
+ 22159 29885
+ 22158 29886
+ 22157 29887
+ 22039 29888
+ 22173 29889
= 29890 1
+ 22057 29875
+ 22022 29892
+ 22173 29888
+ 22039 29894
= 29895 22231
= 29894 1
+ 22057 29874
+ 22025 29898
+ 22173 29887
+ 22157 29900
= 29901 22284
= 29900 1
+ 22057 29873
+ 22027 29904
+ 22173 29886
+ 22158 29906
= 29907 22333
= 29906 1
+ 22057 29872
+ 22028 29910
+ 22173 29885
+ 22159 29912
= 29913 22389
= 29912 1
+ 22057 29871
+ 22031 29916
+ 22173 29884
+ 22160 29918
= 29919 22464
= 29918 1
+ 22057 29870
+ 22032 29922
+ 22173 29883
+ 22162 29924
= 29925 22555
= 29924 1
+ 22057 29869
+ 22035 29928
+ 22173 29882
+ 22163 29930
= 29931 22665
= 29930 1
+ 22057 29868
+ 22036 29934
+ 22173 29881
+ 22164 29936
= 29937 22789
= 29936 1
+ 22057 29867
+ 22038 29940
+ 22173 29880
+ 22165 29942
= 29943 22923
= 29942 1
+ 22057 29866
+ 22041 29946
+ 22173 29879
+ 22166 29948
= 29949 23082
= 29948 1
+ 22057 29865
+ 22042 29952
+ 22173 29878
+ 22167 29954
= 29955 23258
+ 22173 23452
+ 22168 24970
= 29957 29958
spec 24978 22045 24979
spec 29959 22118 29960
refl 29953
law 29962
subst 29956 29952 29663 29961 29963
+ 22173 23258
+ 22167 24970
= 29965 29966
spec 24978 22042 24979
spec 29967 29865 29968
subst 29951 29953 29664 29964 29969
refl 29947
law 29971
subst 29950 29946 29664 29970 29972
+ 22173 23082
+ 22166 24970
= 29974 29975
spec 24978 22041 24979
spec 29976 29866 29977
subst 29945 29947 29665 29973 29978
refl 29941
law 29980
subst 29944 29940 29665 29979 29981
+ 22173 22923
+ 22165 24970
= 29983 29984
spec 24978 22038 24979
spec 29985 29867 29986
subst 29939 29941 29666 29982 29987
refl 29935
law 29989
subst 29938 29934 29666 29988 29990
+ 22173 22789
+ 22164 24970
= 29992 29993
spec 24978 22036 24979
spec 29994 29868 29995
subst 29933 29935 29667 29991 29996
refl 29929
law 29998
subst 29932 29928 29667 29997 29999
+ 22173 22665
+ 22163 24970
= 30001 30002
spec 24978 22035 24979
spec 30003 29869 30004
subst 29927 29929 29668 30000 30005
refl 29923
law 30007
subst 29926 29922 29668 30006 30008
+ 22173 22555
+ 22162 24970
= 30010 30011
spec 24978 22032 24979
spec 30012 29870 30013
subst 29921 29923 29669 30009 30014
refl 29917
law 30016
subst 29920 29916 29669 30015 30017
+ 22173 22464
+ 22160 24970
= 30019 30020
spec 24978 22031 24979
spec 30021 29871 30022
subst 29915 29917 29670 30018 30023
refl 29911
law 30025
subst 29914 29910 29670 30024 30026
+ 22173 22389
+ 22159 24970
= 30028 30029
spec 24978 22028 24979
spec 30030 29872 30031
subst 29909 29911 29671 30027 30032
refl 29905
law 30034
subst 29908 29904 29671 30033 30035
+ 22173 22333
+ 22158 24970
= 30037 30038
spec 24978 22027 24979
spec 30039 29873 30040
subst 29903 29905 29672 30036 30041
refl 29899
law 30043
subst 29902 29898 29672 30042 30044
+ 22173 22284
+ 22157 24970
= 30046 30047
spec 24978 22025 24979
spec 30048 29874 30049
subst 29897 29899 29673 30045 30050
refl 29893
law 30052
subst 29896 29892 29673 30051 30053
+ 22173 22231
+ 22039 24970
= 30055 30056
spec 24978 22022 24979
spec 30057 29875 30058
subst 29891 29893 29674 30054 30059
+ 22118 28840
+ 22057 30061
+ 22177 28852
+ 22173 30063
= 30064 24970
= 30063 1
+ 22045 22060
+ 22042 30067
+ 22041 30068
+ 22038 30069
+ 22036 30070
+ 22035 30071
+ 22032 30072
+ 22031 30073
+ 22028 30074
+ 22027 30075
+ 22025 30076
+ 22022 30077
+ 22059 30078
+ 22168 22176
+ 22167 30080
+ 22166 30081
+ 22165 30082
+ 22164 30083
+ 22163 30084
+ 22162 30085
+ 22160 30086
+ 22159 30087
+ 22158 30088
+ 22157 30089
+ 22039 30090
+ 22174 30091
= 30092 1
+ 22059 30077
+ 22022 30094
+ 22174 30090
+ 22039 30096
= 30097 22231
= 30096 1
+ 22059 30076
+ 22025 30100
+ 22174 30089
+ 22157 30102
= 30103 22284
= 30102 1
+ 22059 30075
+ 22027 30106
+ 22174 30088
+ 22158 30108
= 30109 22333
= 30108 1
+ 22059 30074
+ 22028 30112
+ 22174 30087
+ 22159 30114
= 30115 22389
= 30114 1
+ 22059 30073
+ 22031 30118
+ 22174 30086
+ 22160 30120
= 30121 22464
= 30120 1
+ 22059 30072
+ 22032 30124
+ 22174 30085
+ 22162 30126
= 30127 22555
= 30126 1
+ 22059 30071
+ 22035 30130
+ 22174 30084
+ 22163 30132
= 30133 22665
= 30132 1
+ 22059 30070
+ 22036 30136
+ 22174 30083
+ 22164 30138
= 30139 22789
= 30138 1
+ 22059 30069
+ 22038 30142
+ 22174 30082
+ 22165 30144
= 30145 22923
= 30144 1
+ 22059 30068
+ 22041 30148
+ 22174 30081
+ 22166 30150
= 30151 23082
= 30150 1
+ 22059 30067
+ 22042 30154
+ 22174 30080
+ 22167 30156
= 30157 23258
+ 22174 23452
+ 22168 25291
= 30159 30160
spec 25299 22045 25300
spec 30161 22060 30162
refl 30155
law 30164
subst 30158 30154 29865 30163 30165
+ 22174 23258
+ 22167 25291
= 30167 30168
spec 25299 22042 25300
spec 30169 30067 30170
subst 30153 30155 29866 30166 30171
refl 30149
law 30173
subst 30152 30148 29866 30172 30174
+ 22174 23082
+ 22166 25291
= 30176 30177
spec 25299 22041 25300
spec 30178 30068 30179
subst 30147 30149 29867 30175 30180
refl 30143
law 30182
subst 30146 30142 29867 30181 30183
+ 22174 22923
+ 22165 25291
= 30185 30186
spec 25299 22038 25300
spec 30187 30069 30188
subst 30141 30143 29868 30184 30189
refl 30137
law 30191
subst 30140 30136 29868 30190 30192
+ 22174 22789
+ 22164 25291
= 30194 30195
spec 25299 22036 25300
spec 30196 30070 30197
subst 30135 30137 29869 30193 30198
refl 30131
law 30200
subst 30134 30130 29869 30199 30201
+ 22174 22665
+ 22163 25291
= 30203 30204
spec 25299 22035 25300
spec 30205 30071 30206
subst 30129 30131 29870 30202 30207
refl 30125
law 30209
subst 30128 30124 29870 30208 30210
+ 22174 22555
+ 22162 25291
= 30212 30213
spec 25299 22032 25300
spec 30214 30072 30215
subst 30123 30125 29871 30211 30216
refl 30119
law 30218
subst 30122 30118 29871 30217 30219
+ 22174 22464
+ 22160 25291
= 30221 30222
spec 25299 22031 25300
spec 30223 30073 30224
subst 30117 30119 29872 30220 30225
refl 30113
law 30227
subst 30116 30112 29872 30226 30228
+ 22174 22389
+ 22159 25291
= 30230 30231
spec 25299 22028 25300
spec 30232 30074 30233
subst 30111 30113 29873 30229 30234
refl 30107
law 30236
subst 30110 30106 29873 30235 30237
+ 22174 22333
+ 22158 25291
= 30239 30240
spec 25299 22027 25300
spec 30241 30075 30242
subst 30105 30107 29874 30238 30243
refl 30101
law 30245
subst 30104 30100 29874 30244 30246
+ 22174 22284
+ 22157 25291
= 30248 30249
spec 25299 22025 25300
spec 30250 30076 30251
subst 30099 30101 29875 30247 30252
refl 30095
law 30254
subst 30098 30094 29875 30253 30255
+ 22174 22231
+ 22039 25291
= 30257 30258
spec 25299 22022 25300
spec 30259 30077 30260
subst 30093 30095 29876 30256 30261
+ 22060 28840
+ 22059 30263
+ 22176 28852
+ 22174 30265
= 30266 25291
= 30265 1
+ 22060 28839
+ 22022 30269
+ 22176 28851
+ 22039 30271
= 30272 22231
= 30271 1
+ 22060 28838
+ 22025 30275
+ 22176 28850
+ 22157 30277
= 30278 22284
= 30277 1
+ 22060 28837
+ 22027 30281
+ 22176 28849
+ 22158 30283
= 30284 22333
= 30283 1
+ 22060 28836
+ 22028 30287
+ 22176 28848
+ 22159 30289
= 30290 22389
= 30289 1
+ 22060 28835
+ 22031 30293
+ 22176 28847
+ 22160 30295
= 30296 22464
= 30295 1
+ 22060 28834
+ 22032 30299
+ 22176 28846
+ 22162 30301
= 30302 22555
= 30301 1
+ 22060 28833
+ 22035 30305
+ 22176 28845
+ 22163 30307
= 30308 22665
= 30307 1
+ 22060 28832
+ 22036 30311
+ 22176 28844
+ 22164 30313
= 30314 22789
= 30313 1
+ 22060 28831
+ 22038 30317
+ 22176 28843
+ 22165 30319
= 30320 22923
= 30319 1
+ 22060 28830
+ 22041 30323
+ 22176 28842
+ 22166 30325
= 30326 23082
= 30325 1
+ 22060 22045
+ 22042 30329
+ 22176 22168
+ 22167 30331
= 30332 23258
+ 1 22176
= 25579 30334
spec 15 22060 2872
spec 30335 22045 30336
refl 30330
law 30338
subst 30333 30329 30067 30337 30339
+ 22176 23258
+ 22167 25579
= 30341 30342
spec 25587 22042 25588
spec 30343 22045 30344
subst 30328 30330 30068 30340 30345
refl 30324
law 30347
subst 30327 30323 30068 30346 30348
+ 22176 23082
+ 22166 25579
= 30350 30351
spec 25587 22041 25588
spec 30352 28830 30353
subst 30322 30324 30069 30349 30354
refl 30318
law 30356
subst 30321 30317 30069 30355 30357
+ 22176 22923
+ 22165 25579
= 30359 30360
spec 25587 22038 25588
spec 30361 28831 30362
subst 30316 30318 30070 30358 30363
refl 30312
law 30365
subst 30315 30311 30070 30364 30366
+ 22176 22789
+ 22164 25579
= 30368 30369
spec 25587 22036 25588
spec 30370 28832 30371
subst 30310 30312 30071 30367 30372
refl 30306
law 30374
subst 30309 30305 30071 30373 30375
+ 22176 22665
+ 22163 25579
= 30377 30378
spec 25587 22035 25588
spec 30379 28833 30380
subst 30304 30306 30072 30376 30381
refl 30300
law 30383
subst 30303 30299 30072 30382 30384
+ 22176 22555
+ 22162 25579
= 30386 30387
spec 25587 22032 25588
spec 30388 28834 30389
subst 30298 30300 30073 30385 30390
refl 30294
law 30392
subst 30297 30293 30073 30391 30393
+ 22176 22464
+ 22160 25579
= 30395 30396
spec 25587 22031 25588
spec 30397 28835 30398
subst 30292 30294 30074 30394 30399
refl 30288
law 30401
subst 30291 30287 30074 30400 30402
+ 22176 22389
+ 22159 25579
= 30404 30405
spec 25587 22028 25588
spec 30406 28836 30407
subst 30286 30288 30075 30403 30408
refl 30282
law 30410
subst 30285 30281 30075 30409 30411
+ 22176 22333
+ 22158 25579
= 30413 30414
spec 25587 22027 25588
spec 30415 28837 30416
subst 30280 30282 30076 30412 30417
refl 30276
law 30419
subst 30279 30275 30076 30418 30420
+ 22176 22284
+ 22157 25579
= 30422 30423
spec 25587 22025 25588
spec 30424 28838 30425
subst 30274 30276 30077 30421 30426
refl 30270
law 30428
subst 30273 30269 30077 30427 30429
+ 22176 22231
+ 22039 25579
= 30431 30432
spec 25587 22022 25588
spec 30433 28839 30434
subst 30268 30270 30078 30430 30435
refl 30264
law 30437
subst 30267 30263 30078 30436 30438
spec 25758 28840 25764
subst 30066 30264 30079 30439 30440
subst 30066 30079 29876 30262 30441
refl 30062
law 30443
subst 30065 30061 29876 30442 30444
spec 25773 28840 25779
subst 29864 30062 29877 30445 30446
subst 29864 29877 29674 30060 30447
refl 29860
law 30449
subst 29863 29859 29674 30448 30450
spec 25788 28840 25794
subst 29662 29860 29675 30451 30452
subst 29662 29675 29472 29858 30453
refl 29658
law 30455
subst 29661 29657 29472 30454 30456
spec 25803 28840 25809
subst 29460 29658 29473 30457 30458
subst 29460 29473 29270 29656 30459
refl 29456
law 30461
subst 29459 29455 29270 30460 30462
spec 25818 28840 25824
subst 29258 29456 29271 30463 30464
subst 29258 29271 29068 29454 30465
refl 29254
law 30467
subst 29257 29253 29068 30466 30468
spec 25833 28840 25839
subst 29056 29254 29069 30469 30470
subst 29056 29069 28866 29252 30471
refl 29052
law 30473
subst 29055 29051 28866 30472 30474
spec 25848 28840 25854
subst 28854 29052 28867 30475 30476
subst 28854 28867 22136 29050 30477
+ 22124 1066
+ 22183 22106
= 30480 25846
= 22106 1
+ 22031 22032
+ 22028 30483
+ 22027 30484
+ 22025 30485
+ 22022 30486
+ 28834 30487
+ 22160 22162
+ 22159 30489
+ 22158 30490
+ 22157 30491
+ 22039 30492
+ 28846 30493
= 30494 1
+ 22032 28833
+ 22031 30496
+ 22028 30497
+ 22027 30498
+ 22025 30499
+ 22022 30500
+ 22035 30501
+ 22162 28845
+ 22160 30503
+ 22159 30504
+ 22158 30505
+ 22157 30506
+ 22039 30507
+ 22163 30508
= 30509 1
+ 22035 30500
+ 22022 30511
+ 22163 30507
+ 22039 30513
= 30514 22231
= 30513 1
+ 22035 30499
+ 22025 30517
+ 22163 30506
+ 22157 30519
= 30520 22284
= 30519 1
+ 22035 30498
+ 22027 30523
+ 22163 30505
+ 22158 30525
= 30526 22333
= 30525 1
+ 22035 30497
+ 22028 30529
+ 22163 30504
+ 22159 30531
= 30532 22389
= 30531 1
+ 22035 30496
+ 22031 30535
+ 22163 30503
+ 22160 30537
= 30538 22464
+ 22163 22555
+ 22162 22665
= 30540 30541
spec 22672 22032 22673
spec 30542 28833 30543
refl 30536
law 30545
subst 30539 30535 28835 30544 30546
+ 22163 22464
+ 22160 22665
= 30548 30549
spec 22672 22031 22673
spec 30550 30496 30551
subst 30534 30536 28836 30547 30552
refl 30530
law 30554
subst 30533 30529 28836 30553 30555
+ 22163 22389
+ 22159 22665
= 30557 30558
spec 22672 22028 22673
spec 30559 30497 30560
subst 30528 30530 28837 30556 30561
refl 30524
law 30563
subst 30527 30523 28837 30562 30564
+ 22163 22333
+ 22158 22665
= 30566 30567
spec 22672 22027 22673
spec 30568 30498 30569
subst 30522 30524 28838 30565 30570
refl 30518
law 30572
subst 30521 30517 28838 30571 30573
+ 22163 22284
+ 22157 22665
= 30575 30576
spec 22672 22025 22673
spec 30577 30499 30578
subst 30516 30518 28839 30574 30579
refl 30512
law 30581
subst 30515 30511 28839 30580 30582
+ 22163 22231
+ 22039 22665
= 30584 30585
spec 22672 22022 22673
spec 30586 30500 30587
subst 30510 30512 28840 30583 30588
+ 28833 30487
+ 22035 30590
+ 28845 30493
+ 22163 30592
= 30593 22665
= 30592 1
+ 22032 28832
+ 22031 30596
+ 22028 30597
+ 22027 30598
+ 22025 30599
+ 22022 30600
+ 22036 30601
+ 22162 28844
+ 22160 30603
+ 22159 30604
+ 22158 30605
+ 22157 30606
+ 22039 30607
+ 22164 30608
= 30609 1
+ 22036 30600
+ 22022 30611
+ 22164 30607
+ 22039 30613
= 30614 22231
= 30613 1
+ 22036 30599
+ 22025 30617
+ 22164 30606
+ 22157 30619
= 30620 22284
= 30619 1
+ 22036 30598
+ 22027 30623
+ 22164 30605
+ 22158 30625
= 30626 22333
= 30625 1
+ 22036 30597
+ 22028 30629
+ 22164 30604
+ 22159 30631
= 30632 22389
= 30631 1
+ 22036 30596
+ 22031 30635
+ 22164 30603
+ 22160 30637
= 30638 22464
+ 22164 22555
+ 22162 22789
= 30640 30641
spec 22797 22032 22798
spec 30642 28832 30643
refl 30636
law 30645
subst 30639 30635 30496 30644 30646
+ 22164 22464
+ 22160 22789
= 30648 30649
spec 22797 22031 22798
spec 30650 30596 30651
subst 30634 30636 30497 30647 30652
refl 30630
law 30654
subst 30633 30629 30497 30653 30655
+ 22164 22389
+ 22159 22789
= 30657 30658
spec 22797 22028 22798
spec 30659 30597 30660
subst 30628 30630 30498 30656 30661
refl 30624
law 30663
subst 30627 30623 30498 30662 30664
+ 22164 22333
+ 22158 22789
= 30666 30667
spec 22797 22027 22798
spec 30668 30598 30669
subst 30622 30624 30499 30665 30670
refl 30618
law 30672
subst 30621 30617 30499 30671 30673
+ 22164 22284
+ 22157 22789
= 30675 30676
spec 22797 22025 22798
spec 30677 30599 30678
subst 30616 30618 30500 30674 30679
refl 30612
law 30681
subst 30615 30611 30500 30680 30682
+ 22164 22231
+ 22039 22789
= 30684 30685
spec 22797 22022 22798
spec 30686 30600 30687
subst 30610 30612 30501 30683 30688
+ 28832 30487
+ 22036 30690
+ 28844 30493
+ 22164 30692
= 30693 22789
= 30692 1
+ 22032 28831
+ 22031 30696
+ 22028 30697
+ 22027 30698
+ 22025 30699
+ 22022 30700
+ 22038 30701
+ 22162 28843
+ 22160 30703
+ 22159 30704
+ 22158 30705
+ 22157 30706
+ 22039 30707
+ 22165 30708
= 30709 1
+ 22038 30700
+ 22022 30711
+ 22165 30707
+ 22039 30713
= 30714 22231
= 30713 1
+ 22038 30699
+ 22025 30717
+ 22165 30706
+ 22157 30719
= 30720 22284
= 30719 1
+ 22038 30698
+ 22027 30723
+ 22165 30705
+ 22158 30725
= 30726 22333
= 30725 1
+ 22038 30697
+ 22028 30729
+ 22165 30704
+ 22159 30731
= 30732 22389
= 30731 1
+ 22038 30696
+ 22031 30735
+ 22165 30703
+ 22160 30737
= 30738 22464
+ 22165 22555
+ 22162 22923
= 30740 30741
spec 22930 22032 22931
spec 30742 28831 30743
refl 30736
law 30745
subst 30739 30735 30596 30744 30746
+ 22165 22464
+ 22160 22923
= 30748 30749
spec 22930 22031 22931
spec 30750 30696 30751
subst 30734 30736 30597 30747 30752
refl 30730
law 30754
subst 30733 30729 30597 30753 30755
+ 22165 22389
+ 22159 22923
= 30757 30758
spec 22930 22028 22931
spec 30759 30697 30760
subst 30728 30730 30598 30756 30761
refl 30724
law 30763
subst 30727 30723 30598 30762 30764
+ 22165 22333
+ 22158 22923
= 30766 30767
spec 22930 22027 22931
spec 30768 30698 30769
subst 30722 30724 30599 30765 30770
refl 30718
law 30772
subst 30721 30717 30599 30771 30773
+ 22165 22284
+ 22157 22923
= 30775 30776
spec 22930 22025 22931
spec 30777 30699 30778
subst 30716 30718 30600 30774 30779
refl 30712
law 30781
subst 30715 30711 30600 30780 30782
+ 22165 22231
+ 22039 22923
= 30784 30785
spec 22930 22022 22931
spec 30786 30700 30787
subst 30710 30712 30601 30783 30788
+ 28831 30487
+ 22038 30790
+ 28843 30493
+ 22165 30792
= 30793 22923
= 30792 1
+ 22032 28830
+ 22031 30796
+ 22028 30797
+ 22027 30798
+ 22025 30799
+ 22022 30800
+ 22041 30801
+ 22162 28842
+ 22160 30803
+ 22159 30804
+ 22158 30805
+ 22157 30806
+ 22039 30807
+ 22166 30808
= 30809 1
+ 22041 30800
+ 22022 30811
+ 22166 30807
+ 22039 30813
= 30814 22231
= 30813 1
+ 22041 30799
+ 22025 30817
+ 22166 30806
+ 22157 30819
= 30820 22284
= 30819 1
+ 22041 30798
+ 22027 30823
+ 22166 30805
+ 22158 30825
= 30826 22333
= 30825 1
+ 22041 30797
+ 22028 30829
+ 22166 30804
+ 22159 30831
= 30832 22389
= 30831 1
+ 22041 30796
+ 22031 30835
+ 22166 30803
+ 22160 30837
= 30838 22464
+ 22166 22555
+ 22162 23082
= 30840 30841
spec 23090 22032 23091
spec 30842 28830 30843
refl 30836
law 30845
subst 30839 30835 30696 30844 30846
+ 22166 22464
+ 22160 23082
= 30848 30849
spec 23090 22031 23091
spec 30850 30796 30851
subst 30834 30836 30697 30847 30852
refl 30830
law 30854
subst 30833 30829 30697 30853 30855
+ 22166 22389
+ 22159 23082
= 30857 30858
spec 23090 22028 23091
spec 30859 30797 30860
subst 30828 30830 30698 30856 30861
refl 30824
law 30863
subst 30827 30823 30698 30862 30864
+ 22166 22333
+ 22158 23082
= 30866 30867
spec 23090 22027 23091
spec 30868 30798 30869
subst 30822 30824 30699 30865 30870
refl 30818
law 30872
subst 30821 30817 30699 30871 30873
+ 22166 22284
+ 22157 23082
= 30875 30876
spec 23090 22025 23091
spec 30877 30799 30878
subst 30816 30818 30700 30874 30879
refl 30812
law 30881
subst 30815 30811 30700 30880 30882
+ 22166 22231
+ 22039 23082
= 30884 30885
spec 23090 22022 23091
spec 30886 30800 30887
subst 30810 30812 30701 30883 30888
+ 28830 30487
+ 22041 30890
+ 28842 30493
+ 22166 30892
= 30893 23082
= 30892 1
+ 22032 22045
+ 22031 30896
+ 22028 30897
+ 22027 30898
+ 22025 30899
+ 22022 30900
+ 22042 30901
+ 22162 22168
+ 22160 30903
+ 22159 30904
+ 22158 30905
+ 22157 30906
+ 22039 30907
+ 22167 30908
= 30909 1
+ 22042 30900
+ 22022 30911
+ 22167 30907
+ 22039 30913
= 30914 22231
= 30913 1
+ 22042 30899
+ 22025 30917
+ 22167 30906
+ 22157 30919
= 30920 22284
= 30919 1
+ 22042 30898
+ 22027 30923
+ 22167 30905
+ 22158 30925
= 30926 22333
= 30925 1
+ 22042 30897
+ 22028 30929
+ 22167 30904
+ 22159 30931
= 30932 22389
= 30931 1
+ 22042 30896
+ 22031 30935
+ 22167 30903
+ 22160 30937
= 30938 22464
+ 22167 22555
+ 22162 23258
= 30940 30941
spec 23266 22032 23267
spec 30942 22045 30943
refl 30936
law 30945
subst 30939 30935 30796 30944 30946
+ 22167 22464
+ 22160 23258
= 30948 30949
spec 23266 22031 23267
spec 30950 30896 30951
subst 30934 30936 30797 30947 30952
refl 30930
law 30954
subst 30933 30929 30797 30953 30955
+ 22167 22389
+ 22159 23258
= 30957 30958
spec 23266 22028 23267
spec 30959 30897 30960
subst 30928 30930 30798 30956 30961
refl 30924
law 30963
subst 30927 30923 30798 30962 30964
+ 22167 22333
+ 22158 23258
= 30966 30967
spec 23266 22027 23267
spec 30968 30898 30969
subst 30922 30924 30799 30965 30970
refl 30918
law 30972
subst 30921 30917 30799 30971 30973
+ 22167 22284
+ 22157 23258
= 30975 30976
spec 23266 22025 23267
spec 30977 30899 30978
subst 30916 30918 30800 30974 30979
refl 30912
law 30981
subst 30915 30911 30800 30980 30982
+ 22167 22231
+ 22039 23258
= 30984 30985
spec 23266 22022 23267
spec 30986 30900 30987
subst 30910 30912 30801 30983 30988
+ 22045 30487
+ 22042 30990
+ 22168 30493
+ 22167 30992
= 30993 23258
= 30992 1
+ 22045 30486
+ 22022 30996
+ 22168 30492
+ 22039 30998
= 30999 22231
= 30998 1
+ 22045 30485
+ 22025 31002
+ 22168 30491
+ 22157 31004
= 31005 22284
= 31004 1
+ 22045 30484
+ 22027 31008
+ 22168 30490
+ 22158 31010
= 31011 22333
= 31010 1
+ 22045 30483
+ 22028 31014
+ 22168 30489
+ 22159 31016
= 31017 22389
= 31016 1
+ 22045 22032
+ 22031 31020
+ 22168 22162
+ 22160 31022
= 31023 22464
+ 1 22168
= 23452 31025
spec 15 22045 2872
spec 31026 22032 31027
refl 31021
law 31029
subst 31024 31020 30896 31028 31030
+ 22168 22464
+ 22160 23452
= 31032 31033
spec 23461 22031 23462
spec 31034 22032 31035
subst 31019 31021 30897 31031 31036
refl 31015
law 31038
subst 31018 31014 30897 31037 31039
+ 22168 22389
+ 22159 23452
= 31041 31042
spec 23461 22028 23462
spec 31043 30483 31044
subst 31013 31015 30898 31040 31045
refl 31009
law 31047
subst 31012 31008 30898 31046 31048
+ 22168 22333
+ 22158 23452
= 31050 31051
spec 23461 22027 23462
spec 31052 30484 31053
subst 31007 31009 30899 31049 31054
refl 31003
law 31056
subst 31006 31002 30899 31055 31057
+ 22168 22284
+ 22157 23452
= 31059 31060
spec 23461 22025 23462
spec 31061 30485 31062
subst 31001 31003 30900 31058 31063
refl 30997
law 31065
subst 31000 30996 30900 31064 31066
+ 22168 22231
+ 22039 23452
= 31068 31069
spec 23461 22022 23462
spec 31070 30486 31071
subst 30995 30997 30901 31067 31072
refl 30991
law 31074
subst 30994 30990 30901 31073 31075
+ 28842 1
+ 22167 23452
= 31077 31078
spec 25882 22045 25883
spec 31079 30487 31080
subst 30895 30991 30902 31076 31081
subst 30895 30902 30801 30989 31082
refl 30891
law 31084
subst 30894 30890 30801 31083 31085
+ 28843 1
+ 22166 31077
= 31087 31088
spec 25897 28830 25898
spec 31089 30487 31090
subst 30795 30891 30802 31086 31091
subst 30795 30802 30701 30889 31092
refl 30791
law 31094
subst 30794 30790 30701 31093 31095
+ 28844 1
+ 22165 31087
= 31097 31098
spec 25912 28831 25913
spec 31099 30487 31100
subst 30695 30791 30702 31096 31101
subst 30695 30702 30601 30789 31102
refl 30691
law 31104
subst 30694 30690 30601 31103 31105
+ 28845 1
+ 22164 31097
= 31107 31108
spec 25927 28832 25928
spec 31109 30487 31110
subst 30595 30691 30602 31106 31111
subst 30595 30602 30501 30689 31112
refl 30591
law 31114
subst 30594 30590 30501 31113 31115
+ 28846 1
+ 22163 31107
= 31117 31118
spec 25942 28833 25943
spec 31119 30487 31120
subst 30495 30591 30502 31116 31121
subst 30495 30502 28840 30589 31122
+ 28834 1065
+ 28846 22105
= 31125 31117
= 22105 1
+ 1681 1679
+ 1660 31128
+ 1680 31129
+ 1661 31130
* 31131 1
+ 1658 22161
+ 1657 31133
+ 1649 31134
+ 1555 31135
+ 1660 31136
* 31137 5
= 31138 1
* 1661 1
* 31130 1
+ 31140 31141
* 1660 5
* 31136 5
+ 31143 31144
= 31145 1
+ 22022 31141
+ 22039 31144
= 31148 22231
= 31144 1
* 31129 1
+ 28426 31151
* 1555 5
* 31135 5
+ 31153 31154
= 31155 1
+ 22025 31151
+ 22157 31154
= 31158 22284
= 31154 1
* 1660 1
* 31128 1
+ 31161 31162
* 1649 5
* 31134 5
+ 31164 31165
= 31166 1
+ 22027 31162
+ 22158 31165
= 31169 22333
= 31165 1
* 1681 1
* 1679 1
+ 31172 31173
* 1657 5
* 31133 5
+ 31175 31176
= 31177 1
+ 22028 31173
+ 22159 31176
= 31180 22389
= 31176 1
* 1677 1
* 1678 1
+ 31183 31184
* 1658 5
* 22161 5
+ 31186 31187
= 31188 1
+ 22031 31184
+ 22160 31187
= 31191 22464
= 31187 1
* 209 1578
* 198 1577
= 31195 1
* 1232 198
* 1562 1
* 5 687
= 31198 31199
spec 82 209 27838
spec 31200 198 31201
* 619 198
* 694 194
= 31204 1561
refl 31203
law 31206
subst 31205 619 1232 19928 31207
= 1 31204
* 694 1
* 198 56
= 31210 31211
all 28165
spec 83 209 2872
spec 31213 1 31214
spec 31212 198 31215
subst 31209 31203 31194 31216 31207
subst 31196 31203 31197 31208 31217
subst 31196 31197 22032 31202 31218
* 209 687
* 198 686
= 31221 687
refl 31220
law 31223
subst 31222 687 1578 28158 31224
* 22161 1
* 198 695
= 31226 31227
spec 31213 198 31214
spec 31228 1 31229
subst 31193 31220 31194 31225 31230
subst 31193 31194 22032 31219 31231
refl 31190
law 31233
subst 31192 31184 22032 31232 31234
+ 1 31187
= 31188 31236
= 31186 1
* 213 1561
* 209 1614
= 31240 1
* 1242 194
* 1241 1
* 5 619
= 31243 31244
spec 82 213 27838
spec 31245 194 31246
* 610 194
* 609 197
= 31249 1596
refl 31248
law 31251
subst 31250 610 1242 20377 31252
= 1 31249
* 609 1
* 209 56
= 31255 31256
all 31212
spec 83 213 2872
spec 31258 1 31259
spec 31257 194 31260
subst 31254 31248 31239 31261 31252
subst 31241 31248 31242 31253 31262
subst 31241 31242 22031 31247 31263
* 213 695
* 209 700
= 31266 619
refl 31265
law 31268
subst 31267 695 1561 27844 31269
* 1658 1
* 209 707
= 31271 31272
spec 31258 194 31259
spec 31273 1 31274
subst 31238 31265 31239 31270 31275
subst 31238 31239 22031 31264 31276
refl 31185
law 31278
subst 31237 31183 22031 31277 31279
subst 31189 31190 30483 31235 31280
* 31133 1
+ 31271 31226
= 31282 31283
+ 22175 5
* 31285 1
* 22175 1
+ 31287 56
= 31286 31288
all 31289
spec 77 1677 2872
spec 31290 1678 31291
spec 31284 1 31292
subst 31182 31185 30483 31281 31293
refl 31179
law 31295
subst 31181 31173 30483 31294 31296
+ 1 31176
= 31177 31298
= 31175 1
* 210 1596
* 213 1595
= 31302 1
* 1223 197
* 1233 1
* 5 610
= 31305 31306
spec 82 210 27838
spec 31307 197 31308
* 599 197
* 618 193
= 31311 1613
refl 31310
law 31313
subst 31312 599 1223 19021 31314
= 1 31311
* 618 1
* 213 56
= 31317 31318
all 31257
spec 83 210 2872
spec 31320 1 31321
spec 31319 197 31322
subst 31316 31310 31301 31323 31314
subst 31303 31310 31304 31315 31324
subst 31303 31304 22028 31309 31325
* 210 707
* 213 706
= 31328 610
refl 31327
law 31330
subst 31329 707 1596 28567 31331
* 1657 1
* 213 701
= 31333 31334
spec 31320 197 31321
spec 31335 1 31336
subst 31300 31327 31301 31332 31337
subst 31300 31301 22028 31326 31338
refl 31174
law 31340
subst 31299 31172 22028 31339 31341
subst 31178 31179 30484 31297 31342
* 31134 1
+ 31333 31282
= 31344 31345
+ 1603 5
* 31347 1
* 1603 1
+ 31349 56
= 31348 31350
all 31351
spec 77 1681 2872
spec 31352 1679 31353
spec 31346 1 31354
subst 31171 31174 30484 31343 31355
refl 31168
law 31357
subst 31170 31162 30484 31356 31358
+ 1 31165
= 31166 31360
= 31164 1
* 210 1561
* 213 1614
= 31364 1
* 1223 194
spec 31307 194 31308
* 599 194
* 618 197
= 31369 1596
refl 31368
law 31371
subst 31370 599 1223 19021 31372
= 1 31369
spec 31319 194 31322
subst 31374 31368 31363 31375 31372
subst 31365 31368 31366 31373 31376
subst 31365 31366 22027 31367 31377
* 210 695
* 213 700
= 31380 610
refl 31379
law 31382
subst 31381 695 1561 27844 31383
* 1649 1
* 213 707
= 31385 31386
spec 31320 194 31321
spec 31387 1 31388
subst 31362 31379 31363 31384 31389
subst 31362 31363 22027 31378 31390
refl 31163
law 31392
subst 31361 31161 22027 31391 31393
subst 31167 31168 30485 31359 31394
* 31135 1
+ 31385 31344
= 31396 31397
+ 1648 5
* 31399 1
* 1648 1
+ 31401 56
= 31400 31402
all 31403
spec 77 1660 2872
spec 31404 31128 31405
spec 31398 1 31406
subst 31160 31163 30485 31395 31407
refl 31157
law 31409
subst 31159 31151 30485 31408 31410
+ 1 31154
= 31155 31412
= 31153 1
* 214 1613
* 210 1425
= 31416 1
* 1216 193
* 1215 1
* 5 599
= 31419 31420
spec 82 214 27838
spec 31421 193 31422
* 604 193
* 603 513
= 31425 1441
refl 31424
law 31427
subst 31426 604 1216 18788 31428
= 1 31425
all 31319
spec 83 214 2872
spec 31431 1 31432
spec 27651 193 31433
subst 31430 31424 31415 31434 31428
subst 31417 31424 31418 31429 31435
subst 31417 31418 22025 31423 31436
* 210 514
= 31438 599
refl 28427
law 31440
subst 31439 701 1613 28788 31441
* 1555 1
* 210 524
= 31443 31444
spec 31431 193 31432
spec 31445 1 31446
subst 31414 28427 31415 31442 31447
subst 31414 31415 22025 31437 31448
refl 31152
law 31450
subst 31413 28426 22025 31449 31451
subst 31156 31157 30486 31411 31452
* 31136 1
+ 31443 31396
= 31454 31455
+ 1602 5
* 31457 1
* 1602 1
+ 31459 56
= 31458 31460
all 31461
spec 77 1680 2872
spec 31462 31129 31463
spec 31456 1 31464
subst 31150 31152 30486 31453 31465
refl 31147
law 31467
subst 31149 31141 30486 31466 31468
+ 1 31144
= 31145 31470
= 31143 1
* 214 1578
* 210 1577
= 31474 1
* 1216 198
spec 31421 198 31422
* 604 198
* 603 194
= 31479 1561
refl 31478
law 31481
subst 31480 604 1216 18788 31482
= 1 31479
spec 27651 198 31433
subst 31484 31478 31473 31485 31482
subst 31475 31478 31476 31483 31486
subst 31475 31476 22022 31477 31487
* 214 687
* 210 686
= 31490 599
refl 31489
law 31492
subst 31491 687 1578 28158 31493
= 31161 31379
spec 31431 198 31432
spec 31495 1 31496
subst 31472 31489 31473 31494 31497
subst 31472 31473 22022 31488 31498
refl 31142
law 31500
subst 31471 31140 22022 31499 31501
subst 31146 31147 30487 31469 31502
* 31137 1
+ 31161 31454
= 31504 31505
+ 1649 5
* 31507 1
+ 31385 56
= 31508 31509
all 31510
spec 77 1661 2872
spec 31511 31130 31512
spec 31506 1 31513
subst 31139 31142 30487 31503 31514
= 22105 61
= 22006 1
+ 1680 31128
+ 1661 1660
+ 31518 31519
+ 1555 31134
+ 1660 1649
+ 31521 31522
= 31523 1
+ 1661 31129
+ 1680 31525
+ 1555 18678
+ 1555 1
+ 1660 31528
= 31527 31529
+ 1602 8
+ 1602 1
+ 5 31532
= 31531 31533
all 31534
spec 34 1680 2872
spec 31535 1661 31536
spec 31530 31129 31537
+ 31128 31519
+ 1680 31539
+ 31134 31522
+ 1555 31541
= 31542 31528
= 31541 1
+ 1660 1679
+ 1661 31545
+ 1681 31546
+ 1649 31133
+ 1660 31548
+ 1657 31549
= 31550 1
+ 1681 31545
+ 1661 31552
+ 1657 31548
+ 1660 31554
= 31555 18678
+ 1649 1
+ 1657 31557
+ 1657 1
+ 1649 31559
= 31558 31560
+ 1603 8
+ 1603 1
+ 5 31563
= 31562 31564
all 31565
spec 34 1681 2872
spec 31566 1660 31567
spec 31561 1679 31568
refl 31553
law 31570
subst 31556 31552 31129 31569 31571
+ 1657 18678
+ 1660 31559
= 31573 31574
spec 31566 1661 31567
spec 31575 31545 31576
subst 31551 31553 31525 31572 31577
+ 1679 31519
+ 1681 31579
+ 31133 31522
+ 1657 31581
= 31582 31559
= 31581 1
+ 1660 1678
+ 1661 31585
+ 1677 31586
+ 1649 22161
+ 1660 31588
+ 1658 31589
= 31590 1
+ 1677 31585
+ 1661 31592
+ 1658 31588
+ 1660 31594
= 31595 18678
+ 1658 31557
+ 1658 1
+ 1649 31598
= 31597 31599
+ 22175 8
+ 22175 1
+ 5 31602
= 31601 31603
all 31604
spec 34 1677 2872
spec 31605 1660 31606
spec 31600 1678 31607
refl 31593
law 31609
subst 31596 31592 31545 31608 31610
+ 1658 18678
+ 1660 31598
= 31612 31613
spec 31605 1661 31606
spec 31614 31585 31615
subst 31591 31593 31546 31611 31616
+ 1678 31519
+ 1677 31618
+ 22161 31522
+ 1658 31620
= 31621 31598
= 31620 1
+ 1678 1660
+ 1661 31624
+ 22161 1649
+ 1660 31626
= 31627 18678
+ 22161 1
+ 1 22161
= 31629 31630
spec 15 1678 2872
spec 31631 1660 31632
refl 31625
law 31634
subst 31628 31624 31585 31633 31635
+ 22161 18678
+ 1660 31629
= 31637 31638
+ 22558 8
+ 22558 1
+ 5 31641
= 31640 31642
all 31643
spec 34 1678 2872
spec 31644 1661 31645
spec 31639 1660 31646
subst 31623 31625 31586 31636 31647
refl 31619
law 31649
subst 31622 31618 31586 31648 31650
+ 31133 1
+ 1658 31629
= 31652 31653
+ 31285 1
= 31655 31601
all 31656
spec 23 1677 2872
spec 31657 1678 31658
spec 31654 31519 31659
subst 31584 31619 31587 31651 31660
subst 31584 31587 31546 31617 31661
refl 31580
law 31663
subst 31583 31579 31546 31662 31664
+ 31134 1
+ 1657 31652
= 31666 31667
+ 31347 1
= 31669 31562
all 31670
spec 23 1681 2872
spec 31671 1679 31672
spec 31668 31519 31673
subst 31544 31580 31547 31665 31674
subst 31544 31547 31525 31578 31675
refl 31540
law 31677
subst 31543 31539 31525 31676 31678
+ 31521 1
+ 1555 31666
= 31680 31681
+ 31457 1
= 31683 31531
all 31684
spec 23 1680 2872
spec 31685 31128 31686
spec 31682 31519 31687
subst 31524 31540 31526 31679 31688
subst 31524 31526 31131 31538 31689
+ 31518 247
+ 31521 21084
= 31692 31680
= 21084 1
+ 1 1649
= 31557 31695
spec 15 1660 2872
spec 31696 1661 31697
+ 1660 246
+ 1649 245
= 31700 31557
refl 31699
law 31702
subst 31701 246 1661 28014 31703
+ 1 245
= 21084 31705
refl 247
law 31707
subst 31706 245 1660 27687 31708
subst 31694 31699 1662 31704 31709
subst 31694 1662 31519 31698 31710
refl 31691
law 31712
subst 31693 247 31519 31711 31713
+ 1 21084
= 22006 31715
= 22005 1
+ 1682 1679
+ 1555 1657
+ 31719 1
+ 1555 31559
= 31720 31721
spec 31685 1681 31686
spec 31722 1679 31723
+ 1682 254
+ 31719 22004
= 31726 31720
= 22004 1
+ 1678 1677
spec 31631 1677 31632
+ 1678 253
+ 22161 242
= 31732 31629
refl 31731
law 31734
subst 31733 253 1677 27743 31735
+ 1 242
= 22004 31737
refl 254
law 31739
subst 31738 252 1678 28065 31740
subst 31728 31731 31729 31736 31741
subst 31728 31729 1679 31730 31742
refl 31725
law 31744
subst 31727 254 1679 31743 31745
+ 1 22004
= 22005 31747
= 17954 1
+ 1681 1680
+ 1 1657
= 31559 31751
spec 15 1681 2872
spec 31752 1680 31753
+ 1681 250
+ 1657 1158
= 31756 31559
refl 31755
law 31758
subst 31757 250 1680 28729 31759
+ 1 1158
= 17954 31761
refl 251
law 31763
subst 31762 249 1681 28509 31764
subst 31749 31755 31750 31760 31765
subst 31749 31750 1682 31754 31766
refl 255
law 31768
subst 31748 251 1682 31767 31769
subst 31717 31725 31718 31746 31770
subst 31717 31718 31518 31724 31771
refl 256
law 31773
subst 31716 255 31518 31772 31774
subst 31517 31691 31520 31714 31775
subst 31517 31520 31131 31690 31776
refl 1065
law 31778
subst 31516 256 31131 31777 31779
subst 31127 31132 30487 31515 31780
refl 31124
law 31782
subst 31126 1065 30487 31781 31783
+ 1 22105
= 22106 31785
= 22104 1
+ 1668 1667
+ 1670 31788
+ 1652 31789
+ 1671 31790
+ 1651 31791
* 31792 5
+ 1667 21343
+ 1585 31794
+ 1677 31795
+ 1670 31796
+ 1681 31797
* 31798 17
= 31799 1
* 1651 5
* 31791 5
+ 31801 31802
* 1681 17
* 31797 17
+ 31804 31805
= 31806 1
+ 22035 31802
+ 22163 31805
= 31809 22665
= 31805 1
* 1671 5
* 31790 5
+ 31812 31813
* 1670 17
* 31796 17
+ 31815 31816
= 31817 1
+ 22036 31813
+ 22164 31816
= 31820 22789
= 31816 1
* 1652 5
* 31789 5
+ 31823 31824
* 1677 17
* 31795 17
+ 31826 31827
= 31828 1
+ 22038 31824
+ 22165 31827
= 31831 22923
= 31827 1
* 1670 5
* 31788 5
+ 31834 31835
* 1585 17
* 31794 17
+ 31837 31838
= 31839 1
+ 22041 31835
+ 22166 31838
= 31842 23082
= 31838 1
* 1668 5
* 1667 5
+ 31845 31846
* 1667 17
* 21343 17
+ 31848 31849
= 31850 1
+ 22042 31846
+ 22167 31849
= 31853 23258
= 31849 1
* 209 1577
* 198 1559
= 31857 1
* 1241 194
* 1593 1
* 17 687
= 31860 31861
spec 27754 209 27755
spec 31862 194 31863
* 609 194
* 285 197
= 31866 1596
refl 31865
law 31868
subst 31867 609 1241 20383 31869
= 1 31866
* 285 1
* 198 67
= 31872 31873
spec 31213 5 31214
spec 31874 194 31875
subst 31871 31865 31856 31876 31869
subst 31858 31865 31859 31870 31877
subst 31858 31859 22045 31864 31878
* 209 686
* 198 692
= 31881 687
refl 31880
law 31883
subst 31882 686 1577 27761 31884
* 21343 1
* 198 707
= 31886 31887
spec 31213 194 31214
spec 31888 5 31889
subst 31855 31880 31856 31885 31890
subst 31855 31856 22045 31879 31891
refl 31852
law 31893
subst 31854 31846 22045 31892 31894
+ 1 31849
= 31850 31896
= 31848 1
* 213 1562
* 209 1610
= 31900 1
* 1233 198
* 1212 1
* 17 619
= 31903 31904
spec 27754 213 27755
spec 31905 198 31906
* 618 198
* 281 194
= 31909 1561
refl 31908
law 31911
subst 31910 618 1233 19934 31912
= 1 31909
* 281 1
* 209 67
= 31915 31916
spec 31258 5 31259
spec 31917 198 31918
subst 31914 31908 31899 31919 31912
subst 31901 31908 31902 31913 31920
subst 31901 31902 22042 31907 31921
* 213 694
* 209 299
= 31924 619
refl 31923
law 31926
subst 31925 694 1562 28078 31927
* 1667 1
* 209 695
= 31929 31930
spec 31258 198 31259
spec 31931 5 31932
subst 31898 31923 31899 31928 31933
subst 31898 31899 22042 31922 31934
refl 31847
law 31936
subst 31897 31845 22042 31935 31937
subst 31851 31852 28830 31895 31938
* 31794 1
+ 31929 31886
= 31940 31941
+ 21343 5
* 31943 1
+ 31886 56
= 31944 31945
all 31946
spec 77 1668 2872
spec 31947 1667 31948
spec 31942 5 31949
subst 31844 31847 28830 31939 31950
refl 31841
law 31952
subst 31843 31835 28830 31951 31953
+ 1 31838
= 31839 31955
= 31837 1
* 210 1595
* 213 1456
= 31959 1
* 1215 193
* 1221 1
* 17 610
= 31962 31963
spec 27754 210 27755
spec 31964 193 31965
* 603 193
* 295 513
= 31968 1441
refl 31967
law 31970
subst 31969 603 1215 18796 31971
= 1 31968
* 295 1
* 213 67
= 31974 31975
spec 31320 5 31321
spec 31976 193 31977
subst 31973 31967 31958 31978 31971
subst 31960 31967 31961 31972 31979
subst 31960 31961 22041 31966 31980
* 210 706
* 213 533
= 31983 610
refl 31982
law 31985
subst 31984 706 1595 28742 31986
* 1585 1
* 213 524
= 31988 31989
spec 31320 193 31321
spec 31990 5 31991
subst 31957 31982 31958 31987 31992
subst 31957 31958 22041 31981 31993
refl 31836
law 31995
subst 31956 31834 22041 31994 31996
subst 31840 31841 28831 31954 31997
* 31795 1
+ 31988 31940
= 31999 32000
+ 1584 5
* 32002 1
* 1584 1
+ 32004 56
= 32003 32005
all 32006
spec 77 1670 2872
spec 32007 31788 32008
spec 32001 5 32009
subst 31833 31836 28831 31998 32010
refl 31830
law 32012
subst 31832 31824 28831 32011 32013
+ 1 31827
= 31828 32015
= 31826 1
* 210 1562
* 213 1610
= 32019 1
* 1215 198
spec 31964 198 31965
* 603 198
* 295 194
= 32024 1561
refl 32023
law 32026
subst 32025 603 1215 18796 32027
= 1 32024
spec 31976 198 31977
subst 32029 32023 32018 32030 32027
subst 32020 32023 32021 32028 32031
subst 32020 32021 22038 32022 32032
* 210 694
* 213 299
= 32035 610
refl 32034
law 32037
subst 32036 694 1562 28078 32038
= 31183 31265
spec 31320 198 31321
spec 32040 5 32041
subst 32017 32034 32018 32039 32042
subst 32017 32018 22038 32033 32043
refl 31825
law 32045
subst 32016 31823 22038 32044 32046
subst 31829 31830 28832 32014 32047
* 31796 1
+ 31183 31999
= 32049 32050
+ 1658 5
* 32052 1
+ 31271 56
= 32053 32054
all 32055
spec 77 1652 2872
spec 32056 31789 32057
spec 32051 5 32058
subst 31822 31825 28832 32048 32059
refl 31819
law 32061
subst 31821 31813 28832 32060 32062
+ 1 31816
= 31817 32064
= 31815 1
* 214 1614
* 210 1574
= 32068 1
* 1224 197
* 1229 1
* 17 599
= 32071 32072
spec 27754 214 27755
spec 32073 197 32074
* 598 197
* 622 193
= 32077 1613
refl 32076
law 32079
subst 32078 598 1224 19027 32080
= 1 32077
* 622 1
* 210 67
= 32083 32084
spec 31431 5 31432
spec 32085 197 32086
subst 32082 32076 32067 32087 32080
subst 32069 32076 32070 32081 32088
subst 32069 32070 22036 32075 32089
* 214 700
* 210 684
= 32092 599
refl 32091
law 32094
subst 32093 700 1614 28521 32095
* 1670 1
* 210 701
= 32097 32098
spec 31431 197 31432
spec 32099 5 32100
subst 32066 32091 32067 32096 32101
subst 32066 32067 22036 32090 32102
refl 31814
law 32104
subst 32065 31812 22036 32103 32105
subst 31818 31819 28833 32063 32106
* 31797 1
+ 32097 32049
= 32108 32109
+ 1585 5
* 32111 1
+ 31988 56
= 32112 32113
all 32114
spec 77 1671 2872
spec 32115 31790 32116
spec 32110 5 32117
subst 31811 31814 28833 32107 32118
refl 31808
law 32120
subst 31810 31802 28833 32119 32121
+ 1 31805
= 31806 32123
= 31804 1
* 214 1577
* 210 1559
= 32127 1
* 1224 194
spec 32073 194 32074
* 598 194
* 622 197
= 32132 1596
refl 32131
law 32134
subst 32133 598 1224 19027 32135
= 1 32132
spec 32085 194 32086
subst 32137 32131 32126 32138 32135
subst 32128 32131 32129 32136 32139
subst 32128 32129 22035 32130 32140
* 214 686
* 210 692
= 32143 599
refl 32142
law 32145
subst 32144 686 1577 27761 32146
= 31172 31327
spec 31431 194 31432
spec 32148 5 32149
subst 32125 32142 32126 32147 32150
subst 32125 32126 22035 32141 32151
refl 31803
law 32153
subst 32124 31801 22035 32152 32154
subst 31807 31808 28834 32122 32155
* 31798 1
+ 31172 32108
= 32157 32158
+ 1657 5
* 32160 1
+ 31333 56
= 32161 32162
all 32163
spec 77 1651 2872
spec 32164 31791 32165
spec 32159 5 32166
subst 31800 31803 28834 32156 32167
= 22104 21511
= 22009 1
+ 1671 31789
+ 32171 1653
+ 1670 31795
+ 1681 1677
+ 32173 32174
= 32175 1
+ 1651 31790
+ 1671 32177
+ 1681 1
+ 1670 32179
+ 1670 1
+ 1681 32181
= 32180 32182
+ 1585 8
+ 1585 1
+ 5 32185
= 32184 32186
all 32187
spec 34 1671 2872
spec 32188 1651 32189
spec 32183 31790 32190
+ 31789 1653
+ 1671 32192
+ 31795 32174
+ 1670 32194
= 32195 32181
= 32194 1
+ 1652 31788
+ 1651 32198
+ 1670 32199
+ 1677 31794
+ 1681 32201
+ 1585 32202
= 32203 1
+ 1670 32198
+ 1651 32205
+ 1585 32201
+ 1681 32207
= 32208 32179
+ 1677 1
+ 1585 32210
+ 1677 32185
= 32211 32212
+ 1584 8
+ 1584 1
+ 5 32215
= 32214 32216
all 32217
spec 34 1670 2872
spec 32218 1652 32219
spec 32213 31788 32220
refl 32206
law 32222
subst 32209 32205 31790 32221 32223
+ 1585 32179
+ 1681 32185
= 32225 32226
spec 32218 1651 32219
spec 32227 32198 32228
subst 32204 32206 32177 32224 32229
+ 31788 1653
+ 1670 32231
+ 31794 32174
+ 1585 32233
= 32234 32185
= 32233 1
+ 1652 1667
+ 1651 32237
+ 1668 32238
+ 1677 21343
+ 1681 32240
+ 1667 32241
= 32242 1
+ 1668 32237
+ 1651 32244
+ 1667 32240
+ 1681 32246
= 32247 32179
+ 1667 32210
+ 1667 1
+ 1677 32250
= 32249 32251
+ 21343 8
+ 21343 1
+ 5 32254
= 32253 32255
all 32256
spec 34 1668 2872
spec 32257 1652 32258
spec 32252 1667 32259
refl 32245
law 32261
subst 32248 32244 32198 32260 32262
+ 1667 32179
+ 1681 32250
= 32264 32265
spec 32257 1651 32258
spec 32266 32237 32267
subst 32243 32245 32199 32263 32268
+ 1667 1653
+ 1668 32270
+ 21343 32174
+ 1667 32272
= 32273 32250
= 32272 1
+ 1667 1652
+ 1651 32276
+ 21343 1677
+ 1681 32278
= 32279 32179
+ 1 21343
= 32254 32281
spec 15 1667 2872
spec 32282 1652 32283
refl 32277
law 32285
subst 32280 32276 32237 32284 32286
+ 21343 32179
+ 1681 32254
= 32288 32289
+ 23455 8
+ 23455 1
+ 5 32292
= 32291 32293
all 32294
spec 34 1667 2872
spec 32295 1651 32296
spec 32290 1652 32297
subst 32275 32277 32238 32287 32298
refl 32271
law 32300
subst 32274 32270 32238 32299 32301
+ 31794 1
+ 1667 32254
= 32303 32304
+ 31943 1
= 32306 32253
all 32307
spec 23 1668 2872
spec 32308 1667 32309
spec 32305 1653 32310
subst 32236 32271 32239 32302 32311
subst 32236 32239 32199 32269 32312
refl 32232
law 32314
subst 32235 32231 32199 32313 32315
+ 31795 1
+ 1585 32303
= 32317 32318
+ 32002 1
= 32320 32214
all 32321
spec 23 1670 2872
spec 32322 31788 32323
spec 32319 1653 32324
subst 32197 32232 32200 32316 32325
subst 32197 32200 32177 32230 32326
refl 32193
law 32328
subst 32196 32192 32177 32327 32329
+ 32173 1
+ 1670 32317
= 32331 32332
+ 32111 1
= 32334 32184
all 32335
spec 23 1671 2872
spec 32336 31789 32337
spec 32333 1653 32338
subst 32176 32193 32178 32330 32339
subst 32176 32178 31792 32191 32340
+ 32171 230
+ 32173 21086
= 32343 32331
= 21086 1
+ 1652 1651
+ 1 1677
= 32210 32347
spec 15 1652 2872
spec 32348 1651 32349
+ 1652 229
+ 1677 249
= 32352 32210
refl 32351
law 32354
subst 32353 229 1651 27641 32355
+ 1 249
= 21086 32357
refl 230
law 32359
subst 32358 228 1652 27976 32360
subst 32345 32351 32346 32356 32361
subst 32345 32346 1653 32350 32362
refl 32342
law 32364
subst 32344 230 1653 32363 32365
+ 1 21086
= 22009 32367
= 22008 1
+ 1671 1670
+ 32370 31788
+ 1670 1585
+ 32372 1
+ 1670 32185
= 32373 32374
spec 32336 1670 32337
spec 32375 31788 32376
+ 32370 237
+ 32372 21231
= 32379 32373
= 21231 1
spec 32282 1668 32283
+ 1667 236
+ 21343 235
= 32384 32254
refl 32383
law 32386
subst 32385 236 1668 28145 32387
+ 1 235
= 21231 32389
refl 237
law 32391
subst 32390 235 1667 27830 32392
subst 32381 32383 1669 32388 32393
subst 32381 1669 31788 32382 32394
refl 32378
law 32396
subst 32380 237 31788 32395 32397
+ 1 21231
= 22008 32399
= 17950 1
+ 1 1585
= 32185 32402
spec 15 1670 2872
spec 32403 1671 32404
+ 1670 233
+ 1585 232
= 32407 32185
refl 32406
law 32409
subst 32408 233 1671 28554 32410
+ 1 232
= 17950 32412
refl 234
law 32414
subst 32413 232 1670 28775 32415
subst 32401 32406 1672 32411 32416
subst 32401 1672 32370 32405 32417
refl 238
law 32419
subst 32400 234 32370 32418 32420
subst 32369 32378 32371 32398 32421
subst 32369 32371 32171 32377 32422
refl 239
law 32424
subst 32368 238 32171 32423 32425
subst 32170 32342 32172 32366 32426
subst 32170 32172 31792 32341 32427
refl 1064
law 32429
subst 32169 239 31792 32428 32430
subst 31787 31793 28834 32168 32431
refl 1066
law 32433
subst 31786 1064 28834 32432 32434
subst 30482 31124 30488 31784 32435
subst 30482 30488 28840 31123 32436
refl 30479
law 32438
subst 30481 1066 28840 32437 32439
+ 1 22106
= 22107 32441
= 22103 1
+ 22050 22053
+ 22048 32444
+ 22047 32445
+ 22120 32446
+ 22061 22171
+ 22170 32448
+ 22169 32449
+ 22179 32450
= 32451 1
+ 22053 22119
+ 22050 32453
+ 22048 32454
+ 22047 32455
+ 22054 32456
+ 22171 22178
+ 22061 32458
+ 22170 32459
+ 22169 32460
+ 22172 32461
= 32462 1
+ 22054 32455
+ 22047 32464
+ 22172 32460
+ 22169 32466
= 32467 23672
= 32466 1
+ 22054 32454
+ 22048 32470
+ 22172 32459
+ 22170 32472
= 32473 23899
= 32472 1
+ 22054 32453
+ 22050 32476
+ 22172 32458
+ 22061 32478
= 32479 24135
+ 22172 24396
+ 22171 24674
= 32481 32482
spec 24682 22053 24683
spec 32483 22119 32484
refl 32477
law 32486
subst 32480 32476 22121 32485 32487
+ 22172 24135
+ 22061 24674
= 32489 32490
spec 24682 22050 24683
spec 32491 32453 32492
subst 32475 32477 22122 32488 32493
refl 32471
law 32495
subst 32474 32470 22122 32494 32496
+ 22172 23899
+ 22170 24674
= 32498 32499
spec 24682 22048 24683
spec 32500 32454 32501
subst 32469 32471 22123 32497 32502
refl 32465
law 32504
subst 32468 32464 22123 32503 32505
+ 22172 23672
+ 22169 24674
= 32507 32508
spec 24682 22047 24683
spec 32509 32455 32510
subst 32463 32465 22124 32506 32511
+ 22119 32446
+ 22054 32513
+ 22178 32450
+ 22172 32515
= 32516 24674
= 32515 1
+ 22053 22118
+ 22050 32519
+ 22048 32520
+ 22047 32521
+ 22057 32522
+ 22171 22177
+ 22061 32524
+ 22170 32525
+ 22169 32526
+ 22173 32527
= 32528 1
+ 22057 32521
+ 22047 32530
+ 22173 32526
+ 22169 32532
= 32533 23672
= 32532 1
+ 22057 32520
+ 22048 32536
+ 22173 32525
+ 22170 32538
= 32539 23899
= 32538 1
+ 22057 32519
+ 22050 32542
+ 22173 32524
+ 22061 32544
= 32545 24135
+ 22173 24396
+ 22171 24970
= 32547 32548
spec 24978 22053 24979
spec 32549 22118 32550
refl 32543
law 32552
subst 32546 32542 32453 32551 32553
+ 22173 24135
+ 22061 24970
= 32555 32556
spec 24978 22050 24979
spec 32557 32519 32558
subst 32541 32543 32454 32554 32559
refl 32537
law 32561
subst 32540 32536 32454 32560 32562
+ 22173 23899
+ 22170 24970
= 32564 32565
spec 24978 22048 24979
spec 32566 32520 32567
subst 32535 32537 32455 32563 32568
refl 32531
law 32570
subst 32534 32530 32455 32569 32571
+ 22173 23672
+ 22169 24970
= 32573 32574
spec 24978 22047 24979
spec 32575 32521 32576
subst 32529 32531 32456 32572 32577
+ 22118 32446
+ 22057 32579
+ 22177 32450
+ 22173 32581
= 32582 24970
= 32581 1
+ 22053 22060
+ 22050 32585
+ 22048 32586
+ 22047 32587
+ 22059 32588
+ 22171 22176
+ 22061 32590
+ 22170 32591
+ 22169 32592
+ 22174 32593
= 32594 1
+ 22059 32587
+ 22047 32596
+ 22174 32592
+ 22169 32598
= 32599 23672
= 32598 1
+ 22059 32586
+ 22048 32602
+ 22174 32591
+ 22170 32604
= 32605 23899
= 32604 1
+ 22059 32585
+ 22050 32608
+ 22174 32590
+ 22061 32610
= 32611 24135
+ 22174 24396
+ 22171 25291
= 32613 32614
spec 25299 22053 25300
spec 32615 22060 32616
refl 32609
law 32618
subst 32612 32608 32519 32617 32619
+ 22174 24135
+ 22061 25291
= 32621 32622
spec 25299 22050 25300
spec 32623 32585 32624
subst 32607 32609 32520 32620 32625
refl 32603
law 32627
subst 32606 32602 32520 32626 32628
+ 22174 23899
+ 22170 25291
= 32630 32631
spec 25299 22048 25300
spec 32632 32586 32633
subst 32601 32603 32521 32629 32634
refl 32597
law 32636
subst 32600 32596 32521 32635 32637
+ 22174 23672
+ 22169 25291
= 32639 32640
spec 25299 22047 25300
spec 32641 32587 32642
subst 32595 32597 32522 32638 32643
+ 22060 32446
+ 22059 32645
+ 22176 32450
+ 22174 32647
= 32648 25291
= 32647 1
+ 22060 32445
+ 22047 32651
+ 22176 32449
+ 22169 32653
= 32654 23672
= 32653 1
+ 22060 32444
+ 22048 32657
+ 22176 32448
+ 22170 32659
= 32660 23899
= 32659 1
+ 22060 22053
+ 22050 32663
+ 22176 22171
+ 22061 32665
= 32666 24135
spec 30335 22053 30336
refl 32664
law 32669
subst 32667 32663 32585 32668 32670
+ 22176 24135
+ 22061 25579
= 32672 32673
spec 25587 22050 25588
spec 32674 22053 32675
subst 32662 32664 32586 32671 32676
refl 32658
law 32678
subst 32661 32657 32586 32677 32679
+ 22176 23899
+ 22170 25579
= 32681 32682
spec 25587 22048 25588
spec 32683 32444 32684
subst 32656 32658 32587 32680 32685
refl 32652
law 32687
subst 32655 32651 32587 32686 32688
+ 22176 23672
+ 22169 25579
= 32690 32691
spec 25587 22047 25588
spec 32692 32445 32693
subst 32650 32652 32588 32689 32694
refl 32646
law 32696
subst 32649 32645 32588 32695 32697
spec 25758 32446 25764
subst 32584 32646 32589 32698 32699
subst 32584 32589 32522 32644 32700
refl 32580
law 32702
subst 32583 32579 32522 32701 32703
spec 25773 32446 25779
subst 32518 32580 32523 32704 32705
subst 32518 32523 32456 32578 32706
refl 32514
law 32708
subst 32517 32513 32456 32707 32709
spec 25788 32446 25794
subst 32452 32514 32457 32710 32711
subst 32452 32457 22124 32512 32712
+ 22120 1062
+ 22179 22102
= 32715 25786
= 22102 1
+ 1649 1648
+ 1652 32718
+ 1651 32719
* 32720 17
+ 1648 2288
+ 1677 32722
+ 1681 32723
* 32724 94
= 32725 1
* 1651 17
* 32719 17
+ 32727 32728
* 1681 94
* 32723 94
+ 32730 32731
= 32732 1
+ 22047 32728
+ 22169 32731
= 32735 23672
= 32731 1
* 1652 17
* 32718 17
+ 32738 32739
* 1677 94
* 32722 94
+ 32741 32742
= 32743 1
+ 22048 32739
+ 22170 32742
= 32746 23899
= 32742 1
* 1649 17
* 1648 17
+ 32749 32750
* 1648 94
* 2288 94
+ 32752 32753
= 32754 1
+ 22050 32750
+ 22061 32753
= 32757 24135
= 32753 1
* 209 1574
* 198 1474
= 32761 1
* 1212 193
* 1611 1
* 94 687
= 32764 32765
spec 27698 209 27699
spec 32766 193 32767
* 281 193
* 298 513
= 32770 1441
refl 32769
law 32772
subst 32771 281 1212 18815 32773
= 1 32770
* 298 1
* 198 874
= 32776 32777
spec 31213 17 31214
spec 32778 193 32779
subst 32775 32769 32760 32780 32773
subst 32762 32769 32763 32774 32781
subst 32762 32763 22053 32768 32782
* 209 684
* 198 541
= 32785 687
refl 32784
law 32787
subst 32786 684 1574 28691 32788
* 2288 1
* 198 524
= 32790 32791
spec 31213 193 31214
spec 32792 17 32793
subst 32759 32784 32760 32789 32794
subst 32759 32760 22053 32783 32795
refl 32756
law 32797
subst 32758 32750 22053 32796 32798
+ 1 32753
= 32754 32800
= 32752 1
* 213 1559
* 209 1558
= 32804 1
* 1221 197
* 1220 1
* 94 619
= 32807 32808
spec 27698 213 27699
spec 32809 197 32810
* 295 197
* 294 193
= 32813 1613
refl 32812
law 32815
subst 32814 295 1221 19042 32816
= 1 32813
* 294 1
* 209 874
= 32819 32820
spec 31258 17 31259
spec 32821 197 32822
subst 32818 32812 32803 32823 32816
subst 32805 32812 32806 32817 32824
subst 32805 32806 22050 32811 32825
* 213 692
* 209 691
= 32828 619
refl 32827
law 32830
subst 32829 692 1559 28472 32831
* 209 701
= 31401 32833
spec 31258 197 31259
spec 32834 17 32835
subst 32802 32827 32803 32832 32836
subst 32802 32803 22050 32826 32837
refl 32751
law 32839
subst 32801 32749 22050 32838 32840
subst 32755 32756 32444 32799 32841
* 32722 1
+ 31401 32790
= 32843 32844
+ 2288 5
* 32846 1
+ 32790 56
= 32847 32848
all 32849
spec 77 1649 2872
spec 32850 1648 32851
spec 32845 17 32852
subst 32748 32751 32444 32842 32853
refl 32745
law 32855
subst 32747 32739 32444 32854 32856
+ 1 32742
= 32743 32858
= 32741 1
* 210 1593
* 213 1592
= 32862 1
* 1229 198
* 1213 1
* 94 610
= 32865 32866
spec 27698 210 27699
spec 32867 198 32868
* 622 198
* 280 194
= 32871 1561
refl 32870
law 32873
subst 32872 622 1229 19902 32874
= 1 32871
* 280 1
* 213 874
= 32877 32878
spec 31320 17 31321
spec 32879 198 32880
subst 32876 32870 32861 32881 32874
subst 32863 32870 32864 32875 32882
subst 32863 32864 22048 32869 32883
* 210 285
* 213 284
= 32886 610
refl 32885
law 32888
subst 32887 285 1593 28027 32889
spec 32040 17 32041
subst 32860 32885 32861 32890 32891
subst 32860 32861 22048 32884 32892
refl 32740
law 32894
subst 32859 32738 22048 32893 32895
subst 32744 32745 32445 32857 32896
* 32723 1
+ 31183 32843
= 32898 32899
spec 32056 32718 32057
spec 32900 17 32901
subst 32737 32740 32445 32897 32902
refl 32734
law 32904
subst 32736 32728 32445 32903 32905
+ 1 32731
= 32732 32907
= 32730 1
* 214 1610
* 210 1575
= 32911 1
* 1239 194
* 1238 1
* 94 599
= 32914 32915
spec 27698 214 27699
spec 32916 194 32917
* 613 194
* 612 197
= 32920 1596
refl 32919
law 32922
subst 32921 613 1239 20356 32923
= 1 32920
* 612 1
* 210 874
= 32926 32927
spec 31431 17 31432
spec 32928 194 32929
subst 32925 32919 32910 32930 32923
subst 32912 32919 32913 32924 32931
subst 32912 32913 22047 32918 32932
* 214 299
* 210 683
= 32935 599
refl 32934
law 32937
subst 32936 299 1610 27705 32938
spec 32148 17 32149
subst 32909 32934 32910 32939 32940
subst 32909 32910 22047 32933 32941
refl 32729
law 32943
subst 32908 32727 22047 32942 32944
subst 32733 32734 32446 32906 32945
* 32724 1
+ 31172 32898
= 32947 32948
spec 32164 32719 32165
spec 32949 17 32950
subst 32726 32729 32446 32946 32951
= 22102 21573
= 21996 1
+ 32718 1653
+ 32722 32174
= 32956 1
+ 1652 1648
+ 1651 32958
+ 1649 32959
+ 1677 2288
+ 1681 32961
+ 1648 32962
= 32963 1
+ 1649 32958
+ 1651 32965
+ 1648 32961
+ 1681 32967
= 32968 32179
+ 1648 32210
+ 1648 1
+ 1677 32971
= 32970 32972
+ 2288 8
+ 2288 1
+ 5 32975
= 32974 32976
all 32977
spec 34 1649 2872
spec 32978 1652 32979
spec 32973 1648 32980
refl 32966
law 32982
subst 32969 32965 32719 32981 32983
+ 1648 32179
+ 1681 32971
= 32985 32986
spec 32978 1651 32979
spec 32987 32958 32988
subst 32964 32966 32720 32984 32989
+ 1648 1653
+ 1649 32991
+ 2288 32174
+ 1648 32993
= 32994 32971
= 32993 1
+ 1648 1652
+ 1651 32997
+ 2288 1677
+ 1681 32999
= 33000 32179
+ 1 2288
= 32975 33002
spec 15 1648 2872
spec 33003 1652 33004
refl 32998
law 33006
subst 33001 32997 32958 33005 33007
+ 2288 32179
+ 1681 32975
= 33009 33010
+ 2287 8
+ 2287 1
+ 5 33013
= 33012 33014
all 33015
spec 34 1648 2872
spec 33016 1651 33017
spec 33011 1652 33018
subst 32996 32998 32959 33008 33019
refl 32992
law 33021
subst 32995 32991 32959 33020 33022
+ 32722 1
+ 1648 32975
= 33024 33025
+ 32846 1
= 33027 32974
all 33028
spec 23 1649 2872
spec 33029 1648 33030
spec 33026 1653 33031
subst 32957 32992 32960 33023 33032
subst 32957 32960 32720 32990 33033
+ 32718 230
+ 32722 21086
= 33036 33024
refl 33035
law 33038
subst 33037 230 1653 32363 33039
= 21996 32367
= 21110 1
spec 33003 1649 33004
+ 1648 226
+ 2288 225
= 33045 32975
refl 33044
law 33047
subst 33046 226 1649 28421 33048
+ 1 225
= 21110 33050
refl 227
law 33052
subst 33051 225 1648 28639 33053
subst 33042 33044 1650 33049 33054
subst 33042 1650 32718 33043 33055
refl 231
law 33057
subst 33041 227 32718 33056 33058
subst 32954 33035 32955 33040 33059
subst 32954 32955 32720 33034 33060
refl 1062
law 33062
subst 32953 231 32720 33061 33063
subst 32717 32721 32446 32952 33064
refl 32714
law 33066
subst 32716 1062 32446 33065 33067
+ 1 22102
= 22103 33069
= 22101 1
+ 1660 1659
+ 1661 33072
* 33073 94
+ 1603 22175
+ 1649 33075
+ 1660 33076
* 33077 214
= 33078 1
* 1661 94
* 33072 94
+ 33080 33081
* 1660 214
* 33076 214
+ 33083 33084
= 33085 1
+ 22054 33081
+ 22172 33084
= 33088 24674
= 33084 1
* 1660 94
* 1659 94
+ 33091 33092
* 1649 214
* 33075 214
+ 33094 33095
= 33096 1
+ 22057 33092
+ 22173 33095
= 33099 24970
= 33095 1
* 1657 94
* 1658 94
+ 33102 33103
* 1603 214
* 22175 214
+ 33105 33106
= 33107 1
+ 22059 33103
+ 22174 33106
= 33110 25291
= 33106 1
* 209 1575
* 198 1680
= 33114 1
* 1220 197
= 31140 31489
spec 27652 209 27653
spec 33117 197 33118
* 294 197
* 246 193
= 33121 1613
refl 33120
law 33123
subst 33122 294 1220 19048 33124
= 1 33121
* 246 1
* 198 604
= 33127 33128
spec 31213 94 31214
spec 33129 197 33130
subst 33126 33120 33113 33131 33124
subst 33115 33120 33116 33125 33132
subst 33115 33116 22060 33119 33133
* 209 683
* 198 250
= 33136 687
refl 33135
law 33138
subst 33137 683 1575 28433 33139
* 198 701
= 31287 33141
spec 31213 197 31214
spec 33142 94 33143
subst 33112 33135 33113 33140 33144
subst 33112 33113 22060 33134 33145
refl 33109
law 33147
subst 33111 33103 22060 33146 33148
+ 1 33106
= 33107 33150
= 33105 1
* 213 1558
* 209 1571
= 33154 1
* 1213 193
* 18389 1
* 214 619
= 33157 33158
spec 27652 213 27653
spec 33159 193 33160
* 280 193
* 302 513
= 33163 1441
refl 33162
law 33165
subst 33164 280 1213 18823 33166
= 1 33163
* 302 1
* 209 604
= 33169 33170
spec 31258 94 31259
spec 33171 193 33172
subst 33168 33162 33153 33173 33166
subst 33155 33162 33156 33167 33174
subst 33155 33156 22059 33161 33175
* 213 691
* 209 1167
= 33178 619
refl 33177
law 33180
subst 33179 691 1558 28652 33181
* 209 524
= 31349 33183
spec 31258 193 31259
spec 33184 94 33185
subst 33152 33177 33153 33182 33186
subst 33152 33153 22059 33176 33187
refl 33104
law 33189
subst 33151 33102 22059 33188 33190
subst 33108 33109 22118 33149 33191
* 33075 1
+ 31349 31287
= 33193 33194
+ 2279 5
* 33196 1
* 2279 1
+ 33198 56
= 33197 33199
all 33200
spec 77 1657 2872
spec 33201 1658 33202
spec 33195 94 33203
subst 33101 33104 22118 33192 33204
refl 33098
law 33206
subst 33100 33092 22118 33205 33207
+ 1 33095
= 33096 33209
= 33094 1
* 210 1592
* 213 1671
= 33213 1
* 1238 194
* 19093 1
* 214 610
= 33216 33217
spec 27652 210 27653
spec 33218 194 33219
* 612 194
* 288 197
= 33222 1596
refl 33221
law 33224
subst 33223 612 1238 20362 33225
= 1 33222
* 288 1
* 213 604
= 33228 33229
spec 31320 94 31321
spec 33230 194 33231
subst 33227 33221 33212 33232 33225
subst 33214 33221 33215 33226 33233
subst 33214 33215 22057 33220 33234
* 210 284
* 213 233
= 33237 610
refl 33236
law 33239
subst 33238 284 1592 27659 33240
spec 31387 94 31388
subst 33211 33236 33212 33241 33242
subst 33211 33212 22057 33235 33243
refl 33093
law 33245
subst 33210 33091 22057 33244 33246
subst 33097 33098 22119 33208 33247
* 33076 1
+ 31385 33193
= 33249 33250
spec 31404 1659 31405
spec 33251 94 33252
subst 33090 33093 22119 33248 33253
refl 33087
law 33255
subst 33089 33081 22119 33254 33256
+ 1 33084
= 33085 33258
= 33083 1
* 214 1611
* 210 1651
= 33262 1
* 1230 198
* 19070 1
* 214 599
= 33265 33266
spec 27652 214 27653
spec 33267 198 33268
* 621 198
* 19089 194
= 33271 1561
refl 33270
law 33273
subst 33272 621 1230 19908 33274
= 1 33271
* 19089 1
* 210 604
= 33277 33278
spec 31431 94 31432
spec 33279 198 33280
subst 33276 33270 33261 33281 33274
subst 33263 33270 33264 33275 33282
subst 33263 33264 22054 33269 33283
* 214 298
* 210 229
= 33286 599
refl 33285
law 33288
subst 33287 298 1611 27989 33289
spec 31495 94 31496
subst 33260 33285 33261 33290 33291
subst 33260 33261 22054 33284 33292
refl 33082
law 33294
subst 33259 33080 22054 33293 33295
subst 33086 33087 22120 33257 33296
* 33077 1
+ 31161 33249
= 33298 33299
spec 31511 33072 31512
spec 33300 94 33301
subst 33079 33082 22120 33297 33302
= 22101 1216
= 22000 1
+ 1659 31519
+ 33075 31522
= 33307 1
+ 1660 1658
+ 1661 33309
+ 1657 33310
+ 1649 22175
+ 1660 33312
+ 1603 33313
= 33314 1
+ 1657 33309
+ 1661 33316
+ 1603 33312
+ 1660 33318
= 33319 18678
+ 1603 31557
+ 1649 31563
= 33321 33322
+ 2279 8
+ 2279 1
+ 5 33325
= 33324 33326
all 33327
spec 34 1657 2872
spec 33328 1660 33329
spec 33323 1658 33330
refl 33317
law 33332
subst 33320 33316 33072 33331 33333
+ 1603 18678
+ 1660 31563
= 33335 33336
spec 33328 1661 33329
spec 33337 33309 33338
subst 33315 33317 33073 33334 33339
+ 1658 31519
+ 1657 33341
+ 22175 31522
+ 1603 33343
= 33344 31563
= 33343 1
+ 1658 1660
+ 1661 33347
+ 22175 1649
+ 1660 33349
= 33350 18678
+ 1 22175
= 31602 33352
spec 15 1658 2872
spec 33353 1660 33354
refl 33348
law 33356
subst 33351 33347 33309 33355 33357
+ 22175 18678
+ 1660 31602
= 33359 33360
+ 2280 8
+ 2280 1
+ 5 33363
= 33362 33364
all 33365
spec 34 1658 2872
spec 33366 1661 33367
spec 33361 1660 33368
subst 33346 33348 33310 33358 33369
refl 33342
law 33371
subst 33345 33341 33310 33370 33372
+ 33075 1
+ 1603 31602
= 33374 33375
+ 33196 1
= 33377 33324
all 33378
spec 23 1657 2872
spec 33379 1658 33380
spec 33376 31519 33381
subst 33308 33342 33311 33373 33382
subst 33308 33311 33073 33340 33383
+ 1659 247
+ 33075 21084
= 33386 33374
refl 33385
law 33388
subst 33387 247 31519 31711 33389
= 22000 31715
= 21999 1
+ 1658 1657
spec 33353 1657 33354
+ 1658 243
+ 22175 1184
= 33396 31602
refl 33395
law 33398
subst 33397 243 1657 28679 33399
+ 1 1184
= 21999 33401
refl 244
law 33403
subst 33402 242 1658 28460 33404
subst 33392 33395 33393 33400 33405
subst 33392 33393 1659 33394 33406
refl 248
law 33408
subst 33391 244 1659 33407 33409
subst 33305 33385 33306 33390 33410
subst 33305 33306 33073 33384 33411
refl 1061
law 33413
subst 33304 248 33073 33412 33414
subst 33071 33074 22120 33303 33415
refl 1063
law 33417
subst 33070 1061 22120 33416 33418
subst 32443 32714 32447 33068 33419
subst 32443 32447 22124 32713 33420
refl 1067
law 33422
subst 32442 1063 22124 33421 33423
subst 28829 30479 28841 32440 33424
subst 28829 28841 22136 30478 33425
refl 1075
law 33427
subst 28828 1067 22136 33426 33428
subst 22117 26038 22156 28826 33429
subst 22117 22156 22100 26037 33430
subst 22116 1075 22100 33431 33428
+ 22155 22136
+ 22224 22195
= 33434 1
+ 22022 22098
+ 22023 33436
+ 22040 22231
+ 22039 22280
= 33438 33439
+ 22051 8
+ 5 23080
= 33441 33442
all 33443
spec 34 22023 2872
spec 33444 22022 33445
spec 33440 22098 33446
+ 22154 22136
+ 22023 33448
+ 22223 22195
+ 22040 33450
= 33451 22280
= 33450 1
+ 22022 22097
+ 22024 33454
+ 22041 22231
+ 22039 22282
= 33456 33457
spec 26087 22022 26088
spec 33458 22097 33459
+ 22153 22136
+ 22024 33461
+ 22222 22195
+ 22041 33463
= 33464 22282
= 33463 1
+ 22025 22095
+ 22022 33467
+ 22026 33468
+ 22157 22270
+ 22039 33470
+ 22043 33471
= 33472 1
+ 22026 33467
+ 22022 33474
+ 22043 33470
+ 22039 33476
= 33477 22231
+ 22043 22284
+ 22157 22331
= 33479 33480
spec 27205 22025 27206
spec 33481 22095 33482
refl 33475
law 33484
subst 33478 33474 22097 33483 33485
+ 22043 22231
+ 22039 22331
= 33487 33488
spec 27205 22022 27206
spec 33489 33467 33490
subst 33473 33475 33454 33486 33491
+ 22152 22136
+ 22026 33493
+ 22221 22195
+ 22043 33495
= 33496 22331
= 33495 1
+ 22028 22092
+ 22027 33499
+ 22025 33500
+ 22022 33501
+ 22029 33502
+ 22159 22267
+ 22158 33504
+ 22157 33505
+ 22039 33506
+ 22196 33507
= 33508 1
+ 22029 33501
+ 22022 33510
+ 22196 33506
+ 22039 33512
= 33513 22231
= 33512 1
+ 22029 33500
+ 22025 33516
+ 22196 33505
+ 22157 33518
= 33519 22284
= 33518 1
+ 22029 33499
+ 22027 33522
+ 22196 33504
+ 22158 33524
= 33525 22333
+ 22196 22389
+ 22159 22460
= 33527 33528
spec 26117 22028 26118
spec 33529 22092 33530
refl 33523
law 33532
subst 33526 33522 22094 33531 33533
+ 22196 22333
+ 22158 22460
= 33535 33536
spec 26117 22027 26118
spec 33537 33499 33538
subst 33521 33523 22095 33534 33539
refl 33517
law 33541
subst 33520 33516 22095 33540 33542
+ 22196 22284
+ 22157 22460
= 33544 33545
spec 26117 22025 26118
spec 33546 33500 33547
subst 33515 33517 33467 33543 33548
refl 33511
law 33550
subst 33514 33510 33467 33549 33551
+ 22196 22231
+ 22039 22460
= 33553 33554
spec 26117 22022 26118
spec 33555 33501 33556
subst 33509 33511 33468 33552 33557
+ 22151 22136
+ 22029 33559
+ 22220 22195
+ 22196 33561
= 33562 22460
= 33561 1
+ 22028 22091
+ 22027 33565
+ 22025 33566
+ 22022 33567
+ 22030 33568
+ 22159 22266
+ 22158 33570
+ 22157 33571
+ 22039 33572
+ 22045 33573
= 33574 1
+ 22030 33567
+ 22022 33576
+ 22045 33572
+ 22039 33578
= 33579 22231
= 33578 1
+ 22030 33566
+ 22025 33582
+ 22045 33571
+ 22157 33584
= 33585 22284
= 33584 1
+ 22030 33565
+ 22027 33588
+ 22045 33570
+ 22158 33590
= 33591 22333
+ 22045 22389
+ 22159 22462
= 33593 33594
spec 27223 22028 27224
spec 33595 22091 33596
refl 33589
law 33598
subst 33592 33588 33499 33597 33599
+ 22045 22333
+ 22158 22462
= 33601 33602
spec 27223 22027 27224
spec 33603 33565 33604
subst 33587 33589 33500 33600 33605
refl 33583
law 33607
subst 33586 33582 33500 33606 33608
+ 22045 22284
+ 22157 22462
= 33610 33611
spec 27223 22025 27224
spec 33612 33566 33613
subst 33581 33583 33501 33609 33614
refl 33577
law 33616
subst 33580 33576 33501 33615 33617
+ 22045 22231
+ 22039 22462
= 33619 33620
spec 27223 22022 27224
spec 33621 33567 33622
subst 33575 33577 33502 33618 33623
+ 22150 22136
+ 22030 33625
+ 22219 22195
+ 22045 33627
= 33628 22462
= 33627 1
+ 22032 22088
+ 22031 33631
+ 22028 33632
+ 22027 33633
+ 22025 33634
+ 22022 33635
+ 22033 33636
+ 22162 22263
+ 22160 33638
+ 22159 33639
+ 22158 33640
+ 22157 33641
+ 22039 33642
+ 22197 33643
= 33644 1
+ 22033 33635
+ 22022 33646
+ 22197 33642
+ 22039 33648
= 33649 22231
= 33648 1
+ 22033 33634
+ 22025 33652
+ 22197 33641
+ 22157 33654
= 33655 22284
= 33654 1
+ 22033 33633
+ 22027 33658
+ 22197 33640
+ 22158 33660
= 33661 22333
= 33660 1
+ 22033 33632
+ 22028 33664
+ 22197 33639
+ 22159 33666
= 33667 22389
= 33666 1
+ 22033 33631
+ 22031 33670
+ 22197 33638
+ 22160 33672
= 33673 22464
+ 22197 22555
+ 22162 22661
= 33675 33676
* 17 23455
+ 33678 8
+ 33678 1
+ 5 33680
= 33679 33681
all 33682
spec 34 22033 2872
spec 33683 22032 33684
spec 33677 22088 33685
refl 33671
law 33687
subst 33674 33670 22090 33686 33688
+ 22197 22464
+ 22160 22661
= 33690 33691
spec 33683 22031 33684
spec 33692 33631 33693
subst 33669 33671 22091 33689 33694
refl 33665
law 33696
subst 33668 33664 22091 33695 33697
+ 22197 22389
+ 22159 22661
= 33699 33700
spec 33683 22028 33684
spec 33701 33632 33702
subst 33663 33665 33565 33698 33703
refl 33659
law 33705
subst 33662 33658 33565 33704 33706
+ 22197 22333
+ 22158 22661
= 33708 33709
spec 33683 22027 33684
spec 33710 33633 33711
subst 33657 33659 33566 33707 33712
refl 33653
law 33714
subst 33656 33652 33566 33713 33715
+ 22197 22284
+ 22157 22661
= 33717 33718
spec 33683 22025 33684
spec 33719 33634 33720
subst 33651 33653 33567 33716 33721
refl 33647
law 33723
subst 33650 33646 33567 33722 33724
+ 22197 22231
+ 22039 22661
= 33726 33727
spec 33683 22022 33684
spec 33728 33635 33729
subst 33645 33647 33568 33725 33730
+ 22149 22136
+ 22033 33732
+ 22218 22195
+ 22197 33734
= 33735 22661
= 33734 1
+ 22032 22087
+ 22031 33738
+ 22028 33739
+ 22027 33740
+ 22025 33741
+ 22022 33742
+ 22034 33743
+ 22162 22262
+ 22160 33745
+ 22159 33746
+ 22158 33747
+ 22157 33748
+ 22039 33749
+ 22049 33750
= 33751 1
+ 22034 33742
+ 22022 33753
+ 22049 33749
+ 22039 33755
= 33756 22231
= 33755 1
+ 22034 33741
+ 22025 33759
+ 22049 33748
+ 22157 33761
= 33762 22284
= 33761 1
+ 22034 33740
+ 22027 33765
+ 22049 33747
+ 22158 33767
= 33768 22333
= 33767 1
+ 22034 33739
+ 22028 33771
+ 22049 33746
+ 22159 33773
= 33774 22389
= 33773 1
+ 22034 33738
+ 22031 33777
+ 22049 33745
+ 22160 33779
= 33780 22464
+ 22049 22555
+ 22162 22663
= 33782 33783
spec 27251 22032 27252
spec 33784 22087 33785
refl 33778
law 33787
subst 33781 33777 33631 33786 33788
+ 22049 22464
+ 22160 22663
= 33790 33791
spec 27251 22031 27252
spec 33792 33738 33793
subst 33776 33778 33632 33789 33794
refl 33772
law 33796
subst 33775 33771 33632 33795 33797
+ 22049 22389
+ 22159 22663
= 33799 33800
spec 27251 22028 27252
spec 33801 33739 33802
subst 33770 33772 33633 33798 33803
refl 33766
law 33805
subst 33769 33765 33633 33804 33806
+ 22049 22333
+ 22158 22663
= 33808 33809
spec 27251 22027 27252
spec 33810 33740 33811
subst 33764 33766 33634 33807 33812
refl 33760
law 33814
subst 33763 33759 33634 33813 33815
+ 22049 22284
+ 22157 22663
= 33817 33818
spec 27251 22025 27252
spec 33819 33741 33820
subst 33758 33760 33635 33816 33821
refl 33754
law 33823
subst 33757 33753 33635 33822 33824
+ 22049 22231
+ 22039 22663
= 33826 33827
spec 27251 22022 27252
spec 33828 33742 33829
subst 33752 33754 33636 33825 33830
+ 22148 22136
+ 22034 33832
+ 22217 22195
+ 22049 33834
= 33835 22663
= 33834 1
+ 22036 22084
+ 22035 33838
+ 22032 33839
+ 22031 33840
+ 22028 33841
+ 22027 33842
+ 22025 33843
+ 22022 33844
+ 22037 33845
+ 22164 22259
+ 22163 33847
+ 22162 33848
+ 22160 33849
+ 22159 33850
+ 22158 33851
+ 22157 33852
+ 22039 33853
+ 22198 33854
= 33855 1
+ 22037 33844
+ 22022 33857
+ 22198 33853
+ 22039 33859
= 33860 22231
= 33859 1
+ 22037 33843
+ 22025 33863
+ 22198 33852
+ 22157 33865
= 33866 22284
= 33865 1
+ 22037 33842
+ 22027 33869
+ 22198 33851
+ 22158 33871
= 33872 22333
= 33871 1
+ 22037 33841
+ 22028 33875
+ 22198 33850
+ 22159 33877
= 33878 22389
= 33877 1
+ 22037 33840
+ 22031 33881
+ 22198 33849
+ 22160 33883
= 33884 22464
= 33883 1
+ 22037 33839
+ 22032 33887
+ 22198 33848
+ 22162 33889
= 33890 22555
= 33889 1
+ 22037 33838
+ 22035 33893
+ 22198 33847
+ 22163 33895
= 33896 22665
+ 22198 22789
+ 22164 22921
= 33898 33899
spec 26180 22036 26181
spec 33900 22084 33901
refl 33894
law 33903
subst 33897 33893 22086 33902 33904
+ 22198 22665
+ 22163 22921
= 33906 33907
spec 26180 22035 26181
spec 33908 33838 33909
subst 33892 33894 22087 33905 33910
refl 33888
law 33912
subst 33891 33887 22087 33911 33913
+ 22198 22555
+ 22162 22921
= 33915 33916
spec 26180 22032 26181
spec 33917 33839 33918
subst 33886 33888 33738 33914 33919
refl 33882
law 33921
subst 33885 33881 33738 33920 33922
+ 22198 22464
+ 22160 22921
= 33924 33925
spec 26180 22031 26181
spec 33926 33840 33927
subst 33880 33882 33739 33923 33928
refl 33876
law 33930
subst 33879 33875 33739 33929 33931
+ 22198 22389
+ 22159 22921
= 33933 33934
spec 26180 22028 26181
spec 33935 33841 33936
subst 33874 33876 33740 33932 33937
refl 33870
law 33939
subst 33873 33869 33740 33938 33940
+ 22198 22333
+ 22158 22921
= 33942 33943
spec 26180 22027 26181
spec 33944 33842 33945
subst 33868 33870 33741 33941 33946
refl 33864
law 33948
subst 33867 33863 33741 33947 33949
+ 22198 22284
+ 22157 22921
= 33951 33952
spec 26180 22025 26181
spec 33953 33843 33954
subst 33862 33864 33742 33950 33955
refl 33858
law 33957
subst 33861 33857 33742 33956 33958
+ 22198 22231
+ 22039 22921
= 33960 33961
spec 26180 22022 26181
spec 33962 33844 33963
subst 33856 33858 33743 33959 33964
+ 22147 22136
+ 22037 33966
+ 22216 22195
+ 22198 33968
= 33969 22921
= 33968 1
+ 22038 22082
+ 22036 33972
+ 22035 33973
+ 22032 33974
+ 22031 33975
+ 22028 33976
+ 22027 33977
+ 22025 33978
+ 22022 33979
+ 22039 33980
+ 22165 22257
+ 22164 33982
+ 22163 33983
+ 22162 33984
+ 22160 33985
+ 22159 33986
+ 22158 33987
+ 22157 33988
+ 22039 33989
+ 22050 33990
= 33991 1
+ 22039 33979
+ 22022 33993
+ 22050 33989
+ 22039 33995
= 33996 22231
= 33995 1
+ 22039 33978
+ 22025 33999
+ 22050 33988
+ 22157 34001
= 34002 22284
= 34001 1
+ 22039 33977
+ 22027 34005
+ 22050 33987
+ 22158 34007
= 34008 22333
= 34007 1
+ 22039 33976
+ 22028 34011
+ 22050 33986
+ 22159 34013
= 34014 22389
= 34013 1
+ 22039 33975
+ 22031 34017
+ 22050 33985
+ 22160 34019
= 34020 22464
= 34019 1
+ 22039 33974
+ 22032 34023
+ 22050 33984
+ 22162 34025
= 34026 22555
= 34025 1
+ 22039 33973
+ 22035 34029
+ 22050 33983
+ 22163 34031
= 34032 22665
= 34031 1
+ 22039 33972
+ 22036 34035
+ 22050 33982
+ 22164 34037
= 34038 22789
+ 22050 22923
+ 22165 23078
= 34040 34041
+ 22061 8
+ 5 24135
= 34043 34044
all 34045
spec 34 22039 2872
spec 34046 22038 34047
spec 34042 22082 34048
refl 34036
law 34050
subst 34039 34035 22084 34049 34051
+ 22050 22789
+ 22164 23078
= 34053 34054
spec 34046 22036 34047
spec 34055 33972 34056
subst 34034 34036 33838 34052 34057
refl 34030
law 34059
subst 34033 34029 33838 34058 34060
+ 22050 22665
+ 22163 23078
= 34062 34063
spec 34046 22035 34047
spec 34064 33973 34065
subst 34028 34030 33839 34061 34066
refl 34024
law 34068
subst 34027 34023 33839 34067 34069
+ 22050 22555
+ 22162 23078
= 34071 34072
spec 34046 22032 34047
spec 34073 33974 34074
subst 34022 34024 33840 34070 34075
refl 34018
law 34077
subst 34021 34017 33840 34076 34078
+ 22050 22464
+ 22160 23078
= 34080 34081
spec 34046 22031 34047
spec 34082 33975 34083
subst 34016 34018 33841 34079 34084
refl 34012
law 34086
subst 34015 34011 33841 34085 34087
+ 22050 22389
+ 22159 23078
= 34089 34090
spec 34046 22028 34047
spec 34091 33976 34092
subst 34010 34012 33842 34088 34093
refl 34006
law 34095
subst 34009 34005 33842 34094 34096
+ 22050 22333
+ 22158 23078
= 34098 34099
spec 34046 22027 34047
spec 34100 33977 34101
subst 34004 34006 33843 34097 34102
refl 34000
law 34104
subst 34003 33999 33843 34103 34105
+ 22050 22284
+ 22157 23078
= 34107 34108
spec 34046 22025 34047
spec 34109 33978 34110
subst 33998 34000 33844 34106 34111
refl 33994
law 34113
subst 33997 33993 33844 34112 34114
+ 22050 22231
+ 22039 23078
= 34116 34117
spec 34046 22022 34047
spec 34118 33979 34119
subst 33992 33994 33845 34115 34120
+ 22146 22136
+ 22039 34122
+ 22215 22195
+ 22050 34124
= 34125 23078
= 34124 1
+ 22038 22081
+ 22036 34128
+ 22035 34129
+ 22032 34130
+ 22031 34131
+ 22028 34132
+ 22027 34133
+ 22025 34134
+ 22022 34135
+ 22040 34136
+ 22165 22256
+ 22164 34138
+ 22163 34139
+ 22162 34140
+ 22160 34141
+ 22159 34142
+ 22158 34143
+ 22157 34144
+ 22039 34145
+ 22051 34146
= 34147 1
+ 22040 34135
+ 22022 34149
+ 22051 34145
+ 22039 34151
= 34152 22231
= 34151 1
+ 22040 34134
+ 22025 34155
+ 22051 34144
+ 22157 34157
= 34158 22284
= 34157 1
+ 22040 34133
+ 22027 34161
+ 22051 34143
+ 22158 34163
= 34164 22333
= 34163 1
+ 22040 34132
+ 22028 34167
+ 22051 34142
+ 22159 34169
= 34170 22389
= 34169 1
+ 22040 34131
+ 22031 34173
+ 22051 34141
+ 22160 34175
= 34176 22464
= 34175 1
+ 22040 34130
+ 22032 34179
+ 22051 34140
+ 22162 34181
= 34182 22555
= 34181 1
+ 22040 34129
+ 22035 34185
+ 22051 34139
+ 22163 34187
= 34188 22665
= 34187 1
+ 22040 34128
+ 22036 34191
+ 22051 34138
+ 22164 34193
= 34194 22789
+ 22051 22923
+ 22165 23080
= 34196 34197
spec 26276 22038 26277
spec 34198 22081 34199
refl 34192
law 34201
subst 34195 34191 33972 34200 34202
+ 22051 22789
+ 22164 23080
= 34204 34205
spec 26276 22036 26277
spec 34206 34128 34207
subst 34190 34192 33973 34203 34208
refl 34186
law 34210
subst 34189 34185 33973 34209 34211
+ 22051 22665
+ 22163 23080
= 34213 34214
spec 26276 22035 26277
spec 34215 34129 34216
subst 34184 34186 33974 34212 34217
refl 34180
law 34219
subst 34183 34179 33974 34218 34220
+ 22051 22555
+ 22162 23080
= 34222 34223
spec 26276 22032 26277
spec 34224 34130 34225
subst 34178 34180 33975 34221 34226
refl 34174
law 34228
subst 34177 34173 33975 34227 34229
+ 22051 22464
+ 22160 23080
= 34231 34232
spec 26276 22031 26277
spec 34233 34131 34234
subst 34172 34174 33976 34230 34235
refl 34168
law 34237
subst 34171 34167 33976 34236 34238
+ 22051 22389
+ 22159 23080
= 34240 34241
spec 26276 22028 26277
spec 34242 34132 34243
subst 34166 34168 33977 34239 34244
refl 34162
law 34246
subst 34165 34161 33977 34245 34247
+ 22051 22333
+ 22158 23080
= 34249 34250
spec 26276 22027 26277
spec 34251 34133 34252
subst 34160 34162 33978 34248 34253
refl 34156
law 34255
subst 34159 34155 33978 34254 34256
+ 22051 22284
+ 22157 23080
= 34258 34259
spec 26276 22025 26277
spec 34260 34134 34261
subst 34154 34156 33979 34257 34262
refl 34150
law 34264
subst 34153 34149 33979 34263 34265
+ 22051 22231
+ 22039 23080
= 34267 34268
spec 26276 22022 26277
spec 34269 34135 34270
subst 34148 34150 33980 34266 34271
+ 22145 22136
+ 22040 34273
+ 22214 22195
+ 22051 34275
= 34276 23080
= 34275 1
+ 22042 22078
+ 22041 34279
+ 22038 34280
+ 22036 34281
+ 22035 34282
+ 22032 34283
+ 22031 34284
+ 22028 34285
+ 22027 34286
+ 22025 34287
+ 22022 34288
+ 22043 34289
+ 22167 22253
+ 22166 34291
+ 22165 34292
+ 22164 34293
+ 22163 34294
+ 22162 34295
+ 22160 34296
+ 22159 34297
+ 22158 34298
+ 22157 34299
+ 22039 34300
+ 22052 34301
= 34302 1
+ 22043 34288
+ 22022 34304
+ 22052 34300
+ 22039 34306
= 34307 22231
= 34306 1
+ 22043 34287
+ 22025 34310
+ 22052 34299
+ 22157 34312
= 34313 22284
= 34312 1
+ 22043 34286
+ 22027 34316
+ 22052 34298
+ 22158 34318
= 34319 22333
= 34318 1
+ 22043 34285
+ 22028 34322
+ 22052 34297
+ 22159 34324
= 34325 22389
= 34324 1
+ 22043 34284
+ 22031 34328
+ 22052 34296
+ 22160 34330
= 34331 22464
= 34330 1
+ 22043 34283
+ 22032 34334
+ 22052 34295
+ 22162 34336
= 34337 22555
= 34336 1
+ 22043 34282
+ 22035 34340
+ 22052 34294
+ 22163 34342
= 34343 22665
= 34342 1
+ 22043 34281
+ 22036 34346
+ 22052 34293
+ 22164 34348
= 34349 22789
= 34348 1
+ 22043 34280
+ 22038 34352
+ 22052 34292
+ 22165 34354
= 34355 22923
= 34354 1
+ 22043 34279
+ 22041 34358
+ 22052 34291
+ 22166 34360
= 34361 23082
+ 22052 23258
+ 22167 23448
= 34363 34364
+ 22201 8
+ 5 24394
= 34366 34367
all 34368
spec 34 22043 2872
spec 34369 22042 34370
spec 34365 22078 34371
refl 34359
law 34373
subst 34362 34358 22080 34372 34374
+ 22052 23082
+ 22166 23448
= 34376 34377
spec 34369 22041 34370
spec 34378 34279 34379
subst 34357 34359 22081 34375 34380
refl 34353
law 34382
subst 34356 34352 22081 34381 34383
+ 22052 22923
+ 22165 23448
= 34385 34386
spec 34369 22038 34370
spec 34387 34280 34388
subst 34351 34353 34128 34384 34389
refl 34347
law 34391
subst 34350 34346 34128 34390 34392
+ 22052 22789
+ 22164 23448
= 34394 34395
spec 34369 22036 34370
spec 34396 34281 34397
subst 34345 34347 34129 34393 34398
refl 34341
law 34400
subst 34344 34340 34129 34399 34401
+ 22052 22665
+ 22163 23448
= 34403 34404
spec 34369 22035 34370
spec 34405 34282 34406
subst 34339 34341 34130 34402 34407
refl 34335
law 34409
subst 34338 34334 34130 34408 34410
+ 22052 22555
+ 22162 23448
= 34412 34413
spec 34369 22032 34370
spec 34414 34283 34415
subst 34333 34335 34131 34411 34416
refl 34329
law 34418
subst 34332 34328 34131 34417 34419
+ 22052 22464
+ 22160 23448
= 34421 34422
spec 34369 22031 34370
spec 34423 34284 34424
subst 34327 34329 34132 34420 34425
refl 34323
law 34427
subst 34326 34322 34132 34426 34428
+ 22052 22389
+ 22159 23448
= 34430 34431
spec 34369 22028 34370
spec 34432 34285 34433
subst 34321 34323 34133 34429 34434
refl 34317
law 34436
subst 34320 34316 34133 34435 34437
+ 22052 22333
+ 22158 23448
= 34439 34440
spec 34369 22027 34370
spec 34441 34286 34442
subst 34315 34317 34134 34438 34443
refl 34311
law 34445
subst 34314 34310 34134 34444 34446
+ 22052 22284
+ 22157 23448
= 34448 34449
spec 34369 22025 34370
spec 34450 34287 34451
subst 34309 34311 34135 34447 34452
refl 34305
law 34454
subst 34308 34304 34135 34453 34455
+ 22052 22231
+ 22039 23448
= 34457 34458
spec 34369 22022 34370
spec 34459 34288 34460
subst 34303 34305 34136 34456 34461
+ 22144 22136
+ 22043 34463
+ 22213 22195
+ 22052 34465
= 34466 23448
= 34465 1
+ 22042 22077
+ 22041 34469
+ 22038 34470
+ 22036 34471
+ 22035 34472
+ 22032 34473
+ 22031 34474
+ 22028 34475
+ 22027 34476
+ 22025 34477
+ 22022 34478
+ 22044 34479
+ 22167 22252
+ 22166 34481
+ 22165 34482
+ 22164 34483
+ 22163 34484
+ 22162 34485
+ 22160 34486
+ 22159 34487
+ 22158 34488
+ 22157 34489
+ 22039 34490
+ 22199 34491
= 34492 1
+ 22044 34478
+ 22022 34494
+ 22199 34490
+ 22039 34496
= 34497 22231
= 34496 1
+ 22044 34477
+ 22025 34500
+ 22199 34489
+ 22157 34502
= 34503 22284
= 34502 1
+ 22044 34476
+ 22027 34506
+ 22199 34488
+ 22158 34508
= 34509 22333
= 34508 1
+ 22044 34475
+ 22028 34512
+ 22199 34487
+ 22159 34514
= 34515 22389
= 34514 1
+ 22044 34474
+ 22031 34518
+ 22199 34486
+ 22160 34520
= 34521 22464
= 34520 1
+ 22044 34473
+ 22032 34524
+ 22199 34485
+ 22162 34526
= 34527 22555
= 34526 1
+ 22044 34472
+ 22035 34530
+ 22199 34484
+ 22163 34532
= 34533 22665
= 34532 1
+ 22044 34471
+ 22036 34536
+ 22199 34483
+ 22164 34538
= 34539 22789
= 34538 1
+ 22044 34470
+ 22038 34542
+ 22199 34482
+ 22165 34544
= 34545 22923
= 34544 1
+ 22044 34469
+ 22041 34548
+ 22199 34481
+ 22166 34550
= 34551 23082
+ 22199 23258
+ 22167 23450
= 34553 34554
spec 27306 22042 27307
spec 34555 22077 34556
refl 34549
law 34558
subst 34552 34548 34279 34557 34559
+ 22199 23082
+ 22166 23450
= 34561 34562
spec 27306 22041 27307
spec 34563 34469 34564
subst 34547 34549 34280 34560 34565
refl 34543
law 34567
subst 34546 34542 34280 34566 34568
+ 22199 22923
+ 22165 23450
= 34570 34571
spec 27306 22038 27307
spec 34572 34470 34573
subst 34541 34543 34281 34569 34574
refl 34537
law 34576
subst 34540 34536 34281 34575 34577
+ 22199 22789
+ 22164 23450
= 34579 34580
spec 27306 22036 27307
spec 34581 34471 34582
subst 34535 34537 34282 34578 34583
refl 34531
law 34585
subst 34534 34530 34282 34584 34586
+ 22199 22665
+ 22163 23450
= 34588 34589
spec 27306 22035 27307
spec 34590 34472 34591
subst 34529 34531 34283 34587 34592
refl 34525
law 34594
subst 34528 34524 34283 34593 34595
+ 22199 22555
+ 22162 23450
= 34597 34598
spec 27306 22032 27307
spec 34599 34473 34600
subst 34523 34525 34284 34596 34601
refl 34519
law 34603
subst 34522 34518 34284 34602 34604
+ 22199 22464
+ 22160 23450
= 34606 34607
spec 27306 22031 27307
spec 34608 34474 34609
subst 34517 34519 34285 34605 34610
refl 34513
law 34612
subst 34516 34512 34285 34611 34613
+ 22199 22389
+ 22159 23450
= 34615 34616
spec 27306 22028 27307
spec 34617 34475 34618
subst 34511 34513 34286 34614 34619
refl 34507
law 34621
subst 34510 34506 34286 34620 34622
+ 22199 22333
+ 22158 23450
= 34624 34625
spec 27306 22027 27307
spec 34626 34476 34627
subst 34505 34507 34287 34623 34628
refl 34501
law 34630
subst 34504 34500 34287 34629 34631
+ 22199 22284
+ 22157 23450
= 34633 34634
spec 27306 22025 27307
spec 34635 34477 34636
subst 34499 34501 34288 34632 34637
refl 34495
law 34639
subst 34498 34494 34288 34638 34640
+ 22199 22231
+ 22039 23450
= 34642 34643
spec 27306 22022 27307
spec 34644 34478 34645
subst 34493 34495 34289 34641 34646
+ 22143 22136
+ 22044 34648
+ 22212 22195
+ 22199 34650
= 34651 23450
= 34650 1
+ 22045 22075
+ 22042 34654
+ 22041 34655
+ 22038 34656
+ 22036 34657
+ 22035 34658
+ 22032 34659
+ 22031 34660
+ 22028 34661
+ 22027 34662
+ 22025 34663
+ 22022 34664
+ 22046 34665
+ 22168 22250
+ 22167 34667
+ 22166 34668
+ 22165 34669
+ 22164 34670
+ 22163 34671
+ 22162 34672
+ 22160 34673
+ 22159 34674
+ 22158 34675
+ 22157 34676
+ 22039 34677
+ 22057 34678
= 34679 1
+ 22046 34664
+ 22022 34681
+ 22057 34677
+ 22039 34683
= 34684 22231
= 34683 1
+ 22046 34663
+ 22025 34687
+ 22057 34676
+ 22157 34689
= 34690 22284
= 34689 1
+ 22046 34662
+ 22027 34693
+ 22057 34675
+ 22158 34695
= 34696 22333
= 34695 1
+ 22046 34661
+ 22028 34699
+ 22057 34674
+ 22159 34701
= 34702 22389
= 34701 1
+ 22046 34660
+ 22031 34705
+ 22057 34673
+ 22160 34707
= 34708 22464
= 34707 1
+ 22046 34659
+ 22032 34711
+ 22057 34672
+ 22162 34713
= 34714 22555
= 34713 1
+ 22046 34658
+ 22035 34717
+ 22057 34671
+ 22163 34719
= 34720 22665
= 34719 1
+ 22046 34657
+ 22036 34723
+ 22057 34670
+ 22164 34725
= 34726 22789
= 34725 1
+ 22046 34656
+ 22038 34729
+ 22057 34669
+ 22165 34731
= 34732 22923
= 34731 1
+ 22046 34655
+ 22041 34735
+ 22057 34668
+ 22166 34737
= 34738 23082
= 34737 1
+ 22046 34654
+ 22042 34741
+ 22057 34667
+ 22167 34743
= 34744 23258
+ 22057 23452
+ 22168 23670
= 34746 34747
spec 27377 22045 27378
spec 34748 22075 34749
refl 34742
law 34751
subst 34745 34741 22077 34750 34752
+ 22057 23258
+ 22167 23670
= 34754 34755
spec 27377 22042 27378
spec 34756 34654 34757
subst 34740 34742 34469 34753 34758
refl 34736
law 34760
subst 34739 34735 34469 34759 34761
+ 22057 23082
+ 22166 23670
= 34763 34764
spec 27377 22041 27378
spec 34765 34655 34766
subst 34734 34736 34470 34762 34767
refl 34730
law 34769
subst 34733 34729 34470 34768 34770
+ 22057 22923
+ 22165 23670
= 34772 34773
spec 27377 22038 27378
spec 34774 34656 34775
subst 34728 34730 34471 34771 34776
refl 34724
law 34778
subst 34727 34723 34471 34777 34779
+ 22057 22789
+ 22164 23670
= 34781 34782
spec 27377 22036 27378
spec 34783 34657 34784
subst 34722 34724 34472 34780 34785
refl 34718
law 34787
subst 34721 34717 34472 34786 34788
+ 22057 22665
+ 22163 23670
= 34790 34791
spec 27377 22035 27378
spec 34792 34658 34793
subst 34716 34718 34473 34789 34794
refl 34712
law 34796
subst 34715 34711 34473 34795 34797
+ 22057 22555
+ 22162 23670
= 34799 34800
spec 27377 22032 27378
spec 34801 34659 34802
subst 34710 34712 34474 34798 34803
refl 34706
law 34805
subst 34709 34705 34474 34804 34806
+ 22057 22464
+ 22160 23670
= 34808 34809
spec 27377 22031 27378
spec 34810 34660 34811
subst 34704 34706 34475 34807 34812
refl 34700
law 34814
subst 34703 34699 34475 34813 34815
+ 22057 22389
+ 22159 23670
= 34817 34818
spec 27377 22028 27378
spec 34819 34661 34820
subst 34698 34700 34476 34816 34821
refl 34694
law 34823
subst 34697 34693 34476 34822 34824
+ 22057 22333
+ 22158 23670
= 34826 34827
spec 27377 22027 27378
spec 34828 34662 34829
subst 34692 34694 34477 34825 34830
refl 34688
law 34832
subst 34691 34687 34477 34831 34833
+ 22057 22284
+ 22157 23670
= 34835 34836
spec 27377 22025 27378
spec 34837 34663 34838
subst 34686 34688 34478 34834 34839
refl 34682
law 34841
subst 34685 34681 34478 34840 34842
+ 22057 22231
+ 22039 23670
= 34844 34845
spec 27377 22022 27378
spec 34846 34664 34847
subst 34680 34682 34479 34843 34848
+ 22142 22136
+ 22046 34850
+ 22211 22195
+ 22057 34852
= 34853 23670
= 34852 1
+ 22048 22072
+ 22047 34856
+ 22045 34857
+ 22042 34858
+ 22041 34859
+ 22038 34860
+ 22036 34861
+ 22035 34862
+ 22032 34863
+ 22031 34864
+ 22028 34865
+ 22027 34866
+ 22025 34867
+ 22022 34868
+ 22049 34869
+ 22170 22247
+ 22169 34871
+ 22168 34872
+ 22167 34873
+ 22166 34874
+ 22165 34875
+ 22164 34876
+ 22163 34877
+ 22162 34878
+ 22160 34879
+ 22159 34880
+ 22158 34881
+ 22157 34882
+ 22039 34883
+ 22058 34884
= 34885 1
+ 22049 34868
+ 22022 34887
+ 22058 34883
+ 22039 34889
= 34890 22231
= 34889 1
+ 22049 34867
+ 22025 34893
+ 22058 34882
+ 22157 34895
= 34896 22284
= 34895 1
+ 22049 34866
+ 22027 34899
+ 22058 34881
+ 22158 34901
= 34902 22333
= 34901 1
+ 22049 34865
+ 22028 34905
+ 22058 34880
+ 22159 34907
= 34908 22389
= 34907 1
+ 22049 34864
+ 22031 34911
+ 22058 34879
+ 22160 34913
= 34914 22464
= 34913 1
+ 22049 34863
+ 22032 34917
+ 22058 34878
+ 22162 34919
= 34920 22555
= 34919 1
+ 22049 34862
+ 22035 34923
+ 22058 34877
+ 22163 34925
= 34926 22665
= 34925 1
+ 22049 34861
+ 22036 34929
+ 22058 34876
+ 22164 34931
= 34932 22789
= 34931 1
+ 22049 34860
+ 22038 34935
+ 22058 34875
+ 22165 34937
= 34938 22923
= 34937 1
+ 22049 34859
+ 22041 34941
+ 22058 34874
+ 22166 34943
= 34944 23082
= 34943 1
+ 22049 34858
+ 22042 34947
+ 22058 34873
+ 22167 34949
= 34950 23258
= 34949 1
+ 22049 34857
+ 22045 34953
+ 22058 34872
+ 22168 34955
= 34956 23452
= 34955 1
+ 22049 34856
+ 22047 34959
+ 22058 34871
+ 22169 34961
= 34962 23672
+ 22058 23899
+ 22170 24133
= 34964 34965
+ 22204 8
+ 5 25289
= 34967 34968
all 34969
spec 34 22049 2872
spec 34970 22048 34971
spec 34966 22072 34972
refl 34960
law 34974
subst 34963 34959 22074 34973 34975
+ 22058 23672
+ 22169 24133
= 34977 34978
spec 34970 22047 34971
spec 34979 34856 34980
subst 34958 34960 22075 34976 34981
refl 34954
law 34983
subst 34957 34953 22075 34982 34984
+ 22058 23452
+ 22168 24133
= 34986 34987
spec 34970 22045 34971
spec 34988 34857 34989
subst 34952 34954 34654 34985 34990
refl 34948
law 34992
subst 34951 34947 34654 34991 34993
+ 22058 23258
+ 22167 24133
= 34995 34996
spec 34970 22042 34971
spec 34997 34858 34998
subst 34946 34948 34655 34994 34999
refl 34942
law 35001
subst 34945 34941 34655 35000 35002
+ 22058 23082
+ 22166 24133
= 35004 35005
spec 34970 22041 34971
spec 35006 34859 35007
subst 34940 34942 34656 35003 35008
refl 34936
law 35010
subst 34939 34935 34656 35009 35011
+ 22058 22923
+ 22165 24133
= 35013 35014
spec 34970 22038 34971
spec 35015 34860 35016
subst 34934 34936 34657 35012 35017
refl 34930
law 35019
subst 34933 34929 34657 35018 35020
+ 22058 22789
+ 22164 24133
= 35022 35023
spec 34970 22036 34971
spec 35024 34861 35025
subst 34928 34930 34658 35021 35026
refl 34924
law 35028
subst 34927 34923 34658 35027 35029
+ 22058 22665
+ 22163 24133
= 35031 35032
spec 34970 22035 34971
spec 35033 34862 35034
subst 34922 34924 34659 35030 35035
refl 34918
law 35037
subst 34921 34917 34659 35036 35038
+ 22058 22555
+ 22162 24133
= 35040 35041
spec 34970 22032 34971
spec 35042 34863 35043
subst 34916 34918 34660 35039 35044
refl 34912
law 35046
subst 34915 34911 34660 35045 35047
+ 22058 22464
+ 22160 24133
= 35049 35050
spec 34970 22031 34971
spec 35051 34864 35052
subst 34910 34912 34661 35048 35053
refl 34906
law 35055
subst 34909 34905 34661 35054 35056
+ 22058 22389
+ 22159 24133
= 35058 35059
spec 34970 22028 34971
spec 35060 34865 35061
subst 34904 34906 34662 35057 35062
refl 34900
law 35064
subst 34903 34899 34662 35063 35065
+ 22058 22333
+ 22158 24133
= 35067 35068
spec 34970 22027 34971
spec 35069 34866 35070
subst 34898 34900 34663 35066 35071
refl 34894
law 35073
subst 34897 34893 34663 35072 35074
+ 22058 22284
+ 22157 24133
= 35076 35077
spec 34970 22025 34971
spec 35078 34867 35079
subst 34892 34894 34664 35075 35080
refl 34888
law 35082
subst 34891 34887 34664 35081 35083
+ 22058 22231
+ 22039 24133
= 35085 35086
spec 34970 22022 34971
spec 35087 34868 35088
subst 34886 34888 34665 35084 35089
+ 22141 22136
+ 22049 35091
+ 22210 22195
+ 22058 35093
= 35094 24133
= 35093 1
+ 22050 22070
+ 22048 35097
+ 22047 35098
+ 22045 35099
+ 22042 35100
+ 22041 35101
+ 22038 35102
+ 22036 35103
+ 22035 35104
+ 22032 35105
+ 22031 35106
+ 22028 35107
+ 22027 35108
+ 22025 35109
+ 22022 35110
+ 22051 35111
+ 22061 22245
+ 22170 35113
+ 22169 35114
+ 22168 35115
+ 22167 35116
+ 22166 35117
+ 22165 35118
+ 22164 35119
+ 22163 35120
+ 22162 35121
+ 22160 35122
+ 22159 35123
+ 22158 35124
+ 22157 35125
+ 22039 35126
+ 22200 35127
= 35128 1
+ 22051 35110
+ 22022 35130
+ 22200 35126
+ 22039 35132
= 35133 22231
= 35132 1
+ 22051 35109
+ 22025 35136
+ 22200 35125
+ 22157 35138
= 35139 22284
= 35138 1
+ 22051 35108
+ 22027 35142
+ 22200 35124
+ 22158 35144
= 35145 22333
= 35144 1
+ 22051 35107
+ 22028 35148
+ 22200 35123
+ 22159 35150
= 35151 22389
= 35150 1
+ 22051 35106
+ 22031 35154
+ 22200 35122
+ 22160 35156
= 35157 22464
= 35156 1
+ 22051 35105
+ 22032 35160
+ 22200 35121
+ 22162 35162
= 35163 22555
= 35162 1
+ 22051 35104
+ 22035 35166
+ 22200 35120
+ 22163 35168
= 35169 22665
= 35168 1
+ 22051 35103
+ 22036 35172
+ 22200 35119
+ 22164 35174
= 35175 22789
= 35174 1
+ 22051 35102
+ 22038 35178
+ 22200 35118
+ 22165 35180
= 35181 22923
= 35180 1
+ 22051 35101
+ 22041 35184
+ 22200 35117
+ 22166 35186
= 35187 23082
= 35186 1
+ 22051 35100
+ 22042 35190
+ 22200 35116
+ 22167 35192
= 35193 23258
= 35192 1
+ 22051 35099
+ 22045 35196
+ 22200 35115
+ 22168 35198
= 35199 23452
= 35198 1
+ 22051 35098
+ 22047 35202
+ 22200 35114
+ 22169 35204
= 35205 23672
= 35204 1
+ 22051 35097
+ 22048 35208
+ 22200 35113
+ 22170 35210
= 35211 23899
+ 22200 24135
+ 22061 24392
= 35213 35214
spec 26415 22050 26416
spec 35215 22070 35216
refl 35209
law 35218
subst 35212 35208 22072 35217 35219
+ 22200 23899
+ 22170 24392
= 35221 35222
spec 26415 22048 26416
spec 35223 35097 35224
subst 35207 35209 34856 35220 35225
refl 35203
law 35227
subst 35206 35202 34856 35226 35228
+ 22200 23672
+ 22169 24392
= 35230 35231
spec 26415 22047 26416
spec 35232 35098 35233
subst 35201 35203 34857 35229 35234
refl 35197
law 35236
subst 35200 35196 34857 35235 35237
+ 22200 23452
+ 22168 24392
= 35239 35240
spec 26415 22045 26416
spec 35241 35099 35242
subst 35195 35197 34858 35238 35243
refl 35191
law 35245
subst 35194 35190 34858 35244 35246
+ 22200 23258
+ 22167 24392
= 35248 35249
spec 26415 22042 26416
spec 35250 35100 35251
subst 35189 35191 34859 35247 35252
refl 35185
law 35254
subst 35188 35184 34859 35253 35255
+ 22200 23082
+ 22166 24392
= 35257 35258
spec 26415 22041 26416
spec 35259 35101 35260
subst 35183 35185 34860 35256 35261
refl 35179
law 35263
subst 35182 35178 34860 35262 35264
+ 22200 22923
+ 22165 24392
= 35266 35267
spec 26415 22038 26416
spec 35268 35102 35269
subst 35177 35179 34861 35265 35270
refl 35173
law 35272
subst 35176 35172 34861 35271 35273
+ 22200 22789
+ 22164 24392
= 35275 35276
spec 26415 22036 26416
spec 35277 35103 35278
subst 35171 35173 34862 35274 35279
refl 35167
law 35281
subst 35170 35166 34862 35280 35282
+ 22200 22665
+ 22163 24392
= 35284 35285
spec 26415 22035 26416
spec 35286 35104 35287
subst 35165 35167 34863 35283 35288
refl 35161
law 35290
subst 35164 35160 34863 35289 35291
+ 22200 22555
+ 22162 24392
= 35293 35294
spec 26415 22032 26416
spec 35295 35105 35296
subst 35159 35161 34864 35292 35297
refl 35155
law 35299
subst 35158 35154 34864 35298 35300
+ 22200 22464
+ 22160 24392
= 35302 35303
spec 26415 22031 26416
spec 35304 35106 35305
subst 35153 35155 34865 35301 35306
refl 35149
law 35308
subst 35152 35148 34865 35307 35309
+ 22200 22389
+ 22159 24392
= 35311 35312
spec 26415 22028 26416
spec 35313 35107 35314
subst 35147 35149 34866 35310 35315
refl 35143
law 35317
subst 35146 35142 34866 35316 35318
+ 22200 22333
+ 22158 24392
= 35320 35321
spec 26415 22027 26416
spec 35322 35108 35323
subst 35141 35143 34867 35319 35324
refl 35137
law 35326
subst 35140 35136 34867 35325 35327
+ 22200 22284
+ 22157 24392
= 35329 35330
spec 26415 22025 26416
spec 35331 35109 35332
subst 35135 35137 34868 35328 35333
refl 35131
law 35335
subst 35134 35130 34868 35334 35336
+ 22200 22231
+ 22039 24392
= 35338 35339
spec 26415 22022 26416
spec 35340 35110 35341
subst 35129 35131 34869 35337 35342
+ 22140 22136
+ 22051 35344
+ 22209 22195
+ 22200 35346
= 35347 24392
= 35346 1
+ 22050 22069
+ 22048 35350
+ 22047 35351
+ 22045 35352
+ 22042 35353
+ 22041 35354
+ 22038 35355
+ 22036 35356
+ 22035 35357
+ 22032 35358
+ 22031 35359
+ 22028 35360
+ 22027 35361
+ 22025 35362
+ 22022 35363
+ 22052 35364
+ 22061 22244
+ 22170 35366
+ 22169 35367
+ 22168 35368
+ 22167 35369
+ 22166 35370
+ 22165 35371
+ 22164 35372
+ 22163 35373
+ 22162 35374
+ 22160 35375
+ 22159 35376
+ 22158 35377
+ 22157 35378
+ 22039 35379
+ 22201 35380
= 35381 1
+ 22052 35363
+ 22022 35383
+ 22201 35379
+ 22039 35385
= 35386 22231
= 35385 1
+ 22052 35362
+ 22025 35389
+ 22201 35378
+ 22157 35391
= 35392 22284
= 35391 1
+ 22052 35361
+ 22027 35395
+ 22201 35377
+ 22158 35397
= 35398 22333
= 35397 1
+ 22052 35360
+ 22028 35401
+ 22201 35376
+ 22159 35403
= 35404 22389
= 35403 1
+ 22052 35359
+ 22031 35407
+ 22201 35375
+ 22160 35409
= 35410 22464
= 35409 1
+ 22052 35358
+ 22032 35413
+ 22201 35374
+ 22162 35415
= 35416 22555
= 35415 1
+ 22052 35357
+ 22035 35419
+ 22201 35373
+ 22163 35421
= 35422 22665
= 35421 1
+ 22052 35356
+ 22036 35425
+ 22201 35372
+ 22164 35427
= 35428 22789
= 35427 1
+ 22052 35355
+ 22038 35431
+ 22201 35371
+ 22165 35433
= 35434 22923
= 35433 1
+ 22052 35354
+ 22041 35437
+ 22201 35370
+ 22166 35439
= 35440 23082
= 35439 1
+ 22052 35353
+ 22042 35443
+ 22201 35369
+ 22167 35445
= 35446 23258
= 35445 1
+ 22052 35352
+ 22045 35449
+ 22201 35368
+ 22168 35451
= 35452 23452
= 35451 1
+ 22052 35351
+ 22047 35455
+ 22201 35367
+ 22169 35457
= 35458 23672
= 35457 1
+ 22052 35350
+ 22048 35461
+ 22201 35366
+ 22170 35463
= 35464 23899
+ 22201 24135
+ 22061 24394
= 35466 35467
spec 26590 22050 26591
spec 35468 22069 35469
refl 35462
law 35471
subst 35465 35461 35097 35470 35472
+ 22201 23899
+ 22170 24394
= 35474 35475
spec 26590 22048 26591
spec 35476 35350 35477
subst 35460 35462 35098 35473 35478
refl 35456
law 35480
subst 35459 35455 35098 35479 35481
+ 22201 23672
+ 22169 24394
= 35483 35484
spec 26590 22047 26591
spec 35485 35351 35486
subst 35454 35456 35099 35482 35487
refl 35450
law 35489
subst 35453 35449 35099 35488 35490
+ 22201 23452
+ 22168 24394
= 35492 35493
spec 26590 22045 26591
spec 35494 35352 35495
subst 35448 35450 35100 35491 35496
refl 35444
law 35498
subst 35447 35443 35100 35497 35499
+ 22201 23258
+ 22167 24394
= 35501 35502
spec 26590 22042 26591
spec 35503 35353 35504
subst 35442 35444 35101 35500 35505
refl 35438
law 35507
subst 35441 35437 35101 35506 35508
+ 22201 23082
+ 22166 24394
= 35510 35511
spec 26590 22041 26591
spec 35512 35354 35513
subst 35436 35438 35102 35509 35514
refl 35432
law 35516
subst 35435 35431 35102 35515 35517
+ 22201 22923
+ 22165 24394
= 35519 35520
spec 26590 22038 26591
spec 35521 35355 35522
subst 35430 35432 35103 35518 35523
refl 35426
law 35525
subst 35429 35425 35103 35524 35526
+ 22201 22789
+ 22164 24394
= 35528 35529
spec 26590 22036 26591
spec 35530 35356 35531
subst 35424 35426 35104 35527 35532
refl 35420
law 35534
subst 35423 35419 35104 35533 35535
+ 22201 22665
+ 22163 24394
= 35537 35538
spec 26590 22035 26591
spec 35539 35357 35540
subst 35418 35420 35105 35536 35541
refl 35414
law 35543
subst 35417 35413 35105 35542 35544
+ 22201 22555
+ 22162 24394
= 35546 35547
spec 26590 22032 26591
spec 35548 35358 35549
subst 35412 35414 35106 35545 35550
refl 35408
law 35552
subst 35411 35407 35106 35551 35553
+ 22201 22464
+ 22160 24394
= 35555 35556
spec 26590 22031 26591
spec 35557 35359 35558
subst 35406 35408 35107 35554 35559
refl 35402
law 35561
subst 35405 35401 35107 35560 35562
+ 22201 22389
+ 22159 24394
= 35564 35565
spec 26590 22028 26591
spec 35566 35360 35567
subst 35400 35402 35108 35563 35568
refl 35396
law 35570
subst 35399 35395 35108 35569 35571
+ 22201 22333
+ 22158 24394
= 35573 35574
spec 26590 22027 26591
spec 35575 35361 35576
subst 35394 35396 35109 35572 35577
refl 35390
law 35579
subst 35393 35389 35109 35578 35580
+ 22201 22284
+ 22157 24394
= 35582 35583
spec 26590 22025 26591
spec 35584 35362 35585
subst 35388 35390 35110 35581 35586
refl 35384
law 35588
subst 35387 35383 35110 35587 35589
+ 22201 22231
+ 22039 24394
= 35591 35592
spec 26590 22022 26591
spec 35593 35363 35594
subst 35382 35384 35111 35590 35595
+ 22139 22136
+ 22052 35597
+ 22208 22195
+ 22201 35599
= 35600 24394
= 35599 1
+ 22054 22066
+ 22053 35603
+ 22050 35604
+ 22048 35605
+ 22047 35606
+ 22045 35607
+ 22042 35608
+ 22041 35609
+ 22038 35610
+ 22036 35611
+ 22035 35612
+ 22032 35613
+ 22031 35614
+ 22028 35615
+ 22027 35616
+ 22025 35617
+ 22022 35618
+ 22055 35619
+ 22172 22241
+ 22171 35621
+ 22061 35622
+ 22170 35623
+ 22169 35624
+ 22168 35625
+ 22167 35626
+ 22166 35627
+ 22165 35628
+ 22164 35629
+ 22163 35630
+ 22162 35631
+ 22160 35632
+ 22159 35633
+ 22158 35634
+ 22157 35635
+ 22039 35636
+ 22202 35637
= 35638 1
+ 22055 35618
+ 22022 35640
+ 22202 35636
+ 22039 35642
= 35643 22231
= 35642 1
+ 22055 35617
+ 22025 35646
+ 22202 35635
+ 22157 35648
= 35649 22284
= 35648 1
+ 22055 35616
+ 22027 35652
+ 22202 35634
+ 22158 35654
= 35655 22333
= 35654 1
+ 22055 35615
+ 22028 35658
+ 22202 35633
+ 22159 35660
= 35661 22389
= 35660 1
+ 22055 35614
+ 22031 35664
+ 22202 35632
+ 22160 35666
= 35667 22464
= 35666 1
+ 22055 35613
+ 22032 35670
+ 22202 35631
+ 22162 35672
= 35673 22555
= 35672 1
+ 22055 35612
+ 22035 35676
+ 22202 35630
+ 22163 35678
= 35679 22665
= 35678 1
+ 22055 35611
+ 22036 35682
+ 22202 35629
+ 22164 35684
= 35685 22789
= 35684 1
+ 22055 35610
+ 22038 35688
+ 22202 35628
+ 22165 35690
= 35691 22923
= 35690 1
+ 22055 35609
+ 22041 35694
+ 22202 35627
+ 22166 35696
= 35697 23082
= 35696 1
+ 22055 35608
+ 22042 35700
+ 22202 35626
+ 22167 35702
= 35703 23258
= 35702 1
+ 22055 35607
+ 22045 35706
+ 22202 35625
+ 22168 35708
= 35709 23452
= 35708 1
+ 22055 35606
+ 22047 35712
+ 22202 35624
+ 22169 35714
= 35715 23672
= 35714 1
+ 22055 35605
+ 22048 35718
+ 22202 35623
+ 22170 35720
= 35721 23899
= 35720 1
+ 22055 35604
+ 22050 35724
+ 22202 35622
+ 22061 35726
= 35727 24135
= 35726 1
+ 22055 35603
+ 22053 35730
+ 22202 35621
+ 22171 35732
= 35733 24396
+ 22202 24674
+ 22172 24966
= 35735 35736
* 210 1657
+ 35738 8
+ 35738 1
+ 5 35740
= 35739 35741
all 35742
spec 34 22055 2872
spec 35743 22054 35744
spec 35737 22066 35745
refl 35731
law 35747
subst 35734 35730 22068 35746 35748
+ 22202 24396
+ 22171 24966
= 35750 35751
spec 35743 22053 35744
spec 35752 35603 35753
subst 35729 35731 22069 35749 35754
refl 35725
law 35756
subst 35728 35724 22069 35755 35757
+ 22202 24135
+ 22061 24966
= 35759 35760
spec 35743 22050 35744
spec 35761 35604 35762
subst 35723 35725 35350 35758 35763
refl 35719
law 35765
subst 35722 35718 35350 35764 35766
+ 22202 23899
+ 22170 24966
= 35768 35769
spec 35743 22048 35744
spec 35770 35605 35771
subst 35717 35719 35351 35767 35772
refl 35713
law 35774
subst 35716 35712 35351 35773 35775
+ 22202 23672
+ 22169 24966
= 35777 35778
spec 35743 22047 35744
spec 35779 35606 35780
subst 35711 35713 35352 35776 35781
refl 35707
law 35783
subst 35710 35706 35352 35782 35784
+ 22202 23452
+ 22168 24966
= 35786 35787
spec 35743 22045 35744
spec 35788 35607 35789
subst 35705 35707 35353 35785 35790
refl 35701
law 35792
subst 35704 35700 35353 35791 35793
+ 22202 23258
+ 22167 24966
= 35795 35796
spec 35743 22042 35744
spec 35797 35608 35798
subst 35699 35701 35354 35794 35799
refl 35695
law 35801
subst 35698 35694 35354 35800 35802
+ 22202 23082
+ 22166 24966
= 35804 35805
spec 35743 22041 35744
spec 35806 35609 35807
subst 35693 35695 35355 35803 35808
refl 35689
law 35810
subst 35692 35688 35355 35809 35811
+ 22202 22923
+ 22165 24966
= 35813 35814
spec 35743 22038 35744
spec 35815 35610 35816
subst 35687 35689 35356 35812 35817
refl 35683
law 35819
subst 35686 35682 35356 35818 35820
+ 22202 22789
+ 22164 24966
= 35822 35823
spec 35743 22036 35744
spec 35824 35611 35825
subst 35681 35683 35357 35821 35826
refl 35677
law 35828
subst 35680 35676 35357 35827 35829
+ 22202 22665
+ 22163 24966
= 35831 35832
spec 35743 22035 35744
spec 35833 35612 35834
subst 35675 35677 35358 35830 35835
refl 35671
law 35837
subst 35674 35670 35358 35836 35838
+ 22202 22555
+ 22162 24966
= 35840 35841
spec 35743 22032 35744
spec 35842 35613 35843
subst 35669 35671 35359 35839 35844
refl 35665
law 35846
subst 35668 35664 35359 35845 35847
+ 22202 22464
+ 22160 24966
= 35849 35850
spec 35743 22031 35744
spec 35851 35614 35852
subst 35663 35665 35360 35848 35853
refl 35659
law 35855
subst 35662 35658 35360 35854 35856
+ 22202 22389
+ 22159 24966
= 35858 35859
spec 35743 22028 35744
spec 35860 35615 35861
subst 35657 35659 35361 35857 35862
refl 35653
law 35864
subst 35656 35652 35361 35863 35865
+ 22202 22333
+ 22158 24966
= 35867 35868
spec 35743 22027 35744
spec 35869 35616 35870
subst 35651 35653 35362 35866 35871
refl 35647
law 35873
subst 35650 35646 35362 35872 35874
+ 22202 22284
+ 22157 24966
= 35876 35877
spec 35743 22025 35744
spec 35878 35617 35879
subst 35645 35647 35363 35875 35880
refl 35641
law 35882
subst 35644 35640 35363 35881 35883
+ 22202 22231
+ 22039 24966
= 35885 35886
spec 35743 22022 35744
spec 35887 35618 35888
subst 35639 35641 35364 35884 35889
+ 22138 22136
+ 22055 35891
+ 22207 22195
+ 22202 35893
= 35894 24966
= 35893 1
+ 22054 22065
+ 22053 35897
+ 22050 35898
+ 22048 35899
+ 22047 35900
+ 22045 35901
+ 22042 35902
+ 22041 35903
+ 22038 35904
+ 22036 35905
+ 22035 35906
+ 22032 35907
+ 22031 35908
+ 22028 35909
+ 22027 35910
+ 22025 35911
+ 22022 35912
+ 22056 35913
+ 22172 22240
+ 22171 35915
+ 22061 35916
+ 22170 35917
+ 22169 35918
+ 22168 35919
+ 22167 35920
+ 22166 35921
+ 22165 35922
+ 22164 35923
+ 22163 35924
+ 22162 35925
+ 22160 35926
+ 22159 35927
+ 22158 35928
+ 22157 35929
+ 22039 35930
+ 22203 35931
= 35932 1
+ 22056 35912
+ 22022 35934
+ 22203 35930
+ 22039 35936
= 35937 22231
= 35936 1
+ 22056 35911
+ 22025 35940
+ 22203 35929
+ 22157 35942
= 35943 22284
= 35942 1
+ 22056 35910
+ 22027 35946
+ 22203 35928
+ 22158 35948
= 35949 22333
= 35948 1
+ 22056 35909
+ 22028 35952
+ 22203 35927
+ 22159 35954
= 35955 22389
= 35954 1
+ 22056 35908
+ 22031 35958
+ 22203 35926
+ 22160 35960
= 35961 22464
= 35960 1
+ 22056 35907
+ 22032 35964
+ 22203 35925
+ 22162 35966
= 35967 22555
= 35966 1
+ 22056 35906
+ 22035 35970
+ 22203 35924
+ 22163 35972
= 35973 22665
= 35972 1
+ 22056 35905
+ 22036 35976
+ 22203 35923
+ 22164 35978
= 35979 22789
= 35978 1
+ 22056 35904
+ 22038 35982
+ 22203 35922
+ 22165 35984
= 35985 22923
= 35984 1
+ 22056 35903
+ 22041 35988
+ 22203 35921
+ 22166 35990
= 35991 23082
= 35990 1
+ 22056 35902
+ 22042 35994
+ 22203 35920
+ 22167 35996
= 35997 23258
= 35996 1
+ 22056 35901
+ 22045 36000
+ 22203 35919
+ 22168 36002
= 36003 23452
= 36002 1
+ 22056 35900
+ 22047 36006
+ 22203 35918
+ 22169 36008
= 36009 23672
= 36008 1
+ 22056 35899
+ 22048 36012
+ 22203 35917
+ 22170 36014
= 36015 23899
= 36014 1
+ 22056 35898
+ 22050 36018
+ 22203 35916
+ 22061 36020
= 36021 24135
= 36020 1
+ 22056 35897
+ 22053 36024
+ 22203 35915
+ 22171 36026
= 36027 24396
+ 22203 24674
+ 22172 24968
= 36029 36030
spec 27458 22054 27459
spec 36031 22065 36032
refl 36025
law 36034
subst 36028 36024 35603 36033 36035
+ 22203 24396
+ 22171 24968
= 36037 36038
spec 27458 22053 27459
spec 36039 35897 36040
subst 36023 36025 35604 36036 36041
refl 36019
law 36043
subst 36022 36018 35604 36042 36044
+ 22203 24135
+ 22061 24968
= 36046 36047
spec 27458 22050 27459
spec 36048 35898 36049
subst 36017 36019 35605 36045 36050
refl 36013
law 36052
subst 36016 36012 35605 36051 36053
+ 22203 23899
+ 22170 24968
= 36055 36056
spec 27458 22048 27459
spec 36057 35899 36058
subst 36011 36013 35606 36054 36059
refl 36007
law 36061
subst 36010 36006 35606 36060 36062
+ 22203 23672
+ 22169 24968
= 36064 36065
spec 27458 22047 27459
spec 36066 35900 36067
subst 36005 36007 35607 36063 36068
refl 36001
law 36070
subst 36004 36000 35607 36069 36071
+ 22203 23452
+ 22168 24968
= 36073 36074
spec 27458 22045 27459
spec 36075 35901 36076
subst 35999 36001 35608 36072 36077
refl 35995
law 36079
subst 35998 35994 35608 36078 36080
+ 22203 23258
+ 22167 24968
= 36082 36083
spec 27458 22042 27459
spec 36084 35902 36085
subst 35993 35995 35609 36081 36086
refl 35989
law 36088
subst 35992 35988 35609 36087 36089
+ 22203 23082
+ 22166 24968
= 36091 36092
spec 27458 22041 27459
spec 36093 35903 36094
subst 35987 35989 35610 36090 36095
refl 35983
law 36097
subst 35986 35982 35610 36096 36098
+ 22203 22923
+ 22165 24968
= 36100 36101
spec 27458 22038 27459
spec 36102 35904 36103
subst 35981 35983 35611 36099 36104
refl 35977
law 36106
subst 35980 35976 35611 36105 36107
+ 22203 22789
+ 22164 24968
= 36109 36110
spec 27458 22036 27459
spec 36111 35905 36112
subst 35975 35977 35612 36108 36113
refl 35971
law 36115
subst 35974 35970 35612 36114 36116
+ 22203 22665
+ 22163 24968
= 36118 36119
spec 27458 22035 27459
spec 36120 35906 36121
subst 35969 35971 35613 36117 36122
refl 35965
law 36124
subst 35968 35964 35613 36123 36125
+ 22203 22555
+ 22162 24968
= 36127 36128
spec 27458 22032 27459
spec 36129 35907 36130
subst 35963 35965 35614 36126 36131
refl 35959
law 36133
subst 35962 35958 35614 36132 36134
+ 22203 22464
+ 22160 24968
= 36136 36137
spec 27458 22031 27459
spec 36138 35908 36139
subst 35957 35959 35615 36135 36140
refl 35953
law 36142
subst 35956 35952 35615 36141 36143
+ 22203 22389
+ 22159 24968
= 36145 36146
spec 27458 22028 27459
spec 36147 35909 36148
subst 35951 35953 35616 36144 36149
refl 35947
law 36151
subst 35950 35946 35616 36150 36152
+ 22203 22333
+ 22158 24968
= 36154 36155
spec 27458 22027 27459
spec 36156 35910 36157
subst 35945 35947 35617 36153 36158
refl 35941
law 36160
subst 35944 35940 35617 36159 36161
+ 22203 22284
+ 22157 24968
= 36163 36164
spec 27458 22025 27459
spec 36165 35911 36166
subst 35939 35941 35618 36162 36167
refl 35935
law 36169
subst 35938 35934 35618 36168 36170
+ 22203 22231
+ 22039 24968
= 36172 36173
spec 27458 22022 27459
spec 36174 35912 36175
subst 35933 35935 35619 36171 36176
+ 22137 22136
+ 22056 36178
+ 22206 22195
+ 22203 36180
= 36181 24968
= 36180 1
+ 22057 22063
+ 22054 36184
+ 22053 36185
+ 22050 36186
+ 22048 36187
+ 22047 36188
+ 22045 36189
+ 22042 36190
+ 22041 36191
+ 22038 36192
+ 22036 36193
+ 22035 36194
+ 22032 36195
+ 22031 36196
+ 22028 36197
+ 22027 36198
+ 22025 36199
+ 22022 36200
+ 22058 36201
+ 22173 22238
+ 22172 36203
+ 22171 36204
+ 22061 36205
+ 22170 36206
+ 22169 36207
+ 22168 36208
+ 22167 36209
+ 22166 36210
+ 22165 36211
+ 22164 36212
+ 22163 36213
+ 22162 36214
+ 22160 36215
+ 22159 36216
+ 22158 36217
+ 22157 36218
+ 22039 36219
+ 22204 36220
= 36221 1
+ 22058 36200
+ 22022 36223
+ 22204 36219
+ 22039 36225
= 36226 22231
= 36225 1
+ 22058 36199
+ 22025 36229
+ 22204 36218
+ 22157 36231
= 36232 22284
= 36231 1
+ 22058 36198
+ 22027 36235
+ 22204 36217
+ 22158 36237
= 36238 22333
= 36237 1
+ 22058 36197
+ 22028 36241
+ 22204 36216
+ 22159 36243
= 36244 22389
= 36243 1
+ 22058 36196
+ 22031 36247
+ 22204 36215
+ 22160 36249
= 36250 22464
= 36249 1
+ 22058 36195
+ 22032 36253
+ 22204 36214
+ 22162 36255
= 36256 22555
= 36255 1
+ 22058 36194
+ 22035 36259
+ 22204 36213
+ 22163 36261
= 36262 22665
= 36261 1
+ 22058 36193
+ 22036 36265
+ 22204 36212
+ 22164 36267
= 36268 22789
= 36267 1
+ 22058 36192
+ 22038 36271
+ 22204 36211
+ 22165 36273
= 36274 22923
= 36273 1
+ 22058 36191
+ 22041 36277
+ 22204 36210
+ 22166 36279
= 36280 23082
= 36279 1
+ 22058 36190
+ 22042 36283
+ 22204 36209
+ 22167 36285
= 36286 23258
= 36285 1
+ 22058 36189
+ 22045 36289
+ 22204 36208
+ 22168 36291
= 36292 23452
= 36291 1
+ 22058 36188
+ 22047 36295
+ 22204 36207
+ 22169 36297
= 36298 23672
= 36297 1
+ 22058 36187
+ 22048 36301
+ 22204 36206
+ 22170 36303
= 36304 23899
= 36303 1
+ 22058 36186
+ 22050 36307
+ 22204 36205
+ 22061 36309
= 36310 24135
= 36309 1
+ 22058 36185
+ 22053 36313
+ 22204 36204
+ 22171 36315
= 36316 24396
= 36315 1
+ 22058 36184
+ 22054 36319
+ 22204 36203
+ 22172 36321
= 36322 24674
+ 22204 24970
+ 22173 25289
= 36324 36325
spec 26781 22057 26782
spec 36326 22063 36327
refl 36320
law 36329
subst 36323 36319 22065 36328 36330
+ 22204 24674
+ 22172 25289
= 36332 36333
spec 26781 22054 26782
spec 36334 36184 36335
subst 36318 36320 35897 36331 36336
refl 36314
law 36338
subst 36317 36313 35897 36337 36339
+ 22204 24396
+ 22171 25289
= 36341 36342
spec 26781 22053 26782
spec 36343 36185 36344
subst 36312 36314 35898 36340 36345
refl 36308
law 36347
subst 36311 36307 35898 36346 36348
+ 22204 24135
+ 22061 25289
= 36350 36351
spec 26781 22050 26782
spec 36352 36186 36353
subst 36306 36308 35899 36349 36354
refl 36302
law 36356
subst 36305 36301 35899 36355 36357
+ 22204 23899
+ 22170 25289
= 36359 36360
spec 26781 22048 26782
spec 36361 36187 36362
subst 36300 36302 35900 36358 36363
refl 36296
law 36365
subst 36299 36295 35900 36364 36366
+ 22204 23672
+ 22169 25289
= 36368 36369
spec 26781 22047 26782
spec 36370 36188 36371
subst 36294 36296 35901 36367 36372
refl 36290
law 36374
subst 36293 36289 35901 36373 36375
+ 22204 23452
+ 22168 25289
= 36377 36378
spec 26781 22045 26782
spec 36379 36189 36380
subst 36288 36290 35902 36376 36381
refl 36284
law 36383
subst 36287 36283 35902 36382 36384
+ 22204 23258
+ 22167 25289
= 36386 36387
spec 26781 22042 26782
spec 36388 36190 36389
subst 36282 36284 35903 36385 36390
refl 36278
law 36392
subst 36281 36277 35903 36391 36393
+ 22204 23082
+ 22166 25289
= 36395 36396
spec 26781 22041 26782
spec 36397 36191 36398
subst 36276 36278 35904 36394 36399
refl 36272
law 36401
subst 36275 36271 35904 36400 36402
+ 22204 22923
+ 22165 25289
= 36404 36405
spec 26781 22038 26782
spec 36406 36192 36407
subst 36270 36272 35905 36403 36408
refl 36266
law 36410
subst 36269 36265 35905 36409 36411
+ 22204 22789
+ 22164 25289
= 36413 36414
spec 26781 22036 26782
spec 36415 36193 36416
subst 36264 36266 35906 36412 36417
refl 36260
law 36419
subst 36263 36259 35906 36418 36420
+ 22204 22665
+ 22163 25289
= 36422 36423
spec 26781 22035 26782
spec 36424 36194 36425
subst 36258 36260 35907 36421 36426
refl 36254
law 36428
subst 36257 36253 35907 36427 36429
+ 22204 22555
+ 22162 25289
= 36431 36432
spec 26781 22032 26782
spec 36433 36195 36434
subst 36252 36254 35908 36430 36435
refl 36248
law 36437
subst 36251 36247 35908 36436 36438
+ 22204 22464
+ 22160 25289
= 36440 36441
spec 26781 22031 26782
spec 36442 36196 36443
subst 36246 36248 35909 36439 36444
refl 36242
law 36446
subst 36245 36241 35909 36445 36447
+ 22204 22389
+ 22159 25289
= 36449 36450
spec 26781 22028 26782
spec 36451 36197 36452
subst 36240 36242 35910 36448 36453
refl 36236
law 36455
subst 36239 36235 35910 36454 36456
+ 22204 22333
+ 22158 25289
= 36458 36459
spec 26781 22027 26782
spec 36460 36198 36461
subst 36234 36236 35911 36457 36462
refl 36230
law 36464
subst 36233 36229 35911 36463 36465
+ 22204 22284
+ 22157 25289
= 36467 36468
spec 26781 22025 26782
spec 36469 36199 36470
subst 36228 36230 35912 36466 36471
refl 36224
law 36473
subst 36227 36223 35912 36472 36474
+ 22204 22231
+ 22039 25289
= 36476 36477
spec 26781 22022 26782
spec 36478 36200 36479
subst 36222 36224 35913 36475 36480
+ 22061 22136
+ 22058 36482
+ 22205 22195
+ 22204 36484
= 36485 25289
= 36484 1
+ 22061 22135
+ 22022 36488
+ 22205 22194
+ 22039 36490
= 36491 22231
= 36490 1
+ 22061 22134
+ 22025 36494
+ 22205 22193
+ 22157 36496
= 36497 22284
= 36496 1
+ 22061 22133
+ 22027 36500
+ 22205 22192
+ 22158 36502
= 36503 22333
= 36502 1
+ 22061 22132
+ 22028 36506
+ 22205 22191
+ 22159 36508
= 36509 22389
= 36508 1
+ 22061 22131
+ 22031 36512
+ 22205 22190
+ 22160 36514
= 36515 22464
= 36514 1
+ 22061 22130
+ 22032 36518
+ 22205 22189
+ 22162 36520
= 36521 22555
= 36520 1
+ 22061 22129
+ 22035 36524
+ 22205 22188
+ 22163 36526
= 36527 22665
= 36526 1
+ 22061 22128
+ 22036 36530
+ 22205 22187
+ 22164 36532
= 36533 22789
= 36532 1
+ 22061 22127
+ 22038 36536
+ 22205 22186
+ 22165 36538
= 36539 22923
= 36538 1
+ 22061 22126
+ 22041 36542
+ 22205 22185
+ 22166 36544
= 36545 23082
= 36544 1
+ 22061 22125
+ 22042 36548
+ 22205 22184
+ 22167 36550
= 36551 23258
= 36550 1
+ 22061 22124
+ 22045 36554
+ 22205 22183
+ 22168 36556
= 36557 23452
= 36556 1
+ 22061 22123
+ 22047 36560
+ 22205 22182
+ 22169 36562
= 36563 23672
= 36562 1
+ 22061 22122
+ 22048 36566
+ 22205 22181
+ 22170 36568
= 36569 23899
= 36568 1
+ 22061 22121
+ 22050 36572
+ 22205 22180
+ 22061 36574
= 36575 24135
= 36574 1
+ 22061 22120
+ 22053 36578
+ 22205 22179
+ 22171 36580
= 36581 24396
= 36580 1
+ 22061 22119
+ 22054 36584
+ 22205 22178
+ 22172 36586
= 36587 24674
= 36586 1
+ 22061 22118
+ 22057 36590
+ 22205 22177
+ 22173 36592
= 36593 24970
= 36592 1
+ 22061 22060
+ 22059 36596
+ 22205 22176
+ 22174 36598
= 36599 25291
spec 26956 22060 26957
refl 36597
law 36602
subst 36600 36596 22062 36601 36603
+ 22205 25291
+ 22174 24139
= 36605 36606
spec 26970 22059 26971
spec 36607 22060 36608
subst 36595 36597 22063 36604 36609
refl 36591
law 36611
subst 36594 36590 22063 36610 36612
+ 22205 24970
+ 22173 24139
= 36614 36615
spec 26970 22057 26971
spec 36616 22118 36617
subst 36589 36591 36184 36613 36618
refl 36585
law 36620
subst 36588 36584 36184 36619 36621
+ 22205 24674
+ 22172 24139
= 36623 36624
spec 26970 22054 26971
spec 36625 22119 36626
subst 36583 36585 36185 36622 36627
refl 36579
law 36629
subst 36582 36578 36185 36628 36630
+ 22205 24396
+ 22171 24139
= 36632 36633
spec 26970 22053 26971
spec 36634 22120 36635
subst 36577 36579 36186 36631 36636
refl 36573
law 36638
subst 36576 36572 36186 36637 36639
+ 22205 24135
+ 22061 24139
= 36641 36642
spec 26970 22050 26971
spec 36643 22121 36644
subst 36571 36573 36187 36640 36645
refl 36567
law 36647
subst 36570 36566 36187 36646 36648
+ 22205 23899
+ 22170 24139
= 36650 36651
spec 26970 22048 26971
spec 36652 22122 36653
subst 36565 36567 36188 36649 36654
refl 36561
law 36656
subst 36564 36560 36188 36655 36657
+ 22205 23672
+ 22169 24139
= 36659 36660
spec 26970 22047 26971
spec 36661 22123 36662
subst 36559 36561 36189 36658 36663
refl 36555
law 36665
subst 36558 36554 36189 36664 36666
+ 22205 23452
+ 22168 24139
= 36668 36669
spec 26970 22045 26971
spec 36670 22124 36671
subst 36553 36555 36190 36667 36672
refl 36549
law 36674
subst 36552 36548 36190 36673 36675
+ 22205 23258
+ 22167 24139
= 36677 36678
spec 26970 22042 26971
spec 36679 22125 36680
subst 36547 36549 36191 36676 36681
refl 36543
law 36683
subst 36546 36542 36191 36682 36684
+ 22205 23082
+ 22166 24139
= 36686 36687
spec 26970 22041 26971
spec 36688 22126 36689
subst 36541 36543 36192 36685 36690
refl 36537
law 36692
subst 36540 36536 36192 36691 36693
+ 22205 22923
+ 22165 24139
= 36695 36696
spec 26970 22038 26971
spec 36697 22127 36698
subst 36535 36537 36193 36694 36699
refl 36531
law 36701
subst 36534 36530 36193 36700 36702
+ 22205 22789
+ 22164 24139
= 36704 36705
spec 26970 22036 26971
spec 36706 22128 36707
subst 36529 36531 36194 36703 36708
refl 36525
law 36710
subst 36528 36524 36194 36709 36711
+ 22205 22665
+ 22163 24139
= 36713 36714
spec 26970 22035 26971
spec 36715 22129 36716
subst 36523 36525 36195 36712 36717
refl 36519
law 36719
subst 36522 36518 36195 36718 36720
+ 22205 22555
+ 22162 24139
= 36722 36723
spec 26970 22032 26971
spec 36724 22130 36725
subst 36517 36519 36196 36721 36726
refl 36513
law 36728
subst 36516 36512 36196 36727 36729
+ 22205 22464
+ 22160 24139
= 36731 36732
spec 26970 22031 26971
spec 36733 22131 36734
subst 36511 36513 36197 36730 36735
refl 36507
law 36737
subst 36510 36506 36197 36736 36738
+ 22205 22389
+ 22159 24139
= 36740 36741
spec 26970 22028 26971
spec 36742 22132 36743
subst 36505 36507 36198 36739 36744
refl 36501
law 36746
subst 36504 36500 36198 36745 36747
+ 22205 22333
+ 22158 24139
= 36749 36750
spec 26970 22027 26971
spec 36751 22133 36752
subst 36499 36501 36199 36748 36753
refl 36495
law 36755
subst 36498 36494 36199 36754 36756
+ 22205 22284
+ 22157 24139
= 36758 36759
spec 26970 22025 26971
spec 36760 22134 36761
subst 36493 36495 36200 36757 36762
refl 36489
law 36764
subst 36492 36488 36200 36763 36765
+ 22205 22231
+ 22039 24139
= 36767 36768
spec 26970 22022 26971
spec 36769 22135 36770
subst 36487 36489 36201 36766 36771
refl 36483
law 36773
subst 36486 36482 36201 36772 36774
spec 27070 22136 27076
subst 36183 36483 36202 36775 36776
subst 36183 36202 35913 36481 36777
refl 36179
law 36779
subst 36182 36178 35913 36778 36780
+ 22207 1
+ 22203 27068
= 36782 36783
+ 27453 5
+ 36785 1
= 36786 27454
all 36787
spec 23 22056 2872
spec 36788 22137 36789
spec 36784 22136 36790
subst 35896 36179 35914 36781 36791
subst 35896 35914 35619 36177 36792
refl 35892
law 36794
subst 35895 35891 35619 36793 36795
+ 22208 1
+ 22202 36782
= 36797 36798
+ 35738 5
+ 36800 1
= 36801 35739
all 36802
spec 23 22055 2872
spec 36803 22138 36804
spec 36799 22136 36805
subst 35602 35892 35620 36796 36806
subst 35602 35620 35364 35890 36807
refl 35598
law 36809
subst 35601 35597 35364 36808 36810
+ 22209 1
+ 22201 36797
= 36812 36813
spec 27089 22139 27090
spec 36814 22136 36815
subst 35349 35598 35365 36811 36816
subst 35349 35365 35111 35596 36817
refl 35345
law 36819
subst 35348 35344 35111 36818 36820
+ 22210 1
+ 22200 36812
= 36822 36823
spec 27104 22140 27105
spec 36824 22136 36825
subst 35096 35345 35112 36821 36826
subst 35096 35112 34869 35343 36827
refl 35092
law 36829
subst 35095 35091 34869 36828 36830
+ 22211 1
+ 22058 36822
= 36832 36833
+ 22204 5
+ 36835 1
= 36836 34967
all 36837
spec 23 22049 2872
spec 36838 22141 36839
spec 36834 22136 36840
subst 34855 35092 34870 36831 36841
subst 34855 34870 34665 35090 36842
refl 34851
law 36844
subst 34854 34850 34665 36843 36845
+ 22212 1
+ 22057 36832
= 36847 36848
spec 27508 22142 27509
spec 36849 22136 36850
subst 34653 34851 34666 36846 36851
subst 34653 34666 34479 34849 36852
refl 34649
law 36854
subst 34652 34648 34479 36853 36855
+ 22213 1
+ 22199 36847
= 36857 36858
spec 27523 22143 27524
spec 36859 22136 36860
subst 34468 34649 34480 36856 36861
subst 34468 34480 34289 34647 36862
refl 34464
law 36864
subst 34467 34463 34289 36863 36865
+ 22214 1
+ 22052 36857
= 36867 36868
+ 22201 5
+ 36870 1
= 36871 34366
all 36872
spec 23 22043 2872
spec 36873 22144 36874
spec 36869 22136 36875
subst 34278 34464 34290 36866 36876
subst 34278 34290 34136 34462 36877
refl 34274
law 36879
subst 34277 34273 34136 36878 36880
+ 22215 1
+ 22051 36867
= 36882 36883
spec 27119 22145 27120
spec 36884 22136 36885
subst 34127 34274 34137 36881 36886
subst 34127 34137 33980 34272 36887
refl 34123
law 36889
subst 34126 34122 33980 36888 36890
+ 22216 1
+ 22050 36882
= 36892 36893
+ 22061 5
+ 36895 1
= 36896 34043
all 36897
spec 23 22039 2872
spec 36898 22146 36899
spec 36894 22136 36900
subst 33971 34123 33981 36891 36901
subst 33971 33981 33845 34121 36902
refl 33967
law 36904
subst 33970 33966 33845 36903 36905
+ 22217 1
+ 22198 36892
= 36907 36908
spec 27134 22147 27135
spec 36909 22136 36910
subst 33837 33967 33846 36906 36911
subst 33837 33846 33743 33965 36912
refl 33833
law 36914
subst 33836 33832 33743 36913 36915
+ 22218 1
+ 22049 36907
= 36917 36918
spec 27538 22148 27539
spec 36919 22136 36920
subst 33737 33833 33744 36916 36921
subst 33737 33744 33636 33831 36922
refl 33733
law 36924
subst 33736 33732 33636 36923 36925
+ 22219 1
+ 22197 36917
= 36927 36928
+ 33678 5
+ 36930 1
= 36931 33679
all 36932
spec 23 22033 2872
spec 36933 22149 36934
spec 36929 22136 36935
subst 33630 33733 33637 36926 36936
subst 33630 33637 33568 33731 36937
refl 33626
law 36939
subst 33629 33625 33568 36938 36940
+ 22220 1
+ 22045 36927
= 36942 36943
spec 27553 22150 27554
spec 36944 22136 36945
subst 33564 33626 33569 36941 36946
subst 33564 33569 33502 33624 36947
refl 33560
law 36949
subst 33563 33559 33502 36948 36950
+ 22221 1
+ 22196 36942
= 36952 36953
spec 27149 22151 27150
spec 36954 22136 36955
subst 33498 33560 33503 36951 36956
subst 33498 33503 33468 33558 36957
refl 33494
law 36959
subst 33497 33493 33468 36958 36960
+ 22222 1
+ 22043 36952
= 36962 36963
spec 27568 22152 27569
spec 36964 22136 36965
subst 33466 33494 33469 36961 36966
subst 33466 33469 33454 33492 36967
refl 33462
law 36969
subst 33465 33461 33454 36968 36970
+ 22223 1
+ 22041 36962
= 36972 36973
spec 27164 22153 27165
spec 36974 22136 36975
subst 33453 33462 33455 36971 36976
subst 33453 33455 33436 33460 36977
refl 33449
law 36979
subst 33452 33448 33436 36978 36980
+ 22224 1
+ 22040 36972
= 36982 36983
+ 22051 5
+ 36985 1
= 36986 33441
all 36987
spec 23 22023 2872
spec 36988 22154 36989
spec 36984 22136 36990
subst 33435 33449 33437 36981 36991
subst 33435 33437 22100 33447 36992
+ 22155 1059
+ 22224 22019
= 36995 36982
= 22019 1
+ 22041 32520
+ 22036 36998
+ 22028 36999
+ 22025 37000
+ 22054 22057
+ 22048 37002
+ 22047 37003
+ 22045 37004
+ 22042 37005
+ 22038 37006
+ 22035 37007
+ 22032 37008
+ 22031 37009
+ 22027 37010
+ 22022 37011
+ 37001 37012
+ 22166 32525
+ 22164 37014
+ 22159 37015
+ 22157 37016
+ 22172 22173
+ 22170 37018
+ 22169 37019
+ 22168 37020
+ 22167 37021
+ 22165 37022
+ 22163 37023
+ 22162 37024
+ 22160 37025
+ 22158 37026
+ 22039 37027
+ 37017 37028
= 37029 1
+ 22022 22134
+ 22025 37031
+ 22157 22231
+ 22039 22284
= 37033 37034
spec 22292 22022 22293
spec 37035 22134 37036
+ 37000 37012
+ 22025 37038
+ 37016 37028
+ 22157 37040
= 37041 22284
= 37040 1
+ 22027 22132
+ 22022 37044
+ 22028 37045
+ 22158 22191
+ 22039 37047
+ 22159 37048
= 37049 1
+ 22028 37044
+ 22022 37051
+ 22159 37047
+ 22039 37053
= 37054 22231
+ 22159 22333
+ 22158 22389
= 37056 37057
spec 22397 22027 22398
spec 37058 22132 37059
refl 37052
law 37061
subst 37055 37051 22134 37060 37062
+ 22159 22231
+ 22039 22389
= 37064 37065
spec 22397 22022 22398
spec 37066 37044 37067
subst 37050 37052 37031 37063 37068
+ 36999 37012
+ 22028 37070
+ 37015 37028
+ 22159 37072
= 37073 22389
= 37072 1
+ 22035 22128
+ 22032 37076
+ 22031 37077
+ 22027 37078
+ 22022 37079
+ 22036 37080
+ 22163 22187
+ 22162 37082
+ 22160 37083
+ 22158 37084
+ 22039 37085
+ 22164 37086
= 37087 1
+ 22036 37079
+ 22022 37089
+ 22164 37085
+ 22039 37091
= 37092 22231
= 37091 1
+ 22036 37078
+ 22027 37095
+ 22164 37084
+ 22158 37097
= 37098 22333
= 37097 1
+ 22036 37077
+ 22031 37101
+ 22164 37083
+ 22160 37103
= 37104 22464
= 37103 1
+ 22036 37076
+ 22032 37107
+ 22164 37082
+ 22162 37109
= 37110 22555
+ 22164 22665
+ 22163 22789
= 37112 37113
spec 22797 22035 22798
spec 37114 22128 37115
refl 37108
law 37117
subst 37111 37107 22130 37116 37118
spec 30642 37076 30643
subst 37106 37108 22131 37119 37120
refl 37102
law 37122
subst 37105 37101 22131 37121 37123
spec 30650 37077 30651
subst 37100 37102 22132 37124 37125
refl 37096
law 37127
subst 37099 37095 22132 37126 37128
spec 30668 37078 30669
subst 37094 37096 37044 37129 37130
refl 37090
law 37132
subst 37093 37089 37044 37131 37133
spec 30686 37079 30687
subst 37088 37090 37045 37134 37135
+ 36998 37012
+ 22036 37137
+ 37014 37028
+ 22164 37139
= 37140 22789
= 37139 1
+ 22038 22126
+ 22035 37143
+ 22032 37144
+ 22031 37145
+ 22027 37146
+ 22022 37147
+ 22041 37148
+ 22165 22185
+ 22163 37150
+ 22162 37151
+ 22160 37152
+ 22158 37153
+ 22039 37154
+ 22166 37155
= 37156 1
+ 22041 37147
+ 22022 37158
+ 22166 37154
+ 22039 37160
= 37161 22231
= 37160 1
+ 22041 37146
+ 22027 37164
+ 22166 37153
+ 22158 37166
= 37167 22333
= 37166 1
+ 22041 37145
+ 22031 37170
+ 22166 37152
+ 22160 37172
= 37173 22464
= 37172 1
+ 22041 37144
+ 22032 37176
+ 22166 37151
+ 22162 37178
= 37179 22555
= 37178 1
+ 22041 37143
+ 22035 37182
+ 22166 37150
+ 22163 37184
= 37185 22665
+ 22166 22923
+ 22165 23082
= 37187 37188
spec 23090 22038 23091
spec 37189 22126 37190
refl 37183
law 37192
subst 37186 37182 22128 37191 37193
+ 22166 22665
+ 22163 23082
= 37195 37196
spec 23090 22035 23091
spec 37197 37143 37198
subst 37181 37183 37076 37194 37199
refl 37177
law 37201
subst 37180 37176 37076 37200 37202
spec 30842 37144 30843
subst 37175 37177 37077 37203 37204
refl 37171
law 37206
subst 37174 37170 37077 37205 37207
spec 30850 37145 30851
subst 37169 37171 37078 37208 37209
refl 37165
law 37211
subst 37168 37164 37078 37210 37212
spec 30868 37146 30869
subst 37163 37165 37079 37213 37214
refl 37159
law 37216
subst 37162 37158 37079 37215 37217
spec 30886 37147 30887
subst 37157 37159 37080 37218 37219
+ 32520 37012
+ 22041 37221
+ 32525 37028
+ 22166 37223
= 37224 23082
= 37223 1
+ 22048 22121
+ 22047 37227
+ 22045 37228
+ 22042 37229
+ 22038 37230
+ 22035 37231
+ 22032 37232
+ 22031 37233
+ 22027 37234
+ 22022 37235
+ 22050 37236
+ 22170 22180
+ 22169 37238
+ 22168 37239
+ 22167 37240
+ 22165 37241
+ 22163 37242
+ 22162 37243
+ 22160 37244
+ 22158 37245
+ 22039 37246
+ 22061 37247
= 37248 1
+ 22050 37235
+ 22022 37250
+ 22061 37246
+ 22039 37252
= 37253 22231
= 37252 1
+ 22050 37234
+ 22027 37256
+ 22061 37245
+ 22158 37258
= 37259 22333
= 37258 1
+ 22050 37233
+ 22031 37262
+ 22061 37244
+ 22160 37264
= 37265 22464
= 37264 1
+ 22050 37232
+ 22032 37268
+ 22061 37243
+ 22162 37270
= 37271 22555
= 37270 1
+ 22050 37231
+ 22035 37274
+ 22061 37242
+ 22163 37276
= 37277 22665
= 37276 1
+ 22050 37230
+ 22038 37280
+ 22061 37241
+ 22165 37282
= 37283 22923
= 37282 1
+ 22050 37229
+ 22042 37286
+ 22061 37240
+ 22167 37288
= 37289 23258
= 37288 1
+ 22050 37228
+ 22045 37292
+ 22061 37239
+ 22168 37294
= 37295 23452
= 37294 1
+ 22050 37227
+ 22047 37298
+ 22061 37238
+ 22169 37300
= 37301 23672
+ 22061 23899
+ 22170 24135
= 37303 37304
spec 24142 22048 24143
spec 37305 22121 37306
refl 37299
law 37308
subst 37302 37298 22123 37307 37309
+ 22061 23672
+ 22169 24135
= 37311 37312
spec 24142 22047 24143
spec 37313 37227 37314
subst 37297 37299 22124 37310 37315
refl 37293
law 37317
subst 37296 37292 22124 37316 37318
spec 29353 37228 29354
subst 37291 37293 22125 37319 37320
refl 37287
law 37322
subst 37290 37286 22125 37321 37323
spec 29361 37229 29362
subst 37285 37287 22126 37324 37325
refl 37281
law 37327
subst 37284 37280 22126 37326 37328
spec 29379 37230 29380
subst 37279 37281 37143 37329 37330
refl 37275
law 37332
subst 37278 37274 37143 37331 37333
spec 29397 37231 29398
subst 37273 37275 37144 37334 37335
refl 37269
law 37337
subst 37272 37268 37144 37336 37338
spec 29406 37232 29407
subst 37267 37269 37145 37339 37340
refl 37263
law 37342
subst 37266 37262 37145 37341 37343
spec 29415 37233 29416
subst 37261 37263 37146 37344 37345
refl 37257
law 37347
subst 37260 37256 37146 37346 37348
spec 29433 37234 29434
subst 37255 37257 37147 37349 37350
refl 37251
law 37352
subst 37254 37250 37147 37351 37353
spec 29451 37235 29452
subst 37249 37251 37148 37354 37355
+ 32519 37012
+ 22050 37357
+ 32524 37028
+ 22061 37359
= 37360 24135
= 37359 1
+ 22048 22120
+ 22047 37363
+ 22045 37364
+ 22042 37365
+ 22038 37366
+ 22035 37367
+ 22032 37368
+ 22031 37369
+ 22027 37370
+ 22022 37371
+ 22053 37372
+ 22170 22179
+ 22169 37374
+ 22168 37375
+ 22167 37376
+ 22165 37377
+ 22163 37378
+ 22162 37379
+ 22160 37380
+ 22158 37381
+ 22039 37382
+ 22171 37383
= 37384 1
+ 22053 37371
+ 22022 37386
+ 22171 37382
+ 22039 37388
= 37389 22231
= 37388 1
+ 22053 37370
+ 22027 37392
+ 22171 37381
+ 22158 37394
= 37395 22333
= 37394 1
+ 22053 37369
+ 22031 37398
+ 22171 37380
+ 22160 37400
= 37401 22464
= 37400 1
+ 22053 37368
+ 22032 37404
+ 22171 37379
+ 22162 37406
= 37407 22555
= 37406 1
+ 22053 37367
+ 22035 37410
+ 22171 37378
+ 22163 37412
= 37413 22665
= 37412 1
+ 22053 37366
+ 22038 37416
+ 22171 37377
+ 22165 37418
= 37419 22923
= 37418 1
+ 22053 37365
+ 22042 37422
+ 22171 37376
+ 22167 37424
= 37425 23258
= 37424 1
+ 22053 37364
+ 22045 37428
+ 22171 37375
+ 22168 37430
= 37431 23452
= 37430 1
+ 22053 37363
+ 22047 37434
+ 22171 37374
+ 22169 37436
= 37437 23672
+ 22171 23899
+ 22170 24396
= 37439 37440
spec 24404 22048 24405
spec 37441 22120 37442
refl 37435
law 37444
subst 37438 37434 37227 37443 37445
+ 22171 23672
+ 22169 24396
= 37447 37448
spec 24404 22047 24405
spec 37449 37363 37450
subst 37433 37435 37228 37446 37451
refl 37429
law 37453
subst 37432 37428 37228 37452 37454
spec 29555 37364 29556
subst 37427 37429 37229 37455 37456
refl 37423
law 37458
subst 37426 37422 37229 37457 37459
spec 29563 37365 29564
subst 37421 37423 37230 37460 37461
refl 37417
law 37463
subst 37420 37416 37230 37462 37464
spec 29581 37366 29582
subst 37415 37417 37231 37465 37466
refl 37411
law 37468
subst 37414 37410 37231 37467 37469
spec 29599 37367 29600
subst 37409 37411 37232 37470 37471
refl 37405
law 37473
subst 37408 37404 37232 37472 37474
spec 29608 37368 29609
subst 37403 37405 37233 37475 37476
refl 37399
law 37478
subst 37402 37398 37233 37477 37479
spec 29617 37369 29618
subst 37397 37399 37234 37480 37481
refl 37393
law 37483
subst 37396 37392 37234 37482 37484
spec 29635 37370 29636
subst 37391 37393 37235 37485 37486
refl 37387
law 37488
subst 37390 37386 37235 37487 37489
spec 29653 37371 29654
subst 37385 37387 37236 37490 37491
+ 22118 37012
+ 22053 37493
+ 22177 37028
+ 22171 37495
= 37496 24396
= 37495 1
+ 22057 22060
+ 22054 37499
+ 22048 37500
+ 22047 37501
+ 22045 37502
+ 22042 37503
+ 22038 37504
+ 22035 37505
+ 22032 37506
+ 22031 37507
+ 22027 37508
+ 22022 37509
+ 22059 37510
+ 22173 22176
+ 22172 37512
+ 22170 37513
+ 22169 37514
+ 22168 37515
+ 22167 37516
+ 22165 37517
+ 22163 37518
+ 22162 37519
+ 22160 37520
+ 22158 37521
+ 22039 37522
+ 22174 37523
= 37524 1
+ 22059 37509
+ 22022 37526
+ 22174 37522
+ 22039 37528
= 37529 22231
= 37528 1
+ 22059 37508
+ 22027 37532
+ 22174 37521
+ 22158 37534
= 37535 22333
= 37534 1
+ 22059 37507
+ 22031 37538
+ 22174 37520
+ 22160 37540
= 37541 22464
= 37540 1
+ 22059 37506
+ 22032 37544
+ 22174 37519
+ 22162 37546
= 37547 22555
= 37546 1
+ 22059 37505
+ 22035 37550
+ 22174 37518
+ 22163 37552
= 37553 22665
= 37552 1
+ 22059 37504
+ 22038 37556
+ 22174 37517
+ 22165 37558
= 37559 22923
= 37558 1
+ 22059 37503
+ 22042 37562
+ 22174 37516
+ 22167 37564
= 37565 23258
= 37564 1
+ 22059 37502
+ 22045 37568
+ 22174 37515
+ 22168 37570
= 37571 23452
= 37570 1
+ 22059 37501
+ 22047 37574
+ 22174 37514
+ 22169 37576
= 37577 23672
= 37576 1
+ 22059 37500
+ 22048 37580
+ 22174 37513
+ 22170 37582
= 37583 23899
= 37582 1
+ 22059 37499
+ 22054 37586
+ 22174 37512
+ 22172 37588
= 37589 24674
+ 22174 24970
+ 22173 25291
= 37591 37592
spec 25299 22057 25300
spec 37593 22060 37594
refl 37587
law 37596
subst 37590 37586 22119 37595 37597
+ 22174 24674
+ 22172 25291
= 37599 37600
spec 25299 22054 25300
spec 37601 37499 37602
subst 37585 37587 22120 37598 37603
refl 37581
law 37605
subst 37584 37580 22120 37604 37606
spec 32632 37500 32633
subst 37579 37581 37363 37607 37608
refl 37575
law 37610
subst 37578 37574 37363 37609 37611
spec 32641 37501 32642
subst 37573 37575 37364 37612 37613
refl 37569
law 37615
subst 37572 37568 37364 37614 37616
spec 30161 37502 30162
subst 37567 37569 37365 37617 37618
refl 37563
law 37620
subst 37566 37562 37365 37619 37621
spec 30169 37503 30170
subst 37561 37563 37366 37622 37623
refl 37557
law 37625
subst 37560 37556 37366 37624 37626
spec 30187 37504 30188
subst 37555 37557 37367 37627 37628
refl 37551
law 37630
subst 37554 37550 37367 37629 37631
spec 30205 37505 30206
subst 37549 37551 37368 37632 37633
refl 37545
law 37635
subst 37548 37544 37368 37634 37636
spec 30214 37506 30215
subst 37543 37545 37369 37637 37638
refl 37539
law 37640
subst 37542 37538 37369 37639 37641
spec 30223 37507 30224
subst 37537 37539 37370 37642 37643
refl 37533
law 37645
subst 37536 37532 37370 37644 37646
spec 30241 37508 30242
subst 37531 37533 37371 37647 37648
refl 37527
law 37650
subst 37530 37526 37371 37649 37651
spec 30259 37509 30260
subst 37525 37527 37372 37652 37653
+ 22060 37012
+ 22059 37655
+ 22176 37028
+ 22174 37657
= 37658 25291
= 37657 1
+ 22060 37011
+ 22022 37661
+ 22176 37027
+ 22039 37663
= 37664 22231
= 37663 1
+ 22060 37010
+ 22027 37667
+ 22176 37026
+ 22158 37669
= 37670 22333
= 37669 1
+ 22060 37009
+ 22031 37673
+ 22176 37025
+ 22160 37675
= 37676 22464
= 37675 1
+ 22060 37008
+ 22032 37679
+ 22176 37024
+ 22162 37681
= 37682 22555
= 37681 1
+ 22060 37007
+ 22035 37685
+ 22176 37023
+ 22163 37687
= 37688 22665
= 37687 1
+ 22060 37006
+ 22038 37691
+ 22176 37022
+ 22165 37693
= 37694 22923
= 37693 1
+ 22060 37005
+ 22042 37697
+ 22176 37021
+ 22167 37699
= 37700 23258
= 37699 1
+ 22060 37004
+ 22045 37703
+ 22176 37020
+ 22168 37705
= 37706 23452
= 37705 1
+ 22060 37003
+ 22047 37709
+ 22176 37019
+ 22169 37711
= 37712 23672
= 37711 1
+ 22060 37002
+ 22048 37715
+ 22176 37018
+ 22170 37717
= 37718 23899
= 37717 1
+ 22060 22057
+ 22054 37721
+ 22176 22173
+ 22172 37723
= 37724 24674
spec 30335 22057 30336
refl 37722
law 37727
subst 37725 37721 37499 37726 37728
+ 22176 24674
+ 22172 25579
= 37730 37731
spec 25587 22054 25588
spec 37732 22057 37733
subst 37720 37722 37500 37729 37734
refl 37716
law 37736
subst 37719 37715 37500 37735 37737
spec 32683 37002 32684
subst 37714 37716 37501 37738 37739
refl 37710
law 37741
subst 37713 37709 37501 37740 37742
spec 32692 37003 32693
subst 37708 37710 37502 37743 37744
refl 37704
law 37746
subst 37707 37703 37502 37745 37747
+ 22176 23452
+ 22168 25579
= 37749 37750
spec 25587 22045 25588
spec 37751 37004 37752
subst 37702 37704 37503 37748 37753
refl 37698
law 37755
subst 37701 37697 37503 37754 37756
spec 30343 37005 30344
subst 37696 37698 37504 37757 37758
refl 37692
law 37760
subst 37695 37691 37504 37759 37761
spec 30361 37006 30362
subst 37690 37692 37505 37762 37763
refl 37686
law 37765
subst 37689 37685 37505 37764 37766
spec 30379 37007 30380
subst 37684 37686 37506 37767 37768
refl 37680
law 37770
subst 37683 37679 37506 37769 37771
spec 30388 37008 30389
subst 37678 37680 37507 37772 37773
refl 37674
law 37775
subst 37677 37673 37507 37774 37776
spec 30397 37009 30398
subst 37672 37674 37508 37777 37778
refl 37668
law 37780
subst 37671 37667 37508 37779 37781
spec 30415 37010 30416
subst 37666 37668 37509 37782 37783
refl 37662
law 37785
subst 37665 37661 37509 37784 37786
spec 30433 37011 30434
subst 37660 37662 37510 37787 37788
refl 37656
law 37790
subst 37659 37655 37510 37789 37791
spec 25758 37012 25764
subst 37498 37656 37511 37792 37793
subst 37498 37511 37372 37654 37794
refl 37494
law 37796
subst 37497 37493 37372 37795 37797
+ 32524 1
+ 22171 25756
= 37799 37800
spec 25807 22118 25808
spec 37801 37012 37802
subst 37362 37494 37373 37798 37803
subst 37362 37373 37236 37492 37804
refl 37358
law 37806
subst 37361 37357 37236 37805 37807
+ 32525 1
+ 22061 37799
= 37809 37810
spec 25822 32519 25823
spec 37811 37012 37812
subst 37226 37358 37237 37808 37813
subst 37226 37237 37148 37356 37814
refl 37222
law 37816
subst 37225 37221 37148 37815 37817
+ 37014 1
+ 22166 37809
= 37819 37820
spec 25897 32520 25898
spec 37821 37012 37822
subst 37142 37222 37149 37818 37823
subst 37142 37149 37080 37220 37824
refl 37138
law 37826
subst 37141 37137 37080 37825 37827
+ 37015 1
+ 22164 37819
= 37829 37830
spec 25927 36998 25928
spec 37831 37012 37832
subst 37075 37138 37081 37828 37833
subst 37075 37081 37045 37136 37834
refl 37071
law 37836
subst 37074 37070 37045 37835 37837
+ 37016 1
+ 22159 37829
= 37839 37840
spec 25987 36999 25988
spec 37841 37012 37842
subst 37043 37071 37046 37838 37843
subst 37043 37046 37031 37069 37844
refl 37039
law 37846
subst 37042 37038 37031 37845 37847
+ 37017 1
+ 22157 37839
= 37849 37850
spec 26017 37000 26018
spec 37851 37012 37852
subst 37030 37039 37032 37848 37853
subst 37030 37032 22136 37037 37854
+ 37001 1058
+ 37017 22018
= 37857 37849
= 22018 1
+ 22047 22057
+ 22045 37860
+ 22035 37861
+ 22031 37862
+ 22027 37863
+ 22048 22054
+ 22042 37865
+ 22038 37866
+ 22032 37867
+ 22022 37868
+ 37864 37869
+ 22169 22173
+ 22168 37871
+ 22163 37872
+ 22160 37873
+ 22158 37874
+ 22170 22172
+ 22167 37876
+ 22165 37877
+ 22162 37878
+ 22039 37879
+ 37875 37880
= 37881 1
+ 22022 37010
+ 22027 37883
+ 22158 22231
+ 22039 22333
= 37885 37886
spec 22340 22022 22341
spec 37887 37010 37888
+ 37863 37869
+ 22027 37890
+ 37874 37880
+ 22158 37892
= 37893 22333
= 37892 1
+ 22022 37009
+ 22031 37896
+ 22160 22231
+ 22039 22464
= 37898 37899
spec 22472 22022 22473
spec 37900 37009 37901
+ 37862 37869
+ 22031 37903
+ 37873 37880
+ 22160 37905
= 37906 22464
= 37905 1
+ 22032 37007
+ 22022 37909
+ 22035 37910
+ 22162 37023
+ 22039 37912
+ 22163 37913
= 37914 1
+ 22035 37909
+ 22022 37916
+ 22163 37912
+ 22039 37918
= 37919 22231
spec 30542 37007 30543
refl 37917
law 37922
subst 37920 37916 37009 37921 37923
spec 30586 37909 30587
subst 37915 37917 37896 37924 37925
+ 37861 37869
+ 22035 37927
+ 37872 37880
+ 22163 37929
= 37930 22665
= 37929 1
+ 22042 37004
+ 22038 37933
+ 22032 37934
+ 22022 37935
+ 22045 37936
+ 22167 37020
+ 22165 37938
+ 22162 37939
+ 22039 37940
+ 22168 37941
= 37942 1
+ 22045 37935
+ 22022 37944
+ 22168 37940
+ 22039 37946
= 37947 22231
= 37946 1
+ 22045 37934
+ 22032 37950
+ 22168 37939
+ 22162 37952
= 37953 22555
= 37952 1
+ 22045 37933
+ 22038 37956
+ 22168 37938
+ 22165 37958
= 37959 22923
+ 22168 23258
= 37961 31078
spec 23461 22042 23462
spec 37962 37004 37963
refl 37957
law 37965
subst 37960 37956 37006 37964 37966
+ 22168 22923
+ 22165 23452
= 37968 37969
spec 23461 22038 23462
spec 37970 37933 37971
subst 37955 37957 37007 37967 37972
refl 37951
law 37974
subst 37954 37950 37007 37973 37975
+ 22168 22555
+ 22162 23452
= 37977 37978
spec 23461 22032 23462
spec 37979 37934 37980
subst 37949 37951 37909 37976 37981
refl 37945
law 37983
subst 37948 37944 37909 37982 37984
spec 31070 37935 31071
subst 37943 37945 37910 37985 37986
+ 37860 37869
+ 22045 37988
+ 37871 37880
+ 22168 37990
= 37991 23452
= 37990 1
+ 22042 37003
+ 22038 37994
+ 22032 37995
+ 22022 37996
+ 22047 37997
+ 22167 37019
+ 22165 37999
+ 22162 38000
+ 22039 38001
+ 22169 38002
= 38003 1
+ 22047 37996
+ 22022 38005
+ 22169 38001
+ 22039 38007
= 38008 22231
= 38007 1
+ 22047 37995
+ 22032 38011
+ 22169 38000
+ 22162 38013
= 38014 22555
= 38013 1
+ 22047 37994
+ 22038 38017
+ 22169 37999
+ 22165 38019
= 38020 22923
spec 28957 37003 28958
refl 38018
law 38023
subst 38021 38017 37933 38022 38024
spec 28975 37994 28976
subst 38016 38018 37934 38025 38026
refl 38012
law 38028
subst 38015 38011 37934 38027 38029
spec 29002 37995 29003
subst 38010 38012 37935 38030 38031
refl 38006
law 38033
subst 38009 38005 37935 38032 38034
spec 29047 37996 29048
subst 38004 38006 37936 38035 38036
+ 22057 37869
+ 22047 38038
+ 22173 37880
+ 22169 38040
= 38041 23672
= 38040 1
+ 22057 37868
+ 22022 38044
+ 22173 37879
+ 22039 38046
= 38047 22231
= 38046 1
+ 22057 37867
+ 22032 38050
+ 22173 37878
+ 22162 38052
= 38053 22555
= 38052 1
+ 22057 37866
+ 22038 38056
+ 22173 37877
+ 22165 38058
= 38059 22923
= 38058 1
+ 22057 37865
+ 22042 38062
+ 22173 37876
+ 22167 38064
= 38065 23258
= 38064 1
+ 22057 22054
+ 22048 38068
+ 22173 22172
+ 22170 38070
= 38071 23899
+ 1 22173
= 24970 38073
spec 15 22057 2872
spec 38074 22054 38075
refl 38069
law 38077
subst 38072 38068 37002 38076 38078
spec 32566 22054 32567
subst 38067 38069 37003 38079 38080
refl 38063
law 38082
subst 38066 38062 37003 38081 38083
spec 29967 37865 29968
subst 38061 38063 37994 38084 38085
refl 38057
law 38087
subst 38060 38056 37994 38086 38088
spec 29985 37866 29986
subst 38055 38057 37995 38089 38090
refl 38051
law 38092
subst 38054 38050 37995 38091 38093
spec 30012 37867 30013
subst 38049 38051 37996 38094 38095
refl 38045
law 38097
subst 38048 38044 37996 38096 38098
spec 30057 37868 30058
subst 38043 38045 37997 38099 38100
refl 38039
law 38102
subst 38042 38038 37997 38101 38103
+ 37871 1
= 38105 32574
spec 25852 22057 25853
spec 38106 37869 38107
subst 37993 38039 37998 38104 38108
subst 37993 37998 37936 38037 38109
refl 37989
law 38111
subst 37992 37988 37936 38110 38112
+ 37872 1
+ 22168 38105
= 38114 38115
spec 25867 37860 25868
spec 38116 37869 38117
subst 37932 37989 37937 38113 38118
subst 37932 37937 37910 37987 38119
refl 37928
law 38121
subst 37931 37927 37910 38120 38122
+ 37873 1
+ 22163 38114
= 38124 38125
spec 25942 37861 25943
spec 38126 37869 38127
subst 37908 37928 37911 38123 38128
subst 37908 37911 37896 37926 38129
refl 37904
law 38131
subst 37907 37903 37896 38130 38132
+ 37874 1
+ 22160 38124
= 38134 38135
spec 25972 37862 25973
spec 38136 37869 38137
subst 37895 37904 37897 38133 38138
subst 37895 37897 37883 37902 38139
refl 37891
law 38141
subst 37894 37890 37883 38140 38142
+ 37875 1
+ 22158 38134
= 38144 38145
spec 26002 37863 26003
spec 38146 37869 38147
subst 37882 37891 37884 38143 38148
subst 37882 37884 37012 37889 38149
+ 37864 1057
+ 37875 22017
= 38152 38144
= 22017 1
* 198 19104
* 194 19114
= 38156 1
* 198 1216
* 198 19103
+ 38158 38159
* 194 19113
+ 27603 38161
= 38162 1
+ 22022 38159
+ 22039 38161
= 38165 22231
= 38161 1
* 198 1232
* 198 19102
+ 38168 38169
* 194 1562
* 194 19112
+ 38171 38172
= 38173 1
+ 22032 38169
+ 22162 38172
= 38176 22555
= 38172 1
* 198 1215
* 198 19101
+ 38179 38180
* 194 1221
* 194 19111
+ 38182 38183
= 38184 1
+ 22038 38180
+ 22165 38183
= 38187 22923
= 38183 1
* 198 1233
* 198 1231
+ 38190 38191
* 194 1212
* 194 19071
+ 38193 38194
= 38195 1
+ 22042 38191
+ 22167 38194
= 38198 23258
= 38194 1
* 198 1229
* 198 1230
+ 38201 38202
* 194 1213
* 194 19070
+ 38204 38205
= 38206 1
+ 22048 38202
+ 22170 38205
= 38209 23899
= 38205 1
* 94 246
* 214 245
= 38213 604
refl 38212
law 38215
subst 38214 246 1661 28014 38216
* 1611 214
spec 27983 214 27984
* 298 214
* 229 210
= 38221 1223
refl 38220
law 38223
subst 38222 298 1611 27989 38224
= 1 38221
spec 27996 214 27999
subst 38226 38220 38202 38227 38224
subst 38211 38220 38218 38225 38228
subst 38211 38218 38212 38219 38229
subst 38211 38212 22054 38217 38230
refl 38208
law 38232
subst 38210 38202 22054 38231 38233
+ 1 38205
= 38206 38235
= 38204 1
* 17 228
* 94 253
= 38239 874
refl 38238
law 38241
subst 38240 228 1652 27976 38242
* 1593 210
spec 28021 210 28022
* 285 210
* 284 213
= 38247 1242
refl 38246
law 38249
subst 38248 285 1593 28027 38250
= 1 38247
spec 28034 210 28035
subst 38252 38246 38201 38253 38250
subst 38237 38246 38244 38251 38254
subst 38237 38244 38238 38245 38255
subst 38237 38238 22048 38243 38256
refl 38203
law 38258
subst 38236 38201 22048 38257 38259
subst 38207 38208 37865 38234 38260
* 194 18868
+ 38204 695
= 38262 38263
spec 28051 1229 28052
spec 38264 1230 38265
subst 38200 38203 37865 38261 38266
refl 38197
law 38268
subst 38199 38191 37865 38267 38269
+ 1 38194
= 38195 38271
= 38193 1
* 5 236
* 17 235
= 38275 67
refl 38274
law 38277
subst 38276 236 1668 28145 38278
* 1562 213
spec 28072 213 28073
* 694 213
* 299 209
= 38283 1232
refl 38282
law 38285
subst 38284 694 1562 28078 38286
= 1 38283
spec 28085 213 28086
subst 38288 38282 38190 38289 38286
subst 38273 38282 38280 38287 38290
subst 38273 38280 38274 38281 38291
subst 38273 38274 22042 38279 38292
refl 38192
law 38294
subst 38272 38190 22042 38293 38295
subst 38196 38197 37866 38270 38296
* 194 18849
+ 38193 695
= 38298 38299
spec 28051 1233 28052
spec 38300 1231 38301
subst 38189 38192 37866 38297 38302
refl 38186
law 38304
subst 38188 38180 37866 38303 38305
+ 1 38183
= 38184 38307
= 38182 1
* 5 228
* 17 253
= 38311 67
refl 38310
law 38313
subst 38312 228 1652 27976 38314
* 1562 210
spec 28072 210 28073
* 694 210
* 299 213
= 38319 1242
refl 38318
law 38321
subst 38320 694 1562 28078 38322
= 1 38319
spec 28085 210 28086
subst 38324 38318 38179 38325 38322
subst 38309 38318 38316 38323 38326
subst 38309 38316 38310 38317 38327
subst 38309 38310 22038 38315 38328
refl 38181
law 38330
subst 38308 38179 22038 38329 38331
subst 38185 38186 37867 38306 38332
* 194 18449
+ 38182 695
= 38334 38335
spec 28051 1215 28052
spec 38336 19101 38337
subst 38178 38181 37867 38333 38338
refl 38175
law 38340
subst 38177 38169 37867 38339 38341
+ 1 38172
= 38173 38343
= 38171 1
* 1 252
* 5 22003
= 38347 56
refl 38346
law 38349
subst 38348 252 1678 28065 38350
* 1578 209
spec 28152 209 28153
* 687 209
* 686 198
= 38355 1578
refl 38354
law 38357
subst 38356 687 1578 28158 38358
= 1 38355
spec 28165 209 28166
subst 38360 38354 38168 38361 38358
subst 38345 38354 38352 38359 38362
subst 38345 38352 38346 38353 38363
subst 38345 38346 22032 38351 38364
refl 38170
law 38366
subst 38344 38168 22032 38365 38367
subst 38174 38175 37868 38342 38368
* 194 19149
+ 38171 695
= 38370 38371
spec 28051 1232 28052
spec 38372 19102 38373
subst 38167 38170 37868 38369 38374
refl 38164
law 38376
subst 38166 38159 37868 38375 38377
+ 1 38161
= 38162 38379
= 27603 1
* 1 246
= 27791 56
refl 38382
law 38384
subst 38383 246 1661 28014 38385
* 1578 214
spec 28152 214 28153
* 687 214
= 27799 1223
refl 38389
law 38391
subst 38390 687 1578 28158 38392
= 1 27799
spec 28165 214 28166
subst 38394 38389 38158 38395 38392
subst 38381 38389 38387 38393 38396
subst 38381 38387 38382 38388 38397
subst 38381 38382 22022 38386 38398
refl 38160
law 38400
subst 38380 38158 22022 38399 38401
subst 38163 38164 37869 38378 38402
* 194 18428
+ 27603 695
= 38404 38405
spec 28051 1216 28052
spec 38406 19103 38407
subst 38157 38160 37869 38403 38408
= 22017 695
refl 1057
law 38411
subst 38410 625 19104 19949 38412
subst 38154 38155 37869 38409 38413
refl 38151
law 38415
subst 38153 1057 37869 38414 38416
+ 1 22017
= 22018 38418
= 22016 1
* 194 19109
* 197 19119
= 38422 1
* 194 1223
* 194 19108
+ 38424 38425
* 197 1233
* 197 19118
+ 38427 38428
= 38429 1
+ 22027 38425
+ 22158 38428
= 38432 22333
= 38428 1
* 194 1242
* 194 19107
+ 38435 38436
* 197 1241
* 197 19117
+ 38438 38439
= 38440 1
+ 22031 38436
+ 22160 38439
= 38443 22464
= 38439 1
* 194 1224
* 194 19106
+ 38446 38447
* 197 1229
* 197 19116
+ 38449 38450
= 38451 1
+ 22035 38447
+ 22163 38450
= 38454 22665
= 38450 1
* 194 19105
+ 27931 38457
* 197 1593
* 197 19115
+ 38459 38460
= 38461 1
+ 22045 38457
+ 22168 38460
= 38464 23452
= 38460 1
* 194 1239
+ 38467 27963
* 197 1238
* 197 19093
+ 38469 38470
= 38471 1
+ 22047 27963
+ 22169 38470
= 38474 23672
= 38470 1
* 214 226
= 38477 604
refl 28012
law 38479
subst 38478 245 1660 27687 38480
* 1592 210
spec 27648 210 27654
* 233 213
= 38484 1242
refl 28025
law 38486
subst 38485 284 1592 27659 38487
= 1 38484
spec 27666 210 27672
subst 38489 28025 27963 38490 38487
subst 38476 28025 38482 38488 38491
subst 38476 38482 28012 38483 38492
subst 38476 28012 22057 38481 38493
refl 38473
law 38495
subst 38475 27963 22057 38494 38496
+ 1 38470
= 38471 38498
= 38469 1
* 17 229
* 94 249
= 38502 874
refl 38501
law 38504
subst 38503 229 1651 27641 38505
* 1610 214
spec 27694 214 27700
* 299 214
* 683 210
= 38510 1223
refl 38509
law 38512
subst 38511 299 1610 27705 38513
= 1 38510
spec 27712 214 27713
subst 38515 38509 38467 38516 38513
subst 38500 38509 38507 38514 38517
subst 38500 38507 38501 38508 38518
subst 38500 38501 22047 38506 38519
refl 38468
law 38521
subst 38499 38467 22047 38520 38522
subst 38472 38473 37860 38497 38523
* 197 19307
+ 38469 707
= 38525 38526
spec 27729 1239 27730
spec 38527 1238 38528
subst 38466 38468 37860 38524 38529
refl 38463
law 38531
subst 38465 38457 37860 38530 38532
+ 1 38460
= 38461 38534
= 38459 1
* 17 21230
= 38537 67
refl 28143
law 38539
subst 38538 235 1667 27830 38540
* 1577 209
spec 27750 209 27756
* 692 198
= 38544 1578
refl 28156
law 38546
subst 38545 686 1577 27761 38547
= 1 38544
spec 27768 209 27769
subst 38549 28156 27931 38550 38547
subst 38536 28156 38542 38548 38551
subst 38536 38542 28143 38543 38552
subst 38536 28143 22045 38541 38553
refl 38458
law 38555
subst 38535 27931 22045 38554 38556
subst 38462 38463 37861 38533 38557
* 197 19305
+ 38459 707
= 38559 38560
spec 27729 1241 27730
spec 38561 19105 38562
subst 38456 38458 37861 38558 38563
refl 38453
law 38565
subst 38455 38447 37861 38564 38566
+ 1 38450
= 38451 38568
= 38449 1
* 5 229
* 17 249
= 38572 67
refl 38571
law 38574
subst 38573 229 1651 27641 38575
* 1577 214
spec 27750 214 27756
* 686 214
* 692 210
= 38580 1223
refl 38579
law 38582
subst 38581 686 1577 27761 38583
= 1 38580
spec 27768 214 27769
subst 38585 38579 38446 38586 38583
subst 38570 38579 38577 38584 38587
subst 38570 38577 38571 38578 38588
subst 38570 38571 22035 38576 38589
refl 38448
law 38591
subst 38569 38446 22035 38590 38592
subst 38452 38453 37862 38567 38593
* 197 18447
+ 38449 707
= 38595 38596
spec 27729 1224 27730
spec 38597 19106 38598
subst 38445 38448 37862 38594 38599
refl 38442
law 38601
subst 38444 38436 37862 38600 38602
+ 1 38439
= 38440 38604
= 38438 1
* 1 253
* 5 242
= 38608 56
refl 38607
law 38610
subst 38609 253 1677 27743 38611
* 1561 213
spec 27837 213 27839
* 695 213
* 700 209
= 38616 1232
refl 38615
law 38618
subst 38617 695 1561 27844 38619
= 1 38616
spec 27851 213 27852
subst 38621 38615 38435 38622 38619
subst 38606 38615 38613 38620 38623
subst 38606 38613 38607 38614 38624
subst 38606 38607 22031 38612 38625
refl 38437
law 38627
subst 38605 38435 22031 38626 38628
subst 38441 38442 37863 38603 38629
* 197 19147
+ 38438 707
= 38631 38632
spec 27729 1242 27730
spec 38633 19107 38634
subst 38434 38437 37863 38630 38635
refl 38431
law 38637
subst 38433 38425 37863 38636 38638
+ 1 38428
= 38429 38640
= 38427 1
* 1 245
* 5 226
= 38644 56
refl 38643
law 38646
subst 38645 245 1660 27687 38647
* 1561 210
spec 27837 210 27839
* 695 210
* 700 213
= 38652 1242
refl 38651
law 38654
subst 38653 695 1561 27844 38655
= 1 38652
spec 27851 210 27852
subst 38657 38651 38424 38658 38655
subst 38642 38651 38649 38656 38659
subst 38642 38649 38643 38650 38660
subst 38642 38643 22027 38648 38661
refl 38426
law 38663
subst 38641 38424 22027 38662 38664
subst 38430 38431 37864 38639 38665
* 197 18445
+ 38427 707
= 38667 38668
spec 27729 1223 27730
spec 38669 19108 38670
subst 38423 38426 37864 38666 38671
= 22016 707
refl 1056
law 38674
subst 38673 616 19109 20398 38675
subst 38420 38421 37864 38672 38676
refl 1058
law 38678
subst 38419 1056 37864 38677 38679
subst 37859 38151 37870 38417 38680
subst 37859 37870 37012 38150 38681
refl 37856
law 38683
subst 37858 1058 37012 38682 38684
+ 1 22018
= 22019 38686
= 22015 1
+ 22050 22060
+ 22036 38689
+ 22028 38690
+ 22053 22059
+ 22041 38692
+ 22025 38693
+ 38691 38694
+ 22061 22176
+ 22164 38696
+ 22159 38697
+ 22171 22174
+ 22166 38699
+ 22157 38700
+ 38698 38701
= 38702 1
+ 22025 36999
+ 22028 38704
+ 22159 22284
+ 22157 22389
= 38706 38707
spec 22397 22025 22398
spec 38708 36999 38709
+ 38690 38694
+ 22028 38711
+ 38697 38701
+ 22159 38713
= 38714 22389
= 38713 1
+ 22025 36998
+ 22036 38717
spec 30677 36998 30678
+ 38689 38694
+ 22036 38720
+ 38696 38701
+ 22164 38722
= 38723 22789
= 38722 1
+ 22041 32519
+ 22025 38726
+ 22050 38727
+ 22166 32524
+ 22157 38729
+ 22061 38730
= 38731 1
+ 22050 38726
+ 22025 38733
+ 22061 38729
+ 22157 38735
= 38736 22284
spec 29370 32519 29371
refl 38734
law 38739
subst 38737 38733 36998 38738 38740
spec 29442 38726 29443
subst 38732 38734 38717 38741 38742
+ 22060 38694
+ 22050 38744
+ 22176 38701
+ 22061 38746
= 38747 24135
= 38746 1
+ 22060 38693
+ 22025 38750
+ 22176 38700
+ 22157 38752
= 38753 22284
= 38752 1
+ 22060 38692
+ 22041 38756
+ 22176 38699
+ 22166 38758
= 38759 23082
= 38758 1
+ 22060 22059
+ 22053 38762
+ 22176 22174
+ 22171 38764
= 38765 24396
spec 30335 22059 30336
refl 38763
law 38768
subst 38766 38762 22118 38767 38769
+ 22176 24396
+ 22171 25579
= 38771 38772
spec 25587 22053 25588
spec 38773 22059 38774
subst 38761 38763 32519 38770 38775
refl 38757
law 38777
subst 38760 38756 32519 38776 38778
spec 30352 38692 30353
subst 38755 38757 38726 38779 38780
refl 38751
law 38782
subst 38754 38750 38726 38781 38783
spec 30424 38693 30425
subst 38749 38751 38727 38784 38785
refl 38745
law 38787
subst 38748 38744 38727 38786 38788
+ 38696 1
= 38790 32673
spec 25822 22060 25823
spec 38791 38694 38792
subst 38725 38745 38728 38789 38793
subst 38725 38728 38717 38743 38794
refl 38721
law 38796
subst 38724 38720 38717 38795 38797
+ 38697 1
+ 22164 38790
= 38799 38800
spec 25927 38689 25928
spec 38801 38694 38802
subst 38716 38721 38718 38798 38803
subst 38716 38718 38704 38719 38804
refl 38712
law 38806
subst 38715 38711 38704 38805 38807
+ 38698 1
+ 22159 38799
= 38809 38810
spec 25987 38690 25988
spec 38811 38694 38812
subst 38703 38712 38705 38808 38813
subst 38703 38705 37001 38710 38814
+ 38691 1054
+ 38698 22014
= 38817 38809
= 22014 1
* 193 18412
* 513 18418
= 38821 1
* 193 1216
* 193 18411
+ 38823 38824
* 513 1215
* 513 18417
+ 38826 38827
= 38828 1
+ 22025 38824
+ 22157 38827
= 38831 22284
= 38827 1
* 193 1214
+ 28390 38834
* 513 1221
* 513 18390
+ 38836 38837
= 38838 1
+ 22041 38834
+ 22166 38837
= 38841 23082
= 38837 1
* 193 1212
* 193 1213
+ 38844 38845
* 513 1611
* 513 18389
+ 38847 38848
= 38849 1
+ 22053 38845
+ 22171 38848
= 38852 24396
= 38848 1
* 94 243
* 214 1184
= 38856 604
refl 38855
law 38858
subst 38857 243 1657 28679 38859
* 1558 213
spec 28646 213 28647
* 691 213
* 1167 209
= 38864 1232
refl 38863
law 38866
subst 38865 691 1558 28652 38867
= 1 38864
spec 28659 213 28665
subst 38869 38863 38845 38870 38867
subst 38854 38863 38861 38868 38871
subst 38854 38861 38855 38862 38872
subst 38854 38855 22059 38860 38873
refl 38851
law 38875
subst 38853 38845 22059 38874 38876
+ 1 38848
= 38849 38878
= 38847 1
* 17 225
* 94 2098
= 38882 874
refl 38881
law 38884
subst 38883 225 1648 28639 38885
* 1574 209
spec 28686 209 28687
* 684 209
* 541 198
= 38890 1578
refl 38889
law 38892
subst 38891 684 1574 28691 38893
= 1 38890
spec 28698 209 28699
subst 38895 38889 38844 38896 38893
subst 38880 38889 38887 38894 38897
subst 38880 38887 38881 38888 38898
subst 38880 38881 22053 38886 38899
refl 38846
law 38901
subst 38879 38844 22053 38900 38902
subst 38850 38851 38692 38877 38903
* 513 18496
+ 38847 524
= 38905 38906
spec 28715 1212 28716
spec 38907 1213 38908
subst 38843 38846 38692 38904 38909
refl 38840
law 38911
subst 38842 38834 38692 38910 38912
+ 1 38837
= 38838 38914
= 38836 1
* 17 1176
= 38917 67
refl 28552
law 38919
subst 38918 232 1670 28775 38920
* 1595 210
spec 28736 210 28737
* 533 213
= 38924 1242
refl 28565
law 38926
subst 38925 706 1595 28742 38927
= 1 38924
spec 28749 210 28750
subst 38929 28565 28390 38930 38927
subst 38916 28565 38922 38928 38931
subst 38916 38922 28552 38923 38932
subst 38916 28552 22041 38921 38933
refl 38835
law 38935
subst 38915 28390 22041 38934 38936
subst 38839 38840 38693 38913 38937
* 513 18449
+ 38836 524
= 38939 38940
spec 28715 1215 28716
spec 38941 1214 38942
subst 38833 38835 38693 38938 38943
refl 38830
law 38945
subst 38832 38824 38693 38944 38946
+ 1 38827
= 38828 38948
= 38826 1
* 1 250
* 5 1158
= 38952 56
refl 38951
law 38954
subst 38953 250 1680 28729 38955
* 1613 214
spec 28782 214 28783
* 701 214
* 514 210
= 38960 1223
refl 38959
law 38962
subst 38961 701 1613 28788 38963
= 1 38960
spec 28443 214 28793
subst 38965 38959 38823 38966 38963
subst 38950 38959 38957 38964 38967
subst 38950 38957 38951 38958 38968
subst 38950 38951 22025 38956 38969
refl 38825
law 38971
subst 38949 38823 22025 38970 38972
subst 38829 38830 38694 38947 38973
* 513 18428
+ 38826 524
= 38975 38976
spec 28715 1216 28716
spec 38977 18411 38978
subst 38822 38825 38694 38974 38979
= 22014 524
refl 1054
law 38982
subst 38981 606 18412 18833 38983
subst 38819 38820 38694 38980 38984
refl 38816
law 38986
subst 38818 1054 38694 38985 38987
+ 1 22014
= 22015 38989
= 22013 1
* 197 18415
* 193 18421
= 38993 1
* 197 1223
* 197 18414
+ 38995 38996
* 193 1233
* 193 18420
+ 38998 38999
= 39000 1
+ 22028 38996
+ 22159 38999
= 39003 22389
= 38999 1
* 197 1224
* 197 18413
+ 39006 39007
* 193 1229
* 193 18419
+ 39009 39010
= 39011 1
+ 22036 39007
+ 22164 39010
= 39014 22789
= 39010 1
* 197 1220
+ 27606 39017
* 193 1661
+ 28624 39019
= 39020 1
+ 22050 39017
+ 22061 39019
= 39023 24135
= 39019 1
* 94 242
* 214 21998
= 39027 604
refl 39026
law 39029
subst 39028 242 1658 28460 39030
* 1575 209
spec 28428 209 28429
* 683 209
* 250 198
= 39035 1578
refl 39034
law 39037
subst 39036 683 1575 28433 39038
= 1 39035
spec 28440 209 28446
subst 39040 39034 39017 39041 39038
subst 39025 39034 39032 39039 39042
subst 39025 39032 39026 39033 39043
subst 39025 39026 22060 39031 39044
refl 39022
law 39046
subst 39024 39017 22060 39045 39047
+ 1 39019
= 39020 39049
= 28624 1
= 28634 874
refl 27792
law 39053
subst 39052 226 1649 28421 39054
* 1559 213
spec 28467 213 28468
= 28649 1232
refl 27800
law 39059
subst 39058 692 1559 28472 39060
= 1 28649
spec 28479 213 28480
subst 39062 27800 27606 39063 39060
subst 39051 27800 39056 39061 39064
subst 39051 39056 27792 39057 39065
subst 39051 27792 22050 39055 39066
refl 39018
law 39068
subst 39050 27606 22050 39067 39069
subst 39021 39022 38689 39048 39070
* 193 18453
+ 28624 701
= 39072 39073
spec 28496 1221 28497
spec 39074 1220 39075
subst 39016 39018 38689 39071 39076
refl 39013
law 39078
subst 39015 39007 38689 39077 39079
+ 1 39010
= 39011 39081
= 39009 1
* 5 233
* 17 232
= 39085 67
refl 39084
law 39087
subst 39086 233 1671 28554 39088
* 1614 214
spec 28516 214 28517
* 700 214
* 684 210
= 39093 1223
refl 39092
law 39095
subst 39094 700 1614 28521 39096
= 1 39093
spec 28528 214 28529
subst 39098 39092 39006 39099 39096
subst 39083 39092 39090 39097 39100
subst 39083 39090 39084 39091 39101
subst 39083 39084 22036 39089 39102
refl 39008
law 39104
subst 39082 39006 22036 39103 39105
subst 39012 39013 38690 39080 39106
* 193 18447
+ 39009 701
= 39108 39109
spec 28496 1224 28497
spec 39110 18413 39111
subst 39005 39008 38690 39107 39112
refl 39002
law 39114
subst 39004 38996 38690 39113 39115
+ 1 38999
= 39000 39117
= 38998 1
* 1 249
* 5 243
= 39121 56
refl 39120
law 39123
subst 39122 249 1681 28509 39124
* 1596 210
spec 28561 210 28562
* 707 210
* 706 213
= 39129 1242
refl 39128
law 39131
subst 39130 707 1596 28567 39132
= 1 39129
spec 27669 210 28572
subst 39134 39128 38995 39135 39132
subst 39119 39128 39126 39133 39136
subst 39119 39126 39120 39127 39137
subst 39119 39120 22028 39125 39138
refl 38997
law 39140
subst 39118 38995 22028 39139 39141
subst 39001 39002 38691 39116 39142
* 193 18445
+ 38998 701
= 39144 39145
spec 28496 1223 28497
spec 39146 18414 39147
subst 38994 38997 38691 39143 39148
= 22013 701
refl 1053
law 39151
subst 39150 601 18415 19058 39152
subst 38991 38992 38691 39149 39153
refl 1055
law 39155
subst 38990 1053 38691 39154 39156
subst 38688 38816 38695 38988 39157
subst 38688 38695 37001 38815 39158
refl 1059
law 39160
subst 38687 1055 37001 39159 39161
subst 36997 37856 37013 38685 39162
subst 36997 37013 22136 37855 39163
refl 36994
law 39165
subst 36996 1059 22136 39164 39166
+ 1 22019
= 22020 39168
= 22012 1
+ 22043 22044
+ 22040 39171
+ 22039 39172
+ 22037 39173
+ 22034 39174
+ 22033 39175
+ 22030 39176
+ 22029 39177
+ 22026 39178
+ 22024 39179
+ 22023 39180
+ 22143 39181
+ 22052 22199
+ 22051 39183
+ 22050 39184
+ 22198 39185
+ 22049 39186
+ 22197 39187
+ 22045 39188
+ 22196 39189
+ 22043 39190
+ 22041 39191
+ 22040 39192
+ 22212 39193
= 39194 1
+ 22044 22142
+ 22043 39196
+ 22040 39197
+ 22039 39198
+ 22037 39199
+ 22034 39200
+ 22033 39201
+ 22030 39202
+ 22029 39203
+ 22026 39204
+ 22024 39205
+ 22023 39206
+ 22046 39207
+ 22199 22211
+ 22052 39209
+ 22051 39210
+ 22050 39211
+ 22198 39212
+ 22049 39213
+ 22197 39214
+ 22045 39215
+ 22196 39216
+ 22043 39217
+ 22041 39218
+ 22040 39219
+ 22057 39220
= 39221 1
+ 22046 39206
+ 22023 39223
+ 22057 39219
+ 22040 39225
= 39226 22280
= 39225 1
+ 22046 39205
+ 22024 39229
+ 22057 39218
+ 22041 39231
= 39232 22282
= 39231 1
+ 22046 39204
+ 22026 39235
+ 22057 39217
+ 22043 39237
= 39238 22331
= 39237 1
+ 22046 39203
+ 22029 39241
+ 22057 39216
+ 22196 39243
= 39244 22460
= 39243 1
+ 22046 39202
+ 22030 39247
+ 22057 39215
+ 22045 39249
= 39250 22462
= 39249 1
+ 22046 39201
+ 22033 39253
+ 22057 39214
+ 22197 39255
= 39256 22661
= 39255 1
+ 22046 39200
+ 22034 39259
+ 22057 39213
+ 22049 39261
= 39262 22663
= 39261 1
+ 22046 39199
+ 22037 39265
+ 22057 39212
+ 22198 39267
= 39268 22921
= 39267 1
+ 22046 39198
+ 22039 39271
+ 22057 39211
+ 22050 39273
= 39274 23078
= 39273 1
+ 22046 39197
+ 22040 39277
+ 22057 39210
+ 22051 39279
= 39280 23080
= 39279 1
+ 22046 39196
+ 22043 39283
+ 22057 39209
+ 22052 39285
= 39286 23448
+ 22057 23450
+ 22199 23670
= 39288 39289
spec 27377 22044 27378
spec 39290 22142 39291
refl 39284
law 39293
subst 39287 39283 22144 39292 39294
spec 27373 39196 27379
subst 39282 39284 22145 39295 39296
refl 39278
law 39298
subst 39281 39277 22145 39297 39299
+ 22057 23080
+ 22051 23670
= 39301 39302
spec 27377 22040 27378
spec 39303 39197 39304
subst 39276 39278 22146 39300 39305
refl 39272
law 39307
subst 39275 39271 22146 39306 39308
spec 27386 39198 27387
subst 39270 39272 22147 39309 39310
refl 39266
law 39312
subst 39269 39265 22147 39311 39313
+ 22057 22921
+ 22198 23670
= 39315 39316
spec 27377 22037 27378
spec 39317 39199 39318
subst 39264 39266 22148 39314 39319
refl 39260
law 39321
subst 39263 39259 22148 39320 39322
+ 22057 22663
+ 22049 23670
= 39324 39325
spec 27377 22034 27378
spec 39326 39200 39327
subst 39258 39260 22149 39323 39328
refl 39254
law 39330
subst 39257 39253 22149 39329 39331
spec 27395 39201 27396
subst 39252 39254 22150 39332 39333
refl 39248
law 39335
subst 39251 39247 22150 39334 39336
+ 22057 22462
+ 22045 23670
= 39338 39339
spec 27377 22030 27378
spec 39340 39202 39341
subst 39246 39248 22151 39337 39342
refl 39242
law 39344
subst 39245 39241 22151 39343 39345
+ 22057 22460
+ 22196 23670
= 39347 39348
spec 27377 22029 27378
spec 39349 39203 39350
subst 39240 39242 22152 39346 39351
refl 39236
law 39353
subst 39239 39235 22152 39352 39354
+ 22057 22331
+ 22043 23670
= 39356 39357
spec 27377 22026 27378
spec 39358 39204 39359
subst 39234 39236 22153 39355 39360
refl 39230
law 39362
subst 39233 39229 22153 39361 39363
+ 22057 22282
+ 22041 23670
= 39365 39366
spec 27377 22024 27378
spec 39367 39205 39368
subst 39228 39230 22154 39364 39369
refl 39224
law 39371
subst 39227 39223 22154 39370 39372
spec 27404 39206 27405
subst 39222 39224 22155 39373 39374
+ 22142 39181
+ 22046 39376
+ 22211 39193
+ 22057 39378
= 39379 23670
= 39378 1
+ 22044 22141
+ 22043 39382
+ 22040 39383
+ 22039 39384
+ 22037 39385
+ 22034 39386
+ 22033 39387
+ 22030 39388
+ 22029 39389
+ 22026 39390
+ 22024 39391
+ 22023 39392
+ 22049 39393
+ 22199 22210
+ 22052 39395
+ 22051 39396
+ 22050 39397
+ 22198 39398
+ 22049 39399
+ 22197 39400
+ 22045 39401
+ 22196 39402
+ 22043 39403
+ 22041 39404
+ 22040 39405
+ 22058 39406
= 39407 1
+ 22049 39392
+ 22023 39409
+ 22058 39405
+ 22040 39411
= 39412 22280
= 39411 1
+ 22049 39391
+ 22024 39415
+ 22058 39404
+ 22041 39417
= 39418 22282
= 39417 1
+ 22049 39390
+ 22026 39421
+ 22058 39403
+ 22043 39423
= 39424 22331
= 39423 1
+ 22049 39389
+ 22029 39427
+ 22058 39402
+ 22196 39429
= 39430 22460
= 39429 1
+ 22049 39388
+ 22030 39433
+ 22058 39401
+ 22045 39435
= 39436 22462
= 39435 1
+ 22049 39387
+ 22033 39439
+ 22058 39400
+ 22197 39441
= 39442 22661
= 39441 1
+ 22049 39386
+ 22034 39445
+ 22058 39399
+ 22049 39447
= 39448 22663
= 39447 1
+ 22049 39385
+ 22037 39451
+ 22058 39398
+ 22198 39453
= 39454 22921
= 39453 1
+ 22049 39384
+ 22039 39457
+ 22058 39397
+ 22050 39459
= 39460 23078
= 39459 1
+ 22049 39383
+ 22040 39463
+ 22058 39396
+ 22051 39465
= 39466 23080
= 39465 1
+ 22049 39382
+ 22043 39469
+ 22058 39395
+ 22052 39471
= 39472 23448
+ 22058 23450
+ 22199 24133
= 39474 39475
spec 34970 22044 34971
spec 39476 22141 39477
refl 39470
law 39479
subst 39473 39469 39196 39478 39480
+ 22058 23448
+ 22052 24133
= 39482 39483
spec 34970 22043 34971
spec 39484 39382 39485
subst 39468 39470 39197 39481 39486
refl 39464
law 39488
subst 39467 39463 39197 39487 39489
+ 22058 23080
+ 22051 24133
= 39491 39492
spec 34970 22040 34971
spec 39493 39383 39494
subst 39462 39464 39198 39490 39495
refl 39458
law 39497
subst 39461 39457 39198 39496 39498
+ 22058 23078
+ 22050 24133
= 39500 39501
spec 34970 22039 34971
spec 39502 39384 39503
subst 39456 39458 39199 39499 39504
refl 39452
law 39506
subst 39455 39451 39199 39505 39507
+ 22058 22921
+ 22198 24133
= 39509 39510
spec 34970 22037 34971
spec 39511 39385 39512
subst 39450 39452 39200 39508 39513
refl 39446
law 39515
subst 39449 39445 39200 39514 39516
+ 22058 22663
+ 22049 24133
= 39518 39519
spec 34970 22034 34971
spec 39520 39386 39521
subst 39444 39446 39201 39517 39522
refl 39440
law 39524
subst 39443 39439 39201 39523 39525
+ 22058 22661
+ 22197 24133
= 39527 39528
spec 34970 22033 34971
spec 39529 39387 39530
subst 39438 39440 39202 39526 39531
refl 39434
law 39533
subst 39437 39433 39202 39532 39534
+ 22058 22462
+ 22045 24133
= 39536 39537
spec 34970 22030 34971
spec 39538 39388 39539
subst 39432 39434 39203 39535 39540
refl 39428
law 39542
subst 39431 39427 39203 39541 39543
+ 22058 22460
+ 22196 24133
= 39545 39546
spec 34970 22029 34971
spec 39547 39389 39548
subst 39426 39428 39204 39544 39549
refl 39422
law 39551
subst 39425 39421 39204 39550 39552
+ 22058 22331
+ 22043 24133
= 39554 39555
spec 34970 22026 34971
spec 39556 39390 39557
subst 39420 39422 39205 39553 39558
refl 39416
law 39560
subst 39419 39415 39205 39559 39561
+ 22058 22282
+ 22041 24133
= 39563 39564
spec 34970 22024 34971
spec 39565 39391 39566
subst 39414 39416 39206 39562 39567
refl 39410
law 39569
subst 39413 39409 39206 39568 39570
+ 22058 22280
+ 22040 24133
= 39572 39573
spec 34970 22023 34971
spec 39574 39392 39575
subst 39408 39410 39207 39571 39576
+ 22141 39181
+ 22049 39578
+ 22210 39193
+ 22058 39580
= 39581 24133
= 39580 1
+ 22044 22140
+ 22043 39584
+ 22040 39585
+ 22039 39586
+ 22037 39587
+ 22034 39588
+ 22033 39589
+ 22030 39590
+ 22029 39591
+ 22026 39592
+ 22024 39593
+ 22023 39594
+ 22051 39595
+ 22199 22209
+ 22052 39597
+ 22051 39598
+ 22050 39599
+ 22198 39600
+ 22049 39601
+ 22197 39602
+ 22045 39603
+ 22196 39604
+ 22043 39605
+ 22041 39606
+ 22040 39607
+ 22200 39608
= 39609 1
+ 22051 39594
+ 22023 39611
+ 22200 39607
+ 22040 39613
= 39614 22280
= 39613 1
+ 22051 39593
+ 22024 39617
+ 22200 39606
+ 22041 39619
= 39620 22282
= 39619 1
+ 22051 39592
+ 22026 39623
+ 22200 39605
+ 22043 39625
= 39626 22331
= 39625 1
+ 22051 39591
+ 22029 39629
+ 22200 39604
+ 22196 39631
= 39632 22460
= 39631 1
+ 22051 39590
+ 22030 39635
+ 22200 39603
+ 22045 39637
= 39638 22462
= 39637 1
+ 22051 39589
+ 22033 39641
+ 22200 39602
+ 22197 39643
= 39644 22661
= 39643 1
+ 22051 39588
+ 22034 39647
+ 22200 39601
+ 22049 39649
= 39650 22663
= 39649 1
+ 22051 39587
+ 22037 39653
+ 22200 39600
+ 22198 39655
= 39656 22921
= 39655 1
+ 22051 39586
+ 22039 39659
+ 22200 39599
+ 22050 39661
= 39662 23078
= 39661 1
+ 22051 39585
+ 22040 39665
+ 22200 39598
+ 22051 39667
= 39668 23080
= 39667 1
+ 22051 39584
+ 22043 39671
+ 22200 39597
+ 22052 39673
= 39674 23448
spec 26433 22140 26434
refl 39672
law 39677
subst 39675 39671 39382 39676 39678
spec 26442 39584 26443
subst 39670 39672 39383 39679 39680
refl 39666
law 39682
subst 39669 39665 39383 39681 39683
spec 28287 39585 28288
subst 39664 39666 39384 39684 39685
refl 39660
law 39687
subst 39663 39659 39384 39686 39688
spec 26451 39586 26452
subst 39658 39660 39385 39689 39690
refl 39654
law 39692
subst 39657 39653 39385 39691 39693
+ 22200 22921
+ 22198 24392
= 39695 39696
spec 26415 22037 26416
spec 39697 39587 39698
subst 39652 39654 39386 39694 39699
refl 39648
law 39701
subst 39651 39647 39386 39700 39702
spec 26460 39588 26461
subst 39646 39648 39387 39703 39704
refl 39642
law 39706
subst 39645 39641 39387 39705 39707
spec 26469 39589 26470
subst 39640 39642 39388 39708 39709
refl 39636
law 39711
subst 39639 39635 39388 39710 39712
spec 26478 39590 26479
subst 39634 39636 39389 39713 39714
refl 39630
law 39716
subst 39633 39629 39389 39715 39717
+ 22200 22460
+ 22196 24392
= 39719 39720
spec 26415 22029 26416
spec 39721 39591 39722
subst 39628 39630 39390 39718 39723
refl 39624
law 39725
subst 39627 39623 39390 39724 39726
spec 26487 39592 26488
subst 39622 39624 39391 39727 39728
refl 39618
law 39730
subst 39621 39617 39391 39729 39731
spec 28295 39593 28296
subst 39616 39618 39392 39732 39733
refl 39612
law 39735
subst 39615 39611 39392 39734 39736
spec 26496 39594 26497
subst 39610 39612 39393 39737 39738
+ 22140 39181
+ 22051 39740
+ 22209 39193
+ 22200 39742
= 39743 24392
= 39742 1
+ 22044 22139
+ 22043 39746
+ 22040 39747
+ 22039 39748
+ 22037 39749
+ 22034 39750
+ 22033 39751
+ 22030 39752
+ 22029 39753
+ 22026 39754
+ 22024 39755
+ 22023 39756
+ 22052 39757
+ 22199 22208
+ 22052 39759
+ 22051 39760
+ 22050 39761
+ 22198 39762
+ 22049 39763
+ 22197 39764
+ 22045 39765
+ 22196 39766
+ 22043 39767
+ 22041 39768
+ 22040 39769
+ 22201 39770
= 39771 1
+ 22052 39756
+ 22023 39773
+ 22201 39769
+ 22040 39775
= 39776 22280
= 39775 1
+ 22052 39755
+ 22024 39779
+ 22201 39768
+ 22041 39781
= 39782 22282
= 39781 1
+ 22052 39754
+ 22026 39785
+ 22201 39767
+ 22043 39787
= 39788 22331
= 39787 1
+ 22052 39753
+ 22029 39791
+ 22201 39766
+ 22196 39793
= 39794 22460
= 39793 1
+ 22052 39752
+ 22030 39797
+ 22201 39765
+ 22045 39799
= 39800 22462
= 39799 1
+ 22052 39751
+ 22033 39803
+ 22201 39764
+ 22197 39805
= 39806 22661
= 39805 1
+ 22052 39750
+ 22034 39809
+ 22201 39763
+ 22049 39811
= 39812 22663
= 39811 1
+ 22052 39749
+ 22037 39815
+ 22201 39762
+ 22198 39817
= 39818 22921
= 39817 1
+ 22052 39748
+ 22039 39821
+ 22201 39761
+ 22050 39823
= 39824 23078
= 39823 1
+ 22052 39747
+ 22040 39827
+ 22201 39760
+ 22051 39829
= 39830 23080
= 39829 1
+ 22052 39746
+ 22043 39833
+ 22201 39759
+ 22052 39835
= 39836 23448
spec 26608 22139 26609
refl 39834
law 39839
subst 39837 39833 39584 39838 39840
spec 26617 39746 26618
subst 39832 39834 39585 39841 39842
refl 39828
law 39844
subst 39831 39827 39585 39843 39845
+ 22201 23080
+ 22051 24394
= 39847 39848
spec 26590 22040 26591
spec 39849 39747 39850
subst 39826 39828 39586 39846 39851
refl 39822
law 39853
subst 39825 39821 39586 39852 39854
spec 26626 39748 26627
subst 39820 39822 39587 39855 39856
refl 39816
law 39858
subst 39819 39815 39587 39857 39859
+ 22201 22921
+ 22198 24394
= 39861 39862
spec 26590 22037 26591
spec 39863 39749 39864
subst 39814 39816 39588 39860 39865
refl 39810
law 39867
subst 39813 39809 39588 39866 39868
spec 26635 39750 26636
subst 39808 39810 39589 39869 39870
refl 39804
law 39872
subst 39807 39803 39589 39871 39873
spec 26644 39751 26645
subst 39802 39804 39590 39874 39875
refl 39798
law 39877
subst 39801 39797 39590 39876 39878
spec 26653 39752 26654
subst 39796 39798 39591 39879 39880
refl 39792
law 39882
subst 39795 39791 39591 39881 39883
+ 22201 22460
+ 22196 24394
= 39885 39886
spec 26590 22029 26591
spec 39887 39753 39888
subst 39790 39792 39592 39884 39889
refl 39786
law 39891
subst 39789 39785 39592 39890 39892
spec 26662 39754 26663
subst 39784 39786 39593 39893 39894
refl 39780
law 39896
subst 39783 39779 39593 39895 39897
+ 22201 22282
+ 22041 24394
= 39899 39900
spec 26590 22024 26591
spec 39901 39755 39902
subst 39778 39780 39594 39898 39903
refl 39774
law 39905
subst 39777 39773 39594 39904 39906
spec 26671 39756 26672
subst 39772 39774 39595 39907 39908
+ 22139 39181
+ 22052 39910
+ 22208 39193
+ 22201 39912
= 39913 24394
= 39912 1
+ 22044 22138
+ 22043 39916
+ 22040 39917
+ 22039 39918
+ 22037 39919
+ 22034 39920
+ 22033 39921
+ 22030 39922
+ 22029 39923
+ 22026 39924
+ 22024 39925
+ 22023 39926
+ 22055 39927
+ 22199 22207
+ 22052 39929
+ 22051 39930
+ 22050 39931
+ 22198 39932
+ 22049 39933
+ 22197 39934
+ 22045 39935
+ 22196 39936
+ 22043 39937
+ 22041 39938
+ 22040 39939
+ 22202 39940
= 39941 1
+ 22055 39926
+ 22023 39943
+ 22202 39939
+ 22040 39945
= 39946 22280
= 39945 1
+ 22055 39925
+ 22024 39949
+ 22202 39938
+ 22041 39951
= 39952 22282
= 39951 1
+ 22055 39924
+ 22026 39955
+ 22202 39937
+ 22043 39957
= 39958 22331
= 39957 1
+ 22055 39923
+ 22029 39961
+ 22202 39936
+ 22196 39963
= 39964 22460
= 39963 1
+ 22055 39922
+ 22030 39967
+ 22202 39935
+ 22045 39969
= 39970 22462
= 39969 1
+ 22055 39921
+ 22033 39973
+ 22202 39934
+ 22197 39975
= 39976 22661
= 39975 1
+ 22055 39920
+ 22034 39979
+ 22202 39933
+ 22049 39981
= 39982 22663
= 39981 1
+ 22055 39919
+ 22037 39985
+ 22202 39932
+ 22198 39987
= 39988 22921
= 39987 1
+ 22055 39918
+ 22039 39991
+ 22202 39931
+ 22050 39993
= 39994 23078
= 39993 1
+ 22055 39917
+ 22040 39997
+ 22202 39930
+ 22051 39999
= 40000 23080
= 39999 1
+ 22055 39916
+ 22043 40003
+ 22202 39929
+ 22052 40005
= 40006 23448
+ 22202 23450
+ 22199 24966
= 40008 40009
spec 35743 22044 35744
spec 40010 22138 40011
refl 40004
law 40013
subst 40007 40003 39746 40012 40014
+ 22202 23448
+ 22052 24966
= 40016 40017
spec 35743 22043 35744
spec 40018 39916 40019
subst 40002 40004 39747 40015 40020
refl 39998
law 40022
subst 40001 39997 39747 40021 40023
+ 22202 23080
+ 22051 24966
= 40025 40026
spec 35743 22040 35744
spec 40027 39917 40028
subst 39996 39998 39748 40024 40029
refl 39992
law 40031
subst 39995 39991 39748 40030 40032
+ 22202 23078
+ 22050 24966
= 40034 40035
spec 35743 22039 35744
spec 40036 39918 40037
subst 39990 39992 39749 40033 40038
refl 39986
law 40040
subst 39989 39985 39749 40039 40041
+ 22202 22921
+ 22198 24966
= 40043 40044
spec 35743 22037 35744
spec 40045 39919 40046
subst 39984 39986 39750 40042 40047
refl 39980
law 40049
subst 39983 39979 39750 40048 40050
+ 22202 22663
+ 22049 24966
= 40052 40053
spec 35743 22034 35744
spec 40054 39920 40055
subst 39978 39980 39751 40051 40056
refl 39974
law 40058
subst 39977 39973 39751 40057 40059
+ 22202 22661
+ 22197 24966
= 40061 40062
spec 35743 22033 35744
spec 40063 39921 40064
subst 39972 39974 39752 40060 40065
refl 39968
law 40067
subst 39971 39967 39752 40066 40068
+ 22202 22462
+ 22045 24966
= 40070 40071
spec 35743 22030 35744
spec 40072 39922 40073
subst 39966 39968 39753 40069 40074
refl 39962
law 40076
subst 39965 39961 39753 40075 40077
+ 22202 22460
+ 22196 24966
= 40079 40080
spec 35743 22029 35744
spec 40081 39923 40082
subst 39960 39962 39754 40078 40083
refl 39956
law 40085
subst 39959 39955 39754 40084 40086
+ 22202 22331
+ 22043 24966
= 40088 40089
spec 35743 22026 35744
spec 40090 39924 40091
subst 39954 39956 39755 40087 40092
refl 39950
law 40094
subst 39953 39949 39755 40093 40095
+ 22202 22282
+ 22041 24966
= 40097 40098
spec 35743 22024 35744
spec 40099 39925 40100
subst 39948 39950 39756 40096 40101
refl 39944
law 40103
subst 39947 39943 39756 40102 40104
+ 22202 22280
+ 22040 24966
= 40106 40107
spec 35743 22023 35744
spec 40108 39926 40109
subst 39942 39944 39757 40105 40110
+ 22138 39181
+ 22055 40112
+ 22207 39193
+ 22202 40114
= 40115 24966
= 40114 1
+ 22044 22137
+ 22043 40118
+ 22040 40119
+ 22039 40120
+ 22037 40121
+ 22034 40122
+ 22033 40123
+ 22030 40124
+ 22029 40125
+ 22026 40126
+ 22024 40127
+ 22023 40128
+ 22056 40129
+ 22199 22206
+ 22052 40131
+ 22051 40132
+ 22050 40133
+ 22198 40134
+ 22049 40135
+ 22197 40136
+ 22045 40137
+ 22196 40138
+ 22043 40139
+ 22041 40140
+ 22040 40141
+ 22203 40142
= 40143 1
+ 22056 40128
+ 22023 40145
+ 22203 40141
+ 22040 40147
= 40148 22280
= 40147 1
+ 22056 40127
+ 22024 40151
+ 22203 40140
+ 22041 40153
= 40154 22282
= 40153 1
+ 22056 40126
+ 22026 40157
+ 22203 40139
+ 22043 40159
= 40160 22331
= 40159 1
+ 22056 40125
+ 22029 40163
+ 22203 40138
+ 22196 40165
= 40166 22460
= 40165 1
+ 22056 40124
+ 22030 40169
+ 22203 40137
+ 22045 40171
= 40172 22462
= 40171 1
+ 22056 40123
+ 22033 40175
+ 22203 40136
+ 22197 40177
= 40178 22661
= 40177 1
+ 22056 40122
+ 22034 40181
+ 22203 40135
+ 22049 40183
= 40184 22663
= 40183 1
+ 22056 40121
+ 22037 40187
+ 22203 40134
+ 22198 40189
= 40190 22921
= 40189 1
+ 22056 40120
+ 22039 40193
+ 22203 40133
+ 22050 40195
= 40196 23078
= 40195 1
+ 22056 40119
+ 22040 40199
+ 22203 40132
+ 22051 40201
= 40202 23080
= 40201 1
+ 22056 40118
+ 22043 40205
+ 22203 40131
+ 22052 40207
= 40208 23448
+ 22203 23450
+ 22199 24968
= 40210 40211
spec 27458 22044 27459
spec 40212 22137 40213
refl 40206
law 40215
subst 40209 40205 39916 40214 40216
spec 27468 40118 27469
subst 40204 40206 39917 40217 40218
refl 40200
law 40220
subst 40203 40199 39917 40219 40221
+ 22203 23080
+ 22051 24968
= 40223 40224
spec 27458 22040 27459
spec 40225 40119 40226
subst 40198 40200 39918 40222 40227
refl 40194
law 40229
subst 40197 40193 39918 40228 40230
spec 27477 40120 27478
subst 40192 40194 39919 40231 40232
refl 40188
law 40234
subst 40191 40187 39919 40233 40235
+ 22203 22921
+ 22198 24968
= 40237 40238
spec 27458 22037 27459
spec 40239 40121 40240
subst 40186 40188 39920 40236 40241
refl 40182
law 40243
subst 40185 40181 39920 40242 40244
+ 22203 22663
+ 22049 24968
= 40246 40247
spec 27458 22034 27459
spec 40248 40122 40249
subst 40180 40182 39921 40245 40250
refl 40176
law 40252
subst 40179 40175 39921 40251 40253
spec 27486 40123 27487
subst 40174 40176 39922 40254 40255
refl 40170
law 40257
subst 40173 40169 39922 40256 40258
+ 22203 22462
+ 22045 24968
= 40260 40261
spec 27458 22030 27459
spec 40262 40124 40263
subst 40168 40170 39923 40259 40264
refl 40164
law 40266
subst 40167 40163 39923 40265 40267
+ 22203 22460
+ 22196 24968
= 40269 40270
spec 27458 22029 27459
spec 40271 40125 40272
subst 40162 40164 39924 40268 40273
refl 40158
law 40275
subst 40161 40157 39924 40274 40276
+ 22203 22331
+ 22043 24968
= 40278 40279
spec 27458 22026 27459
spec 40280 40126 40281
subst 40156 40158 39925 40277 40282
refl 40152
law 40284
subst 40155 40151 39925 40283 40285
+ 22203 22282
+ 22041 24968
= 40287 40288
spec 27458 22024 27459
spec 40289 40127 40290
subst 40150 40152 39926 40286 40291
refl 40146
law 40293
subst 40149 40145 39926 40292 40294
spec 27495 40128 27496
subst 40144 40146 39927 40295 40296
+ 22137 39181
+ 22056 40298
+ 22206 39193
+ 22203 40300
= 40301 24968
= 40300 1
+ 22044 22061
+ 22043 40304
+ 22040 40305
+ 22039 40306
+ 22037 40307
+ 22034 40308
+ 22033 40309
+ 22030 40310
+ 22029 40311
+ 22026 40312
+ 22024 40313
+ 22023 40314
+ 22058 40315
+ 22199 22205
+ 22052 40317
+ 22051 40318
+ 22050 40319
+ 22198 40320
+ 22049 40321
+ 22197 40322
+ 22045 40323
+ 22196 40324
+ 22043 40325
+ 22041 40326
+ 22040 40327
+ 22204 40328
= 40329 1
+ 22058 40314
+ 22023 40331
+ 22204 40327
+ 22040 40333
= 40334 22280
= 40333 1
+ 22058 40313
+ 22024 40337
+ 22204 40326
+ 22041 40339
= 40340 22282
= 40339 1
+ 22058 40312
+ 22026 40343
+ 22204 40325
+ 22043 40345
= 40346 22331
= 40345 1
+ 22058 40311
+ 22029 40349
+ 22204 40324
+ 22196 40351
= 40352 22460
= 40351 1
+ 22058 40310
+ 22030 40355
+ 22204 40323
+ 22045 40357
= 40358 22462
= 40357 1
+ 22058 40309
+ 22033 40361
+ 22204 40322
+ 22197 40363
= 40364 22661
= 40363 1
+ 22058 40308
+ 22034 40367
+ 22204 40321
+ 22049 40369
= 40370 22663
= 40369 1
+ 22058 40307
+ 22037 40373
+ 22204 40320
+ 22198 40375
= 40376 22921
= 40375 1
+ 22058 40306
+ 22039 40379
+ 22204 40319
+ 22050 40381
= 40382 23078
= 40381 1
+ 22058 40305
+ 22040 40385
+ 22204 40318
+ 22051 40387
= 40388 23080
= 40387 1
+ 22058 40304
+ 22043 40391
+ 22204 40317
+ 22052 40393
= 40394 23448
spec 26817 22061 26818
refl 40392
law 40397
subst 40395 40391 40118 40396 40398
spec 26826 40304 26827
subst 40390 40392 40119 40399 40400
refl 40386
law 40402
subst 40389 40385 40119 40401 40403
+ 22204 23080
+ 22051 25289
= 40405 40406
spec 26781 22040 26782
spec 40407 40305 40408
subst 40384 40386 40120 40404 40409
refl 40380
law 40411
subst 40383 40379 40120 40410 40412
spec 26835 40306 26836
subst 40378 40380 40121 40413 40414
refl 40374
law 40416
subst 40377 40373 40121 40415 40417
+ 22204 22921
+ 22198 25289
= 40419 40420
spec 26781 22037 26782
spec 40421 40307 40422
subst 40372 40374 40122 40418 40423
refl 40368
law 40425
subst 40371 40367 40122 40424 40426
spec 26844 40308 26845
subst 40366 40368 40123 40427 40428
refl 40362
law 40430
subst 40365 40361 40123 40429 40431
spec 26853 40309 26854
subst 40360 40362 40124 40432 40433
refl 40356
law 40435
subst 40359 40355 40124 40434 40436
spec 26862 40310 26863
subst 40354 40356 40125 40437 40438
refl 40350
law 40440
subst 40353 40349 40125 40439 40441
+ 22204 22460
+ 22196 25289
= 40443 40444
spec 26781 22029 26782
spec 40445 40311 40446
subst 40348 40350 40126 40442 40447
refl 40344
law 40449
subst 40347 40343 40126 40448 40450
spec 26871 40312 26872
subst 40342 40344 40127 40451 40452
refl 40338
law 40454
subst 40341 40337 40127 40453 40455
+ 22204 22282
+ 22041 25289
= 40457 40458
spec 26781 22024 26782
spec 40459 40313 40460
subst 40336 40338 40128 40456 40461
refl 40332
law 40463
subst 40335 40331 40128 40462 40464
spec 26880 40314 26881
subst 40330 40332 40129 40465 40466
+ 22061 39181
+ 22058 40468
+ 22205 39193
+ 22204 40470
= 40471 25289
= 40470 1
+ 22061 39180
+ 22023 40474
+ 22205 39192
+ 22040 40476
= 40477 22280
= 40476 1
+ 22061 39179
+ 22024 40480
+ 22205 39191
+ 22041 40482
= 40483 22282
= 40482 1
+ 22061 39178
+ 22026 40486
+ 22205 39190
+ 22043 40488
= 40489 22331
= 40488 1
+ 22061 39177
+ 22029 40492
+ 22205 39189
+ 22196 40494
= 40495 22460
= 40494 1
+ 22061 39176
+ 22030 40498
+ 22205 39188
+ 22045 40500
= 40501 22462
= 40500 1
+ 22061 39175
+ 22033 40504
+ 22205 39187
+ 22197 40506
= 40507 22661
= 40506 1
+ 22061 39174
+ 22034 40510
+ 22205 39186
+ 22049 40512
= 40513 22663
= 40512 1
+ 22061 39173
+ 22037 40516
+ 22205 39185
+ 22198 40518
= 40519 22921
= 40518 1
+ 22061 39172
+ 22039 40522
+ 22205 39184
+ 22050 40524
= 40525 23078
= 40524 1
+ 22061 39171
+ 22040 40528
+ 22205 39183
+ 22051 40530
= 40531 23080
= 40530 1
+ 22061 22044
+ 22043 40534
+ 22205 22199
+ 22052 40536
= 40537 23448
spec 26956 22044 26957
refl 40535
law 40540
subst 40538 40534 40304 40539 40541
spec 27007 22044 27008
subst 40533 40535 40305 40542 40543
refl 40529
law 40545
subst 40532 40528 40305 40544 40546
spec 28337 39171 28338
subst 40527 40529 40306 40547 40548
refl 40523
law 40550
subst 40526 40522 40306 40549 40551
spec 27016 39172 27017
subst 40521 40523 40307 40552 40553
refl 40517
law 40555
subst 40520 40516 40307 40554 40556
+ 22205 22921
+ 22198 24139
= 40558 40559
spec 26970 22037 26971
spec 40560 39173 40561
subst 40515 40517 40308 40557 40562
refl 40511
law 40564
subst 40514 40510 40308 40563 40565
spec 27025 39174 27026
subst 40509 40511 40309 40566 40567
refl 40505
law 40569
subst 40508 40504 40309 40568 40570
spec 27034 39175 27035
subst 40503 40505 40310 40571 40572
refl 40499
law 40574
subst 40502 40498 40310 40573 40575
spec 27043 39176 27044
subst 40497 40499 40311 40576 40577
refl 40493
law 40579
subst 40496 40492 40311 40578 40580
+ 22205 22460
+ 22196 24139
= 40582 40583
spec 26970 22029 26971
spec 40584 39177 40585
subst 40491 40493 40312 40581 40586
refl 40487
law 40588
subst 40490 40486 40312 40587 40589
spec 27052 39178 27053
subst 40485 40487 40313 40590 40591
refl 40481
law 40593
subst 40484 40480 40313 40592 40594
spec 28346 39179 28347
subst 40479 40481 40314 40595 40596
refl 40475
law 40598
subst 40478 40474 40314 40597 40599
spec 27061 39180 27062
subst 40473 40475 40315 40600 40601
refl 40469
law 40603
subst 40472 40468 40315 40602 40604
spec 27070 39181 27076
subst 40303 40469 40316 40605 40606
subst 40303 40316 40129 40467 40607
refl 40299
law 40609
subst 40302 40298 40129 40608 40610
spec 36784 39181 36790
subst 40117 40299 40130 40611 40612
subst 40117 40130 39927 40297 40613
refl 40113
law 40615
subst 40116 40112 39927 40614 40616
spec 36799 39181 36805
subst 39915 40113 39928 40617 40618
subst 39915 39928 39757 40111 40619
refl 39911
law 40621
subst 39914 39910 39757 40620 40622
spec 36814 39181 36815
subst 39745 39911 39758 40623 40624
subst 39745 39758 39595 39909 40625
refl 39741
law 40627
subst 39744 39740 39595 40626 40628
spec 36824 39181 36825
subst 39583 39741 39596 40629 40630
subst 39583 39596 39393 39739 40631
refl 39579
law 40633
subst 39582 39578 39393 40632 40634
spec 36834 39181 36840
subst 39381 39579 39394 40635 40636
subst 39381 39394 39207 39577 40637
refl 39377
law 40639
subst 39380 39376 39207 40638 40640
spec 36849 39181 36850
subst 39195 39377 39208 40641 40642
subst 39195 39208 22155 39375 40643
+ 22143 1051
+ 22212 22011
= 40646 36847
= 22011 1
+ 22030 22033
+ 22029 40649
+ 22026 40650
+ 22024 40651
+ 22023 40652
+ 39175 40653
+ 22045 22197
+ 22196 40655
+ 22043 40656
+ 22041 40657
+ 22040 40658
+ 39187 40659
= 40660 1
+ 22033 39174
+ 22030 40662
+ 22029 40663
+ 22026 40664
+ 22024 40665
+ 22023 40666
+ 22034 40667
+ 22197 39186
+ 22045 40669
+ 22196 40670
+ 22043 40671
+ 22041 40672
+ 22040 40673
+ 22049 40674
= 40675 1
+ 22034 40666
+ 22023 40677
+ 22049 40673
+ 22040 40679
= 40680 22280
= 40679 1
+ 22034 40665
+ 22024 40683
+ 22049 40672
+ 22041 40685
= 40686 22282
= 40685 1
+ 22034 40664
+ 22026 40689
+ 22049 40671
+ 22043 40691
= 40692 22331
= 40691 1
+ 22034 40663
+ 22029 40695
+ 22049 40670
+ 22196 40697
= 40698 22460
= 40697 1
+ 22034 40662
+ 22030 40701
+ 22049 40669
+ 22045 40703
= 40704 22462
spec 27247 39174 27253
refl 40702
law 40707
subst 40705 40701 39176 40706 40708
+ 22049 22462
+ 22045 22663
= 40710 40711
spec 27251 22030 27252
spec 40712 40662 40713
subst 40700 40702 39177 40709 40714
refl 40696
law 40716
subst 40699 40695 39177 40715 40717
+ 22049 22460
+ 22196 22663
= 40719 40720
spec 27251 22029 27252
spec 40721 40663 40722
subst 40694 40696 39178 40718 40723
refl 40690
law 40725
subst 40693 40689 39178 40724 40726
+ 22049 22331
+ 22043 22663
= 40728 40729
spec 27251 22026 27252
spec 40730 40664 40731
subst 40688 40690 39179 40727 40732
refl 40684
law 40734
subst 40687 40683 39179 40733 40735
+ 22049 22282
+ 22041 22663
= 40737 40738
spec 27251 22024 27252
spec 40739 40665 40740
subst 40682 40684 39180 40736 40741
refl 40678
law 40743
subst 40681 40677 39180 40742 40744
spec 27260 40666 27261
subst 40676 40678 39181 40745 40746
+ 39174 40653
+ 22034 40748
+ 39186 40659
+ 22049 40750
= 40751 22663
= 40750 1
+ 22033 39173
+ 22030 40754
+ 22029 40755
+ 22026 40756
+ 22024 40757
+ 22023 40758
+ 22037 40759
+ 22197 39185
+ 22045 40761
+ 22196 40762
+ 22043 40763
+ 22041 40764
+ 22040 40765
+ 22198 40766
= 40767 1
+ 22037 40758
+ 22023 40769
+ 22198 40765
+ 22040 40771
= 40772 22280
= 40771 1
+ 22037 40757
+ 22024 40775
+ 22198 40764
+ 22041 40777
= 40778 22282
= 40777 1
+ 22037 40756
+ 22026 40781
+ 22198 40763
+ 22043 40783
= 40784 22331
= 40783 1
+ 22037 40755
+ 22029 40787
+ 22198 40762
+ 22196 40789
= 40790 22460
= 40789 1
+ 22037 40754
+ 22030 40793
+ 22198 40761
+ 22045 40795
= 40796 22462
spec 26189 39173 26190
refl 40794
law 40799
subst 40797 40793 40662 40798 40800
spec 26198 40754 26199
subst 40792 40794 40663 40801 40802
refl 40788
law 40804
subst 40791 40787 40663 40803 40805
+ 22198 22460
+ 22196 22921
= 40807 40808
spec 26180 22029 26181
spec 40809 40755 40810
subst 40786 40788 40664 40806 40811
refl 40782
law 40813
subst 40785 40781 40664 40812 40814
spec 26207 40756 26208
subst 40780 40782 40665 40815 40816
refl 40776
law 40818
subst 40779 40775 40665 40817 40819
spec 28264 40757 28265
subst 40774 40776 40666 40820 40821
refl 40770
law 40823
subst 40773 40769 40666 40822 40824
spec 26216 40758 26217
subst 40768 40770 40667 40825 40826
+ 39173 40653
+ 22037 40828
+ 39185 40659
+ 22198 40830
= 40831 22921
= 40830 1
+ 22033 39172
+ 22030 40834
+ 22029 40835
+ 22026 40836
+ 22024 40837
+ 22023 40838
+ 22039 40839
+ 22197 39184
+ 22045 40841
+ 22196 40842
+ 22043 40843
+ 22041 40844
+ 22040 40845
+ 22050 40846
= 40847 1
+ 22039 40838
+ 22023 40849
+ 22050 40845
+ 22040 40851
= 40852 22280
= 40851 1
+ 22039 40837
+ 22024 40855
+ 22050 40844
+ 22041 40857
= 40858 22282
= 40857 1
+ 22039 40836
+ 22026 40861
+ 22050 40843
+ 22043 40863
= 40864 22331
= 40863 1
+ 22039 40835
+ 22029 40867
+ 22050 40842
+ 22196 40869
= 40870 22460
= 40869 1
+ 22039 40834
+ 22030 40873
+ 22050 40841
+ 22045 40875
= 40876 22462
+ 22050 22661
+ 22197 23078
= 40878 40879
spec 34046 22033 34047
spec 40880 39172 40881
refl 40874
law 40883
subst 40877 40873 40754 40882 40884
+ 22050 22462
+ 22045 23078
= 40886 40887
spec 34046 22030 34047
spec 40888 40834 40889
subst 40872 40874 40755 40885 40890
refl 40868
law 40892
subst 40871 40867 40755 40891 40893
+ 22050 22460
+ 22196 23078
= 40895 40896
spec 34046 22029 34047
spec 40897 40835 40898
subst 40866 40868 40756 40894 40899
refl 40862
law 40901
subst 40865 40861 40756 40900 40902
+ 22050 22331
+ 22043 23078
= 40904 40905
spec 34046 22026 34047
spec 40906 40836 40907
subst 40860 40862 40757 40903 40908
refl 40856
law 40910
subst 40859 40855 40757 40909 40911
+ 22050 22282
+ 22041 23078
= 40913 40914
spec 34046 22024 34047
spec 40915 40837 40916
subst 40854 40856 40758 40912 40917
refl 40850
law 40919
subst 40853 40849 40758 40918 40920
+ 22050 22280
+ 22040 23078
= 40922 40923
spec 34046 22023 34047
spec 40924 40838 40925
subst 40848 40850 40759 40921 40926
+ 39172 40653
+ 22039 40928
+ 39184 40659
+ 22050 40930
= 40931 23078
= 40930 1
+ 22033 39171
+ 22030 40934
+ 22029 40935
+ 22026 40936
+ 22024 40937
+ 22023 40938
+ 22040 40939
+ 22197 39183
+ 22045 40941
+ 22196 40942
+ 22043 40943
+ 22041 40944
+ 22040 40945
+ 22051 40946
= 40947 1
+ 22040 40938
+ 22023 40949
+ 22051 40945
+ 22040 40951
= 40952 22280
= 40951 1
+ 22040 40937
+ 22024 40955
+ 22051 40944
+ 22041 40957
= 40958 22282
= 40957 1
+ 22040 40936
+ 22026 40961
+ 22051 40943
+ 22043 40963
= 40964 22331
= 40963 1
+ 22040 40935
+ 22029 40967
+ 22051 40942
+ 22196 40969
= 40970 22460
= 40969 1
+ 22040 40934
+ 22030 40973
+ 22051 40941
+ 22045 40975
= 40976 22462
spec 26294 39171 26295
refl 40974
law 40979
subst 40977 40973 40834 40978 40980
spec 26303 40934 26304
subst 40972 40974 40835 40981 40982
refl 40968
law 40984
subst 40971 40967 40835 40983 40985
+ 22051 22460
+ 22196 23080
= 40987 40988
spec 26276 22029 26277
spec 40989 40935 40990
subst 40966 40968 40836 40986 40991
refl 40962
law 40993
subst 40965 40961 40836 40992 40994
spec 26312 40936 26313
subst 40960 40962 40837 40995 40996
refl 40956
law 40998
subst 40959 40955 40837 40997 40999
+ 22051 22282
+ 22041 23080
= 41001 41002
spec 26276 22024 26277
spec 41003 40937 41004
subst 40954 40956 40838 41000 41005
refl 40950
law 41007
subst 40953 40949 40838 41006 41008
spec 26321 40938 26322
subst 40948 40950 40839 41009 41010
+ 39171 40653
+ 22040 41012
+ 39183 40659
+ 22051 41014
= 41015 23080
= 41014 1
+ 22033 22044
+ 22030 41018
+ 22029 41019
+ 22026 41020
+ 22024 41021
+ 22023 41022
+ 22043 41023
+ 22197 22199
+ 22045 41025
+ 22196 41026
+ 22043 41027
+ 22041 41028
+ 22040 41029
+ 22052 41030
= 41031 1
+ 22043 41022
+ 22023 41033
+ 22052 41029
+ 22040 41035
= 41036 22280
= 41035 1
+ 22043 41021
+ 22024 41039
+ 22052 41028
+ 22041 41041
= 41042 22282
= 41041 1
+ 22043 41020
+ 22026 41045
+ 22052 41027
+ 22043 41047
= 41048 22331
= 41047 1
+ 22043 41019
+ 22029 41051
+ 22052 41026
+ 22196 41053
= 41054 22460
= 41053 1
+ 22043 41018
+ 22030 41057
+ 22052 41025
+ 22045 41059
= 41060 22462
+ 22052 22661
+ 22197 23448
= 41062 41063
spec 34369 22033 34370
spec 41064 22044 41065
refl 41058
law 41067
subst 41061 41057 40934 41066 41068
+ 22052 22462
+ 22045 23448
= 41070 41071
spec 34369 22030 34370
spec 41072 41018 41073
subst 41056 41058 40935 41069 41074
refl 41052
law 41076
subst 41055 41051 40935 41075 41077
+ 22052 22460
+ 22196 23448
= 41079 41080
spec 34369 22029 34370
spec 41081 41019 41082
subst 41050 41052 40936 41078 41083
refl 41046
law 41085
subst 41049 41045 40936 41084 41086
+ 22052 22331
+ 22043 23448
= 41088 41089
spec 34369 22026 34370
spec 41090 41020 41091
subst 41044 41046 40937 41087 41092
refl 41040
law 41094
subst 41043 41039 40937 41093 41095
+ 22052 22282
+ 22041 23448
= 41097 41098
spec 34369 22024 34370
spec 41099 41021 41100
subst 41038 41040 40938 41096 41101
refl 41034
law 41103
subst 41037 41033 40938 41102 41104
+ 22052 22280
+ 22040 23448
= 41106 41107
spec 34369 22023 34370
spec 41108 41022 41109
subst 41032 41034 40939 41105 41110
+ 22044 40653
+ 22043 41112
+ 22199 40659
+ 22052 41114
= 41115 23448
= 41114 1
+ 22044 40652
+ 22023 41118
+ 22199 40658
+ 22040 41120
= 41121 22280
= 41120 1
+ 22044 40651
+ 22024 41124
+ 22199 40657
+ 22041 41126
= 41127 22282
= 41126 1
+ 22044 40650
+ 22026 41130
+ 22199 40656
+ 22043 41132
= 41133 22331
= 41132 1
+ 22044 40649
+ 22029 41136
+ 22199 40655
+ 22196 41138
= 41139 22460
= 41138 1
+ 22044 22033
+ 22030 41142
+ 22199 22197
+ 22045 41144
= 41145 22462
+ 1 22199
= 23450 41147
spec 15 22044 2872
spec 41148 22033 41149
refl 41143
law 41151
subst 41146 41142 41018 41150 41152
+ 22199 22462
+ 22045 23450
= 41154 41155
spec 27306 22030 27307
spec 41156 22033 41157
subst 41141 41143 41019 41153 41158
refl 41137
law 41160
subst 41140 41136 41019 41159 41161
+ 22199 22460
+ 22196 23450
= 41163 41164
spec 27306 22029 27307
spec 41165 40649 41166
subst 41135 41137 41020 41162 41167
refl 41131
law 41169
subst 41134 41130 41020 41168 41170
+ 22199 22331
+ 22043 23450
= 41172 41173
spec 27306 22026 27307
spec 41174 40650 41175
subst 41129 41131 41021 41171 41176
refl 41125
law 41178
subst 41128 41124 41021 41177 41179
+ 22199 22282
+ 22041 23450
= 41181 41182
spec 27306 22024 27307
spec 41183 40651 41184
subst 41123 41125 41022 41180 41185
refl 41119
law 41187
subst 41122 41118 41022 41186 41188
spec 27333 40652 27334
subst 41117 41119 41023 41189 41190
refl 41113
law 41192
subst 41116 41112 41023 41191 41193
+ 39183 1
= 41195 27299
spec 36873 22044 36874
spec 41196 40653 41197
subst 41017 41113 41024 41194 41198
subst 41017 41024 40939 41111 41199
refl 41013
law 41201
subst 41016 41012 40939 41200 41202
+ 39184 1
+ 22051 41195
= 41204 41205
spec 27119 39171 27120
spec 41206 40653 41207
subst 40933 41013 40940 41203 41208
subst 40933 40940 40839 41011 41209
refl 40929
law 41211
subst 40932 40928 40839 41210 41212
+ 39185 1
+ 22050 41204
= 41214 41215
spec 36898 39172 36899
spec 41216 40653 41217
subst 40833 40929 40840 41213 41218
subst 40833 40840 40759 40927 41219
refl 40829
law 41221
subst 40832 40828 40759 41220 41222
+ 39186 1
+ 22198 41214
= 41224 41225
spec 27134 39173 27135
spec 41226 40653 41227
subst 40753 40829 40760 41223 41228
subst 40753 40760 40667 40827 41229
refl 40749
law 41231
subst 40752 40748 40667 41230 41232
+ 39187 1
+ 22049 41224
= 41234 41235
spec 27538 39174 27539
spec 41236 40653 41237
subst 40661 40749 40668 41233 41238
subst 40661 40668 39181 40747 41239
+ 39175 1050
+ 39187 22010
= 41242 41234
= 22010 1
* 31792 1
* 31798 5
= 41246 1
* 31791 1
+ 27981 41248
* 1681 5
* 31797 5
+ 41250 41251
= 41252 1
+ 22023 41248
+ 22040 41251
= 41255 22280
= 41251 1
* 31790 1
+ 27646 41258
* 31796 5
+ 31834 41260
= 41261 1
+ 22024 41258
+ 22041 41260
= 41264 22282
= 41260 1
* 1652 1
* 31789 1
+ 41267 41268
* 1677 5
* 31795 5
+ 41270 41271
= 41272 1
+ 22026 41268
+ 22043 41271
= 41275 22331
= 41271 1
* 31788 1
+ 32097 41278
* 1585 5
* 31794 5
+ 41280 41281
= 41282 1
+ 22029 41278
+ 22196 41281
= 41285 22460
= 41281 1
* 1668 1
+ 41288 31929
* 21343 5
+ 31846 41290
= 41291 1
+ 22030 31929
+ 22045 41290
= 41294 22462
= 41290 1
* 209 1561
* 198 1614
= 41298 1
* 1232 194
spec 31200 194 31201
* 619 194
* 694 197
= 41303 1596
refl 41302
law 41305
subst 41304 619 1232 19928 41306
= 1 41303
spec 31212 194 31215
subst 41308 41302 41297 41309 41306
subst 41299 41302 41300 41307 41310
subst 41299 41300 22033 41301 41311
* 198 700
= 41313 687
refl 31930
law 41315
subst 41314 695 1561 27844 41316
spec 31888 1 31889
subst 41296 31930 41297 41317 41318
subst 41296 41297 22033 41312 41319
refl 41293
law 41321
subst 41295 31929 22033 41320 41322
+ 1 41290
= 41291 41324
= 31846 1
* 213 1578
= 31856 1
* 1242 198
spec 31245 198 31246
* 610 198
= 31865 1561
refl 41331
law 41333
subst 41332 610 1242 20377 41334
= 1 31865
spec 31257 198 31260
subst 41336 41331 41327 41337 41334
subst 41328 41331 41329 41335 41338
subst 41328 41329 22030 41330 41339
* 213 687
= 31880 619
refl 41341
law 41343
subst 41342 687 1578 28158 41344
spec 31931 1 31932
subst 41326 41341 41327 41345 41346
subst 41326 41327 22030 41340 41347
refl 41289
law 41349
subst 41325 41288 22030 41348 41350
subst 41292 41293 40649 41323 41351
spec 31942 1 31949
subst 41287 41289 40649 41352 41353
refl 41284
law 41355
subst 41286 41278 40649 41354 41356
+ 1 41281
= 41282 41358
= 41280 1
* 210 1613
* 213 1425
= 41362 1
* 1223 193
spec 31307 193 31308
* 599 193
* 618 513
= 41367 1441
refl 41366
law 41369
subst 41368 599 1223 19021 41370
= 1 41367
spec 31319 193 31322
subst 41372 41366 41361 41373 41370
subst 41363 41366 41364 41371 41374
subst 41363 41364 22029 41365 41375
* 213 514
= 41377 610
refl 32098
law 41379
subst 41378 701 1613 28788 41380
spec 31990 1 31991
subst 41360 32098 41361 41381 41382
subst 41360 41361 22029 41376 41383
refl 41279
law 41385
subst 41359 32097 22029 41384 41386
subst 41283 41284 40650 41357 41387
spec 32001 1 32009
subst 41277 41279 40650 41388 41389
refl 41274
law 41391
subst 41276 41268 40650 41390 41392
+ 1 41271
= 41272 41394
= 41270 1
* 210 1578
* 213 1577
= 41398 1
* 1223 198
spec 31307 198 31308
* 599 198
* 618 194
= 41403 1561
refl 41402
law 41405
subst 41404 599 1223 19021 41406
= 1 41403
spec 31319 198 31322
subst 41408 41402 41397 41409 41406
subst 41399 41402 41400 41407 41410
subst 41399 41400 22026 41401 41411
* 210 687
* 213 686
= 41414 610
refl 41413
law 41416
subst 41415 687 1578 28158 41417
spec 32040 1 32041
subst 41396 41413 41397 41418 41419
subst 41396 41397 22026 41412 41420
refl 41269
law 41422
subst 41395 41267 22026 41421 41423
subst 41273 41274 40651 41393 41424
spec 32051 1 32058
subst 41266 41269 40651 41425 41426
refl 41263
law 41428
subst 41265 41258 40651 41427 41429
+ 1 41260
= 41261 41431
= 31834 1
* 214 1596
= 31958 1
* 1216 197
spec 31421 197 31422
* 604 197
= 31967 1613
refl 41438
law 41440
subst 41439 604 1216 18788 41441
= 1 31967
spec 27651 197 31433
subst 41443 41438 41434 41444 41441
subst 41435 41438 41436 41442 41445
subst 41435 41436 22024 41437 41446
= 31982 599
refl 27647
law 41449
subst 41448 707 1596 28567 41450
spec 32099 1 32100
subst 41433 27647 41434 41451 41452
subst 41433 41434 22024 41447 41453
refl 41259
law 41455
subst 41432 27646 22024 41454 41456
subst 41262 41263 40652 41430 41457
spec 32110 1 32117
subst 41257 41259 40652 41458 41459
refl 41254
law 41461
subst 41256 41248 40652 41460 41462
+ 1 41251
= 41252 41464
= 41250 1
* 214 1561
* 210 1614
= 41468 1
* 1216 194
spec 31421 194 31422
* 604 194
* 603 197
= 41473 1596
refl 41472
law 41475
subst 41474 604 1216 18788 41476
= 1 41473
spec 27651 194 31433
subst 41478 41472 41467 41479 41476
subst 41469 41472 41470 41477 41480
subst 41469 41470 22023 41471 41481
* 210 700
= 41483 599
refl 27982
law 41485
subst 41484 695 1561 27844 41486
spec 32148 1 32149
subst 41466 27982 41467 41487 41488
subst 41466 41467 22023 41482 41489
refl 41249
law 41491
subst 41465 27981 22023 41490 41492
subst 41253 41254 40653 41463 41493
spec 32159 1 32166
subst 41247 41249 40653 41494 41495
= 22010 61
refl 1050
law 41498
subst 41497 239 31792 32428 41499
subst 41244 41245 40653 41496 41500
refl 41241
law 41502
subst 41243 1050 40653 41501 41503
+ 1 22010
= 22011 41505
= 22007 1
* 31131 5
* 31137 17
= 41509 1
* 1661 5
* 31130 5
+ 41511 41512
* 1660 17
* 31136 17
+ 41514 41515
= 41516 1
+ 22034 41512
+ 22049 41515
= 41519 22663
= 41515 1
* 1680 5
* 31129 5
+ 41522 41523
* 1555 17
* 31135 17
+ 41525 41526
= 41527 1
+ 22037 41523
+ 22198 41526
= 41530 22921
= 41526 1
* 31128 5
+ 31143 41533
* 31134 17
+ 32749 41535
= 41536 1
+ 22039 41533
+ 22050 41535
= 41539 23078
= 41535 1
* 1679 5
+ 41250 41542
* 1657 17
* 31133 17
+ 41544 41545
= 41546 1
+ 22040 41542
+ 22051 41545
= 41549 23080
= 41545 1
* 1678 5
+ 41270 41552
* 1658 17
* 22161 17
+ 41554 41555
= 41556 1
+ 22043 41552
+ 22052 41555
= 41559 23448
= 41555 1
* 209 1562
* 198 1610
= 41563 1
* 1241 198
spec 31862 198 31863
* 609 198
* 285 194
= 41568 1561
refl 41567
law 41570
subst 41569 609 1241 20383 41571
= 1 41568
spec 31874 198 31875
subst 41573 41567 41562 41574 41571
subst 41564 41567 41565 41572 41575
subst 41564 41565 22044 41566 41576
* 209 694
* 198 299
= 41579 687
refl 41578
law 41581
subst 41580 694 1562 28078 41582
spec 31228 5 31229
subst 41561 41578 41562 41583 41584
subst 41561 41562 22044 41577 41585
refl 41558
law 41587
subst 41560 41552 22044 41586 41588
+ 1 41555
= 41556 41590
= 41554 1
* 209 1559
= 41593 1
* 1233 194
spec 31905 194 31906
* 281 197
= 41597 1596
refl 41403
law 41599
subst 41598 618 1233 19934 41600
= 1 41597
spec 31917 194 31918
subst 41602 41403 41398 41603 41600
subst 41594 41403 41595 41601 41604
subst 41594 41595 22043 41596 41605
* 209 692
= 41607 619
refl 41414
law 41609
subst 41608 686 1577 27761 41610
spec 31273 5 31274
subst 41592 41414 41398 41611 41612
subst 41592 41398 22043 41606 41613
refl 41553
law 41615
subst 41591 41270 22043 41614 41616
subst 41557 41558 39171 41589 41617
spec 31284 5 31292
subst 41551 41553 39171 41618 41619
refl 41548
law 41621
subst 41550 41542 39171 41620 41622
+ 1 41545
= 41546 41624
= 41544 1
* 213 1574
= 41627 1
* 1215 197
spec 31964 197 31965
* 295 193
= 41631 1613
refl 41473
law 41633
subst 41632 603 1215 18796 41634
= 1 41631
spec 31976 197 31977
subst 41636 41473 41468 41637 41634
subst 41628 41473 41629 41635 41638
subst 41628 41629 22040 41630 41639
* 213 684
= 41641 610
refl 41483
law 41643
subst 41642 700 1614 28521 41644
spec 31335 5 31336
subst 41626 41483 41468 41645 41646
subst 41626 41468 22040 41640 41647
refl 41543
law 41649
subst 41625 41250 22040 41648 41650
subst 41547 41548 39172 41623 41651
spec 31346 5 31354
subst 41541 41543 39172 41652 41653
refl 41538
law 41655
subst 41540 41533 39172 41654 41656
+ 1 41535
= 41536 41658
= 32749 1
= 32803 1
* 1215 194
spec 31964 194 31965
= 32812 1596
refl 31479
law 41665
subst 41664 603 1215 18796 41666
= 1 32812
spec 31976 194 31977
subst 41668 31479 31474 41669 41666
subst 41661 31479 41662 41667 41670
subst 41661 41662 22039 41663 41671
= 32827 610
refl 31490
law 41674
subst 41673 686 1577 27761 41675
spec 31387 5 31388
subst 41660 31490 31474 41676 41677
subst 41660 31474 22039 41672 41678
refl 41534
law 41680
subst 41659 31143 22039 41679 41681
subst 41537 41538 39173 41657 41682
spec 31398 5 31406
subst 41532 41534 39173 41683 41684
refl 41529
law 41686
subst 41531 41523 39173 41685 41687
+ 1 41526
= 41527 41689
= 41525 1
* 214 1595
* 210 1456
= 41693 1
* 1224 193
spec 32073 193 32074
* 598 193
* 622 513
= 41698 1441
refl 41697
law 41700
subst 41699 598 1224 19027 41701
= 1 41698
spec 32085 193 32086
subst 41703 41697 41692 41704 41701
subst 41694 41697 41695 41702 41705
subst 41694 41695 22037 41696 41706
* 214 706
* 210 533
= 41709 599
refl 41708
law 41711
subst 41710 706 1595 28742 41712
spec 31445 5 31446
subst 41691 41708 41692 41713 41714
subst 41691 41692 22037 41707 41715
refl 41524
law 41717
subst 41690 41522 22037 41716 41718
subst 41528 41529 39174 41688 41719
spec 31456 5 31464
subst 41521 41524 39174 41720 41721
refl 41518
law 41723
subst 41520 41512 39174 41722 41724
+ 1 41515
= 41516 41726
= 41514 1
* 214 1562
* 210 1610
= 41730 1
* 1224 198
spec 32073 198 32074
* 598 198
* 622 194
= 41735 1561
refl 41734
law 41737
subst 41736 598 1224 19027 41738
= 1 41735
spec 32085 198 32086
subst 41740 41734 41729 41741 41738
subst 41731 41734 41732 41739 41742
subst 41731 41732 22034 41733 41743
* 214 694
* 210 299
= 41746 599
refl 41745
law 41748
subst 41747 694 1562 28078 41749
spec 31495 5 31496
subst 41728 41745 41729 41750 41751
subst 41728 41729 22034 41744 41752
refl 41513
law 41754
subst 41727 41511 22034 41753 41755
subst 41517 41518 39175 41725 41756
spec 31506 5 31513
subst 41510 41513 39175 41757 41758
= 22007 21511
refl 1049
law 41761
subst 41760 256 31131 31777 41762
subst 41507 41508 39175 41759 41763
refl 1051
law 41765
subst 41506 1049 39175 41764 41766
subst 40648 41241 40654 41504 41767
subst 40648 40654 39181 41240 41768
refl 40645
law 41770
subst 40647 1051 39181 41769 41771
+ 1 22011
= 22012 41773
= 22002 1
+ 22051 22052
+ 22049 41776
+ 22046 41777
+ 22139 41778
+ 22200 22201
+ 22058 41780
+ 22057 41781
+ 22208 41782
= 41783 1
+ 22052 22138
+ 22051 41785
+ 22049 41786
+ 22046 41787
+ 22055 41788
+ 22201 22207
+ 22200 41790
+ 22058 41791
+ 22057 41792
+ 22202 41793
= 41794 1
+ 22055 41787
+ 22046 41796
+ 22202 41792
+ 22057 41798
= 41799 23670
= 41798 1
+ 22055 41786
+ 22049 41802
+ 22202 41791
+ 22058 41804
= 41805 24133
= 41804 1
+ 22055 41785
+ 22051 41808
+ 22202 41790
+ 22200 41810
= 41811 24392
+ 22202 24394
+ 22201 24966
= 41813 41814
spec 35743 22052 35744
spec 41815 22138 41816
refl 41809
law 41818
subst 41812 41808 22140 41817 41819
+ 22202 24392
+ 22200 24966
= 41821 41822
spec 35743 22051 35744
spec 41823 41785 41824
subst 41807 41809 22141 41820 41825
refl 41803
law 41827
subst 41806 41802 22141 41826 41828
+ 22202 24133
+ 22058 24966
= 41830 41831
spec 35743 22049 35744
spec 41832 41786 41833
subst 41801 41803 22142 41829 41834
refl 41797
law 41836
subst 41800 41796 22142 41835 41837
+ 22202 23670
+ 22057 24966
= 41839 41840
spec 35743 22046 35744
spec 41841 41787 41842
subst 41795 41797 22143 41838 41843
+ 22138 41778
+ 22055 41845
+ 22207 41782
+ 22202 41847
= 41848 24966
= 41847 1
+ 22049 26043
+ 22046 41851
+ 22056 41852
+ 22058 26061
+ 22057 41854
+ 22203 41855
= 41856 1
+ 22056 41851
+ 22046 41858
+ 22203 41854
+ 22057 41860
= 41861 23670
= 41860 1
+ 22056 26043
+ 22049 41864
+ 22203 26061
+ 22058 41866
= 41867 24133
= 41866 1
+ 22056 26042
+ 22051 41870
+ 22203 26060
+ 22200 41872
= 41873 24392
+ 22203 24394
+ 22201 24968
= 41875 41876
spec 27458 22052 27459
spec 41877 22137 41878
refl 41871
law 41880
subst 41874 41870 41785 41879 41881
+ 22203 24392
+ 22200 24968
= 41883 41884
spec 27458 22051 27459
spec 41885 26042 41886
subst 41869 41871 41786 41882 41887
refl 41865
law 41889
subst 41868 41864 41786 41888 41890
spec 27452 26043 27460
subst 41863 41865 41787 41891 41892
refl 41859
law 41894
subst 41862 41858 41787 41893 41895
+ 22203 23670
= 41897 27503
spec 27458 22046 27459
spec 41898 41851 41899
subst 41857 41859 41788 41896 41900
+ 22137 41778
+ 22056 41902
+ 22206 41782
+ 22203 41904
= 41905 24968
= 41904 1
+ 22052 22061
+ 22051 41908
+ 22049 41909
+ 22046 41910
+ 22058 41911
+ 22201 22205
+ 22200 41913
+ 22058 41914
+ 22057 41915
+ 22204 41916
= 41917 1
+ 22058 41910
+ 22046 41919
+ 22204 41915
+ 22057 41921
= 41922 23670
= 41921 1
+ 22058 41909
+ 22049 41925
+ 22204 41914
+ 22058 41927
= 41928 24133
= 41927 1
+ 22058 41908
+ 22051 41931
+ 22204 41913
+ 22200 41933
= 41934 24392
+ 22204 24394
+ 22201 25289
= 41936 41937
spec 26781 22052 26782
spec 41938 22061 41939
refl 41932
law 41941
subst 41935 41931 26042 41940 41942
+ 22204 24392
+ 22200 25289
= 41944 41945
spec 26781 22051 26782
spec 41946 41908 41947
subst 41930 41932 26043 41943 41948
refl 41926
law 41950
subst 41929 41925 26043 41949 41951
spec 26799 41909 26800
subst 41924 41926 41851 41952 41953
refl 41920
law 41955
subst 41923 41919 41851 41954 41956
spec 26808 41910 26809
subst 41918 41920 41852 41957 41958
+ 22061 41778
+ 22058 41960
+ 22205 41782
+ 22204 41962
= 41963 25289
= 41962 1
+ 22061 41777
+ 22046 41966
+ 22205 41781
+ 22057 41968
= 41969 23670
= 41968 1
+ 22061 41776
+ 22049 41972
+ 22205 41780
+ 22058 41974
= 41975 24133
= 41974 1
+ 22061 22052
+ 22051 41978
+ 22205 22201
+ 22200 41980
= 41981 24392
spec 26956 22052 26957
refl 41979
law 41984
subst 41982 41978 41908 41983 41985
+ 22205 24392
= 41987 28354
spec 26970 22051 26971
spec 41988 22052 41989
subst 41977 41979 41909 41986 41990
refl 41973
law 41992
subst 41976 41972 41909 41991 41993
spec 26980 41776 26981
subst 41971 41973 41910 41994 41995
refl 41967
law 41997
subst 41970 41966 41910 41996 41998
spec 26989 41777 26990
subst 41965 41967 41911 41999 42000
refl 41961
law 42002
subst 41964 41960 41911 42001 42003
spec 27070 41778 27076
subst 41907 41961 41912 42004 42005
subst 41907 41912 41852 41959 42006
refl 41903
law 42008
subst 41906 41902 41852 42007 42009
spec 36784 41778 36790
subst 41850 41903 41853 42010 42011
subst 41850 41853 41788 41901 42012
refl 41846
law 42014
subst 41849 41845 41788 42013 42015
spec 36799 41778 36805
subst 41784 41846 41789 42016 42017
subst 41784 41789 22143 41844 42018
+ 22139 1047
+ 22208 22001
= 42021 36797
= 22001 1
* 33073 17
* 33077 94
= 42025 1
* 1661 17
* 33072 17
+ 42027 42028
* 33076 94
+ 33091 42030
= 42031 1
+ 22046 42028
+ 22057 42030
= 42034 23670
= 42030 1
* 1659 17
+ 41514 42037
* 1649 94
* 33075 94
+ 42039 42040
= 42041 1
+ 22049 42037
+ 22058 42040
= 42044 24133
= 42040 1
+ 41544 41554
* 1603 94
* 22175 94
+ 42048 42049
= 42050 1
+ 22051 41554
+ 22200 42049
= 42053 24392
= 42049 1
* 198 1558
= 42056 1
* 1212 197
spec 32766 197 32767
* 298 193
= 42060 1613
refl 41597
law 42062
subst 42061 281 1212 18815 42063
= 1 42060
spec 32778 197 32779
subst 42065 41597 41593 42066 42063
subst 42057 41597 42058 42064 42067
subst 42057 42058 22052 42059 42068
* 198 691
= 42070 687
refl 41607
law 42072
subst 42071 692 1559 28472 42073
spec 33142 17 33143
subst 42055 41607 41593 42074 42075
subst 42055 41593 22052 42069 42076
refl 42052
law 42078
subst 42054 41554 22052 42077 42079
+ 1 42049
= 42050 42081
= 42048 1
* 209 1474
= 42084 1
* 1221 193
spec 32809 193 32810
* 294 513
= 42088 1441
refl 41631
law 42090
subst 42089 295 1221 19042 42091
= 1 42088
spec 32821 193 32822
subst 42093 41631 41627 42094 42091
subst 42085 41631 42086 42092 42095
subst 42085 42086 22051 42087 42096
* 209 541
= 42098 619
refl 41641
law 42100
subst 42099 684 1574 28691 42101
spec 33184 17 33185
subst 42083 41641 41627 42102 42103
subst 42083 41627 22051 42097 42104
refl 42047
law 42106
subst 42082 41544 22051 42105 42107
subst 42051 42052 41776 42080 42108
spec 33195 17 33203
subst 42046 42047 41776 42109 42110
refl 42043
law 42112
subst 42045 42037 41776 42111 42113
+ 1 42040
= 42041 42115
= 42039 1
* 213 1575
= 42118 1
* 1229 194
spec 32867 194 32868
* 280 197
= 42122 1596
refl 41735
law 42124
subst 42123 622 1229 19902 42125
= 1 42122
spec 32879 194 32880
subst 42127 41735 41730 42128 42125
subst 42119 41735 42120 42126 42129
subst 42119 42120 22049 42121 42130
* 213 683
= 42132 610
refl 41746
law 42134
subst 42133 299 1610 27705 42135
spec 31387 17 31388
subst 42117 41746 41730 42136 42137
subst 42117 41730 22049 42131 42138
refl 42038
law 42140
subst 42116 41514 22049 42139 42141
subst 42042 42043 41777 42114 42142
spec 33251 17 33252
subst 42036 42038 41777 42143 42144
refl 42033
law 42146
subst 42035 42028 41777 42145 42147
+ 1 42030
= 42031 42149
= 33091 1
* 214 1593
= 33212 1
* 1239 198
spec 32916 198 32917
* 613 198
= 33221 1561
refl 42156
law 42158
subst 42157 613 1239 20356 42159
= 1 33221
spec 32928 198 32929
subst 42161 42156 42152 42162 42159
subst 42153 42156 42154 42160 42163
subst 42153 42154 22046 42155 42164
* 214 285
= 33236 599
refl 42166
law 42168
subst 42167 285 1593 28027 42169
spec 31495 17 31496
subst 42151 42166 42152 42170 42171
subst 42151 42152 22046 42165 42172
refl 42029
law 42174
subst 42150 42027 22046 42173 42175
subst 42032 42033 41778 42148 42176
spec 33300 17 33301
subst 42026 42029 41778 42177 42178
= 22001 21573
refl 1047
law 42181
subst 42180 248 33073 33412 42182
subst 42023 42024 41778 42179 42183
refl 42020
law 42185
subst 42022 1047 41778 42184 42186
+ 1 22001
= 22002 42188
= 21997 1
* 32720 94
* 32724 214
= 42192 1
* 1651 94
* 32719 94
+ 42194 42195
* 1681 214
* 32723 214
+ 42197 42198
= 42199 1
+ 22055 42195
+ 22202 42198
= 42202 24966
= 42198 1
* 1652 94
* 32718 94
+ 42205 42206
* 1677 214
* 32722 214
+ 42208 42209
= 42210 1
+ 22056 42206
+ 22203 42209
= 42213 24968
= 42209 1
+ 42039 32752
* 1648 214
* 2288 214
+ 42217 42218
= 42219 1
+ 22058 32752
+ 22204 42218
= 42222 25289
= 42218 1
* 198 1571
= 42225 1
* 1220 193
spec 33117 193 33118
* 246 513
= 42229 1441
refl 32813
law 42231
subst 42230 294 1220 19048 42232
= 1 42229
spec 33129 193 33130
subst 42234 32813 32804 42235 42232
subst 42226 32813 42227 42233 42236
subst 42226 42227 22061 42228 42237
* 198 1167
= 42239 687
refl 32828
law 42241
subst 42240 691 1558 28652 42242
spec 32792 94 32793
subst 42224 32828 32804 42243 42244
subst 42224 32804 22061 42238 42245
refl 42221
law 42247
subst 42223 32752 22061 42246 42248
+ 1 42218
= 42219 42250
= 42217 1
* 209 1680
= 42253 1
* 1213 197
spec 33159 197 33160
* 302 193
= 42257 1613
refl 42122
law 42259
subst 42258 280 1213 18823 42260
= 1 42257
spec 33171 197 33172
subst 42262 42122 42118 42263 42260
subst 42254 42122 42255 42261 42264
subst 42254 42255 22058 42256 42265
* 209 250
= 42267 619
refl 42132
law 42269
subst 42268 683 1575 28433 42270
spec 32834 94 32835
subst 42252 42132 42118 42271 42272
subst 42252 42118 22058 42266 42273
refl 42216
law 42275
subst 42251 42039 22058 42274 42276
subst 42220 42221 22137 42249 42277
spec 32845 94 32852
subst 42215 42216 22137 42278 42279
refl 42212
law 42281
subst 42214 42206 22137 42280 42282
+ 1 42209
= 42210 42284
= 42208 1
* 210 1611
* 213 1651
= 42288 1
* 1238 198
spec 33218 198 33219
* 612 198
* 288 194
= 42293 1561
refl 42292
law 42295
subst 42294 612 1238 20362 42296
= 1 42293
spec 33230 198 33231
subst 42298 42292 42287 42299 42296
subst 42289 42292 42290 42297 42300
subst 42289 42290 22056 42291 42301
* 210 298
* 213 229
= 42304 610
refl 42303
law 42306
subst 42305 298 1611 27989 42307
spec 32040 94 32041
subst 42286 42303 42287 42308 42309
subst 42286 42287 22056 42302 42310
refl 42207
law 42312
subst 42285 42205 22056 42311 42313
subst 42211 42212 22138 42283 42314
spec 32900 94 32901
subst 42204 42207 22138 42315 42316
refl 42201
law 42318
subst 42203 42195 22138 42317 42319
+ 1 42198
= 42199 42321
= 42197 1
* 214 1592
* 210 1671
= 42325 1
* 1230 194
spec 33267 194 33268
* 621 194
* 19089 197
= 42330 1596
refl 42329
law 42332
subst 42331 621 1230 19908 42333
= 1 42330
spec 33279 194 33280
subst 42335 42329 42324 42336 42333
subst 42326 42329 42327 42334 42337
subst 42326 42327 22055 42328 42338
* 214 284
* 210 233
= 42341 599
refl 42340
law 42343
subst 42342 284 1592 27659 42344
spec 32148 94 32149
subst 42323 42340 42324 42345 42346
subst 42323 42324 22055 42339 42347
refl 42196
law 42349
subst 42322 42194 22055 42348 42350
subst 42200 42201 22139 42320 42351
spec 32949 94 32950
subst 42193 42196 22139 42352 42353
= 21997 1216
refl 1046
law 42356
subst 42355 231 32720 33061 42357
subst 42190 42191 22139 42354 42358
refl 1048
law 42360
subst 42189 1046 22139 42359 42361
subst 41775 42020 41779 42187 42362
subst 41775 41779 22143 42019 42363
refl 1052
law 42365
subst 41774 1048 22143 42364 42366
subst 39170 40645 39182 41772 42367
subst 39170 39182 22155 40644 42368
refl 1060
law 42370
subst 39169 1052 22155 42369 42371
subst 22021 36994 33433 39167 42372
subst 22021 33433 22100 36993 42373
subst 22021 22100 1075 33432 42374
mp 1076 2872 42375
* 227 5
* 244 1
+ 42377 42378
* 230 5
* 247 1
+ 42380 42381
+ 42379 42382
* 234 94
* 251 17
+ 42384 42385
* 237 94
* 254 17
+ 42387 42388
+ 42386 42389
* 230 94
* 247 17
+ 42391 42392
+ 42390 42393
+ 42383 42394
* 251 5
* 234 1
+ 42396 42397
* 254 5
* 237 1
+ 42399 42400
+ 42398 42401
* 247 5
* 230 1
+ 42403 42404
+ 42402 42405
+ 42395 42406
+ 42407 1092
* 244 5
* 227 1
+ 42409 42410
+ 42411 42405
* 251 94
* 234 17
+ 42413 42414
* 254 94
* 237 17
+ 42416 42417
+ 42415 42418
* 247 94
* 230 17
+ 42420 42421
+ 42419 42422
+ 42412 42423
* 234 5
* 251 1
+ 42425 42426
* 237 5
* 254 1
+ 42428 42429
+ 42427 42430
+ 42431 42382
+ 42424 42432
+ 42433 1109
= 42408 42434
+ 1084 42433
+ 1101 42407
= 42436 42437
* 21996 17
* 22000 5
+ 42439 42440
* 22009 214
* 22006 94
+ 42442 42443
+ 42441 42444
+ 42445 22011
* 21999 17
* 21110 5
+ 42447 42448
* 21084 17
* 21086 5
+ 42450 42451
+ 42449 42452
* 17954 214
* 17950 94
+ 42454 42455
* 22004 214
* 21231 94
+ 42457 42458
+ 42456 42459
* 21084 214
* 21086 94
+ 42461 42462
+ 42460 42463
+ 42453 42464
* 17950 17
* 17954 5
+ 42466 42467
* 21231 17
* 22004 5
+ 42469 42470
+ 42468 42471
* 21086 17
* 21084 5
+ 42473 42474
+ 42472 42475
+ 42465 42476
+ 42446 42477
* 22000 17
* 21996 5
+ 42479 42480
* 22006 214
* 22009 94
+ 42482 42483
+ 42481 42484
+ 42485 22106
* 21110 17
* 21999 5
+ 42487 42488
+ 42489 42475
* 17950 214
* 17954 94
+ 42491 42492
* 21231 214
* 22004 94
+ 42494 42495
+ 42493 42496
* 21086 214
* 21084 94
+ 42498 42499
+ 42497 42500
+ 42490 42501
* 17954 17
* 17950 5
+ 42503 42504
* 22004 17
* 21231 5
+ 42506 42507
+ 42505 42508
+ 42509 42452
+ 42502 42510
+ 42486 42511
= 42478 42512
+ 42511 1
* 513 19069
* 193 19092
+ 42515 42516
* 197 18388
* 194 18404
+ 42518 42519
+ 42517 42520
+ 42521 22113
+ 42477 42522
= 42514 42523
+ 42446 1
+ 42486 42522
= 42525 42526
imp 42524 42527
imp 42513 42528
+ 2099 244
* 42530 94
+ 2091 227
* 42532 17
+ 42531 42533
* 193 194
+ 42535 21230
+ 1177 42536
+ 42537 244
* 42538 210
* 197 194
+ 42540 21998
+ 1186 42541
+ 42542 227
* 42543 214
+ 42539 42544
+ 42534 42545
* 42543 94
* 42538 17
+ 42547 42548
+ 42546 42549
* 2091 94
* 2099 17
+ 42551 42552
* 227 94
* 244 17
+ 42554 42555
+ 42553 42556
* 1186 210
* 1177 214
+ 42558 42559
* 42541 210
* 42536 214
+ 42561 42562
+ 42560 42563
* 227 210
* 244 214
+ 42565 42566
+ 42564 42567
+ 42557 42568
* 1177 94
* 1186 17
+ 42570 42571
* 42536 94
* 42541 17
+ 42573 42574
+ 42572 42575
* 244 94
* 227 17
+ 42577 42578
+ 42576 42579
+ 42569 42580
+ 42550 42581
* 42532 94
* 42530 17
+ 42583 42584
* 42543 210
* 42538 214
+ 42586 42587
+ 42585 42588
* 42538 94
* 42543 17
+ 42590 42591
+ 42589 42592
* 2099 94
* 2091 17
+ 42594 42595
+ 42596 42579
* 1177 210
* 1186 214
+ 42598 42599
* 42536 210
* 42541 214
+ 42601 42602
+ 42600 42603
* 244 210
* 227 214
+ 42605 42606
+ 42604 42607
+ 42597 42608
* 1186 94
* 1177 17
+ 42610 42611
* 42541 94
* 42536 17
+ 42613 42614
+ 42612 42615
+ 42616 42556
+ 42609 42617
+ 42593 42618
= 42582 42619
+ 42618 1
+ 42581 5
= 42621 42622
+ 42550 1
+ 42593 5
= 42624 42625
imp 42623 42626
imp 42620 42627
all 42628
+ 2087 2097
+ 42630 21999
* 42631 214
+ 2116 2112
+ 42633 21110
* 42634 94
+ 42632 42635
+ 2107 42535
+ 15116 42637
+ 42638 21999
* 42639 213
* 193 197
+ 42641 2089
+ 15112 42642
+ 42643 21110
* 42644 210
+ 42640 42645
+ 42636 42646
* 42644 214
* 42639 94
+ 42648 42649
+ 42647 42650
+ 42651 17
* 42634 214
* 42631 94
+ 42653 42654
* 42644 213
* 42639 210
+ 42656 42657
+ 42655 42658
* 42639 214
* 42644 94
+ 42660 42661
+ 42659 42662
* 42630 214
* 42633 94
+ 42664 42665
* 21999 214
* 21110 94
+ 42667 42668
+ 42666 42669
* 15116 213
* 15112 210
+ 42671 42672
* 42637 213
* 42642 210
+ 42674 42675
+ 42673 42676
* 21999 213
* 21110 210
+ 42678 42679
+ 42677 42680
+ 42670 42681
* 15112 214
* 15116 94
+ 42683 42684
* 42642 214
* 42637 94
+ 42686 42687
+ 42685 42688
* 21110 214
* 21999 94
+ 42690 42691
+ 42689 42692
+ 42682 42693
+ 42663 42694
= 42652 42695
+ 42694 1
= 42697 18
+ 42651 1
+ 42663 5
= 42699 42700
imp 42698 42701
imp 42696 42702
all 42703
all 42704
* 2092 210
* 2100 214
+ 42706 42707
* 2110 209
* 2119 213
+ 42709 42710
+ 42708 42711
* 2119 210
* 2110 214
+ 42713 42714
+ 42712 42715
+ 42716 17
* 2100 210
* 2092 214
+ 42718 42719
* 2119 209
* 2110 213
+ 42721 42722
+ 42720 42723
* 2110 210
* 2119 214
+ 42725 42726
+ 42724 42727
+ 42728 94
= 42717 42729
+ 42716 1
+ 42728 5
= 42731 42732
imp 458 42733
imp 42730 42734
all 42735
all 42736
all 42737
* 1343 513
+ 42739 2086
+ 42740 42633
* 42741 213
* 508 513
+ 42743 15210
+ 42744 42630
* 42745 210
+ 42742 42746
* 510 513
+ 42748 2106
+ 15180 42749
+ 42750 42633
* 42751 198
* 515 513
+ 42753 2094
+ 15175 42754
+ 42755 42630
* 42756 209
+ 42752 42757
+ 42747 42758
* 42756 213
* 42751 210
+ 42760 42761
+ 42759 42762
+ 42763 17
= 42764 456
+ 42763 1
= 42766 460
imp 458 42767
imp 42765 42768
all 42769
all 42770
all 42771
all 42772
spec 468 1084 2872
spec 42773 1101 42774
spec 42738 42407 42775
spec 42705 42433 42776
spec 42629 1109 42777
spec 42529 1092 42778
+ 1051 42432
+ 1066 42406
= 42780 42781
+ 1083 42424
+ 1100 42395
= 42783 42784
+ 42445 42465
+ 42485 42502
= 42786 42787
+ 22011 1
+ 22106 42510
= 42789 42790
+ 42465 1
+ 42446 42792
= 42793 42512
imp 42791 42794
imp 42788 42795
+ 42546 42569
+ 42589 42609
= 42797 42798
+ 42549 1
+ 42592 5
= 42800 42801
+ 42569 1
+ 42550 42803
+ 42609 5
+ 42593 42805
= 42804 42806
imp 42802 42807
imp 42799 42808
all 42809
* 42633 214
* 42630 94
+ 42811 42812
+ 42813 42692
* 15112 213
* 15116 210
+ 42815 42816
* 42642 213
* 42637 210
+ 42818 42819
+ 42817 42820
* 21110 213
* 21999 210
+ 42822 42823
+ 42821 42824
+ 42814 42825
+ 42647 42826
+ 42659 42682
= 42827 42828
+ 42650 1
= 42830 18
+ 42826 1
+ 42651 42832
+ 42659 17
+ 42682 5
+ 42834 42835
= 42833 42836
imp 42831 42837
imp 42829 42838
all 42839
all 42840
* 2096 210
* 2088 214
+ 42842 42843
* 2099 210
* 2091 214
+ 42845 42846
+ 42844 42847
* 2114 209
* 2105 213
+ 42849 42850
* 2117 209
* 2108 213
+ 42852 42853
+ 42851 42854
* 2099 209
* 2091 213
+ 42856 42857
+ 42855 42858
+ 42848 42859
+ 42712 42860
* 2088 210
* 2096 214
+ 42862 42863
* 2091 210
* 2099 214
+ 42865 42866
+ 42864 42867
* 2105 209
* 2114 213
+ 42869 42870
* 2108 209
* 2117 213
+ 42872 42873
+ 42871 42874
* 2091 209
* 2099 213
+ 42876 42877
+ 42875 42878
+ 42868 42879
+ 42724 42880
= 42861 42881
+ 42712 94
+ 42860 1
+ 42883 42884
+ 42724 17
+ 42880 5
+ 42886 42887
= 42885 42888
imp 458 42889
imp 42882 42890
all 42891
all 42892
all 42893
+ 42759 214
* 42745 213
* 42741 210
+ 42896 42897
* 42756 198
* 42751 209
+ 42899 42900
+ 42898 42901
* 42740 213
* 42744 210
+ 42903 42904
* 42633 213
* 42630 210
+ 42906 42907
+ 42905 42908
* 15180 198
* 15175 209
+ 42910 42911
* 42749 198
* 42754 209
+ 42913 42914
+ 42912 42915
* 42633 198
* 42630 209
+ 42917 42918
+ 42916 42919
+ 42909 42920
+ 42902 42921
= 42895 42922
+ 42759 94
+ 42924 848
+ 42902 17
+ 42921 5
+ 42926 42927
= 42925 42928
imp 458 42929
imp 42923 42930
all 42931
all 42932
all 42933
all 42934
* 1345 515
+ 42936 42739
+ 42937 2096
* 42938 209
* 1343 515
+ 42940 16375
+ 42941 2088
* 42942 213
+ 42939 42943
* 508 515
+ 42945 42748
+ 15216 42946
+ 42947 2096
* 42948 194
* 510 515
+ 42950 42743
+ 15211 42951
+ 42952 2088
* 42953 198
+ 42949 42954
+ 42944 42955
+ 42956 214
* 42942 209
* 42938 213
+ 42958 42959
* 42953 194
* 42948 198
+ 42961 42962
+ 42960 42963
+ 42964 210
= 42957 42965
+ 42956 94
+ 42967 848
+ 42964 17
+ 42969 851
= 42968 42970
imp 458 42971
imp 42966 42972
all 42973
all 42974
all 42975
all 42976
all 42977
* 1340 510
+ 42979 42936
+ 42980 42744
* 42981 198
* 1345 510
+ 42983 16407
+ 42984 42740
* 42985 209
+ 42982 42986
* 1343 510
+ 42988 42945
+ 15257 42989
+ 42990 42744
* 42991 197
* 508 510
+ 42993 42940
+ 16376 42994
+ 42995 42740
* 42996 194
+ 42992 42997
+ 42987 42998
+ 42999 214
= 43000 845
+ 42999 94
+ 43002 848
= 43003 852
imp 458 43004
imp 43001 43005
all 43006
all 43007
all 43008
all 43009
all 43010
all 43011
spec 862 1083 2872
spec 43012 1100 43013
spec 42978 42395 43014
spec 42935 42424 43015
spec 42894 1051 43016
spec 42841 1066 43017
spec 42810 42406 43018
spec 42796 42432 43019
+ 1082 42423
+ 1099 42394
= 43021 43022
+ 1079 42412
+ 1096 42383
= 43024 43025
+ 42441 42453
+ 42481 42490
= 43027 43028
+ 42444 1
+ 42484 42501
= 43030 43031
+ 42453 1
+ 42445 43033
= 43034 42787
imp 43032 43035
imp 43029 43036
+ 42534 42557
+ 42585 42597
= 43038 43039
+ 42545 1
+ 42588 5
= 43041 43042
+ 42557 1
+ 42546 43044
+ 42597 5
+ 42589 43046
= 43045 43047
imp 43043 43048
imp 43040 43049
all 43050
+ 42636 42814
+ 42655 42670
= 43052 43053
+ 42646 1
= 43055 18
+ 42814 1
+ 42647 43057
+ 42655 17
+ 42670 5
+ 43059 43060
= 43058 43061
imp 43056 43062
imp 43054 43063
all 43064
all 43065
+ 42708 42848
+ 42720 42868
= 43067 43068
+ 42708 94
+ 42848 1
+ 43070 43071
+ 42720 17
+ 42868 5
+ 43073 43074
= 43072 43075
imp 458 43076
imp 43069 43077
all 43078
all 43079
all 43080
+ 42747 214
+ 42898 42909
= 43082 43083
+ 42747 94
+ 43085 848
+ 42898 17
+ 42909 5
+ 43087 43088
= 43086 43089
imp 458 43090
imp 43084 43091
all 43092
all 43093
all 43094
all 43095
+ 42944 214
+ 42960 210
= 43097 43098
+ 42944 94
+ 43100 848
+ 42960 17
+ 43102 851
= 43101 43103
imp 458 43104
imp 43099 43105
all 43106
all 43107
all 43108
all 43109
all 43110
+ 42987 214
= 43112 845
+ 42987 94
+ 43114 848
= 43115 852
imp 458 43116
imp 43113 43117
all 43118
all 43119
all 43120
all 43121
all 43122
all 43123
spec 862 1079 2872
spec 43124 1096 43125
spec 43111 42383 43126
spec 43096 42412 43127
spec 43081 1082 43128
spec 43066 1099 43129
spec 43051 42394 43130
spec 43037 42423 43131
* 22000 1
+ 42439 43133
* 21110 1
+ 42447 43135
* 21086 1
+ 42450 43137
+ 43136 43138
+ 43134 43139
* 21996 1
+ 42479 43141
* 21999 1
+ 42487 43143
* 21084 1
+ 42473 43145
+ 43144 43146
+ 43142 43147
= 43140 43148
* 42530 5
* 42532 1
+ 43150 43151
* 2091 5
* 2099 1
+ 43153 43154
+ 43155 42379
+ 43152 43156
* 42532 5
* 42530 1
+ 43158 43159
* 2099 5
* 2091 1
+ 43161 43162
+ 43163 42411
+ 43160 43164
= 43157 43165
all 43166
+ 42630 17
* 43168 5
* 42634 1
+ 43169 43170
* 42633 5
* 42630 1
+ 43172 43173
+ 42448 67
+ 43174 43175
+ 43171 43176
* 42634 5
* 43168 1
+ 43178 43179
* 42630 5
* 42633 1
+ 43181 43182
+ 66 43135
+ 43183 43184
+ 43180 43185
= 43177 43186
all 43187
all 43188
+ 2088 17
* 43190 5
+ 2096 94
* 43192 1
+ 43191 43193
* 2096 5
* 2088 1
+ 43195 43196
+ 43197 868
+ 43194 43198
* 43192 5
* 43190 1
+ 43200 43201
* 2088 5
* 2096 1
+ 43203 43204
+ 43205 875
+ 43202 43206
= 43199 43207
all 43208
all 43209
all 43210
+ 42740 17
* 43212 5
+ 43213 865
* 42740 1
+ 598 43215
+ 43216 868
+ 43214 43217
* 43212 1
+ 871 43219
* 42740 5
+ 43221 604
+ 43222 875
+ 43220 43223
= 43218 43224
all 43225
all 43226
all 43227
all 43228
spec 883 227 2872
spec 43229 244 43230
spec 43211 247 43231
spec 43189 230 43232
spec 43167 5 43233
spec 43149 1 43234
mp 43026 43132 43235
* 22006 1
+ 42442 43237
* 17950 1
+ 42454 43239
* 21231 1
+ 42457 43241
+ 43240 43242
+ 42461 43137
+ 43243 43244
+ 43238 43245
* 22009 1
+ 42482 43247
* 17954 1
+ 42491 43249
* 22004 1
+ 42494 43251
+ 43250 43252
+ 42498 43145
+ 43253 43254
+ 43248 43255
= 43246 43256
* 42538 5
* 42543 1
+ 43258 43259
* 1186 5
* 1177 1
+ 43261 43262
* 42541 5
* 42536 1
+ 43264 43265
+ 43263 43266
+ 43267 42379
+ 43260 43268
* 42543 5
* 42538 1
+ 43270 43271
* 1177 5
* 1186 1
+ 43273 43274
* 42536 5
* 42541 1
+ 43276 43277
+ 43275 43278
+ 43279 42411
+ 43272 43280
= 43269 43281
all 43282
+ 42638 17
* 43284 5
* 42644 1
+ 43285 43286
* 15112 5
* 15116 1
+ 43288 43289
* 42642 5
* 42637 1
+ 43291 43292
+ 43290 43293
+ 43294 43175
+ 43287 43295
* 42644 5
* 43284 1
+ 43297 43298
* 15116 5
* 15112 1
+ 43300 43301
* 42637 5
* 42642 1
+ 43303 43304
+ 43302 43305
+ 43306 43184
+ 43299 43307
= 43296 43308
all 43309
all 43310
+ 2109 17
* 43312 5
+ 2118 94
* 43314 1
+ 43313 43315
* 2114 5
* 2105 1
+ 43317 43318
* 2117 5
* 2108 1
+ 43320 43321
+ 43319 43322
+ 43323 868
+ 43316 43324
* 43314 5
* 43312 1
+ 43326 43327
* 2105 5
* 2114 1
+ 43329 43330
* 2108 5
* 2117 1
+ 43332 43333
+ 43331 43334
+ 43335 875
+ 43328 43336
= 43325 43337
all 43338
all 43339
all 43340
+ 42750 17
* 43342 5
+ 15175 214
+ 43344 94
* 43345 1
+ 43343 43346
* 15175 5
* 15180 1
+ 43348 43349
* 42749 1
+ 598 43351
+ 43350 43352
+ 43353 868
+ 43347 43354
* 43345 5
* 43342 1
+ 43356 43357
* 15180 5
* 15175 1
+ 43359 43360
* 42749 5
+ 43362 604
+ 43361 43363
+ 43364 875
+ 43358 43365
= 43355 43366
all 43367
all 43368
all 43369
all 43370
+ 15216 210
+ 43372 17
* 43373 5
+ 15211 214
+ 43375 94
* 43376 1
+ 43374 43377
* 15211 5
* 15216 1
+ 43379 43380
+ 43381 600
+ 43382 868
+ 43378 43383
* 43376 5
* 43373 1
+ 43385 43386
* 15216 5
* 15211 1
+ 43388 43389
+ 43390 605
+ 43391 875
+ 43387 43392
= 43384 43393
all 43394
all 43395
all 43396
all 43397
all 43398
+ 15257 210
+ 43400 17
* 43401 5
+ 43402 888
* 15257 1
+ 618 43404
+ 43405 600
+ 43406 868
+ 43403 43407
* 43401 1
+ 893 43409
* 15257 5
+ 43411 610
+ 43412 605
+ 43413 875
+ 43410 43414
= 43408 43415
all 43416
all 43417
all 43418
all 43419
all 43420
all 43421
spec 906 234 2872
spec 43422 251 43423
spec 43399 237 43424
spec 43371 254 43425
spec 43341 247 43426
spec 43311 230 43427
spec 43283 94 43428
spec 43257 17 43429
mp 43023 43236 43430
mp 42785 43020 43431
= 42781 42780
+ 22106 1
+ 22011 42476
= 43434 43435
= 43435 43434
imp 43436 43437
+ 42592 1
+ 42549 5
= 43439 43440
= 43440 43439
imp 43441 43442
all 43443
+ 42662 1
= 43445 18
= 18 43445
imp 43446 43447
all 43448
all 43449
spec 912 1066 2872
spec 43450 1051 43451
spec 43444 42432 43452
spec 43438 42406 43453
+ 22104 43237
+ 42503 43239
+ 42506 43241
+ 43456 43457
+ 43458 43138
+ 43455 43459
+ 22007 43247
+ 42466 43249
+ 42469 43251
+ 43462 43463
+ 43464 43146
+ 43461 43465
= 43460 43466
spec 43283 5 43428
spec 43467 1 43468
mp 43433 43454 43469
mp 42782 43432 43470
mp 42438 42779 43471
+ 42379 42386
+ 43473 42389
+ 42393 42398
+ 43475 42401
+ 43474 43476
+ 43477 1092
+ 42411 42415
+ 43479 42418
+ 42422 42427
+ 43481 42430
+ 43480 43482
+ 43483 1109
= 43478 43484
+ 42407 43483
+ 42433 43477
= 43486 43487
+ 42449 42456
+ 43489 42459
+ 42463 42468
+ 43491 42471
+ 43490 43492
+ 42511 43493
+ 42489 42493
+ 43495 42496
+ 42500 42505
+ 43497 42508
+ 43496 43498
+ 42477 43499
= 43494 43500
+ 43499 1
+ 43493 42522
= 43502 43503
imp 43504 42524
imp 43501 43505
+ 42553 42560
+ 43507 42563
+ 42567 42572
+ 43509 42575
+ 43508 43510
+ 42618 43511
+ 42596 42600
+ 43513 42603
+ 42607 42612
+ 43515 42615
+ 43514 43516
+ 42581 43517
= 43512 43518
+ 43517 1
+ 43511 5
= 43520 43521
imp 43522 42623
imp 43519 43523
all 43524
+ 42694 17
* 15116 214
* 15112 94
+ 43527 43528
* 42637 214
* 42642 94
+ 43530 43531
+ 43529 43532
+ 43533 42669
+ 42826 43534
+ 42666 42673
+ 43536 42676
+ 42680 42685
+ 43538 42688
+ 43537 43539
+ 43535 43540
= 43526 43541
+ 43540 1
= 43543 18
+ 43535 5
= 42697 43545
imp 43544 43546
imp 43542 43547
all 43548
all 43549
* 2114 210
* 2105 214
+ 43551 43552
* 2117 210
* 2108 214
+ 43554 43555
+ 43553 43556
+ 43557 42847
+ 42880 43558
+ 43559 17
* 2105 210
* 2114 214
+ 43561 43562
* 2108 210
* 2117 214
+ 43564 43565
+ 43563 43566
+ 43567 42867
+ 42860 43568
+ 43569 94
= 43560 43570
+ 43559 1
+ 43569 5
= 43572 43573
imp 458 43574
imp 43571 43575
all 43576
all 43577
all 43578
* 15175 213
* 15180 210
+ 43580 43581
* 42754 213
* 42749 210
+ 43583 43584
+ 43582 43585
* 42630 213
* 42633 210
+ 43587 43588
+ 43586 43589
+ 42921 43590
+ 43591 17
= 43592 456
+ 43591 1
= 43594 460
imp 458 43595
imp 43593 43596
all 43597
all 43598
all 43599
all 43600
spec 468 42407 2872
spec 43601 42433 43602
spec 43579 43477 43603
spec 43550 43483 43604
spec 43525 1109 43605
spec 43506 1092 43606
+ 42505 1
+ 43608 42452
+ 42502 43609
+ 43610 43493
+ 43497 1
+ 43496 43612
+ 42477 43613
= 43611 43614
+ 42612 1
+ 43616 42556
+ 42609 43617
+ 43509 5
+ 43508 43619
+ 43618 43620
+ 42572 5
+ 43622 42579
+ 42569 43623
+ 43515 1
+ 43514 43625
+ 43624 43626
= 43621 43627
all 43628
+ 25 42692
+ 42682 43630
+ 42813 42817
+ 43632 42820
+ 42824 43529
+ 43634 5
+ 43633 43635
+ 43631 43636
+ 43529 5
+ 43638 42669
+ 42826 43639
+ 42680 17
+ 43641 1
+ 43537 43642
+ 43640 43643
= 43637 43644
all 43645
all 43646
+ 25 42847
+ 42880 43648
+ 42844 42851
+ 43650 42854
+ 42858 94
+ 43652 5
+ 43651 43653
+ 43649 43654
+ 927 42867
+ 42860 43656
+ 42864 42871
+ 43658 42874
+ 42878 17
+ 43660 1
+ 43659 43661
+ 43657 43662
= 43655 43663
all 43664
all 43665
all 43666
+ 42916 214
+ 42909 43668
+ 25 43589
+ 43669 43670
* 42744 213
* 42740 210
+ 43672 43673
* 15175 198
* 15180 209
+ 43675 43676
+ 43674 43677
* 42754 198
* 42749 209
+ 43679 43680
+ 43678 43681
* 42630 198
* 42633 209
+ 43683 43684
+ 43685 94
+ 43686 5
+ 43682 43687
+ 43671 43688
+ 43674 43589
+ 43677 43681
+ 43691 43685
+ 43690 43692
+ 927 42908
+ 43693 43694
+ 42905 42912
+ 43696 42915
+ 43697 932
+ 43695 43698
= 43689 43699
all 43700
all 43701
all 43702
all 43703
* 42937 209
* 42941 213
+ 43705 43706
* 2096 209
* 2088 213
+ 43708 43709
+ 43707 43710
* 15216 194
* 15211 198
+ 43712 43713
* 42946 194
* 42951 198
+ 43715 43716
+ 43714 43717
+ 43718 214
+ 43711 43719
* 2088 209
* 2096 213
+ 43721 43722
+ 25 43723
+ 43720 43724
* 42941 209
* 42937 213
+ 43726 43727
* 15211 194
* 15216 198
+ 43729 43730
+ 43728 43731
* 42951 194
* 42946 198
+ 43733 43734
+ 43732 43735
+ 43736 921
+ 43725 43737
+ 43728 43723
+ 43731 43735
+ 43740 210
+ 43739 43741
+ 927 43710
+ 43742 43743
+ 43707 43714
+ 43745 43717
+ 43746 932
+ 43744 43747
= 43738 43748
all 43749
all 43750
all 43751
all 43752
all 43753
* 42980 198
* 42984 209
+ 43755 43756
* 42744 198
* 42740 209
+ 43758 43759
+ 43757 43760
* 15257 197
* 16376 194
+ 43762 43763
* 42989 197
* 42994 194
+ 43765 43766
+ 43764 43767
+ 43768 214
+ 43761 43769
* 42740 198
* 42744 209
+ 43771 43772
+ 25 43773
+ 43770 43774
* 42984 198
* 42980 209
+ 43776 43777
* 16376 197
* 15257 194
+ 43779 43780
+ 43778 43781
+ 43782 213
+ 43783 921
+ 43775 43784
+ 43778 43773
+ 43781 213
+ 43787 210
+ 43786 43788
+ 927 43760
+ 43789 43790
+ 43757 43764
+ 43792 43767
+ 43793 932
+ 43791 43794
= 43785 43795
all 43796
all 43797
all 43798
all 43799
all 43800
all 43801
* 1338 508
+ 43803 42979
* 43804 194
* 1340 508
+ 43806 16442
* 43807 198
+ 43805 43808
* 42941 194
* 42937 198
+ 43810 43811
+ 43809 43812
* 16403 193
* 16408 197
+ 43814 43815
+ 43816 209
+ 43817 214
+ 43813 43818
* 42937 194
* 42941 198
+ 43820 43821
+ 25 43822
+ 43819 43823
* 43807 194
* 43804 198
+ 43825 43826
* 16408 193
* 16403 197
+ 43828 43829
+ 43827 43830
+ 43831 213
+ 43832 921
+ 43824 43833
+ 43827 43822
+ 43830 213
+ 43836 210
+ 43835 43837
+ 927 43812
+ 43838 43839
+ 43809 43816
+ 43841 209
+ 43842 932
+ 43840 43843
= 43834 43844
all 43845
all 43846
all 43847
all 43848
all 43849
all 43850
all 43851
* 2600 1343
+ 43853 43803
* 43854 197
* 1338 1343
+ 43856 16484
* 43857 194
+ 43855 43858
* 42984 197
* 42980 194
+ 43860 43861
+ 43859 43862
* 16438 513
* 16443 193
+ 43864 43865
+ 43866 209
+ 43867 214
+ 43863 43868
* 42980 197
* 42984 194
+ 43870 43871
+ 25 43872
+ 43869 43873
* 43857 197
* 43854 194
+ 43875 43876
+ 43877 198
+ 43878 213
+ 43879 921
+ 43874 43880
+ 43877 43872
+ 43882 925
+ 927 43862
+ 43883 43884
+ 43859 43866
+ 43886 209
+ 43887 932
+ 43885 43888
= 43881 43889
all 43890
all 43891
all 43892
all 43893
all 43894
all 43895
all 43896
all 43897
* 2598 1345
+ 43899 43853
* 43900 193
* 2600 1345
* 2598 1343
+ 43902 43903
* 43904 197
+ 43901 43905
* 43807 193
* 43804 197
+ 43907 43908
+ 43906 43909
+ 43910 915
* 43804 193
* 43807 197
+ 43912 43913
+ 25 43914
+ 43911 43915
* 43904 193
* 43900 197
+ 43917 43918
+ 43919 198
+ 43920 213
+ 43921 921
+ 43916 43922
+ 43919 43914
+ 43924 925
+ 927 43909
+ 43925 43926
+ 43906 194
+ 43928 209
+ 43929 932
+ 43927 43930
= 43923 43931
all 43932
all 43933
all 43934
all 43935
all 43936
all 43937
all 43938
all 43939
all 43940
* 2595 1340
+ 43942 43899
* 43943 513
* 2598 1340
* 2595 1345
+ 43945 43946
* 43947 193
+ 43944 43948
+ 43949 197
+ 43950 915
* 43854 513
* 43857 193
+ 43952 43953
+ 25 43954
+ 43951 43955
* 43947 513
* 43943 193
+ 43957 43958
+ 43959 198
+ 43960 213
+ 43961 921
+ 43956 43962
+ 43959 43954
+ 43964 925
+ 43965 928
+ 43949 194
+ 43967 209
+ 43968 932
+ 43966 43969
= 43963 43970
all 43971
all 43972
all 43973
all 43974
all 43975
all 43976
all 43977
all 43978
all 43979
all 43980
* 2593 1338
+ 43982 43942
* 43983 515
* 2595 1338
* 2593 1340
+ 43985 43986
* 43987 513
+ 43984 43988
+ 43989 197
+ 43990 915
+ 43991 917
* 43987 515
* 43983 513
+ 43993 43994
+ 43995 198
+ 43996 213
+ 43997 921
+ 43992 43998
+ 43995 193
+ 44000 925
+ 44001 928
+ 43989 194
+ 44003 209
+ 44004 932
+ 44002 44005
= 43999 44006
all 44007
all 44008
all 44009
all 44010
all 44011
all 44012
all 44013
all 44014
all 44015
all 44016
all 44017
* 3351 2600
+ 44019 43982
* 44020 510
* 2593 2600
* 3351 1338
+ 44022 44023
* 44024 515
+ 44021 44025
+ 44026 197
+ 44027 915
+ 44028 917
+ 44029 922
+ 44026 194
+ 44031 209
+ 44032 932
+ 929 44033
= 44030 44034
all 44035
all 44036
all 44037
all 44038
all 44039
all 44040
all 44041
all 44042
all 44043
all 44044
all 44045
all 44046
spec 948 42379 2872
spec 44047 42411 44048
spec 44018 42405 44049
spec 43981 42382 44050
spec 43941 42386 44051
spec 43898 42415 44052
spec 43852 42389 44053
spec 43802 42418 44054
spec 43754 42422 44055
spec 43704 42393 44056
spec 43667 42427 44057
spec 43647 42398 44058
spec 43629 42430 44059
spec 43615 42401 44060
mp 43488 43607 44061
+ 43473 42398
+ 42389 42382
+ 44063 44064
+ 42401 42393
+ 44066 42405
+ 44065 44067
+ 44068 1092
+ 43479 42427
+ 42418 42405
+ 44070 44071
+ 42430 42422
+ 44073 42382
+ 44072 44074
+ 44075 1109
= 44069 44076
+ 43477 44075
+ 43483 44068
= 44078 44079
+ 43489 42468
+ 42459 42452
+ 44081 44082
+ 42471 42463
+ 44084 42475
+ 44083 44085
+ 43499 44086
+ 43495 42505
+ 42496 42475
+ 44088 44089
+ 42508 42500
+ 44091 42452
+ 44090 44092
+ 43493 44093
= 44087 44094
+ 44093 1
+ 44086 42522
= 44096 44097
imp 44098 43504
imp 44095 44099
+ 43507 42572
+ 42563 42556
+ 44101 44102
+ 42575 42567
+ 44104 42579
+ 44103 44105
+ 43517 44106
+ 43513 42612
+ 42603 42579
+ 44108 44109
+ 42615 42607
+ 44111 42556
+ 44110 44112
+ 43511 44113
= 44107 44114
+ 44113 1
+ 44106 5
= 44116 44117
imp 44118 43522
imp 44115 44119
all 44120
+ 43540 17
+ 43634 43532
+ 43633 44123
+ 43536 42685
+ 42676 42669
+ 44125 44126
+ 42688 42680
+ 44128 42692
+ 44127 44129
+ 44124 44130
= 44122 44131
+ 44130 1
= 44133 18
+ 44124 5
= 43543 44135
imp 44134 44136
imp 44132 44137
all 44138
all 44139
+ 42878 43553
+ 44141 43556
+ 43659 44142
+ 44143 17
+ 42858 43563
+ 44145 43566
+ 43651 44146
+ 44147 94
= 44144 44148
+ 44143 1
+ 44147 5
= 44150 44151
imp 458 44152
imp 44149 44153
all 44154
all 44155
all 44156
+ 42919 43582
+ 44158 43585
+ 43697 44159
+ 44160 17
= 44161 456
+ 44160 1
= 44163 460
imp 458 44164
imp 44162 44165
all 44166
all 44167
all 44168
all 44169
spec 468 43477 2872
spec 44170 43483 44171
spec 44157 44068 44172
spec 44140 44075 44173
spec 44121 1109 44174
spec 44100 1092 44175
+ 44068 43483
+ 44075 43477
= 44177 44178
+ 44086 43499
= 44096 44180
+ 1 44093
= 44087 44182
imp 44181 44183
+ 5 44106
+ 1 44113
= 44185 44186
imp 44118 44187
all 44188
+ 1 44130
= 647 44190
imp 44134 44191
all 44192
all 44193
spec 653 44068 2872
spec 44194 44075 44195
spec 44189 43477 44196
spec 44184 43483 44197
+ 1 42500
+ 44199 42452
+ 44090 44200
+ 44201 43493
+ 44086 43613
= 44202 44203
+ 1 42607
+ 44205 42556
+ 44110 44206
+ 44207 43620
+ 5 42567
+ 44209 42579
+ 44103 44210
+ 44211 43626
= 44208 44212
all 44213
+ 43536 17
+ 44215 44126
+ 1 42680
+ 44217 42692
+ 44216 44218
+ 44219 43636
+ 43632 43529
+ 42820 42692
+ 44221 44222
+ 5 42824
+ 44224 42669
+ 44223 44225
+ 44226 43643
= 44220 44227
all 44228
all 44229
+ 43658 17
+ 42874 42867
+ 44231 44232
+ 1 42878
+ 44234 42847
+ 44233 44235
+ 44236 43654
+ 43650 94
+ 42854 42847
+ 44238 44239
+ 5 42858
+ 44241 42867
+ 44240 44242
+ 44243 43662
= 44237 44244
all 44245
all 44246
all 44247
+ 43696 17
+ 42915 42908
+ 44249 44250
+ 954 43589
+ 44251 44252
+ 44253 43688
+ 43678 94
+ 43681 43589
+ 44255 44256
+ 5 43685
+ 44258 42908
+ 44257 44259
+ 44260 43698
= 44254 44261
all 44262
all 44263
all 44264
all 44265
+ 43745 17
+ 43717 43710
+ 44267 44268
+ 954 43723
+ 44269 44270
+ 44271 43737
+ 43732 94
+ 43735 43723
+ 44273 44274
+ 964 43710
+ 44275 44276
+ 44277 43747
= 44272 44278
all 44279
all 44280
all 44281
all 44282
all 44283
+ 43792 17
+ 43767 213
+ 44285 44286
+ 954 43773
+ 44287 44288
* 42994 197
* 42989 194
+ 44290 44291
+ 43782 44292
+ 44293 921
+ 44289 44294
+ 43782 94
+ 44292 43773
+ 44296 44297
+ 44298 965
+ 44299 43794
= 44295 44300
all 44301
all 44302
all 44303
all 44304
all 44305
all 44306
+ 43841 17
* 1345 508
+ 44309 42988
* 44310 193
* 1343 508
+ 44312 42983
* 44313 197
+ 44311 44314
+ 44315 213
+ 44308 44316
+ 44317 955
* 44313 193
* 44310 197
+ 44319 44320
+ 43831 44321
+ 44322 921
+ 44318 44323
+ 43831 94
+ 44321 209
+ 44325 44326
+ 44327 965
+ 43841 44315
+ 44329 932
+ 44328 44330
= 44324 44331
all 44332
all 44333
all 44334
all 44335
all 44336
all 44337
all 44338
+ 43886 17
* 1340 1343
+ 44341 44309
* 44342 513
* 1345 1343
+ 44344 43806
* 44345 193
+ 44343 44346
+ 44347 213
+ 44340 44348
+ 44349 955
* 16443 513
* 16438 193
+ 44351 44352
+ 43877 44353
+ 44354 198
+ 44355 921
+ 44350 44356
+ 44354 94
+ 44358 962
+ 44359 965
+ 43886 44347
+ 44361 932
+ 44360 44362
= 44357 44363
all 44364
all 44365
all 44366
all 44367
all 44368
all 44369
all 44370
all 44371
* 16480 515
* 16485 513
+ 44373 44374
+ 43906 44375
+ 44376 17
+ 44377 952
+ 44378 955
* 16485 515
* 16480 513
+ 44380 44381
+ 43919 44382
+ 44383 198
+ 44384 921
+ 44379 44385
+ 44383 94
+ 44387 962
+ 44388 965
+ 44376 194
+ 44390 932
+ 44389 44391
= 44386 44392
all 44393
all 44394
all 44395
all 44396
all 44397
all 44398
all 44399
all 44400
all 44401
* 16522 510
+ 43903 16474
* 44404 515
+ 44403 44405
+ 43949 44406
+ 44407 17
+ 44408 952
+ 44409 955
+ 43959 197
+ 44411 198
+ 44412 921
+ 44410 44413
+ 44411 94
+ 44415 962
+ 44416 965
+ 44407 194
+ 44418 932
+ 44417 44419
= 44414 44420
all 44421
all 44422
all 44423
all 44424
all 44425
all 44426
all 44427
all 44428
all 44429
all 44430
+ 43989 193
+ 44432 17
+ 44433 952
+ 44434 955
+ 43995 197
+ 44436 198
+ 44437 921
+ 44435 44438
+ 44436 94
+ 44440 962
+ 44441 965
+ 44432 194
+ 44443 932
+ 44442 44444
= 44439 44445
all 44446
all 44447
all 44448
all 44449
all 44450
all 44451
all 44452
all 44453
all 44454
all 44455
all 44456
+ 44026 193
+ 44458 17
+ 44459 952
+ 44460 955
+ 44461 959
+ 44458 194
+ 44463 932
+ 966 44464
= 44462 44465
all 44466
all 44467
all 44468
all 44469
all 44470
all 44471
all 44472
all 44473
all 44474
all 44475
all 44476
all 44477
spec 983 42379 2872
spec 44478 42411 44479
spec 44457 42386 44480
spec 44431 42415 44481
spec 44402 42389 44482
spec 44372 42418 44483
spec 44339 42405 44484
spec 44307 42382 44485
spec 44284 42422 44486
spec 44266 42393 44487
spec 44248 42427 44488
spec 44230 42398 44489
spec 44214 42430 44490
spec 44204 42401 44491
mp 44179 44198 44492
mp 44080 44176 44493
+ 1109 44075
+ 1092 44068
= 44495 44496
+ 42522 1
* 193 19069
* 513 19092
+ 44499 44500
* 194 18388
* 197 18404
+ 44502 44503
+ 44501 44504
+ 44505 22018
+ 44506 44093
= 44498 44507
+ 44093 44506
+ 1 42522
= 44509 44510
imp 44508 44511
* 515 291
* 513 305
+ 44513 44514
* 193 283
* 197 297
+ 44516 44517
+ 44515 44518
* 197 291
* 193 305
+ 44520 44521
+ 44519 44522
+ 44523 1
* 513 291
* 515 305
+ 44525 44526
* 197 283
* 193 297
+ 44528 44529
+ 44527 44530
* 193 291
* 197 305
+ 44532 44533
+ 44531 44534
+ 44535 5
= 44524 44536
+ 5 44535
+ 1 44523
= 44538 44539
imp 44537 44540
all 44541
+ 17627 21087
+ 44543 18402
* 510 44544
+ 17910 21207
+ 44546 18386
* 515 44547
+ 44545 44548
+ 21084 18402
* 513 44550
+ 21086 18386
* 193 44552
+ 44551 44553
+ 44549 44554
* 193 44544
* 513 44547
+ 44556 44557
+ 44555 44558
+ 44559 1
= 44560 18
+ 1 44559
= 647 44562
imp 44561 44563
all 44564
all 44565
spec 653 1109 2872
spec 44566 1092 44567
spec 44542 44068 44568
spec 44512 44075 44569
+ 1073 44074
+ 1058 44067
= 44571 44572
+ 1108 44072
+ 1091 44065
= 44574 44575
+ 42521 44083
+ 44505 44090
= 44577 44578
+ 22113 1
+ 22018 44092
= 44580 44581
+ 44083 1
+ 42522 44583
= 44584 44507
imp 44582 44585
imp 44579 44586
+ 44519 44103
+ 44531 44110
= 44588 44589
+ 44522 1
+ 44534 5
= 44591 44592
+ 44103 1
+ 44523 44594
+ 44110 5
+ 44535 44596
= 44595 44597
imp 44593 44598
imp 44590 44599
all 44600
+ 44555 44223
* 515 44544
* 510 44547
+ 44603 44604
* 193 44550
* 513 44552
+ 44606 44607
+ 44605 44608
+ 44609 44127
= 44602 44610
+ 44558 1
= 44612 18
+ 44223 1
+ 44559 44614
+ 44609 17
+ 44127 5
+ 44616 44617
= 44615 44618
imp 44613 44619
imp 44611 44620
all 44621
all 44622
* 508 239
* 510 256
+ 44624 44625
* 515 231
* 513 248
+ 44627 44628
+ 44626 44629
+ 43650 43563
+ 44631 44239
+ 44630 44632
* 510 239
* 508 256
+ 44634 44635
* 513 231
* 515 248
+ 44637 44638
+ 44636 44639
+ 43658 43553
+ 44641 44232
+ 44640 44642
= 44633 44643
+ 44630 94
+ 44632 1
+ 44645 44646
+ 44640 17
+ 44642 5
+ 44648 44649
= 44647 44650
imp 458 44651
imp 44644 44652
all 44653
all 44654
all 44655
* 1343 22009
* 508 22006
+ 44657 44658
* 510 21996
* 515 22000
+ 44660 44661
+ 44659 44662
+ 44663 214
* 508 22009
* 1343 22006
+ 44665 44666
* 515 21996
* 510 22000
+ 44668 44669
+ 44667 44670
+ 43696 43582
+ 44672 44250
+ 44671 44673
= 44664 44674
+ 44663 94
+ 44676 848
+ 44671 17
+ 44673 5
+ 44678 44679
= 44677 44680
imp 458 44681
imp 44675 44682
all 44683
all 44684
all 44685
all 44686
* 1345 42538
* 1343 42543
+ 44688 44689
* 508 42530
* 510 42532
+ 44691 44692
+ 44690 44693
+ 44694 214
* 1343 42538
* 1345 42543
+ 44696 44697
* 510 42530
* 508 42532
+ 44699 44700
+ 44698 44701
+ 44702 210
= 44695 44703
+ 44694 94
+ 44705 848
+ 44702 17
+ 44707 851
= 44706 44708
imp 458 44709
imp 44704 44710
all 44711
all 44712
all 44713
all 44714
all 44715
* 1340 42639
* 1345 42644
+ 44717 44718
* 1343 42631
* 508 42634
+ 44720 44721
+ 44719 44722
+ 44723 214
= 44724 845
+ 44723 94
+ 44726 848
= 44727 852
imp 458 44728
imp 44725 44729
all 44730
all 44731
all 44732
all 44733
all 44734
all 44735
spec 862 1108 2872
spec 44736 1091 44737
spec 44716 44065 44738
spec 44687 44072 44739
spec 44656 1073 44740
spec 44623 1058 44741
spec 44601 44067 44742
spec 44587 44074 44743
+ 1107 44071
+ 1090 44064
= 44745 44746
+ 1104 44070
+ 1087 44063
= 44748 44749
+ 42517 44081
+ 44501 44088
= 44751 44752
+ 42520 1
+ 44504 44089
= 44754 44755
+ 44081 1
+ 42521 44757
= 44758 44578
imp 44756 44759
imp 44753 44760
+ 44515 44101
+ 44527 44108
= 44762 44763
+ 44518 1
+ 44530 5
= 44765 44766
+ 44101 1
+ 44519 44768
+ 44108 5
+ 44531 44770
= 44769 44771
imp 44767 44772
imp 44764 44773
all 44774
+ 44549 44221
+ 44605 44125
= 44776 44777
+ 44554 1
= 44779 18
+ 44221 1
+ 44555 44781
+ 44605 17
+ 44125 5
+ 44783 44784
= 44782 44785
imp 44780 44786
imp 44778 44787
all 44788
all 44789
+ 44626 44631
+ 44636 44641
= 44791 44792
+ 44626 94
+ 44631 1
+ 44794 44795
+ 44636 17
+ 44641 5
+ 44797 44798
= 44796 44799
imp 458 44800
imp 44793 44801
all 44802
all 44803
all 44804
+ 44659 214
+ 44667 44672
= 44806 44807
+ 44659 94
+ 44809 848
+ 44667 17
+ 44672 5
+ 44811 44812
= 44810 44813
imp 458 44814
imp 44808 44815
all 44816
all 44817
all 44818
all 44819
+ 44690 214
+ 44698 210
= 44821 44822
+ 44690 94
+ 44824 848
+ 44698 17
+ 44826 851
= 44825 44827
imp 458 44828
imp 44823 44829
all 44830
all 44831
all 44832
all 44833
all 44834
+ 44719 214
= 44836 845
+ 44719 94
+ 44838 848
= 44839 852
imp 458 44840
imp 44837 44841
all 44842
all 44843
all 44844
all 44845
all 44846
all 44847
spec 862 1104 2872
spec 44848 1087 44849
spec 44835 44063 44850
spec 44820 44070 44851
spec 44805 1107 44852
spec 44790 1090 44853
spec 44775 44064 44854
spec 44761 44071 44855
* 193 611
* 197 620
+ 44857 44858
* 193 614
* 197 623
+ 44860 44861
+ 44859 44862
* 197 605
* 193 600
+ 44864 44865
+ 44863 44866
+ 44867 44070
* 197 611
* 193 620
+ 44869 44870
* 197 614
* 193 623
+ 44872 44873
+ 44871 44874
* 193 605
* 197 600
+ 44876 44877
+ 44875 44878
+ 44879 44063
= 44868 44880
+ 1104 44879
+ 1087 44867
= 44882 44883
* 193 19066
* 513 19088
+ 44885 44886
* 193 19067
* 513 19090
+ 44888 44889
+ 44887 44890
* 513 18403
* 193 18387
+ 44892 44893
+ 44891 44894
+ 42517 44895
* 513 19066
* 193 19088
+ 44897 44898
* 513 19067
* 193 19090
+ 44900 44901
+ 44899 44902
* 193 18403
* 513 18387
+ 44904 44905
+ 44903 44906
+ 44501 44907
= 44896 44908
+ 44907 1
+ 44895 44088
= 44910 44911
+ 42517 1
= 44913 44752
imp 44912 44914
imp 44909 44915
* 513 286
* 515 300
+ 44917 44918
* 513 289
* 515 303
+ 44920 44921
+ 44919 44922
* 515 296
* 513 282
+ 44924 44925
+ 44923 44926
+ 44515 44927
* 515 286
* 513 300
+ 44929 44930
* 515 289
* 513 303
+ 44932 44933
+ 44931 44934
* 513 296
* 515 282
+ 44936 44937
+ 44935 44938
+ 44527 44939
= 44928 44940
+ 44939 1
+ 44927 5
= 44942 44943
+ 44515 1
+ 44527 5
= 44945 44946
imp 44944 44947
imp 44941 44948
all 44949
+ 44549 17
* 510 17627
* 515 17910
+ 44952 44953
* 510 21087
* 515 21207
+ 44955 44956
+ 44954 44957
* 515 18386
* 510 18402
+ 44959 44960
+ 44958 44961
+ 44605 44962
= 44951 44963
+ 44962 1
= 44965 18
+ 44549 1
+ 44605 5
= 44967 44968
imp 44966 44969
imp 44964 44970
all 44971
all 44972
+ 44626 17
+ 44636 94
= 44974 44975
+ 44626 1
+ 44636 5
= 44977 44978
imp 458 44979
imp 44976 44980
all 44981
all 44982
all 44983
+ 44659 17
= 44985 456
+ 44659 1
= 44987 460
imp 458 44988
imp 44986 44989
all 44990
all 44991
all 44992
all 44993
spec 468 1104 2872
spec 44994 1087 44995
spec 44984 44867 44996
spec 44973 44879 44997
spec 44950 44063 44998
spec 44916 44070 44999
+ 19068 1
* 513 45001
+ 45002 42516
+ 44892 701
+ 44891 45004
+ 45003 45005
* 193 45001
+ 45007 44500
+ 44904 524
+ 44903 45009
+ 45008 45010
= 45006 45011
+ 290 1
* 515 45013
+ 304 5
* 513 45015
+ 45014 45016
+ 44923 525
+ 45017 45018
* 513 45013
* 515 45015
+ 45020 45021
+ 44935 517
+ 45022 45023
= 45019 45024
all 45025
+ 44543 1
* 510 45027
+ 17910 17
+ 45029 5
* 515 45030
+ 45028 45031
* 515 17627
* 510 17910
+ 45033 45034
* 515 21087
+ 45036 511
+ 45035 45037
+ 45038 7176
+ 45032 45039
* 515 45027
* 510 45030
+ 45041 45042
+ 44955 542
+ 44954 45044
+ 45045 7180
+ 45043 45046
= 45040 45047
all 45048
all 45049
+ 234 94
+ 45051 1
* 508 45052
+ 251 17
+ 45054 5
* 510 45055
+ 45053 45056
* 510 234
* 508 251
+ 45058 45059
+ 45060 522
+ 45061 531
+ 45057 45062
* 510 45052
* 508 45055
+ 45064 45065
* 508 234
* 510 251
+ 45067 45068
+ 45069 512
+ 45070 540
+ 45066 45071
= 45063 45072
all 45073
all 45074
all 45075
+ 17950 94
+ 45077 1
* 1343 45078
* 508 987
+ 45079 45080
* 508 17950
+ 45082 9421
+ 45083 7271
+ 45084 7276
+ 45081 45085
* 508 45078
* 1343 987
+ 45087 45088
* 1343 17950
+ 45090 1182
+ 45091 7267
+ 45092 7281
+ 45089 45093
= 45086 45094
all 45095
all 45096
all 45097
all 45098
* 1345 985
+ 45100 45088
+ 9427 1373
+ 45102 1355
+ 45101 45103
* 1343 985
* 1345 987
+ 45105 45106
+ 9422 1364
+ 45108 1347
+ 45107 45109
= 45104 45110
all 45111
all 45112
all 45113
all 45114
all 45115
* 1340 985
+ 45117 988
+ 301 9632
+ 280 1341
+ 45119 45120
+ 1368 610
+ 45121 45122
+ 45118 45123
* 1340 987
+ 993 45125
+ 9627 288
+ 1350 295
+ 45127 45128
+ 618 1360
+ 45129 45130
+ 45126 45131
= 45124 45132
all 45133
all 45134
all 45135
all 45136
all 45137
all 45138
spec 1006 193 2872
spec 45139 197 45140
spec 45116 611 45141
spec 45099 620 45142
spec 45076 614 45143
spec 45050 623 45144
spec 45026 605 45145
spec 45012 600 45146
mp 44884 45000 45147
+ 44866 42427
+ 44878 42398
= 45149 45150
+ 44863 43479
+ 44875 43473
= 45152 45153
+ 44903 43489
+ 44891 43495
= 45155 45156
+ 44906 1
+ 44894 42505
= 45158 45159
+ 43489 1
+ 44907 45161
= 45162 44911
imp 45160 45163
imp 45157 45164
+ 44935 43507
+ 44923 43513
= 45166 45167
+ 44938 1
+ 44926 5
= 45169 45170
+ 43507 1
+ 44939 45172
+ 43513 5
+ 44927 45174
= 45173 45175
imp 45171 45176
imp 45168 45177
all 45178
+ 44958 43632
* 510 21207
+ 45036 45181
+ 45035 45182
+ 45183 43536
= 45180 45184
+ 44961 1
= 45186 18
+ 43632 1
+ 44962 45188
+ 45183 17
+ 43536 5
+ 45190 45191
= 45189 45192
imp 45187 45193
imp 45185 45194
all 45195
all 45196
* 508 237
* 510 254
+ 45198 45199
+ 45069 45200
+ 45201 43650
* 510 237
* 508 254
+ 45203 45204
+ 45060 45205
+ 45206 43658
= 45202 45207
+ 45201 94
+ 43650 1
+ 45209 45210
+ 45206 17
+ 43658 5
+ 45212 45213
= 45211 45214
imp 458 45215
imp 45208 45216
all 45217
all 45218
all 45219
* 508 17954
+ 45090 45221
* 1343 21231
* 508 22004
+ 45223 45224
+ 45222 45225
+ 45226 214
* 1343 17954
+ 45082 45228
* 508 21231
* 1343 22004
+ 45230 45231
+ 45229 45232
+ 45233 43696
= 45227 45234
+ 45226 94
+ 45236 848
+ 45233 17
+ 43696 5
+ 45238 45239
= 45237 45240
imp 458 45241
imp 45235 45242
all 45243
all 45244
all 45245
all 45246
* 1345 1177
* 1343 1186
+ 45248 45249
* 1345 42536
* 1343 42541
+ 45251 45252
+ 45250 45253
+ 45254 214
* 1343 1177
* 1345 1186
+ 45256 45257
* 1343 42536
* 1345 42541
+ 45259 45260
+ 45258 45261
+ 45262 210
= 45255 45263
+ 45254 94
+ 45265 848
+ 45262 17
+ 45267 851
= 45266 45268
imp 458 45269
imp 45264 45270
all 45271
all 45272
all 45273
all 45274
all 45275
* 1340 15116
* 1345 15112
+ 45277 45278
* 1340 42637
* 1345 42642
+ 45280 45281
+ 45279 45282
+ 45283 214
= 45284 845
+ 45283 94
+ 45286 848
= 45287 852
imp 458 45288
imp 45285 45289
all 45290
all 45291
all 45292
all 45293
all 45294
all 45295
spec 862 44863 2872
spec 45296 44875 45297
spec 45276 43473 45298
spec 45247 43479 45299
spec 45220 44866 45300
spec 45197 44878 45301
spec 45179 42398 45302
spec 45165 42427 45303
+ 44862 42415
+ 44874 42386
= 45305 45306
+ 44859 42411
+ 44871 42379
= 45308 45309
+ 44899 42449
+ 44887 42489
= 45311 45312
+ 44902 1
+ 44890 42493
= 45314 45315
+ 42449 1
+ 44903 45317
= 45318 45156
imp 45316 45319
imp 45313 45320
+ 44931 42553
+ 44919 42596
= 45322 45323
+ 44934 1
+ 44922 5
= 45325 45326
+ 42553 1
+ 44935 45328
+ 42596 5
+ 44923 45330
= 45329 45331
imp 45327 45332
imp 45324 45333
all 45334
+ 44954 42813
+ 45035 42666
= 45336 45337
+ 44957 1
= 45339 18
+ 42813 1
+ 44958 45341
+ 45035 17
+ 42666 5
+ 45343 45344
= 45342 45345
imp 45340 45346
imp 45338 45347
all 45348
all 45349
+ 45069 42844
+ 45060 42864
= 45351 45352
+ 45069 94
+ 42844 1
+ 45354 45355
+ 45060 17
+ 42864 5
+ 45357 45358
= 45356 45359
imp 458 45360
imp 45353 45361
all 45362
all 45363
all 45364
+ 45222 214
+ 45229 42905
= 45366 45367
+ 45222 94
+ 45369 848
+ 45229 17
+ 42905 5
+ 45371 45372
= 45370 45373
imp 458 45374
imp 45368 45375
all 45376
all 45377
all 45378
all 45379
+ 45250 214
+ 45258 210
= 45381 45382
+ 45250 94
+ 45384 848
+ 45258 17
+ 45386 851
= 45385 45387
imp 458 45388
imp 45383 45389
all 45390
all 45391
all 45392
all 45393
all 45394
+ 45279 214
= 45396 845
+ 45279 94
+ 45398 848
= 45399 852
imp 458 45400
imp 45397 45401
all 45402
all 45403
all 45404
all 45405
all 45406
all 45407
spec 862 44859 2872
spec 45408 44871 45409
spec 45395 42379 45410
spec 45380 42411 45411
spec 45365 44862 45412
spec 45350 44874 45413
spec 45335 42386 45414
spec 45321 42415 45415
+ 42379 44871
+ 42411 44859
= 45417 45418
+ 42489 1
+ 42449 44899
= 45420 45421
+ 1 42489
= 45311 45423
imp 45422 45424
+ 42596 1
+ 42553 5
= 45426 45427
+ 5 42553
+ 1 42596
= 45429 45430
imp 45428 45431
all 45432
+ 42666 1
= 45434 18
+ 1 42666
= 647 45436
imp 45435 45437
all 45438
all 45439
spec 653 42379 2872
spec 45440 42411 45441
spec 45433 44859 45442
spec 45425 44871 45443
+ 285 619
* 193 45445
+ 281 687
* 513 45447
+ 45446 45448
+ 43144 45449
* 513 45445
* 193 45447
+ 45451 45452
+ 43136 45453
= 45450 45454
* 513 688
* 515 696
+ 45456 45457
+ 43163 45458
* 515 688
* 513 696
+ 45460 45461
+ 43155 45462
= 45459 45463
all 45464
+ 2087 542
* 45466 5
+ 2116 511
* 45468 1
+ 45467 45469
+ 700 67
* 515 45471
+ 66 707
* 510 45473
+ 45472 45474
+ 45470 45475
* 45468 5
* 45466 1
+ 45477 45478
* 510 45471
* 515 45473
+ 45480 45481
+ 45479 45482
= 45476 45483
all 45484
all 45485
* 512 5
* 522 1
+ 45487 45488
* 510 868
* 508 875
+ 45490 45491
+ 45489 45492
* 522 5
* 512 1
+ 45494 45495
* 508 868
* 510 875
+ 45497 45498
+ 45496 45499
= 45493 45500
all 45501
all 45502
all 45503
+ 1371 613
* 45505 5
+ 621 1363
* 45507 1
+ 45506 45508
* 1343 875
+ 1011 45510
+ 45509 45511
* 45507 5
* 45505 1
+ 45513 45514
* 1343 868
+ 45516 1019
+ 45515 45517
= 45512 45518
all 45519
all 45520
all 45521
all 45522
spec 1027 193 2872
spec 45523 197 45524
spec 45504 209 45525
spec 45486 213 45526
spec 45465 5 45527
spec 45455 1 45528
mp 45419 45444 45529
mp 45310 45416 45530
+ 42386 44874
+ 42415 44862
= 45532 45533
+ 42493 1
+ 42456 44902
= 45535 45536
+ 44902 42456
+ 1 42493
= 45538 45539
imp 45537 45540
+ 42600 1
+ 42560 5
= 45542 45543
+ 5 42560
+ 1 42600
= 45545 45546
imp 45544 45547
all 45548
+ 42673 1
= 45550 18
+ 1 42673
= 647 45552
imp 45551 45553
all 45554
all 45555
spec 653 42386 2872
spec 45556 42415 45557
spec 45549 44862 45558
spec 45541 44874 45559
* 193 21133
* 513 21130
+ 45561 45562
+ 43250 45563
* 513 21133
* 193 21130
+ 45565 45566
+ 43240 45567
= 45564 45568
* 513 611
* 515 620
+ 45570 45571
+ 43275 45572
* 515 611
* 513 620
+ 45574 45575
+ 43263 45576
= 45573 45577
all 45578
+ 2104 542
* 45580 5
+ 2090 511
* 45582 1
+ 45581 45583
* 515 21147
* 510 21145
+ 45585 45586
+ 45584 45587
* 45582 5
* 45580 1
+ 45589 45590
* 510 21147
* 515 21145
+ 45592 45593
+ 45591 45594
= 45588 45595
all 45596
all 45597
spec 45504 210 45525
spec 45598 214 45599
spec 45579 94 45600
spec 45569 17 45601
mp 45534 45560 45602
mp 45307 45531 45603
mp 45154 45304 45604
= 45150 45149
+ 44894 1
+ 44906 42468
= 45607 45608
= 45608 45607
imp 45609 45610
+ 44926 1
+ 44938 5
= 45612 45613
= 45613 45612
imp 45614 45615
all 45616
* 510 18386
* 515 18402
+ 45618 45619
+ 45620 1
= 45621 18
= 18 45621
imp 45622 45623
all 45624
all 45625
spec 912 44878 2872
spec 45626 44866 45627
spec 45617 42427 45628
spec 45611 42398 45629
+ 42427 44866
+ 42398 44878
= 45631 45632
+ 42468 1
+ 42505 44894
= 45634 45635
+ 1 42468
= 45159 45637
imp 45636 45638
+ 42572 1
+ 42612 5
= 45640 45641
+ 5 42612
+ 1 42572
= 45643 45644
imp 45642 45645
all 45646
+ 43529 1
= 45648 18
+ 1 43529
= 647 45650
imp 45649 45651
all 45652
all 45653
spec 653 42427 2872
spec 45654 42398 45655
spec 45647 44878 45656
spec 45639 44866 45657
+ 295 599
* 193 45659
+ 622 610
* 513 45661
+ 45660 45662
+ 43462 45663
* 513 45659
* 193 45661
+ 45665 45666
+ 43456 45667
= 45664 45668
spec 45579 5 45600
spec 45669 1 45670
mp 45633 45658 45671
mp 45606 45630 45672
mp 45151 45605 45673
mp 44881 45148 45674
mp 44750 44856 45675
* 194 296
* 198 282
+ 45677 45678
* 198 605
* 194 600
+ 45680 45681
+ 45679 45682
+ 45683 44071
* 198 296
* 194 282
+ 45685 45686
* 194 605
* 198 600
+ 45688 45689
+ 45687 45690
+ 45691 44064
= 45684 45692
+ 1107 45691
+ 1090 45683
= 45694 45695
* 194 18386
* 197 18402
+ 45697 45698
* 197 18403
* 194 18387
+ 45700 45701
+ 45699 45702
+ 42520 45703
* 197 18386
* 194 18402
+ 45705 45706
* 194 18403
* 197 18387
+ 45708 45709
+ 45707 45710
+ 44504 45711
= 45704 45712
+ 45711 1
+ 45703 44089
= 45714 45715
imp 45716 44756
imp 45713 45717
* 197 247
* 193 230
+ 45719 45720
* 193 296
* 197 282
+ 45722 45723
+ 45721 45724
+ 44518 45725
* 193 247
* 197 230
+ 45727 45728
* 197 296
* 193 282
+ 45730 45731
+ 45729 45732
+ 44530 45733
= 45726 45734
+ 45733 1
+ 45725 5
= 45736 45737
imp 45738 44767
imp 45735 45739
all 45740
+ 44554 17
* 513 21084
* 193 21086
+ 45743 45744
* 193 18386
* 513 18402
+ 45746 45747
+ 45745 45748
+ 44608 45749
= 45742 45750
+ 45749 1
= 45752 18
+ 44608 5
= 44779 45754
imp 45753 45755
imp 45751 45756
all 45757
all 45758
+ 44629 17
+ 44639 94
= 45760 45761
+ 44629 1
+ 44639 5
= 45763 45764
imp 458 45765
imp 45762 45766
all 45767
all 45768
all 45769
+ 44662 17
= 45771 456
+ 44662 1
= 45773 460
imp 458 45774
imp 45772 45775
all 45776
all 45777
all 45778
all 45779
spec 468 1107 2872
spec 45780 1090 45781
spec 45770 45683 45782
spec 45759 45691 45783
spec 45741 44064 45784
spec 45718 44071 45785
* 197 21068
+ 45787 42519
+ 45700 695
+ 45699 45789
+ 45788 45790
* 194 21068
+ 45792 44503
+ 45708 707
+ 45707 45794
+ 45793 45795
= 45791 45796
* 193 21078
* 197 21079
+ 45798 45799
+ 45721 708
+ 45800 45801
* 197 21078
* 193 21079
+ 45803 45804
+ 45729 702
+ 45805 45806
= 45802 45807
all 45808
* 513 21092
* 193 18
+ 45810 45811
* 193 21084
+ 45813 533
+ 45814 5235
+ 45812 45815
* 193 21092
* 513 18
+ 45817 45818
+ 45743 684
+ 45820 5240
+ 45819 45821
= 45816 45822
all 45823
all 45824
* 515 95
+ 45826 45818
+ 543 525
+ 45827 45828
* 513 95
* 515 18
+ 45830 45831
+ 534 517
+ 45832 45833
= 45829 45834
all 45835
all 45836
all 45837
* 510 95
+ 45839 1030
+ 621 511
+ 45841 20679
+ 45840 45842
* 510 18
+ 1034 45844
+ 520 613
+ 45846 20677
+ 45845 45847
= 45843 45848
all 45849
all 45850
all 45851
all 45852
spec 1044 194 2872
spec 45853 198 45854
spec 45838 296 45855
spec 45825 282 45856
spec 45809 605 45857
spec 45797 600 45858
mp 45696 45786 45859
+ 45682 42405
+ 45690 42382
= 45861 45862
+ 45679 42418
+ 45687 42389
= 45864 45865
+ 45707 42459
+ 45699 42496
= 45867 45868
+ 45710 1
+ 45702 42475
= 45870 45871
+ 42459 1
+ 45711 45873
= 45874 45715
imp 45872 45875
imp 45869 45876
+ 45729 42563
+ 45721 42603
= 45878 45879
+ 45732 1
+ 45724 5
= 45881 45882
+ 42563 1
+ 45733 45884
+ 42603 5
+ 45725 45886
= 45885 45887
imp 45883 45888
imp 45880 45889
all 45890
+ 45745 42820
* 513 21086
+ 45813 45893
+ 45894 42676
= 45892 45895
+ 45748 1
= 45897 18
+ 42820 1
+ 45749 45899
+ 45894 17
+ 42676 5
+ 45901 45902
= 45900 45903
imp 45898 45904
imp 45896 45905
all 45906
all 45907
* 515 227
* 513 244
+ 45909 45910
+ 45911 42854
* 513 227
* 515 244
+ 45913 45914
+ 45915 42874
= 45912 45916
+ 45911 94
+ 42854 1
+ 45918 45919
+ 45915 17
+ 42874 5
+ 45921 45922
= 45920 45923
imp 458 45924
imp 45917 45925
all 45926
all 45927
all 45928
* 510 21110
* 515 21999
+ 45930 45931
+ 45932 214
* 515 21110
* 510 21999
+ 45934 45935
+ 45936 42915
= 45933 45937
+ 45932 94
+ 45939 848
+ 45936 17
+ 42915 5
+ 45941 45942
= 45940 45943
imp 458 45944
imp 45938 45945
all 45946
all 45947
all 45948
all 45949
* 508 2099
* 510 2091
+ 45951 45952
+ 45953 214
* 510 2099
* 508 2091
+ 45955 45956
+ 45957 210
= 45954 45958
+ 45953 94
+ 45960 848
+ 45957 17
+ 45962 851
= 45961 45963
imp 458 45964
imp 45959 45965
all 45966
all 45967
all 45968
all 45969
all 45970
* 1343 42630
* 508 42633
+ 45972 45973
+ 45974 214
= 45975 845
+ 45974 94
+ 45977 848
= 45978 852
imp 458 45979
imp 45976 45980
all 45981
all 45982
all 45983
all 45984
all 45985
all 45986
spec 862 45679 2872
spec 45987 45687 45988
spec 45971 42389 45989
spec 45950 42418 45990
spec 45929 45682 45991
spec 45908 45690 45992
spec 45891 42382 45993
spec 45877 42405 45994
+ 42389 45687
+ 42418 45679
= 45996 45997
+ 42496 1
+ 42459 45707
= 45999 46000
+ 1 42496
= 45867 46002
imp 46001 46003
+ 42603 1
+ 42563 5
= 46005 46006
+ 5 42563
+ 1 42603
= 46008 46009
imp 46007 46010
all 46011
+ 42676 1
= 46013 18
+ 1 42676
= 647 46015
imp 46014 46016
all 46017
all 46018
spec 653 42389 2872
spec 46019 42418 46020
spec 46012 45679 46021
spec 46004 45687 46022
* 194 21129
* 197 21132
+ 46024 46025
+ 43252 46026
* 197 21129
* 194 21132
+ 46028 46029
+ 43242 46030
= 46027 46031
* 197 688
* 193 696
+ 46033 46034
+ 43278 46035
* 193 688
* 197 696
+ 46037 46038
+ 43266 46039
= 46036 46040
all 46041
+ 2107 684
* 46043 5
+ 42641 533
* 46045 1
+ 46044 46046
* 193 45471
* 513 45473
+ 46048 46049
+ 46047 46050
* 46045 5
* 46043 1
+ 46052 46053
* 513 45471
* 193 45473
+ 46055 46056
+ 46054 46057
= 46051 46058
all 46059
all 46060
* 534 5
* 543 1
+ 46062 46063
* 513 868
* 515 875
+ 46065 46066
+ 46064 46067
* 543 5
* 534 1
+ 46069 46070
* 515 868
* 513 875
+ 46072 46073
+ 46071 46074
= 46068 46075
all 46076
all 46077
all 46078
* 45846 5
* 45841 1
+ 46080 46081
+ 1011 45498
+ 46082 46083
* 45841 5
* 45846 1
+ 46085 46086
+ 45490 1019
+ 46087 46088
= 46084 46089
all 46090
all 46091
all 46092
all 46093
spec 1027 194 2872
spec 46094 198 46095
spec 46079 209 46096
spec 46061 213 46097
spec 46042 94 46098
spec 46032 17 46099
mp 45998 46023 46100
mp 45866 45995 46101
= 45862 45861
+ 45702 1
+ 45710 42452
= 46104 46105
= 46105 46104
imp 46106 46107
+ 45724 1
+ 45732 5
= 46109 46110
= 46110 46109
imp 46111 46112
all 46113
* 513 18386
* 193 18402
+ 46115 46116
+ 46117 1
= 46118 18
= 18 46118
imp 46119 46120
all 46121
all 46122
spec 912 45690 2872
spec 46123 45682 46124
spec 46114 42405 46125
spec 46108 42382 46126
+ 42405 45682
+ 42382 45690
= 46128 46129
+ 42452 1
+ 42475 45702
= 46131 46132
+ 1 42452
= 45871 46134
imp 46133 46135
+ 42556 1
+ 42579 5
= 46137 46138
+ 5 42579
+ 1 42556
= 46140 46141
imp 46139 46142
all 46143
+ 42692 1
= 46145 18
+ 1 42692
= 647 46147
imp 46146 46148
all 46149
all 46150
spec 653 42405 2872
spec 46151 42382 46152
spec 46144 45690 46153
spec 46136 45682 46154
* 194 45659
* 197 45661
+ 46156 46157
+ 43138 46158
* 197 45659
* 194 45661
+ 46160 46161
+ 43146 46162
= 46159 46163
all 45419
+ 2098 684
* 46166 5
+ 21998 533
* 46168 1
+ 46167 46169
* 193 21147
* 513 21145
+ 46171 46172
+ 46170 46173
* 46168 5
* 46166 1
+ 46175 46176
* 513 21147
* 193 21145
+ 46178 46179
+ 46177 46180
= 46174 46181
all 46182
all 46183
spec 46079 210 46096
spec 46184 214 46185
spec 46165 5 46186
spec 46164 1 46187
mp 46130 46155 46188
mp 46103 46127 46189
mp 45863 46102 46190
mp 45693 45860 46191
mp 44747 45676 46192
mp 44576 44744 46193
= 44572 44571
+ 22018 1
+ 22113 44085
= 46196 46197
= 46197 46196
imp 46198 46199
+ 44534 1
+ 44522 5
= 46201 46202
= 46202 46201
imp 46203 46204
all 46205
* 513 44544
* 193 44547
+ 46207 46208
+ 46209 1
= 46210 18
= 18 46210
imp 46211 46212
all 46213
all 46214
spec 912 1058 2872
spec 46215 1073 46216
spec 46206 44074 46217
spec 46200 44067 46218
* 194 611
* 198 620
+ 46220 46221
* 194 614
* 198 623
+ 46223 46224
+ 46222 46225
+ 46226 45682
+ 46227 44067
* 198 611
* 194 620
+ 46229 46230
* 198 614
* 194 623
+ 46232 46233
+ 46231 46234
+ 46235 45690
+ 46236 44074
= 46228 46237
+ 1058 46236
+ 1073 46227
= 46239 46240
* 194 19066
* 197 19088
+ 46242 46243
* 194 19067
* 197 19090
+ 46245 46246
+ 46244 46247
+ 46248 45702
+ 22018 46249
* 197 19066
* 194 19088
+ 46251 46252
* 197 19067
* 194 19090
+ 46254 46255
+ 46253 46256
+ 46257 45710
+ 22113 46258
= 46250 46259
+ 46258 1
+ 46249 44085
= 46261 46262
imp 46263 46198
imp 46260 46264
* 197 286
* 193 300
+ 46266 46267
* 197 289
* 193 303
+ 46269 46270
+ 46268 46271
+ 46272 45724
+ 44534 46273
* 193 286
* 197 300
+ 46275 46276
* 193 289
* 197 303
+ 46278 46279
+ 46277 46280
+ 46281 45732
+ 44522 46282
= 46274 46283
+ 46282 1
+ 46273 5
= 46285 46286
imp 46287 46203
imp 46284 46288
all 46289
+ 46209 17
* 513 17627
* 193 17910
+ 46292 46293
* 513 21087
* 193 21207
+ 46295 46296
+ 46294 46297
+ 46298 45748
+ 44558 46299
= 46291 46300
+ 46299 1
= 46302 18
+ 44558 5
= 46210 46304
imp 46303 46305
imp 46301 46306
all 46307
all 46308
* 515 239
* 513 256
+ 46310 46311
+ 46312 17
* 513 239
* 515 256
+ 46314 46315
+ 46316 94
= 46313 46317
+ 46312 1
+ 46316 5
= 46319 46320
imp 458 46321
imp 46318 46322
all 46323
all 46324
all 46325
* 510 22009
* 515 22006
+ 46327 46328
+ 46329 17
= 46330 456
+ 46329 1
= 46332 460
imp 458 46333
imp 46331 46334
all 46335
all 46336
all 46337
all 46338
spec 468 1058 2872
spec 46339 1073 46340
spec 46326 46227 46341
spec 46309 46236 46342
spec 46290 44074 46343
spec 46265 44067 46344
* 197 45001
+ 46346 22017
+ 46248 45789
+ 46347 46348
* 194 45001
+ 46350 22112
+ 46257 45794
+ 46351 46352
= 46349 46353
* 193 45013
* 197 45015
+ 46355 46356
+ 46272 708
+ 46357 46358
* 197 45013
* 193 45015
+ 46360 46361
+ 46281 702
+ 46362 46363
= 46359 46364
all 46365
* 513 45027
* 193 45030
+ 46367 46368
* 193 17627
* 513 17910
+ 46370 46371
* 193 21087
+ 46373 533
+ 46372 46374
+ 46375 5235
+ 46369 46376
* 193 45027
* 513 45030
+ 46378 46379
+ 46295 684
+ 46294 46381
+ 46382 5240
+ 46380 46383
= 46377 46384
all 46385
all 46386
* 515 45052
* 513 45055
+ 46388 46389
* 513 234
* 515 251
+ 46391 46392
+ 46393 543
+ 46394 525
+ 46390 46395
* 513 45052
* 515 45055
+ 46397 46398
* 515 234
* 513 251
+ 46400 46401
+ 46402 534
+ 46403 517
+ 46399 46404
= 46396 46405
all 46406
all 46407
all 46408
* 510 45078
* 515 987
+ 46410 46411
* 515 17950
+ 46413 1173
+ 46414 7172
+ 46415 7176
+ 46412 46416
* 515 45078
* 510 987
+ 46418 46419
* 510 17950
+ 46421 1159
+ 46422 7169
+ 46423 7180
+ 46420 46424
= 46417 46425
all 46426
all 46427
all 46428
all 46429
* 508 985
+ 46431 46419
+ 1183 522
+ 46433 531
+ 46432 46434
* 510 985
+ 46436 45080
+ 1174 512
+ 46438 540
+ 46437 46439
= 46435 46440
all 46441
all 46442
all 46443
all 46444
all 46445
+ 45105 988
+ 301 9421
+ 280 1363
+ 46448 46449
+ 1344 610
+ 46450 46451
+ 46447 46452
+ 993 45088
+ 9425 288
+ 1371 295
+ 46455 46456
+ 618 1354
+ 46457 46458
+ 46454 46459
= 46453 46460
all 46461
all 46462
all 46463
all 46464
all 46465
all 46466
spec 1006 194 2872
spec 46467 198 46468
spec 46446 611 46469
spec 46430 620 46470
spec 46409 614 46471
spec 46387 623 46472
spec 46366 605 46473
spec 46354 600 46474
mp 46241 46345 46475
+ 46226 44066
+ 46235 44073
= 46477 46478
+ 46257 44091
+ 46248 44084
= 46480 46481
+ 44091 1
+ 46258 46483
= 46484 46262
imp 45872 46485
imp 46482 46486
+ 46281 44111
+ 46272 44104
= 46488 46489
+ 44111 1
+ 46282 46491
+ 44104 5
+ 46273 46493
= 46492 46494
imp 45883 46495
imp 46490 46496
all 46497
+ 46298 44128
* 513 21207
+ 46373 46500
+ 46372 46501
+ 43532 42824
+ 46502 46503
= 46499 46504
+ 44128 1
+ 46299 46506
+ 46502 17
+ 46503 5
+ 46508 46509
= 46507 46510
imp 45898 46511
imp 46505 46512
all 46513
all 46514
* 515 237
* 513 254
+ 46516 46517
+ 46402 46518
+ 43556 42878
+ 46519 46520
* 513 237
* 515 254
+ 46522 46523
+ 46393 46524
+ 43566 42858
+ 46525 46526
= 46521 46527
+ 46519 94
+ 46520 1
+ 46529 46530
+ 46525 17
+ 46526 5
+ 46532 46533
= 46531 46534
imp 458 46535
imp 46528 46536
all 46537
all 46538
all 46539
* 515 17954
+ 46421 46541
* 510 21231
* 515 22004
+ 46543 46544
+ 46542 46545
+ 46546 214
* 510 17954
+ 46413 46548
* 515 21231
* 510 22004
+ 46550 46551
+ 46549 46552
* 42749 213
* 42754 210
+ 46554 46555
+ 46556 43685
+ 46553 46557
= 46547 46558
+ 46546 94
+ 46560 848
+ 46553 17
+ 46557 5
+ 46562 46563
= 46561 46564
imp 458 46565
imp 46559 46566
all 46567
all 46568
all 46569
all 46570
* 508 1177
* 510 1186
+ 46572 46573
* 508 42536
* 510 42541
+ 46575 46576
+ 46574 46577
+ 46578 214
* 510 1177
* 508 1186
+ 46580 46581
* 510 42536
* 508 42541
+ 46583 46584
+ 46582 46585
+ 46586 210
= 46579 46587
+ 46578 94
+ 46589 848
+ 46586 17
+ 46591 851
= 46590 46592
imp 458 46593
imp 46588 46594
all 46595
all 46596
all 46597
all 46598
all 46599
* 1343 15116
* 508 15112
+ 46601 46602
* 1343 42637
* 508 42642
+ 46604 46605
+ 46603 46606
+ 46607 214
= 46608 845
+ 46607 94
+ 46610 848
= 46611 852
imp 458 46612
imp 46609 46613
all 46614
all 46615
all 46616
all 46617
all 46618
all 46619
spec 862 46226 2872
spec 46620 46235 46621
spec 46600 44073 46622
spec 46571 44066 46623
spec 46540 45682 46624
spec 46515 45690 46625
spec 46498 42382 46626
spec 46487 42405 46627
+ 46225 42393
+ 46234 42422
= 46629 46630
+ 46222 42401
+ 46231 42430
= 46632 46633
+ 46253 42508
+ 46244 42471
= 46635 46636
+ 46256 1
+ 46247 42463
= 46638 46639
+ 42508 1
+ 46257 46641
= 46642 46481
imp 46640 46643
imp 46637 46644
+ 46277 42615
+ 46268 42575
= 46646 46647
+ 46280 1
+ 46271 5
= 46649 46650
+ 42615 1
+ 46281 46652
+ 42575 5
+ 46272 46654
= 46653 46655
imp 46651 46656
imp 46648 46657
all 46658
+ 46294 42688
+ 46372 43532
= 46660 46661
+ 46297 1
= 46663 18
+ 42688 1
+ 46298 46665
+ 46372 17
+ 43532 5
+ 46667 46668
= 46666 46669
imp 46664 46670
imp 46662 46671
all 46672
all 46673
+ 46402 43556
+ 46393 43566
= 46675 46676
+ 46402 94
+ 43556 1
+ 46678 46679
+ 46393 17
+ 43566 5
+ 46681 46682
= 46680 46683
imp 458 46684
imp 46677 46685
all 46686
all 46687
all 46688
+ 46542 214
+ 46549 46556
= 46690 46691
+ 46542 94
+ 46693 848
+ 46549 17
+ 46556 5
+ 46695 46696
= 46694 46697
imp 458 46698
imp 46692 46699
all 46700
all 46701
all 46702
all 46703
+ 46574 214
+ 46582 210
= 46705 46706
+ 46574 94
+ 46708 848
+ 46582 17
+ 46710 851
= 46709 46711
imp 458 46712
imp 46707 46713
all 46714
all 46715
all 46716
all 46717
all 46718
+ 46603 214
= 46720 845
+ 46603 94
+ 46722 848
= 46723 852
imp 458 46724
imp 46721 46725
all 46726
all 46727
all 46728
all 46729
all 46730
all 46731
spec 862 46222 2872
spec 46732 46231 46733
spec 46719 42430 46734
spec 46704 42401 46735
spec 46689 46225 46736
spec 46674 46234 46737
spec 46659 42422 46738
spec 46645 42393 46739
+ 42430 46231
+ 42401 46222
= 46741 46742
+ 42471 1
+ 42508 46253
= 46744 46745
+ 1 42471
= 46635 46747
imp 46746 46748
+ 42575 1
+ 42615 5
= 46750 46751
+ 5 42615
+ 1 42575
= 46753 46754
imp 46752 46755
all 46756
+ 43532 1
= 46758 18
+ 1 43532
= 647 46760
imp 46759 46761
all 46762
all 46763
spec 653 42430 2872
spec 46764 42401 46765
spec 46757 46222 46766
spec 46749 46231 46767
* 194 45445
* 197 45447
+ 46769 46770
+ 43463 46771
* 197 45445
* 194 45447
+ 46773 46774
+ 43457 46775
= 46772 46776
spec 46042 5 46098
spec 46777 1 46778
mp 46743 46768 46779
mp 46634 46740 46780
+ 42422 46234
+ 42393 46225
= 46782 46783
+ 42463 1
+ 42500 46256
= 46785 46786
+ 46256 42500
+ 1 42463
= 46788 46789
imp 46787 46790
+ 42567 1
+ 42607 5
= 46792 46793
+ 5 42607
+ 1 42567
= 46795 46796
imp 46794 46797
all 46798
+ 42824 1
= 46800 18
+ 1 42824
= 647 46802
imp 46801 46803
all 46804
all 46805
spec 653 42422 2872
spec 46806 42393 46807
spec 46799 46225 46808
spec 46791 46234 46809
* 194 21133
* 197 21130
+ 46811 46812
+ 43244 46813
* 197 21133
* 194 21130
+ 46815 46816
+ 43254 46817
= 46814 46818
spec 46165 94 46186
spec 46819 17 46820
mp 46784 46810 46821
mp 46631 46781 46822
mp 46479 46628 46823
mp 45863 46824 46190
mp 46238 46476 46825
mp 46195 46219 46826
mp 44573 46194 46827
mp 44497 44570 46828
mp 44077 44494 46829
mp 43485 44062 46830
mp 42435 43472 46831
mp 1111 42376 46832
intro 46833
gen 46834
gen 46835
gen 46836
gen 46837
gen 46838
gen 46839
gen 46840
gen 46841
gen 46842
gen 46843
gen 46844
gen 46845
mp 1126 21995 46846
intro 46847
* 213 460
* 210 1259
+ 46849 46850
+ 46851 21066
= 46852 1
+ 1215 19079
+ 1224 46854
+ 1223 46855
+ 1216 46856
* 210 460
* 213 1259
+ 46858 46859
+ 19067 18387
+ 46860 46861
= 1 46862
= 46862 1
+ 19776 19524
+ 19779 19527
= 46866 1
+ 19775 19524
+ 1216 46868
+ 19778 19527
+ 1215 46870
= 46871 18428
= 46870 1
+ 1224 19079
+ 1223 46874
+ 1215 46875
+ 1229 19133
+ 1233 46877
+ 1221 46878
= 46879 1
+ 1215 46874
+ 1223 46881
+ 1221 46877
+ 1233 46883
= 46884 18445
spec 18451 19079 18458
refl 46882
law 46887
subst 46885 46881 46855 46886 46888
spec 18465 46874 18466
subst 46880 46882 46856 46889 46890
+ 1231 19524
+ 1215 46892
+ 19071 19527
+ 1221 46894
= 46895 18449
= 46894 1
+ 1224 19270
+ 1223 46898
+ 1229 46899
+ 1229 19276
+ 1233 46901
+ 1213 46902
= 46903 1
+ 1229 46898
+ 1223 46905
+ 1213 46901
+ 1233 46907
= 46908 18445
= 46907 1
+ 1224 19301
+ 1229 19303
= 46912 18447
refl 46911
law 46914
subst 46913 19301 19079 19317 46915
spec 19332 19270 19333
subst 46910 46911 46874 46916 46917
refl 46906
law 46919
subst 46909 46905 46874 46918 46920
spec 19350 46898 19351
subst 46904 46906 46875 46921 46922
+ 1230 19524
+ 1229 46924
+ 19070 19527
+ 1213 46926
= 46927 18868
= 46926 1
+ 1230 19523
+ 1223 46930
+ 19070 19526
+ 1233 46932
= 46933 18445
= 46932 1
+ 1224 19378
+ 1229 19380
= 46937 18447
refl 46936
law 46939
subst 46938 19378 19270 19395 46940
spec 19410 19105 19411
subst 46935 46936 46898 46941 46942
refl 46931
law 46944
subst 46934 46930 46898 46943 46945
spec 19428 19523 19429
subst 46929 46931 46899 46946 46947
refl 46925
law 46949
subst 46928 46924 46899 46948 46950
spec 19437 19524 19443
subst 46897 46925 46900 46951 46952
subst 46897 46900 46875 46923 46953
refl 46893
law 46955
subst 46896 46892 46875 46954 46956
+ 19778 1
+ 1221 19435
= 46958 46959
spec 18596 1231 18597
spec 46960 19524 46961
subst 46873 46893 46876 46957 46962
subst 46873 46876 46856 46891 46963
refl 46869
law 46965
subst 46872 46868 46856 46964 46966
+ 19779 1
+ 1215 46958
= 46968 46969
spec 18612 19775 18613
spec 46970 19524 46971
subst 46867 46869 46857 46967 46972
+ 19776 1037
+ 19779 46861
= 46975 46968
= 46861 1
+ 19105 600
+ 19115 18387
= 46979 19627
refl 46978
law 46981
subst 46980 600 1225 19032 46982
= 46861 19036
refl 1037
law 46985
subst 46984 614 19105 20367 46986
subst 46977 46978 19555 46983 46987
subst 46977 19555 19524 19638 46988
refl 46974
law 46990
subst 46976 1037 19524 46989 46991
+ 1 46861
= 46862 46993
= 46860 1
+ 1216 1230
+ 1215 1229
+ 46996 46997
+ 1215 19070
+ 1221 1213
+ 46999 47000
= 47001 1
+ 1230 46997
+ 1216 47003
+ 19070 47000
+ 1215 47005
= 47006 18428
= 47005 1
+ 1215 19897
+ 19070 1213
+ 1221 47010
= 47011 18449
refl 47009
law 47013
subst 47012 19897 1231 19898 47014
+ 19070 18449
+ 1221 19384
= 47016 47017
spec 19392 1215 19393
spec 47018 1229 47019
subst 47008 47009 19775 47015 47020
refl 47004
law 47022
subst 47007 47003 19775 47021 47023
+ 46999 1
= 47025 19852
spec 18612 1230 18613
spec 47026 46997 47027
subst 47002 47004 19776 47024 47028
+ 46996 1035
+ 46999 46859
= 47031 47025
= 46859 1
* 210 647
* 213 1260
= 47035 1
+ 603 622
+ 295 280
= 47038 1
+ 1215 622
+ 1221 280
= 47041 18449
refl 47040
law 47043
subst 47042 622 1229 19902 47044
= 47038 19906
refl 47037
law 47047
subst 47046 603 1215 18796 47048
subst 47039 47040 46997 47045 47049
* 213 25
+ 295 610
= 47051 47052
* 209 8
+ 609 619
= 47054 47055
all 47056
spec 71 210 2872
spec 47057 5 47058
spec 47053 17 47059
subst 47036 47037 46997 47050 47060
= 46859 610
= 95 648
spec 15 17 2872
spec 47063 5 47064
refl 1035
law 47066
subst 47062 18 647 47065 47067
subst 47033 47034 46997 47061 47068
refl 47030
law 47070
subst 47032 1035 46997 47069 47071
+ 1 46859
= 46860 47073
= 46858 1
* 214 648
* 210 658
= 47077 1
+ 604 621
+ 603 19089
= 47080 1
+ 1216 621
+ 1215 19089
= 47083 18428
refl 47082
law 47085
subst 47084 621 1230 19908 47086
+ 1 19089
= 47080 47088
refl 47079
law 47090
subst 47089 604 1216 18788 47091
subst 47081 47082 46996 47087 47092
* 210 8
+ 603 599
= 47094 47095
* 213 8
+ 618 610
= 47097 47098
all 47099
spec 71 214 2872
spec 47100 1 47101
spec 47096 94 47102
subst 47078 47079 46996 47093 47103
= 46858 599
spec 18177 1 18178
refl 1034
law 47107
subst 47105 95 648 47106 47108
subst 47075 47076 46996 47104 47109
refl 1036
law 47111
subst 47074 1034 46996 47110 47112
subst 46995 47030 46998 47072 47113
subst 46995 46998 19776 47029 47114
refl 1038
law 47116
subst 46994 1036 19776 47115 47117
subst 46864 46974 46865 46992 47118
subst 46864 46865 46857 46973 47119
subst 46863 1038 46857 47120 47117
+ 19524 19776
+ 19527 19779
= 47123 1
+ 1216 46855
+ 1223 47125
spec 18847 46855 18854
+ 19523 19776
+ 1223 47128
+ 19526 19779
+ 1233 47130
= 47131 18445
= 47130 1
+ 1216 46854
+ 1224 47134
spec 18866 46854 18873
+ 19105 19776
+ 1224 47137
+ 19115 19779
+ 1229 47139
= 47140 18447
= 47139 1
+ 1215 19078
+ 1216 47143
+ 1239 47144
+ 1221 19132
+ 1215 47146
+ 1238 47147
= 47148 1
+ 1239 47143
+ 1216 47150
+ 1238 47146
+ 1215 47152
= 47153 18428
spec 20113 19078 20114
refl 47151
law 47156
subst 47154 47150 46854 47155 47157
spec 20131 47143 20132
subst 47149 47151 47134 47158 47159
+ 1238 19776
+ 1239 47161
+ 19093 19779
+ 1238 47163
= 47164 19307
= 47163 1
+ 1238 19775
+ 1216 47167
+ 19093 19778
+ 1215 47169
= 47170 18428
= 47169 1
+ 1215 20159
+ 1221 20161
= 47174 18449
refl 47173
law 47176
subst 47175 20159 19078 20179 47177
spec 20194 1231 20195
subst 47172 47173 47143 47178 47179
refl 47168
law 47181
subst 47171 47167 47143 47180 47182
spec 20212 19775 20213
subst 47166 47168 47144 47183 47184
refl 47162
law 47186
subst 47165 47161 47144 47185 47187
spec 19629 19776 19635
subst 47142 47162 47145 47188 47189
subst 47142 47145 47134 47160 47190
refl 47138
law 47192
subst 47141 47137 47134 47191 47193
+ 19526 1
+ 1229 19627
= 47195 47196
spec 18973 19105 18974
spec 47197 19776 47198
subst 47133 47138 47135 47194 47199
subst 47133 47135 47125 47136 47200
refl 47129
law 47202
subst 47132 47128 47125 47201 47203
+ 19527 1
+ 1233 47195
= 47205 47206
spec 18988 19523 18989
spec 47207 19776 47208
subst 47124 47129 47126 47204 47209
subst 47124 47126 46857 47127 47210
+ 19524 1032
+ 19527 21066
= 47213 47205
= 21066 1
= 21190 19435
refl 21181
law 47217
subst 47216 605 18714 18801 47218
= 21066 18805
refl 1032
law 47221
subst 47220 623 1231 19913 47222
subst 47215 21181 19801 47219 47223
subst 47215 19801 19776 19862 47224
refl 47212
law 47226
subst 47214 1032 19776 47225 47227
+ 1 21066
= 46852 47229
= 46851 1
+ 1223 1238
+ 1224 1239
+ 47232 47233
+ 1233 19093
+ 1229 1238
+ 47235 47236
= 47237 1
+ 1238 47233
+ 1223 47239
+ 19093 47236
+ 1233 47241
= 47242 18445
= 47241 1
+ 1224 1240
+ 1229 19094
= 47246 18447
refl 47245
law 47248
subst 47247 1240 19105 19741 47249
+ 19093 18447
+ 1229 19577
= 47251 47252
spec 19619 1224 19620
spec 47253 1239 47254
subst 47244 47245 19523 47250 47255
refl 47240
law 47257
subst 47243 47239 19523 47256 47258
+ 47235 1
= 47260 19612
spec 18988 1238 18989
spec 47261 47233 47262
subst 47238 47240 19524 47259 47263
+ 47232 1030
+ 47235 46850
= 47266 47260
= 46850 1
* 214 647
* 210 1260
= 47270 1
+ 598 613
+ 622 612
= 47273 1
+ 1224 613
+ 1229 612
= 47276 18447
refl 47275
law 47278
subst 47277 613 1239 20356 47279
= 47273 20360
refl 47272
law 47282
subst 47281 598 1224 19027 47283
subst 47274 47275 47233 47280 47284
* 210 25
+ 622 599
= 47286 47287
spec 47100 5 47101
spec 47288 17 47289
subst 47271 47272 47233 47285 47290
= 46850 599
refl 1030
law 47293
subst 47292 18 647 47065 47294
subst 47268 47269 47233 47291 47295
refl 47265
law 47297
subst 47267 1030 47233 47296 47298
+ 1 46850
= 46851 47300
= 46849 1
* 210 648
* 213 658
= 47304 1
+ 599 612
+ 618 288
= 47307 1
+ 1223 612
+ 1233 288
= 47310 18445
refl 47309
law 47312
subst 47311 612 1238 20362 47313
+ 1 288
= 47307 47315
refl 47306
law 47317
subst 47316 599 1223 19021 47318
subst 47308 47309 47232 47314 47319
spec 47057 1 47058
spec 47099 94 47321
subst 47305 47306 47232 47320 47322
= 46849 610
refl 1029
law 47325
subst 47324 95 648 47106 47326
subst 47302 47303 47232 47323 47327
refl 1031
law 47329
subst 47301 1029 47232 47328 47330
subst 47231 47265 47234 47299 47331
subst 47231 47234 19524 47264 47332
refl 1033
law 47334
subst 47230 1031 19524 47333 47335
subst 46853 47212 47122 47228 47336
subst 46853 47122 46857 47211 47337
subst 46853 46857 1038 47121 47338
gen 47339
gen 47340
gen 47341
gen 47342
gen 47343
gen 47344
mp 1045 46848 47345
intro 47346
* 19067 17
* 19090 5
+ 47348 47349
* 210 21516
* 213 21497
+ 47351 47352
+ 47350 47353
= 47354 1
* 1 1239
* 1 1229
* 1 1230
* 1 1238
* 5 1239
* 5 1229
* 5 1230
* 5 1238
+ 47362 47363
+ 47361 47364
+ 47360 47365
+ 47359 47366
+ 47358 47367
+ 47357 47368
+ 47356 47369
* 19090 17
* 19067 5
+ 47371 47372
* 213 21516
* 210 21497
+ 47374 47375
+ 47373 47376
= 1 47377
= 47377 1
+ 47361 47362
+ 47359 47380
+ 47356 47381
+ 47360 47363
+ 47358 47383
+ 47357 47384
+ 47382 47385
* 5 19093
* 17 1213
* 17 19070
+ 47388 47389
+ 47387 47390
+ 47363 47391
* 5 1213
* 5 19070
* 17 1238
* 17 19093
+ 47395 47396
+ 47394 47397
+ 47393 47398
+ 47392 47399
= 47400 1
+ 47381 47385
+ 47356 47402
+ 47391 47399
+ 47363 47404
+ 47363 1
= 47405 47406
= 47404 1
+ 47358 47366
+ 47357 47409
+ 47359 47410
+ 47389 47396
+ 47388 47412
+ 47395 47413
+ 47394 47414
+ 47393 47415
+ 47387 47416
= 47417 1
+ 47359 47409
+ 47357 47419
+ 47387 47415
+ 47393 47421
+ 47393 1
= 47422 47423
+ 47394 1
+ 47387 47425
+ 47387 1
+ 47394 47427
= 47426 47428
* 17 19614
+ 47430 8
+ 47430 1
+ 5 47432
= 47431 47433
all 47434
spec 34 47359 2872
spec 47435 47358 47436
spec 47429 47366 47437
refl 47420
law 47439
subst 47424 47419 47368 47438 47440
+ 47387 47423
+ 47393 47427
= 47442 47443
spec 47435 47357 47436
spec 47444 47409 47445
subst 47418 47420 47369 47441 47446
+ 47380 47385
+ 47359 47448
+ 47390 47399
+ 47387 47450
= 47451 47427
= 47450 1
+ 47360 47364
+ 47358 47454
+ 47357 47455
+ 47361 47456
+ 47395 47412
+ 47394 47458
+ 47393 47459
+ 47388 47460
= 47461 1
+ 47361 47455
+ 47357 47463
+ 47388 47459
+ 47393 47465
= 47466 47423
= 47465 1
+ 47361 47454
+ 47358 47469
+ 47388 47458
+ 47394 47471
= 47472 47425
+ 47395 1
+ 47388 47474
+ 47388 1
+ 47395 47476
= 47475 47477
* 94 18389
+ 47479 8
+ 47479 1
+ 5 47481
= 47480 47482
all 47483
spec 34 47361 2872
spec 47484 47360 47485
spec 47478 47364 47486
refl 47470
law 47488
subst 47473 47469 47366 47487 47489
+ 47388 47425
+ 47394 47476
= 47491 47492
spec 47484 47358 47485
spec 47493 47454 47494
subst 47468 47470 47409 47490 47495
refl 47464
law 47497
subst 47467 47463 47409 47496 47498
+ 47388 47423
+ 47393 47476
= 47500 47501
spec 47484 47357 47485
spec 47502 47455 47503
subst 47462 47464 47410 47499 47504
+ 47362 47385
+ 47361 47506
+ 47389 47399
+ 47388 47508
= 47509 47476
= 47508 1
+ 47362 47384
+ 47357 47512
+ 47389 47398
+ 47393 47514
= 47515 47423
= 47514 1
+ 47362 47383
+ 47358 47518
+ 47389 47397
+ 47394 47520
= 47521 47425
+ 47389 47474
+ 47389 1
+ 47395 47524
= 47523 47525
* 94 19387
+ 47527 8
+ 47527 1
+ 5 47529
= 47528 47530
all 47531
spec 34 47362 2872
spec 47532 47360 47533
spec 47526 47363 47534
refl 47519
law 47536
subst 47522 47518 47454 47535 47537
+ 47389 47425
+ 47394 47524
= 47539 47540
spec 47532 47358 47533
spec 47541 47383 47542
subst 47517 47519 47455 47538 47543
refl 47513
law 47545
subst 47516 47512 47455 47544 47546
+ 47389 47423
+ 47393 47524
= 47548 47549
spec 47532 47357 47533
spec 47550 47384 47551
subst 47511 47513 47456 47547 47552
refl 47507
law 47554
subst 47510 47506 47456 47553 47555
+ 47390 1
+ 47388 47524
= 47557 47558
+ 47479 5
+ 47560 1
= 47561 47480
all 47562
spec 23 47361 2872
spec 47563 47362 47564
spec 47559 47385 47565
subst 47453 47507 47457 47556 47566
subst 47453 47457 47410 47505 47567
refl 47449
law 47569
subst 47452 47448 47410 47568 47570
+ 47391 1
+ 47387 47557
= 47572 47573
+ 47430 5
+ 47575 1
= 47576 47431
all 47577
spec 23 47359 2872
spec 47578 47380 47579
spec 47574 47385 47580
subst 47408 47449 47411 47571 47581
subst 47408 47411 47369 47447 47582
refl 47403
law 47584
subst 47407 47402 47369 47583 47585
+ 47392 1
+ 47363 47572
= 47587 47588
+ 47396 5
+ 47590 1
+ 47396 8
= 47591 47592
all 47593
spec 23 47356 2872
spec 47594 47381 47595
spec 47589 47385 47596
subst 47401 47403 47370 47586 47597
+ 47382 1020
+ 47392 47376
= 47600 47587
= 47376 1
+ 47357 47363
+ 47358 47360
+ 47603 47604
+ 47393 47396
+ 47394 47395
+ 47606 47607
= 47608 1
+ 47363 47604
+ 47357 47610
+ 47396 47607
+ 47393 47612
= 47613 47423
= 47612 1
+ 47363 47360
+ 47358 47616
+ 47396 47395
+ 47394 47618
= 47619 47425
+ 47396 1
+ 1 47396
= 47621 47622
spec 15 47363 2872
spec 47623 47360 47624
refl 47617
law 47626
subst 47620 47616 47383 47625 47627
+ 47396 47425
+ 47394 47621
= 47629 47630
* 94 19614
+ 47632 8
+ 47632 1
+ 5 47634
= 47633 47635
all 47636
spec 34 47363 2872
spec 47637 47358 47638
spec 47631 47360 47639
subst 47615 47617 47384 47628 47640
refl 47611
law 47642
subst 47614 47610 47384 47641 47643
+ 47606 1
+ 47393 47621
= 47645 47646
* 17 18389
+ 47648 5
+ 47649 1
+ 47648 8
= 47650 47651
all 47652
spec 23 47357 2872
spec 47653 47363 47654
spec 47647 47604 47655
subst 47609 47611 47385 47644 47656
+ 47603 1019
+ 47606 47375
= 47659 47645
= 47375 1
* 214 21914
* 210 21916
= 47663 1
* 214 21573
* 214 21773
+ 47665 47666
* 210 1224
* 210 21780
+ 47668 47669
= 47670 1
+ 47358 47666
+ 47394 47669
= 47673 47425
= 47669 1
* 5 613
* 17 612
= 47677 67
refl 47676
law 47679
subst 47678 613 1239 20356 47680
* 1224 17
spec 32073 17 32074
* 598 17
* 622 94
= 47685 21573
refl 47684
law 47687
subst 47686 598 1224 19027 47688
= 1 47685
spec 32085 17 32086
subst 47690 47684 47666 47691 47688
subst 47675 47684 47682 47689 47692
subst 47675 47682 47676 47683 47693
subst 47675 47676 47360 47681 47694
refl 47672
law 47696
subst 47674 47666 47360 47695 47697
+ 1 47669
= 47670 47699
= 47668 1
* 1 621
* 5 19089
= 47703 56
refl 47702
law 47705
subst 47704 621 1230 19908 47706
* 1216 94
spec 31421 94 31422
* 604 94
* 603 214
= 47711 1216
refl 47710
law 47713
subst 47712 604 1216 18788 47714
= 1 47711
spec 27651 94 31433
subst 47716 47710 47665 47717 47714
subst 47701 47710 47708 47715 47718
subst 47701 47708 47702 47709 47719
subst 47701 47702 47358 47707 47720
refl 47667
law 47722
subst 47700 47665 47358 47721 47723
subst 47671 47672 47604 47698 47724
* 210 21793
+ 47668 599
= 47726 47727
spec 47100 21573 47101
spec 47728 21773 47729
subst 47664 47667 47604 47725 47730
= 47375 599
refl 1019
law 47733
subst 47732 875 21914 21974 47734
subst 47661 47662 47604 47731 47735
refl 47658
law 47737
subst 47660 1019 47604 47736 47738
+ 1 47375
= 47376 47740
= 47374 1
* 210 21520
* 213 21522
= 47744 1
* 210 21511
* 210 21512
+ 47746 47747
* 213 21512
* 213 1239
+ 47749 47750
= 47751 1
+ 47357 47747
+ 47393 47750
= 47754 47423
= 47750 1
* 5 612
* 17 288
= 47758 67
refl 47757
law 47760
subst 47759 612 1238 20362 47761
* 1215 94
spec 31964 94 31965
* 603 94
* 295 214
= 47766 1216
refl 47765
law 47768
subst 47767 603 1215 18796 47769
= 1 47766
spec 31976 94 31977
subst 47771 47765 47747 47772 47769
subst 47756 47765 47763 47770 47773
subst 47756 47763 47757 47764 47774
subst 47756 47757 47363 47762 47775
refl 47753
law 47777
subst 47755 47747 47363 47776 47778
+ 1 47750
= 47751 47780
= 47749 1
* 1 622
* 5 280
= 47784 56
refl 47783
law 47786
subst 47785 622 1229 19902 47787
* 1223 17
spec 31307 17 31308
* 599 17
* 618 94
= 47792 21573
refl 47791
law 47794
subst 47793 599 1223 19021 47795
= 1 47792
spec 31319 17 31322
subst 47797 47791 47746 47798 47795
subst 47782 47791 47789 47796 47799
subst 47782 47789 47783 47790 47800
subst 47782 47783 47357 47788 47801
refl 47748
law 47803
subst 47781 47746 47357 47802 47804
subst 47752 47753 47603 47779 47805
* 213 21527
+ 47749 610
= 47807 47808
spec 47057 21511 47058
spec 47809 21512 47810
subst 47745 47748 47603 47806 47811
= 47374 610
refl 1018
law 47814
subst 47813 868 21520 21589 47815
subst 47742 47743 47603 47812 47816
refl 1020
law 47818
subst 47741 1018 47603 47817 47819
subst 47602 47658 47605 47739 47820
subst 47602 47605 47385 47657 47821
refl 47599
law 47823
subst 47601 1020 47385 47822 47824
+ 1 47376
= 47377 47826
= 47373 1
+ 47356 47359
+ 47380 47829
+ 47363 47387
+ 47390 47831
= 47832 1
+ 47359 47362
+ 47356 47834
+ 47361 47835
+ 47387 47389
+ 47363 47837
+ 47388 47838
= 47839 1
+ 47361 47834
+ 47356 47841
+ 47388 47837
+ 47363 47843
= 47844 47406
+ 47388 47427
+ 47387 47476
= 47846 47847
spec 47484 47359 47485
spec 47848 47362 47849
refl 47842
law 47851
subst 47845 47841 47381 47850 47852
+ 47388 47406
+ 47363 47476
= 47854 47855
spec 47484 47356 47485
spec 47856 47834 47857
subst 47840 47842 47382 47853 47858
+ 47362 47829
+ 47361 47860
+ 47389 47831
+ 47388 47862
= 47863 47476
= 47862 1
+ 47362 47359
+ 47356 47866
+ 47389 47387
+ 47363 47868
= 47869 47406
+ 1 47389
= 47524 47871
spec 15 47362 2872
spec 47872 47359 47873
refl 47867
law 47875
subst 47870 47866 47834 47874 47876
+ 47389 47406
+ 47363 47524
= 47878 47879
spec 47532 47356 47533
spec 47880 47359 47881
subst 47865 47867 47835 47877 47882
refl 47861
law 47884
subst 47864 47860 47835 47883 47885
spec 47559 47829 47565
subst 47833 47861 47836 47886 47887
subst 47833 47836 47382 47859 47888
+ 47380 1016
+ 47390 47372
= 47891 47557
= 47372 1
* 19105 1
* 19115 5
= 47895 1
* 1239 1
+ 47897 32914
* 1238 5
* 19093 5
+ 47899 47900
= 47901 1
+ 47356 32914
+ 47363 47900
= 47904 47406
= 47900 1
* 94 1223
* 214 1233
= 47908 1
* 21573 210
* 1224 1
* 5 604
= 47911 47912
spec 82 94 27838
spec 47913 210 47914
* 874 210
* 598 213
= 47917 1242
refl 47916
law 47919
subst 47918 874 21573 21866 47920
= 1 47917
spec 27652 1 27653
spec 27697 210 47923
subst 47922 47916 47907 47924 47920
subst 47909 47916 47910 47921 47925
subst 47909 47910 47359 47915 47926
* 214 618
= 47928 604
refl 32915
law 47930
subst 47929 599 1223 19021 47931
spec 33218 1 33219
subst 47906 32915 47907 47932 47933
subst 47906 47907 47359 47927 47934
refl 47903
law 47936
subst 47905 32914 47359 47935 47937
+ 1 47900
= 47901 47939
= 47899 1
* 17 1216
* 94 1215
= 47943 1
* 21511 214
* 21512 1
* 5 874
= 47946 47947
spec 82 17 27838
spec 47948 214 47949
* 67 214
* 867 210
= 47952 1223
refl 47951
law 47954
subst 47953 67 21511 21576 47955
= 1 47952
spec 27698 1 27699
spec 27753 214 47958
subst 47957 47951 47942 47959 47955
subst 47944 47951 47945 47956 47960
subst 47944 47945 47356 47950 47961
* 17 604
* 94 603
= 47964 874
refl 47963
law 47966
subst 47965 604 1216 18788 47967
spec 32916 1 32917
subst 47941 47963 47942 47968 47969
subst 47941 47942 47356 47962 47970
refl 47898
law 47972
subst 47940 47897 47356 47971 47973
subst 47902 47903 47829 47938 47974
* 19115 1
+ 32914 33216
= 47976 47977
* 19630 1
+ 33216 56
= 47979 47980
all 47981
spec 77 1239 2872
spec 47982 1238 47983
spec 47978 1 47984
subst 47896 47898 47829 47975 47985
= 47372 61
refl 1016
law 47988
subst 47987 614 19105 20367 47989
subst 47893 47894 47829 47986 47990
refl 47890
law 47992
subst 47892 1016 47829 47991 47993
+ 1 47372
= 47373 47995
= 47371 1
* 1231 5
* 19071 17
= 47999 1
* 1229 5
* 1230 5
+ 48001 48002
* 1213 17
* 19070 17
+ 48004 48005
= 48006 1
+ 47361 48002
+ 47388 48005
= 48009 47476
= 48005 1
* 94 1224
* 214 1229
= 48013 1
* 21512 214
= 47897 47963
spec 27754 94 27755
spec 48016 214 48017
* 867 214
* 613 210
= 48020 1223
refl 48019
law 48022
subst 48021 867 21512 21584 48023
= 1 48020
* 613 1
* 214 67
= 48026 48027
spec 27652 5 27653
spec 48028 214 48029
subst 48025 48019 48012 48030 48023
subst 48014 48019 48015 48024 48031
subst 48014 48015 47362 48018 48032
* 94 598
* 214 622
= 48035 604
refl 48034
law 48037
subst 48036 598 1224 19027 48038
spec 33267 5 33268
subst 48011 48034 48012 48039 48040
subst 48011 48012 47362 48033 48041
refl 48008
law 48043
subst 48010 48002 47362 48042 48044
+ 1 48005
= 48006 48046
= 48004 1
* 17 1215
* 94 1221
= 48050 1
* 21773 210
* 21780 1
* 17 874
= 48053 48054
spec 27754 17 27755
spec 48055 210 48056
* 66 210
* 258 213
= 48059 1242
refl 48058
law 48061
subst 48060 66 21773 21898 48062
= 1 48059
* 258 1
* 94 67
= 48065 48066
spec 27698 5 27699
spec 48067 210 48068
subst 48064 48058 48049 48069 48062
subst 48051 48058 48052 48063 48070
subst 48051 48052 47361 48057 48071
* 17 603
* 94 295
= 48074 874
refl 48073
law 48076
subst 48075 603 1215 18796 48077
spec 32867 5 32868
subst 48048 48073 48049 48078 48079
subst 48048 48049 47361 48072 48080
refl 48003
law 48082
subst 48047 48001 47361 48081 48083
subst 48007 48008 47380 48045 48084
* 19071 1
+ 32865 33265
= 48086 48087
* 19438 1
+ 33157 56
= 48089 48090
all 48091
spec 77 1229 2872
spec 48092 1230 48093
spec 48088 5 48094
subst 48000 48003 47380 48085 48095
= 47371 21511
refl 1015
law 48098
subst 48097 623 1231 19913 48099
subst 47997 47998 47380 48096 48100
refl 1017
law 48102
subst 47996 1015 47380 48101 48103
subst 47828 47890 47830 47994 48104
subst 47828 47830 47382 47889 48105
refl 1021
law 48107
subst 47827 1017 47382 48106 48108
subst 47379 47599 47386 47825 48109
subst 47379 47386 47370 47598 48110
subst 47378 1021 47370 48111 48108
+ 47385 47382
+ 47399 47392
= 48114 1
+ 47356 47368
+ 47357 48116
+ 47393 47406
+ 47363 47423
= 48118 48119
+ 47648 1
+ 5 48121
= 47651 48122
all 48123
spec 34 47357 2872
spec 48124 47356 48125
spec 48120 47368 48126
+ 47384 47382
+ 47357 48128
+ 47398 47392
+ 47393 48130
= 48131 47423
= 48130 1
+ 47356 47367
+ 47358 48134
+ 47394 47406
+ 47363 47425
= 48136 48137
* 17 19387
+ 48139 8
+ 48139 1
+ 5 48141
= 48140 48142
all 48143
spec 34 47358 2872
spec 48144 47356 48145
spec 48138 47367 48146
+ 47383 47382
+ 47358 48148
+ 47397 47392
+ 47394 48150
= 48151 47425
= 48150 1
+ 47359 47365
+ 47356 48154
+ 47360 48155
+ 47387 47413
+ 47363 48157
+ 47395 48158
= 48159 1
+ 47360 48154
+ 47356 48161
+ 47395 48157
+ 47363 48163
= 48164 47406
+ 47395 47427
+ 47387 47474
= 48166 48167
* 94 19093
+ 48169 8
+ 48169 1
+ 5 48171
= 48170 48172
all 48173
spec 34 47360 2872
spec 48174 47359 48175
spec 48168 47365 48176
refl 48162
law 48178
subst 48165 48161 47367 48177 48179
+ 47395 47406
+ 47363 47474
= 48181 48182
spec 48174 47356 48175
spec 48183 48154 48184
subst 48160 48162 48134 48180 48185
+ 47363 47382
+ 47360 48187
+ 47396 47392
+ 47395 48189
= 48190 47474
= 48189 1
+ 47363 47381
+ 47356 48193
+ 47396 47391
+ 47363 48195
= 48196 47406
= 48195 1
+ 47363 47380
+ 47359 48199
+ 47396 47390
+ 47387 48201
= 48202 47427
= 48201 1
+ 47363 47362
+ 47361 48205
+ 47396 47389
+ 47388 48207
= 48208 47476
spec 47623 47362 47624
refl 48206
law 48211
subst 48209 48205 47364 48210 48212
+ 47396 47476
+ 47388 47621
= 48214 48215
spec 47637 47361 47638
spec 48216 47362 48217
subst 48204 48206 47365 48213 48218
refl 48200
law 48220
subst 48203 48199 47365 48219 48221
+ 47396 47427
+ 47387 47621
= 48223 48224
spec 47637 47359 47638
spec 48225 47380 48226
subst 48198 48200 48154 48222 48227
refl 48194
law 48229
subst 48197 48193 48154 48228 48230
+ 47396 47406
+ 47363 47621
= 48232 48233
spec 47637 47356 47638
spec 48234 47381 48235
subst 48192 48194 48155 48231 48236
refl 48188
law 48238
subst 48191 48187 48155 48237 48239
+ 47397 1
+ 47395 47621
= 48241 48242
+ 48169 5
+ 48244 1
= 48245 48170
all 48246
spec 23 47360 2872
spec 48247 47363 48248
spec 48243 47382 48249
subst 48153 48188 48156 48240 48250
subst 48153 48156 48134 48186 48251
refl 48149
law 48253
subst 48152 48148 48134 48252 48254
+ 47398 1
+ 47394 48241
= 48256 48257
+ 48139 5
+ 48259 1
= 48260 48140
all 48261
spec 23 47358 2872
spec 48262 47383 48263
spec 48258 47382 48264
subst 48133 48149 48135 48255 48265
subst 48133 48135 48116 48147 48266
refl 48129
law 48268
subst 48132 48128 48116 48267 48269
+ 47399 1
+ 47393 48256
= 48271 48272
spec 47653 47384 47654
spec 48273 47382 48274
subst 48115 48129 48117 48270 48275
subst 48115 48117 47370 48127 48276
+ 47385 1013
+ 47399 47353
= 48279 48271
= 47353 1
+ 47356 47362
+ 47359 47361
+ 48282 48283
+ 47363 47389
+ 47387 47388
+ 48285 48286
= 48287 1
+ 47362 48283
+ 47356 48289
+ 47389 48286
+ 47363 48291
= 48292 47406
= 48291 1
+ 47362 47361
+ 47359 48295
+ 47389 47388
+ 47387 48297
= 48298 47427
spec 47872 47361 47873
refl 48296
law 48301
subst 48299 48295 47380 48300 48302
+ 47389 47427
+ 47387 47524
= 48304 48305
spec 47532 47359 47533
spec 48306 47361 48307
subst 48294 48296 47381 48303 48308
refl 48290
law 48310
subst 48293 48289 47381 48309 48311
+ 48285 1
= 48313 47879
spec 47594 47362 47595
spec 48314 48283 48315
subst 48288 48290 47382 48312 48316
+ 48282 1012
+ 48285 47352
= 48319 48313
= 47352 1
* 210 21914
* 213 21916
= 48323 1
* 210 21573
* 210 21773
+ 48325 48326
* 213 1224
* 213 21780
+ 48328 48329
= 48330 1
+ 47359 48326
+ 47387 48329
= 48333 47427
= 48329 1
* 5 622
* 17 280
= 48337 67
refl 48336
law 48339
subst 48338 622 1229 19902 48340
* 1215 17
spec 31964 17 31965
* 603 17
* 295 94
= 48345 21573
refl 48344
law 48347
subst 48346 603 1215 18796 48348
= 1 48345
spec 31976 17 31977
subst 48350 48344 48326 48351 48348
subst 48335 48344 48342 48349 48352
subst 48335 48342 48336 48343 48353
subst 48335 48336 47361 48341 48354
refl 48332
law 48356
subst 48334 48326 47361 48355 48357
+ 1 48329
= 48330 48359
= 48328 1
* 1 612
* 5 288
= 48363 56
refl 48362
law 48365
subst 48364 612 1238 20362 48366
* 1223 94
spec 31307 94 31308
* 599 94
* 618 214
= 48371 1216
refl 48370
law 48373
subst 48372 599 1223 19021 48374
= 1 48371
spec 31319 94 31322
subst 48376 48370 48325 48377 48374
subst 48361 48370 48368 48375 48378
subst 48361 48368 48362 48369 48379
subst 48361 48362 47359 48367 48380
refl 48327
law 48382
subst 48360 48325 47359 48381 48383
subst 48331 48332 48283 48358 48384
* 213 21793
+ 48328 610
= 48386 48387
spec 47057 21573 47058
spec 48388 21773 48389
subst 48324 48327 48283 48385 48390
= 47352 610
refl 1012
law 48393
subst 48392 875 21914 21974 48394
subst 48321 48322 48283 48391 48395
refl 48318
law 48397
subst 48320 1012 48283 48396 48398
+ 1 47352
= 47353 48400
= 47351 1
* 214 21520
* 210 21522
= 48404 1
* 214 21511
* 214 21512
+ 48406 48407
* 210 1239
+ 47747 48409
= 48410 1
+ 47356 48407
+ 47363 48409
= 48413 47406
= 48409 1
* 5 621
* 17 19089
= 48417 67
refl 48416
law 48419
subst 48418 621 1230 19908 48420
* 1224 94
spec 32073 94 32074
* 598 94
* 622 214
= 48425 1216
refl 48424
law 48427
subst 48426 598 1224 19027 48428
= 1 48425
spec 32085 94 32086
subst 48430 48424 48407 48431 48428
subst 48415 48424 48422 48429 48432
subst 48415 48422 48416 48423 48433
subst 48415 48416 47362 48421 48434
refl 48412
law 48436
subst 48414 48407 47362 48435 48437
+ 1 48409
= 48410 48439
= 47747 1
* 1 613
= 47757 56
refl 48442
law 48444
subst 48443 613 1239 20356 48445
* 1216 17
spec 31421 17 31422
* 604 17
= 47765 21573
refl 48449
law 48451
subst 48450 604 1216 18788 48452
= 1 47765
spec 27651 17 31433
subst 48454 48449 48406 48455 48452
subst 48441 48449 48447 48453 48456
subst 48441 48447 48442 48448 48457
subst 48441 48442 47356 48446 48458
refl 48408
law 48460
subst 48440 48406 47356 48459 48461
subst 48411 48412 48282 48438 48462
* 210 21527
+ 47747 599
= 48464 48465
spec 47100 21511 47101
spec 48466 21512 48467
subst 48405 48408 48282 48463 48468
= 47351 599
refl 1011
law 48471
subst 48470 868 21520 21589 48472
subst 48402 48403 48282 48469 48473
refl 1013
law 48475
subst 48401 1011 48282 48474 48476
subst 48281 48318 48284 48399 48477
subst 48281 48284 47382 48317 48478
refl 48278
law 48480
subst 48280 1013 47382 48479 48481
+ 1 47353
= 47354 48483
= 47350 1
+ 47357 47358
+ 47383 48486
+ 47393 47394
+ 47397 48488
= 48489 1
+ 47358 47363
+ 47357 48491
+ 47360 48492
+ 47394 47396
+ 47393 48494
+ 47395 48495
= 48496 1
+ 47360 48491
+ 47357 48498
+ 47395 48494
+ 47393 48500
= 48501 47423
+ 47395 47425
+ 47394 47474
= 48503 48504
spec 48174 47358 48175
spec 48505 47363 48506
refl 48499
law 48508
subst 48502 48498 47384 48507 48509
+ 47395 47423
+ 47393 47474
= 48511 48512
spec 48174 47357 48175
spec 48513 48491 48514
subst 48497 48499 47385 48510 48515
+ 47363 48486
+ 47360 48517
+ 47396 48488
+ 47395 48519
= 48520 47474
= 48519 1
+ 47363 47358
+ 47357 48523
+ 47396 47394
+ 47393 48525
= 48526 47423
spec 47623 47358 47624
refl 48524
law 48529
subst 48527 48523 48491 48528 48530
+ 47396 47423
= 48532 47646
spec 47637 47357 47638
spec 48533 47358 48534
subst 48522 48524 48492 48531 48535
refl 48518
law 48537
subst 48521 48517 48492 48536 48538
spec 48243 48486 48249
subst 48490 48518 48493 48539 48540
subst 48490 48493 47385 48516 48541
+ 47383 1009
+ 47397 47349
= 48544 48241
= 47349 1
* 1231 1
* 19071 5
= 48548 1
* 1230 1
+ 32071 48550
* 1213 5
* 19070 5
+ 48552 48553
= 48554 1
+ 47357 48550
+ 47393 48553
= 48557 47423
= 48553 1
* 94 1216
* 214 1215
= 48561 1
* 21573 214
spec 47913 214 47914
* 874 214
* 598 210
= 48566 1223
refl 48565
law 48568
subst 48567 874 21573 21866 48569
= 1 48566
spec 27697 214 47923
subst 48571 48565 48560 48572 48569
subst 48562 48565 48563 48570 48573
subst 48562 48563 47358 48564 48574
* 94 604
* 214 603
= 48577 604
refl 48576
law 48579
subst 48578 604 1216 18788 48580
spec 33267 1 33268
subst 48559 48576 48560 48581 48582
subst 48559 48560 47358 48575 48583
refl 48556
law 48585
subst 48558 48550 47358 48584 48586
+ 1 48553
= 48554 48588
= 48552 1
* 17 1223
* 94 1233
= 48592 1
* 21511 210
spec 47948 210 47949
* 67 210
* 867 213
= 48597 1242
refl 48596
law 48599
subst 48598 67 21511 21576 48600
= 1 48597
spec 27753 210 47958
subst 48602 48596 48591 48603 48600
subst 48593 48596 48594 48601 48604
subst 48593 48594 47357 48595 48605
* 94 618
= 48607 874
refl 32072
law 48609
subst 48608 599 1223 19021 48610
spec 32867 1 32868
subst 48590 32072 48591 48611 48612
subst 48590 48591 47357 48606 48613
refl 48551
law 48615
subst 48589 32071 47357 48614 48616
subst 48555 48556 48486 48587 48617
spec 48088 1 48094
subst 48549 48551 48486 48618 48619
= 47349 61
refl 1009
law 48622
subst 48621 623 1231 19913 48623
subst 48546 48547 48486 48620 48624
refl 48543
law 48626
subst 48545 1009 48486 48625 48627
+ 1 47349
= 47350 48629
= 47348 1
* 19105 5
* 19115 17
= 48633 1
* 1239 5
+ 48635 47899
* 1238 17
* 19093 17
+ 48637 48638
= 48639 1
+ 47360 47899
+ 47395 48638
= 48642 47474
= 48638 1
* 214 1221
= 48645 1
* 21512 210
spec 48016 210 48017
* 613 213
= 48649 1242
refl 47952
law 48651
subst 48650 867 21512 21584 48652
= 1 48649
spec 48028 210 48029
subst 48654 47952 47943 48655 48652
subst 48646 47952 48647 48653 48656
subst 48646 48647 47363 48648 48657
* 214 295
= 48659 604
refl 47964
law 48661
subst 48660 603 1215 18796 48662
spec 33218 5 33219
subst 48644 47964 47943 48663 48664
subst 48644 47943 47363 48658 48665
refl 48641
law 48667
subst 48643 47899 47363 48666 48668
+ 1 48638
= 48639 48670
= 48637 1
* 17 1224
* 94 1229
= 48674 1
* 21773 214
spec 48055 214 48056
* 66 214
* 258 210
= 48679 1223
refl 48678
law 48681
subst 48680 66 21773 21898 48682
= 1 48679
spec 48067 214 48068
subst 48684 48678 48673 48685 48682
subst 48675 48678 48676 48683 48686
subst 48675 48676 47360 48677 48687
* 17 598
* 94 622
= 48690 874
refl 48689
law 48692
subst 48691 598 1224 19027 48693
spec 32916 5 32917
subst 48672 48689 48673 48694 48695
subst 48672 48673 47360 48688 48696
refl 48636
law 48698
subst 48671 48635 47360 48697 48699
subst 48640 48641 47383 48669 48700
spec 47978 5 47984
subst 48634 48636 47383 48701 48702
= 47348 21511
refl 1008
law 48705
subst 48704 614 19105 20367 48706
subst 48631 48632 47383 48703 48707
refl 1010
law 48709
subst 48630 1008 47383 48708 48710
subst 48485 48543 48487 48628 48711
subst 48485 48487 47385 48542 48712
refl 1014
law 48714
subst 48484 1010 47385 48713 48715
subst 47355 48278 48113 48482 48716
subst 47355 48113 47370 48277 48717
subst 47355 47370 1021 48112 48718
gen 48719
gen 48720
gen 48721
gen 48722
gen 48723
gen 48724
mp 1028 47347 48725
intro 48726
+ 215 5
* 198 48728
+ 329 17
* 209 48730
+ 48729 48731
+ 21207 18402
+ 48733 19066
+ 48732 48734
= 48735 1
+ 19387 19614
+ 18389 48737
+ 19093 48738
+ 1220 48739
+ 1213 48740
+ 1212 48741
+ 1221 48742
+ 1241 48743
+ 1233 48744
+ 1232 48745
+ 1242 48746
* 209 48728
* 198 48730
+ 48748 48749
+ 21087 18386
+ 48751 19088
+ 48750 48752
= 1 48753
= 48753 1
+ 1213 21194
+ 1212 48756
+ 1241 48757
+ 1242 48758
+ 19093 19614
+ 1220 48760
+ 1221 48761
+ 1233 48762
+ 1232 48763
+ 48759 48764
+ 18389 21321
+ 1611 48766
+ 1593 48767
+ 1241 48768
+ 19614 1668
+ 1661 48770
+ 1220 48771
+ 1212 48772
+ 1562 48773
+ 48769 48774
= 48775 1
+ 48758 48764
+ 1242 48777
+ 48768 48774
+ 1241 48779
= 48780 19147
= 48779 1
+ 1233 48743
+ 1232 48783
+ 1241 48784
+ 21320 1668
+ 1652 48786
+ 19614 48787
+ 1661 48788
+ 18389 48789
+ 1611 48790
+ 1220 48791
+ 1212 48792
+ 1562 48793
+ 1593 48794
= 48795 1
+ 1241 48783
+ 1232 48797
+ 1593 48793
+ 1562 48799
= 48800 19149
spec 20039 48743 20040
refl 48798
law 48803
subst 48801 48797 48745 48802 48804
spec 20056 48783 20057
subst 48796 48798 48746 48805 48806
+ 48757 48764
+ 1241 48808
+ 48767 48774
+ 1593 48810
= 48811 19305
= 48810 1
+ 1221 48741
+ 1233 48814
+ 1232 48815
+ 1212 48816
+ 1220 48790
+ 1212 48818
+ 1562 48819
+ 1611 48820
= 48821 1
+ 1212 48815
+ 1232 48823
+ 1611 48819
+ 1562 48825
= 48826 19149
= 48825 1
+ 1212 48814
+ 1233 48829
+ 1611 48818
+ 1212 48831
= 48832 18849
spec 18498 48741 18505
refl 48830
law 48835
subst 48833 48829 48743 48834 48836
+ 1611 18849
+ 1212 18496
= 48838 48839
spec 18503 1233 18504
spec 48840 48814 48841
subst 48828 48830 48783 48837 48842
refl 48824
law 48844
subst 48827 48823 48783 48843 48845
+ 1611 19149
+ 1562 18496
= 48847 48848
spec 18503 1232 18504
spec 48849 48815 48850
subst 48822 48824 48784 48846 48851
+ 48756 48764
+ 1212 48853
+ 48766 48774
+ 1611 48855
= 48856 18496
= 48855 1
+ 1221 48740
+ 1233 48859
+ 1232 48860
+ 1213 48861
+ 1220 48789
+ 1212 48863
+ 1562 48864
+ 18389 48865
= 48866 1
+ 1213 48860
+ 1232 48868
+ 18389 48864
+ 1562 48870
= 48871 19149
= 48870 1
+ 1213 48859
+ 1233 48874
+ 18389 48863
+ 1212 48876
= 48877 18849
spec 18545 48740 18552
refl 48875
law 48880
subst 48878 48874 48814 48879 48881
+ 18389 18849
+ 1212 18543
= 48883 48884
spec 18550 1233 18551
spec 48885 48859 48886
subst 48873 48875 48815 48882 48887
refl 48869
law 48889
subst 48872 48868 48815 48888 48890
+ 18389 19149
+ 1562 18543
= 48892 48893
spec 18550 1232 18551
spec 48894 48860 48895
subst 48867 48869 48816 48891 48896
+ 21194 48764
+ 1213 48898
+ 21321 48774
+ 18389 48900
= 48901 18543
= 48900 1
+ 19093 48737
+ 1220 48904
+ 1221 48905
+ 1233 48906
+ 1232 48907
+ 18389 48908
+ 19614 48786
+ 1661 48910
+ 1220 48911
+ 1212 48912
+ 1562 48913
+ 1652 48914
= 48915 1
+ 18389 48907
+ 1232 48917
+ 1652 48913
+ 1562 48919
= 48920 19149
= 48919 1
+ 18389 48906
+ 1233 48923
+ 1652 48912
+ 1212 48925
= 48926 18849
= 48925 1
+ 18389 48905
+ 1221 48929
+ 1652 48911
+ 1220 48931
= 48932 18453
= 48931 1
+ 18389 48904
+ 1220 48935
+ 1652 48910
+ 1661 48937
= 48938 18640
+ 1652 19616
+ 19614 18547
= 48940 48941
+ 1677 8
+ 5 32210
= 48943 48944
all 48945
spec 34 18389 2872
spec 48946 19093 48947
spec 48942 48737 48948
refl 48936
law 48950
subst 48939 48935 48739 48949 48951
+ 1652 18640
+ 1661 18547
= 48953 48954
spec 48946 1220 48947
spec 48955 48904 48956
subst 48934 48936 48740 48952 48957
refl 48930
law 48959
subst 48933 48929 48740 48958 48960
+ 1652 18453
+ 1220 18547
= 48962 48963
spec 48946 1221 48947
spec 48964 48905 48965
subst 48928 48930 48859 48961 48966
refl 48924
law 48968
subst 48927 48923 48859 48967 48969
+ 1652 18849
+ 1212 18547
= 48971 48972
spec 48946 1233 48947
spec 48973 48906 48974
subst 48922 48924 48860 48970 48975
refl 48918
law 48977
subst 48921 48917 48860 48976 48978
+ 1652 19149
+ 1562 18547
= 48980 48981
spec 48946 1232 48947
spec 48982 48907 48983
subst 48916 48918 48861 48979 48984
+ 19387 48764
+ 18389 48986
+ 21320 48774
+ 1652 48988
= 48989 18547
= 48988 1
+ 19387 48763
+ 1232 48992
+ 21320 48773
+ 1562 48994
= 48995 19149
= 48994 1
+ 19387 48762
+ 1233 48998
+ 21320 48772
+ 1212 49000
= 49001 18849
= 49000 1
+ 19387 48761
+ 1221 49004
+ 21320 48771
+ 1220 49006
= 49007 18453
= 49006 1
+ 19387 48760
+ 1220 49010
+ 21320 48770
+ 1661 49012
= 49013 18640
+ 21320 19616
+ 21320 1
+ 19614 49016
= 49015 49017
+ 1678 8
+ 1678 1
+ 5 49020
= 49019 49021
all 49022
spec 34 19387 2872
spec 49023 19093 49024
spec 49018 19614 49025
refl 49011
law 49027
subst 49014 49010 48904 49026 49028
+ 21320 18640
+ 1661 49016
= 49030 49031
spec 49023 1220 49024
spec 49032 48760 49033
subst 49009 49011 48905 49029 49034
refl 49005
law 49036
subst 49008 49004 48905 49035 49037
+ 21320 18453
+ 1220 49016
= 49039 49040
spec 49023 1221 49024
spec 49041 48761 49042
subst 49003 49005 48906 49038 49043
refl 48999
law 49045
subst 49002 48998 48906 49044 49046
+ 21320 18849
+ 1212 49016
= 49048 49049
spec 49023 1233 49024
spec 49050 48762 49051
subst 48997 48999 48907 49047 49052
refl 48993
law 49054
subst 48996 48992 48907 49053 49055
+ 21320 19149
+ 1562 49016
= 49057 49058
spec 49023 1232 49024
spec 49059 48763 49060
subst 48991 48993 48908 49056 49061
refl 48987
law 49063
subst 48990 48986 48908 49062 49064
+ 21321 1
+ 1652 49016
= 49066 49067
+ 1677 5
+ 49069 1
= 49070 48943
all 49071
spec 23 18389 2872
spec 49072 19387 49073
spec 49068 48764 49074
subst 48903 48987 48909 49065 49075
subst 48903 48909 48861 48985 49076
refl 48899
law 49078
subst 48902 48898 48861 49077 49079
+ 48766 1
+ 18389 49066
= 49081 49082
+ 1652 5
+ 49084 1
= 49085 18546
all 49086
spec 23 1213 2872
spec 49087 21194 49088
spec 49083 48764 49089
subst 48858 48899 48862 49080 49090
subst 48858 48862 48816 48897 49091
refl 48854
law 49093
subst 48857 48853 48816 49092 49094
+ 48767 1
+ 1611 49081
= 49096 49097
spec 18581 48756 18582
spec 49098 48764 49099
subst 48813 48854 48817 49095 49100
subst 48813 48817 48784 48852 49101
refl 48809
law 49103
subst 48812 48808 48784 49102 49104
+ 48768 1
+ 1593 49096
= 49106 49107
spec 19648 48757 19649
spec 49108 48764 49109
subst 48782 48809 48785 49105 49110
subst 48782 48785 48746 48807 49111
refl 48778
law 49113
subst 48781 48777 48746 49112 49114
+ 48769 1
+ 1241 49106
= 49116 49117
spec 19663 48758 19664
spec 49118 48764 49119
subst 48776 48778 48747 49115 49120
+ 48759 997
+ 48769 48752
= 49123 49116
= 48752 1
+ 48762 1234
+ 48772 19072
= 49127 1
+ 1233 48761
+ 1232 49129
+ 1221 49130
+ 1212 48771
+ 1562 49132
+ 1220 49133
= 49134 1
+ 1221 49129
+ 1232 49136
+ 1220 49132
+ 1562 49138
= 49139 19149
+ 1220 18849
+ 1212 18453
= 49141 49142
spec 18643 1233 18644
spec 49143 48761 49144
refl 49137
law 49146
subst 49140 49136 48763 49145 49147
+ 1220 19149
+ 1562 18453
= 49149 49150
spec 18643 1232 18644
spec 49151 49129 49152
subst 49135 49137 48764 49148 49153
+ 48761 1234
+ 1221 49155
+ 48771 19072
+ 1220 49157
= 49158 18453
= 49157 1
+ 1233 48760
+ 1232 49161
+ 1220 49162
+ 1212 48770
+ 1562 49164
+ 1661 49165
= 49166 1
+ 1220 49161
+ 1232 49168
+ 1661 49164
+ 1562 49170
= 49171 19149
+ 1661 18849
+ 1212 18640
= 49173 49174
spec 18681 1233 18682
spec 49175 48760 49176
refl 49169
law 49178
subst 49172 49168 49129 49177 49179
+ 1661 19149
+ 1562 18640
= 49181 49182
spec 18681 1232 18682
spec 49183 49161 49184
subst 49167 49169 49130 49180 49185
+ 48760 1234
+ 1220 49187
+ 48770 19072
+ 1661 49189
= 49190 18640
= 49189 1
+ 1233 19614
+ 1232 49193
+ 19093 49194
+ 1212 1668
+ 1562 49196
+ 19614 49197
= 49198 1
+ 19093 49193
+ 1232 49200
+ 19614 49196
+ 1562 49202
= 49203 19149
+ 19614 18849
+ 1212 19616
= 49205 49206
+ 1668 8
+ 1668 1
+ 5 49209
= 49208 49210
all 49211
spec 34 19093 2872
spec 49212 1233 49213
spec 49207 19614 49214
refl 49201
law 49216
subst 49204 49200 49161 49215 49217
+ 19614 19149
+ 1562 19616
= 49219 49220
spec 49212 1232 49213
spec 49221 49193 49222
subst 49199 49201 49162 49218 49223
+ 19614 1234
+ 19093 49225
+ 1668 19072
+ 19614 49227
= 49228 19616
= 49227 1
+ 19614 1233
+ 1232 49231
+ 1668 1212
+ 1562 49233
= 49234 19149
+ 1 1668
= 49209 49236
spec 15 19614 2872
spec 49237 1233 49238
refl 49232
law 49240
subst 49235 49231 49193 49239 49241
+ 1668 19149
+ 1562 49209
= 49243 49244
+ 1667 8
+ 5 32250
= 49246 49247
all 49248
spec 34 19614 2872
spec 49249 1232 49250
spec 49245 1233 49251
subst 49230 49232 49194 49242 49252
refl 49226
law 49254
subst 49229 49225 49194 49253 49255
+ 48770 1
+ 19614 49209
= 49257 49258
+ 1668 5
+ 49260 1
= 49261 49208
all 49262
spec 23 19093 2872
spec 49263 19614 49264
spec 49259 1234 49265
subst 49192 49226 49195 49256 49266
subst 49192 49195 49162 49224 49267
refl 49188
law 49269
subst 49191 49187 49162 49268 49270
+ 48771 1
+ 1661 49257
= 49272 49273
+ 1660 5
+ 49275 1
= 49276 18677
all 49277
spec 23 1220 2872
spec 49278 48760 49279
spec 49274 1234 49280
subst 49160 49188 49163 49271 49281
subst 49160 49163 49130 49186 49282
refl 49156
law 49284
subst 49159 49155 49130 49283 49285
+ 48772 1
+ 1220 49272
= 49287 49288
spec 18695 48761 18696
spec 49289 1234 49290
subst 49128 49156 49131 49286 49291
subst 49128 49131 48764 49154 49292
+ 48762 620
+ 48772 19088
= 49295 49287
refl 49294
law 49297
subst 49296 620 1234 19939 49298
+ 1 19088
= 48752 49300
= 48751 1
+ 48760 18413
+ 48770 18419
= 49304 1
+ 1220 19614
+ 1221 49306
+ 19093 49307
+ 1661 1668
+ 1220 49309
+ 19614 49310
= 49311 1
+ 19093 49306
+ 1221 49313
+ 19614 49309
+ 1220 49315
= 49316 18453
+ 19614 18640
+ 1661 19616
= 49318 49319
spec 49212 1220 49213
spec 49320 19614 49321
refl 49314
law 49323
subst 49317 49313 48761 49322 49324
+ 19614 18453
+ 1220 19616
= 49326 49327
spec 49212 1221 49213
spec 49328 49306 49329
subst 49312 49314 48762 49325 49330
+ 19614 18413
+ 19093 49332
+ 1668 18419
+ 19614 49334
= 49335 19616
= 49334 1
+ 19614 1220
+ 1221 49338
+ 1668 1661
+ 1220 49340
= 49341 18453
spec 49237 1220 49238
refl 49339
law 49344
subst 49342 49338 49306 49343 49345
+ 1668 18453
+ 1220 49209
= 49347 49348
spec 49249 1221 49250
spec 49349 1220 49350
subst 49337 49339 49307 49346 49351
refl 49333
law 49353
subst 49336 49332 49307 49352 49354
spec 49259 18413 49265
subst 49305 49333 49308 49355 49356
subst 49305 49308 48762 49331 49357
+ 48760 296
+ 48770 18386
= 49360 49257
refl 49359
law 49362
subst 49361 296 18413 19053 49363
+ 1 18386
= 48751 49365
= 21087 1
spec 49237 19093 49238
+ 19614 288
+ 1668 287
= 49370 49209
spec 18821 214 18822
refl 49369
law 49373
subst 49371 288 19093 49372 49374
+ 1 287
= 21087 49376
spec 18813 210 18814
refl 289
law 49379
subst 49377 287 19614 49378 49380
subst 49367 49369 21196 49375 49381
subst 49367 21196 48760 49368 49382
refl 996
law 49384
subst 49366 289 48760 49383 49385
subst 49302 49359 49303 49364 49386
subst 49302 49303 48762 49358 49387
refl 997
law 49389
subst 49301 996 48762 49388 49390
subst 49125 49294 49126 49299 49391
subst 49125 49126 48764 49293 49392
refl 49122
law 49394
subst 49124 997 48764 49393 49395
+ 1 48752
= 48753 49397
= 48750 1
+ 1213 19387
+ 1242 49400
+ 1212 18389
+ 1241 49402
+ 49401 49403
+ 18389 21320
+ 1241 49405
+ 1611 1652
+ 1593 49407
+ 49406 49408
= 49409 1
+ 49400 49403
+ 1242 49411
+ 49405 49408
+ 1241 49413
= 49414 19147
= 49413 1
+ 1212 21194
+ 1241 49417
+ 1213 49418
+ 1611 21321
+ 1593 49420
+ 18389 49421
= 49422 1
+ 1213 49417
+ 1241 49424
+ 18389 49420
+ 1593 49426
= 49427 19305
+ 18389 18496
= 49429 18576
spec 18550 1212 18551
spec 49430 21194 49431
refl 49425
law 49433
subst 49428 49424 48757 49432 49434
+ 18389 19305
+ 1593 18543
= 49436 49437
spec 18550 1241 18551
spec 49438 49417 49439
subst 49423 49425 48758 49435 49440
+ 19387 49403
+ 1213 49442
+ 21320 49408
+ 18389 49444
= 49445 18543
= 49444 1
+ 19387 49402
+ 1241 49448
+ 21320 49407
+ 1593 49450
= 49451 19305
= 49450 1
+ 19387 18389
+ 1212 49454
+ 21320 1652
+ 1611 49456
= 49457 18496
+ 1 21320
= 49016 49459
spec 15 19387 2872
spec 49460 18389 49461
refl 49455
law 49463
subst 49458 49454 21194 49462 49464
+ 21320 18496
+ 1611 49016
= 49466 49467
spec 49023 1212 49024
spec 49468 18389 49469
subst 49453 49455 49417 49465 49470
refl 49449
law 49472
subst 49452 49448 49417 49471 49473
+ 21320 19305
+ 1593 49016
= 49475 49476
spec 49023 1241 49024
spec 49477 49402 49478
subst 49447 49449 49418 49474 49479
refl 49443
law 49481
subst 49446 49442 49418 49480 49482
+ 49405 1
+ 18389 49016
= 49484 49485
spec 49087 19387 49088
spec 49486 49403 49487
subst 49416 49443 49419 49483 49488
subst 49416 49419 48758 49441 49489
refl 49412
law 49491
subst 49415 49411 48758 49490 49492
+ 49406 1
+ 1241 49484
= 49494 49495
spec 19663 49400 19664
spec 49496 49403 49497
subst 49410 49412 48759 49493 49498
+ 49401 994
+ 49406 48749
= 49501 49494
= 48749 1
+ 17 214
+ 5 49504
* 209 49505
+ 94 210
+ 17 49507
* 198 49508
= 49509 1
* 209 49504
+ 609 49511
* 198 49507
+ 285 49513
= 49514 1
+ 1241 49511
+ 1593 49513
= 49517 19305
= 49513 1
+ 281 302
+ 298 228
= 49521 1
+ 1212 302
+ 1611 228
= 49524 18496
spec 18813 214 18814
refl 49523
law 49527
subst 49525 302 18389 49526 49528
+ 1 228
= 49521 49530
refl 49520
law 49532
subst 49531 281 1212 18815 49533
subst 49522 49523 49402 49529 49534
* 198 95
+ 298 687
= 49536 49537
* 194 8
+ 686 695
= 49539 49540
all 49541
spec 71 209 2872
spec 49542 17 49543
spec 49538 214 49544
subst 49519 49520 49402 49535 49545
refl 49516
law 49547
subst 49518 49511 49402 49546 49548
+ 1 49513
= 49514 49550
refl 49512
law 49552
subst 49551 609 1241 20383 49553
subst 49515 49516 49403 49549 49554
* 198 25
+ 285 687
= 49556 49557
spec 49542 5 49543
spec 49558 49504 49559
subst 49510 49512 49403 49555 49560
= 48749 687
= 48730 1
+ 49504 5
+ 49507 17
= 49565 1
+ 17 658
+ 94 25
+ 17 95
= 49568 49569
+ 214 8
+ 5 848
= 49571 49572
all 49573
spec 34 17 2872
spec 49574 5 49575
spec 49570 214 49576
+ 17 460
+ 94 455
= 49579 95
spec 21744 5 21745
refl 49578
law 49582
subst 49580 460 658 49581 49583
+ 49507 1
+ 94 459
= 49585 49586
+ 460 1
= 49588 49571
all 49589
spec 23 17 2872
spec 49590 214 49591
spec 49587 5 49592
subst 49566 49578 49567 49584 49593
subst 49566 49567 49505 49577 49594
= 48730 42
spec 21744 17 21745
refl 987
law 49598
subst 49596 331 49504 49597 49599
subst 49563 49564 49505 49595 49600
refl 994
law 49602
subst 49562 987 49505 49601 49603
subst 49503 49506 49403 49561 49604
refl 49500
law 49606
subst 49502 994 49403 49605 49607
+ 1 48749
= 48750 49609
= 48748 1
+ 1 49507
* 213 49612
+ 214 213
+ 5 49614
* 209 49615
= 49616 1
* 213 49507
+ 610 49618
* 209 49614
+ 609 49620
= 49621 1
+ 1242 49618
+ 1241 49620
= 49624 19147
= 49620 1
+ 280 301
+ 302 21206
= 49628 1
+ 1213 301
+ 18389 21206
= 49631 18543
spec 18821 210 18822
refl 49630
law 49634
subst 49632 301 19387 49633 49635
+ 1 21206
= 49628 49637
refl 49627
law 49639
subst 49638 280 1213 18823 49640
subst 49629 49630 49400 49636 49641
* 209 848
+ 302 619
= 49643 49644
* 198 8
+ 694 687
= 49646 49647
all 49648
spec 71 213 2872
spec 49649 94 49650
spec 49645 210 49651
subst 49626 49627 49400 49642 49652
refl 49623
law 49654
subst 49625 49618 49400 49653 49655
+ 1 49620
= 49621 49657
refl 49619
law 49659
subst 49658 610 1242 20377 49660
subst 49622 49623 49401 49656 49661
spec 49649 1 49650
spec 47056 49507 49663
subst 49617 49619 49401 49662 49664
= 48748 619
= 48728 1
+ 49614 5
= 49668 1
+ 94 659
+ 210 8
+ 5 459
= 49671 49672
all 49673
spec 34 94 2872
spec 49674 1 49675
spec 49573 210 49676
+ 214 20651
= 49678 848
spec 21701 1 21702
refl 49586
law 49681
subst 49679 459 659 49680 49682
+ 49614 1
+ 214 12577
= 49684 49685
+ 851 1
= 49687 49671
all 49688
spec 23 94 2872
spec 49689 210 49690
spec 49686 1 49691
subst 49669 49586 49670 49683 49692
subst 49669 49670 49612 49677 49693
= 48728 13
spec 21701 94 21702
refl 985
law 49697
subst 49695 329 49507 49696 49698
subst 49667 49585 49612 49694 49699
refl 993
law 49701
subst 49666 985 49612 49700 49702
subst 49611 49613 49401 49665 49703
refl 995
law 49705
subst 49610 993 49401 49704 49706
subst 49399 49500 49404 49608 49707
subst 49399 49404 48759 49499 49708
refl 998
law 49710
subst 49398 995 48759 49709 49711
subst 48755 49122 48765 49396 49712
subst 48755 48765 48747 49121 49713
subst 48754 998 48747 49714 49711
+ 48764 48759
+ 48774 48769
= 49717 1
+ 1242 48745
+ 1232 49719
spec 19151 48745 19158
+ 48763 48759
+ 1232 49722
+ 48773 48769
+ 1562 49724
= 49725 19149
= 49724 1
+ 1242 48744
+ 1233 49728
spec 19251 48744 19252
+ 48762 48759
+ 1233 49731
+ 48772 48769
+ 1212 49733
= 49734 18849
= 49733 1
+ 1241 48742
+ 1242 49737
+ 1221 49738
+ 1593 48791
+ 1241 49740
+ 1220 49741
= 49742 1
+ 1221 49737
+ 1242 49744
+ 1220 49740
+ 1241 49746
= 49747 19147
+ 1220 19305
+ 1593 18453
= 49749 49750
spec 18643 1241 18644
spec 49751 48742 49752
refl 49745
law 49754
subst 49748 49744 48744 49753 49755
+ 1220 19147
+ 1241 18453
= 49757 49758
spec 18643 1242 18644
spec 49759 49737 49760
subst 49743 49745 49728 49756 49761
+ 48761 48759
+ 1221 49763
+ 48771 48769
+ 1220 49765
= 49766 18453
= 49765 1
+ 1213 48739
+ 1212 49769
+ 1241 49770
+ 1242 49771
+ 1220 49772
+ 18389 48788
+ 1611 49774
+ 1593 49775
+ 1241 49776
+ 1661 49777
= 49778 1
+ 1220 49771
+ 1242 49780
+ 1661 49776
+ 1241 49782
= 49783 19147
= 49782 1
+ 1220 49770
+ 1241 49786
+ 1661 49775
+ 1593 49788
= 49789 19305
= 49788 1
+ 1220 49769
+ 1212 49792
+ 1661 49774
+ 1611 49794
= 49795 18496
+ 1661 18543
+ 18389 18640
= 49797 49798
spec 18681 1213 18682
spec 49799 48739 49800
refl 49793
law 49802
subst 49796 49792 48741 49801 49803
spec 18936 49769 18937
subst 49791 49793 48742 49804 49805
refl 49787
law 49807
subst 49790 49786 48742 49806 49808
+ 1661 19305
+ 1593 18640
= 49810 49811
spec 18681 1241 18682
spec 49812 49770 49813
subst 49785 49787 49737 49809 49814
refl 49781
law 49816
subst 49784 49780 49737 49815 49817
+ 1661 19147
+ 1241 18640
= 49819 49820
spec 18681 1242 18682
spec 49821 49771 49822
subst 49779 49781 49738 49818 49823
+ 48760 48759
+ 1220 49825
+ 48770 48769
+ 1661 49827
= 49828 18640
= 49827 1
+ 1213 48738
+ 1212 49831
+ 1241 49832
+ 1242 49833
+ 19093 49834
+ 18389 48787
+ 1611 49836
+ 1593 49837
+ 1241 49838
+ 19614 49839
= 49840 1
+ 19093 49833
+ 1242 49842
+ 19614 49838
+ 1241 49844
= 49845 19147
= 49844 1
+ 19093 49832
+ 1241 49848
+ 19614 49837
+ 1593 49850
= 49851 19305
= 49850 1
+ 19093 49831
+ 1212 49854
+ 19614 49836
+ 1611 49856
= 49857 18496
+ 19614 18543
+ 18389 19616
= 49859 49860
spec 49212 1213 49213
spec 49861 48738 49862
refl 49855
law 49864
subst 49858 49854 49769 49863 49865
+ 19614 18496
+ 1611 19616
= 49867 49868
spec 49212 1212 49213
spec 49869 49831 49870
subst 49853 49855 49770 49866 49871
refl 49849
law 49873
subst 49852 49848 49770 49872 49874
+ 19614 19305
+ 1593 19616
= 49876 49877
spec 49212 1241 49213
spec 49878 49832 49879
subst 49847 49849 49771 49875 49880
refl 49843
law 49882
subst 49846 49842 49771 49881 49883
+ 19614 19147
+ 1241 19616
= 49885 49886
spec 49212 1242 49213
spec 49887 49833 49888
subst 49841 49843 49772 49884 49889
+ 19614 48759
+ 19093 49891
+ 1668 48769
+ 19614 49893
= 49894 19616
= 49893 1
+ 19614 48758
+ 1242 49897
+ 1668 48768
+ 1241 49899
= 49900 19147
= 49899 1
+ 19614 48757
+ 1241 49903
+ 1668 48767
+ 1593 49905
= 49906 19305
= 49905 1
+ 19614 48756
+ 1212 49909
+ 1668 48766
+ 1611 49911
= 49912 18496
= 49911 1
+ 19614 21194
+ 1213 49915
+ 1668 21321
+ 18389 49917
= 49918 18543
= 49917 1
+ 19614 19387
+ 18389 49921
+ 1668 21320
+ 1652 49923
= 49924 18547
spec 49237 19387 49238
refl 49922
law 49927
subst 49925 49921 48737 49926 49928
+ 1668 18547
+ 1652 49209
= 49930 49931
spec 49249 18389 49250
spec 49932 19387 49933
subst 49920 49922 48738 49929 49934
refl 49916
law 49936
subst 49919 49915 48738 49935 49937
+ 1668 18543
+ 18389 49209
= 49939 49940
spec 49249 1213 49250
spec 49941 21194 49942
subst 49914 49916 49831 49938 49943
refl 49910
law 49945
subst 49913 49909 49831 49944 49946
+ 1668 18496
+ 1611 49209
= 49948 49949
spec 49249 1212 49250
spec 49950 48756 49951
subst 49908 49910 49832 49947 49952
refl 49904
law 49954
subst 49907 49903 49832 49953 49955
+ 1668 19305
+ 1593 49209
= 49957 49958
spec 49249 1241 49250
spec 49959 48757 49960
subst 49902 49904 49833 49956 49961
refl 49898
law 49963
subst 49901 49897 49833 49962 49964
+ 1668 19147
+ 1241 49209
= 49966 49967
spec 49249 1242 49250
spec 49968 48758 49969
subst 49896 49898 49834 49965 49970
refl 49892
law 49972
subst 49895 49891 49834 49971 49973
spec 49259 48759 49265
subst 49830 49892 49835 49974 49975
subst 49830 49835 49772 49890 49976
refl 49826
law 49978
subst 49829 49825 49772 49977 49979
spec 49274 48759 49280
subst 49768 49826 49773 49980 49981
subst 49768 49773 49738 49824 49982
refl 49764
law 49984
subst 49767 49763 49738 49983 49985
spec 49289 48759 49290
subst 49736 49764 49739 49986 49987
subst 49736 49739 49728 49762 49988
refl 49732
law 49990
subst 49735 49731 49728 49989 49991
+ 48773 1
+ 1212 49287
= 49993 49994
spec 19456 48762 19457
spec 49995 48759 49996
subst 49727 49732 49729 49992 49997
subst 49727 49729 49719 49730 49998
refl 49723
law 50000
subst 49726 49722 49719 49999 50001
+ 48774 1
+ 1562 49993
= 50003 50004
spec 19481 48763 19482
spec 50005 48759 50006
subst 49718 49723 49720 50002 50007
subst 49718 49720 48747 49721 50008
+ 48764 991
+ 48774 48734
= 50011 50003
= 48734 1
+ 48757 19671
+ 48767 19673
= 50015 1
+ 1241 48756
+ 1242 50017
+ 1212 50018
+ 1593 48766
+ 1241 50020
+ 1611 50021
= 50022 1
+ 1212 50017
+ 1242 50024
+ 1611 50020
+ 1241 50026
= 50027 19147
+ 1611 19305
+ 1593 18496
= 50029 50030
spec 18503 1241 18504
spec 50031 48756 50032
refl 50025
law 50034
subst 50028 50024 48758 50033 50035
+ 1611 19147
+ 1241 18496
= 50037 50038
spec 18503 1242 18504
spec 50039 50017 50040
subst 50023 50025 48759 50036 50041
+ 48756 19671
+ 1212 50043
+ 48766 19673
+ 1611 50045
= 50046 18496
= 50045 1
+ 1241 21194
+ 1242 50049
+ 1213 50050
+ 1593 21321
+ 1241 50052
+ 18389 50053
= 50054 1
+ 1213 50049
+ 1242 50056
+ 18389 50052
+ 1241 50058
= 50059 19147
spec 49438 21194 49439
refl 50057
law 50062
subst 50060 50056 50017 50061 50063
+ 18389 19147
+ 1241 18543
= 50065 50066
spec 18550 1242 18551
spec 50067 50049 50068
subst 50055 50057 50018 50064 50069
+ 21194 19671
+ 1213 50071
+ 21321 19673
+ 18389 50073
= 50074 18543
= 50073 1
+ 1241 19387
+ 1242 50077
+ 18389 50078
+ 1593 21320
+ 1241 50080
+ 1652 50081
= 50082 1
+ 18389 50077
+ 1242 50084
+ 1652 50080
+ 1241 50086
= 50087 19147
+ 1652 19305
+ 1593 18547
= 50089 50090
spec 48946 1241 48947
spec 50091 19387 50092
refl 50085
law 50094
subst 50088 50084 50049 50093 50095
+ 1652 19147
+ 1241 18547
= 50097 50098
spec 48946 1242 48947
spec 50099 50077 50100
subst 50083 50085 50050 50096 50101
+ 19387 19671
+ 18389 50103
+ 21320 19673
+ 1652 50105
= 50106 18547
= 50105 1
+ 19387 1241
+ 1242 50109
+ 21320 1593
+ 1241 50111
= 50112 19147
spec 49460 1241 49461
refl 50110
law 50115
subst 50113 50109 50077 50114 50116
+ 21320 19147
+ 1241 49016
= 50118 50119
spec 49023 1242 49024
spec 50120 1241 50121
subst 50108 50110 50078 50117 50122
refl 50104
law 50124
subst 50107 50103 50078 50123 50125
spec 49068 19671 49074
subst 50076 50104 50079 50126 50127
subst 50076 50079 50050 50102 50128
refl 50072
law 50130
subst 50075 50071 50050 50129 50131
spec 49083 19671 49089
subst 50048 50072 50051 50132 50133
subst 50048 50051 50018 50070 50134
refl 50044
law 50136
subst 50047 50043 50018 50135 50137
spec 49098 19671 49099
subst 50016 50044 50019 50138 50139
subst 50016 50019 48759 50042 50140
+ 48757 611
+ 48767 19066
= 50143 49096
refl 50142
law 50145
subst 50144 611 19671 20388 50146
+ 1 19066
= 48734 50148
= 48733 1
+ 21194 1214
+ 21321 18390
= 50152 1
+ 1212 49400
+ 18389 50154
+ 1611 49405
+ 1652 50156
= 50157 1
+ 18389 49400
+ 1212 50159
+ 1652 49405
+ 1611 50161
= 50162 18496
+ 1652 18543
+ 18389 18547
= 50164 50165
spec 48946 1213 48947
spec 50166 19387 50167
refl 50160
law 50169
subst 50163 50159 48756 50168 50170
+ 1652 18496
+ 1611 18547
= 50172 50173
spec 48946 1212 48947
spec 50174 49400 50175
subst 50158 50160 48757 50171 50176
+ 19387 1214
+ 18389 50178
+ 21320 18390
+ 1652 50180
= 50181 18547
= 50180 1
+ 19387 1213
+ 1212 50184
+ 21320 18389
+ 1611 50186
= 50187 18496
spec 49460 1213 49461
refl 50185
law 50190
subst 50188 50184 49400 50189 50191
spec 49468 1213 49469
subst 50183 50185 50154 50192 50193
refl 50179
law 50195
subst 50182 50178 50154 50194 50196
spec 49068 1214 49074
subst 50153 50179 50155 50197 50198
subst 50153 50155 48757 50177 50199
+ 21194 282
+ 21321 18402
= 50202 49066
refl 50201
law 50204
subst 50203 282 1214 18828 50205
+ 1 18402
= 48733 50207
= 21207 1
+ 19387 302
+ 21320 228
= 50211 49016
refl 50210
law 50213
subst 50212 302 18389 49526 50214
= 21207 49530
refl 303
law 50217
subst 50216 301 19387 49633 50218
subst 50209 50210 49454 50215 50219
subst 50209 49454 21194 49462 50220
refl 990
law 50222
subst 50208 303 21194 50221 50223
subst 50150 50201 50151 50206 50224
subst 50150 50151 48757 50200 50225
refl 991
law 50227
subst 50149 990 48757 50226 50228
subst 50013 50142 50014 50147 50229
subst 50013 50014 48759 50141 50230
refl 50010
law 50232
subst 50012 991 48759 50231 50233
+ 1 48734
= 48735 50235
= 48732 1
+ 1232 49306
+ 1221 19093
+ 1233 50239
+ 50238 50240
+ 1562 49309
+ 1212 49306
+ 50242 50243
= 50244 1
+ 49306 50240
+ 1232 50246
+ 49309 50243
+ 1562 50248
= 50249 19149
= 50248 1
+ 1221 48760
+ 1233 50252
+ 1220 50253
+ 1220 48770
+ 1212 50255
+ 1661 50256
= 50257 1
+ 1220 50252
+ 1233 50259
+ 1661 50255
+ 1212 50261
= 50262 18849
+ 1661 18453
= 50264 18690
spec 18681 1221 18682
spec 50265 48760 50266
refl 50260
law 50268
subst 50263 50259 48762 50267 50269
spec 49175 50252 49176
subst 50258 50260 48763 50270 50271
+ 19614 50240
+ 1220 50273
+ 1668 50243
+ 1661 50275
= 50276 18640
= 50275 1
+ 19614 50239
+ 1233 50279
+ 1668 49306
+ 1212 50281
= 50282 18849
= 50281 1
+ 1221 21196
+ 1220 21208
= 50286 18453
refl 50285
law 50288
subst 50287 21196 48760 49368 50289
spec 49349 19093 49350
subst 50284 50285 50252 50290 50291
refl 50280
law 50293
subst 50283 50279 50252 50292 50294
+ 1668 18849
+ 1212 49209
= 50296 50297
spec 49249 1233 49250
spec 50298 50239 50299
subst 50278 50280 50253 50295 50300
refl 50274
law 50302
subst 50277 50273 50253 50301 50303
+ 49309 1
+ 1661 49209
= 50305 50306
spec 49278 19614 49279
spec 50307 50240 50308
subst 50251 50274 50254 50304 50309
subst 50251 50254 48763 50272 50310
refl 50247
law 50312
subst 50250 50246 48763 50311 50313
+ 50242 1
+ 1562 50305
= 50315 50316
spec 19481 49306 19482
spec 50317 50240 50318
subst 50245 50247 48764 50314 50319
+ 50238 988
+ 50242 48731
= 50322 50315
= 48731 1
* 213 49505
* 209 49508
= 50326 1
* 213 49504
+ 618 50328
* 209 49507
+ 281 50330
= 50331 1
+ 1233 50328
+ 1212 50330
= 50334 18849
= 50330 1
+ 295 288
+ 294 287
= 50338 1
+ 1221 288
+ 1220 287
= 50341 18453
refl 50340
law 50343
subst 50342 288 19093 49372 50344
= 50338 49376
refl 50337
law 50347
subst 50346 295 1221 19042 50348
subst 50339 50340 50239 50345 50349
* 209 95
+ 294 619
= 50351 50352
spec 49649 17 49650
spec 50353 214 50354
subst 50336 50337 50239 50350 50355
refl 50333
law 50357
subst 50335 50328 50239 50356 50358
+ 1 50330
= 50331 50360
refl 50329
law 50362
subst 50361 618 1233 19934 50363
subst 50332 50333 50240 50359 50364
* 209 25
+ 281 619
= 50366 50367
spec 49649 5 49650
spec 50368 49504 50369
subst 50327 50329 50240 50365 50370
= 48731 619
refl 988
law 50373
subst 50372 987 49505 49601 50374
subst 50324 50325 50240 50371 50375
refl 50321
law 50377
subst 50323 988 50240 50376 50378
+ 1 48731
= 48732 50380
= 48729 1
* 209 49612
* 198 49615
= 50384 1
+ 619 50330
* 198 49614
+ 694 50387
= 50388 1
+ 1232 50330
+ 1562 50387
= 50391 19149
= 50387 1
+ 246 236
= 50394 1
+ 1661 236
= 50396 18640
refl 50341
law 50398
subst 50397 287 19614 49378 50399
+ 1 236
= 50394 50401
refl 50338
law 50403
subst 50402 294 1220 19048 50404
subst 50395 50341 49306 50400 50405
* 198 848
+ 246 687
= 50407 50408
spec 49542 94 49543
spec 50409 210 50410
subst 50393 50338 49306 50406 50411
refl 50390
law 50413
subst 50392 50330 49306 50412 50414
+ 1 50387
= 50388 50416
refl 50386
law 50418
subst 50417 619 1232 19928 50419
subst 50389 50390 50238 50415 50420
spec 49542 1 49543
spec 49648 49507 50422
subst 50385 50386 50238 50421 50423
= 48729 687
refl 986
law 50426
subst 50425 985 49612 49700 50427
subst 50382 50383 50238 50424 50428
refl 989
law 50430
subst 50381 986 50238 50429 50431
subst 50237 50321 50241 50379 50432
subst 50237 50241 48764 50320 50433
refl 992
law 50435
subst 50236 989 48764 50434 50436
subst 48736 50010 49716 50234 50437
subst 48736 49716 48747 50009 50438
subst 48736 48747 998 49715 50439
gen 50440
gen 50441
gen 50442
gen 50443
gen 50444
gen 50445
gen 50446
gen 50447
mp 1007 48727 50448
intro 50449
+ 510 513
+ 50451 94
+ 50452 471
+ 964 198
+ 50453 50454
+ 967 216
+ 50455 50456
= 50457 1
+ 193 15597
+ 197 50459
+ 194 50460
+ 198 50461
+ 209 50462
+ 213 50463
+ 210 50464
+ 214 50465
+ 94 50466
+ 17 50467
+ 5 50468
+ 1 50469
+ 950 214
+ 50471 21143
+ 13619 209
+ 50472 50473
+ 50451 197
+ 50475 921
+ 50474 50476
= 1 50477
= 50477 1
+ 197 513
+ 198 50480
+ 209 50481
+ 213 50482
+ 210 50483
+ 94 50484
+ 5 50485
+ 193 515
+ 194 50487
+ 214 50488
+ 17 50489
+ 1 50490
+ 50486 50491
+ 198 50488
+ 209 50493
+ 213 50494
+ 214 50495
+ 17 50496
+ 513 510
+ 197 50498
+ 210 50499
+ 94 50500
+ 5 50501
+ 50497 50502
= 50503 1
+ 1 50468
+ 5 50505
+ 94 8
+ 5 95
= 50507 50508
all 50509
spec 34 5 2872
spec 50510 1 50511
spec 32 50468 50512
+ 50485 50491
+ 5 50514
+ 50496 50502
+ 17 50516
= 50517 25
= 50516 1
+ 17 50466
+ 1 50520
+ 94 50521
+ 513 15606
+ 193 50523
+ 197 50524
+ 194 50525
+ 198 50526
+ 209 50527
+ 213 50528
+ 210 50529
+ 94 50530
+ 5 50531
+ 214 50532
= 50533 1
+ 94 50520
+ 1 50535
+ 214 50531
+ 5 50537
= 50538 8
+ 214 95
+ 94 848
= 50540 50541
spec 49674 17 49675
spec 50542 50466 50543
refl 50536
law 50545
subst 50539 50535 50468 50544 50546
spec 49573 50520 49676
subst 50534 50536 50505 50547 50548
+ 50484 50491
+ 94 50550
+ 50495 50502
+ 214 50552
= 50553 848
= 50552 1
+ 214 50464
+ 17 50556
+ 1 50557
+ 210 50558
+ 210 50528
+ 94 50560
+ 5 50561
+ 213 50562
= 50563 1
+ 210 50557
+ 1 50565
+ 213 50561
+ 5 50567
= 50568 8
= 50567 1
+ 210 50556
+ 17 50571
+ 213 50560
+ 94 50573
= 50574 95
+ 213 459
+ 210 12577
= 50576 50577
+ 209 8
+ 5 20650
= 50579 50580
all 50581
spec 34 210 2872
spec 50582 214 50583
spec 50578 50464 50584
refl 50572
law 50586
subst 50575 50571 50466 50585 50587
+ 213 95
+ 94 12577
= 50589 50590
spec 50582 17 50583
spec 50591 50556 50592
subst 50570 50572 50520 50588 50593
refl 50566
law 50595
subst 50569 50565 50520 50594 50596
+ 213 8
+ 5 12577
= 50598 50599
spec 50582 1 50583
spec 50600 50557 50601
subst 50564 50566 50521 50597 50602
+ 50483 50491
+ 210 50604
+ 50494 50502
+ 213 50606
= 50607 12577
= 50606 1
+ 214 50463
+ 17 50610
+ 1 50611
+ 213 50612
+ 210 50527
+ 94 50614
+ 5 50615
+ 209 50616
= 50617 1
+ 213 50611
+ 1 50619
+ 209 50615
+ 5 50621
= 50622 8
= 50621 1
+ 213 50610
+ 17 50625
+ 209 50614
+ 94 50627
= 50628 95
+ 209 459
+ 210 20650
= 50630 50631
+ 198 8
+ 5 20530
= 50633 50634
all 50635
spec 34 213 2872
spec 50636 214 50637
spec 50632 50463 50638
refl 50626
law 50640
subst 50629 50625 50556 50639 50641
+ 209 95
+ 94 20650
= 50643 50644
spec 50636 17 50637
spec 50645 50610 50646
subst 50624 50626 50557 50642 50647
refl 50620
law 50649
subst 50623 50619 50557 50648 50650
spec 50636 1 50637
spec 50581 50611 50652
subst 50618 50620 50558 50651 50653
+ 50482 50491
+ 213 50655
+ 50493 50502
+ 209 50657
= 50658 20650
= 50657 1
+ 214 50462
+ 17 50661
+ 1 50662
+ 209 50663
+ 210 50526
+ 94 50665
+ 5 50666
+ 198 50667
= 50668 1
+ 209 50662
+ 1 50670
+ 198 50666
+ 5 50672
= 50673 8
= 50672 1
+ 209 50661
+ 17 50676
+ 198 50665
+ 94 50678
= 50679 95
+ 198 459
+ 210 20530
= 50681 50682
+ 194 8
+ 5 488
= 50684 50685
all 50686
spec 34 209 2872
spec 50687 214 50688
spec 50683 50462 50689
refl 50677
law 50691
subst 50680 50676 50610 50690 50692
+ 198 95
+ 94 20530
= 50694 50695
spec 50687 17 50688
spec 50696 50661 50697
subst 50675 50677 50611 50693 50698
refl 50671
law 50700
subst 50674 50670 50611 50699 50701
spec 50687 1 50688
spec 50635 50662 50703
subst 50669 50671 50612 50702 50704
+ 50481 50491
+ 209 50706
+ 50488 50502
+ 198 50708
= 50709 20530
= 50708 1
+ 214 50461
+ 17 50712
+ 1 50713
+ 198 50714
+ 210 50525
+ 94 50716
+ 5 50717
+ 194 50718
= 50719 1
+ 198 50713
+ 1 50721
+ 194 50717
+ 5 50723
= 50724 8
= 50723 1
+ 198 50712
+ 17 50727
+ 194 50716
+ 94 50729
= 50730 95
+ 194 459
+ 210 488
= 50732 50733
+ 197 8
+ 5 20551
= 50735 50736
all 50737
spec 34 198 2872
spec 50738 214 50739
spec 50734 50461 50740
refl 50728
law 50742
subst 50731 50727 50661 50741 50743
+ 194 95
+ 94 488
= 50745 50746
spec 50738 17 50739
spec 50747 50712 50748
subst 50726 50728 50662 50744 50749
refl 50722
law 50751
subst 50725 50721 50662 50750 50752
spec 50738 1 50739
spec 50686 50713 50754
subst 50720 50722 50663 50753 50755
+ 50480 50491
+ 198 50757
+ 50487 50502
+ 194 50759
= 50760 488
= 50759 1
+ 194 50459
+ 214 50763
+ 17 50764
+ 1 50765
+ 197 50766
+ 197 50523
+ 210 50768
+ 94 50769
+ 5 50770
+ 193 50771
= 50772 1
+ 197 50765
+ 1 50774
+ 193 50770
+ 5 50776
= 50777 8
= 50776 1
+ 197 50764
+ 17 50780
+ 193 50769
+ 94 50782
= 50783 95
= 50782 1
+ 197 50763
+ 214 50786
+ 193 50768
+ 210 50788
= 50789 459
+ 193 20551
+ 193 1
+ 197 50792
= 50791 50793
+ 513 8
+ 513 1
+ 5 50796
= 50795 50797
all 50798
spec 34 197 2872
spec 50799 194 50800
spec 50794 50459 50801
refl 50787
law 50803
subst 50790 50786 50461 50802 50804
+ 193 459
+ 210 50792
= 50806 50807
spec 50799 214 50800
spec 50808 50763 50809
subst 50785 50787 50712 50805 50810
refl 50781
law 50812
subst 50784 50780 50712 50811 50813
+ 193 95
+ 94 50792
= 50815 50816
spec 50799 17 50800
spec 50817 50764 50818
subst 50779 50781 50713 50814 50819
refl 50775
law 50821
subst 50778 50774 50713 50820 50822
+ 193 8
+ 5 50792
= 50824 50825
spec 50799 1 50800
spec 50826 50765 50827
subst 50773 50775 50714 50823 50828
+ 513 50491
+ 197 50830
+ 515 50502
+ 193 50832
= 50833 50792
= 50832 1
+ 513 50490
+ 1 50836
+ 515 50501
+ 5 50838
= 50839 8
= 50838 1
+ 513 50489
+ 17 50842
+ 515 50500
+ 94 50844
= 50845 95
= 50844 1
+ 513 50488
+ 214 50848
+ 515 50499
+ 210 50850
= 50851 459
= 50850 1
+ 513 50487
+ 194 50854
+ 515 50498
+ 197 50856
= 50857 20551
+ 515 50796
+ 515 1
+ 513 50860
= 50859 50861
+ 510 8
+ 5 16262
= 50863 50864
all 50865
spec 34 513 2872
spec 50866 193 50867
spec 50862 515 50868
refl 50855
law 50870
subst 50858 50854 50459 50869 50871
+ 515 20551
+ 197 50860
= 50873 50874
spec 50866 194 50867
spec 50875 50487 50876
subst 50853 50855 50763 50872 50877
refl 50849
law 50879
subst 50852 50848 50763 50878 50880
+ 515 459
+ 210 50860
= 50882 50883
spec 50866 214 50867
spec 50884 50488 50885
subst 50847 50849 50764 50881 50886
refl 50843
law 50888
subst 50846 50842 50764 50887 50889
+ 515 95
+ 94 50860
= 50891 50892
spec 50866 17 50867
spec 50893 50489 50894
subst 50841 50843 50765 50890 50895
refl 50837
law 50897
subst 50840 50836 50765 50896 50898
+ 515 8
+ 5 50860
= 50900 50901
spec 50866 1 50867
spec 50902 50490 50903
subst 50835 50837 50766 50899 50904
refl 50831
law 50906
subst 50834 50830 50766 50905 50907
+ 50487 1
+ 193 50860
= 50909 50910
+ 513 5
+ 50912 1
= 50913 50795
all 50914
spec 23 197 2872
spec 50915 513 50916
spec 50911 50491 50917
subst 50762 50831 50767 50908 50918
subst 50762 50767 50714 50829 50919
refl 50758
law 50921
subst 50761 50757 50714 50920 50922
+ 50488 1
+ 194 50909
= 50924 50925
+ 197 5
+ 50927 1
= 50928 50735
all 50929
spec 23 198 2872
spec 50930 50480 50931
spec 50926 50491 50932
subst 50711 50758 50715 50923 50933
subst 50711 50715 50663 50756 50934
refl 50707
law 50936
subst 50710 50706 50663 50935 50937
+ 50493 1
+ 198 50924
= 50939 50940
+ 194 5
+ 50942 1
= 50943 50684
all 50944
spec 23 209 2872
spec 50945 50481 50946
spec 50941 50491 50947
subst 50660 50707 50664 50938 50948
subst 50660 50664 50612 50705 50949
refl 50656
law 50951
subst 50659 50655 50612 50950 50952
+ 50494 1
+ 209 50939
= 50954 50955
+ 489 1
= 50957 50633
all 50958
spec 23 213 2872
spec 50959 50482 50960
spec 50956 50491 50961
subst 50609 50656 50613 50953 50962
subst 50609 50613 50558 50654 50963
refl 50605
law 50965
subst 50608 50604 50558 50964 50966
+ 50495 1
+ 213 50954
= 50968 50969
+ 209 5
+ 50971 1
= 50972 50579
all 50973
spec 23 210 2872
spec 50974 50483 50975
spec 50970 50491 50976
subst 50555 50605 50559 50967 50977
subst 50555 50559 50521 50603 50978
refl 50551
law 50980
subst 50554 50550 50521 50979 50981
+ 50496 1
+ 214 50968
= 50983 50984
spec 49689 50484 49690
spec 50985 50491 50986
subst 50519 50551 50522 50982 50987
subst 50519 50522 50505 50549 50988
refl 50515
law 50990
subst 50518 50514 50505 50989 50991
+ 50497 1
+ 17 50983
= 50993 50994
+ 927 1
= 50996 50507
all 50997
spec 23 5 2872
spec 50998 50485 50999
spec 50995 50491 51000
subst 50504 50515 50506 50992 51001
subst 50504 50506 50470 50513 51002
+ 50486 968
+ 50497 50476
= 51005 50993
= 50476 1
+ 1 49504
+ 50488 51008
+ 5 49507
+ 50499 51010
= 51011 1
+ 214 50487
+ 17 51013
+ 1 51014
+ 194 51015
+ 210 50498
+ 94 51017
+ 5 51018
+ 197 51019
= 51020 1
+ 194 51014
+ 1 51022
+ 197 51018
+ 5 51024
= 51025 8
= 51024 1
+ 194 51013
+ 17 51028
+ 197 51017
+ 94 51030
= 51031 95
+ 197 459
+ 210 20551
= 51033 51034
all 50826
spec 34 194 2872
spec 51036 214 51037
spec 51035 50487 51038
refl 51029
law 51040
subst 51032 51028 50489 51039 51041
+ 197 95
+ 94 20551
= 51043 51044
spec 51036 17 51037
spec 51045 51013 51046
subst 51027 51029 50490 51042 51047
refl 51023
law 51049
subst 51026 51022 50490 51048 51050
spec 51036 1 51037
spec 50737 51014 51052
subst 51021 51023 50491 51051 51053
+ 50487 51008
+ 194 51055
+ 50498 51010
+ 197 51057
= 51058 20551
= 51057 1
+ 214 515
+ 17 51061
+ 1 51062
+ 193 51063
+ 210 510
+ 94 51065
+ 5 51066
+ 513 51067
= 51068 1
+ 193 51062
+ 1 51070
+ 513 51066
+ 5 51072
= 51073 8
= 51072 1
+ 193 51061
+ 17 51076
+ 513 51065
+ 94 51078
= 51079 95
+ 513 459
+ 210 50796
= 51081 51082
all 50902
spec 34 193 2872
spec 51084 214 51085
spec 51083 515 51086
refl 51077
law 51088
subst 51080 51076 51013 51087 51089
+ 513 95
+ 94 50796
= 51091 51092
spec 51084 17 51085
spec 51093 51061 51094
subst 51075 51077 51014 51090 51095
refl 51071
law 51097
subst 51074 51070 51014 51096 51098
spec 51084 1 51085
spec 50798 51062 51100
subst 51069 51071 51015 51099 51101
+ 515 51008
+ 193 51103
+ 510 51010
+ 513 51105
= 51106 50796
= 51105 1
+ 515 49504
+ 1 51109
+ 510 49507
+ 5 51111
= 51112 8
= 51111 1
+ 515 214
+ 17 51115
+ 510 210
+ 94 51117
= 51118 95
spec 15 515 2872
spec 16264 214 51120
refl 51116
law 51122
subst 51119 51115 51061 51121 51123
+ 510 95
+ 94 16262
= 51125 51126
+ 508 8
+ 508 1
+ 5 51129
= 51128 51130
all 51131
spec 34 515 2872
spec 51132 17 51133
spec 51127 214 51134
subst 51114 51116 51062 51124 51135
refl 51110
law 51137
subst 51113 51109 51062 51136 51138
spec 51132 1 51133
spec 50865 49504 51140
subst 51108 51110 51063 51139 51141
refl 51104
law 51143
subst 51107 51103 51063 51142 51144
+ 50498 1
+ 513 16262
= 51146 51147
+ 515 5
+ 51149 1
= 51150 50900
all 51151
spec 23 193 2872
spec 51152 515 51153
spec 51148 51008 51154
subst 51060 51104 51064 51145 51155
subst 51060 51064 51015 51102 51156
refl 51056
law 51158
subst 51059 51055 51015 51157 51159
+ 50499 1
+ 197 51146
= 51161 51162
+ 193 5
+ 51164 1
= 51165 50824
all 51166
spec 23 194 2872
spec 51167 50487 51168
spec 51163 51008 51169
subst 51012 51056 51016 51160 51170
subst 51012 51016 50491 51054 51171
+ 50488 932
+ 50499 921
= 51174 51161
= 921 1
+ 49504 1
+ 49507 5
= 51178 1
+ 17 954
spec 49574 1 49575
spec 50509 214 51181
+ 17 848
+ 94 851
= 51184 95
spec 21744 1 21745
refl 51183
law 51187
subst 51185 848 954 51186 51188
spec 49587 1 49592
subst 51179 51183 51180 51189 51190
subst 51179 51180 51008 51182 51191
= 921 13
refl 932
law 51194
subst 51193 331 49504 49597 51195
subst 51176 51177 51008 51192 51196
refl 51173
law 51198
subst 51175 932 51008 51197 51199
+ 1 921
= 50476 51201
= 50475 1
+ 50487 194
+ 50498 197
= 51205 1
+ 194 515
+ 193 51207
+ 513 20551
+ 197 50796
= 51209 51210
spec 51084 194 51085
spec 51211 515 51212
+ 193 930
+ 510 197
+ 513 51215
= 51216 50796
spec 16264 194 51120
refl 51214
law 51219
subst 51217 930 51207 51218 51220
spec 51148 194 51154
subst 51206 51214 51208 51221 51222
subst 51206 51208 50488 51213 51223
+ 1 197
= 50475 51225
spec 16264 193 51120
refl 967
law 51228
subst 51226 950 50487 51227 51229
subst 51203 51204 50488 51224 51230
refl 968
law 51232
subst 51202 967 50488 51231 51233
subst 51007 51173 51009 51200 51234
subst 51007 51009 50491 51172 51235
refl 51004
law 51237
subst 51006 968 50491 51236 51238
+ 1 50476
= 50477 51240
= 50474 1
+ 94 50482
+ 5 12468
+ 51243 51244
+ 214 50493
+ 213 209
+ 17 51247
+ 51246 51248
= 51249 1
+ 5 50484
+ 94 51251
+ 214 25
= 51253 51183
spec 49674 5 49675
spec 51254 50484 51255
+ 50482 51244
+ 94 51257
+ 50493 51248
+ 214 51259
= 51260 848
= 51259 1
+ 213 50481
+ 210 51263
+ 5 51264
+ 209 51265
+ 209 50488
+ 213 51267
+ 17 51268
+ 198 51269
= 51270 1
+ 209 51264
+ 5 51272
+ 198 51268
+ 17 51274
= 51275 25
= 51274 1
+ 209 51263
+ 210 51278
+ 198 51267
+ 213 51280
= 51281 12577
+ 198 20650
+ 209 20530
= 51283 51284
spec 50687 213 50688
spec 51285 50481 51286
refl 51279
law 51288
subst 51282 51278 50483 51287 51289
+ 198 12577
+ 213 20530
= 51291 51292
spec 50687 210 50688
spec 51293 51263 51294
subst 51277 51279 50484 51290 51295
refl 51273
law 51297
subst 51276 51272 50484 51296 51298
+ 198 25
+ 17 20530
= 51300 51301
spec 50687 5 50688
spec 51302 51264 51303
subst 51271 51273 51251 51299 51304
+ 50481 51244
+ 209 51306
+ 50488 51248
+ 198 51308
= 51309 20530
= 51308 1
+ 213 50480
+ 210 51312
+ 5 51313
+ 198 51314
+ 209 50487
+ 213 51316
+ 17 51317
+ 194 51318
= 51319 1
+ 198 51313
+ 5 51321
+ 194 51317
+ 17 51323
= 51324 25
= 51323 1
+ 198 51312
+ 210 51327
+ 194 51316
+ 213 51329
= 51330 12577
+ 194 20650
+ 209 488
= 51332 51333
spec 50738 213 50739
spec 51334 50480 51335
refl 51328
law 51337
subst 51331 51327 51263 51336 51338
+ 194 12577
+ 213 488
= 51340 51341
spec 50738 210 50739
spec 51342 51312 51343
subst 51326 51328 51264 51339 51344
refl 51322
law 51346
subst 51325 51321 51264 51345 51347
+ 194 25
+ 17 488
= 51349 51350
spec 50738 5 50739
spec 51351 51313 51352
subst 51320 51322 51265 51348 51353
+ 50480 51244
+ 198 51355
+ 50487 51248
+ 194 51357
= 51358 488
= 51357 1
+ 213 513
+ 210 51361
+ 5 51362
+ 197 51363
+ 209 515
+ 213 51365
+ 17 51366
+ 193 51367
= 51368 1
+ 197 51362
+ 5 51370
+ 193 51366
+ 17 51372
= 51373 25
= 51372 1
+ 197 51361
+ 210 51376
+ 193 51365
+ 213 51378
= 51379 12577
+ 193 20650
+ 209 50792
= 51381 51382
spec 50799 213 50800
spec 51383 513 51384
refl 51377
law 51386
subst 51380 51376 51312 51385 51387
+ 193 12577
+ 213 50792
= 51389 51390
spec 50799 210 50800
spec 51391 51361 51392
subst 51375 51377 51313 51388 51393
refl 51371
law 51395
subst 51374 51370 51313 51394 51396
+ 193 25
+ 17 50792
= 51398 51399
spec 50799 5 50800
spec 51400 51362 51401
subst 51369 51371 51314 51397 51402
+ 513 51244
+ 197 51404
+ 515 51248
+ 193 51406
= 51407 50792
= 51406 1
+ 513 12468
+ 5 51410
+ 515 51247
+ 17 51412
= 51413 25
= 51412 1
+ 513 213
+ 210 51416
+ 515 209
+ 213 51418
= 51419 12577
+ 1 515
= 50860 51421
spec 15 513 2872
spec 51422 213 51423
refl 51417
law 51425
subst 51420 51416 51361 51424 51426
+ 515 12577
+ 213 50860
= 51428 51429
spec 50866 210 50867
spec 51430 213 51431
subst 51415 51417 51362 51427 51432
refl 51411
law 51434
subst 51414 51410 51362 51433 51435
+ 515 25
+ 17 50860
= 51437 51438
spec 50866 5 50867
spec 51439 12468 51440
subst 51409 51411 51363 51436 51441
refl 51405
law 51443
subst 51408 51404 51363 51442 51444
spec 50911 51244 50917
subst 51360 51405 51364 51445 51446
subst 51360 51364 51314 51403 51447
refl 51356
law 51449
subst 51359 51355 51314 51448 51450
spec 50926 51244 50932
subst 51311 51356 51315 51451 51452
subst 51311 51315 51265 51354 51453
refl 51307
law 51455
subst 51310 51306 51265 51454 51456
spec 50941 51244 50947
subst 51262 51307 51266 51457 51458
subst 51262 51266 51251 51305 51459
refl 51258
law 51461
subst 51261 51257 51251 51460 51462
+ 51246 1
+ 214 50939
= 51464 51465
spec 49689 50482 49690
spec 51466 51244 51467
subst 51250 51258 51252 51463 51468
subst 51250 51252 50486 51256 51469
+ 51243 965
+ 51246 50473
= 51472 51464
+ 13619 1
+ 17 12577
= 51474 51475
spec 50998 210 50999
spec 51476 213 51477
refl 51471
law 51479
subst 51473 965 51244 51478 51480
+ 1 50473
= 50474 51482
= 50472 1
+ 94 50480
+ 209 198
+ 51485 51486
+ 198 194
+ 51013 51488
= 51489 1
+ 50480 51486
+ 94 51491
+ 50487 51488
+ 214 51493
= 51494 848
= 51493 1
+ 198 513
+ 209 51497
+ 197 51498
+ 198 51207
+ 193 51500
= 51501 1
+ 197 51497
+ 209 51503
+ 198 51208
= 51505 20530
+ 193 488
+ 194 50792
= 51507 51508
spec 50799 198 50800
spec 51509 513 51510
refl 51504
law 51512
subst 51506 51503 50481 51511 51513
+ 193 20530
+ 198 50792
= 51515 51516
spec 50799 209 50800
spec 51517 51497 51518
subst 51502 51504 50482 51514 51519
+ 513 51486
+ 197 51521
+ 515 51488
+ 193 51523
= 51524 50792
= 51523 1
+ 209 919
+ 198 930
= 51528 20530
spec 51422 198 51423
refl 51527
law 51531
subst 51529 919 51497 51530 51532
+ 515 20530
+ 198 50860
= 51534 51535
spec 50866 209 50867
spec 51536 198 51537
subst 51526 51527 51498 51533 51538
refl 51522
law 51540
subst 51525 51521 51498 51539 51541
spec 50911 51486 50917
subst 51496 51522 51499 51542 51543
subst 51496 51499 50482 51520 51544
refl 51492
law 51546
subst 51495 51491 50482 51545 51547
+ 51013 1
+ 214 50909
= 51549 51550
spec 49689 50480 49690
spec 51551 51486 51552
subst 51490 51492 51243 51548 51553
+ 51485 962
+ 51013 21143
= 51556 51549
+ 1 194
= 488 51558
spec 15 198 2872
spec 51559 209 51560
refl 51555
law 51562
subst 51557 962 51486 51561 51563
+ 1 21143
= 50472 51565
= 50471 1
+ 50480 94
+ 50487 214
= 51569 1
+ 94 513
+ 197 51571
+ 193 848
+ 214 50792
= 51573 51574
spec 50799 94 50800
spec 51575 513 51576
+ 513 94
+ 197 51578
+ 193 51115
= 51580 50792
spec 51422 94 51423
refl 51579
law 51583
subst 51581 51578 51571 51582 51584
spec 50911 94 50917
subst 51570 51579 51572 51585 51586
subst 51570 51572 51485 51577 51587
= 50471 954
spec 51422 197 51423
refl 961
law 51591
subst 51589 957 50480 51590 51592
subst 51567 51568 51485 51588 51593
refl 963
law 51595
subst 51566 961 51485 51594 51596
subst 51484 51555 51487 51564 51597
subst 51484 51487 51243 51554 51598
refl 966
law 51600
subst 51483 963 51243 51599 51601
subst 51242 51471 51245 51481 51602
subst 51242 51245 50486 51470 51603
refl 969
law 51605
subst 51241 966 50486 51604 51606
subst 50479 51004 50492 51239 51607
subst 50479 50492 50470 51003 51608
subst 50478 969 50470 51609 51606
+ 214 51268
+ 17 51611
+ 1 51612
+ 210 50481
+ 94 51614
+ 5 51615
+ 51613 51616
+ 198 50499
+ 209 51618
+ 210 51619
+ 94 51620
+ 5 51621
+ 213 50488
+ 214 51623
+ 17 51624
+ 51622 51625
= 51626 1
+ 51612 51616
+ 1 51628
+ 51621 51625
+ 5 51630
= 51631 8
= 51630 1
+ 5 50467
+ 17 51634
spec 49570 50467 49576
+ 51611 51616
+ 17 51637
+ 51620 51625
+ 94 51639
= 51640 95
= 51639 1
+ 94 50465
+ 5 51643
+ 214 51644
+ 214 50529
+ 17 51646
+ 210 51647
= 51648 1
+ 214 51643
+ 5 51650
+ 210 51646
+ 17 51652
= 51653 25
+ 210 848
+ 214 459
= 51655 51656
all 50600
spec 34 214 2872
spec 51658 94 51659
spec 51657 50465 51660
refl 51651
law 51662
subst 51654 51650 50467 51661 51663
+ 210 25
+ 17 459
= 51665 51666
spec 51658 5 51659
spec 51667 51643 51668
subst 51649 51651 51634 51664 51669
+ 51268 51616
+ 214 51671
+ 51619 51625
+ 210 51673
= 51674 459
= 51673 1
+ 210 50463
+ 94 51677
+ 5 51678
+ 213 51679
+ 213 50527
+ 214 51681
+ 17 51682
+ 209 51683
= 51684 1
+ 213 51678
+ 5 51686
+ 209 51682
+ 17 51688
= 51689 25
= 51688 1
+ 213 51677
+ 94 51692
+ 209 51681
+ 214 51694
= 51695 848
+ 209 12577
+ 213 20650
= 51697 51698
spec 50636 210 50637
spec 51699 50463 51700
refl 51693
law 51702
subst 51696 51692 50465 51701 51703
+ 209 848
+ 214 20650
= 51705 51706
spec 50636 94 50637
spec 51707 51677 51708
subst 51691 51693 51643 51704 51709
refl 51687
law 51711
subst 51690 51686 51643 51710 51712
+ 209 25
+ 17 20650
= 51714 51715
spec 50636 5 50637
spec 51716 51678 51717
subst 51685 51687 51644 51713 51718
+ 51267 51616
+ 213 51720
+ 51618 51625
+ 209 51722
= 51723 20650
= 51722 1
+ 210 50462
+ 94 51726
+ 5 51727
+ 209 51728
+ 213 50526
+ 214 51730
+ 17 51731
+ 198 51732
= 51733 1
+ 209 51727
+ 5 51735
+ 198 51731
+ 17 51737
= 51738 25
= 51737 1
+ 209 51726
+ 94 51741
+ 198 51730
+ 214 51743
= 51744 848
spec 51293 50462 51294
refl 51742
law 51747
subst 51745 51741 51677 51746 51748
+ 198 848
+ 214 20530
= 51750 51751
spec 50687 94 50688
spec 51752 51726 51753
subst 51740 51742 51678 51749 51754
refl 51736
law 51756
subst 51739 51735 51678 51755 51757
spec 51302 51727 51303
subst 51734 51736 51679 51758 51759
+ 50488 51616
+ 209 51761
+ 50499 51625
+ 198 51763
= 51764 20530
= 51763 1
+ 198 50460
+ 210 51767
+ 94 51768
+ 5 51769
+ 194 51770
+ 194 50524
+ 213 51772
+ 214 51773
+ 17 51774
+ 197 51775
= 51776 1
+ 194 51769
+ 5 51778
+ 197 51774
+ 17 51780
= 51781 25
= 51780 1
+ 194 51768
+ 94 51784
+ 197 51773
+ 214 51786
= 51787 848
= 51786 1
+ 194 51767
+ 210 51790
+ 197 51772
+ 213 51792
= 51793 12577
+ 197 488
+ 194 20551
= 51795 51796
spec 51036 198 51037
spec 51797 50460 51798
refl 51791
law 51800
subst 51794 51790 50462 51799 51801
+ 197 12577
+ 213 20551
= 51803 51804
spec 51036 210 51037
spec 51805 51767 51806
subst 51789 51791 51726 51802 51807
refl 51785
law 51809
subst 51788 51784 51726 51808 51810
+ 197 848
+ 214 20551
= 51812 51813
spec 51036 94 51037
spec 51814 51768 51815
subst 51783 51785 51727 51811 51816
refl 51779
law 51818
subst 51782 51778 51727 51817 51819
+ 197 25
+ 17 20551
= 51821 51822
spec 51036 5 51037
spec 51823 51769 51824
subst 51777 51779 51728 51820 51825
+ 50487 51616
+ 194 51827
+ 50498 51625
+ 197 51829
= 51830 20551
= 51829 1
+ 197 15597
+ 198 51833
+ 210 51834
+ 94 51835
+ 5 51836
+ 193 51837
+ 193 15606
+ 194 51839
+ 213 51840
+ 214 51841
+ 17 51842
+ 513 51843
= 51844 1
+ 193 51836
+ 5 51846
+ 513 51842
+ 17 51848
= 51849 25
= 51848 1
+ 193 51835
+ 94 51852
+ 513 51841
+ 214 51854
= 51855 848
= 51854 1
+ 193 51834
+ 210 51858
+ 513 51840
+ 213 51860
= 51861 12577
= 51860 1
+ 193 51833
+ 198 51864
+ 513 51839
+ 194 51866
= 51867 488
+ 513 50792
+ 193 50796
= 51869 51870
spec 51084 197 51085
spec 51871 15597 51872
refl 51865
law 51874
subst 51868 51864 50460 51873 51875
+ 513 488
+ 194 50796
= 51877 51878
spec 51084 198 51085
spec 51879 51833 51880
subst 51863 51865 51767 51876 51881
refl 51859
law 51883
subst 51862 51858 51767 51882 51884
+ 513 12577
+ 213 50796
= 51886 51887
spec 51084 210 51085
spec 51888 51834 51889
subst 51857 51859 51768 51885 51890
refl 51853
law 51892
subst 51856 51852 51768 51891 51893
+ 513 848
+ 214 50796
= 51895 51896
spec 51084 94 51085
spec 51897 51835 51898
subst 51851 51853 51769 51894 51899
refl 51847
law 51901
subst 51850 51846 51769 51900 51902
+ 513 25
+ 17 50796
= 51904 51905
spec 51084 5 51085
spec 51906 51836 51907
subst 51845 51847 51770 51903 51908
+ 515 51616
+ 193 51910
+ 510 51625
+ 513 51912
= 51913 50796
= 51912 1
+ 515 51615
+ 5 51916
+ 510 51624
+ 17 51918
= 51919 25
= 51918 1
+ 515 51614
+ 94 51922
+ 510 51623
+ 214 51924
= 51925 848
= 51924 1
+ 515 50481
+ 210 51928
+ 510 50488
+ 213 51930
= 51931 12577
= 51930 1
+ 515 50480
+ 198 51934
+ 510 50487
+ 194 51936
= 51937 488
= 51936 1
+ 197 15596
+ 193 15605
= 51941 50792
spec 16264 513 51120
refl 51940
law 51944
subst 51942 15596 15597 51943 51945
+ 510 50792
+ 193 16262
= 51947 51948
spec 51132 197 51133
spec 51949 513 51950
subst 51939 51940 51833 51946 51951
refl 51935
law 51953
subst 51938 51934 51833 51952 51954
+ 510 488
+ 194 16262
= 51956 51957
spec 51132 198 51133
spec 51958 50480 51959
subst 51933 51935 51834 51955 51960
refl 51929
law 51962
subst 51932 51928 51834 51961 51963
+ 510 12577
+ 213 16262
= 51965 51966
spec 51132 210 51133
spec 51967 50481 51968
subst 51927 51929 51835 51964 51969
refl 51923
law 51971
subst 51926 51922 51835 51970 51972
+ 510 848
+ 214 16262
= 51974 51975
spec 51132 94 51133
spec 51976 51614 51977
subst 51921 51923 51836 51973 51978
refl 51917
law 51980
subst 51920 51916 51836 51979 51981
+ 510 25
+ 17 16262
= 51983 51984
spec 51132 5 51133
spec 51985 51615 51986
subst 51915 51917 51837 51982 51987
refl 51911
law 51989
subst 51914 51910 51837 51988 51990
spec 51148 51616 51154
subst 51832 51911 51838 51991 51992
subst 51832 51838 51770 51909 51993
refl 51828
law 51995
subst 51831 51827 51770 51994 51996
spec 51163 51616 51169
subst 51766 51828 51771 51997 51998
subst 51766 51771 51728 51826 51999
refl 51762
law 52001
subst 51765 51761 51728 52000 52002
+ 51618 1
+ 198 51161
= 52004 52005
spec 50945 50488 50946
spec 52006 51616 52007
subst 51725 51762 51729 52003 52008
subst 51725 51729 51679 51760 52009
refl 51721
law 52011
subst 51724 51720 51679 52010 52012
+ 51619 1
+ 209 52004
= 52014 52015
spec 50959 51267 50960
spec 52016 51616 52017
subst 51676 51721 51680 52013 52018
subst 51676 51680 51644 51719 52019
refl 51672
law 52021
subst 51675 51671 51644 52020 52022
+ 51620 1
+ 210 52014
= 52024 52025
+ 20651 1
= 52027 50598
all 52028
spec 23 214 2872
spec 52029 51268 52030
spec 52026 51616 52031
subst 51642 51672 51645 52023 52032
subst 51642 51645 51634 51670 52033
refl 51638
law 52035
subst 51641 51637 51634 52034 52036
+ 51621 1
+ 94 52024
= 52038 52039
spec 49590 51611 49591
spec 52040 51616 52041
subst 51633 51638 51635 52037 52042
subst 51633 51635 50469 51636 52043
refl 51629
law 52045
subst 51632 51628 50469 52044 52046
+ 51622 1
+ 5 52038
= 52048 52049
spec 23 1 2872
spec 22 51612 52051
spec 52050 51616 52052
subst 51627 51629 50470 52047 52053
+ 51613 959
+ 51622 50456
= 52056 52048
= 50456 1
+ 50481 51010
+ 17 49614
+ 50488 52060
= 52061 1
+ 210 50480
+ 94 52063
+ 5 52064
+ 198 52065
+ 213 50487
+ 214 52067
+ 17 52068
+ 194 52069
= 52070 1
+ 198 52064
+ 5 52072
+ 194 52068
+ 17 52074
= 52075 25
= 52074 1
+ 198 52063
+ 94 52078
+ 194 52067
+ 214 52080
= 52081 848
spec 51342 50480 51343
refl 52079
law 52084
subst 52082 52078 51614 52083 52085
+ 194 848
+ 214 488
= 52087 52088
spec 50738 94 50739
spec 52089 52063 52090
subst 52077 52079 51615 52086 52091
refl 52073
law 52093
subst 52076 52072 51615 52092 52094
spec 51351 52064 51352
subst 52071 52073 51616 52095 52096
+ 50480 51010
+ 198 52098
+ 50487 52060
+ 194 52100
= 52101 488
= 52100 1
+ 210 513
+ 94 52104
+ 5 52105
+ 197 52106
+ 213 515
+ 214 52108
+ 17 52109
+ 193 52110
= 52111 1
+ 197 52105
+ 5 52113
+ 193 52109
+ 17 52115
= 52116 25
= 52115 1
+ 197 52104
+ 94 52119
+ 193 52108
+ 214 52121
= 52122 848
spec 51391 513 51392
refl 52120
law 52125
subst 52123 52119 52063 52124 52126
spec 51575 52104 51576
subst 52118 52120 52064 52127 52128
refl 52114
law 52130
subst 52117 52113 52064 52129 52131
spec 51400 52105 51401
subst 52112 52114 52065 52132 52133
+ 513 51010
+ 197 52135
+ 515 52060
+ 193 52137
= 52138 50792
= 52137 1
+ 513 49507
+ 5 52141
+ 515 49614
+ 17 52143
= 52144 25
= 52143 1
+ 513 210
+ 94 52147
+ 515 213
+ 214 52149
= 52150 848
spec 51422 210 51423
refl 52148
law 52153
subst 52151 52147 52104 52152 52154
+ 515 848
+ 214 50860
= 52156 52157
spec 50866 94 50867
spec 52158 210 52159
subst 52146 52148 52105 52155 52160
refl 52142
law 52162
subst 52145 52141 52105 52161 52163
spec 51439 49507 51440
subst 52140 52142 52106 52164 52165
refl 52136
law 52167
subst 52139 52135 52106 52166 52168
spec 50911 51010 50917
subst 52103 52136 52107 52169 52170
subst 52103 52107 52065 52134 52171
refl 52099
law 52173
subst 52102 52098 52065 52172 52174
spec 50926 51010 50932
subst 52062 52099 52066 52175 52176
subst 52062 52066 51616 52097 52177
+ 50481 921
+ 50488 216
= 52180 50924
= 216 1
+ 49614 17
= 52183 1
+ 94 964
spec 51254 210 51255
+ 214 850
= 52187 848
spec 21701 5 21702
refl 51184
law 52190
subst 52188 851 964 52189 52191
spec 49686 5 49691
subst 52184 51184 52185 52192 52193
subst 52184 52185 51010 52186 52194
= 216 42
refl 921
law 52197
subst 52196 329 49507 49696 52198
subst 52182 51178 51010 52195 52199
refl 52179
law 52201
subst 52181 921 51010 52200 52202
+ 1 216
= 50456 52204
= 967 1
+ 50480 198
= 51204 1
+ 197 919
= 51214 50792
refl 52209
law 52211
subst 52210 919 51497 51530 52212
spec 50911 198 50917
subst 52208 52209 51503 52213 52214
subst 52208 51503 50481 51511 52215
= 967 51558
refl 958
law 52218
subst 52217 957 50480 51590 52219
subst 52206 52207 50481 52216 52220
refl 959
law 52222
subst 52205 958 50481 52221 52223
subst 52058 52179 52059 52203 52224
subst 52058 52059 51616 52178 52225
refl 52055
law 52227
subst 52057 959 51616 52226 52228
+ 1 50456
= 50457 52230
= 50455 1
+ 17 51623
+ 214 209
+ 1 52234
+ 52233 52235
+ 209 50499
+ 94 52237
+ 210 198
+ 5 52239
+ 52238 52240
= 52241 1
+ 1 51611
+ 17 52243
spec 50509 51611 51181
+ 51623 52235
+ 17 52246
+ 52237 52240
+ 94 52248
= 52249 95
= 52248 1
+ 214 51267
+ 1 52252
+ 213 52253
+ 210 51618
+ 5 52255
+ 209 52256
= 52257 1
+ 213 52252
+ 1 52259
+ 209 52255
+ 5 52261
= 52262 8
spec 50632 51267 50638
refl 52260
law 52265
subst 52263 52259 51611 52264 52266
spec 50581 52252 50652
subst 52258 52260 52243 52267 52268
+ 50488 52235
+ 213 52270
+ 50499 52240
+ 209 52272
= 52273 20650
= 52272 1
+ 214 51316
+ 1 52276
+ 194 52277
+ 198 50498
+ 210 52279
+ 5 52280
+ 197 52281
= 52282 1
+ 194 52276
+ 1 52284
+ 197 52280
+ 5 52286
= 52287 8
= 52286 1
+ 214 51329
+ 197 52279
+ 210 52291
= 52292 459
+ 197 20530
+ 198 20551
= 52294 52295
spec 51036 209 51037
spec 52296 50487 52297
refl 52290
law 52299
subst 52293 51329 51267 52298 52300
spec 51035 51316 51038
subst 52289 52290 52252 52301 52302
refl 52285
law 52304
subst 52288 52284 52252 52303 52305
spec 50737 52276 51052
subst 52283 52285 52253 52306 52307
+ 50487 52235
+ 194 52309
+ 50498 52240
+ 197 52311
= 52312 20551
= 52311 1
+ 214 51365
+ 1 52315
+ 193 52316
+ 198 510
+ 210 52318
+ 5 52319
+ 513 52320
= 52321 1
+ 193 52315
+ 1 52323
+ 513 52319
+ 5 52325
= 52326 8
= 52325 1
+ 214 51378
+ 513 52318
+ 210 52330
= 52331 459
+ 513 20530
+ 198 50796
= 52333 52334
spec 51084 209 51085
spec 52335 515 52336
refl 52329
law 52338
subst 52332 51378 51316 52337 52339
spec 51083 51365 51086
subst 52328 52329 52276 52340 52341
refl 52324
law 52343
subst 52327 52323 52276 52342 52344
spec 50798 52315 51100
subst 52322 52324 52277 52345 52346
+ 515 52235
+ 193 52348
+ 510 52240
+ 513 52350
= 52351 50796
= 52350 1
+ 515 52234
+ 1 52354
+ 510 52239
+ 5 52356
= 52357 8
= 52356 1
+ 214 51418
+ 510 198
+ 210 52361
= 52362 459
spec 16264 209 51120
refl 52360
law 52365
subst 52363 51418 51365 52364 52366
+ 510 459
+ 210 16262
= 52368 52369
spec 51132 214 51133
spec 52370 209 52371
subst 52359 52360 52315 52367 52372
refl 52355
law 52374
subst 52358 52354 52315 52373 52375
spec 50865 52234 51140
subst 52353 52355 52316 52376 52377
refl 52349
law 52379
subst 52352 52348 52316 52378 52380
spec 51148 52235 51154
subst 52314 52349 52317 52381 52382
subst 52314 52317 52277 52347 52383
refl 52310
law 52385
subst 52313 52309 52277 52384 52386
spec 51163 52235 51169
subst 52275 52310 52278 52387 52388
subst 52275 52278 52253 52308 52389
refl 52271
law 52391
subst 52274 52270 52253 52390 52392
+ 52237 1
+ 209 51161
= 52394 52395
spec 50959 50488 50960
spec 52396 52235 52397
subst 52251 52271 52254 52393 52398
subst 52251 52254 52243 52269 52399
refl 52247
law 52401
subst 52250 52246 52243 52400 52402
+ 52238 1
+ 94 52394
= 52404 52405
spec 49590 51623 49591
spec 52406 52235 52407
subst 52242 52247 52244 52403 52408
subst 52242 52244 51613 52245 52409
+ 52233 955
+ 52238 50454
= 52412 52404
+ 964 1
= 52414 49672
spec 22 214 52051
spec 52415 209 52416
refl 52411
law 52418
subst 52413 955 52235 52417 52419
+ 1 50454
= 50455 52421
= 50453 1
+ 17 50487
+ 213 194
+ 52424 52425
+ 94 50498
+ 209 197
+ 52427 52428
= 52429 1
+ 50487 52425
+ 17 52431
+ 50498 52428
+ 94 52433
= 52434 95
= 52433 1
+ 213 51207
+ 193 52437
+ 197 510
+ 209 52439
+ 513 52440
= 52441 1
+ 213 51208
+ 513 52439
+ 209 52444
= 52445 20650
refl 52443
law 52447
subst 52446 51208 50488 51213 52448
+ 513 20650
+ 209 50796
= 52450 52451
spec 51084 213 51085
spec 52452 51207 52453
subst 52442 52443 51623 52449 52454
+ 515 52425
+ 193 52456
+ 510 52428
+ 513 52458
= 52459 50796
= 52458 1
+ 213 930
+ 209 51215
= 52463 20650
refl 52462
law 52465
subst 52464 930 51207 51218 52466
+ 510 20650
+ 209 16262
= 52468 52469
spec 51132 213 51133
spec 52470 194 52471
subst 52461 52462 52437 52467 52472
refl 52457
law 52474
subst 52460 52456 52437 52473 52475
spec 51148 52425 51154
subst 52436 52457 52438 52476 52477
subst 52436 52438 51623 52455 52478
refl 52432
law 52480
subst 52435 52431 51623 52479 52481
+ 52427 1
+ 94 51146
= 52483 52484
spec 49590 50487 49591
spec 52485 52425 52486
subst 52430 52432 52233 52482 52487
+ 52424 952
+ 52427 471
= 52490 52483
= 20551 51225
spec 15 194 2872
spec 52492 213 52493
refl 52489
law 52495
subst 52491 952 52425 52494 52496
+ 1 471
= 50453 52498
= 50452 1
+ 50487 17
+ 50498 94
= 52502 1
+ 17 515
+ 193 52504
spec 51093 515 51094
+ 515 17
+ 193 52507
+ 510 94
+ 513 52509
= 52510 50796
spec 16264 17 51120
refl 52508
law 52513
subst 52511 52507 52504 52512 52514
spec 51148 17 51154
subst 52503 52508 52505 52515 52516
subst 52503 52505 52424 52506 52517
= 50452 648
refl 951
law 52520
subst 52519 950 50487 51227 52521
subst 52500 52501 52424 52518 52522
refl 953
law 52524
subst 52499 951 52424 52523 52525
subst 52423 52489 52426 52497 52526
subst 52423 52426 52233 52488 52527
refl 956
law 52529
subst 52422 953 52233 52528 52530
subst 52232 52411 52236 52420 52531
subst 52232 52236 51613 52410 52532
refl 960
law 52534
subst 52231 956 51613 52533 52535
subst 50458 52055 51617 52229 52536
subst 50458 51617 50470 52054 52537
subst 50458 50470 969 51610 52538
gen 52539
gen 52540
gen 52541
gen 52542
gen 52543
gen 52544
gen 52545
gen 52546
gen 52547
gen 52548
gen 52549
gen 52550
gen 52551
gen 52552
mp 984 50450 52553
intro 52554
+ 199 210
+ 1147 52556
+ 927 513
+ 52557 52558
+ 931 216
+ 52559 52560
= 52561 1
+ 316 213
+ 15596 52563
+ 331 193
+ 52564 52565
+ 51215 198
+ 52567 921
+ 52566 52568
= 1 52569
= 52569 1
+ 193 513
+ 197 52572
+ 198 52573
+ 213 52574
+ 210 52575
+ 94 52576
+ 5 52577
+ 209 51207
+ 214 52579
+ 17 52580
+ 1 52581
+ 52578 52582
+ 209 50763
+ 213 52584
+ 214 52585
+ 17 52586
+ 198 52439
+ 210 52588
+ 94 52589
+ 5 52590
+ 52587 52591
= 52592 1
+ 52577 52582
+ 5 52594
+ 52586 52591
+ 17 52596
= 52597 25
= 52596 1
+ 52576 52582
+ 94 52600
+ 52585 52591
+ 214 52602
= 52603 848
= 52602 1
+ 52575 52582
+ 210 52606
+ 52584 52591
+ 213 52608
= 52609 12577
= 52608 1
+ 52574 52582
+ 213 52612
+ 50763 52591
+ 209 52614
= 52615 20650
= 52614 1
+ 209 50461
+ 214 52618
+ 17 52619
+ 1 52620
+ 198 52621
+ 198 50525
+ 210 52623
+ 94 52624
+ 5 52625
+ 194 52626
= 52627 1
+ 198 52620
+ 1 52629
+ 194 52625
+ 5 52631
= 52632 8
= 52631 1
+ 198 52619
+ 17 52635
+ 194 52624
+ 94 52637
= 52638 95
= 52637 1
+ 198 52618
+ 214 52641
+ 194 52623
+ 210 52643
= 52644 459
+ 194 20530
+ 198 488
= 52646 52647
spec 50738 209 50739
spec 52648 50461 52649
refl 52642
law 52651
subst 52645 52641 50463 52650 52652
spec 50734 52618 50740
subst 52640 52642 50610 52653 52654
refl 52636
law 52656
subst 52639 52635 50610 52655 52657
spec 50747 52619 50748
subst 52634 52636 50611 52658 52659
refl 52630
law 52661
subst 52633 52629 50611 52660 52662
spec 50686 52620 50754
subst 52628 52630 50612 52663 52664
+ 52573 52582
+ 198 52666
+ 50459 52591
+ 194 52668
= 52669 488
= 52668 1
+ 214 52584
+ 17 52672
+ 1 52673
+ 197 52674
+ 198 50768
+ 210 52676
+ 94 52677
+ 5 52678
+ 193 52679
= 52680 1
+ 197 52673
+ 1 52682
+ 193 52678
+ 5 52684
= 52685 8
= 52684 1
+ 197 52672
+ 17 52688
+ 193 52677
+ 94 52690
= 52691 95
= 52690 1
+ 197 52584
+ 214 52694
+ 193 52676
+ 210 52696
= 52697 459
= 52696 1
+ 209 50786
+ 198 50788
= 52701 20530
refl 52700
law 52703
subst 52702 50786 50461 50802 52704
spec 51517 50763 51518
subst 52699 52700 52618 52705 52706
refl 52695
law 52708
subst 52698 52694 52618 52707 52709
spec 50808 52584 50809
subst 52693 52695 52619 52710 52711
refl 52689
law 52713
subst 52692 52688 52619 52712 52714
spec 50817 52672 50818
subst 52687 52689 52620 52715 52716
refl 52683
law 52718
subst 52686 52682 52620 52717 52719
spec 50826 52673 50827
subst 52681 52683 52621 52720 52721
+ 52572 52582
+ 197 52723
+ 15597 52591
+ 193 52725
= 52726 50792
= 52725 1
+ 194 15597
+ 209 52729
+ 214 52730
+ 17 52731
+ 1 52732
+ 193 52733
+ 197 15606
+ 198 52735
+ 210 52736
+ 94 52737
+ 5 52738
+ 513 52739
= 52740 1
+ 193 52732
+ 1 52742
+ 513 52738
+ 5 52744
= 52745 8
= 52744 1
+ 193 52731
+ 17 52748
+ 513 52737
+ 94 52750
= 52751 95
= 52750 1
+ 193 52730
+ 214 52754
+ 513 52736
+ 210 52756
= 52757 459
= 52756 1
+ 193 52729
+ 209 52760
+ 513 52735
+ 198 52762
= 52763 20530
spec 51211 15597 51212
refl 52761
law 52766
subst 52764 52760 50763 52765 52767
spec 52335 52729 52336
subst 52759 52761 52584 52768 52769
refl 52755
law 52771
subst 52758 52754 52584 52770 52772
spec 51083 52730 51086
subst 52753 52755 52672 52773 52774
refl 52749
law 52776
subst 52752 52748 52672 52775 52777
spec 51093 52731 51094
subst 52747 52749 52673 52778 52779
refl 52743
law 52781
subst 52746 52742 52673 52780 52782
spec 50798 52732 51100
subst 52741 52743 52674 52783 52784
+ 513 52582
+ 193 52786
+ 515 52591
+ 513 52788
= 52789 50796
= 52788 1
+ 513 52581
+ 1 52792
+ 515 52590
+ 5 52794
= 52795 8
= 52794 1
+ 513 52580
+ 17 52798
+ 515 52589
+ 94 52800
= 52801 95
= 52800 1
+ 513 52579
+ 214 52804
+ 515 52588
+ 210 52806
= 52807 459
= 52806 1
+ 513 51207
+ 209 52810
+ 515 52439
+ 198 52812
= 52813 20530
spec 50875 515 50876
refl 52811
law 52816
subst 52814 52810 52729 52815 52817
spec 51536 51207 51537
subst 52809 52811 52730 52818 52819
refl 52805
law 52821
subst 52808 52804 52730 52820 52822
spec 50884 52579 50885
subst 52803 52805 52731 52823 52824
refl 52799
law 52826
subst 52802 52798 52731 52825 52827
spec 50893 52580 50894
subst 52797 52799 52732 52828 52829
refl 52793
law 52831
subst 52796 52792 52732 52830 52832
spec 50902 52581 50903
subst 52791 52793 52733 52833 52834
refl 52787
law 52836
subst 52790 52786 52733 52835 52837
+ 15597 1
= 52839 50861
spec 51152 513 51153
spec 52840 52582 52841
subst 52728 52787 52734 52838 52842
subst 52728 52734 52674 52785 52843
refl 52724
law 52845
subst 52727 52723 52674 52844 52846
+ 50459 1
+ 193 52839
= 52848 52849
spec 50915 52572 50916
spec 52850 52582 52851
subst 52671 52724 52675 52847 52852
subst 52671 52675 52621 52722 52853
refl 52667
law 52855
subst 52670 52666 52621 52854 52856
+ 50763 1
+ 194 52848
= 52858 52859
spec 50930 52573 50931
spec 52860 52582 52861
subst 52617 52667 52622 52857 52862
subst 52617 52622 50612 52665 52863
refl 52613
law 52865
subst 52616 52612 50612 52864 52866
+ 52584 1
+ 209 52858
= 52868 52869
spec 50959 52574 50960
spec 52870 52582 52871
subst 52611 52613 50613 52867 52872
subst 52611 50613 50558 50654 52873
refl 52607
law 52875
subst 52610 52606 50558 52874 52876
+ 52585 1
+ 213 52868
= 52878 52879
spec 50974 52575 50975
spec 52880 52582 52881
subst 52605 52607 50559 52877 52882
subst 52605 50559 50521 50603 52883
refl 52601
law 52885
subst 52604 52600 50521 52884 52886
+ 52586 1
+ 214 52878
= 52888 52889
spec 49689 52576 49690
spec 52890 52582 52891
subst 52599 52601 50522 52887 52892
subst 52599 50522 50505 50549 52893
refl 52595
law 52895
subst 52598 52594 50505 52894 52896
+ 52587 1
+ 17 52888
= 52898 52899
spec 50998 52577 50999
spec 52900 52582 52901
subst 52593 52595 50506 52897 52902
subst 52593 50506 50470 50513 52903
+ 52578 933
+ 52587 52568
= 52906 52898
= 52568 1
+ 52579 51008
+ 52588 51010
= 52910 1
+ 214 51207
+ 17 52912
+ 1 52913
+ 209 52914
+ 210 52439
+ 94 52916
+ 5 52917
+ 198 52918
= 52919 1
+ 209 52913
+ 1 52921
+ 198 52917
+ 5 52923
= 52924 8
= 52923 1
+ 209 52912
+ 17 52927
+ 198 52916
+ 94 52929
= 52930 95
spec 50683 51207 50689
refl 52928
law 52933
subst 52931 52927 52580 52932 52934
spec 50696 52912 50697
subst 52926 52928 52581 52935 52936
refl 52922
law 52938
subst 52925 52921 52581 52937 52939
spec 50635 52913 50703
subst 52920 52922 52582 52940 52941
+ 51207 51008
+ 209 52943
+ 52439 51010
+ 198 52945
= 52946 20530
= 52945 1
+ 194 51063
+ 197 51067
= 52950 1
+ 194 51062
+ 1 52952
+ 197 51066
+ 5 52954
= 52955 8
= 52954 1
+ 194 51061
+ 17 52958
+ 197 51065
+ 94 52960
= 52961 95
spec 51035 515 51038
refl 52959
law 52964
subst 52962 52958 52912 52963 52965
spec 51045 51061 51046
subst 52957 52959 52913 52966 52967
refl 52953
law 52969
subst 52956 52952 52913 52968 52970
spec 50737 51062 51052
subst 52951 52953 52914 52971 52972
+ 194 51103
+ 197 51105
= 52975 20551
refl 52974
law 52977
subst 52976 51103 51063 51142 52978
+ 52439 1
+ 197 16262
= 52980 52981
spec 51167 515 51168
spec 52982 51008 52983
subst 52948 52974 52949 52979 52984
subst 52948 52949 52914 52973 52985
refl 52944
law 52987
subst 52947 52943 52914 52986 52988
+ 52588 1
+ 198 52980
= 52990 52991
spec 50945 51207 50946
spec 52992 51008 52993
subst 52911 52944 52915 52989 52994
subst 52911 52915 52582 52942 52995
+ 52579 932
+ 52588 921
= 52998 52990
refl 52997
law 53000
subst 52999 932 51008 51197 53001
= 52568 51201
= 52567 1
+ 51207 209
+ 52439 198
= 53006 1
+ 194 51365
spec 52296 515 52297
+ 194 51418
+ 197 52361
= 53011 20551
refl 53010
law 53013
subst 53012 51418 51365 52364 53014
spec 52982 209 52983
subst 53007 53010 53008 53015 53016
subst 53007 53008 52579 53009 53017
+ 1 198
= 52567 53019
refl 931
law 53021
subst 53020 930 51207 51218 53022
subst 53004 53005 52579 53018 53023
refl 933
law 53025
subst 53003 931 52579 53024 53026
subst 52908 52997 52909 53002 53027
subst 52908 52909 52582 52996 53028
refl 52905
law 53030
subst 52907 933 52582 53029 53031
+ 1 52568
= 52569 53033
= 52566 1
+ 198 52572
+ 213 53036
+ 210 53037
+ 94 197
+ 5 53039
+ 53038 53040
+ 213 52730
+ 214 193
+ 17 53043
+ 53042 53044
= 53045 1
+ 94 52575
+ 5 53047
+ 210 53048
+ 213 52673
= 53050 1
+ 210 53047
+ 5 53052
+ 213 52672
+ 17 53054
= 53055 25
+ 213 848
= 53057 49685
spec 50582 94 50583
spec 53058 52575 53059
refl 53053
law 53061
subst 53056 53052 52577 53060 53062
+ 213 25
= 53064 51475
spec 50582 5 50583
spec 53065 53047 53066
subst 53051 53053 52578 53063 53067
+ 53037 53040
+ 210 53069
+ 52730 53044
+ 213 53071
= 53072 12577
= 53071 1
+ 94 52574
+ 5 53075
+ 213 53076
+ 209 50765
= 53078 1
+ 213 53075
+ 5 53080
+ 209 50764
+ 17 53082
= 53083 25
spec 51707 52574 51708
refl 53081
law 53086
subst 53084 53080 53047 53085 53087
spec 51716 53075 51717
subst 53079 53081 53048 53088 53089
+ 53036 53040
+ 213 53091
+ 52729 53044
+ 209 53093
= 53094 20650
= 53093 1
+ 94 52573
+ 5 53097
+ 198 53098
+ 214 50459
+ 17 53100
+ 194 53101
= 53102 1
+ 198 53097
+ 5 53104
+ 194 53100
+ 17 53106
= 53107 25
spec 52089 52573 52090
refl 53105
law 53110
subst 53108 53104 53075 53109 53111
spec 51351 53097 51352
subst 53103 53105 53076 53112 53113
+ 52572 53040
+ 198 53115
+ 15597 53044
+ 194 53117
= 53118 488
= 53117 1
+ 5 51485
+ 193 53121
+ 513 51014
= 53123 1
+ 193 51485
+ 5 53125
+ 513 51013
+ 17 53127
= 53128 25
= 53127 1
+ 193 50480
+ 94 53131
+ 214 50854
= 53133 848
spec 51871 513 51872
refl 53132
law 53136
subst 53134 53131 52573 53135 53137
spec 51897 50480 51898
subst 53130 53132 53097 53138 53139
refl 53126
law 53141
subst 53129 53125 53097 53140 53142
spec 51906 51485 51907
subst 53124 53126 53098 53143 53144
+ 513 53040
+ 193 53146
+ 515 53044
+ 513 53148
= 53149 50796
= 53148 1
+ 513 53039
+ 5 53152
+ 515 53043
+ 17 53154
= 53155 25
= 53154 1
+ 94 957
+ 214 950
= 53159 848
refl 53158
law 53161
subst 53160 957 50480 51590 53162
spec 52158 197 52159
subst 53157 53158 51485 53163 53164
refl 53153
law 53166
subst 53156 53152 51485 53165 53167
spec 51439 53039 51440
subst 53151 53153 53121 53168 53169
refl 53147
law 53171
subst 53150 53146 53121 53170 53172
spec 52840 53040 52841
subst 53120 53147 53122 53173 53174
subst 53120 53122 53098 53145 53175
refl 53116
law 53177
subst 53119 53115 53098 53176 53178
+ 52729 1
+ 194 52839
= 53180 53181
spec 50930 52572 50931
spec 53182 53040 53183
subst 53096 53116 53099 53179 53184
subst 53096 53099 53076 53114 53185
refl 53092
law 53187
subst 53095 53091 53076 53186 53188
+ 52730 1
+ 209 53180
= 53190 53191
spec 50959 53036 50960
spec 53192 53040 53193
subst 53074 53092 53077 53189 53194
subst 53074 53077 53048 53090 53195
refl 53070
law 53197
subst 53073 53069 53048 53196 53198
+ 53042 1
+ 213 53190
= 53200 53201
spec 50974 53037 50975
spec 53202 53040 53203
subst 53046 53070 53049 53199 53204
subst 53046 53049 52578 53068 53205
+ 53038 928
+ 53042 52565
= 53208 53200
= 52565 1
+ 5 94
+ 53211 197
= 51177 51183
spec 50998 94 50999
spec 53213 197 53214
+ 1 193
= 52565 53216
spec 18177 5 18178
refl 928
law 53219
subst 53217 927 53211 53218 53220
subst 53210 53212 53040 53215 53221
refl 53207
law 53223
subst 53209 928 53040 53222 53224
+ 1 52565
= 52566 53226
= 52564 1
+ 213 198
+ 210 53229
+ 52572 53230
+ 209 194
+ 213 53232
+ 15597 53233
= 53234 1
+ 213 51497
+ 210 53236
+ 193 53237
+ 213 52579
+ 513 53239
= 53240 1
+ 193 53236
+ 210 53242
+ 213 52804
= 53244 12577
= 52804 1
+ 193 51497
+ 213 53247
= 52811 20650
spec 51879 513 51880
refl 53248
law 53251
subst 53249 53247 53036 53250 53252
spec 52452 51497 52453
subst 53246 53248 53037 53253 53254
refl 53243
law 53256
subst 53245 53242 53037 53255 53257
spec 51888 53236 51889
subst 53241 53243 53038 53258 53259
+ 513 53230
+ 193 53261
+ 515 53233
+ 513 53263
= 53264 50796
= 53263 1
+ 513 53229
+ 210 53267
+ 515 53232
+ 213 53269
= 53270 12577
= 53269 1
+ 213 919
+ 209 930
= 53274 20650
refl 53273
law 53276
subst 53275 919 51497 51530 53277
+ 515 20650
+ 209 50860
= 53279 53280
spec 50866 213 50867
spec 53281 198 53282
subst 53272 53273 53236 53278 53283
refl 53268
law 53285
subst 53271 53267 53236 53284 53286
spec 51430 53229 51431
subst 53266 53268 53237 53287 53288
refl 53262
law 53290
subst 53265 53261 53237 53289 53291
spec 52840 53230 52841
subst 53235 53262 53238 53292 53293
subst 53235 53238 53038 53260 53294
+ 52572 925
+ 15597 52563
= 53297 52839
= 52563 1
+ 53229 210
+ 53232 213
= 53301 1
+ 213 52239
spec 51699 198 51700
+ 213 474
+ 209 952
= 53306 20650
spec 51559 210 51560
refl 53305
law 53309
subst 53307 474 52239 53308 53310
+ 53232 1
= 53312 51333
spec 50959 198 50960
spec 53313 210 53314
subst 53302 53305 53303 53311 53315
subst 53302 53303 53230 53304 53316
= 52563 21700
spec 51559 213 51560
refl 925
law 53320
subst 53318 318 53229 53319 53321
subst 53299 53300 53230 53317 53322
refl 53296
law 53324
subst 53298 925 53230 53323 53325
+ 1 52563
= 52564 53327
spec 51422 193 51423
refl 926
law 53330
subst 53328 924 52572 53329 53331
subst 53228 53296 53231 53326 53332
subst 53228 53231 53038 53295 53333
refl 929
law 53335
subst 53227 926 53038 53334 53336
subst 53035 53207 53041 53225 53337
subst 53035 53041 52578 53206 53338
refl 934
law 53340
subst 53034 929 52578 53339 53341
subst 52571 52905 52583 53032 53342
subst 52571 52583 50470 52904 53343
subst 52570 934 50470 53344 53341
+ 197 50487
+ 194 53346
+ 209 53347
+ 214 53348
+ 17 53349
+ 1 53350
+ 94 53237
+ 5 53352
+ 53351 53353
+ 193 50498
+ 197 53355
+ 198 53356
+ 210 53357
+ 94 53358
+ 5 53359
+ 214 53239
+ 17 53361
+ 53360 53362
= 53363 1
+ 53350 53353
+ 1 53365
+ 53359 53362
+ 5 53367
= 53368 8
= 53367 1
+ 53349 53353
+ 17 53371
+ 53358 53362
+ 94 53373
= 53374 95
= 53373 1
+ 53348 53353
+ 214 53377
+ 53357 53362
+ 210 53379
= 53380 459
= 53379 1
+ 213 50462
+ 210 53383
+ 94 53384
+ 5 53385
+ 209 53386
+ 209 50526
+ 213 53388
+ 214 53389
+ 17 53390
+ 198 53391
= 53392 1
+ 209 53385
+ 5 53394
+ 198 53390
+ 17 53396
= 53397 25
= 53396 1
+ 209 53384
+ 94 53400
+ 198 53389
+ 214 53402
= 53403 848
= 53402 1
+ 209 53383
+ 210 53406
+ 198 53388
+ 213 53408
= 53409 12577
spec 51285 50462 51286
refl 53407
law 53412
subst 53410 53406 50464 53411 53413
spec 51293 53383 51294
subst 53405 53407 50465 53414 53415
refl 53401
law 53417
subst 53404 53400 50465 53416 53418
spec 51752 53384 51753
subst 53399 53401 51643 53419 53420
refl 53395
law 53422
subst 53398 53394 51643 53421 53423
spec 51302 53385 51303
subst 53393 53395 51644 53424 53425
+ 53347 53353
+ 209 53427
+ 53356 53362
+ 198 53429
= 53430 20530
= 53429 1
+ 213 51767
+ 210 53433
+ 94 53434
+ 5 53435
+ 194 53436
+ 209 51772
+ 213 53438
+ 214 53439
+ 17 53440
+ 197 53441
= 53442 1
+ 194 53435
+ 5 53444
+ 197 53440
+ 17 53446
= 53447 25
= 53446 1
+ 194 53434
+ 94 53450
+ 197 53439
+ 214 53452
= 53453 848
= 53452 1
+ 194 53433
+ 210 53456
+ 197 53438
+ 213 53458
= 53459 12577
= 53458 1
+ 213 51790
+ 209 51792
= 53463 20650
refl 53462
law 53465
subst 53464 51790 50462 51799 53466
+ 197 20650
+ 209 20551
= 53468 53469
spec 51036 213 51037
spec 53470 51767 53471
subst 53461 53462 53383 53467 53472
refl 53457
law 53474
subst 53460 53456 53383 53473 53475
spec 51805 53433 51806
subst 53455 53457 53384 53476 53477
refl 53451
law 53479
subst 53454 53450 53384 53478 53480
spec 51814 53434 51815
subst 53449 53451 53385 53481 53482
refl 53445
law 53484
subst 53448 53444 53385 53483 53485
spec 51823 53435 51824
subst 53443 53445 53386 53486 53487
+ 53346 53353
+ 194 53489
+ 53355 53362
+ 197 53491
= 53492 20551
= 53491 1
+ 198 50459
+ 213 53495
+ 210 53496
+ 94 53497
+ 5 53498
+ 197 53499
+ 194 50523
+ 209 53501
+ 213 53502
+ 214 53503
+ 17 53504
+ 193 53505
= 53506 1
+ 197 53498
+ 5 53508
+ 193 53504
+ 17 53510
= 53511 25
= 53510 1
+ 197 53497
+ 94 53514
+ 193 53503
+ 214 53516
= 53517 848
= 53516 1
+ 197 53496
+ 210 53520
+ 193 53502
+ 213 53522
= 53523 12577
= 53522 1
+ 197 53495
+ 213 53526
+ 193 53501
+ 209 53528
= 53529 20650
spec 51509 50459 51510
refl 53527
law 53532
subst 53530 53526 51767 53531 53533
spec 51383 53495 51384
subst 53525 53527 53433 53534 53535
refl 53521
law 53537
subst 53524 53520 53433 53536 53538
spec 51391 53496 51392
subst 53519 53521 53434 53539 53540
refl 53515
law 53542
subst 53518 53514 53434 53541 53543
spec 51575 53497 51576
subst 53513 53515 53435 53544 53545
refl 53509
law 53547
subst 53512 53508 53435 53546 53548
spec 51400 53498 51401
subst 53507 53509 53436 53549 53550
+ 50487 53353
+ 197 53552
+ 50498 53362
+ 193 53554
= 53555 50792
= 53554 1
+ 198 15597
+ 213 53558
+ 210 53559
+ 94 53560
+ 5 53561
+ 193 53562
+ 194 15606
+ 209 53564
+ 213 53565
+ 214 53566
+ 17 53567
+ 513 53568
= 53569 1
+ 193 53561
+ 5 53571
+ 513 53567
+ 17 53573
= 53574 25
= 53573 1
+ 193 53560
+ 94 53577
+ 513 53566
+ 214 53579
= 53580 848
= 53579 1
+ 193 53559
+ 210 53583
+ 513 53565
+ 213 53585
= 53586 12577
= 53585 1
+ 193 53558
+ 213 53589
+ 513 53564
+ 209 53591
= 53592 20650
spec 51879 15597 51880
refl 53590
law 53595
subst 53593 53589 53495 53594 53596
spec 52452 53558 52453
subst 53588 53590 53496 53597 53598
refl 53584
law 53600
subst 53587 53583 53496 53599 53601
spec 51888 53559 51889
subst 53582 53584 53497 53602 53603
refl 53578
law 53605
subst 53581 53577 53497 53604 53606
spec 51897 53560 51898
subst 53576 53578 53498 53607 53608
refl 53572
law 53610
subst 53575 53571 53498 53609 53611
spec 51906 53561 51907
subst 53570 53572 53499 53612 53613
+ 515 53353
+ 193 53615
+ 510 53362
+ 513 53617
= 53618 50796
= 53617 1
+ 515 53352
+ 5 53621
+ 510 53361
+ 17 53623
= 53624 25
= 53623 1
+ 515 53237
+ 94 53627
+ 510 53239
+ 214 53629
= 53630 848
= 53629 1
+ 515 53236
+ 210 53633
+ 510 52579
+ 213 53635
= 53636 12577
= 53635 1
+ 515 51497
+ 213 53639
+ 510 51207
+ 209 53641
= 53642 20650
= 53641 1
+ 198 15596
+ 194 15605
= 53646 488
refl 53645
law 53648
subst 53647 15596 15597 51943 53649
spec 51958 513 51959
subst 53644 53645 53558 53650 53651
refl 53640
law 53653
subst 53643 53639 53558 53652 53654
spec 52470 51497 52471
subst 53638 53640 53559 53655 53656
refl 53634
law 53658
subst 53637 53633 53559 53657 53659
spec 51967 53236 51968
subst 53632 53634 53560 53660 53661
refl 53628
law 53663
subst 53631 53627 53560 53662 53664
spec 51976 53237 51977
subst 53626 53628 53561 53665 53666
refl 53622
law 53668
subst 53625 53621 53561 53667 53669
spec 51985 53352 51986
subst 53620 53622 53562 53670 53671
refl 53616
law 53673
subst 53619 53615 53562 53672 53674
spec 51148 53353 51154
subst 53557 53616 53563 53675 53676
subst 53557 53563 53499 53614 53677
refl 53553
law 53679
subst 53556 53552 53499 53678 53680
+ 53355 1
+ 193 51146
= 53682 53683
spec 50915 50487 50916
spec 53684 53353 53685
subst 53494 53553 53500 53681 53686
subst 53494 53500 53436 53551 53687
refl 53490
law 53689
subst 53493 53489 53436 53688 53690
+ 53356 1
+ 197 53682
= 53692 53693
spec 51167 53346 51168
spec 53694 53353 53695
subst 53432 53490 53437 53691 53696
subst 53432 53437 53386 53488 53697
refl 53428
law 53699
subst 53431 53427 53386 53698 53700
+ 53357 1
+ 198 53692
= 53702 53703
spec 50945 53347 50946
spec 53704 53353 53705
subst 53382 53428 53387 53701 53706
subst 53382 53387 51644 53426 53707
refl 53378
law 53709
subst 53381 53377 51644 53708 53710
+ 53358 1
+ 210 53702
= 53712 53713
spec 52029 53348 52030
spec 53714 53353 53715
subst 53376 53378 51645 53711 53716
subst 53376 51645 51634 51670 53717
refl 53372
law 53719
subst 53375 53371 51634 53718 53720
+ 53359 1
+ 94 53712
= 53722 53723
spec 49590 53349 49591
spec 53724 53353 53725
subst 53370 53372 51635 53721 53726
subst 53370 51635 50469 51636 53727
refl 53366
law 53729
subst 53369 53365 50469 53728 53730
+ 53360 1
+ 5 53722
= 53732 53733
spec 22 53350 52051
spec 53734 53353 53735
subst 53364 53366 50470 53731 53736
+ 53351 922
+ 53360 52560
= 53739 53732
= 52560 1
+ 53236 51010
+ 52579 52060
= 53743 1
+ 210 51497
+ 94 53745
+ 5 53746
+ 213 53747
+ 214 52437
+ 17 53749
+ 209 53750
= 53751 1
+ 213 53746
+ 5 53753
+ 209 53749
+ 17 53755
= 53756 25
= 53755 1
+ 213 53745
+ 94 53759
+ 209 52437
+ 214 53761
= 53762 848
spec 51699 51497 51700
refl 53760
law 53765
subst 53763 53759 53237 53764 53766
spec 51707 53745 51708
subst 53758 53760 53352 53767 53768
refl 53754
law 53770
subst 53757 53753 53352 53769 53771
spec 51716 53746 51717
subst 53752 53754 53353 53772 53773
+ 51497 51010
+ 213 53775
+ 51207 52060
+ 209 53777
= 53778 20650
= 53777 1
+ 198 52106
+ 194 52110
= 53782 1
+ 198 52105
+ 5 53784
+ 194 52109
+ 17 53786
= 53787 25
= 53786 1
+ 198 52104
+ 94 53790
+ 194 52108
+ 214 53792
= 53793 848
spec 51342 513 51343
refl 53791
law 53796
subst 53794 53790 53745 53795 53797
spec 52089 52104 52090
subst 53789 53791 53746 53798 53799
refl 53785
law 53801
subst 53788 53784 53746 53800 53802
spec 51351 52105 51352
subst 53783 53785 53747 53803 53804
+ 198 52135
+ 194 52137
= 53807 488
refl 53806
law 53809
subst 53808 52135 52106 52166 53810
+ 51207 1
+ 194 50860
= 53812 53813
spec 50930 513 50931
spec 53814 51010 53815
subst 53780 53806 53781 53811 53816
subst 53780 53781 53747 53805 53817
refl 53776
law 53819
subst 53779 53775 53747 53818 53820
+ 52579 1
+ 209 53812
= 53822 53823
spec 50959 51497 50960
spec 53824 51010 53825
subst 53744 53776 53748 53821 53826
subst 53744 53748 53353 53774 53827
+ 53236 921
+ 52579 216
= 53830 53822
refl 53829
law 53832
subst 53831 921 51010 52200 53833
= 52560 52204
= 931 1
+ 51497 213
= 53005 1
+ 198 51361
spec 51334 513 51335
+ 198 51416
= 53010 488
refl 53841
law 53843
subst 53842 51416 51361 51424 53844
spec 53814 213 53815
subst 53838 53841 53839 53845 53846
subst 53838 53839 53236 53840 53847
+ 1 209
= 931 53849
refl 920
law 53851
subst 53850 919 51497 51530 53852
subst 53836 53837 53236 53848 53853
refl 922
law 53855
subst 53835 920 53236 53854 53856
subst 53741 53829 53742 53834 53857
subst 53741 53742 53353 53828 53858
refl 53738
law 53860
subst 53740 922 53353 53859 53861
+ 1 52560
= 52561 53863
= 52559 1
+ 197 515
+ 194 53866
+ 209 53867
+ 214 53868
+ 17 193
+ 1 53870
+ 53869 53871
+ 193 510
+ 197 53873
+ 198 53874
+ 210 53875
+ 5 51571
+ 53876 53877
= 53878 1
+ 17 53348
+ 1 53880
+ 214 53881
+ 94 53357
+ 5 53883
+ 210 53884
= 53885 1
+ 214 53880
+ 1 53887
+ 210 53883
+ 5 53889
= 53890 8
+ 210 95
= 53892 49586
spec 51658 17 51659
spec 53893 53348 53894
refl 53888
law 53896
subst 53891 53887 53350 53895 53897
spec 51658 1 51659
spec 49673 53880 53899
subst 53886 53888 53351 53898 53900
+ 53868 53871
+ 214 53902
+ 53875 53877
+ 210 53904
= 53905 459
= 53904 1
+ 17 53347
+ 1 53908
+ 209 53909
+ 94 53356
+ 5 53911
+ 198 53912
= 53913 1
+ 209 53908
+ 1 53915
+ 198 53911
+ 5 53917
= 53918 8
spec 50696 53347 50697
refl 53916
law 53921
subst 53919 53915 53880 53920 53922
spec 50635 53908 50703
subst 53914 53916 53881 53923 53924
+ 53867 53871
+ 209 53926
+ 53874 53877
+ 198 53928
= 53929 20530
= 53928 1
+ 17 53346
+ 1 53932
+ 194 53933
+ 94 53355
+ 5 53935
+ 197 53936
= 53937 1
+ 194 53932
+ 1 53939
+ 197 53935
+ 5 53941
= 53942 8
spec 51045 53346 51046
refl 53940
law 53945
subst 53943 53939 53908 53944 53946
spec 50737 53932 51052
subst 53938 53940 53909 53947 53948
+ 53866 53871
+ 194 53950
+ 53873 53877
+ 197 53952
= 53953 20551
= 53952 1
+ 1 52424
+ 197 53956
+ 5 52427
+ 193 53958
= 53959 1
+ 197 52424
+ 1 53961
+ 193 52427
+ 5 53963
= 53964 8
spec 50817 50487 50818
refl 53962
law 53967
subst 53965 53961 53932 53966 53968
spec 50826 52424 50827
subst 53960 53962 53933 53969 53970
+ 515 53871
+ 197 53972
+ 510 53877
+ 193 53974
= 53975 50792
= 53974 1
+ 515 53870
+ 1 53978
+ 510 51571
+ 5 53980
= 53981 8
= 53980 1
+ 17 950
+ 94 50451
= 53985 95
refl 53984
law 53987
subst 53986 950 50487 51227 53988
spec 51127 193 51134
subst 53983 53984 52424 53989 53990
refl 53979
law 53992
subst 53982 53978 52424 53991 53993
spec 50865 53870 51140
subst 53977 53979 53956 53994 53995
refl 53973
law 53997
subst 53976 53972 53956 53996 53998
+ 53873 1
= 54000 51948
spec 50915 515 50916
spec 54001 53871 54002
subst 53955 53973 53957 53999 54003
subst 53955 53957 53933 53971 54004
refl 53951
law 54006
subst 53954 53950 53933 54005 54007
+ 53874 1
+ 197 54000
= 54009 54010
spec 51167 53866 51168
spec 54011 53871 54012
subst 53931 53951 53934 54008 54013
subst 53931 53934 53909 53949 54014
refl 53927
law 54016
subst 53930 53926 53909 54015 54017
+ 53875 1
+ 198 54009
= 54019 54020
spec 50945 53867 50946
spec 54021 53871 54022
subst 53907 53927 53910 54018 54023
subst 53907 53910 53881 53925 54024
refl 53903
law 54026
subst 53906 53902 53881 54025 54027
+ 53876 1
+ 210 54019
= 54029 54030
spec 52029 53868 52030
spec 54031 53871 54032
subst 53879 53903 53882 54028 54033
subst 53879 53882 53351 53901 54034
+ 53869 917
+ 53876 52558
= 54037 54029
= 52558 1
+ 42 193
+ 53211 1
= 54041 50508
spec 22 17 52051
spec 54042 193 54043
+ 1 513
= 52558 54045
spec 47063 1 47064
refl 917
law 54048
subst 54046 25 42 54047 54049
subst 54039 54040 53871 54044 54050
refl 54036
law 54052
subst 54038 917 53871 54051 54053
+ 1 52558
= 52559 54055
= 52557 1
+ 214 53232
+ 53866 54058
+ 198 197
+ 210 54060
+ 53873 54061
= 54062 1
+ 197 52580
+ 193 52589
= 54065 1
+ 197 52579
+ 214 54067
+ 193 52588
+ 210 54069
= 54070 459
= 54069 1
+ 197 51207
+ 209 54073
+ 193 52439
+ 198 54075
= 54076 20530
spec 50794 515 50801
refl 54074
law 54079
subst 54077 54073 53867 54078 54080
spec 51517 51207 51518
subst 54072 54074 53868 54081 54082
refl 54068
law 54084
subst 54071 54067 53868 54083 54085
spec 50808 52579 50809
subst 54066 54068 53869 54086 54087
+ 515 54058
+ 197 54089
+ 510 54061
+ 193 54091
= 54092 50792
= 54091 1
+ 214 53269
+ 510 54060
+ 210 54096
= 54097 459
= 54096 1
+ 198 51215
= 54100 20530
refl 53274
law 54102
subst 54101 930 51207 51218 54103
+ 510 20530
+ 198 16262
= 54105 54106
spec 51132 209 51133
spec 54107 194 54108
subst 54099 53274 52579 54104 54109
refl 54095
law 54111
subst 54098 53269 52579 54110 54112
spec 52370 53232 52371
subst 54094 54095 52580 54113 54114
refl 54090
law 54116
subst 54093 54089 52580 54115 54117
spec 54001 54058 54002
subst 54063 54090 54064 54118 54119
subst 54063 54064 53869 54088 54120
+ 53866 915
+ 53873 52556
= 54123 54000
= 52556 1
+ 53232 214
+ 54060 210
= 54127 1
+ 214 194
+ 209 54129
spec 50683 194 50689
+ 209 473
+ 197 210
+ 198 54133
= 54134 20530
spec 52492 214 52493
refl 54132
law 54137
subst 54135 473 54129 54136 54138
+ 54060 1
= 54140 52295
spec 50945 194 50946
spec 54141 214 54142
subst 54128 54132 54130 54139 54143
subst 54128 54130 54058 54131 54144
= 52556 659
spec 52492 209 52493
refl 915
law 54148
subst 54146 316 53232 54147 54149
subst 54125 54126 54058 54145 54150
refl 54122
law 54152
subst 54124 915 54058 54151 54153
+ 1 52556
= 52557 54155
spec 16264 197 51120
refl 916
law 54158
subst 54156 914 53866 54157 54159
subst 54057 54122 54059 54154 54160
subst 54057 54059 53869 54121 54161
refl 918
law 54163
subst 54056 916 53869 54162 54164
subst 53865 54036 53872 54054 54165
subst 53865 53872 53351 54035 54166
refl 923
law 54168
subst 53864 918 53351 54167 54169
subst 52562 53738 53354 53862 54170
subst 52562 53354 50470 53737 54171
subst 52562 50470 934 53345 54172
gen 54173
gen 54174
gen 54175
gen 54176
gen 54177
gen 54178
gen 54179
gen 54180
gen 54181
gen 54182
gen 54183
gen 54184
gen 54185
gen 54186
mp 949 52555 54187
intro 54188
= 1259 1
refl 95
law 54191
= 1 460
subst 54193 95 18 2872 54192
subst 54190 95 95 54192 54194
refl 18
law 54196
subst 54190 18 95 54195 54197
intro 54198
gen 54199
gen 54200
gen 54201
gen 54202
mp 913 54189 54203
intro 54204
+ 318 94
* 54206 17
+ 211 214
* 54208 5
+ 54207 54209
+ 19088 18387
+ 54211 21516
+ 54210 54212
= 54213 1
+ 1233 1241
+ 1215 54215
+ 1224 54216
+ 21512 54217
+ 21773 54218
+ 1232 54219
+ 1242 54220
+ 1223 54221
+ 1216 54222
+ 21573 54223
+ 21511 54224
* 54208 17
* 54206 5
+ 54226 54227
+ 19066 18403
+ 54229 21497
+ 54228 54230
= 1 54231
= 54231 1
+ 1224 1233
+ 21512 54234
+ 1232 54235
+ 1223 54236
+ 21511 54237
+ 1215 1241
+ 21773 54239
+ 1242 54240
+ 1216 54241
+ 21573 54242
+ 54238 54243
+ 1229 1212
+ 1239 54245
+ 1562 54246
+ 1233 54247
+ 21512 54248
+ 1221 1593
+ 21780 54250
+ 1241 54251
+ 1215 54252
+ 1224 54253
+ 54249 54254
= 54255 1
+ 54237 54243
+ 21511 54257
+ 54248 54254
+ 21512 54259
= 54260 21527
= 54259 1
+ 1216 54221
+ 21573 54263
+ 1223 54264
+ 1212 1593
+ 1221 54266
+ 1229 54267
+ 1239 54268
+ 21780 54269
+ 1562 54270
+ 1241 54271
+ 1215 54272
+ 1224 54273
+ 1233 54274
= 54275 1
+ 1223 54263
+ 21573 54277
+ 1233 54273
+ 1224 54279
= 54280 21793
spec 18847 54221 18854
refl 54278
law 54283
subst 54281 54277 54223 54282 54284
+ 1233 21793
+ 1224 18445
= 54286 54287
spec 18852 21573 18853
spec 54288 54263 54289
subst 54276 54278 54224 54285 54290
+ 54236 54243
+ 1223 54292
+ 54247 54254
+ 1233 54294
= 54295 18445
= 54294 1
+ 1242 54219
+ 1216 54298
+ 21573 54299
+ 1232 54300
+ 1241 54270
+ 1215 54302
+ 1224 54303
+ 1562 54304
= 54305 1
+ 1232 54299
+ 21573 54307
+ 1562 54303
+ 1224 54309
= 54310 21793
= 54309 1
+ 1232 54298
+ 1216 54313
+ 1562 54302
+ 1215 54315
= 54316 18428
spec 19151 54219 19158
refl 54314
law 54319
subst 54317 54313 54221 54318 54320
spec 19766 54298 19767
subst 54312 54314 54263 54321 54322
refl 54308
law 54324
subst 54311 54307 54263 54323 54325
+ 1562 21793
+ 1224 19149
= 54327 54328
spec 19156 21573 19157
spec 54329 54299 54330
subst 54306 54308 54264 54326 54331
+ 54235 54243
+ 1232 54333
+ 54246 54254
+ 1562 54335
= 54336 19149
= 54335 1
+ 21773 54217
+ 1242 54339
+ 1216 54340
+ 21573 54341
+ 21512 54342
+ 21780 54268
+ 1241 54344
+ 1215 54345
+ 1224 54346
+ 1239 54347
= 54348 1
+ 21512 54341
+ 21573 54350
+ 1239 54346
+ 1224 54352
= 54353 21793
= 54352 1
+ 21512 54340
+ 1216 54356
+ 1239 54345
+ 1215 54358
= 54359 18428
= 54358 1
+ 21512 54339
+ 1242 54362
+ 1239 54344
+ 1241 54364
= 54365 19147
+ 1239 21796
+ 21780 21565
= 54367 54368
spec 21623 21773 21624
spec 54369 54217 54370
refl 54363
law 54372
subst 54366 54362 54219 54371 54373
+ 1239 19147
+ 1241 21565
= 54375 54376
spec 21623 1242 21624
spec 54377 54339 54378
subst 54361 54363 54298 54374 54379
refl 54357
law 54381
subst 54360 54356 54298 54380 54382
+ 1239 18428
+ 1215 21565
= 54384 54385
spec 21623 1216 21624
spec 54386 54340 54387
subst 54355 54357 54299 54383 54388
refl 54351
law 54390
subst 54354 54350 54299 54389 54391
+ 1239 21793
+ 1224 21565
= 54393 54394
spec 21623 21573 21624
spec 54395 54341 54396
subst 54349 54351 54300 54392 54397
+ 54234 54243
+ 21512 54399
+ 54245 54254
+ 1239 54401
= 54402 21565
= 54401 1
+ 21773 54216
+ 1242 54405
+ 1216 54406
+ 21573 54407
+ 1224 54408
+ 21780 54267
+ 1241 54410
+ 1215 54411
+ 1224 54412
+ 1229 54413
= 54414 1
+ 1224 54407
+ 21573 54416
+ 1229 54412
+ 1224 54418
= 54419 21793
= 54418 1
+ 1224 54406
+ 1216 54422
+ 1229 54411
+ 1215 54424
= 54425 18428
= 54424 1
+ 1224 54405
+ 1242 54428
+ 1229 54410
+ 1241 54430
= 54431 19147
+ 1229 21796
+ 21780 18447
= 54433 54434
spec 18871 21773 18872
spec 54435 54216 54436
refl 54429
law 54438
subst 54432 54428 54339 54437 54439
+ 1229 19147
+ 1241 18447
= 54441 54442
spec 18871 1242 18872
spec 54443 54405 54444
subst 54427 54429 54340 54440 54445
refl 54423
law 54447
subst 54426 54422 54340 54446 54448
spec 18866 54406 18873
subst 54421 54423 54341 54449 54450
refl 54417
law 54452
subst 54420 54416 54341 54451 54453
+ 1229 21793
+ 1224 18447
= 54455 54456
spec 18871 21573 18872
spec 54457 54407 54458
subst 54415 54417 54342 54454 54459
+ 1233 54243
+ 1224 54461
+ 1212 54254
+ 1229 54463
= 54464 18447
= 54463 1
+ 1233 54242
+ 21573 54467
+ 1212 54253
+ 1224 54469
= 54470 21793
= 54469 1
+ 1233 54241
+ 1216 54473
+ 1212 54252
+ 1215 54475
= 54476 18428
= 54475 1
+ 1233 54240
+ 1242 54479
+ 1212 54251
+ 1241 54481
= 54482 19147
= 54481 1
+ 1233 54239
+ 21773 54485
+ 1212 54250
+ 21780 54487
= 54488 21796
spec 19789 1241 19790
refl 54486
law 54491
subst 54489 54485 54216 54490 54492
+ 1212 21796
+ 21780 18849
= 54494 54495
spec 19242 21773 19243
spec 54496 54239 54497
subst 54484 54486 54405 54493 54498
refl 54480
law 54500
subst 54483 54479 54405 54499 54501
spec 19251 54240 19252
subst 54478 54480 54406 54502 54503
refl 54474
law 54505
subst 54477 54473 54406 54504 54506
spec 19797 54241 19798
subst 54472 54474 54407 54507 54508
refl 54468
law 54510
subst 54471 54467 54407 54509 54511
+ 1212 21793
+ 1224 18849
= 54513 54514
spec 19242 21573 19243
spec 54515 54242 54516
subst 54466 54468 54408 54512 54517
refl 54462
law 54519
subst 54465 54461 54408 54518 54520
+ 54245 1
= 54522 19237
spec 18973 1233 18974
spec 54523 54243 54524
subst 54404 54462 54409 54521 54525
subst 54404 54409 54342 54460 54526
refl 54400
law 54528
subst 54403 54399 54342 54527 54529
+ 54246 1
+ 1239 54522
= 54531 54532
spec 21660 54234 21661
spec 54533 54243 54534
subst 54338 54400 54343 54530 54535
subst 54338 54343 54300 54398 54536
refl 54334
law 54538
subst 54337 54333 54300 54537 54539
+ 54247 1
+ 1562 54531
= 54541 54542
spec 19481 54235 19482
spec 54543 54243 54544
subst 54297 54334 54301 54540 54545
subst 54297 54301 54264 54332 54546
refl 54293
law 54548
subst 54296 54292 54264 54547 54549
+ 54248 1
+ 1233 54541
= 54551 54552
spec 18988 54236 18989
spec 54553 54243 54554
subst 54262 54293 54265 54550 54555
subst 54262 54265 54224 54291 54556
refl 54258
law 54558
subst 54261 54257 54224 54557 54559
+ 54249 1
+ 21512 54551
= 54561 54562
+ 1239 5
+ 54564 1
+ 1239 8
= 54565 54566
all 54567
spec 23 21511 2872
spec 54568 54237 54569
spec 54563 54243 54570
subst 54256 54258 54225 54560 54571
+ 54238 897
+ 54249 54230
= 54574 54561
= 54230 1
+ 1242 54239
+ 1216 54577
+ 54578 21914
+ 1241 54250
+ 1215 54580
+ 54581 21916
= 54582 1
+ 21573 54241
+ 1216 54584
spec 21923 54241 21928
+ 54577 21914
+ 1216 54587
+ 54580 21916
+ 1215 54589
= 54590 18428
= 54589 1
+ 21573 54240
+ 1242 54593
+ 1241 21793
+ 1224 19147
= 54595 54596
spec 19513 21573 19514
spec 54597 54240 54598
+ 54239 21914
+ 1242 54600
+ 54250 21916
+ 1241 54602
= 54603 19147
= 54602 1
+ 21773 1241
+ 21573 54606
+ 1215 54607
+ 21780 1593
+ 1224 54609
+ 1221 54610
= 54611 1
+ 1215 54606
+ 21573 54613
+ 1221 54609
+ 1224 54615
= 54616 21793
+ 1221 21796
= 54618 21838
spec 18456 21773 18457
spec 54619 1241 54620
refl 54614
law 54622
subst 54617 54613 54240 54621 54623
spec 21830 54606 21831
subst 54612 54614 54593 54624 54625
+ 1241 21914
+ 1215 54627
+ 1593 21916
+ 1221 54629
= 54630 18449
= 54629 1
+ 1241 21773
+ 21573 54633
+ 1593 21780
+ 1224 54635
= 54636 21793
spec 19733 21773 19734
refl 54634
law 54639
subst 54637 54633 54606 54638 54640
+ 1593 21793
+ 1224 19305
= 54642 54643
spec 19542 21573 19543
spec 54644 21773 54645
subst 54632 54634 54607 54641 54646
refl 54628
law 54648
subst 54631 54627 54607 54647 54649
+ 54250 1
= 54651 20046
spec 18596 1241 18597
spec 54652 21914 54653
subst 54605 54628 54608 54650 54654
subst 54605 54608 54593 54626 54655
refl 54601
law 54657
subst 54604 54600 54593 54656 54658
+ 54580 1
+ 1241 54651
= 54660 54661
spec 19663 54239 19664
spec 54662 21914 54663
subst 54592 54601 54594 54659 54664
subst 54592 54594 54584 54599 54665
refl 54588
law 54667
subst 54591 54587 54584 54666 54668
+ 54581 1
+ 1215 54660
= 54670 54671
spec 18612 54577 18613
spec 54672 21914 54673
subst 54583 54588 54585 54669 54674
subst 54583 54585 54243 54586 54675
+ 54578 875
+ 54581 21497
= 54678 54670
refl 54677
law 54680
subst 54679 875 21914 21974 54681
= 54230 21978
= 54229 1
+ 19671 18714
+ 19673 18716
= 54686 1
+ 1216 54239
+ 1242 54688
spec 19972 54239 19973
+ 1241 18714
+ 1242 54691
+ 1593 18716
+ 1241 54693
= 54694 19147
= 54693 1
+ 1241 1215
+ 1216 54697
+ 1593 1221
+ 1215 54699
= 54700 18428
spec 19733 1215 19734
refl 54698
law 54703
subst 54701 54697 54239 54702 54704
spec 20065 1215 20066
subst 54696 54698 54688 54705 54706
refl 54692
law 54708
subst 54695 54691 54688 54707 54709
spec 20346 18714 20347
subst 54687 54692 54689 54710 54711
subst 54687 54689 54578 54690 54712
+ 19671 605
+ 19673 18403
= 54715 20344
refl 54714
law 54717
subst 54716 605 18714 18801 54718
= 54229 18805
refl 896
law 54721
subst 54720 611 19671 20388 54722
subst 54684 54714 54685 54719 54723
subst 54684 54685 54578 54713 54724
refl 897
law 54726
subst 54683 896 54578 54725 54727
subst 54576 54677 54579 54682 54728
subst 54576 54579 54243 54676 54729
refl 54573
law 54731
subst 54575 897 54243 54730 54732
+ 1 54230
= 54231 54734
= 54228 1
+ 1223 1232
+ 21511 54737
+ 54235 54738
+ 1233 1562
+ 21512 54740
+ 54246 54741
= 54742 1
+ 1232 54234
+ 1223 54744
+ 21511 54745
+ 21512 54746
+ 1562 54245
+ 1233 54748
+ 21512 54749
+ 1239 54750
= 54751 1
+ 21512 54745
+ 21511 54753
+ 1239 54749
+ 21512 54755
= 54756 21527
= 54755 1
+ 21512 54744
+ 1223 54759
+ 1239 54748
+ 1233 54761
= 54762 18445
+ 1239 19149
+ 1562 21565
= 54764 54765
spec 21623 1232 21624
spec 54766 54234 54767
refl 54760
law 54769
subst 54763 54759 54236 54768 54770
spec 21619 54744 21625
subst 54758 54760 54237 54771 54772
refl 54754
law 54774
subst 54757 54753 54237 54773 54775
spec 21632 54745 21633
subst 54752 54754 54238 54776 54777
+ 54234 54738
+ 21512 54779
+ 54245 54741
+ 1239 54781
= 54782 21565
= 54781 1
+ 1223 1234
+ 21511 54785
+ 1224 54786
+ 1233 19072
+ 21512 54788
+ 1229 54789
= 54790 1
+ 1224 54785
+ 21511 54792
+ 1229 54788
+ 21512 54794
= 54795 21527
= 54794 1
+ 1224 1234
+ 1223 54798
+ 1229 19072
+ 1233 54800
= 54801 18445
spec 19995 1233 19996
refl 54799
law 54804
subst 54802 54798 54744 54803 54805
+ 1229 18445
= 54807 21428
spec 18871 1223 18872
spec 54808 1234 54809
subst 54797 54799 54745 54806 54810
refl 54793
law 54812
subst 54796 54792 54745 54811 54813
spec 21550 54785 21551
subst 54791 54793 54746 54814 54815
+ 1233 54738
+ 1224 54817
+ 1212 54741
+ 1229 54819
= 54820 18447
= 54819 1
+ 1233 54737
+ 21511 54823
+ 1212 54740
+ 21512 54825
= 54826 21527
= 54825 1
+ 1223 19920
+ 1212 1562
+ 1233 54830
= 54831 18445
refl 54829
law 54833
subst 54832 19920 1234 19924 54834
spec 19260 1232 19261
subst 54828 54829 54785 54835 54836
refl 54824
law 54838
subst 54827 54823 54785 54837 54839
+ 1212 21527
+ 21512 18849
= 54841 54842
spec 19242 21511 19243
spec 54843 54737 54844
subst 54822 54824 54786 54840 54845
refl 54818
law 54847
subst 54821 54817 54786 54846 54848
spec 54523 54738 54524
subst 54784 54818 54787 54849 54850
subst 54784 54787 54746 54816 54851
refl 54780
law 54853
subst 54783 54779 54746 54852 54854
spec 54533 54738 54534
subst 54743 54780 54747 54855 54856
subst 54743 54747 54238 54778 54857
+ 54235 894
+ 54246 54227
= 54860 54531
= 54227 1
+ 210 209
+ 17 54863
* 54864 1
+ 94 53229
* 54866 5
= 54867 1
* 54863 1
+ 67 54869
* 53229 5
+ 867 54871
= 54872 1
+ 21511 54869
+ 21512 54871
= 54875 21527
= 54871 1
+ 599 619
+ 618 694
= 54879 1
+ 1223 619
+ 1233 694
= 54882 18445
refl 54881
law 54884
subst 54883 619 1232 19928 54885
= 54879 19932
refl 54878
law 54888
subst 54887 599 1223 19021 54889
subst 54880 54881 54737 54886 54890
* 53229 1
+ 610 687
= 54892 54893
* 50971 1
+ 619 56
= 54895 54896
all 54897
spec 77 210 2872
spec 54898 209 54899
spec 54894 1 54900
subst 54877 54878 54737 54891 54901
refl 54874
law 54903
subst 54876 54869 54737 54902 54904
+ 1 54871
= 54872 54906
refl 54870
law 54908
subst 54907 67 21511 21576 54909
subst 54873 54874 54738 54905 54910
* 54866 1
+ 874 54892
= 54912 54913
spec 21694 54863 21695
spec 54914 1 54915
subst 54868 54870 54738 54911 54916
= 54227 61
= 54206 1
+ 54863 17
+ 53229 94
= 54921 1
+ 210 656
spec 50591 209 50592
+ 210 479
+ 213 12651
= 54926 12577
= 20530 53019
spec 15 209 2872
spec 54928 17 54929
refl 54925
law 54931
subst 54927 479 656 54930 54932
+ 53229 1
= 54934 51292
spec 50974 209 50975
spec 54935 17 54936
subst 54922 54925 54923 54933 54937
subst 54922 54923 54864 54924 54938
= 54206 648
spec 54928 210 54929
refl 885
law 54942
subst 54940 211 54863 54941 54943
subst 54919 54920 54864 54939 54944
refl 894
law 54946
subst 54918 885 54864 54945 54947
subst 54862 54865 54738 54917 54948
refl 54859
law 54950
subst 54861 894 54738 54949 54951
+ 1 54227
= 54228 54953
= 54226 1
+ 94 49614
* 54956 5
+ 214 54863
* 54958 17
= 54959 1
* 49614 5
+ 867 54961
* 54863 17
+ 613 54963
= 54964 1
+ 21512 54961
+ 1239 54963
= 54967 21565
= 54963 1
+ 598 618
+ 622 281
= 54971 1
+ 1224 618
+ 1229 281
= 54974 18447
refl 54973
law 54976
subst 54975 618 1233 19934 54977
+ 1 281
= 54971 54979
refl 54970
law 54981
subst 54980 598 1224 19027 54982
subst 54972 54973 54234 54978 54983
= 54869 54878
* 20651 1
+ 610 56
= 54986 54987
all 54988
spec 77 214 2872
spec 54989 213 54990
spec 54985 5 54991
subst 54969 54970 54234 54984 54992
refl 54966
law 54994
subst 54968 54961 54234 54993 54995
+ 1 54963
= 54964 54997
refl 54962
law 54999
subst 54998 867 21512 21584 55000
subst 54965 54966 54235 54996 55001
* 54958 1
+ 604 54869
= 55003 55004
spec 21738 49614 21739
spec 55005 5 55006
subst 54960 54962 54235 55002 55007
= 54226 21511
= 54208 1
+ 49614 94
+ 54863 214
= 55012 1
+ 214 655
spec 51657 213 51660
+ 214 480
+ 210 844
= 55017 459
= 20650 53849
spec 15 213 2872
spec 55019 94 55020
refl 55016
law 55022
subst 55018 480 655 55021 55023
+ 54863 1
= 55025 50631
spec 52029 213 52030
spec 55026 94 55027
subst 55013 55016 55014 55024 55028
subst 55013 55014 54956 55015 55029
= 54208 954
spec 55019 214 55020
refl 887
law 55033
subst 55031 215 49614 55032 55034
subst 55010 55011 54956 55030 55035
refl 893
law 55037
subst 55009 887 54956 55036 55038
subst 54955 54957 54235 55008 55039
refl 895
law 55041
subst 54954 893 54235 55040 55042
subst 54736 54859 54739 54952 55043
subst 54736 54739 54238 54858 55044
refl 898
law 55046
subst 54735 895 54238 55045 55047
subst 54233 54573 54244 54733 55048
subst 54233 54244 54225 54572 55049
subst 54232 898 54225 55050 55047
+ 54243 54238
+ 54254 54249
= 55053 1
+ 21511 54223
+ 21573 55055
+ 1224 21527
+ 21512 21793
= 55057 55058
+ 1229 8
+ 5 18447
= 55060 55061
all 55062
spec 34 21573 2872
spec 55063 21511 55064
spec 55059 54223 55065
+ 54242 54238
+ 21573 55067
+ 54253 54249
+ 1224 55069
= 55070 21793
= 55069 1
+ 21511 54222
+ 1216 55073
+ 1215 21527
+ 21512 18428
= 55075 55076
spec 21926 21511 21927
spec 55077 54222 55078
+ 54241 54238
+ 1216 55080
+ 54252 54249
+ 1215 55082
= 55083 18428
= 55082 1
+ 1223 54220
+ 21511 55086
+ 1242 55087
+ 1233 54271
+ 21512 55089
+ 1241 55090
= 55091 1
+ 1242 55086
+ 21511 55093
+ 1241 55089
+ 21512 55095
= 55096 21527
spec 19509 54220 19515
refl 55094
law 55099
subst 55097 55093 54222 55098 55100
+ 1241 21527
+ 21512 19147
= 55102 55103
spec 19513 21511 19514
spec 55104 55086 55105
subst 55092 55094 55073 55101 55106
+ 54240 54238
+ 1242 55108
+ 54251 54249
+ 1241 55110
= 55111 19147
= 55110 1
+ 1232 54218
+ 1223 55114
+ 21511 55115
+ 21773 55116
+ 1562 54269
+ 1233 55118
+ 21512 55119
+ 21780 55120
= 55121 1
+ 21773 55115
+ 21511 55123
+ 21780 55119
+ 21512 55125
= 55126 21527
= 55125 1
+ 21773 55114
+ 1223 55129
+ 21780 55118
+ 1233 55131
= 55132 18445
+ 21780 19149
+ 1562 21796
= 55134 55135
spec 21803 1232 21804
spec 55136 54218 55137
refl 55130
law 55139
subst 55133 55129 54220 55138 55140
+ 21780 18445
+ 1233 21796
= 55142 55143
spec 21803 1223 21804
spec 55144 55114 55145
subst 55128 55130 55086 55141 55146
refl 55124
law 55148
subst 55127 55123 55086 55147 55149
+ 21780 21527
+ 21512 21796
= 55151 55152
spec 21803 21511 21804
spec 55153 55115 55154
subst 55122 55124 55087 55150 55155
+ 54239 54238
+ 21773 55157
+ 54250 54249
+ 21780 55159
= 55160 21796
= 55159 1
+ 1224 54215
+ 21512 55163
+ 1232 55164
+ 1223 55165
+ 21511 55166
+ 1215 55167
+ 1229 54266
+ 1239 55169
+ 1562 55170
+ 1233 55171
+ 21512 55172
+ 1221 55173
= 55174 1
+ 1215 55166
+ 21511 55176
+ 1221 55172
+ 21512 55178
= 55179 21527
= 55178 1
+ 1215 55165
+ 1223 55182
+ 1221 55171
+ 1233 55184
= 55185 18445
= 55184 1
+ 1215 55164
+ 1232 55188
+ 1221 55170
+ 1562 55190
= 55191 19149
= 55190 1
+ 1215 55163
+ 21512 55194
+ 1221 55169
+ 1239 55196
= 55197 21565
spec 18451 54215 18458
refl 55195
law 55200
subst 55198 55194 54217 55199 55201
+ 1221 21565
+ 1239 18449
= 55203 55204
spec 18456 21512 18457
spec 55205 55163 55206
subst 55193 55195 54218 55202 55207
refl 55189
law 55209
subst 55192 55188 54218 55208 55210
+ 1221 19149
+ 1562 18449
= 55212 55213
spec 18456 1232 18457
spec 55214 55164 55215
subst 55187 55189 55114 55211 55216
refl 55183
law 55218
subst 55186 55182 55114 55217 55219
spec 18465 55165 18466
subst 55181 55183 55115 55220 55221
refl 55177
law 55223
subst 55180 55176 55115 55222 55224
+ 1221 21527
+ 21512 18449
= 55226 55227
spec 18456 21511 18457
spec 55228 55166 55229
subst 55175 55177 55116 55225 55230
+ 1241 54238
+ 1215 55232
+ 1593 54249
+ 1221 55234
= 55235 18449
= 55234 1
+ 1241 54237
+ 21511 55238
+ 1593 54248
+ 21512 55240
= 55241 21527
= 55240 1
+ 1241 54236
+ 1223 55244
+ 1593 54247
+ 1233 55246
= 55247 18445
= 55246 1
+ 1241 54235
+ 1232 55250
+ 1593 54246
+ 1562 55252
= 55253 19149
= 55252 1
+ 1241 54234
+ 21512 55256
+ 1593 54245
+ 1239 55258
= 55259 21565
= 55258 1
+ 1241 1233
+ 1224 55262
+ 1593 1212
+ 1229 55264
= 55265 18447
spec 19733 1233 19734
refl 55263
law 55268
subst 55266 55262 54215 55267 55269
spec 19537 1233 19544
subst 55261 55263 55163 55270 55271
refl 55257
law 55273
subst 55260 55256 55163 55272 55274
+ 1593 21565
+ 1239 19305
= 55276 55277
spec 19542 21512 19543
spec 55278 54234 55279
subst 55255 55257 55164 55275 55280
refl 55251
law 55282
subst 55254 55250 55164 55281 55283
spec 20056 54235 20057
subst 55249 55251 55165 55284 55285
refl 55245
law 55287
subst 55248 55244 55165 55286 55288
spec 19551 54236 19552
subst 55243 55245 55166 55289 55290
refl 55239
law 55292
subst 55242 55238 55166 55291 55293
+ 1593 21527
+ 21512 19305
= 55295 55296
spec 19542 21511 19543
spec 55297 54237 55298
subst 55237 55239 55167 55294 55299
refl 55233
law 55301
subst 55236 55232 55167 55300 55302
spec 54652 54238 54653
subst 55162 55233 55168 55303 55304
subst 55162 55168 55116 55231 55305
refl 55158
law 55307
subst 55161 55157 55116 55306 55308
+ 54251 1
+ 21780 54651
= 55310 55311
spec 21843 54239 21844
spec 55312 54238 55313
subst 55113 55158 55117 55309 55314
subst 55113 55117 55087 55156 55315
refl 55109
law 55317
subst 55112 55108 55087 55316 55318
+ 54252 1
+ 1241 55310
= 55320 55321
spec 19663 54240 19664
spec 55322 54238 55323
subst 55085 55109 55088 55319 55324
subst 55085 55088 55073 55107 55325
refl 55081
law 55327
subst 55084 55080 55073 55326 55328
+ 54253 1
+ 1215 55320
= 55330 55331
spec 18612 54241 18613
spec 55332 54238 55333
subst 55072 55081 55074 55329 55334
subst 55072 55074 55055 55079 55335
refl 55068
law 55337
subst 55071 55067 55055 55336 55338
+ 54254 1
+ 1224 55330
= 55340 55341
+ 1229 5
+ 55343 1
= 55344 55060
all 55345
spec 23 21573 2872
spec 55346 54242 55347
spec 55342 54238 55348
subst 55054 55068 55056 55339 55349
subst 55054 55056 54225 55066 55350
+ 54243 891
+ 54254 54212
= 55353 55340
= 54212 1
+ 54745 21520
+ 54749 21522
= 55357 1
+ 21511 54236
+ 1223 55359
spec 21530 54236 21531
+ 54744 21520
+ 1223 55362
+ 54748 21522
+ 1233 55364
= 55365 18445
= 55364 1
+ 21511 54235
+ 1232 55368
+ 1562 21527
+ 21512 19149
= 55370 55371
spec 19156 21511 19157
spec 55372 54235 55373
+ 54234 21520
+ 1232 55375
+ 54245 21522
+ 1562 55377
= 55378 19149
= 55377 1
+ 21511 21604
+ 1224 55381
+ 1239 1212
+ 21512 55383
+ 1229 55384
= 55385 1
+ 1224 21604
+ 21511 55387
+ 1229 55383
+ 21512 55389
= 55390 21527
+ 1229 21565
= 55392 21655
spec 18871 21512 18872
spec 55393 1233 55394
refl 55388
law 55396
subst 55391 55387 54235 55395 55397
spec 21550 21604 21551
subst 55386 55388 55368 55398 55399
+ 1233 21520
+ 1224 55401
+ 1212 21522
+ 1229 55403
= 55404 18447
= 55403 1
+ 1233 21512
+ 21511 55407
+ 1212 1239
+ 21512 55409
= 55410 21527
spec 19922 21512 19923
refl 55408
law 55413
subst 55411 55407 21604 55412 55414
spec 54843 21512 54844
subst 55406 55408 55381 55415 55416
refl 55402
law 55418
subst 55405 55401 55381 55417 55419
spec 54523 21520 54524
subst 55380 55402 55382 55420 55421
subst 55380 55382 55368 55400 55422
refl 55376
law 55424
subst 55379 55375 55368 55423 55425
+ 54748 1
+ 1562 54522
= 55427 55428
spec 19481 54234 19482
spec 55429 21520 55430
subst 55367 55376 55369 55426 55431
subst 55367 55369 55359 55374 55432
refl 55363
law 55434
subst 55366 55362 55359 55433 55435
+ 54749 1
+ 1233 55427
= 55437 55438
spec 18988 54744 18989
spec 55439 21520 55440
subst 55358 55363 55360 55436 55441
subst 55358 55360 54238 55361 55442
+ 54745 868
+ 54749 21516
= 55445 55437
refl 55444
law 55447
subst 55446 868 21520 21589 55448
= 54212 21593
= 54211 1
+ 1234 1225
+ 19072 18406
= 55453 1
+ 1223 54234
+ 1232 55455
spec 19165 54234 19166
+ 1233 1225
+ 1232 55458
+ 1212 18406
+ 1562 55460
= 55461 19149
= 55460 1
+ 1233 1224
+ 1223 55464
+ 1212 1229
+ 1233 55466
= 55467 18445
spec 19922 1224 19923
refl 55465
law 55470
subst 55468 55464 54234 55469 55471
spec 19260 1224 19261
subst 55463 55465 55455 55472 55473
refl 55459
law 55475
subst 55462 55458 55455 55474 55476
spec 19890 1225 19891
subst 55454 55459 55456 55477 55478
subst 55454 55456 54745 55457 55479
+ 1234 600
+ 19072 18387
= 55482 19888
refl 55481
law 55484
subst 55483 600 1225 19032 55485
= 54211 19036
refl 890
law 55488
subst 55487 620 1234 19939 55489
subst 55451 55481 55452 55486 55490
subst 55451 55452 54745 55480 55491
refl 891
law 55493
subst 55450 890 54745 55492 55494
subst 55355 55444 55356 55449 55495
subst 55355 55356 54238 55443 55496
refl 55352
law 55498
subst 55354 891 54238 55497 55499
+ 1 54212
= 54213 55501
= 54210 1
+ 1216 1242
+ 21573 55504
+ 54240 55505
+ 1224 54239
+ 54251 55507
= 55508 1
+ 21573 54578
+ 21773 55510
+ 1224 54581
+ 21780 55512
= 55513 1
+ 21773 54578
+ 21573 55515
+ 21780 54581
+ 1224 55517
= 55518 21793
= 55517 1
+ 21773 54577
+ 1216 55521
+ 21780 54580
+ 1215 55523
= 55524 18428
+ 21780 19147
+ 1241 21796
= 55526 55527
spec 21803 1242 21804
spec 55528 54239 55529
refl 55522
law 55531
subst 55525 55521 54241 55530 55532
spec 21798 54577 21805
subst 55520 55522 54242 55533 55534
refl 55516
law 55536
subst 55519 55515 54242 55535 55537
spec 21812 54578 21813
subst 55514 55516 54243 55538 55539
+ 54239 55505
+ 21773 55541
+ 54250 55507
+ 21780 55543
= 55544 21796
= 55543 1
+ 1216 19671
+ 21573 55547
+ 1215 55548
+ 1215 19673
+ 1224 55550
+ 1221 55551
= 55552 1
+ 1215 55547
+ 21573 55554
+ 1221 55550
+ 1224 55556
= 55557 21793
= 55556 1
+ 1215 19671
+ 1216 55560
+ 1221 19673
+ 1215 55562
= 55563 18428
spec 19201 1241 19202
refl 55561
law 55566
subst 55564 55560 54577 55565 55567
+ 1221 18428
= 55569 21464
spec 18456 1216 18457
spec 55570 19671 55571
subst 55559 55561 54578 55568 55572
refl 55555
law 55574
subst 55558 55554 54578 55573 55575
spec 21830 55547 21831
subst 55553 55555 55510 55576 55577
+ 1241 55505
+ 1215 55579
+ 1593 55507
+ 1221 55581
= 55582 18449
= 55581 1
+ 1241 55504
+ 21573 55585
+ 1593 54239
+ 1224 55587
= 55588 21793
= 55587 1
+ 1216 1243
+ 1215 19095
= 55592 18428
refl 55591
law 55594
subst 55593 1243 19671 19735 55595
spec 20065 1242 20066
subst 55590 55591 55547 55596 55597
refl 55586
law 55599
subst 55589 55585 55547 55598 55600
spec 54644 55504 54645
subst 55584 55586 55548 55601 55602
refl 55580
law 55604
subst 55583 55579 55548 55603 55605
spec 54652 55505 54653
subst 55546 55580 55549 55606 55607
subst 55546 55549 55510 55578 55608
refl 55542
law 55610
subst 55545 55541 55510 55609 55611
spec 55312 55505 55313
subst 55509 55542 55511 55612 55613
subst 55509 55511 54243 55540 55614
+ 54240 888
+ 54251 54209
= 55617 55310
= 54209 1
* 54956 1
* 54958 5
= 55621 1
* 49614 1
+ 874 55623
* 54863 5
+ 598 55625
= 55626 1
+ 21573 55623
+ 1224 55625
= 55629 21793
= 55625 1
+ 604 610
+ 603 609
= 55633 1
+ 1216 610
+ 1215 609
= 55636 18428
refl 55635
law 55638
subst 55637 610 1242 20377 55639
= 55633 20381
refl 55632
law 55642
subst 55641 604 1216 18788 55643
subst 55634 55635 55504 55640 55644
spec 54985 1 54991
subst 55631 55632 55504 55645 55646
refl 55628
law 55648
subst 55630 55623 55504 55647 55649
+ 1 55625
= 55626 55651
refl 55624
law 55653
subst 55652 874 21573 21866 55654
subst 55627 55628 55505 55650 55655
spec 55005 1 55006
subst 55622 55624 55505 55656 55657
= 54209 61
refl 888
law 55660
subst 55659 887 54956 55036 55661
subst 55619 55620 55505 55658 55662
refl 55616
law 55664
subst 55618 888 55505 55663 55665
+ 1 54209
= 54210 55667
= 54207 1
* 54864 5
* 54866 17
= 55671 1
+ 66 55625
* 53229 17
+ 258 55674
= 55675 1
+ 21773 55625
+ 21780 55674
= 55678 21796
= 55674 1
+ 295 285
= 55681 1
+ 1221 285
= 55683 18449
refl 55636
law 55685
subst 55684 609 1241 20383 55686
+ 1 285
= 55681 55688
refl 55633
law 55690
subst 55689 603 1215 18796 55691
subst 55682 55636 54239 55687 55692
spec 54894 5 54900
subst 55680 55633 54239 55693 55694
refl 55677
law 55696
subst 55679 55625 54239 55695 55697
+ 1 55674
= 55675 55699
refl 55673
law 55701
subst 55700 66 21773 21898 55702
subst 55676 55677 54240 55698 55703
spec 54914 5 54915
subst 55672 55673 54240 55704 55705
= 54207 21511
refl 886
law 55708
subst 55707 885 54864 54945 55709
subst 55669 55670 54240 55706 55710
refl 889
law 55712
subst 55668 886 54240 55711 55713
subst 55503 55616 55506 55666 55714
subst 55503 55506 54243 55615 55715
refl 892
law 55717
subst 55502 889 54243 55716 55718
subst 54214 55352 55052 55500 55719
subst 54214 55052 54225 55351 55720
subst 54214 54225 898 55051 55721
gen 55722
gen 55723
gen 55724
gen 55725
gen 55726
gen 55727
gen 55728
gen 55729
mp 907 54205 55730
intro 55731
+ 21502 21517
= 55733 1
+ 21512 21407
+ 21773 55735
+ 1223 55736
+ 1216 55737
+ 21573 55738
+ 21511 55739
+ 21509 21498
= 1 55741
= 55741 1
+ 21515 21776
+ 1233 21603
+ 21512 55745
+ 1215 21781
+ 1224 55747
+ 55746 55748
= 55749 1
+ 21514 21776
+ 21511 55751
+ 55745 55748
+ 21512 55753
= 55754 21527
= 55753 1
+ 1216 55736
+ 21573 55757
+ 1223 55758
+ 1229 1221
+ 1239 55760
+ 21780 55761
+ 1215 55762
+ 1224 55763
+ 1233 55764
= 55765 1
+ 1223 55757
+ 21573 55767
+ 1233 55763
+ 1224 55769
= 55770 21793
spec 18847 55736 18854
refl 55768
law 55773
subst 55771 55767 55738 55772 55774
spec 54288 55757 54289
subst 55766 55768 55739 55775 55776
+ 21513 21776
+ 1223 55778
+ 21603 55748
+ 1233 55780
= 55781 18445
= 55780 1
+ 21773 21407
+ 1216 55784
+ 21573 55785
+ 21512 55786
+ 21780 55760
+ 1215 55788
+ 1224 55789
+ 1239 55790
= 55791 1
+ 21512 55785
+ 21573 55793
+ 1239 55789
+ 1224 55795
= 55796 21793
= 55795 1
+ 21512 55784
+ 1216 55799
+ 1239 55788
+ 1215 55801
= 55802 18428
spec 54369 21407 54370
refl 55800
law 55805
subst 55803 55799 55736 55804 55806
spec 54386 55784 54387
subst 55798 55800 55757 55807 55808
refl 55794
law 55810
subst 55797 55793 55757 55809 55811
spec 54395 55785 54396
subst 55792 55794 55758 55812 55813
+ 1224 21776
+ 21512 55815
+ 1229 55748
+ 1239 55817
= 55818 21565
= 55817 1
+ 1224 21775
+ 21573 55821
+ 1229 55747
+ 1224 55823
= 55824 21793
= 55823 1
+ 1224 21774
+ 1216 55827
+ 1229 21781
+ 1215 55829
= 55830 18428
spec 54435 1215 54436
refl 55828
law 55833
subst 55831 55827 55784 55832 55834
spec 18866 21774 18873
subst 55826 55828 55785 55835 55836
refl 55822
law 55838
subst 55825 55821 55785 55837 55839
spec 54457 21775 54458
subst 55820 55822 55786 55840 55841
refl 55816
law 55843
subst 55819 55815 55786 55842 55844
spec 21656 21776 21662
subst 55783 55816 55787 55845 55846
subst 55783 55787 55758 55814 55847
refl 55779
law 55849
subst 55782 55778 55758 55848 55850
+ 55745 1
+ 1233 21654
= 55852 55853
spec 18988 21513 18989
spec 55854 21776 55855
subst 55756 55779 55759 55851 55856
subst 55756 55759 55739 55777 55857
refl 55752
law 55859
subst 55755 55751 55739 55858 55860
+ 55746 1
+ 21512 55852
= 55862 55863
spec 54568 21514 54569
spec 55864 21776 55865
subst 55750 55752 55740 55861 55866
+ 21515 876
+ 55746 21498
= 55869 55862
refl 55868
law 55871
subst 55870 876 21776 21984 55872
+ 1 21498
= 55741 55874
refl 877
law 55876
subst 55875 873 21515 21755 55877
subst 55743 55868 55744 55873 55878
subst 55743 55744 55740 55867 55879
subst 55742 877 55740 55880 55877
+ 21776 21515
+ 55748 55746
= 55883 1
+ 21511 55738
+ 21573 55885
spec 55059 55738 55065
+ 21775 21515
+ 21573 55888
+ 55747 55746
+ 1224 55890
= 55891 21793
= 55890 1
+ 21511 55737
+ 1216 55894
spec 55077 55737 55078
+ 21774 21515
+ 1216 55897
+ 21781 55746
+ 1215 55899
= 55900 18428
= 55899 1
+ 1223 55735
+ 21511 55903
+ 21773 55904
+ 1233 55761
+ 21512 55906
+ 21780 55907
= 55908 1
+ 21773 55903
+ 21511 55910
+ 21780 55906
+ 21512 55912
= 55913 21527
spec 55144 55735 55145
refl 55911
law 55916
subst 55914 55910 55737 55915 55917
spec 55153 55903 55154
subst 55909 55911 55894 55918 55919
+ 1215 21515
+ 21773 55921
+ 1221 55746
+ 21780 55923
= 55924 21796
= 55923 1
+ 1215 21514
+ 21511 55927
+ 1221 55745
+ 21512 55929
= 55930 21527
= 55929 1
+ 1215 21513
+ 1223 55933
+ 1221 21603
+ 1233 55935
= 55936 18445
= 55935 1
+ 21512 21449
+ 1239 21451
= 55940 21565
refl 55939
law 55942
subst 55941 21449 21407 21454 55943
spec 55205 1224 55206
subst 55938 55939 55735 55944 55945
refl 55934
law 55947
subst 55937 55933 55735 55946 55948
spec 18465 21513 18466
subst 55932 55934 55903 55949 55950
refl 55928
law 55952
subst 55931 55927 55903 55951 55953
spec 55228 21514 55229
subst 55926 55928 55904 55954 55955
refl 55922
law 55957
subst 55925 55921 55904 55956 55958
spec 21839 21515 21845
subst 55902 55922 55905 55959 55960
subst 55902 55905 55894 55920 55961
refl 55898
law 55963
subst 55901 55897 55894 55962 55964
+ 55747 1
+ 1215 21837
= 55966 55967
spec 18612 21774 18613
spec 55968 21515 55969
subst 55893 55898 55895 55965 55970
subst 55893 55895 55885 55896 55971
refl 55889
law 55973
subst 55892 55888 55885 55972 55974
+ 55748 1
+ 1224 55966
= 55976 55977
spec 55346 21775 55347
spec 55978 21515 55979
subst 55884 55889 55886 55975 55980
subst 55884 55886 55740 55887 55981
+ 21776 869
+ 55748 21517
= 55984 55976
refl 55983
law 55986
subst 55985 869 21515 21599 55987
+ 1 21517
= 55733 55989
refl 870
law 55991
subst 55990 866 21776 21912 55992
subst 55734 55983 55882 55988 55993
subst 55734 55882 55740 55982 55994
subst 55734 55740 877 55881 55995
gen 55996
gen 55997
gen 55998
gen 55999
gen 56000
gen 56001
mp 884 55732 56002
intro 56003
+ 198 214
+ 56005 851
= 56006 1
+ 844 95
+ 474 460
= 56009 1
+ 845 95
+ 21127 460
= 56012 1
+ 845 18
+ 21127 1259
= 56015 1
+ 17 12468
+ 5 56017
+ 847 850
= 1 56019
= 56019 1
+ 13619 964
+ 94 209
+ 56023 13619
= 56024 1
+ 17 51244
spec 49570 12468 49576
+ 213 964
+ 17 56028
+ 209 13619
+ 94 56030
= 56031 95
= 56030 1
+ 5 845
+ 17 21127
= 56035 25
spec 55019 210 55020
refl 56034
law 56038
subst 56036 845 12468 56037 56039
spec 51716 210 51717
subst 56033 56034 51244 56040 56041
refl 56029
law 56043
subst 56032 56028 51244 56042 56044
+ 56023 1
= 56046 50644
spec 49590 213 49591
spec 56047 964 56048
subst 56025 56029 56026 56045 56049
subst 56025 56026 56018 56027 56050
+ 13619 851
+ 56023 850
= 56053 56046
refl 56052
law 56055
subst 56054 851 964 52189 56056
+ 1 850
= 56019 56058
spec 55019 17 55020
refl 852
law 56061
subst 56059 850 13619 56060 56062
subst 56021 56052 56022 56057 56063
subst 56021 56022 56018 56051 56064
subst 56020 852 56018 56065 56062
+ 12468 647
+ 51247 1260
= 56068 1
+ 5 13619
+ 210 56070
+ 17 56023
+ 213 56072
= 56073 1
+ 210 13619
+ 5 56075
+ 213 56023
+ 17 56077
= 56078 25
spec 50591 213 50592
refl 56076
law 56081
subst 56079 56075 56017 56080 56082
spec 53065 13619 53066
subst 56074 56076 56018 56083 56084
+ 213 647
+ 210 56086
+ 209 1260
+ 213 56088
= 56089 12577
= 56088 1
+ 5 850
+ 17 847
= 56093 25
refl 56092
law 56095
subst 56094 850 13619 56060 56096
spec 51716 17 51717
subst 56091 56092 56070 56097 56098
refl 56087
law 56100
subst 56090 56086 56070 56099 56101
+ 51247 1
= 56103 51698
spec 50974 213 50975
spec 56104 647 56105
subst 56069 56087 56071 56102 56106
subst 56069 56071 56018 56085 56107
+ 12468 18
+ 51247 1259
= 56110 56103
refl 56109
law 56112
subst 56111 18 647 47065 56113
+ 1 1259
= 56015 56115
refl 56014
law 56117
subst 56116 845 12468 56037 56118
subst 56016 56109 56067 56114 56119
subst 56016 56067 56018 56108 56120
subst 56016 56018 852 56066 56121
+ 21127 1
= 56123 56015
subst 56124 18 95 54194 56118
subst 56013 56014 852 56122 56125
+ 1 460
= 56127 56012
= 1 474
refl 844
law 56130
subst 56129 844 845 2872 56131
refl 56011
law 56133
subst 56128 845 844 56132 56134
subst 56010 56011 852 56126 56135
+ 94 52234
+ 1 56137
= 1 56009
+ 52234 648
+ 52239 658
= 56141 1
+ 1 56023
+ 214 56143
+ 214 198
+ 5 56145
+ 210 56146
= 56147 1
+ 214 56023
+ 1 56149
+ 210 56145
+ 5 56151
= 56152 8
spec 51657 209 51660
refl 56150
law 56155
subst 56153 56149 56137 56154 56156
spec 49673 56023 53899
subst 56148 56150 56138 56157 56158
+ 209 648
+ 214 56160
+ 198 658
+ 210 56162
= 56163 459
= 56162 1
+ 1 847
+ 5 56005
= 56167 8
spec 54928 94 54929
refl 56166
law 56170
subst 56168 847 56023 56169 56171
spec 50635 94 50703
subst 56165 56166 56143 56172 56173
refl 56161
law 56175
subst 56164 56160 56143 56174 56176
+ 52239 1
= 56178 50682
spec 52029 209 52030
spec 56179 648 56180
subst 56142 56161 56144 56177 56181
subst 56142 56144 56138 56159 56182
+ 52234 95
+ 52239 460
= 56185 56178
refl 56184
law 56187
subst 56186 95 648 47106 56188
= 56009 56127
spec 54928 214 54929
refl 56008
law 56192
subst 56190 844 52234 56191 56193
subst 56010 56184 56140 56189 56194
subst 56010 56140 56138 56183 56195
subst 56139 56008 56138 56196 56193
+ 56023 954
+ 56145 964
= 56199 1
+ 94 52235
spec 49573 52234 49676
+ 209 954
+ 94 56203
+ 198 964
+ 214 56205
= 56206 848
= 56205 1
+ 1 844
+ 5 474
= 56210 8
refl 56209
law 56212
subst 56211 844 52234 56191 56213
spec 50635 214 50703
subst 56208 56209 52235 56214 56215
refl 56204
law 56217
subst 56207 56203 52235 56216 56218
+ 56145 1
= 56220 51751
spec 49689 209 49690
spec 56221 954 56222
subst 56200 56204 56201 56219 56223
subst 56200 56201 56138 56202 56224
+ 56023 848
+ 56145 851
= 56227 56220
refl 56226
law 56229
subst 56228 848 954 51186 56230
+ 1 851
= 56006 56232
refl 849
law 56234
subst 56233 847 56023 56169 56235
subst 56007 56226 56198 56231 56236
subst 56007 56198 56138 56225 56237
subst 56007 56138 56008 56197 56238
subst 56007 56008 852 56136 56239
intro 56240
intro 56241
gen 56242
gen 56243
gen 56244
gen 56245
gen 56246
gen 56247
gen 56248
gen 56249
mp 863 56004 56250
intro 56251
= 0 51
= 16312 51
imp 56254 87
all 56255
imp 56256 87
= 16312 5
imp 56258 87
all 56259
imp 56260 87
= 0 1
imp 56262 87
imp 56261 56263
spec 123 0 2872
spec 56264 51 56265
= 837 51
spec 56255 0 2872
add0 51
law 56269
mp 56267 56268 56270
intro 56271
mp 56257 56266 56272
= 836 1
mp 838 2872 2872
intro 56275
intro 56276
mp 841 2872 56277
intro 56278
dne 56279
subst 56274 837 51 56270 56280
= 1 836
refl 836
law 56283
subst 56282 836 0 18128 56284
subst 56262 836 51 56281 56285
mp 56253 56273 56286
intro 56287
mp 843 56252 56288
intro 56289
mp 729 2872 2872
intro 56291
intro 56292
mp 833 2872 56293
intro 56294
dne 56295
intro 56296
mp 835 56290 56297
intro 56298
= 52234 53019
imp 20531 56300
+ 5 198
= 56302 51558
imp 490 56303
all 56304
= 647 51225
imp 20552 56306
all 56307
all 56308
spec 653 209 2872
spec 56309 213 56310
spec 56305 94 56311
spec 56301 17 56312
mp 481 56313 2872
mp 657 2872 56314
= 21670 21700
imp 20642 56316
+ 5 213
= 56318 53849
imp 20652 56319
all 56320
= 647 53019
imp 20659 56322
all 56323
all 56324
spec 653 210 2872
spec 56325 214 56326
spec 56321 5 56327
spec 56317 1 56328
mp 461 56329 2872
mp 660 56315 56330
intro 56331
intro 56332
mp 461 56333 21008
intro 56334
mp 481 56335 21016
intro 56336
mp 484 56337 2872
intro 56338
gen 56339
gen 56340
gen 56341
gen 56342
gen 56343
gen 56344
gen 56345
gen 56346
mp 672 56299 56347
intro 56348
= 1260 1
subst 54190 95 648 47106 54194
= 1 1259
subst 56352 18 647 47065 54197
subst 56350 18 648 56351 56353
intro 56354
gen 56355
gen 56356
gen 56357
gen 56358
mp 654 56349 56359
intro 56360
* 213 51
+ 56362 622
+ 867 604
+ 56363 56364
+ 56365 210
* 210 51
+ 56367 295
+ 598 874
+ 56368 56369
+ 56370 213
= 56366 56371
+ 18107 258
+ 4949 56373
+ 56374 56364
+ 56375 94
+ 1269 613
+ 4946 56377
+ 56378 56369
+ 56379 214
= 56376 56380
imp 56381 87
imp 56372 56382
imp 56383 87
imp 56384 87
all 56385
imp 56386 87
imp 56387 87
all 56388
imp 56389 87
imp 56390 87
all 56391
imp 56392 87
spec 640 51 2872
+ 56367 18113
+ 56395 875
+ 56396 214
* 210 0
+ 18107 56398
+ 56399 868
+ 56400 210
= 56397 56401
+ 605 1271
+ 56403 875
+ 56404 17
+ 600 1279
+ 56406 868
+ 56407 94
= 56405 56408
imp 56409 87
imp 56402 56410
imp 56411 87
imp 56412 87
all 56413
imp 56414 87
imp 56415 87
all 56416
imp 56417 87
spec 56391 0 2872
+ 1273 67
+ 18108 56420
+ 56421 94
+ 1270 56
+ 18114 56423
+ 56424 214
= 56422 56425
+ 18113 874
+ 56427 18234
+ 56428 56420
+ 56429 5
+ 1278 604
+ 56431 18240
+ 56432 56423
+ 56433 17
= 56430 56434
imp 56435 87
imp 56426 56436
imp 56437 87
imp 56438 87
all 56439
imp 56440 87
spec 56416 0 2872
spec 56439 0 2872
mp 1298 56443 18370
intro 56444
mp 56441 56442 56445
intro 56446
mp 56418 56419 56447
intro 56448
mp 56393 56394 56449
intro 56450
gen 56451
gen 56452
gen 56453
gen 56454
mp 646 56361 56455
intro 56456
+ 7720 209
+ 7722 198
= 56458 56459
+ 7726 210
+ 7729 213
= 56461 56462
imp 56463 87
imp 56460 56464
imp 56465 87
imp 56466 87
all 56467
imp 56468 87
imp 56469 87
all 56470
imp 56471 87
imp 56472 87
all 56473
imp 56474 87
imp 56475 87
all 56476
imp 56477 87
+ 7790 198
+ 7792 194
= 56479 56480
+ 7796 213
+ 7799 209
= 56482 56483
imp 56484 87
imp 56481 56485
imp 56486 87
imp 56487 87
all 56488
imp 56489 87
imp 56490 87
all 56491
imp 56492 87
imp 56493 87
all 56494
imp 56495 87
imp 56496 87
all 56497
imp 56498 87
+ 7859 194
+ 7862 197
= 56500 56501
+ 7867 209
+ 7871 198
= 56503 56504
imp 56505 87
imp 56502 56506
imp 56507 87
imp 56508 87
all 56509
imp 56510 87
imp 56511 87
all 56512
imp 56513 87
imp 56514 87
all 56515
imp 56516 87
imp 56517 87
all 56518
imp 56519 87
+ 9390 194
+ 9394 197
= 56521 56522
+ 9400 209
+ 9404 198
= 56524 56525
imp 56526 87
imp 56523 56527
imp 56528 87
imp 56529 87
all 56530
imp 56531 87
imp 56532 87
all 56533
imp 56534 87
imp 56535 87
all 56536
imp 56537 87
spec 1411 94 2872
+ 9423 198
+ 9428 194
= 56540 56541
+ 9432 213
+ 9435 209
= 56543 56544
imp 56545 87
imp 56542 56546
imp 56547 87
imp 56548 87
all 56549
imp 56550 87
imp 56551 87
all 56552
imp 56553 87
spec 56536 17 2872
+ 9450 209
+ 9454 198
= 56556 56557
+ 9460 210
+ 9465 213
= 56559 56560
imp 56561 87
imp 56558 56562
imp 56563 87
imp 56564 87
all 56565
imp 56566 87
spec 56552 5 2872
spec 56565 1 2872
+ 9518 193
+ 9521 513
= 56570 56571
+ 9526 194
+ 9530 197
= 56573 56574
imp 56575 87
imp 56572 56576
imp 56577 87
+ 513 209
+ 193 198
= 56579 56580
= 20551 952
imp 56582 87
imp 56581 56583
imp 56584 87
+ 9518 209
+ 9521 198
= 56586 56587
+ 9530 213
= 9565 56589
imp 56590 87
imp 56588 56591
imp 56592 87
imp 56585 56593
imp 56578 56594
+ 9573 513
+ 9575 515
= 56596 56597
+ 9579 197
+ 9582 193
= 56599 56600
imp 56601 87
imp 56598 56602
imp 56603 87
= 50792 50927
imp 56605 87
imp 1151 56606
imp 56607 87
+ 9573 198
+ 9575 194
= 56609 56610
imp 56611 9618
imp 56612 87
imp 56608 56613
imp 56604 56614
all 56615
+ 9625 515
+ 9629 510
= 56617 56618
+ 9636 193
+ 9641 513
= 56620 56621
imp 56622 87
imp 56619 56623
imp 56624 87
+ 510 17
= 56626 914
= 50796 51164
imp 56628 87
imp 56627 56629
imp 56630 87
+ 9629 197
= 9673 56632
imp 56633 9679
imp 56634 87
imp 56631 56635
imp 56625 56636
all 56637
all 56638
+ 9688 510
+ 9693 508
= 56640 56641
+ 9701 513
+ 9708 515
= 56643 56644
imp 56645 87
imp 56642 56646
imp 56647 87
+ 508 17
= 56649 52509
= 50860 50912
imp 56651 87
imp 56650 56652
imp 56653 87
imp 56654 9740
imp 56648 56655
all 56656
all 56657
all 56658
+ 9748 508
+ 9753 1343
= 56660 56661
+ 9761 214
+ 10374 510
= 56663 56664
imp 56665 87
imp 56662 56666
imp 56667 87
+ 1343 17
+ 508 94
= 56669 56670
= 16262 460
imp 56672 87
imp 56671 56673
imp 56674 87
+ 10374 5
= 9789 56676
imp 56677 87
imp 9788 56678
imp 56679 87
imp 56675 56680
imp 56668 56681
all 56682
all 56683
all 56684
all 56685
+ 9802 1343
+ 9807 1345
= 56687 56688
+ 10450 214
+ 10457 210
= 56690 56691
imp 56692 87
imp 56689 56693
imp 56694 87
+ 1345 17
+ 1343 94
= 56696 56697
imp 56698 482
imp 56699 87
+ 10450 1
+ 10457 5
= 56701 56702
imp 56703 87
imp 9834 56704
imp 56705 87
imp 56700 56706
imp 56695 56707
all 56708
all 56709
all 56710
all 56711
all 56712
+ 9846 213
+ 10522 1340
= 56714 56715
+ 10530 214
+ 10537 210
= 56717 56718
imp 56719 87
imp 56716 56720
imp 56721 87
= 16271 480
imp 56723 482
imp 56724 87
+ 10522 94
= 9868 56726
+ 10530 1
+ 10537 5
= 56728 56729
imp 56730 87
imp 56727 56731
imp 56732 87
imp 56725 56733
imp 56722 56734
all 56735
all 56736
all 56737
all 56738
all 56739
all 56740
+ 10596 213
+ 10601 209
= 56742 56743
+ 10609 214
+ 10616 210
= 56745 56746
imp 56747 87
imp 56744 56748
imp 56749 87
+ 10596 17
+ 10601 94
= 56751 56752
+ 10609 1
+ 10616 5
= 56754 56755
imp 56756 87
imp 56753 56757
imp 56758 87
imp 484 56759
imp 56750 56760
all 56761
all 56762
all 56763
all 56764
all 56765
all 56766
all 56767
+ 10660 213
+ 10665 209
= 56769 56770
+ 10673 214
= 56772 474
imp 56773 87
imp 56771 56774
imp 56775 87
+ 10660 17
+ 10665 94
= 56777 56778
+ 10673 1
= 56780 489
imp 56781 87
imp 56779 56782
imp 56783 87
imp 484 56784
imp 56776 56785
all 56786
all 56787
all 56788
all 56789
all 56790
all 56791
all 56792
all 56793
+ 10721 213
+ 10726 209
= 56795 56796
imp 56797 476
imp 56798 87
+ 10721 17
+ 10726 94
= 56800 56801
imp 56802 491
imp 56803 87
imp 484 56804
imp 56799 56805
all 56806
all 56807
all 56808
all 56809
all 56810
all 56811
all 56812
all 56813
all 56814
+ 10775 213
= 56816 471
imp 56817 476
imp 56818 87
+ 10775 17
= 56820 486
imp 56821 491
imp 56822 87
imp 484 56823
imp 56819 56824
all 56825
all 56826
all 56827
all 56828
all 56829
all 56830
all 56831
all 56832
all 56833
all 56834
spec 506 518 2872
spec 56835 526 56836
spec 56815 536 56837
spec 56794 545 56838
spec 56768 193 56839
spec 56741 197 56840
spec 56713 194 56841
spec 56686 198 56842
spec 56659 209 56843
spec 56639 213 56844
spec 56616 210 56845
spec 56595 214 56846
mp 550 56847 2872
mp 478 56848 2872
mp 571 56569 56849
intro 56850
mp 56567 56568 56851
intro 56852
mp 56554 56555 56853
intro 56854
mp 56538 56539 56855
intro 56856
mp 1413 2872 56857
intro 56858
gen 56859
mp 552 2872 56860
intro 56861
dne 56862
mp 56520 2872 56863
intro 56864
gen 56865
mp 555 2872 56866
intro 56867
dne 56868
mp 56499 2872 56869
intro 56870
gen 56871
mp 558 2872 56872
intro 56873
dne 56874
mp 56478 2872 56875
intro 56876
gen 56877
mp 561 2872 56878
intro 56879
dne 56880
intro 56881
intro 56882
gen 56883
gen 56884
gen 56885
gen 56886
gen 56887
gen 56888
gen 56889
gen 56890
gen 56891
gen 56892
gen 56893
gen 56894
mp 597 56457 56895
intro 56896
+ 193 214
= 50796 56898
imp 20531 56899
imp 56581 56900
imp 490 56651
imp 1151 56902
all 56903
= 16262 51149
imp 20552 56905
imp 56627 56906
all 56907
all 56908
+ 510 5
= 51129 56910
imp 458 56911
imp 56650 56912
all 56913
all 56914
all 56915
= 56669 456
+ 1343 1
= 56918 460
imp 458 56919
imp 56917 56920
all 56921
all 56922
all 56923
all 56924
spec 468 193 2872
spec 56925 197 56926
spec 56916 209 56927
spec 56909 213 56928
spec 56904 94 56929
spec 56901 17 56930
mp 472 56931 2872
mp 481 56932 2872
mp 487 2872 56933
= 54133 952
= 20551 12650
imp 20642 56936
imp 56935 56937
imp 20652 56605
imp 472 56939
all 56940
= 21160 56580
imp 20659 56628
imp 56942 56943
all 56944
all 56945
= 52507 51578
imp 458 56651
imp 56947 56948
all 56949
all 56950
all 56951
= 56626 456
imp 458 56672
imp 56953 56954
all 56955
all 56956
all 56957
all 56958
spec 468 194 2872
spec 56959 198 56960
spec 56952 210 56961
spec 56946 214 56962
spec 56941 5 56963
spec 56938 1 56964
mp 475 56965 2872
mp 461 56966 2872
mp 490 56934 56967
intro 56968
intro 56969
mp 461 56970 21008
intro 56971
mp 481 56972 21016
intro 56973
mp 484 56974 2872
intro 56975
mp 475 2872 2872
intro 56977
intro 56978
mp 477 2872 56979
intro 56980
dne 56981
mp 475 56976 56982
intro 56983
mp 472 2872 2872
intro 56985
intro 56986
mp 477 2872 56987
intro 56988
dne 56989
mp 472 56984 56990
intro 56991
mp 478 56992 2872
intro 56993
intro 56994
gen 56995
gen 56996
gen 56997
gen 56998
gen 56999
gen 57000
gen 57001
gen 57002
gen 57003
gen 57004
gen 57005
gen 57006
mp 507 56897 57007
intro 57008
+ 459 1259
+ 460 1259
= 57010 57011
+ 455 1
= 52027 57013
= 20651 455
imp 57014 57015
+ 479 1
= 57017 8
= 479 5
imp 57018 57019
all 57020
spec 40 459 2872
spec 57021 460 57022
spec 57016 1259 57023
mp 57012 57024 2872
intro 57025
+ 20651 456
= 57027 1
+ 455 95
+ 480 460
= 57030 1
+ 456 18
+ 12423 1259
= 57033 1
+ 17 12383
+ 5 57035
+ 455 456
= 1 57037
= 57037 1
+ 658 1260
+ 21670 12383
= 57041 1
+ 214 1260
+ 5 57043
+ 210 12383
+ 17 57045
= 57046 25
= 57045 1
+ 17 456
+ 94 12423
= 57050 95
refl 57049
law 57052
subst 57051 456 12383 21746 57053
spec 53893 94 53894
subst 57048 57049 57035 57054 57055
refl 57044
law 57057
subst 57047 57043 57035 57056 57058
+ 21670 1
= 57060 51666
spec 50998 214 50999
spec 57061 1260 57062
subst 57042 57044 57036 57059 57063
+ 658 1259
+ 21670 456
= 57066 57060
refl 57065
law 57068
subst 57067 1259 1260 18179 57069
+ 1 456
= 57037 57071
refl 57011
law 57073
subst 57072 460 658 49581 57074
subst 57039 57065 57040 57070 57075
subst 57039 57040 57036 57064 57076
subst 57038 57011 57036 57077 57074
+ 12383 647
+ 12424 1260
= 57080 1
+ 94 49505
+ 214 49508
= 57083 1
+ 94 49504
+ 5 57085
+ 214 49507
+ 17 57087
= 57088 25
spec 50542 214 50543
refl 57086
law 57091
subst 57089 57085 57035 57090 57092
spec 51254 49504 51255
subst 57084 57086 57036 57093 57094
+ 214 647
+ 94 57096
+ 210 1260
+ 214 57098
= 57099 848
= 57098 1
+ 5 331
+ 17 329
= 57103 25
refl 57102
law 57105
subst 57104 331 49504 49597 57106
spec 51667 17 51668
subst 57101 57102 49505 57107 57108
refl 57097
law 57110
subst 57100 57096 49505 57109 57111
+ 12424 1
= 57113 51656
spec 49689 214 49690
spec 57114 647 57115
subst 57081 57097 57082 57112 57116
subst 57081 57082 57036 57095 57117
+ 12383 18
+ 12424 1259
= 57120 57113
refl 57119
law 57122
subst 57121 18 647 47065 57123
= 57033 56115
refl 57032
law 57126
subst 57125 456 12383 21746 57127
subst 57034 57119 57079 57124 57128
subst 57034 57079 57036 57118 57129
subst 57034 57036 57011 57078 57130
= 56127 57033
+ 12423 1
= 57133 57033
subst 57134 18 95 54194 57127
subst 57132 456 455 21762 57135
subst 57031 57032 57011 57131 57136
+ 1 49508
= 1 57030
+ 21670 648
+ 655 658
= 57141 1
+ 17 49612
spec 50509 49507 51181
+ 210 648
+ 17 57145
+ 213 658
+ 94 57147
= 57148 95
= 57147 1
+ 1 329
+ 5 215
= 57152 8
refl 57151
law 57154
subst 57153 329 49507 49696 57155
spec 50600 94 50601
subst 57150 57151 49612 57156 57157
refl 57146
law 57159
subst 57149 57145 49612 57158 57160
+ 655 1
= 57162 50590
spec 49590 210 49591
spec 57163 648 57164
subst 57142 57146 57143 57161 57165
subst 57142 57143 57138 57144 57166
+ 21670 95
+ 655 460
= 57169 57162
refl 57168
law 57171
subst 57170 95 648 47106 57172
= 57030 56127
refl 57029
law 57175
subst 57174 455 21670 21703 57176
subst 57031 57168 57140 57173 57177
subst 57031 57140 57138 57167 57178
subst 57139 57029 57138 57179 57176
+ 659 1260
+ 56318 12383
= 57182 1
+ 1 57098
+ 213 12383
+ 5 57185
= 57186 8
= 57185 1
+ 94 215
= 57189 95
refl 57103
law 57191
subst 57190 329 49507 49696 57192
spec 50591 94 50592
subst 57188 57103 49508 57193 57194
refl 57184
law 57196
subst 57187 57098 49508 57195 57197
+ 56318 1
= 57199 50599
spec 22 210 52051
spec 57200 1260 57201
subst 57183 57184 57138 57198 57202
+ 659 1259
+ 56318 456
= 57205 57199
refl 57204
law 57207
subst 57206 1259 1260 18179 57208
= 57027 57071
refl 57010
law 57211
subst 57210 459 659 49680 57212
subst 57028 57204 57181 57209 57213
subst 57028 57181 57138 57203 57214
subst 57028 57138 57029 57180 57215
subst 57028 57029 57011 57137 57216
mp 57012 57026 57217
intro 57218
intro 57219
gen 57220
gen 57221
gen 57222
gen 57223
gen 57224
gen 57225
mp 469 57009 57226
intro 57227
mp 450 2872 2872
intro 57229
intro 57230
mp 452 2872 57231
intro 57232
dne 57233
mp 447 2872 2872
intro 57235
intro 57236
mp 449 57234 57237
intro 57238
dne 57239
mp 444 2872 2872
intro 57241
intro 57242
mp 446 57240 57243
intro 57244
dne 57245
mp 441 2872 2872
intro 57247
intro 57248
mp 443 57246 57249
intro 57250
dne 57251
intro 57252
mp 454 57228 57253
intro 57254
= 116 17
imp 57256 87
all 57257
imp 57258 87
spec 113 5 2872
= 8 17
imp 57261 87
all 57262
imp 57263 87
s 94
+ 57265 1
= 57266 17
imp 57267 87
all 57268
imp 57269 87
= 57266 5
imp 57271 87
all 57272
imp 57273 87
imp 90 57274
imp 57270 57275
s 214
+ 57277 1
= 57278 17
imp 57279 87
all 57280
imp 57281 87
= 57278 5
imp 57283 87
all 57284
imp 57285 87
imp 90 57286
imp 57282 57287
all 57288
spec 107 6 2872
spec 57289 1 57290
spec 57276 5 57291
mp 120 57292 2872
= 1 5
spec 92 1 2872
spec 91 5 57295
= 1 17
refl 5
law 57298
subst 57297 5 1 2872 57299
mp 57294 57296 57300
mp 57264 57293 57301
mp 57259 57260 57302
intro 57303
intro 57304
gen 57305
gen 57306
mp 124 57255 57307
intro 57308
s 1
= 57310 0
nz 1
law 57312
+ 5 57310
= 57314 742
+ 1 6
= 57316 743
= 6 0
imp 57317 57318
+ 1 115
= 57320 13
= 115 5
imp 57321 57322
all 57323
spec 46 57310 2872
spec 57324 0 57325
spec 57319 5 57326
+ 17 6
= 57328 1
+ 115 5
= 57330 1
= 1 160
refl 742
law 57333
subst 57332 742 5 18311 57334
subst 57331 5 742 57335 2872
+ 51 13
= 1 57330
+ 51 5
+ 57339 1
+ 51 17
+ 57341 5
= 57342 1
+ 51 8
+ 51 18
= 57345 16312
refl 57344
law 57347
subst 57346 8 13 18307 57348
+ 57341 1
+ 51 25
= 57350 57351
= 57340 57344
all 57353
spec 23 51 2872
spec 57354 5 57355
spec 57352 1 57356
subst 57343 57344 57337 57349 57357
= 57330 13
= 115 1
spec 13612 51 18306
= 1 170
= 170 1
s 742
s 160
= 57365 57310
refl 57364
law 57367
subst 57366 742 5 18311 57368
addS 5 0
law 57370
subst 57363 57364 6 57369 57371
refl 805
law 57373
subst 57362 805 6 57372 57374
subst 57360 805 57339 57361 57375
refl 7
law 57377
subst 57359 6 57339 57376 57378
subst 57331 57340 57337 57358 57379
subst 57338 7 57337 57380 57378
+ 5 16312
+ 17 57339
= 57383 1
+ 17 16312
= 57385 57351
spec 50510 51 50511
spec 57386 1 57387
subst 57384 57344 57337 57349 57388
= 57328 25
= 6 1
spec 15 1 2872
spec 14 51 57392
= 1 805
= 805 1
s 743
= 57364 57310
refl 57396
law 57398
subst 57397 743 1 18248 57399
addS 1 0
law 57401
subst 57395 57396 57310 57400 57402
refl 799
law 57404
subst 57394 799 57310 57403 57405
subst 57391 799 16312 57393 57406
refl 57314
law 57408
subst 57390 57310 16312 57407 57409
subst 57329 57382 57337 57389 57410
subst 57329 57337 7 57381 57411
subst 57329 7 742 57336 57412
mp 57315 57327 57413
mp 57311 57313 57414
mp 87 2872 57415
intro 57416
gen 57417
mp 111 2872 57418
intro 57419
dne 57420
intro 57421
gen 57422
mp 114 57309 57423
intro 57424
= 848 17
imp 57426 87
all 57427
imp 57428 87
= 459 94
imp 57430 87
all 57431
imp 57432 87
= 49571 17
spec 57431 8 2872
+ 210 18
= 57436 1
= 1 94
subst 54193 95 17 2872 54192
refl 17
law 57440
subst 57438 17 95 57439 57441
= 57436 13
= 1 214
= 1 455
refl 460
law 57446
subst 57445 460 94 2872 57447
refl 94
law 57449
subst 57444 94 460 57448 57450
+ 1 658
+ 455 5
= 1 57453
= 57453 1
+ 658 1
+ 21670 5
= 57457 1
+ 5 954
spec 32 214 50512
+ 17 851
= 57461 25
refl 49572
law 57463
subst 57462 848 954 51186 57464
spec 57061 1 57062
subst 57458 49572 57459 57465 57466
subst 57458 57459 57452 57460 57467
= 57453 13
refl 49588
law 57470
subst 57469 460 658 49581 57471
subst 57455 57456 57452 57468 57472
subst 57454 49588 57452 57473 57471
+ 214 13
+ 210 647
= 57476 1
+ 5 455
= 57478 8
refl 56127
law 57480
subst 57479 460 658 49581 57481
spec 49673 5 53899
subst 57477 56127 57452 57482 57483
= 57436 459
refl 49571
law 57486
subst 57485 8 13 18307 57487
subst 57437 57475 57452 57484 57488
subst 57437 57452 49588 57474 57489
subst 57443 460 94 57451 57490
subst 57437 95 17 57442 57491
mp 57434 57435 57492
intro 57493
mp 57433 2872 57494
intro 57495
gen 57496
mp 98 2872 57497
intro 57498
dne 57499
mp 57429 2872 57500
intro 57501
gen 57502
mp 98 2872 57503
intro 57504
dne 57505
intro 57506
intro 57507
gen 57508
gen 57509
gen 57510
mp 108 57425 57511
intro 57512
= 742 1
spec 88 0 2872
= 160 1
subst 57516 5 1 2872 18311
mp 57514 57515 57517
intro 57518
intro 57519
gen 57520
gen 57521
mp 93 57513 57522
intro 57523
* 66 57310
* 5 57310
* 17 57526
= 57525 57527
imp 81 57528
all 57529
* 56 0
* 5 1272
= 57531 57532
ind 81
* 66 0
= 57535 1
= 1270 67
= 1 1273
refl 1272
law 57539
subst 57538 1272 0 18133 57540
refl 1273
law 57542
subst 57537 0 1272 57541 57543
= 1 1270
subst 57545 1273 0 18140 57543
subst 56262 1273 57532 57544 57546
mul0 56
law 57548
subst 57536 0 57532 57547 57549
mp 57533 57534 57550
* 258 6
= 57552 1
+ 79 66
* 258 5
+ 57555 258
= 57556 1
+ 80 66
* 94 66
+ 57559 258
= 57560 1
+ 56 5
* 17 57562
+ 66 17
* 94 57564
= 57565 874
* 17 6
= 1 57567
mulS 5 1
law 57569
refl 57526
law 57571
subst 57568 57526 57562 57570 57572
refl 57563
law 57574
subst 57566 57562 57526 57573 57575
= 1 57565
+ 66 1
* 94 57578
+ 57559 874
= 57579 57580
* 214 8
+ 598 604
= 57582 57583
all 57584
spec 71 17 2872
spec 57585 56 57586
spec 57581 5 57587
subst 57577 57563 57558 57588 57575
subst 57561 57563 57527 57576 57589
+ 1 258
= 57556 57591
refl 57554
law 57593
subst 57592 79 80 2872 57594
subst 57557 57558 57527 57590 57595
mulS 66 1
law 57597
subst 57553 57554 57527 57596 57598
intro 57599
gen 57600
mp 57530 57551 57601
gen 57602
gen 57603
mp 84 57524 57604
intro 57605
* 1259 5
= 57607 1
* 1 18
* 5 1259
= 57610 1
+ 21511 61
+ 21512 21773
= 57613 1
+ 67 61
+ 867 21773
+ 867 1
= 57616 57617
spec 63 1 2872
spec 62 5 57619
refl 57615
law 57621
subst 57618 61 56 57620 57622
+ 1 21773
= 57613 57624
spec 62 17 57619
refl 57612
law 57627
subst 57625 21511 67 57626 57628
subst 57614 57615 74 57623 57629
* 5 95
+ 21512 56
= 57631 57632
spec 71 1 2872
spec 70 17 57634
spec 57633 5 57635
subst 57611 57612 74 57630 57636
* 1259 1
* 1 1259
= 57638 57639
spec 63 18 2872
spec 57640 1 57641
subst 57608 57609 74 57637 57642
gen 57643
gen 57644
gen 57645
mp 78 57606 57646
intro 57647
* 17 57314
* 17 57310
+ 66 57650
= 57649 57651
imp 69 57652
all 57653
* 5 743
+ 56 1273
= 57655 57656
ind 69
* 17 742
= 57659 1
= 66 1
+ 56 0
+ 66 0
= 57663 57578
refl 57662
law 57665
subst 57664 0 1273 57546 57666
= 1 57663
add0 56
law 57669
subst 57668 57662 56 57670 57666
subst 57661 57662 57656 57667 57671
= 57659 67
refl 57655
law 57674
subst 57673 743 1 18248 57675
subst 57660 56 57656 57672 57676
mp 57657 57658 57677
* 94 57328
= 57679 1
* 17 9
s 18
* 94 57682
= 57683 1
+ 65 17
* 94 18
+ 57686 94
= 57687 1
+ 68 17
+ 258 867
+ 57690 94
= 57691 1
+ 67 17
+ 66 57693
+ 867 94
+ 258 57695
+ 258 1
= 57696 57697
* 94 6
= 1 57699
mulS 17 1
law 57701
refl 57650
law 57703
subst 57700 57650 57693 57702 57704
refl 57694
law 57706
subst 57698 57693 57650 57705 57707
+ 57690 1
+ 258 57617
= 57709 57710
+ 621 5
+ 57712 1
+ 621 8
= 57713 57714
all 57715
spec 23 66 2872
spec 57716 67 57717
spec 57711 17 57718
subst 57692 57694 57651 57708 57719
= 57687 648
refl 57685
law 57722
subst 57721 65 68 2872 57723
subst 57688 57689 57651 57720 57724
mulS 17 8
law 57726
subst 57684 57685 57651 57725 57727
= 57679 874
addS 5 1
law 57730
refl 57649
law 57732
subst 57729 57314 9 57731 57733
subst 57680 57681 57651 57728 57734
intro 57735
gen 57736
mp 57654 57678 57737
gen 57738
gen 57739
mp 72 57648 57740
intro 57741
* 57310 5
= 57526 57743
imp 62 57744
all 57745
= 1272 48
ind 62
= 1273 1
= 1 354
spec 49 1 2872
refl 48
law 57752
subst 57750 48 0 57751 57753
subst 57749 0 48 57754 18133
mp 57747 57748 57755
= 57567 1
= 57564 1
+ 61 5
* 6 17
= 1 57760
spec 59 1 2872
spec 58 5 57762
refl 57743
law 57764
subst 57761 57743 57759 57763 57765
= 57564 42
refl 57562
law 57768
subst 57767 56 61 2872 57769
subst 57758 57759 57743 57766 57770
subst 57757 57562 57743 57771 57570
intro 57772
gen 57773
mp 57746 57756 57774
gen 57775
mp 64 57742 57776
intro 57777
* 6 57310
+ 57526 57310
= 57779 57780
imp 58 57781
all 57782
* 57310 0
+ 1272 0
= 57784 57785
ind 58
* 6 0
= 57788 1
+ 1273 0
= 1 57790
add0 1272
law 57792
refl 57785
law 57794
subst 57791 57785 1272 57793 57795
subst 56262 1272 57785 57796 57541
mul0 57310
law 57798
subst 57789 0 57785 57797 57799
mp 57786 57787 57800
* 115 6
= 57802 1
+ 55 6
* 115 5
+ 57805 115
= 57806 1
+ 57 6
+ 66 5
+ 57809 115
= 57810 1
+ 57 5
s 57812
+ 57809 17
s 57814
= 57815 1
+ 57562 1
s 57817
+ 57564 5
s 57819
= 57820 1
+ 57562 57310
+ 57564 6
= 57823 57316
refl 57822
law 57825
subst 57824 57562 57526 57573 57826
= 1 57823
addS 57562 1
law 57829
subst 57828 57822 57818 57830 57826
subst 57821 57822 57780 57827 57831
= 57815 57310
+ 57809 1
+ 57578 5
= 57834 57835
+ 258 5
+ 57837 1
+ 57697 5
= 57838 57839
all 57840
spec 29 56 2872
spec 57841 1 57842
spec 57836 5 57843
refl 57813
law 57845
subst 57833 57812 57817 57844 57846
subst 57816 57818 57780 57832 57847
addS 57 5
law 57849
subst 57811 57813 57780 57848 57850
= 57806 57320
refl 57804
law 57853
subst 57852 55 57 2872 57854
subst 57807 57808 57780 57851 57855
mulS 6 1
law 57857
subst 57803 57804 57780 57856 57858
intro 57859
gen 57860
mp 57783 57801 57861
gen 57862
mp 60 57778 57863
intro 57864
= 1285 1
+ 1272 1
+ 1273 5
= 57868 1
= 57868 13
refl 57867
law 57871
subst 57870 1272 0 18133 57872
subst 57869 2 1 18257 57873
mulS 1 0
law 57875
subst 57866 57867 1 57874 57876
gen 57877
mp 54 57865 57878
intro 57879
* 0 57310
= 57881 0
imp 49 57882
all 57883
= 9484 0
ind 49
mul0 0
law 57887
mp 57885 57886 57888
* 0 6
= 57890 1
+ 48 0
+ 354 0
= 57893 1
add0 48
law 57895
subst 57894 48 0 2872 57896
mulS 0 1
law 57898
subst 57891 57892 0 57897 57899
intro 57900
gen 57901
mp 57884 57889 57902
mp 50 57880 57903
intro 57904
= 95 25
= 94 17
imp 57906 57907
= 848 8
= 214 5
imp 57909 57910
all 57911
spec 40 17 2872
spec 57912 5 57913
spec 57908 1 57914
= 927 1
= 53211 1
spec 14 5 57392
subst 57917 13 8 57918 2872
subst 57916 42 8 57919 54047
mp 36 57915 57920
intro 57921
gen 57922
gen 57923
gen 57924
mp 47 57905 57925
intro 57926
+ 17 57310
= 57928 57314
imp 57929 37
imp 38 57930
all 57931
imp 744 85
ind 38
= 17 1
subst 57516 743 1 18248 2872
subst 57935 742 1 57936 57335
intro 57937
mp 57933 57934 57938
s 25
= 57940 9
inj 25 8
law 57942
s 927
= 57944 1
+ 94 6
= 57946 1
subst 57947 57314 9 57731 2872
= 1 57946
addS 17 1
law 57950
refl 57928
law 57952
subst 57949 57928 57940 57951 57953
subst 57945 57928 9 57948 57954
mp 57941 57943 57955
mp 36 2872 57956
intro 57957
intro 57958
gen 57959
mp 57932 57939 57960
gen 57961
gen 57962
mp 41 57927 57963
intro 57964
+ 94 18
= 57966 1
+ 1259 5
= 57968 1
+ 647 1
+ 1260 1
= 57971 49569
spec 50998 17 50999
spec 57972 1 57973
= 57968 13
refl 19
law 57976
subst 57975 18 647 47065 57977
subst 57969 57970 31 57974 57978
= 1 57968
+ 1259 1
= 57981 49568
spec 49590 5 49591
spec 57982 1 57983
subst 57980 19 20 57984 57977
subst 57967 19 31 57979 57985
gen 57986
gen 57987
gen 57988
mp 35 57965 57989
intro 57990
+ 17 13
+ 927 17
= 1 57993
spec 49590 1 49591
spec 50997 5 57995
refl 26
law 57997
subst 57994 26 57992 57996 57998
= 57966 95
refl 20
law 58001
subst 58000 8 13 18307 58002
subst 57967 57992 26 57999 58003
subst 57969 20 26 58004 57984
gen 58005
gen 58006
gen 58007
mp 30 57991 58008
intro 58009
+ 18 57310
+ 17 57314
= 58011 58012
imp 21 58013
all 58014
+ 8 0
+ 5 743
= 58016 58017
ind 21
+ 18 0
= 58020 1
= 18 25
= 1 742
refl 743
law 58024
subst 58023 743 1 18248 58025
refl 8
law 58027
subst 58022 1 743 58026 58028
add0 8
law 58030
subst 58021 8 58017 58029 58031
mp 58018 58019 58032
+ 1259 6
= 58034 1
s 19
s 57968
= 58037 1
s 20
s 57966
= 58040 1
+ 17 9
+ 94 57682
= 58043 95
= 1 57328
subst 58045 57314 9 57731 57409
refl 58042
law 58047
subst 58044 9 57314 58046 58048
= 1 58043
addS 17 8
law 58051
subst 58050 58042 58039 58052 58048
subst 58041 58042 58012 58049 58053
= 58037 57310
refl 58036
law 58056
subst 58055 19 20 2872 58057
subst 58038 58039 58012 58054 58058
addS 18 1
law 58060
subst 58035 58036 58012 58059 58061
intro 58062
gen 58063
mp 58015 58033 58064
gen 58065
gen 58066
mp 24 58010 58067
intro 58068
+ 57310 5
= 57314 58070
imp 14 58071
all 58072
= 743 2
ind 14
= 1 16328
refl 2
law 58077
subst 58076 2 1 18257 58078
subst 57514 1 2 58079 18248
mp 58074 58075 58080
= 57682 1
s 13
+ 6 17
= 1 58084
spec 11 1 2872
spec 10 5 58086
refl 58070
law 58088
subst 58085 58070 58083 58087 58089
= 57682 57310
refl 9
law 58092
subst 58091 8 13 2872 58093
subst 58082 58083 58070 58090 58094
subst 57329 9 58070 58095 57731
intro 58096
gen 58097
mp 58073 58081 58098
gen 58099
mp 16 58069 58100
intro 58101
+ 6 57310
s 57314
= 58103 58104
imp 10 58105
all 58106
+ 57310 0
= 58108 57396
ind 10
+ 6 0
= 58111 1
= 6 57310
refl 57310
law 58114
subst 58113 1 743 58026 58115
add0 57310
law 58117
subst 58112 57310 57396 58116 58118
mp 58109 58110 58119
+ 115 6
= 58121 1
s 7
s 57330
= 58124 1
s 9
s 57682
= 58127 57310
refl 58126
law 58129
subst 58128 9 57314 58046 58130
= 58124 57310
refl 58123
law 58133
subst 58132 7 9 2872 58134
subst 58125 58126 58104 58131 58135
addS 6 1
law 58137
subst 58122 58123 58104 58136 58138
intro 58139
gen 58140
mp 58107 58120 58141
gen 58142
mp 12 58102 58143
intro 58144
+ 0 57310
= 58146 57310
imp 3 58147
all 58148
= 836 0
ind 3
mp 58150 58151 18128
+ 0 6
= 58153 1
s 2
s 16328
= 58156 57310
refl 58155
law 58158
subst 58157 2 1 2872 58159
addS 0 1
law 58161
subst 58154 58155 57310 58160 58162
intro 58163
gen 58164
mp 58149 58152 58165
mp 4 58145 58166"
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
