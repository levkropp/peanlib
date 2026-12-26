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
  peanis_table% "v n8
v n3
+ 0 1
v n7
v n4
+ 3 4
= 2 5
v n6
v n1
+ 7 8
v n5
v n2
+ 10 11
= 9 12
bot
imp 13 14
imp 6 15
imp 16 14
v n10
+ 18 0
z
s 20
s 21
s 22
* 23 8
+ 19 24
v n9
+ 26 3
+ 27 11
v n0
* 23 29
+ 28 30
= 25 31
imp 32 14
all 33
imp 34 14
imp 35 14
all 36
imp 37 14
+ 7 4
+ 39 24
+ 10 1
+ 41 11
+ 42 30
= 40 43
imp 44 14
all 45
imp 46 14
imp 47 14
all 48
imp 49 14
imp 38 50
imp 17 51
all 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
v n11
+ 62 26
+ 63 24
+ 19 1
+ 65 30
= 64 66
imp 67 14
all 68
imp 69 14
imp 70 14
all 71
imp 72 14
+ 3 10
+ 74 24
+ 39 11
+ 76 30
= 75 77
imp 78 14
all 79
imp 80 14
imp 81 14
all 82
imp 83 14
+ 62 3
+ 26 10
+ 85 86
+ 87 24
+ 18 7
+ 0 4
+ 89 90
+ 1 11
+ 91 92
+ 93 30
= 88 94
imp 95 14
all 96
imp 97 14
imp 98 14
all 99
imp 100 14
imp 84 101
imp 73 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
v n12
* 114 114
* 62 62
+ 115 116
* 26 18
* 18 26
+ 118 119
+ 117 120
+ 121 11
* 62 114
* 114 62
+ 123 124
* 18 18
* 26 26
+ 126 127
+ 125 128
+ 129 1
= 122 130
* 114 18
* 62 26
+ 132 133
* 18 114
* 26 62
+ 135 136
+ 134 137
+ 138 120
+ 139 29
* 62 18
* 114 26
+ 141 142
* 26 114
* 18 62
+ 144 145
+ 143 146
+ 147 128
+ 148 8
= 140 149
imp 150 14
imp 131 151
imp 152 14
* 1 114
* 11 62
+ 154 155
* 29 18
* 8 26
+ 157 158
+ 156 159
+ 160 3
* 11 114
* 1 62
+ 162 163
* 8 18
* 29 26
+ 165 166
+ 164 167
+ 168 0
= 161 169
* 1 18
* 11 26
+ 171 172
* 8 114
* 29 62
+ 174 175
+ 173 176
+ 177 159
+ 178 10
* 11 18
* 1 26
+ 180 181
* 29 114
* 8 62
+ 183 184
+ 182 185
+ 186 167
+ 187 7
= 179 188
imp 189 14
imp 170 190
imp 191 14
imp 192 14
imp 153 193
imp 194 14
imp 195 14
all 196
imp 197 14
imp 198 14
all 199
imp 200 14
imp 201 14
all 202
imp 203 14
imp 204 14
all 205
imp 206 14
* 11 11
* 208 11
+ 41 209
+ 210 30
= 40 211
imp 212 14
all 213
imp 214 14
imp 215 14
all 216
imp 217 14
imp 38 218
imp 207 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
all 227
all 228
v n23
* 230 230
v n22
* 232 232
+ 231 233
v n20
v n21
* 235 236
* 236 235
+ 237 238
+ 234 239
+ 240 11
* 232 230
* 230 232
+ 242 243
* 236 236
* 235 235
+ 245 246
+ 244 247
+ 248 1
= 241 249
* 230 236
* 232 235
+ 251 252
* 236 230
* 235 232
+ 254 255
+ 253 256
+ 257 239
+ 258 29
* 232 236
* 230 235
+ 260 261
* 235 230
* 236 232
+ 263 264
+ 262 265
+ 266 247
+ 267 8
= 259 268
imp 269 14
imp 250 270
imp 271 14
* 1 230
* 11 232
+ 273 274
* 29 236
* 8 235
+ 276 277
+ 275 278
v n14
+ 279 280
* 11 230
* 1 232
+ 282 283
* 8 236
* 29 235
+ 285 286
+ 284 287
v n15
+ 288 289
= 281 290
* 1 236
* 11 235
+ 292 293
* 8 230
* 29 232
+ 295 296
+ 294 297
+ 298 278
+ 299 114
* 11 236
* 1 235
+ 301 302
* 29 230
* 8 232
+ 304 305
+ 303 306
+ 307 287
v n13
+ 308 309
= 300 310
imp 311 14
imp 291 312
imp 313 14
imp 314 14
imp 272 315
imp 316 14
imp 317 14
all 318
imp 319 14
imp 320 14
all 321
imp 322 14
imp 323 14
all 324
imp 325 14
imp 326 14
all 327
imp 328 14
v n19
* 330 330
v n18
* 332 332
+ 331 333
v n16
v n17
* 335 336
* 336 335
+ 337 338
+ 334 339
+ 340 11
* 332 330
* 330 332
+ 342 343
* 336 336
* 335 335
+ 345 346
+ 344 347
+ 348 1
= 341 349
* 330 336
* 332 335
+ 351 352
* 336 330
* 335 332
+ 354 355
+ 353 356
+ 357 339
+ 358 29
* 332 336
* 330 335
+ 360 361
* 335 330
* 336 332
+ 363 364
+ 362 365
+ 366 347
+ 367 8
= 359 368
imp 369 14
imp 350 370
imp 371 14
* 1 330
* 11 332
+ 373 374
* 29 336
* 8 335
+ 376 377
+ 375 378
+ 379 18
* 11 330
* 1 332
+ 381 382
* 8 336
* 29 335
+ 384 385
+ 383 386
+ 387 62
= 380 388
* 1 336
* 11 335
+ 390 391
* 8 330
* 29 332
+ 393 394
+ 392 395
+ 396 378
+ 397 0
* 11 336
* 1 335
+ 399 400
* 29 330
* 8 332
+ 402 403
+ 401 404
+ 405 386
+ 406 26
= 398 407
imp 408 14
imp 389 409
imp 410 14
imp 411 14
imp 372 412
imp 413 14
imp 414 14
all 415
imp 416 14
imp 417 14
all 418
imp 419 14
imp 420 14
all 421
imp 422 14
imp 423 14
all 424
imp 425 14
+ 85 11
+ 89 1
= 427 428
+ 86 29
+ 90 8
= 430 431
imp 432 14
imp 429 433
imp 434 14
* 20 1
* 21 11
+ 436 437
* 20 8
* 21 29
+ 439 440
+ 438 441
+ 442 7
* 21 1
* 20 11
+ 444 445
* 21 8
* 20 29
+ 447 448
+ 446 449
+ 450 3
= 443 451
+ 441 446
+ 453 441
+ 454 4
+ 449 438
+ 456 449
+ 457 10
= 455 458
imp 459 14
imp 452 460
imp 461 14
imp 462 14
all 463
imp 464 14
imp 465 14
all 466
imp 467 14
imp 468 14
all 469
imp 470 14
imp 471 14
all 472
imp 473 14
+ 236 336
+ 330 289
+ 475 476
+ 477 24
+ 235 335
+ 332 280
+ 479 480
+ 481 20
+ 482 30
= 478 483
imp 484 14
all 485
imp 486 14
imp 487 14
all 488
imp 489 14
imp 474 490
imp 435 491
imp 426 492
imp 329 493
all 494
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
all 507
all 508
all 509
all 510
all 511
all 512
all 513
imp 514 14
imp 229 515
imp 516 14
imp 517 14
imp 113 518
imp 519 14
imp 520 14
imp 61 521
imp 522 14"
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
* 51 1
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
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 1
= 25 5
imp 92 86
all 93
imp 94 86
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 86
all 102
imp 103 86
= 100 5
imp 105 86
all 106
imp 107 86
imp 95 108
imp 104 109
all 110
all 111
all 112
+ 99 5
+ 114 1
= 115 18
imp 116 86
all 117
imp 118 86
imp 119 104
all 120
all 121
all 122
s 17
+ 124 1
= 125 6
imp 126 86
all 127
imp 128 86
imp 95 129
all 130
all 131
= 7 5
imp 133 86
all 134
imp 135 86
imp 136 86
all 137
= 125 5
imp 139 86
all 140
imp 141 86
imp 91 86
imp 142 143
all 144
all 145
= 1 0
imp 147 86
s 1
= 5 149
imp 150 86
all 151
imp 152 86
imp 148 153
all 154
imp 143 142
imp 95 156
all 157
all 158
= 8 17
imp 160 86
all 161
imp 162 86
imp 163 91
imp 95 164
all 165
all 166
v n4
+ 17 168
v n5
* 170 5
+ 169 171
+ 17 99
* 170 1
+ 173 174
= 172 175
imp 176 86
all 177
imp 178 86
imp 179 86
all 180
imp 181 86
+ 168 171
+ 99 174
= 183 184
imp 185 86
all 186
imp 187 86
imp 188 86
all 189
imp 190 86
imp 182 191
all 192
all 193
all 194
all 195
+ 168 17
+ 197 171
+ 99 17
+ 199 174
= 198 200
imp 201 86
all 202
imp 203 86
imp 204 86
all 205
imp 206 86
imp 191 207
all 208
all 209
all 210
all 211
+ 168 5
= 213 199
v n6
v n7
* 216 5
+ 215 217
+ 170 17
* 216 1
+ 219 220
= 218 221
imp 222 86
all 223
imp 224 86
imp 225 86
all 226
imp 227 86
+ 168 217
+ 199 220
= 229 230
imp 231 86
all 232
imp 233 86
imp 234 86
all 235
imp 236 86
imp 228 237
imp 214 238
all 239
all 240
all 241
all 242
all 243
all 244
+ 216 168
+ 215 170
= 246 247
= 100 18
+ 216 99
+ 168 1
+ 250 251
+ 215 17
+ 170 5
+ 253 254
= 252 255
imp 249 256
imp 248 257
all 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
v n8
+ 267 99
= 268 246
+ 215 5
= 270 219
imp 271 86
imp 269 272
imp 273 86
v n10
+ 275 267
s 51
s 277
* 278 5
+ 276 279
v n9
+ 281 216
+ 282 17
* 278 1
+ 283 284
= 280 285
imp 286 86
all 287
imp 288 86
imp 289 86
all 290
imp 291 86
+ 215 168
+ 293 279
+ 170 99
+ 295 17
+ 296 284
= 294 297
imp 298 86
all 299
imp 300 86
imp 301 86
all 302
imp 303 86
imp 292 304
imp 274 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
+ 99 171
+ 17 174
= 316 317
imp 318 86
all 319
imp 320 86
imp 321 86
all 322
imp 323 86
= 183 317
imp 325 86
all 326
imp 327 86
imp 328 86
all 329
imp 330 86
imp 324 331
imp 191 332
all 333
all 334
all 335
all 336
imp 191 182
all 338
all 339
all 340
all 341
* 215 5
+ 170 343
* 215 1
+ 168 345
= 344 346
imp 347 86
all 348
imp 349 86
imp 350 86
all 351
imp 352 86
+ 99 343
+ 17 345
= 354 355
imp 356 86
all 357
imp 358 86
imp 359 86
all 360
imp 361 86
+ 295 343
+ 197 345
= 363 364
imp 365 86
all 366
imp 367 86
imp 368 86
all 369
imp 370 86
imp 362 371
imp 353 372
all 373
all 374
all 375
all 376
all 377
* 267 5
+ 216 379
+ 215 99
* 267 1
+ 381 382
= 380 383
imp 384 86
all 385
imp 386 86
imp 387 86
all 388
imp 389 86
+ 170 379
+ 197 382
= 391 392
imp 393 86
all 394
imp 395 86
imp 396 86
all 397
imp 398 86
+ 216 170
+ 400 379
+ 293 199
+ 402 382
= 401 403
imp 404 86
all 405
imp 406 86
imp 407 86
all 408
imp 409 86
imp 399 410
imp 390 411
all 412
all 413
all 414
all 415
all 416
all 417
all 418
v n11
+ 420 281
+ 421 279
+ 276 99
+ 423 284
= 422 424
imp 425 86
all 426
imp 427 86
imp 428 86
all 429
imp 430 86
+ 400 279
+ 293 17
+ 433 284
= 432 434
imp 435 86
all 436
imp 437 86
imp 438 86
all 439
imp 440 86
+ 420 216
+ 281 170
+ 442 443
+ 444 279
+ 275 215
+ 267 168
+ 446 447
+ 448 199
+ 449 284
= 445 450
imp 451 86
all 452
imp 453 86
imp 454 86
all 455
imp 456 86
imp 441 457
imp 431 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468
+ 168 99
+ 470 345
= 344 471
imp 472 86
all 473
imp 474 86
imp 475 86
all 476
imp 477 86
= 344 364
imp 479 86
all 480
imp 481 86
imp 482 86
all 483
imp 484 86
imp 362 485
imp 478 486
all 487
all 488
all 489
all 490
all 491
* 168 17
+ 493 171
* 99 17
+ 495 174
= 494 496
imp 497 86
all 498
imp 499 86
imp 500 86
all 501
imp 502 86
imp 191 503
all 504
all 505
all 506
all 507
* 17 168
+ 509 171
* 17 99
+ 511 174
= 510 512
imp 513 86
all 514
imp 515 86
imp 516 86
all 517
imp 518 86
imp 191 519
all 520
all 521
all 522
all 523
* 170 99
+ 525 343
+ 493 345
= 526 527
imp 528 86
all 529
imp 530 86
imp 531 86
all 532
imp 533 86
imp 362 534
imp 353 535
all 536
all 537
all 538
all 539
all 540
* 99 5
+ 17 542
* 99 1
+ 17 544
= 543 545
imp 546 86
all 547
imp 548 86
imp 549 86
all 550
imp 551 86
all 552
all 553
* 168 5
+ 99 555
* 168 1
+ 17 557
= 556 558
imp 559 86
all 560
imp 561 86
imp 562 86
all 563
imp 564 86
+ 17 555
+ 99 557
= 566 567
imp 568 86
all 569
imp 570 86
imp 571 86
all 572
imp 573 86
imp 565 574
all 575
all 576
all 577
* 216 170
* 215 168
+ 579 580
+ 581 379
* 215 170
* 216 168
+ 583 584
+ 585 495
+ 586 382
= 582 587
imp 588 86
all 589
imp 590 86
imp 591 86
all 592
imp 593 86
imp 399 594
imp 390 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
+ 17 0
+ 604 557
= 556 605
imp 606 86
all 607
imp 608 86
imp 609 86
all 610
imp 611 86
+ 99 0
+ 613 557
= 566 614
imp 615 86
all 616
imp 617 86
imp 618 86
all 619
imp 620 86
imp 612 621
all 622
all 623
all 624
* 168 99
* 0 17
+ 626 627
+ 628 555
* 0 99
+ 630 493
+ 631 0
+ 632 557
= 629 633
imp 634 86
all 635
imp 636 86
imp 637 86
all 638
imp 639 86
all 640
all 641
all 642
* 420 216
* 275 215
+ 644 645
* 267 170
* 281 168
+ 647 648
+ 646 649
* 420 170
* 275 168
+ 651 652
* 281 216
* 267 215
+ 654 655
+ 653 656
+ 657 649
+ 650 658
+ 659 279
* 275 216
* 420 215
+ 661 662
* 281 170
* 267 168
+ 664 665
+ 663 666
* 275 170
* 420 168
+ 668 669
* 267 216
* 281 215
+ 671 672
+ 670 673
+ 674 666
+ 667 675
+ 676 495
+ 677 284
= 660 678
imp 679 86
all 680
imp 681 86
imp 682 86
all 683
imp 684 86
imp 441 685
imp 431 686
all 687
all 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
v n12
* 698 698
* 420 420
+ 699 700
* 281 275
* 275 281
+ 702 703
+ 701 704
+ 705 17
* 420 698
* 698 420
+ 707 708
* 275 275
* 281 281
+ 710 711
+ 709 712
+ 713 99
= 706 714
* 698 275
* 420 281
+ 716 717
* 275 698
* 281 420
+ 719 720
+ 718 721
+ 722 704
+ 723 1
* 420 275
* 698 281
+ 725 726
* 281 698
* 275 420
+ 728 729
+ 727 730
+ 731 712
+ 732 5
= 724 733
imp 734 86
imp 715 735
imp 736 86
* 99 698
* 17 420
+ 738 739
* 1 275
* 5 281
+ 741 742
+ 740 743
+ 744 216
* 17 698
* 99 420
+ 746 747
* 5 275
* 1 281
+ 749 750
+ 748 751
+ 752 267
= 745 753
* 99 275
* 17 281
+ 755 756
* 5 698
* 1 420
+ 758 759
+ 757 760
+ 761 743
+ 762 170
* 17 275
* 99 281
+ 764 765
* 1 698
* 5 420
+ 767 768
+ 766 769
+ 770 751
+ 771 215
= 763 772
imp 773 86
imp 754 774
imp 775 86
imp 776 86
imp 737 777
imp 778 86
imp 779 86
all 780
imp 781 86
imp 782 86
all 783
imp 784 86
imp 785 86
all 786
imp 787 86
imp 788 86
all 789
imp 790 86
* 17 17
* 792 17
+ 295 793
+ 794 284
= 294 795
imp 796 86
all 797
imp 798 86
imp 799 86
all 800
imp 801 86
imp 292 802
imp 791 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
+ 51 1
= 814 5
imp 815 86
all 816
imp 817 86
imp 818 153
all 819
= 814 6
imp 821 86
all 822
imp 823 86
all 824
s 99
= 7 826
imp 827 86
all 828
imp 829 86
* 826 1
+ 831 5
= 832 17
imp 833 86
all 834
imp 835 86
imp 836 86
imp 830 837
imp 838 86
imp 839 86
all 840
imp 841 86
all 842
all 843
= 7 99
imp 845 86
all 846
imp 847 86
+ 66 1
= 849 99
imp 850 86
imp 848 851
imp 852 86
imp 853 86
all 854
imp 855 86
imp 856 86
all 857
imp 858 86
imp 818 859
all 860
all 861
imp 129 95
all 863
all 864
= 7 278
imp 866 86
all 867
imp 868 86
= 1 51
imp 870 86
= 1 277
imp 871 872
imp 148 873
imp 869 874
all 875
+ 17 279
+ 0 284
= 877 878
imp 879 86
all 880
imp 881 86
imp 882 86
all 883
imp 884 86
imp 885 86
+ 51 284
= 877 887
imp 888 86
all 889
imp 890 86
imp 891 86
all 892
imp 893 86
imp 894 86
+ 277 284
= 877 896
imp 897 86
all 898
imp 899 86
imp 900 86
all 901
imp 902 86
imp 895 903
imp 886 904
all 905
+ 99 279
+ 604 284
= 907 908
imp 909 86
all 910
imp 911 86
imp 912 86
all 913
imp 914 86
imp 915 86
+ 17 51
+ 917 284
= 907 918
imp 919 86
all 920
imp 921 86
imp 922 86
all 923
imp 924 86
imp 925 86
+ 17 277
+ 927 284
= 907 928
imp 929 86
all 930
imp 931 86
imp 932 86
all 933
imp 934 86
imp 926 935
imp 916 936
all 937
all 938
* 51 17
+ 630 940
* 0 5
+ 942 52
+ 941 943
+ 944 215
* 51 99
+ 946 627
* 51 5
+ 948 48
+ 947 949
+ 950 216
= 945 951
+ 943 947
+ 953 943
+ 954 168
+ 949 941
+ 956 949
+ 957 170
= 955 958
imp 959 86
imp 952 960
imp 961 86
imp 962 86
all 963
imp 964 86
imp 965 86
all 966
imp 967 86
imp 968 86
all 969
imp 970 86
imp 971 86
all 972
imp 973 86
+ 295 279
+ 197 0
+ 976 284
= 975 977
imp 978 86
all 979
imp 980 86
imp 981 86
all 982
imp 983 86
imp 974 984
all 985
all 986
all 987
all 988
+ 170 279
+ 470 284
= 990 991
imp 992 86
all 993
imp 994 86
imp 995 86
all 996
imp 997 86
+ 197 284
= 990 999
imp 1000 86
all 1001
imp 1002 86
imp 1003 86
all 1004
imp 1005 86
+ 17 284
= 907 1007
imp 1008 86
all 1009
imp 1010 86
imp 1011 86
all 1012
imp 1013 86
imp 1006 1014
imp 998 1015
all 1016
all 1017
all 1018
all 1019
v n23
* 1021 1021
v n22
* 1023 1023
+ 1022 1024
v n20
v n21
* 1026 1027
* 1027 1026
+ 1028 1029
+ 1025 1030
+ 1031 17
* 1023 1021
* 1021 1023
+ 1033 1034
* 1027 1027
* 1026 1026
+ 1036 1037
+ 1035 1038
+ 1039 99
= 1032 1040
* 1021 1027
* 1023 1026
+ 1042 1043
* 1027 1021
* 1026 1023
+ 1045 1046
+ 1044 1047
+ 1048 1030
+ 1049 1
* 1023 1027
* 1021 1026
+ 1051 1052
* 1026 1021
* 1027 1023
+ 1054 1055
+ 1053 1056
+ 1057 1038
+ 1058 5
= 1050 1059
imp 1060 86
imp 1041 1061
imp 1062 86
* 99 1021
* 17 1023
+ 1064 1065
* 1 1027
* 5 1026
+ 1067 1068
+ 1066 1069
v n14
+ 1070 1071
* 17 1021
* 99 1023
+ 1073 1074
* 5 1027
* 1 1026
+ 1076 1077
+ 1075 1078
v n15
+ 1079 1080
= 1072 1081
* 99 1027
* 17 1026
+ 1083 1084
* 5 1021
* 1 1023
+ 1086 1087
+ 1085 1088
+ 1089 1069
+ 1090 698
* 17 1027
* 99 1026
+ 1092 1093
* 1 1021
* 5 1023
+ 1095 1096
+ 1094 1097
+ 1098 1078
v n13
+ 1099 1100
= 1091 1101
imp 1102 86
imp 1082 1103
imp 1104 86
imp 1105 86
imp 1063 1106
imp 1107 86
imp 1108 86
all 1109
imp 1110 86
imp 1111 86
all 1112
imp 1113 86
imp 1114 86
all 1115
imp 1116 86
imp 1117 86
all 1118
imp 1119 86
v n19
* 1121 1121
v n18
* 1123 1123
+ 1122 1124
v n16
v n17
* 1126 1127
* 1127 1126
+ 1128 1129
+ 1125 1130
+ 1131 17
* 1123 1121
* 1121 1123
+ 1133 1134
* 1127 1127
* 1126 1126
+ 1136 1137
+ 1135 1138
+ 1139 99
= 1132 1140
* 1121 1127
* 1123 1126
+ 1142 1143
* 1127 1121
* 1126 1123
+ 1145 1146
+ 1144 1147
+ 1148 1130
+ 1149 1
* 1123 1127
* 1121 1126
+ 1151 1152
* 1126 1121
* 1127 1123
+ 1154 1155
+ 1153 1156
+ 1157 1138
+ 1158 5
= 1150 1159
imp 1160 86
imp 1141 1161
imp 1162 86
* 99 1121
* 17 1123
+ 1164 1165
* 1 1127
* 5 1126
+ 1167 1168
+ 1166 1169
+ 1170 275
* 17 1121
* 99 1123
+ 1172 1173
* 5 1127
* 1 1126
+ 1175 1176
+ 1174 1177
+ 1178 420
= 1171 1179
* 99 1127
* 17 1126
+ 1181 1182
* 5 1121
* 1 1123
+ 1184 1185
+ 1183 1186
+ 1187 1169
+ 1188 267
* 17 1127
* 99 1126
+ 1190 1191
* 1 1121
* 5 1123
+ 1193 1194
+ 1192 1195
+ 1196 1177
+ 1197 281
= 1189 1198
imp 1199 86
imp 1180 1200
imp 1201 86
imp 1202 86
imp 1163 1203
imp 1204 86
imp 1205 86
all 1206
imp 1207 86
imp 1208 86
all 1209
imp 1210 86
imp 1211 86
all 1212
imp 1213 86
imp 1214 86
all 1215
imp 1216 86
+ 442 17
+ 446 99
= 1218 1219
+ 443 1
+ 447 5
= 1221 1222
imp 1223 86
imp 1220 1224
imp 1225 86
+ 1027 1127
+ 1121 1080
+ 1227 1228
+ 1229 279
+ 1026 1126
+ 1123 1071
+ 1231 1232
+ 1233 0
+ 1234 284
= 1230 1235
imp 1236 86
all 1237
imp 1238 86
imp 1239 86
all 1240
imp 1241 86
imp 974 1242
imp 1226 1243
imp 1217 1244
imp 1120 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
all 1253
all 1254
all 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
imp 1266 86
imp 813 1267
imp 1268 86
imp 1269 86
imp 469 1270
imp 1271 86
hyp
mp 315 1273 1273
mp 469 1273 1273
mp 813 1273 1273
mp 1266 1276 1273
intro 1277
mp 1269 1275 1278
intro 1279
mp 1272 1274 1280
intro 1281
intro 1282
+ 1027 1121
+ 1284 279
+ 1026 1123
+ 1286 0
+ 1287 284
= 1285 1288
imp 1289 86
all 1290
imp 1291 86
imp 1292 86
all 1293
imp 1294 86
imp 1295 86
+ 1286 51
+ 1297 284
= 1285 1298
imp 1299 86
all 1300
imp 1301 86
imp 1302 86
all 1303
imp 1304 86
imp 1305 86
+ 1286 277
+ 1307 284
= 1285 1308
imp 1309 86
all 1310
imp 1311 86
imp 1312 86
all 1313
imp 1314 86
imp 1306 1315
imp 1296 1316
+ 1127 1080
+ 1318 279
+ 1126 1071
+ 1320 0
+ 1321 284
= 1319 1322
imp 1323 86
all 1324
imp 1325 86
imp 1326 86
all 1327
imp 1328 86
imp 1329 86
+ 1320 51
+ 1331 284
= 1319 1332
imp 1333 86
all 1334
imp 1335 86
imp 1336 86
all 1337
imp 1338 86
imp 1339 86
+ 1320 277
+ 1341 284
= 1319 1342
imp 1343 86
all 1344
imp 1345 86
imp 1346 86
all 1347
imp 1348 86
imp 1340 1349
imp 1330 1350
+ 1100 420
+ 1352 279
+ 698 275
+ 1354 277
+ 1355 284
= 1353 1356
imp 1357 86
all 1358
imp 1359 86
imp 1360 86
all 1361
imp 1362 86
+ 282 279
+ 267 215
+ 1365 277
+ 1366 284
= 1364 1367
imp 1368 86
all 1369
imp 1370 86
imp 1371 86
all 1372
imp 1373 86
+ 1100 281
+ 1375 442
+ 1376 279
+ 698 267
+ 1378 446
+ 277 277
+ 1379 1380
+ 1381 284
= 1377 1382
imp 1383 86
all 1384
imp 1385 86
imp 1386 86
all 1387
imp 1388 86
+ 197 1380
+ 1390 284
= 975 1391
imp 1392 86
all 1393
imp 1394 86
imp 1395 86
all 1396
imp 1397 86
+ 1380 279
= 1399 878
imp 1400 86
all 1401
imp 1402 86
imp 1403 86
all 1404
imp 1405 86
+ 1233 1380
+ 1407 284
= 1230 1408
imp 1409 86
all 1410
imp 1411 86
imp 1412 86
all 1413
imp 1414 86
+ 1023 1123
+ 1416 1231
+ 1417 279
+ 1229 1380
+ 1419 284
= 1418 1420
imp 1421 86
all 1422
imp 1423 86
imp 1424 86
all 1425
imp 1426 86
= 1399 1007
imp 1428 86
all 1429
imp 1430 86
imp 1431 86
all 1432
imp 1433 86
+ 1229 17
+ 1435 284
= 1418 1436
imp 1437 86
all 1438
imp 1439 86
imp 1440 86
all 1441
imp 1442 86
imp 1434 1443
imp 1427 1444
+ 1021 1121
+ 1446 1227
+ 1447 279
+ 1417 99
+ 1449 284
= 1448 1450
imp 1451 86
all 1452
imp 1453 86
imp 1454 86
all 1455
imp 1456 86
+ 1417 17
+ 1458 284
= 1448 1459
imp 1460 86
all 1461
imp 1462 86
imp 1463 86
all 1464
imp 1465 86
imp 1014 1466
imp 1457 1467
all 1468
v n24
+ 1470 1026
+ 1471 1416
+ 1472 279
= 1473 991
imp 1474 86
all 1475
imp 1476 86
imp 1477 86
all 1478
imp 1479 86
= 1473 999
imp 1481 86
all 1482
imp 1483 86
imp 1484 86
all 1485
imp 1486 86
imp 1014 1487
imp 1480 1488
all 1489
all 1490
+ 1126 698
+ 1232 1492
imp 1014 1006
imp 998 1494
all 1495
all 1496
all 1497
+ 1127 1100
+ 1228 1499
spec 491 278 1273
spec 1498 1500 1501
spec 1491 1493 1502
spec 1469 1380 1503
spec 1445 0 1504
+ 1023 1026
+ 1506 279
+ 1284 277
+ 1508 284
= 1507 1509
imp 1510 86
all 1511
imp 1512 86
imp 1513 86
all 1514
imp 1515 86
+ 1123 1126
+ 1517 279
+ 1318 17
+ 1519 284
= 1518 1520
imp 1521 86
all 1522
imp 1523 86
imp 1524 86
all 1525
imp 1526 86
+ 277 17
+ 1229 1528
+ 1529 284
= 1418 1530
imp 1531 86
all 1532
imp 1533 86
imp 1534 86
all 1535
imp 1536 86
imp 1527 1537
imp 1516 1538
+ 1021 1027
+ 1540 279
+ 1506 99
+ 1542 284
= 1541 1543
imp 1544 86
all 1545
imp 1546 86
imp 1547 86
all 1548
imp 1549 86
+ 1121 1127
+ 1551 279
+ 1517 17
+ 1553 284
= 1552 1554
imp 1555 86
all 1556
imp 1557 86
imp 1558 86
all 1559
imp 1560 86
+ 1417 199
+ 1562 284
= 1448 1563
imp 1564 86
all 1565
imp 1566 86
imp 1567 86
all 1568
imp 1569 86
imp 1561 1570
imp 1550 1571
all 1572
+ 1470 1023
+ 1574 279
+ 1540 99
+ 1576 284
= 1575 1577
imp 1578 86
all 1579
imp 1580 86
imp 1581 86
all 1582
imp 1583 86
+ 1286 279
+ 1121 168
+ 1586 17
+ 1587 284
= 1585 1588
imp 1589 86
all 1590
imp 1591 86
imp 1592 86
all 1593
imp 1594 86
+ 1027 168
+ 1446 1596
+ 1597 199
+ 1598 284
= 1473 1599
imp 1600 86
all 1601
imp 1602 86
imp 1603 86
all 1604
imp 1605 86
imp 1595 1606
imp 1584 1607
all 1608
all 1609
v n25
+ 1611 1021
+ 1612 279
+ 1574 99
+ 1614 284
= 1613 1615
imp 1616 86
all 1617
imp 1618 86
imp 1619 86
all 1620
imp 1621 86
+ 1027 170
+ 1623 279
+ 1026 168
+ 1625 17
+ 1626 284
= 1624 1627
imp 1628 86
all 1629
imp 1630 86
imp 1631 86
all 1632
imp 1633 86
+ 1611 1027
+ 1021 170
+ 1635 1636
+ 1637 279
+ 1023 168
+ 1471 1639
+ 1640 199
+ 1641 284
= 1638 1642
imp 1643 86
all 1644
imp 1645 86
imp 1646 86
all 1647
imp 1648 86
imp 1634 1649
imp 1622 1650
all 1651
all 1652
all 1653
v n26
+ 1655 1470
+ 1656 279
+ 1612 99
+ 1658 284
= 1657 1659
imp 1660 86
all 1661
imp 1662 86
imp 1663 86
all 1664
imp 1665 86
+ 1023 170
+ 1667 279
= 1668 434
imp 1669 86
all 1670
imp 1671 86
imp 1672 86
all 1673
imp 1674 86
+ 1655 1023
+ 1470 170
+ 1676 1677
+ 1678 279
+ 1611 215
+ 1021 168
+ 1680 1681
+ 1682 199
+ 1683 284
= 1679 1684
imp 1685 86
all 1686
imp 1687 86
imp 1688 86
all 1689
imp 1690 86
imp 1675 1691
imp 1666 1692
all 1693
all 1694
all 1695
all 1696
v n27
+ 1698 1611
+ 1699 279
+ 1656 99
+ 1701 284
= 1700 1702
imp 1703 86
all 1704
imp 1705 86
imp 1706 86
all 1707
imp 1708 86
+ 1698 216
+ 1611 170
+ 1710 1711
+ 1712 279
+ 1655 215
+ 1470 168
+ 1714 1715
+ 1716 199
+ 1717 284
= 1713 1718
imp 1719 86
all 1720
imp 1721 86
imp 1722 86
all 1723
imp 1724 86
imp 441 1725
imp 1709 1726
all 1727
all 1728
all 1729
all 1730
all 1731
v n28
+ 1733 1655
+ 1734 279
+ 1698 267
+ 1736 99
+ 1737 284
= 1735 1738
imp 1739 86
all 1740
imp 1741 86
imp 1742 86
all 1743
imp 1744 86
+ 1733 216
+ 1655 170
+ 1746 1747
+ 1748 279
+ 1698 215
+ 1750 447
+ 1751 199
+ 1752 284
= 1749 1753
imp 1754 86
all 1755
imp 1756 86
imp 1757 86
all 1758
imp 1759 86
imp 441 1760
imp 1745 1761
all 1762
all 1763
all 1764
all 1765
all 1766
all 1767
v n29
+ 1769 281
+ 1770 279
+ 1733 267
+ 1772 99
+ 1773 284
= 1771 1774
imp 1775 86
all 1776
imp 1777 86
imp 1778 86
all 1779
imp 1780 86
+ 1769 216
+ 1782 443
+ 1783 279
+ 1733 215
+ 1785 447
+ 1786 199
+ 1787 284
= 1784 1788
imp 1789 86
all 1790
imp 1791 86
imp 1792 86
all 1793
imp 1794 86
imp 441 1795
imp 1781 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
v n30
+ 1805 281
+ 1806 279
= 1807 424
imp 1808 86
all 1809
imp 1810 86
imp 1811 86
all 1812
imp 1813 86
+ 1805 216
+ 1815 443
+ 1816 279
= 1817 450
imp 1818 86
all 1819
imp 1820 86
imp 1821 86
all 1822
imp 1823 86
imp 441 1824
imp 1814 1825
all 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
spec 468 1121 1273
spec 1834 1123 1835
spec 1804 1127 1836
spec 1768 1126 1837
spec 1732 1080 1838
spec 1697 1071 1839
spec 1654 1100 1840
spec 1610 698 1841
spec 1573 277 1842
spec 1539 277 1843
mp 1315 1844 1273
mp 1349 1845 1273
mp 1415 1505 1846
+ 295 1380
+ 1848 284
= 294 1849
imp 1850 86
all 1851
imp 1852 86
imp 1853 86
all 1854
imp 1855 86
imp 304 1434
imp 1856 1857
+ 293 99
+ 1859 284
= 432 1860
imp 1861 86
all 1862
imp 1863 86
imp 1864 86
all 1865
imp 1866 86
imp 441 1014
imp 1867 1868
all 1869
+ 1365 279
= 1871 991
imp 1872 86
all 1873
imp 1874 86
imp 1875 86
all 1876
imp 1877 86
= 1871 999
imp 1879 86
all 1880
imp 1881 86
imp 1882 86
all 1883
imp 1884 86
imp 1885 1014
imp 1878 1886
all 1887
all 1888
spec 1019 114 1273
spec 1889 25 1890
spec 1870 1380 1891
spec 1858 0 1892
mp 1398 1893 1273
mp 984 1894 1273
mp 1406 1847 1895
intro 1896
+ 944 216
+ 950 267
= 1898 1899
+ 957 215
= 955 1901
imp 1902 86
imp 1900 1903
imp 1904 86
imp 1905 86
all 1906
imp 1907 86
imp 1908 86
all 1909
imp 1910 86
imp 1911 86
all 1912
imp 1913 86
imp 1914 86
all 1915
imp 1916 86
+ 219 0
+ 1918 284
= 294 1919
imp 1920 86
all 1921
imp 1922 86
imp 1923 86
all 1924
imp 1925 86
imp 1917 1926
+ 944 267
+ 950 281
= 1928 1929
imp 1930 960
imp 1931 86
imp 1932 86
all 1933
imp 1934 86
imp 1935 86
all 1936
imp 1937 86
imp 1938 86
all 1939
imp 1940 86
imp 1941 86
all 1942
imp 1943 86
+ 250 279
+ 253 0
+ 1946 284
= 1945 1947
imp 1948 86
all 1949
imp 1950 86
imp 1951 86
all 1952
imp 1953 86
imp 1944 1954
all 1955
+ 950 275
= 945 1957
imp 1958 960
imp 1959 86
imp 1960 86
all 1961
imp 1962 86
imp 1963 86
all 1964
imp 1965 86
imp 1966 86
all 1967
imp 1968 86
imp 1969 86
all 1970
imp 1971 86
+ 268 279
= 1973 977
imp 1974 86
all 1975
imp 1976 86
imp 1977 86
all 1978
imp 1979 86
imp 1972 1980
all 1981
all 1982
spec 988 99 1273
spec 1983 17 1984
spec 1956 5 1985
spec 1927 1 1986
mp 974 1987 1273
mp 984 1897 1988
intro 1989
+ 1378 99
+ 442 168
= 1991 1992
+ 446 5
+ 443 17
= 1994 1995
imp 1996 86
imp 1993 1997
imp 1998 86
+ 1071 275
+ 2000 1378
+ 2001 279
+ 1376 17
+ 2003 284
= 2002 2004
imp 2005 86
all 2006
imp 2007 86
imp 2008 86
all 2009
imp 2010 86
imp 2011 304
imp 1999 2012
+ 1375 168
+ 1378 170
= 2014 2015
+ 442 5
= 2017 1219
imp 2018 86
imp 2016 2019
imp 2020 86
+ 1080 420
+ 2022 1375
+ 2023 279
+ 2001 17
+ 2025 284
= 2024 2026
imp 2027 86
all 2028
imp 2029 86
imp 2030 86
all 2031
imp 2032 86
+ 381 17
+ 2034 284
= 432 2035
imp 2036 86
all 2037
imp 2038 86
imp 2039 86
all 2040
imp 2041 86
imp 2033 2042
imp 2021 2043
all 2044
+ 2000 170
+ 1375 215
= 2046 2047
+ 1378 5
= 2049 1218
imp 2050 86
imp 2048 2051
imp 2052 86
+ 1492 2000
+ 2054 279
+ 2023 17
+ 2056 284
= 2055 2057
imp 2058 86
all 2059
imp 2060 86
imp 2061 86
all 2062
imp 2063 86
+ 447 279
+ 250 17
+ 2066 284
= 2065 2067
imp 2068 86
all 2069
imp 2070 86
imp 2071 86
all 2072
imp 2073 86
imp 2064 2074
imp 2053 2075
all 2076
all 2077
+ 2022 99
+ 2000 216
= 2079 2080
+ 1375 5
+ 1378 17
= 2082 2083
imp 2084 86
imp 2081 2085
imp 2086 86
+ 1499 2022
+ 2088 279
+ 2054 17
+ 2090 284
= 2089 2091
imp 2092 86
all 2093
imp 2094 86
imp 2095 86
all 2096
imp 2097 86
+ 281 168
+ 2099 279
= 2100 297
imp 2101 86
all 2102
imp 2103 86
imp 2104 86
all 2105
imp 2106 86
imp 2098 2107
imp 2087 2108
all 2109
all 2110
all 2111
+ 1492 99
+ 2022 168
= 2113 2114
+ 2000 5
+ 1375 17
= 2116 2117
imp 2118 86
imp 2115 2119
imp 2120 86
+ 1493 279
+ 2088 17
+ 2123 284
= 2122 2124
imp 2125 86
all 2126
imp 2127 86
imp 2128 86
all 2129
imp 2130 86
imp 2131 304
imp 2121 2132
all 2133
all 2134
all 2135
all 2136
+ 1499 99
+ 1492 168
= 2138 2139
+ 2022 5
= 2141 219
imp 2142 86
imp 2140 2143
imp 2144 86
+ 1500 279
+ 1232 216
+ 2147 17
+ 2148 284
= 2146 2149
imp 2150 86
all 2151
imp 2152 86
imp 2153 86
all 2154
imp 2155 86
imp 2156 304
imp 2145 2157
all 2158
all 2159
all 2160
all 2161
all 2162
+ 1232 99
+ 1499 168
= 2164 2165
imp 2166 272
imp 2167 86
+ 1231 267
+ 2169 279
+ 1228 216
+ 2171 17
+ 2172 284
= 2170 2173
imp 2174 86
all 2175
imp 2176 86
imp 2177 86
all 2178
imp 2179 86
imp 2180 304
imp 2168 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
+ 1228 99
= 2189 246
imp 2190 272
imp 2191 86
+ 1227 267
+ 2193 279
= 2194 285
imp 2195 86
all 2196
imp 2197 86
imp 2198 86
all 2199
imp 2200 86
imp 2201 304
imp 2192 2202
all 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
spec 314 442 1273
spec 2210 446 2211
spec 2188 443 2212
spec 2163 447 2213
spec 2137 99 2214
spec 2112 17 2215
spec 2078 5 2216
spec 2045 1 2217
spec 2013 1380 2218
mp 1226 2219 1273
mp 1389 2220 1273
mp 1398 1990 2221
intro 2222
+ 1071 698
+ 2224 279
+ 1352 277
+ 2226 284
= 2225 2227
imp 2228 86
all 2229
imp 2230 86
imp 2231 86
all 2232
imp 2233 86
+ 1376 1528
+ 2235 284
= 2002 2236
imp 2237 86
all 2238
imp 2239 86
imp 2240 86
all 2241
imp 2242 86
imp 292 2243
imp 2234 2244
+ 1080 1100
+ 2246 279
+ 2224 99
+ 2248 284
= 2247 2249
imp 2250 86
all 2251
imp 2252 86
imp 2253 86
all 2254
imp 2255 86
+ 276 17
+ 2257 284
= 422 2258
imp 2259 86
all 2260
imp 2261 86
imp 2262 86
all 2263
imp 2264 86
+ 2001 199
+ 2266 284
= 2024 2267
imp 2268 86
all 2269
imp 2270 86
imp 2271 86
all 2272
imp 2273 86
imp 2265 2274
imp 2256 2275
all 2276
+ 1320 279
+ 2246 99
+ 2279 284
= 2278 2280
imp 2281 86
all 2282
imp 2283 86
imp 2284 86
all 2285
imp 2286 86
+ 1354 279
+ 420 168
+ 2289 17
+ 2290 284
= 2288 2291
imp 2292 86
all 2293
imp 2294 86
imp 2295 86
all 2296
imp 2297 86
+ 1100 168
+ 2022 2299
+ 2300 199
+ 2301 284
= 2055 2302
imp 2303 86
all 2304
imp 2305 86
imp 2306 86
all 2307
imp 2308 86
imp 2298 2309
imp 2287 2310
all 2311
all 2312
+ 1320 99
+ 2314 284
= 1319 2315
imp 2316 86
all 2317
imp 2318 86
imp 2319 86
all 2320
imp 2321 86
+ 1100 170
+ 2323 279
+ 698 168
+ 2325 17
+ 2326 284
= 2324 2327
imp 2328 86
all 2329
imp 2330 86
imp 2331 86
all 2332
imp 2333 86
+ 1080 170
+ 1499 2335
+ 2336 279
+ 1071 168
+ 1492 2338
+ 2339 199
+ 2340 284
= 2337 2341
imp 2342 86
all 2343
imp 2344 86
imp 2345 86
all 2346
imp 2347 86
imp 2334 2348
imp 2322 2349
all 2350
all 2351
all 2352
+ 1318 99
+ 2354 284
= 1518 2355
imp 2356 86
all 2357
imp 2358 86
imp 2359 86
all 2360
imp 2361 86
+ 1071 170
+ 2363 279
= 2364 434
imp 2365 86
all 2366
imp 2367 86
imp 2368 86
all 2369
imp 2370 86
+ 1126 170
+ 1232 2372
+ 2373 279
+ 1127 215
+ 1080 168
+ 2375 2376
+ 2377 199
+ 2378 284
= 2374 2379
imp 2380 86
all 2381
imp 2382 86
imp 2383 86
all 2384
imp 2385 86
imp 2371 2386
imp 2362 2387
all 2388
all 2389
all 2390
all 2391
+ 1517 99
+ 2393 284
= 1552 2394
imp 2395 86
all 2396
imp 2397 86
imp 2398 86
all 2399
imp 2400 86
+ 1121 216
+ 1127 170
+ 2402 2403
+ 2404 279
+ 1123 215
+ 1126 168
+ 2406 2407
+ 2408 199
+ 2409 284
= 2405 2410
imp 2411 86
all 2412
imp 2413 86
imp 2414 86
all 2415
imp 2416 86
imp 441 2417
imp 2401 2418
all 2419
all 2420
all 2421
all 2422
all 2423
+ 1121 267
+ 2425 99
+ 2426 284
= 1585 2427
imp 2428 86
all 2429
imp 2430 86
imp 2431 86
all 2432
imp 2433 86
+ 1026 216
+ 1123 170
+ 2435 2436
+ 2437 279
+ 1121 215
+ 2439 447
+ 2440 199
+ 2441 284
= 2438 2442
imp 2443 86
all 2444
imp 2445 86
imp 2446 86
all 2447
imp 2448 86
imp 441 2449
imp 2434 2450
all 2451
all 2452
all 2453
all 2454
all 2455
all 2456
+ 1027 281
+ 2458 279
+ 1026 267
+ 2460 99
+ 2461 284
= 2459 2462
imp 2463 86
all 2464
imp 2465 86
imp 2466 86
all 2467
imp 2468 86
+ 1027 216
+ 2470 443
+ 2471 279
+ 1026 215
+ 2473 447
+ 2474 199
+ 2475 284
= 2472 2476
imp 2477 86
all 2478
imp 2479 86
imp 2480 86
all 2481
imp 2482 86
imp 441 2483
imp 2469 2484
all 2485
all 2486
all 2487
all 2488
all 2489
all 2490
all 2491
+ 1023 281
+ 2493 279
= 2494 424
imp 2495 86
all 2496
imp 2497 86
imp 2498 86
all 2499
imp 2500 86
+ 1023 216
+ 2502 443
+ 2503 279
= 2504 450
imp 2505 86
all 2506
imp 2507 86
imp 2508 86
all 2509
imp 2510 86
imp 441 2511
imp 2501 2512
all 2513
all 2514
all 2515
all 2516
all 2517
all 2518
all 2519
all 2520
spec 468 420 1273
spec 2521 275 2522
spec 2492 281 2523
spec 2457 267 2524
spec 2424 216 2525
spec 2392 215 2526
spec 2353 170 2527
spec 2313 168 2528
spec 2277 277 2529
spec 2245 277 2530
mp 1363 2531 1273
mp 1374 2532 1273
mp 1389 2223 2533
intro 2534
* 277 277
* 2536 277
+ 2537 279
= 2538 896
imp 2539 86
all 2540
imp 2541 86
imp 2542 86
all 2543
imp 2544 86
+ 1365 2537
+ 2546 284
= 1364 2547
imp 2548 86
all 2549
imp 2550 86
imp 2551 86
all 2552
imp 2553 86
+ 282 2537
+ 2555 284
= 280 2556
imp 2557 86
all 2558
imp 2559 86
imp 2560 86
all 2561
imp 2562 86
= 2538 1007
imp 2564 86
all 2565
imp 2566 86
imp 2567 86
all 2568
imp 2569 86
imp 2570 292
imp 2563 2571
imp 1014 2265
imp 431 2573
all 2574
= 2288 991
imp 2576 86
all 2577
imp 2578 86
imp 2579 86
all 2580
imp 2581 86
= 2288 999
imp 2583 86
all 2584
imp 2585 86
imp 2586 86
all 2587
imp 2588 86
imp 1014 2589
imp 2582 2590
all 2591
all 2592
spec 1498 400 1501
spec 2593 293 2594
spec 2575 2537 2595
spec 2572 277 2596
+ 1037 1122
+ 1155 1151
+ 2598 2599
+ 2600 17
* 1121 1026
* 1026 1121
+ 2602 2603
+ 1124 1136
+ 2604 2605
+ 2606 99
= 2601 2607
* 1026 1123
+ 2609 1142
* 1123 1026
+ 2611 1145
+ 2610 2612
+ 2613 2599
+ 2614 1
* 1026 1127
+ 1134 2616
* 1127 1026
+ 2618 1133
+ 2617 2619
+ 2620 2605
+ 2621 5
= 2615 2622
imp 2623 86
imp 2608 2624
imp 2625 86
+ 1093 1172
+ 1185 1175
+ 2627 2628
+ 2629 420
+ 1084 1164
+ 1194 1167
+ 2631 2632
+ 2633 698
= 2630 2634
+ 1173 1190
+ 1068 1193
+ 2636 2637
+ 2638 2628
+ 2639 281
+ 1165 1181
+ 1077 1184
+ 2641 2642
+ 2643 2632
+ 2644 275
= 2640 2645
imp 2646 86
imp 2635 2647
imp 2648 86
imp 2649 86
imp 2626 2650
imp 2651 86
imp 2652 86
all 2653
imp 2654 86
imp 2655 86
all 2656
imp 2657 86
imp 2658 86
all 2659
imp 2660 86
imp 2661 86
all 2662
imp 2663 86
+ 282 793
+ 2665 284
= 280 2666
imp 2667 86
all 2668
imp 2669 86
imp 2670 86
all 2671
imp 2672 86
imp 1527 2673
imp 2664 2674
+ 1038 1135
+ 2676 17
+ 1030 1125
+ 2678 99
= 2677 2679
* 1027 1121
+ 2681 2609
* 1121 1027
+ 2683 2611
+ 2682 2684
+ 2685 1135
+ 2686 1
* 1027 1123
+ 2603 2688
* 1123 1027
+ 2690 2602
+ 2689 2691
+ 2692 1125
+ 2693 5
= 2687 2694
imp 2695 86
imp 2680 2696
imp 2697 86
+ 1085 1195
+ 2699 698
+ 1094 1186
+ 2701 1100
= 2700 2702
+ 1166 1078
+ 2704 1195
+ 2705 170
+ 1174 1069
+ 2707 1186
+ 2708 420
= 2706 2709
imp 2710 86
imp 2703 2711
imp 2712 86
imp 2713 86
imp 2698 2714
imp 2715 86
imp 2716 86
all 2717
imp 2718 86
imp 2719 86
all 2720
imp 2721 86
imp 2722 86
all 2723
imp 2724 86
imp 2725 86
all 2726
imp 2727 86
+ 275 99
+ 2729 793
+ 2730 284
= 422 2731
imp 2732 86
all 2733
imp 2734 86
imp 2735 86
all 2736
imp 2737 86
imp 1561 2738
imp 2728 2739
all 2740
+ 1024 1036
+ 2742 2604
+ 2743 17
+ 1055 1051
+ 2745 2598
+ 2746 99
= 2744 2747
+ 1043 2681
+ 1046 2683
+ 2749 2750
+ 2751 2604
+ 2752 1
* 1023 1121
+ 1029 2754
* 1121 1023
+ 2756 1028
+ 2755 2757
+ 2758 2598
+ 2759 5
= 2753 2760
imp 2761 86
imp 2748 2762
imp 2763 86
+ 1074 1092
+ 2765 2642
+ 2766 1100
+ 1065 1083
+ 2768 2637
+ 2769 1071
= 2767 2770
+ 1096 1067
+ 2627 2772
+ 2773 2642
+ 2774 170
+ 1087 1076
+ 2631 2776
+ 2777 2637
+ 2778 215
= 2775 2779
imp 2780 86
imp 2771 2781
imp 2782 86
imp 2783 86
imp 2764 2784
imp 2785 86
imp 2786 86
all 2787
imp 2788 86
imp 2789 86
all 2790
imp 2791 86
imp 2792 86
all 2793
imp 2794 86
imp 2795 86
all 2796
imp 2797 86
+ 1551 17
+ 2799 284
= 1585 2800
imp 2801 86
all 2802
imp 2803 86
imp 2804 86
all 2805
imp 2806 86
+ 2325 279
+ 420 99
+ 2809 793
+ 2810 284
= 2808 2811
imp 2812 86
all 2813
imp 2814 86
imp 2815 86
all 2816
imp 2817 86
imp 2807 2818
imp 2798 2819
all 2820
all 2821
+ 1070 216
= 2823 1081
+ 1090 170
+ 1099 215
= 2825 2826
imp 2827 86
imp 2824 2828
imp 2829 86
imp 2830 86
imp 1063 2831
imp 2832 86
imp 2833 86
all 2834
imp 2835 86
imp 2836 86
all 2837
imp 2838 86
imp 2839 86
all 2840
imp 2841 86
imp 2842 86
all 2843
imp 2844 86
+ 1286 17
+ 2846 284
= 1285 2847
imp 2848 86
all 2849
imp 2850 86
imp 2851 86
all 2852
imp 2853 86
+ 2299 279
= 2855 795
imp 2856 86
all 2857
imp 2858 86
imp 2859 86
all 2860
imp 2861 86
imp 2854 2862
imp 2845 2863
all 2864
all 2865
all 2866
* 1470 1470
+ 2868 1022
+ 2869 2745
+ 2870 17
* 1021 1470
* 1470 1021
+ 2872 2873
+ 2874 2742
+ 2875 99
= 2871 2876
* 1470 1023
+ 2878 1042
* 1023 1470
+ 2880 1045
+ 2879 2881
+ 2882 2745
+ 2883 1
* 1470 1027
+ 1034 2885
* 1027 1470
+ 2887 1033
+ 2886 2888
+ 2889 2742
+ 2890 5
= 2884 2891
imp 2892 86
imp 2877 2893
imp 2894 86
* 99 1470
+ 2896 1073
+ 2897 2776
+ 2898 216
* 17 1470
+ 2900 1064
+ 2901 2772
+ 2902 267
= 2899 2903
* 5 1470
+ 2905 1095
+ 2765 2906
+ 2907 2776
+ 2908 170
* 1 1470
+ 2910 1086
+ 2768 2911
+ 2912 2772
+ 2913 215
= 2909 2914
imp 2915 86
imp 2904 2916
imp 2917 86
imp 2918 86
imp 2895 2919
imp 2920 86
imp 2921 86
all 2922
imp 2923 86
imp 2924 86
all 2925
imp 2926 86
imp 2927 86
all 2928
imp 2929 86
imp 2930 86
all 2931
imp 2932 86
+ 1284 17
+ 2934 284
= 1507 2935
imp 2936 86
all 2937
imp 2938 86
imp 2939 86
all 2940
imp 2941 86
imp 2942 802
imp 2933 2943
all 2944
all 2945
all 2946
all 2947
* 1611 1611
+ 2949 2868
* 281 1021
* 1021 281
+ 2951 2952
+ 2950 2953
+ 2954 17
* 1470 1611
* 1611 1470
+ 2956 2957
+ 1022 711
+ 2958 2959
+ 2960 99
= 2955 2961
* 1611 1021
* 1470 281
+ 2963 2964
* 1021 1611
* 281 1470
+ 2966 2967
+ 2965 2968
+ 2969 2953
+ 2970 1
* 1611 281
+ 2873 2972
* 281 1611
+ 2974 2872
+ 2973 2975
+ 2976 2959
+ 2977 5
= 2971 2978
imp 2979 86
imp 2962 2980
imp 2981 86
* 99 1611
+ 2983 2900
+ 1095 742
+ 2984 2985
+ 2986 216
* 17 1611
+ 2988 2896
+ 1086 750
+ 2989 2990
+ 2991 267
= 2987 2992
+ 1064 756
* 5 1611
+ 2995 2910
+ 2994 2996
+ 2997 2985
+ 2998 170
+ 1073 765
* 1 1611
+ 3001 2905
+ 3000 3002
+ 3003 2990
+ 3004 215
= 2999 3005
imp 3006 86
imp 2993 3007
imp 3008 86
imp 3009 86
imp 2982 3010
imp 3011 86
imp 3012 86
all 3013
imp 3014 86
imp 3015 86
all 3016
imp 3017 86
imp 3018 86
all 3019
imp 3020 86
imp 3021 86
all 3022
imp 3023 86
+ 2502 17
+ 3025 284
= 1541 3026
imp 3027 86
all 3028
imp 3029 86
imp 3030 86
all 3031
imp 3032 86
imp 3033 802
imp 3024 3034
all 3035
all 3036
all 3037
all 3038
all 3039
* 1655 1655
+ 3041 2949
+ 3042 704
+ 3043 17
* 1611 1655
* 1655 1611
+ 3045 3046
+ 3047 712
+ 3048 99
= 3044 3049
* 1655 275
+ 3051 2972
* 275 1655
+ 3053 2974
+ 3052 3054
+ 3055 704
+ 3056 1
* 1611 275
* 1655 281
+ 3058 3059
* 281 1655
* 275 1611
+ 3061 3062
+ 3060 3063
+ 3064 712
+ 3065 5
= 3057 3066
imp 3067 86
imp 3050 3068
imp 3069 86
* 99 1655
+ 3071 2988
+ 3072 743
+ 3073 216
* 17 1655
+ 3075 2983
+ 3076 751
+ 3077 267
= 3074 3078
* 5 1655
+ 3080 3001
+ 757 3081
+ 3082 743
+ 3083 170
* 1 1655
+ 3085 2995
+ 766 3086
+ 3087 751
+ 3088 215
= 3084 3089
imp 3090 86
imp 3079 3091
imp 3092 86
imp 3093 86
imp 3070 3094
imp 3095 86
imp 3096 86
all 3097
imp 3098 86
imp 3099 86
all 3100
imp 3101 86
imp 3102 86
all 3103
imp 3104 86
imp 3105 86
all 3106
imp 3107 86
+ 1470 267
+ 3109 279
+ 1021 216
+ 3111 17
+ 3112 284
= 3110 3113
imp 3114 86
all 3115
imp 3116 86
imp 3117 86
all 3118
imp 3119 86
imp 3120 802
imp 3108 3121
all 3122
all 3123
all 3124
all 3125
all 3126
all 3127
* 1698 1698
+ 3129 700
+ 3130 704
+ 3131 17
* 420 1698
* 1698 420
+ 3133 3134
+ 3135 712
+ 3136 99
= 3132 3137
* 1698 275
+ 3139 717
* 275 1698
+ 3141 720
+ 3140 3142
+ 3143 704
+ 3144 1
* 1698 281
+ 725 3146
* 281 1698
+ 3148 729
+ 3147 3149
+ 3150 712
+ 3151 5
= 3145 3152
imp 3153 86
imp 3138 3154
imp 3155 86
* 99 1698
+ 3157 739
+ 3158 743
+ 3159 216
* 17 1698
+ 3161 747
+ 3162 751
+ 3163 267
= 3160 3164
* 5 1698
+ 3166 759
+ 757 3167
+ 3168 743
+ 3169 170
* 1 1698
+ 3171 768
+ 766 3172
+ 3173 751
+ 3174 215
= 3170 3175
imp 3176 86
imp 3165 3177
imp 3178 86
imp 3179 86
imp 3156 3180
imp 3181 86
imp 3182 86
all 3183
imp 3184 86
imp 3185 86
all 3186
imp 3187 86
imp 3188 86
all 3189
imp 3190 86
imp 3191 86
all 3192
imp 3193 86
+ 1611 267
+ 3195 279
= 3196 285
imp 3197 86
all 3198
imp 3199 86
imp 3200 86
all 3201
imp 3202 86
imp 3203 802
imp 3194 3204
all 3205
all 3206
all 3207
all 3208
all 3209
all 3210
all 3211
spec 812 1080 1273
spec 3212 1071 3213
spec 3128 1100 3214
spec 3040 698 3215
spec 2948 216 3216
spec 2867 215 3217
spec 2822 170 3218
spec 2741 168 3219
spec 2675 277 3220
mp 1217 3221 1273
mp 1349 3222 1273
mp 2554 2597 3223
refl 277
law 3225
s 278
s 3227
s 3228
s 3229
s 3230
= 3231 1
+ 51 51
+ 51 3233
+ 51 3234
+ 51 3235
+ 51 3236
+ 51 3237
+ 51 3238
= 1 2537
= 2537 1
* 3235 3233
= 3242 1
+ 3233 3237
+ 3233 1
+ 51 814
= 3245 3246
+ 51 5
+ 3248 1
+ 51 8
= 3249 3250
all 3251
spec 23 51 1273
spec 3252 51 3253
spec 3247 3237 3254
* 51 3233
* 3234 3233
+ 3256 3257
= 3258 1
+ 3233 3257
= 3260 3245
= 3257 1
+ 3233 3235
spec 3247 3235 3254
* 3233 3233
+ 3256 3265
= 3266 1
+ 3233 3265
= 3268 3245
= 3265 1
+ 3233 3233
spec 3247 3233 3254
+ 3256 3256
= 3273 1
+ 3233 3256
= 3275 3245
= 3256 1
* 51 51
+ 3278 3278
= 3279 1
+ 51 3278
= 3281 814
spec 53 51 1273
refl 3281
law 3284
subst 3282 3278 51 3283 3285
+ 1 3278
= 3279 3287
refl 3279
law 3289
subst 3288 3278 51 3283 3290
subst 3280 3281 3233 3286 3291
* 51 814
+ 3278 52
= 3293 3294
* 51 8
+ 948 52
= 3296 3297
all 3298
spec 71 51 1273
spec 3299 51 3300
spec 3295 51 3301
subst 3277 3279 3233 3292 3302
refl 3275
law 3304
subst 3276 3256 3233 3303 3305
+ 1 3256
= 3273 3307
refl 3273
law 3309
subst 3308 3256 3233 3303 3310
subst 3274 3275 3271 3306 3311
* 3233 1
+ 52 52
= 3313 3314
* 3248 1
+ 52 56
= 3316 3317
all 3318
spec 77 51 1273
spec 3319 51 3320
spec 3315 3233 3321
subst 3270 3273 3271 3312 3322
subst 3270 3271 3235 3272 3323
refl 3268
law 3325
subst 3269 3265 3235 3324 3326
+ 1 3265
= 3266 3328
refl 3266
law 3330
subst 3329 3256 3233 3303 3331
subst 3267 3268 3263 3327 3332
* 3234 1
+ 52 3313
= 3334 3335
spec 3319 3233 3320
spec 3336 3233 3337
subst 3262 3266 3263 3333 3338
subst 3262 3263 3237 3264 3339
refl 3260
law 3341
subst 3261 3257 3237 3340 3342
+ 1 3257
= 3258 3344
refl 3258
law 3346
subst 3345 3256 3233 3303 3347
subst 3259 3260 3244 3343 3348
* 3235 1
+ 52 3334
= 3350 3351
spec 3319 3234 3320
spec 3352 3233 3353
subst 3243 3258 3244 3349 3354
subst 3243 3244 3239 3255 3355
* 3235 277
= 3357 3350
= 1 3233
= 3233 1
+ 51 0
s 3361
= 3362 149
add0 51
law 3364
refl 3362
law 3366
subst 3363 3361 51 3365 3367
addS 51 0
law 3369
subst 3360 3362 277 3368 3370
refl 3233
law 3372
subst 3359 3233 277 3371 3373
refl 3357
law 3375
subst 3358 277 3233 3374 3376
* 1 277
= 2537 3378
= 2536 1
* 3233 277
= 3381 3313
refl 3381
law 3383
subst 3382 277 3233 3374 3384
= 2536 3378
refl 2536
law 3387
subst 3386 277 3233 3374 3388
subst 3380 3381 3265 3385 3389
subst 3380 3265 3235 3324 3390
refl 2537
law 3392
subst 3379 2536 3235 3391 3393
subst 3241 3357 3242 3377 3394
subst 3241 3242 3239 3356 3395
subst 3240 2537 3239 3396 3393
+ 3238 51
= 3398 1
+ 3237 51
+ 51 3400
= 3401 814
= 3400 1
+ 3236 51
+ 51 3404
= 3405 814
= 3404 1
+ 3235 51
+ 51 3408
= 3409 814
= 3408 1
+ 3234 51
+ 51 3412
= 3413 814
= 3412 1
+ 3233 51
+ 51 3416
= 3417 814
spec 3247 51 3254
refl 3417
law 3420
subst 3418 3416 3234 3419 3421
+ 3234 1
+ 51 3245
= 3423 3424
spec 3252 3233 3253
spec 3425 51 3426
subst 3415 3417 3235 3422 3427
refl 3413
law 3429
subst 3414 3412 3235 3428 3430
+ 3235 1
+ 51 3423
= 3432 3433
spec 3252 3234 3253
spec 3434 51 3435
subst 3411 3413 3236 3431 3436
refl 3409
law 3438
subst 3410 3408 3236 3437 3439
+ 3236 1
+ 51 3432
= 3441 3442
spec 3252 3235 3253
spec 3443 51 3444
subst 3407 3409 3237 3440 3445
refl 3405
law 3447
subst 3406 3404 3237 3446 3448
+ 3237 1
+ 51 3441
= 3450 3451
spec 3252 3236 3253
spec 3452 51 3453
subst 3403 3405 3238 3449 3454
refl 3401
law 3456
subst 3402 3400 3238 3455 3457
+ 3238 1
+ 51 3450
= 3459 3460
spec 3252 3237 3253
spec 3461 51 3462
subst 3399 3401 3239 3458 3463
s 3238
= 1 3398
+ 3238 0
s 3467
= 3468 149
add0 3238
law 3470
refl 3468
law 3472
subst 3469 3467 3238 3471 3473
addS 3238 0
law 3475
subst 3399 3468 3465 3474 3476
refl 3398
law 3478
subst 3466 3398 3465 3477 3479
= 3231 149
= 3230 1
s 3237
= 1 3400
+ 3237 0
s 3485
= 3486 149
add0 3237
law 3488
refl 3486
law 3490
subst 3487 3485 3237 3489 3491
addS 3237 0
law 3493
subst 3403 3486 3483 3492 3494
refl 3400
law 3496
subst 3484 3400 3483 3495 3497
= 3230 149
= 3229 1
s 3236
= 1 3404
+ 3236 0
s 3503
= 3504 149
add0 3236
law 3506
refl 3504
law 3508
subst 3505 3503 3236 3507 3509
addS 3236 0
law 3511
subst 3407 3504 3501 3510 3512
refl 3404
law 3514
subst 3502 3404 3501 3513 3515
= 3229 149
= 3228 1
s 3235
= 1 3408
+ 3235 0
s 3521
= 3522 149
add0 3235
law 3524
refl 3522
law 3526
subst 3523 3521 3235 3525 3527
addS 3235 0
law 3529
subst 3411 3522 3519 3528 3530
refl 3408
law 3532
subst 3520 3408 3519 3531 3533
= 3228 149
= 3227 1
s 3234
= 1 3412
+ 3234 0
s 3539
= 3540 149
add0 3234
law 3542
refl 3540
law 3544
subst 3541 3539 3234 3543 3545
addS 3234 0
law 3547
subst 3415 3540 3537 3546 3548
refl 3412
law 3550
subst 3538 3412 3537 3549 3551
= 3227 149
= 278 1
s 3233
= 1 3416
= 3416 1
+ 3233 0
s 3558
= 3559 149
add0 3233
law 3561
refl 3559
law 3563
subst 3560 3558 3233 3562 3564
addS 3233 0
law 3566
subst 3557 3559 3555 3565 3567
refl 3416
law 3569
subst 3556 3416 3555 3568 3570
= 278 149
refl 278
law 3573
subst 3572 277 3233 3374 3574
subst 3554 3555 3416 3571 3575
subst 3554 3416 3234 3419 3576
refl 3227
law 3578
subst 3553 278 3234 3577 3579
subst 3536 3537 3412 3552 3580
subst 3536 3412 3235 3428 3581
refl 3228
law 3583
subst 3535 3227 3235 3582 3584
subst 3518 3519 3408 3534 3585
subst 3518 3408 3236 3437 3586
refl 3229
law 3588
subst 3517 3228 3236 3587 3589
subst 3500 3501 3404 3516 3590
subst 3500 3404 3237 3446 3591
refl 3230
law 3593
subst 3499 3229 3237 3592 3594
subst 3482 3483 3400 3498 3595
subst 3482 3400 3238 3455 3596
refl 3231
law 3598
subst 3481 3230 3238 3597 3599
subst 3232 3465 3398 3480 3600
subst 3232 3398 3239 3464 3601
subst 3232 3239 2537 3397 3602
* 278 0
+ 3231 3604
= 3605 896
imp 3606 86
all 3607
imp 3608 86
+ 3231 279
= 3610 896
imp 3611 86
all 3612
imp 3613 86
imp 3614 86
spec 3615 0 1273
* 278 277
+ 277 3617
= 3605 3618
spec 3607 277 1273
= 3605 1
= 1 3618
= 3618 1
+ 3233 3617
= 3624 3245
= 3617 1
* 3234 277
= 3627 3334
refl 3627
law 3629
subst 3628 277 3233 3374 3630
= 3617 3378
refl 3617
law 3633
subst 3632 278 3234 3577 3634
subst 3626 3627 3257 3631 3635
subst 3626 3257 3237 3340 3636
refl 3624
law 3638
subst 3625 3617 3237 3637 3639
+ 1 3617
= 3618 3641
refl 3618
law 3643
subst 3642 277 3233 3374 3644
subst 3623 3624 3244 3640 3645
subst 3623 3244 3239 3255 3646
subst 3622 3618 3239 3647 3644
+ 3239 0
add0 3239
law 3650
+ 3239 3604
+ 3239 1
= 3652 3653
= 3604 1
* 3234 0
mul0 3234
law 3657
* 1 0
= 3604 3659
refl 3604
law 3661
subst 3660 278 3234 3577 3662
subst 3655 3656 0 3658 3663
refl 3652
law 3665
subst 3654 3604 0 3664 3666
+ 1 3604
= 3605 3668
refl 3605
law 3670
subst 3669 3231 3239 3602 3671
subst 3621 3652 3649 3667 3672
subst 3621 3649 3239 3651 3673
subst 3621 3239 3618 3648 3674
mp 3619 3620 3675
intro 3676
mp 3609 3616 3677
intro 3678
subst 903 3231 2537 3603 3679
subst 2570 277 277 3226 3680
mp 2545 3224 3681
mp 1374 2535 3682
intro 3683
+ 1354 2537
+ 3685 284
= 1353 3686
imp 3687 86
all 3688
imp 3689 86
imp 3690 86
all 3691
imp 3692 86
+ 1352 2537
+ 3694 284
= 2225 3695
imp 3696 86
all 3697
imp 3698 86
imp 3699 86
all 3700
imp 3701 86
+ 1352 17
+ 3703 284
= 2225 3704
imp 3705 86
all 3706
imp 3707 86
imp 3708 86
all 3709
imp 3710 86
imp 2570 3711
imp 3702 3712
+ 2224 17
+ 3714 284
= 2247 3715
imp 3716 86
all 3717
imp 3718 86
imp 3719 86
all 3720
imp 3721 86
imp 1014 3722
imp 2256 3723
all 3724
= 2278 991
imp 3726 86
all 3727
imp 3728 86
imp 3729 86
all 3730
imp 3731 86
= 2278 999
imp 3733 86
all 3734
imp 3735 86
imp 3736 86
all 3737
imp 3738 86
imp 1014 3739
imp 3732 3740
all 3741
all 3742
spec 1498 421 1501
spec 3743 276 3744
spec 3725 2537 3745
spec 3713 277 3746
+ 2898 1080
+ 2902 1126
= 3748 3749
+ 2908 1100
+ 2913 1071
= 3751 3752
imp 3753 86
imp 3750 3754
imp 3755 86
imp 3756 86
imp 2895 3757
imp 3758 86
imp 3759 86
all 3760
imp 3761 86
imp 3762 86
all 3763
imp 3764 86
imp 3765 86
all 3766
imp 3767 86
imp 3768 86
all 3769
imp 3770 86
+ 1352 793
+ 3772 284
= 2225 3773
imp 3774 86
all 3775
imp 3776 86
imp 3777 86
all 3778
imp 3779 86
imp 2942 3780
imp 3771 3781
+ 2950 1035
+ 3783 17
+ 2958 1025
+ 3785 99
= 3784 3786
+ 2963 2878
+ 2966 2880
+ 3788 3789
+ 3790 1035
+ 3791 1
* 1611 1023
+ 2873 3793
* 1023 1611
+ 3795 2872
+ 3794 3796
+ 3797 1025
+ 3798 5
= 3792 3799
imp 3800 86
imp 3787 3801
imp 3802 86
+ 2984 1097
+ 3804 1126
+ 2989 1088
+ 3806 1127
= 3805 3807
+ 1066 2996
+ 3809 1097
+ 3810 170
+ 1075 3002
+ 3812 1088
+ 3813 1080
= 3811 3814
imp 3815 86
imp 3808 3816
imp 3817 86
imp 3818 86
imp 3803 3819
imp 3820 86
imp 3821 86
all 3822
imp 3823 86
imp 3824 86
all 3825
imp 3826 86
imp 3827 86
all 3828
imp 3829 86
imp 3830 86
all 3831
imp 3832 86
+ 1506 17
+ 3834 284
= 1541 3835
imp 3836 86
all 3837
imp 3838 86
imp 3839 86
all 3840
imp 3841 86
+ 1071 99
+ 3843 793
+ 3844 284
= 2247 3845
imp 3846 86
all 3847
imp 3848 86
imp 3849 86
all 3850
imp 3851 86
imp 3842 3852
imp 3833 3853
all 3854
+ 3042 2874
+ 3856 17
+ 3047 2869
+ 3858 99
= 3857 3859
* 1655 1470
+ 3861 2963
* 1470 1655
+ 3863 2966
+ 3862 3864
+ 3865 2874
+ 3866 1
* 1655 1021
+ 2957 3868
* 1021 1655
+ 3870 2956
+ 3869 3871
+ 3872 2869
+ 3873 5
= 3867 3874
imp 3875 86
imp 3860 3876
imp 3877 86
+ 3072 2911
+ 3879 1127
+ 3076 2906
+ 3881 1123
= 3880 3882
+ 2897 3081
+ 3884 2911
+ 3885 170
+ 2901 3086
+ 3887 2906
+ 3888 215
= 3886 3889
imp 3890 86
imp 3883 3891
imp 3892 86
imp 3893 86
imp 3878 3894
imp 3895 86
imp 3896 86
all 3897
imp 3898 86
imp 3899 86
all 3900
imp 3901 86
imp 3902 86
all 3903
imp 3904 86
imp 3905 86
all 3906
imp 3907 86
+ 1540 17
+ 3909 284
= 1575 3910
imp 3911 86
all 3912
imp 3913 86
imp 3914 86
all 3915
imp 3916 86
+ 2407 279
+ 1080 99
+ 3919 793
+ 3920 284
= 3918 3921
imp 3922 86
all 3923
imp 3924 86
imp 3925 86
all 3926
imp 3927 86
imp 3917 3928
imp 3908 3929
all 3930
all 3931
+ 3129 3041
+ 3933 2958
+ 3934 17
* 1655 1698
* 1698 1655
+ 3936 3937
+ 3938 2950
+ 3939 99
= 3935 3940
* 1698 1611
+ 3942 3861
* 1611 1698
+ 3944 3863
+ 3943 3945
+ 3946 2958
+ 3947 1
* 1698 1470
+ 3046 3949
* 1470 1698
+ 3951 3045
+ 3950 3952
+ 3953 2950
+ 3954 5
= 3948 3955
imp 3956 86
imp 3941 3957
imp 3958 86
+ 3157 3075
+ 3960 3002
+ 3961 216
+ 3161 3071
+ 3963 2996
+ 3964 1121
= 3962 3965
+ 3166 3085
+ 2984 3967
+ 3968 3002
+ 3969 170
+ 3171 3080
+ 2989 3971
+ 3972 2996
+ 3973 215
= 3970 3974
imp 3975 86
imp 3966 3976
imp 3977 86
imp 3978 86
imp 3959 3979
imp 3980 86
imp 3981 86
all 3982
imp 3983 86
imp 3984 86
all 3985
imp 3986 86
imp 3987 86
all 3988
imp 3989 86
imp 3990 86
all 3991
imp 3992 86
+ 1574 17
+ 3994 284
= 1613 3995
imp 3996 86
all 3997
imp 3998 86
imp 3999 86
all 4000
imp 4001 86
+ 1127 168
+ 4003 279
= 4004 795
imp 4005 86
all 4006
imp 4007 86
imp 4008 86
all 4009
imp 4010 86
imp 4002 4011
imp 3993 4012
all 4013
all 4014
all 4015
* 1733 1733
+ 4017 3129
+ 4018 3047
+ 4019 17
* 1698 1733
* 1733 1698
+ 4021 4022
+ 4023 3042
+ 4024 99
= 4020 4025
* 1733 1655
+ 4027 3942
* 1655 1733
+ 4029 3944
+ 4028 4030
+ 4031 3047
+ 4032 1
* 1733 1611
+ 3937 4034
* 1611 1733
+ 4036 3936
+ 4035 4037
+ 4038 3042
+ 4039 5
= 4033 4040
imp 4041 86
imp 4026 4042
imp 4043 86
* 99 1733
+ 4045 3161
+ 4046 3086
+ 4047 216
* 17 1733
+ 4049 3157
+ 4050 3081
+ 4051 267
= 4048 4052
* 5 1733
+ 4054 3171
+ 3072 4055
+ 4056 3086
+ 4057 170
* 1 1733
+ 4059 3166
+ 3076 4060
+ 4061 3081
+ 4062 215
= 4058 4063
imp 4064 86
imp 4053 4065
imp 4066 86
imp 4067 86
imp 4044 4068
imp 4069 86
imp 4070 86
all 4071
imp 4072 86
imp 4073 86
all 4074
imp 4075 86
imp 4076 86
all 4077
imp 4078 86
imp 4079 86
all 4080
imp 4081 86
+ 1612 17
+ 4083 284
= 1657 4084
imp 4085 86
all 4086
imp 4087 86
imp 4088 86
all 4089
imp 4090 86
imp 4091 802
imp 4082 4092
all 4093
all 4094
all 4095
all 4096
* 1769 1769
+ 4098 4017
+ 3148 3146
+ 4099 4100
+ 4101 17
* 1733 1769
* 1769 1733
+ 4103 4104
+ 3129 711
+ 4105 4106
+ 4107 99
= 4102 4108
* 1769 1698
* 1733 281
+ 4110 4111
* 1698 1769
* 281 1733
+ 4113 4114
+ 4112 4115
+ 4116 4100
+ 4117 1
* 1769 281
+ 4022 4119
* 281 1769
+ 4121 4021
+ 4120 4122
+ 4123 4106
+ 4124 5
= 4118 4125
imp 4126 86
imp 4109 4127
imp 4128 86
* 99 1769
+ 4130 4049
+ 3171 742
+ 4131 4132
+ 4133 216
* 17 1769
+ 4135 4045
+ 3166 750
+ 4136 4137
+ 4138 267
= 4134 4139
+ 3157 756
* 5 1769
+ 4142 4059
+ 4141 4143
+ 4144 4132
+ 4145 170
+ 3161 765
* 1 1769
+ 4148 4054
+ 4147 4149
+ 4150 4137
+ 4151 215
= 4146 4152
imp 4153 86
imp 4140 4154
imp 4155 86
imp 4156 86
imp 4129 4157
imp 4158 86
imp 4159 86
all 4160
imp 4161 86
imp 4162 86
all 4163
imp 4164 86
imp 4165 86
all 4166
imp 4167 86
imp 4168 86
all 4169
imp 4170 86
+ 1655 216
+ 4172 17
+ 4173 284
= 1700 4174
imp 4175 86
all 4176
imp 4177 86
imp 4178 86
all 4179
imp 4180 86
imp 4181 802
imp 4171 4182
all 4183
all 4184
all 4185
all 4186
all 4187
* 1805 1805
+ 4189 4098
+ 4190 704
+ 4191 17
* 1769 1805
* 1805 1769
+ 4193 4194
+ 4195 712
+ 4196 99
= 4192 4197
* 1805 275
+ 4199 4119
* 275 1805
+ 4201 4121
+ 4200 4202
+ 4203 704
+ 4204 1
* 1769 275
* 1805 281
+ 4206 4207
* 281 1805
* 275 1769
+ 4209 4210
+ 4208 4211
+ 4212 712
+ 4213 5
= 4205 4214
imp 4215 86
imp 4198 4216
imp 4217 86
* 99 1805
+ 4219 4135
+ 4220 743
+ 4221 216
* 17 1805
+ 4223 4130
+ 4224 751
+ 4225 267
= 4222 4226
* 5 1805
+ 4228 4148
+ 757 4229
+ 4230 743
+ 4231 170
* 1 1805
+ 4233 4142
+ 766 4234
+ 4235 751
+ 4236 215
= 4232 4237
imp 4238 86
imp 4227 4239
imp 4240 86
imp 4241 86
imp 4218 4242
imp 4243 86
imp 4244 86
all 4245
imp 4246 86
imp 4247 86
all 4248
imp 4249 86
imp 4250 86
all 4251
imp 4252 86
imp 4253 86
all 4254
imp 4255 86
+ 1772 279
+ 1710 17
+ 4258 284
= 4257 4259
imp 4260 86
all 4261
imp 4262 86
imp 4263 86
all 4264
imp 4265 86
imp 4266 802
imp 4256 4267
all 4268
all 4269
all 4270
all 4271
all 4272
all 4273
v n31
* 4275 4275
+ 4276 700
+ 4277 704
+ 4278 17
* 420 4275
* 4275 420
+ 4280 4281
+ 4282 712
+ 4283 99
= 4279 4284
* 4275 275
+ 4286 717
* 275 4275
+ 4288 720
+ 4287 4289
+ 4290 704
+ 4291 1
* 4275 281
+ 725 4293
* 281 4275
+ 4295 729
+ 4294 4296
+ 4297 712
+ 4298 5
= 4292 4299
imp 4300 86
imp 4285 4301
imp 4302 86
* 99 4275
+ 4304 739
+ 4305 743
+ 4306 216
* 17 4275
+ 4308 747
+ 4309 751
+ 4310 267
= 4307 4311
* 5 4275
+ 4313 759
+ 757 4314
+ 4315 743
+ 4316 170
* 1 4275
+ 4318 768
+ 766 4319
+ 4320 751
+ 4321 215
= 4317 4322
imp 4323 86
imp 4312 4324
imp 4325 86
imp 4326 86
imp 4303 4327
imp 4328 86
imp 4329 86
all 4330
imp 4331 86
imp 4332 86
all 4333
imp 4334 86
imp 4335 86
all 4336
imp 4337 86
imp 4338 86
all 4339
imp 4340 86
+ 1769 267
+ 4342 279
= 4343 285
imp 4344 86
all 4345
imp 4346 86
imp 4347 86
all 4348
imp 4349 86
imp 4350 802
imp 4341 4351
all 4352
all 4353
all 4354
all 4355
all 4356
all 4357
all 4358
spec 812 1121 1273
spec 4359 1123 4360
spec 4274 1127 4361
spec 4188 1126 4362
spec 4097 420 4363
spec 4016 275 4364
spec 3932 281 4365
spec 3855 267 4366
spec 3782 277 4367
mp 1120 4368 1273
mp 1315 4369 1273
mp 3693 3747 4370
mp 2545 4371 3681
mp 1363 3684 4372
intro 4373
mp 1340 1273 1273
mp 1349 4374 4375
mp 1242 1273 4376
intro 4377
+ 1365 51
+ 4379 284
= 1364 4380
imp 4381 86
all 4382
imp 4383 86
imp 4384 86
all 4385
imp 4386 86
+ 277 51
+ 1379 4388
+ 4389 284
= 1377 4390
imp 4391 86
all 4392
imp 4393 86
imp 4394 86
all 4395
imp 4396 86
+ 197 4388
+ 4398 284
= 975 4399
imp 4400 86
all 4401
imp 4402 86
imp 4403 86
all 4404
imp 4405 86
+ 4388 279
= 4407 878
imp 4408 86
all 4409
imp 4410 86
imp 4411 86
all 4412
imp 4413 86
+ 1233 4388
+ 4415 284
= 1230 4416
imp 4417 86
all 4418
imp 4419 86
imp 4420 86
all 4421
imp 4422 86
+ 1229 4388
+ 4424 284
= 1418 4425
imp 4426 86
all 4427
imp 4428 86
imp 4429 86
all 4430
imp 4431 86
= 4407 1007
imp 4433 86
all 4434
imp 4435 86
imp 4436 86
all 4437
imp 4438 86
imp 4439 1443
imp 4432 4440
spec 1469 4388 1503
spec 4441 0 4442
spec 1539 51 1843
mp 1315 4444 1273
mp 1339 4445 1273
mp 4423 4443 4446
+ 295 4388
+ 4448 284
= 294 4449
imp 4450 86
all 4451
imp 4452 86
imp 4453 86
all 4454
imp 4455 86
imp 304 4439
imp 4456 4457
spec 1870 4388 1891
spec 4458 0 4459
mp 4406 4460 1273
mp 984 4461 1273
mp 4414 4447 4462
intro 4463
mp 984 4464 1988
intro 4465
spec 2013 4388 2218
mp 1226 4467 1273
mp 4397 4468 1273
mp 4406 4466 4469
intro 4470
spec 2245 51 2530
mp 1363 4472 1273
mp 4387 4473 1273
mp 4397 4471 4474
intro 4475
* 3278 51
+ 4477 279
= 4478 887
imp 4479 86
all 4480
imp 4481 86
imp 4482 86
all 4483
imp 4484 86
+ 1365 4477
+ 4486 284
= 1364 4487
imp 4488 86
all 4489
imp 4490 86
imp 4491 86
all 4492
imp 4493 86
+ 282 4477
+ 4495 284
= 280 4496
imp 4497 86
all 4498
imp 4499 86
imp 4500 86
all 4501
imp 4502 86
= 4478 1007
imp 4504 86
all 4505
imp 4506 86
imp 4507 86
all 4508
imp 4509 86
imp 4510 292
imp 4503 4511
spec 2575 4477 2595
spec 4512 51 4513
spec 2675 51 3220
mp 1217 4515 1273
mp 1339 4516 1273
mp 4494 4514 4517
refl 51
law 4519
= 1 4477
= 4477 1
* 1 51
= 4477 4523
refl 4477
law 4525
subst 4524 3278 51 3283 4526
subst 4522 3278 51 3283 4527
subst 4521 4477 51 4528 4526
+ 51 3604
= 4530 887
imp 4531 86
all 4532
imp 4533 86
+ 51 279
= 4535 887
imp 4536 86
all 4537
imp 4538 86
imp 4539 86
spec 4540 0 1273
= 4530 4530
spec 4532 0 1273
refl 4530
law 4544
mp 4542 4543 4545
intro 4546
mp 4534 4541 4547
intro 4548
subst 894 51 4477 4529 4549
subst 4510 51 51 4520 4550
mp 4485 4518 4551
mp 4387 4476 4552
intro 4553
mp 1363 4554 4372
mp 1242 1273 4555
intro 4556
mp 1340 4378 4557
intro 4558
dne 4559
intro 4560
mp 1330 1273 1273
mp 1350 4561 4562
mp 1242 1273 4563
intro 4564
+ 1365 0
+ 4566 284
= 1364 4567
imp 4568 86
all 4569
imp 4570 86
imp 4571 86
all 4572
imp 4573 86
+ 277 0
+ 1379 4575
+ 4576 284
= 1377 4577
imp 4578 86
all 4579
imp 4580 86
imp 4581 86
all 4582
imp 4583 86
+ 197 4575
+ 4585 284
= 975 4586
imp 4587 86
all 4588
imp 4589 86
imp 4590 86
all 4591
imp 4592 86
+ 4575 279
= 4594 878
imp 4595 86
all 4596
imp 4597 86
imp 4598 86
all 4599
imp 4600 86
+ 1233 4575
+ 4602 284
= 1230 4603
imp 4604 86
all 4605
imp 4606 86
imp 4607 86
all 4608
imp 4609 86
+ 1229 4575
+ 4611 284
= 1418 4612
imp 4613 86
all 4614
imp 4615 86
imp 4616 86
all 4617
imp 4618 86
= 4594 1007
imp 4620 86
all 4621
imp 4622 86
imp 4623 86
all 4624
imp 4625 86
imp 4626 1443
imp 4619 4627
spec 1469 4575 1503
spec 4628 0 4629
spec 1539 0 1843
mp 1315 4631 1273
mp 1329 4632 1273
mp 4610 4630 4633
+ 295 4575
+ 4635 284
= 294 4636
imp 4637 86
all 4638
imp 4639 86
imp 4640 86
all 4641
imp 4642 86
imp 304 4626
imp 4643 4644
spec 1870 4575 1891
spec 4645 0 4646
mp 4593 4647 1273
mp 984 4648 1273
mp 4601 4634 4649
intro 4650
mp 984 4651 1988
intro 4652
spec 2013 4575 2218
mp 1226 4654 1273
mp 4584 4655 1273
mp 4593 4653 4656
intro 4657
spec 2245 0 2530
mp 1363 4659 1273
mp 4574 4660 1273
mp 4584 4658 4661
intro 4662
* 0 0
* 4664 0
+ 4665 279
= 4666 878
imp 4667 86
all 4668
imp 4669 86
imp 4670 86
all 4671
imp 4672 86
+ 1365 4665
+ 4674 284
= 1364 4675
imp 4676 86
all 4677
imp 4678 86
imp 4679 86
all 4680
imp 4681 86
+ 282 4665
+ 4683 284
= 280 4684
imp 4685 86
all 4686
imp 4687 86
imp 4688 86
all 4689
imp 4690 86
= 4666 1007
imp 4692 86
all 4693
imp 4694 86
imp 4695 86
all 4696
imp 4697 86
imp 4698 292
imp 4691 4699
spec 2575 4665 2595
spec 4700 0 4701
spec 2675 0 3220
mp 1217 4703 1273
mp 1329 4704 1273
mp 4682 4702 4705
refl 0
law 4707
= 1 4665
= 4665 1
mul0 0
law 4711
= 4665 3659
refl 4665
law 4714
subst 4713 4664 0 4712 4715
subst 4710 4664 0 4712 4716
subst 4709 4665 0 4717 4715
+ 0 3604
= 4719 878
imp 4720 86
all 4721
imp 4722 86
+ 0 279
= 4724 878
imp 4725 86
all 4726
imp 4727 86
imp 4728 86
spec 4729 0 1273
= 4719 4719
spec 4721 0 1273
refl 4719
law 4733
mp 4731 4732 4734
intro 4735
mp 4723 4730 4736
intro 4737
subst 885 0 4665 4718 4738
subst 4698 0 0 4708 4739
mp 4673 4706 4740
mp 4574 4663 4741
intro 4742
mp 1363 4743 4372
mp 1242 1273 4744
intro 4745
mp 1330 4565 4746
intro 4747
dne 4748
intro 4749
= 1518 908
imp 4751 86
all 4752
imp 4753 86
imp 4754 86
all 4755
imp 4756 86
imp 4757 86
= 1518 918
imp 4759 86
all 4760
imp 4761 86
imp 4762 86
all 4763
imp 4764 86
imp 4765 86
= 1518 928
imp 4767 86
all 4768
imp 4769 86
imp 4770 86
all 4771
imp 4772 86
imp 4766 4773
imp 4758 4774
spec 938 2246 1273
spec 4775 2224 4776
mp 1351 4750 4777
intro 4778
mp 1306 1273 1273
mp 1315 4779 4780
mp 1242 1273 4781
intro 4782
+ 1354 51
+ 4784 284
= 1353 4785
imp 4786 86
all 4787
imp 4788 86
imp 4789 86
all 4790
imp 4791 86
+ 51 277
+ 1379 4793
+ 4794 284
= 1377 4795
imp 4796 86
all 4797
imp 4798 86
imp 4799 86
all 4800
imp 4801 86
+ 197 4793
+ 4803 284
= 975 4804
imp 4805 86
all 4806
imp 4807 86
imp 4808 86
all 4809
imp 4810 86
+ 4793 279
= 4812 878
imp 4813 86
all 4814
imp 4815 86
imp 4816 86
all 4817
imp 4818 86
+ 1233 4793
+ 4820 284
= 1230 4821
imp 4822 86
all 4823
imp 4824 86
imp 4825 86
all 4826
imp 4827 86
+ 1229 4793
+ 4829 284
= 1418 4830
imp 4831 86
all 4832
imp 4833 86
imp 4834 86
all 4835
imp 4836 86
= 4812 1007
imp 4838 86
all 4839
imp 4840 86
imp 4841 86
all 4842
imp 4843 86
imp 4844 1443
imp 4837 4845
spec 1469 4793 1503
spec 4846 0 4847
+ 1284 51
+ 4849 284
= 1507 4850
imp 4851 86
all 4852
imp 4853 86
imp 4854 86
all 4855
imp 4856 86
+ 51 17
+ 1229 4858
+ 4859 284
= 1418 4860
imp 4861 86
all 4862
imp 4863 86
imp 4864 86
all 4865
imp 4866 86
imp 1527 4867
imp 4857 4868
spec 1573 51 1842
spec 4869 277 4870
mp 1305 4871 1273
mp 1349 4872 1273
mp 4828 4848 4873
+ 295 4793
+ 4875 284
= 294 4876
imp 4877 86
all 4878
imp 4879 86
imp 4880 86
all 4881
imp 4882 86
imp 304 4844
imp 4883 4884
spec 1870 4793 1891
spec 4885 0 4886
mp 4811 4887 1273
mp 984 4888 1273
mp 4819 4874 4889
intro 4890
mp 984 4891 1988
intro 4892
spec 2013 4793 2218
mp 1226 4894 1273
mp 4802 4895 1273
mp 4811 4893 4896
intro 4897
+ 1352 51
+ 4899 284
= 2225 4900
imp 4901 86
all 4902
imp 4903 86
imp 4904 86
all 4905
imp 4906 86
+ 1376 4858
+ 4908 284
= 2002 4909
imp 4910 86
all 4911
imp 4912 86
imp 4913 86
all 4914
imp 4915 86
imp 292 4916
imp 4907 4917
spec 2277 51 2529
spec 4918 277 4919
mp 4792 4920 1273
mp 1374 4921 1273
mp 4802 4898 4922
intro 4923
mp 1374 4924 3682
intro 4925
+ 1354 4477
+ 4927 284
= 1353 4928
imp 4929 86
all 4930
imp 4931 86
imp 4932 86
all 4933
imp 4934 86
+ 1352 4477
+ 4936 284
= 2225 4937
imp 4938 86
all 4939
imp 4940 86
imp 4941 86
all 4942
imp 4943 86
imp 4510 3711
imp 4944 4945
spec 3725 4477 3745
spec 4946 51 4947
spec 3782 51 4367
mp 1120 4949 1273
mp 1305 4950 1273
mp 4935 4948 4951
mp 4485 4952 4551
mp 4792 4926 4953
intro 4954
mp 1349 4955 4375
mp 1242 1273 4956
intro 4957
+ 1379 3233
+ 4959 284
= 1377 4960
imp 4961 86
all 4962
imp 4963 86
imp 4964 86
all 4965
imp 4966 86
+ 197 3233
+ 4968 284
= 975 4969
imp 4970 86
all 4971
imp 4972 86
imp 4973 86
all 4974
imp 4975 86
+ 3233 279
= 4977 878
imp 4978 86
all 4979
imp 4980 86
imp 4981 86
all 4982
imp 4983 86
+ 1233 3233
+ 4985 284
= 1230 4986
imp 4987 86
all 4988
imp 4989 86
imp 4990 86
all 4991
imp 4992 86
+ 1229 3233
+ 4994 284
= 1418 4995
imp 4996 86
all 4997
imp 4998 86
imp 4999 86
all 5000
imp 5001 86
= 4977 1007
imp 5003 86
all 5004
imp 5005 86
imp 5006 86
all 5007
imp 5008 86
imp 5009 1443
imp 5002 5010
spec 1469 3233 1503
spec 5011 0 5012
spec 4869 51 4870
mp 1305 5014 1273
mp 1339 5015 1273
mp 4993 5013 5016
+ 295 3233
+ 5018 284
= 294 5019
imp 5020 86
all 5021
imp 5022 86
imp 5023 86
all 5024
imp 5025 86
imp 304 5009
imp 5026 5027
spec 1870 3233 1891
spec 5028 0 5029
mp 4976 5030 1273
mp 984 5031 1273
mp 4984 5017 5032
intro 5033
mp 984 5034 1988
intro 5035
spec 2013 3233 2218
mp 1226 5037 1273
mp 4967 5038 1273
mp 4976 5036 5039
intro 5040
spec 4918 51 4919
mp 4792 5042 1273
mp 4387 5043 1273
mp 4967 5041 5044
intro 5045
mp 4387 5046 4552
intro 5047
mp 4792 5048 4953
mp 1242 1273 5049
intro 5050
mp 1340 4958 5051
intro 5052
dne 5053
intro 5054
mp 1350 5055 4562
mp 1242 1273 5056
intro 5057
+ 1379 3361
+ 5059 284
= 1377 5060
imp 5061 86
all 5062
imp 5063 86
imp 5064 86
all 5065
imp 5066 86
+ 197 3361
+ 5068 284
= 975 5069
imp 5070 86
all 5071
imp 5072 86
imp 5073 86
all 5074
imp 5075 86
+ 3361 279
= 5077 878
imp 5078 86
all 5079
imp 5080 86
imp 5081 86
all 5082
imp 5083 86
+ 1233 3361
+ 5085 284
= 1230 5086
imp 5087 86
all 5088
imp 5089 86
imp 5090 86
all 5091
imp 5092 86
+ 1229 3361
+ 5094 284
= 1418 5095
imp 5096 86
all 5097
imp 5098 86
imp 5099 86
all 5100
imp 5101 86
= 5077 1007
imp 5103 86
all 5104
imp 5105 86
imp 5106 86
all 5107
imp 5108 86
imp 5109 1443
imp 5102 5110
spec 1469 3361 1503
spec 5111 0 5112
spec 4869 0 4870
mp 1305 5114 1273
mp 1329 5115 1273
mp 5093 5113 5116
+ 295 3361
+ 5118 284
= 294 5119
imp 5120 86
all 5121
imp 5122 86
imp 5123 86
all 5124
imp 5125 86
imp 304 5109
imp 5126 5127
spec 1870 3361 1891
spec 5128 0 5129
mp 5076 5130 1273
mp 984 5131 1273
mp 5084 5117 5132
intro 5133
mp 984 5134 1988
intro 5135
spec 2013 3361 2218
mp 1226 5137 1273
mp 5067 5138 1273
mp 5076 5136 5139
intro 5140
spec 4918 0 4919
mp 4792 5142 1273
mp 4574 5143 1273
mp 5067 5141 5144
intro 5145
mp 4574 5146 4741
intro 5147
mp 4792 5148 4953
mp 1242 1273 5149
intro 5150
mp 1330 5058 5151
intro 5152
dne 5153
intro 5154
mp 1351 5155 4777
mp 1242 1273 5156
intro 5157
mp 1306 4783 5158
intro 5159
dne 5160
intro 5161
mp 1296 1273 1273
mp 1316 5162 5163
mp 1242 1273 5164
intro 5165
+ 1354 0
+ 5167 284
= 1353 5168
imp 5169 86
all 5170
imp 5171 86
imp 5172 86
all 5173
imp 5174 86
+ 0 277
+ 1379 5176
+ 5177 284
= 1377 5178
imp 5179 86
all 5180
imp 5181 86
imp 5182 86
all 5183
imp 5184 86
+ 197 5176
+ 5186 284
= 975 5187
imp 5188 86
all 5189
imp 5190 86
imp 5191 86
all 5192
imp 5193 86
+ 5176 279
= 5195 878
imp 5196 86
all 5197
imp 5198 86
imp 5199 86
all 5200
imp 5201 86
+ 1233 5176
+ 5203 284
= 1230 5204
imp 5205 86
all 5206
imp 5207 86
imp 5208 86
all 5209
imp 5210 86
+ 1229 5176
+ 5212 284
= 1418 5213
imp 5214 86
all 5215
imp 5216 86
imp 5217 86
all 5218
imp 5219 86
= 5195 1007
imp 5221 86
all 5222
imp 5223 86
imp 5224 86
all 5225
imp 5226 86
imp 5227 1443
imp 5220 5228
spec 1469 5176 1503
spec 5229 0 5230
+ 1284 0
+ 5232 284
= 1507 5233
imp 5234 86
all 5235
imp 5236 86
imp 5237 86
all 5238
imp 5239 86
+ 0 17
+ 1229 5241
+ 5242 284
= 1418 5243
imp 5244 86
all 5245
imp 5246 86
imp 5247 86
all 5248
imp 5249 86
imp 1527 5250
imp 5240 5251
spec 1573 0 1842
spec 5252 277 5253
mp 1295 5254 1273
mp 1349 5255 1273
mp 5211 5231 5256
+ 295 5176
+ 5258 284
= 294 5259
imp 5260 86
all 5261
imp 5262 86
imp 5263 86
all 5264
imp 5265 86
imp 304 5227
imp 5266 5267
spec 1870 5176 1891
spec 5268 0 5269
mp 5194 5270 1273
mp 984 5271 1273
mp 5202 5257 5272
intro 5273
mp 984 5274 1988
intro 5275
spec 2013 5176 2218
mp 1226 5277 1273
mp 5185 5278 1273
mp 5194 5276 5279
intro 5280
+ 1352 0
+ 5282 284
= 2225 5283
imp 5284 86
all 5285
imp 5286 86
imp 5287 86
all 5288
imp 5289 86
+ 1376 5241
+ 5291 284
= 2002 5292
imp 5293 86
all 5294
imp 5295 86
imp 5296 86
all 5297
imp 5298 86
imp 292 5299
imp 5290 5300
spec 2277 0 2529
spec 5301 277 5302
mp 5175 5303 1273
mp 1374 5304 1273
mp 5185 5281 5305
intro 5306
mp 1374 5307 3682
intro 5308
+ 1354 4665
+ 5310 284
= 1353 5311
imp 5312 86
all 5313
imp 5314 86
imp 5315 86
all 5316
imp 5317 86
+ 1352 4665
+ 5319 284
= 2225 5320
imp 5321 86
all 5322
imp 5323 86
imp 5324 86
all 5325
imp 5326 86
imp 4698 3711
imp 5327 5328
spec 3725 4665 3745
spec 5329 0 5330
spec 3782 0 4367
mp 1120 5332 1273
mp 1295 5333 1273
mp 5318 5331 5334
mp 4673 5335 4740
mp 5175 5309 5336
intro 5337
mp 1349 5338 4375
mp 1242 1273 5339
intro 5340
+ 0 51
+ 1379 5342
+ 5343 284
= 1377 5344
imp 5345 86
all 5346
imp 5347 86
imp 5348 86
all 5349
imp 5350 86
+ 197 5342
+ 5352 284
= 975 5353
imp 5354 86
all 5355
imp 5356 86
imp 5357 86
all 5358
imp 5359 86
+ 5342 279
= 5361 878
imp 5362 86
all 5363
imp 5364 86
imp 5365 86
all 5366
imp 5367 86
+ 1233 5342
+ 5369 284
= 1230 5370
imp 5371 86
all 5372
imp 5373 86
imp 5374 86
all 5375
imp 5376 86
+ 1229 5342
+ 5378 284
= 1418 5379
imp 5380 86
all 5381
imp 5382 86
imp 5383 86
all 5384
imp 5385 86
= 5361 1007
imp 5387 86
all 5388
imp 5389 86
imp 5390 86
all 5391
imp 5392 86
imp 5393 1443
imp 5386 5394
spec 1469 5342 1503
spec 5395 0 5396
spec 5252 51 5253
mp 1295 5398 1273
mp 1339 5399 1273
mp 5377 5397 5400
+ 295 5342
+ 5402 284
= 294 5403
imp 5404 86
all 5405
imp 5406 86
imp 5407 86
all 5408
imp 5409 86
imp 304 5393
imp 5410 5411
spec 1870 5342 1891
spec 5412 0 5413
mp 5360 5414 1273
mp 984 5415 1273
mp 5368 5401 5416
intro 5417
mp 984 5418 1988
intro 5419
spec 2013 5342 2218
mp 1226 5421 1273
mp 5351 5422 1273
mp 5360 5420 5423
intro 5424
spec 5301 51 5302
mp 5175 5426 1273
mp 4387 5427 1273
mp 5351 5425 5428
intro 5429
mp 4387 5430 4552
intro 5431
mp 5175 5432 5336
mp 1242 1273 5433
intro 5434
mp 1340 5341 5435
intro 5436
dne 5437
intro 5438
mp 1350 5439 4562
mp 1242 1273 5440
intro 5441
+ 0 0
+ 1379 5443
+ 5444 284
= 1377 5445
imp 5446 86
all 5447
imp 5448 86
imp 5449 86
all 5450
imp 5451 86
+ 197 5443
+ 5453 284
= 975 5454
imp 5455 86
all 5456
imp 5457 86
imp 5458 86
all 5459
imp 5460 86
+ 5443 279
= 5462 878
imp 5463 86
all 5464
imp 5465 86
imp 5466 86
all 5467
imp 5468 86
+ 1233 5443
+ 5470 284
= 1230 5471
imp 5472 86
all 5473
imp 5474 86
imp 5475 86
all 5476
imp 5477 86
+ 1229 5443
+ 5479 284
= 1418 5480
imp 5481 86
all 5482
imp 5483 86
imp 5484 86
all 5485
imp 5486 86
= 5462 1007
imp 5488 86
all 5489
imp 5490 86
imp 5491 86
all 5492
imp 5493 86
imp 5494 1443
imp 5487 5495
spec 1469 5443 1503
spec 5496 0 5497
spec 5252 0 5253
mp 1295 5499 1273
mp 1329 5500 1273
mp 5478 5498 5501
+ 295 5443
+ 5503 284
= 294 5504
imp 5505 86
all 5506
imp 5507 86
imp 5508 86
all 5509
imp 5510 86
imp 304 5494
imp 5511 5512
spec 1870 5443 1891
spec 5513 0 5514
mp 5461 5515 1273
mp 984 5516 1273
mp 5469 5502 5517
intro 5518
mp 984 5519 1988
intro 5520
spec 2013 5443 2218
mp 1226 5522 1273
mp 5452 5523 1273
mp 5461 5521 5524
intro 5525
spec 5301 0 5302
mp 5175 5527 1273
mp 4574 5528 1273
mp 5452 5526 5529
intro 5530
mp 4574 5531 4741
intro 5532
mp 5175 5533 5336
mp 1242 1273 5534
intro 5535
mp 1330 5442 5536
intro 5537
dne 5538
intro 5539
mp 1351 5540 4777
mp 1242 1273 5541
intro 5542
mp 1296 5166 5543
intro 5544
dne 5545
intro 5546
= 1507 908
imp 5548 86
all 5549
imp 5550 86
imp 5551 86
all 5552
imp 5553 86
imp 5554 86
= 1507 918
imp 5556 86
all 5557
imp 5558 86
imp 5559 86
all 5560
imp 5561 86
imp 5562 86
= 1507 928
imp 5564 86
all 5565
imp 5566 86
imp 5567 86
all 5568
imp 5569 86
imp 5563 5570
imp 5555 5571
spec 938 1551 1273
spec 5572 1517 5573
mp 1317 5547 5574
intro 5575
intro 5576
intro 5577
intro 5578
gen 5579
gen 5580
gen 5581
gen 5582
gen 5583
gen 5584
gen 5585
gen 5586
gen 5587
gen 5588
gen 5589
gen 5590
gen 5591
gen 5592
gen 5593
gen 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 1266 1283 5599
intro 5600
+ 470 279
= 5602 999
imp 5603 86
all 5604
imp 5605 86
imp 5606 86
all 5607
imp 5608 86
+ 169 279
+ 173 284
= 5610 5611
imp 5612 86
all 5613
imp 5614 86
imp 5615 86
all 5616
imp 5617 86
+ 168 279
+ 99 284
= 5619 5620
imp 5621 86
all 5622
imp 5623 86
imp 5624 86
all 5625
imp 5626 86
imp 5618 5627
+ 17 170
+ 5629 279
= 5630 5611
imp 5631 86
all 5632
imp 5633 86
imp 5634 86
all 5635
imp 5636 86
= 990 5620
imp 5638 86
all 5639
imp 5640 86
imp 5641 86
all 5642
imp 5643 86
imp 5637 5644
all 5645
all 5628
all 5647
spec 195 278 1273
spec 5648 5 5649
spec 5646 1 5650
spec 5628 17 5651
+ 170 284
= 5602 5653
imp 5654 86
all 5655
imp 5656 86
imp 5657 86
all 5658
imp 5659 86
+ 170 168
+ 5661 279
+ 215 284
= 5662 5663
imp 5664 86
all 5665
imp 5666 86
imp 5667 86
all 5668
imp 5669 86
+ 215 279
= 5671 1007
imp 5672 86
all 5673
imp 5674 86
imp 5675 86
all 5676
imp 5677 86
= 5662 1007
imp 5679 86
all 5680
imp 5681 86
imp 5682 86
all 5683
imp 5684 86
imp 5678 5685
imp 5670 5686
+ 247 279
= 5688 5620
imp 5689 86
all 5690
imp 5691 86
imp 5692 86
all 5693
imp 5694 86
= 5688 1007
imp 5696 86
all 5697
imp 5698 86
imp 5699 86
all 5700
imp 5701 86
imp 1014 5702
imp 5695 5703
all 5704
= 5619 1007
imp 5706 86
all 5707
imp 5708 86
imp 5709 86
all 5710
imp 5711 86
imp 1014 5712
imp 5627 5713
all 5714
all 5715
spec 336 278 1273
spec 5716 18 5717
spec 5705 99 5718
spec 5687 25 5719
= 877 5663
imp 5721 86
all 5722
imp 5723 86
imp 5724 86
all 5725
imp 5726 86
imp 5678 5727
= 877 5620
imp 5729 86
all 5730
imp 5731 86
imp 5732 86
all 5733
imp 5734 86
imp 1014 5735
all 5736
spec 577 278 1273
spec 5737 99 5738
spec 5728 18 5739
mp 998 5740 1273
mp 5660 5720 5741
mp 1006 5742 1273
mp 5609 5652 5743
intro 5744
intro 5745
gen 5746
gen 5747
gen 5748
gen 5749
mp 1020 5601 5750
intro 5751
+ 295 0
+ 5753 284
= 294 5754
imp 5755 86
all 5756
imp 5757 86
imp 5758 86
all 5759
imp 5760 86
+ 293 0
+ 5762 284
= 432 5763
imp 5764 86
all 5765
imp 5766 86
imp 5767 86
all 5768
imp 5769 86
+ 400 0
+ 5771 284
= 1871 5772
imp 5773 86
all 5774
imp 5775 86
imp 5776 86
all 5777
imp 5778 86
* 0 170
* 51 168
+ 5780 5781
+ 5782 941
* 51 170
* 0 168
+ 5784 5785
+ 941 5786
+ 5787 941
+ 5783 5788
+ 5789 279
+ 5786 947
+ 947 5782
+ 5792 947
+ 5791 5793
+ 5794 0
+ 5795 284
= 5790 5796
imp 5797 86
all 5798
imp 5799 86
imp 5800 86
all 5801
imp 5802 86
+ 944 954
+ 5804 293
+ 950 957
+ 5806 400
= 5805 5807
+ 5785 946
+ 627 948
+ 5809 5810
+ 5781 630
+ 5810 5812
+ 5813 5810
+ 5811 5814
+ 5815 400
+ 940 942
+ 5812 5817
+ 5817 5809
+ 5819 5817
+ 5818 5820
+ 5821 1365
= 5816 5822
* 0 215
+ 5824 5784
+ 5825 5809
* 51 215
+ 5827 5780
+ 5809 5828
+ 5829 5809
+ 5826 5830
+ 5831 279
+ 5828 5812
+ 5812 5825
+ 5834 5812
+ 5833 5835
+ 5836 17
+ 5837 284
= 5832 5838
imp 5839 86
all 5840
imp 5841 86
imp 5842 86
all 5843
imp 5844 86
imp 5845 292
imp 5823 5846
+ 5789 5
+ 5794 282
= 5848 5849
* 0 216
+ 5851 5827
+ 5852 5782
* 51 216
+ 5854 5824
+ 5782 5855
+ 5856 5782
+ 5853 5857
+ 5858 279
+ 5855 5786
+ 5786 5852
+ 5861 5786
+ 5860 5862
+ 5863 17
+ 5864 284
= 5859 5865
imp 5866 86
all 5867
imp 5868 86
imp 5869 86
all 5870
imp 5871 86
+ 199 284
= 422 5873
imp 5874 86
all 5875
imp 5876 86
imp 5877 86
all 5878
imp 5879 86
imp 5872 5880
imp 5850 5881
all 5882
+ 5831 5
= 5884 5837
* 0 267
+ 5886 5854
+ 5887 5825
* 51 267
+ 5889 5851
+ 5825 5890
+ 5891 5825
+ 5888 5892
+ 5893 279
+ 5890 5828
+ 5828 5887
+ 5896 5828
+ 5895 5897
+ 5898 17
+ 5899 284
= 5894 5900
imp 5901 86
all 5902
imp 5903 86
imp 5904 86
all 5905
imp 5906 86
= 5619 5873
imp 5908 86
all 5909
imp 5910 86
imp 5911 86
all 5912
imp 5913 86
imp 5907 5914
imp 5885 5915
all 5916
all 5917
+ 5858 5
= 5919 199
* 0 281
+ 5921 5889
+ 5922 5852
* 51 281
+ 5924 5886
+ 5852 5925
+ 5926 5852
+ 5923 5927
+ 5928 279
+ 219 284
= 5929 5930
imp 5931 86
all 5932
imp 5933 86
imp 5934 86
all 5935
imp 5936 86
imp 5937 5914
imp 5920 5938
all 5939
all 5940
all 5941
= 5671 5930
imp 5943 86
all 5944
imp 5945 86
imp 5946 86
all 5947
imp 5948 86
imp 5949 5914
imp 214 5950
all 5951
all 5952
all 5953
all 5954
spec 244 278 1273
spec 5955 5804 5956
spec 5942 5806 5957
spec 5918 400 5958
spec 5883 293 5959
spec 5847 0 5960
+ 5811 216
+ 5818 267
= 5962 5963
+ 5814 1
+ 5820 215
= 5965 5966
+ 216 1
+ 5815 5968
= 5969 5822
imp 5967 5970
imp 5964 5971
+ 5783 267
+ 5791 281
= 5973 5974
+ 5788 1
+ 5793 5
= 5976 5977
+ 267 1
+ 5789 5979
+ 281 5
+ 5794 5981
= 5980 5982
imp 5978 5983
imp 5975 5984
all 5985
+ 5826 281
+ 5833 275
= 5987 5988
+ 5830 1
= 5990 18
+ 281 1
+ 5831 5992
+ 5833 17
+ 275 5
+ 5994 5995
= 5993 5996
imp 5991 5997
imp 5989 5998
all 5999
all 6000
+ 5853 275
+ 5860 420
= 6002 6003
+ 5853 99
+ 275 1
+ 6005 6006
+ 5860 17
+ 420 5
+ 6008 6009
= 6007 6010
imp 249 6011
imp 6004 6012
all 6013
all 6014
all 6015
+ 5888 168
+ 5895 698
= 6017 6018
+ 5888 99
+ 6020 251
+ 5895 17
+ 698 5
+ 6022 6023
= 6021 6024
imp 249 6025
imp 6019 6026
all 6027
all 6028
all 6029
all 6030
+ 5923 168
+ 5925 5855
+ 6033 170
= 6032 6034
+ 5923 99
+ 6036 251
+ 6033 17
+ 6038 254
= 6037 6039
imp 249 6040
imp 6035 6041
all 6042
all 6043
all 6044
all 6045
all 6046
* 0 275
+ 6048 5924
+ 6049 5887
+ 6050 168
= 6051 247
+ 6050 99
+ 6053 251
= 6054 255
imp 249 6055
imp 6052 6056
all 6057
all 6058
all 6059
all 6060
all 6061
all 6062
spec 265 944 1273
spec 6063 950 6064
spec 6047 216 6065
spec 6031 215 6066
spec 6016 954 6067
spec 6001 957 6068
spec 5986 170 6069
spec 5972 168 6070
mp 952 6071 1273
mp 959 6072 1273
mp 5808 5961 6073
* 278 17
+ 630 6075
+ 6076 279
* 278 99
+ 6078 627
+ 6079 0
+ 6080 284
= 6077 6081
imp 6082 86
all 6083
imp 6084 86
imp 6085 86
all 6086
imp 6087 86
+ 942 284
+ 6089 5806
+ 279 48
+ 6091 5804
= 6090 6092
+ 627 279
+ 6094 5821
+ 6075 942
+ 6096 5815
= 6095 6097
+ 5785 6078
+ 6099 279
* 278 168
+ 6101 630
+ 6102 17
+ 6103 284
= 6100 6104
imp 6105 86
all 6106
imp 6107 86
imp 6108 86
all 6109
imp 6110 86
imp 6111 5845
imp 6098 6112
+ 6076 5
+ 6079 5789
= 6114 6115
+ 5780 6101
+ 6117 279
* 278 170
+ 6119 5785
+ 6120 17
+ 6121 284
= 6118 6122
imp 6123 86
all 6124
imp 6125 86
imp 6126 86
all 6127
imp 6128 86
= 5859 5873
imp 6130 86
all 6131
imp 6132 86
imp 6133 86
all 6134
imp 6135 86
imp 6129 6136
imp 6116 6137
all 6138
+ 6099 5
= 6140 6103
+ 5824 6119
+ 6142 279
* 278 215
+ 6144 5780
+ 6145 17
+ 6146 284
= 6143 6147
imp 6148 86
all 6149
imp 6150 86
imp 6151 86
all 6152
imp 6153 86
imp 6154 5914
imp 6141 6155
all 6156
all 6157
+ 6117 5
= 6159 199
+ 5851 6144
+ 6161 279
= 6162 5930
imp 6163 86
all 6164
imp 6165 86
imp 6166 86
all 6167
imp 6168 86
imp 6169 5914
imp 6160 6170
all 6171
all 6172
all 6173
spec 5955 6089 5956
spec 6174 6091 6175
spec 6158 5804 6176
spec 6139 5806 6177
spec 6113 0 6178
= 6095 1
+ 5 173
+ 5 6181
+ 5 6182
+ 1 6183
+ 1 6184
+ 1 6185
= 1 6097
= 6097 1
+ 5 5
+ 5 6189
+ 1 173
+ 1 6191
+ 1 6192
+ 6190 6193
+ 17 17
+ 17 6195
+ 99 168
+ 5 6197
+ 5 6198
+ 5 6199
+ 6196 6200
= 6201 1
+ 1 6182
+ 1 6203
+ 1 6204
+ 5 6205
+ 17 6197
+ 17 6207
+ 5 6208
+ 5 6209
+ 5 6210
+ 17 6211
= 6212 1
+ 5 6204
+ 1 6214
+ 17 6210
+ 5 6216
= 6217 8
= 6216 1
+ 5 6203
+ 1 6220
+ 17 6209
+ 5 6222
= 6223 8
+ 99 8
+ 5 100
= 6225 6226
all 6227
spec 34 5 1273
spec 6228 1 6229
spec 32 6182 6230
refl 6221
law 6232
subst 6224 6220 6184 6231 6233
spec 32 6203 6230
subst 6219 6221 6185 6234 6235
refl 6215
law 6237
subst 6218 6214 6185 6236 6238
spec 32 6204 6230
subst 6213 6215 6186 6239 6240
+ 6189 6193
+ 5 6242
+ 6195 6200
+ 17 6244
= 6245 25
= 6244 1
+ 1 6181
+ 1 6248
+ 1 6249
+ 5 6250
+ 5 6207
+ 5 6252
+ 5 6253
+ 17 6254
= 6255 1
+ 5 6249
+ 1 6257
+ 17 6253
+ 5 6259
= 6260 8
= 6259 1
+ 5 6248
+ 1 6263
+ 17 6252
+ 5 6265
= 6266 8
spec 32 6181 6230
refl 6264
law 6269
subst 6267 6263 6203 6268 6270
spec 32 6248 6230
subst 6262 6264 6204 6271 6272
refl 6258
law 6274
subst 6261 6257 6204 6273 6275
spec 32 6249 6230
subst 6256 6258 6205 6276 6277
+ 5 6193
+ 5 6279
+ 17 6200
+ 17 6281
= 6282 25
= 6281 1
+ 5 6192
+ 1 6285
+ 17 6199
+ 5 6287
= 6288 8
= 6287 1
+ 5 6191
+ 1 6291
+ 17 6198
+ 5 6293
= 6294 8
spec 32 173 6230
refl 6292
law 6297
subst 6295 6291 6248 6296 6298
spec 32 6191 6230
subst 6290 6292 6249 6299 6300
refl 6286
law 6302
subst 6289 6285 6249 6301 6303
spec 32 6192 6230
subst 6284 6286 6250 6304 6305
refl 6280
law 6307
subst 6283 6279 6250 6306 6308
+ 6195 1
+ 17 25
= 6310 6311
= 115 6225
all 6313
spec 23 5 1273
spec 6314 5 6315
spec 6312 6193 6316
subst 6247 6280 6251 6309 6317
subst 6247 6251 6205 6278 6318
refl 6243
law 6320
subst 6246 6242 6205 6319 6321
+ 6196 1
+ 17 6310
= 6323 6324
spec 6314 6189 6315
spec 6325 6193 6326
subst 6202 6243 6206 6322 6327
subst 6202 6206 6186 6241 6328
+ 6190 5804
+ 6196 5815
= 6331 6323
= 5815 1
+ 1 99
+ 1 6334
+ 42 6335
+ 5 99
+ 5 168
+ 5 6338
+ 6337 6339
= 6340 1
+ 17 6335
+ 1 6342
+ 99 6339
+ 5 6344
= 6345 8
= 6344 1
+ 17 6334
+ 1 6348
+ 99 6338
+ 5 6350
= 6351 8
+ 168 8
+ 5 251
= 6353 6354
all 6355
spec 34 17 1273
spec 6356 1 6357
spec 6227 99 6358
refl 6349
law 6360
subst 6352 6348 6191 6359 6361
spec 6227 6334 6358
subst 6347 6349 6192 6362 6363
refl 6343
law 6365
subst 6346 6342 6192 6364 6366
+ 6337 1
= 6368 6226
spec 23 1 1273
spec 22 17 6370
spec 6369 6335 6371
subst 6341 6343 6193 6367 6372
+ 42 954
+ 6337 5814
= 6375 6368
= 5814 1
+ 6334 1
+ 6338 5
= 6379 1
+ 1 100
+ 5 213
= 6382 8
+ 1 168
= 251 6384
spec 15 99 1273
spec 6385 1 6386
refl 6381
law 6388
subst 6383 100 6334 6387 6389
+ 6338 1
= 6391 6354
spec 22 99 6370
spec 6392 1 6393
subst 6380 6381 6335 6390 6394
+ 6334 943
+ 6338 5810
= 6397 6391
= 5810 1
spec 3 1 1273
+ 0 52
+ 0 948
= 6402 2
spec 53 1 1273
refl 6401
law 6405
subst 6403 52 1 6404 6406
+ 1 948
= 5810 6408
spec 49 5 1273
refl 943
law 6411
subst 6409 942 0 6410 6412
subst 6399 6401 2 6407 6413
subst 6399 2 1 6400 6414
refl 6396
law 6416
subst 6398 943 1 6415 6417
+ 1 5810
= 5814 6419
= 5813 1
+ 1 947
+ 5 5812
= 6423 8
= 5812 1
add0 99
law 6426
+ 99 627
+ 168 630
= 6429 251
spec 49 17 1273
refl 6428
law 6432
subst 6430 627 0 6431 6433
+ 1 630
= 5812 6435
spec 53 99 1273
refl 947
law 6438
subst 6436 946 99 6437 6439
subst 6425 6428 613 6434 6440
subst 6425 613 99 6427 6441
refl 6422
law 6443
subst 6424 947 99 6442 6444
+ 1 5812
= 5813 6446
refl 953
law 6448
subst 6447 943 1 6415 6449
subst 6421 6422 6334 6445 6450
refl 954
law 6452
subst 6420 953 6334 6451 6453
subst 6377 6396 6378 6418 6454
subst 6377 6378 6335 6395 6455
refl 6374
law 6457
subst 6376 954 6335 6456 6458
+ 1 5814
= 5815 6460
= 5811 1
= 100 6334
spec 15 17 1273
spec 6463 1 6464
+ 17 943
+ 99 5810
= 6467 100
refl 6466
law 6469
subst 6468 943 1 6415 6470
= 5811 6419
= 5809 1
spec 3 17 1273
+ 0 940
+ 0 946
= 6476 2
spec 53 17 1273
refl 6475
law 6479
subst 6477 940 17 6478 6480
+ 1 946
= 5809 6482
spec 49 99 1273
refl 941
law 6485
subst 6483 630 0 6484 6486
subst 6473 6475 5241 6481 6487
subst 6473 5241 17 6474 6488
refl 944
law 6490
subst 6472 941 17 6489 6491
subst 6462 6466 25 6471 6492
subst 6462 25 42 6465 6493
refl 5804
law 6495
subst 6461 944 42 6494 6496
subst 6333 6374 6336 6459 6497
subst 6333 6336 6193 6373 6498
refl 6330
law 6500
subst 6332 5804 6193 6499 6501
+ 1 5815
= 6097 6503
= 6096 1
+ 6190 0
add0 6190
law 6507
+ 6190 48
+ 6196 942
= 6510 6323
spec 49 1 1273
refl 6509
law 6513
subst 6511 48 0 6512 6514
+ 1 942
= 6096 6516
= 6075 1
* 3234 5
* 3234 17
= 6520 1
* 3233 5
+ 948 6522
* 3233 17
+ 940 6524
= 6525 1
+ 5 6522
+ 17 6524
= 6528 25
= 6524 1
+ 948 948
+ 940 940
= 6532 1
+ 5 948
+ 17 940
= 6535 25
spec 53 5 1273
refl 6534
law 6538
subst 6536 948 5 6537 6539
+ 1 940
= 6532 6541
refl 6531
law 6543
subst 6542 948 5 6537 6544
subst 6533 6534 6189 6540 6545
spec 3315 5 3321
subst 6530 6531 6189 6546 6547
refl 6527
law 6549
subst 6529 6522 6189 6548 6550
+ 1 6524
= 6525 6552
refl 6523
law 6554
subst 6553 948 5 6537 6555
subst 6526 6527 6190 6551 6556
spec 3336 5 3337
subst 6521 6523 6190 6557 6558
* 1 17
= 6075 6560
refl 279
law 6562
subst 6561 278 3234 3577 6563
subst 6518 6519 6190 6559 6564
refl 6091
law 6566
subst 6517 279 6190 6565 6567
subst 6505 6509 6506 6515 6568
subst 6505 6506 6190 6508 6569
refl 6092
law 6571
subst 6504 6091 6190 6570 6572
subst 6188 6330 6194 6502 6573
subst 6188 6194 6186 6329 6574
subst 6187 6092 6186 6575 6572
+ 1 1
+ 1 6577
+ 6578 6183
+ 17 6208
+ 6190 6580
= 6581 1
+ 6577 6183
+ 1 6583
+ 6189 6580
+ 5 6585
= 6586 8
+ 6189 1
+ 5 8
= 6588 6589
spec 22 1 6370
spec 6590 6183 6591
refl 6584
law 6593
subst 6587 6583 6185 6592 6594
+ 6190 1
+ 5 6588
= 6596 6597
spec 22 6577 6370
spec 6598 6183 6599
subst 6582 6584 6186 6595 6600
+ 6578 5806
+ 6190 5821
= 6603 6596
= 5821 1
+ 5 17
+ 5 6606
+ 6337 6607
+ 17 173
+ 169 6609
= 6610 1
+ 99 6607
+ 5 6612
+ 168 6609
+ 17 6614
= 6615 25
= 6614 1
+ 99 6606
+ 5 6618
+ 168 173
+ 17 6620
= 6621 25
= 6620 1
+ 5 199
+ 17 470
= 6625 25
spec 6385 17 6386
refl 6624
law 6628
subst 6626 199 173 6627 6629
+ 168 25
+ 17 251
= 6631 6632
+ 170 8
+ 170 1
+ 5 6635
= 6634 6636
all 6637
spec 34 99 1273
spec 6638 5 6639
spec 6633 17 6640
subst 6623 6624 6181 6630 6641
refl 6619
law 6643
subst 6622 6618 6181 6642 6644
spec 6633 6606 6640
subst 6617 6619 6182 6645 6646
refl 6613
law 6648
subst 6616 6612 6182 6647 6649
+ 169 1
= 6651 6632
spec 6314 99 6315
spec 6652 6607 6653
subst 6611 6613 6183 6650 6654
+ 6337 957
+ 169 5820
= 6657 6651
= 5820 1
+ 6606 5
+ 173 17
= 6661 1
+ 5 18
+ 17 199
= 6664 25
spec 6463 5 6464
refl 6663
law 6667
subst 6665 18 6606 6666 6668
+ 173 1
+ 17 100
= 6670 6671
spec 6314 17 6315
spec 6672 5 6673
subst 6662 6663 6607 6669 6674
+ 6606 949
+ 173 5817
= 6677 6670
= 5817 1
+ 5 0
add0 5
law 6681
+ 5 48
+ 17 942
= 6684 25
refl 6683
law 6686
subst 6685 48 0 6512 6687
= 5817 6516
refl 949
law 6690
subst 6689 948 5 6537 6691
subst 6679 6683 6680 6688 6692
subst 6679 6680 5 6682 6693
refl 6676
law 6695
subst 6678 949 5 6694 6696
+ 1 5817
= 5820 6698
= 5819 1
+ 5 941
+ 17 5809
= 6702 25
refl 6701
law 6704
subst 6703 941 17 6489 6705
+ 1 5809
= 5819 6707
refl 956
law 6709
subst 6708 949 5 6694 6710
subst 6700 6701 6606 6706 6711
refl 957
law 6713
subst 6699 956 6606 6712 6714
subst 6659 6676 6660 6697 6715
subst 6659 6660 6607 6675 6716
refl 6656
law 6718
subst 6658 957 6607 6717 6719
+ 1 5820
= 5821 6721
= 5818 1
spec 6385 5 6386
+ 99 949
+ 168 5817
= 6726 251
refl 6725
law 6728
subst 6727 949 5 6694 6729
= 5818 6698
refl 950
law 6732
subst 6731 947 99 6442 6733
subst 6723 6725 114 6730 6734
subst 6723 114 6337 6724 6735
refl 5806
law 6737
subst 6722 950 6337 6736 6738
subst 6605 6656 6608 6720 6739
subst 6605 6608 6183 6655 6740
refl 6602
law 6742
subst 6604 5806 6183 6741 6743
+ 1 5821
= 6095 6745
= 6094 1
+ 0 6578
spec 3 6578 1273
= 4724 2
= 279 1
= 6519 1
= 6523 1
+ 1 3313
= 6527 8
= 6522 1
= 6531 1
+ 1 52
= 6534 8
refl 6758
law 6760
subst 6759 52 1 6404 6761
= 6531 6408
refl 3314
law 6764
subst 6763 52 1 6404 6765
subst 6757 6758 6577 6762 6766
spec 3315 1 3321
subst 6756 3314 6577 6767 6768
refl 6754
law 6770
subst 6755 3313 6577 6769 6771
+ 1 6522
= 6523 6773
refl 3335
law 6775
subst 6774 52 1 6404 6776
subst 6753 6754 6578 6772 6777
spec 3336 1 3337
subst 6752 3335 6578 6778 6779
= 279 61
refl 284
law 6782
subst 6781 278 3234 3577 6783
subst 6751 3334 6578 6780 6784
refl 878
law 6786
subst 6750 284 6578 6785 6787
+ 1 279
= 6094 6789
refl 6089
law 6791
subst 6790 942 0 6410 6792
subst 6747 878 6748 6788 6793
subst 6747 6748 6578 6749 6794
refl 6090
law 6796
subst 6746 6089 6578 6795 6797
subst 6180 6602 6579 6744 6798
subst 6180 6579 6186 6601 6799
subst 6180 6186 6092 6576 6800
mp 6093 6179 6801
+ 6079 279
+ 6076 0
+ 6804 284
= 6803 6805
imp 6806 86
all 6807
imp 6808 86
imp 6809 86
all 6810
imp 6811 86
+ 6102 279
= 6813 908
imp 6814 86
all 6815
imp 6816 86
imp 6817 86
all 6818
imp 6819 86
+ 6102 0
+ 6821 284
= 877 6822
imp 6823 86
all 6824
imp 6825 86
imp 6826 86
all 6827
imp 6828 86
imp 6820 6829
+ 613 284
= 877 6831
imp 6832 86
all 6833
imp 6834 86
imp 6835 86
all 6836
imp 6837 86
imp 915 6838
all 6839
spec 624 278 1273
spec 6840 6091 6841
spec 6830 6089 6842
+ 6101 627
+ 6844 279
+ 5785 6075
+ 6846 0
+ 6847 284
= 6845 6848
imp 6849 86
all 6850
imp 6851 86
imp 6852 86
all 6853
imp 6854 86
all 6812
spec 642 278 1273
spec 6856 5 6857
spec 6855 1 6858
mp 6812 6843 6859
mp 6088 6802 6860
mp 5803 6074 6861
intro 6862
mp 959 1273 1273
intro 6864
intro 6865
mp 961 1273 6866
intro 6867
dne 6868
mp 959 6863 6869
intro 6870
mp 952 1273 1273
intro 6872
intro 6873
mp 961 1273 6874
intro 6875
dne 6876
mp 952 6871 6877
intro 6878
mp 962 6879 1273
mp 4574 1273 6880
intro 6881
gen 6882
mp 964 1273 6883
intro 6884
dne 6885
mp 5779 1273 6886
intro 6887
gen 6888
mp 967 1273 6889
intro 6890
dne 6891
mp 5770 1273 6892
intro 6893
gen 6894
mp 970 1273 6895
intro 6896
dne 6897
mp 5761 1273 6898
intro 6899
gen 6900
mp 973 1273 6901
intro 6902
dne 6903
intro 6904
gen 6905
gen 6906
gen 6907
gen 6908
mp 989 5752 6909
intro 6910
= 907 878
imp 6912 86
all 6913
imp 6914 86
imp 6915 86
all 6916
imp 6917 86
imp 6918 86
= 907 887
imp 6920 86
all 6921
imp 6922 86
imp 6923 86
all 6924
imp 6925 86
imp 6926 86
= 907 896
imp 6928 86
all 6929
imp 6930 86
imp 6931 86
all 6932
imp 6933 86
imp 6927 6934
imp 6919 6935
+ 277 279
= 6937 908
imp 6938 86
all 6939
imp 6940 86
imp 6941 86
all 6942
imp 6943 86
= 5619 896
imp 6945 86
all 6946
imp 6947 86
imp 6948 86
all 6949
imp 6950 86
= 6937 1007
imp 6952 86
all 6953
imp 6954 86
imp 6955 86
all 6956
imp 6957 86
imp 6958 5712
imp 6951 6959
+ 1 0
= 990 1007
imp 6962 86
all 6963
imp 6964 86
imp 6965 86
all 6966
imp 6967 86
imp 1014 6968
imp 5644 6969
all 6970
spec 5716 5 5717
spec 6971 277 6972
spec 6960 6961 6973
mp 6934 6974 1273
= 4594 908
imp 6976 86
all 6977
imp 6978 86
imp 6979 86
all 6980
imp 6981 86
+ 4575 284
= 6937 6983
imp 6984 86
all 6985
imp 6986 86
imp 6987 86
all 6988
imp 6989 86
imp 4626 6958
imp 6990 6991
= 6937 5620
imp 6993 86
all 6994
imp 6995 86
imp 6996 86
all 6997
imp 6998 86
imp 1014 6958
imp 6999 7000
all 7001
spec 5716 277 5717
spec 7002 4575 7003
spec 6992 6961 7004
= 277 1
= 1 4575
= 4575 1
= 4575 6961
refl 4575
law 7010
subst 7009 277 3233 3374 7011
subst 7008 3558 3233 3562 7012
subst 7007 4575 3233 7013 7011
subst 7006 3233 4575 7014 3374
+ 277 3604
= 7016 896
imp 7017 86
all 7018
imp 7019 86
= 6937 896
imp 7021 86
all 7022
imp 7023 86
imp 7024 86
spec 7025 0 1273
= 7016 7016
spec 7018 0 1273
refl 7016
law 7029
mp 7027 7028 7030
intro 7031
mp 7020 7026 7032
intro 7033
subst 903 277 277 3226 7034
subst 6958 277 4575 7015 7035
mp 6990 7005 7036
+ 604 279
= 7038 6983
imp 7039 86
all 7040
imp 7041 86
imp 7042 86
all 7043
imp 7044 86
+ 613 279
= 7046 1007
imp 7047 86
all 7048
imp 7049 86
imp 7050 86
all 7051
imp 7052 86
imp 7053 6838
spec 5737 6961 5738
spec 7054 4575 7055
+ 199 279
+ 1528 284
= 7057 7058
imp 7059 86
all 7060
imp 7061 86
imp 7062 86
all 7063
imp 7064 86
imp 6934 7065
+ 197 279
= 7067 5873
imp 7068 86
all 7069
imp 7070 86
imp 7071 86
all 7072
imp 7073 86
imp 5627 7074
all 7075
all 7076
spec 211 278 1273
spec 7077 1 7078
spec 7076 277 7079
spec 7066 0 7080
mp 903 7081 1273
mp 7045 7056 7082
mp 6982 7037 7083
mp 6944 6975 7084
mp 915 1273 7085
intro 7086
dne 7087
intro 7088
intro 7089
mp 895 1273 1273
mp 903 7090 7091
mp 937 1273 7092
intro 7093
= 6937 918
imp 7095 86
all 7096
imp 7097 86
imp 7098 86
all 7099
imp 7100 86
+ 1 51
spec 6960 7102 6973
mp 6934 7103 1273
= 4977 918
imp 7105 86
all 7106
imp 7107 86
imp 7108 86
all 7109
imp 7110 86
+ 3233 284
= 6937 7112
imp 7113 86
all 7114
imp 7115 86
imp 7116 86
all 7117
imp 7118 86
imp 5009 6958
imp 7119 7120
spec 7002 3233 7003
spec 7121 7102 7122
subst 6958 277 3233 3374 7035
mp 7119 7123 7124
+ 917 279
= 7126 7112
imp 7127 86
all 7128
imp 7129 86
imp 7130 86
all 7131
imp 7132 86
+ 99 51
+ 7134 279
= 7135 1007
imp 7136 86
all 7137
imp 7138 86
imp 7139 86
all 7140
imp 7141 86
+ 7134 284
= 877 7143
imp 7144 86
all 7145
imp 7146 86
imp 7147 86
all 7148
imp 7149 86
imp 7142 7150
spec 5737 7102 5738
spec 7151 3233 7152
+ 4858 284
= 7057 7154
imp 7155 86
all 7156
imp 7157 86
imp 7158 86
all 7159
imp 7160 86
imp 6926 7161
spec 7076 51 7079
spec 7162 51 7163
mp 894 7164 1273
mp 7133 7153 7165
mp 7111 7125 7166
mp 7101 7104 7167
mp 925 1273 7168
intro 7169
dne 7170
intro 7171
intro 7172
mp 937 1273 7173
intro 7174
mp 895 7094 7175
intro 7176
dne 7177
intro 7178
mp 886 1273 1273
mp 904 7179 7180
mp 937 1273 7181
intro 7182
= 6937 928
imp 7184 86
all 7185
imp 7186 86
imp 7187 86
all 7188
imp 7189 86
+ 1 277
spec 6960 7191 6973
mp 6934 7192 1273
= 5195 928
imp 7194 86
all 7195
imp 7196 86
imp 7197 86
all 7198
imp 7199 86
+ 5176 284
= 6937 7201
imp 7202 86
all 7203
imp 7204 86
imp 7205 86
all 7206
imp 7207 86
imp 5227 6958
imp 7208 7209
spec 7002 5176 7003
spec 7210 7191 7211
= 1 5176
= 5176 1
+ 0 3233
spec 3 3233 1273
= 5176 2
refl 5176
law 7218
subst 7217 277 3233 3374 7219
subst 7214 7215 3233 7216 7220
subst 7213 5176 3233 7221 7219
subst 7006 3233 5176 7222 3374
subst 6958 277 5176 7223 7035
mp 7208 7212 7224
+ 927 279
= 7226 7201
imp 7227 86
all 7228
imp 7229 86
imp 7230 86
all 7231
imp 7232 86
+ 99 277
+ 7234 279
= 7235 1007
imp 7236 86
all 7237
imp 7238 86
imp 7239 86
all 7240
imp 7241 86
+ 7234 284
= 877 7243
imp 7244 86
all 7245
imp 7246 86
imp 7247 86
all 7248
imp 7249 86
imp 7242 7250
spec 5737 7191 5738
spec 7251 5176 7252
+ 5241 284
= 7057 7254
imp 7255 86
all 7256
imp 7257 86
imp 7258 86
all 7259
imp 7260 86
imp 6918 7261
spec 7076 0 7079
spec 7262 277 7263
mp 885 7264 1273
mp 7233 7253 7265
mp 7200 7225 7266
mp 7190 7193 7267
intro 7268
intro 7269
mp 937 1273 7270
intro 7271
mp 886 7183 7272
intro 7273
dne 7274
intro 7275
spec 905 1 1273
mp 905 7276 7277
intro 7278
mp 6927 1273 1273
mp 6934 7279 7280
mp 937 1273 7281
intro 7282
= 4535 928
imp 7284 86
all 7285
imp 7286 86
imp 7287 86
all 7288
imp 7289 86
= 5619 887
imp 7291 86
all 7292
imp 7293 86
imp 7294 86
all 7295
imp 7296 86
= 4535 1007
imp 7298 86
all 7299
imp 7300 86
imp 7301 86
all 7302
imp 7303 86
imp 7304 5712
imp 7297 7305
spec 6971 51 6972
spec 7306 7191 7307
mp 6926 7308 1273
= 1399 928
imp 7310 86
all 7311
imp 7312 86
imp 7313 86
all 7314
imp 7315 86
+ 1380 284
= 4535 7317
imp 7318 86
all 7319
imp 7320 86
imp 7321 86
all 7322
imp 7323 86
imp 1434 7304
imp 7324 7325
= 4535 5620
imp 7327 86
all 7328
imp 7329 86
imp 7330 86
all 7331
imp 7332 86
imp 1014 7304
imp 7333 7334
all 7335
spec 5716 51 5717
spec 7336 1380 7337
spec 7326 7191 7338
= 1 1380
= 1380 1
+ 3233 277
= 7342 3245
refl 7342
law 7344
subst 7343 277 3233 3374 7345
= 1380 7191
refl 1380
law 7348
subst 7347 277 3233 3374 7349
subst 7341 7342 3271 7346 7350
subst 7341 3271 3235 3272 7351
subst 7340 1380 3235 7352 7349
subst 3536 3235 1380 7353 3582
+ 3227 284
= 877 7355
imp 7356 86
all 7357
imp 7358 86
imp 7359 86
all 7360
imp 7361 86
* 278 51
+ 51 7363
= 7364 7355
imp 7365 86
all 7366
imp 7367 86
= 4535 7355
imp 7369 86
all 7370
imp 7371 86
imp 7372 86
spec 7373 51 1273
+ 3227 3604
= 7364 7375
spec 7366 0 1273
= 7364 1
= 1 7375
= 7375 1
+ 3235 3604
= 7381 3432
refl 7381
law 7383
subst 7382 3604 0 3664 7384
= 7375 3668
refl 7375
law 7387
subst 7386 3227 3235 3582 7388
subst 7380 7381 3521 7385 7389
subst 7380 3521 3235 3525 7390
subst 7379 7375 3235 7391 7388
= 7364 814
= 7363 1
* 3234 51
= 7395 1
* 3233 51
+ 3278 7397
= 7398 1
+ 51 7397
= 7400 814
= 7397 1
spec 3315 51 3321
subst 7402 3279 3233 3292 7403
refl 7400
law 7405
subst 7401 7397 3233 7404 7406
+ 1 7397
= 7398 7408
refl 7398
law 7410
subst 7409 3278 51 3283 7411
subst 7399 7400 3234 7407 7412
spec 3336 51 3337
subst 7396 7398 3234 7413 7414
= 7363 4523
refl 7363
law 7417
subst 7416 278 3234 3577 7418
subst 7394 7395 3234 7415 7419
refl 7364
law 7421
subst 7393 7363 3234 7420 7422
subst 7378 3235 7375 7392 7423
mp 7376 7377 7424
intro 7425
mp 7368 7374 7426
intro 7427
subst 7362 51 51 4520 7428
subst 7304 3227 1380 7354 7429
mp 7324 7339 7430
= 7226 7317
imp 7432 86
all 7433
imp 7434 86
imp 7435 86
all 7436
imp 7437 86
spec 7251 1380 7252
spec 7066 277 7080
mp 903 7440 1273
mp 7438 7439 7441
mp 7316 7431 7442
mp 7290 7309 7443
intro 7444
intro 7445
intro 7446
mp 903 7447 7091
mp 937 1273 7448
intro 7449
= 4535 908
imp 7451 86
all 7452
imp 7453 86
imp 7454 86
all 7455
imp 7456 86
spec 7306 6961 7307
mp 6926 7458 1273
= 5077 908
imp 7460 86
all 7461
imp 7462 86
imp 7463 86
all 7464
imp 7465 86
+ 3361 284
= 4535 7467
imp 7468 86
all 7469
imp 7470 86
imp 7471 86
all 7472
imp 7473 86
imp 5109 7304
imp 7474 7475
spec 7336 3361 7337
spec 7476 6961 7477
= 1 3361
refl 3361
law 7480
subst 7479 3361 51 3365 7481
subst 894 51 51 4520 4549
subst 7304 51 3361 7482 7483
mp 7474 7478 7484
= 7038 7467
imp 7486 86
all 7487
imp 7488 86
imp 7489 86
all 7490
imp 7491 86
spec 7054 3361 7055
spec 7162 0 7163
mp 894 7494 1273
mp 7492 7493 7495
mp 7466 7485 7496
mp 7457 7459 7497
mp 915 1273 7498
intro 7499
dne 7500
intro 7501
mp 937 1273 7502
intro 7503
mp 895 7450 7504
intro 7505
dne 7506
intro 7507
mp 904 7508 7180
mp 937 1273 7509
intro 7510
= 4535 918
imp 7512 86
all 7513
imp 7514 86
imp 7515 86
all 7516
imp 7517 86
spec 7306 7102 7307
mp 6926 7519 1273
= 5361 918
imp 7521 86
all 7522
imp 7523 86
imp 7524 86
all 7525
imp 7526 86
+ 5342 284
= 4535 7528
imp 7529 86
all 7530
imp 7531 86
imp 7532 86
all 7533
imp 7534 86
imp 5393 7304
imp 7535 7536
spec 7336 5342 7337
spec 7537 7102 7538
= 1 5342
spec 3 51 1273
refl 5342
law 7542
subst 7540 5342 51 7541 7543
subst 7304 51 5342 7544 7483
mp 7535 7539 7545
= 7126 7528
imp 7547 86
all 7548
imp 7549 86
imp 7550 86
all 7551
imp 7552 86
spec 7151 5342 7152
spec 7262 51 7263
mp 885 7555 1273
mp 7553 7554 7556
mp 7527 7546 7557
mp 7518 7520 7558
mp 925 1273 7559
intro 7560
dne 7561
intro 7562
intro 7563
mp 937 1273 7564
intro 7565
mp 886 7511 7566
intro 7567
dne 7568
intro 7569
mp 905 7570 7277
mp 937 1273 7571
intro 7572
mp 6927 7283 7573
intro 7574
dne 7575
intro 7576
mp 6919 1273 1273
mp 6935 7577 7578
mp 937 1273 7579
intro 7580
= 4724 918
imp 7582 86
all 7583
imp 7584 86
imp 7585 86
all 7586
imp 7587 86
= 5619 878
imp 7589 86
all 7590
imp 7591 86
imp 7592 86
all 7593
imp 7594 86
= 4724 1007
imp 7596 86
all 7597
imp 7598 86
imp 7599 86
all 7600
imp 7601 86
imp 7602 5712
imp 7595 7603
spec 6971 0 6972
spec 7604 7102 7605
mp 6918 7606 1273
= 4407 918
imp 7608 86
all 7609
imp 7610 86
imp 7611 86
all 7612
imp 7613 86
+ 4388 284
= 4724 7615
imp 7616 86
all 7617
imp 7618 86
imp 7619 86
all 7620
imp 7621 86
imp 4439 7602
imp 7622 7623
= 4724 5620
imp 7625 86
all 7626
imp 7627 86
imp 7628 86
all 7629
imp 7630 86
imp 1014 7602
imp 7631 7632
all 7633
spec 5716 0 5717
spec 7634 4388 7635
spec 7624 7102 7636
= 1 4388
= 4388 1
= 4388 7102
refl 4388
law 7641
subst 7640 277 3233 3374 7642
subst 7639 3416 3234 3419 7643
subst 7638 4388 3234 7644 7642
subst 3554 3234 4388 7645 3577
+ 278 284
= 877 7647
imp 7648 86
all 7649
imp 7650 86
imp 7651 86
all 7652
imp 7653 86
+ 0 7363
= 7655 7647
imp 7656 86
all 7657
imp 7658 86
= 4724 7647
imp 7660 86
all 7661
imp 7662 86
imp 7663 86
spec 7664 51 1273
+ 278 3604
= 7655 7666
spec 7657 0 1273
= 7655 1
= 1 7666
= 7666 1
+ 3234 3604
= 7672 3423
refl 7672
law 7674
subst 7673 3604 0 3664 7675
= 7666 3668
refl 7666
law 7678
subst 7677 278 3234 3577 7679
subst 7671 7672 3539 7676 7680
subst 7671 3539 3234 3543 7681
subst 7670 7666 3234 7682 7679
+ 0 3234
spec 3 3234 1273
= 7655 2
refl 7655
law 7687
subst 7686 7363 3234 7420 7688
subst 7669 7684 3234 7685 7689
subst 7669 3234 7666 7683 7690
mp 7667 7668 7691
intro 7692
mp 7659 7665 7693
intro 7694
subst 7654 0 0 4708 7695
subst 7602 278 4388 7646 7696
mp 7622 7637 7697
= 7126 7615
imp 7699 86
all 7700
imp 7701 86
imp 7702 86
all 7703
imp 7704 86
spec 7151 4388 7152
spec 7066 51 7080
mp 903 7707 1273
mp 7705 7706 7708
mp 7614 7698 7709
mp 7588 7607 7710
mp 925 1273 7711
intro 7712
dne 7713
intro 7714
intro 7715
intro 7716
mp 903 7717 7091
mp 937 1273 7718
intro 7719
= 4724 928
imp 7721 86
all 7722
imp 7723 86
imp 7724 86
all 7725
imp 7726 86
spec 7604 7191 7605
mp 6918 7728 1273
= 4812 928
imp 7730 86
all 7731
imp 7732 86
imp 7733 86
all 7734
imp 7735 86
+ 4793 284
= 4724 7737
imp 7738 86
all 7739
imp 7740 86
imp 7741 86
all 7742
imp 7743 86
imp 4844 7602
imp 7744 7745
spec 7634 4793 7635
spec 7746 7191 7747
= 1 4793
= 4793 814
refl 4793
law 7751
subst 7750 277 3233 3374 7752
subst 7749 4793 3234 7753 7752
subst 3554 3234 4793 7754 3577
subst 7602 278 4793 7755 7696
mp 7744 7748 7756
= 7226 7737
imp 7758 86
all 7759
imp 7760 86
imp 7761 86
all 7762
imp 7763 86
spec 7251 4793 7252
spec 7162 277 7163
mp 894 7766 1273
mp 7764 7765 7767
mp 7736 7757 7768
mp 7727 7729 7769
intro 7770
intro 7771
mp 937 1273 7772
intro 7773
mp 895 7720 7774
intro 7775
dne 7776
intro 7777
mp 904 7778 7180
mp 937 1273 7779
intro 7780
= 4724 908
imp 7782 86
all 7783
imp 7784 86
imp 7785 86
all 7786
imp 7787 86
spec 7604 6961 7605
mp 6918 7789 1273
= 5462 908
imp 7791 86
all 7792
imp 7793 86
imp 7794 86
all 7795
imp 7796 86
+ 5443 284
= 4724 7798
imp 7799 86
all 7800
imp 7801 86
imp 7802 86
all 7803
imp 7804 86
imp 5494 7602
imp 7805 7806
spec 7634 5443 7635
spec 7807 6961 7808
= 1 5443
add0 0
law 7811
refl 5443
law 7813
subst 7810 5443 0 7812 7814
subst 885 0 0 4708 4738
subst 7602 0 5443 7815 7816
mp 7805 7809 7817
= 7038 7798
imp 7819 86
all 7820
imp 7821 86
imp 7822 86
all 7823
imp 7824 86
spec 7054 5443 7055
spec 7262 0 7263
mp 885 7827 1273
mp 7825 7826 7828
mp 7797 7818 7829
mp 7788 7790 7830
mp 915 1273 7831
intro 7832
dne 7833
intro 7834
mp 937 1273 7835
intro 7836
mp 886 7781 7837
intro 7838
dne 7839
intro 7840
mp 905 7841 7277
mp 937 1273 7842
intro 7843
mp 6919 7581 7844
intro 7845
dne 7846
intro 7847
spec 905 5 1273
mp 6936 7848 7849
gen 7850
gen 7851
mp 939 6911 7852
intro 7853
+ 279 1
= 7855 17
imp 7856 86
imp 869 7857
imp 7858 86
imp 7859 86
all 7860
imp 7861 86
imp 7862 86
all 7863
= 814 278
imp 7865 86
all 7866
imp 7867 86
spec 861 1 1273
spec 860 278 7869
= 4793 278
spec 7866 277 1273
= 4793 1
= 1 278
subst 7874 278 3234 3577 3574
subst 7873 3234 278 7875 7753
mp 7871 7872 7876
intro 7877
mp 7868 7870 7878
imp 7595 86
imp 7297 86
imp 7881 6951
imp 7880 7882
+ 99 3604
= 7884 896
imp 7885 86
all 7886
imp 7887 86
spec 6949 0 1273
+ 17 3604
= 7890 6937
spec 7886 5 1273
= 7884 1
= 99 1
+ 6075 5
= 7895 1
+ 279 277
+ 6075 277
= 7898 1
+ 51 6190
+ 51 7900
+ 277 6075
= 1 7902
= 7902 1
+ 3233 6190
spec 3247 6190 3254
+ 3233 6075
= 7907 3245
refl 4977
law 7909
subst 7908 279 6190 6565 7910
+ 1 6075
= 7902 7912
refl 6937
law 7914
subst 7913 277 3233 3374 7915
subst 7904 4977 7905 7911 7916
subst 7904 7905 7901 7906 7917
subst 7903 6937 7901 7918 7915
+ 6190 3233
+ 6196 3233
= 7921 1
+ 51 6189
+ 51 7923
+ 5 7924
+ 51 6195
+ 51 7926
+ 17 7927
= 7928 1
+ 5 7923
+ 51 7930
+ 17 7926
+ 51 7932
= 7933 814
+ 17 814
+ 51 25
= 7935 7936
spec 6228 51 6229
spec 7937 6189 7938
refl 7931
law 7940
subst 7934 7930 7900 7939 7941
spec 7937 7923 7938
subst 7929 7931 7901 7942 7943
+ 6189 3233
+ 5 7945
+ 6195 3233
+ 17 7947
= 7948 25
= 7947 1
+ 51 3248
+ 5 7951
+ 51 4858
+ 17 7953
= 7954 1
+ 5 3248
+ 51 7956
+ 17 4858
+ 51 7958
= 7959 814
spec 7937 5 7938
refl 7957
law 7962
subst 7960 7956 7923 7961 7963
spec 7937 3248 7938
subst 7955 7957 7924 7964 7965
+ 5 3233
+ 5 7967
+ 17 3233
+ 17 7969
= 7970 25
= 7969 1
+ 5 51
+ 51 7973
+ 51 917
= 7975 814
= 25 42
spec 15 5 1273
spec 7977 51 7978
refl 7974
law 7980
subst 7976 7973 3248 7979 7981
spec 7937 51 7938
subst 7972 7974 7951 7982 7983
refl 7968
law 7985
subst 7971 7967 7951 7984 7986
spec 6312 3233 6316
subst 7950 7968 7952 7987 7988
subst 7950 7952 7924 7966 7989
refl 7946
law 7991
subst 7949 7945 7924 7990 7992
spec 6325 3233 6326
subst 7922 7946 7925 7993 7994
subst 7922 7925 7901 7944 7995
+ 6190 277
+ 6196 277
= 7998 6323
refl 7997
law 8000
subst 7999 277 3233 3374 8001
= 7898 7191
refl 7897
law 8004
subst 8003 279 6190 6565 8005
subst 7899 7997 7920 8002 8006
subst 7899 7920 7901 7996 8007
subst 7899 7901 6937 7919 8008
+ 6075 1
= 8010 7898
= 1 5
refl 1
law 8013
subst 8012 1 277 1273 8014
subst 8011 277 1 8015 8005
subst 7896 7897 6937 8009 8016
= 1 7895
refl 7855
law 8019
subst 8018 7855 17 1273 8020
subst 7894 7855 6937 8017 8021
add0 17
law 8023
= 7884 100
refl 7890
law 8026
subst 8025 3604 0 3664 8027
subst 7893 604 17 8024 8028
subst 7893 17 6937 8022 8029
mp 7891 7892 8030
intro 8031
mp 7888 7889 8032
intro 8033
intro 8034
intro 8035
intro 8036
mp 871 1273 1273
mp 872 8037 8038
mp 7883 1273 8039
intro 8040
= 7884 887
imp 8042 86
all 8043
imp 8044 86
spec 7295 0 1273
= 7890 4535
spec 8043 5 1273
+ 279 51
+ 6075 51
= 8050 1
+ 51 6075
= 1 8052
= 8052 814
refl 4535
law 8055
subst 8054 279 6190 6565 8056
subst 8053 4535 7900 8057 8056
+ 6190 51
+ 6196 51
= 8060 1
+ 6189 51
+ 5 8062
+ 6195 51
+ 17 8064
= 8065 25
= 8064 1
+ 5 7973
+ 17 917
= 8069 25
refl 8068
law 8071
subst 8070 7973 3248 7979 8072
spec 6312 51 6316
subst 8067 8068 7956 8073 8074
subst 8067 7956 7923 7961 8075
refl 8063
law 8077
subst 8066 8062 7923 8076 8078
spec 6325 51 6326
subst 8061 8063 7930 8079 8080
subst 8061 7930 7900 7939 8081
= 8050 7102
refl 8049
law 8084
subst 8083 279 6190 6565 8085
subst 8051 8059 7900 8082 8086
subst 8051 7900 4535 8058 8087
= 8010 8050
subst 8012 1 51 1273 8014
subst 8089 51 1 8090 8085
subst 7896 8049 4535 8088 8091
subst 7894 7855 4535 8092 8021
subst 7893 17 4535 8093 8029
mp 8047 8048 8094
intro 8095
mp 8045 8046 8096
intro 8097
mp 7297 1273 8098
intro 8099
dne 8100
intro 8101
intro 8102
mp 7883 1273 8103
intro 8104
mp 871 8041 8105
intro 8106
dne 8107
intro 8108
mp 148 1273 1273
mp 873 8109 8110
mp 7883 1273 8111
intro 8112
= 7884 878
imp 8114 86
all 8115
imp 8116 86
spec 7593 0 1273
= 7890 4724
spec 8115 5 1273
+ 279 0
+ 6075 0
= 8122 1
+ 0 6075
= 1 8124
= 8124 1
+ 0 6190
spec 3 6190 1273
= 8124 2
refl 4724
law 8130
subst 8129 279 6190 6565 8131
subst 8126 8127 6190 8128 8132
subst 8125 4724 6190 8133 8131
= 8122 6961
refl 8121
law 8136
subst 8135 279 6190 6565 8137
subst 8123 6506 6190 6508 8138
subst 8123 6190 4724 8134 8139
= 8010 8122
subst 8012 1 0 1273 8014
subst 8141 0 1 8142 8137
subst 7896 8121 4724 8140 8143
subst 7894 7855 4724 8144 8021
subst 7893 17 4724 8145 8029
mp 8119 8120 8146
intro 8147
mp 8117 8118 8148
intro 8149
mp 7595 1273 8150
intro 8151
dne 8152
intro 8153
mp 7883 1273 8154
intro 8155
mp 148 8113 8156
intro 8157
dne 8158
intro 8159
spec 875 1 1273
mp 869 8161 1273
mp 874 8160 8162
intro 8163
mp 7856 1273 1273
intro 8165
intro 8166
mp 7858 1273 8167
intro 8168
dne 8169
mp 7856 8164 8170
intro 8171
mp 869 1273 1273
intro 8173
intro 8174
mp 7858 1273 8175
intro 8176
dne 8177
mp 869 8172 8178
intro 8179
mp 7859 8180 1273
mp 7883 1273 8181
intro 8182
gen 8183
mp 7861 1273 8184
intro 8185
dne 8186
mp 6936 1273 8187
intro 8188
gen 8189
mp 7864 7879 8190
intro 8191
dne 8192
gen 8193
mp 906 7854 8194
intro 8195
+ 277 1
= 8197 5
imp 8198 86
all 8199
imp 8200 86
= 8 277
imp 8202 86
all 8203
imp 8204 86
spec 166 1 1273
spec 165 277 8206
spec 864 1 1273
spec 863 277 8208
mp 869 8209 1273
mp 8205 8207 8210
= 51 1
imp 8212 86
imp 8213 8201
imp 818 8214
spec 158 51 1273
spec 8215 1 8216
= 0 1
imp 8218 86
imp 8219 818
imp 89 8220
spec 158 0 1273
spec 8221 1 8222
spec 89 1 1273
mp 89 8223 8224
subst 147 0 1 1273 4708
mp 147 1273 8226
intro 8227
mp 8219 8225 8228
mp 818 8217 8229
subst 870 51 1 1273 4520
mp 870 1273 8231
intro 8232
mp 8213 8230 8233
mp 8201 8211 8234
intro 8235
intro 8236
mp 874 1273 8237
intro 8238
mp 870 1273 1273
intro 8240
dne 8241
intro 8242
intro 8243
mp 874 1273 8244
intro 8245
mp 871 8239 8246
intro 8247
dne 8248
mp 874 1273 8249
intro 8250
mp 147 1273 1273
intro 8252
dne 8253
intro 8254
mp 874 1273 8255
intro 8256
mp 148 8251 8257
intro 8258
dne 8259
intro 8260
gen 8261
mp 876 8196 8262
intro 8263
+ 917 1
= 8265 7973
imp 8266 86
all 8267
imp 8268 86
+ 213 1
= 8270 18
imp 8271 86
all 8272
imp 8273 86
= 251 17
imp 8275 86
all 8276
imp 8277 86
imp 8274 8278
all 8279
spec 122 5 1273
spec 8280 1 8281
spec 120 51 8282
= 125 7973
imp 8284 86
all 8285
imp 8286 86
= 8265 124
imp 8288 86
all 8289
imp 8290 86
+ 7134 1
= 8292 826
imp 8293 86
all 8294
imp 8295 86
+ 826 1
= 8297 5
imp 8298 86
all 8299
imp 8300 86
= 8292 5
imp 8302 86
all 8303
imp 8304 86
imp 8301 8305
imp 8296 8306
+ 168 51
+ 8308 1
= 8309 17
imp 8310 86
all 8311
imp 8312 86
= 8309 5
imp 8314 86
all 8315
imp 8316 86
imp 95 8317
imp 8313 8318
all 8319
spec 112 7973 1273
spec 8320 6 8321
spec 8307 7102 8322
= 7973 6
= 917 1
imp 8325 8305
spec 97 7973 1273
spec 8326 6 8327
= 1 124
= 124 1
= 1 917
s 6680
s 604
= 8333 149
refl 8332
law 8335
subst 8334 6680 5 6682 8336
addS 5 0
law 8338
subst 8325 8332 6 8337 8339
refl 7973
law 8341
subst 8331 7973 6 8340 8342
subst 8330 7973 3248 7979 8343
refl 6
law 8345
subst 8329 6 3248 8344 8346
subst 8325 3248 6 8347 7979
mp 8324 8328 8348
mp 8291 8323 8349
= 7 7973
imp 8351 86
all 8352
imp 8353 86
= 8297 124
imp 8355 86
all 8356
imp 8357 86
imp 142 8301
imp 8358 8359
s 168
+ 8361 1
= 8362 17
imp 8363 86
all 8364
imp 8365 86
= 8362 5
imp 8367 86
all 8368
imp 8369 86
imp 95 8370
imp 8366 8371
all 8372
spec 112 6 1273
spec 8373 149 8374
spec 8360 7102 8375
mp 129 8376 1273
= 149 7102
= 6 1
imp 8379 142
spec 97 149 1273
spec 8380 7102 8381
= 1 7973
spec 15 1 1273
spec 14 51 8384
refl 7102
law 8386
subst 8383 7102 814 8385 8387
= 7973 1
s 6961
= 8332 149
add0 1
law 8392
refl 8390
law 8394
subst 8391 6961 1 8393 8395
addS 1 0
law 8397
subst 8389 8390 149 8396 8398
subst 8383 7102 149 8399 8387
subst 8379 7102 814 8385 8400
subst 8379 814 7102 8388 8401
mp 8378 8382 8402
mp 8354 8377 8403
mp 8287 8350 8404
mp 8269 8283 8405
intro 8406
gen 8407
gen 8408
mp 865 8264 8409
intro 8410
spec 819 1 1273
mp 818 8412 1273
= 7 168
imp 8414 86
all 8415
imp 8416 86
+ 542 1
= 8418 168
imp 8419 86
imp 8417 8420
imp 8421 86
imp 8422 86
all 8423
imp 8424 86
imp 8425 86
all 8426
imp 8427 86
= 849 170
imp 8429 86
imp 848 8430
imp 8431 86
imp 8432 86
all 8433
imp 8434 86
imp 8435 86
all 8436
imp 8437 86
= 1 17
refl 5
law 8440
subst 8439 5 149 1273 8441
= 7 124
imp 8443 86
all 8444
imp 8445 86
* 124 1
+ 8447 5
= 8448 168
imp 8449 86
all 8450
imp 8451 86
imp 8452 86
imp 8446 8453
imp 8454 86
imp 8455 86
all 8456
spec 843 1 1273
spec 842 17 8458
= 7 8361
imp 8460 86
all 8461
imp 8462 86
* 826 5
+ 8464 1
= 8465 170
imp 8466 86
imp 8463 8467
imp 8468 86
imp 8469 86
all 8470
imp 8471 86
imp 8472 86
all 8473
imp 8474 86
s 170
= 7 8476
imp 8477 86
all 8478
imp 8479 86
* 8361 5
+ 8481 1
= 8482 215
imp 8483 86
imp 8480 8484
imp 8485 86
imp 8486 86
all 8487
imp 8488 86
imp 8489 86
all 8490
imp 8491 86
spec 8490 1 1273
= 125 826
imp 8494 86
all 8495
imp 8496 86
imp 8497 8450
imp 8498 86
spec 8470 5 1273
mp 8497 1273 1273
mp 8449 8501 1273
intro 8502
mp 8499 8500 8503
intro 8504
mp 8472 8493 8505
intro 8506
mp 8492 1273 8507
intro 8508
gen 8509
mp 8451 1273 8510
intro 8511
dne 8512
intro 8513
mp 8452 1273 1273
intro 8515
intro 8516
mp 8454 1273 8517
intro 8518
dne 8519
mp 8452 8514 8520
intro 8521
mp 8446 1273 1273
intro 8523
intro 8524
mp 8454 1273 8525
intro 8526
dne 8527
mp 8446 8522 8528
intro 8529
mp 8455 8530 1273
mp 8475 1273 8531
intro 8532
gen 8533
mp 8457 8459 8534
intro 8535
dne 8536
subst 8438 149 5 8442 8537
mp 8428 1273 8538
intro 8539
gen 8540
mp 152 8413 8541
intro 8542
dne 8543
intro 8544
gen 8545
gen 8546
mp 862 8411 8547
intro 8548
= 832 124
imp 8550 86
all 8551
imp 8552 86
imp 8553 86
imp 830 8554
imp 8555 86
imp 8556 86
all 8557
imp 8558 86
imp 842 8559
all 8560
= 8448 0
imp 8562 86
all 8563
imp 8564 86
imp 8565 86
imp 8446 8566
imp 8567 86
imp 8568 86
all 8569
imp 8570 86
ind 842
+ 55 0
= 8573 0
imp 8574 86
all 8575
imp 8576 86
imp 8577 86
imp 824 8578
imp 8579 86
spec 8569 0 1273
spec 824 1 1273
mp 824 1273 8582
* 149 0
+ 8584 0
= 8585 0
spec 8575 0 1273
* 6 0
+ 8588 0
= 8589 1
mul0 149
law 8591
add0 8584
law 8593
subst 8590 8584 0 8592 8594
mp 8586 8587 8595
intro 8596
mp 8577 8583 8597
intro 8598
mp 8580 8581 8599
intro 8600
mp 8571 8572 8601
* 8361 1
+ 8603 5
= 8604 826
imp 8605 86
all 8606
imp 8607 86
imp 8608 86
imp 8463 8609
imp 8610 86
imp 8611 86
all 8612
imp 8613 86
mp 836 1273 1273
intro 8615
intro 8616
mp 838 1273 8617
intro 8618
dne 8619
* 8476 1
+ 8621 5
= 8622 8361
imp 8623 86
all 8624
imp 8625 86
imp 8626 86
imp 8480 8627
imp 8628 86
imp 8629 86
all 8630
imp 8631 86
= 6 826
imp 8633 86
s 124
+ 8635 1
= 8636 8361
imp 8637 86
all 8638
imp 8639 86
+ 8603 124
= 8641 826
imp 8642 86
all 8643
imp 8644 86
imp 8645 86
imp 8640 8646
imp 8647 86
spec 8630 6 1273
= 125 8361
imp 8650 86
all 8651
imp 8652 86
imp 8330 86
s 826
+ 8655 1
= 8656 5
imp 8657 86
all 8658
imp 8659 86
imp 8654 8660
imp 8301 8661
spec 158 6 1273
spec 8662 826 8663
mp 8653 8664 1273
mp 8634 8665 1273
mp 8640 1273 8666
+ 831 6
= 8668 124
spec 8643 1 1273
+ 8481 124
= 8671 1
s 832
+ 8481 17
s 8674
= 8675 149
refl 8673
law 8677
subst 8676 832 17 1273 8678
addS 831 5
law 8680
subst 8672 8673 124 8679 8681
mp 8669 8670 8682
intro 8683
mp 8645 8667 8684
intro 8685
mp 8648 8649 8686
intro 8687
mp 8632 1273 8688
intro 8689
= 814 8361
imp 8691 86
all 8692
imp 8693 86
+ 8603 0
= 8695 826
imp 8696 86
all 8697
imp 8698 86
imp 8699 86
imp 8694 8700
imp 8701 86
spec 8630 0 1273
spec 824 99 1273
mp 8694 1273 8704
* 826 149
+ 8706 0
= 8707 124
spec 8697 149 1273
* 8361 6
+ 8710 0
= 8711 1
+ 831 826
+ 8481 8361
= 8714 1
+ 61 1
+ 61 124
= 8716 8717
= 1 8361
subst 8329 6 826 1273 8346
refl 826
law 8721
subst 8719 826 6 8720 8722
+ 55 6
refl 8724
law 8725
subst 8718 6 826 8723 8726
subst 8715 8668 124 8682 8727
mulS 826 1
law 8729
add0 8706
law 8731
subst 8712 8706 8713 8730 8732
subst 8712 8713 124 8728 8733
mp 8708 8709 8734
intro 8735
mp 8699 8705 8736
intro 8737
mp 8702 8703 8738
intro 8739
mp 8632 1273 8740
intro 8741
mp 8634 8690 8742
intro 8743
dne 8744
mp 8632 1273 8745
intro 8746
gen 8747
mp 835 8620 8748
intro 8749
dne 8750
intro 8751
mp 830 1273 1273
intro 8753
intro 8754
mp 838 1273 8755
intro 8756
dne 8757
mp 830 8752 8758
mp 8614 1273 8759
intro 8760
gen 8761
mp 841 1273 8762
intro 8763
dne 8764
intro 8765
gen 8766
mp 8561 8602 8767
gen 8768
mp 844 8549 8769
intro 8770
imp 89 824
spec 131 0 1273
spec 8772 1 8773
mp 89 8774 8224
gen 8775
mp 825 8771 8776
intro 8777
spec 154 1 1273
imp 818 8219
spec 145 0 1273
spec 8780 1 8781
mp 818 8782 1273
mp 8218 8783 8142
intro 8784
mp 148 8779 8785
intro 8786
gen 8787
mp 820 8778 8788
intro 8789
* 99 99
* 8791 99
+ 293 8792
+ 8793 284
= 432 8794
imp 8795 86
all 8796
imp 8797 86
imp 8798 86
all 8799
imp 8800 86
* 168 168
* 8802 168
+ 400 8803
+ 8804 284
= 1871 8805
imp 8806 86
all 8807
imp 8808 86
imp 8809 86
all 8810
imp 8811 86
* 170 170
* 8813 170
+ 1365 8814
+ 8815 284
= 1364 8816
imp 8817 86
all 8818
imp 8819 86
imp 8820 86
all 8821
imp 8822 86
* 215 215
* 8824 215
+ 282 8825
+ 8826 284
= 280 8827
imp 8828 86
all 8829
imp 8830 86
imp 8831 86
all 8832
imp 8833 86
+ 197 8824
+ 8835 284
= 975 8836
imp 8837 86
all 8838
imp 8839 86
imp 8840 86
all 8841
imp 8842 86
* 170 1071
* 168 1100
+ 8844 8845
+ 8846 748
* 170 698
* 168 420
+ 8848 8849
* 99 1071
* 17 1100
+ 8851 8852
+ 8850 8853
+ 8854 748
+ 8847 8855
+ 8856 279
* 168 1071
* 170 1100
+ 8858 8859
+ 8860 740
* 168 698
* 170 420
+ 8862 8863
* 17 1071
* 99 1100
+ 8865 8866
+ 8864 8867
+ 8868 740
+ 8861 8869
+ 8870 8825
+ 8871 284
= 8857 8872
imp 8873 86
all 8874
imp 8875 86
imp 8876 86
all 8877
imp 8878 86
+ 8845 738
+ 768 764
+ 8880 8881
+ 8882 267
+ 8866 8862
+ 739 749
+ 8884 8885
+ 8886 281
= 8883 8887
+ 8849 755
+ 8852 758
+ 8889 8890
+ 8891 8881
+ 8892 215
* 168 275
+ 747 8894
* 5 1100
+ 8896 746
+ 8895 8897
+ 8898 8885
+ 8899 216
= 8893 8900
imp 8901 86
imp 8888 8902
imp 8903 86
* 215 1080
+ 8905 8844
+ 8906 8884
* 215 1100
+ 8908 8848
* 168 1080
+ 8910 8851
+ 8909 8911
+ 8912 8884
+ 8907 8913
+ 8914 279
* 170 1080
* 215 1071
+ 8916 8917
+ 8918 8880
* 215 698
+ 8859 8920
* 99 1080
+ 8922 8858
+ 8921 8923
+ 8924 8880
+ 8919 8925
+ 8926 17
+ 8927 284
= 8915 8928
imp 8929 86
all 8930
imp 8931 86
imp 8932 86
all 8933
imp 8934 86
imp 8935 2265
imp 8904 8936
+ 8847 281
+ 8861 275
= 8938 8939
+ 8855 5
+ 8869 267
= 8941 8942
imp 8943 86
imp 8940 8944
imp 8945 86
* 216 1126
+ 8947 8905
+ 8948 8860
* 216 1071
+ 8950 8908
* 170 1126
+ 8952 8910
+ 8951 8953
+ 8954 8860
+ 8949 8955
+ 8956 279
* 215 1126
* 216 1080
+ 8958 8959
+ 8960 8846
* 216 1100
+ 8917 8962
* 168 1126
+ 8964 8916
+ 8963 8965
+ 8966 8846
+ 8961 8967
+ 8968 17
+ 8969 284
= 8957 8970
imp 8971 86
all 8972
imp 8973 86
imp 8974 86
all 8975
imp 8976 86
+ 2809 17
+ 8978 284
= 2288 8979
imp 8980 86
all 8981
imp 8982 86
imp 8983 86
all 8984
imp 8985 86
imp 8977 8986
imp 8946 8987
all 8988
+ 8907 275
+ 8919 420
= 8990 8991
+ 8913 5
+ 8925 17
= 8993 8994
imp 8995 86
imp 8992 8996
imp 8997 86
* 267 1127
+ 8999 8947
+ 9000 8918
* 267 1080
+ 9002 8950
* 215 1127
+ 9004 8952
+ 9003 9005
+ 9006 8918
+ 9001 9007
+ 9008 279
* 216 1127
* 267 1126
+ 9010 9011
+ 9012 8906
* 267 1071
+ 8959 9014
* 170 1127
+ 9016 8958
+ 9015 9017
+ 9018 8906
+ 9013 9019
+ 9020 17
+ 9021 284
= 9009 9022
imp 9023 86
all 9024
imp 9025 86
imp 9026 86
all 9027
imp 9028 86
+ 698 99
+ 9030 17
+ 9031 284
= 2855 9032
imp 9033 86
all 9034
imp 9035 86
imp 9036 86
all 9037
imp 9038 86
imp 9029 9039
imp 8998 9040
all 9041
all 9042
+ 8949 99
+ 8961 698
= 9044 9045
+ 8955 5
+ 8967 17
= 9047 9048
imp 9049 86
imp 9046 9050
imp 9051 86
* 281 1123
+ 9053 8999
+ 9054 8960
* 281 1126
+ 9056 9002
* 216 1123
+ 9058 9004
+ 9057 9059
+ 9060 8960
+ 9055 9061
+ 9062 279
* 267 1123
* 281 1127
+ 9064 9065
+ 9066 8948
* 281 1080
+ 9011 9068
* 215 1123
+ 9070 9010
+ 9069 9071
+ 9072 8948
+ 9067 9073
+ 9074 17
+ 9075 284
= 9063 9076
imp 9077 86
all 9078
imp 9079 86
imp 9080 86
all 9081
imp 9082 86
+ 2338 279
= 9084 297
imp 9085 86
all 9086
imp 9087 86
imp 9088 86
all 9089
imp 9090 86
imp 9083 9091
imp 9052 9092
all 9093
all 9094
all 9095
+ 9001 99
+ 9013 168
= 9097 9098
+ 9007 5
+ 9019 17
= 9100 9101
imp 9102 86
imp 9099 9103
imp 9104 86
* 275 1121
+ 9106 9053
+ 9107 9012
* 275 1127
+ 9109 9056
* 267 1121
+ 9111 9058
+ 9110 9112
+ 9113 9012
+ 9108 9114
+ 9115 279
* 281 1121
* 275 1123
+ 9117 9118
+ 9119 9000
* 275 1126
+ 9065 9121
* 216 1121
+ 9123 9064
+ 9122 9124
+ 9125 9000
+ 9120 9126
+ 9127 17
+ 9128 284
= 9116 9129
imp 9130 86
all 9131
imp 9132 86
imp 9133 86
all 9134
imp 9135 86
imp 9136 304
imp 9105 9137
all 9138
all 9139
all 9140
all 9141
+ 9055 99
+ 9067 168
= 9143 9144
+ 9061 5
= 9146 219
imp 9147 86
imp 9145 9148
imp 9149 86
* 420 1026
+ 9151 9106
+ 9152 9066
* 420 1123
+ 9154 9109
* 281 1026
+ 9156 9111
+ 9155 9157
+ 9158 9066
+ 9153 9159
+ 9160 279
* 275 1026
* 420 1121
+ 9162 9163
+ 9164 9054
+ 9165 216
+ 9166 17
+ 9167 284
= 9161 9168
imp 9169 86
all 9170
imp 9171 86
imp 9172 86
all 9173
imp 9174 86
imp 9175 304
imp 9150 9176
all 9177
all 9178
all 9179
all 9180
all 9181
+ 9108 99
+ 9120 168
= 9183 9184
imp 9185 272
imp 9186 86
* 698 1027
+ 9188 9151
+ 9189 9119
+ 9190 267
+ 9191 279
* 420 1027
* 698 1026
+ 9193 9194
+ 9195 9107
+ 9196 216
+ 9197 17
+ 9198 284
= 9192 9199
imp 9200 86
all 9201
imp 9202 86
imp 9203 86
all 9204
imp 9205 86
imp 9206 304
imp 9187 9207
all 9208
all 9209
all 9210
all 9211
all 9212
all 9213
+ 9153 99
= 9215 246
imp 9216 272
imp 9217 86
* 1100 1023
+ 9219 9188
+ 9220 9164
+ 9221 267
+ 9222 279
= 9223 285
imp 9224 86
all 9225
imp 9226 86
imp 9227 86
all 9228
imp 9229 86
imp 9230 304
imp 9218 9231
all 9232
all 9233
all 9234
all 9235
all 9236
all 9237
all 9238
spec 314 744 1273
spec 9239 752 9240
spec 9214 762 9241
spec 9182 771 9242
spec 9142 267 9243
spec 9096 216 9244
spec 9043 215 9245
spec 8989 170 9246
spec 8937 8803 9247
mp 776 9248 1273
+ 1352 215
+ 9250 284
= 2225 9251
imp 9252 86
all 9253
imp 9254 86
imp 9255 86
all 9256
imp 9257 86
* 216 216
+ 295 9259
+ 9260 284
= 294 9261
imp 9262 86
all 9263
imp 9264 86
imp 9265 86
all 9266
imp 9267 86
* 9259 17
+ 8926 9269
+ 9270 284
= 8915 9271
imp 9272 86
all 9273
imp 9274 86
imp 9275 86
all 9276
imp 9277 86
imp 3722 9278
imp 9268 9279
+ 2246 17
+ 9281 284
= 2278 9282
imp 9283 86
all 9284
imp 9285 86
imp 9286 86
all 9287
imp 9288 86
+ 8968 495
+ 9290 284
= 8957 9291
imp 9292 86
all 9293
imp 9294 86
imp 9295 86
all 9296
imp 9297 86
imp 9289 9298
imp 1867 9299
all 9300
+ 400 99
+ 9302 284
= 1871 9303
imp 9304 86
all 9305
imp 9306 86
imp 9307 86
all 9308
imp 9309 86
+ 2407 17
+ 9311 284
= 1319 9312
imp 9313 86
all 9314
imp 9315 86
imp 9316 86
all 9317
imp 9318 86
+ 8916 580
+ 9000 9320
+ 9002 584
+ 9322 9005
+ 9323 9320
+ 9321 9324
+ 9325 279
* 170 168
+ 8905 9327
+ 9012 9328
+ 8959 665
+ 9330 9017
+ 9331 9328
+ 9329 9332
+ 9333 495
+ 9334 284
= 9326 9335
imp 9336 86
all 9337
imp 9338 86
imp 9339 86
all 9340
imp 9341 86
imp 9319 9342
imp 9310 9343
all 9344
all 9345
+ 1365 99
+ 9347 284
= 1364 9348
imp 9349 86
all 9350
imp 9351 86
imp 9352 86
all 9353
imp 9354 86
+ 2436 279
+ 4003 17
+ 9357 284
= 9356 9358
imp 9359 86
all 9360
imp 9361 86
imp 9362 86
all 9363
imp 9364 86
+ 9054 585
+ 666 9059
+ 9367 585
+ 9366 9368
+ 9369 279
+ 9066 581
+ 649 9071
+ 9372 581
+ 9371 9373
+ 9374 495
+ 9375 284
= 9370 9376
imp 9377 86
all 9378
imp 9379 86
imp 9380 86
all 9381
imp 9382 86
imp 9365 9383
imp 9355 9384
all 9385
all 9386
all 9387
+ 282 99
+ 9389 284
= 280 9390
imp 9391 86
all 9392
imp 9393 86
imp 9394 86
all 9395
imp 9396 86
+ 1121 170
+ 9398 279
= 9399 434
imp 9400 86
all 9401
imp 9402 86
imp 9403 86
all 9404
imp 9405 86
+ 9106 672
+ 579 665
+ 9407 9408
+ 668 648
* 216 215
+ 9111 9411
+ 9410 9412
+ 9413 9408
+ 9409 9414
+ 9415 279
+ 9117 645
+ 647 584
+ 9417 9418
+ 664 652
+ 9123 655
+ 9420 9421
+ 9422 9418
+ 9419 9423
+ 9424 495
+ 9425 284
= 9416 9426
imp 9427 86
all 9428
imp 9429 86
imp 9430 86
all 9431
imp 9432 86
imp 9406 9433
imp 9397 9434
all 9435
all 9436
all 9437
all 9438
+ 420 267
+ 9440 99
+ 9441 284
= 2288 9442
imp 9443 86
all 9444
imp 9445 86
imp 9446 86
all 9447
imp 9448 86
* 698 216
+ 9450 662
+ 647 652
+ 9451 9452
* 698 170
+ 9454 669
+ 661 655
+ 9455 9456
+ 9457 9452
+ 9453 9458
+ 9459 279
* 698 215
+ 644 9461
+ 668 665
+ 9462 9463
* 698 168
+ 651 9465
+ 671 645
+ 9466 9467
+ 9468 9463
+ 9464 9469
+ 9470 495
+ 9471 284
= 9460 9472
imp 9473 86
all 9474
imp 9475 86
imp 9476 86
all 9477
imp 9478 86
imp 441 9479
imp 9449 9480
all 9481
all 9482
all 9483
all 9484
all 9485
all 9486
+ 1375 279
+ 1991 284
= 9488 9489
imp 9490 86
all 9491
imp 9492 86
imp 9493 86
all 9494
imp 9495 86
* 1100 216
+ 9497 9461
+ 9498 649
* 1100 170
+ 9500 9465
+ 9501 656
+ 9502 649
+ 9499 9503
+ 9504 279
* 1100 215
+ 9450 9506
+ 9507 666
* 1100 168
+ 9454 9509
+ 9510 673
+ 9511 666
+ 9508 9512
+ 9513 495
+ 9514 284
= 9505 9515
imp 9516 86
all 9517
imp 9518 86
imp 9519 86
all 9520
imp 9521 86
imp 441 9522
imp 9496 9523
all 9524
all 9525
all 9526
all 9527
all 9528
all 9529
all 9530
+ 1071 281
+ 9532 279
= 9533 424
imp 9534 86
all 9535
imp 9536 86
imp 9537 86
all 9538
imp 9539 86
* 1071 216
+ 9541 645
+ 9542 649
* 1071 170
+ 9544 652
+ 9545 656
+ 9546 649
+ 9543 9547
+ 9548 279
* 1071 215
+ 661 9550
+ 9551 666
* 1071 168
+ 668 9553
+ 9554 673
+ 9555 666
+ 9552 9556
+ 9557 495
+ 9558 284
= 9549 9559
imp 9560 86
all 9561
imp 9562 86
imp 9563 86
all 9564
imp 9565 86
imp 441 9566
imp 9540 9567
all 9568
all 9569
all 9570
all 9571
all 9572
all 9573
all 9574
all 9575
spec 696 99 1273
spec 9576 17 9577
spec 9531 5 9578
spec 9487 1 9579
spec 692 698 9580
spec 9439 420 9581
spec 9388 275 9582
spec 9346 281 9583
spec 9301 8802 9584
spec 9280 168 9585
mp 8843 9586 1273
mp 9258 9587 1273
mp 8879 9249 9588
intro 9589
* 1071 1071
* 1100 1100
+ 9591 9592
+ 9593 709
* 1071 698
* 1100 420
+ 9595 9596
* 698 1071
* 420 1100
+ 9598 9599
+ 9597 9600
+ 9601 709
+ 9594 9602
+ 9603 279
* 1100 1071
* 1071 1100
+ 9605 9606
+ 9607 701
* 1100 698
* 1071 420
+ 9609 9610
* 420 1071
* 698 1100
+ 9612 9613
+ 9611 9614
+ 9615 701
+ 9608 9616
+ 9617 8824
+ 9618 284
= 9604 9619
imp 9620 86
all 9621
imp 9622 86
imp 9623 86
all 9624
imp 9625 86
+ 9592 699
+ 729 725
+ 9627 9628
+ 9629 99
+ 9613 9609
+ 700 710
+ 9631 9632
+ 9633 168
= 9630 9634
+ 9596 716
+ 9599 719
+ 9636 9637
+ 9638 9628
+ 9639 5
* 1100 275
+ 708 9641
* 275 1100
+ 9643 707
+ 9642 9644
+ 9645 9632
+ 9646 17
= 9640 9647
imp 9648 86
imp 9635 9649
imp 9650 86
* 1080 1080
+ 9652 9591
+ 9653 9631
* 1080 1100
+ 9655 9595
* 1100 1080
+ 9657 9598
+ 9656 9658
+ 9659 9631
+ 9654 9660
+ 9661 279
* 1071 1080
* 1080 1071
+ 9663 9664
+ 9665 9627
* 1080 698
+ 9606 9667
* 698 1080
+ 9669 9605
+ 9668 9670
+ 9671 9627
+ 9666 9672
+ 9673 17
+ 9674 284
= 9662 9675
imp 9676 86
all 9677
imp 9678 86
imp 9679 86
all 9680
imp 9681 86
imp 9682 304
imp 9651 9683
+ 9594 168
+ 9608 170
= 9685 9686
+ 9602 5
+ 9616 99
= 9688 9689
imp 9690 86
imp 9687 9691
imp 9692 86
+ 1137 9652
+ 9694 9607
* 1126 1071
+ 9696 9655
* 1071 1126
+ 9698 9657
+ 9697 9699
+ 9700 9607
+ 9695 9701
+ 9702 279
* 1080 1126
* 1126 1080
+ 9704 9705
+ 9706 9593
* 1126 1100
+ 9664 9708
* 1100 1126
+ 9710 9663
+ 9709 9711
+ 9712 9593
+ 9707 9713
+ 9714 17
+ 9715 284
= 9703 9716
imp 9717 86
all 9718
imp 9719 86
imp 9720 86
all 9721
imp 9722 86
imp 9723 2042
imp 9693 9724
all 9725
+ 9654 170
+ 9666 215
= 9727 9728
+ 9660 5
+ 9672 17
= 9730 9731
imp 9732 86
imp 9729 9733
imp 9734 86
+ 1138 9665
* 1127 1080
+ 9737 9696
* 1080 1127
+ 9739 9698
+ 9738 9740
+ 9741 9665
+ 9736 9742
+ 9743 279
+ 1130 9653
* 1127 1071
+ 9705 9746
* 1071 1127
+ 9748 9704
+ 9747 9749
+ 9750 9653
+ 9745 9751
+ 9752 17
+ 9753 284
= 9744 9754
imp 9755 86
all 9756
imp 9757 86
imp 9758 86
all 9759
imp 9760 86
imp 9761 2074
imp 9735 9762
all 9763
all 9764
+ 9695 99
+ 9707 216
= 9766 9767
+ 9701 5
+ 9713 17
= 9769 9770
imp 9771 86
imp 9768 9772
imp 9773 86
+ 2605 9706
+ 1143 9737
+ 1146 9739
+ 9776 9777
+ 9778 9706
+ 9775 9779
+ 9780 279
+ 2599 9694
* 1123 1080
+ 1129 9783
* 1080 1123
+ 9785 1128
+ 9784 9786
+ 9787 9694
+ 9782 9788
+ 9789 17
+ 9790 284
= 9781 9791
imp 9792 86
all 9793
imp 9794 86
imp 9795 86
all 9796
imp 9797 86
imp 9798 2107
imp 9774 9799
all 9800
all 9801
all 9802
+ 9736 99
+ 9745 168
= 9804 9805
+ 9742 5
+ 9751 17
= 9807 9808
imp 9809 86
imp 9806 9810
imp 9811 86
+ 1131 1149
+ 9813 279
+ 1139 1158
+ 9815 17
+ 9816 284
= 9814 9817
imp 9818 86
all 9819
imp 9820 86
imp 9821 86
all 9822
imp 9823 86
imp 9824 304
imp 9812 9825
all 9826
all 9827
all 9828
all 9829
+ 9775 99
+ 9782 168
= 9831 9832
+ 9779 5
= 9834 219
imp 9835 86
imp 9833 9836
imp 9837 86
+ 2600 2614
+ 9839 279
+ 2606 216
+ 9841 17
+ 9842 284
= 9840 9843
imp 9844 86
all 9845
imp 9846 86
imp 9847 86
all 9848
imp 9849 86
imp 9850 304
imp 9838 9851
all 9852
all 9853
all 9854
all 9855
all 9856
+ 1131 99
+ 1139 168
= 9858 9859
imp 9860 272
imp 9861 86
+ 2676 267
+ 9863 279
+ 2678 216
+ 9865 17
+ 9866 284
= 9864 9867
imp 9868 86
all 9869
imp 9870 86
imp 9871 86
all 9872
imp 9873 86
imp 9874 304
imp 9862 9875
all 9876
all 9877
all 9878
all 9879
all 9880
all 9881
+ 2600 99
= 9883 246
imp 9884 272
imp 9885 86
+ 2743 267
+ 9887 279
= 9888 285
imp 9889 86
all 9890
imp 9891 86
imp 9892 86
all 9893
imp 9894 86
imp 9895 304
imp 9886 9896
all 9897
all 9898
all 9899
all 9900
all 9901
all 9902
all 9903
spec 314 705 1273
spec 9904 713 9905
spec 9882 723 9906
spec 9857 732 9907
spec 9830 99 9908
spec 9803 17 9909
spec 9765 5 9910
spec 9726 1 9911
spec 9684 8802 9912
mp 737 9913 1273
+ 2224 216
+ 9915 284
= 2247 9916
imp 9917 86
all 9918
imp 9919 86
imp 9920 86
all 9921
imp 9922 86
* 216 17
+ 9673 9924
+ 9925 284
= 9662 9926
imp 9927 86
all 9928
imp 9929 86
imp 9930 86
all 9931
imp 9932 86
imp 3722 9933
imp 9923 9934
+ 9714 495
+ 9936 284
= 9703 9937
imp 9938 86
all 9939
imp 9940 86
imp 9941 86
all 9942
imp 9943 86
imp 9289 9944
imp 2287 9945
all 9946
* 1080 168
+ 9663 9948
+ 1138 9949
* 1126 168
+ 9737 9951
+ 9952 9740
+ 9953 9949
+ 9950 9954
+ 9955 279
+ 9652 9553
+ 1130 9957
* 1127 168
+ 9705 9959
+ 9960 9749
+ 9961 9957
+ 9958 9962
+ 9963 495
+ 9964 284
= 9956 9965
imp 9966 86
all 9967
imp 9968 86
imp 9969 86
all 9970
imp 9971 86
imp 9319 9972
imp 2322 9973
all 9974
all 9975
* 1080 170
+ 9977 9951
+ 2605 9978
* 1123 170
+ 9980 9959
+ 9981 9777
+ 9982 9978
+ 9979 9983
+ 9984 279
* 1126 170
+ 9986 9948
+ 2599 9987
* 1127 170
* 1123 168
+ 9989 9990
+ 9991 9786
+ 9992 9987
+ 9988 9993
+ 9994 495
+ 9995 284
= 9985 9996
imp 9997 86
all 9998
imp 9999 86
imp 10000 86
all 10001
imp 10002 86
imp 9365 10003
imp 2362 10004
all 10005
all 10006
all 10007
* 1123 215
+ 1122 10009
+ 9986 9959
+ 10010 10011
* 1121 170
+ 10013 9990
* 1126 215
+ 1145 10015
+ 10014 10016
+ 10017 10011
+ 10012 10018
+ 10019 279
* 1121 215
+ 1133 10021
+ 9989 9951
+ 10022 10023
* 1121 168
+ 9980 10025
* 1127 215
+ 1154 10027
+ 10026 10028
+ 10029 10023
+ 10024 10030
+ 10031 495
+ 10032 284
= 10020 10033
imp 10034 86
all 10035
imp 10036 86
imp 10037 86
all 10038
imp 10039 86
imp 9406 10040
imp 2401 10041
all 10042
all 10043
all 10044
all 10045
+ 1551 99
+ 10047 284
= 1585 10048
imp 10049 86
all 10050
imp 10051 86
imp 10052 86
all 10053
imp 10054 86
* 1026 216
+ 10056 10021
+ 10057 9991
* 1026 170
+ 10059 10025
* 1123 216
+ 10061 10027
+ 10060 10062
+ 10063 9991
+ 10058 10064
+ 10065 279
* 1121 216
* 1026 215
+ 10067 10068
+ 10069 9981
* 1026 168
+ 10013 10071
* 1127 216
+ 10073 10009
+ 10072 10074
+ 10075 9981
+ 10070 10076
+ 10077 495
+ 10078 284
= 10066 10079
imp 10080 86
all 10081
imp 10082 86
imp 10083 86
all 10084
imp 10085 86
imp 441 10086
imp 10055 10087
all 10088
all 10089
all 10090
all 10091
all 10092
= 1285 2462
imp 10094 86
all 10095
imp 10096 86
imp 10097 86
all 10098
imp 10099 86
* 1027 216
+ 10101 10068
+ 647 10025
+ 10102 10103
* 1027 170
+ 10105 10071
+ 10067 655
+ 10106 10107
+ 10108 10103
+ 10104 10109
+ 10110 279
* 1027 215
+ 10056 10112
+ 10013 665
+ 10113 10114
* 1027 168
+ 10059 10116
+ 671 10021
+ 10117 10118
+ 10119 10114
+ 10115 10120
+ 10121 495
+ 10122 284
= 10111 10123
imp 10124 86
all 10125
imp 10126 86
imp 10127 86
all 10128
imp 10129 86
imp 441 10130
imp 10100 10131
all 10132
all 10133
all 10134
all 10135
all 10136
all 10137
+ 1027 267
+ 10139 99
+ 10140 284
= 2494 10141
imp 10142 86
all 10143
imp 10144 86
imp 10145 86
all 10146
imp 10147 86
* 1023 216
+ 10149 10112
+ 10150 649
* 1023 170
+ 10152 10116
+ 10153 656
+ 10154 649
+ 10151 10155
+ 10156 279
* 1023 215
+ 10101 10158
+ 10159 666
* 1023 168
+ 10105 10161
+ 10162 673
+ 10163 666
+ 10160 10164
+ 10165 495
+ 10166 284
= 10157 10167
imp 10168 86
all 10169
imp 10170 86
imp 10171 86
all 10172
imp 10173 86
imp 441 10174
imp 10148 10175
all 10176
all 10177
all 10178
all 10179
all 10180
all 10181
all 10182
+ 1021 281
+ 10184 279
= 10185 424
imp 10186 86
all 10187
imp 10188 86
imp 10189 86
all 10190
imp 10191 86
* 1021 216
+ 10193 645
+ 10194 649
* 1021 170
+ 10196 652
+ 10197 656
+ 10198 649
+ 10195 10199
+ 10200 279
* 1021 215
+ 661 10202
+ 10203 666
* 1021 168
+ 668 10205
+ 10206 673
+ 10207 666
+ 10204 10208
+ 10209 495
+ 10210 284
= 10201 10211
imp 10212 86
all 10213
imp 10214 86
imp 10215 86
all 10216
imp 10217 86
imp 441 10218
imp 10192 10219
all 10220
all 10221
all 10222
all 10223
all 10224
all 10225
all 10226
all 10227
spec 696 698 1273
spec 10228 420 10229
spec 10183 275 10230
spec 10138 281 10231
spec 10093 698 10232
spec 10046 420 10233
spec 10008 275 10234
spec 9976 281 10235
spec 9947 168 10236
spec 9935 168 10237
mp 9258 10238 1273
mp 9258 10239 1273
mp 9626 9914 10240
mp 8843 9590 10241
intro 10242
mp 776 1273 1273
intro 10244
intro 10245
mp 778 1273 10246
intro 10247
dne 10248
mp 776 10243 10249
intro 10250
mp 737 1273 1273
intro 10252
intro 10253
mp 778 1273 10254
intro 10255
dne 10256
mp 737 10251 10257
intro 10258
mp 779 10259 1273
mp 8834 1273 10260
intro 10261
gen 10262
mp 781 1273 10263
intro 10264
dne 10265
mp 8823 1273 10266
intro 10267
gen 10268
mp 784 1273 10269
intro 10270
dne 10271
mp 8812 1273 10272
intro 10273
gen 10274
mp 787 1273 10275
intro 10276
dne 10277
mp 8801 1273 10278
intro 10279
gen 10280
mp 790 1273 10281
intro 10282
dne 10283
intro 10284
intro 10285
gen 10286
gen 10287
gen 10288
gen 10289
gen 10290
gen 10291
gen 10292
gen 10293
gen 10294
mp 813 8790 10295
intro 10296
* 421 400
* 276 293
+ 10298 10299
* 0 666
* 278 649
+ 10301 10302
+ 10300 10303
+ 10304 279
* 276 400
* 421 293
+ 10306 10307
* 278 666
* 0 649
+ 10309 10310
+ 10308 10311
+ 10312 495
+ 10313 284
= 10305 10314
imp 10315 86
all 10316
imp 10317 86
imp 10318 86
all 10319
imp 10320 86
* 282 295
* 1365 197
+ 10322 10323
* 216 99
* 215 17
+ 10325 10326
* 0 10327
* 215 99
+ 10329 9924
* 278 10330
+ 10328 10331
+ 10324 10332
+ 649 10327
* 267 99
* 281 17
+ 10335 10336
+ 10337 585
+ 10338 10327
+ 10334 10339
+ 10333 10340
* 1365 295
* 282 197
+ 10342 10343
* 278 10327
* 0 10330
+ 10345 10346
+ 10344 10347
+ 666 10330
* 281 99
* 267 17
+ 10350 10351
+ 10352 581
+ 10353 10330
+ 10349 10354
+ 10348 10355
= 10341 10356
+ 10299 10322
+ 665 10325
* 0 10359
+ 584 10335
* 278 10361
+ 10360 10362
+ 10358 10363
+ 672 668
+ 10365 10359
* 275 99
+ 648 10367
+ 9411 647
+ 10368 10369
+ 10370 10359
+ 10366 10371
+ 10364 10372
* 282 293
* 276 295
+ 10374 10375
* 278 10359
* 0 10361
+ 10377 10378
+ 10376 10379
+ 645 664
+ 10381 10361
+ 652 10350
+ 655 579
+ 10383 10384
+ 10385 10361
+ 10382 10386
+ 10380 10387
= 10373 10388
* 1354 1365
+ 10390 10298
* 0 10381
* 278 10365
+ 10392 10393
+ 10391 10394
+ 10395 279
* 421 1365
* 1354 400
+ 10397 10398
* 278 10381
* 0 10365
+ 10400 10401
+ 10399 10402
+ 10403 17
+ 10404 284
= 10396 10405
imp 10406 86
all 10407
imp 10408 86
imp 10409 86
all 10410
imp 10411 86
* 698 267
+ 10413 644
+ 10414 10365
+ 9461 651
* 275 267
+ 10417 654
+ 10416 10418
+ 10419 10365
+ 10415 10420
+ 10421 279
* 420 267
+ 10423 9450
+ 10424 10381
+ 662 9454
* 281 267
+ 10427 661
+ 10426 10428
+ 10429 10381
+ 10425 10430
+ 10431 17
+ 10432 284
= 10422 10433
imp 10434 86
all 10435
imp 10436 86
imp 10437 86
all 10438
imp 10439 86
imp 10412 10440
imp 10389 10441
+ 10304 5
+ 10312 659
= 10443 10444
* 1352 282
+ 10446 10390
* 0 646
* 278 663
+ 10448 10449
+ 10447 10450
+ 10451 279
* 1354 282
* 1352 1365
+ 10453 10454
* 278 646
* 0 663
+ 10456 10457
+ 10455 10458
+ 10459 17
+ 10460 284
= 10452 10461
imp 10462 86
all 10463
imp 10464 86
imp 10465 86
all 10466
imp 10467 86
* 1100 281
+ 10469 10413
+ 10470 663
+ 717 10417
+ 9498 10472
+ 10473 663
+ 10471 10474
+ 10475 279
= 10476 5873
imp 10477 86
all 10478
imp 10479 86
imp 10480 86
all 10481
imp 10482 86
imp 10468 10483
imp 10445 10484
all 10485
+ 10395 5
= 10487 10404
* 2224 276
+ 10489 10446
* 0 10414
* 278 10424
+ 10491 10492
+ 10490 10493
+ 10494 279
* 1352 276
* 2224 282
+ 10496 10497
* 278 10414
* 0 10424
+ 10499 10500
+ 10498 10501
+ 10502 17
+ 10503 284
= 10495 10504
imp 10505 86
all 10506
imp 10507 86
imp 10508 86
all 10509
imp 10510 86
imp 10511 5914
imp 10488 10512
all 10513
all 10514
+ 10451 5
= 10516 199
* 2246 421
+ 10518 10489
* 0 10470
* 1100 267
+ 726 10521
* 278 10522
+ 10520 10523
+ 10519 10524
+ 10525 279
= 10526 5930
imp 10527 86
all 10528
imp 10529 86
imp 10530 86
all 10531
imp 10532 86
imp 10533 5914
imp 10517 10534
all 10535
all 10536
all 10537
spec 5955 10333 5956
spec 10538 10348 10539
spec 10515 10355 10540
spec 10486 10340 10541
spec 10442 56 10542
= 10373 1
* 17 215
* 17 216
* 17 267
* 99 215
* 99 216
* 99 267
* 168 215
* 168 216
* 168 267
* 168 281
* 170 215
* 170 216
* 170 267
* 170 281
+ 10557 10558
+ 10556 10559
+ 10555 10560
+ 10554 10561
+ 10553 10562
+ 10552 10563
+ 10551 10564
+ 765 10565
+ 10550 10566
+ 10549 10567
+ 10549 10568
+ 10549 10569
+ 10548 10570
+ 10548 10571
+ 10548 10572
+ 756 10573
+ 10547 10574
+ 10546 10575
+ 10546 10576
+ 10546 10577
+ 10545 10578
+ 10545 10579
+ 10545 10580
= 1 10388
= 10388 1
+ 10555 10557
+ 10554 10584
+ 10552 10585
+ 10550 10586
+ 10549 10587
+ 10549 10588
+ 10549 10589
+ 10548 10590
+ 756 10591
+ 10546 10592
+ 10545 10593
+ 10545 10594
+ 10545 10595
+ 10556 10558
+ 10553 10597
+ 10551 10598
+ 765 10599
+ 10548 10600
+ 10548 10601
+ 10547 10602
+ 10546 10603
+ 10546 10604
+ 10596 10605
* 170 275
* 215 216
* 215 281
+ 10608 10609
+ 10607 10610
+ 10557 10611
+ 10554 10612
+ 10553 10613
+ 10553 10614
+ 10553 10615
+ 10552 10616
+ 755 10617
+ 10550 10618
+ 10549 10619
+ 10549 10620
+ 10549 10621
* 215 267
* 215 275
+ 10623 10624
+ 10558 10625
+ 10556 10626
+ 8894 10627
+ 10552 10628
+ 10552 10629
+ 765 10630
+ 10550 10631
+ 10550 10632
+ 10622 10633
= 10634 1
+ 10595 10605
+ 10545 10636
+ 10621 10633
+ 10549 10638
+ 10549 1
= 10639 10640
= 10638 1
+ 10594 10605
+ 10545 10643
+ 10620 10633
+ 10549 10645
= 10646 10640
= 10645 1
+ 10593 10605
+ 10545 10649
+ 10619 10633
+ 10549 10651
= 10652 10640
= 10651 1
+ 10592 10605
+ 10546 10655
+ 10618 10633
+ 10550 10657
+ 10550 1
= 10658 10659
= 10657 1
+ 10547 10573
+ 10546 10662
+ 10546 10663
+ 756 10664
+ 10609 10624
+ 10623 10666
+ 10608 10667
+ 10607 10668
+ 10558 10669
+ 10557 10670
+ 10556 10671
+ 8894 10672
+ 10554 10673
+ 10553 10674
+ 10553 10675
+ 10553 10676
+ 10552 10677
+ 10552 10678
+ 10552 10679
+ 765 10680
+ 10550 10681
+ 10550 10682
+ 755 10683
= 10684 1
+ 756 10663
+ 10546 10686
+ 755 10682
+ 10550 10688
= 10689 10659
= 10688 1
+ 756 10662
+ 10546 10692
+ 755 10681
+ 10550 10694
= 10695 10659
+ 765 1
+ 755 10697
+ 755 1
+ 765 10699
= 10698 10700
+ 8849 8
+ 8849 1
+ 5 10703
= 10702 10704
all 10705
spec 34 756 1273
spec 10706 10547 10707
spec 10701 10573 10708
refl 10693
law 10710
subst 10696 10692 10575 10709 10711
+ 755 10659
+ 10550 10699
= 10713 10714
spec 10706 10546 10707
spec 10715 10662 10716
subst 10691 10693 10576 10712 10717
refl 10687
law 10719
subst 10690 10686 10576 10718 10720
spec 10715 10663 10716
subst 10685 10687 10577 10721 10722
+ 10591 10605
+ 756 10724
+ 10617 10633
+ 755 10726
= 10727 10699
= 10726 1
+ 10547 10572
+ 10546 10730
+ 10546 10731
+ 10548 10732
+ 765 10679
+ 10550 10734
+ 10550 10735
+ 10552 10736
= 10737 1
+ 10548 10731
+ 10546 10739
+ 10552 10735
+ 10550 10741
= 10742 10659
= 10741 1
+ 10548 10730
+ 10546 10745
+ 10552 10734
+ 10550 10747
= 10748 10659
+ 10552 10697
+ 10552 1
+ 765 10751
= 10750 10752
+ 10557 8
+ 10557 1
+ 5 10755
= 10754 10756
all 10757
spec 34 10548 1273
spec 10758 10547 10759
spec 10753 10572 10760
refl 10746
law 10762
subst 10749 10745 10662 10761 10763
+ 10552 10659
+ 10550 10751
= 10765 10766
spec 10758 10546 10759
spec 10767 10730 10768
subst 10744 10746 10663 10764 10769
refl 10740
law 10771
subst 10743 10739 10663 10770 10772
spec 10767 10731 10768
subst 10738 10740 10664 10773 10774
+ 10590 10605
+ 10548 10776
+ 10616 10633
+ 10552 10778
= 10779 10751
= 10778 1
+ 10548 10569
+ 10548 10782
+ 10547 10783
+ 10546 10784
+ 10546 10785
+ 10549 10786
+ 10552 10676
+ 10552 10788
+ 765 10789
+ 10550 10790
+ 10550 10791
+ 10553 10792
= 10793 1
+ 10549 10785
+ 10546 10795
+ 10553 10791
+ 10550 10797
= 10798 10659
= 10797 1
+ 10549 10784
+ 10546 10801
+ 10553 10790
+ 10550 10803
= 10804 10659
= 10803 1
+ 10549 10783
+ 10547 10807
+ 10553 10789
+ 765 10809
= 10810 10697
= 10809 1
+ 10549 10782
+ 10548 10813
+ 10553 10788
+ 10552 10815
= 10816 10751
+ 10553 10751
+ 10553 1
+ 10552 10819
= 10818 10820
+ 10558 8
+ 10558 1
+ 5 10823
= 10822 10824
all 10825
spec 34 10549 1273
spec 10826 10548 10827
spec 10821 10569 10828
refl 10814
law 10830
subst 10817 10813 10571 10829 10831
spec 10821 10782 10828
subst 10812 10814 10572 10832 10833
refl 10808
law 10835
subst 10811 10807 10572 10834 10836
+ 10553 10697
+ 765 10819
= 10838 10839
spec 10826 10547 10827
spec 10840 10783 10841
subst 10806 10808 10730 10837 10842
refl 10802
law 10844
subst 10805 10801 10730 10843 10845
+ 10553 10659
+ 10550 10819
= 10847 10848
spec 10826 10546 10827
spec 10849 10784 10850
subst 10800 10802 10731 10846 10851
refl 10796
law 10853
subst 10799 10795 10731 10852 10854
spec 10849 10785 10850
subst 10794 10796 10732 10855 10856
+ 10589 10605
+ 10549 10858
+ 10615 10633
+ 10553 10860
= 10861 10819
= 10860 1
+ 10548 10568
+ 10548 10864
+ 10547 10865
+ 10546 10866
+ 10546 10867
+ 10549 10868
+ 10552 10675
+ 10552 10870
+ 765 10871
+ 10550 10872
+ 10550 10873
+ 10553 10874
= 10875 1
+ 10549 10867
+ 10546 10877
+ 10553 10873
+ 10550 10879
= 10880 10659
= 10879 1
+ 10549 10866
+ 10546 10883
+ 10553 10872
+ 10550 10885
= 10886 10659
= 10885 1
+ 10549 10865
+ 10547 10889
+ 10553 10871
+ 765 10891
= 10892 10697
= 10891 1
+ 10549 10864
+ 10548 10895
+ 10553 10870
+ 10552 10897
= 10898 10751
spec 10821 10568 10828
refl 10896
law 10901
subst 10899 10895 10782 10900 10902
spec 10821 10864 10828
subst 10894 10896 10783 10903 10904
refl 10890
law 10906
subst 10893 10889 10783 10905 10907
spec 10840 10865 10841
subst 10888 10890 10784 10908 10909
refl 10884
law 10911
subst 10887 10883 10784 10910 10912
spec 10849 10866 10850
subst 10882 10884 10785 10913 10914
refl 10878
law 10916
subst 10881 10877 10785 10915 10917
spec 10849 10867 10850
subst 10876 10878 10786 10918 10919
+ 10588 10605
+ 10549 10921
+ 10614 10633
+ 10553 10923
= 10924 10819
= 10923 1
+ 10548 10567
+ 10548 10927
+ 10547 10928
+ 10546 10929
+ 10546 10930
+ 10549 10931
+ 10552 10674
+ 10552 10933
+ 765 10934
+ 10550 10935
+ 10550 10936
+ 10553 10937
= 10938 1
+ 10549 10930
+ 10546 10940
+ 10553 10936
+ 10550 10942
= 10943 10659
= 10942 1
+ 10549 10929
+ 10546 10946
+ 10553 10935
+ 10550 10948
= 10949 10659
= 10948 1
+ 10549 10928
+ 10547 10952
+ 10553 10934
+ 765 10954
= 10955 10697
= 10954 1
+ 10549 10927
+ 10548 10958
+ 10553 10933
+ 10552 10960
= 10961 10751
spec 10821 10567 10828
refl 10959
law 10964
subst 10962 10958 10864 10963 10965
spec 10821 10927 10828
subst 10957 10959 10865 10966 10967
refl 10953
law 10969
subst 10956 10952 10865 10968 10970
spec 10840 10928 10841
subst 10951 10953 10866 10971 10972
refl 10947
law 10974
subst 10950 10946 10866 10973 10975
spec 10849 10929 10850
subst 10945 10947 10867 10976 10977
refl 10941
law 10979
subst 10944 10940 10867 10978 10980
spec 10849 10930 10850
subst 10939 10941 10868 10981 10982
+ 10587 10605
+ 10549 10984
+ 10613 10633
+ 10553 10986
= 10987 10819
= 10986 1
+ 10548 10566
+ 10548 10990
+ 10547 10991
+ 10546 10992
+ 10546 10993
+ 10550 10994
+ 10552 10673
+ 10552 10996
+ 765 10997
+ 10550 10998
+ 10550 10999
+ 10554 11000
= 11001 1
+ 10550 10993
+ 10546 11003
+ 10554 10999
+ 10550 11005
= 11006 10659
= 11005 1
+ 10550 10992
+ 10546 11009
+ 10554 10998
+ 10550 11011
= 11012 10659
= 11011 1
+ 10550 10991
+ 10547 11015
+ 10554 10997
+ 765 11017
= 11018 10697
= 11017 1
+ 10550 10990
+ 10548 11021
+ 10554 10996
+ 10552 11023
= 11024 10751
+ 10554 10751
+ 10554 1
+ 10552 11027
= 11026 11028
+ 10607 8
+ 10607 1
+ 5 11031
= 11030 11032
all 11033
spec 34 10550 1273
spec 11034 10548 11035
spec 11029 10566 11036
refl 11022
law 11038
subst 11025 11021 10927 11037 11039
spec 11029 10990 11036
subst 11020 11022 10928 11040 11041
refl 11016
law 11043
subst 11019 11015 10928 11042 11044
+ 10554 10697
+ 765 11027
= 11046 11047
spec 11034 10547 11035
spec 11048 10991 11049
subst 11014 11016 10929 11045 11050
refl 11010
law 11052
subst 11013 11009 10929 11051 11053
+ 10554 10659
+ 10550 11027
= 11055 11056
spec 11034 10546 11035
spec 11057 10992 11058
subst 11008 11010 10930 11054 11059
refl 11004
law 11061
subst 11007 11003 10930 11060 11062
spec 11057 10993 11058
subst 11002 11004 10931 11063 11064
+ 10586 10605
+ 10550 11066
+ 10612 10633
+ 10554 11068
= 11069 11027
= 11068 1
+ 10551 10563
+ 765 11072
+ 10548 11073
+ 10548 11074
+ 10547 11075
+ 10546 11076
+ 10546 11077
+ 10552 11078
+ 10556 10670
+ 8894 11080
+ 10552 11081
+ 10552 11082
+ 765 11083
+ 10550 11084
+ 10550 11085
+ 10557 11086
= 11087 1
+ 10552 11077
+ 10546 11089
+ 10557 11085
+ 10550 11091
= 11092 10659
= 11091 1
+ 10552 11076
+ 10546 11095
+ 10557 11084
+ 10550 11097
= 11098 10659
= 11097 1
+ 10552 11075
+ 10547 11101
+ 10557 11083
+ 765 11103
= 11104 10697
= 11103 1
+ 10552 11074
+ 10548 11107
+ 10557 11082
+ 10552 11109
= 11110 10751
= 11109 1
+ 10552 11073
+ 10548 11113
+ 10557 11081
+ 10552 11115
= 11116 10751
= 11115 1
+ 10552 11072
+ 765 11119
+ 10557 11080
+ 8894 11121
+ 8894 1
= 11122 11123
+ 10556 1
+ 10557 11125
+ 10556 10755
= 11126 11127
+ 10609 8
+ 10609 1
+ 5 11130
= 11129 11131
all 11132
spec 34 10552 1273
spec 11133 10551 11134
spec 11128 10563 11135
refl 11120
law 11137
subst 11124 11119 10565 11136 11138
+ 10557 11123
+ 8894 10755
= 11140 11141
spec 11133 765 11134
spec 11142 11072 11143
subst 11118 11120 10566 11139 11144
refl 11114
law 11146
subst 11117 11113 10566 11145 11147
+ 10557 10751
+ 10552 10755
= 11149 11150
spec 11133 10548 11134
spec 11151 11073 11152
subst 11112 11114 10990 11148 11153
refl 11108
law 11155
subst 11111 11107 10990 11154 11156
spec 11151 11074 11152
subst 11106 11108 10991 11157 11158
refl 11102
law 11160
subst 11105 11101 10991 11159 11161
+ 10557 10697
+ 765 10755
= 11163 11164
spec 11133 10547 11134
spec 11165 11075 11166
subst 11100 11102 10992 11162 11167
refl 11096
law 11169
subst 11099 11095 10992 11168 11170
+ 10557 10659
+ 10550 10755
= 11172 11173
spec 11133 10546 11134
spec 11174 11076 11175
subst 11094 11096 10993 11171 11176
refl 11090
law 11178
subst 11093 11089 10993 11177 11179
spec 11174 11077 11175
subst 11088 11090 10994 11180 11181
+ 10585 10605
+ 10552 11183
+ 10611 10633
+ 10557 11185
= 11186 10755
= 11185 1
+ 10553 10561
+ 10551 11189
+ 765 11190
+ 10548 11191
+ 10548 11192
+ 10547 11193
+ 10546 11194
+ 10546 11195
+ 10554 11196
+ 10558 10668
+ 10556 11198
+ 8894 11199
+ 10552 11200
+ 10552 11201
+ 765 11202
+ 10550 11203
+ 10550 11204
+ 10607 11205
= 11206 1
+ 10554 11195
+ 10546 11208
+ 10607 11204
+ 10550 11210
= 11211 10659
= 11210 1
+ 10554 11194
+ 10546 11214
+ 10607 11203
+ 10550 11216
= 11217 10659
= 11216 1
+ 10554 11193
+ 10547 11220
+ 10607 11202
+ 765 11222
= 11223 10697
= 11222 1
+ 10554 11192
+ 10548 11226
+ 10607 11201
+ 10552 11228
= 11229 10751
= 11228 1
+ 10554 11191
+ 10548 11232
+ 10607 11200
+ 10552 11234
= 11235 10751
= 11234 1
+ 10554 11190
+ 765 11238
+ 10607 11199
+ 8894 11240
= 11241 11123
= 11240 1
+ 10554 11189
+ 10551 11244
+ 10607 11198
+ 10556 11246
= 11247 11125
+ 10607 10823
+ 10558 11031
= 11249 11250
* 215 420
+ 11252 8
+ 11252 1
+ 5 11254
= 11253 11255
all 11256
spec 34 10554 1273
spec 11257 10553 11258
spec 11251 10561 11259
refl 11245
law 11261
subst 11248 11244 10563 11260 11262
+ 10607 11125
+ 10556 11031
= 11264 11265
spec 11257 10551 11258
spec 11266 11189 11267
subst 11243 11245 11072 11263 11268
refl 11239
law 11270
subst 11242 11238 11072 11269 11271
+ 10607 11123
+ 8894 11031
= 11273 11274
spec 11257 765 11258
spec 11275 11190 11276
subst 11237 11239 11073 11272 11277
refl 11233
law 11279
subst 11236 11232 11073 11278 11280
+ 10607 10751
+ 10552 11031
= 11282 11283
spec 11257 10548 11258
spec 11284 11191 11285
subst 11231 11233 11074 11281 11286
refl 11227
law 11288
subst 11230 11226 11074 11287 11289
spec 11284 11192 11285
subst 11225 11227 11075 11290 11291
refl 11221
law 11293
subst 11224 11220 11075 11292 11294
+ 10607 10697
+ 765 11031
= 11296 11297
spec 11257 10547 11258
spec 11298 11193 11299
subst 11219 11221 11076 11295 11300
refl 11215
law 11302
subst 11218 11214 11076 11301 11303
+ 10607 10659
+ 10550 11031
= 11305 11306
spec 11257 10546 11258
spec 11307 11194 11308
subst 11213 11215 11077 11304 11309
refl 11209
law 11311
subst 11212 11208 11077 11310 11312
spec 11307 11195 11308
subst 11207 11209 11078 11313 11314
+ 10584 10605
+ 10554 11316
+ 10610 10633
+ 10607 11318
= 11319 11031
= 11318 1
+ 10553 10560
+ 10551 11322
+ 765 11323
+ 10548 11324
+ 10548 11325
+ 10547 11326
+ 10546 11327
+ 10546 11328
+ 10555 11329
+ 10558 10667
+ 10556 11331
+ 8894 11332
+ 10552 11333
+ 10552 11334
+ 765 11335
+ 10550 11336
+ 10550 11337
+ 10608 11338
= 11339 1
+ 10555 11328
+ 10546 11341
+ 10608 11337
+ 10550 11343
= 11344 10659
= 11343 1
+ 10555 11327
+ 10546 11347
+ 10608 11336
+ 10550 11349
= 11350 10659
= 11349 1
+ 10555 11326
+ 10547 11353
+ 10608 11335
+ 765 11355
= 11356 10697
= 11355 1
+ 10555 11325
+ 10548 11359
+ 10608 11334
+ 10552 11361
= 11362 10751
= 11361 1
+ 10555 11324
+ 10548 11365
+ 10608 11333
+ 10552 11367
= 11368 10751
= 11367 1
+ 10555 11323
+ 765 11371
+ 10608 11332
+ 8894 11373
= 11374 11123
= 11373 1
+ 10555 11322
+ 10551 11377
+ 10608 11331
+ 10556 11379
= 11380 11125
+ 10608 10823
+ 10608 1
+ 10558 11383
= 11382 11384
* 216 267
+ 11386 8
+ 11386 1
+ 5 11388
= 11387 11389
all 11390
spec 34 10555 1273
spec 11391 10553 11392
spec 11385 10560 11393
refl 11378
law 11395
subst 11381 11377 11189 11394 11396
+ 10608 11125
+ 10556 11383
= 11398 11399
spec 11391 10551 11392
spec 11400 11322 11401
subst 11376 11378 11190 11397 11402
refl 11372
law 11404
subst 11375 11371 11190 11403 11405
+ 10608 11123
+ 8894 11383
= 11407 11408
spec 11391 765 11392
spec 11409 11323 11410
subst 11370 11372 11191 11406 11411
refl 11366
law 11413
subst 11369 11365 11191 11412 11414
+ 10608 10751
+ 10552 11383
= 11416 11417
spec 11391 10548 11392
spec 11418 11324 11419
subst 11364 11366 11192 11415 11420
refl 11360
law 11422
subst 11363 11359 11192 11421 11423
spec 11418 11325 11419
subst 11358 11360 11193 11424 11425
refl 11354
law 11427
subst 11357 11353 11193 11426 11428
+ 10608 10697
+ 765 11383
= 11430 11431
spec 11391 10547 11392
spec 11432 11326 11433
subst 11352 11354 11194 11429 11434
refl 11348
law 11436
subst 11351 11347 11194 11435 11437
+ 10608 10659
+ 10550 11383
= 11439 11440
spec 11391 10546 11392
spec 11441 11327 11442
subst 11346 11348 11195 11438 11443
refl 11342
law 11445
subst 11345 11341 11195 11444 11446
spec 11441 11328 11442
subst 11340 11342 11196 11447 11448
+ 10557 10605
+ 10555 11450
+ 10609 10633
+ 10608 11452
= 11453 11383
= 11452 1
+ 10557 10604
+ 10546 11456
+ 10609 10632
+ 10550 11458
= 11459 10659
= 11458 1
+ 10557 10603
+ 10546 11462
+ 10609 10631
+ 10550 11464
= 11465 10659
= 11464 1
+ 10557 10602
+ 10547 11468
+ 10609 10630
+ 765 11470
= 11471 10697
= 11470 1
+ 10557 10601
+ 10548 11474
+ 10609 10629
+ 10552 11476
= 11477 10751
= 11476 1
+ 10557 10600
+ 10548 11480
+ 10609 10628
+ 10552 11482
= 11483 10751
= 11482 1
+ 10557 10599
+ 765 11486
+ 10609 10627
+ 8894 11488
= 11489 11123
= 11488 1
+ 10557 10598
+ 10551 11492
+ 10609 10626
+ 10556 11494
= 11495 11125
= 11494 1
+ 10557 10597
+ 10553 11498
+ 10609 10625
+ 10558 11500
= 11501 10823
+ 10623 1
+ 10609 11503
+ 10623 11130
= 11504 11505
* 216 275
+ 11507 8
+ 11507 1
+ 5 11509
= 11508 11510
all 11511
spec 34 10557 1273
spec 11512 10556 11513
spec 11506 10558 11514
refl 11499
law 11516
subst 11502 11498 10560 11515 11517
+ 10609 10823
+ 10558 11130
= 11519 11520
spec 11512 10553 11513
spec 11521 10597 11522
subst 11497 11499 11322 11518 11523
refl 11493
law 11525
subst 11496 11492 11322 11524 11526
+ 10609 11125
+ 10556 11130
= 11528 11529
spec 11512 10551 11513
spec 11530 10598 11531
subst 11491 11493 11323 11527 11532
refl 11487
law 11534
subst 11490 11486 11323 11533 11535
+ 10609 11123
+ 8894 11130
= 11537 11538
spec 11512 765 11513
spec 11539 10599 11540
subst 11485 11487 11324 11536 11541
refl 11481
law 11543
subst 11484 11480 11324 11542 11544
+ 10609 10751
+ 10552 11130
= 11546 11547
spec 11512 10548 11513
spec 11548 10600 11549
subst 11479 11481 11325 11545 11550
refl 11475
law 11552
subst 11478 11474 11325 11551 11553
spec 11548 10601 11549
subst 11473 11475 11326 11554 11555
refl 11469
law 11557
subst 11472 11468 11326 11556 11558
+ 10609 10697
+ 765 11130
= 11560 11561
spec 11512 10547 11513
spec 11562 10602 11563
subst 11467 11469 11327 11559 11564
refl 11463
law 11566
subst 11466 11462 11327 11565 11567
+ 10609 10659
+ 10550 11130
= 11569 11570
spec 11512 10546 11513
spec 11571 10603 11572
subst 11461 11463 11328 11568 11573
refl 11457
law 11575
subst 11460 11456 11328 11574 11576
spec 11571 10604 11572
subst 11455 11457 11329 11577 11578
refl 11451
law 11580
subst 11454 11450 11329 11579 11581
+ 10610 1
+ 10608 11130
= 11583 11584
+ 11386 5
+ 11586 1
= 11587 11387
all 11588
spec 23 10555 1273
spec 11589 10557 11590
spec 11585 10605 11591
subst 11321 11451 11330 11582 11592
subst 11321 11330 11196 11449 11593
refl 11317
law 11595
subst 11320 11316 11196 11594 11596
+ 10611 1
+ 10607 11583
= 11598 11599
+ 11252 5
+ 11601 1
= 11602 11253
all 11603
spec 23 10554 1273
spec 11604 10584 11605
spec 11600 10605 11606
subst 11188 11317 11197 11597 11607
subst 11188 11197 11078 11315 11608
refl 11184
law 11610
subst 11187 11183 11078 11609 11611
+ 10612 1
+ 10557 11598
= 11613 11614
+ 10609 5
+ 11616 1
= 11617 11129
all 11618
spec 23 10552 1273
spec 11619 10585 11620
spec 11615 10605 11621
subst 11071 11184 11079 11612 11622
subst 11071 11079 10994 11182 11623
refl 11067
law 11625
subst 11070 11066 10994 11624 11626
+ 10613 1
+ 10554 11613
= 11628 11629
+ 10607 5
+ 11631 1
= 11632 11030
all 11633
spec 23 10550 1273
spec 11634 10586 11635
spec 11630 10605 11636
subst 10989 11067 10995 11627 11637
subst 10989 10995 10931 11065 11638
refl 10985
law 11640
subst 10988 10984 10931 11639 11641
+ 10614 1
+ 10553 11628
= 11643 11644
+ 10558 5
+ 11646 1
= 11647 10822
all 11648
spec 23 10549 1273
spec 11649 10587 11650
spec 11645 10605 11651
subst 10926 10985 10932 11642 11652
subst 10926 10932 10868 10983 11653
refl 10922
law 11655
subst 10925 10921 10868 11654 11656
+ 10615 1
+ 10553 11643
= 11658 11659
spec 11649 10588 11650
spec 11660 10605 11661
subst 10863 10922 10869 11657 11662
subst 10863 10869 10786 10920 11663
refl 10859
law 11665
subst 10862 10858 10786 11664 11666
+ 10616 1
+ 10553 11658
= 11668 11669
spec 11649 10589 11650
spec 11670 10605 11671
subst 10781 10859 10787 11667 11672
subst 10781 10787 10732 10857 11673
refl 10777
law 11675
subst 10780 10776 10732 11674 11676
+ 10617 1
+ 10552 11668
= 11678 11679
+ 10557 5
+ 11681 1
= 11682 10754
all 11683
spec 23 10548 1273
spec 11684 10590 11685
spec 11680 10605 11686
subst 10729 10777 10733 11677 11687
subst 10729 10733 10664 10775 11688
refl 10725
law 11690
subst 10728 10724 10664 11689 11691
+ 10618 1
+ 755 11678
= 11693 11694
+ 8849 5
+ 11696 1
= 11697 10702
all 11698
spec 23 756 1273
spec 11699 10591 11700
spec 11695 10605 11701
subst 10661 10725 10665 11692 11702
subst 10661 10665 10577 10723 11703
refl 10656
law 11705
subst 10660 10655 10577 11704 11706
+ 10619 1
+ 10550 11693
= 11708 11709
+ 10554 5
+ 11711 1
+ 10554 8
= 11712 11713
all 11714
spec 23 10546 1273
spec 11715 10592 11716
spec 11710 10605 11717
subst 10654 10656 10578 11707 11718
refl 10650
law 11720
subst 10653 10649 10578 11719 11721
+ 10620 1
+ 10549 11708
= 11723 11724
+ 10553 5
+ 11726 1
+ 10553 8
= 11727 11728
all 11729
spec 23 10545 1273
spec 11730 10593 11731
spec 11725 10605 11732
subst 10648 10650 10579 11722 11733
refl 10644
law 11735
subst 10647 10643 10579 11734 11736
+ 10621 1
+ 10549 11723
= 11738 11739
spec 11730 10594 11731
spec 11740 10605 11741
subst 10642 10644 10580 11737 11742
refl 10637
law 11744
subst 10641 10636 10580 11743 11745
+ 10622 1
+ 10549 11738
= 11747 11748
spec 11730 10595 11731
spec 11749 10605 11750
subst 10635 10637 10581 11746 11751
+ 10596 10355
+ 10622 10387
= 11754 11747
= 10387 1
+ 10553 10558
+ 10548 11757
+ 10546 11758
+ 10551 10556
+ 765 11760
+ 10548 11761
+ 10547 11762
+ 10546 11763
+ 11759 11764
+ 10558 10624
+ 10552 11766
+ 10550 11767
+ 10556 10623
+ 8894 11769
+ 10552 11770
+ 765 11771
+ 10550 11772
+ 11768 11773
= 11774 1
+ 11758 11764
+ 10546 11776
+ 11767 11773
+ 10550 11778
= 11779 10659
= 11778 1
+ 10547 10601
+ 10546 11782
+ 10548 11783
+ 765 10629
+ 10550 11785
+ 10552 11786
= 11787 1
+ 10548 11782
+ 10546 11789
+ 10552 11785
+ 10550 11791
= 11792 10659
spec 10753 10601 10760
refl 11790
law 11795
subst 11793 11789 10603 11794 11796
spec 10767 11782 10768
subst 11788 11790 10604 11797 11798
+ 11757 11764
+ 10548 11800
+ 11766 11773
+ 10552 11802
= 11803 10751
= 11802 1
+ 10551 10597
+ 765 11806
+ 10548 11807
+ 10547 11808
+ 10546 11809
+ 10553 11810
+ 10556 10625
+ 8894 11812
+ 10552 11813
+ 765 11814
+ 10550 11815
+ 10558 11816
= 11817 1
+ 10553 11809
+ 10546 11819
+ 10558 11815
+ 10550 11821
= 11822 10659
= 11821 1
+ 10553 11808
+ 10547 11825
+ 10558 11814
+ 765 11827
= 11828 10697
= 11827 1
+ 10553 11807
+ 10548 11831
+ 10558 11813
+ 10552 11833
= 11834 10751
= 11833 1
+ 10553 11806
+ 765 11837
+ 10558 11812
+ 8894 11839
= 11840 11123
+ 10558 11125
+ 10556 10823
= 11842 11843
+ 10624 8
+ 10624 1
+ 5 11846
= 11845 11847
all 11848
spec 34 10553 1273
spec 11849 10551 11850
spec 11844 10597 11851
refl 11838
law 11853
subst 11841 11837 10599 11852 11854
+ 10558 11123
+ 8894 10823
= 11856 11857
spec 11849 765 11850
spec 11858 11806 11859
subst 11836 11838 10600 11855 11860
refl 11832
law 11862
subst 11835 11831 10600 11861 11863
+ 10558 10751
+ 10552 10823
= 11865 11866
spec 11849 10548 11850
spec 11867 11807 11868
subst 11830 11832 10601 11864 11869
refl 11826
law 11871
subst 11829 11825 10601 11870 11872
+ 10558 10697
+ 765 10823
= 11874 11875
spec 11849 10547 11850
spec 11876 11808 11877
subst 11824 11826 11782 11873 11878
refl 11820
law 11880
subst 11823 11819 11782 11879 11881
+ 10558 10659
+ 10550 10823
= 11883 11884
spec 11849 10546 11850
spec 11885 11809 11886
subst 11818 11820 11783 11882 11887
+ 10558 11764
+ 10553 11889
+ 10624 11773
+ 10558 11891
= 11892 10823
= 11891 1
+ 10558 11763
+ 10546 11895
+ 10624 11772
+ 10550 11897
= 11898 10659
= 11897 1
+ 10558 11762
+ 10547 11901
+ 10624 11771
+ 765 11903
= 11904 10697
= 11903 1
+ 10558 11761
+ 10548 11907
+ 10624 11770
+ 10552 11909
= 11910 10751
= 11909 1
+ 10558 11760
+ 765 11913
+ 10624 11769
+ 8894 11915
= 11916 11123
= 11915 1
+ 10558 10556
+ 10551 11919
+ 10624 10623
+ 10556 11921
= 11922 11125
+ 1 10624
= 11846 11924
spec 15 10558 1273
spec 11925 10556 11926
refl 11920
law 11928
subst 11923 11919 10597 11927 11929
+ 10624 11125
+ 10556 11846
= 11931 11932
* 216 420
+ 11934 8
+ 11934 1
+ 5 11936
= 11935 11937
all 11938
spec 34 10558 1273
spec 11939 10551 11940
spec 11933 10556 11941
subst 11918 11920 11806 11930 11942
refl 11914
law 11944
subst 11917 11913 11806 11943 11945
+ 10624 11123
+ 8894 11846
= 11947 11948
spec 11939 765 11940
spec 11949 11760 11950
subst 11912 11914 11807 11946 11951
refl 11908
law 11953
subst 11911 11907 11807 11952 11954
+ 10624 10751
+ 10552 11846
= 11956 11957
spec 11939 10548 11940
spec 11958 11761 11959
subst 11906 11908 11808 11955 11960
refl 11902
law 11962
subst 11905 11901 11808 11961 11963
+ 10624 10697
+ 765 11846
= 11965 11966
spec 11939 10547 11940
spec 11967 11762 11968
subst 11900 11902 11809 11964 11969
refl 11896
law 11971
subst 11899 11895 11809 11970 11972
+ 10624 10659
+ 10550 11846
= 11974 11975
spec 11939 10546 11940
spec 11976 11763 11977
subst 11894 11896 11810 11973 11978
refl 11890
law 11980
subst 11893 11889 11810 11979 11981
+ 11766 1
+ 10558 11846
= 11983 11984
+ 10624 5
+ 11986 1
= 11987 11845
all 11988
spec 23 10553 1273
spec 11989 10558 11990
spec 11985 11764 11991
subst 11805 11890 11811 11982 11992
subst 11805 11811 11783 11888 11993
refl 11801
law 11995
subst 11804 11800 11783 11994 11996
+ 11767 1
+ 10552 11983
= 11998 11999
spec 11684 11757 11685
spec 12000 11764 12001
subst 11781 11801 11784 11997 12002
subst 11781 11784 10604 11799 12003
refl 11777
law 12005
subst 11780 11776 10604 12004 12006
+ 11768 1
+ 10550 11998
= 12008 12009
spec 11715 11758 11716
spec 12010 11764 12011
subst 11775 11777 10605 12007 12012
+ 11759 10354
+ 11768 10386
= 12015 12008
= 10386 1
+ 10547 11761
+ 10546 10548
+ 12018 12019
+ 765 11770
+ 10550 10552
+ 12021 12022
= 12023 1
+ 10546 11762
+ 10547 12025
+ 765 10659
+ 10550 10697
= 12027 12028
+ 8894 8
+ 5 11123
= 12030 12031
all 12032
spec 34 10547 1273
spec 12033 10546 12034
spec 12029 11762 12035
+ 11761 12019
+ 10547 12037
+ 11770 12022
+ 765 12039
= 12040 10697
= 12039 1
+ 10548 11760
+ 10546 12043
+ 765 12044
+ 10552 11769
+ 10550 12046
+ 8894 12047
= 12048 1
+ 765 12043
+ 10546 12050
+ 8894 12046
+ 10550 12052
= 12053 10659
+ 8894 10751
+ 10552 11123
= 12055 12056
+ 8863 8
+ 8863 1
+ 5 12059
= 12058 12060
all 12061
spec 34 765 1273
spec 12062 10548 12063
spec 12057 11760 12064
refl 12051
law 12066
subst 12054 12050 11762 12065 12067
+ 8894 10659
+ 10550 11123
= 12069 12070
spec 12062 10546 12063
spec 12071 12043 12072
subst 12049 12051 12025 12068 12073
+ 11760 12019
+ 765 12075
+ 11769 12022
+ 8894 12077
= 12078 11123
= 12077 1
+ 10548 10556
+ 10546 12081
+ 10551 12082
+ 10552 10623
+ 10550 12084
+ 10556 12085
= 12086 1
+ 10551 12081
+ 10546 12088
+ 10556 12084
+ 10550 12090
= 12091 10659
+ 10556 10751
+ 10552 11125
= 12093 12094
+ 10623 8
+ 5 11503
= 12096 12097
all 12098
spec 34 10551 1273
spec 12099 10548 12100
spec 12095 10556 12101
refl 12089
law 12103
subst 12092 12088 12043 12102 12104
+ 10556 10659
+ 10550 11125
= 12106 12107
spec 12099 10546 12100
spec 12108 12081 12109
subst 12087 12089 12044 12105 12110
+ 10556 12019
+ 10551 12112
+ 10623 12022
+ 10556 12114
= 12115 11125
= 12114 1
+ 10556 10548
+ 10546 12118
+ 10623 10552
+ 10550 12120
= 12121 10659
+ 1 10623
= 11503 12123
spec 15 10556 1273
spec 12124 10548 12125
refl 12119
law 12127
subst 12122 12118 12081 12126 12128
+ 10623 10659
+ 10550 11503
= 12130 12131
* 216 281
+ 12133 8
+ 12133 1
+ 5 12135
= 12134 12136
all 12137
spec 34 10556 1273
spec 12138 10546 12139
spec 12132 10548 12140
subst 12117 12119 12082 12129 12141
refl 12113
law 12143
subst 12116 12112 12082 12142 12144
+ 11769 1
+ 10556 11503
= 12146 12147
+ 10623 5
+ 12149 1
= 12150 12096
all 12151
spec 23 10551 1273
spec 12152 10556 12153
spec 12148 12019 12154
subst 12080 12113 12083 12145 12155
subst 12080 12083 12044 12111 12156
refl 12076
law 12158
subst 12079 12075 12044 12157 12159
+ 11770 1
+ 8894 12146
= 12161 12162
+ 8863 5
+ 12164 1
= 12165 12058
all 12166
spec 23 765 1273
spec 12167 11760 12168
spec 12163 12019 12169
subst 12042 12076 12045 12160 12170
subst 12042 12045 12025 12074 12171
refl 12038
law 12173
subst 12041 12037 12025 12172 12174
+ 12021 1
+ 765 12161
= 12176 12177
+ 8894 5
+ 12179 1
= 12180 12030
all 12181
spec 23 10547 1273
spec 12182 11761 12183
spec 12178 12019 12184
subst 12024 12038 12026 12175 12185
subst 12024 12026 11764 12036 12186
+ 12018 10330
+ 12021 10361
= 12189 12176
= 10361 1
+ 10548 10546
+ 1 10552
= 10751 12193
spec 15 10548 1273
spec 12194 10546 12195
+ 10548 9924
+ 10552 10335
= 12198 10751
* 1 267
= 382 12200
spec 63 216 1273
spec 12201 17 12202
refl 12197
law 12204
subst 12199 9924 10546 12203 12205
+ 1 10335
= 10361 12207
* 1 216
= 220 12209
spec 63 215 1273
spec 12210 99 12211
refl 10330
law 12213
subst 12208 10329 10548 12212 12214
subst 12191 12197 12192 12206 12215
subst 12191 12192 12019 12196 12216
refl 12188
law 12218
subst 12190 10330 12019 12217 12219
+ 1 10361
= 10386 12221
= 10385 1
+ 10547 765
+ 12224 11760
+ 765 8894
+ 12226 1
+ 765 11123
= 12227 12228
spec 12182 765 12183
spec 12229 11760 12230
+ 12224 581
+ 12226 10384
= 12233 12227
= 10384 1
+ 10556 10551
spec 12124 10551 12125
+ 10556 580
+ 10623 579
= 12239 11503
spec 12210 168 12211
refl 12238
law 12242
subst 12240 580 10551 12241 12243
+ 1 579
= 10384 12245
spec 12201 170 12202
refl 581
law 12248
subst 12246 579 10556 12247 12249
subst 12235 12238 12236 12244 12250
subst 12235 12236 11760 12237 12251
refl 12232
law 12253
subst 12234 581 11760 12252 12254
+ 1 10384
= 10385 12256
= 10383 1
+ 765 10547
+ 1 8894
= 11123 12260
spec 15 765 1273
spec 12261 10547 12262
+ 765 10351
+ 8894 10350
= 12265 11123
* 281 1
= 12267 750
spec 63 267 1273
spec 12268 17 12269
refl 12264
law 12271
subst 12266 10351 10547 12270 12272
+ 1 10350
= 10383 12274
* 275 1
= 12276 741
spec 63 281 1273
spec 12277 99 12278
refl 10352
law 12280
subst 12275 10350 765 12279 12281
subst 12258 12264 12259 12273 12282
subst 12258 12259 12224 12263 12283
refl 10353
law 12285
subst 12257 10352 12224 12284 12286
subst 12223 12232 12225 12255 12287
subst 12223 12225 12018 12231 12288
refl 10354
law 12290
subst 12222 10353 12018 12289 12291
subst 12017 12188 12020 12220 12292
subst 12017 12020 11764 12187 12293
refl 12014
law 12295
subst 12016 10354 11764 12294 12296
+ 1 10386
= 10387 12298
= 10382 1
+ 11757 12019
+ 11766 12022
= 12302 1
+ 10548 10558
+ 10546 12304
+ 10553 12305
+ 10552 10624
+ 10550 12307
+ 10558 12308
= 12309 1
+ 10553 12304
+ 10546 12311
+ 10558 12307
+ 10550 12313
= 12314 10659
spec 11867 10558 11868
refl 12312
law 12317
subst 12315 12311 11758 12316 12318
spec 11885 12304 11886
subst 12310 12312 11759 12319 12320
+ 10558 12019
+ 10553 12322
+ 10624 12022
+ 10558 12324
= 12325 10823
= 12324 1
+ 10558 10548
+ 10546 12328
+ 10624 10552
+ 10550 12330
= 12331 10659
spec 11925 10548 11926
refl 12329
law 12334
subst 12332 12328 12304 12333 12335
spec 11976 10548 11977
subst 12327 12329 12305 12336 12337
refl 12323
law 12339
subst 12326 12322 12305 12338 12340
spec 11985 12019 11991
subst 12303 12323 12306 12341 12342
subst 12303 12306 11759 12321 12343
+ 11757 10330
+ 11766 10361
= 12346 11983
refl 12345
law 12348
subst 12347 10330 12019 12217 12349
= 10382 12221
= 10381 1
+ 10558 10553
spec 11925 10553 11926
+ 10558 665
+ 10624 664
= 12356 11846
spec 12268 168 12269
refl 12355
law 12359
subst 12357 665 10553 12358 12360
+ 1 664
= 10381 12362
spec 12277 170 12278
refl 666
law 12365
subst 12363 664 10558 12364 12366
subst 12352 12355 12353 12361 12367
subst 12352 12353 11757 12354 12368
refl 10349
law 12370
subst 12351 666 11757 12369 12371
subst 12300 12345 12301 12350 12372
subst 12300 12301 11759 12344 12373
refl 10355
law 12375
subst 12299 10349 11759 12374 12376
subst 11756 12014 11765 12297 12377
subst 11756 11765 10605 12013 12378
refl 11753
law 12380
subst 11755 10355 10605 12379 12381
+ 1 10387
= 10388 12383
= 10380 1
+ 10548 10587
+ 756 12386
+ 10546 12387
+ 10549 10549
+ 10549 12389
+ 10545 12390
+ 10545 12391
+ 10545 12392
+ 12388 12393
+ 10552 10613
+ 755 12395
+ 10550 12396
+ 10553 10553
+ 10553 12398
+ 10549 12399
+ 10549 12400
+ 10549 12401
+ 12397 12402
= 12403 1
+ 10545 10592
+ 10545 12405
+ 10545 12406
+ 10546 12407
+ 10549 10618
+ 10549 12409
+ 10549 12410
+ 10550 12411
= 12412 1
+ 10546 12406
+ 10545 12414
+ 10550 12410
+ 10549 12416
= 12417 10640
= 12416 1
+ 10546 12405
+ 10545 12420
+ 10550 12409
+ 10549 12422
= 12423 10640
+ 10550 10640
+ 10549 10659
= 12425 12426
+ 5 11027
= 11713 12428
all 12429
spec 34 10546 1273
spec 12430 10545 12431
spec 12427 10592 12432
refl 12421
law 12434
subst 12424 12420 10594 12433 12435
spec 12427 12405 12432
subst 12419 12421 10595 12436 12437
refl 12415
law 12439
subst 12418 12414 10595 12438 12440
spec 12427 12406 12432
subst 12413 12415 10596 12441 12442
+ 12387 12393
+ 10546 12444
+ 12396 12402
+ 10550 12446
= 12447 10659
= 12446 1
+ 10545 10591
+ 10545 12450
+ 10545 12451
+ 756 12452
+ 10549 10617
+ 10549 12454
+ 10549 12455
+ 755 12456
= 12457 1
+ 756 12451
+ 10545 12459
+ 755 12455
+ 10549 12461
= 12462 10640
= 12461 1
+ 756 12450
+ 10545 12465
+ 755 12454
+ 10549 12467
= 12468 10640
+ 755 10640
+ 10549 10699
= 12470 12471
spec 10706 10545 10707
spec 12472 10591 12473
refl 12466
law 12475
subst 12469 12465 12405 12474 12476
spec 12472 12450 12473
subst 12464 12466 12406 12477 12478
refl 12460
law 12480
subst 12463 12459 12406 12479 12481
spec 12472 12451 12473
subst 12458 12460 12407 12482 12483
+ 12386 12393
+ 756 12485
+ 12395 12402
+ 755 12487
= 12488 10699
= 12487 1
+ 10545 10590
+ 10545 12491
+ 10545 12492
+ 10548 12493
+ 10549 10616
+ 10549 12495
+ 10549 12496
+ 10552 12497
= 12498 1
+ 10548 12492
+ 10545 12500
+ 10552 12496
+ 10549 12502
= 12503 10640
= 12502 1
+ 10548 12491
+ 10545 12506
+ 10552 12495
+ 10549 12508
= 12509 10640
+ 10552 10640
+ 10549 10751
= 12511 12512
spec 10758 10545 10759
spec 12513 10590 12514
refl 12507
law 12516
subst 12510 12506 12450 12515 12517
spec 12513 12491 12514
subst 12505 12507 12451 12518 12519
refl 12501
law 12521
subst 12504 12500 12451 12520 12522
spec 12513 12492 12514
subst 12499 12501 12452 12523 12524
+ 10587 12393
+ 10548 12526
+ 10613 12402
+ 10552 12528
= 12529 10751
= 12528 1
+ 10549 10586
+ 10549 12532
+ 10549 12533
+ 10545 12534
+ 10545 12535
+ 10545 12536
+ 10550 12537
+ 10553 10612
+ 10553 12539
+ 10553 12540
+ 10549 12541
+ 10549 12542
+ 10549 12543
+ 10554 12544
= 12545 1
+ 10550 12536
+ 10545 12547
+ 10554 12543
+ 10549 12549
= 12550 10640
= 12549 1
+ 10550 12535
+ 10545 12553
+ 10554 12542
+ 10549 12555
= 12556 10640
= 12555 1
+ 10550 12534
+ 10545 12559
+ 10554 12541
+ 10549 12561
= 12562 10640
= 12561 1
+ 10550 12533
+ 10549 12565
+ 10554 12540
+ 10553 12567
= 12568 10819
= 12567 1
+ 10550 12532
+ 10549 12571
+ 10554 12539
+ 10553 12573
= 12574 10819
+ 10554 10819
+ 10553 11027
= 12576 12577
spec 11034 10549 11035
spec 12578 10586 12579
refl 12572
law 12581
subst 12575 12571 10588 12580 12582
spec 12578 12532 12579
subst 12570 12572 10589 12583 12584
refl 12566
law 12586
subst 12569 12565 10589 12585 12587
spec 12578 12533 12579
subst 12564 12566 10590 12588 12589
refl 12560
law 12591
subst 12563 12559 10590 12590 12592
+ 10554 10640
+ 10549 11027
= 12594 12595
spec 11034 10545 11035
spec 12596 12534 12597
subst 12558 12560 12491 12593 12598
refl 12554
law 12600
subst 12557 12553 12491 12599 12601
spec 12596 12535 12597
subst 12552 12554 12492 12602 12603
refl 12548
law 12605
subst 12551 12547 12492 12604 12606
spec 12596 12536 12597
subst 12546 12548 12493 12607 12608
+ 10586 12393
+ 10550 12610
+ 10612 12402
+ 10554 12612
= 12613 11027
= 12612 1
+ 10549 10585
+ 10549 12616
+ 10549 12617
+ 10545 12618
+ 10545 12619
+ 10545 12620
+ 10552 12621
+ 10553 10611
+ 10553 12623
+ 10553 12624
+ 10549 12625
+ 10549 12626
+ 10549 12627
+ 10557 12628
= 12629 1
+ 10552 12620
+ 10545 12631
+ 10557 12627
+ 10549 12633
= 12634 10640
= 12633 1
+ 10552 12619
+ 10545 12637
+ 10557 12626
+ 10549 12639
= 12640 10640
= 12639 1
+ 10552 12618
+ 10545 12643
+ 10557 12625
+ 10549 12645
= 12646 10640
= 12645 1
+ 10552 12617
+ 10549 12649
+ 10557 12624
+ 10553 12651
= 12652 10819
= 12651 1
+ 10552 12616
+ 10549 12655
+ 10557 12623
+ 10553 12657
= 12658 10819
+ 10557 10819
+ 10553 10755
= 12660 12661
spec 11133 10549 11134
spec 12662 10585 12663
refl 12656
law 12665
subst 12659 12655 12532 12664 12666
spec 12662 12616 12663
subst 12654 12656 12533 12667 12668
refl 12650
law 12670
subst 12653 12649 12533 12669 12671
spec 12662 12617 12663
subst 12648 12650 12534 12672 12673
refl 12644
law 12675
subst 12647 12643 12534 12674 12676
+ 10557 10640
+ 10549 10755
= 12678 12679
spec 11133 10545 11134
spec 12680 12618 12681
subst 12642 12644 12535 12677 12682
refl 12638
law 12684
subst 12641 12637 12535 12683 12685
spec 12680 12619 12681
subst 12636 12638 12536 12686 12687
refl 12632
law 12689
subst 12635 12631 12536 12688 12690
spec 12680 12620 12681
subst 12630 12632 12537 12691 12692
+ 10585 12393
+ 10552 12694
+ 10611 12402
+ 10557 12696
= 12697 10755
= 12696 1
+ 10549 10584
+ 10549 12700
+ 10549 12701
+ 10545 12702
+ 10545 12703
+ 10545 12704
+ 10554 12705
+ 10553 10610
+ 10553 12707
+ 10553 12708
+ 10549 12709
+ 10549 12710
+ 10549 12711
+ 10607 12712
= 12713 1
+ 10554 12704
+ 10545 12715
+ 10607 12711
+ 10549 12717
= 12718 10640
= 12717 1
+ 10554 12703
+ 10545 12721
+ 10607 12710
+ 10549 12723
= 12724 10640
= 12723 1
+ 10554 12702
+ 10545 12727
+ 10607 12709
+ 10549 12729
= 12730 10640
= 12729 1
+ 10554 12701
+ 10549 12733
+ 10607 12708
+ 10553 12735
= 12736 10819
= 12735 1
+ 10554 12700
+ 10549 12739
+ 10607 12707
+ 10553 12741
= 12742 10819
+ 10607 10819
+ 10553 11031
= 12744 12745
spec 11257 10549 11258
spec 12746 10584 12747
refl 12740
law 12749
subst 12743 12739 12616 12748 12750
spec 12746 12700 12747
subst 12738 12740 12617 12751 12752
refl 12734
law 12754
subst 12737 12733 12617 12753 12755
spec 12746 12701 12747
subst 12732 12734 12618 12756 12757
refl 12728
law 12759
subst 12731 12727 12618 12758 12760
+ 10607 10640
+ 10549 11031
= 12762 12763
spec 11257 10545 11258
spec 12764 12702 12765
subst 12726 12728 12619 12761 12766
refl 12722
law 12768
subst 12725 12721 12619 12767 12769
spec 12764 12703 12765
subst 12720 12722 12620 12770 12771
refl 12716
law 12773
subst 12719 12715 12620 12772 12774
spec 12764 12704 12765
subst 12714 12716 12621 12775 12776
+ 10584 12393
+ 10554 12778
+ 10610 12402
+ 10607 12780
= 12781 11031
= 12780 1
+ 10549 10557
+ 10549 12784
+ 10549 12785
+ 10545 12786
+ 10545 12787
+ 10545 12788
+ 10555 12789
+ 10553 10609
+ 10553 12791
+ 10553 12792
+ 10549 12793
+ 10549 12794
+ 10549 12795
+ 10608 12796
= 12797 1
+ 10555 12788
+ 10545 12799
+ 10608 12795
+ 10549 12801
= 12802 10640
= 12801 1
+ 10555 12787
+ 10545 12805
+ 10608 12794
+ 10549 12807
= 12808 10640
= 12807 1
+ 10555 12786
+ 10545 12811
+ 10608 12793
+ 10549 12813
= 12814 10640
= 12813 1
+ 10555 12785
+ 10549 12817
+ 10608 12792
+ 10553 12819
= 12820 10819
= 12819 1
+ 10555 12784
+ 10549 12823
+ 10608 12791
+ 10553 12825
= 12826 10819
+ 10608 10819
+ 10553 11383
= 12828 12829
spec 11391 10549 11392
spec 12830 10557 12831
refl 12824
law 12833
subst 12827 12823 12700 12832 12834
spec 12830 12784 12831
subst 12822 12824 12701 12835 12836
refl 12818
law 12838
subst 12821 12817 12701 12837 12839
spec 12830 12785 12831
subst 12816 12818 12702 12840 12841
refl 12812
law 12843
subst 12815 12811 12702 12842 12844
+ 10608 10640
+ 10549 11383
= 12846 12847
spec 11391 10545 11392
spec 12848 12786 12849
subst 12810 12812 12703 12845 12850
refl 12806
law 12852
subst 12809 12805 12703 12851 12853
spec 12848 12787 12849
subst 12804 12806 12704 12854 12855
refl 12800
law 12857
subst 12803 12799 12704 12856 12858
spec 12848 12788 12849
subst 12798 12800 12705 12859 12860
+ 10557 12393
+ 10555 12862
+ 10609 12402
+ 10608 12864
= 12865 11383
= 12864 1
+ 10557 12392
+ 10545 12868
+ 10609 12401
+ 10549 12870
= 12871 10640
= 12870 1
+ 10557 12391
+ 10545 12874
+ 10609 12400
+ 10549 12876
= 12877 10640
= 12876 1
+ 10557 12390
+ 10545 12880
+ 10609 12399
+ 10549 12882
= 12883 10640
= 12882 1
+ 10557 12389
+ 10549 12886
+ 10609 12398
+ 10553 12888
= 12889 10819
= 12888 1
+ 10557 10549
+ 10549 12892
+ 10609 10553
+ 10553 12894
= 12895 10819
+ 1 10609
= 11130 12897
spec 15 10557 1273
spec 12898 10549 12899
refl 12893
law 12901
subst 12896 12892 12784 12900 12902
+ 10609 10819
+ 10553 11130
= 12904 12905
spec 11512 10549 11513
spec 12906 10549 12907
subst 12891 12893 12785 12903 12908
refl 12887
law 12910
subst 12890 12886 12785 12909 12911
spec 12906 12389 12907
subst 12885 12887 12786 12912 12913
refl 12881
law 12915
subst 12884 12880 12786 12914 12916
+ 10609 10640
+ 10549 11130
= 12918 12919
spec 11512 10545 11513
spec 12920 12390 12921
subst 12879 12881 12787 12917 12922
refl 12875
law 12924
subst 12878 12874 12787 12923 12925
spec 12920 12391 12921
subst 12873 12875 12788 12926 12927
refl 12869
law 12929
subst 12872 12868 12788 12928 12930
spec 12920 12392 12921
subst 12867 12869 12789 12931 12932
refl 12863
law 12934
subst 12866 12862 12789 12933 12935
spec 11585 12393 11591
subst 12783 12863 12790 12936 12937
subst 12783 12790 12705 12861 12938
refl 12779
law 12940
subst 12782 12778 12705 12939 12941
spec 11600 12393 11606
subst 12699 12779 12706 12942 12943
subst 12699 12706 12621 12777 12944
refl 12695
law 12946
subst 12698 12694 12621 12945 12947
spec 11615 12393 11621
subst 12615 12695 12622 12948 12949
subst 12615 12622 12537 12693 12950
refl 12611
law 12952
subst 12614 12610 12537 12951 12953
spec 11630 12393 11636
subst 12531 12611 12538 12954 12955
subst 12531 12538 12493 12609 12956
refl 12527
law 12958
subst 12530 12526 12493 12957 12959
+ 12395 1
+ 10552 11628
= 12961 12962
spec 11684 10587 11685
spec 12963 12393 12964
subst 12490 12527 12494 12960 12965
subst 12490 12494 12452 12525 12966
refl 12486
law 12968
subst 12489 12485 12452 12967 12969
+ 12396 1
+ 755 12961
= 12971 12972
spec 11699 12386 11700
spec 12973 12393 12974
subst 12449 12486 12453 12970 12975
subst 12449 12453 12407 12484 12976
refl 12445
law 12978
subst 12448 12444 12407 12977 12979
+ 12397 1
+ 10550 12971
= 12981 12982
spec 11715 12387 11716
spec 12983 12393 12984
subst 12404 12445 12408 12980 12985
subst 12404 12408 10596 12443 12986
+ 12388 10347
+ 12397 10379
= 12989 12981
= 10379 1
+ 12393 0
add0 12393
law 12993
+ 12393 10346
+ 12402 10378
+ 12402 1
= 12996 12997
= 10378 1
* 0 12019
spec 49 12019 1273
= 10378 48
refl 10346
law 13003
subst 13002 10330 12019 12217 13004
subst 12999 13000 0 13001 13005
refl 12995
law 13007
subst 12998 10346 0 13006 13008
+ 1 10378
= 10379 13010
= 10377 1
+ 10545 10549
* 3234 13013
+ 10549 10553
* 3234 13015
= 13016 1
+ 10545 12389
+ 10545 13018
+ 13013 13019
+ 10549 12398
+ 10549 13021
+ 13015 13022
= 13023 1
+ 10549 13019
+ 10545 13025
+ 10553 13022
+ 10549 13027
= 13028 10640
= 13027 1
+ 10549 13018
+ 10545 13031
+ 10553 13021
+ 10549 13033
= 13034 10640
+ 10553 10640
+ 10549 10819
= 13036 13037
spec 10826 10545 10827
spec 13038 12389 13039
refl 13032
law 13041
subst 13035 13031 12391 13040 13042
spec 13038 13018 13039
subst 13030 13032 12392 13043 13044
refl 13026
law 13046
subst 13029 13025 12392 13045 13047
+ 13015 1
= 13049 13037
spec 11730 10549 11731
spec 13050 13019 13051
subst 13024 13026 12393 13048 13052
* 51 13013
* 3233 13013
+ 13054 13055
* 51 13015
* 3233 13015
+ 13057 13058
= 13059 1
+ 13013 13055
+ 13015 13058
= 13062 13049
= 13058 1
+ 13013 13013
+ 13015 13015
= 13066 1
+ 10549 13013
+ 10545 13068
+ 10553 13015
+ 10549 13070
= 13071 10640
spec 13038 10549 13039
refl 13069
law 13074
subst 13072 13068 13018 13073 13075
spec 13050 13013 13051
subst 13067 13069 13019 13076 13077
+ 13054 13054
+ 13057 13057
= 13080 1
+ 13013 13054
+ 13015 13057
= 13083 13049
= 13057 1
* 51 10545
* 51 10549
+ 13086 13087
* 51 10553
+ 13087 13089
= 13090 1
+ 10545 13087
+ 10549 13089
= 13093 10640
spec 53 10549 1273
refl 13092
law 13096
subst 13094 13087 10549 13095 13097
+ 1 13089
= 13090 13099
spec 53 10545 1273
refl 13088
law 13102
subst 13100 13086 10545 13101 13103
subst 13091 13092 13013 13098 13104
* 51 10640
+ 13087 52
= 13106 13107
spec 3299 10545 3300
spec 13108 10549 13109
subst 13085 13088 13013 13105 13110
refl 13082
law 13112
subst 13084 13054 13013 13111 13113
+ 1 13057
= 13080 13115
refl 13079
law 13117
subst 13116 13054 13013 13111 13118
subst 13081 13082 13065 13114 13119
spec 3315 13013 3321
subst 13064 13079 13065 13120 13121
subst 13064 13065 13019 13078 13122
refl 13061
law 13124
subst 13063 13055 13019 13123 13125
+ 1 13058
= 13059 13127
refl 13056
law 13129
subst 13128 13054 13013 13111 13130
subst 13060 13061 13020 13126 13131
spec 3336 13013 3337
subst 13017 13056 13020 13132 13133
subst 13017 13020 12393 13053 13134
* 3234 10327
* 3234 10359
= 13137 3334
= 10359 1
+ 10549 10545
+ 1 10553
= 10819 13141
spec 15 10549 1273
spec 13142 10545 13143
+ 10549 10326
+ 10553 10325
= 13146 10819
spec 12210 17 12211
refl 13145
law 13149
subst 13147 10326 10545 13148 13150
+ 1 10325
= 10359 13152
spec 12201 99 12202
refl 10327
law 13155
subst 13153 10325 10549 13154 13156
subst 13139 13145 13140 13151 13157
subst 13139 13140 13013 13144 13158
refl 13136
law 13160
subst 13138 10327 13013 13159 13161
* 1 10359
= 10377 13163
refl 10345
law 13165
subst 13164 278 3234 3577 13166
subst 13012 13136 13014 13162 13167
subst 13012 13014 12393 13135 13168
refl 10347
law 13170
subst 13011 10345 12393 13169 13171
subst 12991 12995 12992 13009 13172
subst 12991 12992 12393 12994 13173
refl 12988
law 13175
subst 12990 10347 12393 13174 13176
+ 1 10379
= 10380 13178
= 10376 1
+ 10550 10584
+ 10548 13181
+ 10552 10554
+ 756 13183
+ 10546 13184
+ 13182 13185
+ 10554 10610
+ 10552 13187
+ 10557 10607
+ 755 13189
+ 10550 13190
+ 13188 13191
= 13192 1
+ 756 10587
+ 10546 13194
+ 10548 13195
+ 755 10613
+ 10550 13197
+ 10552 13198
= 13199 1
+ 10548 13194
+ 10546 13201
+ 10552 13197
+ 10550 13203
= 13204 10659
+ 10552 10699
+ 755 10751
= 13206 13207
spec 10758 756 10759
spec 13208 10587 13209
refl 13202
law 13211
subst 13205 13201 12387 13210 13212
spec 10767 13194 10768
subst 13200 13202 12388 13213 13214
+ 13181 13185
+ 10548 13216
+ 13187 13191
+ 10552 13218
= 13219 10751
= 13218 1
+ 756 10586
+ 10546 13222
+ 10550 13223
+ 755 10612
+ 10550 13225
+ 10554 13226
= 13227 1
+ 10550 13222
+ 10546 13229
+ 10554 13225
+ 10550 13231
= 13232 10659
+ 10554 10699
+ 755 11027
= 13234 13235
spec 11034 756 11035
spec 13236 10586 13237
refl 13230
law 13239
subst 13233 13229 13194 13238 13240
spec 11057 13222 11058
subst 13228 13230 13195 13241 13242
+ 10584 13185
+ 10550 13244
+ 10610 13191
+ 10554 13246
= 13247 11027
= 13246 1
+ 10554 10557
+ 10552 13250
+ 756 13251
+ 10546 13252
+ 10555 13253
+ 10607 10609
+ 10557 13255
+ 755 13256
+ 10550 13257
+ 10608 13258
= 13259 1
+ 10555 13252
+ 10546 13261
+ 10608 13257
+ 10550 13263
= 13264 10659
= 13263 1
+ 10555 13251
+ 756 13267
+ 10608 13256
+ 755 13269
= 13270 10699
= 13269 1
+ 10555 13250
+ 10552 13273
+ 10608 13255
+ 10557 13275
= 13276 10755
+ 10608 11031
+ 10607 11383
= 13278 13279
spec 11391 10554 11392
spec 13280 10557 13281
refl 13274
law 13283
subst 13277 13273 10585 13282 13284
+ 10608 10755
+ 10557 11383
= 13286 13287
spec 11391 10552 11392
spec 13288 13250 13289
subst 13272 13274 10586 13285 13290
refl 13268
law 13292
subst 13271 13267 10586 13291 13293
+ 10608 10699
+ 755 11383
= 13295 13296
spec 11391 756 11392
spec 13297 13251 13298
subst 13266 13268 13222 13294 13299
refl 13262
law 13301
subst 13265 13261 13222 13300 13302
spec 11441 13252 11442
subst 13260 13262 13223 13303 13304
+ 10557 13185
+ 10555 13306
+ 10609 13191
+ 10608 13308
= 13309 11383
= 13308 1
+ 10557 13184
+ 10546 13312
+ 10609 13190
+ 10550 13314
= 13315 10659
= 13314 1
+ 10557 13183
+ 756 13318
+ 10609 13189
+ 755 13320
= 13321 10699
= 13320 1
+ 10557 10554
+ 10552 13324
+ 10609 10607
+ 10557 13326
= 13327 10755
spec 12898 10554 12899
refl 13325
law 13330
subst 13328 13324 13250 13329 13331
+ 10609 10755
+ 10557 11130
= 13333 13334
spec 11512 10552 11513
spec 13335 10554 13336
subst 13323 13325 13251 13332 13337
refl 13319
law 13339
subst 13322 13318 13251 13338 13340
+ 10609 10699
+ 755 11130
= 13342 13343
spec 11512 756 11513
spec 13344 13183 13345
subst 13317 13319 13252 13341 13346
refl 13313
law 13348
subst 13316 13312 13252 13347 13349
spec 11571 13184 11572
subst 13311 13313 13253 13350 13351
refl 13307
law 13353
subst 13310 13306 13253 13352 13354
spec 11585 13185 11591
subst 13249 13307 13254 13355 13356
subst 13249 13254 13223 13305 13357
refl 13245
law 13359
subst 13248 13244 13223 13358 13360
+ 13187 1
+ 10554 11583
= 13362 13363
spec 11634 10584 11635
spec 13364 13185 13365
subst 13221 13245 13224 13361 13366
subst 13221 13224 13195 13243 13367
refl 13217
law 13369
subst 13220 13216 13195 13368 13370
+ 13188 1
+ 10552 13362
= 13372 13373
spec 11684 13181 11685
spec 13374 13185 13375
subst 13193 13217 13196 13371 13376
subst 13193 13196 12388 13215 13377
+ 13182 10343
+ 13188 10375
= 13380 13372
= 10375 1
+ 216 281
* 13383 169
+ 267 275
+ 99 170
* 13385 13386
= 13387 1
+ 10546 10552
+ 756 10554
+ 13389 13390
+ 10550 10557
+ 755 10607
+ 13392 13393
= 13394 1
+ 10552 13390
+ 10546 13396
+ 10557 13393
+ 10550 13398
= 13399 10659
+ 10557 10699
+ 755 10755
= 13401 13402
spec 11133 756 11134
spec 13403 10554 13404
refl 13397
law 13406
subst 13400 13396 13184 13405 13407
+ 13392 1
= 13409 11173
spec 11715 10552 11716
spec 13410 13390 13411
subst 13395 13397 13185 13408 13412
* 216 169
* 281 169
+ 13414 13415
* 267 13386
* 275 13386
+ 13417 13418
= 13419 1
+ 13389 13415
+ 13392 13418
= 13422 13409
= 13418 1
+ 10336 648
+ 10367 668
= 13426 1
+ 756 648
+ 755 668
= 13429 10699
spec 12277 168 12278
refl 13428
law 13432
subst 13430 648 10554 13431 13433
+ 1 668
= 13426 13435
spec 12277 17 12278
refl 13425
law 13438
subst 13436 10336 756 13437 13439
subst 13427 13428 13390 13434 13440
* 275 100
+ 10367 12276
= 13442 13443
* 420 8
* 420 5
* 420 1
+ 13446 13447
= 13445 13448
all 13449
spec 71 281 1273
spec 13450 17 13451
spec 13444 168 13452
subst 13424 13425 13390 13441 13453
refl 13421
law 13455
subst 13423 13415 13390 13454 13456
+ 1 13418
= 13419 13458
= 13417 1
+ 9924 584
+ 10335 647
= 13462 1
+ 10546 584
+ 10550 647
= 13465 10659
spec 12201 168 12202
refl 13464
law 13468
subst 13466 584 10552 13467 13469
+ 1 647
= 13462 13471
refl 13461
law 13473
subst 13472 9924 10546 12203 13474
subst 13463 13464 13389 13470 13475
* 267 100
+ 10335 382
= 13477 13478
* 281 8
* 281 5
+ 13481 12267
= 13480 13482
all 13483
spec 71 216 1273
spec 13484 17 13485
spec 13479 168 13486
subst 13460 13461 13389 13476 13487
refl 13416
law 13489
subst 13459 13414 13389 13488 13490
subst 13420 13421 13391 13457 13491
* 13385 1
+ 382 12276
= 13493 13494
* 5981 1
+ 12267 56
= 13496 13497
all 13498
spec 77 216 1273
spec 13499 281 13500
spec 13495 169 13501
subst 13388 13416 13391 13492 13502
subst 13388 13391 13185 13413 13503
* 13383 197
* 13385 295
= 13506 13493
+ 1 170
= 6635 13508
spec 15 168 1273
spec 13509 17 13510
refl 13505
law 13512
subst 13507 197 169 13511 13513
* 1 295
= 10375 13515
+ 1 275
= 6006 13517
spec 15 281 1273
spec 13518 216 13519
refl 10343
law 13521
subst 13516 282 13383 13520 13522
subst 13382 13505 13384 13514 13523
subst 13382 13384 13185 13504 13524
refl 13379
law 13526
subst 13381 10343 13185 13525 13527
+ 1 10375
= 10376 13529
= 10374 1
+ 215 267
* 13532 13386
+ 168 215
* 13383 13534
= 13535 1
+ 10548 10555
+ 13537 13392
+ 10552 10608
+ 10554 10609
+ 13539 13540
= 13541 1
+ 10555 13392
+ 10548 13543
+ 10608 13540
+ 10552 13545
= 13546 10751
+ 10608 11027
+ 10554 11383
= 13548 13549
spec 11391 10550 11392
spec 13550 10557 13551
refl 13544
law 13553
subst 13547 13543 13181 13552 13554
+ 13539 1
= 13556 11417
spec 11684 10555 11685
spec 13557 13392 13558
subst 13542 13544 13182 13555 13559
* 215 13386
+ 13561 13417
* 216 13534
* 281 13534
+ 13563 13564
= 13565 1
+ 13537 13417
+ 13539 13564
= 13568 13556
= 13564 1
+ 648 672
= 13571 1
+ 10554 672
= 13573 11027
spec 12268 170 12269
refl 13465
law 13576
subst 13574 647 10557 13575 13577
+ 1 672
= 13571 13579
spec 12268 99 12269
refl 13462
law 13582
subst 13580 10335 10550 13581 13583
subst 13572 13465 13392 13578 13584
* 281 251
+ 648 12267
= 13586 13587
* 275 8
* 275 5
+ 13590 12276
= 13589 13591
all 13592
spec 71 267 1273
spec 13593 99 13594
spec 13588 170 13595
subst 13570 13462 13392 13585 13596
refl 13567
law 13598
subst 13569 13417 13392 13597 13599
+ 1 13564
= 13565 13601
= 13563 1
+ 10329 583
+ 584 9411
= 13605 1
+ 10548 583
+ 10552 9411
= 13608 10751
spec 12210 170 12211
refl 13607
law 13611
subst 13609 583 10555 13610 13612
+ 1 9411
= 13605 13614
refl 13604
law 13616
subst 13615 10329 10548 12212 13617
subst 13606 13607 13537 13613 13618
* 216 251
+ 584 220
= 13620 13621
* 267 8
+ 379 382
= 13623 13624
all 13625
spec 71 215 1273
spec 13626 99 13627
spec 13622 170 13628
subst 13603 13604 13537 13619 13629
refl 13562
law 13631
subst 13602 13561 13537 13630 13632
subst 13566 13567 13538 13600 13633
* 13383 1
+ 220 12267
= 13635 13636
+ 267 5
* 13638 1
+ 382 56
= 13639 13640
all 13641
spec 77 215 1273
spec 13642 267 13643
spec 13637 13386 13644
subst 13536 13562 13538 13634 13645
subst 13536 13538 13182 13560 13646
* 13532 295
* 13383 293
= 13649 13635
+ 215 1
+ 1 215
= 13651 13652
spec 15 170 1273
spec 13653 99 13654
refl 13648
law 13656
subst 13650 295 13386 13655 13657
* 1 293
= 10374 13659
+ 1 281
= 5992 13661
spec 15 267 1273
spec 13662 215 13663
refl 10342
law 13665
subst 13660 1365 13532 13664 13666
subst 13531 13648 13533 13658 13667
subst 13531 13533 13182 13647 13668
refl 10344
law 13670
subst 13530 10342 13182 13669 13671
subst 13180 13379 13186 13528 13672
subst 13180 13186 12388 13378 13673
refl 10348
law 13675
subst 13179 10344 12388 13674 13676
subst 12385 12988 12394 13177 13677
subst 12385 12394 10596 12987 13678
refl 10356
law 13680
subst 12384 10348 10596 13679 13681
subst 10583 11753 10606 12382 13682
subst 10583 10606 10581 11752 13683
subst 10582 10356 10581 13684 13681
+ 10549 10600
+ 10548 13686
+ 10548 13687
+ 10548 13688
+ 10547 13689
+ 10546 13690
+ 10546 13691
+ 10546 13692
+ 10545 13693
+ 756 10589
+ 10545 13695
+ 10545 13696
+ 13694 13697
+ 10553 10628
+ 10552 13699
+ 10552 13700
+ 10552 13701
+ 765 13702
+ 10550 13703
+ 10550 13704
+ 10550 13705
+ 10549 13706
+ 755 10615
+ 10549 13708
+ 10549 13709
+ 13707 13710
= 13711 1
+ 13693 13697
+ 10545 13713
+ 13706 13710
+ 10549 13715
= 13716 10640
= 13715 1
+ 10545 10577
+ 10545 13719
+ 10546 13720
+ 755 10680
+ 765 13722
+ 10550 13723
+ 10550 13724
+ 10549 13725
+ 10549 13726
+ 10550 13727
= 13728 1
+ 10546 13719
+ 10545 13730
+ 10550 13726
+ 10549 13732
= 13733 10640
spec 12427 10577 12432
refl 13731
law 13736
subst 13734 13730 10579 13735 13737
spec 12427 13719 12432
subst 13729 13731 10580 13738 13739
+ 13692 13697
+ 10546 13741
+ 13705 13710
+ 10550 13743
= 13744 10659
= 13743 1
+ 10545 10576
+ 10545 13747
+ 10546 13748
+ 10549 13724
+ 10549 13750
+ 10550 13751
= 13752 1
+ 10546 13747
+ 10545 13754
+ 10550 13750
+ 10549 13756
= 13757 10640
spec 12427 10576 12432
refl 13755
law 13760
subst 13758 13754 13719 13759 13761
spec 12427 13747 12432
subst 13753 13755 13720 13762 13763
+ 13691 13697
+ 10546 13765
+ 13704 13710
+ 10550 13767
= 13768 10659
= 13767 1
+ 10545 10575
+ 10545 13771
+ 10546 13772
+ 10549 13723
+ 10549 13774
+ 10550 13775
= 13776 1
+ 10546 13771
+ 10545 13778
+ 10550 13774
+ 10549 13780
= 13781 10640
spec 12427 10575 12432
refl 13779
law 13784
subst 13782 13778 13747 13783 13785
spec 12427 13771 12432
subst 13777 13779 13748 13786 13787
+ 13690 13697
+ 10546 13789
+ 13703 13710
+ 10550 13791
= 13792 10659
= 13791 1
+ 10545 10574
+ 10545 13795
+ 10547 13796
+ 10549 13722
+ 10549 13798
+ 765 13799
= 13800 1
+ 10547 13795
+ 10545 13802
+ 765 13798
+ 10549 13804
= 13805 10640
+ 765 10640
+ 10549 10697
= 13807 13808
spec 12033 10545 12034
spec 13809 10574 13810
refl 13803
law 13812
subst 13806 13802 13771 13811 13813
spec 13809 13795 13810
subst 13801 13803 13772 13814 13815
+ 13689 13697
+ 10547 13817
+ 13702 13710
+ 765 13819
= 13820 10697
= 13819 1
+ 756 10572
+ 10545 13823
+ 10545 13824
+ 10548 13825
+ 755 10679
+ 10549 13827
+ 10549 13828
+ 10552 13829
= 13830 1
+ 10548 13824
+ 10545 13832
+ 10552 13828
+ 10549 13834
= 13835 10640
= 13834 1
+ 10548 13823
+ 10545 13838
+ 10552 13827
+ 10549 13840
= 13841 10640
spec 13208 10572 13209
refl 13839
law 13844
subst 13842 13838 10574 13843 13845
spec 12513 13823 12514
subst 13837 13839 13795 13846 13847
refl 13833
law 13849
subst 13836 13832 13795 13848 13850
spec 12513 13824 12514
subst 13831 13833 13796 13851 13852
+ 13688 13697
+ 10548 13854
+ 13701 13710
+ 10552 13856
= 13857 10751
= 13856 1
+ 756 10571
+ 10545 13860
+ 10545 13861
+ 10548 13862
+ 755 10678
+ 10549 13864
+ 10549 13865
+ 10552 13866
= 13867 1
+ 10548 13861
+ 10545 13869
+ 10552 13865
+ 10549 13871
= 13872 10640
= 13871 1
+ 10548 13860
+ 10545 13875
+ 10552 13864
+ 10549 13877
= 13878 10640
spec 13208 10571 13209
refl 13876
law 13881
subst 13879 13875 13823 13880 13882
spec 12513 13860 12514
subst 13874 13876 13824 13883 13884
refl 13870
law 13886
subst 13873 13869 13824 13885 13887
spec 12513 13861 12514
subst 13868 13870 13825 13888 13889
+ 13687 13697
+ 10548 13891
+ 13700 13710
+ 10552 13893
= 13894 10751
= 13893 1
+ 756 10570
+ 10545 13897
+ 10545 13898
+ 10548 13899
+ 755 10677
+ 10549 13901
+ 10549 13902
+ 10552 13903
= 13904 1
+ 10548 13898
+ 10545 13906
+ 10552 13902
+ 10549 13908
= 13909 10640
= 13908 1
+ 10548 13897
+ 10545 13912
+ 10552 13901
+ 10549 13914
= 13915 10640
spec 13208 10570 13209
refl 13913
law 13918
subst 13916 13912 13860 13917 13919
spec 12513 13897 12514
subst 13911 13913 13861 13920 13921
refl 13907
law 13923
subst 13910 13906 13861 13922 13924
spec 12513 13898 12514
subst 13905 13907 13862 13925 13926
+ 13686 13697
+ 10548 13928
+ 13699 13710
+ 10552 13930
= 13931 10751
= 13930 1
+ 756 10569
+ 10545 13934
+ 10545 13935
+ 10549 13936
+ 755 10676
+ 10549 13938
+ 10549 13939
+ 10553 13940
= 13941 1
+ 10549 13935
+ 10545 13943
+ 10553 13939
+ 10549 13945
= 13946 10640
= 13945 1
+ 10549 13934
+ 10545 13949
+ 10553 13938
+ 10549 13951
= 13952 10640
+ 10553 10699
+ 755 10819
= 13954 13955
spec 10826 756 10827
spec 13956 10569 13957
refl 13950
law 13959
subst 13953 13949 13897 13958 13960
spec 13038 13934 13039
subst 13948 13950 13898 13961 13962
refl 13944
law 13964
subst 13947 13943 13898 13963 13965
spec 13038 13935 13039
subst 13942 13944 13899 13966 13967
+ 10600 13697
+ 10549 13969
+ 10628 13710
+ 10553 13971
= 13972 10819
= 13971 1
+ 10550 10565
+ 10549 13975
+ 10549 13976
+ 756 13977
+ 10545 13978
+ 10545 13979
+ 765 13980
+ 10554 10672
+ 10553 13982
+ 10553 13983
+ 755 13984
+ 10549 13985
+ 10549 13986
+ 8894 13987
= 13988 1
+ 765 13979
+ 10545 13990
+ 8894 13986
+ 10549 13992
= 13993 10640
= 13992 1
+ 765 13978
+ 10545 13996
+ 8894 13985
+ 10549 13998
= 13999 10640
= 13998 1
+ 765 13977
+ 756 14002
+ 8894 13984
+ 755 14004
= 14005 10699
= 14004 1
+ 765 13976
+ 10549 14008
+ 8894 13983
+ 10553 14010
= 14011 10819
= 14010 1
+ 765 13975
+ 10549 14014
+ 8894 13982
+ 10553 14016
= 14017 10819
+ 8894 11027
+ 10554 11123
= 14019 14020
spec 12062 10550 12063
spec 14021 10565 14022
refl 14015
law 14024
subst 14018 14014 10567 14023 14025
+ 8894 10819
+ 10553 11123
= 14027 14028
spec 12062 10549 12063
spec 14029 13975 14030
subst 14013 14015 10568 14026 14031
refl 14009
law 14033
subst 14012 14008 10568 14032 14034
spec 14029 13976 14030
subst 14007 14009 10569 14035 14036
refl 14003
law 14038
subst 14006 14002 10569 14037 14039
+ 8894 10699
+ 755 11123
= 14041 14042
spec 12062 756 12063
spec 14043 13977 14044
subst 14001 14003 13934 14040 14045
refl 13997
law 14047
subst 14000 13996 13934 14046 14048
+ 8894 10640
+ 10549 11123
= 14050 14051
spec 12062 10545 12063
spec 14052 13978 14053
subst 13995 13997 13935 14049 14054
refl 13991
law 14056
subst 13994 13990 13935 14055 14057
spec 14052 13979 14053
subst 13989 13991 13936 14058 14059
+ 10599 13697
+ 765 14061
+ 10627 13710
+ 8894 14063
= 14064 11123
= 14063 1
+ 10550 10564
+ 10549 14067
+ 10549 14068
+ 756 14069
+ 10545 14070
+ 10545 14071
+ 10551 14072
+ 10554 10671
+ 10553 14074
+ 10553 14075
+ 755 14076
+ 10549 14077
+ 10549 14078
+ 10556 14079
= 14080 1
+ 10551 14071
+ 10545 14082
+ 10556 14078
+ 10549 14084
= 14085 10640
= 14084 1
+ 10551 14070
+ 10545 14088
+ 10556 14077
+ 10549 14090
= 14091 10640
= 14090 1
+ 10551 14069
+ 756 14094
+ 10556 14076
+ 755 14096
= 14097 10699
= 14096 1
+ 10551 14068
+ 10549 14100
+ 10556 14075
+ 10553 14102
= 14103 10819
= 14102 1
+ 10551 14067
+ 10549 14106
+ 10556 14074
+ 10553 14108
= 14109 10819
+ 10556 11027
+ 10554 11125
= 14111 14112
spec 12099 10550 12100
spec 14113 10564 14114
refl 14107
law 14116
subst 14110 14106 13975 14115 14117
+ 10556 10819
+ 10553 11125
= 14119 14120
spec 12099 10549 12100
spec 14121 14067 14122
subst 14105 14107 13976 14118 14123
refl 14101
law 14125
subst 14104 14100 13976 14124 14126
spec 14121 14068 14122
subst 14099 14101 13977 14127 14128
refl 14095
law 14130
subst 14098 14094 13977 14129 14131
+ 10556 10699
+ 755 11125
= 14133 14134
spec 12099 756 12100
spec 14135 14069 14136
subst 14093 14095 13978 14132 14137
refl 14089
law 14139
subst 14092 14088 13978 14138 14140
+ 10556 10640
+ 10549 11125
= 14142 14143
spec 12099 10545 12100
spec 14144 14070 14145
subst 14087 14089 13979 14141 14146
refl 14083
law 14148
subst 14086 14082 13979 14147 14149
spec 14144 14071 14145
subst 14081 14083 13980 14150 14151
+ 10598 13697
+ 10551 14153
+ 10626 13710
+ 10556 14155
= 14156 11125
= 14155 1
+ 10552 10562
+ 10550 14159
+ 10549 14160
+ 10549 14161
+ 756 14162
+ 10545 14163
+ 10545 14164
+ 10553 14165
+ 10557 10669
+ 10554 14167
+ 10553 14168
+ 10553 14169
+ 755 14170
+ 10549 14171
+ 10549 14172
+ 10558 14173
= 14174 1
+ 10553 14164
+ 10545 14176
+ 10558 14172
+ 10549 14178
= 14179 10640
= 14178 1
+ 10553 14163
+ 10545 14182
+ 10558 14171
+ 10549 14184
= 14185 10640
= 14184 1
+ 10553 14162
+ 756 14188
+ 10558 14170
+ 755 14190
= 14191 10699
= 14190 1
+ 10553 14161
+ 10549 14194
+ 10558 14169
+ 10553 14196
= 14197 10819
= 14196 1
+ 10553 14160
+ 10549 14200
+ 10558 14168
+ 10553 14202
= 14203 10819
= 14202 1
+ 10553 14159
+ 10550 14206
+ 10558 14167
+ 10554 14208
= 14209 11027
+ 10558 10755
+ 10557 10823
= 14211 14212
spec 11849 10552 11850
spec 14213 10562 14214
refl 14207
law 14216
subst 14210 14206 10564 14215 14217
+ 10558 11027
+ 10554 10823
= 14219 14220
spec 11849 10550 11850
spec 14221 14159 14222
subst 14205 14207 14067 14218 14223
refl 14201
law 14225
subst 14204 14200 14067 14224 14226
+ 10558 10819
+ 10553 10823
= 14228 14229
spec 11849 10549 11850
spec 14230 14160 14231
subst 14199 14201 14068 14227 14232
refl 14195
law 14234
subst 14198 14194 14068 14233 14235
spec 14230 14161 14231
subst 14193 14195 14069 14236 14237
refl 14189
law 14239
subst 14192 14188 14069 14238 14240
+ 10558 10699
+ 755 10823
= 14242 14243
spec 11849 756 11850
spec 14244 14162 14245
subst 14187 14189 14070 14241 14246
refl 14183
law 14248
subst 14186 14182 14070 14247 14249
+ 10558 10640
+ 10549 10823
= 14251 14252
spec 11849 10545 11850
spec 14253 14163 14254
subst 14181 14183 14071 14250 14255
refl 14177
law 14257
subst 14180 14176 14071 14256 14258
spec 14253 14164 14254
subst 14175 14177 14072 14259 14260
+ 10597 13697
+ 10553 14262
+ 10625 13710
+ 10558 14264
= 14265 10823
= 14264 1
+ 10555 10559
+ 10554 14268
+ 10552 14269
+ 10550 14270
+ 10549 14271
+ 10549 14272
+ 756 14273
+ 10545 14274
+ 10545 14275
+ 10556 14276
+ 10608 10666
+ 10607 14278
+ 10557 14279
+ 10554 14280
+ 10553 14281
+ 10553 14282
+ 755 14283
+ 10549 14284
+ 10549 14285
+ 10623 14286
= 14287 1
+ 10556 14275
+ 10545 14289
+ 10623 14285
+ 10549 14291
= 14292 10640
= 14291 1
+ 10556 14274
+ 10545 14295
+ 10623 14284
+ 10549 14297
= 14298 10640
= 14297 1
+ 10556 14273
+ 756 14301
+ 10623 14283
+ 755 14303
= 14304 10699
= 14303 1
+ 10556 14272
+ 10549 14307
+ 10623 14282
+ 10553 14309
= 14310 10819
= 14309 1
+ 10556 14271
+ 10549 14313
+ 10623 14281
+ 10553 14315
= 14316 10819
= 14315 1
+ 10556 14270
+ 10550 14319
+ 10623 14280
+ 10554 14321
= 14322 11027
= 14321 1
+ 10556 14269
+ 10552 14325
+ 10623 14279
+ 10557 14327
= 14328 10755
= 14327 1
+ 10556 14268
+ 10554 14331
+ 10623 14278
+ 10607 14333
= 14334 11031
+ 10623 11383
+ 10608 11503
= 14336 14337
spec 12138 10555 12139
spec 14338 10559 14339
refl 14332
law 14341
subst 14335 14331 10561 14340 14342
+ 10623 11031
+ 10607 11503
= 14344 14345
spec 12138 10554 12139
spec 14346 14268 14347
subst 14330 14332 10562 14343 14348
refl 14326
law 14350
subst 14329 14325 10562 14349 14351
+ 10623 10755
+ 10557 11503
= 14353 14354
spec 12138 10552 12139
spec 14355 14269 14356
subst 14324 14326 14159 14352 14357
refl 14320
law 14359
subst 14323 14319 14159 14358 14360
+ 10623 11027
+ 10554 11503
= 14362 14363
spec 12138 10550 12139
spec 14364 14270 14365
subst 14318 14320 14160 14361 14366
refl 14314
law 14368
subst 14317 14313 14160 14367 14369
+ 10623 10819
+ 10553 11503
= 14371 14372
spec 12138 10549 12139
spec 14373 14271 14374
subst 14312 14314 14161 14370 14375
refl 14308
law 14377
subst 14311 14307 14161 14376 14378
spec 14373 14272 14374
subst 14306 14308 14162 14379 14380
refl 14302
law 14382
subst 14305 14301 14162 14381 14383
+ 10623 10699
+ 755 11503
= 14385 14386
spec 12138 756 12139
spec 14387 14273 14388
subst 14300 14302 14163 14384 14389
refl 14296
law 14391
subst 14299 14295 14163 14390 14392
+ 10623 10640
+ 10549 11503
= 14394 14395
spec 12138 10545 12139
spec 14396 14274 14397
subst 14294 14296 14164 14393 14398
refl 14290
law 14400
subst 14293 14289 14164 14399 14401
spec 14396 14275 14397
subst 14288 14290 14165 14402 14403
+ 10558 13697
+ 10556 14405
+ 10624 13710
+ 10623 14407
= 14408 11503
= 14407 1
+ 10558 13696
+ 10545 14411
+ 10624 13709
+ 10549 14413
= 14414 10640
= 14413 1
+ 10558 13695
+ 10545 14417
+ 10624 13708
+ 10549 14419
= 14420 10640
= 14419 1
+ 10558 10589
+ 756 14423
+ 10624 10615
+ 755 14425
= 14426 10699
= 14425 1
+ 10558 10588
+ 10549 14429
+ 10624 10614
+ 10553 14431
= 14432 10819
= 14431 1
+ 10558 10587
+ 10549 14435
+ 10624 10613
+ 10553 14437
= 14438 10819
= 14437 1
+ 10558 10586
+ 10550 14441
+ 10624 10612
+ 10554 14443
= 14444 11027
= 14443 1
+ 10558 10585
+ 10552 14447
+ 10624 10611
+ 10557 14449
= 14450 10755
= 14449 1
+ 10558 10584
+ 10554 14453
+ 10624 10610
+ 10607 14455
= 14456 11031
= 14455 1
+ 10558 10557
+ 10555 14459
+ 10624 10609
+ 10608 14461
= 14462 11383
spec 11925 10557 11926
refl 14460
law 14465
subst 14463 14459 10559 14464 14466
+ 10624 11383
+ 10608 11846
= 14468 14469
spec 11939 10555 11940
spec 14470 10557 14471
subst 14458 14460 14268 14467 14472
refl 14454
law 14474
subst 14457 14453 14268 14473 14475
+ 10624 11031
+ 10607 11846
= 14477 14478
spec 11939 10554 11940
spec 14479 10584 14480
subst 14452 14454 14269 14476 14481
refl 14448
law 14483
subst 14451 14447 14269 14482 14484
+ 10624 10755
+ 10557 11846
= 14486 14487
spec 11939 10552 11940
spec 14488 10585 14489
subst 14446 14448 14270 14485 14490
refl 14442
law 14492
subst 14445 14441 14270 14491 14493
+ 10624 11027
+ 10554 11846
= 14495 14496
spec 11939 10550 11940
spec 14497 10586 14498
subst 14440 14442 14271 14494 14499
refl 14436
law 14501
subst 14439 14435 14271 14500 14502
+ 10624 10819
+ 10553 11846
= 14504 14505
spec 11939 10549 11940
spec 14506 10587 14507
subst 14434 14436 14272 14503 14508
refl 14430
law 14510
subst 14433 14429 14272 14509 14511
spec 14506 10588 14507
subst 14428 14430 14273 14512 14513
refl 14424
law 14515
subst 14427 14423 14273 14514 14516
+ 10624 10699
+ 755 11846
= 14518 14519
spec 11939 756 11940
spec 14520 10589 14521
subst 14422 14424 14274 14517 14522
refl 14418
law 14524
subst 14421 14417 14274 14523 14525
+ 10624 10640
+ 10549 11846
= 14527 14528
spec 11939 10545 11940
spec 14529 13695 14530
subst 14416 14418 14275 14526 14531
refl 14412
law 14533
subst 14415 14411 14275 14532 14534
spec 14529 13696 14530
subst 14410 14412 14276 14535 14536
refl 14406
law 14538
subst 14409 14405 14276 14537 14539
+ 10625 1
+ 10623 11846
= 14541 14542
+ 12133 5
+ 14544 1
= 14545 12134
all 14546
spec 23 10556 1273
spec 14547 10558 14548
spec 14543 13697 14549
subst 14267 14406 14277 14540 14550
subst 14267 14277 14165 14404 14551
refl 14263
law 14553
subst 14266 14262 14165 14552 14554
+ 10626 1
+ 10558 14541
= 14556 14557
spec 11989 10597 11990
spec 14558 13697 14559
subst 14158 14263 14166 14555 14560
subst 14158 14166 14072 14261 14561
refl 14154
law 14563
subst 14157 14153 14072 14562 14564
+ 10627 1
+ 10556 14556
= 14566 14567
spec 12152 10598 12153
spec 14568 13697 14569
subst 14066 14154 14073 14565 14570
subst 14066 14073 13980 14152 14571
refl 14062
law 14573
subst 14065 14061 13980 14572 14574
+ 10628 1
+ 8894 14566
= 14576 14577
spec 12167 10599 12168
spec 14578 13697 14579
subst 13974 14062 13981 14575 14580
subst 13974 13981 13936 14060 14581
refl 13970
law 14583
subst 13973 13969 13936 14582 14584
+ 13699 1
+ 10553 14576
= 14586 14587
spec 11649 10600 11650
spec 14588 13697 14589
subst 13933 13970 13937 14585 14590
subst 13933 13937 13899 13968 14591
refl 13929
law 14593
subst 13932 13928 13899 14592 14594
+ 13700 1
+ 10552 14586
= 14596 14597
spec 11684 13686 11685
spec 14598 13697 14599
subst 13896 13929 13900 14595 14600
subst 13896 13900 13862 13927 14601
refl 13892
law 14603
subst 13895 13891 13862 14602 14604
+ 13701 1
+ 10552 14596
= 14606 14607
spec 11684 13687 11685
spec 14608 13697 14609
subst 13859 13892 13863 14605 14610
subst 13859 13863 13825 13890 14611
refl 13855
law 14613
subst 13858 13854 13825 14612 14614
+ 13702 1
+ 10552 14606
= 14616 14617
spec 11684 13688 11685
spec 14618 13697 14619
subst 13822 13855 13826 14615 14620
subst 13822 13826 13796 13853 14621
refl 13818
law 14623
subst 13821 13817 13796 14622 14624
+ 13703 1
+ 765 14616
= 14626 14627
spec 12182 13689 12183
spec 14628 13697 14629
subst 13794 13818 13797 14625 14630
subst 13794 13797 13772 13816 14631
refl 13790
law 14633
subst 13793 13789 13772 14632 14634
+ 13704 1
+ 10550 14626
= 14636 14637
spec 11715 13690 11716
spec 14638 13697 14639
subst 13770 13790 13773 14635 14640
subst 13770 13773 13748 13788 14641
refl 13766
law 14643
subst 13769 13765 13748 14642 14644
+ 13705 1
+ 10550 14636
= 14646 14647
spec 11715 13691 11716
spec 14648 13697 14649
subst 13746 13766 13749 14645 14650
subst 13746 13749 13720 13764 14651
refl 13742
law 14653
subst 13745 13741 13720 14652 14654
+ 13706 1
+ 10550 14646
= 14656 14657
spec 11715 13692 11716
spec 14658 13697 14659
subst 13718 13742 13721 14655 14660
subst 13718 13721 10580 13740 14661
refl 13714
law 14663
subst 13717 13713 10580 14662 14664
+ 13707 1
+ 10549 14656
= 14666 14667
spec 11730 13693 11731
spec 14668 13697 14669
subst 13712 13714 10581 14665 14670
+ 13694 10340
+ 13707 10372
= 14673 14666
= 10372 1
+ 10549 13250
+ 10545 14676
+ 10552 10555
+ 10550 14678
+ 10549 14679
+ 756 14680
+ 10545 14681
+ 14677 14682
+ 10553 13255
+ 10549 14684
+ 10557 10608
+ 10554 14686
+ 10553 14687
+ 755 14688
+ 10549 14689
+ 14685 14690
= 14691 1
+ 14676 14682
+ 10545 14693
+ 14684 14690
+ 10549 14695
= 14696 10640
= 14695 1
+ 756 10588
+ 10545 14699
+ 10549 14700
+ 755 10614
+ 10549 14702
+ 10553 14703
= 14704 1
+ 10549 14699
+ 10545 14706
+ 10553 14702
+ 10549 14708
= 14709 10640
spec 13956 10588 13957
refl 14707
law 14712
subst 14710 14706 13695 14711 14713
spec 13038 14699 13039
subst 14705 14707 13696 14714 14715
+ 13250 14682
+ 10549 14717
+ 13255 14690
+ 10553 14719
= 14720 10819
= 14719 1
+ 10552 10584
+ 10550 14723
+ 10549 14724
+ 756 14725
+ 10545 14726
+ 10554 14727
+ 10557 10610
+ 10554 14729
+ 10553 14730
+ 755 14731
+ 10549 14732
+ 10607 14733
= 14734 1
+ 10554 14726
+ 10545 14736
+ 10607 14732
+ 10549 14738
= 14739 10640
= 14738 1
+ 10554 14725
+ 756 14742
+ 10607 14731
+ 755 14744
= 14745 10699
= 14744 1
+ 10554 14724
+ 10549 14748
+ 10607 14730
+ 10553 14750
= 14751 10819
= 14750 1
+ 10554 14723
+ 10550 14754
+ 10607 14729
+ 10554 14756
= 14757 11027
+ 10607 10755
+ 10557 11031
= 14759 14760
spec 11257 10552 11258
spec 14761 10584 14762
refl 14755
law 14764
subst 14758 14754 10586 14763 14765
+ 10607 11027
+ 10554 11031
= 14767 14768
spec 11257 10550 11258
spec 14769 14723 14770
subst 14753 14755 10587 14766 14771
refl 14749
law 14773
subst 14752 14748 10587 14772 14774
spec 12746 14724 12747
subst 14747 14749 10588 14775 14776
refl 14743
law 14778
subst 14746 14742 10588 14777 14779
+ 10607 10699
+ 755 11031
= 14781 14782
spec 11257 756 11258
spec 14783 14725 14784
subst 14741 14743 14699 14780 14785
refl 14737
law 14787
subst 14740 14736 14699 14786 14788
spec 12764 14726 12765
subst 14735 14737 14700 14789 14790
+ 10557 14682
+ 10554 14792
+ 10609 14690
+ 10607 14794
= 14795 11031
= 14794 1
+ 10557 14681
+ 10545 14798
+ 10609 14689
+ 10549 14800
= 14801 10640
= 14800 1
+ 10557 14680
+ 756 14804
+ 10609 14688
+ 755 14806
= 14807 10699
= 14806 1
+ 10557 14679
+ 10549 14810
+ 10609 14687
+ 10553 14812
= 14813 10819
= 14812 1
+ 10557 14678
+ 10550 14816
+ 10609 14686
+ 10554 14818
= 14819 11027
= 14818 1
+ 10557 10555
+ 10552 14822
+ 10609 10608
+ 10557 14824
= 14825 10755
spec 12898 10555 12899
refl 14823
law 14828
subst 14826 14822 10584 14827 14829
spec 13335 10555 13336
subst 14821 14823 14723 14830 14831
refl 14817
law 14833
subst 14820 14816 14723 14832 14834
+ 10609 11027
+ 10554 11130
= 14836 14837
spec 11512 10550 11513
spec 14838 14678 14839
subst 14815 14817 14724 14835 14840
refl 14811
law 14842
subst 14814 14810 14724 14841 14843
spec 12906 14679 12907
subst 14809 14811 14725 14844 14845
refl 14805
law 14847
subst 14808 14804 14725 14846 14848
spec 13344 14680 13345
subst 14803 14805 14726 14849 14850
refl 14799
law 14852
subst 14802 14798 14726 14851 14853
spec 12920 14681 12921
subst 14797 14799 14727 14854 14855
refl 14793
law 14857
subst 14796 14792 14727 14856 14858
+ 13255 1
+ 10607 11130
= 14860 14861
spec 11604 10557 11605
spec 14862 14682 14863
subst 14722 14793 14728 14859 14864
subst 14722 14728 14700 14791 14865
refl 14718
law 14867
subst 14721 14717 14700 14866 14868
+ 14684 1
+ 10553 14860
= 14870 14871
spec 11649 13250 11650
spec 14872 14682 14873
subst 14698 14718 14701 14869 14874
subst 14698 14701 13696 14716 14875
refl 14694
law 14877
subst 14697 14693 13696 14876 14878
+ 14685 1
+ 10549 14870
= 14880 14881
spec 11730 14676 11731
spec 14882 14682 14883
subst 14692 14694 13697 14879 14884
+ 14677 10339
+ 14685 10371
= 14887 14880
= 10371 1
+ 756 14679
+ 14890 13013
+ 755 14687
+ 14892 13015
= 14893 1
+ 10545 14680
+ 756 14895
spec 12472 14680 12473
+ 14679 13013
+ 756 14898
+ 14687 13015
+ 755 14900
= 14901 10699
= 14900 1
+ 10549 14678
+ 10545 14904
+ 10550 14905
+ 10553 14686
+ 10549 14907
+ 10554 14908
= 14909 1
+ 10550 14904
+ 10545 14911
+ 10554 14907
+ 10549 14913
= 14914 10640
spec 12578 14678 12579
refl 14912
law 14917
subst 14915 14911 14680 14916 14918
spec 12596 14904 12597
subst 14910 14912 14895 14919 14920
+ 14678 13013
+ 10550 14922
+ 14686 13015
+ 10554 14924
= 14925 11027
= 14924 1
+ 10549 10555
+ 10545 14928
+ 10552 14929
+ 10553 10608
+ 10549 14931
+ 10557 14932
= 14933 1
+ 10552 14928
+ 10545 14935
+ 10557 14931
+ 10549 14937
= 14938 10640
spec 12662 10555 12663
refl 14936
law 14941
subst 14939 14935 14904 14940 14942
spec 12680 14928 12681
subst 14934 14936 14905 14943 14944
+ 10555 13013
+ 10552 14946
+ 10608 13015
+ 10557 14948
= 14949 10755
= 14948 1
+ 10555 10549
+ 10545 14952
+ 10608 10553
+ 10549 14954
= 14955 10640
+ 1 10608
= 11383 14957
spec 15 10555 1273
spec 14958 10549 14959
refl 14953
law 14961
subst 14956 14952 14928 14960 14962
spec 12848 10549 12849
subst 14951 14953 14929 14963 14964
refl 14947
law 14966
subst 14950 14946 14929 14965 14967
+ 14686 1
= 14969 13287
spec 11619 10555 11620
spec 14970 13013 14971
subst 14927 14947 14930 14968 14972
subst 14927 14930 14905 14945 14973
refl 14923
law 14975
subst 14926 14922 14905 14974 14976
+ 14687 1
+ 10554 14969
= 14978 14979
spec 11634 14678 11635
spec 14980 13013 14981
subst 14903 14923 14906 14977 14982
subst 14903 14906 14895 14921 14983
refl 14899
law 14985
subst 14902 14898 14895 14984 14986
+ 14892 1
+ 755 14978
= 14988 14989
spec 11699 14679 11700
spec 14990 13013 14991
subst 14894 14899 14896 14987 14992
subst 14894 14896 14682 14897 14993
+ 14890 10327
+ 14892 10359
= 14996 14988
refl 14995
law 14998
subst 14997 10327 13013 13159 14999
+ 1 10359
= 10371 15001
= 10370 1
+ 756 10550
+ 15004 14678
+ 755 10554
+ 15006 1
= 15007 13235
spec 11699 10550 11700
spec 15008 14678 15009
+ 15004 585
+ 15006 10369
= 15012 15007
= 10369 1
+ 10555 10552
spec 14958 10552 14959
+ 10555 584
+ 10608 647
= 15018 11383
refl 15017
law 15020
subst 15019 584 10552 13467 15021
= 10369 13471
refl 585
law 15024
subst 15023 583 10555 13610 15025
subst 15014 15017 15015 15022 15026
subst 15014 15015 14678 15016 15027
refl 15011
law 15029
subst 15013 585 14678 15028 15030
+ 1 10369
= 10370 15032
= 10368 1
+ 10550 756
+ 1 10554
= 11027 15036
spec 15 10550 1273
spec 15037 756 15038
+ 10550 10336
+ 10554 10367
= 15041 11027
refl 15040
law 15043
subst 15042 10336 756 13437 15044
+ 1 10367
= 10368 15046
refl 10337
law 15048
subst 15047 10335 10550 13581 15049
subst 15034 15040 15035 15045 15050
subst 15034 15035 15004 15039 15051
refl 10338
law 15053
subst 15033 10337 15004 15052 15054
subst 15003 15011 15005 15031 15055
subst 15003 15005 14890 15010 15056
refl 10339
law 15058
subst 15002 10338 14890 15057 15059
subst 14889 14995 14891 15000 15060
subst 14889 14891 14682 14994 15061
refl 14886
law 15063
subst 14888 10339 14682 15062 15064
+ 1 10371
= 10372 15066
= 10366 1
+ 13250 13013
+ 13255 13015
= 15070 1
+ 10545 12784
+ 10554 15072
+ 10549 12791
+ 10607 15074
= 15075 1
+ 10554 12784
+ 10545 15077
+ 10607 12791
+ 10549 15079
= 15080 10640
spec 12746 10557 12747
refl 15078
law 15083
subst 15081 15077 14676 15082 15084
spec 12764 12784 12765
subst 15076 15078 14677 15085 15086
+ 10557 13013
+ 10554 15088
+ 10609 13015
+ 10607 15090
= 15091 11031
= 15090 1
+ 10545 12892
+ 10549 12894
= 15095 10640
refl 15094
law 15097
subst 15096 12892 12784 12900 15098
spec 12920 10549 12921
subst 15093 15094 15072 15099 15100
refl 15089
law 15102
subst 15092 15088 15072 15101 15103
spec 14862 13013 14863
subst 15071 15089 15073 15104 15105
subst 15071 15073 14677 15087 15106
+ 13250 10327
+ 13255 10359
= 15109 14860
refl 15108
law 15111
subst 15110 10327 13013 13159 15112
= 10366 15001
= 10365 1
+ 10557 648
+ 10609 668
= 15117 11130
refl 15116
law 15119
subst 15118 648 10554 13431 15120
= 10365 13435
refl 649
law 15123
subst 15122 647 10557 13575 15124
subst 15115 15116 13324 15121 15125
subst 15115 13324 13250 13329 15126
refl 10334
law 15128
subst 15114 649 13250 15127 15129
subst 15068 15108 15069 15113 15130
subst 15068 15069 14677 15107 15131
refl 10340
law 15133
subst 15067 10334 14677 15132 15134
subst 14675 14886 14683 15065 15135
subst 14675 14683 13697 14885 15136
refl 14672
law 15138
subst 14674 10340 13697 15137 15139
+ 1 10372
= 10373 15141
= 10364 1
+ 10547 13686
+ 10545 15144
+ 10548 10548
+ 10548 15146
+ 10546 15147
+ 10546 15148
+ 10546 15149
+ 15145 15150
+ 765 13699
+ 10549 15152
+ 10552 10552
+ 10552 15154
+ 10550 15155
+ 10550 15156
+ 10550 15157
+ 15153 15158
= 15159 1
+ 15144 15150
+ 10545 15161
+ 15152 15158
+ 10549 15163
= 15164 10640
= 15163 1
+ 10546 13689
+ 10546 15167
+ 10546 15168
+ 10547 15169
+ 10550 13702
+ 10550 15171
+ 10550 15172
+ 765 15173
= 15174 1
+ 10547 15168
+ 10546 15176
+ 765 15172
+ 10550 15178
= 15179 10659
= 15178 1
+ 10547 15167
+ 10546 15182
+ 765 15171
+ 10550 15184
= 15185 10659
spec 12029 13689 12035
refl 15183
law 15188
subst 15186 15182 13691 15187 15189
spec 12029 15167 12035
subst 15181 15183 13692 15190 15191
refl 15177
law 15193
subst 15180 15176 13692 15192 15194
spec 12029 15168 12035
subst 15175 15177 13693 15195 15196
+ 13686 15150
+ 10547 15198
+ 13699 15158
+ 765 15200
= 15201 10697
= 15200 1
+ 10548 10602
+ 10546 15204
+ 10546 15205
+ 10546 15206
+ 10549 15207
+ 10552 10630
+ 10550 15209
+ 10550 15210
+ 10550 15211
+ 10553 15212
= 15213 1
+ 10549 15206
+ 10546 15215
+ 10553 15211
+ 10550 15217
= 15218 10659
= 15217 1
+ 10549 15205
+ 10546 15221
+ 10553 15210
+ 10550 15223
= 15224 10659
= 15223 1
+ 10549 15204
+ 10546 15227
+ 10553 15209
+ 10550 15229
= 15230 10659
= 15229 1
+ 10549 10602
+ 10548 15233
+ 10553 10630
+ 10552 15235
= 15236 10751
= 15235 1
+ 10549 10601
+ 10548 15239
+ 10553 10629
+ 10552 15241
= 15242 10751
spec 10821 10600 10828
refl 15240
law 15245
subst 15243 15239 13687 15244 15246
spec 10821 10601 10828
subst 15238 15240 13688 15247 15248
refl 15234
law 15250
subst 15237 15233 13688 15249 15251
spec 10821 10602 10828
subst 15232 15234 13689 15252 15253
refl 15228
law 15255
subst 15231 15227 13689 15254 15256
spec 10849 15204 10850
subst 15226 15228 15167 15257 15258
refl 15222
law 15260
subst 15225 15221 15167 15259 15261
spec 10849 15205 10850
subst 15220 15222 15168 15262 15263
refl 15216
law 15265
subst 15219 15215 15168 15264 15266
spec 10849 15206 10850
subst 15214 15216 15169 15267 15268
+ 10600 15150
+ 10549 15270
+ 10628 15158
+ 10553 15272
= 15273 10819
= 15272 1
+ 10548 10599
+ 10548 15276
+ 10548 15277
+ 10546 15278
+ 10546 15279
+ 10546 15280
+ 765 15281
+ 10552 10627
+ 10552 15283
+ 10552 15284
+ 10550 15285
+ 10550 15286
+ 10550 15287
+ 8894 15288
= 15289 1
+ 765 15280
+ 10546 15291
+ 8894 15287
+ 10550 15293
= 15294 10659
= 15293 1
+ 765 15279
+ 10546 15297
+ 8894 15286
+ 10550 15299
= 15300 10659
= 15299 1
+ 765 15278
+ 10546 15303
+ 8894 15285
+ 10550 15305
= 15306 10659
= 15305 1
+ 765 15277
+ 10548 15309
+ 8894 15284
+ 10552 15311
= 15312 10751
= 15311 1
+ 765 15276
+ 10548 15315
+ 8894 15283
+ 10552 15317
= 15318 10751
spec 12057 10599 12064
refl 15316
law 15321
subst 15319 15315 10601 15320 15322
spec 12057 15276 12064
subst 15314 15316 10602 15323 15324
refl 15310
law 15326
subst 15313 15309 10602 15325 15327
spec 12057 15277 12064
subst 15308 15310 15204 15328 15329
refl 15304
law 15331
subst 15307 15303 15204 15330 15332
spec 12071 15278 12072
subst 15302 15304 15205 15333 15334
refl 15298
law 15336
subst 15301 15297 15205 15335 15337
spec 12071 15279 12072
subst 15296 15298 15206 15338 15339
refl 15292
law 15341
subst 15295 15291 15206 15340 15342
spec 12071 15280 12072
subst 15290 15292 15207 15343 15344
+ 10599 15150
+ 765 15346
+ 10627 15158
+ 8894 15348
= 15349 11123
= 15348 1
+ 10548 10598
+ 10548 15352
+ 10548 15353
+ 10546 15354
+ 10546 15355
+ 10546 15356
+ 10551 15357
+ 10552 10626
+ 10552 15359
+ 10552 15360
+ 10550 15361
+ 10550 15362
+ 10550 15363
+ 10556 15364
= 15365 1
+ 10551 15356
+ 10546 15367
+ 10556 15363
+ 10550 15369
= 15370 10659
= 15369 1
+ 10551 15355
+ 10546 15373
+ 10556 15362
+ 10550 15375
= 15376 10659
= 15375 1
+ 10551 15354
+ 10546 15379
+ 10556 15361
+ 10550 15381
= 15382 10659
= 15381 1
+ 10551 15353
+ 10548 15385
+ 10556 15360
+ 10552 15387
= 15388 10751
= 15387 1
+ 10551 15352
+ 10548 15391
+ 10556 15359
+ 10552 15393
= 15394 10751
spec 12095 10598 12101
refl 15392
law 15397
subst 15395 15391 15276 15396 15398
spec 12095 15352 12101
subst 15390 15392 15277 15399 15400
refl 15386
law 15402
subst 15389 15385 15277 15401 15403
spec 12095 15353 12101
subst 15384 15386 15278 15404 15405
refl 15380
law 15407
subst 15383 15379 15278 15406 15408
spec 12108 15354 12109
subst 15378 15380 15279 15409 15410
refl 15374
law 15412
subst 15377 15373 15279 15411 15413
spec 12108 15355 12109
subst 15372 15374 15280 15414 15415
refl 15368
law 15417
subst 15371 15367 15280 15416 15418
spec 12108 15356 12109
subst 15366 15368 15281 15419 15420
+ 10598 15150
+ 10551 15422
+ 10626 15158
+ 10556 15424
= 15425 11125
= 15424 1
+ 10548 10597
+ 10548 15428
+ 10548 15429
+ 10546 15430
+ 10546 15431
+ 10546 15432
+ 10553 15433
+ 10552 10625
+ 10552 15435
+ 10552 15436
+ 10550 15437
+ 10550 15438
+ 10550 15439
+ 10558 15440
= 15441 1
+ 10553 15432
+ 10546 15443
+ 10558 15439
+ 10550 15445
= 15446 10659
= 15445 1
+ 10553 15431
+ 10546 15449
+ 10558 15438
+ 10550 15451
= 15452 10659
= 15451 1
+ 10553 15430
+ 10546 15455
+ 10558 15437
+ 10550 15457
= 15458 10659
= 15457 1
+ 10553 15429
+ 10548 15461
+ 10558 15436
+ 10552 15463
= 15464 10751
= 15463 1
+ 10553 15428
+ 10548 15467
+ 10558 15435
+ 10552 15469
= 15470 10751
spec 11867 10597 11868
refl 15468
law 15473
subst 15471 15467 15352 15472 15474
spec 11867 15428 11868
subst 15466 15468 15353 15475 15476
refl 15462
law 15478
subst 15465 15461 15353 15477 15479
spec 11867 15429 11868
subst 15460 15462 15354 15480 15481
refl 15456
law 15483
subst 15459 15455 15354 15482 15484
spec 11885 15430 11886
subst 15454 15456 15355 15485 15486
refl 15450
law 15488
subst 15453 15449 15355 15487 15489
spec 11885 15431 11886
subst 15448 15450 15356 15490 15491
refl 15444
law 15493
subst 15447 15443 15356 15492 15494
spec 11885 15432 11886
subst 15442 15444 15357 15495 15496
+ 10597 15150
+ 10553 15498
+ 10625 15158
+ 10558 15500
= 15501 10823
= 15500 1
+ 10548 12304
+ 10548 15504
+ 10546 15505
+ 10546 15506
+ 10546 15507
+ 10556 15508
+ 10552 12307
+ 10552 15510
+ 10550 15511
+ 10550 15512
+ 10550 15513
+ 10623 15514
= 15515 1
+ 10556 15507
+ 10546 15517
+ 10623 15513
+ 10550 15519
= 15520 10659
= 15519 1
+ 10556 15506
+ 10546 15523
+ 10623 15512
+ 10550 15525
= 15526 10659
= 15525 1
+ 10556 15505
+ 10546 15529
+ 10623 15511
+ 10550 15531
= 15532 10659
= 15531 1
+ 10556 15504
+ 10548 15535
+ 10623 15510
+ 10552 15537
= 15538 10751
= 15537 1
+ 10556 12304
+ 10548 15541
+ 10623 12307
+ 10552 15543
= 15544 10751
+ 10623 10751
+ 10552 11503
= 15546 15547
spec 12138 10548 12139
spec 15548 10558 15549
refl 15542
law 15551
subst 15545 15541 15428 15550 15552
spec 15548 12304 15549
subst 15540 15542 15429 15553 15554
refl 15536
law 15556
subst 15539 15535 15429 15555 15557
spec 15548 15504 15549
subst 15534 15536 15430 15558 15559
refl 15530
law 15561
subst 15533 15529 15430 15560 15562
spec 12132 15505 12140
subst 15528 15530 15431 15563 15564
refl 15524
law 15566
subst 15527 15523 15431 15565 15567
spec 12132 15506 12140
subst 15522 15524 15432 15568 15569
refl 15518
law 15571
subst 15521 15517 15432 15570 15572
spec 12132 15507 12140
subst 15516 15518 15433 15573 15574
+ 10558 15150
+ 10556 15576
+ 10624 15158
+ 10623 15578
= 15579 11503
= 15578 1
+ 10558 15149
+ 10546 15582
+ 10624 15157
+ 10550 15584
= 15585 10659
= 15584 1
+ 10558 15148
+ 10546 15588
+ 10624 15156
+ 10550 15590
= 15591 10659
= 15590 1
+ 10558 15147
+ 10546 15594
+ 10624 15155
+ 10550 15596
= 15597 10659
= 15596 1
+ 10558 15146
+ 10548 15600
+ 10624 15154
+ 10552 15602
= 15603 10751
= 15602 1
+ 10548 12328
+ 10552 12330
= 15607 10751
refl 15606
law 15609
subst 15608 12328 12304 12333 15610
spec 11958 10548 11959
subst 15605 15606 15504 15611 15612
refl 15601
law 15614
subst 15604 15600 15504 15613 15615
spec 11958 15146 11959
subst 15599 15601 15505 15616 15617
refl 15595
law 15619
subst 15598 15594 15505 15618 15620
spec 11976 15147 11977
subst 15593 15595 15506 15621 15622
refl 15589
law 15624
subst 15592 15588 15506 15623 15625
spec 11976 15148 11977
subst 15587 15589 15507 15626 15627
refl 15583
law 15629
subst 15586 15582 15507 15628 15630
spec 11976 15149 11977
subst 15581 15583 15508 15631 15632
refl 15577
law 15634
subst 15580 15576 15508 15633 15635
spec 14543 15150 14549
subst 15503 15577 15509 15636 15637
subst 15503 15509 15433 15575 15638
refl 15499
law 15640
subst 15502 15498 15433 15639 15641
spec 14558 15150 14559
subst 15427 15499 15434 15642 15643
subst 15427 15434 15357 15497 15644
refl 15423
law 15646
subst 15426 15422 15357 15645 15647
spec 14568 15150 14569
subst 15351 15423 15358 15648 15649
subst 15351 15358 15281 15421 15650
refl 15347
law 15652
subst 15350 15346 15281 15651 15653
spec 14578 15150 14579
subst 15275 15347 15282 15654 15655
subst 15275 15282 15207 15345 15656
refl 15271
law 15658
subst 15274 15270 15207 15657 15659
spec 14588 15150 14589
subst 15203 15271 15208 15660 15661
subst 15203 15208 15169 15269 15662
refl 15199
law 15664
subst 15202 15198 15169 15663 15665
+ 15152 1
+ 765 14586
= 15667 15668
spec 12182 13686 12183
spec 15669 15150 15670
subst 15166 15199 15170 15666 15671
subst 15166 15170 13693 15197 15672
refl 15162
law 15674
subst 15165 15161 13693 15673 15675
+ 15153 1
+ 10549 15667
= 15677 15678
spec 11730 15144 11731
spec 15679 15150 15680
subst 15160 15162 13694 15676 15681
+ 15145 10332
+ 15153 10363
= 15684 15677
= 10363 1
+ 0 15150
spec 3 15150 1273
+ 0 10331
+ 0 10362
= 15690 2
= 10362 1
* 3234 12019
* 3234 12022
= 15694 1
+ 10546 15146
+ 10546 15696
+ 12019 15697
+ 10550 15154
+ 10550 15699
+ 12022 15700
= 15701 1
+ 10548 15697
+ 10546 15703
+ 10552 15700
+ 10550 15705
= 15706 10659
= 15705 1
+ 10548 15696
+ 10546 15709
+ 10552 15699
+ 10550 15711
= 15712 10659
spec 10767 15146 10768
refl 15710
law 15715
subst 15713 15709 15148 15714 15716
spec 10767 15696 10768
subst 15708 15710 15149 15717 15718
refl 15704
law 15720
subst 15707 15703 15149 15719 15721
+ 12022 1
= 15723 10766
spec 11715 10548 11716
spec 15724 15697 15725
subst 15702 15704 15150 15722 15726
* 51 12019
* 3233 12019
+ 15728 15729
* 51 12022
* 3233 12022
+ 15731 15732
= 15733 1
+ 12019 15729
+ 12022 15732
= 15736 15723
= 15732 1
+ 12019 12019
+ 12022 12022
= 15740 1
+ 10548 12019
+ 10546 15742
+ 10552 12022
+ 10550 15744
= 15745 10659
spec 10767 10548 10768
refl 15743
law 15748
subst 15746 15742 15696 15747 15749
spec 15724 12019 15725
subst 15741 15743 15697 15750 15751
+ 15728 15728
+ 15731 15731
= 15754 1
+ 12019 15728
+ 12022 15731
= 15757 15723
= 15731 1
* 51 10546
* 51 10548
+ 15760 15761
* 51 10550
* 51 10552
+ 15763 15764
= 15765 1
+ 10546 15761
+ 10550 15764
= 15768 10659
spec 53 10548 1273
refl 15767
law 15771
subst 15769 15761 10548 15770 15772
+ 1 15764
= 15765 15774
spec 53 10546 1273
refl 15762
law 15777
subst 15775 15760 10546 15776 15778
subst 15766 15767 12019 15773 15779
* 51 10659
+ 15763 52
= 15781 15782
spec 3299 10546 3300
spec 15783 10548 15784
subst 15759 15762 12019 15780 15785
refl 15756
law 15787
subst 15758 15728 12019 15786 15788
+ 1 15731
= 15754 15790
refl 15753
law 15792
subst 15791 15728 12019 15786 15793
subst 15755 15756 15739 15789 15794
spec 3315 12019 3321
subst 15738 15753 15739 15795 15796
subst 15738 15739 15697 15752 15797
refl 15735
law 15799
subst 15737 15729 15697 15798 15800
+ 1 15732
= 15733 15802
refl 15730
law 15804
subst 15803 15728 12019 15786 15805
subst 15734 15735 15698 15801 15806
spec 3336 12019 3337
subst 15695 15730 15698 15807 15808
subst 15695 15698 15150 15727 15809
* 3234 10330
* 3234 10361
= 15812 3334
refl 15811
law 15814
subst 15813 10330 12019 12217 15815
* 1 10361
= 10362 15817
refl 10331
law 15819
subst 15818 278 3234 3577 15820
subst 15692 15811 15693 15816 15821
subst 15692 15693 15150 15810 15822
refl 15689
law 15824
subst 15691 10331 15150 15823 15825
+ 1 10362
= 10363 15827
= 10360 1
* 0 13013
spec 49 13013 1273
= 10360 48
refl 10328
law 15833
subst 15832 10327 13013 13159 15834
subst 15829 15830 0 15831 15835
refl 10332
law 15837
subst 15828 10328 0 15836 15838
subst 15686 15689 15687 15826 15839
subst 15686 15687 15150 15688 15840
refl 15683
law 15842
subst 15685 10332 15150 15841 15843
+ 1 10363
= 10364 15845
= 10358 1
+ 765 10597
+ 10549 15848
+ 10551 10553
+ 10547 15850
+ 10545 15851
+ 15849 15852
+ 8894 10625
+ 10553 15854
+ 15855 15849
= 15856 1
+ 10547 10600
+ 10545 15858
+ 10549 15859
+ 765 10628
+ 10549 15861
+ 10553 15862
= 15863 1
+ 10549 15858
+ 10545 15865
+ 10553 15861
+ 10549 15867
= 15868 10640
spec 10840 10600 10841
refl 15866
law 15871
subst 15869 15865 15144 15870 15872
spec 13038 15858 13039
subst 15864 15866 15145 15873 15874
+ 15848 15852
+ 10549 15876
+ 15854 15849
+ 10553 15878
= 15879 10819
= 15878 1
+ 10547 10599
+ 10545 15882
+ 765 15883
+ 765 10627
+ 10549 15885
+ 8894 15886
= 15887 1
+ 765 15882
+ 10545 15889
+ 8894 15885
+ 10549 15891
= 15892 10640
+ 8894 10697
= 15894 12228
spec 12062 10547 12063
spec 15895 10599 15896
refl 15890
law 15898
subst 15893 15889 15858 15897 15899
spec 14052 15882 14053
subst 15888 15890 15859 15900 15901
+ 10597 15852
+ 765 15903
+ 10625 15849
+ 8894 15905
= 15906 11123
= 15905 1
+ 10551 11757
+ 10547 15909
+ 10545 15910
+ 10556 15911
+ 10556 11766
+ 765 15913
+ 10549 15914
+ 10623 15915
= 15916 1
+ 10556 15910
+ 10545 15918
+ 10623 15914
+ 10549 15920
= 15921 10640
= 15920 1
+ 10556 15909
+ 10547 15924
+ 10623 15913
+ 765 15926
= 15927 10697
= 15926 1
+ 10556 11757
+ 10551 15930
+ 10623 11766
+ 10556 15932
= 15933 11125
+ 10623 10823
+ 10558 11503
= 15935 15936
spec 12138 10553 12139
spec 15937 10558 15938
refl 15931
law 15940
subst 15934 15930 10598 15939 15941
+ 10623 11125
= 15943 12147
spec 12138 10551 12139
spec 15944 11757 15945
subst 15929 15931 10599 15942 15946
refl 15925
law 15948
subst 15928 15924 10599 15947 15949
+ 10623 10697
+ 765 11503
= 15951 15952
spec 12138 10547 12139
spec 15953 15909 15954
subst 15923 15925 15882 15950 15955
refl 15919
law 15957
subst 15922 15918 15882 15956 15958
spec 14396 15910 14397
subst 15917 15919 15883 15959 15960
+ 10558 15852
+ 10556 15962
+ 10624 15849
+ 10623 15964
= 15965 11503
= 15964 1
+ 10558 15851
+ 10545 15968
+ 10624 15848
+ 10549 15970
= 15971 10640
= 15970 1
+ 10558 15850
+ 10547 15974
+ 10624 10597
+ 765 15976
= 15977 10697
= 15976 1
+ 10551 12353
+ 10624 10558
+ 10556 15981
= 15982 11125
refl 15980
law 15984
subst 15983 12353 11757 12354 15985
spec 11933 10553 11941
subst 15979 15980 15909 15986 15987
refl 15975
law 15989
subst 15978 15974 15909 15988 15990
spec 11967 15850 11968
subst 15973 15975 15910 15991 15992
refl 15969
law 15994
subst 15972 15968 15910 15993 15995
spec 14529 15851 14530
subst 15967 15969 15911 15996 15997
refl 15963
law 15999
subst 15966 15962 15911 15998 16000
spec 14543 15852 14549
subst 15908 15963 15912 16001 16002
subst 15908 15912 15883 15961 16003
refl 15904
law 16005
subst 15907 15903 15883 16004 16006
+ 15854 1
+ 8894 14541
= 16008 16009
spec 12167 10597 12168
spec 16010 15852 16011
subst 15881 15904 15884 16007 16012
subst 15881 15884 15859 15902 16013
refl 15877
law 16015
subst 15880 15876 15859 16014 16016
+ 15855 1
+ 10553 16008
= 16018 16019
spec 11649 15848 11650
spec 16020 15852 16021
subst 15857 15877 15860 16017 16022
subst 15857 15860 15145 15875 16023
+ 15849 10323
+ 15855 10322
= 16026 16018
= 10322 1
* 13532 169
* 13383 13386
= 16030 1
+ 10545 10551
+ 10547 10553
+ 16032 16033
+ 10549 10556
+ 765 10558
+ 16035 16036
= 16037 1
+ 10551 16033
+ 10545 16039
+ 10556 16036
+ 10549 16041
= 16042 10640
+ 10556 10697
+ 765 11125
= 16044 16045
spec 12099 10547 12100
spec 16046 10553 16047
refl 16040
law 16049
subst 16043 16039 15851 16048 16050
+ 16035 1
= 16052 14143
spec 11730 10551 11731
spec 16053 16033 16054
subst 16038 16040 15852 16051 16055
* 215 169
* 267 169
+ 16057 16058
* 216 13386
* 281 13386
+ 16060 16061
= 16062 1
+ 16032 16058
+ 16035 16061
= 16065 16052
= 16061 1
+ 10351 665
+ 10350 664
= 16069 1
+ 10547 665
+ 765 664
= 16072 10697
refl 16071
law 16074
subst 16073 665 10553 12358 16075
= 16069 12362
refl 16068
law 16078
subst 16077 10351 10547 12270 16079
subst 16070 16071 16033 16076 16080
* 281 100
+ 10350 12267
= 16082 16083
spec 13593 17 13594
spec 16084 168 16085
subst 16067 16068 16033 16081 16086
refl 16064
law 16088
subst 16066 16058 16033 16087 16089
+ 1 16061
= 16062 16091
= 16060 1
+ 10326 580
+ 10325 579
= 16095 1
+ 10545 580
+ 10549 579
= 16098 10640
refl 16097
law 16100
subst 16099 580 10551 12241 16101
= 16095 12245
refl 16094
law 16104
subst 16103 10326 10545 13148 16105
subst 16096 16097 16032 16102 16106
* 216 100
+ 10325 220
= 16108 16109
spec 13626 17 13627
spec 16110 168 16111
subst 16093 16094 16032 16107 16112
refl 16059
law 16114
subst 16092 16057 16032 16113 16115
subst 16063 16064 16034 16090 16116
spec 13637 169 13644
subst 16031 16059 16034 16117 16118
subst 16031 16034 15852 16056 16119
* 13532 197
* 13383 295
= 16122 13635
refl 16121
law 16124
subst 16123 197 169 13511 16125
= 10322 13515
refl 10323
law 16128
subst 16127 1365 13532 13664 16129
subst 16028 16121 16029 16126 16130
subst 16028 16029 15852 16120 16131
refl 16025
law 16133
subst 16027 10323 15852 16132 16134
+ 1 10322
= 10358 16136
= 10299 1
* 13385 13534
= 16139 1
+ 10553 10623
+ 8894 10624
+ 16141 16142
= 16143 1
+ 10623 16142
+ 10553 16145
= 16146 10819
+ 10623 11123
+ 8894 11503
= 16148 16149
spec 12138 765 12139
spec 16150 10558 16151
refl 16042
law 16153
subst 16147 16041 15848 16152 16154
+ 16141 1
= 16156 14372
spec 11649 10556 11650
spec 16157 16036 16158
subst 16144 16042 15849 16155 16159
* 267 13534
* 275 13534
+ 16161 16162
= 16163 1
+ 16141 16162
= 16165 16156
= 16162 1
+ 652 645
= 16168 1
+ 8894 645
= 16170 11123
refl 16072
law 16172
subst 16171 664 10558 12364 16173
+ 1 645
= 16168 16175
refl 16069
law 16177
subst 16176 10350 765 12279 16178
subst 16169 16072 16036 16174 16179
* 275 251
+ 652 12276
= 16181 16182
spec 13450 99 13451
spec 16183 170 16184
subst 16167 16069 16036 16180 16185
refl 16065
law 16187
subst 16166 16061 16036 16186 16188
+ 1 16162
= 16163 16190
= 16161 1
+ 665 655
= 16193 1
+ 10553 655
= 16195 10819
refl 16098
law 16197
subst 16196 579 10556 12247 16198
+ 1 655
= 16193 16200
refl 16095
law 16202
subst 16201 10325 10549 13154 16203
subst 16194 16098 16035 16199 16204
* 267 251
+ 665 382
= 16206 16207
spec 13484 99 13485
spec 16208 170 16209
subst 16192 16095 16035 16205 16210
refl 16062
law 16212
subst 16191 16060 16035 16211 16213
subst 16164 16065 16037 16189 16214
spec 13495 13386 13501
subst 16140 16062 16037 16215 16216
subst 16140 16037 15849 16160 16217
* 13385 293
= 16219 13493
refl 16122
law 16221
subst 16220 295 13386 13655 16222
= 10299 13659
refl 10322
law 16225
subst 16224 282 13383 13520 16226
subst 16138 16122 16030 16223 16227
subst 16138 16030 15849 16218 16228
refl 10324
law 16230
subst 16137 10322 15849 16229 16231
subst 15847 16025 15853 16135 16232
subst 15847 15853 15145 16024 16233
refl 10333
law 16235
subst 15846 10324 15145 16234 16236
subst 15143 15683 15151 15844 16237
subst 15143 15151 13694 15682 16238
refl 10341
law 16240
subst 15142 10333 13694 16239 16241
subst 10544 14672 13698 15140 16242
subst 10544 13698 10581 14671 16243
subst 10544 10581 10356 13685 16244
mp 10357 10543 16245
+ 495 0
+ 16247 279
+ 495 284
= 16248 16249
imp 16250 86
all 16251
imp 16252 86
imp 16253 86
all 16254
imp 16255 86
+ 10312 16247
+ 16257 284
= 10305 16258
imp 16259 86
all 16260
imp 16261 86
imp 16262 86
all 16263
imp 16264 86
+ 626 0
+ 10403 16266
+ 16267 284
= 10396 16268
imp 16269 86
all 16270
imp 16271 86
imp 16272 86
all 16273
imp 16274 86
+ 16266 279
= 16276 1007
imp 16277 86
all 16278
imp 16279 86
imp 16280 86
all 16281
imp 16282 86
imp 16283 10412
imp 16275 16284
+ 10459 99
+ 16286 284
= 10452 16287
imp 16288 86
all 16289
imp 16290 86
imp 16291 86
all 16292
imp 16293 86
imp 1014 10468
imp 16294 16295
all 16296
+ 56 0
= 10495 991
imp 16299 86
all 16300
imp 16301 86
imp 16302 86
all 16303
imp 16304 86
= 10495 999
imp 16306 86
all 16307
imp 16308 86
imp 16309 86
all 16310
imp 16311 86
imp 1014 16312
imp 16305 16313
all 16314
all 16315
spec 1498 10333 1501
spec 16316 10348 16317
spec 16297 16298 16318
spec 16285 56 16319
+ 10303 279
+ 10311 0
+ 16322 284
= 16321 16323
imp 16324 86
all 16325
imp 16326 86
imp 16327 86
all 16328
imp 16329 86
+ 10300 279
+ 10308 495
+ 16332 284
= 16331 16333
imp 16334 86
all 16335
imp 16336 86
imp 16337 86
all 16338
imp 16339 86
+ 10391 279
+ 10399 626
+ 16342 284
= 16341 16343
imp 16344 86
all 16345
imp 16346 86
imp 16347 86
all 16348
imp 16349 86
+ 10394 279
+ 10402 17
+ 16352 284
= 16351 16353
imp 16354 86
all 16355
imp 16356 86
imp 16357 86
all 16358
imp 16359 86
+ 626 17
+ 10403 16361
+ 16362 284
= 10396 16363
imp 16364 86
all 16365
imp 16366 86
imp 16367 86
all 16368
imp 16369 86
imp 16360 16370
imp 16350 16371
+ 10447 279
+ 10455 99
+ 16374 284
= 16373 16375
imp 16376 86
all 16377
imp 16378 86
imp 16379 86
all 16380
imp 16381 86
+ 10450 279
+ 10458 17
+ 16384 284
= 16383 16385
imp 16386 86
all 16387
imp 16388 86
imp 16389 86
all 16390
imp 16391 86
+ 10459 199
+ 16393 284
= 10452 16394
imp 16395 86
all 16396
imp 16397 86
imp 16398 86
all 16399
imp 16400 86
imp 16392 16401
imp 16382 16402
all 16403
+ 10490 279
+ 10498 99
+ 16406 284
= 16405 16407
imp 16408 86
all 16409
imp 16410 86
imp 16411 86
all 16412
imp 16413 86
+ 10493 279
= 16415 999
imp 16416 86
all 16417
imp 16418 86
imp 16419 86
all 16420
imp 16421 86
+ 10498 168
+ 16423 199
+ 16424 284
= 10495 16425
imp 16426 86
all 16427
imp 16428 86
imp 16429 86
all 16430
imp 16431 86
imp 16422 16432
imp 16414 16433
all 16434
all 16435
+ 10519 279
* 2224 421
* 2246 276
+ 16438 16439
+ 16440 99
+ 16441 284
= 16437 16442
imp 16443 86
all 16444
imp 16445 86
imp 16446 86
all 16447
imp 16448 86
+ 10519 170
+ 16450 279
+ 16440 168
+ 16452 199
+ 16453 284
= 16451 16454
imp 16455 86
all 16456
imp 16457 86
imp 16458 86
all 16459
imp 16460 86
imp 1006 16461
imp 16449 16462
all 16463
all 16464
all 16465
* 1320 1354
+ 16467 10518
+ 16468 279
+ 381 284
= 16469 16470
imp 16471 86
all 16472
imp 16473 86
imp 16474 86
all 16475
imp 16476 86
+ 16468 170
+ 16478 279
+ 402 284
= 16479 16480
imp 16481 86
all 16482
imp 16483 86
imp 16484 86
all 16485
imp 16486 86
imp 1006 16487
imp 16477 16488
all 16489
all 16490
all 16491
all 16492
+ 216 279
= 16494 16470
imp 16495 86
all 16496
imp 16497 86
imp 16498 86
all 16499
imp 16500 86
= 432 16480
imp 16502 86
all 16503
imp 16504 86
imp 16505 86
all 16506
imp 16507 86
imp 1006 16508
imp 16501 16509
all 16510
all 16511
all 16512
all 16513
all 16514
spec 418 278 1273
spec 16515 10324 16516
spec 16493 10344 16517
spec 16466 10332 16518
spec 16436 10347 16519
spec 16404 56 16520
spec 16372 0 16521
+ 421 168
+ 16523 284
= 2288 16524
imp 16525 86
all 16526
imp 16527 86
imp 16528 86
all 16529
imp 16530 86
+ 400 17
+ 16532 284
= 1871 16533
imp 16534 86
all 16535
imp 16536 86
imp 16537 86
all 16538
imp 16539 86
+ 10399 493
+ 16541 284
= 16341 16542
imp 16543 86
all 16544
imp 16545 86
imp 16546 86
all 16547
imp 16548 86
imp 16540 16549
imp 16531 16550
+ 1354 99
+ 16552 284
= 1353 16553
imp 16554 86
all 16555
imp 16556 86
imp 16557 86
all 16558
imp 16559 86
+ 1365 17
+ 16561 284
= 1364 16562
imp 16563 86
all 16564
imp 16565 86
imp 16566 86
all 16567
imp 16568 86
+ 10455 495
+ 16570 284
= 16373 16571
imp 16572 86
all 16573
imp 16574 86
imp 16575 86
all 16576
imp 16577 86
imp 16569 16578
imp 16560 16579
all 16580
+ 1352 99
+ 16582 284
= 2225 16583
imp 16584 86
all 16585
imp 16586 86
imp 16587 86
all 16588
imp 16589 86
= 280 999
imp 16591 86
all 16592
imp 16593 86
imp 16594 86
all 16595
imp 16596 86
* 1352 168
+ 10489 16598
+ 16599 279
* 2224 168
+ 10496 16601
+ 16602 495
+ 16603 284
= 16600 16604
imp 16605 86
all 16606
imp 16607 86
imp 16608 86
all 16609
imp 16610 86
imp 16597 16611
imp 16590 16612
all 16613
all 16614
* 2246 170
+ 16616 16601
+ 16617 279
* 2224 170
* 2246 168
+ 16619 16620
+ 16621 495
+ 16622 284
= 16618 16623
imp 16624 86
all 16625
imp 16626 86
imp 16627 86
all 16628
imp 16629 86
imp 1006 16630
imp 2256 16631
all 16632
all 16633
all 16634
= 2278 16470
imp 16636 86
all 16637
imp 16638 86
imp 16639 86
all 16640
imp 16641 86
* 1320 170
+ 16643 580
+ 16644 279
* 1320 168
+ 583 16646
+ 16647 495
+ 16648 284
= 16645 16649
imp 16650 86
all 16651
imp 16652 86
imp 16653 86
all 16654
imp 16655 86
imp 1006 16656
imp 16642 16657
all 16658
all 16659
all 16660
all 16661
+ 581 279
+ 586 284
= 16663 16664
imp 16665 86
all 16666
imp 16667 86
imp 16668 86
all 16669
imp 16670 86
imp 1006 16671
imp 16501 16672
all 16673
all 16674
all 16675
all 16676
all 16677
spec 602 278 1273
spec 16678 282 16679
spec 16662 1365 16680
spec 16635 295 16681
spec 16615 197 16682
spec 16581 5 16683
spec 16551 1 16684
mp 431 16685 1273
mp 441 16686 1273
mp 16340 16522 16687
+ 10311 279
+ 10303 0
+ 16690 284
= 16689 16691
imp 16692 86
all 16693
imp 16694 86
imp 16695 86
all 16696
imp 16697 86
+ 10402 279
= 16699 908
imp 16700 86
all 16701
imp 16702 86
imp 16703 86
all 16704
imp 16705 86
+ 10402 0
+ 16707 284
= 877 16708
imp 16709 86
all 16710
imp 16711 86
imp 16712 86
all 16713
imp 16714 86
imp 16706 16715
spec 6840 10347 6841
spec 16716 10332 16717
+ 10400 627
+ 16719 279
+ 10392 6075
+ 16721 0
+ 16722 284
= 16720 16723
imp 16724 86
all 16725
imp 16726 86
imp 16727 86
all 16728
imp 16729 86
spec 6856 10327 6857
spec 16730 10330 16731
mp 16698 16718 16732
mp 16330 16688 16733
mp 16265 16320 16734
refl 56
law 16736
+ 626 284
= 877 16738
imp 16739 86
all 16740
imp 16741 86
imp 16742 86
all 16743
imp 16744 86
= 66 1
+ 66 0
= 1 16747
= 16747 1
+ 61 0
add0 61
law 16751
= 16747 6961
= 67 6560
spec 63 5 1273
spec 16754 1 16755
refl 16298
law 16757
subst 16753 56 61 16756 16758
subst 16749 16750 61 16752 16759
subst 16748 16298 61 16760 16758
subst 16746 61 16298 16761 16756
= 877 1007
imp 16763 86
all 16764
imp 16765 86
imp 16766 86
all 16767
imp 16768 86
spec 553 278 1273
spec 16769 56 16770
subst 16745 56 16298 16762 16771
subst 16283 56 56 16737 16772
mp 16256 16735 16773
mp 10321 16246 16774
intro 16775
intro 16776
gen 16777
gen 16778
gen 16779
gen 16780
gen 16781
gen 16782
gen 16783
gen 16784
gen 16785
gen 16786
mp 697 10297 16787
intro 16788
+ 495 942
+ 16790 542
+ 627 542
+ 16792 0
+ 16793 544
= 16791 16794
imp 16795 86
all 16796
imp 16797 86
spec 638 1 1273
+ 66 48
+ 16800 67
+ 942 67
+ 16802 0
+ 16803 66
= 16801 16804
spec 16796 5 1273
= 16791 1
* 5 17
+ 6560 16808
+ 16793 495
= 1 16810
= 16810 1
+ 6560 66
* 5 99
+ 16814 495
+ 16814 1
= 16815 16816
* 1 99
= 544 16818
spec 63 17 1273
spec 16819 5 16820
refl 16813
law 16822
subst 16817 66 16808 16821 16823
+ 1 495
= 16810 16825
= 16793 1
+ 6560 0
add0 6560
law 16829
= 16793 6961
= 16792 1
+ 0 6560
spec 3 6560 1273
+ 0 67
+ 0 542
= 16836 2
spec 16819 1 16820
refl 16835
law 16839
subst 16837 67 6560 16838 16840
+ 1 542
= 16792 16842
refl 16802
law 16844
subst 16843 942 0 6410 16845
subst 16832 16835 16833 16841 16846
subst 16832 16833 6560 16834 16847
refl 16803
law 16849
subst 16831 16802 6560 16848 16850
subst 16827 16828 6560 16830 16851
refl 16804
law 16853
subst 16826 16803 6560 16852 16854
subst 16812 16813 16809 16824 16855
subst 16811 16804 16809 16856 16854
+ 16808 6560
+ 511 1
+ 1 511
= 16859 16860
spec 15 16808 1273
spec 16861 6560 16862
+ 16808 67
+ 511 542
= 16865 16859
refl 16864
law 16867
subst 16866 67 6560 16838 16868
= 16791 16842
= 16790 1
+ 16808 0
add0 16808
law 16873
+ 16808 48
+ 511 942
= 16876 16859
refl 16875
law 16878
subst 16877 48 0 6512 16879
= 16790 6516
refl 16800
law 16882
subst 16881 66 16808 16821 16883
subst 16871 16875 16872 16880 16884
subst 16871 16872 16808 16874 16885
refl 16801
law 16887
subst 16870 16800 16808 16886 16888
subst 16807 16864 16858 16869 16889
subst 16807 16858 16809 16863 16890
subst 16807 16809 16804 16857 16891
mp 16805 16806 16892
intro 16893
mp 16798 16799 16894
intro 16895
gen 16896
gen 16897
gen 16898
mp 643 16789 16899
intro 16900
= 1 604
refl 6680
law 16903
subst 16902 6680 5 6682 16904
+ 17 171
+ 168 174
= 16906 16907
imp 16908 86
all 16909
imp 16910 86
imp 16911 86
all 16912
imp 16913 86
imp 331 16914
+ 17 343
+ 99 345
= 16916 16917
imp 16918 86
all 16919
imp 16920 86
imp 16921 86
all 16922
imp 16923 86
imp 362 16924
all 16925
spec 577 17 1273
spec 16926 5 16927
spec 16915 6961 16928
mp 612 16929 1273
subst 16914 6961 1 8393 16930
subst 324 5 6680 16905 16931
intro 16932
gen 16933
gen 16934
gen 16935
mp 625 16901 16936
intro 16937
* 381 197
+ 16939 580
+ 16940 379
= 16941 587
imp 16942 86
all 16943
imp 16944 86
imp 16945 86
all 16946
imp 16947 86
+ 16940 382
= 582 16949
imp 16950 86
all 16951
imp 16952 86
imp 16953 86
all 16954
imp 16955 86
+ 10384 13481
* 246 295
+ 16958 579
+ 16959 12267
= 16957 16960
imp 16961 86
all 16962
imp 16963 86
imp 16964 86
all 16965
imp 16966 86
+ 16959 13481
+ 17 12267
= 16968 16969
imp 16970 86
all 16971
imp 16972 86
imp 16973 86
all 16974
imp 16975 86
= 16957 16969
imp 16977 86
all 16978
imp 16979 86
imp 16980 86
all 16981
imp 16982 86
imp 16976 16983
imp 16967 16984
* 170 17
+ 626 16986
+ 16987 56
+ 656 13590
+ 99 12276
= 16989 16990
imp 16991 86
all 16992
imp 16993 86
imp 16994 86
all 16995
imp 16996 86
+ 99 13590
+ 17 12276
= 16998 16999
imp 17000 86
all 17001
imp 17002 86
imp 17003 86
all 17004
imp 17005 86
= 16989 16999
imp 17007 86
all 17008
imp 17009 86
imp 17010 86
all 17011
imp 17012 86
imp 17006 17013
imp 16997 17014
all 17015
* 213 25
+ 17017 493
+ 168 13446
+ 99 13447
= 17019 17020
imp 17021 86
all 17022
imp 17023 86
imp 17024 86
all 17025
imp 17026 86
+ 99 13446
+ 17 13447
= 17028 17029
imp 17030 86
all 17031
imp 17032 86
imp 17033 86
all 17034
imp 17035 86
= 17019 17029
imp 17037 86
all 17038
imp 17039 86
imp 17040 86
all 17041
imp 17042 86
imp 17036 17043
imp 17027 17044
all 17045
all 17046
+ 525 493
spec 336 215 1273
spec 17047 17048 17049
spec 17016 17018 17050
spec 16985 16988 17051
+ 580 379
+ 580 382
= 17053 17054
imp 17055 86
all 17056
imp 17057 86
imp 17058 86
all 17059
imp 17060 86
+ 579 379
+ 16939 382
= 17062 17063
imp 17064 86
all 17065
imp 17066 86
imp 17067 86
all 17068
imp 17069 86
+ 655 13481
+ 16958 12267
= 17071 17072
imp 17073 86
all 17074
imp 17075 86
imp 17076 86
all 17077
imp 17078 86
+ 579 13481
= 17080 16969
imp 17081 86
all 17082
imp 17083 86
imp 17084 86
all 17085
imp 17086 86
+ 16958 17
+ 17088 12267
= 16957 17089
imp 17090 86
all 17091
imp 17092 86
imp 17093 86
all 17094
imp 17095 86
imp 17087 17096
imp 17079 17097
+ 654 13590
+ 267 170
* 17100 293
+ 17101 12276
= 17099 17102
imp 17103 86
all 17104
imp 17105 86
imp 17106 86
all 17107
imp 17108 86
+ 654 99
+ 17110 13590
+ 17101 17
+ 17112 12276
= 17111 17113
imp 17114 86
all 17115
imp 17116 86
imp 17117 86
all 17118
imp 17119 86
imp 17006 17120
imp 17109 17121
all 17122
+ 10417 13446
+ 168 13447
= 17124 17125
imp 17126 86
all 17127
imp 17128 86
imp 17129 86
all 17130
imp 17131 86
+ 10417 99
+ 17133 13446
+ 197 13447
= 17134 17135
imp 17136 86
all 17137
imp 17138 86
imp 17139 86
all 17140
imp 17141 86
imp 17036 17142
imp 17132 17143
all 17144
all 17145
* 698 5
+ 170 17147
* 698 1
+ 168 17149
= 17148 17150
imp 17151 86
all 17152
imp 17153 86
imp 17154 86
all 17155
imp 17156 86
+ 99 17147
+ 17 17149
= 17158 17159
imp 17160 86
all 17161
imp 17162 86
imp 17163 86
all 17164
imp 17165 86
+ 295 17147
+ 197 17149
= 17167 17168
imp 17169 86
all 17170
imp 17171 86
imp 17172 86
all 17173
imp 17174 86
imp 17166 17175
imp 17157 17176
all 17177
all 17178
all 17179
spec 377 215 1273
spec 17180 525 17181
spec 17146 17017 17182
spec 17123 493 17183
spec 17098 493 17184
+ 267 13481
+ 246 12267
= 17186 17187
imp 17188 86
all 17189
imp 17190 86
imp 17191 86
all 17192
imp 17193 86
+ 215 13481
= 17195 16969
imp 17196 86
all 17197
imp 17198 86
imp 17199 86
all 17200
imp 17201 86
* 246 17
+ 17203 12267
= 17071 17204
imp 17205 86
all 17206
imp 17207 86
imp 17208 86
all 17209
imp 17210 86
imp 17202 17211
imp 17194 17212
+ 281 13590
+ 17100 12276
= 17214 17215
imp 17216 86
all 17217
imp 17218 86
imp 17219 86
all 17220
imp 17221 86
+ 10350 13590
* 17100 17
+ 17224 12276
= 17223 17225
imp 17226 86
all 17227
imp 17228 86
imp 17229 86
all 17230
imp 17231 86
imp 17006 17232
imp 17222 17233
all 17234
+ 275 13446
= 17236 17125
imp 17237 86
all 17238
imp 17239 86
imp 17240 86
all 17241
imp 17242 86
+ 10367 13446
+ 493 13447
= 17244 17245
imp 17246 86
all 17247
imp 17248 86
imp 17249 86
all 17250
imp 17251 86
imp 17036 17252
imp 17243 17253
all 17254
all 17255
+ 525 17147
+ 493 17149
= 17257 17258
imp 17259 86
all 17260
imp 17261 86
imp 17262 86
all 17263
imp 17264 86
imp 17166 17265
imp 17157 17266
all 17267
all 17268
all 17269
spec 540 215 1273
spec 17270 170 17271
spec 17256 213 17272
spec 17235 99 17273
spec 17213 25 17274
mp 390 17275 1273
mp 399 17276 1273
mp 17070 17185 17277
+ 17 13481
= 17279 16969
imp 17280 86
all 17281
imp 17282 86
imp 17283 86
all 17284
imp 17285 86
spec 553 215 1273
spec 17286 493 17287
mp 17061 17278 17288
mp 16956 17052 17289
refl 16988
law 17291
+ 10369 626
+ 17293 12267
= 17279 17294
imp 17295 86
all 17296
imp 17297 86
imp 17298 86
all 17299
imp 17300 86
* 168 25
* 213 17
+ 17302 17303
+ 17304 56
* 170 114
* 219 99
+ 17306 17307
+ 17308 66
= 17309 1
* 1 168
+ 509 509
+ 16808 17312
+ 17311 17313
+ 61 17314
* 219 114
+ 17316 525
= 1 17317
= 17317 1
+ 16808 509
+ 17311 17320
+ 61 17321
+ 17322 509
* 5 170
* 99 170
+ 511 17325
+ 17324 17326
+ 16808 17327
+ 17328 17325
= 17329 1
+ 17321 509
+ 61 17331
+ 17327 17325
+ 16808 17333
+ 16808 1
= 17334 17335
= 17333 1
+ 17320 509
+ 17311 17338
+ 17326 17325
+ 17324 17340
+ 17324 1
= 17341 17342
+ 17326 1
+ 17325 1
+ 511 17345
= 17344 17346
* 99 168
+ 17348 5
+ 17349 1
+ 17348 8
= 17350 17351
all 17352
spec 23 16808 1273
spec 17353 509 17354
spec 17347 509 17355
refl 17339
law 17357
subst 17343 17338 17313 17356 17358
+ 17327 1
+ 17324 17344
= 17360 17361
+ 10545 5
+ 17363 1
+ 10545 8
= 17364 17365
all 17366
spec 23 17311 1273
spec 17367 17320 17368
spec 17362 509 17369
subst 17337 17339 17314 17359 17370
refl 17332
law 17372
subst 17336 17331 17314 17371 17373
+ 17328 1
+ 16808 17360
= 17375 17376
+ 511 5
+ 17378 1
+ 511 8
= 17379 17380
all 17381
spec 23 61 1273
spec 17382 17321 17383
spec 17377 509 17384
subst 17330 17332 17315 17374 17385
+ 17322 493
+ 17328 525
= 17388 17375
* 1 170
= 174 17390
spec 63 168 1273
spec 17391 17 17392
refl 17387
law 17394
subst 17389 493 509 17393 17395
+ 1 525
= 17317 17397
= 17316 1
* 6338 42
* 5629 6337
= 17401 1
+ 61 16808
+ 17311 509
+ 17403 17404
+ 16808 511
+ 17324 17325
+ 17406 17407
= 17408 1
+ 16808 17404
+ 61 17410
+ 511 17407
+ 16808 17412
= 17413 17335
+ 511 17342
+ 17324 16859
= 17415 17416
+ 17348 1
+ 5 17418
= 17351 17419
all 17420
spec 34 16808 1273
spec 17421 17311 17422
spec 17417 509 17423
refl 17411
law 17425
subst 17414 17410 17321 17424 17426
+ 17406 1
+ 16808 16859
= 17428 17429
spec 17382 16808 17383
spec 17430 17404 17431
subst 17409 17411 17322 17427 17432
* 5 42
* 168 42
+ 17434 17435
* 17 6337
* 170 6337
+ 17437 17438
= 17439 1
+ 17403 17435
+ 17406 17438
= 17442 17428
= 17438 1
+ 557 493
+ 171 525
= 17446 1
+ 17311 493
+ 17324 525
= 17449 17342
refl 17448
law 17451
subst 17450 493 509 17393 17452
= 17446 17397
spec 17391 1 17392
refl 17445
law 17456
subst 17454 557 17311 17455 17457
subst 17447 17448 17404 17453 17458
* 170 8
+ 171 174
= 17460 17461
* 215 8
+ 343 345
= 17463 17464
all 17465
spec 71 168 1273
spec 17466 1 17467
spec 17462 17 17468
subst 17444 17445 17404 17459 17469
refl 17441
law 17471
subst 17443 17435 17404 17470 17472
+ 1 17438
= 17439 17474
= 17437 1
+ 56 16808
+ 66 511
= 17478 16860
refl 17477
law 17480
subst 17479 56 61 16756 17481
* 99 8
+ 542 544
= 17483 17484
all 17485
spec 71 5 1273
spec 17486 1 17487
spec 69 17 17488
subst 17476 17477 17403 17482 17489
refl 17436
law 17491
subst 17475 17434 17403 17490 17492
subst 17440 17441 17405 17473 17493
* 5629 1
+ 67 174
= 17495 17496
* 114 1
+ 544 56
= 17498 17499
all 17500
spec 77 5 1273
spec 17501 168 17502
spec 17497 42 17503
subst 17402 17436 17405 17494 17504
subst 17402 17405 17322 17433 17505
* 6338 25
* 5629 114
= 17508 17495
refl 17507
law 17510
subst 17509 25 42 6465 17511
* 1 114
= 17316 17513
spec 13509 5 13510
refl 17017
law 17516
subst 17514 213 6338 17515 17517
subst 17399 17507 17400 17512 17518
subst 17399 17400 17322 17506 17519
refl 17018
law 17521
subst 17398 17017 17322 17520 17522
subst 17319 17387 17323 17396 17523
subst 17319 17323 17315 17386 17524
subst 17318 17018 17315 17525 17522
+ 17314 61
+ 17325 17325
+ 511 17528
+ 17324 17529
+ 17530 16808
= 17531 1
+ 61 17313
+ 17311 17533
+ 17324 17335
+ 16808 17342
= 17535 17536
+ 10545 1
+ 5 17538
= 17365 17539
all 17540
spec 34 17311 1273
spec 17541 61 17542
spec 17537 17313 17543
+ 17313 61
+ 17311 17545
+ 17529 16808
+ 17324 17547
= 17548 17342
= 17547 1
+ 61 17312
+ 16808 17551
+ 511 17335
= 17553 17429
spec 17421 61 17422
spec 17554 17312 17555
+ 17312 61
+ 16808 17557
+ 17528 16808
+ 511 17559
= 17560 16859
= 17559 1
+ 61 509
+ 509 17563
+ 17325 17335
+ 16808 17345
= 17565 17566
+ 10551 8
+ 10551 1
+ 5 17569
= 17568 17570
all 17571
spec 34 509 1273
spec 17572 61 17573
spec 17567 509 17574
+ 509 61
+ 509 17576
+ 17325 16808
+ 17325 17578
= 17579 17345
+ 1 17325
= 17345 17581
spec 15 509 1273
spec 17582 61 17583
refl 17577
law 17585
subst 17580 17576 17563 17584 17586
+ 17528 1
+ 17325 17345
= 17588 17589
+ 10551 5
+ 17591 1
= 17592 17568
all 17593
spec 23 509 1273
spec 17594 509 17595
spec 17590 61 17596
subst 17562 17577 17564 17587 17597
subst 17562 17564 17551 17575 17598
refl 17558
law 17600
subst 17561 17557 17551 17599 17601
+ 17529 1
+ 511 17588
= 17603 17604
spec 17353 17312 17354
spec 17605 61 17606
subst 17550 17558 17552 17602 17607
subst 17550 17552 17533 17556 17608
refl 17546
law 17610
subst 17549 17545 17533 17609 17611
+ 17530 1
+ 17324 17603
= 17613 17614
spec 17367 17313 17368
spec 17615 61 17616
subst 17532 17546 17534 17612 17617
subst 17532 17534 17315 17544 17618
+ 17314 56
+ 17530 66
= 17621 17613
refl 17620
law 17623
subst 17622 56 61 16756 17624
+ 1 66
= 17309 17626
= 17308 1
+ 17404 17320
+ 17407 17326
= 17630 1
+ 509 17320
+ 17311 17632
+ 17325 17326
+ 17324 17634
= 17635 17342
+ 17325 16859
= 17637 17346
spec 17572 16808 17573
spec 17638 509 17639
refl 17633
law 17641
subst 17636 17632 17313 17640 17642
+ 17407 1
+ 17324 17345
= 17644 17645
spec 17367 509 17368
spec 17646 17320 17647
subst 17631 17633 17314 17643 17648
+ 17404 17303
+ 17407 17307
= 17651 17644
= 17307 1
* 6338 17
* 5629 99
= 17655 1
+ 16808 493
+ 511 525
= 17658 16859
refl 17657
law 17660
subst 17659 493 509 17393 17661
spec 17497 17 17503
subst 17656 17657 17320 17662 17663
= 17307 16818
refl 17303
law 17666
subst 17665 213 6338 17515 17667
subst 17653 17654 17320 17664 17668
refl 17650
law 17670
subst 17652 17303 17320 17669 17671
+ 1 17307
= 17308 17673
= 17306 1
= 17306 174
refl 17302
law 17677
subst 17676 25 42 6465 17678
subst 17675 17435 17404 17470 17679
refl 17304
law 17681
subst 17674 17302 17404 17680 17682
subst 17628 17650 17629 17672 17683
subst 17628 17629 17314 17649 17684
refl 17305
law 17686
subst 17627 17304 17314 17685 17687
subst 17310 17620 17527 17625 17688
subst 17310 17527 17315 17619 17689
subst 17310 17315 17018 17526 17690
+ 586 379
* 215 197
* 381 168
+ 17693 17694
+ 17695 495
+ 17696 382
= 17692 17697
imp 17698 86
all 17699
imp 17700 86
imp 17701 86
all 17702
imp 17703 86
+ 17293 13481
= 17705 16969
imp 17706 86
all 17707
imp 17708 86
imp 17709 86
all 17710
imp 17711 86
imp 17712 17301
+ 17 13590
= 17714 16990
imp 17715 86
all 17716
imp 17717 86
imp 17718 86
all 17719
imp 17720 86
imp 17006 17721
all 17722
spec 577 215 1273
spec 17723 16988 17724
spec 17713 17305 17725
+ 495 379
+ 495 382
= 17727 17728
imp 17729 86
all 17730
imp 17731 86
imp 17732 86
all 17733
imp 17734 86
+ 585 379
+ 17695 382
= 17736 17737
imp 17738 86
all 17739
imp 17740 86
imp 17741 86
all 17742
imp 17743 86
+ 10369 13481
* 216 295
* 246 170
+ 17746 17747
+ 17748 12267
= 17745 17749
imp 17750 86
all 17751
imp 17752 86
imp 17753 86
all 17754
imp 17755 86
+ 626 13481
= 17757 16969
imp 17758 86
all 17759
imp 17760 86
imp 17761 86
all 17762
imp 17763 86
+ 17748 17
+ 17765 12267
= 17705 17766
imp 17767 86
all 17768
imp 17769 86
imp 17770 86
all 17771
imp 17772 86
imp 17764 17773
imp 17756 17774
+ 673 13590
* 267 293
* 17100 215
+ 17777 17778
+ 17779 12276
= 17776 17780
imp 17781 86
all 17782
imp 17783 86
imp 17784 86
all 17785
imp 17786 86
+ 673 99
+ 17788 13590
+ 17779 17
+ 17790 12276
= 17789 17791
imp 17792 86
all 17793
imp 17794 86
imp 17795 86
all 17796
imp 17797 86
imp 17006 17798
imp 17787 17799
all 17800
+ 10428 13446
= 17802 17125
imp 17803 86
all 17804
imp 17805 86
imp 17806 86
all 17807
imp 17808 86
+ 10428 99
+ 17810 13446
= 17811 17135
imp 17812 86
all 17813
imp 17814 86
imp 17815 86
all 17816
imp 17817 86
imp 17036 17818
imp 17809 17819
all 17820
all 17821
spec 17180 16987 17181
spec 17822 17304 17823
spec 17801 56 17824
spec 17775 56 17825
+ 584 379
+ 17694 382
= 17827 17828
imp 17829 86
all 17830
imp 17831 86
imp 17832 86
all 17833
imp 17834 86
+ 583 379
+ 17693 382
= 17836 17837
imp 17838 86
all 17839
imp 17840 86
imp 17841 86
all 17842
imp 17843 86
+ 9411 13481
+ 17746 12267
= 17845 17846
imp 17847 86
all 17848
imp 17849 86
imp 17850 86
all 17851
imp 17852 86
+ 647 13481
= 17854 16969
imp 17855 86
all 17856
imp 17857 86
imp 17858 86
all 17859
imp 17860 86
+ 17746 17
+ 17862 12267
= 17745 17863
imp 17864 86
all 17865
imp 17866 86
imp 17867 86
all 17868
imp 17869 86
imp 17861 17870
imp 17853 17871
+ 671 13590
+ 17777 12276
= 17873 17874
imp 17875 86
all 17876
imp 17877 86
imp 17878 86
all 17879
imp 17880 86
+ 671 99
+ 17882 13590
+ 17777 17
+ 17884 12276
= 17883 17885
imp 17886 86
all 17887
imp 17888 86
imp 17889 86
all 17890
imp 17891 86
imp 17006 17892
imp 17881 17893
all 17894
+ 10427 13446
= 17896 17125
imp 17897 86
all 17898
imp 17899 86
imp 17900 86
all 17901
imp 17902 86
+ 10427 99
+ 17904 13446
= 17905 17135
imp 17906 86
all 17907
imp 17908 86
imp 17909 86
all 17910
imp 17911 86
imp 17036 17912
imp 17903 17913
all 17914
all 17915
spec 17180 626 17181
spec 17916 17302 17917
spec 17895 16986 17918
spec 17872 17303 17919
+ 215 379
+ 215 382
= 17921 17922
imp 17923 86
all 17924
imp 17925 86
imp 17926 86
all 17927
imp 17928 86
+ 216 13481
+ 216 12267
= 17930 17931
imp 17932 86
all 17933
imp 17934 86
imp 17935 86
all 17936
imp 17937 86
+ 9924 12267
= 17845 17939
imp 17940 86
all 17941
imp 17942 86
imp 17943 86
all 17944
imp 17945 86
imp 17202 17946
imp 17938 17947
+ 267 13590
+ 267 12276
= 17949 17950
imp 17951 86
all 17952
imp 17953 86
imp 17954 86
all 17955
imp 17956 86
+ 10335 13590
+ 10351 12276
= 17958 17959
imp 17960 86
all 17961
imp 17962 86
imp 17963 86
all 17964
imp 17965 86
imp 17006 17966
imp 17957 17967
all 17968
+ 281 13446
= 17970 17125
imp 17971 86
all 17972
imp 17973 86
imp 17974 86
all 17975
imp 17976 86
+ 10350 13446
= 17978 17245
imp 17979 86
all 17980
imp 17981 86
imp 17982 86
all 17983
imp 17984 86
imp 17036 17985
imp 17977 17986
all 17987
all 17988
spec 17270 168 17271
spec 17989 168 17990
spec 17969 99 17991
spec 17948 25 17992
spec 17286 168 17287
mp 17929 17993 17994
mp 399 17995 1273
mp 17844 17920 17996
+ 168 379
+ 168 382
= 17998 17999
imp 18000 86
all 18001
imp 18002 86
imp 18003 86
all 18004
imp 18005 86
+ 170 13481
= 18007 16969
imp 18008 86
all 18009
imp 18010 86
imp 18011 86
all 18012
imp 18013 86
= 17854 17204
imp 18015 86
all 18016
imp 18017 86
imp 18018 86
all 18019
imp 18020 86
imp 18014 18021
imp 17194 18022
spec 17235 17 17273
spec 18023 17 18024
mp 390 18025 1273
spec 17286 17 17287
mp 18006 18026 18027
mp 17835 17997 18028
mp 17744 17826 18029
spec 17286 56 17287
mp 17735 18030 18031
mp 17704 17726 18032
subst 17301 17305 17018 17691 18033
subst 16976 16988 16988 17292 18034
mp 16948 17290 18035
intro 18036
intro 18037
gen 18038
gen 18039
gen 18040
gen 18041
gen 18042
gen 18043
gen 18044
mp 603 16938 18045
intro 18046
= 316 16907
imp 18048 86
all 18049
imp 18050 86
imp 18051 86
all 18052
imp 18053 86
+ 168 343
+ 170 345
= 18055 18056
imp 18057 86
all 18058
imp 18059 86
imp 18060 86
all 18061
imp 18062 86
spec 18061 1 1273
= 558 556
spec 18049 5 1273
+ 168 16986
= 1 18067
refl 556
law 18069
subst 18068 556 558 1273 18070
mp 18065 18066 18071
intro 18072
mp 18051 18064 18073
intro 18074
mp 18063 1273 18075
intro 18076
gen 18077
mp 561 1273 18078
intro 18079
dne 18080
mp 18054 1273 18081
intro 18082
gen 18083
mp 564 1273 18084
intro 18085
dne 18086
intro 18087
gen 18088
gen 18089
gen 18090
mp 578 18047 18091
intro 18092
* 17 0
+ 5 18094
+ 5 67
= 18095 18096
imp 18097 86
all 18098
imp 18099 86
spec 550 0 1273
* 5 0
+ 1 18102
= 18103 18103
spec 18098 0 1273
refl 18103
law 18106
mp 18104 18105 18107
intro 18108
mp 18100 18101 18109
intro 18110
gen 18111
gen 18112
mp 554 18093 18113
intro 18114
+ 626 343
= 18116 527
imp 18117 86
all 18118
imp 18119 86
imp 18120 86
all 18121
imp 18122 86
+ 626 345
= 526 18124
imp 18125 86
all 18126
imp 18127 86
imp 18128 86
all 18129
imp 18130 86
+ 580 217
+ 9327 220
= 18132 18133
imp 18134 86
all 18135
imp 18136 86
imp 18137 86
all 18138
imp 18139 86
+ 9327 217
+ 17 220
= 18141 18142
imp 18143 86
all 18144
imp 18145 86
imp 18146 86
all 18147
imp 18148 86
= 18132 18142
imp 18150 86
all 18151
imp 18152 86
imp 18153 86
all 18154
imp 18155 86
imp 18149 18156
imp 18140 18157
+ 99 382
= 17062 18159
imp 18160 86
all 18161
imp 18162 86
imp 18163 86
all 18164
imp 18165 86
+ 99 379
+ 17 382
= 18167 18168
imp 18169 86
all 18170
imp 18171 86
imp 18172 86
all 18173
imp 18174 86
= 17062 18168
imp 18176 86
all 18177
imp 18178 86
imp 18179 86
all 18180
imp 18181 86
imp 18175 18182
imp 18166 18183
all 18184
+ 168 13481
+ 99 12267
= 18186 18187
imp 18188 86
all 18189
imp 18190 86
imp 18191 86
all 18192
imp 18193 86
+ 99 13481
= 18195 16969
imp 18196 86
all 18197
imp 18198 86
imp 18199 86
all 18200
imp 18201 86
= 18186 16969
imp 18203 86
all 18204
imp 18205 86
imp 18206 86
all 18207
imp 18208 86
imp 18202 18209
imp 18194 18210
all 18211
all 18212
spec 336 168 1273
spec 18213 542 18214
spec 18185 66 18215
spec 18158 67 18216
+ 170 220
= 218 18218
imp 18219 86
all 18220
imp 18221 86
imp 18222 86
all 18223
imp 18224 86
+ 10326 217
+ 16986 220
= 18226 18227
imp 18228 86
all 18229
imp 18230 86
imp 18231 86
all 18232
imp 18233 86
imp 18225 18234
= 380 18159
imp 18236 86
all 18237
imp 18238 86
imp 18239 86
all 18240
imp 18241 86
+ 9924 379
= 18243 17728
imp 18244 86
all 18245
imp 18246 86
imp 18247 86
all 18248
imp 18249 86
imp 18242 18250
all 18251
+ 493 13481
+ 495 12267
= 18253 18254
imp 18255 86
all 18256
imp 18257 86
imp 18258 86
all 18259
imp 18260 86
imp 18194 18261
all 18262
all 18263
spec 507 168 1273
spec 18264 99 18265
spec 18252 17 18266
spec 18235 5 18267
mp 353 18268 1273
mp 18131 18217 18269
+ 99 220
= 229 18271
imp 18272 86
all 18273
imp 18274 86
imp 18275 86
all 18276
imp 18277 86
+ 509 217
+ 511 220
= 18279 18280
imp 18281 86
all 18282
imp 18283 86
imp 18284 86
all 18285
imp 18286 86
imp 18278 18287
= 391 18159
imp 18289 86
all 18290
imp 18291 86
imp 18292 86
all 18293
imp 18294 86
* 17 170
+ 18296 379
+ 511 382
= 18297 18298
imp 18299 86
all 18300
imp 18301 86
imp 18302 86
all 18303
imp 18304 86
imp 18295 18305
all 18306
+ 509 13481
+ 511 12267
= 18308 18309
imp 18310 86
all 18311
imp 18312 86
imp 18313 86
all 18314
imp 18315 86
imp 18194 18316
all 18317
all 18318
spec 523 168 1273
spec 18319 5 18320
spec 18307 1 18321
spec 18288 17 18322
mp 362 18323 1273
mp 18123 18270 18324
intro 18325
intro 18326
gen 18327
gen 18328
gen 18329
gen 18330
gen 18331
mp 541 18115 18332
intro 18333
+ 17325 343
+ 17348 345
= 18335 18336
imp 18337 86
all 18338
imp 18339 86
imp 18340 86
all 18341
imp 18342 86
+ 10551 217
* 168 170
+ 18345 220
= 18344 18346
imp 18347 86
all 18348
imp 18349 86
imp 18350 86
all 18351
imp 18352 86
* 215 495
+ 17325 18354
= 18355 18336
imp 18356 86
all 18357
imp 18358 86
spec 18351 66 1273
* 170 66
+ 509 18361
* 170 67
+ 511 18363
= 18362 18364
spec 18357 67 1273
= 18355 1
* 17 183
+ 170 10326
* 99 18369
= 18370 1
* 17 184
* 99 18055
= 18373 1
* 1 18296
+ 18375 511
* 215 542
+ 17348 18377
= 1 18378
= 18378 1
+ 511 18375
+ 1 17348
= 17418 18382
spec 15 511 1273
spec 18383 18375 18384
= 18378 17418
= 18377 1
* 170 6560
* 215 16814
= 18389 1
* 1 16986
* 5 10329
= 18392 56
* 1 215
= 345 18394
spec 63 170 1273
spec 18395 17 18396
refl 18391
law 18398
subst 18393 16986 18296 18397 18399
* 17390 17
* 5 215
* 18402 1
* 5 345
= 18403 18404
spec 83 1 1273
spec 82 170 18406
spec 18405 17 18407
* 174 17
* 343 99
= 18410 16818
spec 18395 1 18396
refl 18409
law 18413
subst 18411 174 17390 18412 18414
= 1 18410
* 343 1
* 215 56
= 18417 18418
* 217 1
* 216 56
= 18420 18421
all 18422
spec 83 170 1273
spec 18423 1 18424
spec 18419 17 18425
subst 18416 18409 18388 18426 18414
subst 18390 18409 18401 18415 18427
subst 18390 18401 18391 18408 18428
subst 18390 18391 18375 18400 18429
= 18377 345
refl 18363
law 18432
subst 18431 67 6560 16838 18433
subst 18387 18388 18375 18430 18434
refl 18364
law 18436
subst 18386 18363 18375 18435 18437
subst 18380 18381 18376 18385 18438
subst 18379 18364 18376 18439 18437
+ 17390 99
* 17 18441
+ 18402 168
* 99 18443
= 18444 1
* 17 17390
+ 18446 511
* 99 18402
+ 18448 17348
= 18449 18382
= 18448 1
* 6560 170
* 16814 1
* 5 544
= 18453 18454
spec 82 17 18406
spec 18455 170 18456
* 67 170
* 542 215
= 18459 18394
refl 18458
law 18461
subst 18460 67 6560 16838 18462
= 1 18459
* 542 1
* 99 56
= 18465 18466
* 555 1
* 168 56
= 18468 18469
all 18470
spec 83 17 1273
spec 18471 1 18472
spec 18467 170 18473
subst 18464 18458 18446 18474 18462
subst 18451 18458 18452 18463 18475
subst 18451 18452 18375 18457 18476
refl 18447
law 18478
subst 18450 18446 18375 18477 18479
+ 18402 1
* 99 18481
+ 18448 544
= 18482 18483
* 168 8
+ 555 557
= 18485 18486
all 18487
spec 71 17 1273
spec 18488 17390 18489
spec 18484 99 18490
subst 18445 18447 18376 18480 18491
= 18373 544
= 18055 1
+ 99 17390
spec 6385 17390 6386
= 18055 251
refl 184
law 18498
subst 18497 174 17390 18412 18499
subst 18494 18495 18441 18496 18500
refl 18372
law 18502
subst 18493 184 18441 18501 18503
subst 18374 18442 18376 18492 18504
subst 18374 18376 18364 18440 18505
= 18370 544
refl 18368
law 18508
subst 18507 183 184 1273 18509
subst 18371 18372 18364 18506 18510
* 5 18296
+ 18512 509
= 1 18370
+ 17324 168
* 17 18515
+ 10545 170
* 99 18517
= 18518 1
* 17 17324
+ 18520 509
* 99 10545
+ 18522 17325
= 18523 17581
= 18522 1
* 16808 170
* 511 1
* 17 544
= 18527 18528
all 18467
spec 83 5 1273
spec 18530 17 18531
spec 18529 170 18532
* 66 170
* 495 215
= 18535 18394
refl 18534
law 18537
subst 18536 66 16808 16821 18538
= 1 18535
* 495 1
* 99 67
= 18541 18542
spec 18471 5 18472
spec 18543 170 18544
subst 18540 18534 18520 18545 18538
subst 18525 18534 18526 18539 18546
subst 18525 18526 18512 18533 18547
refl 18521
law 18549
subst 18524 18520 18512 18548 18550
* 99 17538
+ 18522 544
= 18552 18553
spec 18488 17324 18489
spec 18554 168 18555
subst 18519 18521 18513 18551 18556
= 18369 1
+ 168 17324
spec 13509 17324 13510
= 18369 6635
spec 18395 5 18396
refl 183
law 18563
subst 18561 171 17324 18562 18564
subst 18558 18559 18515 18560 18565
subst 18507 183 18515 18566 18509
subst 18371 18516 18513 18557 18567
subst 18514 18368 18513 18568 18509
+ 509 18512
spec 17582 18512 17583
= 18355 17345
= 18354 1
* 170 16808
* 215 511
= 18575 1
* 5 16986
* 17 10329
= 18578 67
refl 18577
law 18580
subst 18579 16986 18296 18397 18581
* 17324 17
* 10545 1
* 17 345
= 18584 18585
spec 18530 170 18531
spec 18586 17 18587
* 171 17
* 10326 99
= 18590 16818
refl 18589
law 18592
subst 18591 171 17324 18562 18593
= 1 18590
* 10326 1
* 215 67
= 18596 18597
spec 18423 5 18424
spec 18598 17 18599
subst 18595 18589 18574 18600 18593
subst 18576 18589 18583 18594 18601
subst 18576 18583 18577 18588 18602
subst 18576 18577 18512 18582 18603
= 18354 345
refl 18361
law 18606
subst 18605 66 16808 16821 18607
subst 18573 18574 18512 18604 18608
refl 18362
law 18610
subst 18572 18361 18512 18609 18611
subst 18367 18570 18513 18571 18612
subst 18367 18513 18368 18569 18613
subst 18367 18368 18364 18511 18614
mp 18365 18366 18615
intro 18616
mp 18359 18360 18617
intro 18618
mp 18353 1273 18619
intro 18620
gen 18621
mp 187 1273 18622
intro 18623
dne 18624
mp 18343 1273 18625
intro 18626
gen 18627
mp 190 1273 18628
intro 18629
dne 18630
intro 18631
gen 18632
gen 18633
gen 18634
gen 18635
mp 524 18334 18636
intro 18637
+ 525 18354
= 18639 18124
imp 18640 86
all 18641
imp 18642 86
spec 18138 66 1273
+ 493 18361
+ 495 18363
= 18645 18646
spec 18641 67 1273
= 18639 1
* 183 17
* 18369 99
= 18651 1
* 184 17
* 18055 99
= 18654 1
+ 626 18377
= 1 18656
= 18656 1
+ 1 18377
= 18656 18659
= 557 17311
spec 63 99 1273
spec 18661 17 18662
refl 18646
law 18664
subst 18660 495 511 18663 18665
subst 18658 18364 18381 18438 18666
subst 18658 18381 18376 18385 18667
subst 18657 18646 18376 18668 18665
* 18441 17
* 18443 99
= 18671 1
+ 18401 495
* 18402 99
+ 18674 626
= 18675 1
+ 18375 495
* 5 10548
+ 18678 626
+ 18678 1
= 18679 18680
refl 18677
law 18682
subst 18681 495 511 18663 18683
+ 1 626
= 18675 18685
= 18674 1
subst 18687 18391 18375 18400 18408
refl 18673
law 18689
subst 18686 18401 18375 18688 18690
subst 18676 18677 18376 18684 18691
* 18443 1
+ 18403 557
= 18693 18694
+ 10546 5
* 18696 1
* 10546 1
+ 18698 56
= 18697 18699
all 18700
spec 77 17390 1273
spec 18701 99 18702
spec 18695 17 18703
subst 18672 18673 18376 18692 18704
= 18654 16818
refl 18653
law 18707
subst 18706 184 18441 18501 18708
subst 18655 18670 18376 18705 18709
subst 18655 18376 18646 18669 18710
= 18651 16818
refl 18650
law 18713
subst 18712 183 184 1273 18714
subst 18652 18653 18646 18711 18715
= 1 18651
* 18515 17
* 18517 99
= 18719 1
+ 18583 493
* 10545 99
+ 18722 525
= 18723 1
+ 18512 493
* 17 10548
+ 18726 525
+ 18726 1
= 18727 18728
refl 18725
law 18730
subst 18729 493 509 17393 18731
= 18723 17397
= 18722 1
subst 18734 18577 18512 18582 18588
refl 18721
law 18736
subst 18733 18583 18512 18735 18737
subst 18724 18725 18513 18732 18738
* 18517 1
+ 18584 174
= 18740 18741
+ 10549 5
* 18743 1
* 10549 1
+ 18745 56
= 18744 18746
all 18747
spec 77 17324 1273
spec 18748 168 18749
spec 18742 17 18750
subst 18720 18721 18513 18739 18751
subst 18712 183 18515 18566 18714
subst 18652 18718 18513 18752 18753
subst 18717 18650 18513 18754 18714
+ 1 18354
= 18639 18756
refl 18645
law 18758
subst 18757 493 509 17393 18759
subst 18649 18362 18570 18612 18760
subst 18649 18570 18513 18571 18761
subst 18649 18513 18650 18755 18762
subst 18649 18650 18646 18716 18763
mp 18647 18648 18764
intro 18765
mp 18643 18644 18766
intro 18767
mp 18140 1273 18768
intro 18769
gen 18770
mp 187 1273 18771
intro 18772
dne 18773
mp 18131 1273 18774
intro 18775
gen 18776
mp 190 1273 18777
intro 18778
dne 18779
intro 18780
gen 18781
gen 18782
gen 18783
gen 18784
mp 508 18638 18785
intro 18786
+ 470 343
= 18788 364
imp 18789 86
all 18790
imp 18791 86
imp 18792 86
all 18793
imp 18794 86
+ 5661 220
= 218 18796
imp 18797 86
all 18798
imp 18799 86
imp 18800 86
all 18801
imp 18802 86
+ 5661 217
= 18804 18142
imp 18805 86
all 18806
imp 18807 86
imp 18808 86
all 18809
imp 18810 86
= 218 18142
imp 18812 86
all 18813
imp 18814 86
imp 18815 86
all 18816
imp 18817 86
imp 18811 18818
imp 18803 18819
= 380 18168
imp 18821 86
all 18822
imp 18823 86
imp 18824 86
all 18825
imp 18826 86
imp 18175 18827
imp 18242 18828
all 18829
spec 18213 99 18214
spec 18830 18 18831
spec 18820 25 18832
mp 478 18833 1273
+ 169 217
+ 173 220
= 18835 18836
imp 18837 86
all 18838
imp 18839 86
imp 18840 86
all 18841
imp 18842 86
imp 18278 18843
+ 5629 379
+ 173 382
= 18845 18846
imp 18847 86
all 18848
imp 18849 86
imp 18850 86
all 18851
imp 18852 86
imp 18295 18853
all 18854
+ 169 13481
+ 173 12267
= 18856 18857
imp 18858 86
all 18859
imp 18860 86
imp 18861 86
all 18862
imp 18863 86
imp 18194 18864
all 18865
all 18866
spec 341 168 1273
spec 18867 5 18868
spec 18855 1 18869
spec 18844 17 18870
mp 362 18871 1273
mp 18795 18834 18872
intro 18873
intro 18874
gen 18875
gen 18876
gen 18877
gen 18878
gen 18879
mp 492 18787 18880
intro 18881
+ 421 400
+ 18883 279
+ 276 293
+ 18885 199
+ 18886 284
= 18884 18887
imp 18888 86
all 18889
imp 18890 86
imp 18891 86
all 18892
imp 18893 86
+ 282 295
+ 447 253
+ 18895 18896
+ 1365 197
+ 443 250
+ 18898 18899
= 18897 18900
+ 18885 18899
+ 18895 448
= 18902 18903
+ 1354 1365
+ 18905 279
+ 18883 17
+ 18907 284
= 18906 18908
imp 18909 86
all 18910
imp 18911 86
imp 18912 86
all 18913
imp 18914 86
+ 1379 279
+ 444 17
+ 18917 284
= 18916 18918
imp 18919 86
all 18920
imp 18921 86
imp 18922 86
all 18923
imp 18924 86
imp 18915 18925
imp 18904 18926
+ 18883 5
+ 18885 444
= 18928 18929
+ 1352 282
+ 18931 279
+ 18905 17
+ 18933 284
= 18932 18934
imp 18935 86
all 18936
imp 18937 86
imp 18938 86
all 18939
imp 18940 86
= 1377 5873
imp 18942 86
all 18943
imp 18944 86
imp 18945 86
all 18946
imp 18947 86
imp 18941 18948
imp 18930 18949
all 18950
+ 18905 5
= 18952 18907
+ 2224 276
+ 18954 279
+ 18931 17
+ 18956 284
= 18955 18957
imp 18958 86
all 18959
imp 18960 86
imp 18961 86
all 18962
imp 18963 86
imp 18964 5914
imp 18953 18965
all 18966
all 18967
+ 18931 5
= 18969 199
+ 2246 421
+ 18971 279
= 18972 5930
imp 18973 86
all 18974
imp 18975 86
imp 18976 86
all 18977
imp 18978 86
imp 18979 5914
imp 18970 18980
all 18981
all 18982
all 18983
spec 5955 18895 5956
spec 18984 18898 18985
spec 18968 18899 18986
spec 18951 18896 18987
spec 18927 8 18988
= 18902 1
+ 267 281
+ 216 18991
+ 215 18992
+ 170 18993
+ 168 18994
+ 99 18995
+ 17 18996
= 1 18903
= 18903 1
+ 168 13532
+ 17 19000
+ 170 13383
+ 99 19002
+ 19001 19003
+ 215 13385
+ 168 19005
+ 19003 19006
= 19007 1
+ 19000 19003
+ 17 19009
+ 19002 19006
+ 99 19011
= 19012 100
= 19011 1
+ 99 18994
+ 168 19015
+ 170 251
+ 168 6635
= 19017 19018
+ 215 8
+ 5 13651
= 19020 19021
all 19022
spec 34 168 1273
spec 19023 99 19024
spec 19019 18994 19025
+ 13532 19003
+ 168 19027
+ 13383 19006
+ 170 19029
= 19030 6635
= 19029 1
+ 170 18992
+ 99 19033
+ 215 19034
+ 281 275
+ 267 19036
+ 215 19037
+ 168 19038
+ 216 19039
= 19040 1
+ 215 19033
+ 99 19042
+ 216 19038
+ 168 19044
= 19045 251
+ 216 13651
+ 215 5968
= 19047 19048
+ 267 8
+ 5 5979
= 19050 19051
all 19052
spec 34 215 1273
spec 19053 170 19054
spec 19049 18992 19055
refl 19043
law 19057
subst 19046 19042 18994 19056 19058
+ 216 251
+ 168 5968
= 19060 19061
spec 19053 99 19054
spec 19062 19033 19063
subst 19041 19043 19015 19059 19064
+ 267 19003
+ 215 19066
+ 281 19006
+ 216 19068
= 19069 5968
= 19068 1
+ 267 19002
+ 99 19072
+ 281 19005
+ 168 19074
= 19075 251
= 19074 1
+ 267 13383
+ 170 19078
+ 281 13385
+ 215 19080
= 19081 13651
+ 281 5979
+ 267 5992
= 19083 19084
+ 275 8
+ 5 6006
= 19086 19087
all 19088
spec 34 267 1273
spec 19089 216 19090
spec 19085 281 19091
refl 19079
law 19093
subst 19082 19078 18992 19092 19094
+ 281 13651
+ 215 5992
= 19096 19097
spec 19089 170 19090
spec 19098 13383 19099
subst 19077 19079 19033 19095 19100
refl 19073
law 19102
subst 19076 19072 19033 19101 19103
+ 281 251
+ 168 5992
= 19105 19106
spec 19089 99 19090
spec 19107 19002 19108
subst 19071 19073 19034 19104 19109
refl 19067
law 19111
subst 19070 19066 19034 19110 19112
+ 13383 1
+ 216 5992
= 19114 19115
+ 13638 1
= 19117 19050
all 19118
spec 23 215 1273
spec 19119 267 19120
spec 19116 19003 19121
subst 19032 19067 19035 19113 19122
subst 19032 19035 19015 19065 19123
refl 19028
law 19125
subst 19031 19027 19015 19124 19126
+ 19002 1
+ 170 19114
= 19128 19129
+ 270 1
= 19131 19020
all 19132
spec 23 168 1273
spec 19133 13532 19134
spec 19130 19003 19135
subst 19014 19028 19016 19127 19136
subst 19014 19016 18996 19026 19137
refl 19010
law 19139
subst 19013 19009 18996 19138 19140
+ 19003 1
+ 99 19128
= 19142 19143
= 8270 6353
all 19145
spec 23 17 1273
spec 19146 19000 19147
spec 19144 19003 19148
subst 19008 19010 18997 19141 19149
+ 19001 18899
+ 19003 448
= 19152 19142
= 448 1
+ 170 281
+ 99 216
+ 19155 19156
+ 215 275
+ 168 267
+ 19158 19159
= 19160 1
+ 99 13383
+ 170 19162
+ 215 251
+ 168 13651
= 19164 19165
+ 216 8
+ 5 5968
= 19167 19168
all 19169
spec 34 170 1273
spec 19170 99 19171
spec 19166 13383 19172
+ 281 19156
+ 170 19174
+ 275 19159
+ 215 19176
= 19177 13651
= 19176 1
+ 99 282
+ 168 276
= 19181 251
refl 19180
law 19183
subst 19182 282 13383 13520 19184
+ 275 251
+ 168 6006
= 19186 19187
+ 420 8
+ 420 1
+ 5 19190
= 19189 19191
all 19192
spec 34 281 1273
spec 19193 99 19194
spec 19188 216 19195
subst 19179 19180 19162 19185 19196
refl 19175
law 19198
subst 19178 19174 19162 19197 19199
+ 19158 1
+ 215 6006
= 19201 19202
+ 216 5
+ 19204 1
= 19205 19167
all 19206
spec 23 170 1273
spec 19207 281 19208
spec 19203 19156 19209
subst 19161 19175 19163 19200 19210
subst 19161 19163 19003 19173 19211
+ 19155 250
+ 19158 447
= 19214 19201
+ 1 267
= 5979 19216
spec 15 216 1273
spec 19217 99 19218
refl 19213
law 19220
subst 19215 250 19156 19219 19221
+ 1 447
= 448 19223
spec 13518 170 13519
refl 18899
law 19226
subst 19224 443 19155 19225 19227
subst 19154 19213 19157 19222 19228
subst 19154 19157 19003 19212 19229
refl 19151
law 19231
subst 19153 18899 19003 19230 19232
+ 1 448
= 18903 19234
= 18895 1
+ 13532 169
+ 13383 13386
= 19238 1
+ 17 19159
+ 215 19240
+ 99 19155
+ 216 19242
= 19243 1
+ 215 19159
+ 17 19245
+ 216 19155
+ 99 19247
= 19248 100
+ 216 6635
+ 170 5968
= 19250 19251
spec 19053 168 19054
spec 19252 267 19253
refl 19246
law 19255
subst 19249 19245 19000 19254 19256
+ 216 100
+ 99 5968
= 19258 19259
spec 19053 17 19054
spec 19260 19159 19261
subst 19244 19246 19001 19257 19262
+ 267 169
+ 215 19264
+ 281 13386
+ 216 19266
= 19267 5968
= 19266 1
+ 17 447
+ 99 443
= 19271 100
spec 13662 168 13663
refl 19270
law 19274
subst 19272 447 19159 19273 19275
+ 281 100
+ 99 5992
= 19277 19278
spec 19089 17 19090
spec 19279 168 19280
subst 19269 19270 19240 19276 19281
refl 19265
law 19283
subst 19268 19264 19240 19282 19284
spec 19116 169 19121
subst 19239 19265 19241 19285 19286
subst 19239 19241 19001 19263 19287
+ 13532 197
+ 13383 295
= 19290 19114
refl 19289
law 19292
subst 19291 197 169 13511 19293
+ 1 295
= 18895 19295
refl 18898
law 19297
subst 19296 1365 13532 13664 19298
subst 19236 19289 19237 19294 19299
subst 19236 19237 19001 19288 19300
refl 18900
law 19302
subst 19235 18898 19001 19301 19303
subst 18999 19151 19004 19233 19304
subst 18999 19004 18997 19150 19305
subst 18998 18900 18997 19306 19303
+ 19003 19001
+ 19006 19003
= 19309 1
+ 17 18995
+ 99 19311
+ 168 100
+ 99 251
= 19313 19314
spec 6638 17 6639
spec 19315 18995 19316
+ 19002 19001
+ 99 19318
+ 19005 19003
+ 168 19320
= 19321 251
= 19320 1
+ 168 18993
+ 17 19324
+ 170 19325
+ 216 19037
+ 170 19327
+ 99 19328
+ 215 19329
= 19330 1
+ 170 19324
+ 17 19332
+ 215 19328
+ 99 19334
= 19335 100
+ 215 6635
+ 170 13651
= 19337 19338
spec 19170 168 19171
spec 19339 18993 19340
refl 19333
law 19342
subst 19336 19332 18995 19341 19343
+ 215 100
+ 99 13651
= 19345 19346
spec 19170 17 19171
spec 19347 19324 19348
subst 19331 19333 19311 19344 19349
+ 13383 19001
+ 170 19351
+ 13385 19003
+ 215 19353
= 19354 13651
= 19353 1
+ 215 18991
+ 168 19357
+ 17 19358
+ 216 19359
+ 216 19036
+ 170 19361
+ 99 19362
+ 267 19363
= 19364 1
+ 216 19358
+ 17 19366
+ 267 19362
+ 99 19368
= 19369 100
= 19368 1
+ 216 19357
+ 168 19372
+ 267 19361
+ 170 19374
= 19375 6635
+ 267 5968
+ 216 5979
= 19377 19378
+ 281 8
+ 5 5992
= 19380 19381
all 19382
spec 34 216 1273
spec 19383 215 19384
spec 19379 18991 19385
refl 19373
law 19387
subst 19376 19372 18993 19386 19388
+ 267 6635
+ 170 5979
= 19390 19391
spec 19383 168 19384
spec 19392 19357 19393
subst 19371 19373 19324 19389 19394
refl 19367
law 19396
subst 19370 19366 19324 19395 19397
+ 267 100
+ 99 5979
= 19399 19400
spec 19383 17 19384
spec 19401 19358 19402
subst 19365 19367 19325 19398 19403
+ 281 19001
+ 216 19405
+ 275 19003
+ 267 19407
= 19408 5979
= 19407 1
+ 281 19000
+ 17 19411
+ 275 19002
+ 99 19413
= 19414 100
= 19413 1
+ 281 13532
+ 168 19417
+ 275 13383
+ 170 19419
= 19420 6635
= 19419 1
+ 281 267
+ 215 19423
+ 275 281
+ 216 19425
= 19426 5968
spec 13518 267 13519
refl 19424
law 19429
subst 19427 19423 18991 19428 19430
+ 275 5968
+ 216 6006
= 19432 19433
spec 19193 215 19194
spec 19434 267 19435
subst 19422 19424 19357 19431 19436
refl 19418
law 19438
subst 19421 19417 19357 19437 19439
+ 275 6635
+ 170 6006
= 19441 19442
spec 19193 168 19194
spec 19443 13532 19444
subst 19416 19418 19358 19440 19445
refl 19412
law 19447
subst 19415 19411 19358 19446 19448
+ 275 100
+ 99 6006
= 19450 19451
spec 19193 17 19194
spec 19452 19000 19453
subst 19410 19412 19359 19449 19454
refl 19406
law 19456
subst 19409 19405 19359 19455 19457
+ 13385 1
+ 267 6006
= 19459 19460
+ 5981 1
= 19462 19380
all 19463
spec 23 216 1273
spec 19464 281 19465
spec 19461 19001 19466
subst 19356 19406 19360 19458 19467
subst 19356 19360 19325 19404 19468
refl 19352
law 19470
subst 19355 19351 19325 19469 19471
+ 19005 1
+ 215 19459
= 19473 19474
spec 19207 13383 19208
spec 19475 19001 19476
subst 19323 19352 19326 19472 19477
subst 19323 19326 19311 19350 19478
refl 19319
law 19480
subst 19322 19318 19311 19479 19481
+ 19006 1
+ 168 19473
= 19483 19484
+ 254 1
= 19486 6634
all 19487
spec 23 99 1273
spec 19488 19002 19489
spec 19485 19001 19490
subst 19310 19319 19312 19482 19491
subst 19310 19312 18997 19317 19492
+ 19003 18896
+ 19006 18899
= 19495 19483
= 18899 1
+ 17 215
+ 19159 19498
= 19157 1
+ 17 13532
+ 168 19501
+ 170 100
+ 99 6635
= 19503 19504
spec 19023 17 19024
spec 19505 13532 19506
+ 267 19498
+ 168 19508
= 19175 6635
= 19174 1
+ 17 1365
= 19180 100
refl 19512
law 19514
subst 19513 1365 13532 13664 19515
spec 19279 215 19280
subst 19511 19512 19501 19516 19517
refl 19509
law 19519
subst 19510 19508 19501 19518 19520
+ 19155 1
+ 170 5992
= 19522 19523
spec 19133 267 19134
spec 19524 19498 19525
subst 19500 19509 19502 19521 19526
subst 19500 19502 19001 19507 19527
+ 19159 253
= 19213 19522
+ 1 216
= 5968 19531
spec 15 215 1273
spec 19532 17 19533
refl 19529
law 19535
subst 19530 253 19498 19534 19536
+ 1 250
= 18899 19538
refl 18896
law 19540
subst 19539 447 19159 19273 19541
subst 19497 19529 19499 19537 19542
subst 19497 19499 19001 19528 19543
refl 19494
law 19545
subst 19496 18896 19001 19544 19546
+ 1 18899
= 18902 19548
= 18885 1
+ 13385 13534
= 19551 1
+ 168 19158
+ 267 19553
= 19554 1
+ 267 19158
+ 168 19556
= 19557 251
+ 267 13651
+ 215 5979
= 19559 19560
spec 19383 170 19384
spec 19561 281 19562
refl 19248
law 19564
subst 19558 19247 19002 19563 19565
+ 267 251
+ 168 5979
= 19567 19568
spec 19383 99 19384
spec 19569 19155 19570
subst 19555 19248 19003 19566 19571
+ 275 13534
+ 267 19573
= 19574 5979
= 19573 1
+ 168 446
= 19577 251
refl 19271
law 19579
subst 19578 443 19155 19225 19580
spec 19188 170 19195
subst 19576 19271 19242 19581 19582
refl 19267
law 19584
subst 19575 19266 19242 19583 19585
spec 19461 13386 19466
subst 19552 19267 19243 19586 19587
subst 19552 19243 19003 19572 19588
+ 13385 293
= 19590 19459
refl 19290
law 19592
subst 19591 295 13386 13655 19593
+ 1 293
= 18885 19595
refl 18895
law 19597
subst 19596 282 13383 13520 19598
subst 19550 19290 19238 19594 19599
subst 19550 19238 19003 19589 19600
refl 18897
law 19602
subst 19549 18895 19003 19601 19603
subst 18990 19494 19308 19547 19604
subst 18990 19308 18997 19493 19605
subst 18990 18997 18900 19307 19606
mp 18901 18989 19607
+ 18883 197
+ 19609 284
= 18906 19610
imp 19611 86
all 19612
imp 19613 86
imp 19614 86
all 19615
imp 19616 86
imp 16540 19617
imp 16531 19618
+ 18905 199
+ 19620 284
= 18932 19621
imp 19622 86
all 19623
imp 19624 86
imp 19625 86
all 19626
imp 19627 86
imp 16569 19628
imp 16560 19629
all 19630
+ 1352 168
+ 19632 199
+ 19633 284
= 18955 19634
imp 19635 86
all 19636
imp 19637 86
imp 19638 86
all 19639
imp 19640 86
imp 16597 19641
imp 16590 19642
all 19643
all 19644
+ 2246 170
+ 19646 279
+ 2224 168
+ 19648 199
+ 19649 284
= 19647 19650
imp 19651 86
all 19652
imp 19653 86
imp 19654 86
all 19655
imp 19656 86
imp 1006 19657
imp 2256 19658
all 19659
all 19660
all 19661
+ 1320 170
+ 19663 279
= 19664 16480
imp 19665 86
all 19666
imp 19667 86
imp 19668 86
all 19669
imp 19670 86
imp 1006 19671
imp 16642 19672
all 19673
all 19674
all 19675
all 19676
spec 16515 282 16516
spec 19677 1365 19678
spec 19662 295 19679
spec 19645 197 19680
spec 19631 5 19681
spec 19619 1 19682
mp 431 19683 1273
mp 441 19684 1273
mp 18894 19608 19685
intro 19686
intro 19687
gen 19688
gen 19689
gen 19690
gen 19691
gen 19692
gen 19693
gen 19694
gen 19695
gen 19696
gen 19697
mp 469 18882 19698
intro 19699
+ 1365 13481
= 19701 16969
imp 19702 86
all 19703
imp 19704 86
imp 19705 86
all 19706
imp 19707 86
+ 213 25
+ 197 8
+ 219 114
= 19711 1
+ 5 169
+ 1 19713
+ 295 18
= 1 19715
= 19715 1
+ 169 13
+ 13386 6606
= 19719 1
+ 1 6338
+ 17 19721
+ 5 5629
+ 99 19723
= 19724 1
+ 17 6338
+ 1 19726
+ 99 5629
+ 5 19728
= 19729 8
+ 99 25
= 19731 6671
spec 6356 5 6357
spec 19732 168 19733
refl 19727
law 19735
subst 19730 19726 19713 19734 19736
spec 6227 6338 6358
subst 19725 19727 19714 19737 19738
+ 168 13
+ 17 19740
+ 170 6606
+ 99 19742
= 19743 100
= 19742 1
+ 1 213
+ 5 219
= 19747 8
refl 19746
law 19749
subst 19748 213 6338 17515 19750
spec 19023 1 19024
spec 6637 5 19752
subst 19745 19746 19721 19751 19753
refl 19741
law 19755
subst 19744 19740 19721 19754 19756
+ 13386 1
= 19758 19504
spec 19146 168 19147
spec 19759 13 19760
subst 19720 19741 19722 19757 19761
subst 19720 19722 19714 19739 19762
+ 169 8
+ 13386 18
= 19765 19758
spec 7977 1 7978
refl 19764
law 19768
subst 19766 8 13 19767 19769
+ 1 18
= 19715 19771
refl 19710
law 19773
subst 19772 197 169 13511 19774
subst 19717 19764 19718 19770 19775
subst 19717 19718 19714 19763 19776
subst 19716 19710 19714 19777 19774
+ 6338 42
+ 5629 6337
= 19780 1
+ 1 169
+ 5 19782
spec 32 169 6230
+ 168 42
+ 5 19785
+ 170 6337
+ 17 19787
= 19788 25
= 19787 1
+ 1 197
+ 5 295
= 19792 8
refl 19791
law 19794
subst 19793 197 169 13511 19795
spec 6637 17 19752
subst 19790 19791 19782 19796 19797
refl 19786
law 19799
subst 19789 19785 19782 19798 19800
+ 5629 1
+ 17 6635
= 19802 19803
spec 6314 168 6315
spec 19804 42 19805
subst 19781 19786 19783 19801 19806
subst 19781 19783 19714 19784 19807
+ 6338 25
+ 5629 114
= 19810 19802
refl 19809
law 19812
subst 19811 25 42 6465 19813
+ 1 114
= 19711 19815
refl 19709
law 19817
subst 19816 213 6338 17515 19818
subst 19712 19809 19779 19814 19819
subst 19712 19779 19714 19808 19820
subst 19712 19714 19710 19778 19821
+ 246 295
+ 19823 12267
= 17279 19824
imp 19825 86
all 19826
imp 19827 86
imp 19828 86
all 19829
imp 19830 86
refl 295
law 19832
+ 246 17
+ 19834 12267
= 19701 19835
imp 19836 86
all 19837
imp 19838 86
imp 19839 86
all 19840
imp 19841 86
imp 17202 19842
imp 17194 19843
+ 281 99
+ 19845 13590
+ 17100 17
+ 19847 12276
= 19846 19848
imp 19849 86
all 19850
imp 19851 86
imp 19852 86
all 19853
imp 19854 86
imp 17006 19855
imp 17222 19856
all 19857
+ 2729 13446
= 19859 17135
imp 19860 86
all 19861
imp 19862 86
imp 19863 86
all 19864
imp 19865 86
imp 17036 19866
imp 17243 19867
all 19868
all 19869
spec 17180 170 17181
spec 19870 213 19871
spec 19858 99 19872
spec 19844 25 19873
mp 390 19874 1273
mp 399 19875 1273
subst 19831 295 295 19833 19876
subst 19708 19709 19710 19822 19877
intro 19878
intro 19879
gen 19880
gen 19881
gen 19882
gen 19883
gen 19884
gen 19885
gen 19886
mp 419 19700 19887
intro 19888
= 363 471
imp 19890 86
all 19891
imp 19892 86
imp 19893 86
all 19894
imp 19895 86
+ 293 217
= 19897 18796
imp 19898 86
all 19899
imp 19900 86
imp 19901 86
all 19902
imp 19903 86
= 19897 18142
imp 19905 86
all 19906
imp 19907 86
imp 19908 86
all 19909
imp 19910 86
imp 18811 19911
imp 19904 19912
= 401 18159
imp 19914 86
all 19915
imp 19916 86
imp 19917 86
all 19918
imp 19919 86
= 401 18168
imp 19921 86
all 19922
imp 19923 86
imp 19924 86
all 19925
imp 19926 86
imp 18175 19927
imp 19920 19928
all 19929
spec 18213 114 18214
spec 19930 18 19931
spec 19913 25 19932
+ 253 217
= 19934 221
imp 19935 86
all 19936
imp 19937 86
imp 19938 86
all 19939
imp 19940 86
imp 18225 19941
+ 216 17
+ 19943 379
+ 199 382
= 19944 19945
imp 19946 86
all 19947
imp 19948 86
imp 19949 86
all 19950
imp 19951 86
imp 18242 19952
all 19953
+ 197 13481
+ 199 12267
= 19955 19956
imp 19957 86
all 19958
imp 19959 86
imp 19960 86
all 19961
imp 19962 86
imp 18194 19963
all 19964
all 19965
spec 211 168 1273
spec 19966 99 19967
spec 19954 17 19968
spec 19942 5 19969
mp 353 19970 1273
mp 19896 19933 19971
mp 18795 19972 18872
intro 19973
intro 19974
gen 19975
gen 19976
gen 19977
gen 19978
gen 19979
mp 378 19889 19980
intro 19981
+ 13386 343
+ 6197 345
= 19983 19984
imp 19985 86
all 19986
imp 19987 86
imp 19988 86
all 19989
imp 19990 86
+ 13534 217
+ 168 170
+ 19993 220
= 19992 19994
imp 19995 86
all 19996
imp 19997 86
imp 19998 86
all 19999
imp 20000 86
+ 13386 10326
= 20002 19984
imp 20003 86
all 20004
imp 20005 86
spec 19999 5 1273
spec 20004 1 1273
= 20002 1
+ 17 183
+ 99 18369
= 20011 1
+ 17 184
+ 99 18055
= 20014 1
+ 17390 173
+ 6197 343
= 1 20017
= 20017 1
+ 173 17390
+ 6197 18402
= 20021 1
+ 17 18441
+ 99 18481
+ 18402 100
= 20024 20025
spec 6356 17390 6357
spec 20026 99 20027
+ 17 18495
+ 168 18402
+ 99 20030
= 20031 100
refl 20029
law 20033
subst 20032 18495 18441 18496 20034
+ 6197 1
= 20036 19314
spec 19146 99 19147
spec 20037 17390 20038
subst 20022 20029 20023 20035 20039
subst 20022 20023 20016 20028 20040
= 20017 20036
refl 175
law 20043
subst 20042 174 17390 18412 20044
subst 20019 20020 20016 20041 20045
subst 20018 175 20016 20046 20044
= 20014 100
refl 20013
law 20049
subst 20048 184 18441 18501 20050
subst 20015 20023 20016 20028 20051
subst 20015 20016 175 20047 20052
= 20011 100
refl 20010
law 20055
subst 20054 183 184 1273 20056
subst 20012 20013 175 20053 20057
+ 17324 169
= 1 20011
+ 17 18515
+ 99 17538
+ 10545 100
= 20062 20063
spec 6356 17324 6357
spec 20064 168 20065
subst 20054 183 18515 18566 20056
subst 20012 20061 20059 20066 20067
subst 20060 20010 20059 20068 20056
+ 169 17324
+ 13386 10545
= 20071 1
+ 17 18559
+ 170 10545
+ 99 20074
= 20075 100
refl 20073
law 20077
subst 20076 18559 18515 18560 20078
spec 19759 17324 19760
subst 20072 20073 20061 20079 20080
subst 20072 20061 20059 20066 20081
= 20002 19758
refl 172
law 20084
subst 20083 171 17324 18562 20085
subst 20009 20070 20059 20082 20086
subst 20009 20059 20010 20069 20087
subst 20009 20010 175 20058 20088
mp 176 20008 20089
intro 20090
mp 20006 20007 20091
intro 20092
mp 20001 1273 20093
intro 20094
gen 20095
mp 187 1273 20096
intro 20097
dne 20098
mp 19991 1273 20099
intro 20100
gen 20101
mp 190 1273 20102
intro 20103
dne 20104
intro 20105
gen 20106
gen 20107
gen 20108
gen 20109
mp 342 19982 20110
intro 20111
= 344 16917
imp 20113 86
all 20114
imp 20115 86
imp 20116 86
all 20117
imp 20118 86
+ 168 220
= 218 20120
imp 20121 86
all 20122
imp 20123 86
imp 20124 86
all 20125
imp 20126 86
+ 170 217
= 20128 20120
imp 20129 86
all 20130
imp 20131 86
imp 20132 86
all 20133
+ 170 382
= 380 20135
imp 20136 86
all 20137
imp 20138 86
imp 20139 86
all 20140
imp 20141 86
+ 215 12267
= 17186 20143
imp 20144 86
all 20145
imp 20146 86
imp 20147 86
all 20148
imp 20149 86
* 267 197
+ 216 20151
= 20152 20135
imp 20153 86
all 20154
imp 20155 86
spec 20148 114 1273
* 216 114
+ 215 20158
* 216 25
+ 168 20160
= 20159 20161
spec 20154 25 1273
= 20152 1
+ 215 10325
+ 20165 217
+ 216 665
+ 20167 10351
= 20168 1
+ 170 9924
+ 20170 217
+ 215 10335
+ 20172 10351
= 20173 1
+ 20128 9924
+ 215 10351
+ 20176 10335
= 20177 1
+ 20120 9924
+ 391 10335
= 20180 1
+ 10546 168
+ 12209 20182
* 267 114
+ 170 20184
= 1 20185
= 20185 1
+ 12209 10546
+ 168 20188
* 5 267
+ 20190 10550
+ 170 20191
= 20192 1
+ 168 10546
+ 12209 20194
+ 170 10550
+ 20190 20196
+ 20190 1
= 20197 20198
spec 13509 10546 13510
refl 20195
law 20201
subst 20199 20194 20182 20200 20202
+ 170 20198
+ 20190 6635
= 20204 20205
spec 19023 12209 19024
spec 20206 10546 20207
subst 20193 20195 20183 20203 20208
= 20185 6635
= 20184 1
* 216 42
* 267 6337
= 20213 1
+ 220 9924
+ 379 10335
= 20216 1
+ 12209 9924
+ 20190 10335
= 20219 20198
refl 20218
law 20221
subst 20220 9924 10546 12203 20222
= 20216 12207
spec 12201 1 12202
refl 20215
law 20226
subst 20224 220 12209 20225 20227
subst 20217 20218 20188 20223 20228
spec 13484 1 13485
spec 13625 17 20230
subst 20214 20215 20188 20229 20231
= 20184 382
refl 20160
law 20234
subst 20233 25 42 6465 20235
subst 20211 20212 20188 20232 20236
refl 20161
law 20238
subst 20210 20160 20188 20237 20239
subst 20187 20189 20183 20209 20240
subst 20186 20161 20183 20241 20239
+ 12209 168
+ 20243 10546
+ 20190 170
+ 20245 10550
= 20246 1
+ 20245 1
= 20248 20205
+ 756 5
+ 20250 1
+ 756 8
= 20251 20252
all 20253
spec 23 12209 1273
spec 20254 168 20255
spec 20249 10546 20256
subst 20247 20195 20183 20203 20257
+ 20243 9924
+ 20245 10335
= 20260 20248
refl 20259
law 20262
subst 20261 9924 10546 12203 20263
= 20180 12207
= 391 1
+ 168 12209
spec 13509 12209 13510
= 391 6635
refl 20120
law 20270
subst 20269 220 12209 20225 20271
subst 20266 20267 20243 20268 20272
refl 20179
law 20274
subst 20265 20120 20243 20273 20275
subst 20181 20259 20244 20264 20276
subst 20181 20244 20183 20258 20277
subst 20181 20183 20161 20242 20278
= 20177 12207
refl 20175
law 20281
subst 20280 20128 20120 1273 20282
subst 20178 20179 20161 20279 20283
* 5 216
+ 10546 170
+ 20285 20286
= 1 20177
+ 20285 170
+ 20289 10546
+ 10547 215
+ 20291 10550
= 20292 1
+ 170 10546
+ 20285 20294
+ 215 10550
+ 10547 20296
+ 10547 1
= 20297 20298
spec 13653 10546 13654
refl 20295
law 20301
subst 20299 20294 20286 20300 20302
+ 20291 1
+ 10547 13651
= 20304 20305
+ 765 5
+ 20307 1
+ 765 8
= 20308 20309
all 20310
spec 23 20285 1273
spec 20311 170 20312
spec 20306 10546 20313
subst 20293 20295 20287 20303 20314
+ 20289 9924
+ 20291 10335
= 20317 20304
refl 20316
law 20319
subst 20318 9924 10546 12203 20320
= 20176 1
+ 170 20285
spec 13653 20285 13654
= 20176 13651
spec 12201 5 12202
refl 20128
law 20327
subst 20325 217 20285 20326 20328
subst 20322 20323 20289 20324 20329
subst 20280 20128 20289 20330 20282
subst 20178 20316 20290 20321 20331
subst 20178 20290 20287 20315 20332
subst 20288 20175 20287 20333 20282
+ 20286 20285
+ 10550 215
+ 20336 10547
= 20337 1
+ 10546 20289
+ 10550 20298
+ 10547 10659
= 20340 20341
spec 12430 20285 12431
spec 20342 170 20343
+ 10546 20323
+ 215 10547
+ 10550 20346
= 20347 10659
refl 20345
law 20349
subst 20348 20323 20289 20324 20350
+ 20336 1
+ 10550 13651
= 20352 20353
spec 11715 170 11716
spec 20354 20285 20355
subst 20338 20345 20339 20351 20356
subst 20338 20339 20287 20344 20357
+ 20286 217
+ 20336 10351
= 20360 20352
refl 20359
law 20362
subst 20361 217 20285 20326 20363
+ 1 10351
= 20173 20365
= 20172 1
= 20172 13651
refl 20170
law 20369
subst 20368 9924 10546 12203 20370
subst 20367 20294 20286 20300 20371
refl 20171
law 20373
subst 20366 20170 20286 20372 20374
subst 20174 20359 20335 20364 20375
subst 20174 20335 20287 20358 20376
subst 20174 20287 20175 20334 20377
subst 20174 20175 20161 20284 20378
= 20168 20365
refl 20166
law 20381
subst 20380 20165 20170 1273 20382
subst 20169 20171 20161 20379 20383
+ 10549 215
+ 20285 20385
= 1 20168
+ 20385 20285
+ 10553 216
+ 20389 10547
= 20390 1
+ 20285 215
+ 10549 20392
+ 10553 20298
+ 10547 10819
= 20394 20395
spec 10826 20285 10827
spec 20396 215 20397
+ 215 20285
+ 10549 20399
+ 216 10547
+ 10553 20401
= 20402 10819
spec 19532 20285 19533
refl 20400
law 20405
subst 20403 20399 20392 20404 20406
+ 20389 1
+ 10553 5968
= 20408 20409
spec 11649 215 11650
spec 20410 20285 20411
subst 20391 20400 20393 20407 20412
subst 20391 20393 20386 20398 20413
+ 20385 217
+ 20389 10351
= 20416 20408
refl 20415
law 20418
subst 20417 217 20285 20326 20419
= 20167 1
+ 215 10549
spec 19532 10549 19533
= 20167 5968
refl 20165
law 20425
subst 20424 10325 10549 13154 20426
subst 20421 20422 20385 20423 20427
subst 20380 20165 20385 20428 20382
subst 20169 20415 20388 20420 20429
subst 20169 20388 20386 20414 20430
subst 20387 20166 20386 20431 20382
+ 20285 10549
+ 215 20433
+ 216 16033
= 20435 1
+ 20285 20422
+ 216 10553
+ 10547 20438
= 20439 20298
refl 20437
law 20441
subst 20440 20422 20385 20423 20442
+ 216 20298
+ 10547 5968
= 20444 20445
spec 19053 20285 19054
spec 20446 10549 20447
subst 20436 20437 20386 20443 20448
= 20152 5968
= 20151 1
* 216 6337
= 16058 1
+ 217 10325
= 16068 1
+ 20285 10325
= 16071 20298
refl 20456
law 20458
subst 20457 10325 10549 13154 20459
+ 1 665
= 16068 20461
refl 20454
law 20463
subst 20462 217 20285 20326 20464
subst 20455 20456 20433 20460 20465
* 267 25
+ 10351 382
= 20467 20468
spec 13484 5 13485
spec 20469 99 20470
subst 20453 20454 20433 20466 20471
= 20151 382
refl 20158
law 20474
subst 20473 114 6337 6724 20475
subst 20451 20452 20433 20472 20476
refl 20159
law 20478
subst 20450 20158 20433 20477 20479
subst 20164 20434 20386 20449 20480
subst 20164 20386 20166 20432 20481
subst 20164 20166 20161 20384 20482
mp 20162 20163 20483
intro 20484
mp 20156 20157 20485
intro 20486
mp 20150 1273 20487
intro 20488
gen 20489
mp 20131 1273 20490
intro 20491
dne 20492
mp 20142 1273 20493
intro 20494
gen 20495
mp 20134 1273 20496
intro 20497
dne 20498
mp 20127 1273 20499
intro 20500
gen 20501
mp 187 1273 20502
intro 20503
dne 20504
mp 20119 1273 20505
intro 20506
gen 20507
mp 190 1273 20508
intro 20509
dne 20510
intro 20511
intro 20512
gen 20513
gen 20514
gen 20515
gen 20516
mp 337 20112 20517
intro 20518
+ 1365 114
+ 400 197
= 20520 20521
+ 282 197
+ 1365 295
= 20523 20524
imp 2265 441
imp 20525 20526
+ 276 5
+ 282 293
= 20528 20529
+ 421 17
+ 20531 284
= 2288 20532
imp 20533 86
all 20534
imp 20535 86
imp 20536 86
all 20537
imp 20538 86
= 1871 5873
imp 20540 86
all 20541
imp 20542 86
imp 20543 86
all 20544
imp 20545 86
imp 20539 20546
imp 20530 20547
all 20548
+ 421 5
= 20550 2257
+ 1354 17
+ 20552 284
= 1353 20553
imp 20554 86
all 20555
imp 20556 86
imp 20557 86
all 20558
imp 20559 86
imp 20560 5914
imp 20551 20561
all 20562
all 20563
+ 1354 5
= 20565 199
= 2225 5930
imp 20567 86
all 20568
imp 20569 86
imp 20570 86
all 20571
imp 20572 86
imp 20573 5914
imp 20566 20574
all 20575
all 20576
all 20577
spec 5955 1365 5956
spec 20578 400 20579
spec 20564 197 20580
spec 20549 114 20581
spec 20527 1 20582
= 2099 17100
= 5968 381
+ 282 251
= 20586 20524
imp 20585 20587
imp 20584 20588
+ 275 170
+ 281 215
= 20590 20591
= 5979 19204
+ 276 6635
+ 282 270
= 20594 20595
imp 20593 20596
imp 20592 20597
all 20598
+ 420 215
+ 275 216
= 20600 20601
= 5992 18
+ 421 13651
+ 275 17
+ 20605 19204
= 20604 20606
imp 20603 20607
imp 20602 20608
all 20609
all 20610
+ 698 216
= 20612 9440
+ 9030 5968
+ 420 17
+ 20615 13638
= 20614 20616
imp 249 20617
imp 20613 20618
all 20619
all 20620
all 20621
+ 698 281
= 2299 20623
+ 1100 99
+ 20625 251
+ 698 17
+ 20627 5981
= 20626 20628
imp 249 20629
imp 20624 20630
all 20631
all 20632
all 20633
all 20634
= 2338 2323
+ 3843 251
+ 1100 17
+ 20638 254
= 20637 20639
imp 249 20640
imp 20636 20641
all 20642
all 20643
all 20644
all 20645
all 20646
= 2376 247
+ 3919 251
= 20649 255
imp 249 20650
imp 20648 20651
all 20652
all 20653
all 20654
all 20655
all 20656
all 20657
spec 265 267 1273
spec 20658 216 20659
spec 20647 168 20660
spec 20635 99 20661
spec 20622 215 20662
spec 20611 170 20663
spec 20599 17 20664
spec 20589 5 20665
mp 269 20666 1273
mp 271 20667 1273
mp 20522 20583 20668
mp 292 20669 1273
intro 20670
mp 271 1273 1273
intro 20672
intro 20673
mp 273 1273 20674
intro 20675
dne 20676
mp 271 20671 20677
intro 20678
mp 269 1273 1273
intro 20680
intro 20681
mp 273 1273 20682
intro 20683
dne 20684
mp 269 20679 20685
intro 20686
mp 274 20687 1273
intro 20688
intro 20689
gen 20690
gen 20691
gen 20692
gen 20693
gen 20694
gen 20695
gen 20696
gen 20697
gen 20698
mp 315 20519 20699
intro 20700
+ 447 254
= 20702 1
+ 246 100
+ 17100 213
= 20705 1
+ 247 100
+ 216 215
+ 20708 213
= 20709 1
+ 247 18
+ 20708 199
= 20712 1
+ 170 215
+ 17 20714
+ 5 20715
+ 250 253
= 1 20717
= 20717 1
+ 5 170
+ 19498 20720
+ 19156 19498
= 20722 1
+ 5 20714
+ 17 20724
spec 19732 20714 19733
+ 215 20720
+ 17 20727
+ 216 19498
+ 99 20729
= 20730 100
= 20729 1
+ 5 247
+ 17 20708
= 20734 25
spec 19532 170 19533
refl 20733
law 20737
subst 20735 247 20714 20736 20738
+ 216 25
+ 17 5968
= 20740 20741
spec 19053 5 19054
spec 20742 170 20743
subst 20732 20733 20724 20739 20744
refl 20728
law 20746
subst 20731 20727 20724 20745 20747
+ 19156 1
= 20749 19259
spec 19146 215 19147
spec 20750 20720 20751
subst 20723 20728 20725 20748 20752
subst 20723 20725 20716 20726 20753
+ 19498 254
+ 19156 253
= 20756 20749
spec 13653 5 13654
refl 20755
law 20759
subst 20757 254 20720 20758 20760
+ 1 253
= 20717 20762
refl 255
law 20764
subst 20763 253 19498 19534 20765
subst 20719 20755 20721 20761 20766
subst 20719 20721 20716 20754 20767
subst 20718 255 20716 20768 20765
+ 20714 6606
+ 215 216
+ 20771 173
= 20772 1
+ 5 19498
+ 170 20774
+ 17 19156
+ 215 20776
= 20777 1
+ 170 19498
+ 5 20779
+ 215 19156
+ 17 20781
= 20782 25
spec 19347 215 19348
refl 20780
law 20785
subst 20783 20779 20715 20784 20786
+ 215 25
+ 17 13651
= 20788 20789
spec 19170 5 19171
spec 20790 19498 20791
subst 20778 20780 20716 20787 20792
+ 215 6606
+ 170 20794
+ 216 173
+ 215 20796
= 20797 13651
= 20796 1
+ 5 253
+ 17 250
= 20801 25
refl 20800
law 20803
subst 20802 253 19498 19534 20804
spec 20742 17 20743
subst 20799 20800 20774 20805 20806
refl 20795
law 20808
subst 20798 20794 20774 20807 20809
+ 20771 1
= 20811 19048
spec 19207 215 19208
spec 20812 6606 20813
subst 20773 20795 20775 20810 20814
subst 20773 20775 20716 20793 20815
+ 20714 18
+ 20771 199
= 20818 20811
refl 20817
law 20820
subst 20819 18 6606 6666 20821
+ 1 199
= 20712 20823
refl 20711
law 20825
subst 20824 247 20714 20736 20826
subst 20713 20817 20770 20822 20827
subst 20713 20770 20716 20816 20828
subst 20713 20716 255 20769 20829
+ 20708 1
= 20831 20712
= 1 213
refl 100
law 20834
subst 20833 100 18 1273 20835
subst 20832 18 100 20836 20826
subst 20710 20711 255 20830 20837
= 19746 20709
= 1 17100
refl 246
law 20841
subst 20840 246 247 1273 20842
refl 20707
law 20844
subst 20839 247 246 20843 20845
subst 20706 20707 255 20838 20846
+ 168 216
+ 99 20848
+ 1 20849
= 1 20705
+ 20848 6334
+ 170 267
+ 20853 6338
= 20854 1
+ 1 19156
+ 168 20856
+ 5 19159
+ 170 20858
= 20859 1
+ 168 19156
+ 1 20861
+ 170 19159
+ 5 20863
= 20864 8
spec 19019 216 19025
refl 20862
law 20867
subst 20865 20861 20849 20866 20868
spec 6637 19156 19752
subst 20860 20862 20850 20869 20870
+ 216 6334
+ 168 20872
+ 267 6338
+ 170 20874
= 20875 6635
= 20874 1
+ 5 447
= 20878 8
refl 19538
law 20880
subst 20879 250 19156 19219 20881
spec 19383 1 19384
spec 19052 99 20883
subst 20877 19538 20856 20882 20884
refl 20873
law 20886
subst 20876 20872 20856 20885 20887
+ 20853 1
= 20889 19391
spec 19133 216 19134
spec 20890 6334 20891
subst 20855 20873 20857 20888 20892
subst 20855 20857 20850 20871 20893
+ 20848 100
+ 20853 213
= 20896 20889
refl 20895
law 20898
subst 20897 100 6334 6387 20899
= 20705 19746
spec 19217 168 19218
refl 20704
law 20903
subst 20901 246 20848 20902 20904
subst 20706 20895 20852 20900 20905
subst 20706 20852 20850 20894 20906
subst 20851 20704 20850 20907 20904
+ 19156 6384
+ 19159 20720
= 20910 1
+ 1 20848
+ 99 20912
spec 6638 1 6639
spec 6355 20848 20914
+ 216 6384
+ 99 20916
+ 267 20720
+ 168 20918
= 20919 251
= 20918 1
+ 1 246
+ 5 17100
= 20923 8
refl 20922
law 20925
subst 20924 246 20848 20902 20926
spec 19052 168 20883
subst 20921 20922 20912 20927 20928
refl 20917
law 20930
subst 20920 20916 20912 20929 20931
+ 19159 1
= 20933 19568
spec 19488 216 19489
spec 20934 6384 20935
subst 20911 20917 20913 20932 20936
subst 20911 20913 20850 20915 20937
+ 19156 251
+ 19159 254
= 20940 20933
spec 13509 1 13510
refl 20939
law 20943
subst 20941 251 6384 20942 20944
+ 1 254
= 20702 20946
refl 252
law 20948
subst 20947 250 19156 19219 20949
subst 20703 20939 20909 20945 20950
subst 20703 20909 20850 20938 20951
subst 20703 20850 20704 20908 20952
subst 20703 20704 255 20847 20953
intro 20954
intro 20955
gen 20956
gen 20957
gen 20958
gen 20959
gen 20960
gen 20961
gen 20962
gen 20963
mp 266 20701 20964
intro 20965
+ 170 199
+ 20967 220
= 18804 20968
imp 20969 86
all 20970
imp 20971 86
imp 20972 86
all 20973
imp 20974 86
+ 6625 382
= 18845 20976
imp 20977 86
all 20978
imp 20979 86
imp 20980 86
all 20981
imp 20982 86
+ 470 382
= 391 20984
imp 20985 86
all 20986
imp 20987 86
imp 20988 86
all 20989
imp 20990 86
imp 20983 20991
+ 19498 13481
= 20993 18857
imp 20994 86
all 20995
imp 20996 86
imp 20997 86
all 20998
imp 20999 86
= 17195 18187
imp 21001 86
all 21002
imp 21003 86
imp 21004 86
all 21005
imp 21006 86
imp 21000 21007
all 21008
+ 169 13590
+ 173 12276
= 21010 21011
imp 21012 86
all 21013
imp 21014 86
imp 21015 86
all 21016
imp 21017 86
+ 168 13590
= 21019 16990
imp 21020 86
all 21021
imp 21022 86
imp 21023 86
all 21024
imp 21025 86
imp 21018 21026
all 21027
all 21028
spec 195 170 1273
spec 21029 17 21030
spec 21009 8 21031
spec 20992 99 21032
+ 247 379
= 21034 18168
imp 21035 86
all 21036
imp 21037 86
imp 21038 86
all 21039
imp 21040 86
+ 100 5
+ 213 17
= 21043 1
+ 1 6337
+ 168 18
= 1 21046
= 21046 1
+ 99 13
+ 168 6606
= 21050 1
+ 5 197
= 21052 8
refl 19815
law 21054
subst 21053 114 6337 6724 21055
spec 6355 5 20914
subst 21051 19815 21045 21056 21057
= 21046 251
refl 6225
law 21060
subst 21059 8 13 19767 21061
subst 21048 21049 21045 21058 21062
subst 21047 6225 21045 21063 21061
+ 6334 5
+ 6338 17
= 21066 1
spec 6392 5 6393
subst 21067 19815 21045 21056 21068
= 21043 42
refl 21042
law 21071
subst 21070 100 6334 6387 21072
subst 21044 21065 21045 21069 21073
subst 21044 21045 6225 21064 21074
+ 17 379
+ 381 168
+ 21077 382
= 21076 21078
imp 21079 86
all 21080
imp 21081 86
imp 21082 86
all 21083
imp 21084 86
+ 2034 382
= 19944 21086
imp 21087 86
all 21088
imp 21089 86
imp 21090 86
all 21091
imp 21092 86
imp 390 21093
= 17186 18187
imp 21095 86
all 21096
imp 21097 86
imp 21098 86
all 21099
imp 21100 86
+ 267 17
+ 21102 13481
= 21103 19956
imp 21104 86
all 21105
imp 21106 86
imp 21107 86
all 21108
imp 21109 86
imp 21101 21110
all 21111
+ 197 13590
+ 199 12276
= 21113 21114
imp 21115 86
all 21116
imp 21117 86
imp 21118 86
all 21119
imp 21120 86
imp 21026 21121
all 21122
all 21123
spec 211 170 1273
spec 21124 168 21125
spec 21112 100 21126
spec 21094 5 21127
mp 228 21128 1273
subst 21085 213 199 1273 21129
subst 21041 21042 6225 21075 21130
mp 20975 21033 21131
intro 21132
intro 21133
gen 21134
gen 21135
gen 21136
gen 21137
gen 21138
gen 21139
mp 245 20966 21140
intro 21141
+ 295 10326
= 21143 471
imp 21144 86
all 21145
imp 21146 86
spec 19902 5 1273
spec 21145 1 1273
= 21143 1
+ 183 17
+ 18369 99
= 21152 1
+ 184 17
+ 18055 99
= 21155 1
= 1 18788
= 18788 1
+ 1 343
= 18788 21159
refl 200
law 21161
subst 21160 199 173 6627 21162
subst 21158 175 20020 20045 21163
subst 21158 20020 20016 20041 21164
subst 21157 200 20016 21165 21162
+ 18441 17
+ 18443 99
= 21168 1
+ 17390 199
+ 18402 470
= 21171 18481
refl 21170
law 21173
subst 21172 199 173 6627 21174
+ 18443 1
+ 18402 251
= 21176 21177
+ 18696 1
+ 10546 8
= 21179 21180
all 21181
spec 23 17390 1273
spec 21182 99 21183
spec 21178 17 21184
subst 21169 21170 20016 21175 21185
= 21155 6334
refl 21154
law 21188
subst 21187 184 18441 18501 21189
subst 21156 21167 20016 21186 21190
subst 21156 20016 200 21166 21191
= 21152 6334
refl 21151
law 21194
subst 21193 183 184 1273 21195
subst 21153 21154 200 21192 21196
= 1 21152
+ 18515 17
+ 18517 99
= 21200 1
+ 17324 197
+ 10545 295
= 21203 17538
refl 21202
law 21205
subst 21204 197 169 13511 21206
+ 18517 1
+ 10545 6635
= 21208 21209
+ 18743 1
+ 10549 8
= 21211 21212
all 21213
spec 23 17324 1273
spec 21214 168 21215
spec 21210 17 21216
subst 21201 21202 20059 21207 21217
subst 21193 183 18515 18566 21195
subst 21153 21199 20059 21218 21219
subst 21198 21151 20059 21220 21195
+ 1 10326
= 21143 21222
refl 198
law 21224
subst 21223 197 169 13511 21225
subst 21150 172 20070 20086 21226
subst 21150 20070 20059 20082 21227
subst 21150 20059 21151 21221 21228
subst 21150 21151 200 21197 21229
mp 201 21149 21230
intro 21231
mp 21147 21148 21232
intro 21233
mp 19904 1273 21234
intro 21235
gen 21236
mp 187 1273 21237
intro 21238
dne 21239
mp 19896 1273 21240
intro 21241
gen 21242
mp 190 1273 21243
intro 21244
dne 21245
intro 21246
gen 21247
gen 21248
gen 21249
gen 21250
mp 212 21142 21251
intro 21252
= 18369 346
imp 21254 86
all 21255
imp 21256 86
spec 18223 5 1273
spec 21255 1 1273
= 20010 20013
+ 1 18369
+ 1 18055
= 21261 21262
= 18369 18055
imp 21263 21264
+ 1 20165
= 21266 13
= 20165 5
imp 21267 21268
all 21269
spec 46 183 1273
spec 21270 184 21271
spec 21265 17 21272
= 1 20014
subst 21274 20013 20016 20052 20050
subst 20019 20016 20013 21275 20046
subst 20009 175 20013 21276 1273
= 1 20002
subst 21278 172 20059 20087 20085
subst 20012 20059 172 21279 20068
subst 20012 172 20013 21277 21280
mp 21260 21273 21281
mp 185 21259 21282
intro 21283
mp 21257 21258 21284
intro 21285
mp 18225 1273 21286
intro 21287
gen 21288
mp 178 1273 21289
intro 21290
dne 21291
mp 353 1273 21292
intro 21293
gen 21294
mp 181 1273 21295
intro 21296
dne 21297
intro 21298
gen 21299
gen 21300
gen 21301
gen 21302
mp 196 21253 21303
intro 21304
= 125 17
imp 21306 86
all 21307
imp 21308 86
spec 137 5 1273
= 8297 17
imp 21311 86
all 21312
imp 21313 86
imp 95 8301
imp 21314 21315
spec 8373 1 8374
spec 21316 5 21317
= 17 1
imp 21319 86
imp 21320 8301
imp 108 21321
spec 158 5 1273
spec 21322 1 21323
mp 95 21324 1273
mp 143 21325 1273
mp 142 21318 21326
mp 163 21327 1273
mp 21309 21310 21328
intro 21329
dne 21330
intro 21331
intro 21332
gen 21333
gen 21334
mp 167 21305 21335
intro 21336
mp 148 8779 1273
= 8362 99
imp 21339 86
all 21340
imp 21341 86
spec 21340 1 1273
+ 8361 5
= 21344 1
= 1 99
= 1 197
refl 114
law 21348
subst 21347 114 17 1273 21349
refl 17
law 21351
subst 21346 17 114 21350 21352
= 21344 251
+ 51 6334
+ 99 149
+ 168 6
= 1 21357
= 21357 1
+ 99 814
+ 168 3248
= 21361 1
+ 51 100
+ 51 213
= 21364 814
refl 21363
law 21366
subst 21365 100 6334 6387 21367
+ 168 814
+ 51 251
= 21369 21370
spec 6638 51 6639
spec 21371 1 21372
subst 21362 21363 21355 21368 21373
= 21357 251
refl 21356
law 21376
subst 21375 149 814 8401 21377
subst 21359 21360 21355 21374 21378
subst 21358 21356 21355 21379 21377
+ 51 99
+ 21381 1
+ 51 168
+ 21383 5
= 21384 1
+ 21383 1
= 21386 21370
spec 3252 99 3253
spec 21387 1 21388
subst 21385 21363 21355 21368 21389
= 21344 13
= 8361 1
spec 6385 51 6386
= 1 8308
= 8308 1
s 613
+ 168 0
s 21397
= 21398 149
refl 21396
law 21400
subst 21399 613 99 6427 21401
addS 99 0
law 21403
subst 21395 21396 826 21402 21404
refl 7134
law 21406
subst 21394 7134 826 21405 21407
subst 21392 7134 21381 21393 21408
refl 8297
law 21410
subst 21391 826 21381 21409 21411
subst 21345 21382 21355 21390 21412
subst 21345 21355 21356 21380 21413
subst 21354 149 5 8442 21414
subst 21345 114 17 21353 21415
mp 21311 21343 21416
intro 21417
mp 21342 1273 21418
intro 21419
gen 21420
mp 152 21338 21421
intro 21422
dne 21423
mp 21314 1273 21424
intro 21425
= 99 100
= 1 613
refl 604
law 21429
subst 21428 604 17 8024 21430
subst 21427 0 1 8142 21431
subst 7894 25 5 1273 21432
mp 37 1273 21433
intro 21434
dne 21435
mp 21314 1273 21436
intro 21437
mp 148 21426 21438
intro 21439
dne 21440
mp 21314 1273 21441
intro 21442
gen 21443
mp 94 1273 21444
intro 21445
dne 21446
intro 21447
intro 21448
gen 21449
gen 21450
mp 159 21337 21451
intro 21452
= 149 0
imp 21454 86
= 6 149
imp 21456 86
all 21457
imp 21458 86
imp 21455 21459
imp 154 21460
all 21461
= 0 0
imp 21463 86
= 0 149
imp 21465 86
all 21466
imp 21467 86
imp 21464 21468
ind 154
mp 21463 1273 4708
intro 21471
dne 21472
intro 21473
mp 21469 21470 21474
= 149 149
spec 21457 1 1273
refl 149
law 21478
mp 21476 21477 21479
intro 21480
intro 21481
intro 21482
gen 21483
mp 21462 21475 21484
mp 155 21453 21485
intro 21486
mp 142 21318 1273
spec 97 1 1273
spec 96 5 21489
subst 8439 5 1 1273 8441
mp 8012 21490 21491
mp 163 21488 21492
mp 21309 21310 21493
intro 21494
intro 21495
gen 21496
gen 21497
mp 146 21487 21498
intro 21499
nz 1
law 21501
+ 5 149
= 21503 6680
+ 1 6
= 21505 6961
= 6 0
imp 21506 21507
+ 1 124
= 21509 13
= 124 5
imp 21510 21511
all 21512
spec 46 149 1273
spec 21513 0 21514
spec 21508 5 21515
+ 17 6
= 21517 1
+ 124 5
= 21519 1
subst 21520 5 6680 16905 1273
+ 51 13
= 1 21519
+ 4858 5
= 21524 1
+ 51 18
= 21526 814
refl 3250
law 21528
subst 21527 8 13 19767 21529
+ 4858 1
= 21531 7936
spec 3252 5 3253
spec 21532 1 21533
subst 21525 3250 21522 21530 21534
= 21519 13
refl 7
law 21537
subst 21536 6 3248 8344 21538
subst 21520 3249 21522 21535 21539
subst 21523 7 21522 21540 21538
+ 5 814
+ 17 3248
= 21543 1
spec 7937 1 7938
subst 21544 3250 21522 21530 21545
= 21517 25
refl 21503
law 21548
subst 21547 149 814 8401 21549
subst 21518 21542 21522 21546 21550
subst 21518 21522 7 21541 21551
subst 21518 7 6680 21521 21552
mp 21504 21516 21553
mp 21454 21502 21554
mp 86 1273 21555
intro 21556
gen 21557
mp 135 1273 21558
intro 21559
dne 21560
intro 21561
gen 21562
mp 138 21500 21563
intro 21564
spec 8356 1 1273
+ 826 5
= 21567 149
= 1 114
refl 25
law 21570
subst 21569 25 5 1273 21571
subst 8439 5 25 21572 8441
= 21567 1
+ 51 42
s 25
s 114
= 1 21577
= 21577 1
+ 42 51
+ 6337 51
= 21581 1
+ 1 4858
= 21542 3250
spec 34 1 1273
spec 33 51 21585
spec 21584 17 21586
+ 1 917
+ 5 7134
= 21589 8
spec 6463 51 6464
refl 21588
law 21592
subst 21590 917 4858 21591 21593
spec 6369 51 6371
subst 21582 21588 21583 21594 21595
subst 21582 21583 21575 21587 21596
s 42
= 1 21581
+ 42 0
s 21600
+ 6337 0
s 21602
= 21603 149
add0 42
law 21605
refl 21601
law 21607
subst 21604 21600 42 21606 21608
addS 42 0
law 21610
subst 21582 21601 21598 21609 21611
refl 21580
law 21613
subst 21599 21580 21598 21612 21614
= 21577 149
refl 21576
law 21617
subst 21616 25 42 6465 21618
subst 21579 21598 21580 21615 21619
subst 21579 21580 21575 21597 21620
subst 21578 21576 21575 21621 21618
+ 21381 5
= 21623 1
+ 51 114
= 21625 814
refl 7936
law 21627
subst 21626 25 42 6465 21628
= 21382 21363
spec 3252 17 3253
spec 21630 1 21631
subst 21624 7936 21575 21629 21632
= 21567 13
= 826 1
= 1 7134
= 7134 1
= 21396 149
refl 8333
law 21639
subst 21638 604 17 8024 21640
addS 17 0
law 21642
subst 21637 8333 124 21641 21643
refl 917
law 21645
subst 21636 917 124 21644 21646
subst 21635 917 4858 21591 21647
refl 125
law 21649
subst 21634 124 4858 21648 21650
subst 21574 21531 21575 21633 21651
subst 21574 21575 21576 21622 21652
subst 21568 25 5 21573 21653
mp 126 21566 21654
intro 21655
mp 8358 1273 21656
intro 21657
gen 21658
mp 94 1273 21659
intro 21660
dne 21661
intro 21662
gen 21663
gen 21664
mp 132 21565 21665
intro 21666
= 251 99
imp 21668 86
all 21669
imp 21670 86
spec 21669 1 1273
= 21042 18
= 8270 100
= 213 99
imp 21674 21675
+ 219 1
= 21677 8
= 219 5
imp 21678 21679
all 21680
spec 40 100 1273
spec 21681 17 21682
spec 21676 5 21683
+ 197 5
= 1 21685
= 21685 1
+ 169 5
= 21688 1
+ 5 6334
spec 32 99 6230
+ 17 213
= 21692 25
refl 6226
law 21694
subst 21693 100 6334 6387 21695
spec 6652 1 6653
subst 21689 6226 21690 21696 21697
subst 21689 21690 21045 21691 21698
= 21685 13
refl 115
law 21701
subst 21700 114 6337 6724 21702
subst 21687 6368 21045 21699 21703
subst 21686 115 21045 21704 21702
subst 21044 21045 115 21705 21074
subst 21044 115 18 1273 21706
mp 21673 21684 21707
mp 101 21672 21708
intro 21709
mp 21671 1273 21710
intro 21711
gen 21712
mp 118 1273 21713
intro 21714
dne 21715
intro 21716
gen 21717
gen 21718
gen 21719
mp 123 21667 21720
intro 21721
= 6635 99
imp 21723 86
all 21724
imp 21725 86
= 6353 17
spec 21724 8 1273
+ 170 18
= 21729 1
subst 20833 100 17 1273 20835
subst 21346 17 100 21731 21352
= 21729 13
= 1 168
= 1 219
refl 213
law 21736
subst 21735 213 99 1273 21737
refl 99
law 21739
subst 21734 99 213 21738 21740
+ 219 5
= 1 21742
= 21742 1
+ 5629 5
= 21745 1
+ 5 6384
spec 32 168 6230
+ 17 254
= 21749 25
refl 6354
law 21751
subst 21750 251 6384 20942 21752
spec 19804 1 19805
subst 21746 6354 21747 21753 21754
subst 21746 21747 19721 21748 21755
= 21742 13
refl 8270
law 21758
subst 21757 213 6338 17515 21759
subst 21744 6391 19721 21756 21760
subst 21743 8270 19721 21761 21759
= 21729 6635
refl 6353
law 21764
subst 21763 8 13 19767 21765
subst 21730 19740 19721 19754 21766
subst 21730 19721 8270 21762 21767
subst 21733 213 99 21741 21768
subst 21730 100 17 21732 21769
mp 21727 21728 21770
intro 21771
mp 21726 1273 21772
intro 21773
gen 21774
mp 103 1273 21775
intro 21776
dne 21777
mp 8278 1273 21778
intro 21779
gen 21780
mp 103 1273 21781
intro 21782
dne 21783
intro 21784
intro 21785
gen 21786
gen 21787
gen 21788
mp 113 21722 21789
intro 21790
= 6680 1
spec 93 0 1273
= 604 1
subst 21794 5 1 1273 6682
mp 21792 21793 21795
intro 21796
intro 21797
gen 21798
gen 21799
mp 98 21791 21800
intro 21801
spec 87 1 1273
mp 3 21803 6400
intro 21804
gen 21805
mp 90 21802 21806
intro 21807
* 66 149
* 5 149
* 17 21810
= 21809 21811
imp 81 21812
all 21813
* 56 0
* 5 3659
= 21815 21816
ind 81
* 66 0
= 21819 1
= 18094 67
= 1 18102
mul0 1
law 21823
refl 3659
law 21825
subst 21822 3659 0 21824 21826
refl 18102
law 21828
subst 21821 0 3659 21827 21829
= 1 18094
mul0 5
law 21832
subst 21831 18102 0 21833 21829
subst 8218 18102 21816 21830 21834
mul0 56
law 21836
subst 21820 0 21816 21835 21837
mp 21817 21818 21838
* 495 6
= 21840 1
+ 79 66
* 495 5
+ 21843 495
= 21844 1
+ 80 66
* 99 66
+ 21847 495
= 21848 1
+ 56 5
* 17 21850
+ 66 17
* 99 21852
= 21853 544
* 17 6
= 1 21855
mulS 5 1
law 21857
refl 21810
law 21859
subst 21856 21810 21850 21858 21860
refl 21851
law 21862
subst 21854 21850 21810 21861 21863
= 1 21853
* 99 849
+ 21847 544
= 21866 21867
spec 18488 56 18489
spec 21868 5 21869
subst 21865 21851 21846 21870 21863
subst 21849 21851 21811 21864 21871
= 21844 16825
refl 21842
law 21874
subst 21873 79 80 1273 21875
subst 21845 21846 21811 21872 21876
mulS 66 1
law 21878
subst 21841 21842 21811 21877 21879
intro 21880
gen 21881
mp 21814 21839 21882
gen 21883
gen 21884
mp 84 21808 21885
intro 21886
* 199 5
= 21888 1
* 1 18
* 5 199
= 21891 1
+ 6560 61
+ 16814 16808
= 21894 1
+ 67 61
+ 542 16808
= 21897 8418
spec 63 1 1273
spec 62 5 21899
refl 21896
law 21901
subst 21898 61 56 21900 21902
+ 1 16808
= 21894 21904
spec 62 17 21899
refl 21893
law 21907
subst 21905 6560 67 21906 21908
subst 21895 21896 74 21903 21909
* 5 100
+ 16814 56
= 21911 21912
spec 71 1 1273
spec 70 17 21914
spec 21913 5 21915
subst 21892 21893 74 21910 21916
* 199 1
* 1 199
= 21918 21919
spec 63 18 1273
spec 21920 1 21921
subst 21889 21890 74 21917 21922
gen 21923
gen 21924
gen 21925
mp 78 21887 21926
intro 21927
* 17 21503
* 17 149
+ 66 21930
= 21929 21931
imp 69 21932
all 21933
* 5 6961
+ 56 18102
= 21935 21936
ind 69
* 17 6680
= 21939 1
= 16747 849
subst 21941 0 18102 21834 16758
add0 56
law 21943
subst 16748 16298 56 21944 16758
subst 16746 16298 21936 21942 21945
= 21939 67
refl 21935
law 21948
subst 21947 6961 1 8393 21949
subst 21940 56 21936 21946 21950
mp 21937 21938 21951
* 99 21517
= 21953 1
* 17 9
s 18
* 99 21956
= 21957 1
+ 65 17
* 99 18
+ 21960 99
= 21961 1
+ 68 17
+ 495 542
+ 21964 99
= 21965 1
+ 67 17
+ 66 21967
+ 542 99
+ 495 21969
+ 495 1
= 21970 21971
* 99 6
= 1 21973
mulS 17 1
law 21975
refl 21930
law 21977
subst 21974 21930 21967 21976 21978
refl 21968
law 21980
subst 21972 21967 21930 21979 21981
+ 21964 1
+ 495 8418
= 21983 21984
+ 626 5
+ 21986 1
+ 626 8
= 21987 21988
all 21989
spec 23 66 1273
spec 21990 67 21991
spec 21985 17 21992
subst 21966 21968 21931 21982 21993
= 21961 6334
refl 21959
law 21996
subst 21995 65 68 1273 21997
subst 21962 21963 21931 21994 21998
mulS 17 8
law 22000
subst 21958 21959 21931 21999 22001
= 21953 544
addS 5 1
law 22004
refl 21929
law 22006
subst 22003 21503 9 22005 22007
subst 21954 21955 21931 22002 22008
intro 22009
gen 22010
mp 21934 21952 22011
gen 22012
gen 22013
mp 72 21928 22014
intro 22015
* 149 5
= 21810 22017
imp 62 22018
all 22019
= 3659 48
ind 62
= 18102 1
= 1 942
refl 48
law 22025
subst 22024 48 0 6512 22026
subst 22023 0 48 22027 21824
mp 22021 22022 22028
= 21855 1
= 21852 1
+ 61 5
* 6 17
= 1 22033
spec 59 1 1273
spec 58 5 22035
refl 22017
law 22037
subst 22034 22017 22032 22036 22038
= 21852 42
refl 21850
law 22041
subst 22040 56 61 1273 22042
subst 22031 22032 22017 22039 22043
subst 22030 21850 22017 22044 21858
intro 22045
gen 22046
mp 22020 22029 22047
gen 22048
mp 64 22016 22049
intro 22050
* 6 149
+ 21810 149
= 22052 22053
imp 58 22054
all 22055
+ 3659 0
= 8584 22057
ind 58
= 8588 1
+ 18102 0
= 1 22061
add0 3659
law 22063
refl 22057
law 22065
subst 22062 22057 3659 22064 22066
subst 8218 3659 22057 22067 21827
subst 22060 0 22057 22068 8592
mp 22058 22059 22069
* 124 6
= 22071 1
* 124 5
+ 22073 124
= 22074 1
+ 57 6
+ 66 5
+ 22077 124
= 22078 1
+ 57 5
s 22080
+ 22077 17
s 22082
= 22083 1
+ 21850 1
s 22085
+ 21852 5
s 22087
= 22088 1
+ 21850 149
+ 21852 6
= 22091 21505
refl 22090
law 22093
subst 22092 21850 21810 21861 22094
= 1 22091
addS 21850 1
law 22097
subst 22096 22090 22086 22098 22094
subst 22089 22090 22053 22095 22099
= 22083 149
+ 22077 1
+ 849 5
= 22102 22103
+ 495 5
+ 22105 1
+ 21971 5
= 22106 22107
all 22108
spec 29 56 1273
spec 22109 1 22110
spec 22104 5 22111
refl 22081
law 22113
subst 22101 22080 22085 22112 22114
subst 22084 22086 22053 22100 22115
addS 57 5
law 22117
subst 22079 22081 22053 22116 22118
= 22074 21509
subst 22120 55 57 1273 8726
subst 22075 22076 22053 22119 22121
mulS 6 1
law 22123
subst 22072 8724 22053 22122 22124
intro 22125
gen 22126
mp 22056 22070 22127
gen 22128
mp 60 22051 22129
intro 22130
* 51 149
= 22132 149
imp 53 22133
all 22134
* 51 0
= 22136 0
ind 53
mul0 51
law 22139
mp 22137 22138 22140
* 51 6
= 22142 1
+ 52 51
+ 948 51
= 22145 1
+ 52 0
s 22147
+ 948 0
s 22149
= 22150 1
s 52
s 948
= 22153 149
refl 22152
law 22155
subst 22154 52 1 1273 22156
= 22150 149
add0 52
law 22159
refl 22148
law 22161
subst 22158 22147 52 22160 22162
subst 22151 22152 149 22157 22163
addS 52 0
law 22165
subst 22146 22148 149 22164 22166
mulS 51 1
law 22168
subst 22143 22144 149 22167 22169
intro 22170
gen 22171
mp 22135 22141 22172
mp 54 22131 22173
intro 22174
* 0 149
= 22176 0
imp 49 22177
all 22178
= 4664 0
ind 49
mp 22180 22181 4712
* 0 6
= 22183 1
+ 48 0
+ 942 0
= 22186 1
add0 48
law 22188
subst 22187 48 0 1273 22189
mulS 0 1
law 22191
subst 22184 22185 0 22190 22192
intro 22193
gen 22194
mp 22179 22182 22195
mp 50 22175 22196
intro 22197
= 100 25
= 99 17
imp 22199 22200
= 251 8
= 168 5
imp 22202 22203
all 22204
spec 40 17 1273
spec 22205 5 22206
spec 22201 1 22207
= 114 1
= 6337 1
spec 14 5 8384
subst 22210 13 8 22211 1273
subst 22209 42 8 22212 6465
mp 36 22208 22213
intro 22214
gen 22215
gen 22216
gen 22217
mp 47 22198 22218
intro 22219
+ 17 149
= 22221 21503
imp 22222 37
imp 38 22223
all 22224
= 6680 6961
imp 22226 91
ind 38
subst 21794 6961 1 8393 1273
subst 21319 6680 1 22229 16905
intro 22230
mp 22227 22228 22231
= 21576 9
inj 25 8
law 22234
+ 99 6
= 22236 1
subst 22237 21503 9 22005 1273
= 1 22236
addS 17 1
law 22240
refl 22221
law 22242
subst 22239 22221 21576 22241 22243
subst 21579 22221 9 22238 22244
mp 22233 22235 22245
mp 36 1273 22246
intro 22247
intro 22248
gen 22249
mp 22225 22232 22250
gen 22251
gen 22252
mp 41 22220 22253
intro 22254
+ 99 18
= 22256 1
+ 199 5
= 22258 1
+ 6606 1
spec 6672 1 6673
= 22258 13
refl 19
law 22263
subst 22262 18 6606 6666 22264
subst 22259 22260 31 22261 22265
= 1 22258
+ 199 1
= 22268 19731
spec 19146 5 19147
spec 22269 1 22270
subst 22267 19 20 22271 22264
subst 22257 19 31 22266 22272
gen 22273
gen 22274
gen 22275
mp 35 22255 22276
intro 22277
+ 17 13
+ 114 17
= 1 22280
spec 19146 1 19147
spec 6313 5 22282
refl 26
law 22284
subst 22281 26 22279 22283 22285
= 22256 100
refl 20
law 22288
subst 22287 8 13 19767 22289
subst 22257 22279 26 22286 22290
subst 22259 20 26 22291 22271
gen 22292
gen 22293
gen 22294
mp 30 22278 22295
intro 22296
+ 18 149
+ 17 21503
= 22298 22299
imp 21 22300
all 22301
+ 8 0
+ 5 6961
= 22303 22304
ind 21
+ 18 0
= 22307 1
= 18 25
= 1 6680
refl 6961
law 22311
subst 22310 6961 1 8393 22312
refl 8
law 22314
subst 22309 1 6961 22313 22315
add0 8
law 22317
subst 22308 8 22304 22316 22318
mp 22305 22306 22319
+ 199 6
= 22321 1
s 19
s 22258
= 22324 1
s 20
s 22256
= 22327 1
+ 17 9
+ 99 21956
= 22330 100
= 1 21517
subst 22332 21503 9 22005 21549
refl 22329
law 22334
subst 22331 9 21503 22333 22335
= 1 22330
addS 17 8
law 22338
subst 22337 22329 22326 22339 22335
subst 22328 22329 22299 22336 22340
= 22324 149
refl 22323
law 22343
subst 22342 19 20 1273 22344
subst 22325 22326 22299 22341 22345
addS 18 1
law 22347
subst 22322 22323 22299 22346 22348
intro 22349
gen 22350
mp 22302 22320 22351
gen 22352
gen 22353
mp 24 22297 22354
intro 22355
+ 149 5
= 21503 22357
imp 14 22358
all 22359
= 6961 2
ind 14
+ 0 5
= 1 22363
refl 2
law 22365
subst 22364 2 1 6400 22366
subst 21792 1 2 22367 8393
mp 22361 22362 22368
= 21956 1
s 13
+ 6 17
= 1 22372
spec 11 1 1273
spec 10 5 22374
refl 22357
law 22376
subst 22373 22357 22371 22375 22377
= 21956 149
refl 9
law 22380
subst 22379 8 13 1273 22381
subst 22370 22371 22357 22378 22382
subst 21518 9 22357 22383 22005
intro 22384
gen 22385
mp 22360 22369 22386
gen 22387
mp 16 22356 22388
intro 22389
+ 6 149
s 21503
= 22391 22392
imp 10 22393
all 22394
+ 149 0
= 22396 8390
ind 10
+ 6 0
= 22399 1
subst 21456 1 6961 22313 21479
add0 149
law 22402
subst 22400 149 8390 22401 22403
mp 22397 22398 22404
+ 124 6
= 22406 1
s 7
s 21519
= 22409 1
s 9
s 21956
= 22412 149
refl 22411
law 22414
subst 22413 9 21503 22333 22415
= 22409 149
refl 22408
law 22418
subst 22417 7 9 1273 22419
subst 22410 22411 22392 22416 22420
addS 6 1
law 22422
subst 22407 22408 22392 22421 22423
intro 22424
gen 22425
mp 22395 22405 22426
gen 22427
mp 12 22390 22428
intro 22429
+ 0 149
= 22431 149
imp 3 22432
all 22433
= 5443 0
ind 3
mp 22435 22436 7812
+ 0 6
= 22438 1
s 2
s 22363
= 22441 149
refl 22440
law 22443
subst 22442 2 1 1273 22444
addS 0 1
law 22446
subst 22439 22440 149 22445 22447
intro 22448
gen 22449
mp 22434 22437 22450
mp 4 22430 22451"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 + n5) = (n1 + n4)) → (((n2 + n7) = (n3 + n6)) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n5 + n7) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n5 + n7) + n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((n0 + n4) + (n2 + n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((((n1 + n5) + (n3 + n7)) + (n8 + n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n10) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n9)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n12) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n11)) → False)) → False) → ((((((((n9 * n0) + (n10 * n1)) + ((n12 * n2) + (n11 * n3))) + n5) = ((((n10 * n0) + (n9 * n1)) + ((n11 * n2) + (n12 * n3))) + n4)) → (((((((n9 * n2) + (n10 * n3)) + ((n11 * n0) + (n12 * n1))) + ((n12 * n2) + (n11 * n3))) + n7) = (((((n10 * n2) + (n9 * n3)) + ((n12 * n0) + (n11 * n1))) + ((n11 * n2) + (n12 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n5 + n7) + ((n8 * n8) * n8)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10))) → False)) → False) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n21) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n20)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n23) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n22)) → False)) → False) → ((((((((n20 * n0) + (n21 * n1)) + ((n23 * n2) + (n22 * n3))) + n9) = ((((n21 * n0) + (n20 * n1)) + ((n22 * n2) + (n23 * n3))) + n8)) → (((((((n20 * n2) + (n21 * n3)) + ((n22 * n0) + (n23 * n1))) + ((n23 * n2) + (n22 * n3))) + n11) = (((((n21 * n2) + (n20 * n3)) + ((n23 * n0) + (n22 * n1))) + ((n22 * n2) + (n23 * n3))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n21) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n20)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n23) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n22)) → False)) → False) → ((((((((n20 * n4) + (n21 * n5)) + ((n23 * n6) + (n22 * n7))) + n13) = ((((n21 * n4) + (n20 * n5)) + ((n22 * n6) + (n23 * n7))) + n12)) → (((((((n20 * n6) + (n21 * n7)) + ((n22 * n4) + (n23 * n5))) + ((n23 * n6) + (n22 * n7))) + n15) = (((((n21 * n6) + (n20 * n7)) + ((n23 * n4) + (n22 * n5))) + ((n22 * n6) + (n23 * n7))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n8 + n12) + n17) = ((n9 + n13) + n16)) → ((((n10 + n14) + n19) = ((n11 + n15) + n18)) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n17) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n16)) → (((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n19) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((n0 + n4) + (n2 + n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n20)) = ((((n1 + n5) + (n3 + n7)) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n21))) → False)) → False) → False)) → False))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n0 + n5) = (n1 + n4)) ∧ ((n2 + n7) = (n3 + n6))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n5 + n7) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = (((n5 + n7) + n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n0 + n4) + (n2 + n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((((n1 + n5) + (n3 + n7)) + (n8 + n9)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n10) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n9)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n12) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n11))) ∧ ((((((n9 * n0) + (n10 * n1)) + ((n12 * n2) + (n11 * n3))) + n5) = ((((n10 * n0) + (n9 * n1)) + ((n11 * n2) + (n12 * n3))) + n4)) ∧ ((((((n9 * n2) + (n10 * n3)) + ((n11 * n0) + (n12 * n1))) + ((n12 * n2) + (n11 * n3))) + n7) = (((((n10 * n2) + (n9 * n3)) + ((n12 * n0) + (n11 * n1))) + ((n11 * n2) + (n12 * n3))) + n6)))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n1 + n3) + n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((n4 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) = (((n5 + n7) + ((n8 * n8) * n8)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n21) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n20)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n23) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n22))) ∧ ((((((n20 * n0) + (n21 * n1)) + ((n23 * n2) + (n22 * n3))) + n9) = ((((n21 * n0) + (n20 * n1)) + ((n22 * n2) + (n23 * n3))) + n8)) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n22 * n0) + (n23 * n1))) + ((n23 * n2) + (n22 * n3))) + n11) = (((((n21 * n2) + (n20 * n3)) + ((n23 * n0) + (n22 * n1))) + ((n22 * n2) + (n23 * n3))) + n10)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n21) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n20)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n23) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n22))) ∧ ((((((n20 * n4) + (n21 * n5)) + ((n23 * n6) + (n22 * n7))) + n13) = ((((n21 * n4) + (n20 * n5)) + ((n22 * n6) + (n23 * n7))) + n12)) ∧ ((((((n20 * n6) + (n21 * n7)) + ((n22 * n4) + (n23 * n5))) + ((n23 * n6) + (n22 * n7))) + n15) = (((((n21 * n6) + (n20 * n7)) + ((n23 * n4) + (n22 * n5))) + ((n22 * n6) + (n23 * n7))) + n14)))))))) → (((((n8 + n12) + n17) = ((n9 + n13) + n16)) ∧ (((n10 + n14) + n19) = ((n11 + n15) + n18))) → ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n17) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n16)) ∧ ((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n19) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n18))))))) → (∃ n20 : Nat, (∃ n21 : Nat, ((((n0 + n4) + (n2 + n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n20)) = ((((n1 + n5) + (n3 + n7)) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n21)))))))))))))))))))))))))))))))) :=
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
