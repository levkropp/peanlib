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
+ 17 31
s 18
s 600
* 601 22
+ 602 34
+ 599 603
+ 604 65
* 601 24
+ 23 606
+ 599 607
+ 608 67
= 605 609
+ 23 34
* 601 19
+ 17 612
+ 611 613
+ 614 603
+ 615 70
* 601 16
+ 617 31
+ 611 618
+ 619 607
+ 620 72
= 616 621
imp 622 11
imp 610 623
imp 624 11
imp 625 11
all 626
imp 627 11
imp 628 11
all 629
imp 630 11
imp 631 11
all 632
imp 633 11
imp 634 11
all 635
imp 636 11
* 116 116
* 119 119
+ 638 639
* 123 126
* 126 123
+ 641 642
+ 640 643
+ 644 19
* 119 116
* 116 119
+ 646 647
* 126 126
* 123 123
+ 649 650
+ 648 651
+ 652 16
= 645 653
* 116 126
* 119 123
+ 655 656
* 126 116
* 123 119
+ 658 659
+ 657 660
+ 661 643
+ 662 24
* 119 126
* 116 123
+ 664 665
* 123 116
* 126 119
+ 667 668
+ 666 669
+ 670 651
+ 671 22
= 663 672
imp 673 11
imp 654 674
imp 675 11
* 16 116
* 19 119
+ 677 678
* 24 126
* 22 123
+ 680 681
+ 679 682
+ 683 311
* 19 116
* 16 119
+ 685 686
* 22 126
* 24 123
+ 688 689
+ 687 690
+ 691 313
= 684 692
* 16 126
* 19 123
+ 694 695
* 22 116
* 24 119
+ 697 698
+ 696 699
+ 700 682
+ 701 316
* 19 126
* 16 123
+ 703 704
* 24 116
* 22 119
+ 706 707
+ 705 708
+ 709 690
+ 710 318
= 702 711
imp 712 11
imp 693 713
imp 714 11
imp 715 11
imp 676 716
imp 717 11
imp 718 11
all 719
imp 720 11
imp 721 11
all 722
imp 723 11
imp 724 11
all 725
imp 726 11
imp 727 11
all 728
imp 729 11
v n39
* 116 731
v n38
* 119 733
+ 732 734
v n37
* 123 736
v n36
* 126 738
+ 737 739
+ 735 740
* 16 394
* 19 385
+ 742 743
* 24 415
* 22 405
+ 745 746
+ 744 747
+ 741 748
+ 749 1
* 119 731
* 116 733
+ 751 752
* 126 736
* 123 738
+ 754 755
+ 753 756
* 19 394
* 16 385
+ 758 759
* 22 415
* 24 405
+ 761 762
+ 760 763
+ 757 764
+ 765 18
= 750 766
* 116 736
* 119 738
+ 768 769
* 126 731
* 123 733
+ 771 772
+ 770 773
+ 774 740
* 16 415
* 19 405
+ 776 777
* 22 394
* 24 385
+ 779 780
+ 778 781
+ 782 747
+ 775 783
+ 784 1
* 119 736
* 116 738
+ 786 787
* 123 731
* 126 733
+ 789 790
+ 788 791
+ 792 756
* 19 415
* 16 405
+ 794 795
* 24 394
* 22 385
+ 797 798
+ 796 799
+ 800 763
+ 793 801
+ 802 1
= 785 803
imp 804 11
imp 767 805
imp 806 11
imp 807 11
all 808
imp 809 11
imp 810 11
all 811
imp 812 11
imp 813 11
all 814
imp 815 11
imp 816 11
all 817
imp 818 11
imp 819 11
all 820
imp 821 11
imp 822 11
all 823
imp 824 11
imp 825 11
all 826
imp 827 11
imp 828 11
all 829
imp 830 11
+ 27 119
+ 36 116
= 832 833
+ 41 123
+ 45 126
= 835 836
imp 837 11
imp 834 838
imp 839 11
imp 840 11
all 841
imp 842 11
imp 843 11
all 844
imp 845 11
imp 846 11
all 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
* 1 116
* 18 119
+ 854 855
* 1 126
* 1 123
+ 857 858
+ 856 859
+ 120 860
+ 604 861
* 18 116
* 1 119
+ 863 864
+ 865 859
+ 117 866
+ 608 867
= 862 868
* 18 123
+ 857 870
+ 854 864
+ 871 872
+ 873 859
+ 127 874
+ 615 875
* 18 126
+ 877 858
+ 878 872
+ 879 859
+ 124 880
+ 620 881
= 876 882
imp 883 11
imp 869 884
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
imp 895 11
all 896
imp 897 11
+ 32 611
+ 37 899
+ 599 26
+ 37 901
+ 21 35
+ 37 903
* 902 904
+ 599 35
+ 28 906
+ 32 26
+ 28 908
* 907 909
+ 905 910
+ 611 21
+ 912 35
+ 42 913
+ 26 21
+ 915 35
+ 46 916
* 914 917
+ 611 32
+ 919 26
+ 46 920
+ 35 32
+ 922 26
+ 42 923
* 921 924
+ 918 925
+ 911 926
* 900 927
+ 21 611
+ 28 929
* 907 904
* 902 909
+ 931 932
* 921 917
* 914 924
+ 934 935
+ 933 936
* 930 937
+ 928 938
+ 26 599
+ 940 611
+ 42 941
* 902 917
* 907 924
+ 943 944
* 921 904
* 914 909
+ 946 947
+ 945 948
+ 949 926
* 942 950
+ 35 599
+ 952 611
+ 46 953
* 907 917
* 902 924
+ 955 956
* 914 904
* 921 909
+ 958 959
+ 957 960
+ 961 936
* 954 962
+ 951 963
+ 939 964
* 3 116
* 0 119
+ 966 967
* 6 126
* 8 123
+ 969 970
+ 968 971
+ 965 972
* 930 927
* 900 937
+ 974 975
* 954 950
* 942 962
+ 977 978
+ 976 979
* 0 116
* 3 119
+ 981 982
* 8 126
* 6 123
+ 984 985
+ 983 986
+ 980 987
= 973 988
* 900 950
* 930 962
+ 990 991
* 954 927
* 942 937
+ 993 994
+ 992 995
+ 996 964
* 3 126
* 0 123
+ 998 999
* 8 116
* 6 119
+ 1001 1002
+ 1000 1003
+ 1004 971
+ 997 1005
* 930 950
* 900 962
+ 1007 1008
* 942 927
* 954 937
+ 1010 1011
+ 1009 1012
+ 1013 979
* 0 126
* 3 123
+ 1015 1016
* 6 116
* 8 119
+ 1018 1019
+ 1017 1020
+ 1021 986
+ 1014 1022
= 1006 1023
imp 1024 11
imp 989 1025
imp 1026 11
imp 1027 11
imp 898 1028
imp 1029 11
imp 1030 11
imp 853 1031
imp 1032 11
imp 1033 11
imp 831 1034
imp 1035 11
imp 1036 11
imp 730 1037
imp 1038 11
imp 1039 11
imp 637 1040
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
imp 1051 11
all 1052
imp 1053 11
imp 598 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
+ 313 1
+ 311 1
= 1084 1085
+ 318 1
+ 316 1
= 1087 1088
imp 1089 11
imp 1086 1090
imp 1091 11
imp 1092 11
+ 545 1
+ 536 18
= 1094 1095
+ 566 1
+ 556 1
= 1097 1098
imp 1099 11
imp 1096 1100
imp 1101 11
imp 1102 11
all 1103
imp 1104 11
imp 1105 11
all 1106
imp 1107 11
imp 1108 11
all 1109
imp 1110 11
imp 1111 11
all 1112
imp 1113 11
* 0 0
* 3 3
+ 1115 1116
* 8 6
* 6 8
+ 1118 1119
+ 1117 1120
+ 1121 19
* 3 0
* 0 3
+ 1123 1124
* 6 6
* 8 8
+ 1126 1127
+ 1125 1128
+ 1129 16
= 1122 1130
* 0 6
* 3 8
+ 1132 1133
* 6 0
* 8 3
+ 1135 1136
+ 1134 1137
+ 1138 1120
+ 1139 24
* 3 6
* 0 8
+ 1141 1142
* 8 0
* 6 3
+ 1144 1145
+ 1143 1146
+ 1147 1128
+ 1148 22
= 1140 1149
imp 1150 11
imp 1131 1151
imp 1152 11
* 16 0
* 19 3
+ 1154 1155
* 24 6
* 22 8
+ 1157 1158
+ 1156 1159
+ 1160 119
* 19 0
* 16 3
+ 1162 1163
* 22 6
* 24 8
+ 1165 1166
+ 1164 1167
+ 1168 116
= 1161 1169
* 16 6
* 19 8
+ 1171 1172
* 22 0
* 24 3
+ 1174 1175
+ 1173 1176
+ 1177 1159
+ 1178 123
* 19 6
* 16 8
+ 1180 1181
* 24 0
* 22 3
+ 1183 1184
+ 1182 1185
+ 1186 1167
+ 1187 126
= 1179 1188
imp 1189 11
imp 1170 1190
imp 1191 11
imp 1192 11
imp 1153 1193
imp 1194 11
imp 1195 11
all 1196
imp 1197 11
imp 1198 11
all 1199
imp 1200 11
imp 1201 11
all 1202
imp 1203 11
imp 1204 11
all 1205
imp 1206 11
+ 604 3
+ 608 0
= 1208 1209
+ 615 8
+ 620 6
= 1211 1212
imp 1213 11
imp 1210 1214
imp 1215 11
imp 1216 11
all 1217
imp 1218 11
imp 1219 11
all 1220
imp 1221 11
imp 1222 11
all 1223
imp 1224 11
imp 1225 11
all 1226
imp 1227 11
+ 481 385
+ 489 394
= 1229 1230
+ 499 405
+ 508 415
= 1232 1233
imp 1234 11
imp 1231 1235
imp 1236 11
imp 1237 11
imp 474 1238
imp 1239 11
imp 1240 11
all 1241
imp 1242 11
imp 1243 11
all 1244
imp 1245 11
imp 1246 11
all 1247
imp 1248 11
imp 1249 11
all 1250
imp 1251 11
* 116 37
* 119 28
+ 1253 1254
* 123 46
* 126 42
+ 1256 1257
+ 1255 1258
+ 1259 384
+ 1260 1
* 119 37
* 116 28
+ 1262 1263
* 126 46
* 123 42
+ 1265 1266
+ 1264 1267
+ 1268 393
+ 1269 18
= 1261 1270
* 116 46
* 119 42
+ 1272 1273
* 126 37
* 123 28
+ 1275 1276
+ 1274 1277
+ 1278 1258
+ 1279 404
+ 1280 1
* 119 46
* 116 42
+ 1282 1283
* 123 37
* 126 28
+ 1285 1286
+ 1284 1287
+ 1288 1267
+ 1289 414
+ 1290 1
= 1281 1291
imp 1292 11
imp 1271 1293
imp 1294 11
imp 1295 11
all 1296
imp 1297 11
imp 1298 11
all 1299
imp 1300 11
imp 1301 11
all 1302
imp 1303 11
imp 1304 11
all 1305
imp 1306 11
imp 1307 11
all 1308
imp 1309 11
imp 1310 11
all 1311
imp 1312 11
imp 1313 11
all 1314
imp 1315 11
imp 1316 11
all 1317
imp 1318 11
imp 115 11
* 1 93
* 18 91
+ 1321 1322
* 1 98
* 1 96
+ 1324 1325
+ 1323 1326
+ 65 1327
+ 604 1328
* 18 93
* 1 91
+ 1330 1331
+ 1332 1326
+ 67 1333
+ 608 1334
= 1329 1335
* 18 96
+ 1324 1337
+ 1321 1331
+ 1338 1339
+ 1340 1326
+ 70 1341
+ 615 1342
* 18 98
+ 1344 1325
+ 1345 1339
+ 1346 1326
+ 72 1347
+ 620 1348
= 1343 1349
imp 1350 11
imp 1336 1351
imp 1352 11
imp 1353 11
all 1354
imp 1355 11
imp 1356 11
all 1357
imp 1358 11
imp 1359 11
all 1360
imp 1361 11
imp 1362 11
all 1363
imp 1364 11
* 18 0
* 1 3
+ 1366 1367
* 1 6
* 1 8
+ 1369 1370
+ 1368 1371
+ 93 1372
* 1 0
+ 1374 1367
* 18 8
+ 1369 1376
+ 1375 1377
+ 93 1378
* 18 3
+ 1374 1380
* 18 6
+ 1382 1370
+ 1381 1383
+ 93 1384
* 1379 1385
+ 1375 1383
+ 91 1387
+ 1368 1377
+ 91 1389
* 1388 1390
+ 1386 1391
+ 1371 1381
+ 1393 1383
+ 96 1394
+ 1377 1381
+ 1396 1383
+ 98 1397
* 1395 1398
+ 1371 1368
+ 1400 1377
+ 98 1401
+ 1383 1368
+ 1403 1377
+ 96 1404
* 1402 1405
+ 1399 1406
+ 1392 1407
* 1373 1408
+ 1381 1371
+ 91 1410
* 1388 1385
* 1379 1390
+ 1412 1413
* 1402 1398
* 1395 1405
+ 1415 1416
+ 1414 1417
* 1411 1418
+ 1409 1419
+ 1377 1375
+ 1421 1371
+ 96 1422
* 1379 1398
* 1388 1405
+ 1424 1425
* 1402 1385
* 1395 1390
+ 1427 1428
+ 1426 1429
+ 1430 1407
* 1423 1431
+ 1383 1375
+ 1433 1371
+ 98 1434
* 1388 1398
* 1379 1405
+ 1436 1437
* 1395 1385
* 1402 1390
+ 1439 1440
+ 1438 1441
+ 1442 1417
* 1435 1443
+ 1432 1444
+ 1420 1445
* 385 16
* 394 19
+ 1447 1448
* 415 22
* 405 24
+ 1450 1451
+ 1449 1452
+ 1446 1453
* 1411 1408
* 1373 1418
+ 1455 1456
* 1435 1431
* 1423 1443
+ 1458 1459
+ 1457 1460
* 394 16
* 385 19
+ 1462 1463
* 405 22
* 415 24
+ 1465 1466
+ 1464 1467
+ 1461 1468
= 1454 1469
* 1373 1431
* 1411 1443
+ 1471 1472
* 1435 1408
* 1423 1418
+ 1474 1475
+ 1473 1476
+ 1477 1445
* 385 22
* 394 24
+ 1479 1480
* 405 16
* 415 19
+ 1482 1483
+ 1481 1484
+ 1485 1452
+ 1478 1486
* 1411 1431
* 1373 1443
+ 1488 1489
* 1423 1408
* 1435 1418
+ 1491 1492
+ 1490 1493
+ 1494 1460
* 394 22
* 385 24
+ 1496 1497
* 415 16
* 405 19
+ 1499 1500
+ 1498 1501
+ 1502 1467
+ 1495 1503
= 1487 1504
imp 1505 11
imp 1470 1506
imp 1507 11
imp 1508 11
imp 1365 1509
imp 1510 11
imp 1511 11
imp 1320 1512
imp 1513 11
imp 1514 11
imp 1319 1515
imp 1516 11
imp 1517 11
imp 1252 1518
imp 1519 11
imp 1520 11
imp 1228 1521
imp 1522 11
s 601
s 1524
s 1525
s 1526
s 1527
s 1528
* 1529 3
+ 1374 1530
* 1529 6
+ 1532 1370
+ 1531 1533
v n42
* 1 731
* 18 733
+ 1536 1537
* 1 736
* 1 738
+ 1539 1540
+ 1538 1541
+ 1535 1542
+ 1534 1543
* 1529 0
+ 1545 1367
* 1529 8
+ 1369 1547
+ 1546 1548
v n43
* 18 731
* 1 733
+ 1551 1552
+ 1553 1541
+ 1550 1554
+ 1549 1555
= 1544 1556
+ 1548 1531
+ 1558 1533
v n40
* 18 738
+ 1539 1561
+ 1536 1552
+ 1562 1563
+ 1564 1541
+ 1560 1565
+ 1559 1566
+ 1533 1546
+ 1568 1548
v n41
* 18 736
+ 1571 1540
+ 1572 1563
+ 1573 1541
+ 1570 1574
+ 1569 1575
= 1567 1576
imp 1577 11
imp 1557 1578
imp 1579 11
* 1 313
* 18 311
+ 1581 1582
* 1 318
* 18 316
+ 1584 1585
+ 1583 1586
+ 1563 1572
+ 1535 1588
+ 1587 1589
* 18 313
* 1 311
+ 1591 1592
* 18 318
* 1 316
+ 1594 1595
+ 1593 1596
+ 1563 1562
+ 1550 1598
+ 1597 1599
= 1590 1600
+ 1586 1593
+ 1602 1586
+ 1541 1538
+ 1604 1572
+ 1560 1605
+ 1603 1606
+ 1596 1583
+ 1608 1596
+ 1541 1553
+ 1610 1562
+ 1570 1611
+ 1609 1612
= 1607 1613
imp 1614 11
imp 1601 1615
imp 1616 11
* 1 394
* 18 385
+ 1618 1619
* 1 415
* 18 405
+ 1621 1622
+ 1620 1623
+ 1553 1562
+ 1535 1625
+ 1624 1626
* 18 394
* 1 385
+ 1628 1629
* 18 415
* 1 405
+ 1631 1632
+ 1630 1633
+ 1538 1572
+ 1550 1635
+ 1634 1636
= 1627 1637
+ 1623 1630
+ 1639 1623
+ 1572 1553
+ 1641 1562
+ 1560 1642
+ 1640 1643
+ 1633 1620
+ 1645 1633
+ 1562 1538
+ 1647 1572
+ 1570 1648
+ 1646 1649
= 1644 1650
imp 1651 11
imp 1638 1652
imp 1653 11
* 601 126
+ 1655 858
+ 872 1656
+ 1657 120
* 601 123
+ 857 1659
+ 872 1660
+ 1661 117
= 1658 1662
* 601 119
+ 854 1664
+ 859 1665
+ 1666 1656
+ 1667 127
* 601 116
+ 1669 864
+ 859 1670
+ 1671 1660
+ 1672 124
= 1668 1673
imp 1674 11
imp 1663 1675
imp 1676 11
* 394 394
* 385 385
+ 1678 1679
* 405 415
* 415 405
+ 1681 1682
+ 1680 1683
+ 1684 19
* 385 394
* 394 385
+ 1686 1687
* 415 415
* 405 405
+ 1689 1690
+ 1688 1691
+ 1692 16
= 1685 1693
* 394 415
* 385 405
+ 1695 1696
* 415 394
* 405 385
+ 1698 1699
+ 1697 1700
+ 1701 1683
+ 1702 24
* 385 415
* 394 405
+ 1704 1705
* 405 394
* 415 385
+ 1707 1708
+ 1706 1709
+ 1710 1691
+ 1711 22
= 1703 1712
imp 1713 11
imp 1694 1714
imp 1715 11
+ 748 119
+ 764 116
= 1717 1718
+ 783 123
+ 801 126
= 1720 1721
imp 1722 11
imp 1719 1723
imp 1724 11
imp 1725 11
imp 1716 1726
imp 1727 11
imp 1728 11
all 1729
imp 1730 11
imp 1731 11
all 1732
imp 1733 11
imp 1734 11
all 1735
imp 1736 11
imp 1737 11
all 1738
imp 1739 11
* 313 394
* 311 385
+ 1741 1742
* 316 415
* 318 405
+ 1744 1745
+ 1743 1746
* 0 1747
* 311 394
* 313 385
+ 1749 1750
* 318 415
* 316 405
+ 1752 1753
+ 1751 1754
* 3 1755
+ 1748 1756
* 313 415
* 311 405
+ 1758 1759
* 318 394
* 316 385
+ 1761 1762
+ 1760 1763
+ 1764 1746
* 8 1765
* 311 415
* 313 405
+ 1767 1768
* 316 394
* 318 385
+ 1770 1771
+ 1769 1772
+ 1773 1754
* 6 1774
+ 1766 1775
+ 1757 1776
* 28 16
* 37 19
+ 1778 1779
* 46 22
* 42 24
+ 1781 1782
+ 1780 1783
+ 1777 1784
* 3 1747
* 0 1755
+ 1786 1787
* 6 1765
* 8 1774
+ 1789 1790
+ 1788 1791
* 37 16
* 28 19
+ 1793 1794
* 42 22
* 46 24
+ 1796 1797
+ 1795 1798
+ 1792 1799
= 1785 1800
* 0 1765
* 3 1774
+ 1802 1803
* 6 1747
* 8 1755
+ 1805 1806
+ 1804 1807
+ 1808 1776
* 28 22
* 37 24
+ 1810 1811
* 42 16
* 46 19
+ 1813 1814
+ 1812 1815
+ 1816 1783
+ 1809 1817
* 3 1765
* 0 1774
+ 1819 1820
* 8 1747
* 6 1755
+ 1822 1823
+ 1821 1824
+ 1825 1791
* 37 22
* 28 24
+ 1827 1828
* 46 16
* 42 19
+ 1830 1831
+ 1829 1832
+ 1833 1798
+ 1826 1834
= 1818 1835
imp 1836 11
imp 1801 1837
imp 1838 11
+ 27 3
+ 36 0
= 1840 1841
+ 41 8
+ 45 6
= 1843 1844
imp 1845 11
imp 1842 1846
imp 1847 11
imp 1848 11
all 1849
imp 1850 11
imp 1851 11
all 1852
imp 1853 11
imp 1854 11
all 1855
imp 1856 11
imp 1857 11
all 1858
imp 1859 11
imp 1860 11
+ 27 311
+ 36 313
= 1862 1863
+ 41 316
+ 45 318
= 1865 1866
imp 1867 11
imp 1864 1868
imp 1869 11
imp 1870 11
all 1871
imp 1872 11
imp 1873 11
all 1874
imp 1875 11
imp 1876 11
all 1877
imp 1878 11
imp 1879 11
all 1880
imp 1881 11
imp 1882 11
* 116 67
* 119 65
+ 1884 1885
* 123 72
* 126 70
+ 1887 1888
+ 1886 1889
+ 1890 481
+ 1891 1
* 119 67
* 116 65
+ 1893 1894
* 126 72
* 123 70
+ 1896 1897
+ 1895 1898
+ 1899 489
+ 1900 18
= 1892 1901
* 116 72
* 119 70
+ 1903 1904
* 126 67
* 123 65
+ 1906 1907
+ 1905 1908
+ 1909 1889
+ 1910 499
+ 1911 1
* 119 72
* 116 70
+ 1913 1914
* 123 67
* 126 65
+ 1916 1917
+ 1915 1918
+ 1919 1898
+ 1920 508
+ 1921 1
= 1912 1922
imp 1923 11
imp 1902 1924
imp 1925 11
imp 1926 11
all 1927
imp 1928 11
imp 1929 11
all 1930
imp 1931 11
imp 1932 11
all 1933
imp 1934 11
imp 1935 11
all 1936
imp 1937 11
imp 1938 11
all 1939
imp 1940 11
imp 1941 11
all 1942
imp 1943 11
imp 1944 11
all 1945
imp 1946 11
imp 1947 11
all 1948
imp 1949 11
+ 1890 1160
+ 1951 1
+ 1899 1168
+ 1953 18
= 1952 1954
+ 1910 1178
+ 1956 1
+ 1920 1187
+ 1958 1
= 1957 1959
imp 1960 11
imp 1955 1961
imp 1962 11
imp 1963 11
all 1964
imp 1965 11
imp 1966 11
all 1967
imp 1968 11
imp 1969 11
all 1970
imp 1971 11
imp 1972 11
all 1973
imp 1974 11
imp 1975 11
all 1976
imp 1977 11
imp 1978 11
all 1979
imp 1980 11
imp 1981 11
all 1982
imp 1983 11
imp 1984 11
all 1985
imp 1986 11
* 116 93
* 119 91
+ 1988 1989
* 123 98
* 126 96
+ 1991 1992
+ 1990 1993
+ 1994 1160
+ 1995 1
* 119 93
* 116 91
+ 1997 1998
* 126 98
* 123 96
+ 2000 2001
+ 1999 2002
+ 2003 1168
+ 2004 18
= 1996 2005
* 116 98
* 119 96
+ 2007 2008
* 126 93
* 123 91
+ 2010 2011
+ 2009 2012
+ 2013 1993
+ 2014 1178
+ 2015 1
* 119 98
* 116 96
+ 2017 2018
* 123 93
* 126 91
+ 2020 2021
+ 2019 2022
+ 2023 2002
+ 2024 1187
+ 2025 1
= 2016 2026
imp 2027 11
imp 2006 2028
imp 2029 11
imp 2030 11
all 2031
imp 2032 11
imp 2033 11
all 2034
imp 2035 11
imp 2036 11
all 2037
imp 2038 11
imp 2039 11
all 2040
imp 2041 11
imp 2042 11
all 2043
imp 2044 11
imp 2045 11
all 2046
imp 2047 11
imp 2048 11
all 2049
imp 2050 11
imp 2051 11
all 2052
imp 2053 11
+ 394 1
+ 385 1
= 2055 2056
+ 415 1
+ 405 1
= 2058 2059
imp 2060 11
imp 2057 2061
imp 2062 11
imp 2063 11
imp 2064 11
imp 1093 2065
imp 2066 11
imp 2067 11
imp 15 2068
imp 2069 11
imp 2070 11
imp 2054 2071
imp 2072 11
imp 2073 11
imp 1987 2074
imp 2075 11
imp 2076 11
imp 1950 2077
imp 2078 11
imp 2079 11
imp 1883 2080
imp 2081 11
imp 2082 11
imp 1861 2083
imp 2084 11
imp 2085 11
imp 1839 2086
imp 2087 11
imp 2088 11
imp 1740 2089
imp 2090 11
imp 2091 11
imp 1677 2092
imp 2093 11
imp 2094 11
imp 1654 2095
imp 2096 11
imp 2097 11
imp 1617 2098
imp 2099 11
imp 2100 11
imp 1580 2101
imp 2102 11
imp 2103 11
all 2104
imp 2105 11
imp 2106 11
all 2107
imp 2108 11
imp 2109 11
all 2110
imp 2111 11
imp 2112 11
all 2113
imp 2114 11
imp 2115 11
all 2116
imp 2117 11
imp 2118 11
all 2119
imp 2120 11
imp 2121 11
all 2122
imp 2123 11
imp 2124 11
all 2125
imp 2126 11
imp 2127 11
all 2128
imp 2129 11
imp 2130 11
all 2131
imp 2132 11
imp 2133 11
all 2134
imp 2135 11
imp 2136 11
all 2137
imp 2138 11
imp 2139 11
all 2140
imp 2141 11
imp 2142 11
all 2143
imp 2144 11
imp 2145 11
all 2146
imp 2147 11
imp 2148 11
all 2149
imp 2150 11
imp 2151 11
all 2152
imp 2153 11
imp 2154 11
all 2155
imp 2156 11
imp 2157 11
all 2158
imp 2159 11
imp 2160 11
all 2161
imp 2162 11
imp 1523 2163
imp 1207 2164
imp 1114 2165
imp 1093 2166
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
all 2179
all 2180
all 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
all 2188
all 2189
all 2190
v n50
+ 2192 1327
+ 1534 2193
v n51
+ 2195 1333
+ 1549 2196
= 2194 2197
v n48
+ 2199 1341
+ 1559 2200
v n49
+ 2202 1347
+ 1569 2203
= 2201 2204
imp 2205 11
imp 2198 2206
imp 2207 11
+ 1339 1345
+ 2192 2209
+ 1587 2210
+ 1339 1338
+ 2195 2212
+ 1597 2213
= 2211 2214
+ 1326 1323
+ 2216 1345
+ 2199 2217
+ 1603 2218
+ 1326 1332
+ 2220 1338
+ 2202 2221
+ 1609 2222
= 2219 2223
imp 2224 11
imp 2215 2225
imp 2226 11
+ 1332 1338
+ 2192 2228
+ 1624 2229
+ 1323 1345
+ 2195 2231
+ 1634 2232
= 2230 2233
+ 1345 1332
+ 2235 1338
+ 2199 2236
+ 1640 2237
+ 1338 1323
+ 2239 1345
+ 2202 2240
+ 1646 2241
= 2238 2242
imp 2243 11
imp 2234 2244
imp 2245 11
+ 1657 1535
+ 1661 1550
= 2247 2248
+ 1667 1560
+ 1672 1570
= 2250 2251
imp 2252 11
imp 2249 2253
imp 2254 11
* 733 16
* 731 19
+ 2256 2257
* 736 22
* 738 24
+ 2259 2260
+ 2258 2261
+ 1777 2262
* 731 16
* 733 19
+ 2264 2265
* 738 22
* 736 24
+ 2267 2268
+ 2266 2269
+ 1792 2270
= 2263 2271
* 733 22
* 731 24
+ 2273 2274
* 738 16
* 736 19
+ 2276 2277
+ 2275 2278
+ 2279 2261
+ 1809 2280
* 731 22
* 733 24
+ 2282 2283
* 736 16
* 738 19
+ 2285 2286
+ 2284 2287
+ 2288 2269
+ 1826 2289
= 2281 2290
imp 2291 11
imp 2272 2292
imp 2293 11
imp 2294 2086
imp 2295 11
imp 2296 11
imp 1740 2297
imp 2298 11
imp 2299 11
imp 2255 2300
imp 2301 11
imp 2302 11
imp 2246 2303
imp 2304 11
imp 2305 11
imp 2227 2306
imp 2307 11
imp 2308 11
imp 2208 2309
imp 2310 11
imp 2311 11
all 2312
imp 2313 11
imp 2314 11
all 2315
imp 2316 11
imp 2317 11
all 2318
imp 2319 11
imp 2320 11
all 2321
imp 2322 11
imp 2323 11
all 2324
imp 2325 11
imp 2326 11
all 2327
imp 2328 11
imp 2329 11
all 2330
imp 2331 11
imp 2332 11
all 2333
imp 2334 11
imp 2335 11
all 2336
imp 2337 11
imp 2338 11
all 2339
imp 2340 11
imp 2341 11
all 2342
imp 2343 11
imp 2344 11
all 2345
imp 2346 11
imp 2347 11
all 2348
imp 2349 11
imp 2350 11
all 2351
imp 2352 11
imp 2353 11
all 2354
imp 2355 11
imp 2356 11
all 2357
imp 2358 11
imp 2359 11
all 2360
imp 2361 11
imp 2362 11
all 2363
imp 2364 11
imp 2365 11
all 2366
imp 2367 11
imp 2368 11
all 2369
imp 2370 11
imp 2371 11
all 2372
imp 2373 11
imp 2374 11
all 2375
imp 2376 11
imp 2377 11
all 2378
imp 2379 11
imp 2380 11
all 2381
imp 2382 11
imp 598 2383
all 2384
all 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
all 2393
all 2394
all 2395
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
all 2408
all 2409
all 2410
all 2411
imp 2191 2412
imp 1083 2413"
noncomputable def certificate : Peanis.Proof :=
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
+ 17 31
s 18
s 600
* 601 22
+ 602 34
+ 599 603
+ 604 65
* 601 24
+ 23 606
+ 599 607
+ 608 67
= 605 609
+ 23 34
* 601 19
+ 17 612
+ 611 613
+ 614 603
+ 615 70
* 601 16
+ 617 31
+ 611 618
+ 619 607
+ 620 72
= 616 621
imp 622 11
imp 610 623
imp 624 11
imp 625 11
all 626
imp 627 11
imp 628 11
all 629
imp 630 11
imp 631 11
all 632
imp 633 11
imp 634 11
all 635
imp 636 11
* 116 116
* 119 119
+ 638 639
* 123 126
* 126 123
+ 641 642
+ 640 643
+ 644 19
* 119 116
* 116 119
+ 646 647
* 126 126
* 123 123
+ 649 650
+ 648 651
+ 652 16
= 645 653
* 116 126
* 119 123
+ 655 656
* 126 116
* 123 119
+ 658 659
+ 657 660
+ 661 643
+ 662 24
* 119 126
* 116 123
+ 664 665
* 123 116
* 126 119
+ 667 668
+ 666 669
+ 670 651
+ 671 22
= 663 672
imp 673 11
imp 654 674
imp 675 11
* 16 116
* 19 119
+ 677 678
* 24 126
* 22 123
+ 680 681
+ 679 682
+ 683 311
* 19 116
* 16 119
+ 685 686
* 22 126
* 24 123
+ 688 689
+ 687 690
+ 691 313
= 684 692
* 16 126
* 19 123
+ 694 695
* 22 116
* 24 119
+ 697 698
+ 696 699
+ 700 682
+ 701 316
* 19 126
* 16 123
+ 703 704
* 24 116
* 22 119
+ 706 707
+ 705 708
+ 709 690
+ 710 318
= 702 711
imp 712 11
imp 693 713
imp 714 11
imp 715 11
imp 676 716
imp 717 11
imp 718 11
all 719
imp 720 11
imp 721 11
all 722
imp 723 11
imp 724 11
all 725
imp 726 11
imp 727 11
all 728
imp 729 11
v n39
* 116 731
v n38
* 119 733
+ 732 734
v n37
* 123 736
v n36
* 126 738
+ 737 739
+ 735 740
* 16 394
* 19 385
+ 742 743
* 24 415
* 22 405
+ 745 746
+ 744 747
+ 741 748
+ 749 1
* 119 731
* 116 733
+ 751 752
* 126 736
* 123 738
+ 754 755
+ 753 756
* 19 394
* 16 385
+ 758 759
* 22 415
* 24 405
+ 761 762
+ 760 763
+ 757 764
+ 765 18
= 750 766
* 116 736
* 119 738
+ 768 769
* 126 731
* 123 733
+ 771 772
+ 770 773
+ 774 740
* 16 415
* 19 405
+ 776 777
* 22 394
* 24 385
+ 779 780
+ 778 781
+ 782 747
+ 775 783
+ 784 1
* 119 736
* 116 738
+ 786 787
* 123 731
* 126 733
+ 789 790
+ 788 791
+ 792 756
* 19 415
* 16 405
+ 794 795
* 24 394
* 22 385
+ 797 798
+ 796 799
+ 800 763
+ 793 801
+ 802 1
= 785 803
imp 804 11
imp 767 805
imp 806 11
imp 807 11
all 808
imp 809 11
imp 810 11
all 811
imp 812 11
imp 813 11
all 814
imp 815 11
imp 816 11
all 817
imp 818 11
imp 819 11
all 820
imp 821 11
imp 822 11
all 823
imp 824 11
imp 825 11
all 826
imp 827 11
imp 828 11
all 829
imp 830 11
+ 27 119
+ 36 116
= 832 833
+ 41 123
+ 45 126
= 835 836
imp 837 11
imp 834 838
imp 839 11
imp 840 11
all 841
imp 842 11
imp 843 11
all 844
imp 845 11
imp 846 11
all 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
* 1 116
* 18 119
+ 854 855
* 1 126
* 1 123
+ 857 858
+ 856 859
+ 120 860
+ 604 861
* 18 116
* 1 119
+ 863 864
+ 865 859
+ 117 866
+ 608 867
= 862 868
* 18 123
+ 857 870
+ 854 864
+ 871 872
+ 873 859
+ 127 874
+ 615 875
* 18 126
+ 877 858
+ 878 872
+ 879 859
+ 124 880
+ 620 881
= 876 882
imp 883 11
imp 869 884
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
imp 895 11
all 896
imp 897 11
+ 32 611
+ 37 899
+ 599 26
+ 37 901
+ 21 35
+ 37 903
* 902 904
+ 599 35
+ 28 906
+ 32 26
+ 28 908
* 907 909
+ 905 910
+ 611 21
+ 912 35
+ 42 913
+ 26 21
+ 915 35
+ 46 916
* 914 917
+ 611 32
+ 919 26
+ 46 920
+ 35 32
+ 922 26
+ 42 923
* 921 924
+ 918 925
+ 911 926
* 900 927
+ 21 611
+ 28 929
* 907 904
* 902 909
+ 931 932
* 921 917
* 914 924
+ 934 935
+ 933 936
* 930 937
+ 928 938
+ 26 599
+ 940 611
+ 42 941
* 902 917
* 907 924
+ 943 944
* 921 904
* 914 909
+ 946 947
+ 945 948
+ 949 926
* 942 950
+ 35 599
+ 952 611
+ 46 953
* 907 917
* 902 924
+ 955 956
* 914 904
* 921 909
+ 958 959
+ 957 960
+ 961 936
* 954 962
+ 951 963
+ 939 964
* 3 116
* 0 119
+ 966 967
* 6 126
* 8 123
+ 969 970
+ 968 971
+ 965 972
* 930 927
* 900 937
+ 974 975
* 954 950
* 942 962
+ 977 978
+ 976 979
* 0 116
* 3 119
+ 981 982
* 8 126
* 6 123
+ 984 985
+ 983 986
+ 980 987
= 973 988
* 900 950
* 930 962
+ 990 991
* 954 927
* 942 937
+ 993 994
+ 992 995
+ 996 964
* 3 126
* 0 123
+ 998 999
* 8 116
* 6 119
+ 1001 1002
+ 1000 1003
+ 1004 971
+ 997 1005
* 930 950
* 900 962
+ 1007 1008
* 942 927
* 954 937
+ 1010 1011
+ 1009 1012
+ 1013 979
* 0 126
* 3 123
+ 1015 1016
* 6 116
* 8 119
+ 1018 1019
+ 1017 1020
+ 1021 986
+ 1014 1022
= 1006 1023
imp 1024 11
imp 989 1025
imp 1026 11
imp 1027 11
imp 898 1028
imp 1029 11
imp 1030 11
imp 853 1031
imp 1032 11
imp 1033 11
imp 831 1034
imp 1035 11
imp 1036 11
imp 730 1037
imp 1038 11
imp 1039 11
imp 637 1040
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
imp 1051 11
all 1052
imp 1053 11
imp 598 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
imp 1083 1083
+ 313 1
+ 311 1
= 1085 1086
+ 318 1
+ 316 1
= 1088 1089
imp 1090 11
imp 1087 1091
imp 1092 11
imp 1093 11
+ 545 1
+ 536 18
= 1095 1096
+ 566 1
+ 556 1
= 1098 1099
imp 1100 11
imp 1097 1101
imp 1102 11
imp 1103 11
all 1104
imp 1105 11
imp 1106 11
all 1107
imp 1108 11
imp 1109 11
all 1110
imp 1111 11
imp 1112 11
all 1113
imp 1114 11
* 0 0
* 3 3
+ 1116 1117
* 8 6
* 6 8
+ 1119 1120
+ 1118 1121
+ 1122 19
* 3 0
* 0 3
+ 1124 1125
* 6 6
* 8 8
+ 1127 1128
+ 1126 1129
+ 1130 16
= 1123 1131
* 0 6
* 3 8
+ 1133 1134
* 6 0
* 8 3
+ 1136 1137
+ 1135 1138
+ 1139 1121
+ 1140 24
* 3 6
* 0 8
+ 1142 1143
* 8 0
* 6 3
+ 1145 1146
+ 1144 1147
+ 1148 1129
+ 1149 22
= 1141 1150
imp 1151 11
imp 1132 1152
imp 1153 11
* 16 0
* 19 3
+ 1155 1156
* 24 6
* 22 8
+ 1158 1159
+ 1157 1160
+ 1161 119
* 19 0
* 16 3
+ 1163 1164
* 22 6
* 24 8
+ 1166 1167
+ 1165 1168
+ 1169 116
= 1162 1170
* 16 6
* 19 8
+ 1172 1173
* 22 0
* 24 3
+ 1175 1176
+ 1174 1177
+ 1178 1160
+ 1179 123
* 19 6
* 16 8
+ 1181 1182
* 24 0
* 22 3
+ 1184 1185
+ 1183 1186
+ 1187 1168
+ 1188 126
= 1180 1189
imp 1190 11
imp 1171 1191
imp 1192 11
imp 1193 11
imp 1154 1194
imp 1195 11
imp 1196 11
all 1197
imp 1198 11
imp 1199 11
all 1200
imp 1201 11
imp 1202 11
all 1203
imp 1204 11
imp 1205 11
all 1206
imp 1207 11
+ 604 3
+ 608 0
= 1209 1210
+ 615 8
+ 620 6
= 1212 1213
imp 1214 11
imp 1211 1215
imp 1216 11
imp 1217 11
all 1218
imp 1219 11
imp 1220 11
all 1221
imp 1222 11
imp 1223 11
all 1224
imp 1225 11
imp 1226 11
all 1227
imp 1228 11
+ 481 385
+ 489 394
= 1230 1231
+ 499 405
+ 508 415
= 1233 1234
imp 1235 11
imp 1232 1236
imp 1237 11
imp 1238 11
imp 474 1239
imp 1240 11
imp 1241 11
all 1242
imp 1243 11
imp 1244 11
all 1245
imp 1246 11
imp 1247 11
all 1248
imp 1249 11
imp 1250 11
all 1251
imp 1252 11
* 116 37
* 119 28
+ 1254 1255
* 123 46
* 126 42
+ 1257 1258
+ 1256 1259
+ 1260 384
+ 1261 1
* 119 37
* 116 28
+ 1263 1264
* 126 46
* 123 42
+ 1266 1267
+ 1265 1268
+ 1269 393
+ 1270 18
= 1262 1271
* 116 46
* 119 42
+ 1273 1274
* 126 37
* 123 28
+ 1276 1277
+ 1275 1278
+ 1279 1259
+ 1280 404
+ 1281 1
* 119 46
* 116 42
+ 1283 1284
* 123 37
* 126 28
+ 1286 1287
+ 1285 1288
+ 1289 1268
+ 1290 414
+ 1291 1
= 1282 1292
imp 1293 11
imp 1272 1294
imp 1295 11
imp 1296 11
all 1297
imp 1298 11
imp 1299 11
all 1300
imp 1301 11
imp 1302 11
all 1303
imp 1304 11
imp 1305 11
all 1306
imp 1307 11
imp 1308 11
all 1309
imp 1310 11
imp 1311 11
all 1312
imp 1313 11
imp 1314 11
all 1315
imp 1316 11
imp 1317 11
all 1318
imp 1319 11
imp 115 11
* 1 93
* 18 91
+ 1322 1323
* 1 98
* 1 96
+ 1325 1326
+ 1324 1327
+ 65 1328
+ 604 1329
* 18 93
* 1 91
+ 1331 1332
+ 1333 1327
+ 67 1334
+ 608 1335
= 1330 1336
* 18 96
+ 1325 1338
+ 1322 1332
+ 1339 1340
+ 1341 1327
+ 70 1342
+ 615 1343
* 18 98
+ 1345 1326
+ 1346 1340
+ 1347 1327
+ 72 1348
+ 620 1349
= 1344 1350
imp 1351 11
imp 1337 1352
imp 1353 11
imp 1354 11
all 1355
imp 1356 11
imp 1357 11
all 1358
imp 1359 11
imp 1360 11
all 1361
imp 1362 11
imp 1363 11
all 1364
imp 1365 11
* 18 0
* 1 3
+ 1367 1368
* 1 6
* 1 8
+ 1370 1371
+ 1369 1372
+ 93 1373
* 1 0
+ 1375 1368
* 18 8
+ 1370 1377
+ 1376 1378
+ 93 1379
* 18 3
+ 1375 1381
* 18 6
+ 1383 1371
+ 1382 1384
+ 93 1385
* 1380 1386
+ 1376 1384
+ 91 1388
+ 1369 1378
+ 91 1390
* 1389 1391
+ 1387 1392
+ 1372 1382
+ 1394 1384
+ 96 1395
+ 1378 1382
+ 1397 1384
+ 98 1398
* 1396 1399
+ 1372 1369
+ 1401 1378
+ 98 1402
+ 1384 1369
+ 1404 1378
+ 96 1405
* 1403 1406
+ 1400 1407
+ 1393 1408
* 1374 1409
+ 1382 1372
+ 91 1411
* 1389 1386
* 1380 1391
+ 1413 1414
* 1403 1399
* 1396 1406
+ 1416 1417
+ 1415 1418
* 1412 1419
+ 1410 1420
+ 1378 1376
+ 1422 1372
+ 96 1423
* 1380 1399
* 1389 1406
+ 1425 1426
* 1403 1386
* 1396 1391
+ 1428 1429
+ 1427 1430
+ 1431 1408
* 1424 1432
+ 1384 1376
+ 1434 1372
+ 98 1435
* 1389 1399
* 1380 1406
+ 1437 1438
* 1396 1386
* 1403 1391
+ 1440 1441
+ 1439 1442
+ 1443 1418
* 1436 1444
+ 1433 1445
+ 1421 1446
* 385 16
* 394 19
+ 1448 1449
* 415 22
* 405 24
+ 1451 1452
+ 1450 1453
+ 1447 1454
* 1412 1409
* 1374 1419
+ 1456 1457
* 1436 1432
* 1424 1444
+ 1459 1460
+ 1458 1461
* 394 16
* 385 19
+ 1463 1464
* 405 22
* 415 24
+ 1466 1467
+ 1465 1468
+ 1462 1469
= 1455 1470
* 1374 1432
* 1412 1444
+ 1472 1473
* 1436 1409
* 1424 1419
+ 1475 1476
+ 1474 1477
+ 1478 1446
* 385 22
* 394 24
+ 1480 1481
* 405 16
* 415 19
+ 1483 1484
+ 1482 1485
+ 1486 1453
+ 1479 1487
* 1412 1432
* 1374 1444
+ 1489 1490
* 1424 1409
* 1436 1419
+ 1492 1493
+ 1491 1494
+ 1495 1461
* 394 22
* 385 24
+ 1497 1498
* 415 16
* 405 19
+ 1500 1501
+ 1499 1502
+ 1503 1468
+ 1496 1504
= 1488 1505
imp 1506 11
imp 1471 1507
imp 1508 11
imp 1509 11
imp 1366 1510
imp 1511 11
imp 1512 11
imp 1321 1513
imp 1514 11
imp 1515 11
imp 1320 1516
imp 1517 11
imp 1518 11
imp 1253 1519
imp 1520 11
imp 1521 11
imp 1229 1522
imp 1523 11
s 601
s 1525
s 1526
s 1527
s 1528
s 1529
* 1530 3
+ 1375 1531
* 1530 6
+ 1533 1371
+ 1532 1534
v n42
* 1 731
* 18 733
+ 1537 1538
* 1 736
* 1 738
+ 1540 1541
+ 1539 1542
+ 1536 1543
+ 1535 1544
* 1530 0
+ 1546 1368
* 1530 8
+ 1370 1548
+ 1547 1549
v n43
* 18 731
* 1 733
+ 1552 1553
+ 1554 1542
+ 1551 1555
+ 1550 1556
= 1545 1557
+ 1549 1532
+ 1559 1534
v n40
* 18 738
+ 1540 1562
+ 1537 1553
+ 1563 1564
+ 1565 1542
+ 1561 1566
+ 1560 1567
+ 1534 1547
+ 1569 1549
v n41
* 18 736
+ 1572 1541
+ 1573 1564
+ 1574 1542
+ 1571 1575
+ 1570 1576
= 1568 1577
imp 1578 11
imp 1558 1579
imp 1580 11
* 1 313
* 18 311
+ 1582 1583
* 1 318
* 18 316
+ 1585 1586
+ 1584 1587
+ 1564 1573
+ 1536 1589
+ 1588 1590
* 18 313
* 1 311
+ 1592 1593
* 18 318
* 1 316
+ 1595 1596
+ 1594 1597
+ 1564 1563
+ 1551 1599
+ 1598 1600
= 1591 1601
+ 1587 1594
+ 1603 1587
+ 1542 1539
+ 1605 1573
+ 1561 1606
+ 1604 1607
+ 1597 1584
+ 1609 1597
+ 1542 1554
+ 1611 1563
+ 1571 1612
+ 1610 1613
= 1608 1614
imp 1615 11
imp 1602 1616
imp 1617 11
* 1 394
* 18 385
+ 1619 1620
* 1 415
* 18 405
+ 1622 1623
+ 1621 1624
+ 1554 1563
+ 1536 1626
+ 1625 1627
* 18 394
* 1 385
+ 1629 1630
* 18 415
* 1 405
+ 1632 1633
+ 1631 1634
+ 1539 1573
+ 1551 1636
+ 1635 1637
= 1628 1638
+ 1624 1631
+ 1640 1624
+ 1573 1554
+ 1642 1563
+ 1561 1643
+ 1641 1644
+ 1634 1621
+ 1646 1634
+ 1563 1539
+ 1648 1573
+ 1571 1649
+ 1647 1650
= 1645 1651
imp 1652 11
imp 1639 1653
imp 1654 11
* 601 126
+ 1656 858
+ 872 1657
+ 1658 120
* 601 123
+ 857 1660
+ 872 1661
+ 1662 117
= 1659 1663
* 601 119
+ 854 1665
+ 859 1666
+ 1667 1657
+ 1668 127
* 601 116
+ 1670 864
+ 859 1671
+ 1672 1661
+ 1673 124
= 1669 1674
imp 1675 11
imp 1664 1676
imp 1677 11
* 394 394
* 385 385
+ 1679 1680
* 405 415
* 415 405
+ 1682 1683
+ 1681 1684
+ 1685 19
* 385 394
* 394 385
+ 1687 1688
* 415 415
* 405 405
+ 1690 1691
+ 1689 1692
+ 1693 16
= 1686 1694
* 394 415
* 385 405
+ 1696 1697
* 415 394
* 405 385
+ 1699 1700
+ 1698 1701
+ 1702 1684
+ 1703 24
* 385 415
* 394 405
+ 1705 1706
* 405 394
* 415 385
+ 1708 1709
+ 1707 1710
+ 1711 1692
+ 1712 22
= 1704 1713
imp 1714 11
imp 1695 1715
imp 1716 11
+ 748 119
+ 764 116
= 1718 1719
+ 783 123
+ 801 126
= 1721 1722
imp 1723 11
imp 1720 1724
imp 1725 11
imp 1726 11
imp 1717 1727
imp 1728 11
imp 1729 11
all 1730
imp 1731 11
imp 1732 11
all 1733
imp 1734 11
imp 1735 11
all 1736
imp 1737 11
imp 1738 11
all 1739
imp 1740 11
* 313 394
* 311 385
+ 1742 1743
* 316 415
* 318 405
+ 1745 1746
+ 1744 1747
* 0 1748
* 311 394
* 313 385
+ 1750 1751
* 318 415
* 316 405
+ 1753 1754
+ 1752 1755
* 3 1756
+ 1749 1757
* 313 415
* 311 405
+ 1759 1760
* 318 394
* 316 385
+ 1762 1763
+ 1761 1764
+ 1765 1747
* 8 1766
* 311 415
* 313 405
+ 1768 1769
* 316 394
* 318 385
+ 1771 1772
+ 1770 1773
+ 1774 1755
* 6 1775
+ 1767 1776
+ 1758 1777
* 28 16
* 37 19
+ 1779 1780
* 46 22
* 42 24
+ 1782 1783
+ 1781 1784
+ 1778 1785
* 3 1748
* 0 1756
+ 1787 1788
* 6 1766
* 8 1775
+ 1790 1791
+ 1789 1792
* 37 16
* 28 19
+ 1794 1795
* 42 22
* 46 24
+ 1797 1798
+ 1796 1799
+ 1793 1800
= 1786 1801
* 0 1766
* 3 1775
+ 1803 1804
* 6 1748
* 8 1756
+ 1806 1807
+ 1805 1808
+ 1809 1777
* 28 22
* 37 24
+ 1811 1812
* 42 16
* 46 19
+ 1814 1815
+ 1813 1816
+ 1817 1784
+ 1810 1818
* 3 1766
* 0 1775
+ 1820 1821
* 8 1748
* 6 1756
+ 1823 1824
+ 1822 1825
+ 1826 1792
* 37 22
* 28 24
+ 1828 1829
* 46 16
* 42 19
+ 1831 1832
+ 1830 1833
+ 1834 1799
+ 1827 1835
= 1819 1836
imp 1837 11
imp 1802 1838
imp 1839 11
+ 27 3
+ 36 0
= 1841 1842
+ 41 8
+ 45 6
= 1844 1845
imp 1846 11
imp 1843 1847
imp 1848 11
imp 1849 11
all 1850
imp 1851 11
imp 1852 11
all 1853
imp 1854 11
imp 1855 11
all 1856
imp 1857 11
imp 1858 11
all 1859
imp 1860 11
imp 1861 11
+ 27 311
+ 36 313
= 1863 1864
+ 41 316
+ 45 318
= 1866 1867
imp 1868 11
imp 1865 1869
imp 1870 11
imp 1871 11
all 1872
imp 1873 11
imp 1874 11
all 1875
imp 1876 11
imp 1877 11
all 1878
imp 1879 11
imp 1880 11
all 1881
imp 1882 11
imp 1883 11
* 116 67
* 119 65
+ 1885 1886
* 123 72
* 126 70
+ 1888 1889
+ 1887 1890
+ 1891 481
+ 1892 1
* 119 67
* 116 65
+ 1894 1895
* 126 72
* 123 70
+ 1897 1898
+ 1896 1899
+ 1900 489
+ 1901 18
= 1893 1902
* 116 72
* 119 70
+ 1904 1905
* 126 67
* 123 65
+ 1907 1908
+ 1906 1909
+ 1910 1890
+ 1911 499
+ 1912 1
* 119 72
* 116 70
+ 1914 1915
* 123 67
* 126 65
+ 1917 1918
+ 1916 1919
+ 1920 1899
+ 1921 508
+ 1922 1
= 1913 1923
imp 1924 11
imp 1903 1925
imp 1926 11
imp 1927 11
all 1928
imp 1929 11
imp 1930 11
all 1931
imp 1932 11
imp 1933 11
all 1934
imp 1935 11
imp 1936 11
all 1937
imp 1938 11
imp 1939 11
all 1940
imp 1941 11
imp 1942 11
all 1943
imp 1944 11
imp 1945 11
all 1946
imp 1947 11
imp 1948 11
all 1949
imp 1950 11
+ 1891 1161
+ 1952 1
+ 1900 1169
+ 1954 18
= 1953 1955
+ 1911 1179
+ 1957 1
+ 1921 1188
+ 1959 1
= 1958 1960
imp 1961 11
imp 1956 1962
imp 1963 11
imp 1964 11
all 1965
imp 1966 11
imp 1967 11
all 1968
imp 1969 11
imp 1970 11
all 1971
imp 1972 11
imp 1973 11
all 1974
imp 1975 11
imp 1976 11
all 1977
imp 1978 11
imp 1979 11
all 1980
imp 1981 11
imp 1982 11
all 1983
imp 1984 11
imp 1985 11
all 1986
imp 1987 11
* 116 93
* 119 91
+ 1989 1990
* 123 98
* 126 96
+ 1992 1993
+ 1991 1994
+ 1995 1161
+ 1996 1
* 119 93
* 116 91
+ 1998 1999
* 126 98
* 123 96
+ 2001 2002
+ 2000 2003
+ 2004 1169
+ 2005 18
= 1997 2006
* 116 98
* 119 96
+ 2008 2009
* 126 93
* 123 91
+ 2011 2012
+ 2010 2013
+ 2014 1994
+ 2015 1179
+ 2016 1
* 119 98
* 116 96
+ 2018 2019
* 123 93
* 126 91
+ 2021 2022
+ 2020 2023
+ 2024 2003
+ 2025 1188
+ 2026 1
= 2017 2027
imp 2028 11
imp 2007 2029
imp 2030 11
imp 2031 11
all 2032
imp 2033 11
imp 2034 11
all 2035
imp 2036 11
imp 2037 11
all 2038
imp 2039 11
imp 2040 11
all 2041
imp 2042 11
imp 2043 11
all 2044
imp 2045 11
imp 2046 11
all 2047
imp 2048 11
imp 2049 11
all 2050
imp 2051 11
imp 2052 11
all 2053
imp 2054 11
+ 394 1
+ 385 1
= 2056 2057
+ 415 1
+ 405 1
= 2059 2060
imp 2061 11
imp 2058 2062
imp 2063 11
imp 2064 11
imp 2065 11
imp 1094 2066
imp 2067 11
imp 2068 11
imp 15 2069
imp 2070 11
imp 2071 11
imp 2055 2072
imp 2073 11
imp 2074 11
imp 1988 2075
imp 2076 11
imp 2077 11
imp 1951 2078
imp 2079 11
imp 2080 11
imp 1884 2081
imp 2082 11
imp 2083 11
imp 1862 2084
imp 2085 11
imp 2086 11
imp 1840 2087
imp 2088 11
imp 2089 11
imp 1741 2090
imp 2091 11
imp 2092 11
imp 1678 2093
imp 2094 11
imp 2095 11
imp 1655 2096
imp 2097 11
imp 2098 11
imp 1618 2099
imp 2100 11
imp 2101 11
imp 1581 2102
imp 2103 11
imp 2104 11
all 2105
imp 2106 11
imp 2107 11
all 2108
imp 2109 11
imp 2110 11
all 2111
imp 2112 11
imp 2113 11
all 2114
imp 2115 11
imp 2116 11
all 2117
imp 2118 11
imp 2119 11
all 2120
imp 2121 11
imp 2122 11
all 2123
imp 2124 11
imp 2125 11
all 2126
imp 2127 11
imp 2128 11
all 2129
imp 2130 11
imp 2131 11
all 2132
imp 2133 11
imp 2134 11
all 2135
imp 2136 11
imp 2137 11
all 2138
imp 2139 11
imp 2140 11
all 2141
imp 2142 11
imp 2143 11
all 2144
imp 2145 11
imp 2146 11
all 2147
imp 2148 11
imp 2149 11
all 2150
imp 2151 11
imp 2152 11
all 2153
imp 2154 11
imp 2155 11
all 2156
imp 2157 11
imp 2158 11
all 2159
imp 2160 11
imp 2161 11
all 2162
imp 2163 11
imp 1524 2164
imp 1208 2165
imp 1115 2166
imp 1094 2167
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
all 2179
all 2180
all 2181
all 2182
all 2183
all 2184
all 2185
all 2186
all 2187
all 2188
all 2189
all 2190
all 2191
imp 2192 2192
+ 96 1
= 2194 2
= 4 7
imp 2196 11
imp 2195 2197
imp 2198 11
imp 2199 11
+ 27 37
+ 36 127
= 2201 2202
+ 41 46
+ 45 28
= 2204 2205
imp 2206 11
imp 2203 2207
imp 2208 11
imp 2209 11
all 2210
imp 2211 11
imp 2212 11
all 2213
imp 2214 11
imp 2215 11
all 2216
imp 2217 11
imp 2218 11
all 2219
imp 2220 11
imp 2221 11
+ 27 67
+ 36 42
= 2223 2224
+ 41 72
+ 45 65
= 2226 2227
imp 2228 11
imp 2225 2229
imp 2230 11
imp 2231 11
all 2232
imp 2233 11
imp 2234 11
all 2235
imp 2236 11
imp 2237 11
all 2238
imp 2239 11
imp 2240 11
all 2241
imp 2242 11
imp 2243 11
+ 27 93
+ 36 70
= 2245 2246
+ 41 98
+ 45 91
= 2248 2249
imp 2250 11
imp 2247 2251
imp 2252 11
imp 2253 11
all 2254
imp 2255 11
imp 2256 11
all 2257
imp 2258 11
imp 2259 11
all 2260
imp 2261 11
imp 2262 11
all 2263
imp 2264 11
+ 787 140
+ 161 143
+ 2266 2267
* 16 127
+ 2269 147
+ 169 150
+ 2270 2271
+ 2268 2272
+ 2273 1
+ 769 118
+ 179 125
+ 2275 2276
* 19 127
+ 2278 131
+ 187 134
+ 2279 2280
+ 2277 2281
+ 2282 18
= 2274 2283
+ 141 175
+ 739 178
+ 2285 2286
+ 2287 2267
+ 148 183
* 22 127
+ 2290 186
+ 2289 2291
+ 2292 2271
+ 2288 2293
+ 2294 1
+ 121 157
+ 755 160
+ 2296 2297
+ 2298 2276
+ 132 165
* 24 127
+ 2301 168
+ 2300 2302
+ 2303 2280
+ 2299 2304
+ 2305 1
= 2295 2306
imp 2307 11
imp 2284 2308
imp 2309 11
imp 2310 11
all 2311
imp 2312 11
imp 2313 11
all 2314
imp 2315 11
imp 2316 11
all 2317
imp 2318 11
imp 2319 11
all 2320
imp 2321 11
imp 2322 11
all 2323
imp 2324 11
imp 2325 11
all 2326
imp 2327 11
imp 2328 11
all 2329
imp 2330 11
imp 2331 11
all 2332
imp 2333 11
* 96 16
+ 2335 230
+ 232 239
+ 2336 2337
+ 2338 1
* 96 19
+ 221 2340
+ 247 225
+ 2341 2342
+ 2343 18
= 2339 2344
* 96 22
+ 2346 248
+ 229 251
+ 2347 2348
+ 2349 2337
+ 2350 1
* 96 24
+ 238 2352
+ 241 222
+ 2353 2354
+ 2355 2342
+ 2356 1
= 2351 2357
imp 2358 11
imp 2345 2359
imp 2360 11
imp 2361 11
all 2362
imp 2363 11
imp 2364 11
all 2365
imp 2366 11
imp 2367 11
all 2368
imp 2369 11
imp 2370 11
all 2371
imp 2372 11
* 127 127
+ 2374 272
+ 302 298
+ 2375 2376
+ 2377 19
* 37 127
* 127 37
+ 2379 2380
+ 273 283
+ 2381 2382
+ 2383 16
= 2378 2384
* 127 28
+ 2386 289
* 28 127
+ 2388 292
+ 2387 2389
+ 2390 2376
+ 2391 24
* 127 46
+ 281 2393
* 46 127
+ 2395 280
+ 2394 2396
+ 2397 2382
+ 2398 22
= 2392 2399
imp 2400 11
imp 2385 2401
imp 2402 11
+ 2272 313
+ 2281 8
= 2404 2405
+ 2293 318
+ 2304 311
= 2407 2408
imp 2409 11
imp 2406 2410
imp 2411 11
imp 2412 11
imp 2403 2413
imp 2414 11
imp 2415 11
all 2416
imp 2417 11
imp 2418 11
all 2419
imp 2420 11
imp 2421 11
all 2422
imp 2423 11
imp 2424 11
all 2425
imp 2426 11
+ 284 339
+ 369 365
+ 2428 2429
+ 2430 19
* 67 42
* 42 67
+ 2432 2433
+ 340 350
+ 2434 2435
+ 2436 16
= 2431 2437
* 42 65
+ 2439 356
* 65 42
+ 2441 359
+ 2440 2442
+ 2443 2429
+ 2444 24
* 42 72
+ 348 2446
* 72 42
+ 2448 347
+ 2447 2449
+ 2450 2435
+ 2451 22
= 2445 2452
imp 2453 11
imp 2438 2454
imp 2455 11
+ 184 387
+ 401 390
+ 2457 2458
+ 2459 394
+ 166 378
+ 411 381
+ 2461 2462
+ 2463 316
= 2460 2464
+ 388 407
+ 135 410
+ 2466 2467
+ 2468 2458
+ 2469 415
+ 379 397
+ 151 400
+ 2471 2472
+ 2473 2462
+ 2474 385
= 2470 2475
imp 2476 11
imp 2465 2477
imp 2478 11
imp 2479 11
imp 2456 2480
imp 2481 11
imp 2482 11
all 2483
imp 2484 11
imp 2485 11
all 2486
imp 2487 11
imp 2488 11
all 2489
imp 2490 11
imp 2491 11
all 2492
imp 2493 11
+ 351 436
+ 466 462
+ 2495 2496
+ 2497 19
* 93 70
* 70 93
+ 2499 2500
+ 437 447
+ 2501 2502
+ 2503 16
= 2498 2504
* 70 91
+ 2506 453
* 91 70
+ 2508 456
+ 2507 2509
+ 2510 2496
+ 2511 24
* 70 98
+ 445 2513
* 98 70
+ 2515 444
+ 2514 2516
+ 2517 2502
+ 2518 22
= 2512 2519
imp 2520 11
imp 2505 2521
imp 2522 11
+ 408 483
+ 496 486
+ 2524 2525
+ 2526 116
+ 398 475
+ 505 478
+ 2528 2529
+ 2530 405
= 2527 2531
+ 484 501
+ 382 504
+ 2533 2534
+ 2535 2525
+ 2536 123
+ 476 492
+ 391 495
+ 2538 2539
+ 2540 2529
+ 2541 119
= 2537 2542
imp 2543 11
imp 2532 2544
imp 2545 11
imp 2546 11
imp 2523 2547
imp 2548 11
imp 2549 11
all 2550
imp 2551 11
imp 2552 11
all 2553
imp 2554 11
imp 2555 11
all 2556
imp 2557 11
imp 2558 11
all 2559
imp 2560 11
+ 316 405
* 313 123
+ 2563 250
+ 540 543
+ 2564 2565
+ 2562 2566
+ 970 539
+ 553 560
+ 2568 2569
+ 529 2570
= 2567 2571
+ 531 233
* 318 123
+ 2574 530
+ 2573 2575
+ 2576 2565
+ 538 2577
+ 242 550
* 311 123
+ 2580 562
+ 2579 2581
+ 2582 2569
+ 548 2583
= 2578 2584
imp 2585 11
imp 2572 2586
imp 2587 11
imp 2588 11
imp 2561 2589
imp 2590 11
imp 2591 11
imp 2494 2592
imp 2593 11
imp 2594 11
imp 2427 2595
imp 2596 11
imp 2597 11
imp 2373 2598
imp 2599 11
imp 2600 11
imp 2334 2601
imp 2602 11
imp 2603 11
imp 2265 2604
imp 2605 11
imp 2606 11
imp 2244 2607
imp 2608 11
imp 2609 11
imp 2222 2610
imp 2611 11
imp 2612 11
imp 2200 2613
imp 2614 11
+ 604 67
+ 608 42
= 2616 2617
+ 615 72
+ 620 65
= 2619 2620
imp 2621 11
imp 2618 2622
imp 2623 11
imp 2624 11
all 2625
imp 2626 11
imp 2627 11
all 2628
imp 2629 11
imp 2630 11
all 2631
imp 2632 11
imp 2633 11
all 2634
imp 2635 11
+ 683 313
+ 691 8
= 2637 2638
+ 701 318
+ 710 311
= 2640 2641
imp 2642 11
imp 2639 2643
imp 2644 11
imp 2645 11
imp 676 2646
imp 2647 11
imp 2648 11
all 2649
imp 2650 11
imp 2651 11
all 2652
imp 2653 11
imp 2654 11
all 2655
imp 2656 11
imp 2657 11
all 2658
imp 2659 11
* 116 1561
+ 2661 751
+ 772 754
+ 2662 2663
+ 2664 748
+ 2665 1
* 119 1561
+ 2667 732
+ 790 737
+ 2668 2669
+ 2670 764
+ 2671 18
= 2666 2672
+ 752 786
* 126 1561
+ 2675 789
+ 2674 2676
+ 2677 2663
+ 2678 783
+ 2679 1
+ 734 768
* 123 1561
+ 2682 771
+ 2681 2683
+ 2684 2669
+ 2685 801
+ 2686 1
= 2680 2687
imp 2688 11
imp 2673 2689
imp 2690 11
imp 2691 11
all 2692
imp 2693 11
imp 2694 11
all 2695
imp 2696 11
imp 2697 11
all 2698
imp 2699 11
imp 2700 11
all 2701
imp 2702 11
imp 2703 11
all 2704
imp 2705 11
imp 2706 11
all 2707
imp 2708 11
imp 2709 11
all 2710
imp 2711 11
imp 2712 11
all 2713
imp 2714 11
+ 117 860
+ 604 2716
+ 738 866
+ 608 2718
= 2717 2719
+ 124 874
+ 615 2721
+ 120 880
+ 620 2723
= 2722 2724
imp 2725 11
imp 2720 2726
imp 2727 11
imp 2728 11
all 2729
imp 2730 11
imp 2731 11
all 2732
imp 2733 11
imp 2734 11
all 2735
imp 2736 11
imp 2737 11
all 2738
imp 2739 11
+ 127 899
+ 127 901
+ 127 903
* 2742 2743
+ 37 906
+ 37 908
* 2745 2746
+ 2744 2747
+ 46 913
+ 28 916
* 2749 2750
+ 28 920
+ 46 923
* 2752 2753
+ 2751 2754
+ 2748 2755
* 2741 2756
+ 37 929
* 2745 2743
* 2742 2746
+ 2759 2760
* 2752 2750
* 2749 2753
+ 2762 2763
+ 2761 2764
* 2758 2765
+ 2757 2766
+ 46 941
* 2742 2750
* 2745 2753
+ 2769 2770
* 2752 2743
* 2749 2746
+ 2772 2773
+ 2771 2774
+ 2775 2755
* 2768 2776
+ 28 953
* 2745 2750
* 2742 2753
+ 2779 2780
* 2749 2743
* 2752 2746
+ 2782 2783
+ 2781 2784
+ 2785 2764
* 2778 2786
+ 2777 2787
+ 2767 2788
* 0 405
* 96 116
+ 2790 2791
+ 982 985
+ 2792 2793
+ 2789 2794
* 2758 2756
* 2741 2765
+ 2796 2797
* 2778 2776
* 2768 2786
+ 2799 2800
+ 2798 2801
* 96 405
+ 2803 981
+ 1002 1016
+ 2804 2805
+ 2802 2806
= 2795 2807
* 2741 2776
* 2758 2786
+ 2809 2810
* 2778 2756
* 2768 2765
+ 2812 2813
+ 2811 2814
+ 2815 2788
* 96 123
+ 967 2817
* 6 405
+ 2819 966
+ 2818 2820
+ 2821 2793
+ 2816 2822
* 2758 2776
* 2741 2786
+ 2824 2825
* 2768 2756
* 2778 2765
+ 2827 2828
+ 2826 2829
+ 2830 2801
* 96 119
+ 2832 999
* 3 405
+ 2834 1018
+ 2833 2835
+ 2836 2805
+ 2831 2837
= 2823 2838
imp 2839 11
imp 2808 2840
imp 2841 11
imp 2842 11
imp 2740 2843
imp 2844 11
imp 2845 11
imp 853 2846
imp 2847 11
imp 2848 11
imp 2715 2849
imp 2850 11
imp 2851 11
imp 2660 2852
imp 2853 11
imp 2854 11
imp 2636 2855
imp 2856 11
imp 2857 11
all 2858
imp 2859 11
imp 2860 11
all 2861
imp 2862 11
imp 2863 11
all 2864
imp 2865 11
imp 2866 11
all 2867
imp 2868 11
imp 2615 2869
+ 98 1
= 2871 2194
imp 5 11
imp 2872 2873
imp 2874 11
imp 2875 11
+ 27 127
+ 36 124
= 2877 2878
+ 41 28
+ 45 37
= 2880 2881
imp 2882 11
imp 2879 2883
imp 2884 11
imp 2885 11
all 2886
imp 2887 11
imp 2888 11
all 2889
imp 2890 11
imp 2891 11
all 2892
imp 2893 11
imp 2894 11
all 2895
imp 2896 11
imp 2897 11
+ 27 42
+ 36 46
= 2899 2900
+ 41 65
+ 45 67
= 2902 2903
imp 2904 11
imp 2901 2905
imp 2906 11
imp 2907 11
all 2908
imp 2909 11
imp 2910 11
all 2911
imp 2912 11
imp 2913 11
all 2914
imp 2915 11
imp 2916 11
all 2917
imp 2918 11
imp 2919 11
+ 27 70
+ 36 72
= 2921 2922
+ 41 91
+ 45 93
= 2924 2925
imp 2926 11
imp 2923 2927
imp 2928 11
imp 2929 11
all 2930
imp 2931 11
imp 2932 11
all 2933
imp 2934 11
imp 2935 11
all 2936
imp 2937 11
imp 2938 11
all 2939
imp 2940 11
+ 770 180
* 16 124
+ 2943 2278
+ 2944 188
+ 2942 2945
+ 2946 1
+ 788 162
* 19 124
+ 2949 2269
+ 2950 170
+ 2948 2951
+ 2952 18
= 2947 2953
+ 122 756
+ 2955 180
* 22 124
+ 2957 2301
+ 133 2958
+ 2959 188
+ 2956 2960
+ 2961 1
+ 142 740
+ 2963 162
* 24 124
+ 2965 2290
+ 149 2966
+ 2967 170
+ 2964 2968
+ 2969 1
= 2962 2970
imp 2971 11
imp 2954 2972
imp 2973 11
imp 2974 11
all 2975
imp 2976 11
imp 2977 11
all 2978
imp 2979 11
imp 2980 11
all 2981
imp 2982 11
imp 2983 11
all 2984
imp 2985 11
imp 2986 11
all 2987
imp 2988 11
imp 2989 11
all 2990
imp 2991 11
imp 2992 11
all 2993
imp 2994 11
imp 2995 11
all 2996
imp 2997 11
* 98 16
+ 2999 2340
+ 3000 249
+ 3001 1
* 98 19
+ 2335 3003
+ 3004 240
+ 3005 18
= 3002 3006
* 98 22
+ 3008 2352
+ 3009 223
+ 3010 249
+ 3011 1
* 98 24
+ 2346 3013
+ 3014 231
+ 3015 240
+ 3016 1
= 3012 3017
imp 3018 11
imp 3007 3019
imp 3020 11
imp 3021 11
all 3022
imp 3023 11
imp 3024 11
all 3025
imp 3026 11
imp 3027 11
all 3028
imp 3029 11
imp 3030 11
all 3031
imp 3032 11
* 124 124
+ 3034 2374
+ 3035 282
+ 3036 19
* 127 124
* 124 127
+ 3038 3039
+ 3040 274
+ 3041 16
= 3037 3042
* 124 37
+ 3044 2386
* 37 124
+ 3046 2388
+ 3045 3047
+ 3048 282
+ 3049 24
* 124 28
+ 2380 3051
* 28 124
+ 3053 2379
+ 3052 3054
+ 3055 274
+ 3056 22
= 3050 3057
imp 3058 11
imp 3043 3059
imp 3060 11
+ 2945 8
+ 2951 6
= 3062 3063
+ 2960 311
+ 2968 313
= 3065 3066
imp 3067 11
imp 3064 3068
imp 3069 11
imp 3070 11
imp 3061 3071
imp 3072 11
imp 3073 11
all 3074
imp 3075 11
imp 3076 11
all 3077
imp 3078 11
imp 3079 11
all 3080
imp 3081 11
imp 3082 11
all 3083
imp 3084 11
+ 285 349
+ 3086 19
+ 277 341
+ 3088 16
= 3087 3089
* 46 67
+ 3091 2439
* 67 46
+ 3093 2441
+ 3092 3094
+ 3095 349
+ 3096 24
* 46 65
+ 2433 3098
* 65 46
+ 3100 2432
+ 3099 3101
+ 3102 341
+ 3103 22
= 3097 3104
imp 3105 11
imp 3090 3106
imp 3107 11
+ 167 412
+ 3109 316
+ 185 402
+ 3111 318
= 3110 3112
+ 380 152
+ 3114 412
+ 3115 385
+ 389 136
+ 3117 402
+ 3118 394
= 3116 3119
imp 3120 11
imp 3113 3121
imp 3122 11
imp 3123 11
imp 3108 3124
imp 3125 11
imp 3126 11
all 3127
imp 3128 11
imp 3129 11
all 3130
imp 3131 11
imp 3132 11
all 3133
imp 3134 11
imp 3135 11
all 3136
imp 3137 11
+ 352 446
+ 3139 19
+ 344 438
+ 3141 16
= 3140 3142
* 72 93
+ 3144 2506
* 93 72
+ 3146 2508
+ 3145 3147
+ 3148 446
+ 3149 24
* 72 91
+ 2500 3151
* 91 72
+ 3153 2499
+ 3152 3154
+ 3155 438
+ 3156 22
= 3150 3157
imp 3158 11
imp 3143 3159
imp 3160 11
+ 399 506
+ 3162 405
+ 409 497
+ 3164 415
= 3163 3165
+ 477 392
+ 3167 506
+ 3168 123
+ 485 383
+ 3170 497
+ 3171 126
= 3169 3172
imp 3173 11
imp 3166 3174
imp 3175 11
imp 3176 11
imp 3161 3177
imp 3178 11
imp 3179 11
all 3180
imp 3181 11
imp 3182 11
all 3183
imp 3184 11
imp 3185 11
all 3186
imp 3187 11
imp 3188 11
all 3189
imp 3190 11
+ 318 415
+ 986 561
+ 3192 3193
+ 971 551
+ 2562 3195
= 3194 3196
* 311 126
+ 3198 2563
+ 226 3199
+ 3200 561
+ 529 3201
* 313 126
+ 3203 2580
+ 234 3204
+ 3205 551
+ 538 3206
= 3202 3207
imp 3208 11
imp 3197 3209
imp 3210 11
imp 3211 11
imp 3191 3212
imp 3213 11
imp 3214 11
imp 3138 3215
imp 3216 11
imp 3217 11
imp 3085 3218
imp 3219 11
imp 3220 11
imp 3033 3221
imp 3222 11
imp 3223 11
imp 2998 3224
imp 3225 11
imp 3226 11
imp 2941 3227
imp 3228 11
imp 3229 11
imp 2920 3230
imp 3231 11
imp 3232 11
imp 2898 3233
imp 3234 11
imp 3235 11
imp 2876 3236
imp 3237 11
+ 604 42
+ 608 46
= 3239 3240
+ 615 65
+ 620 67
= 3242 3243
imp 3244 11
imp 3241 3245
imp 3246 11
imp 3247 11
all 3248
imp 3249 11
imp 3250 11
all 3251
imp 3252 11
imp 3253 11
all 3254
imp 3255 11
imp 3256 11
all 3257
imp 3258 11
+ 683 8
+ 691 6
= 3260 3261
+ 701 311
+ 710 313
= 3263 3264
imp 3265 11
imp 3262 3266
imp 3267 11
imp 3268 11
imp 676 3269
imp 3270 11
imp 3271 11
all 3272
imp 3273 11
imp 3274 11
all 3275
imp 3276 11
imp 3277 11
all 3278
imp 3279 11
imp 3280 11
all 3281
imp 3282 11
* 116 1571
+ 3284 2667
+ 3285 791
+ 3286 748
+ 3287 1
* 119 1571
+ 3289 2661
+ 3290 773
+ 3291 764
+ 3292 18
= 3288 3293
* 126 1571
+ 3295 2682
+ 735 3296
+ 3297 791
+ 3298 783
+ 3299 1
* 123 1571
+ 3301 2675
+ 753 3302
+ 3303 773
+ 3304 801
+ 3305 1
= 3300 3306
imp 3307 11
imp 3294 3308
imp 3309 11
imp 3310 11
all 3311
imp 3312 11
imp 3313 11
all 3314
imp 3315 11
imp 3316 11
all 3317
imp 3318 11
imp 3319 11
all 3320
imp 3321 11
imp 3322 11
all 3323
imp 3324 11
imp 3325 11
all 3326
imp 3327 11
imp 3328 11
all 3329
imp 3330 11
imp 3331 11
all 3332
imp 3333 11
+ 738 860
+ 604 3335
+ 736 866
+ 608 3337
= 3336 3338
+ 120 874
+ 615 3340
+ 117 880
+ 620 3342
= 3341 3343
imp 3344 11
imp 3339 3345
imp 3346 11
imp 3347 11
all 3348
imp 3349 11
imp 3350 11
all 3351
imp 3352 11
imp 3353 11
all 3354
imp 3355 11
imp 3356 11
all 3357
imp 3358 11
+ 124 899
+ 124 901
+ 124 903
* 3361 3362
+ 127 906
+ 127 908
* 3364 3365
+ 3363 3366
+ 28 913
+ 37 916
* 3368 3369
+ 37 920
+ 28 923
* 3371 3372
+ 3370 3373
+ 3367 3374
* 3360 3375
+ 127 929
* 3364 3362
* 3361 3365
+ 3378 3379
* 3371 3369
* 3368 3372
+ 3381 3382
+ 3380 3383
* 3377 3384
+ 3376 3385
+ 28 941
* 3361 3369
* 3364 3372
+ 3388 3389
* 3371 3362
* 3368 3365
+ 3391 3392
+ 3390 3393
+ 3394 3374
* 3387 3395
+ 37 953
* 3364 3369
* 3361 3372
+ 3398 3399
* 3368 3362
* 3371 3365
+ 3401 3402
+ 3400 3403
+ 3404 3383
* 3397 3405
+ 3396 3406
+ 3386 3407
* 96 415
* 98 405
+ 3409 3410
+ 3411 1017
+ 3408 3412
* 3377 3375
* 3360 3384
+ 3414 3415
* 3397 3395
* 3387 3405
+ 3417 3418
+ 3416 3419
* 98 415
+ 3421 2803
+ 3422 1000
+ 3420 3423
= 3413 3424
* 3360 3395
* 3377 3405
+ 3426 3427
* 3397 3375
* 3387 3384
+ 3429 3430
+ 3428 3431
+ 3432 3407
* 96 126
* 98 123
+ 3434 3435
* 3 415
+ 3437 2790
+ 3436 3438
+ 3439 1017
+ 3433 3440
* 3377 3395
* 3360 3405
+ 3442 3443
* 3387 3375
* 3397 3384
+ 3445 3446
+ 3444 3447
+ 3448 3419
* 98 126
+ 3450 2817
* 0 415
+ 3452 2834
+ 3451 3453
+ 3454 1000
+ 3449 3455
= 3441 3456
imp 3457 11
imp 3425 3458
imp 3459 11
imp 3460 11
imp 3359 3461
imp 3462 11
imp 3463 11
imp 853 3464
imp 3465 11
imp 3466 11
imp 3334 3467
imp 3468 11
imp 3469 11
imp 3283 3470
imp 3471 11
imp 3472 11
imp 3259 3473
imp 3474 11
imp 3475 11
all 3476
imp 3477 11
imp 3478 11
all 3479
imp 3480 11
imp 3481 11
all 3482
imp 3483 11
imp 3484 11
all 3485
imp 3486 11
imp 3238 3487
all 3488
+ 91 1
= 3490 2871
imp 2195 11
imp 3491 3492
imp 3493 11
imp 3494 11
+ 27 124
+ 36 120
= 3496 3497
+ 41 37
+ 45 127
= 3499 3500
imp 3501 11
imp 3498 3502
imp 3503 11
imp 3504 11
all 3505
imp 3506 11
imp 3507 11
all 3508
imp 3509 11
imp 3510 11
all 3511
imp 3512 11
imp 3513 11
all 3514
imp 3515 11
imp 3516 11
+ 27 46
+ 36 28
= 3518 3519
+ 41 67
+ 45 42
= 3521 3522
imp 3523 11
imp 3520 3524
imp 3525 11
imp 3526 11
all 3527
imp 3528 11
imp 3529 11
all 3530
imp 3531 11
imp 3532 11
all 3533
imp 3534 11
imp 3535 11
all 3536
imp 3537 11
imp 3538 11
+ 27 72
+ 36 65
= 3540 3541
+ 41 93
+ 45 70
= 3543 3544
imp 3545 11
imp 3542 3546
imp 3547 11
imp 3548 11
all 3549
imp 3550 11
imp 3551 11
all 3552
imp 3553 11
imp 3554 11
all 3555
imp 3556 11
imp 3557 11
all 3558
imp 3559 11
+ 2674 2297
* 16 120
+ 3562 2949
+ 3563 2302
+ 3561 3564
+ 3565 1
+ 2681 2286
* 19 120
+ 3568 2943
+ 3569 2291
+ 3567 3570
+ 3571 18
= 3566 3572
+ 2266 2669
+ 3574 2297
* 22 120
+ 3576 2965
+ 2270 3577
+ 3578 2302
+ 3575 3579
+ 3580 1
+ 2275 2663
+ 3582 2286
* 24 120
+ 3584 2957
+ 2279 3585
+ 3586 2291
+ 3583 3587
+ 3588 1
= 3581 3589
imp 3590 11
imp 3573 3591
imp 3592 11
imp 3593 11
all 3594
imp 3595 11
imp 3596 11
all 3597
imp 3598 11
imp 3599 11
all 3600
imp 3601 11
imp 3602 11
all 3603
imp 3604 11
imp 3605 11
all 3606
imp 3607 11
imp 3608 11
all 3609
imp 3610 11
imp 3611 11
all 3612
imp 3613 11
imp 3614 11
all 3615
imp 3616 11
* 91 16
+ 3618 3003
+ 3619 2353
+ 3620 1
* 91 19
+ 2999 3622
+ 3623 2347
+ 3624 18
= 3621 3625
* 91 22
+ 3627 3013
+ 3628 2336
+ 3629 2353
+ 3630 1
* 91 24
+ 3008 3632
+ 3633 2341
+ 3634 2347
+ 3635 1
= 3631 3636
imp 3637 11
imp 3626 3638
imp 3639 11
imp 3640 11
all 3641
imp 3642 11
imp 3643 11
all 3644
imp 3645 11
imp 3646 11
all 3647
imp 3648 11
imp 3649 11
all 3650
imp 3651 11
* 120 120
+ 3653 3034
+ 3654 2381
+ 3655 19
* 124 120
* 120 124
+ 3657 3658
+ 3659 2375
+ 3660 16
= 3656 3661
* 120 127
+ 3663 3044
* 127 120
+ 3665 3046
+ 3664 3666
+ 3667 2381
+ 3668 24
* 120 37
+ 3039 3670
* 37 120
+ 3672 3038
+ 3671 3673
+ 3674 2375
+ 3675 22
= 3669 3676
imp 3677 11
imp 3662 3678
imp 3679 11
+ 3564 6
+ 3570 3
= 3681 3682
+ 3579 313
+ 3587 8
= 3684 3685
imp 3686 11
imp 3683 3687
imp 3688 11
imp 3689 11
imp 3680 3690
imp 3691 11
imp 3692 11
all 3693
imp 3694 11
imp 3695 11
all 3696
imp 3697 11
imp 3698 11
all 3699
imp 3700 11
imp 3701 11
all 3702
imp 3703 11
+ 2382 2434
+ 3705 19
+ 2376 2428
+ 3707 16
= 3706 3708
+ 290 3091
+ 293 3093
+ 3710 3711
+ 3712 2434
+ 3713 24
* 28 67
+ 276 3715
* 67 28
+ 3717 275
+ 3716 3718
+ 3719 2428
+ 3720 22
= 3714 3721
imp 3722 11
imp 3709 3723
imp 3724 11
+ 2289 2472
+ 3726 318
+ 2300 2467
+ 3728 311
= 3727 3729
+ 2457 2280
+ 3731 2472
+ 3732 394
+ 2461 2271
+ 3734 2467
+ 3735 316
= 3733 3736
imp 3737 11
imp 3730 3738
imp 3739 11
imp 3740 11
imp 3725 3741
imp 3742 11
imp 3743 11
all 3744
imp 3745 11
imp 3746 11
all 3747
imp 3748 11
imp 3749 11
all 3750
imp 3751 11
imp 3752 11
all 3753
imp 3754 11
+ 2435 2501
+ 3756 19
+ 2429 2495
+ 3758 16
= 3757 3759
+ 357 3144
+ 360 3146
+ 3761 3762
+ 3763 2501
+ 3764 24
* 65 93
+ 343 3766
* 93 65
+ 3768 342
+ 3767 3769
+ 3770 2495
+ 3771 22
= 3765 3772
imp 3773 11
imp 3760 3774
imp 3775 11
+ 2466 2539
+ 3777 119
+ 2471 2534
+ 3779 385
= 3778 3780
+ 2524 2462
+ 3782 2539
+ 3783 123
+ 2528 2458
+ 3785 2534
+ 3786 126
= 3784 3787
imp 3788 11
imp 3781 3789
imp 3790 11
imp 3791 11
imp 3776 3792
imp 3793 11
imp 3794 11
all 3795
imp 3796 11
imp 3797 11
all 3798
imp 3799 11
imp 3800 11
all 3801
imp 3802 11
imp 3803 11
all 3804
imp 3805 11
+ 311 385
+ 1002 222
+ 224 550
+ 3808 3809
+ 3807 3810
+ 982 251
+ 559 233
+ 3812 3813
+ 3192 3814
= 3811 3815
* 313 119
+ 3817 242
+ 2337 3818
+ 3819 3809
+ 2562 3820
+ 1019 531
+ 2342 3822
+ 3823 3813
+ 529 3824
= 3821 3825
imp 3826 11
imp 3816 3827
imp 3828 11
imp 3829 11
imp 3806 3830
imp 3831 11
imp 3832 11
imp 3755 3833
imp 3834 11
imp 3835 11
imp 3704 3836
imp 3837 11
imp 3838 11
imp 3652 3839
imp 3840 11
imp 3841 11
imp 3617 3842
imp 3843 11
imp 3844 11
imp 3560 3845
imp 3846 11
imp 3847 11
imp 3539 3848
imp 3849 11
imp 3850 11
imp 3517 3851
imp 3852 11
imp 3853 11
imp 3495 3854
imp 3855 11
+ 604 46
+ 608 28
= 3857 3858
+ 615 67
+ 620 42
= 3860 3861
imp 3862 11
imp 3859 3863
imp 3864 11
imp 3865 11
all 3866
imp 3867 11
imp 3868 11
all 3869
imp 3870 11
imp 3871 11
all 3872
imp 3873 11
imp 3874 11
all 3875
imp 3876 11
+ 683 6
+ 691 3
= 3878 3879
+ 701 313
+ 710 8
= 3881 3882
imp 3883 11
imp 3880 3884
imp 3885 11
imp 3886 11
imp 676 3887
imp 3888 11
imp 3889 11
all 3890
imp 3891 11
imp 3892 11
all 3893
imp 3894 11
imp 3895 11
all 3896
imp 3897 11
imp 3898 11
all 3899
imp 3900 11
* 116 1536
+ 3902 3289
+ 3903 2683
+ 3904 748
+ 3905 1
* 119 1536
+ 3907 3284
+ 3908 2676
+ 3909 764
+ 3910 18
= 3906 3911
* 126 1536
+ 3913 3301
+ 2662 3914
+ 3915 2683
+ 3916 783
+ 3917 1
* 123 1536
+ 3919 3295
+ 2668 3920
+ 3921 2676
+ 3922 801
+ 3923 1
= 3918 3924
imp 3925 11
imp 3912 3926
imp 3927 11
imp 3928 11
all 3929
imp 3930 11
imp 3931 11
all 3932
imp 3933 11
imp 3934 11
all 3935
imp 3936 11
imp 3937 11
all 3938
imp 3939 11
imp 3940 11
all 3941
imp 3942 11
imp 3943 11
all 3944
imp 3945 11
imp 3946 11
all 3947
imp 3948 11
imp 3949 11
all 3950
imp 3951 11
+ 736 860
+ 604 3953
+ 733 866
+ 608 3955
= 3954 3956
+ 117 874
+ 615 3958
+ 738 880
+ 620 3960
= 3959 3961
imp 3962 11
imp 3957 3963
imp 3964 11
imp 3965 11
all 3966
imp 3967 11
imp 3968 11
all 3969
imp 3970 11
imp 3971 11
all 3972
imp 3973 11
imp 3974 11
all 3975
imp 3976 11
+ 120 899
+ 120 901
+ 120 903
* 3979 3980
+ 124 906
+ 124 908
* 3982 3983
+ 3981 3984
+ 37 913
+ 127 916
* 3986 3987
+ 127 920
+ 37 923
* 3989 3990
+ 3988 3991
+ 3985 3992
* 3978 3993
+ 124 929
* 3982 3980
* 3979 3983
+ 3996 3997
* 3989 3987
* 3986 3990
+ 3999 4000
+ 3998 4001
* 3995 4002
+ 3994 4003
+ 37 941
* 3979 3987
* 3982 3990
+ 4006 4007
* 3989 3980
* 3986 3983
+ 4009 4010
+ 4008 4011
+ 4012 3992
* 4005 4013
+ 127 953
* 3982 3987
* 3979 3990
+ 4016 4017
* 3986 3980
* 3989 3983
+ 4019 4020
+ 4018 4021
+ 4022 4001
* 4015 4023
+ 4014 4024
+ 4004 4025
* 98 385
* 91 119
+ 4027 4028
+ 3434 999
+ 4029 4030
+ 4026 4031
* 3995 3993
* 3978 4002
+ 4033 4034
* 4015 4013
* 4005 4023
+ 4036 4037
+ 4035 4038
* 91 385
* 98 119
+ 4040 4041
+ 1015 2817
+ 4042 4043
+ 4039 4044
= 4032 4045
* 3978 4013
* 3995 4023
+ 4047 4048
* 4015 3993
* 4005 4002
+ 4050 4051
+ 4049 4052
+ 4053 4025
* 91 123
+ 3450 4055
* 0 385
+ 4057 2832
+ 4056 4058
+ 4059 4030
+ 4054 4060
* 3995 4013
* 3978 4023
+ 4062 4063
* 4005 3993
* 4015 4002
+ 4065 4066
+ 4064 4067
+ 4068 4038
* 91 126
+ 4070 3435
* 96 385
+ 4072 967
+ 4071 4073
+ 4074 4043
+ 4069 4075
= 4061 4076
imp 4077 11
imp 4046 4078
imp 4079 11
imp 4080 11
imp 3977 4081
imp 4082 11
imp 4083 11
imp 853 4084
imp 4085 11
imp 4086 11
imp 3952 4087
imp 4088 11
imp 4089 11
imp 3901 4090
imp 4091 11
imp 4092 11
imp 3877 4093
imp 4094 11
imp 4095 11
all 4096
imp 4097 11
imp 4098 11
all 4099
imp 4100 11
imp 4101 11
all 4102
imp 4103 11
imp 4104 11
all 4105
imp 4106 11
imp 3856 4107
all 4108
all 4109
+ 93 1
= 4111 3490
imp 2872 11
imp 4112 4113
imp 4114 11
imp 4115 11
+ 27 120
+ 36 117
= 4117 4118
+ 41 127
+ 45 124
= 4120 4121
imp 4122 11
imp 4119 4123
imp 4124 11
imp 4125 11
all 4126
imp 4127 11
imp 4128 11
all 4129
imp 4130 11
imp 4131 11
all 4132
imp 4133 11
imp 4134 11
all 4135
imp 4136 11
imp 4137 11
* 16 117
+ 4139 3568
+ 4140 2966
+ 741 4141
+ 4142 1
* 19 117
+ 4144 3562
+ 4145 2958
+ 757 4146
+ 4147 18
= 4143 4148
* 22 117
+ 4150 3584
+ 2944 4151
+ 4152 2966
+ 775 4153
+ 4154 1
* 24 117
+ 4156 3576
+ 2950 4157
+ 4158 2958
+ 793 4159
+ 4160 1
= 4155 4161
imp 4162 11
imp 4149 4163
imp 4164 11
imp 4165 11
all 4166
imp 4167 11
imp 4168 11
all 4169
imp 4170 11
imp 4171 11
all 4172
imp 4173 11
imp 4174 11
all 4175
imp 4176 11
imp 4177 11
all 4178
imp 4179 11
imp 4180 11
all 4181
imp 4182 11
imp 4183 11
all 4184
imp 4185 11
imp 4186 11
all 4187
imp 4188 11
* 93 16
+ 4190 3622
+ 4191 3014
+ 4192 1
* 93 19
+ 3618 4194
+ 4195 3009
+ 4196 18
= 4193 4197
* 93 22
+ 4199 3632
+ 4200 3000
+ 4201 3014
+ 4202 1
* 93 24
+ 3627 4204
+ 4205 3004
+ 4206 3009
+ 4207 1
= 4203 4208
imp 4209 11
imp 4198 4210
imp 4211 11
imp 4212 11
all 4213
imp 4214 11
imp 4215 11
all 4216
imp 4217 11
imp 4218 11
all 4219
imp 4220 11
imp 4221 11
all 4222
imp 4223 11
* 117 117
+ 4225 3653
+ 4226 3040
+ 4227 19
* 120 117
* 117 120
+ 4229 4230
+ 4231 3035
+ 4232 16
= 4228 4233
* 117 124
+ 4235 3663
* 124 117
+ 4237 3665
+ 4236 4238
+ 4239 3040
+ 4240 24
* 117 127
+ 3658 4242
* 127 117
+ 4244 3657
+ 4243 4245
+ 4246 3035
+ 4247 22
= 4241 4248
imp 4249 11
imp 4234 4250
imp 4251 11
+ 4141 3
+ 4146 0
= 4253 4254
+ 4153 8
+ 4159 6
= 4256 4257
imp 4258 11
imp 4255 4259
imp 4260 11
imp 4261 11
imp 4252 4262
imp 4263 11
imp 4264 11
all 4265
imp 4266 11
imp 4267 11
all 4268
imp 4269 11
imp 4270 11
all 4271
imp 4272 11
imp 4273 11
all 4274
imp 4275 11
+ 384 119
+ 393 116
= 4277 4278
+ 404 123
+ 414 126
= 4280 4281
imp 4282 11
imp 4279 4283
imp 4284 11
imp 4285 11
imp 377 4286
imp 4287 11
imp 4288 11
all 4289
imp 4290 11
imp 4291 11
all 4292
imp 4293 11
imp 4294 11
all 4295
imp 4296 11
imp 4297 11
all 4298
imp 4299 11
+ 313 394
+ 4301 235
+ 3807 227
= 4302 4303
+ 3192 254
+ 2562 245
= 4305 4306
imp 4307 11
imp 4304 4308
imp 4309 11
imp 4310 11
imp 4300 4311
imp 4312 11
imp 4313 11
imp 338 4314
imp 4315 11
imp 4316 11
imp 4276 4317
imp 4318 11
imp 4319 11
imp 4224 4320
imp 4321 11
imp 4322 11
imp 4189 4323
imp 4324 11
imp 4325 11
imp 89 4326
imp 4327 11
imp 4328 11
imp 64 4329
imp 4330 11
imp 4331 11
imp 4138 4332
imp 4333 11
imp 4334 11
imp 4116 4335
imp 4336 11
+ 604 28
+ 608 37
= 4338 4339
+ 615 42
+ 620 46
= 4341 4342
imp 4343 11
imp 4340 4344
imp 4345 11
imp 4346 11
all 4347
imp 4348 11
imp 4349 11
all 4350
imp 4351 11
imp 4352 11
all 4353
imp 4354 11
imp 4355 11
all 4356
imp 4357 11
+ 683 3
+ 691 0
= 4359 4360
+ 701 8
+ 710 6
= 4362 4363
imp 4364 11
imp 4361 4365
imp 4366 11
imp 4367 11
imp 676 4368
imp 4369 11
imp 4370 11
all 4371
imp 4372 11
imp 4373 11
all 4374
imp 4375 11
imp 4376 11
all 4377
imp 4378 11
imp 4379 11
all 4380
imp 4381 11
* 116 1551
+ 4383 3907
+ 4384 3302
+ 4385 748
+ 4386 1
* 119 1551
+ 4388 3902
+ 4389 3296
+ 4390 764
+ 4391 18
= 4387 4392
* 126 1551
+ 4394 3919
+ 3285 4395
+ 4396 3302
+ 4397 783
+ 4398 1
* 123 1551
+ 4400 3913
+ 3290 4401
+ 4402 3296
+ 4403 801
+ 4404 1
= 4399 4405
imp 4406 11
imp 4393 4407
imp 4408 11
imp 4409 11
all 4410
imp 4411 11
imp 4412 11
all 4413
imp 4414 11
imp 4415 11
all 4416
imp 4417 11
imp 4418 11
all 4419
imp 4420 11
imp 4421 11
all 4422
imp 4423 11
imp 4424 11
all 4425
imp 4426 11
imp 4427 11
all 4428
imp 4429 11
imp 4430 11
all 4431
imp 4432 11
+ 733 860
+ 604 4434
+ 731 866
+ 608 4436
= 4435 4437
+ 738 874
+ 615 4439
+ 736 880
+ 620 4441
= 4440 4442
imp 4443 11
imp 4438 4444
imp 4445 11
imp 4446 11
all 4447
imp 4448 11
imp 4449 11
all 4450
imp 4451 11
imp 4452 11
all 4453
imp 4454 11
imp 4455 11
all 4456
imp 4457 11
+ 117 899
+ 117 901
+ 117 903
* 4460 4461
+ 120 906
+ 120 908
* 4463 4464
+ 4462 4465
+ 127 913
+ 124 916
* 4467 4468
+ 124 920
+ 127 923
* 4470 4471
+ 4469 4472
+ 4466 4473
* 4459 4474
+ 120 929
* 4463 4461
* 4460 4464
+ 4477 4478
* 4470 4468
* 4467 4471
+ 4480 4481
+ 4479 4482
* 4476 4483
+ 4475 4484
+ 127 941
* 4460 4468
* 4463 4471
+ 4487 4488
* 4470 4461
* 4467 4464
+ 4490 4491
+ 4489 4492
+ 4493 4473
* 4486 4494
+ 124 953
* 4463 4468
* 4460 4471
+ 4497 4498
* 4467 4461
* 4470 4464
+ 4500 4501
+ 4499 4502
+ 4503 4482
* 4496 4504
+ 4495 4505
+ 4485 4506
* 91 116
* 93 119
+ 4508 4509
+ 4510 3451
+ 4507 4511
* 4476 4474
* 4459 4483
+ 4513 4514
* 4496 4494
* 4486 4504
+ 4516 4517
+ 4515 4518
* 93 116
+ 4520 4028
+ 4521 3436
+ 4519 4522
= 4512 4523
* 4459 4494
* 4476 4504
+ 4525 4526
* 4496 4474
* 4486 4483
+ 4528 4529
+ 4527 4530
+ 4531 4506
* 93 123
+ 4070 4533
+ 2791 4041
+ 4534 4535
+ 4536 3451
+ 4532 4537
* 4476 4494
* 4459 4504
+ 4539 4540
* 4486 4474
* 4496 4483
+ 4542 4543
+ 4541 4544
+ 4545 4518
* 93 126
+ 4547 4055
* 98 116
+ 4549 2832
+ 4548 4550
+ 4551 3436
+ 4546 4552
= 4538 4553
imp 4554 11
imp 4524 4555
imp 4556 11
imp 4557 11
imp 4458 4558
imp 4559 11
imp 4560 11
imp 853 4561
imp 4562 11
imp 4563 11
imp 4433 4564
imp 4565 11
imp 4566 11
imp 4382 4567
imp 4568 11
imp 4569 11
imp 4358 4570
imp 4571 11
imp 4572 11
all 4573
imp 4574 11
imp 4575 11
all 4576
imp 4577 11
imp 4578 11
all 4579
imp 4580 11
imp 4581 11
all 4582
imp 4583 11
imp 4337 4584
all 4585
all 4586
all 4587
+ 70 1
= 4589 4111
imp 3491 11
imp 4590 4591
imp 4592 11
imp 4593 11
+ 27 117
+ 36 738
= 4595 4596
+ 41 124
+ 45 120
= 4598 4599
imp 4600 11
imp 4597 4601
imp 4602 11
imp 4603 11
all 4604
imp 4605 11
imp 4606 11
all 4607
imp 4608 11
imp 4609 11
all 4610
imp 4611 11
imp 4612 11
all 4613
imp 4614 11
imp 4615 11
* 16 738
+ 4617 4144
+ 4618 3585
+ 2664 4619
+ 4620 1
* 19 738
+ 4622 4139
+ 4623 3577
+ 2670 4624
+ 4625 18
= 4621 4626
* 22 738
+ 4628 4156
+ 3563 4629
+ 4630 3585
+ 2678 4631
+ 4632 1
* 24 738
+ 4634 4150
+ 3569 4635
+ 4636 3577
+ 2685 4637
+ 4638 1
= 4633 4639
imp 4640 11
imp 4627 4641
imp 4642 11
imp 4643 11
all 4644
imp 4645 11
imp 4646 11
all 4647
imp 4648 11
imp 4649 11
all 4650
imp 4651 11
imp 4652 11
all 4653
imp 4654 11
imp 4655 11
all 4656
imp 4657 11
imp 4658 11
all 4659
imp 4660 11
imp 4661 11
all 4662
imp 4663 11
imp 4664 11
all 4665
imp 4666 11
* 70 16
+ 4668 4194
+ 4669 3633
+ 4670 1
* 70 19
+ 4190 4672
+ 4673 3628
+ 4674 18
= 4671 4675
* 70 22
+ 4677 4204
+ 4678 3619
+ 4679 3633
+ 4680 1
* 70 24
+ 4199 4682
+ 4683 3623
+ 4684 3628
+ 4685 1
= 4681 4686
imp 4687 11
imp 4676 4688
imp 4689 11
imp 4690 11
all 4691
imp 4692 11
imp 4693 11
all 4694
imp 4695 11
imp 4696 11
all 4697
imp 4698 11
imp 4699 11
all 4700
imp 4701 11
* 738 738
+ 4703 4225
+ 4704 3659
+ 4705 19
* 117 738
* 738 117
+ 4707 4708
+ 4709 3654
+ 4710 16
= 4706 4711
* 738 120
+ 4713 4235
* 120 738
+ 4715 4237
+ 4714 4716
+ 4717 3659
+ 4718 24
* 738 124
+ 4230 4720
* 124 738
+ 4722 4229
+ 4721 4723
+ 4724 3654
+ 4725 22
= 4719 4726
imp 4727 11
imp 4712 4728
imp 4729 11
+ 4619 0
+ 4624 96
= 4731 4732
+ 4631 6
+ 4637 3
= 4734 4735
imp 4736 11
imp 4733 4737
imp 4738 11
imp 4739 11
imp 4730 4740
imp 4741 11
imp 4742 11
all 4743
imp 4744 11
imp 4745 11
all 4746
imp 4747 11
imp 4748 11
all 4749
imp 4750 11
imp 4751 11
all 4752
imp 4753 11
+ 2293 405
= 4755 2408
imp 4756 11
imp 2406 4757
imp 4758 11
imp 4759 11
imp 2403 4760
imp 4761 11
imp 4762 11
all 4763
imp 4764 11
imp 4765 11
all 4766
imp 4767 11
imp 4768 11
all 4769
imp 4770 11
imp 4771 11
all 4772
imp 4773 11
+ 2459 119
+ 2463 116
= 4775 4776
+ 2469 123
+ 2474 126
= 4778 4779
imp 4780 11
imp 4777 4781
imp 4782 11
imp 4783 11
imp 2456 4784
imp 4785 11
imp 4786 11
all 4787
imp 4788 11
imp 4789 11
all 4790
imp 4791 11
imp 4792 11
all 4793
imp 4794 11
imp 4795 11
all 4796
imp 4797 11
+ 8 316
+ 4799 2343
+ 4301 2338
= 4800 4801
+ 3807 2356
+ 318 123
+ 4804 2350
= 4803 4805
imp 4806 11
imp 4802 4807
imp 4808 11
imp 4809 11
imp 4798 4810
imp 4811 11
imp 4812 11
imp 4774 4813
imp 4814 11
imp 4815 11
imp 4754 4816
imp 4817 11
imp 4818 11
imp 4702 4819
imp 4820 11
imp 4821 11
imp 4667 4822
imp 4823 11
imp 4824 11
imp 2243 4825
imp 4826 11
imp 4827 11
imp 2222 4828
imp 4829 11
imp 4830 11
imp 4616 4831
imp 4832 11
imp 4833 11
imp 4594 4834
imp 4835 11
+ 604 37
+ 608 127
= 4837 4838
+ 615 46
+ 620 28
= 4840 4841
imp 4842 11
imp 4839 4843
imp 4844 11
imp 4845 11
all 4846
imp 4847 11
imp 4848 11
all 4849
imp 4850 11
imp 4851 11
all 4852
imp 4853 11
imp 4854 11
all 4855
imp 4856 11
+ 683 0
+ 691 96
= 4858 4859
+ 710 3
= 702 4861
imp 4862 11
imp 4860 4863
imp 4864 11
imp 4865 11
imp 676 4866
imp 4867 11
imp 4868 11
all 4869
imp 4870 11
imp 4871 11
all 4872
imp 4873 11
imp 4874 11
all 4875
imp 4876 11
imp 4877 11
all 4878
imp 4879 11
v n44
* 116 4881
+ 4882 4388
+ 4883 3920
+ 4884 748
+ 4885 1
* 119 4881
+ 4887 4383
+ 4888 3914
+ 4889 764
+ 4890 18
= 4886 4891
* 126 4881
+ 4893 4400
+ 3903 4894
+ 4895 3920
+ 4896 783
+ 4897 1
* 123 4881
+ 4899 4394
+ 3908 4900
+ 4901 3914
+ 4902 801
+ 4903 1
= 4898 4904
imp 4905 11
imp 4892 4906
imp 4907 11
imp 4908 11
all 4909
imp 4910 11
imp 4911 11
all 4912
imp 4913 11
imp 4914 11
all 4915
imp 4916 11
imp 4917 11
all 4918
imp 4919 11
imp 4920 11
all 4921
imp 4922 11
imp 4923 11
all 4924
imp 4925 11
imp 4926 11
all 4927
imp 4928 11
imp 4929 11
all 4930
imp 4931 11
+ 731 860
+ 604 4933
+ 1561 866
+ 608 4935
= 4934 4936
+ 736 874
+ 615 4938
+ 733 880
+ 620 4940
= 4939 4941
imp 4942 11
imp 4937 4943
imp 4944 11
imp 4945 11
all 4946
imp 4947 11
imp 4948 11
all 4949
imp 4950 11
imp 4951 11
all 4952
imp 4953 11
imp 4954 11
all 4955
imp 4956 11
+ 738 899
+ 738 901
+ 738 903
* 4959 4960
+ 117 906
+ 117 908
* 4962 4963
+ 4961 4964
+ 124 913
+ 120 916
* 4966 4967
+ 120 920
+ 124 923
* 4969 4970
+ 4968 4971
+ 4965 4972
* 4958 4973
+ 117 929
* 4962 4960
* 4959 4963
+ 4976 4977
* 4969 4967
* 4966 4970
+ 4979 4980
+ 4978 4981
* 4975 4982
+ 4974 4983
+ 124 941
* 4959 4967
* 4962 4970
+ 4986 4987
* 4969 4960
* 4966 4963
+ 4989 4990
+ 4988 4991
+ 4992 4972
* 4985 4993
+ 120 953
* 4962 4967
* 4959 4970
+ 4996 4997
* 4966 4960
* 4969 4963
+ 4999 5000
+ 4998 5001
+ 5002 4981
* 4995 5003
+ 4994 5004
+ 4984 5005
* 70 119
+ 4520 5007
+ 5008 4071
+ 5006 5009
* 4975 4973
* 4958 4982
+ 5011 5012
* 4995 4993
* 4985 5003
+ 5014 5015
+ 5013 5016
* 70 116
+ 5018 4509
+ 5019 4056
+ 5017 5020
= 5010 5021
* 4958 4993
* 4975 5003
+ 5023 5024
* 4995 4973
* 4985 4982
+ 5026 5027
+ 5025 5028
+ 5029 5005
* 70 123
+ 4547 5031
+ 4549 4028
+ 5032 5033
+ 5034 4071
+ 5030 5035
* 4975 4993
* 4958 5003
+ 5037 5038
* 4985 4973
* 4995 4982
+ 5040 5041
+ 5039 5042
+ 5043 5016
* 70 126
+ 5045 4533
+ 4508 4041
+ 5046 5047
+ 5048 4056
+ 5044 5049
= 5036 5050
imp 5051 11
imp 5022 5052
imp 5053 11
imp 5054 11
imp 4957 5055
imp 5056 11
imp 5057 11
imp 853 5058
imp 5059 11
imp 5060 11
imp 4932 5061
imp 5062 11
imp 5063 11
imp 4880 5064
imp 5065 11
imp 5066 11
imp 4857 5067
imp 5068 11
imp 5069 11
all 5070
imp 5071 11
imp 5072 11
all 5073
imp 5074 11
imp 5075 11
all 5076
imp 5077 11
imp 5078 11
all 5079
imp 5080 11
imp 4836 5081
all 5082
all 5083
all 5084
all 5085
+ 72 1
= 5087 4589
imp 4112 11
imp 5088 5089
imp 5090 11
imp 5091 11
+ 27 738
+ 36 736
= 5093 5094
+ 41 120
+ 45 117
= 5096 5097
imp 5098 11
imp 5095 5099
imp 5100 11
imp 5101 11
all 5102
imp 5103 11
imp 5104 11
all 5105
imp 5106 11
imp 5107 11
all 5108
imp 5109 11
imp 5110 11
all 5111
imp 5112 11
imp 5113 11
* 16 736
+ 5115 4622
+ 5116 4157
+ 3286 5117
+ 5118 1
* 19 736
+ 5120 4617
+ 5121 4151
+ 3291 5122
+ 5123 18
= 5119 5124
* 22 736
+ 5126 4634
+ 4140 5127
+ 5128 4157
+ 3298 5129
+ 5130 1
* 24 736
+ 5132 4628
+ 4145 5133
+ 5134 4151
+ 3304 5135
+ 5136 1
= 5131 5137
imp 5138 11
imp 5125 5139
imp 5140 11
imp 5141 11
all 5142
imp 5143 11
imp 5144 11
all 5145
imp 5146 11
imp 5147 11
all 5148
imp 5149 11
imp 5150 11
all 5151
imp 5152 11
imp 5153 11
all 5154
imp 5155 11
imp 5156 11
all 5157
imp 5158 11
imp 5159 11
all 5160
imp 5161 11
imp 5162 11
all 5163
imp 5164 11
* 72 16
+ 5166 4672
+ 5167 4205
+ 5168 1
* 72 19
+ 4668 5170
+ 5171 4200
+ 5172 18
= 5169 5173
* 72 22
+ 5175 4682
+ 5176 4191
+ 5177 4205
+ 5178 1
* 72 24
+ 4677 5180
+ 5181 4195
+ 5182 4200
+ 5183 1
= 5179 5184
imp 5185 11
imp 5174 5186
imp 5187 11
imp 5188 11
all 5189
imp 5190 11
imp 5191 11
all 5192
imp 5193 11
imp 5194 11
all 5195
imp 5196 11
imp 5197 11
all 5198
imp 5199 11
* 736 736
+ 5201 4703
+ 5202 4231
+ 5203 19
* 738 736
* 736 738
+ 5205 5206
+ 5207 4226
+ 5208 16
= 5204 5209
* 736 117
+ 5211 4713
* 117 736
+ 5213 4715
+ 5212 5214
+ 5215 4231
+ 5216 24
* 736 120
+ 4708 5218
* 120 736
+ 5220 4707
+ 5219 5221
+ 5222 4226
+ 5223 22
= 5217 5224
imp 5225 11
imp 5210 5226
imp 5227 11
+ 5117 96
+ 5122 98
= 5229 5230
+ 5129 3
+ 5135 0
= 5232 5233
imp 5234 11
imp 5231 5235
imp 5236 11
imp 5237 11
imp 5228 5238
imp 5239 11
imp 5240 11
all 5241
imp 5242 11
imp 5243 11
all 5244
imp 5245 11
imp 5246 11
all 5247
imp 5248 11
imp 5249 11
all 5250
imp 5251 11
+ 2960 405
+ 2968 415
= 5253 5254
imp 5255 11
imp 3064 5256
imp 5257 11
imp 5258 11
imp 3061 5259
imp 5260 11
imp 5261 11
all 5262
imp 5263 11
imp 5264 11
all 5265
imp 5266 11
imp 5267 11
all 5268
imp 5269 11
imp 5270 11
all 5271
imp 5272 11
+ 3109 119
+ 3111 116
= 5274 5275
+ 3115 123
+ 3118 126
= 5277 5278
imp 5279 11
imp 5276 5280
imp 5281 11
imp 5282 11
imp 3108 5283
imp 5284 11
imp 5285 11
all 5286
imp 5287 11
imp 5288 11
all 5289
imp 5290 11
imp 5291 11
all 5292
imp 5293 11
imp 5294 11
all 5295
imp 5296 11
+ 6 318
+ 5298 3005
+ 4799 3001
= 5299 5300
+ 313 126
+ 5302 3016
+ 311 123
+ 5304 3011
= 5303 5305
imp 5306 11
imp 5301 5307
imp 5308 11
imp 5309 11
imp 5297 5310
imp 5311 11
imp 5312 11
imp 5273 5313
imp 5314 11
imp 5315 11
imp 5252 5316
imp 5317 11
imp 5318 11
imp 5200 5319
imp 5320 11
imp 5321 11
imp 5165 5322
imp 5323 11
imp 5324 11
imp 2919 5325
imp 5326 11
imp 5327 11
imp 2898 5328
imp 5329 11
imp 5330 11
imp 5114 5331
imp 5332 11
imp 5333 11
imp 5092 5334
imp 5335 11
+ 604 127
+ 608 124
= 5337 5338
+ 615 28
+ 620 37
= 5340 5341
imp 5342 11
imp 5339 5343
imp 5344 11
imp 5345 11
all 5346
imp 5347 11
imp 5348 11
all 5349
imp 5350 11
imp 5351 11
all 5352
imp 5353 11
imp 5354 11
all 5355
imp 5356 11
+ 683 96
+ 691 98
= 5358 5359
imp 5360 713
imp 5361 11
imp 5362 11
imp 676 5363
imp 5364 11
imp 5365 11
all 5366
imp 5367 11
imp 5368 11
all 5369
imp 5370 11
imp 5371 11
all 5372
imp 5373 11
imp 5374 11
all 5375
imp 5376 11
v n45
* 116 5378
+ 5379 4887
+ 5380 4401
+ 5381 748
+ 5382 1
* 119 5378
+ 5384 4882
+ 5385 4395
+ 5386 764
+ 5387 18
= 5383 5388
* 126 5378
+ 5390 4899
+ 4384 5391
+ 5392 4401
+ 5393 783
+ 5394 1
* 123 5378
+ 5396 4893
+ 4389 5397
+ 5398 4395
+ 5399 801
+ 5400 1
= 5395 5401
imp 5402 11
imp 5389 5403
imp 5404 11
imp 5405 11
all 5406
imp 5407 11
imp 5408 11
all 5409
imp 5410 11
imp 5411 11
all 5412
imp 5413 11
imp 5414 11
all 5415
imp 5416 11
imp 5417 11
all 5418
imp 5419 11
imp 5420 11
all 5421
imp 5422 11
imp 5423 11
all 5424
imp 5425 11
imp 5426 11
all 5427
imp 5428 11
+ 1561 860
+ 604 5430
+ 1571 866
+ 608 5432
= 5431 5433
+ 733 874
+ 615 5435
+ 731 880
+ 620 5437
= 5436 5438
imp 5439 11
imp 5434 5440
imp 5441 11
imp 5442 11
all 5443
imp 5444 11
imp 5445 11
all 5446
imp 5447 11
imp 5448 11
all 5449
imp 5450 11
imp 5451 11
all 5452
imp 5453 11
+ 736 899
+ 736 901
+ 736 903
* 5456 5457
+ 738 906
+ 738 908
* 5459 5460
+ 5458 5461
+ 120 913
+ 117 916
* 5463 5464
+ 117 920
+ 120 923
* 5466 5467
+ 5465 5468
+ 5462 5469
* 5455 5470
+ 738 929
* 5459 5457
* 5456 5460
+ 5473 5474
* 5466 5464
* 5463 5467
+ 5476 5477
+ 5475 5478
* 5472 5479
+ 5471 5480
+ 120 941
* 5456 5464
* 5459 5467
+ 5483 5484
* 5466 5457
* 5463 5460
+ 5486 5487
+ 5485 5488
+ 5489 5469
* 5482 5490
+ 117 953
* 5459 5464
* 5456 5467
+ 5493 5494
* 5463 5457
* 5466 5460
+ 5496 5497
+ 5495 5498
+ 5499 5478
* 5492 5500
+ 5491 5501
+ 5481 5502
* 72 119
+ 5018 5504
+ 5505 4548
+ 5503 5506
* 5472 5470
* 5455 5479
+ 5508 5509
* 5492 5490
* 5482 5500
+ 5511 5512
+ 5510 5513
* 72 116
+ 5515 5007
+ 5516 4534
+ 5514 5517
= 5507 5518
* 5455 5490
* 5472 5500
+ 5520 5521
* 5492 5470
* 5482 5479
+ 5523 5524
+ 5522 5525
+ 5526 5502
* 72 123
+ 5045 5528
+ 5529 4510
+ 5530 4548
+ 5527 5531
* 5472 5490
* 5455 5500
+ 5533 5534
* 5482 5470
* 5492 5479
+ 5536 5537
+ 5535 5538
+ 5539 5513
* 72 126
+ 5541 5031
+ 5542 4521
+ 5543 4534
+ 5540 5544
= 5532 5545
imp 5546 11
imp 5519 5547
imp 5548 11
imp 5549 11
imp 5454 5550
imp 5551 11
imp 5552 11
imp 853 5553
imp 5554 11
imp 5555 11
imp 5429 5556
imp 5557 11
imp 5558 11
imp 5377 5559
imp 5560 11
imp 5561 11
imp 5357 5562
imp 5563 11
imp 5564 11
all 5565
imp 5566 11
imp 5567 11
all 5568
imp 5569 11
imp 5570 11
all 5571
imp 5572 11
imp 5573 11
all 5574
imp 5575 11
imp 5336 5576
all 5577
all 5578
all 5579
all 5580
all 5581
+ 65 1
= 5583 5087
imp 4590 11
imp 5584 5585
imp 5586 11
imp 5587 11
+ 27 736
+ 36 733
= 5589 5590
+ 41 117
+ 45 738
= 5592 5593
imp 5594 11
imp 5591 5595
imp 5596 11
imp 5597 11
all 5598
imp 5599 11
imp 5600 11
all 5601
imp 5602 11
imp 5603 11
all 5604
imp 5605 11
imp 5606 11
all 5607
imp 5608 11
imp 5609 11
* 16 733
+ 5611 5120
+ 5612 4635
+ 3904 5613
+ 5614 1
* 19 733
+ 5616 5115
+ 5617 4629
+ 3909 5618
+ 5619 18
= 5615 5620
* 22 733
+ 5622 5132
+ 4618 5623
+ 5624 4635
+ 3916 5625
+ 5626 1
* 24 733
+ 5628 5126
+ 4623 5629
+ 5630 4629
+ 3922 5631
+ 5632 1
= 5627 5633
imp 5634 11
imp 5621 5635
imp 5636 11
imp 5637 11
all 5638
imp 5639 11
imp 5640 11
all 5641
imp 5642 11
imp 5643 11
all 5644
imp 5645 11
imp 5646 11
all 5647
imp 5648 11
imp 5649 11
all 5650
imp 5651 11
imp 5652 11
all 5653
imp 5654 11
imp 5655 11
all 5656
imp 5657 11
imp 5658 11
all 5659
imp 5660 11
* 65 16
+ 5662 5170
+ 5663 4683
+ 5664 1
* 65 19
+ 5166 5666
+ 5667 4678
+ 5668 18
= 5665 5669
* 65 22
+ 5671 5180
+ 5672 4669
+ 5673 4683
+ 5674 1
* 65 24
+ 5175 5676
+ 5677 4673
+ 5678 4678
+ 5679 1
= 5675 5680
imp 5681 11
imp 5670 5682
imp 5683 11
imp 5684 11
all 5685
imp 5686 11
imp 5687 11
all 5688
imp 5689 11
imp 5690 11
all 5691
imp 5692 11
imp 5693 11
all 5694
imp 5695 11
* 733 733
+ 5697 5201
+ 5698 4709
+ 5699 19
* 736 733
* 733 736
+ 5701 5702
+ 5703 4704
+ 5704 16
= 5700 5705
* 733 738
+ 5707 5211
* 738 733
+ 5709 5213
+ 5708 5710
+ 5711 4709
+ 5712 24
* 733 117
+ 5206 5714
* 117 733
+ 5716 5205
+ 5715 5717
+ 5718 4704
+ 5719 22
= 5713 5720
imp 5721 11
imp 5706 5722
imp 5723 11
+ 5613 98
+ 5618 91
= 5725 5726
+ 5625 0
+ 5631 96
= 5728 5729
imp 5730 11
imp 5727 5731
imp 5732 11
imp 5733 11
imp 5724 5734
imp 5735 11
imp 5736 11
all 5737
imp 5738 11
imp 5739 11
all 5740
imp 5741 11
imp 5742 11
all 5743
imp 5744 11
imp 5745 11
all 5746
imp 5747 11
+ 3564 385
= 5749 3682
+ 3579 405
+ 3587 415
= 5751 5752
imp 5753 11
imp 5750 5754
imp 5755 11
imp 5756 11
imp 3680 5757
imp 5758 11
imp 5759 11
all 5760
imp 5761 11
imp 5762 11
all 5763
imp 5764 11
imp 5765 11
all 5766
imp 5767 11
imp 5768 11
all 5769
imp 5770 11
+ 3726 119
+ 3728 116
= 5772 5773
+ 3732 123
+ 3735 126
= 5775 5776
imp 5777 11
imp 5774 5778
imp 5779 11
imp 5780 11
imp 3725 5781
imp 5782 11
imp 5783 11
all 5784
imp 5785 11
imp 5786 11
all 5787
imp 5788 11
imp 5789 11
all 5790
imp 5791 11
imp 5792 11
all 5793
imp 5794 11
+ 3 311
+ 5796 3624
+ 6 119
+ 5798 3620
= 5797 5799
+ 8 126
+ 5801 3635
+ 313 123
+ 5803 3630
= 5802 5804
imp 5805 11
imp 5800 5806
imp 5807 11
imp 5808 11
imp 5795 5809
imp 5810 11
imp 5811 11
imp 5771 5812
imp 5813 11
imp 5814 11
imp 5748 5815
imp 5816 11
imp 5817 11
imp 5696 5818
imp 5819 11
imp 5820 11
imp 5661 5821
imp 5822 11
imp 5823 11
imp 3538 5824
imp 5825 11
imp 5826 11
imp 3517 5827
imp 5828 11
imp 5829 11
imp 5610 5830
imp 5831 11
imp 5832 11
imp 5588 5833
imp 5834 11
+ 604 124
+ 608 120
= 5836 5837
+ 615 37
+ 620 127
= 5839 5840
imp 5841 11
imp 5838 5842
imp 5843 11
imp 5844 11
all 5845
imp 5846 11
imp 5847 11
all 5848
imp 5849 11
imp 5850 11
all 5851
imp 5852 11
imp 5853 11
all 5854
imp 5855 11
+ 691 91
= 684 5857
imp 5858 713
imp 5859 11
imp 5860 11
imp 676 5861
imp 5862 11
imp 5863 11
all 5864
imp 5865 11
imp 5866 11
all 5867
imp 5868 11
imp 5869 11
all 5870
imp 5871 11
imp 5872 11
all 5873
imp 5874 11
v n46
* 116 5876
+ 5877 5384
+ 5878 4900
+ 5879 748
+ 5880 1
* 119 5876
+ 5882 5379
+ 5883 4894
+ 5884 764
+ 5885 18
= 5881 5886
* 126 5876
+ 5888 5396
+ 4883 5889
+ 5890 4900
+ 5891 783
+ 5892 1
* 123 5876
+ 5894 5390
+ 4888 5895
+ 5896 4894
+ 5897 801
+ 5898 1
= 5893 5899
imp 5900 11
imp 5887 5901
imp 5902 11
imp 5903 11
all 5904
imp 5905 11
imp 5906 11
all 5907
imp 5908 11
imp 5909 11
all 5910
imp 5911 11
imp 5912 11
all 5913
imp 5914 11
imp 5915 11
all 5916
imp 5917 11
imp 5918 11
all 5919
imp 5920 11
imp 5921 11
all 5922
imp 5923 11
imp 5924 11
all 5925
imp 5926 11
+ 1571 860
+ 604 5928
+ 1536 866
+ 608 5930
= 5929 5931
+ 731 874
+ 615 5933
+ 1561 880
+ 620 5935
= 5934 5936
imp 5937 11
imp 5932 5938
imp 5939 11
imp 5940 11
all 5941
imp 5942 11
imp 5943 11
all 5944
imp 5945 11
imp 5946 11
all 5947
imp 5948 11
imp 5949 11
all 5950
imp 5951 11
+ 733 899
+ 733 901
+ 733 903
* 5954 5955
+ 736 906
+ 736 908
* 5957 5958
+ 5956 5959
+ 117 913
+ 738 916
* 5961 5962
+ 738 920
+ 117 923
* 5964 5965
+ 5963 5966
+ 5960 5967
* 5953 5968
+ 736 929
* 5957 5955
* 5954 5958
+ 5971 5972
* 5964 5962
* 5961 5965
+ 5974 5975
+ 5973 5976
* 5970 5977
+ 5969 5978
+ 117 941
* 5954 5962
* 5957 5965
+ 5981 5982
* 5964 5955
* 5961 5958
+ 5984 5985
+ 5983 5986
+ 5987 5967
* 5980 5988
+ 738 953
* 5957 5962
* 5954 5965
+ 5991 5992
* 5961 5955
* 5964 5958
+ 5994 5995
+ 5993 5996
+ 5997 5976
* 5990 5998
+ 5989 5999
+ 5979 6000
* 65 119
+ 5515 6002
+ 6003 5046
+ 6001 6004
* 5970 5968
* 5953 5977
+ 6006 6007
* 5990 5988
* 5980 5998
+ 6009 6010
+ 6008 6011
* 65 116
+ 6013 5504
+ 6014 5032
+ 6012 6015
= 6005 6016
* 5953 5988
* 5970 5998
+ 6018 6019
* 5990 5968
* 5980 5977
+ 6021 6022
+ 6020 6023
+ 6024 6000
* 65 123
+ 5541 6026
+ 6027 5008
+ 6028 5046
+ 6025 6029
* 5970 5988
* 5953 5998
+ 6031 6032
* 5980 5968
* 5990 5977
+ 6034 6035
+ 6033 6036
+ 6037 6011
* 65 126
+ 6039 5528
+ 6040 5019
+ 6041 5032
+ 6038 6042
= 6030 6043
imp 6044 11
imp 6017 6045
imp 6046 11
imp 6047 11
imp 5952 6048
imp 6049 11
imp 6050 11
imp 853 6051
imp 6052 11
imp 6053 11
imp 5927 6054
imp 6055 11
imp 6056 11
imp 5875 6057
imp 6058 11
imp 6059 11
imp 5856 6060
imp 6061 11
imp 6062 11
all 6063
imp 6064 11
imp 6065 11
all 6066
imp 6067 11
imp 6068 11
all 6069
imp 6070 11
imp 6071 11
all 6072
imp 6073 11
imp 5835 6074
all 6075
all 6076
all 6077
all 6078
all 6079
all 6080
+ 67 1
= 6082 5583
imp 5088 11
imp 6083 6084
imp 6085 11
imp 6086 11
+ 27 733
+ 36 731
= 6088 6089
+ 41 738
+ 45 736
= 6091 6092
imp 6093 11
imp 6090 6094
imp 6095 11
imp 6096 11
all 6097
imp 6098 11
imp 6099 11
all 6100
imp 6101 11
imp 6102 11
all 6103
imp 6104 11
imp 6105 11
all 6106
imp 6107 11
imp 6108 11
* 16 731
+ 6110 5616
+ 6111 5133
+ 4385 6112
+ 6113 1
* 19 731
+ 6115 5611
+ 6116 5127
+ 4390 6117
+ 6118 18
= 6114 6119
* 22 731
+ 6121 5628
+ 5116 6122
+ 6123 5133
+ 4397 6124
+ 6125 1
* 24 731
+ 6127 5622
+ 5121 6128
+ 6129 5127
+ 4403 6130
+ 6131 1
= 6126 6132
imp 6133 11
imp 6120 6134
imp 6135 11
imp 6136 11
all 6137
imp 6138 11
imp 6139 11
all 6140
imp 6141 11
imp 6142 11
all 6143
imp 6144 11
imp 6145 11
all 6146
imp 6147 11
imp 6148 11
all 6149
imp 6150 11
imp 6151 11
all 6152
imp 6153 11
imp 6154 11
all 6155
imp 6156 11
imp 6157 11
all 6158
imp 6159 11
* 67 16
+ 6161 5666
+ 6162 5181
+ 6163 1
* 67 19
+ 5662 6165
+ 6166 5176
+ 6167 18
= 6164 6168
* 67 22
+ 6170 5676
+ 6171 5167
+ 6172 5181
+ 6173 1
* 67 24
+ 5671 6175
+ 6176 5171
+ 6177 5176
+ 6178 1
= 6174 6179
imp 6180 11
imp 6169 6181
imp 6182 11
imp 6183 11
all 6184
imp 6185 11
imp 6186 11
all 6187
imp 6188 11
imp 6189 11
all 6190
imp 6191 11
imp 6192 11
all 6193
imp 6194 11
* 731 731
+ 6196 5697
+ 6197 5207
+ 6198 19
* 733 731
* 731 733
+ 6200 6201
+ 6202 5202
+ 6203 16
= 6199 6204
* 731 736
+ 6206 5707
* 736 731
+ 6208 5709
+ 6207 6209
+ 6210 5207
+ 6211 24
* 731 738
+ 5702 6213
* 738 731
+ 6215 5701
+ 6214 6216
+ 6217 5202
+ 6218 22
= 6212 6219
imp 6220 11
imp 6205 6221
imp 6222 11
+ 6112 91
+ 6117 93
= 6224 6225
+ 6124 96
+ 6130 98
= 6227 6228
imp 6229 11
imp 6226 6230
imp 6231 11
imp 6232 11
imp 6223 6233
imp 6234 11
imp 6235 11
all 6236
imp 6237 11
imp 6238 11
all 6239
imp 6240 11
imp 6241 11
all 6242
imp 6243 11
imp 6244 11
all 6245
imp 6246 11
+ 4141 385
+ 4146 394
= 6248 6249
+ 4153 405
+ 4159 415
= 6251 6252
imp 6253 11
imp 6250 6254
imp 6255 11
imp 6256 11
imp 4252 6257
imp 6258 11
imp 6259 11
all 6260
imp 6261 11
imp 6262 11
all 6263
imp 6264 11
imp 6265 11
all 6266
imp 6267 11
imp 6268 11
all 6269
imp 6270 11
+ 137 119
+ 153 116
= 6272 6273
+ 172 123
+ 190 126
= 6275 6276
imp 6277 11
imp 6274 6278
imp 6279 11
imp 6280 11
imp 310 6281
imp 6282 11
imp 6283 11
all 6284
imp 6285 11
imp 6286 11
all 6287
imp 6288 11
imp 6289 11
all 6290
imp 6291 11
imp 6292 11
all 6293
imp 6294 11
+ 0 116
+ 6296 4196
+ 3 119
+ 6298 4192
= 6297 6299
+ 6 126
+ 6301 4207
+ 8 123
+ 6303 4202
= 6302 6304
imp 6305 11
imp 6300 6306
imp 6307 11
imp 6308 11
imp 6295 6309
imp 6310 11
imp 6311 11
imp 6271 6312
imp 6313 11
imp 6314 11
imp 6247 6315
imp 6316 11
imp 6317 11
imp 6195 6318
imp 6319 11
imp 6320 11
imp 6160 6321
imp 6322 11
imp 6323 11
imp 63 6324
imp 6325 11
imp 6326 11
imp 4138 6327
imp 6328 11
imp 6329 11
imp 6109 6330
imp 6331 11
imp 6332 11
imp 6087 6333
imp 6334 11
+ 604 120
+ 608 117
= 6336 6337
+ 615 127
+ 620 124
= 6339 6340
imp 6341 11
imp 6338 6342
imp 6343 11
imp 6344 11
all 6345
imp 6346 11
imp 6347 11
all 6348
imp 6349 11
imp 6350 11
all 6351
imp 6352 11
imp 6353 11
all 6354
imp 6355 11
v n47
* 116 6357
+ 6358 5882
+ 6359 5397
+ 6360 748
+ 6361 1
* 119 6357
+ 6363 5877
+ 6364 5391
+ 6365 764
+ 6366 18
= 6362 6367
* 126 6357
+ 6369 5894
+ 5380 6370
+ 6371 5397
+ 6372 783
+ 6373 1
* 123 6357
+ 6375 5888
+ 5385 6376
+ 6377 5391
+ 6378 801
+ 6379 1
= 6374 6380
imp 6381 11
imp 6368 6382
imp 6383 11
imp 6384 11
all 6385
imp 6386 11
imp 6387 11
all 6388
imp 6389 11
imp 6390 11
all 6391
imp 6392 11
imp 6393 11
all 6394
imp 6395 11
imp 6396 11
all 6397
imp 6398 11
imp 6399 11
all 6400
imp 6401 11
imp 6402 11
all 6403
imp 6404 11
imp 6405 11
all 6406
imp 6407 11
+ 1536 860
+ 604 6409
+ 1551 866
+ 608 6411
= 6410 6412
+ 1561 874
+ 615 6414
+ 1571 880
+ 620 6416
= 6415 6417
imp 6418 11
imp 6413 6419
imp 6420 11
imp 6421 11
all 6422
imp 6423 11
imp 6424 11
all 6425
imp 6426 11
imp 6427 11
all 6428
imp 6429 11
imp 6430 11
all 6431
imp 6432 11
+ 731 899
+ 731 901
+ 731 903
* 6435 6436
+ 733 906
+ 733 908
* 6438 6439
+ 6437 6440
+ 738 913
+ 736 916
* 6442 6443
+ 736 920
+ 738 923
* 6445 6446
+ 6444 6447
+ 6441 6448
* 6434 6449
+ 733 929
* 6438 6436
* 6435 6439
+ 6452 6453
* 6445 6443
* 6442 6446
+ 6455 6456
+ 6454 6457
* 6451 6458
+ 6450 6459
+ 738 941
* 6435 6443
* 6438 6446
+ 6462 6463
* 6445 6436
* 6442 6439
+ 6465 6466
+ 6464 6467
+ 6468 6448
* 6461 6469
+ 736 953
* 6438 6443
* 6435 6446
+ 6472 6473
* 6442 6436
* 6445 6439
+ 6475 6476
+ 6474 6477
+ 6478 6457
* 6471 6479
+ 6470 6480
+ 6460 6481
* 67 119
+ 6013 6483
+ 6484 5542
+ 6482 6485
* 6451 6449
* 6434 6458
+ 6487 6488
* 6471 6469
* 6461 6479
+ 6490 6491
+ 6489 6492
* 67 116
+ 6494 6002
+ 6495 5529
+ 6493 6496
= 6486 6497
* 6434 6469
* 6451 6479
+ 6499 6500
* 6471 6449
* 6461 6458
+ 6502 6503
+ 6501 6504
+ 6505 6481
* 67 123
+ 6039 6507
+ 6508 5505
+ 6509 5542
+ 6506 6510
* 6451 6469
* 6434 6479
+ 6512 6513
* 6461 6449
* 6471 6458
+ 6515 6516
+ 6514 6517
+ 6518 6492
* 67 126
+ 6520 6026
+ 6521 5516
+ 6522 5529
+ 6519 6523
= 6511 6524
imp 6525 11
imp 6498 6526
imp 6527 11
imp 6528 11
imp 6433 6529
imp 6530 11
imp 6531 11
imp 853 6532
imp 6533 11
imp 6534 11
imp 6408 6535
imp 6536 11
imp 6537 11
imp 730 6538
imp 6539 11
imp 6540 11
imp 6356 6541
imp 6542 11
imp 6543 11
all 6544
imp 6545 11
imp 6546 11
all 6547
imp 6548 11
imp 6549 11
all 6550
imp 6551 11
imp 6552 11
all 6553
imp 6554 11
imp 6335 6555
all 6556
all 6557
all 6558
all 6559
all 6560
all 6561
all 6562
+ 42 1
= 6564 6082
imp 5584 11
imp 6565 6566
imp 6567 11
imp 6568 11
+ 27 731
+ 36 1561
= 6570 6571
+ 41 736
+ 45 733
= 6573 6574
imp 6575 11
imp 6572 6576
imp 6577 11
imp 6578 11
all 6579
imp 6580 11
imp 6581 11
all 6582
imp 6583 11
imp 6584 11
all 6585
imp 6586 11
imp 6587 11
all 6588
imp 6589 11
imp 6590 11
* 16 1561
+ 6592 6115
+ 6593 5629
+ 4884 6594
+ 6595 1
* 19 1561
+ 6597 6110
+ 6598 5623
+ 4889 6599
+ 6600 18
= 6596 6601
* 22 1561
+ 6603 6127
+ 5612 6604
+ 6605 5629
+ 4896 6606
+ 6607 1
* 24 1561
+ 6609 6121
+ 5617 6610
+ 6611 5623
+ 4902 6612
+ 6613 1
= 6608 6614
imp 6615 11
imp 6602 6616
imp 6617 11
imp 6618 11
all 6619
imp 6620 11
imp 6621 11
all 6622
imp 6623 11
imp 6624 11
all 6625
imp 6626 11
imp 6627 11
all 6628
imp 6629 11
imp 6630 11
all 6631
imp 6632 11
imp 6633 11
all 6634
imp 6635 11
imp 6636 11
all 6637
imp 6638 11
imp 6639 11
all 6640
imp 6641 11
+ 1814 6165
+ 6643 5677
+ 6644 1
+ 6161 1832
+ 6646 5672
+ 6647 18
= 6645 6648
+ 1797 6175
+ 6650 5663
+ 6651 5677
+ 6652 1
+ 6170 1783
+ 6654 5667
+ 6655 5672
+ 6656 1
= 6653 6657
imp 6658 11
imp 6649 6659
imp 6660 11
imp 6661 11
all 6662
imp 6663 11
imp 6664 11
all 6665
imp 6666 11
imp 6667 11
all 6668
imp 6669 11
imp 6670 11
all 6671
imp 6672 11
* 1561 1561
+ 6674 6196
+ 6675 5703
+ 6676 19
* 731 1561
* 1561 731
+ 6678 6679
+ 6680 5698
+ 6681 16
= 6677 6682
* 1561 733
+ 6684 6206
* 733 1561
+ 6686 6208
+ 6685 6687
+ 6688 5703
+ 6689 24
* 1561 736
+ 6201 6691
* 736 1561
+ 6693 6200
+ 6692 6694
+ 6695 5698
+ 6696 22
= 6690 6697
imp 6698 11
imp 6683 6699
imp 6700 11
+ 6594 93
+ 6599 70
= 6702 6703
+ 6606 316
+ 6612 91
= 6705 6706
imp 6707 11
imp 6704 6708
imp 6709 11
imp 6710 11
imp 6701 6711
imp 6712 11
imp 6713 11
all 6714
imp 6715 11
imp 6716 11
all 6717
imp 6718 11
imp 6719 11
all 6720
imp 6721 11
imp 6722 11
all 6723
imp 6724 11
+ 4619 385
+ 4624 394
= 6726 6727
+ 4631 405
+ 4637 415
= 6729 6730
imp 6731 11
imp 6728 6732
imp 6733 11
imp 6734 11
imp 4730 6735
imp 6736 11
imp 6737 11
all 6738
imp 6739 11
imp 6740 11
all 6741
imp 6742 11
imp 6743 11
all 6744
imp 6745 11
imp 6746 11
all 6747
imp 6748 11
+ 2272 119
+ 2281 116
= 6750 6751
+ 2293 123
+ 2304 126
= 6753 6754
imp 6755 11
imp 6752 6756
imp 6757 11
imp 6758 11
imp 2403 6759
imp 6760 11
imp 6761 11
all 6762
imp 6763 11
imp 6764 11
all 6765
imp 6766 11
imp 6767 11
all 6768
imp 6769 11
imp 6770 11
all 6771
imp 6772 11
+ 96 116
+ 6774 4674
+ 0 119
+ 6776 4670
= 6775 6777
+ 3 126
+ 6779 4685
+ 558 4680
= 6780 6781
imp 6782 11
imp 6778 6783
imp 6784 11
imp 6785 11
imp 6773 6786
imp 6787 11
imp 6788 11
imp 6749 6789
imp 6790 11
imp 6791 11
imp 6725 6792
imp 6793 11
imp 6794 11
imp 6673 6795
imp 6796 11
imp 6797 11
imp 6642 6798
imp 6799 11
imp 6800 11
imp 2221 6801
imp 6802 11
imp 6803 11
imp 4616 6804
imp 6805 11
imp 6806 11
imp 6591 6807
imp 6808 11
imp 6809 11
imp 6569 6810
imp 6811 11
+ 604 117
+ 608 738
= 6813 6814
+ 615 124
+ 620 120
= 6816 6817
imp 6818 11
imp 6815 6819
imp 6820 11
imp 6821 11
all 6822
imp 6823 11
imp 6824 11
all 6825
imp 6826 11
imp 6827 11
all 6828
imp 6829 11
imp 6830 11
all 6831
imp 6832 11
v n48
* 116 6834
+ 6835 6363
+ 6836 5895
+ 6837 748
+ 6838 1
* 119 6834
+ 6840 6358
+ 6841 5889
+ 6842 764
+ 6843 18
= 6839 6844
* 126 6834
+ 6846 6375
+ 5878 6847
+ 6848 5895
+ 6849 783
+ 6850 1
* 123 6834
+ 6852 6369
+ 5883 6853
+ 6854 5889
+ 6855 801
+ 6856 1
= 6851 6857
imp 6858 11
imp 6845 6859
imp 6860 11
imp 6861 11
all 6862
imp 6863 11
imp 6864 11
all 6865
imp 6866 11
imp 6867 11
all 6868
imp 6869 11
imp 6870 11
all 6871
imp 6872 11
imp 6873 11
all 6874
imp 6875 11
imp 6876 11
all 6877
imp 6878 11
imp 6879 11
all 6880
imp 6881 11
imp 6882 11
all 6883
imp 6884 11
+ 1551 860
+ 604 6886
+ 4881 866
+ 608 6888
= 6887 6889
+ 1571 874
+ 615 6891
+ 1536 880
+ 620 6893
= 6892 6894
imp 6895 11
imp 6890 6896
imp 6897 11
imp 6898 11
all 6899
imp 6900 11
imp 6901 11
all 6902
imp 6903 11
imp 6904 11
all 6905
imp 6906 11
imp 6907 11
all 6908
imp 6909 11
+ 1561 899
+ 1561 901
+ 1561 903
* 6912 6913
+ 731 906
+ 731 908
* 6915 6916
+ 6914 6917
+ 736 913
+ 733 916
* 6919 6920
+ 733 920
+ 736 923
* 6922 6923
+ 6921 6924
+ 6918 6925
* 6911 6926
+ 731 929
* 6915 6913
* 6912 6916
+ 6929 6930
* 6922 6920
* 6919 6923
+ 6932 6933
+ 6931 6934
* 6928 6935
+ 6927 6936
+ 736 941
* 6912 6920
* 6915 6923
+ 6939 6940
* 6922 6913
* 6919 6916
+ 6942 6943
+ 6941 6944
+ 6945 6925
* 6938 6946
+ 733 953
* 6915 6920
* 6912 6923
+ 6949 6950
* 6919 6913
* 6922 6916
+ 6952 6953
+ 6951 6954
+ 6955 6934
* 6948 6956
+ 6947 6957
+ 6937 6958
* 42 119
+ 6494 6960
+ 6961 6040
+ 6959 6962
* 6928 6926
* 6911 6935
+ 6964 6965
* 6948 6946
* 6938 6956
+ 6967 6968
+ 6966 6969
* 42 116
+ 6971 6483
+ 6972 6027
+ 6970 6973
= 6963 6974
* 6911 6946
* 6928 6956
+ 6976 6977
* 6948 6926
* 6938 6935
+ 6979 6980
+ 6978 6981
+ 6982 6958
* 42 123
+ 6520 6984
+ 6985 6003
+ 6986 6040
+ 6983 6987
* 6928 6946
* 6911 6956
+ 6989 6990
* 6938 6926
* 6948 6935
+ 6992 6993
+ 6991 6994
+ 6995 6969
* 42 126
+ 6997 6507
+ 6998 6014
+ 6999 6027
+ 6996 7000
= 6988 7001
imp 7002 11
imp 6975 7003
imp 7004 11
imp 7005 11
imp 6910 7006
imp 7007 11
imp 7008 11
imp 853 7009
imp 7010 11
imp 7011 11
imp 6885 7012
imp 7013 11
imp 7014 11
imp 730 7015
imp 7016 11
imp 7017 11
imp 6833 7018
imp 7019 11
imp 7020 11
all 7021
imp 7022 11
imp 7023 11
all 7024
imp 7025 11
imp 7026 11
all 7027
imp 7028 11
imp 7029 11
all 7030
imp 7031 11
imp 6812 7032
all 7033
all 7034
all 7035
all 7036
all 7037
all 7038
all 7039
all 7040
+ 46 1
= 7042 6564
imp 6083 11
imp 7043 7044
imp 7045 11
imp 7046 11
+ 27 1561
+ 36 1571
= 7048 7049
+ 41 733
+ 45 731
= 7051 7052
imp 7053 11
imp 7050 7054
imp 7055 11
imp 7056 11
all 7057
imp 7058 11
imp 7059 11
all 7060
imp 7061 11
imp 7062 11
all 7063
imp 7064 11
imp 7065 11
all 7066
imp 7067 11
imp 7068 11
* 16 1571
+ 7070 6597
+ 7071 6128
+ 5381 7072
+ 7073 1
* 19 1571
+ 7075 6592
+ 7076 6122
+ 5386 7077
+ 7078 18
= 7074 7079
* 22 1571
+ 7081 6609
+ 6111 7082
+ 7083 6128
+ 5393 7084
+ 7085 1
* 24 1571
+ 7087 6603
+ 6116 7088
+ 7089 6122
+ 5399 7090
+ 7091 1
= 7086 7092
imp 7093 11
imp 7080 7094
imp 7095 11
imp 7096 11
all 7097
imp 7098 11
imp 7099 11
all 7100
imp 7101 11
imp 7102 11
all 7103
imp 7104 11
imp 7105 11
all 7106
imp 7107 11
imp 7108 11
all 7109
imp 7110 11
imp 7111 11
all 7112
imp 7113 11
imp 7114 11
all 7115
imp 7116 11
imp 7117 11
all 7118
imp 7119 11
+ 1833 6176
+ 7121 1
+ 1816 6171
+ 7123 18
= 7122 7124
+ 1784 6162
+ 7126 6176
+ 7127 1
+ 1799 6166
+ 7129 6171
+ 7130 1
= 7128 7131
imp 7132 11
imp 7125 7133
imp 7134 11
imp 7135 11
all 7136
imp 7137 11
imp 7138 11
all 7139
imp 7140 11
imp 7141 11
all 7142
imp 7143 11
imp 7144 11
all 7145
imp 7146 11
* 1571 1571
+ 7148 6674
+ 7149 6202
+ 7150 19
* 1561 1571
* 1571 1561
+ 7152 7153
+ 7154 6197
+ 7155 16
= 7151 7156
* 1571 731
+ 7158 6684
* 731 1571
+ 7160 6686
+ 7159 7161
+ 7162 6202
+ 7163 24
* 1571 733
+ 6679 7165
* 733 1571
+ 7167 6678
+ 7166 7168
+ 7169 6197
+ 7170 22
= 7164 7171
imp 7172 11
imp 7157 7173
imp 7174 11
+ 7072 70
+ 7077 72
= 7176 7177
+ 7084 316
+ 7090 318
= 7179 7180
imp 7181 11
imp 7178 7182
imp 7183 11
imp 7184 11
imp 7175 7185
imp 7186 11
imp 7187 11
all 7188
imp 7189 11
imp 7190 11
all 7191
imp 7192 11
imp 7193 11
all 7194
imp 7195 11
imp 7196 11
all 7197
imp 7198 11
+ 5117 385
+ 5122 394
= 7200 7201
+ 5129 405
+ 5135 415
= 7203 7204
imp 7205 11
imp 7202 7206
imp 7207 11
imp 7208 11
imp 5228 7209
imp 7210 11
imp 7211 11
all 7212
imp 7213 11
imp 7214 11
all 7215
imp 7216 11
imp 7217 11
all 7218
imp 7219 11
imp 7220 11
all 7221
imp 7222 11
+ 2945 119
+ 2951 116
= 7224 7225
+ 2960 123
+ 2968 126
= 7227 7228
imp 7229 11
imp 7226 7230
imp 7231 11
imp 7232 11
imp 3061 7233
imp 7234 11
imp 7235 11
all 7236
imp 7237 11
imp 7238 11
all 7239
imp 7240 11
imp 7241 11
all 7242
imp 7243 11
imp 7244 11
all 7245
imp 7246 11
+ 98 116
+ 7248 5172
+ 96 119
+ 7250 5168
= 7249 7251
+ 548 5183
+ 558 5178
= 7253 7254
imp 7255 11
imp 7252 7256
imp 7257 11
imp 7258 11
imp 7247 7259
imp 7260 11
imp 7261 11
imp 7223 7262
imp 7263 11
imp 7264 11
imp 7199 7265
imp 7266 11
imp 7267 11
imp 7147 7268
imp 7269 11
imp 7270 11
imp 7120 7271
imp 7272 11
imp 7273 11
imp 2897 7274
imp 7275 11
imp 7276 11
imp 5114 7277
imp 7278 11
imp 7279 11
imp 7069 7280
imp 7281 11
imp 7282 11
imp 7047 7283
imp 7284 11
+ 604 738
+ 608 736
= 7286 7287
+ 615 120
+ 620 117
= 7289 7290
imp 7291 11
imp 7288 7292
imp 7293 11
imp 7294 11
all 7295
imp 7296 11
imp 7297 11
all 7298
imp 7299 11
imp 7300 11
all 7301
imp 7302 11
imp 7303 11
all 7304
imp 7305 11
v n49
* 116 7307
+ 7308 6840
+ 7309 6376
+ 7310 748
+ 7311 1
* 119 7307
+ 7313 6835
+ 7314 6370
+ 7315 764
+ 7316 18
= 7312 7317
* 126 7307
+ 7319 6852
+ 6359 7320
+ 7321 6376
+ 7322 783
+ 7323 1
* 123 7307
+ 7325 6846
+ 6364 7326
+ 7327 6370
+ 7328 801
+ 7329 1
= 7324 7330
imp 7331 11
imp 7318 7332
imp 7333 11
imp 7334 11
all 7335
imp 7336 11
imp 7337 11
all 7338
imp 7339 11
imp 7340 11
all 7341
imp 7342 11
imp 7343 11
all 7344
imp 7345 11
imp 7346 11
all 7347
imp 7348 11
imp 7349 11
all 7350
imp 7351 11
imp 7352 11
all 7353
imp 7354 11
imp 7355 11
all 7356
imp 7357 11
+ 4881 860
+ 604 7359
+ 5378 866
+ 608 7361
= 7360 7362
+ 1536 874
+ 615 7364
+ 1551 880
+ 620 7366
= 7365 7367
imp 7368 11
imp 7363 7369
imp 7370 11
imp 7371 11
all 7372
imp 7373 11
imp 7374 11
all 7375
imp 7376 11
imp 7377 11
all 7378
imp 7379 11
imp 7380 11
all 7381
imp 7382 11
+ 1571 899
+ 1571 901
+ 1571 903
* 7385 7386
+ 1561 906
+ 1561 908
* 7388 7389
+ 7387 7390
+ 733 913
+ 731 916
* 7392 7393
+ 731 920
+ 733 923
* 7395 7396
+ 7394 7397
+ 7391 7398
* 7384 7399
+ 1561 929
* 7388 7386
* 7385 7389
+ 7402 7403
* 7395 7393
* 7392 7396
+ 7405 7406
+ 7404 7407
* 7401 7408
+ 7400 7409
+ 733 941
* 7385 7393
* 7388 7396
+ 7412 7413
* 7395 7386
* 7392 7389
+ 7415 7416
+ 7414 7417
+ 7418 7398
* 7411 7419
+ 731 953
* 7388 7393
* 7385 7396
+ 7422 7423
* 7392 7386
* 7395 7389
+ 7425 7426
+ 7424 7427
+ 7428 7407
* 7421 7429
+ 7420 7430
+ 7410 7431
* 46 119
+ 6971 7433
+ 7434 6521
+ 7432 7435
* 7401 7399
* 7384 7408
+ 7437 7438
* 7421 7419
* 7411 7429
+ 7440 7441
+ 7439 7442
* 46 116
+ 7444 6960
+ 7445 6508
+ 7443 7446
= 7436 7447
* 7384 7419
* 7401 7429
+ 7449 7450
* 7421 7399
* 7411 7408
+ 7452 7453
+ 7451 7454
+ 7455 7431
* 46 123
+ 6997 7457
+ 7458 6484
+ 7459 6521
+ 7456 7460
* 7401 7419
* 7384 7429
+ 7462 7463
* 7411 7399
* 7421 7408
+ 7465 7466
+ 7464 7467
+ 7468 7442
* 46 126
+ 7470 6984
+ 7471 6495
+ 7472 6508
+ 7469 7473
= 7461 7474
imp 7475 11
imp 7448 7476
imp 7477 11
imp 7478 11
imp 7383 7479
imp 7480 11
imp 7481 11
imp 853 7482
imp 7483 11
imp 7484 11
imp 7358 7485
imp 7486 11
imp 7487 11
imp 730 7488
imp 7489 11
imp 7490 11
imp 7306 7491
imp 7492 11
imp 7493 11
all 7494
imp 7495 11
imp 7496 11
all 7497
imp 7498 11
imp 7499 11
all 7500
imp 7501 11
imp 7502 11
all 7503
imp 7504 11
imp 7285 7505
all 7506
all 7507
all 7508
all 7509
all 7510
all 7511
all 7512
all 7513
all 7514
+ 28 1
= 7516 7042
imp 6565 11
imp 7517 7518
imp 7519 11
imp 7520 11
+ 27 1571
+ 36 1536
= 7522 7523
+ 41 731
+ 45 1561
= 7525 7526
imp 7527 11
imp 7524 7528
imp 7529 11
imp 7530 11
all 7531
imp 7532 11
imp 7533 11
all 7534
imp 7535 11
imp 7536 11
all 7537
imp 7538 11
imp 7539 11
all 7540
imp 7541 11
imp 7542 11
* 16 1536
+ 7544 7075
+ 7545 6610
+ 5879 7546
+ 7547 1
* 19 1536
+ 7549 7070
+ 7550 6604
+ 5884 7551
+ 7552 18
= 7548 7553
* 22 1536
+ 7555 7087
+ 6593 7556
+ 7557 6610
+ 5891 7558
+ 7559 1
* 24 1536
+ 7561 7081
+ 6598 7562
+ 7563 6604
+ 5897 7564
+ 7565 1
= 7560 7566
imp 7567 11
imp 7554 7568
imp 7569 11
imp 7570 11
all 7571
imp 7572 11
imp 7573 11
all 7574
imp 7575 11
imp 7576 11
all 7577
imp 7578 11
imp 7579 11
all 7580
imp 7581 11
imp 7582 11
all 7583
imp 7584 11
imp 7585 11
all 7586
imp 7587 11
imp 7588 11
all 7589
imp 7590 11
imp 7591 11
all 7592
imp 7593 11
+ 1779 1815
+ 7595 6654
+ 7596 1
+ 1831 1795
+ 7598 6650
+ 7599 18
= 7597 7600
+ 1811 1798
+ 7602 6643
+ 7603 6654
+ 7604 1
+ 1782 1829
+ 7606 6646
+ 7607 6650
+ 7608 1
= 7605 7609
imp 7610 11
imp 7601 7611
imp 7612 11
imp 7613 11
all 7614
imp 7615 11
imp 7616 11
all 7617
imp 7618 11
imp 7619 11
all 7620
imp 7621 11
imp 7622 11
all 7623
imp 7624 11
* 1536 1536
+ 7626 7148
+ 7627 6680
+ 7628 19
* 1571 1536
* 1536 1571
+ 7630 7631
+ 7632 6675
+ 7633 16
= 7629 7634
* 1536 1561
+ 7636 7158
* 1561 1536
+ 7638 7160
+ 7637 7639
+ 7640 6680
+ 7641 24
* 1536 731
+ 7153 7643
* 731 1536
+ 7645 7152
+ 7644 7646
+ 7647 6675
+ 7648 22
= 7642 7649
imp 7650 11
imp 7635 7651
imp 7652 11
+ 7546 311
+ 7551 65
= 7654 7655
+ 7558 316
+ 7564 318
= 7657 7658
imp 7659 11
imp 7656 7660
imp 7661 11
imp 7662 11
imp 7653 7663
imp 7664 11
imp 7665 11
all 7666
imp 7667 11
imp 7668 11
all 7669
imp 7670 11
imp 7671 11
all 7672
imp 7673 11
imp 7674 11
all 7675
imp 7676 11
+ 5613 385
+ 5618 394
= 7678 7679
+ 5625 405
+ 5631 415
= 7681 7682
imp 7683 11
imp 7680 7684
imp 7685 11
imp 7686 11
imp 5724 7687
imp 7688 11
imp 7689 11
all 7690
imp 7691 11
imp 7692 11
all 7693
imp 7694 11
imp 7695 11
all 7696
imp 7697 11
imp 7698 11
all 7699
imp 7700 11
+ 3564 119
+ 3570 116
= 7702 7703
+ 3579 123
+ 3587 126
= 7705 7706
imp 7707 11
imp 7704 7708
imp 7709 11
imp 7710 11
imp 3680 7711
imp 7712 11
imp 7713 11
all 7714
imp 7715 11
imp 7716 11
all 7717
imp 7718 11
imp 7719 11
all 7720
imp 7721 11
imp 7722 11
all 7723
imp 7724 11
+ 91 116
+ 7726 5668
+ 538 5664
= 7727 7728
+ 548 5679
+ 558 5674
= 7730 7731
imp 7732 11
imp 7729 7733
imp 7734 11
imp 7735 11
imp 7725 7736
imp 7737 11
imp 7738 11
imp 7701 7739
imp 7740 11
imp 7741 11
imp 7677 7742
imp 7743 11
imp 7744 11
imp 7625 7745
imp 7746 11
imp 7747 11
imp 7594 7748
imp 7749 11
imp 7750 11
imp 3516 7751
imp 7752 11
imp 7753 11
imp 5610 7754
imp 7755 11
imp 7756 11
imp 7543 7757
imp 7758 11
imp 7759 11
imp 7521 7760
imp 7761 11
+ 604 736
+ 608 733
= 7763 7764
+ 615 117
+ 620 738
= 7766 7767
imp 7768 11
imp 7765 7769
imp 7770 11
imp 7771 11
all 7772
imp 7773 11
imp 7774 11
all 7775
imp 7776 11
imp 7777 11
all 7778
imp 7779 11
imp 7780 11
all 7781
imp 7782 11
v n50
* 116 7784
+ 7785 7313
+ 7786 6853
+ 7787 748
+ 7788 1
* 119 7784
+ 7790 7308
+ 7791 6847
+ 7792 764
+ 7793 18
= 7789 7794
* 126 7784
+ 7796 7325
+ 6836 7797
+ 7798 6853
+ 7799 783
+ 7800 1
* 123 7784
+ 7802 7319
+ 6841 7803
+ 7804 6847
+ 7805 801
+ 7806 1
= 7801 7807
imp 7808 11
imp 7795 7809
imp 7810 11
imp 7811 11
all 7812
imp 7813 11
imp 7814 11
all 7815
imp 7816 11
imp 7817 11
all 7818
imp 7819 11
imp 7820 11
all 7821
imp 7822 11
imp 7823 11
all 7824
imp 7825 11
imp 7826 11
all 7827
imp 7828 11
imp 7829 11
all 7830
imp 7831 11
imp 7832 11
all 7833
imp 7834 11
+ 5378 860
+ 604 7836
+ 5876 866
+ 608 7838
= 7837 7839
+ 1551 874
+ 615 7841
+ 4881 880
+ 620 7843
= 7842 7844
imp 7845 11
imp 7840 7846
imp 7847 11
imp 7848 11
all 7849
imp 7850 11
imp 7851 11
all 7852
imp 7853 11
imp 7854 11
all 7855
imp 7856 11
imp 7857 11
all 7858
imp 7859 11
+ 1536 899
+ 1536 901
+ 1536 903
* 7862 7863
+ 1571 906
+ 1571 908
* 7865 7866
+ 7864 7867
+ 731 913
+ 1561 916
* 7869 7870
+ 1561 920
+ 731 923
* 7872 7873
+ 7871 7874
+ 7868 7875
* 7861 7876
+ 1571 929
* 7865 7863
* 7862 7866
+ 7879 7880
* 7872 7870
* 7869 7873
+ 7882 7883
+ 7881 7884
* 7878 7885
+ 7877 7886
+ 731 941
* 7862 7870
* 7865 7873
+ 7889 7890
* 7872 7863
* 7869 7866
+ 7892 7893
+ 7891 7894
+ 7895 7875
* 7888 7896
+ 1561 953
* 7865 7870
* 7862 7873
+ 7899 7900
* 7869 7863
* 7872 7866
+ 7902 7903
+ 7901 7904
+ 7905 7884
* 7898 7906
+ 7897 7907
+ 7887 7908
* 28 119
+ 7444 7910
+ 7911 6998
+ 7909 7912
* 7878 7876
* 7861 7885
+ 7914 7915
* 7898 7896
* 7888 7906
+ 7917 7918
+ 7916 7919
* 28 116
+ 7921 7433
+ 7922 6985
+ 7920 7923
= 7913 7924
* 7861 7896
* 7878 7906
+ 7926 7927
* 7898 7876
* 7888 7885
+ 7929 7930
+ 7928 7931
+ 7932 7908
* 28 123
+ 7470 7934
+ 7935 6961
+ 7936 6998
+ 7933 7937
* 7878 7896
* 7861 7906
+ 7939 7940
* 7888 7876
* 7898 7885
+ 7942 7943
+ 7941 7944
+ 7945 7919
* 28 126
+ 7947 7457
+ 7948 6972
+ 7949 6985
+ 7946 7950
= 7938 7951
imp 7952 11
imp 7925 7953
imp 7954 11
imp 7955 11
imp 7860 7956
imp 7957 11
imp 7958 11
imp 853 7959
imp 7960 11
imp 7961 11
imp 7835 7962
imp 7963 11
imp 7964 11
imp 730 7965
imp 7966 11
imp 7967 11
imp 7783 7968
imp 7969 11
imp 7970 11
all 7971
imp 7972 11
imp 7973 11
all 7974
imp 7975 11
imp 7976 11
all 7977
imp 7978 11
imp 7979 11
all 7980
imp 7981 11
imp 7762 7982
all 7983
all 7984
all 7985
all 7986
all 7987
all 7988
all 7989
all 7990
all 7991
all 7992
+ 37 1
= 7994 7516
imp 7043 11
imp 7995 7996
imp 7997 11
imp 7998 11
+ 27 1536
+ 36 1551
= 8000 8001
+ 41 1561
+ 45 1571
= 8003 8004
imp 8005 11
imp 8002 8006
imp 8007 11
imp 8008 11
all 8009
imp 8010 11
imp 8011 11
all 8012
imp 8013 11
imp 8014 11
all 8015
imp 8016 11
imp 8017 11
all 8018
imp 8019 11
imp 8020 11
* 16 1551
+ 8022 7549
+ 8023 7088
+ 6360 8024
+ 8025 1
* 19 1551
+ 8027 7544
+ 8028 7082
+ 6365 8029
+ 8030 18
= 8026 8031
* 22 1551
+ 8033 7561
+ 7071 8034
+ 8035 7088
+ 6372 8036
+ 8037 1
* 24 1551
+ 8039 7555
+ 7076 8040
+ 8041 7082
+ 6378 8042
+ 8043 1
= 8038 8044
imp 8045 11
imp 8032 8046
imp 8047 11
imp 8048 11
all 8049
imp 8050 11
imp 8051 11
all 8052
imp 8053 11
imp 8054 11
all 8055
imp 8056 11
imp 8057 11
all 8058
imp 8059 11
imp 8060 11
all 8061
imp 8062 11
imp 8063 11
all 8064
imp 8065 11
imp 8066 11
all 8067
imp 8068 11
imp 8069 11
all 8070
imp 8071 11
+ 1800 1
+ 1785 18
= 8073 8074
+ 1835 1
+ 1818 1
= 8076 8077
imp 8078 11
imp 8075 8079
imp 8080 11
imp 8081 11
all 8082
imp 8083 11
imp 8084 11
all 8085
imp 8086 11
imp 8087 11
all 8088
imp 8089 11
imp 8090 11
all 8091
imp 8092 11
* 1551 1551
+ 8094 7626
+ 8095 7154
+ 8096 19
* 1536 1551
* 1551 1536
+ 8098 8099
+ 8100 7149
+ 8101 16
= 8097 8102
* 1551 1571
+ 8104 7636
* 1571 1551
+ 8106 7638
+ 8105 8107
+ 8108 7154
+ 8109 24
* 1551 1561
+ 7631 8111
* 1561 1551
+ 8113 7630
+ 8112 8114
+ 8115 7149
+ 8116 22
= 8110 8117
imp 8118 11
imp 8103 8119
imp 8120 11
+ 8024 311
+ 8029 313
= 8122 8123
+ 8036 316
+ 8042 318
= 8125 8126
imp 8127 11
imp 8124 8128
imp 8129 11
imp 8130 11
imp 8121 8131
imp 8132 11
imp 8133 11
all 8134
imp 8135 11
imp 8136 11
all 8137
imp 8138 11
imp 8139 11
all 8140
imp 8141 11
imp 8142 11
all 8143
imp 8144 11
+ 6112 385
+ 6117 394
= 8146 8147
+ 6124 405
+ 6130 415
= 8149 8150
imp 8151 11
imp 8148 8152
imp 8153 11
imp 8154 11
imp 6223 8155
imp 8156 11
imp 8157 11
all 8158
imp 8159 11
imp 8160 11
all 8161
imp 8162 11
imp 8163 11
all 8164
imp 8165 11
imp 8166 11
all 8167
imp 8168 11
+ 4141 119
+ 4146 116
= 8170 8171
+ 4153 123
+ 4159 126
= 8173 8174
imp 8175 11
imp 8172 8176
imp 8177 11
imp 8178 11
imp 4252 8179
imp 8180 11
imp 8181 11
all 8182
imp 8183 11
imp 8184 11
all 8185
imp 8186 11
imp 8187 11
all 8188
imp 8189 11
imp 8190 11
all 8191
imp 8192 11
+ 529 6167
+ 538 6163
= 8194 8195
+ 548 6178
+ 558 6173
= 8197 8198
imp 8199 11
imp 8196 8200
imp 8201 11
imp 8202 11
imp 8193 8203
imp 8204 11
imp 8205 11
imp 8169 8206
imp 8207 11
imp 8208 11
imp 8145 8209
imp 8210 11
imp 8211 11
imp 8093 8212
imp 8213 11
imp 8214 11
imp 8072 8215
imp 8216 11
imp 8217 11
imp 4137 8218
imp 8219 11
imp 8220 11
imp 6109 8221
imp 8222 11
imp 8223 11
imp 8021 8224
imp 8225 11
imp 8226 11
imp 7999 8227
imp 8228 11
+ 604 733
+ 608 731
= 8230 8231
+ 615 738
+ 620 736
= 8233 8234
imp 8235 11
imp 8232 8236
imp 8237 11
imp 8238 11
all 8239
imp 8240 11
imp 8241 11
all 8242
imp 8243 11
imp 8244 11
all 8245
imp 8246 11
imp 8247 11
all 8248
imp 8249 11
v n51
* 116 8251
+ 8252 7790
+ 8253 7326
+ 8254 748
+ 8255 1
* 119 8251
+ 8257 7785
+ 8258 7320
+ 8259 764
+ 8260 18
= 8256 8261
* 126 8251
+ 8263 7802
+ 7309 8264
+ 8265 7326
+ 8266 783
+ 8267 1
* 123 8251
+ 8269 7796
+ 7314 8270
+ 8271 7320
+ 8272 801
+ 8273 1
= 8268 8274
imp 8275 11
imp 8262 8276
imp 8277 11
imp 8278 11
all 8279
imp 8280 11
imp 8281 11
all 8282
imp 8283 11
imp 8284 11
all 8285
imp 8286 11
imp 8287 11
all 8288
imp 8289 11
imp 8290 11
all 8291
imp 8292 11
imp 8293 11
all 8294
imp 8295 11
imp 8296 11
all 8297
imp 8298 11
imp 8299 11
all 8300
imp 8301 11
+ 5876 860
+ 604 8303
+ 6357 866
+ 608 8305
= 8304 8306
+ 4881 874
+ 615 8308
+ 5378 880
+ 620 8310
= 8309 8311
imp 8312 11
imp 8307 8313
imp 8314 11
imp 8315 11
all 8316
imp 8317 11
imp 8318 11
all 8319
imp 8320 11
imp 8321 11
all 8322
imp 8323 11
imp 8324 11
all 8325
imp 8326 11
+ 1551 899
+ 1551 901
+ 1551 903
* 8329 8330
+ 1536 906
+ 1536 908
* 8332 8333
+ 8331 8334
+ 1561 913
+ 1571 916
* 8336 8337
+ 1571 920
+ 1561 923
* 8339 8340
+ 8338 8341
+ 8335 8342
* 8328 8343
+ 1536 929
* 8332 8330
* 8329 8333
+ 8346 8347
* 8339 8337
* 8336 8340
+ 8349 8350
+ 8348 8351
* 8345 8352
+ 8344 8353
+ 1561 941
* 8329 8337
* 8332 8340
+ 8356 8357
* 8339 8330
* 8336 8333
+ 8359 8360
+ 8358 8361
+ 8362 8342
* 8355 8363
+ 1571 953
* 8332 8337
* 8329 8340
+ 8366 8367
* 8336 8330
* 8339 8333
+ 8369 8370
+ 8368 8371
+ 8372 8351
* 8365 8373
+ 8364 8374
+ 8354 8375
* 37 119
+ 7921 8377
+ 8378 7471
+ 8376 8379
* 8345 8343
* 8328 8352
+ 8381 8382
* 8365 8363
* 8355 8373
+ 8384 8385
+ 8383 8386
* 37 116
+ 8388 7910
+ 8389 7458
+ 8387 8390
= 8380 8391
* 8328 8363
* 8345 8373
+ 8393 8394
* 8365 8343
* 8355 8352
+ 8396 8397
+ 8395 8398
+ 8399 8375
* 37 123
+ 7947 8401
+ 8402 7434
+ 8403 7471
+ 8400 8404
* 8345 8363
* 8328 8373
+ 8406 8407
* 8355 8343
* 8365 8352
+ 8409 8410
+ 8408 8411
+ 8412 8386
* 37 126
+ 8414 7934
+ 8415 7445
+ 8416 7458
+ 8413 8417
= 8405 8418
imp 8419 11
imp 8392 8420
imp 8421 11
imp 8422 11
imp 8327 8423
imp 8424 11
imp 8425 11
imp 853 8426
imp 8427 11
imp 8428 11
imp 8302 8429
imp 8430 11
imp 8431 11
imp 730 8432
imp 8433 11
imp 8434 11
imp 8250 8435
imp 8436 11
imp 8437 11
all 8438
imp 8439 11
imp 8440 11
all 8441
imp 8442 11
imp 8443 11
all 8444
imp 8445 11
imp 8446 11
all 8447
imp 8448 11
imp 8229 8449
all 8450
all 8451
all 8452
all 8453
all 8454
all 8455
all 8456
all 8457
all 8458
all 8459
all 8460
+ 127 1
= 8462 7994
imp 7517 11
imp 8463 8464
imp 8465 11
imp 8466 11
+ 27 1551
+ 36 4881
= 8468 8469
+ 41 1571
+ 45 1536
= 8471 8472
imp 8473 11
imp 8470 8474
imp 8475 11
imp 8476 11
all 8477
imp 8478 11
imp 8479 11
all 8480
imp 8481 11
imp 8482 11
all 8483
imp 8484 11
imp 8485 11
all 8486
imp 8487 11
imp 8488 11
* 16 4881
+ 8490 8027
+ 8491 7562
+ 6837 8492
+ 8493 1
* 19 4881
+ 8495 8022
+ 8496 7556
+ 6842 8497
+ 8498 18
= 8494 8499
* 22 4881
+ 8501 8039
+ 7545 8502
+ 8503 7562
+ 6849 8504
+ 8505 1
* 24 4881
+ 8507 8033
+ 7550 8508
+ 8509 7556
+ 6855 8510
+ 8511 1
= 8506 8512
imp 8513 11
imp 8500 8514
imp 8515 11
imp 8516 11
all 8517
imp 8518 11
imp 8519 11
all 8520
imp 8521 11
imp 8522 11
all 8523
imp 8524 11
imp 8525 11
all 8526
imp 8527 11
imp 8528 11
all 8529
imp 8530 11
imp 8531 11
all 8532
imp 8533 11
imp 8534 11
all 8535
imp 8536 11
imp 8537 11
all 8538
imp 8539 11
* 127 16
+ 8541 1780
+ 224 1829
+ 8542 8543
+ 8544 1
* 127 19
+ 1794 8546
+ 1811 233
+ 8547 8548
+ 8549 18
= 8545 8550
* 127 22
+ 8552 1812
+ 1779 242
+ 8553 8554
+ 8555 8543
+ 8556 1
* 127 24
+ 1828 8558
+ 250 1795
+ 8559 8560
+ 8561 8548
+ 8562 1
= 8557 8563
imp 8564 11
imp 8551 8565
imp 8566 11
imp 8567 11
all 8568
imp 8569 11
imp 8570 11
all 8571
imp 8572 11
imp 8573 11
all 8574
imp 8575 11
imp 8576 11
all 8577
imp 8578 11
* 4881 4881
+ 8580 8094
+ 8581 7632
+ 8582 19
* 1551 4881
* 4881 1551
+ 8584 8585
+ 8586 7627
+ 8587 16
= 8583 8588
* 4881 1536
+ 8590 8104
* 1536 4881
+ 8592 8106
+ 8591 8593
+ 8594 7632
+ 8595 24
* 4881 1571
+ 8099 8597
* 1571 4881
+ 8599 8098
+ 8598 8600
+ 8601 7627
+ 8602 22
= 8596 8603
imp 8604 11
imp 8589 8605
imp 8606 11
+ 8492 311
+ 8497 313
= 8608 8609
+ 8504 316
+ 8510 318
= 8611 8612
imp 8613 11
imp 8610 8614
imp 8615 11
imp 8616 11
imp 8607 8617
imp 8618 11
imp 8619 11
all 8620
imp 8621 11
imp 8622 11
all 8623
imp 8624 11
imp 8625 11
all 8626
imp 8627 11
imp 8628 11
all 8629
imp 8630 11
+ 6594 385
+ 6599 394
= 8632 8633
+ 6606 405
+ 6612 415
= 8635 8636
imp 8637 11
imp 8634 8638
imp 8639 11
imp 8640 11
imp 6701 8641
imp 8642 11
imp 8643 11
all 8644
imp 8645 11
imp 8646 11
all 8647
imp 8648 11
imp 8649 11
all 8650
imp 8651 11
imp 8652 11
all 8653
imp 8654 11
+ 4619 119
+ 4624 116
= 8656 8657
+ 4631 123
+ 4637 126
= 8659 8660
imp 8661 11
imp 8658 8662
imp 8663 11
imp 8664 11
imp 4730 8665
imp 8666 11
imp 8667 11
all 8668
imp 8669 11
imp 8670 11
all 8671
imp 8672 11
imp 8673 11
all 8674
imp 8675 11
imp 8676 11
all 8677
imp 8678 11
+ 5671 534
+ 6646 8680
+ 529 8681
+ 542 5676
+ 6643 8683
+ 538 8684
= 8682 8685
+ 552 5666
+ 6654 8687
+ 8688 8680
+ 548 8689
+ 5662 563
+ 6650 8691
+ 8692 8683
+ 558 8693
= 8690 8694
imp 8695 11
imp 8686 8696
imp 8697 11
imp 8698 11
imp 8679 8699
imp 8700 11
imp 8701 11
imp 8655 8702
imp 8703 11
imp 8704 11
imp 8631 8705
imp 8706 11
imp 8707 11
imp 8579 8708
imp 8709 11
imp 8710 11
imp 8540 8711
imp 8712 11
imp 8713 11
imp 4615 8714
imp 8715 11
imp 8716 11
imp 6591 8717
imp 8718 11
imp 8719 11
imp 8489 8720
imp 8721 11
imp 8722 11
imp 8467 8723
imp 8724 11
+ 604 731
+ 608 1561
= 8726 8727
+ 615 736
+ 620 733
= 8729 8730
imp 8731 11
imp 8728 8732
imp 8733 11
imp 8734 11
all 8735
imp 8736 11
imp 8737 11
all 8738
imp 8739 11
imp 8740 11
all 8741
imp 8742 11
imp 8743 11
all 8744
imp 8745 11
v n52
* 116 8747
+ 8748 8257
+ 8749 7803
+ 8750 748
+ 8751 1
* 119 8747
+ 8753 8252
+ 8754 7797
+ 8755 764
+ 8756 18
= 8752 8757
* 126 8747
+ 8759 8269
+ 7786 8760
+ 8761 7803
+ 8762 783
+ 8763 1
* 123 8747
+ 8765 8263
+ 7791 8766
+ 8767 7797
+ 8768 801
+ 8769 1
= 8764 8770
imp 8771 11
imp 8758 8772
imp 8773 11
imp 8774 11
all 8775
imp 8776 11
imp 8777 11
all 8778
imp 8779 11
imp 8780 11
all 8781
imp 8782 11
imp 8783 11
all 8784
imp 8785 11
imp 8786 11
all 8787
imp 8788 11
imp 8789 11
all 8790
imp 8791 11
imp 8792 11
all 8793
imp 8794 11
imp 8795 11
all 8796
imp 8797 11
+ 6357 860
+ 604 8799
+ 6834 866
+ 608 8801
= 8800 8802
+ 5378 874
+ 615 8804
+ 5876 880
+ 620 8806
= 8805 8807
imp 8808 11
imp 8803 8809
imp 8810 11
imp 8811 11
all 8812
imp 8813 11
imp 8814 11
all 8815
imp 8816 11
imp 8817 11
all 8818
imp 8819 11
imp 8820 11
all 8821
imp 8822 11
+ 4881 899
+ 4881 901
+ 4881 903
* 8825 8826
+ 1551 906
+ 1551 908
* 8828 8829
+ 8827 8830
+ 1571 913
+ 1536 916
* 8832 8833
+ 1536 920
+ 1571 923
* 8835 8836
+ 8834 8837
+ 8831 8838
* 8824 8839
+ 1551 929
* 8828 8826
* 8825 8829
+ 8842 8843
* 8835 8833
* 8832 8836
+ 8845 8846
+ 8844 8847
* 8841 8848
+ 8840 8849
+ 1571 941
* 8825 8833
* 8828 8836
+ 8852 8853
* 8835 8826
* 8832 8829
+ 8855 8856
+ 8854 8857
+ 8858 8838
* 8851 8859
+ 1536 953
* 8828 8833
* 8825 8836
+ 8862 8863
* 8832 8826
* 8835 8829
+ 8865 8866
+ 8864 8867
+ 8868 8847
* 8861 8869
+ 8860 8870
+ 8850 8871
* 127 119
+ 8388 8873
+ 7947 970
+ 8874 8875
+ 8872 8876
* 8841 8839
* 8824 8848
+ 8878 8879
* 8861 8859
* 8851 8869
+ 8881 8882
+ 8880 8883
* 127 116
+ 8885 8377
+ 984 7934
+ 8886 8887
+ 8884 8888
= 8877 8889
* 8824 8859
* 8841 8869
+ 8891 8892
* 8861 8839
* 8851 8848
+ 8894 8895
+ 8893 8896
+ 8897 8871
* 127 123
+ 8414 8899
+ 1001 7910
+ 8900 8901
+ 8902 8875
+ 8898 8903
* 8841 8859
* 8824 8869
+ 8905 8906
* 8851 8839
* 8861 8848
+ 8908 8909
+ 8907 8910
+ 8911 8883
* 127 126
+ 8913 8401
+ 7921 1019
+ 8914 8915
+ 8916 8887
+ 8912 8917
= 8904 8918
imp 8919 11
imp 8890 8920
imp 8921 11
imp 8922 11
imp 8823 8923
imp 8924 11
imp 8925 11
imp 853 8926
imp 8927 11
imp 8928 11
imp 8798 8929
imp 8930 11
imp 8931 11
imp 730 8932
imp 8933 11
imp 8934 11
imp 8746 8935
imp 8936 11
imp 8937 11
all 8938
imp 8939 11
imp 8940 11
all 8941
imp 8942 11
imp 8943 11
all 8944
imp 8945 11
imp 8946 11
all 8947
imp 8948 11
imp 8725 8949
all 8950
all 8951
all 8952
all 8953
all 8954
all 8955
all 8956
all 8957
all 8958
all 8959
all 8960
all 8961
+ 124 1
= 8963 8462
imp 7995 11
imp 8964 8965
imp 8966 11
imp 8967 11
+ 27 4881
+ 36 5378
= 8969 8970
+ 41 1536
+ 45 1551
= 8972 8973
imp 8974 11
imp 8971 8975
imp 8976 11
imp 8977 11
all 8978
imp 8979 11
imp 8980 11
all 8981
imp 8982 11
imp 8983 11
all 8984
imp 8985 11
imp 8986 11
all 8987
imp 8988 11
imp 8989 11
* 16 5378
+ 8991 8495
+ 8992 8040
+ 7310 8993
+ 8994 1
* 19 5378
+ 8996 8490
+ 8997 8034
+ 7315 8998
+ 8999 18
= 8995 9000
* 22 5378
+ 9002 8507
+ 8023 9003
+ 9004 8040
+ 7322 9005
+ 9006 1
* 24 5378
+ 9008 8501
+ 8028 9009
+ 9010 8034
+ 7328 9011
+ 9012 1
= 9007 9013
imp 9014 11
imp 9001 9015
imp 9016 11
imp 9017 11
all 9018
imp 9019 11
imp 9020 11
all 9021
imp 9022 11
imp 9023 11
all 9024
imp 9025 11
imp 9026 11
all 9027
imp 9028 11
imp 9029 11
all 9030
imp 9031 11
imp 9032 11
all 9033
imp 9034 11
imp 9035 11
all 9036
imp 9037 11
imp 9038 11
all 9039
imp 9040 11
* 124 16
+ 9042 8546
+ 9043 226
+ 9044 1
* 124 19
+ 8541 9046
+ 9047 234
+ 9048 18
= 9045 9049
* 124 22
+ 9051 8558
+ 9052 243
+ 9053 226
+ 9054 1
* 124 24
+ 8552 9056
+ 9057 252
+ 9058 234
+ 9059 1
= 9055 9060
imp 9061 11
imp 9050 9062
imp 9063 11
imp 9064 11
all 9065
imp 9066 11
imp 9067 11
all 9068
imp 9069 11
imp 9070 11
all 9071
imp 9072 11
imp 9073 11
all 9074
imp 9075 11
* 5378 5378
+ 9077 8580
+ 9078 8100
+ 9079 19
* 4881 5378
* 5378 4881
+ 9081 9082
+ 9083 8095
+ 9084 16
= 9080 9085
* 5378 1551
+ 9087 8590
* 1551 5378
+ 9089 8592
+ 9088 9090
+ 9091 8100
+ 9092 24
* 5378 1536
+ 8585 9094
* 1536 5378
+ 9096 8584
+ 9095 9097
+ 9098 8095
+ 9099 22
= 9093 9100
imp 9101 11
imp 9086 9102
imp 9103 11
+ 8993 311
+ 8998 313
= 9105 9106
+ 9005 316
+ 9011 318
= 9108 9109
imp 9110 11
imp 9107 9111
imp 9112 11
imp 9113 11
imp 9104 9114
imp 9115 11
imp 9116 11
all 9117
imp 9118 11
imp 9119 11
all 9120
imp 9121 11
imp 9122 11
all 9123
imp 9124 11
imp 9125 11
all 9126
imp 9127 11
+ 7072 385
+ 7077 394
= 9129 9130
+ 7084 405
+ 7090 415
= 9132 9133
imp 9134 11
imp 9131 9135
imp 9136 11
imp 9137 11
imp 7175 9138
imp 9139 11
imp 9140 11
all 9141
imp 9142 11
imp 9143 11
all 9144
imp 9145 11
imp 9146 11
all 9147
imp 9148 11
imp 9149 11
all 9150
imp 9151 11
+ 5117 119
+ 5122 116
= 9153 9154
+ 5129 123
+ 5135 126
= 9156 9157
imp 9158 11
imp 9155 9159
imp 9160 11
imp 9161 11
imp 5228 9162
imp 9163 11
imp 9164 11
all 9165
imp 9166 11
imp 9167 11
all 9168
imp 9169 11
imp 9170 11
all 9171
imp 9172 11
imp 9173 11
all 9174
imp 9175 11
+ 1816 535
+ 529 9177
+ 1833 544
+ 538 9179
= 9178 9180
+ 1799 554
+ 9182 535
+ 548 9183
+ 1784 564
+ 9185 544
+ 558 9186
= 9184 9187
imp 9188 11
imp 9181 9189
imp 9190 11
imp 9191 11
imp 9176 9192
imp 9193 11
imp 9194 11
imp 9152 9195
imp 9196 11
imp 9197 11
imp 9128 9198
imp 9199 11
imp 9200 11
imp 9076 9201
imp 9202 11
imp 9203 11
imp 9041 9204
imp 9205 11
imp 9206 11
imp 5113 9207
imp 9208 11
imp 9209 11
imp 7069 9210
imp 9211 11
imp 9212 11
imp 8990 9213
imp 9214 11
imp 9215 11
imp 8968 9216
imp 9217 11
+ 604 1561
+ 608 1571
= 9219 9220
+ 615 733
+ 620 731
= 9222 9223
imp 9224 11
imp 9221 9225
imp 9226 11
imp 9227 11
all 9228
imp 9229 11
imp 9230 11
all 9231
imp 9232 11
imp 9233 11
all 9234
imp 9235 11
imp 9236 11
all 9237
imp 9238 11
v n53
* 116 9240
+ 9241 8753
+ 9242 8270
+ 9243 748
+ 9244 1
* 119 9240
+ 9246 8748
+ 9247 8264
+ 9248 764
+ 9249 18
= 9245 9250
* 126 9240
+ 9252 8765
+ 8253 9253
+ 9254 8270
+ 9255 783
+ 9256 1
* 123 9240
+ 9258 8759
+ 8258 9259
+ 9260 8264
+ 9261 801
+ 9262 1
= 9257 9263
imp 9264 11
imp 9251 9265
imp 9266 11
imp 9267 11
all 9268
imp 9269 11
imp 9270 11
all 9271
imp 9272 11
imp 9273 11
all 9274
imp 9275 11
imp 9276 11
all 9277
imp 9278 11
imp 9279 11
all 9280
imp 9281 11
imp 9282 11
all 9283
imp 9284 11
imp 9285 11
all 9286
imp 9287 11
imp 9288 11
all 9289
imp 9290 11
+ 6834 860
+ 604 9292
+ 7307 866
+ 608 9294
= 9293 9295
+ 5876 874
+ 615 9297
+ 6357 880
+ 620 9299
= 9298 9300
imp 9301 11
imp 9296 9302
imp 9303 11
imp 9304 11
all 9305
imp 9306 11
imp 9307 11
all 9308
imp 9309 11
imp 9310 11
all 9311
imp 9312 11
imp 9313 11
all 9314
imp 9315 11
+ 5378 899
+ 5378 901
+ 5378 903
* 9318 9319
+ 4881 906
+ 4881 908
* 9321 9322
+ 9320 9323
+ 1536 913
+ 1551 916
* 9325 9326
+ 1551 920
+ 1536 923
* 9328 9329
+ 9327 9330
+ 9324 9331
* 9317 9332
+ 4881 929
* 9321 9319
* 9318 9322
+ 9335 9336
* 9328 9326
* 9325 9329
+ 9338 9339
+ 9337 9340
* 9334 9341
+ 9333 9342
+ 1536 941
* 9318 9326
* 9321 9329
+ 9345 9346
* 9328 9319
* 9325 9322
+ 9348 9349
+ 9347 9350
+ 9351 9331
* 9344 9352
+ 1551 953
* 9321 9326
* 9318 9329
+ 9355 9356
* 9325 9319
* 9328 9322
+ 9358 9359
+ 9357 9360
+ 9361 9340
* 9354 9362
+ 9353 9363
+ 9343 9364
* 124 119
+ 8885 9366
+ 9367 971
+ 9365 9368
* 9334 9332
* 9317 9341
+ 9370 9371
* 9354 9352
* 9344 9362
+ 9373 9374
+ 9372 9375
* 124 116
+ 9377 8873
+ 9378 986
+ 9376 9379
= 9369 9380
* 9317 9352
* 9334 9362
+ 9382 9383
* 9354 9332
* 9344 9341
+ 9385 9386
+ 9384 9387
+ 9388 9364
* 124 123
+ 8913 9390
+ 9391 1003
+ 9392 971
+ 9389 9393
* 9334 9352
* 9317 9362
+ 9395 9396
* 9344 9332
* 9354 9341
+ 9398 9399
+ 9397 9400
+ 9401 9375
* 124 126
+ 9403 8899
+ 9404 1020
+ 9405 986
+ 9402 9406
= 9394 9407
imp 9408 11
imp 9381 9409
imp 9410 11
imp 9411 11
imp 9316 9412
imp 9413 11
imp 9414 11
imp 853 9415
imp 9416 11
imp 9417 11
imp 9291 9418
imp 9419 11
imp 9420 11
imp 730 9421
imp 9422 11
imp 9423 11
imp 9239 9424
imp 9425 11
imp 9426 11
all 9427
imp 9428 11
imp 9429 11
all 9430
imp 9431 11
imp 9432 11
all 9433
imp 9434 11
imp 9435 11
all 9436
imp 9437 11
imp 9218 9438
all 9439
all 9440
all 9441
all 9442
all 9443
all 9444
all 9445
all 9446
all 9447
all 9448
all 9449
all 9450
all 9451
+ 120 1
= 9453 8963
imp 8463 11
imp 9454 9455
imp 9456 11
imp 9457 11
+ 27 5378
+ 36 5876
= 9459 9460
+ 41 1551
+ 45 4881
= 9462 9463
imp 9464 11
imp 9461 9465
imp 9466 11
imp 9467 11
all 9468
imp 9469 11
imp 9470 11
all 9471
imp 9472 11
imp 9473 11
all 9474
imp 9475 11
imp 9476 11
all 9477
imp 9478 11
imp 9479 11
* 16 5876
+ 9481 8996
+ 9482 8508
+ 7787 9483
+ 9484 1
* 19 5876
+ 9486 8991
+ 9487 8502
+ 7792 9488
+ 9489 18
= 9485 9490
* 22 5876
+ 9492 9008
+ 8491 9493
+ 9494 8508
+ 7799 9495
+ 9496 1
* 24 5876
+ 9498 9002
+ 8496 9499
+ 9500 8502
+ 7805 9501
+ 9502 1
= 9497 9503
imp 9504 11
imp 9491 9505
imp 9506 11
imp 9507 11
all 9508
imp 9509 11
imp 9510 11
all 9511
imp 9512 11
imp 9513 11
all 9514
imp 9515 11
imp 9516 11
all 9517
imp 9518 11
imp 9519 11
all 9520
imp 9521 11
imp 9522 11
all 9523
imp 9524 11
imp 9525 11
all 9526
imp 9527 11
imp 9528 11
all 9529
imp 9530 11
* 120 16
+ 9532 222
+ 9533 226
+ 9534 1
* 120 19
+ 229 9536
+ 9537 234
+ 9538 18
= 9535 9539
* 120 22
+ 9541 239
+ 9542 243
+ 9543 226
+ 9544 1
* 120 24
+ 247 9546
+ 9547 252
+ 9548 234
+ 9549 1
= 9545 9550
imp 9551 11
imp 9540 9552
imp 9553 11
imp 9554 11
all 9555
imp 9556 11
imp 9557 11
all 9558
imp 9559 11
imp 9560 11
all 9561
imp 9562 11
imp 9563 11
all 9564
imp 9565 11
* 5876 5876
+ 9567 9077
+ 9568 8586
+ 9569 19
* 5378 5876
* 5876 5378
+ 9571 9572
+ 9573 8581
+ 9574 16
= 9570 9575
* 5876 4881
+ 9577 9087
* 4881 5876
+ 9579 9089
+ 9578 9580
+ 9581 8586
+ 9582 24
* 5876 1551
+ 9082 9584
* 1551 5876
+ 9586 9081
+ 9585 9587
+ 9588 8581
+ 9589 22
= 9583 9590
imp 9591 11
imp 9576 9592
imp 9593 11
+ 9483 311
+ 9488 313
= 9595 9596
+ 9495 316
+ 9501 318
= 9598 9599
imp 9600 11
imp 9597 9601
imp 9602 11
imp 9603 11
imp 9594 9604
imp 9605 11
imp 9606 11
all 9607
imp 9608 11
imp 9609 11
all 9610
imp 9611 11
imp 9612 11
all 9613
imp 9614 11
imp 9615 11
all 9616
imp 9617 11
+ 7546 385
+ 7551 394
= 9619 9620
+ 7558 405
+ 7564 415
= 9622 9623
imp 9624 11
imp 9621 9625
imp 9626 11
imp 9627 11
imp 7653 9628
imp 9629 11
imp 9630 11
all 9631
imp 9632 11
imp 9633 11
all 9634
imp 9635 11
imp 9636 11
all 9637
imp 9638 11
imp 9639 11
all 9640
imp 9641 11
+ 5613 119
+ 5618 116
= 9643 9644
+ 5625 123
+ 5631 126
= 9646 9647
imp 9648 11
imp 9645 9649
imp 9650 11
imp 9651 11
imp 5724 9652
imp 9653 11
imp 9654 11
all 9655
imp 9656 11
imp 9657 11
all 9658
imp 9659 11
imp 9660 11
all 9661
imp 9662 11
imp 9663 11
all 9664
imp 9665 11
+ 530 1795
+ 9667 535
+ 529 9668
+ 1779 540
+ 9670 544
+ 538 9671
= 9669 9672
+ 549 1829
+ 9674 554
+ 9675 535
+ 548 9676
+ 1811 560
+ 9678 564
+ 9679 544
+ 558 9680
= 9677 9681
imp 9682 11
imp 9673 9683
imp 9684 11
imp 9685 11
imp 9666 9686
imp 9687 11
imp 9688 11
imp 9642 9689
imp 9690 11
imp 9691 11
imp 9618 9692
imp 9693 11
imp 9694 11
imp 9566 9695
imp 9696 11
imp 9697 11
imp 9531 9698
imp 9699 11
imp 9700 11
imp 5609 9701
imp 9702 11
imp 9703 11
imp 7543 9704
imp 9705 11
imp 9706 11
imp 9480 9707
imp 9708 11
imp 9709 11
imp 9458 9710
imp 9711 11
+ 604 1571
+ 608 1536
= 9713 9714
+ 615 731
+ 620 1561
= 9716 9717
imp 9718 11
imp 9715 9719
imp 9720 11
imp 9721 11
all 9722
imp 9723 11
imp 9724 11
all 9725
imp 9726 11
imp 9727 11
all 9728
imp 9729 11
imp 9730 11
all 9731
imp 9732 11
v n54
* 116 9734
+ 9735 9246
+ 9736 8766
+ 9737 748
+ 9738 1
* 119 9734
+ 9740 9241
+ 9741 8760
+ 9742 764
+ 9743 18
= 9739 9744
* 126 9734
+ 9746 9258
+ 8749 9747
+ 9748 8766
+ 9749 783
+ 9750 1
* 123 9734
+ 9752 9252
+ 8754 9753
+ 9754 8760
+ 9755 801
+ 9756 1
= 9751 9757
imp 9758 11
imp 9745 9759
imp 9760 11
imp 9761 11
all 9762
imp 9763 11
imp 9764 11
all 9765
imp 9766 11
imp 9767 11
all 9768
imp 9769 11
imp 9770 11
all 9771
imp 9772 11
imp 9773 11
all 9774
imp 9775 11
imp 9776 11
all 9777
imp 9778 11
imp 9779 11
all 9780
imp 9781 11
imp 9782 11
all 9783
imp 9784 11
+ 7307 860
+ 604 9786
+ 7784 866
+ 608 9788
= 9787 9789
+ 6357 874
+ 615 9791
+ 6834 880
+ 620 9793
= 9792 9794
imp 9795 11
imp 9790 9796
imp 9797 11
imp 9798 11
all 9799
imp 9800 11
imp 9801 11
all 9802
imp 9803 11
imp 9804 11
all 9805
imp 9806 11
imp 9807 11
all 9808
imp 9809 11
+ 5876 899
+ 5876 901
+ 5876 903
* 9812 9813
+ 5378 906
+ 5378 908
* 9815 9816
+ 9814 9817
+ 1551 913
+ 4881 916
* 9819 9820
+ 4881 920
+ 1551 923
* 9822 9823
+ 9821 9824
+ 9818 9825
* 9811 9826
+ 5378 929
* 9815 9813
* 9812 9816
+ 9829 9830
* 9822 9820
* 9819 9823
+ 9832 9833
+ 9831 9834
* 9828 9835
+ 9827 9836
+ 1551 941
* 9812 9820
* 9815 9823
+ 9839 9840
* 9822 9813
* 9819 9816
+ 9842 9843
+ 9841 9844
+ 9845 9825
* 9838 9846
+ 4881 953
* 9815 9820
* 9812 9823
+ 9849 9850
* 9819 9813
* 9822 9816
+ 9852 9853
+ 9851 9854
+ 9855 9834
* 9848 9856
+ 9847 9857
+ 9837 9858
* 120 119
+ 966 9860
+ 9861 971
+ 9859 9862
* 9828 9826
* 9811 9835
+ 9864 9865
* 9848 9846
* 9838 9856
+ 9867 9868
+ 9866 9869
* 120 116
+ 9871 982
+ 9872 986
+ 9870 9873
= 9863 9874
* 9811 9846
* 9828 9856
+ 9876 9877
* 9848 9826
* 9838 9835
+ 9879 9880
+ 9878 9881
+ 9882 9858
* 120 123
+ 998 9884
+ 9885 1003
+ 9886 971
+ 9883 9887
* 9828 9846
* 9811 9856
+ 9889 9890
* 9838 9826
* 9848 9835
+ 9892 9893
+ 9891 9894
+ 9895 9869
* 120 126
+ 9897 1016
+ 9898 1020
+ 9899 986
+ 9896 9900
= 9888 9901
imp 9902 11
imp 9875 9903
imp 9904 11
imp 9905 11
imp 9810 9906
imp 9907 11
imp 9908 11
imp 853 9909
imp 9910 11
imp 9911 11
imp 9785 9912
imp 9913 11
imp 9914 11
imp 730 9915
imp 9916 11
imp 9917 11
imp 9733 9918
imp 9919 11
imp 9920 11
all 9921
imp 9922 11
imp 9923 11
all 9924
imp 9925 11
imp 9926 11
all 9927
imp 9928 11
imp 9929 11
all 9930
imp 9931 11
imp 9712 9932
all 9933
all 9934
all 9935
all 9936
all 9937
all 9938
all 9939
all 9940
all 9941
all 9942
all 9943
all 9944
all 9945
all 9946
+ 117 1
= 9948 9453
imp 8964 11
imp 9949 9950
imp 9951 11
imp 9952 11
+ 27 5876
+ 36 6357
= 9954 9955
+ 41 4881
+ 45 5378
= 9957 9958
imp 9959 11
imp 9956 9960
imp 9961 11
imp 9962 11
all 9963
imp 9964 11
imp 9965 11
all 9966
imp 9967 11
imp 9968 11
all 9969
imp 9970 11
imp 9971 11
all 9972
imp 9973 11
imp 9974 11
* 16 6357
+ 9976 9486
+ 9977 9009
+ 8254 9978
+ 9979 1
* 19 6357
+ 9981 9481
+ 9982 9003
+ 8259 9983
+ 9984 18
= 9980 9985
* 22 6357
+ 9987 9498
+ 8992 9988
+ 9989 9009
+ 8266 9990
+ 9991 1
* 24 6357
+ 9993 9492
+ 8997 9994
+ 9995 9003
+ 8272 9996
+ 9997 1
= 9992 9998
imp 9999 11
imp 9986 10000
imp 10001 11
imp 10002 11
all 10003
imp 10004 11
imp 10005 11
all 10006
imp 10007 11
imp 10008 11
all 10009
imp 10010 11
imp 10011 11
all 10012
imp 10013 11
imp 10014 11
all 10015
imp 10016 11
imp 10017 11
all 10018
imp 10019 11
imp 10020 11
all 10021
imp 10022 11
imp 10023 11
all 10024
imp 10025 11
* 6357 6357
+ 10027 9567
+ 10028 9083
+ 10029 19
* 5876 6357
* 6357 5876
+ 10031 10032
+ 10033 9078
+ 10034 16
= 10030 10035
* 6357 5378
+ 10037 9577
* 5378 6357
+ 10039 9579
+ 10038 10040
+ 10041 9083
+ 10042 24
* 6357 4881
+ 9572 10044
* 4881 6357
+ 10046 9571
+ 10045 10047
+ 10048 9078
+ 10049 22
= 10043 10050
imp 10051 11
imp 10036 10052
imp 10053 11
+ 9978 311
+ 9983 313
= 10055 10056
+ 9990 316
+ 9996 318
= 10058 10059
imp 10060 11
imp 10057 10061
imp 10062 11
imp 10063 11
imp 10054 10064
imp 10065 11
imp 10066 11
all 10067
imp 10068 11
imp 10069 11
all 10070
imp 10071 11
imp 10072 11
all 10073
imp 10074 11
imp 10075 11
all 10076
imp 10077 11
+ 8024 385
+ 8029 394
= 10079 10080
+ 8036 405
+ 8042 415
= 10082 10083
imp 10084 11
imp 10081 10085
imp 10086 11
imp 10087 11
imp 8121 10088
imp 10089 11
imp 10090 11
all 10091
imp 10092 11
imp 10093 11
all 10094
imp 10095 11
imp 10096 11
all 10097
imp 10098 11
imp 10099 11
all 10100
imp 10101 11
+ 6112 119
+ 6117 116
= 10103 10104
+ 6124 123
+ 6130 126
= 10106 10107
imp 10108 11
imp 10105 10109
imp 10110 11
imp 10111 11
imp 6223 10112
imp 10113 11
imp 10114 11
all 10115
imp 10116 11
imp 10117 11
all 10118
imp 10119 11
imp 10120 11
all 10121
imp 10122 11
imp 10123 11
all 10124
imp 10125 11
imp 10126 572
imp 10127 11
imp 10128 11
imp 10102 10129
imp 10130 11
imp 10131 11
imp 10078 10132
imp 10133 11
imp 10134 11
imp 271 10135
imp 10136 11
imp 10137 11
imp 10026 10138
imp 10139 11
imp 10140 11
imp 6108 10141
imp 10142 11
imp 10143 11
imp 8021 10144
imp 10145 11
imp 10146 11
imp 9975 10147
imp 10148 11
imp 10149 11
imp 9953 10150
imp 10151 11
+ 604 1536
+ 608 1551
= 10153 10154
+ 615 1561
+ 620 1571
= 10156 10157
imp 10158 11
imp 10155 10159
imp 10160 11
imp 10161 11
all 10162
imp 10163 11
imp 10164 11
all 10165
imp 10166 11
imp 10167 11
all 10168
imp 10169 11
imp 10170 11
all 10171
imp 10172 11
v n55
* 116 10174
+ 10175 9740
+ 10176 9259
+ 10177 748
+ 10178 1
* 119 10174
+ 10180 9735
+ 10181 9253
+ 10182 764
+ 10183 18
= 10179 10184
* 126 10174
+ 10186 9752
+ 9242 10187
+ 10188 9259
+ 10189 783
+ 10190 1
* 123 10174
+ 10192 9746
+ 9247 10193
+ 10194 9253
+ 10195 801
+ 10196 1
= 10191 10197
imp 10198 11
imp 10185 10199
imp 10200 11
imp 10201 11
all 10202
imp 10203 11
imp 10204 11
all 10205
imp 10206 11
imp 10207 11
all 10208
imp 10209 11
imp 10210 11
all 10211
imp 10212 11
imp 10213 11
all 10214
imp 10215 11
imp 10216 11
all 10217
imp 10218 11
imp 10219 11
all 10220
imp 10221 11
imp 10222 11
all 10223
imp 10224 11
+ 7784 860
+ 604 10226
+ 8251 866
+ 608 10228
= 10227 10229
+ 6834 874
+ 615 10231
+ 7307 880
+ 620 10233
= 10232 10234
imp 10235 11
imp 10230 10236
imp 10237 11
imp 10238 11
all 10239
imp 10240 11
imp 10241 11
all 10242
imp 10243 11
imp 10244 11
all 10245
imp 10246 11
imp 10247 11
all 10248
imp 10249 11
+ 6357 899
+ 6357 901
+ 6357 903
* 10252 10253
+ 5876 906
+ 5876 908
* 10255 10256
+ 10254 10257
+ 4881 913
+ 5378 916
* 10259 10260
+ 5378 920
+ 4881 923
* 10262 10263
+ 10261 10264
+ 10258 10265
* 10251 10266
+ 5876 929
* 10255 10253
* 10252 10256
+ 10269 10270
* 10262 10260
* 10259 10263
+ 10272 10273
+ 10271 10274
* 10268 10275
+ 10267 10276
+ 4881 941
* 10252 10260
* 10255 10263
+ 10279 10280
* 10262 10253
* 10259 10256
+ 10282 10283
+ 10281 10284
+ 10285 10265
* 10278 10286
+ 5378 953
* 10255 10260
* 10252 10263
+ 10289 10290
* 10259 10253
* 10262 10256
+ 10292 10293
+ 10291 10294
+ 10295 10274
* 10288 10296
+ 10287 10297
+ 10277 10298
+ 10299 972
* 10268 10266
* 10251 10275
+ 10301 10302
* 10288 10286
* 10278 10296
+ 10304 10305
+ 10303 10306
+ 10307 987
= 10300 10308
* 10251 10286
* 10268 10296
+ 10310 10311
* 10288 10266
* 10278 10275
+ 10313 10314
+ 10312 10315
+ 10316 10298
+ 10317 1005
* 10268 10286
* 10251 10296
+ 10319 10320
* 10278 10266
* 10288 10275
+ 10322 10323
+ 10321 10324
+ 10325 10306
+ 10326 1022
= 10318 10327
imp 10328 11
imp 10309 10329
imp 10330 11
imp 10331 11
imp 10250 10332
imp 10333 11
imp 10334 11
imp 853 10335
imp 10336 11
imp 10337 11
imp 10225 10338
imp 10339 11
imp 10340 11
imp 730 10341
imp 10342 11
imp 10343 11
imp 10173 10344
imp 10345 11
imp 10346 11
all 10347
imp 10348 11
imp 10349 11
all 10350
imp 10351 11
imp 10352 11
all 10353
imp 10354 11
imp 10355 11
all 10356
imp 10357 11
imp 10152 10358
all 10359
all 10360
all 10361
all 10362
all 10363
all 10364
all 10365
all 10366
all 10367
all 10368
all 10369
all 10370
all 10371
all 10372
all 10373
+ 738 1
= 10375 9948
= 9453 9
imp 10377 11
imp 10376 10378
imp 10379 11
imp 10380 11
+ 27 6357
+ 36 6834
= 10382 10383
+ 41 5378
+ 45 5876
= 10385 10386
imp 10387 11
imp 10384 10388
imp 10389 11
imp 10390 11
all 10391
imp 10392 11
imp 10393 11
all 10394
imp 10395 11
imp 10396 11
all 10397
imp 10398 11
imp 10399 11
all 10400
imp 10401 11
imp 10402 11
= 97 6574
imp 10404 11
imp 6572 10405
imp 10406 11
imp 10407 11
all 10408
imp 10409 11
imp 10410 11
all 10411
imp 10412 11
imp 10413 11
all 10414
imp 10415 11
imp 10416 11
all 10417
imp 10418 11
* 16 6834
+ 10420 9981
+ 10421 9499
+ 8750 10422
+ 10423 1
* 19 6834
+ 10425 9976
+ 10426 9493
+ 8755 10427
+ 10428 18
= 10424 10429
* 22 6834
+ 10431 9993
+ 9482 10432
+ 10433 9499
+ 8762 10434
+ 10435 1
* 24 6834
+ 10437 9987
+ 9487 10438
+ 10439 9493
+ 8768 10440
+ 10441 1
= 10436 10442
imp 10443 11
imp 10430 10444
imp 10445 11
imp 10446 11
all 10447
imp 10448 11
imp 10449 11
all 10450
imp 10451 11
imp 10452 11
all 10453
imp 10454 11
imp 10455 11
all 10456
imp 10457 11
imp 10458 11
all 10459
imp 10460 11
imp 10461 11
all 10462
imp 10463 11
imp 10464 11
all 10465
imp 10466 11
imp 10467 11
all 10468
imp 10469 11
* 6834 6834
+ 10471 10027
+ 10472 9573
+ 10473 19
* 6357 6834
* 6834 6357
+ 10475 10476
+ 10477 9568
+ 10478 16
= 10474 10479
* 6834 5876
+ 10481 10037
* 5876 6834
+ 10483 10039
+ 10482 10484
+ 10485 9573
+ 10486 24
* 6834 5378
+ 10032 10488
* 5378 6834
+ 10490 10031
+ 10489 10491
+ 10492 9568
+ 10493 22
= 10487 10494
imp 10495 11
imp 10480 10496
imp 10497 11
+ 10422 311
+ 10427 313
= 10499 10500
+ 10434 316
+ 10440 318
= 10502 10503
imp 10504 11
imp 10501 10505
imp 10506 11
imp 10507 11
imp 10498 10508
imp 10509 11
imp 10510 11
all 10511
imp 10512 11
imp 10513 11
all 10514
imp 10515 11
imp 10516 11
all 10517
imp 10518 11
imp 10519 11
all 10520
imp 10521 11
+ 8492 385
+ 8497 394
= 10523 10524
+ 8504 405
+ 8510 415
= 10526 10527
imp 10528 11
imp 10525 10529
imp 10530 11
imp 10531 11
imp 8607 10532
imp 10533 11
imp 10534 11
all 10535
imp 10536 11
imp 10537 11
all 10538
imp 10539 11
imp 10540 11
all 10541
imp 10542 11
imp 10543 11
all 10544
imp 10545 11
* 96 733
* 733 96
+ 10547 10548
+ 6675 10549
+ 10550 19
+ 5697 448
+ 6680 10552
+ 10553 16
= 10551 10554
* 731 96
+ 6684 10556
* 96 731
+ 6686 10558
+ 10557 10559
+ 10560 10549
+ 10561 24
* 1561 96
+ 6201 10563
* 96 1561
+ 10565 6200
+ 10564 10566
+ 10567 10552
+ 10568 22
= 10562 10569
imp 10570 11
imp 10555 10571
imp 10572 11
+ 5628 479
+ 6593 10574
+ 10575 119
+ 5622 487
+ 6598 10577
+ 10578 116
= 10576 10579
+ 5611 493
+ 10581 6604
+ 10582 10574
+ 10583 123
+ 5616 502
+ 10585 6610
+ 10586 10577
+ 10587 126
= 10584 10588
imp 10589 11
imp 10580 10590
imp 10591 11
imp 10592 11
imp 10573 10593
imp 10594 11
imp 10595 11
all 10596
imp 10597 11
imp 10598 11
all 10599
imp 10600 11
imp 10601 11
all 10602
imp 10603 11
imp 10604 11
all 10605
imp 10606 11
imp 10607 572
imp 10608 11
imp 10609 11
imp 10546 10610
imp 10611 11
imp 10612 11
imp 10522 10613
imp 10614 11
imp 10615 11
imp 271 10616
imp 10617 11
imp 10618 11
imp 10470 10619
imp 10620 11
imp 10621 11
imp 10419 10622
imp 10623 11
imp 10624 11
imp 8489 10625
imp 10626 11
imp 10627 11
imp 10403 10628
imp 10629 11
imp 10630 11
imp 10381 10631
imp 10632 11
+ 604 1551
+ 608 4881
= 10634 10635
+ 620 1536
= 616 10637
imp 10638 11
imp 10636 10639
imp 10640 11
imp 10641 11
all 10642
imp 10643 11
imp 10644 11
all 10645
imp 10646 11
imp 10647 11
all 10648
imp 10649 11
imp 10650 11
all 10651
imp 10652 11
v n56
* 116 10654
+ 10655 10180
+ 10656 9753
+ 10657 748
+ 10658 1
* 119 10654
+ 10660 10175
+ 10661 9747
+ 10662 764
+ 10663 18
= 10659 10664
* 126 10654
+ 10666 10192
+ 9736 10667
+ 10668 9753
+ 10669 783
+ 10670 1
* 123 10654
+ 10672 10186
+ 9741 10673
+ 10674 9747
+ 10675 801
+ 10676 1
= 10671 10677
imp 10678 11
imp 10665 10679
imp 10680 11
imp 10681 11
all 10682
imp 10683 11
imp 10684 11
all 10685
imp 10686 11
imp 10687 11
all 10688
imp 10689 11
imp 10690 11
all 10691
imp 10692 11
imp 10693 11
all 10694
imp 10695 11
imp 10696 11
all 10697
imp 10698 11
imp 10699 11
all 10700
imp 10701 11
imp 10702 11
all 10703
imp 10704 11
+ 8251 860
+ 604 10706
+ 8747 866
+ 608 10708
= 10707 10709
+ 7307 874
+ 615 10711
+ 7784 880
+ 620 10713
= 10712 10714
imp 10715 11
imp 10710 10716
imp 10717 11
imp 10718 11
all 10719
imp 10720 11
imp 10721 11
all 10722
imp 10723 11
imp 10724 11
all 10725
imp 10726 11
imp 10727 11
all 10728
imp 10729 11
+ 6834 899
+ 6834 901
+ 6834 903
* 10732 10733
+ 6357 906
+ 6357 908
* 10735 10736
+ 10734 10737
+ 5378 913
+ 5876 916
* 10739 10740
+ 5876 920
+ 5378 923
* 10742 10743
+ 10741 10744
+ 10738 10745
* 10731 10746
+ 6357 929
* 10735 10733
* 10732 10736
+ 10749 10750
* 10742 10740
* 10739 10743
+ 10752 10753
+ 10751 10754
* 10748 10755
+ 10747 10756
+ 5378 941
* 10732 10740
* 10735 10743
+ 10759 10760
* 10742 10733
* 10739 10736
+ 10762 10763
+ 10761 10764
+ 10765 10745
* 10758 10766
+ 5876 953
* 10735 10740
* 10732 10743
+ 10769 10770
* 10739 10733
* 10742 10736
+ 10772 10773
+ 10771 10774
+ 10775 10754
* 10768 10776
+ 10767 10777
+ 10757 10778
+ 10779 972
* 10748 10746
* 10731 10755
+ 10781 10782
* 10768 10766
* 10758 10776
+ 10784 10785
+ 10783 10786
+ 10787 987
= 10780 10788
* 10731 10766
* 10748 10776
+ 10790 10791
* 10768 10746
* 10758 10755
+ 10793 10794
+ 10792 10795
+ 10796 10778
+ 10797 1005
* 10748 10766
* 10731 10776
+ 10799 10800
* 10758 10746
* 10768 10755
+ 10802 10803
+ 10801 10804
+ 10805 10786
+ 10806 1022
= 10798 10807
imp 10808 11
imp 10789 10809
imp 10810 11
imp 10811 11
imp 10730 10812
imp 10813 11
imp 10814 11
imp 853 10815
imp 10816 11
imp 10817 11
imp 10705 10818
imp 10819 11
imp 10820 11
imp 730 10821
imp 10822 11
imp 10823 11
imp 10653 10824
imp 10825 11
imp 10826 11
all 10827
imp 10828 11
imp 10829 11
all 10830
imp 10831 11
imp 10832 11
all 10833
imp 10834 11
imp 10835 11
all 10836
imp 10837 11
imp 10633 10838
all 10839
all 10840
all 10841
all 10842
all 10843
all 10844
all 10845
all 10846
all 10847
all 10848
all 10849
all 10850
all 10851
all 10852
all 10853
all 10854
+ 736 1
= 10856 10375
imp 10857 12
imp 10858 11
imp 10859 11
+ 27 6834
+ 36 7307
= 10861 10862
+ 41 5876
+ 45 6357
= 10864 10865
imp 10866 11
imp 10863 10867
imp 10868 11
imp 10869 11
all 10870
imp 10871 11
imp 10872 11
all 10873
imp 10874 11
imp 10875 11
all 10876
imp 10877 11
imp 10878 11
all 10879
imp 10880 11
imp 10881 11
imp 7050 101
imp 10883 11
imp 10884 11
all 10885
imp 10886 11
imp 10887 11
all 10888
imp 10889 11
imp 10890 11
all 10891
imp 10892 11
imp 10893 11
all 10894
imp 10895 11
* 16 7307
+ 10897 10425
+ 10898 9994
+ 9243 10899
+ 10900 1
* 19 7307
+ 10902 10420
+ 10903 9988
+ 9248 10904
+ 10905 18
= 10901 10906
* 22 7307
+ 10908 10437
+ 9977 10909
+ 10910 9994
+ 9255 10911
+ 10912 1
* 24 7307
+ 10914 10431
+ 9982 10915
+ 10916 9988
+ 9261 10917
+ 10918 1
= 10913 10919
imp 10920 11
imp 10907 10921
imp 10922 11
imp 10923 11
all 10924
imp 10925 11
imp 10926 11
all 10927
imp 10928 11
imp 10929 11
all 10930
imp 10931 11
imp 10932 11
all 10933
imp 10934 11
imp 10935 11
all 10936
imp 10937 11
imp 10938 11
all 10939
imp 10940 11
imp 10941 11
all 10942
imp 10943 11
imp 10944 11
all 10945
imp 10946 11
* 7307 7307
+ 10948 10471
+ 10949 10033
+ 10950 19
* 6834 7307
* 7307 6834
+ 10952 10953
+ 10954 10028
+ 10955 16
= 10951 10956
* 7307 6357
+ 10958 10481
* 6357 7307
+ 10960 10483
+ 10959 10961
+ 10962 10033
+ 10963 24
* 7307 5876
+ 10476 10965
* 5876 7307
+ 10967 10475
+ 10966 10968
+ 10969 10028
+ 10970 22
= 10964 10971
imp 10972 11
imp 10957 10973
imp 10974 11
+ 10899 311
+ 10904 313
= 10976 10977
+ 10911 316
+ 10917 318
= 10979 10980
imp 10981 11
imp 10978 10982
imp 10983 11
imp 10984 11
imp 10975 10985
imp 10986 11
imp 10987 11
all 10988
imp 10989 11
imp 10990 11
all 10991
imp 10992 11
imp 10993 11
all 10994
imp 10995 11
imp 10996 11
all 10997
imp 10998 11
+ 8993 385
+ 8998 394
= 11000 11001
+ 9005 405
+ 9011 415
= 11003 11004
imp 11005 11
imp 11002 11006
imp 11007 11
imp 11008 11
imp 9104 11009
imp 11010 11
imp 11011 11
all 11012
imp 11013 11
imp 11014 11
all 11015
imp 11016 11
imp 11017 11
all 11018
imp 11019 11
imp 11020 11
all 11021
imp 11022 11
+ 7149 441
+ 11024 19
+ 7154 449
+ 11026 16
= 11025 11027
* 1571 98
+ 11029 10563
* 98 1571
+ 11031 10565
+ 11030 11032
+ 11033 441
+ 11034 24
* 1561 98
* 1571 96
+ 11036 11037
* 96 1571
* 98 1561
+ 11039 11040
+ 11038 11041
+ 11042 449
+ 11043 22
= 11035 11044
imp 11045 11
imp 11028 11046
imp 11047 11
+ 7071 480
+ 11049 119
+ 7076 488
+ 11051 116
= 11050 11052
+ 494 7082
+ 11054 480
+ 11055 123
+ 503 7088
+ 11057 488
+ 11058 126
= 11056 11059
imp 11060 11
imp 11053 11061
imp 11062 11
imp 11063 11
imp 11048 11064
imp 11065 11
imp 11066 11
all 11067
imp 11068 11
imp 11069 11
all 11070
imp 11071 11
imp 11072 11
all 11073
imp 11074 11
imp 11075 11
all 11076
imp 11077 11
imp 11078 572
imp 11079 11
imp 11080 11
imp 11023 11081
imp 11082 11
imp 11083 11
imp 10999 11084
imp 11085 11
imp 11086 11
imp 271 11087
imp 11088 11
imp 11089 11
imp 10947 11090
imp 11091 11
imp 11092 11
imp 10896 11093
imp 11094 11
imp 11095 11
imp 8990 11096
imp 11097 11
imp 11098 11
imp 10882 11099
imp 11100 11
imp 11101 11
imp 10860 11102
imp 11103 11
+ 604 4881
+ 608 5378
= 11105 11106
imp 11107 623
imp 11108 11
imp 11109 11
all 11110
imp 11111 11
imp 11112 11
all 11113
imp 11114 11
imp 11115 11
all 11116
imp 11117 11
imp 11118 11
all 11119
imp 11120 11
v n57
* 116 11122
+ 11123 10660
+ 11124 10193
+ 11125 748
+ 11126 1
* 119 11122
+ 11128 10655
+ 11129 10187
+ 11130 764
+ 11131 18
= 11127 11132
* 126 11122
+ 11134 10672
+ 10176 11135
+ 11136 10193
+ 11137 783
+ 11138 1
* 123 11122
+ 11140 10666
+ 10181 11141
+ 11142 10187
+ 11143 801
+ 11144 1
= 11139 11145
imp 11146 11
imp 11133 11147
imp 11148 11
imp 11149 11
all 11150
imp 11151 11
imp 11152 11
all 11153
imp 11154 11
imp 11155 11
all 11156
imp 11157 11
imp 11158 11
all 11159
imp 11160 11
imp 11161 11
all 11162
imp 11163 11
imp 11164 11
all 11165
imp 11166 11
imp 11167 11
all 11168
imp 11169 11
imp 11170 11
all 11171
imp 11172 11
+ 8747 860
+ 604 11174
+ 9240 866
+ 608 11176
= 11175 11177
+ 7784 874
+ 615 11179
+ 8251 880
+ 620 11181
= 11180 11182
imp 11183 11
imp 11178 11184
imp 11185 11
imp 11186 11
all 11187
imp 11188 11
imp 11189 11
all 11190
imp 11191 11
imp 11192 11
all 11193
imp 11194 11
imp 11195 11
all 11196
imp 11197 11
+ 7307 899
+ 7307 901
+ 7307 903
* 11200 11201
+ 6834 906
+ 6834 908
* 11203 11204
+ 11202 11205
+ 5876 913
+ 6357 916
* 11207 11208
+ 6357 920
+ 5876 923
* 11210 11211
+ 11209 11212
+ 11206 11213
* 11199 11214
+ 6834 929
* 11203 11201
* 11200 11204
+ 11217 11218
* 11210 11208
* 11207 11211
+ 11220 11221
+ 11219 11222
* 11216 11223
+ 11215 11224
+ 5876 941
* 11200 11208
* 11203 11211
+ 11227 11228
* 11210 11201
* 11207 11204
+ 11230 11231
+ 11229 11232
+ 11233 11213
* 11226 11234
+ 6357 953
* 11203 11208
* 11200 11211
+ 11237 11238
* 11207 11201
* 11210 11204
+ 11240 11241
+ 11239 11242
+ 11243 11222
* 11236 11244
+ 11235 11245
+ 11225 11246
+ 11247 972
* 11216 11214
* 11199 11223
+ 11249 11250
* 11236 11234
* 11226 11244
+ 11252 11253
+ 11251 11254
+ 11255 987
= 11248 11256
* 11199 11234
* 11216 11244
+ 11258 11259
* 11236 11214
* 11226 11223
+ 11261 11262
+ 11260 11263
+ 11264 11246
+ 11265 1005
* 11216 11234
* 11199 11244
+ 11267 11268
* 11226 11214
* 11236 11223
+ 11270 11271
+ 11269 11272
+ 11273 11254
+ 11274 1022
= 11266 11275
imp 11276 11
imp 11257 11277
imp 11278 11
imp 11279 11
imp 11198 11280
imp 11281 11
imp 11282 11
imp 853 11283
imp 11284 11
imp 11285 11
imp 11173 11286
imp 11287 11
imp 11288 11
imp 730 11289
imp 11290 11
imp 11291 11
imp 11121 11292
imp 11293 11
imp 11294 11
all 11295
imp 11296 11
imp 11297 11
all 11298
imp 11299 11
imp 11300 11
all 11301
imp 11302 11
imp 11303 11
all 11304
imp 11305 11
imp 11104 11306
all 11307
all 11308
all 11309
all 11310
all 11311
all 11312
all 11313
all 11314
all 11315
all 11316
all 11317
all 11318
all 11319
all 11320
all 11321
all 11322
all 11323
+ 733 1
= 11325 4
imp 11326 12
imp 11327 11
imp 11328 11
+ 27 7307
+ 36 7784
= 11330 11331
+ 41 6357
+ 45 6834
= 11333 11334
imp 11335 11
imp 11332 11336
imp 11337 11
imp 11338 11
all 11339
imp 11340 11
imp 11341 11
all 11342
imp 11343 11
imp 11344 11
all 11345
imp 11346 11
imp 11347 11
all 11348
imp 11349 11
imp 11350 11
= 92 7523
imp 11352 101
imp 11353 11
imp 11354 11
all 11355
imp 11356 11
imp 11357 11
all 11358
imp 11359 11
imp 11360 11
all 11361
imp 11362 11
imp 11363 11
all 11364
imp 11365 11
* 16 7784
+ 11367 10902
+ 11368 10438
+ 9737 11369
+ 11370 1
* 19 7784
+ 11372 10897
+ 11373 10432
+ 9742 11374
+ 11375 18
= 11371 11376
* 22 7784
+ 11378 10914
+ 10421 11379
+ 11380 10438
+ 9749 11381
+ 11382 1
* 24 7784
+ 11384 10908
+ 10426 11385
+ 11386 10432
+ 9755 11387
+ 11388 1
= 11383 11389
imp 11390 11
imp 11377 11391
imp 11392 11
imp 11393 11
all 11394
imp 11395 11
imp 11396 11
all 11397
imp 11398 11
imp 11399 11
all 11400
imp 11401 11
imp 11402 11
all 11403
imp 11404 11
imp 11405 11
all 11406
imp 11407 11
imp 11408 11
all 11409
imp 11410 11
imp 11411 11
all 11412
imp 11413 11
imp 11414 11
all 11415
imp 11416 11
* 7784 7784
+ 11418 10948
+ 11419 10477
+ 11420 19
* 7307 7784
* 7784 7307
+ 11422 11423
+ 11424 10472
+ 11425 16
= 11421 11426
* 7784 6834
+ 11428 10958
* 6834 7784
+ 11430 10960
+ 11429 11431
+ 11432 10477
+ 11433 24
* 7784 6357
+ 10953 11435
* 6357 7784
+ 11437 10952
+ 11436 11438
+ 11439 10472
+ 11440 22
= 11434 11441
imp 11442 11
imp 11427 11443
imp 11444 11
+ 11369 311
+ 11374 313
= 11446 11447
+ 11381 316
+ 11387 318
= 11449 11450
imp 11451 11
imp 11448 11452
imp 11453 11
imp 11454 11
imp 11445 11455
imp 11456 11
imp 11457 11
all 11458
imp 11459 11
imp 11460 11
all 11461
imp 11462 11
imp 11463 11
all 11464
imp 11465 11
imp 11466 11
all 11467
imp 11468 11
+ 9483 385
+ 9488 394
= 11470 11471
+ 9495 405
+ 9501 415
= 11473 11474
imp 11475 11
imp 11472 11476
imp 11477 11
imp 11478 11
imp 9594 11479
imp 11480 11
imp 11481 11
all 11482
imp 11483 11
imp 11484 11
all 11485
imp 11486 11
imp 11487 11
all 11488
imp 11489 11
imp 11490 11
all 11491
imp 11492 11
+ 7626 437
+ 11494 441
+ 11495 19
* 91 1536
* 1536 91
+ 11497 11498
+ 11499 449
+ 11500 16
= 11496 11501
* 1536 98
+ 11503 454
* 98 1536
+ 11505 457
+ 11504 11506
+ 11507 441
+ 11508 24
* 1536 96
+ 462 11510
* 96 1536
+ 11512 466
+ 11511 11513
+ 11514 449
+ 11515 22
= 11509 11516
imp 11517 11
imp 11502 11518
imp 11519 11
+ 7544 476
+ 11521 480
+ 11522 119
+ 7549 484
+ 11524 488
+ 11525 116
= 11523 11526
+ 7555 496
+ 494 11528
+ 11529 480
+ 11530 123
+ 7561 505
+ 503 11532
+ 11533 488
+ 11534 126
= 11531 11535
imp 11536 11
imp 11527 11537
imp 11538 11
imp 11539 11
imp 11520 11540
imp 11541 11
imp 11542 11
all 11543
imp 11544 11
imp 11545 11
all 11546
imp 11547 11
imp 11548 11
all 11549
imp 11550 11
imp 11551 11
all 11552
imp 11553 11
imp 11554 572
imp 11555 11
imp 11556 11
imp 11493 11557
imp 11558 11
imp 11559 11
imp 11469 11560
imp 11561 11
imp 11562 11
imp 271 11563
imp 11564 11
imp 11565 11
imp 11417 11566
imp 11567 11
imp 11568 11
imp 11366 11569
imp 11570 11
imp 11571 11
imp 9480 11572
imp 11573 11
imp 11574 11
imp 11351 11575
imp 11576 11
imp 11577 11
imp 11329 11578
imp 11579 11
+ 608 5876
= 605 11581
imp 11582 623
imp 11583 11
imp 11584 11
all 11585
imp 11586 11
imp 11587 11
all 11588
imp 11589 11
imp 11590 11
all 11591
imp 11592 11
imp 11593 11
all 11594
imp 11595 11
v n58
* 116 11597
+ 11598 11128
+ 11599 10673
+ 11600 748
+ 11601 1
* 119 11597
+ 11603 11123
+ 11604 10667
+ 11605 764
+ 11606 18
= 11602 11607
* 126 11597
+ 11609 11140
+ 10656 11610
+ 11611 10673
+ 11612 783
+ 11613 1
* 123 11597
+ 11615 11134
+ 10661 11616
+ 11617 10667
+ 11618 801
+ 11619 1
= 11614 11620
imp 11621 11
imp 11608 11622
imp 11623 11
imp 11624 11
all 11625
imp 11626 11
imp 11627 11
all 11628
imp 11629 11
imp 11630 11
all 11631
imp 11632 11
imp 11633 11
all 11634
imp 11635 11
imp 11636 11
all 11637
imp 11638 11
imp 11639 11
all 11640
imp 11641 11
imp 11642 11
all 11643
imp 11644 11
imp 11645 11
all 11646
imp 11647 11
+ 9240 860
+ 604 11649
+ 9734 866
+ 608 11651
= 11650 11652
+ 8251 874
+ 615 11654
+ 8747 880
+ 620 11656
= 11655 11657
imp 11658 11
imp 11653 11659
imp 11660 11
imp 11661 11
all 11662
imp 11663 11
imp 11664 11
all 11665
imp 11666 11
imp 11667 11
all 11668
imp 11669 11
imp 11670 11
all 11671
imp 11672 11
+ 7784 899
+ 7784 901
+ 7784 903
* 11675 11676
+ 7307 906
+ 7307 908
* 11678 11679
+ 11677 11680
+ 6357 913
+ 6834 916
* 11682 11683
+ 6834 920
+ 6357 923
* 11685 11686
+ 11684 11687
+ 11681 11688
* 11674 11689
+ 7307 929
* 11678 11676
* 11675 11679
+ 11692 11693
* 11685 11683
* 11682 11686
+ 11695 11696
+ 11694 11697
* 11691 11698
+ 11690 11699
+ 6357 941
* 11675 11683
* 11678 11686
+ 11702 11703
* 11685 11676
* 11682 11679
+ 11705 11706
+ 11704 11707
+ 11708 11688
* 11701 11709
+ 6834 953
* 11678 11683
* 11675 11686
+ 11712 11713
* 11682 11676
* 11685 11679
+ 11715 11716
+ 11714 11717
+ 11718 11697
* 11711 11719
+ 11710 11720
+ 11700 11721
+ 11722 972
* 11691 11689
* 11674 11698
+ 11724 11725
* 11711 11709
* 11701 11719
+ 11727 11728
+ 11726 11729
+ 11730 987
= 11723 11731
* 11674 11709
* 11691 11719
+ 11733 11734
* 11711 11689
* 11701 11698
+ 11736 11737
+ 11735 11738
+ 11739 11721
+ 11740 1005
* 11691 11709
* 11674 11719
+ 11742 11743
* 11701 11689
* 11711 11698
+ 11745 11746
+ 11744 11747
+ 11748 11729
+ 11749 1022
= 11741 11750
imp 11751 11
imp 11732 11752
imp 11753 11
imp 11754 11
imp 11673 11755
imp 11756 11
imp 11757 11
imp 853 11758
imp 11759 11
imp 11760 11
imp 11648 11761
imp 11762 11
imp 11763 11
imp 730 11764
imp 11765 11
imp 11766 11
imp 11596 11767
imp 11768 11
imp 11769 11
all 11770
imp 11771 11
imp 11772 11
all 11773
imp 11774 11
imp 11775 11
all 11776
imp 11777 11
imp 11778 11
all 11779
imp 11780 11
imp 11580 11781
all 11782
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
+ 27 7784
+ 36 8251
= 11801 11802
+ 41 6834
+ 45 7307
= 11804 11805
imp 11806 11
imp 11803 11807
imp 11808 11
imp 11809 11
all 11810
imp 11811 11
imp 11812 11
all 11813
imp 11814 11
imp 11815 11
all 11816
imp 11817 11
imp 11818 11
all 11819
imp 11820 11
imp 11821 11
* 16 8251
+ 11823 11372
+ 11824 10915
+ 10177 11825
+ 11826 1
* 19 8251
+ 11828 11367
+ 11829 10909
+ 10182 11830
+ 11831 18
= 11827 11832
* 22 8251
+ 11834 11384
+ 10898 11835
+ 11836 10915
+ 10189 11837
+ 11838 1
* 24 8251
+ 11840 11378
+ 10903 11841
+ 11842 10909
+ 10195 11843
+ 11844 1
= 11839 11845
imp 11846 11
imp 11833 11847
imp 11848 11
imp 11849 11
all 11850
imp 11851 11
imp 11852 11
all 11853
imp 11854 11
imp 11855 11
all 11856
imp 11857 11
imp 11858 11
all 11859
imp 11860 11
imp 11861 11
all 11862
imp 11863 11
imp 11864 11
all 11865
imp 11866 11
imp 11867 11
all 11868
imp 11869 11
imp 11870 11
all 11871
imp 11872 11
* 8251 8251
+ 11874 11418
+ 11875 10954
+ 11876 19
* 7784 8251
* 8251 7784
+ 11878 11879
+ 11880 10949
+ 11881 16
= 11877 11882
* 8251 7307
+ 11884 11428
* 7307 8251
+ 11886 11430
+ 11885 11887
+ 11888 10954
+ 11889 24
* 8251 6834
+ 11423 11891
* 6834 8251
+ 11893 11422
+ 11892 11894
+ 11895 10949
+ 11896 22
= 11890 11897
imp 11898 11
imp 11883 11899
imp 11900 11
+ 11825 311
+ 11830 313
= 11902 11903
+ 11837 316
+ 11843 318
= 11905 11906
imp 11907 11
imp 11904 11908
imp 11909 11
imp 11910 11
imp 11901 11911
imp 11912 11
imp 11913 11
all 11914
imp 11915 11
imp 11916 11
all 11917
imp 11918 11
imp 11919 11
all 11920
imp 11921 11
imp 11922 11
all 11923
imp 11924 11
+ 9978 385
+ 9983 394
= 11926 11927
+ 9990 405
+ 9996 415
= 11929 11930
imp 11931 11
imp 11928 11932
imp 11933 11
imp 11934 11
imp 10054 11935
imp 11936 11
imp 11937 11
all 11938
imp 11939 11
imp 11940 11
all 11941
imp 11942 11
imp 11943 11
all 11944
imp 11945 11
imp 11946 11
all 11947
imp 11948 11
imp 11949 575
imp 11950 11
imp 11951 11
imp 11925 11952
imp 11953 11
imp 11954 11
imp 271 11955
imp 11956 11
imp 11957 11
imp 11873 11958
imp 11959 11
imp 11960 11
imp 115 11961
imp 11962 11
imp 11963 11
imp 9975 11964
imp 11965 11
imp 11966 11
imp 11822 11967
imp 11968 11
imp 11969 11
imp 15 11970
imp 11971 11
v n59
* 116 11973
+ 11974 11603
+ 11975 11141
+ 11976 748
+ 11977 1
* 119 11973
+ 11979 11598
+ 11980 11135
+ 11981 764
+ 11982 18
= 11978 11983
* 126 11973
+ 11985 11615
+ 11124 11986
+ 11987 11141
+ 11988 783
+ 11989 1
* 123 11973
+ 11991 11609
+ 11129 11992
+ 11993 11135
+ 11994 801
+ 11995 1
= 11990 11996
imp 11997 11
imp 11984 11998
imp 11999 11
imp 12000 11
all 12001
imp 12002 11
imp 12003 11
all 12004
imp 12005 11
imp 12006 11
all 12007
imp 12008 11
imp 12009 11
all 12010
imp 12011 11
imp 12012 11
all 12013
imp 12014 11
imp 12015 11
all 12016
imp 12017 11
imp 12018 11
all 12019
imp 12020 11
imp 12021 11
all 12022
imp 12023 11
+ 9734 860
+ 604 12025
+ 10174 866
+ 608 12027
= 12026 12028
+ 8747 874
+ 615 12030
+ 9240 880
+ 620 12032
= 12031 12033
imp 12034 11
imp 12029 12035
imp 12036 11
imp 12037 11
all 12038
imp 12039 11
imp 12040 11
all 12041
imp 12042 11
imp 12043 11
all 12044
imp 12045 11
imp 12046 11
all 12047
imp 12048 11
+ 8251 899
+ 8251 901
+ 8251 903
* 12051 12052
+ 7784 906
+ 7784 908
* 12054 12055
+ 12053 12056
+ 6834 913
+ 7307 916
* 12058 12059
+ 7307 920
+ 6834 923
* 12061 12062
+ 12060 12063
+ 12057 12064
* 12050 12065
+ 7784 929
* 12054 12052
* 12051 12055
+ 12068 12069
* 12061 12059
* 12058 12062
+ 12071 12072
+ 12070 12073
* 12067 12074
+ 12066 12075
+ 6834 941
* 12051 12059
* 12054 12062
+ 12078 12079
* 12061 12052
* 12058 12055
+ 12081 12082
+ 12080 12083
+ 12084 12064
* 12077 12085
+ 7307 953
* 12054 12059
* 12051 12062
+ 12088 12089
* 12058 12052
* 12061 12055
+ 12091 12092
+ 12090 12093
+ 12094 12073
* 12087 12095
+ 12086 12096
+ 12076 12097
+ 12098 972
* 12067 12065
* 12050 12074
+ 12100 12101
* 12087 12085
* 12077 12095
+ 12103 12104
+ 12102 12105
+ 12106 987
= 12099 12107
* 12050 12085
* 12067 12095
+ 12109 12110
* 12087 12065
* 12077 12074
+ 12112 12113
+ 12111 12114
+ 12115 12097
+ 12116 1005
* 12067 12085
* 12050 12095
+ 12118 12119
* 12077 12065
* 12087 12074
+ 12121 12122
+ 12120 12123
+ 12124 12105
+ 12125 1022
= 12117 12126
imp 12127 11
imp 12108 12128
imp 12129 11
imp 12130 11
imp 12049 12131
imp 12132 11
imp 12133 11
imp 853 12134
imp 12135 11
imp 12136 11
imp 12024 12137
imp 12138 11
imp 12139 11
imp 730 12140
imp 12141 11
imp 12142 11
imp 637 12143
imp 12144 11
imp 12145 11
all 12146
imp 12147 11
imp 12148 11
all 12149
imp 12150 11
imp 12151 11
all 12152
imp 12153 11
imp 12154 11
all 12155
imp 12156 11
imp 11972 12157
all 12158
all 12159
all 12160
all 12161
all 12162
all 12163
all 12164
all 12165
all 12166
all 12167
all 12168
all 12169
all 12170
all 12171
all 12172
all 12173
all 12174
all 12175
all 12176
+ 27 8251
+ 36 8747
= 12178 12179
+ 41 7307
+ 45 7784
= 12181 12182
imp 12183 11
imp 12180 12184
imp 12185 11
imp 12186 11
all 12187
imp 12188 11
imp 12189 11
all 12190
imp 12191 11
imp 12192 11
all 12193
imp 12194 11
imp 12195 11
all 12196
imp 12197 11
imp 12198 11
= 71 10386
imp 12200 11
imp 10384 12201
imp 12202 11
imp 12203 11
all 12204
imp 12205 11
imp 12206 11
all 12207
imp 12208 11
imp 12209 11
all 12210
imp 12211 11
imp 12212 11
all 12213
imp 12214 11
imp 12215 11
* 16 8747
+ 12217 11828
+ 11384 135
+ 12218 12219
+ 10657 12220
+ 12221 1
* 19 8747
+ 12223 11823
+ 11378 151
+ 12224 12225
+ 10662 12226
+ 12227 18
= 12222 12228
+ 11367 166
* 22 8747
+ 12231 11840
+ 12230 12232
+ 12233 12219
+ 10669 12234
+ 12235 1
+ 11372 184
* 24 8747
+ 12238 11834
+ 12237 12239
+ 12240 12225
+ 10675 12241
+ 12242 1
= 12236 12243
imp 12244 11
imp 12229 12245
imp 12246 11
imp 12247 11
all 12248
imp 12249 11
imp 12250 11
all 12251
imp 12252 11
imp 12253 11
all 12254
imp 12255 11
imp 12256 11
all 12257
imp 12258 11
imp 12259 11
all 12260
imp 12261 11
imp 12262 11
all 12263
imp 12264 11
imp 12265 11
all 12266
imp 12267 11
imp 12268 11
all 12269
imp 12270 11
* 8747 8747
+ 12272 11874
+ 12273 11424
+ 12274 19
* 8251 8747
* 8747 8251
+ 12276 12277
+ 12278 11419
+ 12279 16
= 12275 12280
* 8747 7784
+ 12282 11884
* 7784 8747
+ 12284 11886
+ 12283 12285
+ 12286 11424
+ 12287 24
* 8747 7307
+ 11879 12289
* 7307 8747
+ 12291 11878
+ 12290 12292
+ 12293 11419
+ 12294 22
= 12288 12295
imp 12296 11
imp 12281 12297
imp 12298 11
+ 12218 11385
+ 12300 311
+ 12224 11379
+ 12302 313
= 12301 12303
+ 11368 12232
+ 12305 11385
+ 12306 316
+ 11373 12239
+ 12308 11379
+ 12309 318
= 12307 12310
imp 12311 11
imp 12304 12312
imp 12313 11
imp 12314 11
imp 12299 12315
imp 12316 11
imp 12317 11
all 12318
imp 12319 11
imp 12320 11
all 12321
imp 12322 11
imp 12323 11
all 12324
imp 12325 11
imp 12326 11
all 12327
imp 12328 11
* 70 5876
* 5876 70
+ 12330 12331
+ 10472 12332
+ 12333 19
+ 9567 351
+ 10477 12335
+ 12336 16
= 12334 12337
* 6357 70
+ 10481 12339
* 70 6357
+ 10483 12341
+ 12340 12342
+ 12343 12332
+ 12344 24
* 6834 70
+ 10032 12346
* 70 6834
+ 12348 10031
+ 12347 12349
+ 12350 12335
+ 12351 22
= 12345 12352
imp 12353 11
imp 12338 12354
imp 12355 11
+ 9498 382
+ 10421 12357
+ 12358 385
+ 9492 391
+ 10426 12360
+ 12361 394
= 12359 12362
+ 9481 398
+ 12364 10432
+ 12365 12357
+ 12366 405
+ 9486 408
+ 12368 10438
+ 12369 12360
+ 12370 415
= 12367 12371
imp 12372 11
imp 12363 12373
imp 12374 11
imp 12375 11
imp 12356 12376
imp 12377 11
imp 12378 11
all 12379
imp 12380 11
imp 12381 11
all 12382
imp 12383 11
imp 12384 11
all 12385
imp 12386 11
imp 12387 11
all 12388
imp 12389 11
imp 12390 575
imp 12391 11
imp 12392 11
imp 12329 12393
imp 12394 11
imp 12395 11
imp 271 12396
imp 12397 11
imp 12398 11
imp 12271 12399
imp 12400 11
imp 12401 11
imp 115 12402
imp 12403 11
imp 12404 11
imp 12216 12405
imp 12406 11
imp 12407 11
imp 12199 12408
imp 12409 11
imp 12410 11
imp 15 12411
imp 12412 11
v n60
* 116 12414
+ 12415 11979
+ 12416 11616
+ 12417 748
+ 12418 1
* 119 12414
+ 12420 11974
+ 12421 11610
+ 12422 764
+ 12423 18
= 12419 12424
* 126 12414
+ 12426 11991
+ 11599 12427
+ 12428 11616
+ 12429 783
+ 12430 1
* 123 12414
+ 12432 11985
+ 11604 12433
+ 12434 11610
+ 12435 801
+ 12436 1
= 12431 12437
imp 12438 11
imp 12425 12439
imp 12440 11
imp 12441 11
all 12442
imp 12443 11
imp 12444 11
all 12445
imp 12446 11
imp 12447 11
all 12448
imp 12449 11
imp 12450 11
all 12451
imp 12452 11
imp 12453 11
all 12454
imp 12455 11
imp 12456 11
all 12457
imp 12458 11
imp 12459 11
all 12460
imp 12461 11
imp 12462 11
all 12463
imp 12464 11
+ 10174 860
+ 604 12466
+ 10654 866
+ 608 12468
= 12467 12469
+ 9240 874
+ 615 12471
+ 9734 880
+ 620 12473
= 12472 12474
imp 12475 11
imp 12470 12476
imp 12477 11
imp 12478 11
all 12479
imp 12480 11
imp 12481 11
all 12482
imp 12483 11
imp 12484 11
all 12485
imp 12486 11
imp 12487 11
all 12488
imp 12489 11
+ 8747 899
+ 8747 901
+ 8747 903
* 12492 12493
+ 8251 906
+ 8251 908
* 12495 12496
+ 12494 12497
+ 7307 913
+ 7784 916
* 12499 12500
+ 7784 920
+ 7307 923
* 12502 12503
+ 12501 12504
+ 12498 12505
* 12491 12506
+ 8251 929
* 12495 12493
* 12492 12496
+ 12509 12510
* 12502 12500
* 12499 12503
+ 12512 12513
+ 12511 12514
* 12508 12515
+ 12507 12516
+ 7307 941
* 12492 12500
* 12495 12503
+ 12519 12520
* 12502 12493
* 12499 12496
+ 12522 12523
+ 12521 12524
+ 12525 12505
* 12518 12526
+ 7784 953
* 12495 12500
* 12492 12503
+ 12529 12530
* 12499 12493
* 12502 12496
+ 12532 12533
+ 12531 12534
+ 12535 12514
* 12528 12536
+ 12527 12537
+ 12517 12538
+ 12539 972
* 12508 12506
* 12491 12515
+ 12541 12542
* 12528 12526
* 12518 12536
+ 12544 12545
+ 12543 12546
+ 12547 987
= 12540 12548
* 12491 12526
* 12508 12536
+ 12550 12551
* 12528 12506
* 12518 12515
+ 12553 12554
+ 12552 12555
+ 12556 12538
+ 12557 1005
* 12508 12526
* 12491 12536
+ 12559 12560
* 12518 12506
* 12528 12515
+ 12562 12563
+ 12561 12564
+ 12565 12546
+ 12566 1022
= 12558 12567
imp 12568 11
imp 12549 12569
imp 12570 11
imp 12571 11
imp 12490 12572
imp 12573 11
imp 12574 11
imp 853 12575
imp 12576 11
imp 12577 11
imp 12465 12578
imp 12579 11
imp 12580 11
imp 730 12581
imp 12582 11
imp 12583 11
imp 637 12584
imp 12585 11
imp 12586 11
all 12587
imp 12588 11
imp 12589 11
all 12590
imp 12591 11
imp 12592 11
all 12593
imp 12594 11
imp 12595 11
all 12596
imp 12597 11
imp 12413 12598
all 12599
all 12600
all 12601
all 12602
all 12603
all 12604
all 12605
all 12606
all 12607
all 12608
all 12609
all 12610
all 12611
all 12612
all 12613
all 12614
all 12615
all 12616
all 12617
all 12618
+ 27 8747
+ 36 9240
= 12620 12621
+ 41 7784
+ 45 8251
= 12623 12624
imp 12625 11
imp 12622 12626
imp 12627 11
imp 12628 11
all 12629
imp 12630 11
imp 12631 11
all 12632
imp 12633 11
imp 12634 11
all 12635
imp 12636 11
imp 12637 11
all 12638
imp 12639 11
imp 12640 11
imp 10863 75
imp 12642 11
imp 12643 11
all 12644
imp 12645 11
imp 12646 11
all 12647
imp 12648 11
imp 12649 11
all 12650
imp 12651 11
imp 12652 11
all 12653
imp 12654 11
imp 12655 11
* 16 9240
+ 12657 12223
+ 12658 136
+ 11125 12659
+ 12660 1
* 19 9240
+ 12662 12217
+ 12663 152
+ 11130 12664
+ 12665 18
= 12661 12666
* 22 9240
+ 12668 12238
+ 167 12669
+ 12670 136
+ 11137 12671
+ 12672 1
* 24 9240
+ 12674 12231
+ 185 12675
+ 12676 152
+ 11143 12677
+ 12678 1
= 12673 12679
imp 12680 11
imp 12667 12681
imp 12682 11
imp 12683 11
all 12684
imp 12685 11
imp 12686 11
all 12687
imp 12688 11
imp 12689 11
all 12690
imp 12691 11
imp 12692 11
all 12693
imp 12694 11
imp 12695 11
all 12696
imp 12697 11
imp 12698 11
all 12699
imp 12700 11
imp 12701 11
all 12702
imp 12703 11
imp 12704 11
all 12705
imp 12706 11
* 9240 9240
+ 12708 12272
+ 12709 11880
+ 12710 19
* 8747 9240
* 9240 8747
+ 12712 12713
+ 12714 11875
+ 12715 16
= 12711 12716
* 9240 8251
+ 12718 12282
* 8251 9240
+ 12720 12284
+ 12719 12721
+ 12722 11880
+ 12723 24
* 9240 7784
+ 12277 12725
* 7784 9240
+ 12727 12276
+ 12726 12728
+ 12729 11875
+ 12730 22
= 12724 12731
imp 12732 11
imp 12717 12733
imp 12734 11
+ 12658 11841
+ 12736 311
+ 12663 11835
+ 12738 313
= 12737 12739
+ 11824 12669
+ 12741 11841
+ 12742 316
+ 11829 12675
+ 12744 11835
+ 12745 318
= 12743 12746
imp 12747 11
imp 12740 12748
imp 12749 11
imp 12750 11
imp 12735 12751
imp 12752 11
imp 12753 11
all 12754
imp 12755 11
imp 12756 11
all 12757
imp 12758 11
imp 12759 11
all 12760
imp 12761 11
imp 12762 11
all 12763
imp 12764 11
+ 10949 344
+ 12766 19
+ 10954 352
+ 12768 16
= 12767 12769
* 7307 72
+ 12771 12346
* 72 7307
+ 12773 12348
+ 12772 12774
+ 12775 344
+ 12776 24
* 6834 72
* 7307 70
+ 12778 12779
* 70 7307
* 72 6834
+ 12781 12782
+ 12780 12783
+ 12784 352
+ 12785 22
= 12777 12786
imp 12787 11
imp 12770 12788
imp 12789 11
+ 10898 383
+ 12791 385
+ 10903 392
+ 12793 394
= 12792 12794
+ 399 10909
+ 12796 383
+ 12797 405
+ 409 10915
+ 12799 392
+ 12800 415
= 12798 12801
imp 12802 11
imp 12795 12803
imp 12804 11
imp 12805 11
imp 12790 12806
imp 12807 11
imp 12808 11
all 12809
imp 12810 11
imp 12811 11
all 12812
imp 12813 11
imp 12814 11
all 12815
imp 12816 11
imp 12817 11
all 12818
imp 12819 11
imp 12820 575
imp 12821 11
imp 12822 11
imp 12765 12823
imp 12824 11
imp 12825 11
imp 271 12826
imp 12827 11
imp 12828 11
imp 12707 12829
imp 12830 11
imp 12831 11
imp 115 12832
imp 12833 11
imp 12834 11
imp 12656 12835
imp 12836 11
imp 12837 11
imp 12641 12838
imp 12839 11
imp 12840 11
imp 15 12841
imp 12842 11
v n61
* 116 12844
+ 12845 12420
+ 12846 11992
+ 12847 748
+ 12848 1
* 119 12844
+ 12850 12415
+ 12851 11986
+ 12852 764
+ 12853 18
= 12849 12854
* 126 12844
+ 12856 12432
+ 11975 12857
+ 12858 11992
+ 12859 783
+ 12860 1
* 123 12844
+ 12862 12426
+ 11980 12863
+ 12864 11986
+ 12865 801
+ 12866 1
= 12861 12867
imp 12868 11
imp 12855 12869
imp 12870 11
imp 12871 11
all 12872
imp 12873 11
imp 12874 11
all 12875
imp 12876 11
imp 12877 11
all 12878
imp 12879 11
imp 12880 11
all 12881
imp 12882 11
imp 12883 11
all 12884
imp 12885 11
imp 12886 11
all 12887
imp 12888 11
imp 12889 11
all 12890
imp 12891 11
imp 12892 11
all 12893
imp 12894 11
+ 10654 860
+ 604 12896
+ 11122 866
+ 608 12898
= 12897 12899
+ 9734 874
+ 615 12901
+ 10174 880
+ 620 12903
= 12902 12904
imp 12905 11
imp 12900 12906
imp 12907 11
imp 12908 11
all 12909
imp 12910 11
imp 12911 11
all 12912
imp 12913 11
imp 12914 11
all 12915
imp 12916 11
imp 12917 11
all 12918
imp 12919 11
+ 9240 899
+ 9240 901
+ 9240 903
* 12922 12923
+ 8747 906
+ 8747 908
* 12925 12926
+ 12924 12927
+ 7784 913
+ 8251 916
* 12929 12930
+ 8251 920
+ 7784 923
* 12932 12933
+ 12931 12934
+ 12928 12935
* 12921 12936
+ 8747 929
* 12925 12923
* 12922 12926
+ 12939 12940
* 12932 12930
* 12929 12933
+ 12942 12943
+ 12941 12944
* 12938 12945
+ 12937 12946
+ 7784 941
* 12922 12930
* 12925 12933
+ 12949 12950
* 12932 12923
* 12929 12926
+ 12952 12953
+ 12951 12954
+ 12955 12935
* 12948 12956
+ 8251 953
* 12925 12930
* 12922 12933
+ 12959 12960
* 12929 12923
* 12932 12926
+ 12962 12963
+ 12961 12964
+ 12965 12944
* 12958 12966
+ 12957 12967
+ 12947 12968
+ 12969 972
* 12938 12936
* 12921 12945
+ 12971 12972
* 12958 12956
* 12948 12966
+ 12974 12975
+ 12973 12976
+ 12977 987
= 12970 12978
* 12921 12956
* 12938 12966
+ 12980 12981
* 12958 12936
* 12948 12945
+ 12983 12984
+ 12982 12985
+ 12986 12968
+ 12987 1005
* 12938 12956
* 12921 12966
+ 12989 12990
* 12948 12936
* 12958 12945
+ 12992 12993
+ 12991 12994
+ 12995 12976
+ 12996 1022
= 12988 12997
imp 12998 11
imp 12979 12999
imp 13000 11
imp 13001 11
imp 12920 13002
imp 13003 11
imp 13004 11
imp 853 13005
imp 13006 11
imp 13007 11
imp 12895 13008
imp 13009 11
imp 13010 11
imp 730 13011
imp 13012 11
imp 13013 11
imp 637 13014
imp 13015 11
imp 13016 11
all 13017
imp 13018 11
imp 13019 11
all 13020
imp 13021 11
imp 13022 11
all 13023
imp 13024 11
imp 13025 11
all 13026
imp 13027 11
imp 12843 13028
all 13029
all 13030
all 13031
all 13032
all 13033
all 13034
all 13035
all 13036
all 13037
all 13038
all 13039
all 13040
all 13041
all 13042
all 13043
all 13044
all 13045
all 13046
all 13047
all 13048
all 13049
+ 27 9240
+ 36 9734
= 13051 13052
+ 41 8251
+ 45 8747
= 13054 13055
imp 13056 11
imp 13053 13057
imp 13058 11
imp 13059 11
all 13060
imp 13061 11
imp 13062 11
all 13063
imp 13064 11
imp 13065 11
all 13066
imp 13067 11
imp 13068 11
all 13069
imp 13070 11
imp 13071 11
= 66 11331
imp 13073 75
imp 13074 11
imp 13075 11
all 13076
imp 13077 11
imp 13078 11
all 13079
imp 13080 11
imp 13081 11
all 13082
imp 13083 11
imp 13084 11
all 13085
imp 13086 11
imp 13087 11
* 16 9734
+ 13089 132
+ 13090 136
+ 11600 13091
+ 13092 1
* 19 9734
+ 13094 148
+ 13095 152
+ 11605 13096
+ 13097 18
= 13093 13098
* 22 9734
+ 13100 169
+ 167 13101
+ 13102 136
+ 11612 13103
+ 13104 1
* 24 9734
+ 13106 187
+ 185 13107
+ 13108 152
+ 11618 13109
+ 13110 1
= 13105 13111
imp 13112 11
imp 13099 13113
imp 13114 11
imp 13115 11
all 13116
imp 13117 11
imp 13118 11
all 13119
imp 13120 11
imp 13121 11
all 13122
imp 13123 11
imp 13124 11
all 13125
imp 13126 11
imp 13127 11
all 13128
imp 13129 11
imp 13130 11
all 13131
imp 13132 11
imp 13133 11
all 13134
imp 13135 11
imp 13136 11
all 13137
imp 13138 11
* 9734 9734
+ 13140 12708
+ 13141 12278
+ 13142 19
* 9240 9734
* 9734 9240
+ 13144 13145
+ 13146 12273
+ 13147 16
= 13143 13148
* 9734 8747
+ 13150 12718
* 8747 9734
+ 13152 12720
+ 13151 13153
+ 13154 12278
+ 13155 24
* 9734 8251
+ 12713 13157
* 8251 9734
+ 13159 12712
+ 13158 13160
+ 13161 12273
+ 13162 22
= 13156 13163
imp 13164 11
imp 13149 13165
imp 13166 11
+ 13089 12662
+ 13168 12239
+ 13169 311
+ 13094 12657
+ 13171 12232
+ 13172 313
= 13170 13173
+ 13100 12674
+ 12218 13175
+ 13176 12239
+ 13177 316
+ 13106 12668
+ 12224 13179
+ 13180 12232
+ 13181 318
= 13178 13182
imp 13183 11
imp 13174 13184
imp 13185 11
imp 13186 11
imp 13167 13187
imp 13188 11
imp 13189 11
all 13190
imp 13191 11
imp 13192 11
all 13193
imp 13194 11
imp 13195 11
all 13196
imp 13197 11
imp 13198 11
all 13199
imp 13200 11
+ 11418 340
+ 13202 344
+ 13203 19
* 65 7784
* 7784 65
+ 13205 13206
+ 13207 352
+ 13208 16
= 13204 13209
* 7784 72
+ 13211 357
* 72 7784
+ 13213 360
+ 13212 13214
+ 13215 344
+ 13216 24
* 7784 70
+ 365 13218
* 70 7784
+ 13220 369
+ 13219 13221
+ 13222 352
+ 13223 22
= 13217 13224
imp 13225 11
imp 13210 13226
imp 13227 11
+ 11367 379
+ 13229 383
+ 13230 385
+ 11372 388
+ 13232 392
+ 13233 394
= 13231 13234
+ 11378 401
+ 399 13236
+ 13237 383
+ 13238 405
+ 11384 411
+ 409 13240
+ 13241 392
+ 13242 415
= 13239 13243
imp 13244 11
imp 13235 13245
imp 13246 11
imp 13247 11
imp 13228 13248
imp 13249 11
imp 13250 11
all 13251
imp 13252 11
imp 13253 11
all 13254
imp 13255 11
imp 13256 11
all 13257
imp 13258 11
imp 13259 11
all 13260
imp 13261 11
imp 13262 575
imp 13263 11
imp 13264 11
imp 13201 13265
imp 13266 11
imp 13267 11
imp 271 13268
imp 13269 11
imp 13270 11
imp 13139 13271
imp 13272 11
imp 13273 11
imp 115 13274
imp 13275 11
imp 13276 11
imp 13088 13277
imp 13278 11
imp 13279 11
imp 13072 13280
imp 13281 11
imp 13282 11
imp 15 13283
imp 13284 11
v n62
* 116 13286
+ 13287 12850
+ 13288 12433
+ 13289 748
+ 13290 1
* 119 13286
+ 13292 12845
+ 13293 12427
+ 13294 764
+ 13295 18
= 13291 13296
* 126 13286
+ 13298 12862
+ 12416 13299
+ 13300 12433
+ 13301 783
+ 13302 1
* 123 13286
+ 13304 12856
+ 12421 13305
+ 13306 12427
+ 13307 801
+ 13308 1
= 13303 13309
imp 13310 11
imp 13297 13311
imp 13312 11
imp 13313 11
all 13314
imp 13315 11
imp 13316 11
all 13317
imp 13318 11
imp 13319 11
all 13320
imp 13321 11
imp 13322 11
all 13323
imp 13324 11
imp 13325 11
all 13326
imp 13327 11
imp 13328 11
all 13329
imp 13330 11
imp 13331 11
all 13332
imp 13333 11
imp 13334 11
all 13335
imp 13336 11
+ 11122 860
+ 604 13338
+ 11597 866
+ 608 13340
= 13339 13341
+ 10174 874
+ 615 13343
+ 10654 880
+ 620 13345
= 13344 13346
imp 13347 11
imp 13342 13348
imp 13349 11
imp 13350 11
all 13351
imp 13352 11
imp 13353 11
all 13354
imp 13355 11
imp 13356 11
all 13357
imp 13358 11
imp 13359 11
all 13360
imp 13361 11
+ 9734 899
+ 9734 901
+ 9734 903
* 13364 13365
+ 9240 906
+ 9240 908
* 13367 13368
+ 13366 13369
+ 8251 913
+ 8747 916
* 13371 13372
+ 8747 920
+ 8251 923
* 13374 13375
+ 13373 13376
+ 13370 13377
* 13363 13378
+ 9240 929
* 13367 13365
* 13364 13368
+ 13381 13382
* 13374 13372
* 13371 13375
+ 13384 13385
+ 13383 13386
* 13380 13387
+ 13379 13388
+ 8251 941
* 13364 13372
* 13367 13375
+ 13391 13392
* 13374 13365
* 13371 13368
+ 13394 13395
+ 13393 13396
+ 13397 13377
* 13390 13398
+ 8747 953
* 13367 13372
* 13364 13375
+ 13401 13402
* 13371 13365
* 13374 13368
+ 13404 13405
+ 13403 13406
+ 13407 13386
* 13400 13408
+ 13399 13409
+ 13389 13410
+ 13411 972
* 13380 13378
* 13363 13387
+ 13413 13414
* 13400 13398
* 13390 13408
+ 13416 13417
+ 13415 13418
+ 13419 987
= 13412 13420
* 13363 13398
* 13380 13408
+ 13422 13423
* 13400 13378
* 13390 13387
+ 13425 13426
+ 13424 13427
+ 13428 13410
+ 13429 1005
* 13380 13398
* 13363 13408
+ 13431 13432
* 13390 13378
* 13400 13387
+ 13434 13435
+ 13433 13436
+ 13437 13418
+ 13438 1022
= 13430 13439
imp 13440 11
imp 13421 13441
imp 13442 11
imp 13443 11
imp 13362 13444
imp 13445 11
imp 13446 11
imp 853 13447
imp 13448 11
imp 13449 11
imp 13337 13450
imp 13451 11
imp 13452 11
imp 730 13453
imp 13454 11
imp 13455 11
imp 637 13456
imp 13457 11
imp 13458 11
all 13459
imp 13460 11
imp 13461 11
all 13462
imp 13463 11
imp 13464 11
all 13465
imp 13466 11
imp 13467 11
all 13468
imp 13469 11
imp 13285 13470
all 13471
all 13472
all 13473
all 13474
all 13475
all 13476
all 13477
all 13478
all 13479
all 13480
all 13481
all 13482
all 13483
all 13484
all 13485
all 13486
all 13487
all 13488
all 13489
all 13490
all 13491
all 13492
+ 27 9734
+ 36 10174
= 13494 13495
+ 41 8747
+ 45 9240
= 13497 13498
imp 13499 11
imp 13496 13500
imp 13501 11
imp 13502 11
all 13503
imp 13504 11
imp 13505 11
all 13506
imp 13507 11
imp 13508 11
all 13509
imp 13510 11
imp 13511 11
all 13512
imp 13513 11
imp 13514 11
+ 11976 137
+ 13516 1
+ 11981 153
+ 13518 18
= 13517 13519
+ 11988 172
+ 13521 1
+ 11994 190
+ 13523 1
= 13522 13524
imp 13525 11
imp 13520 13526
imp 13527 11
imp 13528 11
all 13529
imp 13530 11
imp 13531 11
all 13532
imp 13533 11
imp 13534 11
all 13535
imp 13536 11
imp 13537 11
all 13538
imp 13539 11
imp 13540 11
all 13541
imp 13542 11
imp 13543 11
all 13544
imp 13545 11
imp 13546 11
all 13547
imp 13548 11
imp 13549 11
all 13550
imp 13551 11
* 10174 10174
+ 13553 13140
+ 13554 12714
+ 13555 19
* 9734 10174
* 10174 9734
+ 13557 13558
+ 13559 12709
+ 13560 16
= 13556 13561
* 10174 9240
+ 13563 13150
* 9240 10174
+ 13565 13152
+ 13564 13566
+ 13567 12714
+ 13568 24
* 10174 8747
+ 13145 13570
* 8747 10174
+ 13572 13144
+ 13571 13573
+ 13574 12709
+ 13575 22
= 13569 13576
imp 13577 11
imp 13562 13578
imp 13579 11
* 16 10174
+ 13581 13094
+ 13582 12675
+ 13583 311
* 19 10174
+ 13585 13089
+ 13586 12669
+ 13587 313
= 13584 13588
* 22 10174
+ 13590 13106
+ 12658 13591
+ 13592 12675
+ 13593 316
* 24 10174
+ 13595 13100
+ 12663 13596
+ 13597 12669
+ 13598 318
= 13594 13599
imp 13600 11
imp 13589 13601
imp 13602 11
imp 13603 11
imp 13580 13604
imp 13605 11
imp 13606 11
all 13607
imp 13608 11
imp 13609 11
all 13610
imp 13611 11
imp 13612 11
all 13613
imp 13614 11
imp 13615 11
all 13616
imp 13617 11
imp 13618 578
imp 13619 11
imp 13620 11
imp 271 13621
imp 13622 11
imp 13623 11
imp 13552 13624
imp 13625 11
imp 13626 11
imp 115 13627
imp 13628 11
imp 13629 11
imp 90 13630
imp 13631 11
imp 13632 11
imp 13515 13633
imp 13634 11
imp 13635 11
imp 15 13636
imp 13637 11
v n63
* 116 13639
+ 13640 13292
+ 13641 12863
+ 13642 748
+ 13643 1
* 119 13639
+ 13645 13287
+ 13646 12857
+ 13647 764
+ 13648 18
= 13644 13649
* 126 13639
+ 13651 13304
+ 12846 13652
+ 13653 12863
+ 13654 783
+ 13655 1
* 123 13639
+ 13657 13298
+ 12851 13658
+ 13659 12857
+ 13660 801
+ 13661 1
= 13656 13662
imp 13663 11
imp 13650 13664
imp 13665 11
imp 13666 11
all 13667
imp 13668 11
imp 13669 11
all 13670
imp 13671 11
imp 13672 11
all 13673
imp 13674 11
imp 13675 11
all 13676
imp 13677 11
imp 13678 11
all 13679
imp 13680 11
imp 13681 11
all 13682
imp 13683 11
imp 13684 11
all 13685
imp 13686 11
imp 13687 11
all 13688
imp 13689 11
+ 11597 860
+ 604 13691
+ 11973 866
+ 608 13693
= 13692 13694
+ 10654 874
+ 615 13696
+ 11122 880
+ 620 13698
= 13697 13699
imp 13700 11
imp 13695 13701
imp 13702 11
imp 13703 11
all 13704
imp 13705 11
imp 13706 11
all 13707
imp 13708 11
imp 13709 11
all 13710
imp 13711 11
imp 13712 11
all 13713
imp 13714 11
+ 10174 899
+ 10174 901
+ 10174 903
* 13717 13718
+ 9734 906
+ 9734 908
* 13720 13721
+ 13719 13722
+ 8747 913
+ 9240 916
* 13724 13725
+ 9240 920
+ 8747 923
* 13727 13728
+ 13726 13729
+ 13723 13730
* 13716 13731
+ 9734 929
* 13720 13718
* 13717 13721
+ 13734 13735
* 13727 13725
* 13724 13728
+ 13737 13738
+ 13736 13739
* 13733 13740
+ 13732 13741
+ 8747 941
* 13717 13725
* 13720 13728
+ 13744 13745
* 13727 13718
* 13724 13721
+ 13747 13748
+ 13746 13749
+ 13750 13730
* 13743 13751
+ 9240 953
* 13720 13725
* 13717 13728
+ 13754 13755
* 13724 13718
* 13727 13721
+ 13757 13758
+ 13756 13759
+ 13760 13739
* 13753 13761
+ 13752 13762
+ 13742 13763
+ 13764 972
* 13733 13731
* 13716 13740
+ 13766 13767
* 13753 13751
* 13743 13761
+ 13769 13770
+ 13768 13771
+ 13772 987
= 13765 13773
* 13716 13751
* 13733 13761
+ 13775 13776
* 13753 13731
* 13743 13740
+ 13778 13779
+ 13777 13780
+ 13781 13763
+ 13782 1005
* 13733 13751
* 13716 13761
+ 13784 13785
* 13743 13731
* 13753 13740
+ 13787 13788
+ 13786 13789
+ 13790 13771
+ 13791 1022
= 13783 13792
imp 13793 11
imp 13774 13794
imp 13795 11
imp 13796 11
imp 13715 13797
imp 13798 11
imp 13799 11
imp 853 13800
imp 13801 11
imp 13802 11
imp 13690 13803
imp 13804 11
imp 13805 11
imp 730 13806
imp 13807 11
imp 13808 11
imp 637 13809
imp 13810 11
imp 13811 11
all 13812
imp 13813 11
imp 13814 11
all 13815
imp 13816 11
imp 13817 11
all 13818
imp 13819 11
imp 13820 11
all 13821
imp 13822 11
imp 13638 13823
all 13824
all 13825
all 13826
all 13827
all 13828
all 13829
all 13830
all 13831
all 13832
all 13833
all 13834
all 13835
all 13836
all 13837
all 13838
all 13839
all 13840
all 13841
all 13842
all 13843
all 13844
all 13845
all 13846
+ 27 10174
+ 36 10654
= 13848 13849
+ 45 9734
= 43 13851
imp 13852 11
imp 13850 13853
imp 13854 11
imp 13855 11
all 13856
imp 13857 11
imp 13858 11
all 13859
imp 13860 11
imp 13861 11
all 13862
imp 13863 11
imp 13864 11
all 13865
imp 13866 11
imp 13867 11
+ 11615 128
+ 12416 13869
+ 13870 137
+ 13871 1
+ 11609 144
+ 12421 13873
+ 13874 153
+ 13875 18
= 13872 13876
+ 11598 158
+ 13878 12427
+ 13879 13869
+ 13880 172
+ 13881 1
+ 11603 176
+ 13883 12433
+ 13884 13873
+ 13885 190
+ 13886 1
= 13882 13887
imp 13888 11
imp 13877 13889
imp 13890 11
imp 13891 11
all 13892
imp 13893 11
imp 13894 11
all 13895
imp 13896 11
imp 13897 11
all 13898
imp 13899 11
imp 13900 11
all 13901
imp 13902 11
imp 13903 11
all 13904
imp 13905 11
imp 13906 11
all 13907
imp 13908 11
imp 13909 11
all 13910
imp 13911 11
imp 13912 11
all 13913
imp 13914 11
* 10654 10654
+ 13916 13553
* 42 9734
* 9734 42
+ 13918 13919
+ 13917 13920
+ 13921 19
* 10174 10654
* 10654 10174
+ 13923 13924
+ 13140 284
+ 13925 13926
+ 13927 16
= 13922 13928
* 10654 9734
* 10174 42
+ 13930 13931
* 9734 10654
* 42 10174
+ 13933 13934
+ 13932 13935
+ 13936 13920
+ 13937 24
* 10654 42
+ 13558 13939
* 42 10654
+ 13941 13557
+ 13940 13942
+ 13943 13926
+ 13944 22
= 13938 13945
imp 13946 11
imp 13929 13947
imp 13948 11
* 16 10654
+ 13950 13585
+ 13106 135
+ 13951 13952
+ 13953 311
* 19 10654
+ 13955 13581
+ 13100 151
+ 13956 13957
+ 13958 313
= 13954 13959
+ 13089 166
* 22 10654
+ 13962 13595
+ 13961 13963
+ 13964 13952
+ 13965 316
+ 13094 184
* 24 10654
+ 13968 13590
+ 13967 13969
+ 13970 13957
+ 13971 318
= 13966 13972
imp 13973 11
imp 13960 13974
imp 13975 11
imp 13976 11
imp 13949 13977
imp 13978 11
imp 13979 11
all 13980
imp 13981 11
imp 13982 11
all 13983
imp 13984 11
imp 13985 11
all 13986
imp 13987 11
imp 13988 11
all 13989
imp 13990 11
imp 13991 578
imp 13992 11
imp 13993 11
imp 271 13994
imp 13995 11
imp 13996 11
imp 13915 13997
imp 13998 11
imp 13999 11
imp 115 14000
imp 14001 11
imp 14002 11
imp 90 14003
imp 14004 11
imp 14005 11
imp 13868 14006
imp 14007 11
imp 14008 11
imp 15 14009
imp 14010 11
v n64
* 116 14012
+ 14013 13645
+ 13304 739
+ 14014 14015
+ 14016 748
+ 14017 1
* 119 14012
+ 14019 13640
+ 13298 755
+ 14020 14021
+ 14022 764
+ 14023 18
= 14018 14024
+ 13287 769
* 126 14012
+ 14027 13657
+ 14026 14028
+ 14029 14015
+ 14030 783
+ 14031 1
+ 13292 787
* 123 14012
+ 14034 13651
+ 14033 14035
+ 14036 14021
+ 14037 801
+ 14038 1
= 14032 14039
imp 14040 11
imp 14025 14041
imp 14042 11
imp 14043 11
all 14044
imp 14045 11
imp 14046 11
all 14047
imp 14048 11
imp 14049 11
all 14050
imp 14051 11
imp 14052 11
all 14053
imp 14054 11
imp 14055 11
all 14056
imp 14057 11
imp 14058 11
all 14059
imp 14060 11
imp 14061 11
all 14062
imp 14063 11
imp 14064 11
all 14065
imp 14066 11
+ 11973 860
+ 604 14068
+ 12414 866
+ 608 14070
= 14069 14071
+ 11597 880
+ 620 14073
= 876 14074
imp 14075 11
imp 14072 14076
imp 14077 11
imp 14078 11
all 14079
imp 14080 11
imp 14081 11
all 14082
imp 14083 11
imp 14084 11
all 14085
imp 14086 11
imp 14087 11
all 14088
imp 14089 11
+ 10654 899
+ 10654 901
+ 10654 903
* 14092 14093
+ 10174 906
+ 10174 908
* 14095 14096
+ 14094 14097
+ 9734 916
* 914 14099
+ 9734 920
* 14101 924
+ 14100 14102
+ 14098 14103
* 14091 14104
+ 10174 929
* 14095 14093
* 14092 14096
+ 14107 14108
* 14101 14099
+ 14110 935
+ 14109 14111
* 14106 14112
+ 14105 14113
* 14092 14099
* 14095 924
+ 14115 14116
* 14101 14093
* 914 14096
+ 14118 14119
+ 14117 14120
+ 14121 14103
* 942 14122
+ 9734 953
* 14095 14099
* 14092 924
+ 14125 14126
* 914 14093
* 14101 14096
+ 14128 14129
+ 14127 14130
+ 14131 14111
* 14124 14132
+ 14123 14133
+ 14114 14134
+ 14135 972
* 14106 14104
* 14091 14112
+ 14137 14138
* 14124 14122
* 942 14132
+ 14140 14141
+ 14139 14142
+ 14143 987
= 14136 14144
* 14091 14122
* 14106 14132
+ 14146 14147
* 14124 14104
* 942 14112
+ 14149 14150
+ 14148 14151
+ 14152 14134
+ 14153 1005
* 14106 14122
* 14091 14132
+ 14155 14156
* 942 14104
* 14124 14112
+ 14158 14159
+ 14157 14160
+ 14161 14142
+ 14162 1022
= 14154 14163
imp 14164 11
imp 14145 14165
imp 14166 11
imp 14167 11
imp 14090 14168
imp 14169 11
imp 14170 11
imp 853 14171
imp 14172 11
imp 14173 11
imp 14067 14174
imp 14175 11
imp 14176 11
imp 730 14177
imp 14178 11
imp 14179 11
imp 637 14180
imp 14181 11
imp 14182 11
all 14183
imp 14184 11
imp 14185 11
all 14186
imp 14187 11
imp 14188 11
all 14189
imp 14190 11
imp 14191 11
all 14192
imp 14193 11
imp 14011 14194
all 14195
all 14196
all 14197
all 14198
all 14199
all 14200
all 14201
all 14202
all 14203
all 14204
all 14205
all 14206
all 14207
all 14208
all 14209
all 14210
all 14211
all 14212
all 14213
all 14214
all 14215
all 14216
all 14217
all 14218
+ 27 10654
+ 36 11122
= 14220 14221
imp 14222 49
imp 14223 11
imp 14224 11
all 14225
imp 14226 11
imp 14227 11
all 14228
imp 14229 11
imp 14230 11
all 14231
imp 14232 11
imp 14233 11
all 14234
imp 14235 11
imp 14236 11
+ 12846 129
+ 14238 137
+ 14239 1
+ 12851 145
+ 14241 153
+ 14242 18
= 14240 14243
+ 159 12857
+ 14245 129
+ 14246 172
+ 14247 1
+ 177 12863
+ 14249 145
+ 14250 190
+ 14251 1
= 14248 14252
imp 14253 11
imp 14244 14254
imp 14255 11
imp 14256 11
all 14257
imp 14258 11
imp 14259 11
all 14260
imp 14261 11
imp 14262 11
all 14263
imp 14264 11
imp 14265 11
all 14266
imp 14267 11
imp 14268 11
all 14269
imp 14270 11
imp 14271 11
all 14272
imp 14273 11
imp 14274 11
all 14275
imp 14276 11
imp 14277 11
all 14278
imp 14279 11
* 11122 11122
+ 14281 13916
+ 14282 277
+ 14283 19
* 10654 11122
* 11122 10654
+ 14285 14286
+ 14287 285
+ 14288 16
= 14284 14289
* 11122 46
+ 14291 13939
* 46 11122
+ 14293 13941
+ 14292 14294
+ 14295 277
+ 14296 24
* 10654 46
* 11122 42
+ 14298 14299
* 42 11122
* 46 10654
+ 14301 14302
+ 14300 14303
+ 14304 285
+ 14305 22
= 14297 14306
imp 14307 11
imp 14290 14308
imp 14309 11
* 16 11122
+ 14311 13955
+ 14312 136
+ 14313 311
* 19 11122
+ 14315 13950
+ 14316 152
+ 14317 313
= 14314 14318
* 22 11122
+ 14320 13968
+ 167 14321
+ 14322 136
+ 14323 316
* 24 11122
+ 14325 13962
+ 185 14326
+ 14327 152
+ 14328 318
= 14324 14329
imp 14330 11
imp 14319 14331
imp 14332 11
imp 14333 11
imp 14310 14334
imp 14335 11
imp 14336 11
all 14337
imp 14338 11
imp 14339 11
all 14340
imp 14341 11
imp 14342 11
all 14343
imp 14344 11
imp 14345 11
all 14346
imp 14347 11
imp 14348 578
imp 14349 11
imp 14350 11
imp 271 14351
imp 14352 11
imp 14353 11
imp 14280 14354
imp 14355 11
imp 14356 11
imp 115 14357
imp 14358 11
imp 14359 11
imp 90 14360
imp 14361 11
imp 14362 11
imp 14237 14363
imp 14364 11
imp 14365 11
imp 15 14366
imp 14367 11
v n65
* 116 14369
+ 14370 14019
+ 14371 740
+ 14372 748
+ 14373 1
* 119 14369
+ 14375 14013
+ 14376 756
+ 14377 764
+ 14378 18
= 14374 14379
* 126 14369
+ 14381 14034
+ 770 14382
+ 14383 740
+ 14384 783
+ 14385 1
* 123 14369
+ 14387 14027
+ 788 14388
+ 14389 756
+ 14390 801
+ 14391 1
= 14386 14392
imp 14393 11
imp 14380 14394
imp 14395 11
imp 14396 11
all 14397
imp 14398 11
imp 14399 11
all 14400
imp 14401 11
imp 14402 11
all 14403
imp 14404 11
imp 14405 11
all 14406
imp 14407 11
imp 14408 11
all 14409
imp 14410 11
imp 14411 11
all 14412
imp 14413 11
imp 14414 11
all 14415
imp 14416 11
imp 14417 11
all 14418
imp 14419 11
+ 12414 860
+ 604 14421
+ 12844 866
+ 608 14423
= 14422 14424
imp 14425 884
imp 14426 11
imp 14427 11
all 14428
imp 14429 11
imp 14430 11
all 14431
imp 14432 11
imp 14433 11
all 14434
imp 14435 11
imp 14436 11
all 14437
imp 14438 11
+ 11122 899
+ 11122 901
+ 11122 903
* 14441 14442
+ 10654 906
+ 10654 908
* 14444 14445
+ 14443 14446
+ 14447 926
* 14440 14448
+ 10654 929
* 14444 14442
* 14441 14445
+ 14451 14452
+ 14453 936
* 14450 14454
+ 14449 14455
* 14441 917
* 14444 924
+ 14457 14458
* 921 14442
* 914 14445
+ 14460 14461
+ 14459 14462
+ 14463 926
* 942 14464
* 14444 917
* 14441 924
+ 14466 14467
* 914 14442
* 921 14445
+ 14469 14470
+ 14468 14471
+ 14472 936
* 954 14473
+ 14465 14474
+ 14456 14475
+ 14476 972
* 14450 14448
* 14440 14454
+ 14478 14479
* 954 14464
* 942 14473
+ 14481 14482
+ 14480 14483
+ 14484 987
= 14477 14485
* 14440 14464
* 14450 14473
+ 14487 14488
* 954 14448
* 942 14454
+ 14490 14491
+ 14489 14492
+ 14493 14475
+ 14494 1005
* 14450 14464
* 14440 14473
+ 14496 14497
* 942 14448
* 954 14454
+ 14499 14500
+ 14498 14501
+ 14502 14483
+ 14503 1022
= 14495 14504
imp 14505 11
imp 14486 14506
imp 14507 11
imp 14508 11
imp 14439 14509
imp 14510 11
imp 14511 11
imp 853 14512
imp 14513 11
imp 14514 11
imp 14420 14515
imp 14516 11
imp 14517 11
imp 730 14518
imp 14519 11
imp 14520 11
imp 637 14521
imp 14522 11
imp 14523 11
all 14524
imp 14525 11
imp 14526 11
all 14527
imp 14528 11
imp 14529 11
all 14530
imp 14531 11
imp 14532 11
all 14533
imp 14534 11
imp 14368 14535
all 14536
all 14537
all 14538
all 14539
all 14540
all 14541
all 14542
all 14543
all 14544
all 14545
all 14546
all 14547
all 14548
all 14549
all 14550
all 14551
all 14552
all 14553
all 14554
all 14555
all 14556
all 14557
all 14558
all 14559
all 14560
+ 36 11597
= 29 14562
imp 14563 49
imp 14564 11
imp 14565 11
all 14566
imp 14567 11
imp 14568 11
all 14569
imp 14570 11
imp 14571 11
all 14572
imp 14573 11
imp 14574 11
all 14575
imp 14576 11
imp 14577 11
+ 13287 121
+ 14579 129
+ 14580 137
+ 14581 1
+ 13292 141
+ 14583 145
+ 14584 153
+ 14585 18
= 14582 14586
+ 13298 161
+ 159 14588
+ 14589 129
+ 14590 172
+ 14591 1
+ 13304 179
+ 177 14593
+ 14594 145
+ 14595 190
+ 14596 1
= 14592 14597
imp 14598 11
imp 14587 14599
imp 14600 11
imp 14601 11
all 14602
imp 14603 11
imp 14604 11
all 14605
imp 14606 11
imp 14607 11
all 14608
imp 14609 11
imp 14610 11
all 14611
imp 14612 11
imp 14613 11
all 14614
imp 14615 11
imp 14616 11
all 14617
imp 14618 11
imp 14619 11
all 14620
imp 14621 11
imp 14622 11
all 14623
imp 14624 11
* 11597 11597
+ 14626 273
+ 14627 277
+ 14628 19
* 28 11597
* 11597 28
+ 14630 14631
+ 14632 285
+ 14633 16
= 14629 14634
* 11597 46
+ 14636 290
* 46 11597
+ 14638 293
+ 14637 14639
+ 14640 277
+ 14641 24
* 11597 42
+ 298 14643
* 42 11597
+ 14645 302
+ 14644 14646
+ 14647 285
+ 14648 22
= 14642 14649
imp 14650 11
imp 14635 14651
imp 14652 11
* 16 11597
+ 14654 132
+ 14655 136
+ 14656 311
* 19 11597
+ 14658 148
+ 14659 152
+ 14660 313
= 14657 14661
* 22 11597
+ 14663 169
+ 167 14664
+ 14665 136
+ 14666 316
* 24 11597
+ 14668 187
+ 185 14669
+ 14670 152
+ 14671 318
= 14667 14672
imp 14673 11
imp 14662 14674
imp 14675 11
imp 14676 11
imp 14653 14677
imp 14678 11
imp 14679 11
all 14680
imp 14681 11
imp 14682 11
all 14683
imp 14684 11
imp 14685 11
all 14686
imp 14687 11
imp 14688 11
all 14689
imp 14690 11
imp 14691 578
imp 14692 11
imp 14693 11
imp 271 14694
imp 14695 11
imp 14696 11
imp 14625 14697
imp 14698 11
imp 14699 11
imp 115 14700
imp 14701 11
imp 14702 11
imp 90 14703
imp 14704 11
imp 14705 11
imp 14578 14706
imp 14707 11
imp 14708 11
imp 15 14709
imp 14710 11
v n66
* 116 14712
+ 14713 734
+ 14714 740
+ 14715 748
+ 14716 1
* 119 14712
+ 14718 752
+ 14719 756
+ 14720 764
+ 14721 18
= 14717 14722
* 126 14712
+ 14724 772
+ 770 14725
+ 14726 740
+ 14727 783
+ 14728 1
* 123 14712
+ 14730 790
+ 788 14731
+ 14732 756
+ 14733 801
+ 14734 1
= 14729 14735
imp 14736 11
imp 14723 14737
imp 14738 11
imp 14739 11
all 14740
imp 14741 11
imp 14742 11
all 14743
imp 14744 11
imp 14745 11
all 14746
imp 14747 11
imp 14748 11
all 14749
imp 14750 11
imp 14751 11
all 14752
imp 14753 11
imp 14754 11
all 14755
imp 14756 11
imp 14757 11
all 14758
imp 14759 11
imp 14760 11
all 14761
imp 14762 11
+ 13286 866
+ 608 14764
= 862 14765
imp 14766 884
imp 14767 11
imp 14768 11
all 14769
imp 14770 11
imp 14771 11
all 14772
imp 14773 11
imp 14774 11
all 14775
imp 14776 11
imp 14777 11
all 14778
imp 14779 11
+ 11597 899
+ 11597 901
+ 11597 903
* 14782 14783
+ 14784 910
+ 14785 926
* 14781 14786
* 907 14783
* 14782 909
+ 14788 14789
+ 14790 936
* 930 14791
+ 14787 14792
* 14782 917
+ 14794 944
* 921 14783
+ 14796 947
+ 14795 14797
+ 14798 926
* 942 14799
* 14782 924
+ 955 14801
* 914 14783
+ 14803 959
+ 14802 14804
+ 14805 936
* 954 14806
+ 14800 14807
+ 14793 14808
+ 14809 972
* 930 14786
* 14781 14791
+ 14811 14812
* 954 14799
* 942 14806
+ 14814 14815
+ 14813 14816
+ 14817 987
= 14810 14818
* 14781 14799
* 930 14806
+ 14820 14821
* 954 14786
* 942 14791
+ 14823 14824
+ 14822 14825
+ 14826 14808
+ 14827 1005
* 930 14799
* 14781 14806
+ 14829 14830
* 942 14786
* 954 14791
+ 14832 14833
+ 14831 14834
+ 14835 14816
+ 14836 1022
= 14828 14837
imp 14838 11
imp 14819 14839
imp 14840 11
imp 14841 11
imp 14780 14842
imp 14843 11
imp 14844 11
imp 853 14845
imp 14846 11
imp 14847 11
imp 14763 14848
imp 14849 11
imp 14850 11
imp 730 14851
imp 14852 11
imp 14853 11
imp 637 14854
imp 14855 11
imp 14856 11
all 14857
imp 14858 11
imp 14859 11
all 14860
imp 14861 11
imp 14862 11
all 14863
imp 14864 11
imp 14865 11
all 14866
imp 14867 11
imp 14711 14868
all 14869
all 14870
all 14871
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
all 14882
all 14883
all 14884
all 14885
all 14886
all 14887
all 14888
all 14889
all 14890
all 14891
all 14892
all 14893
all 14894
hyp
mp 1083 14896 14896
spec 1082 67 14897
spec 14895 65 14898
spec 14561 72 14899
spec 14219 70 14900
spec 13847 93 14901
spec 13493 91 14902
spec 13050 98 14903
spec 12619 96 14904
spec 12177 0 14905
spec 11800 3 14906
spec 11324 6 14907
spec 10855 8 14908
spec 10374 313 14909
spec 9947 311 14910
spec 9452 318 14911
spec 8962 316 14912
spec 8461 394 14913
spec 7993 385 14914
spec 7515 415 14915
spec 7041 405 14916
spec 6563 116 14917
spec 6081 119 14918
spec 5582 126 14919
spec 5086 123 14920
spec 4588 16 14921
spec 4110 19 14922
spec 3489 22 14923
spec 2870 24 14924
mp 598 14925 14896
+ 8251 1328
+ 1535 14927
+ 8747 1334
+ 1550 14929
= 14928 14930
+ 7307 1342
+ 1560 14932
+ 7784 1348
+ 1570 14934
= 14933 14935
imp 14936 11
imp 14931 14937
imp 14938 11
+ 1340 1346
+ 8251 14940
+ 1588 14941
+ 1340 1339
+ 8747 14943
+ 1598 14944
= 14942 14945
+ 1327 1324
+ 14947 1346
+ 7307 14948
+ 1604 14949
+ 1327 1333
+ 14951 1339
+ 7784 14952
+ 1610 14953
= 14950 14954
imp 14955 11
imp 14946 14956
imp 14957 11
+ 1333 1339
+ 8251 14959
+ 1625 14960
+ 1324 1346
+ 8747 14962
+ 1635 14963
= 14961 14964
+ 1346 1333
+ 14966 1339
+ 7307 14967
+ 1641 14968
+ 1339 1324
+ 14970 1346
+ 7784 14971
+ 1647 14972
= 14969 14973
imp 14974 11
imp 14965 14975
imp 14976 11
+ 1658 1551
+ 1662 4881
= 14978 14979
+ 1668 1571
+ 1673 1536
= 14981 14982
imp 14983 11
imp 14980 14984
imp 14985 11
* 731 16
* 1561 19
+ 14987 14988
* 733 22
* 736 24
+ 14990 14991
+ 14989 14992
+ 1778 14993
* 1561 16
* 731 19
+ 14995 14996
* 736 22
* 733 24
+ 14998 14999
+ 14997 15000
+ 1793 15001
= 14994 15002
* 731 22
* 1561 24
+ 15004 15005
* 736 16
* 733 19
+ 15007 15008
+ 15006 15009
+ 15010 14992
+ 1810 15011
* 1561 22
* 731 24
+ 15013 15014
* 733 16
* 736 19
+ 15016 15017
+ 15015 15018
+ 15019 15000
+ 1827 15020
= 15012 15021
imp 15022 11
imp 15003 15023
imp 15024 11
imp 15025 2087
imp 15026 11
imp 15027 11
imp 1741 15028
imp 15029 11
imp 15030 11
imp 14986 15031
imp 15032 11
imp 15033 11
imp 14977 15034
imp 15035 11
imp 15036 11
imp 14958 15037
imp 15038 11
imp 15039 11
imp 14939 15040
imp 15041 11
imp 15042 11
all 15043
imp 15044 11
imp 15045 11
all 15046
imp 15047 11
imp 15048 11
all 15049
imp 15050 11
imp 15051 11
all 15052
imp 15053 11
imp 15054 11
all 15055
imp 15056 11
imp 15057 11
all 15058
imp 15059 11
imp 15060 11
all 15061
imp 15062 11
imp 15063 11
all 15064
imp 15065 11
imp 15066 11
all 15067
imp 15068 11
imp 15069 11
all 15070
imp 15071 11
imp 15072 11
all 15073
imp 15074 11
imp 15075 11
all 15076
imp 15077 11
imp 15078 11
all 15079
imp 15080 11
imp 15081 11
all 15082
imp 15083 11
imp 15084 11
all 15085
imp 15086 11
imp 15087 11
all 15088
imp 15089 11
imp 15090 11
all 15091
imp 15092 11
imp 15093 11
all 15094
imp 15095 11
imp 15096 11
all 15097
imp 15098 11
imp 15099 11
all 15100
imp 15101 11
imp 15102 11
all 15103
imp 15104 11
imp 15105 11
all 15106
imp 15107 11
imp 15108 11
all 15109
imp 15110 11
imp 15111 11
all 15112
imp 15113 11
+ 8747 1328
+ 1535 15115
+ 9240 1334
+ 1550 15117
= 15116 15118
+ 7784 1342
+ 1560 15120
+ 8251 1348
+ 1570 15122
= 15121 15123
imp 15124 11
imp 15119 15125
imp 15126 11
+ 8747 14940
+ 1588 15128
+ 9240 14943
+ 1598 15130
= 15129 15131
+ 7784 14948
+ 1604 15133
+ 8251 14952
+ 1610 15135
= 15134 15136
imp 15137 11
imp 15132 15138
imp 15139 11
+ 8747 14959
+ 1625 15141
+ 9240 14962
+ 1635 15143
= 15142 15144
+ 7784 14967
+ 1641 15146
+ 8251 14971
+ 1647 15148
= 15147 15149
imp 15150 11
imp 15145 15151
imp 15152 11
+ 1658 4881
+ 1662 5378
= 15154 15155
+ 1668 1536
+ 1673 1551
= 15157 15158
imp 15159 11
imp 15156 15160
imp 15161 11
* 1571 19
+ 14995 15163
+ 15004 14999
+ 15164 15165
+ 1778 15166
* 1571 16
+ 15168 14988
+ 14990 15014
+ 15169 15170
+ 1793 15171
= 15167 15172
* 1571 24
+ 15013 15174
+ 15016 14996
+ 15175 15176
+ 15177 15165
+ 1810 15178
* 1571 22
+ 15180 15005
+ 14987 15008
+ 15181 15182
+ 15183 15170
+ 1827 15184
= 15179 15185
imp 15186 11
imp 15173 15187
imp 15188 11
imp 15189 2087
imp 15190 11
imp 15191 11
imp 1741 15192
imp 15193 11
imp 15194 11
imp 15162 15195
imp 15196 11
imp 15197 11
imp 15153 15198
imp 15199 11
imp 15200 11
imp 15140 15201
imp 15202 11
imp 15203 11
imp 15127 15204
imp 15205 11
imp 15206 11
all 15207
imp 15208 11
imp 15209 11
all 15210
imp 15211 11
imp 15212 11
all 15213
imp 15214 11
imp 15215 11
all 15216
imp 15217 11
imp 15218 11
all 15219
imp 15220 11
imp 15221 11
all 15222
imp 15223 11
imp 15224 11
all 15225
imp 15226 11
imp 15227 11
all 15228
imp 15229 11
imp 15230 11
all 15231
imp 15232 11
imp 15233 11
all 15234
imp 15235 11
imp 15236 11
all 15237
imp 15238 11
imp 15239 11
all 15240
imp 15241 11
imp 15242 11
all 15243
imp 15244 11
imp 15245 11
all 15246
imp 15247 11
imp 15248 11
all 15249
imp 15250 11
imp 15251 11
all 15252
imp 15253 11
imp 15254 11
all 15255
imp 15256 11
imp 15257 11
all 15258
imp 15259 11
imp 15260 11
all 15261
imp 15262 11
imp 15263 11
all 15264
imp 15265 11
imp 15266 11
all 15267
imp 15268 11
imp 15269 11
all 15270
imp 15271 11
imp 15272 11
all 15273
imp 15274 11
imp 15275 11
all 15276
imp 15277 11
+ 9240 1328
+ 1535 15279
+ 9734 1334
+ 1550 15281
= 15280 15282
+ 8251 1342
+ 1560 15284
+ 8747 1348
+ 1570 15286
= 15285 15287
imp 15288 11
imp 15283 15289
imp 15290 11
+ 9240 14940
+ 1588 15292
+ 9734 14943
+ 1598 15294
= 15293 15295
+ 8251 14948
+ 1604 15297
+ 8747 14952
+ 1610 15299
= 15298 15300
imp 15301 11
imp 15296 15302
imp 15303 11
+ 9240 14959
+ 1625 15305
+ 9734 14962
+ 1635 15307
= 15306 15308
+ 8251 14967
+ 1641 15310
+ 8747 14971
+ 1647 15312
= 15311 15313
imp 15314 11
imp 15309 15315
imp 15316 11
+ 1658 5378
+ 1662 5876
= 15318 15319
+ 1668 1551
+ 1673 4881
= 15321 15322
imp 15323 11
imp 15320 15324
imp 15325 11
* 1536 19
+ 15168 15327
+ 15328 15015
+ 1778 15329
* 1536 16
+ 15331 15163
+ 15332 15006
+ 1793 15333
= 15330 15334
* 1536 24
+ 15180 15336
+ 15337 14989
+ 15338 15015
+ 1810 15339
* 1536 22
+ 15341 15174
+ 15342 14997
+ 15343 15006
+ 1827 15344
= 15340 15345
imp 15346 11
imp 15335 15347
imp 15348 11
imp 15349 2087
imp 15350 11
imp 15351 11
imp 1741 15352
imp 15353 11
imp 15354 11
imp 15326 15355
imp 15356 11
imp 15357 11
imp 15317 15358
imp 15359 11
imp 15360 11
imp 15304 15361
imp 15362 11
imp 15363 11
imp 15291 15364
imp 15365 11
imp 15366 11
all 15367
imp 15368 11
imp 15369 11
all 15370
imp 15371 11
imp 15372 11
all 15373
imp 15374 11
imp 15375 11
all 15376
imp 15377 11
imp 15378 11
all 15379
imp 15380 11
imp 15381 11
all 15382
imp 15383 11
imp 15384 11
all 15385
imp 15386 11
imp 15387 11
all 15388
imp 15389 11
imp 15390 11
all 15391
imp 15392 11
imp 15393 11
all 15394
imp 15395 11
imp 15396 11
all 15397
imp 15398 11
imp 15399 11
all 15400
imp 15401 11
imp 15402 11
all 15403
imp 15404 11
imp 15405 11
all 15406
imp 15407 11
imp 15408 11
all 15409
imp 15410 11
imp 15411 11
all 15412
imp 15413 11
imp 15414 11
all 15415
imp 15416 11
imp 15417 11
all 15418
imp 15419 11
imp 15420 11
all 15421
imp 15422 11
imp 15423 11
all 15424
imp 15425 11
imp 15426 11
all 15427
imp 15428 11
imp 15429 11
all 15430
imp 15431 11
imp 15432 11
all 15433
imp 15434 11
imp 15435 11
all 15436
imp 15437 11
+ 9734 1328
+ 1535 15439
+ 10174 1334
+ 1550 15441
= 15440 15442
+ 8747 1342
+ 1560 15444
+ 9240 1348
+ 1570 15446
= 15445 15447
imp 15448 11
imp 15443 15449
imp 15450 11
+ 9734 14940
+ 1588 15452
+ 10174 14943
+ 1598 15454
= 15453 15455
+ 8747 14948
+ 1604 15457
+ 9240 14952
+ 1610 15459
= 15458 15460
imp 15461 11
imp 15456 15462
imp 15463 11
+ 9734 14959
+ 1625 15465
+ 10174 14962
+ 1635 15467
= 15466 15468
+ 8747 14967
+ 1641 15470
+ 9240 14971
+ 1647 15472
= 15471 15473
imp 15474 11
imp 15469 15475
imp 15476 11
+ 1658 5876
+ 1662 6357
= 15478 15479
+ 1668 4881
+ 1673 5378
= 15481 15482
imp 15483 11
imp 15480 15484
imp 15485 11
* 1551 19
+ 15331 15487
+ 15488 15181
+ 1778 15489
* 1551 16
+ 15491 15327
+ 15492 15175
+ 1793 15493
= 15490 15494
* 1551 24
+ 15341 15496
+ 15497 15164
+ 15498 15181
+ 1810 15499
* 1551 22
+ 15501 15336
+ 15502 15169
+ 15503 15175
+ 1827 15504
= 15500 15505
imp 15506 11
imp 15495 15507
imp 15508 11
imp 15509 2087
imp 15510 11
imp 15511 11
imp 1741 15512
imp 15513 11
imp 15514 11
imp 15486 15515
imp 15516 11
imp 15517 11
imp 15477 15518
imp 15519 11
imp 15520 11
imp 15464 15521
imp 15522 11
imp 15523 11
imp 15451 15524
imp 15525 11
imp 15526 11
all 15527
imp 15528 11
imp 15529 11
all 15530
imp 15531 11
imp 15532 11
all 15533
imp 15534 11
imp 15535 11
all 15536
imp 15537 11
imp 15538 11
all 15539
imp 15540 11
imp 15541 11
all 15542
imp 15543 11
imp 15544 11
all 15545
imp 15546 11
imp 15547 11
all 15548
imp 15549 11
imp 15550 11
all 15551
imp 15552 11
imp 15553 11
all 15554
imp 15555 11
imp 15556 11
all 15557
imp 15558 11
imp 15559 11
all 15560
imp 15561 11
imp 15562 11
all 15563
imp 15564 11
imp 15565 11
all 15566
imp 15567 11
imp 15568 11
all 15569
imp 15570 11
imp 15571 11
all 15572
imp 15573 11
imp 15574 11
all 15575
imp 15576 11
imp 15577 11
all 15578
imp 15579 11
imp 15580 11
all 15581
imp 15582 11
imp 15583 11
all 15584
imp 15585 11
imp 15586 11
all 15587
imp 15588 11
imp 15589 11
all 15590
imp 15591 11
imp 15592 11
all 15593
imp 15594 11
imp 15595 11
all 15596
imp 15597 11
+ 7784 1328
+ 1535 15599
+ 8251 1334
+ 1550 15601
= 15600 15602
+ 6834 1342
+ 1560 15604
+ 7307 1348
+ 1570 15606
= 15605 15607
imp 15608 11
imp 15603 15609
imp 15610 11
+ 7784 14940
+ 1588 15612
+ 8251 14943
+ 1598 15614
= 15613 15615
+ 6834 14948
+ 1604 15617
+ 7307 14952
+ 1610 15619
= 15618 15620
imp 15621 11
imp 15616 15622
imp 15623 11
+ 7784 14959
+ 1625 15625
+ 8251 14962
+ 1635 15627
= 15626 15628
+ 6834 14967
+ 1641 15630
+ 7307 14971
+ 1647 15632
= 15631 15633
imp 15634 11
imp 15629 15635
imp 15636 11
+ 1658 1536
+ 1662 1551
= 15638 15639
+ 1668 1561
+ 1673 1571
= 15641 15642
imp 15643 11
imp 15640 15644
imp 15645 11
* 738 24
+ 14998 15647
+ 15176 15648
+ 1778 15649
* 738 22
+ 15651 14991
+ 15182 15652
+ 1793 15653
= 15650 15654
* 738 16
+ 15656 15017
+ 15170 15657
+ 15658 15648
+ 1810 15659
* 738 19
+ 15007 15661
+ 15165 15662
+ 15663 15652
+ 1827 15664
= 15660 15665
imp 15666 11
imp 15655 15667
imp 15668 11
imp 15669 2087
imp 15670 11
imp 15671 11
imp 1741 15672
imp 15673 11
imp 15674 11
imp 15646 15675
imp 15676 11
imp 15677 11
imp 15637 15678
imp 15679 11
imp 15680 11
imp 15624 15681
imp 15682 11
imp 15683 11
imp 15611 15684
imp 15685 11
imp 15686 11
all 15687
imp 15688 11
imp 15689 11
all 15690
imp 15691 11
imp 15692 11
all 15693
imp 15694 11
imp 15695 11
all 15696
imp 15697 11
imp 15698 11
all 15699
imp 15700 11
imp 15701 11
all 15702
imp 15703 11
imp 15704 11
all 15705
imp 15706 11
imp 15707 11
all 15708
imp 15709 11
imp 15710 11
all 15711
imp 15712 11
imp 15713 11
all 15714
imp 15715 11
imp 15716 11
all 15717
imp 15718 11
imp 15719 11
all 15720
imp 15721 11
imp 15722 11
all 15723
imp 15724 11
imp 15725 11
all 15726
imp 15727 11
imp 15728 11
all 15729
imp 15730 11
imp 15731 11
all 15732
imp 15733 11
imp 15734 11
all 15735
imp 15736 11
imp 15737 11
all 15738
imp 15739 11
imp 15740 11
all 15741
imp 15742 11
imp 15743 11
all 15744
= 4778 2475
imp 15746 11
imp 2465 15747
imp 15748 11
imp 15749 11
imp 2456 15750
imp 15751 11
imp 15752 11
all 15753
imp 15754 11
imp 15755 11
all 15756
imp 15757 11
imp 15758 11
all 15759
imp 15760 11
imp 15761 11
all 15762
imp 15763 11
+ 1691 638
+ 668 664
+ 15765 15766
+ 15767 19
* 116 405
* 405 116
+ 15769 15770
+ 639 649
+ 15771 15772
+ 15773 16
= 15768 15774
* 405 119
+ 15776 655
* 119 405
+ 15778 658
+ 15777 15779
+ 15780 15766
+ 15781 24
* 405 126
+ 647 15783
* 126 405
+ 15785 646
+ 15784 15786
+ 15787 15772
+ 15788 22
= 15782 15789
imp 15790 11
imp 15775 15791
imp 15792 11
+ 795 685
+ 698 688
+ 15794 15795
+ 15796 313
+ 777 677
+ 707 680
+ 15798 15799
+ 15800 8
= 15797 15801
+ 686 703
+ 746 706
+ 15803 15804
+ 15805 15795
+ 15806 318
+ 678 694
+ 762 697
+ 15808 15809
+ 15810 15799
+ 15811 311
= 15807 15812
imp 15813 11
imp 15802 15814
imp 15815 11
imp 15816 11
imp 15793 15817
imp 15818 11
imp 15819 11
all 15820
imp 15821 11
imp 15822 11
all 15823
imp 15824 11
imp 15825 11
all 15826
imp 15827 11
imp 15828 11
all 15829
imp 15830 11
* 16 316
+ 15832 758
+ 780 761
+ 15833 15834
+ 2664 15835
+ 15836 1
* 19 316
+ 15838 742
+ 798 745
+ 15839 15840
+ 2670 15841
+ 15842 18
= 15837 15843
+ 759 794
* 22 316
+ 15846 797
+ 15845 15847
+ 15848 15834
+ 2678 15849
+ 15850 1
+ 743 776
* 24 316
+ 15853 779
+ 15852 15854
+ 15855 15840
+ 2685 15856
+ 15857 1
= 15851 15858
imp 15859 11
imp 15844 15860
imp 15861 11
imp 15862 11
all 15863
imp 15864 11
imp 15865 11
all 15866
imp 15867 11
imp 15868 11
all 15869
imp 15870 11
imp 15871 11
all 15872
imp 15873 11
imp 15874 11
all 15875
imp 15876 11
imp 15877 11
all 15878
imp 15879 11
imp 15880 11
all 15881
imp 15882 11
imp 15883 11
all 15884
imp 15885 11
+ 27 116
+ 36 405
= 15887 15888
+ 41 126
+ 45 119
= 15890 15891
imp 15892 11
imp 15889 15893
imp 15894 11
imp 15895 11
all 15896
imp 15897 11
imp 15898 11
all 15899
imp 15900 11
imp 15901 11
all 15902
imp 15903 11
imp 15904 11
all 15905
imp 15906 11
imp 15907 11
+ 1633 863
+ 864 857
+ 15909 15910
+ 117 15911
+ 604 15912
+ 1623 854
+ 15914 15910
+ 738 15915
+ 608 15916
= 15913 15917
+ 864 877
+ 1633 854
+ 15919 15920
+ 15921 15910
+ 124 15922
+ 615 15923
+ 855 857
+ 15925 15920
+ 15926 15910
+ 120 15927
+ 620 15928
= 15924 15929
imp 15930 11
imp 15918 15931
imp 15932 11
imp 15933 11
all 15934
imp 15935 11
imp 15936 11
all 15937
imp 15938 11
imp 15939 11
all 15940
imp 15941 11
imp 15942 11
all 15943
imp 15944 11
+ 870 17
+ 31 23
+ 15946 15947
+ 127 15948
+ 858 17
+ 31 33
+ 15950 15951
+ 127 15952
+ 858 30
+ 20 23
+ 15954 15955
+ 127 15956
* 15953 15957
+ 15950 15955
+ 37 15959
+ 15946 15951
+ 37 15961
* 15960 15962
+ 15958 15963
+ 15947 15954
+ 15965 15955
+ 46 15966
+ 15951 15954
+ 15968 15955
+ 28 15969
* 15967 15970
+ 15947 15946
+ 15972 15951
+ 28 15973
+ 15955 15946
+ 15975 15951
+ 46 15976
* 15974 15977
+ 15971 15978
+ 15964 15979
* 15949 15980
+ 15954 15947
+ 37 15982
* 15960 15957
* 15953 15962
+ 15984 15985
* 15974 15970
* 15967 15977
+ 15987 15988
+ 15986 15989
* 15983 15990
+ 15981 15991
+ 15951 15950
+ 15993 15947
+ 46 15994
* 15953 15970
* 15960 15977
+ 15996 15997
* 15974 15957
* 15967 15962
+ 15999 16000
+ 15998 16001
+ 16002 15979
* 15995 16003
+ 15955 15950
+ 16005 15947
+ 28 16006
* 15960 15970
* 15953 15977
+ 16008 16009
* 15967 15957
* 15974 15962
+ 16011 16012
+ 16010 16013
+ 16014 15989
* 16007 16015
+ 16004 16016
+ 15992 16017
+ 982 225
+ 2792 16019
+ 16018 16020
* 15983 15980
* 15949 15990
+ 16022 16023
* 16007 16003
* 15995 16015
+ 16025 16026
+ 16024 16027
+ 1002 239
+ 2804 16029
+ 16028 16030
= 16021 16031
* 15949 16003
* 15983 16015
+ 16033 16034
* 16007 15980
* 15995 15990
+ 16036 16037
+ 16035 16038
+ 16039 16017
+ 967 2352
+ 16041 2820
+ 16042 16019
+ 16040 16043
* 15983 16003
* 15949 16015
+ 16045 16046
* 15995 15980
* 16007 15990
+ 16048 16049
+ 16047 16050
+ 16051 16027
+ 2832 248
+ 16053 2835
+ 16054 16029
+ 16052 16055
= 16044 16056
imp 16057 11
imp 16032 16058
imp 16059 11
imp 16060 11
imp 15945 16061
imp 16062 11
imp 16063 11
imp 15908 16064
imp 16065 11
imp 16066 11
imp 15886 16067
imp 16068 11
imp 16069 11
imp 15831 16070
imp 16071 11
imp 16072 11
imp 2636 16073
imp 16074 11
* 1 70
+ 16076 1331
+ 1332 1325
+ 16077 16078
+ 8251 16079
+ 1535 16080
* 18 70
+ 16082 1322
+ 16083 16078
+ 8747 16084
+ 1550 16085
= 16081 16086
+ 1332 1345
+ 16076 1322
+ 16088 16089
+ 16090 16078
+ 7307 16091
+ 1560 16092
+ 1323 1325
+ 16094 16089
+ 16095 16078
+ 7784 16096
+ 1570 16097
= 16093 16098
imp 16099 11
imp 16087 16100
imp 16101 11
+ 16089 16094
+ 8251 16103
+ 1588 16104
+ 16089 16088
+ 8747 16106
+ 1598 16107
= 16105 16108
+ 16078 16077
+ 16110 16094
+ 7307 16111
+ 1604 16112
+ 16078 16083
+ 16114 16088
+ 7784 16115
+ 1610 16116
= 16113 16117
imp 16118 11
imp 16109 16119
imp 16120 11
+ 16083 16088
+ 8251 16122
+ 1625 16123
+ 16077 16094
+ 8747 16125
+ 1635 16126
= 16124 16127
+ 16094 16083
+ 16129 16088
+ 7307 16130
+ 1641 16131
+ 16088 16077
+ 16133 16094
+ 7784 16134
+ 1647 16135
= 16132 16136
imp 16137 11
imp 16128 16138
imp 16139 11
imp 16140 15034
imp 16141 11
imp 16142 11
imp 16121 16143
imp 16144 11
imp 16145 11
imp 16102 16146
imp 16147 11
imp 16148 11
all 16149
imp 16150 11
imp 16151 11
all 16152
imp 16153 11
imp 16154 11
all 16155
imp 16156 11
imp 16157 11
all 16158
imp 16159 11
imp 16160 11
all 16161
imp 16162 11
imp 16163 11
all 16164
imp 16165 11
imp 16166 11
all 16167
imp 16168 11
imp 16169 11
all 16170
imp 16171 11
imp 16172 11
all 16173
imp 16174 11
imp 16175 11
all 16176
imp 16177 11
imp 16178 11
all 16179
imp 16180 11
imp 16181 11
all 16182
imp 16183 11
imp 16184 11
all 16185
imp 16186 11
imp 16187 11
all 16188
imp 16189 11
imp 16190 11
all 16191
imp 16192 11
imp 16193 11
all 16194
imp 16195 11
imp 16196 11
all 16197
imp 16198 11
imp 16199 11
all 16200
imp 16201 11
imp 16202 11
all 16203
imp 16204 11
imp 16205 11
all 16206
imp 16207 11
imp 16075 16208
imp 15764 16209
imp 4702 16210
imp 4594 16211
imp 3113 5280
imp 16213 11
imp 16214 11
imp 3108 16215
imp 16216 11
imp 16217 11
all 16218
imp 16219 11
imp 16220 11
all 16221
imp 16222 11
imp 16223 11
all 16224
imp 16225 11
imp 16226 11
all 16227
imp 16228 11
+ 1692 648
+ 16230 19
+ 1684 640
+ 16232 16
= 16231 16233
* 415 116
+ 16235 15776
* 116 415
+ 16237 15778
+ 16236 16238
+ 16239 648
+ 16240 24
* 415 119
+ 15770 16242
* 119 415
+ 16244 15769
+ 16243 16245
+ 16246 640
+ 16247 22
= 16241 16248
imp 16249 11
imp 16234 16250
imp 16251 11
+ 778 708
+ 16253 8
+ 796 699
+ 16255 6
= 16254 16256
+ 679 763
+ 16258 708
+ 16259 311
+ 687 747
+ 16261 699
+ 16262 313
= 16260 16263
imp 16264 11
imp 16257 16265
imp 16266 11
imp 16267 11
imp 16252 16268
imp 16269 11
imp 16270 11
all 16271
imp 16272 11
imp 16273 11
all 16274
imp 16275 11
imp 16276 11
all 16277
imp 16278 11
imp 16279 11
all 16280
imp 16281 11
* 16 318
+ 16283 15838
+ 16284 799
+ 3286 16285
+ 16286 1
* 19 318
+ 16288 15832
+ 16289 781
+ 3291 16290
+ 16291 18
= 16287 16292
* 22 318
+ 16294 15853
+ 744 16295
+ 16296 799
+ 3298 16297
+ 16298 1
* 24 318
+ 16300 15846
+ 760 16301
+ 16302 781
+ 3304 16303
+ 16304 1
= 16299 16305
imp 16306 11
imp 16293 16307
imp 16308 11
imp 16309 11
all 16310
imp 16311 11
imp 16312 11
all 16313
imp 16314 11
imp 16315 11
all 16316
imp 16317 11
imp 16318 11
all 16319
imp 16320 11
imp 16321 11
all 16322
imp 16323 11
imp 16324 11
all 16325
imp 16326 11
imp 16327 11
all 16328
imp 16329 11
imp 16330 11
all 16331
imp 16332 11
+ 27 405
+ 36 415
= 16334 16335
+ 41 119
+ 45 116
= 16337 16338
imp 16339 11
imp 16336 16340
imp 16341 11
imp 16342 11
all 16343
imp 16344 11
imp 16345 11
all 16346
imp 16347 11
imp 16348 11
all 16349
imp 16350 11
imp 16351 11
all 16352
imp 16353 11
imp 16354 11
+ 1624 872
+ 738 16356
+ 604 16357
+ 1634 872
+ 736 16359
+ 608 16360
= 16358 16361
+ 1622 1633
+ 856 16363
+ 16364 872
+ 120 16365
+ 615 16366
+ 865 16363
+ 16368 872
+ 117 16369
+ 620 16370
= 16367 16371
imp 16372 11
imp 16362 16373
imp 16374 11
imp 16375 11
all 16376
imp 16377 11
imp 16378 11
all 16379
imp 16380 11
imp 16381 11
all 16382
imp 16383 11
imp 16384 11
all 16385
imp 16386 11
+ 878 599
+ 124 16388
+ 859 21
+ 124 16390
+ 871 32
+ 124 16392
* 16391 16393
+ 859 32
+ 127 16395
+ 878 21
+ 127 16397
* 16396 16398
+ 16394 16399
+ 599 871
+ 16401 32
+ 28 16402
+ 21 871
+ 16404 32
+ 37 16405
* 16403 16406
+ 599 878
+ 16408 21
+ 37 16409
+ 32 878
+ 16411 21
+ 28 16412
* 16410 16413
+ 16407 16414
+ 16400 16415
* 16389 16416
+ 871 599
+ 127 16418
* 16396 16393
* 16391 16398
+ 16420 16421
* 16410 16406
* 16403 16413
+ 16423 16424
+ 16422 16425
* 16419 16426
+ 16417 16427
+ 21 859
+ 16429 599
+ 28 16430
* 16391 16406
* 16396 16413
+ 16432 16433
* 16410 16393
* 16403 16398
+ 16435 16436
+ 16434 16437
+ 16438 16415
* 16431 16439
+ 32 859
+ 16441 599
+ 37 16442
* 16396 16406
* 16391 16413
+ 16444 16445
* 16403 16393
* 16410 16398
+ 16447 16448
+ 16446 16449
+ 16450 16425
* 16443 16451
+ 16440 16452
+ 16428 16453
+ 3411 240
+ 16454 16455
* 16419 16416
* 16389 16426
+ 16457 16458
* 16443 16439
* 16431 16451
+ 16460 16461
+ 16459 16462
+ 3422 249
+ 16463 16464
= 16456 16465
* 16389 16439
* 16419 16451
+ 16467 16468
* 16443 16416
* 16431 16426
+ 16470 16471
+ 16469 16472
+ 16473 16453
+ 3014 3438
+ 16475 240
+ 16474 16476
* 16419 16439
* 16389 16451
+ 16478 16479
* 16431 16416
* 16443 16426
+ 16481 16482
+ 16480 16483
+ 16484 16462
+ 3009 3453
+ 16486 249
+ 16485 16487
= 16477 16488
imp 16489 11
imp 16466 16490
imp 16491 11
imp 16492 11
imp 16387 16493
imp 16494 11
imp 16495 11
imp 16355 16496
imp 16497 11
imp 16498 11
imp 16333 16499
imp 16500 11
imp 16501 11
imp 16282 16502
imp 16503 11
imp 16504 11
imp 3259 16505
imp 16506 11
* 1 72
+ 16508 16082
+ 16509 1340
+ 8747 16510
+ 1535 16511
* 18 72
+ 16513 16076
+ 16514 1340
+ 9240 16515
+ 1550 16516
= 16512 16517
+ 16508 16076
+ 1324 16519
+ 16520 1340
+ 7784 16521
+ 1560 16522
+ 1333 16519
+ 16524 1340
+ 8251 16525
+ 1570 16526
= 16523 16527
imp 16528 11
imp 16518 16529
imp 16530 11
+ 16519 1333
+ 8747 16532
+ 1588 16533
+ 16519 1324
+ 9240 16535
+ 1598 16536
= 16534 16537
+ 1340 16509
+ 16539 1333
+ 7784 16540
+ 1604 16541
+ 1340 16514
+ 16543 1324
+ 8251 16544
+ 1610 16545
= 16542 16546
imp 16547 11
imp 16538 16548
imp 16549 11
+ 16514 1324
+ 8747 16551
+ 1625 16552
+ 16509 1333
+ 9240 16554
+ 1635 16555
= 16553 16556
+ 1333 16514
+ 16558 1324
+ 7784 16559
+ 1641 16560
+ 1324 16509
+ 16562 1333
+ 8251 16563
+ 1647 16564
= 16561 16565
imp 16566 11
imp 16557 16567
imp 16568 11
imp 16569 15198
imp 16570 11
imp 16571 11
imp 16550 16572
imp 16573 11
imp 16574 11
imp 16531 16575
imp 16576 11
imp 16577 11
all 16578
imp 16579 11
imp 16580 11
all 16581
imp 16582 11
imp 16583 11
all 16584
imp 16585 11
imp 16586 11
all 16587
imp 16588 11
imp 16589 11
all 16590
imp 16591 11
imp 16592 11
all 16593
imp 16594 11
imp 16595 11
all 16596
imp 16597 11
imp 16598 11
all 16599
imp 16600 11
imp 16601 11
all 16602
imp 16603 11
imp 16604 11
all 16605
imp 16606 11
imp 16607 11
all 16608
imp 16609 11
imp 16610 11
all 16611
imp 16612 11
imp 16613 11
all 16614
imp 16615 11
imp 16616 11
all 16617
imp 16618 11
imp 16619 11
all 16620
imp 16621 11
imp 16622 11
all 16623
imp 16624 11
imp 16625 11
all 16626
imp 16627 11
imp 16628 11
all 16629
imp 16630 11
imp 16631 11
all 16632
imp 16633 11
imp 16634 11
all 16635
imp 16636 11
imp 16507 16637
imp 16229 16638
imp 5200 16639
imp 5092 16640
all 16641
= 5772 3729
imp 16643 5778
imp 16644 11
imp 16645 11
imp 3725 16646
imp 16647 11
imp 16648 11
all 16649
imp 16650 11
imp 16651 11
all 16652
imp 16653 11
imp 16654 11
all 16655
imp 16656 11
imp 16657 11
all 16658
imp 16659 11
+ 1680 1690
+ 16661 15771
+ 16662 19
+ 1709 1705
+ 16664 15765
+ 16665 16
= 16663 16666
+ 1697 16235
+ 1700 16237
+ 16668 16669
+ 16670 15771
+ 16671 24
* 385 116
+ 1683 16673
* 116 385
+ 16675 1682
+ 16674 16676
+ 16677 15765
+ 16678 22
= 16672 16679
imp 16680 11
imp 16667 16681
imp 16682 11
+ 15845 15809
+ 16684 6
+ 15852 15804
+ 16686 3
= 16685 16687
+ 15794 15840
+ 16689 15809
+ 16690 313
+ 15798 15834
+ 16692 15804
+ 16693 8
= 16691 16694
imp 16695 11
imp 16688 16696
imp 16697 11
imp 16698 11
imp 16683 16699
imp 16700 11
imp 16701 11
all 16702
imp 16703 11
imp 16704 11
all 16705
imp 16706 11
imp 16707 11
all 16708
imp 16709 11
imp 16710 11
all 16711
imp 16712 11
* 16 311
+ 16714 16288
+ 16715 15854
+ 3904 16716
+ 16717 1
* 19 311
+ 16719 16283
+ 16720 15847
+ 3909 16721
+ 16722 18
= 16718 16723
* 22 311
+ 16725 16300
+ 15833 16726
+ 16727 15854
+ 3916 16728
+ 16729 1
* 24 311
+ 16731 16294
+ 15839 16732
+ 16733 15847
+ 3922 16734
+ 16735 1
= 16730 16736
imp 16737 11
imp 16724 16738
imp 16739 11
imp 16740 11
all 16741
imp 16742 11
imp 16743 11
all 16744
imp 16745 11
imp 16746 11
all 16747
imp 16748 11
imp 16749 11
all 16750
imp 16751 11
imp 16752 11
all 16753
imp 16754 11
imp 16755 11
all 16756
imp 16757 11
imp 16758 11
all 16759
imp 16760 11
imp 16761 11
all 16762
imp 16763 11
+ 27 415
+ 36 385
= 16765 16766
+ 41 116
+ 45 405
= 16768 16769
imp 16770 11
imp 16767 16771
imp 16772 11
imp 16773 11
all 16774
imp 16775 11
imp 16776 11
all 16777
imp 16778 11
imp 16779 11
all 16780
imp 16781 11
imp 16782 11
all 16783
imp 16784 11
imp 16785 11
+ 1630 1632
+ 16787 15920
+ 736 16788
+ 604 16789
+ 1620 1622
+ 16791 15920
+ 733 16792
+ 608 16793
= 16790 16794
+ 1630 1622
+ 15909 16796
+ 16797 15920
+ 117 16798
+ 615 16799
+ 15914 16796
+ 16801 15920
+ 738 16802
+ 620 16803
= 16800 16804
imp 16805 11
imp 16795 16806
imp 16807 11
imp 16808 11
all 16809
imp 16810 11
imp 16811 11
all 16812
imp 16813 11
imp 16814 11
all 16815
imp 16816 11
imp 16817 11
all 16818
imp 16819 11
+ 15925 15950
+ 120 16821
+ 15910 15954
+ 120 16823
+ 15919 15946
+ 120 16825
* 16824 16826
+ 15910 15946
+ 124 16828
+ 15925 15954
+ 124 16830
* 16829 16831
+ 16827 16832
+ 15950 15919
+ 16834 15946
+ 37 16835
+ 15954 15919
+ 16837 15946
+ 127 16838
* 16836 16839
+ 15950 15925
+ 16841 15954
+ 127 16842
+ 15946 15925
+ 16844 15954
+ 37 16845
* 16843 16846
+ 16840 16847
+ 16833 16848
* 16822 16849
+ 15919 15950
+ 124 16851
* 16829 16826
* 16824 16831
+ 16853 16854
* 16843 16839
* 16836 16846
+ 16856 16857
+ 16855 16858
* 16852 16859
+ 16850 16860
+ 15954 15910
+ 16862 15950
+ 37 16863
* 16824 16839
* 16829 16846
+ 16865 16866
* 16843 16826
* 16836 16831
+ 16868 16869
+ 16867 16870
+ 16871 16848
* 16864 16872
+ 15946 15910
+ 16874 15950
+ 127 16875
* 16829 16839
* 16824 16846
+ 16877 16878
* 16836 16826
* 16843 16831
+ 16880 16881
+ 16879 16882
+ 16883 16858
* 16876 16884
+ 16873 16885
+ 16861 16886
+ 4027 3622
+ 16888 2347
+ 16887 16889
* 16852 16849
* 16822 16859
+ 16891 16892
* 16876 16872
* 16864 16884
+ 16894 16895
+ 16893 16896
+ 4040 3003
+ 16898 2353
+ 16897 16899
= 16890 16900
* 16822 16872
* 16852 16884
+ 16902 16903
* 16876 16849
* 16864 16859
+ 16905 16906
+ 16904 16907
+ 16908 16886
+ 4057 2340
+ 3633 16910
+ 16911 2347
+ 16909 16912
* 16852 16872
* 16822 16884
+ 16914 16915
* 16864 16849
* 16876 16859
+ 16917 16918
+ 16916 16919
+ 16920 16896
+ 4072 230
+ 3628 16922
+ 16923 2353
+ 16921 16924
= 16913 16925
imp 16926 11
imp 16901 16927
imp 16928 11
imp 16929 11
imp 16820 16930
imp 16931 11
imp 16932 11
imp 16786 16933
imp 16934 11
imp 16935 11
imp 16764 16936
imp 16937 11
imp 16938 11
imp 16713 16939
imp 16940 11
imp 16941 11
imp 3877 16942
imp 16943 11
* 1 65
+ 16945 16513
+ 16946 16089
+ 9240 16947
+ 1535 16948
* 18 65
+ 16950 16508
+ 16951 16089
+ 9734 16952
+ 1550 16953
= 16949 16954
+ 16945 16508
+ 16077 16956
+ 16957 16089
+ 8251 16958
+ 1560 16959
+ 16083 16956
+ 16961 16089
+ 8747 16962
+ 1570 16963
= 16960 16964
imp 16965 11
imp 16955 16966
imp 16967 11
+ 16956 16083
+ 9240 16969
+ 1588 16970
+ 16956 16077
+ 9734 16972
+ 1598 16973
= 16971 16974
+ 16089 16946
+ 16976 16083
+ 8251 16977
+ 1604 16978
+ 16089 16951
+ 16980 16077
+ 8747 16981
+ 1610 16982
= 16979 16983
imp 16984 11
imp 16975 16985
imp 16986 11
+ 16951 16077
+ 9240 16988
+ 1625 16989
+ 16946 16083
+ 9734 16991
+ 1635 16992
= 16990 16993
+ 16083 16951
+ 16995 16077
+ 8251 16996
+ 1641 16997
+ 16077 16946
+ 16999 16083
+ 8747 17000
+ 1647 17001
= 16998 17002
imp 17003 11
imp 16994 17004
imp 17005 11
imp 17006 15358
imp 17007 11
imp 17008 11
imp 16987 17009
imp 17010 11
imp 17011 11
imp 16968 17012
imp 17013 11
imp 17014 11
all 17015
imp 17016 11
imp 17017 11
all 17018
imp 17019 11
imp 17020 11
all 17021
imp 17022 11
imp 17023 11
all 17024
imp 17025 11
imp 17026 11
all 17027
imp 17028 11
imp 17029 11
all 17030
imp 17031 11
imp 17032 11
all 17033
imp 17034 11
imp 17035 11
all 17036
imp 17037 11
imp 17038 11
all 17039
imp 17040 11
imp 17041 11
all 17042
imp 17043 11
imp 17044 11
all 17045
imp 17046 11
imp 17047 11
all 17048
imp 17049 11
imp 17050 11
all 17051
imp 17052 11
imp 17053 11
all 17054
imp 17055 11
imp 17056 11
all 17057
imp 17058 11
imp 17059 11
all 17060
imp 17061 11
imp 17062 11
all 17063
imp 17064 11
imp 17065 11
all 17066
imp 17067 11
imp 17068 11
all 17069
imp 17070 11
imp 17071 11
all 17072
imp 17073 11
imp 16944 17074
imp 16660 17075
imp 5696 17076
imp 5588 17077
all 17078
all 17079
+ 748 3
+ 764 0
= 17081 17082
+ 783 8
+ 801 6
= 17084 17085
imp 17086 11
imp 17083 17087
imp 17088 11
imp 17089 11
imp 1717 17090
imp 17091 11
imp 17092 11
all 17093
imp 17094 11
imp 17095 11
all 17096
imp 17097 11
imp 17098 11
all 17099
imp 17100 11
imp 17101 11
all 17102
imp 17103 11
* 16 313
+ 17105 16719
+ 17106 16301
+ 4385 17107
+ 17108 1
* 19 313
+ 17110 16714
+ 17111 16295
+ 4390 17112
+ 17113 18
= 17109 17114
* 22 313
+ 17116 16731
+ 16284 17117
+ 17118 16301
+ 4397 17119
+ 17120 1
* 24 313
+ 17122 16725
+ 16289 17123
+ 17124 16295
+ 4403 17125
+ 17126 1
= 17121 17127
imp 17128 11
imp 17115 17129
imp 17130 11
imp 17131 11
all 17132
imp 17133 11
imp 17134 11
all 17135
imp 17136 11
imp 17137 11
all 17138
imp 17139 11
imp 17140 11
all 17141
imp 17142 11
imp 17143 11
all 17144
imp 17145 11
imp 17146 11
all 17147
imp 17148 11
imp 17149 11
all 17150
imp 17151 11
imp 17152 11
all 17153
imp 17154 11
+ 27 385
+ 36 394
= 17156 17157
+ 41 405
+ 45 415
= 17159 17160
imp 17161 11
imp 17158 17162
imp 17163 11
imp 17164 11
all 17165
imp 17166 11
imp 17167 11
all 17168
imp 17169 11
imp 17170 11
all 17171
imp 17172 11
imp 17173 11
all 17174
imp 17175 11
imp 17176 11
+ 1621 16363
+ 733 17178
+ 604 17179
+ 1631 16363
+ 731 17181
+ 608 17182
= 17180 17183
+ 1619 1630
+ 1624 17185
+ 17186 16363
+ 738 17187
+ 615 17188
+ 1634 17185
+ 17190 16363
+ 736 17191
+ 620 17192
= 17189 17193
imp 17194 11
imp 17184 17195
imp 17196 11
imp 17197 11
all 17198
imp 17199 11
imp 17200 11
all 17201
imp 17202 11
imp 17203 11
all 17204
imp 17205 11
imp 17206 11
all 17207
imp 17208 11
+ 872 871
+ 117 17210
+ 856 878
+ 117 17212
* 17211 17213
+ 872 878
+ 120 17215
+ 865 871
+ 120 17217
* 17216 17218
+ 17214 17219
+ 859 856
+ 17221 878
+ 127 17222
+ 871 856
+ 17224 878
+ 124 17225
* 17223 17226
+ 859 865
+ 17228 871
+ 124 17229
+ 878 865
+ 17231 871
+ 127 17232
* 17230 17233
+ 17227 17234
+ 17220 17235
* 867 17236
* 17216 17213
* 17211 17218
+ 17238 17239
* 17230 17226
* 17223 17233
+ 17241 17242
+ 17240 17243
* 861 17244
+ 17237 17245
* 17211 17226
* 17216 17233
+ 17247 17248
* 17230 17213
* 17223 17218
+ 17250 17251
+ 17249 17252
+ 17253 17235
* 875 17254
* 17216 17226
* 17211 17233
+ 17256 17257
* 17223 17213
* 17230 17218
+ 17259 17260
+ 17258 17261
+ 17262 17243
* 881 17263
+ 17255 17264
+ 17246 17265
+ 17266 4196
* 861 17236
* 867 17244
+ 17268 17269
* 881 17254
* 875 17263
+ 17271 17272
+ 17270 17273
+ 17274 4192
= 17267 17275
* 867 17254
* 861 17263
+ 17277 17278
* 881 17236
* 875 17244
+ 17280 17281
+ 17279 17282
+ 17283 17265
+ 17284 4207
* 861 17254
* 867 17263
+ 17286 17287
* 875 17236
* 881 17244
+ 17289 17290
+ 17288 17291
+ 17292 17273
+ 17293 4202
= 17285 17294
imp 17295 11
imp 17276 17296
imp 17297 11
imp 17298 11
imp 17209 17299
imp 17300 11
imp 17301 11
imp 17177 17302
imp 17303 11
imp 17304 11
imp 17155 17305
imp 17306 11
imp 17307 11
imp 17104 17308
imp 17309 11
imp 17310 11
imp 4358 17311
imp 17312 11
* 1 67
+ 17314 16950
+ 17315 16519
+ 9734 17316
+ 1535 17317
* 18 67
+ 17319 16945
+ 17320 16519
+ 10174 17321
+ 1550 17322
= 17318 17323
+ 17314 16945
+ 16509 17325
+ 17326 16519
+ 8747 17327
+ 1560 17328
+ 16514 17325
+ 17330 16519
+ 9240 17331
+ 1570 17332
= 17329 17333
imp 17334 11
imp 17324 17335
imp 17336 11
+ 17325 16514
+ 9734 17338
+ 1588 17339
+ 17325 16509
+ 10174 17341
+ 1598 17342
= 17340 17343
+ 16519 17315
+ 17345 16514
+ 8747 17346
+ 1604 17347
+ 16519 17320
+ 17349 16509
+ 9240 17350
+ 1610 17351
= 17348 17352
imp 17353 11
imp 17344 17354
imp 17355 11
+ 17320 16509
+ 9734 17357
+ 1625 17358
+ 17315 16514
+ 10174 17360
+ 1635 17361
= 17359 17362
+ 16514 17320
+ 17364 16509
+ 8747 17365
+ 1641 17366
+ 16509 17315
+ 17368 16514
+ 9240 17369
+ 1647 17370
= 17367 17371
imp 17372 11
imp 17363 17373
imp 17374 11
imp 17375 15518
imp 17376 11
imp 17377 11
imp 17356 17378
imp 17379 11
imp 17380 11
imp 17337 17381
imp 17382 11
imp 17383 11
all 17384
imp 17385 11
imp 17386 11
all 17387
imp 17388 11
imp 17389 11
all 17390
imp 17391 11
imp 17392 11
all 17393
imp 17394 11
imp 17395 11
all 17396
imp 17397 11
imp 17398 11
all 17399
imp 17400 11
imp 17401 11
all 17402
imp 17403 11
imp 17404 11
all 17405
imp 17406 11
imp 17407 11
all 17408
imp 17409 11
imp 17410 11
all 17411
imp 17412 11
imp 17413 11
all 17414
imp 17415 11
imp 17416 11
all 17417
imp 17418 11
imp 17419 11
all 17420
imp 17421 11
imp 17422 11
all 17423
imp 17424 11
imp 17425 11
all 17426
imp 17427 11
imp 17428 11
all 17429
imp 17430 11
imp 17431 11
all 17432
imp 17433 11
imp 17434 11
all 17435
imp 17436 11
imp 17437 11
all 17438
imp 17439 11
imp 17440 11
all 17441
imp 17442 11
imp 17313 17443
imp 6295 17444
imp 6195 17445
imp 6087 17446
all 17447
all 17448
all 17449
* 316 316
+ 17451 1679
+ 17452 16664
+ 17453 19
* 394 316
+ 17455 1771
+ 17456 16661
+ 17457 16
= 17454 17458
+ 1763 1696
* 385 316
+ 17461 1699
+ 17460 17462
+ 17463 16664
+ 17464 24
+ 1688 1745
* 415 316
+ 17467 1687
+ 17466 17468
+ 17469 16661
+ 17470 22
= 17465 17471
imp 17472 11
imp 17459 17473
imp 17474 11
+ 15835 0
+ 15841 96
= 17476 17477
+ 15849 405
+ 15856 3
= 17479 17480
imp 17481 11
imp 17478 17482
imp 17483 11
imp 17484 11
imp 17475 17485
imp 17486 11
imp 17487 11
all 17488
imp 17489 11
imp 17490 11
all 17491
imp 17492 11
imp 17493 11
all 17494
imp 17495 11
imp 17496 11
all 17497
imp 17498 11
+ 1182 17110
+ 17500 16732
+ 4884 17501
+ 17502 1
+ 1173 17105
+ 17504 16726
+ 4889 17505
+ 17506 18
= 17503 17507
+ 1159 17122
+ 16715 17509
+ 17510 16732
+ 4896 17511
+ 17512 1
+ 1167 17116
+ 16720 17514
+ 17515 16726
+ 4902 17516
+ 17517 1
= 17513 17518
imp 17519 11
imp 17508 17520
imp 17521 11
imp 17522 11
all 17523
imp 17524 11
imp 17525 11
all 17526
imp 17527 11
imp 17528 11
all 17529
imp 17530 11
imp 17531 11
all 17532
imp 17533 11
imp 17534 11
all 17535
imp 17536 11
imp 17537 11
all 17538
imp 17539 11
imp 17540 11
all 17541
imp 17542 11
imp 17543 11
all 17544
imp 17545 11
+ 27 394
+ 36 316
= 17547 17548
+ 41 415
+ 45 385
= 17550 17551
imp 17552 11
imp 17549 17553
imp 17554 11
imp 17555 11
all 17556
imp 17557 11
imp 17558 11
all 17559
imp 17560 11
imp 17561 11
all 17562
imp 17563 11
imp 17564 11
all 17565
imp 17566 11
imp 17567 11
+ 1596 1629
+ 17569 16796
+ 731 17570
+ 604 17571
+ 1586 1619
+ 17573 16796
+ 1561 17574
+ 608 17575
= 17572 17576
+ 1596 1619
+ 16787 17578
+ 17579 16796
+ 736 17580
+ 615 17581
+ 16791 17578
+ 17583 16796
+ 733 17584
+ 620 17585
= 17582 17586
imp 17587 11
imp 17577 17588
imp 17589 11
imp 17590 11
all 17591
imp 17592 11
imp 17593 11
all 17594
imp 17595 11
imp 17596 11
all 17597
imp 17598 11
imp 17599 11
all 17600
imp 17601 11
+ 15920 15919
+ 738 17603
+ 15909 15925
+ 738 17605
* 17604 17606
+ 15920 15925
+ 117 17608
+ 15914 15919
+ 117 17610
* 17609 17611
+ 17607 17612
+ 15910 15909
+ 17614 15925
+ 124 17615
+ 15919 15909
+ 17617 15925
+ 120 17618
* 17616 17619
+ 15910 15914
+ 17621 15919
+ 120 17622
+ 15925 15914
+ 17624 15919
+ 124 17625
* 17623 17626
+ 17620 17627
+ 17613 17628
* 15916 17629
* 17609 17606
* 17604 17611
+ 17631 17632
* 17623 17619
* 17616 17626
+ 17634 17635
+ 17633 17636
* 15912 17637
+ 17630 17638
* 17604 17619
* 17609 17626
+ 17640 17641
* 17623 17606
* 17616 17611
+ 17643 17644
+ 17642 17645
+ 17646 17628
* 15923 17647
* 17609 17619
* 17604 17626
+ 17649 17650
* 17616 17606
* 17623 17611
+ 17652 17653
+ 17651 17654
+ 17655 17636
* 15928 17656
+ 17648 17657
+ 17639 17658
+ 17659 4674
* 15912 17629
* 15916 17637
+ 17661 17662
* 15928 17647
* 15923 17656
+ 17664 17665
+ 17663 17666
+ 17667 4670
= 17660 17668
* 15916 17647
* 15912 17656
+ 17670 17671
* 15928 17629
* 15923 17637
+ 17673 17674
+ 17672 17675
+ 17676 17658
+ 17677 4685
* 15912 17647
* 15916 17656
+ 17679 17680
* 15923 17629
* 15928 17637
+ 17682 17683
+ 17681 17684
+ 17685 17666
+ 17686 4680
= 17678 17687
imp 17688 11
imp 17669 17689
imp 17690 11
imp 17691 11
imp 17602 17692
imp 17693 11
imp 17694 11
imp 17568 17695
imp 17696 11
imp 17697 11
imp 17546 17698
imp 17699 11
imp 17700 11
imp 17499 17701
imp 17702 11
imp 17703 11
imp 4857 17704
imp 17705 11
* 1 42
+ 17707 17319
+ 17708 16956
+ 10174 17709
+ 1535 17710
* 18 42
+ 17712 17314
+ 17713 16956
+ 10654 17714
+ 1550 17715
= 17711 17716
+ 17707 17314
+ 16946 17718
+ 17719 16956
+ 9240 17720
+ 1560 17721
+ 16951 17718
+ 17723 16956
+ 9734 17724
+ 1570 17725
= 17722 17726
imp 17727 11
imp 17717 17728
imp 17729 11
+ 17718 16951
+ 10174 17731
+ 1588 17732
+ 17718 16946
+ 10654 17734
+ 1598 17735
= 17733 17736
+ 16956 17708
+ 17738 16951
+ 9240 17739
+ 1604 17740
+ 16956 17713
+ 17742 16946
+ 9734 17743
+ 1610 17744
= 17741 17745
imp 17746 11
imp 17737 17747
imp 17748 11
+ 17713 16946
+ 10174 17750
+ 1625 17751
+ 17708 16951
+ 10654 17753
+ 1635 17754
= 17752 17755
+ 16951 17713
+ 17757 16946
+ 9240 17758
+ 1641 17759
+ 16946 17708
+ 17761 16951
+ 9734 17762
+ 1647 17763
= 17760 17764
imp 17765 11
imp 17756 17766
imp 17767 11
+ 1658 6357
+ 1662 6834
= 17769 17770
+ 1668 5378
+ 1673 5876
= 17772 17773
imp 17774 11
imp 17771 17775
imp 17776 11
* 4881 19
+ 15491 17778
+ 17779 15342
+ 1778 17780
* 4881 16
+ 17782 15487
+ 17783 15337
+ 1793 17784
= 17781 17785
* 4881 24
+ 15501 17787
+ 17788 15328
+ 17789 15342
+ 1810 17790
* 4881 22
+ 17792 15496
+ 17793 15332
+ 17794 15337
+ 1827 17795
= 17791 17796
imp 17797 11
imp 17786 17798
imp 17799 11
imp 17800 2087
imp 17801 11
imp 17802 11
imp 1741 17803
imp 17804 11
imp 17805 11
imp 17777 17806
imp 17807 11
imp 17808 11
imp 17768 17809
imp 17810 11
imp 17811 11
imp 17749 17812
imp 17813 11
imp 17814 11
imp 17730 17815
imp 17816 11
imp 17817 11
all 17818
imp 17819 11
imp 17820 11
all 17821
imp 17822 11
imp 17823 11
all 17824
imp 17825 11
imp 17826 11
all 17827
imp 17828 11
imp 17829 11
all 17830
imp 17831 11
imp 17832 11
all 17833
imp 17834 11
imp 17835 11
all 17836
imp 17837 11
imp 17838 11
all 17839
imp 17840 11
imp 17841 11
all 17842
imp 17843 11
imp 17844 11
all 17845
imp 17846 11
imp 17847 11
all 17848
imp 17849 11
imp 17850 11
all 17851
imp 17852 11
imp 17853 11
all 17854
imp 17855 11
imp 17856 11
all 17857
imp 17858 11
imp 17859 11
all 17860
imp 17861 11
imp 17862 11
all 17863
imp 17864 11
imp 17865 11
all 17866
imp 17867 11
imp 17868 11
all 17869
imp 17870 11
imp 17871 11
all 17872
imp 17873 11
imp 17874 11
all 17875
imp 17876 11
imp 17706 17877
imp 6773 17878
imp 6673 17879
imp 6569 17880
all 17881
all 17882
all 17883
all 17884
* 318 318
+ 17886 17451
+ 17887 1689
+ 17888 19
* 316 318
* 318 316
+ 17890 17891
+ 17892 1681
+ 17893 16
= 17889 17894
* 394 318
+ 17896 17461
+ 1764 17897
+ 17898 1689
+ 17899 24
* 385 318
+ 17901 17455
+ 1773 17902
+ 17903 1681
+ 17904 22
= 17900 17905
imp 17906 11
imp 17895 17907
imp 17908 11
+ 16285 96
+ 16290 98
= 17910 17911
+ 16297 405
+ 16303 415
= 17913 17914
imp 17915 11
imp 17912 17916
imp 17917 11
imp 17918 11
imp 17909 17919
imp 17920 11
imp 17921 11
all 17922
imp 17923 11
imp 17924 11
all 17925
imp 17926 11
imp 17927 11
all 17928
imp 17929 11
imp 17930 11
all 17931
imp 17932 11
+ 1174 17123
+ 5381 17934
+ 17935 1
+ 1183 17117
+ 5386 17937
+ 17938 18
= 17936 17939
+ 17106 1168
+ 17941 17123
+ 5393 17942
+ 17943 1
+ 17111 1160
+ 17945 17117
+ 5399 17946
+ 17947 1
= 17944 17948
imp 17949 11
imp 17940 17950
imp 17951 11
imp 17952 11
all 17953
imp 17954 11
imp 17955 11
all 17956
imp 17957 11
imp 17958 11
all 17959
imp 17960 11
imp 17961 11
all 17962
imp 17963 11
imp 17964 11
all 17965
imp 17966 11
imp 17967 11
all 17968
imp 17969 11
imp 17970 11
all 17971
imp 17972 11
imp 17973 11
all 17974
imp 17975 11
+ 27 316
+ 36 318
= 17977 17978
+ 41 385
+ 45 394
= 17980 17981
imp 17982 11
imp 17979 17983
imp 17984 11
imp 17985 11
all 17986
imp 17987 11
imp 17988 11
all 17989
imp 17990 11
imp 17991 11
all 17992
imp 17993 11
imp 17994 11
all 17995
imp 17996 11
imp 17997 11
+ 1587 17185
+ 1561 17999
+ 604 18000
+ 1597 17185
+ 1571 18002
+ 608 18003
= 18001 18004
+ 1585 1596
+ 1621 18006
+ 18007 17185
+ 733 18008
+ 615 18009
+ 1631 18006
+ 18011 17185
+ 731 18012
+ 620 18013
= 18010 18014
imp 18015 11
imp 18005 18016
imp 18017 11
imp 18018 11
all 18019
imp 18020 11
imp 18021 11
all 18022
imp 18023 11
imp 18024 11
all 18025
imp 18026 11
imp 18027 11
all 18028
imp 18029 11
+ 16363 856
+ 736 18031
+ 1624 865
+ 736 18033
* 18032 18034
+ 16363 865
+ 738 18036
+ 1634 856
+ 738 18038
* 18037 18039
+ 18035 18040
+ 872 1624
+ 18042 865
+ 120 18043
+ 856 1624
+ 18045 865
+ 117 18046
* 18044 18047
+ 872 1634
+ 18049 856
+ 117 18050
+ 865 1634
+ 18052 856
+ 120 18053
* 18051 18054
+ 18048 18055
+ 18041 18056
* 16360 18057
* 18037 18034
* 18032 18039
+ 18059 18060
* 18051 18047
* 18044 18054
+ 18062 18063
+ 18061 18064
* 16357 18065
+ 18058 18066
* 18032 18047
* 18037 18054
+ 18068 18069
* 18051 18034
* 18044 18039
+ 18071 18072
+ 18070 18073
+ 18074 18056
* 16366 18075
* 18037 18047
* 18032 18054
+ 18077 18078
* 18044 18034
* 18051 18039
+ 18080 18081
+ 18079 18082
+ 18083 18064
* 16370 18084
+ 18076 18085
+ 18067 18086
+ 18087 5172
* 16357 18057
* 16360 18065
+ 18089 18090
* 16370 18075
* 16366 18084
+ 18092 18093
+ 18091 18094
+ 18095 5168
= 18088 18096
* 16360 18075
* 16357 18084
+ 18098 18099
* 16370 18057
* 16366 18065
+ 18101 18102
+ 18100 18103
+ 18104 18086
+ 18105 5183
* 16357 18075
* 16360 18084
+ 18107 18108
* 16366 18057
* 16370 18065
+ 18110 18111
+ 18109 18112
+ 18113 18094
+ 18114 5178
= 18106 18115
imp 18116 11
imp 18097 18117
imp 18118 11
imp 18119 11
imp 18030 18120
imp 18121 11
imp 18122 11
imp 17998 18123
imp 18124 11
imp 18125 11
imp 17976 18126
imp 18127 11
imp 18128 11
imp 17933 18129
imp 18130 11
imp 18131 11
imp 5357 18132
imp 18133 11
* 1 46
+ 18135 17712
+ 18136 17325
+ 10654 18137
+ 1535 18138
* 18 46
+ 18140 17707
+ 18141 17325
+ 11122 18142
+ 1550 18143
= 18139 18144
+ 18135 17707
+ 17315 18146
+ 18147 17325
+ 9734 18148
+ 1560 18149
+ 17320 18146
+ 18151 17325
+ 10174 18152
+ 1570 18153
= 18150 18154
imp 18155 11
imp 18145 18156
imp 18157 11
+ 18146 17320
+ 10654 18159
+ 1588 18160
+ 18146 17315
+ 11122 18162
+ 1598 18163
= 18161 18164
+ 17325 18136
+ 18166 17320
+ 9734 18167
+ 1604 18168
+ 17325 18141
+ 18170 17315
+ 10174 18171
+ 1610 18172
= 18169 18173
imp 18174 11
imp 18165 18175
imp 18176 11
+ 18141 17315
+ 10654 18178
+ 1625 18179
+ 18136 17320
+ 11122 18181
+ 1635 18182
= 18180 18183
+ 17320 18141
+ 18185 17315
+ 9734 18186
+ 1641 18187
+ 17315 18136
+ 18189 17320
+ 10174 18190
+ 1647 18191
= 18188 18192
imp 18193 11
imp 18184 18194
imp 18195 11
+ 1658 6834
+ 1662 7307
= 18197 18198
+ 1668 5876
+ 1673 6357
= 18200 18201
imp 18202 11
imp 18199 18203
imp 18204 11
* 5378 19
+ 17782 18206
+ 18207 15502
+ 1778 18208
* 5378 16
+ 18210 17778
+ 18211 15497
+ 1793 18212
= 18209 18213
* 5378 24
+ 17792 18215
+ 18216 15488
+ 18217 15502
+ 1810 18218
* 5378 22
+ 18220 17787
+ 18221 15492
+ 18222 15497
+ 1827 18223
= 18219 18224
imp 18225 11
imp 18214 18226
imp 18227 11
imp 18228 2087
imp 18229 11
imp 18230 11
imp 1741 18231
imp 18232 11
imp 18233 11
imp 18205 18234
imp 18235 11
imp 18236 11
imp 18196 18237
imp 18238 11
imp 18239 11
imp 18177 18240
imp 18241 11
imp 18242 11
imp 18158 18243
imp 18244 11
imp 18245 11
all 18246
imp 18247 11
imp 18248 11
all 18249
imp 18250 11
imp 18251 11
all 18252
imp 18253 11
imp 18254 11
all 18255
imp 18256 11
imp 18257 11
all 18258
imp 18259 11
imp 18260 11
all 18261
imp 18262 11
imp 18263 11
all 18264
imp 18265 11
imp 18266 11
all 18267
imp 18268 11
imp 18269 11
all 18270
imp 18271 11
imp 18272 11
all 18273
imp 18274 11
imp 18275 11
all 18276
imp 18277 11
imp 18278 11
all 18279
imp 18280 11
imp 18281 11
all 18282
imp 18283 11
imp 18284 11
all 18285
imp 18286 11
imp 18287 11
all 18288
imp 18289 11
imp 18290 11
all 18291
imp 18292 11
imp 18293 11
all 18294
imp 18295 11
imp 18296 11
all 18297
imp 18298 11
imp 18299 11
all 18300
imp 18301 11
imp 18302 11
all 18303
imp 18304 11
imp 18134 18305
imp 7247 18306
imp 7147 18307
imp 7047 18308
all 18309
all 18310
all 18311
all 18312
all 18313
* 311 311
+ 18315 17886
+ 18316 17456
+ 18317 19
* 318 311
* 311 318
+ 18319 18320
+ 18321 17452
+ 18322 16
= 18318 18323
* 311 316
+ 18325 1762
* 316 311
+ 18327 17896
+ 18326 18328
+ 18329 17456
+ 18330 24
+ 17891 1750
* 394 311
+ 18333 17890
+ 18332 18334
+ 18335 17452
+ 18336 22
= 18331 18337
imp 18338 11
imp 18324 18339
imp 18340 11
+ 16716 385
+ 16721 91
= 18342 18343
+ 16728 405
+ 16734 415
= 18345 18346
imp 18347 11
imp 18344 18348
imp 18349 11
imp 18350 11
imp 18341 18351
imp 18352 11
imp 18353 11
all 18354
imp 18355 11
imp 18356 11
all 18357
imp 18358 11
imp 18359 11
all 18360
imp 18361 11
imp 18362 11
all 18363
imp 18364 11
+ 1164 1181
+ 18366 17514
+ 5879 18367
+ 18368 1
+ 1156 1172
+ 18370 17509
+ 5884 18371
+ 18372 18
= 18369 18373
+ 1185 1158
+ 17500 18375
+ 18376 17514
+ 5891 18377
+ 18378 1
+ 1176 1166
+ 17504 18380
+ 18381 17509
+ 5897 18382
+ 18383 1
= 18379 18384
imp 18385 11
imp 18374 18386
imp 18387 11
imp 18388 11
all 18389
imp 18390 11
imp 18391 11
all 18392
imp 18393 11
imp 18394 11
all 18395
imp 18396 11
imp 18397 11
all 18398
imp 18399 11
imp 18400 11
all 18401
imp 18402 11
imp 18403 11
all 18404
imp 18405 11
imp 18406 11
all 18407
imp 18408 11
imp 18409 11
all 18410
imp 18411 11
+ 27 318
+ 36 311
= 18413 18414
+ 41 394
+ 45 316
= 18416 18417
imp 18418 11
imp 18415 18419
imp 18420 11
imp 18421 11
all 18422
imp 18423 11
imp 18424 11
all 18425
imp 18426 11
imp 18427 11
all 18428
imp 18429 11
imp 18430 11
all 18431
imp 18432 11
imp 18433 11
+ 1593 1595
+ 18435 17578
+ 1571 18436
+ 604 18437
+ 1583 1585
+ 18439 17578
+ 1536 18440
+ 608 18441
= 18438 18442
+ 1593 1585
+ 17569 18444
+ 18445 17578
+ 731 18446
+ 615 18447
+ 17573 18444
+ 18449 17578
+ 1561 18450
+ 620 18451
= 18448 18452
imp 18453 11
imp 18443 18454
imp 18455 11
imp 18456 11
all 18457
imp 18458 11
imp 18459 11
all 18460
imp 18461 11
imp 18462 11
all 18463
imp 18464 11
imp 18465 11
all 18466
imp 18467 11
+ 16796 15909
+ 733 18469
+ 16787 15914
+ 733 18471
* 18470 18472
+ 16796 15914
+ 736 18474
+ 16791 15909
+ 736 18476
* 18475 18477
+ 18473 18478
+ 15920 16787
+ 18480 15914
+ 117 18481
+ 15909 16787
+ 18483 15914
+ 738 18484
* 18482 18485
+ 15920 16791
+ 18487 15909
+ 738 18488
+ 15914 16791
+ 18490 15909
+ 117 18491
* 18489 18492
+ 18486 18493
+ 18479 18494
* 16793 18495
* 18475 18472
* 18470 18477
+ 18497 18498
* 18489 18485
* 18482 18492
+ 18500 18501
+ 18499 18502
* 16789 18503
+ 18496 18504
* 18470 18485
* 18475 18492
+ 18506 18507
* 18489 18472
* 18482 18477
+ 18509 18510
+ 18508 18511
+ 18512 18494
* 16799 18513
* 18475 18485
* 18470 18492
+ 18515 18516
* 18482 18472
* 18489 18477
+ 18518 18519
+ 18517 18520
+ 18521 18502
* 16803 18522
+ 18514 18523
+ 18505 18524
+ 18525 5668
* 16789 18495
* 16793 18503
+ 18527 18528
* 16803 18513
* 16799 18522
+ 18530 18531
+ 18529 18532
+ 18533 5664
= 18526 18534
* 16793 18513
* 16789 18522
+ 18536 18537
* 16803 18495
* 16799 18503
+ 18539 18540
+ 18538 18541
+ 18542 18524
+ 18543 5679
* 16789 18513
* 16793 18522
+ 18545 18546
* 16799 18495
* 16803 18503
+ 18548 18549
+ 18547 18550
+ 18551 18532
+ 18552 5674
= 18544 18553
imp 18554 11
imp 18535 18555
imp 18556 11
imp 18557 11
imp 18468 18558
imp 18559 11
imp 18560 11
imp 18434 18561
imp 18562 11
imp 18563 11
imp 18412 18564
imp 18565 11
imp 18566 11
imp 18365 18567
imp 18568 11
imp 18569 11
imp 5856 18570
imp 18571 11
* 1 28
+ 18573 18140
+ 18574 17718
+ 11122 18575
+ 1535 18576
* 18 28
+ 18578 18135
+ 18579 17718
+ 11597 18580
+ 1550 18581
= 18577 18582
+ 18573 18135
+ 17708 18584
+ 18585 17718
+ 10174 18586
+ 1560 18587
+ 17713 18584
+ 18589 17718
+ 10654 18590
+ 1570 18591
= 18588 18592
imp 18593 11
imp 18583 18594
imp 18595 11
+ 18584 17713
+ 11122 18597
+ 1588 18598
+ 18584 17708
+ 11597 18600
+ 1598 18601
= 18599 18602
+ 17718 18574
+ 18604 17713
+ 10174 18605
+ 1604 18606
+ 17718 18579
+ 18608 17708
+ 10654 18609
+ 1610 18610
= 18607 18611
imp 18612 11
imp 18603 18613
imp 18614 11
+ 18579 17708
+ 11122 18616
+ 1625 18617
+ 18574 17713
+ 11597 18619
+ 1635 18620
= 18618 18621
+ 17713 18579
+ 18623 17708
+ 10174 18624
+ 1641 18625
+ 17708 18574
+ 18627 17713
+ 10654 18628
+ 1647 18629
= 18626 18630
imp 18631 11
imp 18622 18632
imp 18633 11
+ 1658 7307
+ 1662 7784
= 18635 18636
+ 1668 6357
+ 1673 6834
= 18638 18639
imp 18640 11
imp 18637 18641
imp 18642 11
* 5876 19
+ 18210 18644
+ 18645 17793
+ 1778 18646
* 5876 16
+ 18648 18206
+ 18649 17788
+ 1793 18650
= 18647 18651
* 5876 24
+ 18220 18653
+ 18654 17779
+ 18655 17793
+ 1810 18656
* 5876 22
+ 18658 18215
+ 18659 17783
+ 18660 17788
+ 1827 18661
= 18657 18662
imp 18663 11
imp 18652 18664
imp 18665 11
imp 18666 2087
imp 18667 11
imp 18668 11
imp 1741 18669
imp 18670 11
imp 18671 11
imp 18643 18672
imp 18673 11
imp 18674 11
imp 18634 18675
imp 18676 11
imp 18677 11
imp 18615 18678
imp 18679 11
imp 18680 11
imp 18596 18681
imp 18682 11
imp 18683 11
all 18684
imp 18685 11
imp 18686 11
all 18687
imp 18688 11
imp 18689 11
all 18690
imp 18691 11
imp 18692 11
all 18693
imp 18694 11
imp 18695 11
all 18696
imp 18697 11
imp 18698 11
all 18699
imp 18700 11
imp 18701 11
all 18702
imp 18703 11
imp 18704 11
all 18705
imp 18706 11
imp 18707 11
all 18708
imp 18709 11
imp 18710 11
all 18711
imp 18712 11
imp 18713 11
all 18714
imp 18715 11
imp 18716 11
all 18717
imp 18718 11
imp 18719 11
all 18720
imp 18721 11
imp 18722 11
all 18723
imp 18724 11
imp 18725 11
all 18726
imp 18727 11
imp 18728 11
all 18729
imp 18730 11
imp 18731 11
all 18732
imp 18733 11
imp 18734 11
all 18735
imp 18736 11
imp 18737 11
all 18738
imp 18739 11
imp 18740 11
all 18741
imp 18742 11
imp 18572 18743
imp 7725 18744
imp 7625 18745
imp 7521 18746
all 18747
all 18748
all 18749
all 18750
all 18751
all 18752
* 313 313
+ 18754 18315
+ 18755 17892
+ 18756 19
* 311 313
* 313 311
+ 18758 18759
+ 18760 17887
+ 18761 16
= 18757 18762
* 313 318
+ 18764 18325
* 318 313
+ 18766 18327
+ 18765 18767
+ 18768 17892
+ 18769 24
* 313 316
+ 18320 18771
* 316 313
+ 18773 18319
+ 18772 18774
+ 18775 17887
+ 18776 22
= 18770 18777
imp 18778 11
imp 18763 18779
imp 18780 11
+ 17107 385
+ 17112 394
= 18782 18783
+ 17119 405
+ 17125 415
= 18785 18786
imp 18787 11
imp 18784 18788
imp 18789 11
imp 18790 11
imp 18781 18791
imp 18792 11
imp 18793 11
all 18794
imp 18795 11
imp 18796 11
all 18797
imp 18798 11
imp 18799 11
all 18800
imp 18801 11
imp 18802 11
all 18803
imp 18804 11
+ 6360 1161
+ 18806 1
+ 6365 1169
+ 18808 18
= 18807 18809
+ 6372 1179
+ 18811 1
+ 6378 1188
+ 18813 1
= 18812 18814
imp 18815 11
imp 18810 18816
imp 18817 11
imp 18818 11
all 18819
imp 18820 11
imp 18821 11
all 18822
imp 18823 11
imp 18824 11
all 18825
imp 18826 11
imp 18827 11
all 18828
imp 18829 11
imp 18830 11
all 18831
imp 18832 11
imp 18833 11
all 18834
imp 18835 11
imp 18836 11
all 18837
imp 18838 11
imp 18839 11
all 18840
imp 18841 11
+ 1584 18006
+ 1536 18843
+ 604 18844
+ 1594 18006
+ 1551 18846
+ 608 18847
= 18845 18848
+ 1582 1593
+ 1587 18850
+ 18851 18006
+ 1561 18852
+ 615 18853
+ 1597 18850
+ 18855 18006
+ 1571 18856
+ 620 18857
= 18854 18858
imp 18859 11
imp 18849 18860
imp 18861 11
imp 18862 11
all 18863
imp 18864 11
imp 18865 11
all 18866
imp 18867 11
imp 18868 11
all 18869
imp 18870 11
imp 18871 11
all 18872
imp 18873 11
+ 17185 1624
+ 731 18875
+ 1621 1634
+ 731 18877
* 18876 18878
+ 17185 1634
+ 733 18880
+ 1631 1624
+ 733 18882
* 18881 18883
+ 18879 18884
+ 16363 1621
+ 18886 1634
+ 738 18887
+ 1624 1621
+ 18889 1634
+ 736 18890
* 18888 18891
+ 16363 1631
+ 18893 1624
+ 736 18894
+ 1634 1631
+ 18896 1624
+ 738 18897
* 18895 18898
+ 18892 18899
+ 18885 18900
* 17182 18901
* 18881 18878
* 18876 18883
+ 18903 18904
* 18895 18891
* 18888 18898
+ 18906 18907
+ 18905 18908
* 17179 18909
+ 18902 18910
* 18876 18891
* 18881 18898
+ 18912 18913
* 18895 18878
* 18888 18883
+ 18915 18916
+ 18914 18917
+ 18918 18900
* 17188 18919
* 18881 18891
* 18876 18898
+ 18921 18922
* 18888 18878
* 18895 18883
+ 18924 18925
+ 18923 18926
+ 18927 18908
* 17192 18928
+ 18920 18929
+ 18911 18930
+ 18931 6167
* 17179 18901
* 17182 18909
+ 18933 18934
* 17192 18919
* 17188 18928
+ 18936 18937
+ 18935 18938
+ 18939 6163
= 18932 18940
* 17182 18919
* 17179 18928
+ 18942 18943
* 17192 18901
* 17188 18909
+ 18945 18946
+ 18944 18947
+ 18948 18930
+ 18949 6178
* 17179 18919
* 17182 18928
+ 18951 18952
* 17188 18901
* 17192 18909
+ 18954 18955
+ 18953 18956
+ 18957 18938
+ 18958 6173
= 18950 18959
imp 18960 11
imp 18941 18961
imp 18962 11
imp 18963 11
imp 18874 18964
imp 18965 11
imp 18966 11
imp 1884 18967
imp 18968 11
imp 18969 11
imp 18842 18970
imp 18971 11
imp 18972 11
imp 18805 18973
imp 18974 11
imp 18975 11
imp 6356 18976
imp 18977 11
* 1 37
+ 18979 18578
+ 18980 18146
+ 11597 18981
+ 1535 18982
* 18 37
+ 18984 18573
+ 18985 18146
+ 11973 18986
+ 1550 18987
= 18983 18988
+ 18979 18573
+ 18136 18990
+ 18991 18146
+ 10654 18992
+ 1560 18993
+ 18141 18990
+ 18995 18146
+ 11122 18996
+ 1570 18997
= 18994 18998
imp 18999 11
imp 18989 19000
imp 19001 11
+ 18990 18141
+ 11597 19003
+ 1588 19004
+ 18990 18136
+ 11973 19006
+ 1598 19007
= 19005 19008
+ 18146 18980
+ 19010 18141
+ 10654 19011
+ 1604 19012
+ 18146 18985
+ 19014 18136
+ 11122 19015
+ 1610 19016
= 19013 19017
imp 19018 11
imp 19009 19019
imp 19020 11
+ 18985 18136
+ 11597 19022
+ 1625 19023
+ 18980 18141
+ 11973 19025
+ 1635 19026
= 19024 19027
+ 18141 18985
+ 19029 18136
+ 10654 19030
+ 1641 19031
+ 18136 18980
+ 19033 18141
+ 11122 19034
+ 1647 19035
= 19032 19036
imp 19037 11
imp 19028 19038
imp 19039 11
+ 1658 7784
+ 1662 8251
= 19041 19042
+ 1668 6834
+ 1673 7307
= 19044 19045
imp 19046 11
imp 19043 19047
imp 19048 11
* 6357 19
+ 18648 19050
+ 19051 18221
+ 1778 19052
* 6357 16
+ 19054 18644
+ 19055 18216
+ 1793 19056
= 19053 19057
* 6357 24
+ 18658 19059
+ 19060 18207
+ 19061 18221
+ 1810 19062
* 6357 22
+ 19064 18653
+ 19065 18211
+ 19066 18216
+ 1827 19067
= 19063 19068
imp 19069 11
imp 19058 19070
imp 19071 11
imp 19072 2087
imp 19073 11
imp 19074 11
imp 1741 19075
imp 19076 11
imp 19077 11
imp 19049 19078
imp 19079 11
imp 19080 11
imp 19040 19081
imp 19082 11
imp 19083 11
imp 19021 19084
imp 19085 11
imp 19086 11
imp 19002 19087
imp 19088 11
imp 19089 11
all 19090
imp 19091 11
imp 19092 11
all 19093
imp 19094 11
imp 19095 11
all 19096
imp 19097 11
imp 19098 11
all 19099
imp 19100 11
imp 19101 11
all 19102
imp 19103 11
imp 19104 11
all 19105
imp 19106 11
imp 19107 11
all 19108
imp 19109 11
imp 19110 11
all 19111
imp 19112 11
imp 19113 11
all 19114
imp 19115 11
imp 19116 11
all 19117
imp 19118 11
imp 19119 11
all 19120
imp 19121 11
imp 19122 11
all 19123
imp 19124 11
imp 19125 11
all 19126
imp 19127 11
imp 19128 11
all 19129
imp 19130 11
imp 19131 11
all 19132
imp 19133 11
imp 19134 11
all 19135
imp 19136 11
imp 19137 11
all 19138
imp 19139 11
imp 19140 11
all 19141
imp 19142 11
imp 19143 11
all 19144
imp 19145 11
imp 19146 11
all 19147
imp 19148 11
imp 18978 19149
imp 8193 19150
imp 8093 19151
imp 7999 19152
all 19153
all 19154
all 19155
all 19156
all 19157
all 19158
all 19159
+ 542 1829
+ 8542 19161
+ 19162 1
+ 1811 534
+ 8547 19164
+ 19165 18
= 19163 19166
+ 1779 563
+ 8553 19168
+ 19169 19161
+ 19170 1
+ 552 1795
+ 8559 19172
+ 19173 19164
+ 19174 1
= 19171 19175
imp 19176 11
imp 19167 19177
imp 19178 11
imp 19179 11
all 19180
imp 19181 11
imp 19182 11
all 19183
imp 19184 11
imp 19185 11
all 19186
imp 19187 11
imp 19188 11
all 19189
imp 19190 11
+ 1128 18754
+ 19192 18321
+ 19193 19
* 313 8
* 8 313
+ 19195 19196
+ 19197 18316
+ 19198 16
= 19194 19199
* 8 311
+ 19201 18764
* 311 8
+ 19203 18766
+ 19202 19204
+ 19205 18321
+ 19206 24
* 8 318
+ 18759 19208
* 318 8
+ 19210 18758
+ 19209 19211
+ 19212 18316
+ 19213 22
= 19207 19214
imp 19215 11
imp 19200 19216
imp 19217 11
+ 17501 385
+ 17505 394
= 19219 19220
+ 17511 405
+ 17516 415
= 19222 19223
imp 19224 11
imp 19221 19225
imp 19226 11
imp 19227 11
imp 19218 19228
imp 19229 11
imp 19230 11
all 19231
imp 19232 11
imp 19233 11
all 19234
imp 19235 11
imp 19236 11
all 19237
imp 19238 11
imp 19239 11
all 19240
imp 19241 11
+ 502 1163
+ 19243 18380
+ 6837 19244
+ 19245 1
+ 493 1155
+ 19247 18375
+ 6842 19248
+ 19249 18
= 19246 19250
+ 479 1184
+ 18366 19252
+ 19253 18380
+ 6849 19254
+ 19255 1
+ 487 1175
+ 18370 19257
+ 19258 18375
+ 6855 19259
+ 19260 1
= 19256 19261
imp 19262 11
imp 19251 19263
imp 19264 11
imp 19265 11
all 19266
imp 19267 11
imp 19268 11
all 19269
imp 19270 11
imp 19271 11
all 19272
imp 19273 11
imp 19274 11
all 19275
imp 19276 11
imp 19277 11
all 19278
imp 19279 11
imp 19280 11
all 19281
imp 19282 11
imp 19283 11
all 19284
imp 19285 11
imp 19286 11
all 19287
imp 19288 11
+ 27 313
+ 36 8
= 19290 19291
+ 41 318
+ 45 311
= 19293 19294
imp 19295 11
imp 19292 19296
imp 19297 11
imp 19298 11
all 19299
imp 19300 11
imp 19301 11
all 19302
imp 19303 11
imp 19304 11
all 19305
imp 19306 11
imp 19307 11
all 19308
imp 19309 11
imp 19310 11
+ 1371 1592
+ 19312 18444
+ 1551 19313
+ 604 19314
+ 1377 1582
+ 19316 18444
+ 4881 19317
+ 608 19318
= 19315 19319
+ 1371 1582
+ 18435 19321
+ 19322 18444
+ 1571 19323
+ 615 19324
+ 18439 19321
+ 19326 18444
+ 1536 19327
+ 620 19328
= 19325 19329
imp 19330 11
imp 19320 19331
imp 19332 11
imp 19333 11
all 19334
imp 19335 11
imp 19336 11
all 19337
imp 19338 11
imp 19339 11
all 19340
imp 19341 11
imp 19342 11
all 19343
imp 19344 11
+ 17578 16787
+ 1561 19346
+ 17569 16791
+ 1561 19348
* 19347 19349
+ 17578 16791
+ 731 19351
+ 17573 16787
+ 731 19353
* 19352 19354
+ 19350 19355
+ 16796 17569
+ 19357 16791
+ 736 19358
+ 16787 17569
+ 19360 16791
+ 733 19361
* 19359 19362
+ 16796 17573
+ 19364 16787
+ 733 19365
+ 16791 17573
+ 19367 16787
+ 736 19368
* 19366 19369
+ 19363 19370
+ 19356 19371
* 17575 19372
* 19352 19349
* 19347 19354
+ 19374 19375
* 19366 19362
* 19359 19369
+ 19377 19378
+ 19376 19379
* 17571 19380
+ 19373 19381
* 19347 19362
* 19352 19369
+ 19383 19384
* 19366 19349
* 19359 19354
+ 19386 19387
+ 19385 19388
+ 19389 19371
* 17581 19390
* 19352 19362
* 19347 19369
+ 19392 19393
* 19359 19349
* 19366 19354
+ 19395 19396
+ 19394 19397
+ 19398 19379
* 17585 19399
+ 19391 19400
+ 19382 19401
+ 5671 1452
+ 6646 19403
+ 19402 19404
* 17571 19372
* 17575 19380
+ 19406 19407
* 17585 19390
* 17581 19399
+ 19409 19410
+ 19408 19411
+ 1466 5676
+ 6643 19413
+ 19412 19414
= 19405 19415
* 17575 19390
* 17571 19399
+ 19417 19418
* 17585 19372
* 17581 19380
+ 19420 19421
+ 19419 19422
+ 19423 19401
+ 1483 5666
+ 6654 19425
+ 19426 19403
+ 19424 19427
* 17571 19390
* 17575 19399
+ 19429 19430
* 17581 19372
* 17585 19380
+ 19432 19433
+ 19431 19434
+ 19435 19411
+ 5662 1501
+ 6650 19437
+ 19438 19413
+ 19436 19439
= 19428 19440
imp 19441 11
imp 19416 19442
imp 19443 11
imp 19444 11
imp 19345 19445
imp 19446 11
imp 19447 11
imp 19311 19448
imp 19449 11
imp 19450 11
imp 19289 19451
imp 19452 11
imp 19453 11
imp 19242 19454
imp 19455 11
imp 19456 11
imp 6833 19457
imp 19458 11
* 1 127
+ 19460 18984
+ 19461 18584
+ 11973 19462
+ 1535 19463
* 18 127
+ 19465 18979
+ 19466 18584
+ 12414 19467
+ 1550 19468
= 19464 19469
+ 19460 18979
+ 18574 19471
+ 19472 18584
+ 11122 19473
+ 1560 19474
+ 18579 19471
+ 19476 18584
+ 11597 19477
+ 1570 19478
= 19475 19479
imp 19480 11
imp 19470 19481
imp 19482 11
+ 19471 18579
+ 11973 19484
+ 1588 19485
+ 19471 18574
+ 12414 19487
+ 1598 19488
= 19486 19489
+ 18584 19461
+ 19491 18579
+ 11122 19492
+ 1604 19493
+ 18584 19466
+ 19495 18574
+ 11597 19496
+ 1610 19497
= 19494 19498
imp 19499 11
imp 19490 19500
imp 19501 11
+ 19466 18574
+ 11973 19503
+ 1625 19504
+ 19461 18579
+ 12414 19506
+ 1635 19507
= 19505 19508
+ 18579 19466
+ 19510 18574
+ 11122 19511
+ 1641 19512
+ 18574 19461
+ 19514 18579
+ 11597 19515
+ 1647 19516
= 19513 19517
imp 19518 11
imp 19509 19519
imp 19520 11
+ 1658 8251
+ 1662 8747
= 19522 19523
+ 1668 7307
+ 1673 7784
= 19525 19526
imp 19527 11
imp 19524 19528
imp 19529 11
* 6834 19
+ 19054 19531
+ 18658 1783
+ 19532 19533
+ 1778 19534
* 6834 16
+ 19536 19050
+ 1797 18653
+ 19537 19538
+ 1793 19539
= 19535 19540
* 6834 24
+ 19064 19542
+ 1814 18644
+ 19543 19544
+ 19545 19533
+ 1810 19546
* 6834 22
+ 19548 19059
+ 18648 1832
+ 19549 19550
+ 19551 19538
+ 1827 19552
= 19547 19553
imp 19554 11
imp 19541 19555
imp 19556 11
imp 19557 2087
imp 19558 11
imp 19559 11
imp 1741 19560
imp 19561 11
imp 19562 11
imp 19530 19563
imp 19564 11
imp 19565 11
imp 19521 19566
imp 19567 11
imp 19568 11
imp 19502 19569
imp 19570 11
imp 19571 11
imp 19483 19572
imp 19573 11
imp 19574 11
all 19575
imp 19576 11
imp 19577 11
all 19578
imp 19579 11
imp 19580 11
all 19581
imp 19582 11
imp 19583 11
all 19584
imp 19585 11
imp 19586 11
all 19587
imp 19588 11
imp 19589 11
all 19590
imp 19591 11
imp 19592 11
all 19593
imp 19594 11
imp 19595 11
all 19596
imp 19597 11
imp 19598 11
all 19599
imp 19600 11
imp 19601 11
all 19602
imp 19603 11
imp 19604 11
all 19605
imp 19606 11
imp 19607 11
all 19608
imp 19609 11
imp 19610 11
all 19611
imp 19612 11
imp 19613 11
all 19614
imp 19615 11
imp 19616 11
all 19617
imp 19618 11
imp 19619 11
all 19620
imp 19621 11
imp 19622 11
all 19623
imp 19624 11
imp 19625 11
all 19626
imp 19627 11
imp 19628 11
all 19629
imp 19630 11
imp 19631 11
all 19632
imp 19633 11
imp 19459 19634
imp 8679 19635
imp 19191 19636
imp 8467 19637
all 19638
all 19639
all 19640
all 19641
all 19642
all 19643
all 19644
all 19645
+ 9043 544
+ 19647 1
+ 9047 535
+ 19649 18
= 19648 19650
+ 9052 564
+ 19652 544
+ 19653 1
+ 9057 554
+ 19655 535
+ 19656 1
= 19654 19657
imp 19658 11
imp 19651 19659
imp 19660 11
imp 19661 11
all 19662
imp 19663 11
imp 19664 11
all 19665
imp 19666 11
imp 19667 11
all 19668
imp 19669 11
imp 19670 11
all 19671
imp 19672 11
+ 1129 18760
+ 19674 19
+ 1121 18755
+ 19676 16
= 19675 19677
* 6 313
+ 19679 19201
* 313 6
+ 19681 19203
+ 19680 19682
+ 19683 18760
+ 19684 24
* 6 311
+ 19196 19686
* 311 6
+ 19688 19195
+ 19687 19689
+ 19690 18755
+ 19691 22
= 19685 19692
imp 19693 11
imp 19678 19694
imp 19695 11
+ 17934 385
+ 17937 394
= 19697 19698
+ 17942 405
+ 17946 415
= 19700 19701
imp 19702 11
imp 19699 19703
imp 19704 11
imp 19705 11
imp 19696 19706
imp 19707 11
imp 19708 11
all 19709
imp 19710 11
imp 19711 11
all 19712
imp 19713 11
imp 19714 11
all 19715
imp 19716 11
imp 19717 11
all 19718
imp 19719 11
+ 494 1186
+ 7310 19721
+ 19722 1
+ 503 1177
+ 7315 19724
+ 19725 18
= 19723 19726
+ 1157 488
+ 19728 1186
+ 7322 19729
+ 19730 1
+ 1165 480
+ 19732 1177
+ 7328 19733
+ 19734 1
= 19731 19735
imp 19736 11
imp 19727 19737
imp 19738 11
imp 19739 11
all 19740
imp 19741 11
imp 19742 11
all 19743
imp 19744 11
imp 19745 11
all 19746
imp 19747 11
imp 19748 11
all 19749
imp 19750 11
imp 19751 11
all 19752
imp 19753 11
imp 19754 11
all 19755
imp 19756 11
imp 19757 11
all 19758
imp 19759 11
imp 19760 11
all 19761
imp 19762 11
+ 27 8
+ 36 6
= 19764 19765
+ 41 311
+ 45 313
= 19767 19768
imp 19769 11
imp 19766 19770
imp 19771 11
imp 19772 11
all 19773
imp 19774 11
imp 19775 11
all 19776
imp 19777 11
imp 19778 11
all 19779
imp 19780 11
imp 19781 11
all 19782
imp 19783 11
imp 19784 11
+ 1378 18850
+ 4881 19786
+ 604 19787
+ 1384 18850
+ 5378 19789
+ 608 19790
= 19788 19791
+ 1584 1372
+ 19793 18850
+ 1536 19794
+ 615 19795
+ 1594 1372
+ 19797 18850
+ 1551 19798
+ 620 19799
= 19796 19800
imp 19801 11
imp 19792 19802
imp 19803 11
imp 19804 11
all 19805
imp 19806 11
imp 19807 11
all 19808
imp 19809 11
imp 19810 11
all 19811
imp 19812 11
imp 19813 11
all 19814
imp 19815 11
+ 18006 1621
+ 1571 19817
+ 1587 1631
+ 1571 19819
* 19818 19820
+ 18006 1631
+ 1561 19822
+ 1597 1621
+ 1561 19824
* 19823 19825
+ 19821 19826
+ 17185 1587
+ 19828 1631
+ 733 19829
+ 1621 1587
+ 19831 1631
+ 731 19832
* 19830 19833
+ 17185 1597
+ 19835 1621
+ 731 19836
+ 1631 1597
+ 19838 1621
+ 733 19839
* 19837 19840
+ 19834 19841
+ 19827 19842
* 18003 19843
* 19823 19820
* 19818 19825
+ 19845 19846
* 19837 19833
* 19830 19840
+ 19848 19849
+ 19847 19850
* 18000 19851
+ 19844 19852
* 19818 19833
* 19823 19840
+ 19854 19855
* 19837 19820
* 19830 19825
+ 19857 19858
+ 19856 19859
+ 19860 19842
* 18009 19861
* 19823 19833
* 19818 19840
+ 19863 19864
* 19830 19820
* 19837 19825
+ 19866 19867
+ 19865 19868
+ 19869 19850
* 18013 19870
+ 19862 19871
+ 19853 19872
+ 1816 1453
+ 19873 19874
* 18000 19843
* 18003 19851
+ 19876 19877
* 18013 19861
* 18009 19870
+ 19879 19880
+ 19878 19881
+ 1833 1468
+ 19882 19883
= 19875 19884
* 18003 19861
* 18000 19870
+ 19886 19887
* 18013 19843
* 18009 19851
+ 19889 19890
+ 19888 19891
+ 19892 19872
+ 1799 1485
+ 19894 1453
+ 19893 19895
* 18000 19861
* 18003 19870
+ 19897 19898
* 18009 19843
* 18013 19851
+ 19900 19901
+ 19899 19902
+ 19903 19881
+ 1784 1502
+ 19905 1468
+ 19904 19906
= 19896 19907
imp 19908 11
imp 19885 19909
imp 19910 11
imp 19911 11
imp 19816 19912
imp 19913 11
imp 19914 11
imp 19785 19915
imp 19916 11
imp 19917 11
imp 19763 19918
imp 19919 11
imp 19920 11
imp 19720 19921
imp 19922 11
imp 19923 11
imp 7306 19924
imp 19925 11
* 1 124
+ 19927 19465
+ 19928 18990
+ 12414 19929
+ 1535 19930
* 18 124
+ 19932 19460
+ 19933 18990
+ 12844 19934
+ 1550 19935
= 19931 19936
+ 19927 19460
+ 18980 19938
+ 19939 18990
+ 11597 19940
+ 1560 19941
+ 18985 19938
+ 19943 18990
+ 11973 19944
+ 1570 19945
= 19942 19946
imp 19947 11
imp 19937 19948
imp 19949 11
+ 19938 18985
+ 12414 19951
+ 1588 19952
+ 19938 18980
+ 12844 19954
+ 1598 19955
= 19953 19956
+ 18990 19928
+ 19958 18985
+ 11597 19959
+ 1604 19960
+ 18990 19933
+ 19962 18980
+ 11973 19963
+ 1610 19964
= 19961 19965
imp 19966 11
imp 19957 19967
imp 19968 11
+ 19933 18980
+ 12414 19970
+ 1625 19971
+ 19928 18985
+ 12844 19973
+ 1635 19974
= 19972 19975
+ 18985 19933
+ 19977 18980
+ 11597 19978
+ 1641 19979
+ 18980 19928
+ 19981 18985
+ 11973 19982
+ 1647 19983
= 19980 19984
imp 19985 11
imp 19976 19986
imp 19987 11
+ 1658 8747
+ 1662 9240
= 19989 19990
+ 1668 7784
+ 1673 8251
= 19992 19993
imp 19994 11
imp 19991 19995
imp 19996 11
* 7307 19
+ 19536 19998
+ 19999 1784
+ 1778 20000
* 7307 16
+ 20002 19531
+ 20003 1799
+ 1793 20004
= 20001 20005
* 7307 24
+ 19548 20007
+ 20008 1816
+ 20009 1784
+ 1810 20010
* 7307 22
+ 20012 19542
+ 20013 1833
+ 20014 1799
+ 1827 20015
= 20011 20016
imp 20017 11
imp 20006 20018
imp 20019 11
imp 20020 2087
imp 20021 11
imp 20022 11
imp 1741 20023
imp 20024 11
imp 20025 11
imp 19997 20026
imp 20027 11
imp 20028 11
imp 19988 20029
imp 20030 11
imp 20031 11
imp 19969 20032
imp 20033 11
imp 20034 11
imp 19950 20035
imp 20036 11
imp 20037 11
all 20038
imp 20039 11
imp 20040 11
all 20041
imp 20042 11
imp 20043 11
all 20044
imp 20045 11
imp 20046 11
all 20047
imp 20048 11
imp 20049 11
all 20050
imp 20051 11
imp 20052 11
all 20053
imp 20054 11
imp 20055 11
all 20056
imp 20057 11
imp 20058 11
all 20059
imp 20060 11
imp 20061 11
all 20062
imp 20063 11
imp 20064 11
all 20065
imp 20066 11
imp 20067 11
all 20068
imp 20069 11
imp 20070 11
all 20071
imp 20072 11
imp 20073 11
all 20074
imp 20075 11
imp 20076 11
all 20077
imp 20078 11
imp 20079 11
all 20080
imp 20081 11
imp 20082 11
all 20083
imp 20084 11
imp 20085 11
all 20086
imp 20087 11
imp 20088 11
all 20089
imp 20090 11
imp 20091 11
all 20092
imp 20093 11
imp 20094 11
all 20095
imp 20096 11
imp 19926 20097
imp 9176 20098
imp 19673 20099
imp 8968 20100
all 20101
all 20102
all 20103
all 20104
all 20105
all 20106
all 20107
all 20108
all 20109
+ 9532 540
+ 20111 544
+ 20112 1
+ 530 9536
+ 20114 535
+ 20115 18
= 20113 20116
+ 9541 560
+ 20118 564
+ 20119 544
+ 20120 1
+ 549 9546
+ 20122 554
+ 20123 535
+ 20124 1
= 20121 20125
imp 20126 11
imp 20117 20127
imp 20128 11
imp 20129 11
all 20130
imp 20131 11
imp 20132 11
all 20133
imp 20134 11
imp 20135 11
all 20136
imp 20137 11
imp 20138 11
all 20139
imp 20140 11
+ 1117 1127
+ 20142 19197
+ 20143 19
+ 1146 1142
+ 20145 19192
+ 20146 16
= 20144 20147
+ 1134 19679
+ 1137 19681
+ 20149 20150
+ 20151 19197
+ 20152 24
* 3 313
+ 1120 20154
* 313 3
+ 20156 1119
+ 20155 20157
+ 20158 19192
+ 20159 22
= 20153 20160
imp 20161 11
imp 20148 20162
imp 20163 11
+ 18367 385
+ 18371 394
= 20165 20166
+ 18377 405
+ 18382 415
= 20168 20169
imp 20170 11
imp 20167 20171
imp 20172 11
imp 20173 11
imp 20164 20174
imp 20175 11
imp 20176 11
all 20177
imp 20178 11
imp 20179 11
all 20180
imp 20181 11
imp 20182 11
all 20183
imp 20184 11
imp 20185 11
all 20186
imp 20187 11
+ 2533 19257
+ 7787 20189
+ 20190 1
+ 2538 19252
+ 7792 20192
+ 20193 18
= 20191 20194
+ 19243 2529
+ 20196 19257
+ 7799 20197
+ 20198 1
+ 19247 2525
+ 20200 19252
+ 7805 20201
+ 20202 1
= 20199 20203
imp 20204 11
imp 20195 20205
imp 20206 11
imp 20207 11
all 20208
imp 20209 11
imp 20210 11
all 20211
imp 20212 11
imp 20213 11
all 20214
imp 20215 11
imp 20216 11
all 20217
imp 20218 11
imp 20219 11
all 20220
imp 20221 11
imp 20222 11
all 20223
imp 20224 11
imp 20225 11
all 20226
imp 20227 11
imp 20228 11
all 20229
imp 20230 11
+ 27 6
+ 36 3
= 20232 20233
+ 41 313
+ 45 8
= 20235 20236
imp 20237 11
imp 20234 20238
imp 20239 11
imp 20240 11
all 20241
imp 20242 11
imp 20243 11
all 20244
imp 20245 11
imp 20246 11
all 20247
imp 20248 11
imp 20249 11
all 20250
imp 20251 11
imp 20252 11
+ 1368 1383
+ 20254 19321
+ 5378 20255
+ 604 20256
+ 1381 1370
+ 20258 19321
+ 5876 20259
+ 608 20260
= 20257 20261
+ 1368 1370
+ 19312 20263
+ 20264 19321
+ 1551 20265
+ 615 20266
+ 19316 20263
+ 20268 19321
+ 4881 20269
+ 620 20270
= 20267 20271
imp 20272 11
imp 20262 20273
imp 20274 11
imp 20275 11
all 20276
imp 20277 11
imp 20278 11
all 20279
imp 20280 11
imp 20281 11
all 20282
imp 20283 11
imp 20284 11
all 20285
imp 20286 11
+ 18444 17569
+ 1536 20288
+ 18435 17573
+ 1536 20290
* 20289 20291
+ 18444 17573
+ 1571 20293
+ 18439 17569
+ 1571 20295
* 20294 20296
+ 20292 20297
+ 17578 18435
+ 20299 17573
+ 731 20300
+ 17569 18435
+ 20302 17573
+ 1561 20303
* 20301 20304
+ 17578 18439
+ 20306 17569
+ 1561 20307
+ 17573 18439
+ 20309 17569
+ 731 20310
* 20308 20311
+ 20305 20312
+ 20298 20313
* 18441 20314
* 20294 20291
* 20289 20296
+ 20316 20317
* 20308 20304
* 20301 20311
+ 20319 20320
+ 20318 20321
* 18437 20322
+ 20315 20323
* 20289 20304
* 20294 20311
+ 20325 20326
* 20308 20291
* 20301 20296
+ 20328 20329
+ 20327 20330
+ 20331 20313
* 18447 20332
* 20294 20304
* 20289 20311
+ 20334 20335
* 20301 20291
* 20308 20296
+ 20337 20338
+ 20336 20339
+ 20340 20321
* 18451 20341
+ 20333 20342
+ 20324 20343
+ 1448 1795
+ 20345 1453
+ 20344 20346
* 18437 20314
* 18441 20322
+ 20348 20349
* 18451 20332
* 18447 20341
+ 20351 20352
+ 20350 20353
+ 1779 1464
+ 20355 1468
+ 20354 20356
= 20347 20357
* 18441 20332
* 18437 20341
+ 20359 20360
* 18451 20314
* 18447 20322
+ 20362 20363
+ 20361 20364
+ 20365 20343
+ 1480 1829
+ 20367 1485
+ 20368 1453
+ 20366 20369
* 18437 20332
* 18441 20341
+ 20371 20372
* 18447 20314
* 18451 20322
+ 20374 20375
+ 20373 20376
+ 20377 20353
+ 1811 1498
+ 20379 1502
+ 20380 1468
+ 20378 20381
= 20370 20382
imp 20383 11
imp 20358 20384
imp 20385 11
imp 20386 11
imp 20287 20387
imp 20388 11
imp 20389 11
imp 20253 20390
imp 20391 11
imp 20392 11
imp 20231 20393
imp 20394 11
imp 20395 11
imp 20188 20396
imp 20397 11
imp 20398 11
imp 7783 20399
imp 20400 11
* 1 120
+ 20402 19932
+ 20403 19471
+ 12844 20404
+ 1535 20405
* 18 120
+ 20407 19927
+ 20408 19471
+ 13286 20409
+ 1550 20410
= 20406 20411
+ 20402 19927
+ 19461 20413
+ 20414 19471
+ 11973 20415
+ 1560 20416
+ 19466 20413
+ 20418 19471
+ 12414 20419
+ 1570 20420
= 20417 20421
imp 20422 11
imp 20412 20423
imp 20424 11
+ 20413 19466
+ 12844 20426
+ 1588 20427
+ 20413 19461
+ 13286 20429
+ 1598 20430
= 20428 20431
+ 19471 20403
+ 20433 19466
+ 11973 20434
+ 1604 20435
+ 19471 20408
+ 20437 19461
+ 12414 20438
+ 1610 20439
= 20436 20440
imp 20441 11
imp 20432 20442
imp 20443 11
+ 20408 19461
+ 12844 20445
+ 1625 20446
+ 20403 19466
+ 13286 20448
+ 1635 20449
= 20447 20450
+ 19466 20408
+ 20452 19461
+ 11973 20453
+ 1641 20454
+ 19461 20403
+ 20456 19466
+ 12414 20457
+ 1647 20458
= 20455 20459
imp 20460 11
imp 20451 20461
imp 20462 11
+ 1658 9240
+ 1662 9734
= 20464 20465
+ 1668 8251
+ 1673 8747
= 20467 20468
imp 20469 11
imp 20466 20470
imp 20471 11
* 7784 19
+ 1779 20473
+ 20474 1784
+ 1778 20475
* 7784 16
+ 20477 1795
+ 20478 1799
+ 1793 20479
= 20476 20480
* 7784 24
+ 1811 20482
+ 20483 1816
+ 20484 1784
+ 1810 20485
* 7784 22
+ 20487 1829
+ 20488 1833
+ 20489 1799
+ 1827 20490
= 20486 20491
imp 20492 11
imp 20481 20493
imp 20494 11
imp 20495 2087
imp 20496 11
imp 20497 11
imp 1741 20498
imp 20499 11
imp 20500 11
imp 20472 20501
imp 20502 11
imp 20503 11
imp 20463 20504
imp 20505 11
imp 20506 11
imp 20444 20507
imp 20508 11
imp 20509 11
imp 20425 20510
imp 20511 11
imp 20512 11
all 20513
imp 20514 11
imp 20515 11
all 20516
imp 20517 11
imp 20518 11
all 20519
imp 20520 11
imp 20521 11
all 20522
imp 20523 11
imp 20524 11
all 20525
imp 20526 11
imp 20527 11
all 20528
imp 20529 11
imp 20530 11
all 20531
imp 20532 11
imp 20533 11
all 20534
imp 20535 11
imp 20536 11
all 20537
imp 20538 11
imp 20539 11
all 20540
imp 20541 11
imp 20542 11
all 20543
imp 20544 11
imp 20545 11
all 20546
imp 20547 11
imp 20548 11
all 20549
imp 20550 11
imp 20551 11
all 20552
imp 20553 11
imp 20554 11
all 20555
imp 20556 11
imp 20557 11
all 20558
imp 20559 11
imp 20560 11
all 20561
imp 20562 11
imp 20563 11
all 20564
imp 20565 11
imp 20566 11
all 20567
imp 20568 11
imp 20569 11
all 20570
imp 20571 11
imp 20401 20572
imp 9666 20573
imp 20141 20574
imp 9458 20575
all 20576
all 20577
all 20578
all 20579
all 20580
all 20581
all 20582
all 20583
all 20584
all 20585
+ 1161 385
+ 1169 394
= 20587 20588
+ 1179 405
+ 1188 415
= 20590 20591
imp 20592 11
imp 20589 20593
imp 20594 11
imp 20595 11
imp 1154 20596
imp 20597 11
imp 20598 11
all 20599
imp 20600 11
imp 20601 11
all 20602
imp 20603 11
imp 20604 11
all 20605
imp 20606 11
imp 20607 11
all 20608
imp 20609 11
+ 8254 481
+ 20611 1
+ 8259 489
+ 20613 18
= 20612 20614
+ 8266 499
+ 20616 1
+ 8272 508
+ 20618 1
= 20617 20619
imp 20620 11
imp 20615 20621
imp 20622 11
imp 20623 11
all 20624
imp 20625 11
imp 20626 11
all 20627
imp 20628 11
imp 20629 11
all 20630
imp 20631 11
imp 20632 11
all 20633
imp 20634 11
imp 20635 11
all 20636
imp 20637 11
imp 20638 11
all 20639
imp 20640 11
imp 20641 11
all 20642
imp 20643 11
imp 20644 11
all 20645
imp 20646 11
+ 5876 1411
+ 604 20648
+ 6357 1373
+ 608 20650
= 20649 20651
+ 4881 1423
+ 615 20653
+ 5378 1435
+ 620 20655
= 20654 20656
imp 20657 11
imp 20652 20658
imp 20659 11
imp 20660 11
all 20661
imp 20662 11
imp 20663 11
all 20664
imp 20665 11
imp 20666 11
all 20667
imp 20668 11
imp 20669 11
all 20670
imp 20671 11
+ 18850 1587
+ 1551 20673
+ 1584 1597
+ 1551 20675
* 20674 20676
+ 18850 1597
+ 1536 20678
+ 1594 1587
+ 1536 20680
* 20679 20681
+ 20677 20682
+ 18006 1584
+ 20684 1597
+ 1561 20685
+ 1587 1584
+ 20687 1597
+ 1571 20688
* 20686 20689
+ 18006 1594
+ 20691 1587
+ 1571 20692
+ 1597 1594
+ 20694 1587
+ 1561 20695
* 20693 20696
+ 20690 20697
+ 20683 20698
* 18847 20699
* 20679 20676
* 20674 20681
+ 20701 20702
* 20693 20689
* 20686 20696
+ 20704 20705
+ 20703 20706
* 18844 20707
+ 20700 20708
* 20674 20689
* 20679 20696
+ 20710 20711
* 20693 20676
* 20686 20681
+ 20713 20714
+ 20712 20715
+ 20716 20698
* 18853 20717
* 20679 20689
* 20674 20696
+ 20719 20720
* 20686 20676
* 20693 20681
+ 20722 20723
+ 20721 20724
+ 20725 20706
* 18857 20726
+ 20718 20727
+ 20709 20728
+ 20729 1454
* 18844 20699
* 18847 20707
+ 20731 20732
* 18857 20717
* 18853 20726
+ 20734 20735
+ 20733 20736
+ 20737 1469
= 20730 20738
* 18847 20717
* 18844 20726
+ 20740 20741
* 18857 20699
* 18853 20707
+ 20743 20744
+ 20742 20745
+ 20746 20728
+ 20747 1487
* 18844 20717
* 18847 20726
+ 20749 20750
* 18853 20699
* 18857 20707
+ 20752 20753
+ 20751 20754
+ 20755 20736
+ 20756 1504
= 20748 20757
imp 20758 11
imp 20739 20759
imp 20760 11
imp 20761 11
imp 20672 20762
imp 20763 11
imp 20764 11
imp 1862 20765
imp 20766 11
imp 20767 11
imp 20647 20768
imp 20769 11
imp 20770 11
imp 20610 20771
imp 20772 11
imp 20773 11
imp 8250 20774
imp 20775 11
* 1 117
+ 20777 20407
+ 20778 19938
+ 13286 20779
+ 1535 20780
* 18 117
+ 20782 20402
+ 20783 19938
+ 13639 20784
+ 1550 20785
= 20781 20786
+ 20777 20402
+ 19928 20788
+ 20789 19938
+ 12414 20790
+ 1560 20791
+ 19933 20788
+ 20793 19938
+ 12844 20794
+ 1570 20795
= 20792 20796
imp 20797 11
imp 20787 20798
imp 20799 11
+ 20788 19933
+ 13286 20801
+ 1588 20802
+ 20788 19928
+ 13639 20804
+ 1598 20805
= 20803 20806
+ 19938 20778
+ 20808 19933
+ 12414 20809
+ 1604 20810
+ 19938 20783
+ 20812 19928
+ 12844 20813
+ 1610 20814
= 20811 20815
imp 20816 11
imp 20807 20817
imp 20818 11
+ 20783 19928
+ 13286 20820
+ 1625 20821
+ 20778 19933
+ 13639 20823
+ 1635 20824
= 20822 20825
+ 19933 20783
+ 20827 19928
+ 12414 20828
+ 1641 20829
+ 19928 20778
+ 20831 19933
+ 12844 20832
+ 1647 20833
= 20830 20834
imp 20835 11
imp 20826 20836
imp 20837 11
+ 1658 9734
+ 1662 10174
= 20839 20840
+ 1668 8747
+ 1673 9240
= 20842 20843
imp 20844 11
imp 20841 20845
imp 20846 11
imp 20847 2093
imp 20848 11
imp 20849 11
imp 20838 20850
imp 20851 11
imp 20852 11
imp 20819 20853
imp 20854 11
imp 20855 11
imp 20800 20856
imp 20857 11
imp 20858 11
all 20859
imp 20860 11
imp 20861 11
all 20862
imp 20863 11
imp 20864 11
all 20865
imp 20866 11
imp 20867 11
all 20868
imp 20869 11
imp 20870 11
all 20871
imp 20872 11
imp 20873 11
all 20874
imp 20875 11
imp 20876 11
all 20877
imp 20878 11
imp 20879 11
all 20880
imp 20881 11
imp 20882 11
all 20883
imp 20884 11
imp 20885 11
all 20886
imp 20887 11
imp 20888 11
all 20889
imp 20890 11
imp 20891 11
all 20892
imp 20893 11
imp 20894 11
all 20895
imp 20896 11
imp 20897 11
all 20898
imp 20899 11
imp 20900 11
all 20901
imp 20902 11
imp 20903 11
all 20904
imp 20905 11
imp 20906 11
all 20907
imp 20908 11
imp 20909 11
all 20910
imp 20911 11
imp 20912 11
all 20913
imp 20914 11
imp 20915 11
all 20916
imp 20917 11
imp 20776 20918
imp 10126 20919
imp 1115 20920
imp 9953 20921
all 20922
all 20923
all 20924
all 20925
all 20926
all 20927
all 20928
all 20929
all 20930
all 20931
all 20932
= 9453 1089
imp 20934 11
imp 10376 20935
imp 20936 11
imp 20937 11
* 8 733
* 733 8
+ 20939 20940
+ 6675 20941
+ 20942 19
+ 5697 1128
+ 6680 20944
+ 20945 16
= 20943 20946
* 731 8
+ 6684 20948
* 8 731
+ 6686 20950
+ 20949 20951
+ 20952 20941
+ 20953 24
* 1561 8
+ 6201 20955
* 8 1561
+ 20957 6200
+ 20956 20958
+ 20959 20944
+ 20960 22
= 20954 20961
imp 20962 11
imp 20947 20963
imp 20964 11
+ 5628 1159
+ 6593 20966
+ 20967 119
+ 5622 1167
+ 6598 20969
+ 20970 116
= 20968 20971
+ 5611 1173
+ 20973 6604
+ 20974 20966
+ 20975 123
+ 5616 1182
+ 20977 6610
+ 20978 20969
+ 20979 126
= 20976 20980
imp 20981 11
imp 20972 20982
imp 20983 11
imp 20984 11
imp 20965 20985
imp 20986 11
imp 20987 11
all 20988
imp 20989 11
imp 20990 11
all 20991
imp 20992 11
imp 20993 11
all 20994
imp 20995 11
imp 20996 11
all 20997
imp 20998 11
= 1212 8730
imp 21000 11
imp 8728 21001
imp 21002 11
imp 21003 11
all 21004
imp 21005 11
imp 21006 11
all 21007
imp 21008 11
imp 21009 11
all 21010
imp 21011 11
imp 21012 11
all 21013
imp 21014 11
+ 448 1116
+ 21016 20145
+ 21017 19
* 0 96
* 96 0
+ 21019 21020
+ 21021 20142
+ 21022 16
= 21018 21023
* 96 3
+ 21025 1133
* 3 96
+ 21027 1136
+ 21026 21028
+ 21029 20145
+ 21030 24
* 96 6
+ 1125 21032
* 6 96
+ 21034 1124
+ 21033 21035
+ 21036 20142
+ 21037 22
= 21031 21038
imp 21039 11
imp 21024 21040
imp 21041 11
+ 19244 385
+ 19248 394
= 21043 21044
+ 19254 405
+ 19259 415
= 21046 21047
imp 21048 11
imp 21045 21049
imp 21050 11
imp 21051 11
imp 21042 21052
imp 21053 11
imp 21054 11
all 21055
imp 21056 11
imp 21057 11
all 21058
imp 21059 11
imp 21060 11
all 21061
imp 21062 11
imp 21063 11
all 21064
imp 21065 11
+ 8750 2526
+ 21067 1
+ 8755 2530
+ 21069 18
= 21068 21070
+ 8762 2536
+ 21072 1
+ 8768 2541
+ 21074 1
= 21073 21075
imp 21076 11
imp 21071 21077
imp 21078 11
imp 21079 11
all 21080
imp 21081 11
imp 21082 11
all 21083
imp 21084 11
imp 21085 11
all 21086
imp 21087 11
imp 21088 11
all 21089
imp 21090 11
imp 21091 11
all 21092
imp 21093 11
imp 21094 11
all 21095
imp 21096 11
imp 21097 11
all 21098
imp 21099 11
imp 21100 11
all 21101
imp 21102 11
+ 27 0
+ 36 96
= 21104 21105
+ 41 6
+ 45 3
= 21107 21108
imp 21109 11
imp 21106 21110
imp 21111 11
imp 21112 11
all 21113
imp 21114 11
imp 21115 11
all 21116
imp 21117 11
imp 21118 11
all 21119
imp 21120 11
imp 21121 11
all 21122
imp 21123 11
imp 21124 11
+ 1326 1367
+ 21126 20263
+ 6357 21127
+ 604 21128
+ 1338 1375
+ 21130 20263
+ 6834 21131
+ 608 21132
= 21129 21133
+ 1326 1375
+ 20254 21135
+ 21136 20263
+ 5378 21137
+ 615 21138
+ 20258 21135
+ 21140 20263
+ 5876 21141
+ 620 21142
= 21139 21143
imp 21144 11
imp 21134 21145
imp 21146 11
imp 21147 11
all 21148
imp 21149 11
imp 21150 11
all 21151
imp 21152 11
imp 21153 11
all 21154
imp 21155 11
imp 21156 11
all 21157
imp 21158 11
+ 19321 18435
+ 4881 21160
+ 19312 18439
+ 4881 21162
* 21161 21163
+ 19321 18439
+ 1551 21165
+ 19316 18435
+ 1551 21167
* 21166 21168
+ 21164 21169
+ 18444 19312
+ 21171 18439
+ 1571 21172
+ 18435 19312
+ 21174 18439
+ 1536 21175
* 21173 21176
+ 18444 19316
+ 21178 18435
+ 1536 21179
+ 18439 19316
+ 21181 18435
+ 1571 21182
* 21180 21183
+ 21177 21184
+ 21170 21185
* 19318 21186
* 21166 21163
* 21161 21168
+ 21188 21189
* 21180 21176
* 21173 21183
+ 21191 21192
+ 21190 21193
* 19314 21194
+ 21187 21195
* 21161 21176
* 21166 21183
+ 21197 21198
* 21180 21163
* 21173 21168
+ 21200 21201
+ 21199 21202
+ 21203 21185
* 19324 21204
* 21166 21176
* 21161 21183
+ 21206 21207
* 21173 21163
* 21180 21168
+ 21209 21210
+ 21208 21211
+ 21212 21193
* 19328 21213
+ 21205 21214
+ 21196 21215
+ 21216 1454
* 19314 21186
* 19318 21194
+ 21218 21219
* 19328 21204
* 19324 21213
+ 21221 21222
+ 21220 21223
+ 21224 1469
= 21217 21225
* 19318 21204
* 19314 21213
+ 21227 21228
* 19328 21186
* 19324 21194
+ 21230 21231
+ 21229 21232
+ 21233 21215
+ 21234 1487
* 19314 21204
* 19318 21213
+ 21236 21237
* 19324 21186
* 19328 21194
+ 21239 21240
+ 21238 21241
+ 21242 21223
+ 21243 1504
= 21235 21244
imp 21245 11
imp 21226 21246
imp 21247 11
imp 21248 11
imp 21159 21249
imp 21250 11
imp 21251 11
imp 21125 21252
imp 21253 11
imp 21254 11
imp 21103 21255
imp 21256 11
imp 21257 11
imp 21066 21258
imp 21259 11
imp 21260 11
imp 21015 21261
imp 21262 11
+ 1541 20782
+ 21264 20413
+ 13639 21265
+ 1535 21266
+ 1562 20777
+ 21268 20413
+ 14012 21269
+ 1550 21270
= 21267 21271
+ 1541 20777
+ 20403 21273
+ 21274 20413
+ 12844 21275
+ 1560 21276
+ 20408 21273
+ 21278 20413
+ 13286 21279
+ 1570 21280
= 21277 21281
imp 21282 11
imp 21272 21283
imp 21284 11
+ 21273 20408
+ 13639 21286
+ 1588 21287
+ 21273 20403
+ 14012 21289
+ 1598 21290
= 21288 21291
+ 20413 21264
+ 21293 20408
+ 12844 21294
+ 1604 21295
+ 20413 21268
+ 21297 20403
+ 13286 21298
+ 1610 21299
= 21296 21300
imp 21301 11
imp 21292 21302
imp 21303 11
+ 21268 20403
+ 13639 21305
+ 1625 21306
+ 21264 20408
+ 14012 21308
+ 1635 21309
= 21307 21310
+ 20408 21268
+ 21312 20403
+ 12844 21313
+ 1641 21314
+ 20403 21264
+ 21316 20408
+ 13286 21317
+ 1647 21318
= 21315 21319
imp 21320 11
imp 21311 21321
imp 21322 11
+ 1658 10174
+ 1662 10654
= 21324 21325
+ 1673 9734
= 1669 21327
imp 21328 11
imp 21326 21329
imp 21330 11
imp 21331 2093
imp 21332 11
imp 21333 11
imp 21323 21334
imp 21335 11
imp 21336 11
imp 21304 21337
imp 21338 11
imp 21339 11
imp 21285 21340
imp 21341 11
imp 21342 11
all 21343
imp 21344 11
imp 21345 11
all 21346
imp 21347 11
imp 21348 11
all 21349
imp 21350 11
imp 21351 11
all 21352
imp 21353 11
imp 21354 11
all 21355
imp 21356 11
imp 21357 11
all 21358
imp 21359 11
imp 21360 11
all 21361
imp 21362 11
imp 21363 11
all 21364
imp 21365 11
imp 21366 11
all 21367
imp 21368 11
imp 21369 11
all 21370
imp 21371 11
imp 21372 11
all 21373
imp 21374 11
imp 21375 11
all 21376
imp 21377 11
imp 21378 11
all 21379
imp 21380 11
imp 21381 11
all 21382
imp 21383 11
imp 21384 11
all 21385
imp 21386 11
imp 21387 11
all 21388
imp 21389 11
imp 21390 11
all 21391
imp 21392 11
imp 21393 11
all 21394
imp 21395 11
imp 21396 11
all 21397
imp 21398 11
imp 21399 11
all 21400
imp 21401 11
imp 21263 21402
imp 20999 21403
imp 1115 21404
imp 20938 21405
all 21406
all 21407
all 21408
all 21409
all 21410
all 21411
all 21412
all 21413
all 21414
all 21415
all 21416
all 21417
imp 10857 1091
imp 21419 11
imp 21420 11
+ 7149 1121
+ 21422 19
+ 7154 1129
+ 21424 16
= 21423 21425
* 1571 6
+ 21427 20955
* 6 1571
+ 21429 20957
+ 21428 21430
+ 21431 1121
+ 21432 24
* 1561 6
* 1571 8
+ 21434 21435
* 8 1571
* 6 1561
+ 21437 21438
+ 21436 21439
+ 21440 1129
+ 21441 22
= 21433 21442
imp 21443 11
imp 21426 21444
imp 21445 11
+ 7071 1160
+ 21447 119
+ 7076 1168
+ 21449 116
= 21448 21450
+ 1174 7082
+ 21452 1160
+ 21453 123
+ 1183 7088
+ 21455 1168
+ 21456 126
= 21454 21457
imp 21458 11
imp 21451 21459
imp 21460 11
imp 21461 11
imp 21446 21462
imp 21463 11
imp 21464 11
all 21465
imp 21466 11
imp 21467 11
all 21468
imp 21469 11
imp 21470 11
all 21471
imp 21472 11
imp 21473 11
all 21474
imp 21475 11
imp 9221 1215
imp 21477 11
imp 21478 11
all 21479
imp 21480 11
imp 21481 11
all 21482
imp 21483 11
imp 21484 11
all 21485
imp 21486 11
imp 21487 11
all 21488
imp 21489 11
+ 449 1126
+ 21491 19
+ 441 1118
+ 21493 16
= 21492 21494
* 98 0
+ 21496 21025
* 0 98
+ 21498 21027
+ 21497 21499
+ 21500 1126
+ 21501 24
* 98 3
+ 21020 21503
* 3 98
+ 21505 21019
+ 21504 21506
+ 21507 1118
+ 21508 22
= 21502 21509
imp 21510 11
imp 21495 21511
imp 21512 11
+ 19721 385
+ 19724 394
= 21514 21515
+ 19729 405
+ 19733 415
= 21517 21518
imp 21519 11
imp 21516 21520
imp 21521 11
imp 21522 11
imp 21513 21523
imp 21524 11
imp 21525 11
all 21526
imp 21527 11
imp 21528 11
all 21529
imp 21530 11
imp 21531 11
all 21532
imp 21533 11
imp 21534 11
all 21535
imp 21536 11
+ 9243 3162
+ 21538 1
+ 9248 3164
+ 21540 18
= 21539 21541
+ 9255 3168
+ 21543 1
+ 9261 3171
+ 21545 1
= 21544 21546
imp 21547 11
imp 21542 21548
imp 21549 11
imp 21550 11
all 21551
imp 21552 11
imp 21553 11
all 21554
imp 21555 11
imp 21556 11
all 21557
imp 21558 11
imp 21559 11
all 21560
imp 21561 11
imp 21562 11
all 21563
imp 21564 11
imp 21565 11
all 21566
imp 21567 11
imp 21568 11
all 21569
imp 21570 11
imp 21571 11
all 21572
imp 21573 11
+ 27 96
+ 36 98
= 21575 21576
+ 41 3
+ 45 0
= 21578 21579
imp 21580 11
imp 21577 21581
imp 21582 11
imp 21583 11
all 21584
imp 21585 11
imp 21586 11
all 21587
imp 21588 11
imp 21589 11
all 21590
imp 21591 11
imp 21592 11
all 21593
imp 21594 11
imp 21595 11
+ 1339 1376
+ 6834 21597
+ 604 21598
+ 1346 1376
+ 7307 21600
+ 608 21601
= 21599 21602
+ 1382 1327
+ 21604 1376
+ 5876 21605
+ 615 21606
+ 1369 1327
+ 21608 1376
+ 6357 21609
+ 620 21610
= 21607 21611
imp 21612 11
imp 21603 21613
imp 21614 11
imp 21615 11
all 21616
imp 21617 11
imp 21618 11
all 21619
imp 21620 11
imp 21621 11
all 21622
imp 21623 11
imp 21624 11
all 21625
imp 21626 11
+ 1372 1584
+ 5378 21628
+ 1378 1594
+ 5378 21630
* 21629 21631
+ 1372 1594
+ 4881 21633
+ 1384 1584
+ 4881 21635
* 21634 21636
+ 21632 21637
+ 18850 1378
+ 21639 1594
+ 1536 21640
+ 1584 1378
+ 21642 1594
+ 1551 21643
* 21641 21644
+ 18850 1384
+ 21646 1584
+ 1551 21647
+ 1594 1384
+ 21649 1584
+ 1536 21650
* 21648 21651
+ 21645 21652
+ 21638 21653
* 19790 21654
* 21634 21631
* 21629 21636
+ 21656 21657
* 21648 21644
* 21641 21651
+ 21659 21660
+ 21658 21661
* 19787 21662
+ 21655 21663
* 21629 21644
* 21634 21651
+ 21665 21666
* 21648 21631
* 21641 21636
+ 21668 21669
+ 21667 21670
+ 21671 21653
* 19795 21672
* 21634 21644
* 21629 21651
+ 21674 21675
* 21641 21631
* 21648 21636
+ 21677 21678
+ 21676 21679
+ 21680 21661
* 19799 21681
+ 21673 21682
+ 21664 21683
+ 21684 1454
* 19787 21654
* 19790 21662
+ 21686 21687
* 19799 21672
* 19795 21681
+ 21689 21690
+ 21688 21691
+ 21692 1469
= 21685 21693
* 19790 21672
* 19787 21681
+ 21695 21696
* 19799 21654
* 19795 21662
+ 21698 21699
+ 21697 21700
+ 21701 21683
+ 21702 1487
* 19787 21672
* 19790 21681
+ 21704 21705
* 19795 21654
* 19799 21662
+ 21707 21708
+ 21706 21709
+ 21710 21691
+ 21711 1504
= 21703 21712
imp 21713 11
imp 21694 21714
imp 21715 11
imp 21716 11
imp 21627 21717
imp 21718 11
imp 21719 11
imp 21596 21720
imp 21721 11
imp 21722 11
imp 21574 21723
imp 21724 11
imp 21725 11
imp 21537 21726
imp 21727 11
imp 21728 11
imp 21490 21729
imp 21730 11
+ 1563 20788
+ 14012 21732
+ 1535 21733
+ 1573 20788
+ 14369 21735
+ 1550 21736
= 21734 21737
+ 20778 1542
+ 21739 20788
+ 13286 21740
+ 1560 21741
+ 20783 1542
+ 21743 20788
+ 13639 21744
+ 1570 21745
= 21742 21746
imp 21747 11
imp 21738 21748
imp 21749 11
+ 1542 20783
+ 14012 21751
+ 1588 21752
+ 1542 20778
+ 14369 21754
+ 1598 21755
= 21753 21756
+ 20788 1563
+ 21758 20783
+ 13286 21759
+ 1604 21760
+ 20788 1573
+ 21762 20778
+ 13639 21763
+ 1610 21764
= 21761 21765
imp 21766 11
imp 21757 21767
imp 21768 11
+ 1573 20778
+ 14012 21770
+ 1625 21771
+ 1563 20783
+ 14369 21773
+ 1635 21774
= 21772 21775
+ 20783 1573
+ 21777 20778
+ 13286 21778
+ 1641 21779
+ 20778 1563
+ 21781 20783
+ 13639 21782
+ 1647 21783
= 21780 21784
imp 21785 11
imp 21776 21786
imp 21787 11
+ 1658 10654
+ 1662 11122
= 21789 21790
imp 21791 1676
imp 21792 11
imp 21793 2093
imp 21794 11
imp 21795 11
imp 21788 21796
imp 21797 11
imp 21798 11
imp 21769 21799
imp 21800 11
imp 21801 11
imp 21750 21802
imp 21803 11
imp 21804 11
all 21805
imp 21806 11
imp 21807 11
all 21808
imp 21809 11
imp 21810 11
all 21811
imp 21812 11
imp 21813 11
all 21814
imp 21815 11
imp 21816 11
all 21817
imp 21818 11
imp 21819 11
all 21820
imp 21821 11
imp 21822 11
all 21823
imp 21824 11
imp 21825 11
all 21826
imp 21827 11
imp 21828 11
all 21829
imp 21830 11
imp 21831 11
all 21832
imp 21833 11
imp 21834 11
all 21835
imp 21836 11
imp 21837 11
all 21838
imp 21839 11
imp 21840 11
all 21841
imp 21842 11
imp 21843 11
all 21844
imp 21845 11
imp 21846 11
all 21847
imp 21848 11
imp 21849 11
all 21850
imp 21851 11
imp 21852 11
all 21853
imp 21854 11
imp 21855 11
all 21856
imp 21857 11
imp 21858 11
all 21859
imp 21860 11
imp 21861 11
all 21862
imp 21863 11
imp 21731 21864
imp 21476 21865
imp 1115 21866
imp 21421 21867
all 21868
all 21869
all 21870
all 21871
all 21872
all 21873
all 21874
all 21875
all 21876
all 21877
all 21878
all 21879
all 21880
= 11325 1086
imp 21882 1091
imp 21883 11
imp 21884 11
+ 7626 1117
+ 21886 1121
+ 21887 19
* 3 1536
* 1536 3
+ 21889 21890
+ 21891 1129
+ 21892 16
= 21888 21893
* 1536 6
+ 21895 1134
* 6 1536
+ 21897 1137
+ 21896 21898
+ 21899 1121
+ 21900 24
* 1536 8
+ 1142 21902
* 8 1536
+ 21904 1146
+ 21903 21905
+ 21906 1129
+ 21907 22
= 21901 21908
imp 21909 11
imp 21894 21910
imp 21911 11
+ 7544 1156
+ 21913 1160
+ 21914 119
+ 7549 1164
+ 21916 1168
+ 21917 116
= 21915 21918
+ 7555 1176
+ 1174 21920
+ 21921 1160
+ 21922 123
+ 7561 1185
+ 1183 21924
+ 21925 1168
+ 21926 126
= 21923 21927
imp 21928 11
imp 21919 21929
imp 21930 11
imp 21931 11
imp 21912 21932
imp 21933 11
imp 21934 11
all 21935
imp 21936 11
imp 21937 11
all 21938
imp 21939 11
imp 21940 11
all 21941
imp 21942 11
imp 21943 11
all 21944
imp 21945 11
= 1209 9714
imp 21947 1215
imp 21948 11
imp 21949 11
all 21950
imp 21951 11
imp 21952 11
all 21953
imp 21954 11
imp 21955 11
all 21956
imp 21957 11
imp 21958 11
all 21959
imp 21960 11
+ 2502 21021
+ 21962 19
+ 2496 21016
+ 21964 16
= 21963 21965
+ 454 21496
+ 457 21498
+ 21967 21968
+ 21969 21021
+ 21970 24
* 91 0
+ 440 21972
* 0 91
+ 21974 439
+ 21973 21975
+ 21976 21016
+ 21977 22
= 21971 21978
imp 21979 11
imp 21966 21980
imp 21981 11
+ 20189 385
+ 20192 394
= 21983 21984
+ 20197 405
+ 20201 415
= 21986 21987
imp 21988 11
imp 21985 21989
imp 21990 11
imp 21991 11
imp 21982 21992
imp 21993 11
imp 21994 11
all 21995
imp 21996 11
imp 21997 11
all 21998
imp 21999 11
imp 22000 11
all 22001
imp 22002 11
imp 22003 11
all 22004
imp 22005 11
+ 9737 3777
+ 22007 1
+ 9742 3779
+ 22009 18
= 22008 22010
+ 9749 3783
+ 22012 1
+ 9755 3786
+ 22014 1
= 22013 22015
imp 22016 11
imp 22011 22017
imp 22018 11
imp 22019 11
all 22020
imp 22021 11
imp 22022 11
all 22023
imp 22024 11
imp 22025 11
all 22026
imp 22027 11
imp 22028 11
all 22029
imp 22030 11
imp 22031 11
all 22032
imp 22033 11
imp 22034 11
all 22035
imp 22036 11
imp 22037 11
all 22038
imp 22039 11
imp 22040 11
all 22041
imp 22042 11
+ 27 98
+ 36 91
= 22044 22045
+ 41 0
+ 45 96
= 22047 22048
imp 22049 11
imp 22046 22050
imp 22051 11
imp 22052 11
all 22053
imp 22054 11
imp 22055 11
all 22056
imp 22057 11
imp 22058 11
all 22059
imp 22060 11
imp 22061 11
all 22062
imp 22063 11
imp 22064 11
+ 16088 21135
+ 7307 22066
+ 604 22067
+ 16094 21135
+ 7784 22069
+ 608 22070
= 22068 22071
+ 21126 16078
+ 22073 21135
+ 6357 22074
+ 615 22075
+ 21130 16078
+ 22077 21135
+ 6834 22078
+ 620 22079
= 22076 22080
imp 22081 11
imp 22072 22082
imp 22083 11
imp 22084 11
all 22085
imp 22086 11
imp 22087 11
all 22088
imp 22089 11
imp 22090 11
all 22091
imp 22092 11
imp 22093 11
all 22094
imp 22095 11
+ 20263 19312
+ 5876 22097
+ 20254 19316
+ 5876 22099
* 22098 22100
+ 20263 19316
+ 5378 22102
+ 20258 19312
+ 5378 22104
* 22103 22105
+ 22101 22106
+ 19321 20254
+ 22108 19316
+ 1551 22109
+ 19312 20254
+ 22111 19316
+ 4881 22112
* 22110 22113
+ 19321 20258
+ 22115 19312
+ 4881 22116
+ 19316 20258
+ 22118 19312
+ 1551 22119
* 22117 22120
+ 22114 22121
+ 22107 22122
* 20260 22123
* 22103 22100
* 22098 22105
+ 22125 22126
* 22117 22113
* 22110 22120
+ 22128 22129
+ 22127 22130
* 20256 22131
+ 22124 22132
* 22098 22113
* 22103 22120
+ 22134 22135
* 22117 22100
* 22110 22105
+ 22137 22138
+ 22136 22139
+ 22140 22122
* 20266 22141
* 22103 22113
* 22098 22120
+ 22143 22144
* 22110 22100
* 22117 22105
+ 22146 22147
+ 22145 22148
+ 22149 22130
* 20270 22150
+ 22142 22151
+ 22133 22152
+ 22153 1454
* 20256 22123
* 20260 22131
+ 22155 22156
* 20270 22141
* 20266 22150
+ 22158 22159
+ 22157 22160
+ 22161 1469
= 22154 22162
* 20260 22141
* 20256 22150
+ 22164 22165
* 20270 22123
* 20266 22131
+ 22167 22168
+ 22166 22169
+ 22170 22152
+ 22171 1487
* 20256 22141
* 20260 22150
+ 22173 22174
* 20266 22123
* 20270 22131
+ 22176 22177
+ 22175 22178
+ 22179 22160
+ 22180 1504
= 22172 22181
imp 22182 11
imp 22163 22183
imp 22184 11
imp 22185 11
imp 22096 22186
imp 22187 11
imp 22188 11
imp 22065 22189
imp 22190 11
imp 22191 11
imp 22043 22192
imp 22193 11
imp 22194 11
imp 22006 22195
imp 22196 11
imp 22197 11
imp 21961 22198
imp 22199 11
+ 1553 1572
+ 22201 21273
+ 14369 22202
+ 1535 22203
+ 1538 1540
+ 22205 21273
+ 14712 22206
+ 1550 22207
= 22204 22208
+ 1553 1540
+ 21264 22210
+ 22211 21273
+ 13639 22212
+ 1560 22213
+ 21268 22210
+ 22215 21273
+ 14012 22216
+ 1570 22217
= 22214 22218
imp 22219 11
imp 22209 22220
imp 22221 11
+ 22210 21268
+ 14369 22223
+ 1588 22224
+ 22210 21264
+ 14712 22226
+ 1598 22227
= 22225 22228
+ 21273 22201
+ 22230 21268
+ 13639 22231
+ 1604 22232
+ 21273 22205
+ 22234 21264
+ 14012 22235
+ 1610 22236
= 22233 22237
imp 22238 11
imp 22229 22239
imp 22240 11
+ 22205 21264
+ 14369 22242
+ 1625 22243
+ 22201 21268
+ 14712 22245
+ 1635 22246
= 22244 22247
+ 21268 22205
+ 22249 21264
+ 13639 22250
+ 1641 22251
+ 21264 22201
+ 22253 21268
+ 14012 22254
+ 1647 22255
= 22252 22256
imp 22257 11
imp 22248 22258
imp 22259 11
+ 1662 11597
= 1659 22261
imp 22262 1676
imp 22263 11
imp 22264 2093
imp 22265 11
imp 22266 11
imp 22260 22267
imp 22268 11
imp 22269 11
imp 22241 22270
imp 22271 11
imp 22272 11
imp 22222 22273
imp 22274 11
imp 22275 11
all 22276
imp 22277 11
imp 22278 11
all 22279
imp 22280 11
imp 22281 11
all 22282
imp 22283 11
imp 22284 11
all 22285
imp 22286 11
imp 22287 11
all 22288
imp 22289 11
imp 22290 11
all 22291
imp 22292 11
imp 22293 11
all 22294
imp 22295 11
imp 22296 11
all 22297
imp 22298 11
imp 22299 11
all 22300
imp 22301 11
imp 22302 11
all 22303
imp 22304 11
imp 22305 11
all 22306
imp 22307 11
imp 22308 11
all 22309
imp 22310 11
imp 22311 11
all 22312
imp 22313 11
imp 22314 11
all 22315
imp 22316 11
imp 22317 11
all 22318
imp 22319 11
imp 22320 11
all 22321
imp 22322 11
imp 22323 11
all 22324
imp 22325 11
imp 22326 11
all 22327
imp 22328 11
imp 22329 11
all 22330
imp 22331 11
imp 22332 11
all 22333
imp 22334 11
imp 22200 22335
imp 21946 22336
imp 1115 22337
imp 21885 22338
all 22339
all 22340
all 22341
all 22342
all 22343
all 22344
all 22345
all 22346
all 22347
all 22348
all 22349
all 22350
all 22351
all 22352
+ 10177 384
+ 22354 1
+ 10182 393
+ 22356 18
= 22355 22357
+ 10189 404
+ 22359 1
+ 10195 414
+ 22361 1
= 22360 22362
imp 22363 11
imp 22358 22364
imp 22365 11
imp 22366 11
all 22367
imp 22368 11
imp 22369 11
all 22370
imp 22371 11
imp 22372 11
all 22373
imp 22374 11
imp 22375 11
all 22376
imp 22377 11
imp 22378 11
all 22379
imp 22380 11
imp 22381 11
all 22382
imp 22383 11
imp 22384 11
all 22385
imp 22386 11
imp 22387 11
all 22388
imp 22389 11
+ 604 15599
+ 608 15601
= 22391 22392
+ 615 15604
+ 620 15606
= 22394 22395
imp 22396 11
imp 22393 22397
imp 22398 11
imp 22399 11
all 22400
imp 22401 11
imp 22402 11
all 22403
imp 22404 11
imp 22405 11
all 22406
imp 22407 11
imp 22408 11
all 22409
imp 22410 11
+ 6357 1379
+ 6357 1385
* 22412 22413
+ 5876 1388
+ 5876 1390
* 22415 22416
+ 22414 22417
+ 4881 1395
+ 5378 1398
* 22419 22420
+ 5378 1402
+ 4881 1405
* 22422 22423
+ 22421 22424
+ 22418 22425
* 20650 22426
* 22415 22413
* 22412 22416
+ 22428 22429
* 22422 22420
* 22419 22423
+ 22431 22432
+ 22430 22433
* 20648 22434
+ 22427 22435
* 22412 22420
* 22415 22423
+ 22437 22438
* 22422 22413
* 22419 22416
+ 22440 22441
+ 22439 22442
+ 22443 22425
* 20653 22444
* 22415 22420
* 22412 22423
+ 22446 22447
* 22419 22413
* 22422 22416
+ 22449 22450
+ 22448 22451
+ 22452 22433
* 20655 22453
+ 22445 22454
+ 22436 22455
+ 22456 1454
* 20648 22426
* 20650 22434
+ 22458 22459
* 20655 22444
* 20653 22453
+ 22461 22462
+ 22460 22463
+ 22464 1469
= 22457 22465
* 20650 22444
* 20648 22453
+ 22467 22468
* 20655 22426
* 20653 22434
+ 22470 22471
+ 22469 22472
+ 22473 22455
+ 22474 1487
* 20648 22444
* 20650 22453
+ 22476 22477
* 20653 22426
* 20655 22434
+ 22479 22480
+ 22478 22481
+ 22482 22463
+ 22483 1504
= 22475 22484
imp 22485 11
imp 22466 22486
imp 22487 11
imp 22488 11
imp 22411 22489
imp 22490 11
imp 22491 11
imp 1321 22492
imp 22493 11
imp 22494 11
imp 22390 22495
imp 22496 11
imp 22497 11
imp 1253 22498
imp 22499 11
imp 22500 11
imp 1229 22501
imp 22502 11
+ 14712 1543
+ 1535 22504
v n67
+ 22506 1555
+ 1550 22507
= 22505 22508
+ 14012 1566
+ 1560 22510
+ 14369 1575
+ 1570 22512
= 22511 22513
imp 22514 11
imp 22509 22515
imp 22516 11
+ 14712 1589
+ 1588 22518
+ 22506 1599
+ 1598 22520
= 22519 22521
+ 14012 1606
+ 1604 22523
+ 14369 1612
+ 1610 22525
= 22524 22526
imp 22527 11
imp 22522 22528
imp 22529 11
+ 14712 1626
+ 1625 22531
+ 22506 1636
+ 1635 22533
= 22532 22534
+ 14012 1643
+ 1641 22536
+ 14369 1649
+ 1647 22538
= 22537 22539
imp 22540 11
imp 22535 22541
imp 22542 11
imp 22543 2096
imp 22544 11
imp 22545 11
imp 22530 22546
imp 22547 11
imp 22548 11
imp 22517 22549
imp 22550 11
imp 22551 11
all 22552
imp 22553 11
imp 22554 11
all 22555
imp 22556 11
imp 22557 11
all 22558
imp 22559 11
imp 22560 11
all 22561
imp 22562 11
imp 22563 11
all 22564
imp 22565 11
imp 22566 11
all 22567
imp 22568 11
imp 22569 11
all 22570
imp 22571 11
imp 22572 11
all 22573
imp 22574 11
imp 22575 11
all 22576
imp 22577 11
imp 22578 11
all 22579
imp 22580 11
imp 22581 11
all 22582
imp 22583 11
imp 22584 11
all 22585
imp 22586 11
imp 22587 11
all 22588
imp 22589 11
imp 22590 11
all 22591
imp 22592 11
imp 22593 11
all 22594
imp 22595 11
imp 22596 11
all 22597
imp 22598 11
imp 22599 11
all 22600
imp 22601 11
imp 22602 11
all 22603
imp 22604 11
imp 22605 11
all 22606
imp 22607 11
imp 22608 11
all 22609
imp 22610 11
imp 22503 22611
imp 1208 22612
imp 1115 22613
imp 1094 22614
all 22615
all 22616
all 22617
all 22618
all 22619
all 22620
all 22621
all 22622
all 22623
all 22624
all 22625
all 22626
all 22627
all 22628
all 22629
+ 457 454
+ 2495 22631
+ 22632 19
+ 437 448
+ 2501 22634
+ 22635 16
= 22633 22636
+ 2506 463
+ 2508 465
+ 22638 22639
+ 22640 22631
+ 22641 24
* 70 96
+ 445 22643
* 96 70
+ 22645 444
+ 22644 22646
+ 22647 22634
+ 22648 22
= 22642 22649
imp 22650 11
imp 22637 22651
imp 22652 11
+ 496 479
+ 2524 22654
+ 22655 385
+ 505 487
+ 2528 22657
+ 22658 394
= 22656 22659
+ 484 493
+ 22661 2534
+ 22662 22654
+ 22663 405
+ 476 502
+ 22665 2539
+ 22666 22657
+ 22667 415
= 22664 22668
imp 22669 11
imp 22660 22670
imp 22671 11
imp 22672 11
imp 22653 22673
imp 22674 11
imp 22675 11
all 22676
imp 22677 11
imp 22678 11
all 22679
imp 22680 11
imp 22681 11
all 22682
imp 22683 11
imp 22684 11
all 22685
imp 22686 11
+ 401 382
+ 2457 22688
+ 10657 22689
+ 22690 1
+ 411 391
+ 2461 22692
+ 10662 22693
+ 22694 18
= 22691 22695
+ 388 398
+ 22697 2467
+ 22698 22688
+ 10669 22699
+ 22700 1
+ 379 408
+ 22702 2472
+ 22703 22692
+ 10675 22704
+ 22705 1
= 22701 22706
imp 22707 11
imp 22696 22708
imp 22709 11
imp 22710 11
all 22711
imp 22712 11
imp 22713 11
all 22714
imp 22715 11
imp 22716 11
all 22717
imp 22718 11
imp 22719 11
all 22720
imp 22721 11
imp 22722 11
all 22723
imp 22724 11
imp 22725 11
all 22726
imp 22727 11
imp 22728 11
all 22729
imp 22730 11
imp 22731 11
all 22732
imp 22733 11
= 97 2249
imp 22735 11
imp 2247 22736
imp 22737 11
imp 22738 11
all 22739
imp 22740 11
imp 22741 11
all 22742
imp 22743 11
imp 22744 11
all 22745
imp 22746 11
imp 22747 11
all 22748
imp 22749 11
imp 22750 11
+ 1332 1326
+ 16077 22752
+ 8251 22753
+ 604 22754
+ 16083 22752
+ 8747 22756
+ 608 22757
= 22755 22758
+ 1332 1338
+ 22760 16089
+ 22761 22752
+ 7307 22762
+ 615 22763
+ 1323 1326
+ 22765 16089
+ 22766 22752
+ 7784 22767
+ 620 22768
= 22764 22769
imp 22770 11
imp 22759 22771
imp 22772 11
imp 22773 11
all 22774
imp 22775 11
imp 22776 11
all 22777
imp 22778 11
imp 22779 11
all 22780
imp 22781 11
imp 22782 11
all 22783
imp 22784 11
+ 1368 1371
+ 21130 22786
+ 6834 22787
+ 1368 1377
+ 21135 22789
+ 6834 22790
+ 1381 1371
+ 21126 22792
+ 6834 22793
* 22791 22794
+ 21135 22792
+ 6357 22796
+ 21130 22789
+ 6357 22798
* 22797 22799
+ 22795 22800
+ 22786 21126
+ 22802 22792
+ 5378 22803
+ 22789 21126
+ 22805 22792
+ 5876 22806
* 22804 22807
+ 22786 21130
+ 22809 22789
+ 5876 22810
+ 22792 21130
+ 22812 22789
+ 5378 22813
* 22811 22814
+ 22808 22815
+ 22801 22816
* 22788 22817
+ 21126 22786
+ 6357 22819
* 22797 22794
* 22791 22799
+ 22821 22822
* 22811 22807
* 22804 22814
+ 22824 22825
+ 22823 22826
* 22820 22827
+ 22818 22828
+ 22789 21135
+ 22830 22786
+ 5378 22831
* 22791 22807
* 22797 22814
+ 22833 22834
* 22811 22794
* 22804 22799
+ 22836 22837
+ 22835 22838
+ 22839 22816
* 22832 22840
+ 22792 21135
+ 22842 22786
+ 5876 22843
* 22797 22807
* 22791 22814
+ 22845 22846
* 22804 22794
* 22811 22799
+ 22848 22849
+ 22847 22850
+ 22851 22826
* 22844 22852
+ 22841 22853
+ 22829 22854
+ 22855 1454
* 22820 22817
* 22788 22827
+ 22857 22858
* 22844 22840
* 22832 22852
+ 22860 22861
+ 22859 22862
+ 22863 1469
= 22856 22864
* 22788 22840
* 22820 22852
+ 22866 22867
* 22844 22817
* 22832 22827
+ 22869 22870
+ 22868 22871
+ 22872 22854
+ 22873 1487
* 22820 22840
* 22788 22852
+ 22875 22876
* 22832 22817
* 22844 22827
+ 22878 22879
+ 22877 22880
+ 22881 22862
+ 22882 1504
= 22874 22883
imp 22884 11
imp 22865 22885
imp 22886 11
imp 22887 11
imp 22785 22888
imp 22889 11
imp 22890 11
imp 22751 22891
imp 22892 11
imp 22893 11
imp 22734 22894
imp 22895 11
imp 22896 11
imp 22687 22897
imp 22898 11
imp 22899 11
imp 1229 22900
imp 22901 11
* 1 1561
+ 22903 1552
+ 1553 1541
+ 22904 22905
+ 22506 22906
+ 1535 22907
v n68
* 18 1561
+ 22910 1537
+ 22911 22905
+ 22909 22912
+ 1550 22913
= 22908 22914
+ 1553 1562
+ 22903 1537
+ 22916 22917
+ 22918 22905
+ 14369 22919
+ 1560 22920
+ 1538 1541
+ 22922 22917
+ 22923 22905
+ 14712 22924
+ 1570 22925
= 22921 22926
imp 22927 11
imp 22915 22928
imp 22929 11
+ 22917 22922
+ 22506 22931
+ 1588 22932
+ 22917 22916
+ 22909 22934
+ 1598 22935
= 22933 22936
+ 22905 22904
+ 22938 22922
+ 14369 22939
+ 1604 22940
+ 22905 22911
+ 22942 22916
+ 14712 22943
+ 1610 22944
= 22941 22945
imp 22946 11
imp 22937 22947
imp 22948 11
+ 22911 22916
+ 22506 22950
+ 1625 22951
+ 22904 22922
+ 22909 22953
+ 1635 22954
= 22952 22955
+ 22922 22911
+ 22957 22916
+ 14369 22958
+ 1641 22959
+ 22916 22904
+ 22961 22922
+ 14712 22962
+ 1647 22963
= 22960 22964
imp 22965 11
imp 22956 22966
imp 22967 11
imp 22968 2096
imp 22969 11
imp 22970 11
imp 22949 22971
imp 22972 11
imp 22973 11
imp 22930 22974
imp 22975 11
imp 22976 11
all 22977
imp 22978 11
imp 22979 11
all 22980
imp 22981 11
imp 22982 11
all 22983
imp 22984 11
imp 22985 11
all 22986
imp 22987 11
imp 22988 11
all 22989
imp 22990 11
imp 22991 11
all 22992
imp 22993 11
imp 22994 11
all 22995
imp 22996 11
imp 22997 11
all 22998
imp 22999 11
imp 23000 11
all 23001
imp 23002 11
imp 23003 11
all 23004
imp 23005 11
imp 23006 11
all 23007
imp 23008 11
imp 23009 11
all 23010
imp 23011 11
imp 23012 11
all 23013
imp 23014 11
imp 23015 11
all 23016
imp 23017 11
imp 23018 11
all 23019
imp 23020 11
imp 23021 11
all 23022
imp 23023 11
imp 23024 11
all 23025
imp 23026 11
imp 23027 11
all 23028
imp 23029 11
imp 23030 11
all 23031
imp 23032 11
imp 23033 11
all 23034
imp 23035 11
imp 22902 23036
imp 1208 23037
imp 1115 23038
imp 1094 23039
all 23040
all 23041
all 23042
all 23043
all 23044
all 23045
all 23046
all 23047
all 23048
all 23049
all 23050
all 23051
all 23052
all 23053
all 23054
all 23055
+ 352 441
+ 23057 19
+ 344 449
+ 23059 16
= 23058 23060
* 72 98
+ 23062 22643
* 98 72
+ 23064 22645
+ 23063 23065
+ 23066 441
+ 23067 24
* 72 96
+ 2513 23069
* 96 72
+ 23071 2515
+ 23070 23072
+ 23073 449
+ 23074 22
= 23068 23075
imp 23076 11
imp 23061 23077
imp 23078 11
+ 399 480
+ 23080 385
+ 409 488
+ 23082 394
= 23081 23083
+ 494 392
+ 23085 480
+ 23086 405
+ 503 383
+ 23088 488
+ 23089 415
= 23087 23090
imp 23091 11
imp 23084 23092
imp 23093 11
imp 23094 11
imp 23079 23095
imp 23096 11
imp 23097 11
all 23098
imp 23099 11
imp 23100 11
all 23101
imp 23102 11
imp 23103 11
all 23104
imp 23105 11
imp 23106 11
all 23107
imp 23108 11
+ 167 383
+ 11125 23110
+ 23111 1
+ 185 392
+ 11130 23113
+ 23114 18
= 23112 23115
+ 399 152
+ 23117 383
+ 11137 23118
+ 23119 1
+ 409 136
+ 23121 392
+ 11143 23122
+ 23123 1
= 23120 23124
imp 23125 11
imp 23116 23126
imp 23127 11
imp 23128 11
all 23129
imp 23130 11
imp 23131 11
all 23132
imp 23133 11
imp 23134 11
all 23135
imp 23136 11
imp 23137 11
all 23138
imp 23139 11
imp 23140 11
all 23141
imp 23142 11
imp 23143 11
all 23144
imp 23145 11
imp 23146 11
all 23147
imp 23148 11
imp 23149 11
all 23150
imp 23151 11
imp 2923 101
imp 23153 11
imp 23154 11
all 23155
imp 23156 11
imp 23157 11
all 23158
imp 23159 11
imp 23160 11
all 23161
imp 23162 11
imp 23163 11
all 23164
imp 23165 11
imp 23166 11
+ 16509 1327
+ 8747 23168
+ 604 23169
+ 16514 1327
+ 9240 23171
+ 608 23172
= 23170 23173
+ 1339 16519
+ 23175 1327
+ 7784 23176
+ 615 23177
+ 1346 16519
+ 23179 1327
+ 8251 23180
+ 620 23181
= 23178 23182
imp 23183 11
imp 23174 23184
imp 23185 11
imp 23186 11
all 23187
imp 23188 11
imp 23189 11
all 23190
imp 23191 11
imp 23192 11
all 23193
imp 23194 11
imp 23195 11
all 23196
imp 23197 11
+ 1346 1372
+ 7307 23199
+ 1327 1378
+ 7307 23201
+ 1339 1384
+ 7307 23203
* 23202 23204
+ 1327 1384
+ 6834 23206
+ 1346 1378
+ 6834 23208
* 23207 23209
+ 23205 23210
+ 1372 1339
+ 23212 1384
+ 5876 23213
+ 1378 1339
+ 23215 1384
+ 6357 23216
* 23214 23217
+ 1372 1346
+ 23219 1378
+ 6357 23220
+ 1384 1346
+ 23222 1378
+ 5876 23223
* 23221 23224
+ 23218 23225
+ 23211 23226
* 23200 23227
+ 1339 1372
+ 6834 23229
* 23207 23204
* 23202 23209
+ 23231 23232
* 23221 23217
* 23214 23224
+ 23234 23235
+ 23233 23236
* 23230 23237
+ 23228 23238
+ 1378 1327
+ 23240 1372
+ 5876 23241
* 23202 23217
* 23207 23224
+ 23243 23244
* 23221 23204
* 23214 23209
+ 23246 23247
+ 23245 23248
+ 23249 23226
* 23242 23250
+ 1384 1327
+ 23252 1372
+ 6357 23253
* 23207 23217
* 23202 23224
+ 23255 23256
* 23214 23204
* 23221 23209
+ 23258 23259
+ 23257 23260
+ 23261 23236
* 23254 23262
+ 23251 23263
+ 23239 23264
+ 23265 1454
* 23230 23227
* 23200 23237
+ 23267 23268
* 23254 23250
* 23242 23262
+ 23270 23271
+ 23269 23272
+ 23273 1469
= 23266 23274
* 23200 23250
* 23230 23262
+ 23276 23277
* 23254 23227
* 23242 23237
+ 23279 23280
+ 23278 23281
+ 23282 23264
+ 23283 1487
* 23230 23250
* 23200 23262
+ 23285 23286
* 23242 23227
* 23254 23237
+ 23288 23289
+ 23287 23290
+ 23291 23272
+ 23292 1504
= 23284 23293
imp 23294 11
imp 23275 23295
imp 23296 11
imp 23297 11
imp 23198 23298
imp 23299 11
imp 23300 11
imp 23167 23301
imp 23302 11
imp 23303 11
imp 23152 23304
imp 23305 11
imp 23306 11
imp 23109 23307
imp 23308 11
imp 23309 11
imp 1229 23310
imp 23311 11
* 1 1571
+ 23313 22910
+ 23314 1542
+ 22909 23315
+ 1535 23316
v n69
* 18 1571
+ 23319 22903
+ 23320 1542
+ 23318 23321
+ 1550 23322
= 23317 23323
+ 23313 22903
+ 1563 23325
+ 23326 1542
+ 14712 23327
+ 1560 23328
+ 1573 23325
+ 23330 1542
+ 22506 23331
+ 1570 23332
= 23329 23333
imp 23334 11
imp 23324 23335
imp 23336 11
+ 23325 1573
+ 22909 23338
+ 1588 23339
+ 23325 1563
+ 23318 23341
+ 1598 23342
= 23340 23343
+ 1542 23314
+ 23345 1573
+ 14712 23346
+ 1604 23347
+ 1542 23320
+ 23349 1563
+ 22506 23350
+ 1610 23351
= 23348 23352
imp 23353 11
imp 23344 23354
imp 23355 11
+ 23320 1563
+ 22909 23357
+ 1625 23358
+ 23314 1573
+ 23318 23360
+ 1635 23361
= 23359 23362
+ 1573 23320
+ 23364 1563
+ 14712 23365
+ 1641 23366
+ 1563 23314
+ 23368 1573
+ 22506 23369
+ 1647 23370
= 23367 23371
imp 23372 11
imp 23363 23373
imp 23374 11
imp 23375 2096
imp 23376 11
imp 23377 11
imp 23356 23378
imp 23379 11
imp 23380 11
imp 23337 23381
imp 23382 11
imp 23383 11
all 23384
imp 23385 11
imp 23386 11
all 23387
imp 23388 11
imp 23389 11
all 23390
imp 23391 11
imp 23392 11
all 23393
imp 23394 11
imp 23395 11
all 23396
imp 23397 11
imp 23398 11
all 23399
imp 23400 11
imp 23401 11
all 23402
imp 23403 11
imp 23404 11
all 23405
imp 23406 11
imp 23407 11
all 23408
imp 23409 11
imp 23410 11
all 23411
imp 23412 11
imp 23413 11
all 23414
imp 23415 11
imp 23416 11
all 23417
imp 23418 11
imp 23419 11
all 23420
imp 23421 11
imp 23422 11
all 23423
imp 23424 11
imp 23425 11
all 23426
imp 23427 11
imp 23428 11
all 23429
imp 23430 11
imp 23431 11
all 23432
imp 23433 11
imp 23434 11
all 23435
imp 23436 11
imp 23437 11
all 23438
imp 23439 11
imp 23440 11
all 23441
imp 23442 11
imp 23312 23443
imp 1208 23444
imp 1115 23445
imp 1094 23446
all 23447
all 23448
all 23449
all 23450
all 23451
all 23452
all 23453
all 23454
all 23455
all 23456
all 23457
all 23458
all 23459
all 23460
all 23461
all 23462
all 23463
+ 340 437
+ 23465 441
+ 23466 19
* 91 65
* 65 91
+ 23468 23469
+ 23470 449
+ 23471 16
= 23467 23472
* 65 98
+ 23474 454
* 98 65
+ 23476 457
+ 23475 23477
+ 23478 441
+ 23479 24
* 65 96
+ 462 23481
* 96 65
+ 23483 466
+ 23482 23484
+ 23485 449
+ 23486 22
= 23480 23487
imp 23488 11
imp 23473 23489
imp 23490 11
+ 388 476
+ 23492 480
+ 23493 385
+ 379 484
+ 23495 488
+ 23496 394
= 23494 23497
+ 411 496
+ 494 23499
+ 23500 480
+ 23501 405
+ 401 505
+ 503 23503
+ 23504 488
+ 23505 415
= 23502 23506
imp 23507 11
imp 23498 23508
imp 23509 11
imp 23510 11
imp 23491 23511
imp 23512 11
imp 23513 11
all 23514
imp 23515 11
imp 23516 11
all 23517
imp 23518 11
imp 23519 11
all 23520
imp 23521 11
imp 23522 11
all 23523
imp 23524 11
+ 148 379
+ 23526 383
+ 11600 23527
+ 23528 1
+ 132 388
+ 23530 392
+ 11605 23531
+ 23532 18
= 23529 23533
+ 187 401
+ 399 23535
+ 23536 383
+ 11612 23537
+ 23538 1
+ 169 411
+ 409 23540
+ 23541 392
+ 11618 23542
+ 23543 1
= 23539 23544
imp 23545 11
imp 23534 23546
imp 23547 11
imp 23548 11
all 23549
imp 23550 11
imp 23551 11
all 23552
imp 23553 11
imp 23554 11
all 23555
imp 23556 11
imp 23557 11
all 23558
imp 23559 11
imp 23560 11
all 23561
imp 23562 11
imp 23563 11
all 23564
imp 23565 11
imp 23566 11
all 23567
imp 23568 11
imp 23569 11
all 23570
imp 23571 11
= 92 3541
imp 23573 101
imp 23574 11
imp 23575 11
all 23576
imp 23577 11
imp 23578 11
all 23579
imp 23580 11
imp 23581 11
all 23582
imp 23583 11
imp 23584 11
all 23585
imp 23586 11
imp 23587 11
+ 16945 1323
+ 23589 1327
+ 9240 23590
+ 604 23591
+ 16950 1332
+ 23593 1327
+ 9734 23594
+ 608 23595
= 23592 23596
+ 16945 1332
+ 1339 23598
+ 23599 1327
+ 8251 23600
+ 615 23601
+ 1346 23598
+ 23603 1327
+ 8747 23604
+ 620 23605
= 23602 23606
imp 23607 11
imp 23597 23608
imp 23609 11
imp 23610 11
all 23611
imp 23612 11
imp 23613 11
all 23614
imp 23615 11
imp 23616 11
all 23617
imp 23618 11
imp 23619 11
all 23620
imp 23621 11
+ 1323 1368
+ 23623 1372
+ 7784 23624
+ 1332 1368
+ 23626 1378
+ 7784 23627
+ 1332 1381
+ 23629 1384
+ 7784 23630
* 23628 23631
+ 23626 1384
+ 7307 23633
+ 23623 1378
+ 7307 23635
* 23634 23636
+ 23632 23637
+ 1372 23629
+ 23639 1384
+ 6357 23640
+ 1378 23629
+ 23642 1384
+ 6834 23643
* 23641 23644
+ 1372 23623
+ 23646 1378
+ 6834 23647
+ 1384 23623
+ 23649 1378
+ 6357 23650
* 23648 23651
+ 23645 23652
+ 23638 23653
* 23625 23654
+ 23629 1372
+ 7307 23656
* 23634 23631
* 23628 23636
+ 23658 23659
* 23648 23644
* 23641 23651
+ 23661 23662
+ 23660 23663
* 23657 23664
+ 23655 23665
+ 1378 23626
+ 23667 1372
+ 6357 23668
* 23628 23644
* 23634 23651
+ 23670 23671
* 23648 23631
* 23641 23636
+ 23673 23674
+ 23672 23675
+ 23676 23653
* 23669 23677
+ 1384 23626
+ 23679 1372
+ 6834 23680
* 23634 23644
* 23628 23651
+ 23682 23683
* 23641 23631
* 23648 23636
+ 23685 23686
+ 23684 23687
+ 23688 23663
* 23681 23689
+ 23678 23690
+ 23666 23691
+ 23692 1454
* 23657 23654
* 23625 23664
+ 23694 23695
* 23681 23677
* 23669 23689
+ 23697 23698
+ 23696 23699
+ 23700 1469
= 23693 23701
* 23625 23677
* 23657 23689
+ 23703 23704
* 23681 23654
* 23669 23664
+ 23706 23707
+ 23705 23708
+ 23709 23691
+ 23710 1487
* 23657 23677
* 23625 23689
+ 23712 23713
* 23669 23654
* 23681 23664
+ 23715 23716
+ 23714 23717
+ 23718 23699
+ 23719 1504
= 23711 23720
imp 23721 11
imp 23702 23722
imp 23723 11
imp 23724 11
imp 23622 23725
imp 23726 11
imp 23727 11
imp 23588 23728
imp 23729 11
imp 23730 11
imp 23572 23731
imp 23732 11
imp 23733 11
imp 23525 23734
imp 23735 11
imp 23736 11
imp 1229 23737
imp 23738 11
* 1 1536
+ 23740 1538
+ 23741 1542
+ 23318 23742
+ 1535 23743
v n70
* 18 1536
+ 23746 1553
+ 23747 1542
+ 23745 23748
+ 1550 23749
= 23744 23750
+ 23740 1553
+ 1563 23752
+ 23753 1542
+ 22506 23754
+ 1560 23755
+ 1573 23752
+ 23757 1542
+ 22909 23758
+ 1570 23759
= 23756 23760
imp 23761 11
imp 23751 23762
imp 23763 11
+ 23752 1573
+ 23318 23765
+ 1588 23766
+ 23752 1563
+ 23745 23768
+ 1598 23769
= 23767 23770
+ 1542 23741
+ 23772 1573
+ 22506 23773
+ 1604 23774
+ 1542 23747
+ 23776 1563
+ 22909 23777
+ 1610 23778
= 23775 23779
imp 23780 11
imp 23771 23781
imp 23782 11
+ 23747 1563
+ 23318 23784
+ 1625 23785
+ 23741 1573
+ 23745 23787
+ 1635 23788
= 23786 23789
+ 1573 23747
+ 23791 1563
+ 22506 23792
+ 1641 23793
+ 1563 23741
+ 23795 1573
+ 22909 23796
+ 1647 23797
= 23794 23798
imp 23799 11
imp 23790 23800
imp 23801 11
imp 23802 2096
imp 23803 11
imp 23804 11
imp 23783 23805
imp 23806 11
imp 23807 11
imp 23764 23808
imp 23809 11
imp 23810 11
all 23811
imp 23812 11
imp 23813 11
all 23814
imp 23815 11
imp 23816 11
all 23817
imp 23818 11
imp 23819 11
all 23820
imp 23821 11
imp 23822 11
all 23823
imp 23824 11
imp 23825 11
all 23826
imp 23827 11
imp 23828 11
all 23829
imp 23830 11
imp 23831 11
all 23832
imp 23833 11
imp 23834 11
all 23835
imp 23836 11
imp 23837 11
all 23838
imp 23839 11
imp 23840 11
all 23841
imp 23842 11
imp 23843 11
all 23844
imp 23845 11
imp 23846 11
all 23847
imp 23848 11
imp 23849 11
all 23850
imp 23851 11
imp 23852 11
all 23853
imp 23854 11
imp 23855 11
all 23856
imp 23857 11
imp 23858 11
all 23859
imp 23860 11
imp 23861 11
all 23862
imp 23863 11
imp 23864 11
all 23865
imp 23866 11
imp 23867 11
all 23868
imp 23869 11
imp 23739 23870
imp 1208 23871
imp 1115 23872
imp 1094 23873
all 23874
all 23875
all 23876
all 23877
all 23878
all 23879
all 23880
all 23881
all 23882
all 23883
all 23884
all 23885
all 23886
all 23887
all 23888
all 23889
all 23890
all 23891
+ 11976 384
+ 23893 1
+ 11981 393
+ 23895 18
= 23894 23896
+ 11988 404
+ 23898 1
+ 11994 414
+ 23900 1
= 23899 23901
imp 23902 11
imp 23897 23903
imp 23904 11
imp 23905 11
all 23906
imp 23907 11
imp 23908 11
all 23909
imp 23910 11
imp 23911 11
all 23912
imp 23913 11
imp 23914 11
all 23915
imp 23916 11
imp 23917 11
all 23918
imp 23919 11
imp 23920 11
all 23921
imp 23922 11
imp 23923 11
all 23924
imp 23925 11
imp 23926 11
all 23927
imp 23928 11
+ 604 15439
+ 608 15441
= 23930 23931
+ 615 15444
+ 620 15446
= 23933 23934
imp 23935 11
imp 23932 23936
imp 23937 11
imp 23938 11
all 23939
imp 23940 11
imp 23941 11
all 23942
imp 23943 11
imp 23944 11
all 23945
imp 23946 11
imp 23947 11
all 23948
imp 23949 11
+ 8251 1373
+ 8251 1379
+ 8251 1385
* 23952 23953
+ 7784 1388
+ 7784 1390
* 23955 23956
+ 23954 23957
+ 6834 1395
+ 7307 1398
* 23959 23960
+ 7307 1402
+ 6834 1405
* 23962 23963
+ 23961 23964
+ 23958 23965
* 23951 23966
+ 7784 1411
* 23955 23953
* 23952 23956
+ 23969 23970
* 23962 23960
* 23959 23963
+ 23972 23973
+ 23971 23974
* 23968 23975
+ 23967 23976
+ 6834 1423
* 23952 23960
* 23955 23963
+ 23979 23980
* 23962 23953
* 23959 23956
+ 23982 23983
+ 23981 23984
+ 23985 23965
* 23978 23986
+ 7307 1435
* 23955 23960
* 23952 23963
+ 23989 23990
* 23959 23953
* 23962 23956
+ 23992 23993
+ 23991 23994
+ 23995 23974
* 23988 23996
+ 23987 23997
+ 23977 23998
+ 23999 1454
* 23968 23966
* 23951 23975
+ 24001 24002
* 23988 23986
* 23978 23996
+ 24004 24005
+ 24003 24006
+ 24007 1469
= 24000 24008
* 23951 23986
* 23968 23996
+ 24010 24011
* 23988 23966
* 23978 23975
+ 24013 24014
+ 24012 24015
+ 24016 23998
+ 24017 1487
* 23968 23986
* 23951 23996
+ 24019 24020
* 23978 23966
* 23988 23975
+ 24022 24023
+ 24021 24024
+ 24025 24006
+ 24026 1504
= 24018 24027
imp 24028 11
imp 24009 24029
imp 24030 11
imp 24031 11
imp 23950 24032
imp 24033 11
imp 24034 11
imp 1321 24035
imp 24036 11
imp 24037 11
imp 23929 24038
imp 24039 11
imp 24040 11
imp 1253 24041
imp 24042 11
imp 24043 11
imp 1229 24044
imp 24045 11
+ 23745 1543
+ 1535 24047
v n71
+ 24049 1555
+ 1550 24050
= 24048 24051
+ 22909 1566
+ 1560 24053
+ 23318 1575
+ 1570 24055
= 24054 24056
imp 24057 11
imp 24052 24058
imp 24059 11
+ 23745 1589
+ 1588 24061
+ 24049 1599
+ 1598 24063
= 24062 24064
+ 22909 1606
+ 1604 24066
+ 23318 1612
+ 1610 24068
= 24067 24069
imp 24070 11
imp 24065 24071
imp 24072 11
+ 23745 1626
+ 1625 24074
+ 24049 1636
+ 1635 24076
= 24075 24077
+ 22909 1643
+ 1641 24079
+ 23318 1649
+ 1647 24081
= 24080 24082
imp 24083 11
imp 24078 24084
imp 24085 11
imp 24086 2096
imp 24087 11
imp 24088 11
imp 24073 24089
imp 24090 11
imp 24091 11
imp 24060 24092
imp 24093 11
imp 24094 11
all 24095
imp 24096 11
imp 24097 11
all 24098
imp 24099 11
imp 24100 11
all 24101
imp 24102 11
imp 24103 11
all 24104
imp 24105 11
imp 24106 11
all 24107
imp 24108 11
imp 24109 11
all 24110
imp 24111 11
imp 24112 11
all 24113
imp 24114 11
imp 24115 11
all 24116
imp 24117 11
imp 24118 11
all 24119
imp 24120 11
imp 24121 11
all 24122
imp 24123 11
imp 24124 11
all 24125
imp 24126 11
imp 24127 11
all 24128
imp 24129 11
imp 24130 11
all 24131
imp 24132 11
imp 24133 11
all 24134
imp 24135 11
imp 24136 11
all 24137
imp 24138 11
imp 24139 11
all 24140
imp 24141 11
imp 24142 11
all 24143
imp 24144 11
imp 24145 11
all 24146
imp 24147 11
imp 24148 11
all 24149
imp 24150 11
imp 24151 11
all 24152
imp 24153 11
imp 24046 24154
imp 1208 24155
imp 1115 24156
imp 1094 24157
all 24158
all 24159
all 24160
all 24161
all 24162
all 24163
all 24164
all 24165
all 24166
all 24167
all 24168
all 24169
all 24170
all 24171
all 24172
all 24173
all 24174
all 24175
all 24176
+ 11615 1258
+ 12416 24178
+ 24179 384
+ 24180 1
+ 11609 1267
+ 12421 24182
+ 24183 393
+ 24184 18
= 24181 24185
+ 11598 1274
+ 24187 12427
+ 24188 24178
+ 24189 404
+ 24190 1
+ 11603 1284
+ 24192 12433
+ 24193 24182
+ 24194 414
+ 24195 1
= 24191 24196
imp 24197 11
imp 24186 24198
imp 24199 11
imp 24200 11
all 24201
imp 24202 11
imp 24203 11
all 24204
imp 24205 11
imp 24206 11
all 24207
imp 24208 11
imp 24209 11
all 24210
imp 24211 11
imp 24212 11
all 24213
imp 24214 11
imp 24215 11
all 24216
imp 24217 11
imp 24218 11
all 24219
imp 24220 11
imp 24221 11
all 24222
imp 24223 11
+ 10174 1328
+ 604 24225
+ 10654 1334
+ 608 24227
= 24226 24228
+ 9734 1348
+ 620 24230
= 1344 24231
imp 24232 11
imp 24229 24233
imp 24234 11
imp 24235 11
all 24236
imp 24237 11
imp 24238 11
all 24239
imp 24240 11
imp 24241 11
all 24242
imp 24243 11
imp 24244 11
all 24245
imp 24246 11
+ 8747 1373
+ 8747 1379
+ 8747 1385
* 24249 24250
+ 8251 1388
+ 8251 1390
* 24252 24253
+ 24251 24254
+ 7784 1398
* 1396 24256
+ 7784 1402
* 24258 1406
+ 24257 24259
+ 24255 24260
* 24248 24261
+ 8251 1411
* 24252 24250
* 24249 24253
+ 24264 24265
* 24258 24256
+ 24267 1417
+ 24266 24268
* 24263 24269
+ 24262 24270
* 24249 24256
* 24252 1406
+ 24272 24273
* 24258 24250
* 1396 24253
+ 24275 24276
+ 24274 24277
+ 24278 24260
* 1424 24279
+ 7784 1435
* 24252 24256
* 24249 1406
+ 24282 24283
* 1396 24250
* 24258 24253
+ 24285 24286
+ 24284 24287
+ 24288 24268
* 24281 24289
+ 24280 24290
+ 24271 24291
+ 24292 1454
* 24263 24261
* 24248 24269
+ 24294 24295
* 24281 24279
* 1424 24289
+ 24297 24298
+ 24296 24299
+ 24300 1469
= 24293 24301
* 24248 24279
* 24263 24289
+ 24303 24304
* 24281 24261
* 1424 24269
+ 24306 24307
+ 24305 24308
+ 24309 24291
+ 24310 1487
* 24263 24279
* 24248 24289
+ 24312 24313
* 1424 24261
* 24281 24269
+ 24315 24316
+ 24314 24317
+ 24318 24299
+ 24319 1504
= 24311 24320
imp 24321 11
imp 24302 24322
imp 24323 11
imp 24324 11
imp 24247 24325
imp 24326 11
imp 24327 11
imp 1321 24328
imp 24329 11
imp 24330 11
imp 24224 24331
imp 24332 11
imp 24333 11
imp 1253 24334
imp 24335 11
imp 24336 11
imp 1229 24337
imp 24338 11
+ 24049 1543
+ 1535 24340
v n72
+ 24342 1555
+ 1550 24343
= 24341 24344
+ 23745 1575
+ 1570 24346
= 1568 24347
imp 24348 11
imp 24345 24349
imp 24350 11
+ 24049 1589
+ 1588 24352
+ 24342 1599
+ 1598 24354
= 24353 24355
+ 23745 1612
+ 1610 24357
= 1608 24358
imp 24359 11
imp 24356 24360
imp 24361 11
+ 24049 1626
+ 1625 24363
+ 24342 1636
+ 1635 24365
= 24364 24366
+ 23745 1649
+ 1647 24368
= 1645 24369
imp 24370 11
imp 24367 24371
imp 24372 11
imp 24373 2096
imp 24374 11
imp 24375 11
imp 24362 24376
imp 24377 11
imp 24378 11
imp 24351 24379
imp 24380 11
imp 24381 11
all 24382
imp 24383 11
imp 24384 11
all 24385
imp 24386 11
imp 24387 11
all 24388
imp 24389 11
imp 24390 11
all 24391
imp 24392 11
imp 24393 11
all 24394
imp 24395 11
imp 24396 11
all 24397
imp 24398 11
imp 24399 11
all 24400
imp 24401 11
imp 24402 11
all 24403
imp 24404 11
imp 24405 11
all 24406
imp 24407 11
imp 24408 11
all 24409
imp 24410 11
imp 24411 11
all 24412
imp 24413 11
imp 24414 11
all 24415
imp 24416 11
imp 24417 11
all 24418
imp 24419 11
imp 24420 11
all 24421
imp 24422 11
imp 24423 11
all 24424
imp 24425 11
imp 24426 11
all 24427
imp 24428 11
imp 24429 11
all 24430
imp 24431 11
imp 24432 11
all 24433
imp 24434 11
imp 24435 11
all 24436
imp 24437 11
imp 24438 11
all 24439
imp 24440 11
imp 24339 24441
imp 1208 24442
imp 1115 24443
imp 1094 24444
all 24445
all 24446
all 24447
all 24448
all 24449
all 24450
all 24451
all 24452
all 24453
all 24454
all 24455
all 24456
all 24457
all 24458
all 24459
all 24460
all 24461
all 24462
all 24463
all 24464
+ 12846 1259
+ 24466 384
+ 24467 1
+ 12851 1268
+ 24469 393
+ 24470 18
= 24468 24471
+ 1275 12857
+ 24473 1259
+ 24474 404
+ 24475 1
+ 1285 12863
+ 24477 1268
+ 24478 414
+ 24479 1
= 24476 24480
imp 24481 11
imp 24472 24482
imp 24483 11
imp 24484 11
all 24485
imp 24486 11
imp 24487 11
all 24488
imp 24489 11
imp 24490 11
all 24491
imp 24492 11
imp 24493 11
all 24494
imp 24495 11
imp 24496 11
all 24497
imp 24498 11
imp 24499 11
all 24500
imp 24501 11
imp 24502 11
all 24503
imp 24504 11
imp 24505 11
all 24506
imp 24507 11
+ 10654 1328
+ 604 24509
+ 11122 1334
+ 608 24511
= 24510 24512
imp 24513 1352
imp 24514 11
imp 24515 11
all 24516
imp 24517 11
imp 24518 11
all 24519
imp 24520 11
imp 24521 11
all 24522
imp 24523 11
imp 24524 11
all 24525
imp 24526 11
+ 9240 1373
+ 9240 1379
+ 9240 1385
* 24529 24530
+ 8747 1388
+ 8747 1390
* 24532 24533
+ 24531 24534
+ 24535 1408
* 24528 24536
+ 8747 1411
* 24532 24530
* 24529 24533
+ 24539 24540
+ 24541 1418
* 24538 24542
+ 24537 24543
* 24529 1399
* 24532 1406
+ 24545 24546
* 1403 24530
* 1396 24533
+ 24548 24549
+ 24547 24550
+ 24551 1408
* 1424 24552
* 24532 1399
* 24529 1406
+ 24554 24555
* 1396 24530
* 1403 24533
+ 24557 24558
+ 24556 24559
+ 24560 1418
* 1436 24561
+ 24553 24562
+ 24544 24563
+ 24564 1454
* 24538 24536
* 24528 24542
+ 24566 24567
* 1436 24552
* 1424 24561
+ 24569 24570
+ 24568 24571
+ 24572 1469
= 24565 24573
* 24528 24552
* 24538 24561
+ 24575 24576
* 1436 24536
* 1424 24542
+ 24578 24579
+ 24577 24580
+ 24581 24563
+ 24582 1487
* 24538 24552
* 24528 24561
+ 24584 24585
* 1424 24536
* 1436 24542
+ 24587 24588
+ 24586 24589
+ 24590 24571
+ 24591 1504
= 24583 24592
imp 24593 11
imp 24574 24594
imp 24595 11
imp 24596 11
imp 24527 24597
imp 24598 11
imp 24599 11
imp 1321 24600
imp 24601 11
imp 24602 11
imp 24508 24603
imp 24604 11
imp 24605 11
imp 1253 24606
imp 24607 11
imp 24608 11
imp 1229 24609
imp 24610 11
+ 24342 1543
+ 1535 24612
v n73
+ 24614 1555
+ 1550 24615
= 24613 24616
imp 24617 1579
imp 24618 11
+ 24342 1589
+ 1588 24620
+ 24614 1599
+ 1598 24622
= 24621 24623
imp 24624 1616
imp 24625 11
+ 24342 1626
+ 1625 24627
+ 24614 1636
+ 1635 24629
= 24628 24630
imp 24631 1653
imp 24632 11
imp 24633 2096
imp 24634 11
imp 24635 11
imp 24626 24636
imp 24637 11
imp 24638 11
imp 24619 24639
imp 24640 11
imp 24641 11
all 24642
imp 24643 11
imp 24644 11
all 24645
imp 24646 11
imp 24647 11
all 24648
imp 24649 11
imp 24650 11
all 24651
imp 24652 11
imp 24653 11
all 24654
imp 24655 11
imp 24656 11
all 24657
imp 24658 11
imp 24659 11
all 24660
imp 24661 11
imp 24662 11
all 24663
imp 24664 11
imp 24665 11
all 24666
imp 24667 11
imp 24668 11
all 24669
imp 24670 11
imp 24671 11
all 24672
imp 24673 11
imp 24674 11
all 24675
imp 24676 11
imp 24677 11
all 24678
imp 24679 11
imp 24680 11
all 24681
imp 24682 11
imp 24683 11
all 24684
imp 24685 11
imp 24686 11
all 24687
imp 24688 11
imp 24689 11
all 24690
imp 24691 11
imp 24692 11
all 24693
imp 24694 11
imp 24695 11
all 24696
imp 24697 11
imp 24698 11
all 24699
imp 24700 11
imp 24611 24701
imp 1208 24702
imp 1115 24703
imp 1094 24704
all 24705
all 24706
all 24707
all 24708
all 24709
all 24710
all 24711
all 24712
all 24713
all 24714
all 24715
all 24716
all 24717
all 24718
all 24719
all 24720
all 24721
all 24722
all 24723
all 24724
all 24725
+ 13287 1255
+ 24727 1259
+ 24728 384
+ 24729 1
+ 13292 1264
+ 24731 1268
+ 24732 393
+ 24733 18
= 24730 24734
+ 13298 1277
+ 1275 24736
+ 24737 1259
+ 24738 404
+ 24739 1
+ 13304 1287
+ 1285 24741
+ 24742 1268
+ 24743 414
+ 24744 1
= 24740 24745
imp 24746 11
imp 24735 24747
imp 24748 11
imp 24749 11
all 24750
imp 24751 11
imp 24752 11
all 24753
imp 24754 11
imp 24755 11
all 24756
imp 24757 11
imp 24758 11
all 24759
imp 24760 11
imp 24761 11
all 24762
imp 24763 11
imp 24764 11
all 24765
imp 24766 11
imp 24767 11
all 24768
imp 24769 11
imp 24770 11
all 24771
imp 24772 11
+ 11597 1334
+ 608 24774
= 1330 24775
imp 24776 1352
imp 24777 11
imp 24778 11
all 24779
imp 24780 11
imp 24781 11
all 24782
imp 24783 11
imp 24784 11
all 24785
imp 24786 11
imp 24787 11
all 24788
imp 24789 11
+ 9734 1373
+ 9734 1379
+ 9734 1385
* 24792 24793
+ 24794 1392
+ 24795 1408
* 24791 24796
* 1389 24793
* 24792 1391
+ 24798 24799
+ 24800 1418
* 1412 24801
+ 24797 24802
* 24792 1399
+ 24804 1426
* 1403 24793
+ 24806 1429
+ 24805 24807
+ 24808 1408
* 1424 24809
* 24792 1406
+ 1437 24811
* 1396 24793
+ 24813 1441
+ 24812 24814
+ 24815 1418
* 1436 24816
+ 24810 24817
+ 24803 24818
+ 24819 1454
* 1412 24796
* 24791 24801
+ 24821 24822
* 1436 24809
* 1424 24816
+ 24824 24825
+ 24823 24826
+ 24827 1469
= 24820 24828
* 24791 24809
* 1412 24816
+ 24830 24831
* 1436 24796
* 1424 24801
+ 24833 24834
+ 24832 24835
+ 24836 24818
+ 24837 1487
* 1412 24809
* 24791 24816
+ 24839 24840
* 1424 24796
* 1436 24801
+ 24842 24843
+ 24841 24844
+ 24845 24826
+ 24846 1504
= 24838 24847
imp 24848 11
imp 24829 24849
imp 24850 11
imp 24851 11
imp 24790 24852
imp 24853 11
imp 24854 11
imp 1321 24855
imp 24856 11
imp 24857 11
imp 24773 24858
imp 24859 11
imp 24860 11
imp 1253 24861
imp 24862 11
imp 24863 11
imp 1229 24864
imp 24865 11
v n74
+ 24867 1555
+ 1550 24868
= 1545 24869
imp 24870 1579
imp 24871 11
+ 24867 1599
+ 1598 24873
= 1591 24874
imp 24875 1616
imp 24876 11
+ 24867 1636
+ 1635 24878
= 1628 24879
imp 24880 1653
imp 24881 11
imp 24882 2096
imp 24883 11
imp 24884 11
imp 24877 24885
imp 24886 11
imp 24887 11
imp 24872 24888
imp 24889 11
imp 24890 11
all 24891
imp 24892 11
imp 24893 11
all 24894
imp 24895 11
imp 24896 11
all 24897
imp 24898 11
imp 24899 11
all 24900
imp 24901 11
imp 24902 11
all 24903
imp 24904 11
imp 24905 11
all 24906
imp 24907 11
imp 24908 11
all 24909
imp 24910 11
imp 24911 11
all 24912
imp 24913 11
imp 24914 11
all 24915
imp 24916 11
imp 24917 11
all 24918
imp 24919 11
imp 24920 11
all 24921
imp 24922 11
imp 24923 11
all 24924
imp 24925 11
imp 24926 11
all 24927
imp 24928 11
imp 24929 11
all 24930
imp 24931 11
imp 24932 11
all 24933
imp 24934 11
imp 24935 11
all 24936
imp 24937 11
imp 24938 11
all 24939
imp 24940 11
imp 24941 11
all 24942
imp 24943 11
imp 24944 11
all 24945
imp 24946 11
imp 24947 11
all 24948
imp 24949 11
imp 24866 24950
imp 1208 24951
imp 1115 24952
imp 1094 24953
all 24954
all 24955
all 24956
all 24957
all 24958
all 24959
all 24960
all 24961
all 24962
all 24963
all 24964
all 24965
all 24966
all 24967
all 24968
all 24969
all 24970
all 24971
all 24972
all 24973
all 24974
all 24975
mp 2192 14896 14896
spec 2191 37 24977
spec 24976 28 24978
spec 24726 46 24979
spec 24465 42 24980
spec 24177 16 24981
spec 23892 19 24982
spec 23464 22 24983
spec 23056 24 24984
spec 22630 93 24985
spec 22353 91 24986
spec 21881 98 24987
spec 21418 96 24988
spec 20933 0 24989
spec 20586 3 24990
spec 20110 6 24991
spec 19646 8 24992
spec 19160 394 24993
spec 18753 385 24994
spec 18314 415 24995
spec 17885 405 24996
spec 17450 116 24997
spec 17080 119 24998
spec 16642 126 24999
spec 16212 123 25000
mp 4116 25001 14896
mp 4224 25002 14896
mp 435 25003 14896
mp 1042 25004 14896
+ 1535 24225
+ 1550 24227
= 25006 25007
+ 9240 1342
+ 1560 25009
+ 1570 24230
= 25010 25011
imp 25012 11
imp 25008 25013
imp 25014 11
+ 10174 14940
+ 1588 25016
+ 10654 14943
+ 1598 25018
= 25017 25019
+ 9240 14948
+ 1604 25021
+ 9734 14952
+ 1610 25023
= 25022 25024
imp 25025 11
imp 25020 25026
imp 25027 11
+ 10174 14959
+ 1625 25029
+ 10654 14962
+ 1635 25031
= 25030 25032
+ 9240 14967
+ 1641 25034
+ 9734 14971
+ 1647 25036
= 25035 25037
imp 25038 11
imp 25033 25039
imp 25040 11
imp 25041 17809
imp 25042 11
imp 25043 11
imp 25028 25044
imp 25045 11
imp 25046 11
imp 25015 25047
imp 25048 11
imp 25049 11
all 25050
imp 25051 11
imp 25052 11
all 25053
imp 25054 11
imp 25055 11
all 25056
imp 25057 11
imp 25058 11
all 25059
imp 25060 11
imp 25061 11
all 25062
imp 25063 11
imp 25064 11
all 25065
imp 25066 11
imp 25067 11
all 25068
imp 25069 11
imp 25070 11
all 25071
imp 25072 11
imp 25073 11
all 25074
imp 25075 11
imp 25076 11
all 25077
imp 25078 11
imp 25079 11
all 25080
imp 25081 11
imp 25082 11
all 25083
imp 25084 11
imp 25085 11
all 25086
imp 25087 11
imp 25088 11
all 25089
imp 25090 11
imp 25091 11
all 25092
imp 25093 11
imp 25094 11
all 25095
imp 25096 11
imp 25097 11
all 25098
imp 25099 11
imp 25100 11
all 25101
imp 25102 11
imp 25103 11
all 25104
imp 25105 11
imp 25106 11
all 25107
imp 25108 11
imp 25109 11
all 25110
imp 25111 11
imp 25112 11
all 25113
imp 25114 11
imp 25115 11
all 25116
imp 25117 11
imp 25118 11
all 25119
imp 25120 11
+ 1535 24509
+ 1550 24511
= 25122 25123
+ 9734 1342
+ 1560 25125
+ 10174 1348
+ 1570 25127
= 25126 25128
imp 25129 11
imp 25124 25130
imp 25131 11
+ 10654 14940
+ 1588 25133
+ 11122 14943
+ 1598 25135
= 25134 25136
+ 9734 14948
+ 1604 25138
+ 10174 14952
+ 1610 25140
= 25139 25141
imp 25142 11
imp 25137 25143
imp 25144 11
+ 10654 14959
+ 1625 25146
+ 11122 14962
+ 1635 25148
= 25147 25149
+ 9734 14967
+ 1641 25151
+ 10174 14971
+ 1647 25153
= 25152 25154
imp 25155 11
imp 25150 25156
imp 25157 11
imp 25158 18237
imp 25159 11
imp 25160 11
imp 25145 25161
imp 25162 11
imp 25163 11
imp 25132 25164
imp 25165 11
imp 25166 11
all 25167
imp 25168 11
imp 25169 11
all 25170
imp 25171 11
imp 25172 11
all 25173
imp 25174 11
imp 25175 11
all 25176
imp 25177 11
imp 25178 11
all 25179
imp 25180 11
imp 25181 11
all 25182
imp 25183 11
imp 25184 11
all 25185
imp 25186 11
imp 25187 11
all 25188
imp 25189 11
imp 25190 11
all 25191
imp 25192 11
imp 25193 11
all 25194
imp 25195 11
imp 25196 11
all 25197
imp 25198 11
imp 25199 11
all 25200
imp 25201 11
imp 25202 11
all 25203
imp 25204 11
imp 25205 11
all 25206
imp 25207 11
imp 25208 11
all 25209
imp 25210 11
imp 25211 11
all 25212
imp 25213 11
imp 25214 11
all 25215
imp 25216 11
imp 25217 11
all 25218
imp 25219 11
imp 25220 11
all 25221
imp 25222 11
imp 25223 11
all 25224
imp 25225 11
imp 25226 11
all 25227
imp 25228 11
imp 25229 11
all 25230
imp 25231 11
imp 25232 11
all 25233
imp 25234 11
imp 25235 11
all 25236
imp 25237 11
+ 11122 1328
+ 1535 25239
+ 1550 24774
= 25240 25241
+ 10174 1342
+ 1560 25243
+ 10654 1348
+ 1570 25245
= 25244 25246
imp 25247 11
imp 25242 25248
imp 25249 11
+ 11122 14940
+ 1588 25251
+ 11597 14943
+ 1598 25253
= 25252 25254
+ 10174 14948
+ 1604 25256
+ 10654 14952
+ 1610 25258
= 25257 25259
imp 25260 11
imp 25255 25261
imp 25262 11
+ 11122 14959
+ 1625 25264
+ 11597 14962
+ 1635 25266
= 25265 25267
+ 10174 14967
+ 1641 25269
+ 10654 14971
+ 1647 25271
= 25270 25272
imp 25273 11
imp 25268 25274
imp 25275 11
imp 25276 18675
imp 25277 11
imp 25278 11
imp 25263 25279
imp 25280 11
imp 25281 11
imp 25250 25282
imp 25283 11
imp 25284 11
all 25285
imp 25286 11
imp 25287 11
all 25288
imp 25289 11
imp 25290 11
all 25291
imp 25292 11
imp 25293 11
all 25294
imp 25295 11
imp 25296 11
all 25297
imp 25298 11
imp 25299 11
all 25300
imp 25301 11
imp 25302 11
all 25303
imp 25304 11
imp 25305 11
all 25306
imp 25307 11
imp 25308 11
all 25309
imp 25310 11
imp 25311 11
all 25312
imp 25313 11
imp 25314 11
all 25315
imp 25316 11
imp 25317 11
all 25318
imp 25319 11
imp 25320 11
all 25321
imp 25322 11
imp 25323 11
all 25324
imp 25325 11
imp 25326 11
all 25327
imp 25328 11
imp 25329 11
all 25330
imp 25331 11
imp 25332 11
all 25333
imp 25334 11
imp 25335 11
all 25336
imp 25337 11
imp 25338 11
all 25339
imp 25340 11
imp 25341 11
all 25342
imp 25343 11
imp 25344 11
all 25345
imp 25346 11
imp 25347 11
all 25348
imp 25349 11
imp 25350 11
all 25351
imp 25352 11
imp 25353 11
all 25354
imp 25355 11
+ 11597 1328
+ 1535 25357
+ 11973 1334
+ 1550 25359
= 25358 25360
+ 10654 1342
+ 1560 25362
+ 11122 1348
+ 1570 25364
= 25363 25365
imp 25366 11
imp 25361 25367
imp 25368 11
+ 11597 14940
+ 1588 25370
+ 11973 14943
+ 1598 25372
= 25371 25373
+ 10654 14948
+ 1604 25375
+ 11122 14952
+ 1610 25377
= 25376 25378
imp 25379 11
imp 25374 25380
imp 25381 11
+ 11597 14959
+ 1625 25383
+ 11973 14962
+ 1635 25385
= 25384 25386
+ 10654 14967
+ 1641 25388
+ 11122 14971
+ 1647 25390
= 25389 25391
imp 25392 11
imp 25387 25393
imp 25394 11
imp 25395 19081
imp 25396 11
imp 25397 11
imp 25382 25398
imp 25399 11
imp 25400 11
imp 25369 25401
imp 25402 11
imp 25403 11
all 25404
imp 25405 11
imp 25406 11
all 25407
imp 25408 11
imp 25409 11
all 25410
imp 25411 11
imp 25412 11
all 25413
imp 25414 11
imp 25415 11
all 25416
imp 25417 11
imp 25418 11
all 25419
imp 25420 11
imp 25421 11
all 25422
imp 25423 11
imp 25424 11
all 25425
imp 25426 11
imp 25427 11
all 25428
imp 25429 11
imp 25430 11
all 25431
imp 25432 11
imp 25433 11
all 25434
imp 25435 11
imp 25436 11
all 25437
imp 25438 11
imp 25439 11
all 25440
imp 25441 11
imp 25442 11
all 25443
imp 25444 11
imp 25445 11
all 25446
imp 25447 11
imp 25448 11
all 25449
imp 25450 11
imp 25451 11
all 25452
imp 25453 11
imp 25454 11
all 25455
imp 25456 11
imp 25457 11
all 25458
imp 25459 11
imp 25460 11
all 25461
imp 25462 11
imp 25463 11
all 25464
imp 25465 11
imp 25466 11
all 25467
imp 25468 11
imp 25469 11
all 25470
imp 25471 11
imp 25472 11
all 25473
imp 25474 11
+ 11973 1328
+ 1535 25476
+ 12414 1334
+ 1550 25478
= 25477 25479
+ 11122 1342
+ 1560 25481
+ 11597 1348
+ 1570 25483
= 25482 25484
imp 25485 11
imp 25480 25486
imp 25487 11
+ 11973 14940
+ 1588 25489
+ 12414 14943
+ 1598 25491
= 25490 25492
+ 11122 14948
+ 1604 25494
+ 11597 14952
+ 1610 25496
= 25495 25497
imp 25498 11
imp 25493 25499
imp 25500 11
+ 11973 14959
+ 1625 25502
+ 12414 14962
+ 1635 25504
= 25503 25505
+ 11122 14967
+ 1641 25507
+ 11597 14971
+ 1647 25509
= 25508 25510
imp 25511 11
imp 25506 25512
imp 25513 11
+ 19532 18659
+ 1778 25515
+ 19537 18654
+ 1793 25517
= 25516 25518
+ 19543 18645
+ 25520 18659
+ 1810 25521
+ 19549 18649
+ 25523 18654
+ 1827 25524
= 25522 25525
imp 25526 11
imp 25519 25527
imp 25528 11
imp 25529 2087
imp 25530 11
imp 25531 11
imp 1741 25532
imp 25533 11
imp 25534 11
imp 19530 25535
imp 25536 11
imp 25537 11
imp 25514 25538
imp 25539 11
imp 25540 11
imp 25501 25541
imp 25542 11
imp 25543 11
imp 25488 25544
imp 25545 11
imp 25546 11
all 25547
imp 25548 11
imp 25549 11
all 25550
imp 25551 11
imp 25552 11
all 25553
imp 25554 11
imp 25555 11
all 25556
imp 25557 11
imp 25558 11
all 25559
imp 25560 11
imp 25561 11
all 25562
imp 25563 11
imp 25564 11
all 25565
imp 25566 11
imp 25567 11
all 25568
imp 25569 11
imp 25570 11
all 25571
imp 25572 11
imp 25573 11
all 25574
imp 25575 11
imp 25576 11
all 25577
imp 25578 11
imp 25579 11
all 25580
imp 25581 11
imp 25582 11
all 25583
imp 25584 11
imp 25585 11
all 25586
imp 25587 11
imp 25588 11
all 25589
imp 25590 11
imp 25591 11
all 25592
imp 25593 11
imp 25594 11
all 25595
imp 25596 11
imp 25597 11
all 25598
imp 25599 11
imp 25600 11
all 25601
imp 25602 11
imp 25603 11
all 25604
imp 25605 11
imp 25606 11
all 25607
imp 25608 11
imp 25609 11
all 25610
imp 25611 11
imp 25612 11
all 25613
imp 25614 11
imp 25615 11
all 25616
imp 25617 11
+ 12414 1328
+ 1535 25619
+ 12844 1334
+ 1550 25621
= 25620 25622
+ 11597 1342
+ 1560 25624
+ 11973 1348
+ 1570 25626
= 25625 25627
imp 25628 11
imp 25623 25629
imp 25630 11
+ 12414 14940
+ 1588 25632
+ 12844 14943
+ 1598 25634
= 25633 25635
+ 11597 14948
+ 1604 25637
+ 11973 14952
+ 1610 25639
= 25638 25640
imp 25641 11
imp 25636 25642
imp 25643 11
+ 12414 14959
+ 1625 25645
+ 12844 14962
+ 1635 25647
= 25646 25648
+ 11597 14967
+ 1641 25650
+ 11973 14971
+ 1647 25652
= 25651 25653
imp 25654 11
imp 25649 25655
imp 25656 11
+ 19999 19065
+ 1778 25658
+ 20003 19060
+ 1793 25660
= 25659 25661
+ 20008 19051
+ 25663 19065
+ 1810 25664
+ 20013 19055
+ 25666 19060
+ 1827 25667
= 25665 25668
imp 25669 11
imp 25662 25670
imp 25671 11
imp 25672 2087
imp 25673 11
imp 25674 11
imp 1741 25675
imp 25676 11
imp 25677 11
imp 19997 25678
imp 25679 11
imp 25680 11
imp 25657 25681
imp 25682 11
imp 25683 11
imp 25644 25684
imp 25685 11
imp 25686 11
imp 25631 25687
imp 25688 11
imp 25689 11
all 25690
imp 25691 11
imp 25692 11
all 25693
imp 25694 11
imp 25695 11
all 25696
imp 25697 11
imp 25698 11
all 25699
imp 25700 11
imp 25701 11
all 25702
imp 25703 11
imp 25704 11
all 25705
imp 25706 11
imp 25707 11
all 25708
imp 25709 11
imp 25710 11
all 25711
imp 25712 11
imp 25713 11
all 25714
imp 25715 11
imp 25716 11
all 25717
imp 25718 11
imp 25719 11
all 25720
imp 25721 11
imp 25722 11
all 25723
imp 25724 11
imp 25725 11
all 25726
imp 25727 11
imp 25728 11
all 25729
imp 25730 11
imp 25731 11
all 25732
imp 25733 11
imp 25734 11
all 25735
imp 25736 11
imp 25737 11
all 25738
imp 25739 11
imp 25740 11
all 25741
imp 25742 11
imp 25743 11
all 25744
imp 25745 11
imp 25746 11
all 25747
imp 25748 11
imp 25749 11
all 25750
imp 25751 11
imp 25752 11
all 25753
imp 25754 11
imp 25755 11
all 25756
imp 25757 11
imp 25758 11
all 25759
imp 25760 11
+ 12844 1328
+ 1535 25762
+ 13286 1334
+ 1550 25764
= 25763 25765
+ 11973 1342
+ 1560 25767
+ 12414 1348
+ 1570 25769
= 25768 25770
imp 25771 11
imp 25766 25772
imp 25773 11
+ 12844 14940
+ 1588 25775
+ 13286 14943
+ 1598 25777
= 25776 25778
+ 11973 14948
+ 1604 25780
+ 12414 14952
+ 1610 25782
= 25781 25783
imp 25784 11
imp 25779 25785
imp 25786 11
+ 12844 14959
+ 1625 25788
+ 13286 14962
+ 1635 25790
= 25789 25791
+ 11973 14967
+ 1641 25793
+ 12414 14971
+ 1647 25795
= 25794 25796
imp 25797 11
imp 25792 25798
imp 25799 11
+ 20002 20473
+ 25801 19549
+ 1778 25802
+ 20477 19998
+ 25804 19543
+ 1793 25805
= 25803 25806
+ 20012 20482
+ 25808 19532
+ 25809 19549
+ 1810 25810
+ 20487 20007
+ 25812 19537
+ 25813 19543
+ 1827 25814
= 25811 25815
imp 25816 11
imp 25807 25817
imp 25818 11
imp 25819 2087
imp 25820 11
imp 25821 11
imp 1741 25822
imp 25823 11
imp 25824 11
imp 20472 25825
imp 25826 11
imp 25827 11
imp 25800 25828
imp 25829 11
imp 25830 11
imp 25787 25831
imp 25832 11
imp 25833 11
imp 25774 25834
imp 25835 11
imp 25836 11
all 25837
imp 25838 11
imp 25839 11
all 25840
imp 25841 11
imp 25842 11
all 25843
imp 25844 11
imp 25845 11
all 25846
imp 25847 11
imp 25848 11
all 25849
imp 25850 11
imp 25851 11
all 25852
imp 25853 11
imp 25854 11
all 25855
imp 25856 11
imp 25857 11
all 25858
imp 25859 11
imp 25860 11
all 25861
imp 25862 11
imp 25863 11
all 25864
imp 25865 11
imp 25866 11
all 25867
imp 25868 11
imp 25869 11
all 25870
imp 25871 11
imp 25872 11
all 25873
imp 25874 11
imp 25875 11
all 25876
imp 25877 11
imp 25878 11
all 25879
imp 25880 11
imp 25881 11
all 25882
imp 25883 11
imp 25884 11
all 25885
imp 25886 11
imp 25887 11
all 25888
imp 25889 11
imp 25890 11
all 25891
imp 25892 11
imp 25893 11
all 25894
imp 25895 11
imp 25896 11
all 25897
imp 25898 11
imp 25899 11
all 25900
imp 25901 11
imp 25902 11
all 25903
imp 25904 11
imp 25905 11
all 25906
imp 25907 11
+ 13286 1328
+ 1535 25909
+ 13639 1334
+ 1550 25911
= 25910 25912
+ 12414 1342
+ 1560 25914
+ 12844 1348
+ 1570 25916
= 25915 25917
imp 25918 11
imp 25913 25919
imp 25920 11
+ 13286 14940
+ 1588 25922
+ 13639 14943
+ 1598 25924
= 25923 25925
+ 12414 14948
+ 1604 25927
+ 12844 14952
+ 1610 25929
= 25928 25930
imp 25931 11
imp 25926 25932
imp 25933 11
+ 13286 14959
+ 1625 25935
+ 13639 14962
+ 1635 25937
= 25936 25938
+ 12414 14967
+ 1641 25940
+ 12844 14971
+ 1647 25942
= 25941 25943
imp 25944 11
imp 25939 25945
imp 25946 11
* 8251 19
+ 20477 25948
+ 25949 20013
+ 1778 25950
* 8251 16
+ 25952 20473
+ 25953 20008
+ 1793 25954
= 25951 25955
* 8251 24
+ 20487 25957
+ 25958 19999
+ 25959 20013
+ 1810 25960
* 8251 22
+ 25962 20482
+ 25963 20003
+ 25964 20008
+ 1827 25965
= 25961 25966
imp 25967 11
imp 25956 25968
imp 25969 11
imp 25970 2087
imp 25971 11
imp 25972 11
imp 1741 25973
imp 25974 11
imp 25975 11
imp 20847 25976
imp 25977 11
imp 25978 11
imp 25947 25979
imp 25980 11
imp 25981 11
imp 25934 25982
imp 25983 11
imp 25984 11
imp 25921 25985
imp 25986 11
imp 25987 11
all 25988
imp 25989 11
imp 25990 11
all 25991
imp 25992 11
imp 25993 11
all 25994
imp 25995 11
imp 25996 11
all 25997
imp 25998 11
imp 25999 11
all 26000
imp 26001 11
imp 26002 11
all 26003
imp 26004 11
imp 26005 11
all 26006
imp 26007 11
imp 26008 11
all 26009
imp 26010 11
imp 26011 11
all 26012
imp 26013 11
imp 26014 11
all 26015
imp 26016 11
imp 26017 11
all 26018
imp 26019 11
imp 26020 11
all 26021
imp 26022 11
imp 26023 11
all 26024
imp 26025 11
imp 26026 11
all 26027
imp 26028 11
imp 26029 11
all 26030
imp 26031 11
imp 26032 11
all 26033
imp 26034 11
imp 26035 11
all 26036
imp 26037 11
imp 26038 11
all 26039
imp 26040 11
imp 26041 11
all 26042
imp 26043 11
imp 26044 11
all 26045
imp 26046 11
imp 26047 11
all 26048
imp 26049 11
imp 26050 11
all 26051
imp 26052 11
imp 26053 11
all 26054
imp 26055 11
imp 26056 11
all 26057
imp 26058 11
+ 13639 1328
+ 1535 26060
+ 14012 1334
+ 1550 26062
= 26061 26063
+ 12844 1342
+ 1560 26065
+ 13286 1348
+ 1570 26067
= 26066 26068
imp 26069 11
imp 26064 26070
imp 26071 11
+ 13639 14940
+ 1588 26073
+ 14012 14943
+ 1598 26075
= 26074 26076
+ 12844 14948
+ 1604 26078
+ 13286 14952
+ 1610 26080
= 26079 26081
imp 26082 11
imp 26077 26083
imp 26084 11
+ 13639 14959
+ 1625 26086
+ 14012 14962
+ 1635 26088
= 26087 26089
+ 12844 14967
+ 1641 26091
+ 13286 14971
+ 1647 26093
= 26092 26094
imp 26095 11
imp 26090 26096
imp 26097 11
+ 1668 9240
= 26099 21327
imp 26100 11
imp 21326 26101
imp 26102 11
* 8747 19
+ 25952 26104
+ 26105 25812
+ 1778 26106
* 8747 16
+ 26108 25948
+ 26109 25808
+ 1793 26110
= 26107 26111
* 8747 24
+ 25962 26113
+ 26114 25801
+ 26115 25812
+ 1810 26116
* 8747 22
+ 26118 25957
+ 26119 25804
+ 26120 25808
+ 1827 26121
= 26117 26122
imp 26123 11
imp 26112 26124
imp 26125 11
imp 26126 2087
imp 26127 11
imp 26128 11
imp 1741 26129
imp 26130 11
imp 26131 11
imp 26103 26132
imp 26133 11
imp 26134 11
imp 26098 26135
imp 26136 11
imp 26137 11
imp 26085 26138
imp 26139 11
imp 26140 11
imp 26072 26141
imp 26142 11
imp 26143 11
all 26144
imp 26145 11
imp 26146 11
all 26147
imp 26148 11
imp 26149 11
all 26150
imp 26151 11
imp 26152 11
all 26153
imp 26154 11
imp 26155 11
all 26156
imp 26157 11
imp 26158 11
all 26159
imp 26160 11
imp 26161 11
all 26162
imp 26163 11
imp 26164 11
all 26165
imp 26166 11
imp 26167 11
all 26168
imp 26169 11
imp 26170 11
all 26171
imp 26172 11
imp 26173 11
all 26174
imp 26175 11
imp 26176 11
all 26177
imp 26178 11
imp 26179 11
all 26180
imp 26181 11
imp 26182 11
all 26183
imp 26184 11
imp 26185 11
all 26186
imp 26187 11
imp 26188 11
all 26189
imp 26190 11
imp 26191 11
all 26192
imp 26193 11
imp 26194 11
all 26195
imp 26196 11
imp 26197 11
all 26198
imp 26199 11
imp 26200 11
all 26201
imp 26202 11
imp 26203 11
all 26204
imp 26205 11
imp 26206 11
all 26207
imp 26208 11
imp 26209 11
all 26210
imp 26211 11
imp 26212 11
all 26213
imp 26214 11
+ 14012 1328
+ 1535 26216
+ 14369 1334
+ 1550 26218
= 26217 26219
+ 13286 1342
+ 1560 26221
+ 13639 1348
+ 1570 26223
= 26222 26224
imp 26225 11
imp 26220 26226
imp 26227 11
+ 14012 14940
+ 1588 26229
+ 14369 14943
+ 1598 26231
= 26230 26232
+ 13286 14948
+ 1604 26234
+ 13639 14952
+ 1610 26236
= 26235 26237
imp 26238 11
imp 26233 26239
imp 26240 11
+ 14012 14959
+ 1625 26242
+ 14369 14962
+ 1635 26244
= 26243 26245
+ 13286 14967
+ 1641 26247
+ 13639 14971
+ 1647 26249
= 26248 26250
imp 26251 11
imp 26246 26252
imp 26253 11
+ 1668 9734
+ 1673 10174
= 26255 26256
imp 26257 11
imp 21791 26258
imp 26259 11
* 9240 19
+ 26108 26261
+ 26262 25963
+ 1778 26263
* 9240 16
+ 26265 26104
+ 26266 25958
+ 1793 26267
= 26264 26268
* 9240 24
+ 26118 26270
+ 26271 25949
+ 26272 25963
+ 1810 26273
* 9240 22
+ 26275 26113
+ 26276 25953
+ 26277 25958
+ 1827 26278
= 26274 26279
imp 26280 11
imp 26269 26281
imp 26282 11
imp 26283 2087
imp 26284 11
imp 26285 11
imp 1741 26286
imp 26287 11
imp 26288 11
imp 26260 26289
imp 26290 11
imp 26291 11
imp 26254 26292
imp 26293 11
imp 26294 11
imp 26241 26295
imp 26296 11
imp 26297 11
imp 26228 26298
imp 26299 11
imp 26300 11
all 26301
imp 26302 11
imp 26303 11
all 26304
imp 26305 11
imp 26306 11
all 26307
imp 26308 11
imp 26309 11
all 26310
imp 26311 11
imp 26312 11
all 26313
imp 26314 11
imp 26315 11
all 26316
imp 26317 11
imp 26318 11
all 26319
imp 26320 11
imp 26321 11
all 26322
imp 26323 11
imp 26324 11
all 26325
imp 26326 11
imp 26327 11
all 26328
imp 26329 11
imp 26330 11
all 26331
imp 26332 11
imp 26333 11
all 26334
imp 26335 11
imp 26336 11
all 26337
imp 26338 11
imp 26339 11
all 26340
imp 26341 11
imp 26342 11
all 26343
imp 26344 11
imp 26345 11
all 26346
imp 26347 11
imp 26348 11
all 26349
imp 26350 11
imp 26351 11
all 26352
imp 26353 11
imp 26354 11
all 26355
imp 26356 11
imp 26357 11
all 26358
imp 26359 11
imp 26360 11
all 26361
imp 26362 11
imp 26363 11
all 26364
imp 26365 11
imp 26366 11
all 26367
imp 26368 11
imp 26369 11
all 26370
imp 26371 11
+ 14369 1328
+ 1535 26373
+ 14712 1334
+ 1550 26375
= 26374 26376
+ 13639 1342
+ 1560 26378
+ 14012 1348
+ 1570 26380
= 26379 26381
imp 26382 11
imp 26377 26383
imp 26384 11
+ 14369 14940
+ 1588 26386
+ 14712 14943
+ 1598 26388
= 26387 26389
+ 13639 14948
+ 1604 26391
+ 14012 14952
+ 1610 26393
= 26392 26394
imp 26395 11
imp 26390 26396
imp 26397 11
+ 14369 14959
+ 1625 26399
+ 14712 14962
+ 1635 26401
= 26400 26402
+ 13639 14967
+ 1641 26404
+ 14012 14971
+ 1647 26406
= 26405 26407
imp 26408 11
imp 26403 26409
imp 26410 11
+ 1658 11122
= 26412 22261
+ 1668 10174
+ 1673 10654
= 26414 26415
imp 26416 11
imp 26413 26417
imp 26418 11
* 9734 19
+ 26265 26420
+ 26421 26119
+ 1778 26422
* 9734 16
+ 26424 26261
+ 26425 26114
+ 1793 26426
= 26423 26427
* 9734 24
+ 26275 26429
+ 26430 26105
+ 26431 26119
+ 1810 26432
* 9734 22
+ 26434 26270
+ 26435 26109
+ 26436 26114
+ 1827 26437
= 26433 26438
imp 26439 11
imp 26428 26440
imp 26441 11
imp 26442 2087
imp 26443 11
imp 26444 11
imp 1741 26445
imp 26446 11
imp 26447 11
imp 26419 26448
imp 26449 11
imp 26450 11
imp 26411 26451
imp 26452 11
imp 26453 11
imp 26398 26454
imp 26455 11
imp 26456 11
imp 26385 26457
imp 26458 11
imp 26459 11
all 26460
imp 26461 11
imp 26462 11
all 26463
imp 26464 11
imp 26465 11
all 26466
imp 26467 11
imp 26468 11
all 26469
imp 26470 11
imp 26471 11
all 26472
imp 26473 11
imp 26474 11
all 26475
imp 26476 11
imp 26477 11
all 26478
imp 26479 11
imp 26480 11
all 26481
imp 26482 11
imp 26483 11
all 26484
imp 26485 11
imp 26486 11
all 26487
imp 26488 11
imp 26489 11
all 26490
imp 26491 11
imp 26492 11
all 26493
imp 26494 11
imp 26495 11
all 26496
imp 26497 11
imp 26498 11
all 26499
imp 26500 11
imp 26501 11
all 26502
imp 26503 11
imp 26504 11
all 26505
imp 26506 11
imp 26507 11
all 26508
imp 26509 11
imp 26510 11
all 26511
imp 26512 11
imp 26513 11
all 26514
imp 26515 11
imp 26516 11
all 26517
imp 26518 11
imp 26519 11
all 26520
imp 26521 11
imp 26522 11
all 26523
imp 26524 11
imp 26525 11
all 26526
imp 26527 11
imp 26528 11
all 26529
imp 26530 11
+ 14712 1328
+ 1535 26532
+ 22506 1334
+ 1550 26534
= 26533 26535
+ 14012 1342
+ 1560 26537
+ 14369 1348
+ 1570 26539
= 26538 26540
imp 26541 11
imp 26536 26542
imp 26543 11
+ 14712 14940
+ 1588 26545
+ 22506 14943
+ 1598 26547
= 26546 26548
+ 14012 14948
+ 1604 26550
+ 14369 14952
+ 1610 26552
= 26551 26553
imp 26554 11
imp 26549 26555
imp 26556 11
+ 14712 14959
+ 1625 26558
+ 22506 14962
+ 1635 26560
= 26559 26561
+ 14012 14967
+ 1641 26563
+ 14369 14971
+ 1647 26565
= 26564 26566
imp 26567 11
imp 26562 26568
imp 26569 11
+ 1658 11597
+ 1662 11973
= 26571 26572
+ 1668 10654
+ 1673 11122
= 26574 26575
imp 26576 11
imp 26573 26577
imp 26578 11
* 10174 19
+ 26424 26580
+ 26581 26276
+ 1778 26582
* 10174 16
+ 26584 26420
+ 26585 26271
+ 1793 26586
= 26583 26587
* 10174 24
+ 26434 26589
+ 26590 26262
+ 26591 26276
+ 1810 26592
* 10174 22
+ 26594 26429
+ 26595 26266
+ 26596 26271
+ 1827 26597
= 26593 26598
imp 26599 11
imp 26588 26600
imp 26601 11
imp 26602 2087
imp 26603 11
imp 26604 11
imp 1741 26605
imp 26606 11
imp 26607 11
imp 26579 26608
imp 26609 11
imp 26610 11
imp 26570 26611
imp 26612 11
imp 26613 11
imp 26557 26614
imp 26615 11
imp 26616 11
imp 26544 26617
imp 26618 11
imp 26619 11
all 26620
imp 26621 11
imp 26622 11
all 26623
imp 26624 11
imp 26625 11
all 26626
imp 26627 11
imp 26628 11
all 26629
imp 26630 11
imp 26631 11
all 26632
imp 26633 11
imp 26634 11
all 26635
imp 26636 11
imp 26637 11
all 26638
imp 26639 11
imp 26640 11
all 26641
imp 26642 11
imp 26643 11
all 26644
imp 26645 11
imp 26646 11
all 26647
imp 26648 11
imp 26649 11
all 26650
imp 26651 11
imp 26652 11
all 26653
imp 26654 11
imp 26655 11
all 26656
imp 26657 11
imp 26658 11
all 26659
imp 26660 11
imp 26661 11
all 26662
imp 26663 11
imp 26664 11
all 26665
imp 26666 11
imp 26667 11
all 26668
imp 26669 11
imp 26670 11
all 26671
imp 26672 11
imp 26673 11
all 26674
imp 26675 11
imp 26676 11
all 26677
imp 26678 11
imp 26679 11
all 26680
imp 26681 11
imp 26682 11
all 26683
imp 26684 11
imp 26685 11
all 26686
imp 26687 11
imp 26688 11
all 26689
imp 26690 11
+ 22506 1328
+ 1535 26692
+ 22909 1334
+ 1550 26694
= 26693 26695
+ 14369 1342
+ 1560 26697
+ 14712 1348
+ 1570 26699
= 26698 26700
imp 26701 11
imp 26696 26702
imp 26703 11
+ 22506 14940
+ 1588 26705
+ 22909 14943
+ 1598 26707
= 26706 26708
+ 14369 14948
+ 1604 26710
+ 14712 14952
+ 1610 26712
= 26711 26713
imp 26714 11
imp 26709 26715
imp 26716 11
+ 22506 14959
+ 1625 26718
+ 22909 14962
+ 1635 26720
= 26719 26721
+ 14369 14967
+ 1641 26723
+ 14712 14971
+ 1647 26725
= 26724 26726
imp 26727 11
imp 26722 26728
imp 26729 11
+ 1658 11973
+ 1662 12414
= 26731 26732
+ 1668 11122
+ 1673 11597
= 26734 26735
imp 26736 11
imp 26733 26737
imp 26738 11
* 10654 19
+ 26584 26740
+ 26741 26435
+ 1778 26742
* 10654 16
+ 26744 26580
+ 26745 26430
+ 1793 26746
= 26743 26747
* 10654 24
+ 26594 26749
+ 26750 26421
+ 26751 26435
+ 1810 26752
* 10654 22
+ 26754 26589
+ 26755 26425
+ 26756 26430
+ 1827 26757
= 26753 26758
imp 26759 11
imp 26748 26760
imp 26761 11
imp 26762 2087
imp 26763 11
imp 26764 11
imp 1741 26765
imp 26766 11
imp 26767 11
imp 26739 26768
imp 26769 11
imp 26770 11
imp 26730 26771
imp 26772 11
imp 26773 11
imp 26717 26774
imp 26775 11
imp 26776 11
imp 26704 26777
imp 26778 11
imp 26779 11
all 26780
imp 26781 11
imp 26782 11
all 26783
imp 26784 11
imp 26785 11
all 26786
imp 26787 11
imp 26788 11
all 26789
imp 26790 11
imp 26791 11
all 26792
imp 26793 11
imp 26794 11
all 26795
imp 26796 11
imp 26797 11
all 26798
imp 26799 11
imp 26800 11
all 26801
imp 26802 11
imp 26803 11
all 26804
imp 26805 11
imp 26806 11
all 26807
imp 26808 11
imp 26809 11
all 26810
imp 26811 11
imp 26812 11
all 26813
imp 26814 11
imp 26815 11
all 26816
imp 26817 11
imp 26818 11
all 26819
imp 26820 11
imp 26821 11
all 26822
imp 26823 11
imp 26824 11
all 26825
imp 26826 11
imp 26827 11
all 26828
imp 26829 11
imp 26830 11
all 26831
imp 26832 11
imp 26833 11
all 26834
imp 26835 11
imp 26836 11
all 26837
imp 26838 11
imp 26839 11
all 26840
imp 26841 11
imp 26842 11
all 26843
imp 26844 11
imp 26845 11
all 26846
imp 26847 11
imp 26848 11
all 26849
imp 26850 11
+ 22909 1328
+ 1535 26852
+ 23318 1334
+ 1550 26854
= 26853 26855
+ 14712 1342
+ 1560 26857
+ 22506 1348
+ 1570 26859
= 26858 26860
imp 26861 11
imp 26856 26862
imp 26863 11
+ 22909 14940
+ 1588 26865
+ 23318 14943
+ 1598 26867
= 26866 26868
+ 14712 14948
+ 1604 26870
+ 22506 14952
+ 1610 26872
= 26871 26873
imp 26874 11
imp 26869 26875
imp 26876 11
+ 22909 14959
+ 1625 26878
+ 23318 14962
+ 1635 26880
= 26879 26881
+ 14712 14967
+ 1641 26883
+ 22506 14971
+ 1647 26885
= 26884 26886
imp 26887 11
imp 26882 26888
imp 26889 11
+ 1658 12414
+ 1662 12844
= 26891 26892
+ 1668 11597
+ 1673 11973
= 26894 26895
imp 26896 11
imp 26893 26897
imp 26898 11
* 11122 19
+ 26744 26900
+ 26901 26595
+ 1778 26902
* 11122 16
+ 26904 26740
+ 26905 26590
+ 1793 26906
= 26903 26907
* 11122 24
+ 26754 26909
+ 26910 26581
+ 26911 26595
+ 1810 26912
* 11122 22
+ 26914 26749
+ 26915 26585
+ 26916 26590
+ 1827 26917
= 26913 26918
imp 26919 11
imp 26908 26920
imp 26921 11
imp 26922 2087
imp 26923 11
imp 26924 11
imp 1741 26925
imp 26926 11
imp 26927 11
imp 26899 26928
imp 26929 11
imp 26930 11
imp 26890 26931
imp 26932 11
imp 26933 11
imp 26877 26934
imp 26935 11
imp 26936 11
imp 26864 26937
imp 26938 11
imp 26939 11
all 26940
imp 26941 11
imp 26942 11
all 26943
imp 26944 11
imp 26945 11
all 26946
imp 26947 11
imp 26948 11
all 26949
imp 26950 11
imp 26951 11
all 26952
imp 26953 11
imp 26954 11
all 26955
imp 26956 11
imp 26957 11
all 26958
imp 26959 11
imp 26960 11
all 26961
imp 26962 11
imp 26963 11
all 26964
imp 26965 11
imp 26966 11
all 26967
imp 26968 11
imp 26969 11
all 26970
imp 26971 11
imp 26972 11
all 26973
imp 26974 11
imp 26975 11
all 26976
imp 26977 11
imp 26978 11
all 26979
imp 26980 11
imp 26981 11
all 26982
imp 26983 11
imp 26984 11
all 26985
imp 26986 11
imp 26987 11
all 26988
imp 26989 11
imp 26990 11
all 26991
imp 26992 11
imp 26993 11
all 26994
imp 26995 11
imp 26996 11
all 26997
imp 26998 11
imp 26999 11
all 27000
imp 27001 11
imp 27002 11
all 27003
imp 27004 11
imp 27005 11
all 27006
imp 27007 11
imp 27008 11
all 27009
imp 27010 11
+ 23318 1328
+ 1535 27012
+ 23745 1334
+ 1550 27014
= 27013 27015
+ 22506 1342
+ 1560 27017
+ 22909 1348
+ 1570 27019
= 27018 27020
imp 27021 11
imp 27016 27022
imp 27023 11
+ 23318 14940
+ 1588 27025
+ 23745 14943
+ 1598 27027
= 27026 27028
+ 22506 14948
+ 1604 27030
+ 22909 14952
+ 1610 27032
= 27031 27033
imp 27034 11
imp 27029 27035
imp 27036 11
+ 23318 14959
+ 1625 27038
+ 23745 14962
+ 1635 27040
= 27039 27041
+ 22506 14967
+ 1641 27043
+ 22909 14971
+ 1647 27045
= 27044 27046
imp 27047 11
imp 27042 27048
imp 27049 11
+ 1658 12844
+ 1662 13286
= 27051 27052
+ 1668 11973
+ 1673 12414
= 27054 27055
imp 27056 11
imp 27053 27057
imp 27058 11
* 11597 19
+ 26904 27060
+ 27061 26755
+ 1778 27062
* 11597 16
+ 27064 26900
+ 27065 26750
+ 1793 27066
= 27063 27067
* 11597 24
+ 26914 27069
+ 27070 26741
+ 27071 26755
+ 1810 27072
* 11597 22
+ 27074 26909
+ 27075 26745
+ 27076 26750
+ 1827 27077
= 27073 27078
imp 27079 11
imp 27068 27080
imp 27081 11
imp 27082 2087
imp 27083 11
imp 27084 11
imp 1741 27085
imp 27086 11
imp 27087 11
imp 27059 27088
imp 27089 11
imp 27090 11
imp 27050 27091
imp 27092 11
imp 27093 11
imp 27037 27094
imp 27095 11
imp 27096 11
imp 27024 27097
imp 27098 11
imp 27099 11
all 27100
imp 27101 11
imp 27102 11
all 27103
imp 27104 11
imp 27105 11
all 27106
imp 27107 11
imp 27108 11
all 27109
imp 27110 11
imp 27111 11
all 27112
imp 27113 11
imp 27114 11
all 27115
imp 27116 11
imp 27117 11
all 27118
imp 27119 11
imp 27120 11
all 27121
imp 27122 11
imp 27123 11
all 27124
imp 27125 11
imp 27126 11
all 27127
imp 27128 11
imp 27129 11
all 27130
imp 27131 11
imp 27132 11
all 27133
imp 27134 11
imp 27135 11
all 27136
imp 27137 11
imp 27138 11
all 27139
imp 27140 11
imp 27141 11
all 27142
imp 27143 11
imp 27144 11
all 27145
imp 27146 11
imp 27147 11
all 27148
imp 27149 11
imp 27150 11
all 27151
imp 27152 11
imp 27153 11
all 27154
imp 27155 11
imp 27156 11
all 27157
imp 27158 11
imp 27159 11
all 27160
imp 27161 11
imp 27162 11
all 27163
imp 27164 11
imp 27165 11
all 27166
imp 27167 11
imp 27168 11
all 27169
imp 27170 11
+ 23745 1328
+ 1535 27172
+ 24049 1334
+ 1550 27174
= 27173 27175
+ 22909 1342
+ 1560 27177
+ 23318 1348
+ 1570 27179
= 27178 27180
imp 27181 11
imp 27176 27182
imp 27183 11
+ 23745 14940
+ 1588 27185
+ 24049 14943
+ 1598 27187
= 27186 27188
+ 22909 14948
+ 1604 27190
+ 23318 14952
+ 1610 27192
= 27191 27193
imp 27194 11
imp 27189 27195
imp 27196 11
+ 23745 14959
+ 1625 27198
+ 24049 14962
+ 1635 27200
= 27199 27201
+ 22909 14967
+ 1641 27203
+ 23318 14971
+ 1647 27205
= 27204 27206
imp 27207 11
imp 27202 27208
imp 27209 11
+ 1658 13286
+ 1662 13639
= 27211 27212
+ 1668 12414
+ 1673 12844
= 27214 27215
imp 27216 11
imp 27213 27217
imp 27218 11
* 11973 19
+ 27064 27220
+ 27221 26915
+ 1778 27222
* 11973 16
+ 27224 27060
+ 27225 26910
+ 1793 27226
= 27223 27227
* 11973 24
+ 27074 27229
+ 27230 26901
+ 27231 26915
+ 1810 27232
* 11973 22
+ 27234 27069
+ 27235 26905
+ 27236 26910
+ 1827 27237
= 27233 27238
imp 27239 11
imp 27228 27240
imp 27241 11
imp 27242 2087
imp 27243 11
imp 27244 11
imp 1741 27245
imp 27246 11
imp 27247 11
imp 27219 27248
imp 27249 11
imp 27250 11
imp 27210 27251
imp 27252 11
imp 27253 11
imp 27197 27254
imp 27255 11
imp 27256 11
imp 27184 27257
imp 27258 11
imp 27259 11
all 27260
imp 27261 11
imp 27262 11
all 27263
imp 27264 11
imp 27265 11
all 27266
imp 27267 11
imp 27268 11
all 27269
imp 27270 11
imp 27271 11
all 27272
imp 27273 11
imp 27274 11
all 27275
imp 27276 11
imp 27277 11
all 27278
imp 27279 11
imp 27280 11
all 27281
imp 27282 11
imp 27283 11
all 27284
imp 27285 11
imp 27286 11
all 27287
imp 27288 11
imp 27289 11
all 27290
imp 27291 11
imp 27292 11
all 27293
imp 27294 11
imp 27295 11
all 27296
imp 27297 11
imp 27298 11
all 27299
imp 27300 11
imp 27301 11
all 27302
imp 27303 11
imp 27304 11
all 27305
imp 27306 11
imp 27307 11
all 27308
imp 27309 11
imp 27310 11
all 27311
imp 27312 11
imp 27313 11
all 27314
imp 27315 11
imp 27316 11
all 27317
imp 27318 11
imp 27319 11
all 27320
imp 27321 11
imp 27322 11
all 27323
imp 27324 11
imp 27325 11
all 27326
imp 27327 11
imp 27328 11
all 27329
imp 27330 11
+ 24049 1328
+ 1535 27332
+ 24342 1334
+ 1550 27334
= 27333 27335
+ 23318 1342
+ 1560 27337
+ 23745 1348
+ 1570 27339
= 27338 27340
imp 27341 11
imp 27336 27342
imp 27343 11
+ 24049 14940
+ 1588 27345
+ 24342 14943
+ 1598 27347
= 27346 27348
+ 23318 14948
+ 1604 27350
+ 23745 14952
+ 1610 27352
= 27351 27353
imp 27354 11
imp 27349 27355
imp 27356 11
+ 24049 14959
+ 1625 27358
+ 24342 14962
+ 1635 27360
= 27359 27361
+ 23318 14967
+ 1641 27363
+ 23745 14971
+ 1647 27365
= 27364 27366
imp 27367 11
imp 27362 27368
imp 27369 11
+ 1658 13639
+ 1662 14012
= 27371 27372
+ 1668 12844
+ 1673 13286
= 27374 27375
imp 27376 11
imp 27373 27377
imp 27378 11
* 12414 19
+ 27224 27380
+ 27381 27075
+ 1778 27382
* 12414 16
+ 27384 27220
+ 27385 27070
+ 1793 27386
= 27383 27387
* 12414 24
+ 27234 27389
+ 27390 27061
+ 27391 27075
+ 1810 27392
* 12414 22
+ 27394 27229
+ 27395 27065
+ 27396 27070
+ 1827 27397
= 27393 27398
imp 27399 11
imp 27388 27400
imp 27401 11
imp 27402 2087
imp 27403 11
imp 27404 11
imp 1741 27405
imp 27406 11
imp 27407 11
imp 27379 27408
imp 27409 11
imp 27410 11
imp 27370 27411
imp 27412 11
imp 27413 11
imp 27357 27414
imp 27415 11
imp 27416 11
imp 27344 27417
imp 27418 11
imp 27419 11
all 27420
imp 27421 11
imp 27422 11
all 27423
imp 27424 11
imp 27425 11
all 27426
imp 27427 11
imp 27428 11
all 27429
imp 27430 11
imp 27431 11
all 27432
imp 27433 11
imp 27434 11
all 27435
imp 27436 11
imp 27437 11
all 27438
imp 27439 11
imp 27440 11
all 27441
imp 27442 11
imp 27443 11
all 27444
imp 27445 11
imp 27446 11
all 27447
imp 27448 11
imp 27449 11
all 27450
imp 27451 11
imp 27452 11
all 27453
imp 27454 11
imp 27455 11
all 27456
imp 27457 11
imp 27458 11
all 27459
imp 27460 11
imp 27461 11
all 27462
imp 27463 11
imp 27464 11
all 27465
imp 27466 11
imp 27467 11
all 27468
imp 27469 11
imp 27470 11
all 27471
imp 27472 11
imp 27473 11
all 27474
imp 27475 11
imp 27476 11
all 27477
imp 27478 11
imp 27479 11
all 27480
imp 27481 11
imp 27482 11
all 27483
imp 27484 11
imp 27485 11
all 27486
imp 27487 11
imp 27488 11
all 27489
imp 27490 11
+ 24342 1328
+ 1535 27492
+ 24614 1334
+ 1550 27494
= 27493 27495
+ 23745 1342
+ 1560 27497
+ 24049 1348
+ 1570 27499
= 27498 27500
imp 27501 11
imp 27496 27502
imp 27503 11
+ 24342 14940
+ 1588 27505
+ 24614 14943
+ 1598 27507
= 27506 27508
+ 23745 14948
+ 1604 27510
+ 24049 14952
+ 1610 27512
= 27511 27513
imp 27514 11
imp 27509 27515
imp 27516 11
+ 24342 14959
+ 1625 27518
+ 24614 14962
+ 1635 27520
= 27519 27521
+ 23745 14967
+ 1641 27523
+ 24049 14971
+ 1647 27525
= 27524 27526
imp 27527 11
imp 27522 27528
imp 27529 11
+ 1658 14012
+ 1662 14369
= 27531 27532
+ 1668 13286
+ 1673 13639
= 27534 27535
imp 27536 11
imp 27533 27537
imp 27538 11
* 12844 19
+ 27384 27540
+ 27541 27235
+ 1778 27542
* 12844 16
+ 27544 27380
+ 27545 27230
+ 1793 27546
= 27543 27547
* 12844 24
+ 27394 27549
+ 27550 27221
+ 27551 27235
+ 1810 27552
* 12844 22
+ 27554 27389
+ 27555 27225
+ 27556 27230
+ 1827 27557
= 27553 27558
imp 27559 11
imp 27548 27560
imp 27561 11
imp 27562 2087
imp 27563 11
imp 27564 11
imp 1741 27565
imp 27566 11
imp 27567 11
imp 27539 27568
imp 27569 11
imp 27570 11
imp 27530 27571
imp 27572 11
imp 27573 11
imp 27517 27574
imp 27575 11
imp 27576 11
imp 27504 27577
imp 27578 11
imp 27579 11
all 27580
imp 27581 11
imp 27582 11
all 27583
imp 27584 11
imp 27585 11
all 27586
imp 27587 11
imp 27588 11
all 27589
imp 27590 11
imp 27591 11
all 27592
imp 27593 11
imp 27594 11
all 27595
imp 27596 11
imp 27597 11
all 27598
imp 27599 11
imp 27600 11
all 27601
imp 27602 11
imp 27603 11
all 27604
imp 27605 11
imp 27606 11
all 27607
imp 27608 11
imp 27609 11
all 27610
imp 27611 11
imp 27612 11
all 27613
imp 27614 11
imp 27615 11
all 27616
imp 27617 11
imp 27618 11
all 27619
imp 27620 11
imp 27621 11
all 27622
imp 27623 11
imp 27624 11
all 27625
imp 27626 11
imp 27627 11
all 27628
imp 27629 11
imp 27630 11
all 27631
imp 27632 11
imp 27633 11
all 27634
imp 27635 11
imp 27636 11
all 27637
imp 27638 11
imp 27639 11
all 27640
imp 27641 11
imp 27642 11
all 27643
imp 27644 11
imp 27645 11
all 27646
imp 27647 11
imp 27648 11
all 27649
imp 27650 11
+ 24614 1328
+ 1535 27652
+ 24867 1334
+ 1550 27654
= 27653 27655
+ 24049 1342
+ 1560 27657
+ 24342 1348
+ 1570 27659
= 27658 27660
imp 27661 11
imp 27656 27662
imp 27663 11
+ 24614 14940
+ 1588 27665
+ 24867 14943
+ 1598 27667
= 27666 27668
+ 24049 14948
+ 1604 27670
+ 24342 14952
+ 1610 27672
= 27671 27673
imp 27674 11
imp 27669 27675
imp 27676 11
+ 24614 14959
+ 1625 27678
+ 24867 14962
+ 1635 27680
= 27679 27681
+ 24049 14967
+ 1641 27683
+ 24342 14971
+ 1647 27685
= 27684 27686
imp 27687 11
imp 27682 27688
imp 27689 11
+ 1658 14369
+ 1662 14712
= 27691 27692
+ 1668 13639
+ 1673 14012
= 27694 27695
imp 27696 11
imp 27693 27697
imp 27698 11
* 13286 19
+ 27544 27700
+ 27701 27395
+ 1778 27702
* 13286 16
+ 27704 27540
+ 27705 27390
+ 1793 27706
= 27703 27707
* 13286 24
+ 27554 27709
+ 27710 27381
+ 27711 27395
+ 1810 27712
* 13286 22
+ 27714 27549
+ 27715 27385
+ 27716 27390
+ 1827 27717
= 27713 27718
imp 27719 11
imp 27708 27720
imp 27721 11
imp 27722 2087
imp 27723 11
imp 27724 11
imp 1741 27725
imp 27726 11
imp 27727 11
imp 27699 27728
imp 27729 11
imp 27730 11
imp 27690 27731
imp 27732 11
imp 27733 11
imp 27677 27734
imp 27735 11
imp 27736 11
imp 27664 27737
imp 27738 11
imp 27739 11
all 27740
imp 27741 11
imp 27742 11
all 27743
imp 27744 11
imp 27745 11
all 27746
imp 27747 11
imp 27748 11
all 27749
imp 27750 11
imp 27751 11
all 27752
imp 27753 11
imp 27754 11
all 27755
imp 27756 11
imp 27757 11
all 27758
imp 27759 11
imp 27760 11
all 27761
imp 27762 11
imp 27763 11
all 27764
imp 27765 11
imp 27766 11
all 27767
imp 27768 11
imp 27769 11
all 27770
imp 27771 11
imp 27772 11
all 27773
imp 27774 11
imp 27775 11
all 27776
imp 27777 11
imp 27778 11
all 27779
imp 27780 11
imp 27781 11
all 27782
imp 27783 11
imp 27784 11
all 27785
imp 27786 11
imp 27787 11
all 27788
imp 27789 11
imp 27790 11
all 27791
imp 27792 11
imp 27793 11
all 27794
imp 27795 11
imp 27796 11
all 27797
imp 27798 11
imp 27799 11
all 27800
imp 27801 11
imp 27802 11
all 27803
imp 27804 11
imp 27805 11
all 27806
imp 27807 11
imp 27808 11
all 27809
imp 27810 11
+ 24867 1328
+ 1535 27812
v n75
+ 27814 1334
+ 1550 27815
= 27813 27816
+ 24342 1342
+ 1560 27818
+ 24614 1348
+ 1570 27820
= 27819 27821
imp 27822 11
imp 27817 27823
imp 27824 11
+ 24867 14940
+ 1588 27826
+ 27814 14943
+ 1598 27828
= 27827 27829
+ 24342 14948
+ 1604 27831
+ 24614 14952
+ 1610 27833
= 27832 27834
imp 27835 11
imp 27830 27836
imp 27837 11
+ 24867 14959
+ 1625 27839
+ 27814 14962
+ 1635 27841
= 27840 27842
+ 24342 14967
+ 1641 27844
+ 24614 14971
+ 1647 27846
= 27845 27847
imp 27848 11
imp 27843 27849
imp 27850 11
+ 1658 14712
+ 1662 22506
= 27852 27853
+ 1668 14012
+ 1673 14369
= 27855 27856
imp 27857 11
imp 27854 27858
imp 27859 11
* 13639 19
+ 27704 27861
+ 27862 27555
+ 1778 27863
* 13639 16
+ 27865 27700
+ 27866 27550
+ 1793 27867
= 27864 27868
* 13639 24
+ 27714 27870
+ 27871 27541
+ 27872 27555
+ 1810 27873
* 13639 22
+ 27875 27709
+ 27876 27545
+ 27877 27550
+ 1827 27878
= 27874 27879
imp 27880 11
imp 27869 27881
imp 27882 11
imp 27883 2087
imp 27884 11
imp 27885 11
imp 1741 27886
imp 27887 11
imp 27888 11
imp 27860 27889
imp 27890 11
imp 27891 11
imp 27851 27892
imp 27893 11
imp 27894 11
imp 27838 27895
imp 27896 11
imp 27897 11
imp 27825 27898
imp 27899 11
imp 27900 11
all 27901
imp 27902 11
imp 27903 11
all 27904
imp 27905 11
imp 27906 11
all 27907
imp 27908 11
imp 27909 11
all 27910
imp 27911 11
imp 27912 11
all 27913
imp 27914 11
imp 27915 11
all 27916
imp 27917 11
imp 27918 11
all 27919
imp 27920 11
imp 27921 11
all 27922
imp 27923 11
imp 27924 11
all 27925
imp 27926 11
imp 27927 11
all 27928
imp 27929 11
imp 27930 11
all 27931
imp 27932 11
imp 27933 11
all 27934
imp 27935 11
imp 27936 11
all 27937
imp 27938 11
imp 27939 11
all 27940
imp 27941 11
imp 27942 11
all 27943
imp 27944 11
imp 27945 11
all 27946
imp 27947 11
imp 27948 11
all 27949
imp 27950 11
imp 27951 11
all 27952
imp 27953 11
imp 27954 11
all 27955
imp 27956 11
imp 27957 11
all 27958
imp 27959 11
imp 27960 11
all 27961
imp 27962 11
imp 27963 11
all 27964
imp 27965 11
imp 27966 11
all 27967
imp 27968 11
imp 27969 11
all 27970
imp 27971 11
* 1 5876
+ 27973 1323
+ 27974 1327
+ 24614 27975
+ 1535 27976
* 18 5876
+ 27978 1332
+ 27979 1327
+ 24867 27980
+ 1550 27981
= 27977 27982
+ 27973 1332
+ 1339 27984
+ 27985 1327
+ 24049 27986
+ 1560 27987
+ 1346 27984
+ 27989 1327
+ 24342 27990
+ 1570 27991
= 27988 27992
imp 27993 11
imp 27983 27994
imp 27995 11
+ 27984 1346
+ 24614 27997
+ 1588 27998
+ 27984 1339
+ 24867 28000
+ 1598 28001
= 27999 28002
+ 1327 27974
+ 28004 1346
+ 24049 28005
+ 1604 28006
+ 1327 27979
+ 28008 1339
+ 24342 28009
+ 1610 28010
= 28007 28011
imp 28012 11
imp 28003 28013
imp 28014 11
+ 27979 1339
+ 24614 28016
+ 1625 28017
+ 27974 1346
+ 24867 28019
+ 1635 28020
= 28018 28021
+ 1346 27979
+ 28023 1339
+ 24049 28024
+ 1641 28025
+ 1339 27974
+ 28027 1346
+ 24342 28028
+ 1647 28029
= 28026 28030
imp 28031 11
imp 28022 28032
imp 28033 11
imp 28034 27731
imp 28035 11
imp 28036 11
imp 28015 28037
imp 28038 11
imp 28039 11
imp 27996 28040
imp 28041 11
imp 28042 11
all 28043
imp 28044 11
imp 28045 11
all 28046
imp 28047 11
imp 28048 11
all 28049
imp 28050 11
imp 28051 11
all 28052
imp 28053 11
imp 28054 11
all 28055
imp 28056 11
imp 28057 11
all 28058
imp 28059 11
imp 28060 11
all 28061
imp 28062 11
imp 28063 11
all 28064
imp 28065 11
imp 28066 11
all 28067
imp 28068 11
imp 28069 11
all 28070
imp 28071 11
imp 28072 11
all 28073
imp 28074 11
imp 28075 11
all 28076
imp 28077 11
imp 28078 11
all 28079
imp 28080 11
imp 28081 11
all 28082
imp 28083 11
imp 28084 11
all 28085
imp 28086 11
imp 28087 11
all 28088
imp 28089 11
imp 28090 11
all 28091
imp 28092 11
imp 28093 11
all 28094
imp 28095 11
imp 28096 11
all 28097
imp 28098 11
imp 28099 11
all 28100
imp 28101 11
imp 28102 11
all 28103
imp 28104 11
imp 28105 11
all 28106
imp 28107 11
imp 28108 11
all 28109
imp 28110 11
spec 27970 93 14896
* 1 5378
* 18 4881
+ 28113 28114
+ 28115 1327
+ 24342 28116
+ 1535 28117
* 18 5378
* 1 4881
+ 28119 28120
+ 28121 1327
+ 24614 28122
+ 1550 28123
= 28118 28124
+ 28113 28120
+ 1339 28126
+ 28127 1327
+ 23745 28128
+ 1560 28129
+ 1346 28126
+ 28131 1327
+ 24049 28132
+ 1570 28133
= 28130 28134
imp 28135 11
imp 28125 28136
imp 28137 11
+ 28126 1346
+ 24342 28139
+ 1588 28140
+ 28126 1339
+ 24614 28142
+ 1598 28143
= 28141 28144
+ 1327 28115
+ 28146 1346
+ 23745 28147
+ 1604 28148
+ 1327 28121
+ 28150 1339
+ 24049 28151
+ 1610 28152
= 28149 28153
imp 28154 11
imp 28145 28155
imp 28156 11
+ 28121 1339
+ 24342 28158
+ 1625 28159
+ 28115 1346
+ 24614 28161
+ 1635 28162
= 28160 28163
+ 1346 28121
+ 28165 1339
+ 23745 28166
+ 1641 28167
+ 1339 28115
+ 28169 1346
+ 24049 28170
+ 1647 28171
= 28168 28172
imp 28173 11
imp 28164 28174
imp 28175 11
imp 28176 27571
imp 28177 11
imp 28178 11
imp 28157 28179
imp 28180 11
imp 28181 11
imp 28138 28182
imp 28183 11
imp 28184 11
all 28185
imp 28186 11
imp 28187 11
all 28188
imp 28189 11
imp 28190 11
all 28191
imp 28192 11
imp 28193 11
all 28194
imp 28195 11
imp 28196 11
all 28197
imp 28198 11
imp 28199 11
all 28200
imp 28201 11
imp 28202 11
all 28203
imp 28204 11
imp 28205 11
all 28206
imp 28207 11
imp 28208 11
all 28209
imp 28210 11
imp 28211 11
all 28212
imp 28213 11
imp 28214 11
all 28215
imp 28216 11
imp 28217 11
all 28218
imp 28219 11
imp 28220 11
all 28221
imp 28222 11
imp 28223 11
all 28224
imp 28225 11
imp 28226 11
all 28227
imp 28228 11
imp 28229 11
all 28230
imp 28231 11
imp 28232 11
all 28233
imp 28234 11
imp 28235 11
all 28236
imp 28237 11
imp 28238 11
all 28239
imp 28240 11
imp 28241 11
all 28242
imp 28243 11
imp 28244 11
all 28245
imp 28246 11
imp 28247 11
all 28248
imp 28249 11
spec 28109 91 14896
* 18 1551
+ 28120 28252
+ 23740 1326
+ 28253 28254
+ 24049 28255
+ 1535 28256
* 1 1551
+ 28114 28258
+ 28259 28254
+ 24342 28260
+ 1550 28261
= 28257 28262
+ 23740 1338
+ 28120 28258
+ 28264 28265
+ 28266 28254
+ 23318 28267
+ 1560 28268
+ 23746 1326
+ 28270 28265
+ 28271 28254
+ 23745 28272
+ 1570 28273
= 28269 28274
imp 28275 11
imp 28263 28276
imp 28277 11
+ 28265 28270
+ 24049 28279
+ 1588 28280
+ 28265 28264
+ 24342 28282
+ 1598 28283
= 28281 28284
+ 28254 28253
+ 28286 28270
+ 23318 28287
+ 1604 28288
+ 28254 28259
+ 28290 28264
+ 23745 28291
+ 1610 28292
= 28289 28293
imp 28294 11
imp 28285 28295
imp 28296 11
+ 28259 28264
+ 24049 28298
+ 1625 28299
+ 28253 28270
+ 24342 28301
+ 1635 28302
= 28300 28303
+ 28270 28259
+ 28305 28264
+ 23318 28306
+ 1641 28307
+ 28264 28253
+ 28309 28270
+ 23745 28310
+ 1647 28311
= 28308 28312
imp 28313 11
imp 28304 28314
imp 28315 11
imp 28316 27411
imp 28317 11
imp 28318 11
imp 28297 28319
imp 28320 11
imp 28321 11
imp 28278 28322
imp 28323 11
imp 28324 11
all 28325
imp 28326 11
imp 28327 11
all 28328
imp 28329 11
imp 28330 11
all 28331
imp 28332 11
imp 28333 11
all 28334
imp 28335 11
imp 28336 11
all 28337
imp 28338 11
imp 28339 11
all 28340
imp 28341 11
imp 28342 11
all 28343
imp 28344 11
imp 28345 11
all 28346
imp 28347 11
imp 28348 11
all 28349
imp 28350 11
imp 28351 11
all 28352
imp 28353 11
imp 28354 11
all 28355
imp 28356 11
imp 28357 11
all 28358
imp 28359 11
imp 28360 11
all 28361
imp 28362 11
imp 28363 11
all 28364
imp 28365 11
imp 28366 11
all 28367
imp 28368 11
imp 28369 11
all 28370
imp 28371 11
imp 28372 11
all 28373
imp 28374 11
imp 28375 11
all 28376
imp 28377 11
imp 28378 11
all 28379
imp 28380 11
imp 28381 11
all 28382
imp 28383 11
imp 28384 11
all 28385
imp 28386 11
spec 28248 98 14896
+ 28258 23746
+ 28389 23325
+ 23745 28390
+ 1535 28391
+ 28252 23740
+ 28393 23325
+ 24049 28394
+ 1550 28395
= 28392 28396
+ 28258 23740
+ 23314 28398
+ 28399 23325
+ 22909 28400
+ 1560 28401
+ 23320 28398
+ 28403 23325
+ 23318 28404
+ 1570 28405
= 28402 28406
imp 28407 11
imp 28397 28408
imp 28409 11
+ 28398 23320
+ 23745 28411
+ 1588 28412
+ 28398 23314
+ 24049 28414
+ 1598 28415
= 28413 28416
+ 23325 28389
+ 28418 23320
+ 22909 28419
+ 1604 28420
+ 23325 28393
+ 28422 23314
+ 23318 28423
+ 1610 28424
= 28421 28425
imp 28426 11
imp 28417 28427
imp 28428 11
+ 28393 23314
+ 23745 28430
+ 1625 28431
+ 28389 23320
+ 24049 28433
+ 1635 28434
= 28432 28435
+ 23320 28393
+ 28437 23314
+ 22909 28438
+ 1641 28439
+ 23314 28389
+ 28441 23320
+ 23318 28442
+ 1647 28443
= 28440 28444
imp 28445 11
imp 28436 28446
imp 28447 11
imp 28448 27251
imp 28449 11
imp 28450 11
imp 28429 28451
imp 28452 11
imp 28453 11
imp 28410 28454
imp 28455 11
imp 28456 11
all 28457
imp 28458 11
imp 28459 11
all 28460
imp 28461 11
imp 28462 11
all 28463
imp 28464 11
imp 28465 11
all 28466
imp 28467 11
imp 28468 11
all 28469
imp 28470 11
imp 28471 11
all 28472
imp 28473 11
imp 28474 11
all 28475
imp 28476 11
imp 28477 11
all 28478
imp 28479 11
imp 28480 11
all 28481
imp 28482 11
imp 28483 11
all 28484
imp 28485 11
imp 28486 11
all 28487
imp 28488 11
imp 28489 11
all 28490
imp 28491 11
imp 28492 11
all 28493
imp 28494 11
imp 28495 11
all 28496
imp 28497 11
imp 28498 11
all 28499
imp 28500 11
imp 28501 11
all 28502
imp 28503 11
imp 28504 11
all 28505
imp 28506 11
imp 28507 11
all 28508
imp 28509 11
imp 28510 11
all 28511
imp 28512 11
imp 28513 11
all 28514
imp 28515 11
spec 28385 96 14896
+ 1553 1531
+ 28518 1534
+ 23740 23319
+ 28520 22917
+ 23318 28521
+ 28519 28522
* 1530 733
+ 28524 1368
+ 28525 1549
+ 23746 23313
+ 28527 22917
+ 23745 28528
+ 28526 28529
= 28523 28530
+ 1549 28518
+ 28532 1534
+ 23740 23313
+ 22904 28534
+ 28535 22917
+ 22506 28536
+ 28533 28537
+ 1534 28525
+ 28539 1549
+ 22911 28534
+ 28541 22917
+ 22909 28542
+ 28540 28543
= 28538 28544
imp 28545 11
imp 28531 28546
imp 28547 11
+ 28534 22911
+ 23318 28549
+ 1588 28550
+ 28534 22904
+ 23745 28552
+ 1598 28553
= 28551 28554
+ 22917 28520
+ 28556 22911
+ 22506 28557
+ 1604 28558
+ 22917 28527
+ 28560 22904
+ 22909 28561
+ 1610 28562
= 28559 28563
imp 28564 11
imp 28555 28565
imp 28566 11
+ 28527 22904
+ 23318 28568
+ 1625 28569
+ 28520 22911
+ 23745 28571
+ 1635 28572
= 28570 28573
+ 22911 28527
+ 28575 22904
+ 22506 28576
+ 1641 28577
+ 22904 28520
+ 28579 22911
+ 22909 28580
+ 1647 28581
= 28578 28582
imp 28583 11
imp 28574 28584
imp 28585 11
* 733 1748
+ 28587 1757
+ 28588 1777
+ 28589 27062
* 733 1756
+ 1787 28591
+ 28592 1792
+ 28593 27066
= 28590 28594
* 733 1766
+ 28596 1804
+ 28597 1808
+ 28598 1777
+ 28599 27072
* 733 1775
+ 1820 28601
+ 28602 1825
+ 28603 1792
+ 28604 27077
= 28600 28605
imp 28606 11
imp 28595 28607
imp 28608 11
+ 5877 1886
+ 28610 1890
+ 28611 481
+ 28612 1
+ 5882 1895
+ 28614 1899
+ 28615 489
+ 28616 18
= 28613 28617
+ 5888 1908
+ 1906 28619
+ 28620 1890
+ 28621 499
+ 28622 1
+ 5894 1918
+ 1916 28624
+ 28625 1899
+ 28626 508
+ 28627 1
= 28623 28628
imp 28629 11
imp 28618 28630
imp 28631 11
imp 28632 11
all 28633
imp 28634 11
imp 28635 11
all 28636
imp 28637 11
imp 28638 11
all 28639
imp 28640 11
imp 28641 11
all 28642
imp 28643 11
imp 28644 11
all 28645
imp 28646 11
imp 28647 11
all 28648
imp 28649 11
imp 28650 11
all 28651
imp 28652 11
imp 28653 11
all 28654
imp 28655 11
+ 28611 1161
+ 28657 1
+ 28615 1169
+ 28659 18
= 28658 28660
+ 28621 1179
+ 28662 1
+ 28626 1188
+ 28664 1
= 28663 28665
imp 28666 11
imp 28661 28667
imp 28668 11
imp 28669 11
all 28670
imp 28671 11
imp 28672 11
all 28673
imp 28674 11
imp 28675 11
all 28676
imp 28677 11
imp 28678 11
all 28679
imp 28680 11
imp 28681 11
all 28682
imp 28683 11
imp 28684 11
all 28685
imp 28686 11
imp 28687 11
all 28688
imp 28689 11
imp 28690 11
all 28691
imp 28692 11
imp 11329 2069
imp 28694 11
imp 28695 11
imp 2055 28696
imp 28697 11
imp 28698 11
imp 28693 28699
imp 28700 11
imp 28701 11
imp 28656 28702
imp 28703 11
imp 28704 11
imp 1884 28705
imp 28706 11
imp 28707 11
imp 1862 28708
imp 28709 11
imp 28710 11
imp 28609 28711
imp 28712 11
imp 28713 11
imp 1741 28714
imp 28715 11
imp 28716 11
imp 27059 28717
imp 28718 11
imp 28719 11
imp 28586 28720
imp 28721 11
imp 28722 11
imp 28567 28723
imp 28724 11
imp 28725 11
imp 28548 28726
imp 28727 11
imp 28728 11
all 28729
imp 28730 11
imp 28731 11
all 28732
imp 28733 11
imp 28734 11
all 28735
imp 28736 11
imp 28737 11
all 28738
imp 28739 11
imp 28740 11
all 28741
imp 28742 11
imp 28743 11
all 28744
imp 28745 11
imp 28746 11
all 28747
imp 28748 11
imp 28749 11
all 28750
imp 28751 11
imp 28752 11
all 28753
imp 28754 11
imp 28755 11
all 28756
imp 28757 11
imp 28758 11
all 28759
imp 28760 11
imp 28761 11
all 28762
imp 28763 11
imp 28764 11
all 28765
imp 28766 11
imp 28767 11
all 28768
imp 28769 11
imp 28770 11
all 28771
imp 28772 11
imp 28773 11
all 28774
imp 28775 11
imp 28776 11
all 28777
imp 28778 11
imp 28779 11
all 28780
imp 28781 11
imp 28782 11
all 28783
imp 28784 11
spec 28514 0 14896
* 1530 738
+ 1540 28787
+ 28788 1534
+ 23314 1564
+ 22909 28790
+ 28789 28791
* 1530 736
+ 28793 1541
+ 28794 1549
+ 23320 1564
+ 23318 28796
+ 28795 28797
= 28792 28798
+ 1549 28788
+ 28800 1534
+ 1539 23325
+ 28802 1564
+ 14712 28803
+ 28801 28804
+ 1534 28794
+ 28806 1549
+ 1554 23325
+ 28808 1564
+ 22506 28809
+ 28807 28810
= 28805 28811
imp 28812 11
imp 28799 28813
imp 28814 11
+ 23325 1554
+ 22909 28816
+ 1588 28817
+ 23325 1539
+ 23318 28819
+ 1598 28820
= 28818 28821
+ 1564 23314
+ 28823 1554
+ 14712 28824
+ 1604 28825
+ 1564 23320
+ 28827 1539
+ 22506 28828
+ 1610 28829
= 28826 28830
imp 28831 11
imp 28822 28832
imp 28833 11
+ 23320 1539
+ 22909 28835
+ 1625 28836
+ 23314 1554
+ 23318 28838
+ 1635 28839
= 28837 28840
+ 1554 23320
+ 28842 1539
+ 14712 28843
+ 1641 28844
+ 1539 23314
+ 28846 1554
+ 22506 28847
+ 1647 28848
= 28845 28849
imp 28850 11
imp 28841 28851
imp 28852 11
* 736 1748
* 738 1756
+ 28854 28855
+ 28856 1777
+ 28857 26902
* 738 1748
* 736 1756
+ 28859 28860
+ 28861 1792
+ 28862 26906
= 28858 28863
* 736 1766
* 738 1775
+ 28865 28866
+ 28867 1808
+ 28868 1777
+ 28869 26912
* 738 1766
* 736 1775
+ 28871 28872
+ 28873 1825
+ 28874 1792
+ 28875 26917
= 28870 28876
imp 28877 11
imp 28864 28878
imp 28879 11
+ 5380 1890
+ 28881 481
+ 28882 1
+ 5385 1899
+ 28884 489
+ 28885 18
= 28883 28886
+ 1906 5391
+ 28888 1890
+ 28889 499
+ 28890 1
+ 1916 5397
+ 28892 1899
+ 28893 508
+ 28894 1
= 28891 28895
imp 28896 11
imp 28887 28897
imp 28898 11
imp 28899 11
all 28900
imp 28901 11
imp 28902 11
all 28903
imp 28904 11
imp 28905 11
all 28906
imp 28907 11
imp 28908 11
all 28909
imp 28910 11
imp 28911 11
all 28912
imp 28913 11
imp 28914 11
all 28915
imp 28916 11
imp 28917 11
all 28918
imp 28919 11
imp 28920 11
all 28921
imp 28922 11
+ 28881 1161
+ 28924 1
+ 28884 1169
+ 28926 18
= 28925 28927
+ 28889 1179
+ 28929 1
+ 28893 1188
+ 28931 1
= 28930 28932
imp 28933 11
imp 28928 28934
imp 28935 11
imp 28936 11
all 28937
imp 28938 11
imp 28939 11
all 28940
imp 28941 11
imp 28942 11
all 28943
imp 28944 11
imp 28945 11
all 28946
imp 28947 11
imp 28948 11
all 28949
imp 28950 11
imp 28951 11
all 28952
imp 28953 11
imp 28954 11
all 28955
imp 28956 11
imp 28957 11
all 28958
imp 28959 11
imp 10860 2069
imp 28961 11
imp 28962 11
imp 2055 28963
imp 28964 11
imp 28965 11
imp 28960 28966
imp 28967 11
imp 28968 11
imp 28923 28969
imp 28970 11
imp 28971 11
imp 1884 28972
imp 28973 11
imp 28974 11
imp 1862 28975
imp 28976 11
imp 28977 11
imp 28880 28978
imp 28979 11
imp 28980 11
imp 1741 28981
imp 28982 11
imp 28983 11
imp 26899 28984
imp 28985 11
imp 28986 11
imp 28853 28987
imp 28988 11
imp 28989 11
imp 28834 28990
imp 28991 11
imp 28992 11
imp 28815 28993
imp 28994 11
imp 28995 11
all 28996
imp 28997 11
imp 28998 11
all 28999
imp 29000 11
imp 29001 11
all 29002
imp 29003 11
imp 29004 11
all 29005
imp 29006 11
imp 29007 11
all 29008
imp 29009 11
imp 29010 11
all 29011
imp 29012 11
imp 29013 11
all 29014
imp 29015 11
imp 29016 11
all 29017
imp 29018 11
imp 29019 11
all 29020
imp 29021 11
imp 29022 11
all 29023
imp 29024 11
imp 29025 11
all 29026
imp 29027 11
imp 29028 11
all 29029
imp 29030 11
imp 29031 11
all 29032
imp 29033 11
imp 29034 11
all 29035
imp 29036 11
imp 29037 11
all 29038
imp 29039 11
imp 29040 11
all 29041
imp 29042 11
imp 29043 11
all 29044
imp 29045 11
imp 29046 11
all 29047
imp 29048 11
spec 28783 3 14896
* 1530 117
+ 1541 29051
* 1530 120
+ 29053 1371
+ 29052 29054
+ 22904 22210
+ 22506 29056
+ 29055 29057
+ 28787 20777
+ 20402 1548
+ 29059 29060
+ 22911 22210
+ 22909 29062
+ 29061 29063
= 29058 29064
+ 29060 29052
+ 29066 29054
+ 22201 22917
+ 29068 22210
+ 14369 29069
+ 29067 29070
+ 29054 29059
+ 29072 29060
+ 22205 22917
+ 29074 22210
+ 14712 29075
+ 29073 29076
= 29071 29077
imp 29078 11
imp 29065 29079
imp 29080 11
+ 22917 22205
+ 22506 29082
+ 1588 29083
+ 22917 22201
+ 22909 29085
+ 1598 29086
= 29084 29087
+ 22210 22904
+ 29089 22205
+ 14369 29090
+ 1604 29091
+ 22210 22911
+ 29093 22201
+ 14712 29094
+ 1610 29095
= 29092 29096
imp 29097 11
imp 29088 29098
imp 29099 11
+ 22911 22201
+ 22506 29101
+ 1625 29102
+ 22904 22205
+ 22909 29104
+ 1635 29105
= 29103 29106
+ 22205 22911
+ 29108 22201
+ 14369 29109
+ 1641 29110
+ 22201 22904
+ 29112 22205
+ 14712 29113
+ 1647 29114
= 29111 29115
imp 29116 11
imp 29107 29117
imp 29118 11
* 117 1756
+ 28859 29120
* 120 1775
+ 1767 29122
+ 29121 29123
+ 29124 26742
* 117 1748
+ 29126 28855
* 120 1766
+ 29128 1791
+ 29127 29129
+ 29130 26746
= 29125 29131
* 117 1775
+ 28871 29133
* 120 1748
+ 29135 1807
+ 29134 29136
+ 29137 29123
+ 29138 26752
* 117 1766
+ 29140 28866
* 120 1756
+ 1823 29142
+ 29141 29143
+ 29144 29129
+ 29145 26757
= 29139 29146
imp 29147 11
imp 29132 29148
imp 29149 11
+ 3919 1889
+ 4883 29151
+ 29152 481
+ 29153 1
+ 3913 1898
+ 4888 29155
+ 29156 489
+ 29157 18
= 29154 29158
+ 3902 1905
+ 29160 4894
+ 29161 29151
+ 29162 499
+ 29163 1
+ 3907 1915
+ 29165 4900
+ 29166 29155
+ 29167 508
+ 29168 1
= 29164 29169
imp 29170 11
imp 29159 29171
imp 29172 11
imp 29173 11
all 29174
imp 29175 11
imp 29176 11
all 29177
imp 29178 11
imp 29179 11
all 29180
imp 29181 11
imp 29182 11
all 29183
imp 29184 11
imp 29185 11
all 29186
imp 29187 11
imp 29188 11
all 29189
imp 29190 11
imp 29191 11
all 29192
imp 29193 11
imp 29194 11
all 29195
imp 29196 11
+ 29152 1161
+ 29198 1
+ 29156 1169
+ 29200 18
= 29199 29201
+ 29162 1179
+ 29203 1
+ 29167 1188
+ 29205 1
= 29204 29206
imp 29207 11
imp 29202 29208
imp 29209 11
imp 29210 11
all 29211
imp 29212 11
imp 29213 11
all 29214
imp 29215 11
imp 29216 11
all 29217
imp 29218 11
imp 29219 11
all 29220
imp 29221 11
imp 29222 11
all 29223
imp 29224 11
imp 29225 11
all 29226
imp 29227 11
imp 29228 11
all 29229
imp 29230 11
imp 29231 11
all 29232
imp 29233 11
imp 10381 2069
imp 29235 11
imp 29236 11
imp 2055 29237
imp 29238 11
imp 29239 11
imp 29234 29240
imp 29241 11
imp 29242 11
imp 29197 29243
imp 29244 11
imp 29245 11
imp 1884 29246
imp 29247 11
imp 29248 11
imp 1862 29249
imp 29250 11
imp 29251 11
imp 29150 29252
imp 29253 11
imp 29254 11
imp 1741 29255
imp 29256 11
imp 29257 11
imp 26739 29258
imp 29259 11
imp 29260 11
imp 29119 29261
imp 29262 11
imp 29263 11
imp 29100 29264
imp 29265 11
imp 29266 11
imp 29081 29267
imp 29268 11
imp 29269 11
all 29270
imp 29271 11
imp 29272 11
all 29273
imp 29274 11
imp 29275 11
all 29276
imp 29277 11
imp 29278 11
all 29279
imp 29280 11
imp 29281 11
all 29282
imp 29283 11
imp 29284 11
all 29285
imp 29286 11
imp 29287 11
all 29288
imp 29289 11
imp 29290 11
all 29291
imp 29292 11
imp 29293 11
all 29294
imp 29295 11
imp 29296 11
all 29297
imp 29298 11
imp 29299 11
all 29300
imp 29301 11
imp 29302 11
all 29303
imp 29304 11
imp 29305 11
all 29306
imp 29307 11
imp 29308 11
all 29309
imp 29310 11
imp 29311 11
all 29312
imp 29313 11
imp 29314 11
all 29315
imp 29316 11
imp 29317 11
all 29318
imp 29319 11
spec 29047 6 14896
+ 20777 29053
* 1530 124
+ 29323 19460
+ 29322 29324
+ 29325 22504
+ 29051 20402
* 1530 127
+ 19927 29328
+ 29327 29329
+ 29330 22507
= 29326 29331
+ 29329 29322
+ 29333 29324
+ 29334 22510
+ 29324 29327
+ 29336 29329
+ 29337 22512
= 29335 29338
imp 29339 11
imp 29332 29340
imp 29341 11
+ 29126 29142
* 127 1766
* 124 1775
+ 29344 29345
+ 29343 29346
+ 29347 26582
+ 29135 29120
* 124 1766
* 127 1775
+ 29350 29351
+ 29349 29352
+ 29353 26586
= 29348 29354
+ 29140 29122
* 124 1748
* 127 1756
+ 29357 29358
+ 29356 29359
+ 29360 29346
+ 29361 26592
+ 29128 29133
* 127 1748
* 124 1756
+ 29364 29365
+ 29363 29366
+ 29367 29352
+ 29368 26597
= 29362 29369
imp 29370 11
imp 29355 29371
imp 29372 11
+ 4385 481
+ 29374 1
+ 4390 489
+ 29376 18
= 29375 29377
+ 4397 499
+ 29379 1
+ 4403 508
+ 29381 1
= 29380 29382
imp 29383 11
imp 29378 29384
imp 29385 11
imp 29386 11
all 29387
imp 29388 11
imp 29389 11
all 29390
imp 29391 11
imp 29392 11
all 29393
imp 29394 11
imp 29395 11
all 29396
imp 29397 11
imp 29398 11
all 29399
imp 29400 11
imp 29401 11
all 29402
imp 29403 11
imp 29404 11
all 29405
imp 29406 11
imp 29407 11
all 29408
imp 29409 11
+ 4385 1161
+ 29411 1
+ 4390 1169
+ 29413 18
= 29412 29414
+ 4397 1179
+ 29416 1
+ 4403 1188
+ 29418 1
= 29417 29419
imp 29420 11
imp 29415 29421
imp 29422 11
imp 29423 11
all 29424
imp 29425 11
imp 29426 11
all 29427
imp 29428 11
imp 29429 11
all 29430
imp 29431 11
imp 29432 11
all 29433
imp 29434 11
imp 29435 11
all 29436
imp 29437 11
imp 29438 11
all 29439
imp 29440 11
imp 29441 11
all 29442
imp 29443 11
imp 29444 11
all 29445
imp 29446 11
imp 9953 2069
imp 29448 11
imp 29449 11
imp 2055 29450
imp 29451 11
imp 29452 11
imp 29447 29453
imp 29454 11
imp 29455 11
imp 29410 29456
imp 29457 11
imp 29458 11
imp 1884 29459
imp 29460 11
imp 29461 11
imp 1862 29462
imp 29463 11
imp 29464 11
imp 29373 29465
imp 29466 11
imp 29467 11
imp 1741 29468
imp 29469 11
imp 29470 11
imp 26579 29471
imp 29472 11
imp 29473 11
imp 22543 29474
imp 29475 11
imp 29476 11
imp 22530 29477
imp 29478 11
imp 29479 11
imp 29342 29480
imp 29481 11
imp 29482 11
all 29483
imp 29484 11
imp 29485 11
all 29486
imp 29487 11
imp 29488 11
all 29489
imp 29490 11
imp 29491 11
all 29492
imp 29493 11
imp 29494 11
all 29495
imp 29496 11
imp 29497 11
all 29498
imp 29499 11
imp 29500 11
all 29501
imp 29502 11
imp 29503 11
all 29504
imp 29505 11
imp 29506 11
all 29507
imp 29508 11
imp 29509 11
all 29510
imp 29511 11
imp 29512 11
all 29513
imp 29514 11
imp 29515 11
all 29516
imp 29517 11
imp 29518 11
all 29519
imp 29520 11
imp 29521 11
all 29522
imp 29523 11
imp 29524 11
all 29525
imp 29526 11
imp 29527 11
all 29528
imp 29529 11
spec 29318 8 14896
+ 20402 29323
+ 29328 18979
+ 29532 29533
+ 29534 22203
+ 29053 19927
* 1530 37
+ 19460 29537
+ 29536 29538
+ 29539 22207
= 29535 29540
+ 29538 29532
+ 29542 29533
+ 29543 22213
+ 29533 29536
+ 29545 29538
+ 29546 22217
= 29544 29547
imp 29548 11
imp 29541 29549
imp 29550 11
+ 18573 1583
+ 29552 1587
+ 29553 22224
+ 18578 1593
+ 29555 1597
+ 29556 22227
= 29554 29557
+ 1587 29555
+ 29559 1587
+ 29560 22232
+ 1597 29552
+ 29562 1597
+ 29563 22236
= 29561 29564
imp 29565 11
imp 29558 29566
imp 29567 11
* 28 394
+ 29569 1743
+ 29570 1747
* 120 29571
* 28 385
+ 1750 29573
+ 29574 1755
* 124 29575
+ 29572 29576
* 28 415
+ 29578 1760
+ 29579 1764
+ 29580 1747
* 37 29581
* 28 405
+ 1768 29583
+ 29584 1773
+ 29585 1755
* 127 29586
+ 29582 29587
+ 29577 29588
+ 29589 26422
* 124 29571
* 120 29575
+ 29591 29592
* 127 29581
* 37 29586
+ 29594 29595
+ 29593 29596
+ 29597 26426
= 29590 29598
* 120 29581
* 124 29586
+ 29600 29601
* 127 29571
* 37 29575
+ 29603 29604
+ 29602 29605
+ 29606 29588
+ 29607 26432
* 124 29581
* 120 29586
+ 29609 29610
* 37 29571
* 127 29575
+ 29612 29613
+ 29611 29614
+ 29615 29596
+ 29616 26437
= 29608 29617
imp 29618 11
imp 29599 29619
imp 29620 11
= 1841 3497
imp 29622 1847
imp 29623 11
imp 29624 11
all 29625
imp 29626 11
imp 29627 11
all 29628
imp 29629 11
imp 29630 11
all 29631
imp 29632 11
imp 29633 11
all 29634
imp 29635 11
imp 29636 11
+ 5611 476
+ 29638 480
+ 3904 29639
+ 29640 1
+ 5616 484
+ 29642 488
+ 3909 29643
+ 29644 18
= 29641 29645
+ 5622 496
+ 494 29647
+ 29648 480
+ 3916 29649
+ 29650 1
+ 5628 505
+ 503 29652
+ 29653 488
+ 3922 29654
+ 29655 1
= 29651 29656
imp 29657 11
imp 29646 29658
imp 29659 11
imp 29660 11
all 29661
imp 29662 11
imp 29663 11
all 29664
imp 29665 11
imp 29666 11
all 29667
imp 29668 11
imp 29669 11
all 29670
imp 29671 11
imp 29672 11
all 29673
imp 29674 11
imp 29675 11
all 29676
imp 29677 11
imp 29678 11
all 29679
imp 29680 11
imp 29681 11
all 29682
imp 29683 11
+ 3904 1161
+ 29685 1
+ 3909 1169
+ 29687 18
= 29686 29688
+ 3916 1179
+ 29690 1
+ 3922 1188
+ 29692 1
= 29691 29693
imp 29694 11
imp 29689 29695
imp 29696 11
imp 29697 11
all 29698
imp 29699 11
imp 29700 11
all 29701
imp 29702 11
imp 29703 11
all 29704
imp 29705 11
imp 29706 11
all 29707
imp 29708 11
imp 29709 11
all 29710
imp 29711 11
imp 29712 11
all 29713
imp 29714 11
imp 29715 11
all 29716
imp 29717 11
imp 29718 11
all 29719
imp 29720 11
+ 752 1990
+ 29722 1994
+ 29723 1161
+ 29724 1
+ 734 1999
+ 29726 2003
+ 29727 1169
+ 29728 18
= 29725 29729
+ 790 2012
+ 2010 29731
+ 29732 1994
+ 29733 1179
+ 29734 1
+ 772 2022
+ 2020 29736
+ 29737 2003
+ 29738 1188
+ 29739 1
= 29735 29740
imp 29741 11
imp 29730 29742
imp 29743 11
imp 29744 11
all 29745
imp 29746 11
imp 29747 11
all 29748
imp 29749 11
imp 29750 11
all 29751
imp 29752 11
imp 29753 11
all 29754
imp 29755 11
imp 29756 11
all 29757
imp 29758 11
imp 29759 11
all 29760
imp 29761 11
imp 29762 11
all 29763
imp 29764 11
imp 29765 11
all 29766
imp 29767 11
= 7516 1086
imp 29769 1091
imp 29770 11
imp 29771 11
imp 29772 2066
imp 29773 11
imp 29774 11
imp 9458 29775
imp 29776 11
imp 29777 11
imp 29768 29778
imp 29779 11
imp 29780 11
imp 29721 29781
imp 29782 11
imp 29783 11
imp 29684 29784
imp 29785 11
imp 29786 11
imp 1884 29787
imp 29788 11
imp 29789 11
imp 29637 29790
imp 29791 11
imp 29792 11
imp 29621 29793
imp 29794 11
imp 29795 11
imp 1741 29796
imp 29797 11
imp 29798 11
imp 26419 29799
imp 29800 11
imp 29801 11
imp 22260 29802
imp 29803 11
imp 29804 11
imp 29568 29805
imp 29806 11
imp 29807 11
imp 29551 29808
imp 29809 11
imp 29810 11
all 29811
imp 29812 11
imp 29813 11
all 29814
imp 29815 11
imp 29816 11
all 29817
imp 29818 11
imp 29819 11
all 29820
imp 29821 11
imp 29822 11
all 29823
imp 29824 11
imp 29825 11
all 29826
imp 29827 11
imp 29828 11
all 29829
imp 29830 11
imp 29831 11
all 29832
imp 29833 11
imp 29834 11
all 29835
imp 29836 11
imp 29837 11
all 29838
imp 29839 11
imp 29840 11
all 29841
imp 29842 11
imp 29843 11
all 29844
imp 29845 11
imp 29846 11
all 29847
imp 29848 11
imp 29849 11
all 29850
imp 29851 11
imp 29852 11
all 29853
imp 29854 11
spec 29528 313 14896
+ 29537 18573
+ 29329 29857
+ 29858 21733
* 1530 28
+ 18979 29860
+ 29324 29861
+ 29862 21736
= 29859 29863
+ 29861 29329
+ 29865 29857
+ 29866 21741
+ 29857 29324
+ 29868 29861
+ 29869 21745
= 29867 29870
imp 29871 11
imp 29864 29872
imp 29873 11
+ 18136 1587
+ 29875 21752
+ 18141 1597
+ 29877 21755
= 29876 29878
+ 1587 18141
+ 29880 1587
+ 29881 21760
+ 1597 18136
+ 29883 1597
+ 29884 21764
= 29882 29885
imp 29886 11
imp 29879 29887
imp 29888 11
* 46 394
* 42 385
+ 29890 29891
+ 29892 1747
* 124 29893
* 42 394
* 46 385
+ 29895 29896
+ 29897 1755
* 127 29898
+ 29894 29899
* 46 415
* 42 405
+ 29901 29902
+ 29903 1764
+ 29904 1747
* 28 29905
* 42 415
* 46 405
+ 29907 29908
+ 29909 1773
+ 29910 1755
* 37 29911
+ 29906 29912
+ 29900 29913
+ 29914 26263
* 127 29893
* 124 29898
+ 29916 29917
* 37 29905
* 28 29911
+ 29919 29920
+ 29918 29921
+ 29922 26267
= 29915 29923
* 124 29905
* 127 29911
+ 29925 29926
* 37 29893
* 28 29898
+ 29928 29929
+ 29927 29930
+ 29931 29913
+ 29932 26273
* 127 29905
* 124 29911
+ 29934 29935
* 28 29893
* 37 29898
+ 29937 29938
+ 29936 29939
+ 29940 29921
+ 29941 26278
= 29933 29942
imp 29943 11
imp 29924 29944
imp 29945 11
imp 2879 1847
imp 29947 11
imp 29948 11
all 29949
imp 29950 11
imp 29951 11
all 29952
imp 29953 11
imp 29954 11
all 29955
imp 29956 11
imp 29957 11
all 29958
imp 29959 11
imp 29960 11
+ 5116 480
+ 3286 29962
+ 29963 1
+ 5121 488
+ 3291 29965
+ 29966 18
= 29964 29967
+ 494 5127
+ 29969 480
+ 3298 29970
+ 29971 1
+ 503 5133
+ 29973 488
+ 3304 29974
+ 29975 1
= 29972 29976
imp 29977 11
imp 29968 29978
imp 29979 11
imp 29980 11
all 29981
imp 29982 11
imp 29983 11
all 29984
imp 29985 11
imp 29986 11
all 29987
imp 29988 11
imp 29989 11
all 29990
imp 29991 11
imp 29992 11
all 29993
imp 29994 11
imp 29995 11
all 29996
imp 29997 11
imp 29998 11
all 29999
imp 30000 11
imp 30001 11
all 30002
imp 30003 11
+ 3286 1161
+ 30005 1
+ 3291 1169
+ 30007 18
= 30006 30008
+ 3298 1179
+ 30010 1
+ 3304 1188
+ 30012 1
= 30011 30013
imp 30014 11
imp 30009 30015
imp 30016 11
imp 30017 11
all 30018
imp 30019 11
imp 30020 11
all 30021
imp 30022 11
imp 30023 11
all 30024
imp 30025 11
imp 30026 11
all 30027
imp 30028 11
imp 30029 11
all 30030
imp 30031 11
imp 30032 11
all 30033
imp 30034 11
imp 30035 11
all 30036
imp 30037 11
imp 30038 11
all 30039
imp 30040 11
+ 770 1994
+ 30042 1161
+ 30043 1
+ 788 2003
+ 30045 1169
+ 30046 18
= 30044 30047
+ 2010 756
+ 30049 1994
+ 30050 1179
+ 30051 1
+ 2020 740
+ 30053 2003
+ 30054 1188
+ 30055 1
= 30052 30056
imp 30057 11
imp 30048 30058
imp 30059 11
imp 30060 11
all 30061
imp 30062 11
imp 30063 11
all 30064
imp 30065 11
imp 30066 11
all 30067
imp 30068 11
imp 30069 11
all 30070
imp 30071 11
imp 30072 11
all 30073
imp 30074 11
imp 30075 11
all 30076
imp 30077 11
imp 30078 11
all 30079
imp 30080 11
imp 30081 11
all 30082
imp 30083 11
imp 7043 1091
imp 30085 11
imp 30086 11
imp 30087 2066
imp 30088 11
imp 30089 11
imp 8968 30090
imp 30091 11
imp 30092 11
imp 30084 30093
imp 30094 11
imp 30095 11
imp 30041 30096
imp 30097 11
imp 30098 11
imp 30004 30099
imp 30100 11
imp 30101 11
imp 1884 30102
imp 30103 11
imp 30104 11
imp 29961 30105
imp 30106 11
imp 30107 11
imp 29946 30108
imp 30109 11
imp 30110 11
imp 1741 30111
imp 30112 11
imp 30113 11
imp 26260 30114
imp 30115 11
imp 30116 11
imp 21788 30117
imp 30118 11
imp 30119 11
imp 29889 30120
imp 30121 11
imp 30122 11
imp 29874 30123
imp 30124 11
imp 30125 11
all 30126
imp 30127 11
imp 30128 11
all 30129
imp 30130 11
imp 30131 11
all 30132
imp 30133 11
imp 30134 11
all 30135
imp 30136 11
imp 30137 11
all 30138
imp 30139 11
imp 30140 11
all 30141
imp 30142 11
imp 30143 11
all 30144
imp 30145 11
imp 30146 11
all 30147
imp 30148 11
imp 30149 11
all 30150
imp 30151 11
imp 30152 11
all 30153
imp 30154 11
imp 30155 11
all 30156
imp 30157 11
imp 30158 11
all 30159
imp 30160 11
imp 30161 11
all 30162
imp 30163 11
imp 30164 11
all 30165
imp 30166 11
spec 29853 311 14896
+ 29860 18135
+ 29538 30169
+ 30170 21266
* 1530 46
+ 18573 30172
+ 29533 30173
+ 30174 21270
= 30171 30175
+ 30173 29538
+ 30177 30169
+ 30178 21276
+ 30169 29533
+ 30180 30173
+ 30181 21280
= 30179 30182
imp 30183 11
imp 30176 30184
imp 30185 11
+ 16945 1586
+ 17708 30187
+ 30188 21287
+ 16950 1596
+ 17713 30190
+ 30191 21290
= 30189 30192
+ 30187 17713
+ 30194 30187
+ 30195 21295
+ 30190 17708
+ 30197 30190
+ 30198 21299
= 30196 30199
imp 30200 11
imp 30193 30201
imp 30202 11
* 67 385
+ 29895 30204
* 65 405
+ 1745 30206
+ 30205 30207
* 127 30208
* 67 394
+ 30210 29891
* 65 415
+ 30212 1754
+ 30211 30213
* 37 30214
+ 30209 30215
* 67 405
+ 29907 30217
* 65 394
+ 30219 1763
+ 30218 30220
+ 30221 30207
* 46 30222
* 67 415
+ 30224 29902
* 65 385
+ 1771 30226
+ 30225 30227
+ 30228 30213
* 28 30229
+ 30223 30230
+ 30216 30231
+ 30232 26106
* 37 30208
* 127 30214
+ 30234 30235
* 28 30222
* 46 30229
+ 30237 30238
+ 30236 30239
+ 30240 26110
= 30233 30241
* 127 30222
* 37 30229
+ 30243 30244
* 28 30208
* 46 30214
+ 30246 30247
+ 30245 30248
+ 30249 30231
+ 30250 26116
* 37 30222
* 127 30229
+ 30252 30253
* 46 30208
* 28 30214
+ 30255 30256
+ 30254 30257
+ 30258 30239
+ 30259 26121
= 30251 30260
imp 30261 11
imp 30242 30262
imp 30263 11
= 1844 2205
imp 30265 11
imp 2203 30266
imp 30267 11
imp 30268 11
all 30269
imp 30270 11
imp 30271 11
all 30272
imp 30273 11
imp 30274 11
all 30275
imp 30276 11
imp 30277 11
all 30278
imp 30279 11
imp 30280 11
+ 3584 479
+ 4618 30282
+ 2664 30283
+ 30284 1
+ 3576 487
+ 4623 30286
+ 2670 30287
+ 30288 18
= 30285 30289
+ 3562 493
+ 30291 4629
+ 30292 30282
+ 2678 30293
+ 30294 1
+ 3568 502
+ 30296 4635
+ 30297 30286
+ 2685 30298
+ 30299 1
= 30295 30300
imp 30301 11
imp 30290 30302
imp 30303 11
imp 30304 11
all 30305
imp 30306 11
imp 30307 11
all 30308
imp 30309 11
imp 30310 11
all 30311
imp 30312 11
imp 30313 11
all 30314
imp 30315 11
imp 30316 11
all 30317
imp 30318 11
imp 30319 11
all 30320
imp 30321 11
imp 30322 11
all 30323
imp 30324 11
imp 30325 11
all 30326
imp 30327 11
+ 2664 1161
+ 30329 1
+ 2670 1169
+ 30331 18
= 30330 30332
+ 2678 1179
+ 30334 1
+ 2685 1188
+ 30336 1
= 30335 30337
imp 30338 11
imp 30333 30339
imp 30340 11
imp 30341 11
all 30342
imp 30343 11
imp 30344 11
all 30345
imp 30346 11
imp 30347 11
all 30348
imp 30349 11
imp 30350 11
all 30351
imp 30352 11
imp 30353 11
all 30354
imp 30355 11
imp 30356 11
all 30357
imp 30358 11
imp 30359 11
all 30360
imp 30361 11
imp 30362 11
all 30363
imp 30364 11
+ 161 1993
+ 2266 30366
+ 30367 1161
+ 30368 1
+ 179 2002
+ 2275 30370
+ 30371 1169
+ 30372 18
= 30369 30373
+ 141 2009
+ 30375 2286
+ 30376 30366
+ 30377 1179
+ 30378 1
+ 121 2019
+ 30380 2297
+ 30381 30370
+ 30382 1188
+ 30383 1
= 30379 30384
imp 30385 11
imp 30374 30386
imp 30387 11
imp 30388 11
all 30389
imp 30390 11
imp 30391 11
all 30392
imp 30393 11
imp 30394 11
all 30395
imp 30396 11
imp 30397 11
all 30398
imp 30399 11
imp 30400 11
all 30401
imp 30402 11
imp 30403 11
all 30404
imp 30405 11
imp 30406 11
all 30407
imp 30408 11
imp 30409 11
all 30410
imp 30411 11
= 5583 1089
imp 30413 11
imp 6565 30414
imp 30415 11
imp 30416 11
imp 30417 2066
imp 30418 11
imp 30419 11
imp 8467 30420
imp 30421 11
imp 30422 11
imp 30412 30423
imp 30424 11
imp 30425 11
imp 30365 30426
imp 30427 11
imp 30428 11
imp 30328 30429
imp 30430 11
imp 30431 11
imp 1884 30432
imp 30433 11
imp 30434 11
imp 30281 30435
imp 30436 11
imp 30437 11
imp 30264 30438
imp 30439 11
imp 30440 11
imp 1741 30441
imp 30442 11
imp 30443 11
imp 26103 30444
imp 30445 11
imp 30446 11
imp 21323 30447
imp 30448 11
imp 30449 11
imp 30203 30450
imp 30451 11
imp 30452 11
imp 30186 30453
imp 30454 11
imp 30455 11
all 30456
imp 30457 11
imp 30458 11
all 30459
imp 30460 11
imp 30461 11
all 30462
imp 30463 11
imp 30464 11
all 30465
imp 30466 11
imp 30467 11
all 30468
imp 30469 11
imp 30470 11
all 30471
imp 30472 11
imp 30473 11
all 30474
imp 30475 11
imp 30476 11
all 30477
imp 30478 11
imp 30479 11
all 30480
imp 30481 11
imp 30482 11
all 30483
imp 30484 11
imp 30485 11
all 30486
imp 30487 11
imp 30488 11
all 30489
imp 30490 11
imp 30491 11
all 30492
imp 30493 11
spec 30165 318 14896
+ 30172 17707
+ 29861 30496
+ 30497 20780
* 1530 42
+ 18135 30499
+ 29857 30500
+ 30501 20785
= 30498 30502
+ 30500 29861
+ 30504 30496
+ 30505 20791
+ 30496 29857
+ 30507 30500
+ 30508 20795
= 30506 30509
imp 30510 11
imp 30503 30511
imp 30512 11
+ 17315 16509
+ 30514 20802
+ 17320 16514
+ 30516 20805
= 30515 30517
+ 16509 17320
+ 30519 16509
+ 30520 20810
+ 16514 17315
+ 30522 16514
+ 30523 20814
= 30521 30524
imp 30525 11
imp 30518 30526
imp 30527 11
+ 30210 30226
* 70 415
* 72 405
+ 30530 30531
+ 30529 30532
* 37 30533
+ 30219 30204
* 72 415
* 70 405
+ 30536 30537
+ 30535 30538
* 28 30539
+ 30534 30540
+ 30224 30206
* 72 394
* 70 385
+ 30543 30544
+ 30542 30545
+ 30546 30532
* 42 30547
+ 30212 30217
* 70 394
* 72 385
+ 30550 30551
+ 30549 30552
+ 30553 30538
* 46 30554
+ 30548 30555
+ 30541 30556
+ 30557 25950
* 28 30533
* 37 30539
+ 30559 30560
* 46 30547
* 42 30554
+ 30562 30563
+ 30561 30564
+ 30565 25954
= 30558 30566
* 37 30547
* 28 30554
+ 30568 30569
* 46 30533
* 42 30539
+ 30571 30572
+ 30570 30573
+ 30574 30556
+ 30575 25960
* 28 30547
* 37 30554
+ 30577 30578
* 42 30533
* 46 30539
+ 30580 30581
+ 30579 30582
+ 30583 30564
+ 30584 25965
= 30576 30585
imp 30586 11
imp 30567 30587
imp 30588 11
+ 741 1161
+ 30590 1
+ 757 1169
+ 30592 18
= 30591 30593
+ 775 1179
+ 30595 1
+ 793 1188
+ 30597 1
= 30596 30598
imp 30599 11
imp 30594 30600
imp 30601 11
imp 30602 11
all 30603
imp 30604 11
imp 30605 11
all 30606
imp 30607 11
imp 30608 11
all 30609
imp 30610 11
imp 30611 11
all 30612
imp 30613 11
imp 30614 11
all 30615
imp 30616 11
imp 30617 11
all 30618
imp 30619 11
imp 30620 11
all 30621
imp 30622 11
imp 30623 11
all 30624
imp 30625 11
+ 130 1161
+ 30627 1
+ 146 1169
+ 30629 18
= 30628 30630
+ 164 1179
+ 30632 1
+ 182 1188
+ 30634 1
= 30633 30635
imp 30636 11
imp 30631 30637
imp 30638 11
imp 30639 11
all 30640
imp 30641 11
imp 30642 11
all 30643
imp 30644 11
imp 30645 11
all 30646
imp 30647 11
imp 30648 11
all 30649
imp 30650 11
imp 30651 11
all 30652
imp 30653 11
imp 30654 11
all 30655
imp 30656 11
imp 30657 11
all 30658
imp 30659 11
imp 30660 11
all 30661
imp 30662 11
imp 6087 2066
imp 30664 11
imp 30665 11
imp 7999 30666
imp 30667 11
imp 30668 11
imp 30663 30669
imp 30670 11
imp 30671 11
imp 30626 30672
imp 30673 11
imp 30674 11
imp 4189 30675
imp 30676 11
imp 30677 11
imp 1884 30678
imp 30679 11
imp 30680 11
imp 64 30681
imp 30682 11
imp 30683 11
imp 30589 30684
imp 30685 11
imp 30686 11
imp 1741 30687
imp 30688 11
imp 30689 11
imp 20847 30690
imp 30691 11
imp 30692 11
imp 20838 30693
imp 30694 11
imp 30695 11
imp 30528 30696
imp 30697 11
imp 30698 11
imp 30513 30699
imp 30700 11
imp 30701 11
all 30702
imp 30703 11
imp 30704 11
all 30705
imp 30706 11
imp 30707 11
all 30708
imp 30709 11
imp 30710 11
all 30711
imp 30712 11
imp 30713 11
all 30714
imp 30715 11
imp 30716 11
all 30717
imp 30718 11
imp 30719 11
all 30720
imp 30721 11
imp 30722 11
all 30723
imp 30724 11
imp 30725 11
all 30726
imp 30727 11
imp 30728 11
all 30729
imp 30730 11
imp 30731 11
all 30732
imp 30733 11
imp 30734 11
all 30735
imp 30736 11
spec 30492 316 14896
+ 30499 17314
+ 30173 30739
+ 30740 20405
* 1530 67
+ 17707 30742
+ 30169 30743
+ 30744 20410
= 30741 30745
+ 30743 30173
+ 30747 30739
+ 30748 20416
+ 30739 30169
+ 30750 30743
+ 30751 20420
= 30749 30752
imp 30753 11
imp 30746 30754
imp 30755 11
+ 16946 16077
+ 30757 20427
+ 16951 16083
+ 30759 20430
= 30758 30760
+ 16077 16951
+ 30762 16077
+ 30763 20435
+ 16083 16946
+ 30765 16083
+ 30766 20439
= 30764 30767
imp 30768 11
imp 30761 30769
imp 30770 11
+ 1332 1620
+ 30772 1624
+ 30773 20446
+ 1323 1630
+ 30775 1634
+ 30776 20449
= 30774 30777
+ 1624 30775
+ 30779 1624
+ 30780 20454
+ 1634 30772
+ 30782 1634
+ 30783 20458
= 30781 30784
imp 30785 11
imp 30778 30786
imp 30787 11
+ 23469 30551
* 93 415
+ 30790 30537
+ 30789 30791
* 28 30792
+ 3151 30226
* 93 405
+ 30530 30795
+ 30794 30796
* 46 30797
+ 30793 30798
+ 30212 30531
* 93 385
+ 2506 30801
+ 30800 30802
+ 30803 30791
* 67 30804
+ 30536 30206
+ 445 30544
+ 30806 30807
+ 30808 30796
* 42 30809
+ 30805 30810
+ 30799 30811
+ 30812 25802
* 46 30792
* 28 30797
+ 30814 30815
* 42 30804
* 67 30809
+ 30817 30818
+ 30816 30819
+ 30820 25805
= 30813 30821
* 28 30804
* 46 30809
+ 30823 30824
* 42 30792
* 67 30797
+ 30826 30827
+ 30825 30828
+ 30829 30811
+ 30830 25810
* 46 30804
* 28 30809
+ 30832 30833
* 67 30792
* 42 30797
+ 30835 30836
+ 30834 30837
+ 30838 30819
+ 30839 25814
= 30831 30840
imp 30841 11
imp 30822 30842
imp 30843 11
= 1863 3541
imp 30845 1869
imp 30846 11
imp 30847 11
all 30848
imp 30849 11
imp 30850 11
all 30851
imp 30852 11
imp 30853 11
all 30854
imp 30855 11
imp 30856 11
all 30857
imp 30858 11
imp 30859 11
+ 148 1156
+ 30861 1160
+ 3561 30862
+ 30863 1
+ 132 1164
+ 30865 1168
+ 3567 30866
+ 30867 18
= 30864 30868
+ 187 1176
+ 1174 30870
+ 30871 1160
+ 3575 30872
+ 30873 1
+ 169 1185
+ 1183 30875
+ 30876 1168
+ 3583 30877
+ 30878 1
= 30874 30879
imp 30880 11
imp 30869 30881
imp 30882 11
imp 30883 11
all 30884
imp 30885 11
imp 30886 11
all 30887
imp 30888 11
imp 30889 11
all 30890
imp 30891 11
imp 30892 11
all 30893
imp 30894 11
imp 30895 11
all 30896
imp 30897 11
imp 30898 11
all 30899
imp 30900 11
imp 30901 11
all 30902
imp 30903 11
imp 30904 11
all 30905
imp 30906 11
+ 144 1276
+ 2285 30908
+ 30909 30862
+ 30910 1
+ 128 1286
+ 2296 30912
+ 30913 30866
+ 30914 18
= 30911 30915
+ 176 1263
+ 30917 2276
+ 30918 30908
+ 30919 30872
+ 30920 1
+ 158 1254
+ 30922 2267
+ 30923 30912
+ 30924 30877
+ 30925 1
= 30921 30926
imp 30927 11
imp 30916 30928
imp 30929 11
imp 30930 11
all 30931
imp 30932 11
imp 30933 11
all 30934
imp 30935 11
imp 30936 11
all 30937
imp 30938 11
imp 30939 11
all 30940
imp 30941 11
imp 30942 11
all 30943
imp 30944 11
imp 30945 11
all 30946
imp 30947 11
imp 30948 11
all 30949
imp 30950 11
imp 30951 11
all 30952
imp 30953 11
= 3490 2057
imp 30955 2062
imp 30956 11
imp 30957 11
imp 30958 11
imp 5588 30959
imp 30960 11
imp 30961 11
imp 7521 30962
imp 30963 11
imp 30964 11
imp 30954 30965
imp 30966 11
imp 30967 11
imp 30907 30968
imp 30969 11
imp 30970 11
imp 3617 30971
imp 30972 11
imp 30973 11
imp 30860 30974
imp 30975 11
imp 30976 11
imp 3539 30977
imp 30978 11
imp 30979 11
imp 30844 30980
imp 30981 11
imp 30982 11
imp 1741 30983
imp 30984 11
imp 30985 11
imp 20472 30986
imp 30987 11
imp 30988 11
imp 30788 30989
imp 30990 11
imp 30991 11
imp 30771 30992
imp 30993 11
imp 30994 11
imp 30756 30995
imp 30996 11
imp 30997 11
all 30998
imp 30999 11
imp 31000 11
all 31001
imp 31002 11
imp 31003 11
all 31004
imp 31005 11
imp 31006 11
all 31007
imp 31008 11
imp 31009 11
all 31010
imp 31011 11
imp 31012 11
all 31013
imp 31014 11
imp 31015 11
all 31016
imp 31017 11
imp 31018 11
all 31019
imp 31020 11
imp 31021 11
all 31022
imp 31023 11
imp 31024 11
all 31025
imp 31026 11
imp 31027 11
all 31028
imp 31029 11
spec 30735 394 14896
+ 30742 16945
+ 30500 31032
+ 31033 19930
* 1530 65
+ 17314 31035
+ 30496 31036
+ 31037 19935
= 31034 31038
+ 31036 30500
+ 31040 31032
+ 31041 19941
+ 31032 30496
+ 31043 31036
+ 31044 19945
= 31042 31045
imp 31046 11
imp 31039 31047
imp 31048 11
+ 16509 1324
+ 31050 19952
+ 16514 1333
+ 31052 19955
= 31051 31053
+ 1324 16514
+ 31055 1324
+ 31056 19960
+ 1333 16509
+ 31058 1333
+ 31059 19964
= 31057 31060
imp 31061 11
imp 31054 31062
imp 31063 11
+ 1339 1624
+ 31065 19971
+ 1346 1634
+ 31067 19974
= 31066 31068
+ 1624 1346
+ 31070 1624
+ 31071 19979
+ 1634 1339
+ 31073 1634
+ 31074 19983
= 31072 31075
imp 31076 11
imp 31069 31077
imp 31078 11
* 91 415
+ 31080 30795
+ 23063 31081
* 46 31082
* 91 405
+ 30790 31084
+ 23070 31085
* 42 31086
+ 31083 31087
+ 30538 455
+ 31089 31081
* 65 31090
+ 30532 464
+ 31092 31085
* 67 31093
+ 31091 31094
+ 31088 31095
+ 31096 25658
* 42 31082
* 46 31086
+ 31098 31099
* 67 31090
* 65 31093
+ 31101 31102
+ 31100 31103
+ 31104 25660
= 31097 31105
* 46 31090
* 42 31093
+ 31107 31108
* 67 31082
* 65 31086
+ 31110 31111
+ 31109 31112
+ 31113 31095
+ 31114 25664
* 42 31090
* 46 31093
+ 31116 31117
* 65 31082
* 67 31086
+ 31119 31120
+ 31118 31121
+ 31122 31103
+ 31123 25667
= 31115 31124
imp 31125 11
imp 31106 31126
imp 31127 11
imp 2923 1869
imp 31129 11
imp 31130 11
all 31131
imp 31132 11
imp 31133 11
all 31134
imp 31135 11
imp 31136 11
all 31137
imp 31138 11
imp 31139 11
all 31140
imp 31141 11
imp 31142 11
+ 167 1160
+ 2942 31144
+ 31145 1
+ 185 1168
+ 2948 31147
+ 31148 18
= 31146 31149
+ 1174 152
+ 31151 1160
+ 2956 31152
+ 31153 1
+ 1183 136
+ 31155 1168
+ 2964 31156
+ 31157 1
= 31154 31158
imp 31159 11
imp 31150 31160
imp 31161 11
imp 31162 11
all 31163
imp 31164 11
imp 31165 11
all 31166
imp 31167 11
imp 31168 11
all 31169
imp 31170 11
imp 31171 11
all 31172
imp 31173 11
imp 31174 11
all 31175
imp 31176 11
imp 31177 11
all 31178
imp 31179 11
imp 31180 11
all 31181
imp 31182 11
imp 31183 11
all 31184
imp 31185 11
+ 159 1288
+ 31187 31144
+ 31188 1
+ 177 1278
+ 31190 31147
+ 31191 18
= 31189 31192
+ 1256 145
+ 31194 1288
+ 31195 31152
+ 31196 1
+ 1265 129
+ 31198 1278
+ 31199 31156
+ 31200 1
= 31197 31201
imp 31202 11
imp 31193 31203
imp 31204 11
imp 31205 11
all 31206
imp 31207 11
imp 31208 11
all 31209
imp 31210 11
imp 31211 11
all 31212
imp 31213 11
imp 31214 11
all 31215
imp 31216 11
imp 31217 11
all 31218
imp 31219 11
imp 31220 11
all 31221
imp 31222 11
imp 31223 11
all 31224
imp 31225 11
imp 31226 11
all 31227
imp 31228 11
imp 2872 2062
imp 31230 11
imp 31231 11
imp 31232 11
imp 5092 31233
imp 31234 11
imp 31235 11
imp 7047 31236
imp 31237 11
imp 31238 11
imp 31229 31239
imp 31240 11
imp 31241 11
imp 31186 31242
imp 31243 11
imp 31244 11
imp 2998 31245
imp 31246 11
imp 31247 11
imp 31143 31248
imp 31249 11
imp 31250 11
imp 2920 31251
imp 31252 11
imp 31253 11
imp 31128 31254
imp 31255 11
imp 31256 11
imp 1741 31257
imp 31258 11
imp 31259 11
imp 19997 31260
imp 31261 11
imp 31262 11
imp 31079 31263
imp 31264 11
imp 31265 11
imp 31064 31266
imp 31267 11
imp 31268 11
imp 31049 31269
imp 31270 11
imp 31271 11
all 31272
imp 31273 11
imp 31274 11
all 31275
imp 31276 11
imp 31277 11
all 31278
imp 31279 11
imp 31280 11
all 31281
imp 31282 11
imp 31283 11
all 31284
imp 31285 11
imp 31286 11
all 31287
imp 31288 11
imp 31289 11
all 31290
imp 31291 11
imp 31292 11
all 31293
imp 31294 11
imp 31295 11
all 31296
imp 31297 11
imp 31298 11
all 31299
imp 31300 11
spec 31028 385 14896
+ 31035 16508
+ 30743 31303
+ 31304 19463
* 1530 72
+ 16945 31306
+ 30739 31307
+ 31308 19468
= 31305 31309
+ 31307 30743
+ 31311 31303
+ 31312 19474
+ 31303 30739
+ 31314 31307
+ 31315 19478
= 31313 31316
imp 31317 11
imp 31310 31318
imp 31319 11
+ 16077 16088
+ 31321 19485
+ 16083 16094
+ 31323 19488
= 31322 31324
+ 16088 16083
+ 31326 16088
+ 31327 19493
+ 16094 16077
+ 31329 16094
+ 31330 19497
= 31328 31331
imp 31332 11
imp 31325 31333
imp 31334 11
+ 1368 1623
+ 21126 31336
+ 31337 19504
+ 1381 1633
+ 21130 31339
+ 31340 19507
= 31338 31341
+ 31336 21130
+ 31343 31336
+ 31344 19512
+ 31339 21126
+ 31346 31339
+ 31347 19516
= 31345 31348
imp 31349 11
imp 31342 31350
imp 31351 11
* 93 0
+ 22643 31353
+ 21503 31084
+ 31354 31355
* 42 31356
* 70 0
+ 463 31358
* 91 3
+ 31360 3410
+ 31359 31361
* 67 31362
+ 31357 31363
* 70 3
+ 31365 30795
+ 31366 21967
+ 31367 31355
* 72 31368
* 93 3
+ 31370 30537
+ 31371 21973
+ 31372 31361
* 65 31373
+ 31369 31374
+ 31364 31375
+ 31376 25515
* 67 31356
* 42 31362
+ 31378 31379
* 65 31368
* 72 31373
+ 31381 31382
+ 31380 31383
+ 31384 25517
= 31377 31385
* 42 31368
* 67 31373
+ 31387 31388
* 65 31356
* 72 31362
+ 31390 31391
+ 31389 31392
+ 31393 31375
+ 31394 25521
* 67 31368
* 42 31373
+ 31396 31397
* 72 31356
* 65 31362
+ 31399 31400
+ 31398 31401
+ 31402 31383
+ 31403 25524
= 31395 31404
imp 31405 11
imp 31386 31406
imp 31407 11
= 1866 2249
imp 31409 11
imp 2247 31410
imp 31411 11
imp 31412 11
all 31413
imp 31414 11
imp 31415 11
all 31416
imp 31417 11
imp 31418 11
all 31419
imp 31420 11
imp 31421 11
all 31422
imp 31423 11
imp 31424 11
+ 401 1159
+ 2457 31426
+ 2268 31427
+ 31428 1
+ 411 1167
+ 2461 31430
+ 2277 31431
+ 31432 18
= 31429 31433
+ 388 1173
+ 31435 2467
+ 31436 31426
+ 2288 31437
+ 31438 1
+ 379 1182
+ 31440 2472
+ 31441 31430
+ 2299 31442
+ 31443 1
= 31439 31444
imp 31445 11
imp 31434 31446
imp 31447 11
imp 31448 11
all 31449
imp 31450 11
imp 31451 11
all 31452
imp 31453 11
imp 31454 11
all 31455
imp 31456 11
imp 31457 11
all 31458
imp 31459 11
imp 31460 11
all 31461
imp 31462 11
imp 31463 11
all 31464
imp 31465 11
imp 31466 11
all 31467
imp 31468 11
imp 31469 11
all 31470
imp 31471 11
+ 1277 1266
+ 30917 31473
+ 31474 31427
+ 31475 1
+ 1287 1257
+ 30922 31477
+ 31478 31431
+ 31479 18
= 31476 31480
+ 1264 1283
+ 31482 30912
+ 31483 31473
+ 31484 31437
+ 31485 1
+ 1255 1273
+ 31487 30908
+ 31488 31477
+ 31489 31442
+ 31490 1
= 31486 31491
imp 31492 11
imp 31481 31493
imp 31494 11
imp 31495 11
all 31496
imp 31497 11
imp 31498 11
all 31499
imp 31500 11
imp 31501 11
all 31502
imp 31503 11
imp 31504 11
all 31505
imp 31506 11
imp 31507 11
all 31508
imp 31509 11
imp 31510 11
all 31511
imp 31512 11
imp 31513 11
all 31514
imp 31515 11
imp 31516 11
all 31517
imp 31518 11
= 4 2060
imp 31520 11
imp 2195 31521
imp 31522 11
imp 31523 11
imp 31524 11
imp 4594 31525
imp 31526 11
imp 31527 11
imp 6569 31528
imp 31529 11
imp 31530 11
imp 31519 31531
imp 31532 11
imp 31533 11
imp 31472 31534
imp 31535 11
imp 31536 11
imp 2334 31537
imp 31538 11
imp 31539 11
imp 31425 31540
imp 31541 11
imp 31542 11
imp 2244 31543
imp 31544 11
imp 31545 11
imp 31408 31546
imp 31547 11
imp 31548 11
imp 1741 31549
imp 31550 11
imp 31551 11
imp 19530 31552
imp 31553 11
imp 31554 11
imp 31352 31555
imp 31556 11
imp 31557 11
imp 31335 31558
imp 31559 11
imp 31560 11
imp 31320 31561
imp 31562 11
imp 31563 11
all 31564
imp 31565 11
imp 31566 11
all 31567
imp 31568 11
imp 31569 11
all 31570
imp 31571 11
imp 31572 11
all 31573
imp 31574 11
imp 31575 11
all 31576
imp 31577 11
imp 31578 11
all 31579
imp 31580 11
imp 31581 11
all 31582
imp 31583 11
imp 31584 11
all 31585
imp 31586 11
imp 31587 11
all 31588
imp 31589 11
spec 31299 415 14896
+ 31306 16076
+ 31036 31592
+ 31593 18982
* 1530 70
+ 16508 31595
+ 31032 31596
+ 31597 18987
= 31594 31598
+ 31596 31036
+ 31600 31592
+ 31601 18993
+ 31592 31032
+ 31603 31596
+ 31604 18997
= 31602 31605
imp 31606 11
imp 31599 31607
imp 31608 11
+ 1324 1339
+ 31610 19004
+ 1333 1346
+ 31612 19007
= 31611 31613
+ 1339 1333
+ 31615 1339
+ 31616 19012
+ 1346 1324
+ 31618 1346
+ 31619 19016
= 31617 31620
imp 31621 11
imp 31614 31622
imp 31623 11
+ 1382 1378
+ 31625 19023
+ 1369 1384
+ 31627 19026
= 31626 31628
+ 1378 1369
+ 31630 1378
+ 31631 19031
+ 1384 1382
+ 31633 1384
+ 31634 19035
= 31632 31635
imp 31636 11
imp 31629 31637
imp 31638 11
+ 31353 31360
* 98 8
+ 21032 31641
+ 31640 31642
* 67 31643
+ 21972 31370
* 98 6
* 96 8
+ 31646 31647
+ 31645 31648
* 65 31649
+ 31644 31650
* 93 6
* 91 8
+ 31652 31653
+ 31654 21497
+ 31655 31642
* 70 31656
* 91 6
* 93 8
+ 31658 31659
+ 31660 21504
+ 31661 31648
* 72 31662
+ 31657 31663
+ 31651 31664
+ 31665 19052
* 65 31643
* 67 31649
+ 31667 31668
* 72 31656
* 70 31662
+ 31670 31671
+ 31669 31672
+ 31673 19056
= 31666 31674
* 67 31656
* 65 31662
+ 31676 31677
* 72 31643
* 70 31649
+ 31679 31680
+ 31678 31681
+ 31682 31664
+ 31683 19062
* 65 31656
* 67 31662
+ 31685 31686
* 70 31643
* 72 31649
+ 31688 31689
+ 31687 31690
+ 31691 31672
+ 31692 19067
= 31684 31693
imp 31694 11
imp 31675 31695
imp 31696 11
+ 130 384
+ 31698 1
+ 146 393
+ 31700 18
= 31699 31701
+ 164 404
+ 31703 1
+ 182 414
+ 31705 1
= 31704 31706
imp 31707 11
imp 31702 31708
imp 31709 11
imp 31710 11
all 31711
imp 31712 11
imp 31713 11
all 31714
imp 31715 11
imp 31716 11
all 31717
imp 31718 11
imp 31719 11
all 31720
imp 31721 11
imp 31722 11
all 31723
imp 31724 11
imp 31725 11
all 31726
imp 31727 11
imp 31728 11
all 31729
imp 31730 11
imp 31731 11
all 31732
imp 31733 11
imp 15 11
imp 4116 31735
imp 31736 11
imp 31737 11
imp 6087 31738
imp 31739 11
imp 31740 11
imp 1320 31741
imp 31742 11
imp 31743 11
imp 31734 31744
imp 31745 11
imp 31746 11
imp 220 31747
imp 31748 11
imp 31749 11
imp 1321 31750
imp 31751 11
imp 31752 11
imp 90 31753
imp 31754 11
imp 31755 11
imp 31697 31756
imp 31757 11
imp 31758 11
imp 1741 31759
imp 31760 11
imp 31761 11
imp 19049 31762
imp 31763 11
imp 31764 11
imp 31639 31765
imp 31766 11
imp 31767 11
imp 31624 31768
imp 31769 11
imp 31770 11
imp 31609 31771
imp 31772 11
imp 31773 11
all 31774
imp 31775 11
imp 31776 11
all 31777
imp 31778 11
imp 31779 11
all 31780
imp 31781 11
imp 31782 11
all 31783
imp 31784 11
imp 31785 11
all 31786
imp 31787 11
imp 31788 11
all 31789
imp 31790 11
imp 31791 11
all 31792
imp 31793 11
imp 31794 11
all 31795
imp 31796 11
spec 31588 405 14896
+ 31595 1322
+ 31307 31799
+ 31800 18576
* 1530 93
+ 16076 31802
+ 31303 31803
+ 31804 18581
= 31801 31805
+ 31803 31307
+ 31807 31799
+ 31808 18587
+ 31799 31303
+ 31810 31803
+ 31811 18591
= 31809 31812
imp 31813 11
imp 31806 31814
imp 31815 11
+ 16088 21126
+ 31817 18598
+ 16094 21130
+ 31819 18601
= 31818 31820
+ 21126 16094
+ 31822 21126
+ 31823 18606
+ 21130 16088
+ 31825 21130
+ 31826 18610
= 31824 31827
imp 31828 11
imp 31821 31829
imp 31830 11
+ 20254 19312
+ 31832 18617
+ 20258 19316
+ 31834 18620
= 31833 31835
+ 19312 20258
+ 31837 19312
+ 31838 18625
+ 19316 20254
+ 31840 19316
+ 31841 18629
= 31839 31842
imp 31843 11
imp 31836 31844
imp 31845 11
+ 1593 864
+ 31847 1657
+ 31848 7307
+ 31847 1661
+ 31850 7784
= 31849 31851
+ 1593 1665
+ 859 31853
+ 31854 1657
+ 31855 6357
* 601 311
+ 31857 864
+ 859 31858
+ 31859 1661
+ 31860 6834
= 31856 31861
imp 31862 11
imp 31852 31863
imp 31864 11
+ 1117 1680
+ 31866 1684
+ 31867 19
* 385 3
* 3 385
+ 31869 31870
+ 31871 1692
+ 31872 16
= 31868 31873
+ 3437 1697
* 415 3
+ 31876 1700
+ 31875 31877
+ 31878 1684
+ 31879 24
+ 1705 2834
* 405 3
+ 31882 1709
+ 31881 31883
+ 31884 1692
+ 31885 22
= 31880 31886
imp 31887 11
imp 31874 31888
imp 31889 11
+ 1164 743
+ 31891 747
+ 31892 119
+ 1156 759
+ 31894 763
+ 31895 116
= 31893 31896
+ 1185 780
+ 778 31898
+ 31899 747
+ 31900 123
+ 1176 798
+ 796 31902
+ 31903 763
+ 31904 126
= 31901 31905
imp 31906 11
imp 31897 31907
imp 31908 11
imp 31909 11
imp 31890 31910
imp 31911 11
imp 31912 11
all 31913
imp 31914 11
imp 31915 11
all 31916
imp 31917 11
imp 31918 11
all 31919
imp 31920 11
imp 31921 11
all 31922
imp 31923 11
+ 31360 31646
* 96 313
+ 1143 31926
+ 31925 31927
* 65 31928
+ 21503 31658
* 0 313
+ 31647 31931
+ 31930 31932
* 72 31933
+ 31929 31934
* 98 313
+ 31653 31936
+ 31937 21026
+ 31938 31927
* 93 31939
* 91 313
+ 31641 31941
+ 31942 21033
+ 31943 31932
* 70 31944
+ 31940 31945
+ 31935 31946
+ 31947 18646
* 72 31928
* 65 31933
+ 31949 31950
* 70 31939
* 93 31944
+ 31952 31953
+ 31951 31954
+ 31955 18650
= 31948 31956
* 65 31939
* 72 31944
+ 31958 31959
* 70 31928
* 93 31933
+ 31961 31962
+ 31960 31963
+ 31964 31946
+ 31965 18656
* 72 31939
* 65 31944
+ 31967 31968
* 93 31928
* 70 31933
+ 31970 31971
+ 31969 31972
+ 31973 31954
+ 31974 18661
= 31966 31975
imp 31976 11
imp 31957 31977
imp 31978 11
imp 3560 11
+ 30909 3726
+ 31981 1
+ 30913 3728
+ 31983 18
= 31982 31984
+ 30919 3732
+ 31986 1
+ 30924 3735
+ 31988 1
= 31987 31989
imp 31990 11
imp 31985 31991
imp 31992 11
imp 31993 11
all 31994
imp 31995 11
imp 31996 11
all 31997
imp 31998 11
imp 31999 11
all 32000
imp 32001 11
imp 32002 11
all 32003
imp 32004 11
imp 32005 11
all 32006
imp 32007 11
imp 32008 11
all 32009
imp 32010 11
imp 32011 11
all 32012
imp 32013 11
imp 32014 11
all 32015
imp 32016 11
+ 30909 3777
+ 32018 1
+ 30913 3779
+ 32020 18
= 32019 32021
+ 30919 3783
+ 32023 1
+ 30924 3786
+ 32025 1
= 32024 32026
imp 32027 11
imp 32022 32028
imp 32029 11
imp 32030 11
all 32031
imp 32032 11
imp 32033 11
all 32034
imp 32035 11
imp 32036 11
all 32037
imp 32038 11
imp 32039 11
all 32040
imp 32041 11
imp 32042 11
all 32043
imp 32044 11
imp 32045 11
all 32046
imp 32047 11
imp 32048 11
all 32049
imp 32050 11
imp 32051 11
all 32052
imp 32053 11
+ 1267 1907
+ 31482 32055
+ 32056 3777
+ 32057 1
+ 1258 1917
+ 31487 32059
+ 32060 3779
+ 32061 18
= 32058 32062
+ 1284 1894
+ 32064 31477
+ 32065 32055
+ 32066 3783
+ 32067 1
+ 1274 1885
+ 32069 31473
+ 32070 32059
+ 32071 3786
+ 32072 1
= 32068 32073
imp 32074 11
imp 32063 32075
imp 32076 11
imp 32077 11
all 32078
imp 32079 11
imp 32080 11
all 32081
imp 32082 11
imp 32083 11
all 32084
imp 32085 11
imp 32086 11
all 32087
imp 32088 11
imp 32089 11
all 32090
imp 32091 11
imp 32092 11
all 32093
imp 32094 11
imp 32095 11
all 32096
imp 32097 11
imp 32098 11
all 32099
imp 32100 11
= 9 1085
imp 32102 11
imp 2196 32103
imp 32104 11
imp 32105 11
imp 32106 11
imp 3495 32107
imp 32108 11
imp 32109 11
imp 5588 32110
imp 32111 11
imp 32112 11
imp 32101 32113
imp 32114 11
imp 32115 11
imp 32054 32116
imp 32117 11
imp 32118 11
imp 32017 32119
imp 32120 11
imp 32121 11
imp 22065 32122
imp 32123 11
imp 32124 11
imp 31980 32125
imp 32126 11
imp 32127 11
imp 31979 32128
imp 32129 11
imp 32130 11
imp 31924 32131
imp 32132 11
imp 32133 11
imp 31865 32134
imp 32135 11
imp 32136 11
imp 31846 32137
imp 32138 11
imp 32139 11
imp 31831 32140
imp 32141 11
imp 32142 11
imp 31816 32143
imp 32144 11
imp 32145 11
all 32146
imp 32147 11
imp 32148 11
all 32149
imp 32150 11
imp 32151 11
all 32152
imp 32153 11
imp 32154 11
all 32155
imp 32156 11
imp 32157 11
all 32158
imp 32159 11
imp 32160 11
all 32161
imp 32162 11
imp 32163 11
all 32164
imp 32165 11
spec 31795 116 14896
+ 31802 1332
+ 31596 32168
+ 32169 18138
* 1530 91
+ 1322 32171
+ 31592 32172
+ 32173 18143
= 32170 32174
+ 32172 31596
+ 32176 32168
+ 32177 18149
+ 32168 31592
+ 32179 32172
+ 32180 18153
= 32178 32181
imp 32182 11
imp 32175 32183
imp 32184 11
+ 1339 1382
+ 32186 18160
+ 1346 1369
+ 32188 18163
= 32187 32189
+ 1382 1346
+ 32191 1382
+ 32192 18168
+ 1369 1339
+ 32194 1369
+ 32195 18172
= 32193 32196
imp 32197 11
imp 32190 32198
imp 32199 11
+ 1378 1584
+ 32201 18179
+ 1384 1594
+ 32203 18182
= 32202 32204
+ 1584 1384
+ 32206 1584
+ 32207 18187
+ 1594 1378
+ 32209 1594
+ 32210 18191
= 32208 32211
imp 32212 11
imp 32205 32213
imp 32214 11
+ 18006 1657
+ 32216 6834
+ 18006 1661
+ 32218 7307
= 32217 32219
* 601 316
+ 1585 32221
+ 859 32222
+ 32223 1657
+ 32224 5876
* 601 318
+ 32226 1596
+ 859 32227
+ 32228 1661
+ 32229 6357
= 32225 32230
imp 32231 11
imp 32220 32232
imp 32233 11
+ 1129 1684
+ 32235 19
+ 1121 1692
+ 32237 16
= 32236 32238
* 6 415
* 8 405
+ 32240 32241
* 415 6
* 405 8
+ 32243 32244
+ 32242 32245
+ 32246 1684
+ 32247 24
* 8 415
+ 32249 2819
* 405 6
* 415 8
+ 32251 32252
+ 32250 32253
+ 32254 1692
+ 32255 22
= 32248 32256
imp 32257 11
imp 32239 32258
imp 32259 11
+ 1174 747
+ 32261 119
+ 1183 763
+ 32263 116
= 32262 32264
+ 778 1168
+ 32266 747
+ 32267 123
+ 796 1160
+ 32269 763
+ 32270 126
= 32268 32271
imp 32272 11
imp 32265 32273
imp 32274 11
imp 32275 11
imp 32260 32276
imp 32277 11
imp 32278 11
all 32279
imp 32280 11
imp 32281 11
all 32282
imp 32283 11
imp 32284 11
all 32285
imp 32286 11
imp 32287 11
all 32288
imp 32289 11
* 0 311
+ 20154 32291
+ 31648 32292
* 72 32293
* 3 311
+ 31931 32295
+ 31642 32296
* 70 32297
+ 32294 32298
* 96 311
+ 31936 32300
+ 32301 1135
+ 32302 32292
* 91 32303
* 98 311
+ 31926 32305
+ 32306 1144
+ 32307 32296
* 93 32308
+ 32304 32309
+ 32299 32310
+ 32311 18208
* 70 32293
* 72 32297
+ 32313 32314
* 93 32303
* 91 32308
+ 32316 32317
+ 32315 32318
+ 32319 18212
= 32312 32320
* 72 32303
* 70 32308
+ 32322 32323
* 93 32293
* 91 32297
+ 32325 32326
+ 32324 32327
+ 32328 32310
+ 32329 18218
* 70 32303
* 72 32308
+ 32331 32332
* 91 32293
* 93 32297
+ 32334 32335
+ 32333 32336
+ 32337 32318
+ 32338 18223
= 32330 32339
imp 32340 11
imp 32321 32341
imp 32342 11
imp 2941 11
+ 31187 3109
+ 32345 1
+ 31190 3111
+ 32347 18
= 32346 32348
+ 31195 3115
+ 32350 1
+ 31199 3118
+ 32352 1
= 32351 32353
imp 32354 11
imp 32349 32355
imp 32356 11
imp 32357 11
all 32358
imp 32359 11
imp 32360 11
all 32361
imp 32362 11
imp 32363 11
all 32364
imp 32365 11
imp 32366 11
all 32367
imp 32368 11
imp 32369 11
all 32370
imp 32371 11
imp 32372 11
all 32373
imp 32374 11
imp 32375 11
all 32376
imp 32377 11
imp 32378 11
all 32379
imp 32380 11
+ 31187 3162
+ 32382 1
+ 31190 3164
+ 32384 18
= 32383 32385
+ 31195 3168
+ 32387 1
+ 31199 3171
+ 32389 1
= 32388 32390
imp 32391 11
imp 32386 32392
imp 32393 11
imp 32394 11
all 32395
imp 32396 11
imp 32397 11
all 32398
imp 32399 11
imp 32400 11
all 32401
imp 32402 11
imp 32403 11
all 32404
imp 32405 11
imp 32406 11
all 32407
imp 32408 11
imp 32409 11
all 32410
imp 32411 11
imp 32412 11
all 32413
imp 32414 11
imp 32415 11
all 32416
imp 32417 11
+ 1275 1919
+ 32419 3162
+ 32420 1
+ 1285 1909
+ 32422 3164
+ 32423 18
= 32421 32424
+ 1887 1268
+ 32426 1919
+ 32427 3168
+ 32428 1
+ 1896 1259
+ 32430 1909
+ 32431 3171
+ 32432 1
= 32429 32433
imp 32434 11
imp 32425 32435
imp 32436 11
imp 32437 11
all 32438
imp 32439 11
imp 32440 11
all 32441
imp 32442 11
imp 32443 11
all 32444
imp 32445 11
imp 32446 11
all 32447
imp 32448 11
imp 32449 11
all 32450
imp 32451 11
imp 32452 11
all 32453
imp 32454 11
imp 32455 11
all 32456
imp 32457 11
imp 32458 11
all 32459
imp 32460 11
imp 1087 11
imp 10 32462
imp 32463 11
imp 32464 11
imp 32465 11
imp 2876 32466
imp 32467 11
imp 32468 11
imp 5092 32469
imp 32470 11
imp 32471 11
imp 32461 32472
imp 32473 11
imp 32474 11
imp 32418 32475
imp 32476 11
imp 32477 11
imp 32381 32478
imp 32479 11
imp 32480 11
imp 21596 32481
imp 32482 11
imp 32483 11
imp 32344 32484
imp 32485 11
imp 32486 11
imp 32343 32487
imp 32488 11
imp 32489 11
imp 32290 32490
imp 32491 11
imp 32492 11
imp 32234 32493
imp 32494 11
imp 32495 11
imp 32215 32496
imp 32497 11
imp 32498 11
imp 32200 32499
imp 32500 11
imp 32501 11
imp 32185 32502
imp 32503 11
imp 32504 11
all 32505
imp 32506 11
imp 32507 11
all 32508
imp 32509 11
imp 32510 11
all 32511
imp 32512 11
imp 32513 11
all 32514
imp 32515 11
imp 32516 11
all 32517
imp 32518 11
imp 32519 11
all 32520
imp 32521 11
spec 32164 119 14896
+ 32171 1325
+ 31803 32524
+ 32525 17710
* 1530 98
+ 1332 32527
+ 31799 32528
+ 32529 17715
= 32526 32530
+ 32528 31803
+ 32532 32524
+ 32533 17721
+ 32524 31799
+ 32535 32528
+ 32536 17725
= 32534 32537
imp 32538 11
imp 32531 32539
imp 32540 11
+ 21126 20254
+ 32542 17732
+ 21130 20258
+ 32544 17735
= 32543 32545
+ 20254 21130
+ 32547 20254
+ 32548 17740
+ 20258 21126
+ 32550 20258
+ 32551 17744
= 32549 32552
imp 32553 11
imp 32546 32554
imp 32555 11
+ 19312 18435
+ 32557 17751
+ 19316 18439
+ 32559 17754
= 32558 32560
+ 18435 19316
+ 32562 18435
+ 32563 17759
+ 18439 19312
+ 32565 18439
+ 32566 17763
= 32564 32567
imp 32568 11
imp 32561 32569
imp 32570 11
* 601 385
+ 32572 858
+ 17578 32573
+ 32574 6357
+ 1630 1660
+ 17578 32576
+ 32577 6834
= 32575 32578
+ 1630 858
* 601 394
+ 1596 32581
+ 32580 32582
+ 32583 32573
+ 32584 5378
+ 32221 1619
+ 32580 32586
+ 32587 32576
+ 32588 5876
= 32585 32589
imp 32590 11
imp 32579 32591
imp 32592 11
* 405 311
+ 32594 1760
+ 19192 32595
+ 32596 19
+ 18315 1691
+ 19197 32598
+ 32599 16
= 32597 32600
+ 19201 1769
* 405 313
+ 19203 32603
+ 32602 32604
+ 32605 32595
+ 32606 24
+ 18759 32241
+ 32244 18758
+ 32608 32609
+ 32610 32598
+ 32611 22
= 32607 32612
imp 32613 11
imp 32601 32614
imp 32615 11
+ 16731 746
+ 17500 32617
+ 32618 119
+ 16725 762
+ 17504 32620
+ 32621 116
= 32619 32622
+ 16714 777
+ 32624 17509
+ 32625 32617
+ 32626 123
+ 16719 795
+ 32628 17514
+ 32629 32620
+ 32630 126
= 32627 32631
imp 32632 11
imp 32623 32633
imp 32634 11
imp 32635 11
imp 32616 32636
imp 32637 11
imp 32638 11
all 32639
imp 32640 11
imp 32641 11
all 32642
imp 32643 11
imp 32644 11
all 32645
imp 32646 11
imp 32647 11
all 32648
imp 32649 11
* 3 318
+ 19686 32651
+ 31932 32652
* 70 32653
* 6 318
+ 32295 32655
+ 31927 32656
* 93 32657
+ 32654 32658
* 0 318
+ 32300 32660
+ 32661 20149
+ 32662 32652
* 98 32663
* 96 318
+ 32291 32665
+ 32666 20155
+ 32667 32656
* 91 32668
+ 32664 32669
+ 32659 32670
+ 32671 17780
* 93 32653
* 70 32657
+ 32673 32674
* 91 32663
* 98 32668
+ 32676 32677
+ 32675 32678
+ 32679 17784
= 32672 32680
* 70 32663
* 93 32668
+ 32682 32683
* 91 32653
* 98 32657
+ 32685 32686
+ 32684 32687
+ 32688 32670
+ 32689 17790
* 93 32663
* 70 32668
+ 32691 32692
* 98 32653
* 91 32657
+ 32694 32695
+ 32693 32696
+ 32697 32678
+ 32698 17795
= 32690 32699
imp 32700 11
imp 32681 32701
imp 32702 11
imp 2265 11
+ 31474 2459
+ 32705 1
+ 31478 2463
+ 32707 18
= 32706 32708
+ 31484 2469
+ 32710 1
+ 31489 2474
+ 32712 1
= 32711 32713
imp 32714 11
imp 32709 32715
imp 32716 11
imp 32717 11
all 32718
imp 32719 11
imp 32720 11
all 32721
imp 32722 11
imp 32723 11
all 32724
imp 32725 11
imp 32726 11
all 32727
imp 32728 11
imp 32729 11
all 32730
imp 32731 11
imp 32732 11
all 32733
imp 32734 11
imp 32735 11
all 32736
imp 32737 11
imp 32738 11
all 32739
imp 32740 11
+ 31474 2526
+ 32742 1
+ 31478 2530
+ 32744 18
= 32743 32745
+ 31484 2536
+ 32747 1
+ 31489 2541
+ 32749 1
= 32748 32750
imp 32751 11
imp 32746 32752
imp 32753 11
imp 32754 11
all 32755
imp 32756 11
imp 32757 11
all 32758
imp 32759 11
imp 32760 11
all 32761
imp 32762 11
imp 32763 11
all 32764
imp 32765 11
imp 32766 11
all 32767
imp 32768 11
imp 32769 11
all 32770
imp 32771 11
imp 32772 11
all 32773
imp 32774 11
imp 32775 11
all 32776
imp 32777 11
+ 1908 1897
+ 32064 32779
+ 32780 2526
+ 32781 1
+ 1918 1888
+ 32069 32783
+ 32784 2530
+ 32785 18
= 32782 32786
+ 1895 1914
+ 32788 32059
+ 32789 32779
+ 32790 2536
+ 32791 1
+ 1886 1904
+ 32793 32055
+ 32794 32783
+ 32795 2541
+ 32796 1
= 32792 32797
imp 32798 11
imp 32787 32799
imp 32800 11
imp 32801 11
all 32802
imp 32803 11
imp 32804 11
all 32805
imp 32806 11
imp 32807 11
all 32808
imp 32809 11
imp 32810 11
all 32811
imp 32812 11
imp 32813 11
all 32814
imp 32815 11
imp 32816 11
all 32817
imp 32818 11
imp 32819 11
all 32820
imp 32821 11
imp 32822 11
all 32823
imp 32824 11
= 1086 1088
imp 32826 11
imp 32102 32827
imp 32828 11
imp 32829 11
imp 32830 11
imp 2200 32831
imp 32832 11
imp 32833 11
imp 4594 32834
imp 32835 11
imp 32836 11
imp 32825 32837
imp 32838 11
imp 32839 11
imp 32778 32840
imp 32841 11
imp 32842 11
imp 32741 32843
imp 32844 11
imp 32845 11
imp 21125 32846
imp 32847 11
imp 32848 11
imp 32704 32849
imp 32850 11
imp 32851 11
imp 32703 32852
imp 32853 11
imp 32854 11
imp 32650 32855
imp 32856 11
imp 32857 11
imp 32593 32858
imp 32859 11
imp 32860 11
imp 32571 32861
imp 32862 11
imp 32863 11
imp 32556 32864
imp 32865 11
imp 32866 11
imp 32541 32867
imp 32868 11
imp 32869 11
all 32870
imp 32871 11
imp 32872 11
all 32873
imp 32874 11
imp 32875 11
all 32876
imp 32877 11
imp 32878 11
all 32879
imp 32880 11
imp 32881 11
all 32882
imp 32883 11
spec 32520 126 14896
+ 32527 1326
+ 32172 32886
+ 32887 17317
* 1530 96
+ 1325 32889
+ 32168 32890
+ 32891 17322
= 32888 32892
+ 32890 32172
+ 32894 32886
+ 32895 17328
+ 32886 32168
+ 32897 32890
+ 32898 17332
= 32896 32899
imp 32900 11
imp 32893 32901
imp 32902 11
+ 31625 17339
+ 31627 17342
= 32904 32905
+ 31631 17347
+ 31634 17351
= 32907 32908
imp 32909 11
imp 32906 32910
imp 32911 11
+ 1588 17358
+ 1598 17361
= 32913 32914
+ 1604 17366
+ 1610 17370
= 32916 32917
imp 32918 11
imp 32915 32919
imp 32920 11
* 601 415
+ 32922 1633
+ 17185 32923
+ 32924 5876
* 601 405
+ 1622 32926
+ 17185 32927
+ 32928 6357
= 32925 32929
+ 1619 32572
+ 16363 32931
+ 32932 32923
+ 32933 4881
+ 32581 1630
+ 16363 32935
+ 32936 32927
+ 32937 5378
= 32934 32938
imp 32939 11
imp 32930 32940
imp 32941 11
+ 17107 119
+ 17112 116
= 32943 32944
+ 17119 123
+ 17125 126
= 32946 32947
imp 32948 11
imp 32945 32949
imp 32950 11
imp 32951 11
imp 18781 32952
imp 32953 11
imp 32954 11
all 32955
imp 32956 11
imp 32957 11
all 32958
imp 32959 11
imp 32960 11
all 32961
imp 32962 11
imp 32963 11
all 32964
imp 32965 11
* 6 316
+ 19208 32967
+ 32296 32968
* 93 32969
* 8 316
+ 32655 32971
+ 32292 32972
* 91 32973
+ 32970 32974
* 3 316
+ 32660 32976
+ 32977 19680
+ 32978 32968
* 96 32979
* 0 316
+ 32651 32981
+ 32982 19687
+ 32983 32972
* 98 32984
+ 32980 32985
+ 32975 32986
+ 32987 15489
* 91 32969
* 93 32973
+ 32989 32990
* 98 32979
* 96 32984
+ 32992 32993
+ 32991 32994
+ 32995 15493
= 32988 32996
* 93 32979
* 91 32984
+ 32998 32999
* 98 32969
* 96 32973
+ 33001 33002
+ 33000 33003
+ 33004 32986
+ 33005 15499
* 91 32979
* 93 32984
+ 33007 33008
* 96 32969
* 98 32973
+ 33010 33011
+ 33009 33012
+ 33013 32994
+ 33014 15504
= 33006 33015
imp 33016 11
imp 32997 33017
imp 33018 11
+ 1260 481
+ 33020 1
+ 1269 489
+ 33022 18
= 33021 33023
+ 1280 499
+ 33025 1
+ 1290 508
+ 33027 1
= 33026 33028
imp 33029 11
imp 33024 33030
imp 33031 11
imp 33032 11
all 33033
imp 33034 11
imp 33035 11
all 33036
imp 33037 11
imp 33038 11
all 33039
imp 33040 11
imp 33041 11
all 33042
imp 33043 11
imp 33044 11
all 33045
imp 33046 11
imp 33047 11
all 33048
imp 33049 11
imp 33050 11
all 33051
imp 33052 11
imp 33053 11
all 33054
imp 33055 11
imp 1094 11
imp 15 33057
imp 33058 11
imp 33059 11
imp 4116 33060
imp 33061 11
imp 33062 11
imp 1951 33063
imp 33064 11
imp 33065 11
imp 33056 33066
imp 33067 11
imp 33068 11
imp 1320 33069
imp 33070 11
imp 33071 11
imp 1862 33072
imp 33073 11
imp 33074 11
imp 1321 33075
imp 33076 11
imp 33077 11
imp 33019 33078
imp 33079 11
imp 33080 11
imp 32966 33081
imp 33082 11
imp 33083 11
imp 32942 33084
imp 33085 11
imp 33086 11
imp 32921 33087
imp 33088 11
imp 33089 11
imp 32912 33090
imp 33091 11
imp 33092 11
imp 32903 33093
imp 33094 11
imp 33095 11
all 33096
imp 33097 11
imp 33098 11
all 33099
imp 33100 11
imp 33101 11
all 33102
imp 33103 11
imp 33104 11
all 33105
imp 33106 11
spec 32882 123 14896
+ 32889 1375
+ 32528 33109
+ 33110 16948
+ 1326 1546
+ 32524 33112
+ 33113 16953
= 33111 33114
+ 33112 32528
+ 33116 33109
+ 33117 16959
+ 33109 32524
+ 33119 33112
+ 33120 16963
= 33118 33121
imp 33122 11
imp 33115 33123
imp 33124 11
+ 31832 16970
+ 31834 16973
= 33126 33127
+ 31838 16978
+ 31841 16982
= 33129 33130
imp 33131 11
imp 33128 33132
imp 33133 11
+ 18435 17569
+ 33135 16989
+ 18439 17573
+ 33137 16992
= 33136 33138
+ 17569 18439
+ 33140 17569
+ 33141 16997
+ 17573 18435
+ 33143 17573
+ 33144 17001
= 33142 33145
imp 33146 11
imp 33139 33147
imp 33148 11
+ 32926 854
+ 16796 33150
+ 33151 5378
+ 1633 1670
+ 16796 33153
+ 33154 5876
= 33152 33155
+ 1630 32922
+ 15920 33157
+ 33158 33150
+ 33159 1551
+ 32572 1622
+ 15920 33161
+ 33162 33153
+ 33163 4881
= 33160 33164
imp 33165 11
imp 33156 33166
imp 33167 11
+ 16716 119
+ 16721 385
= 33169 33170
+ 16728 123
+ 16734 126
= 33172 33173
imp 33174 11
imp 33171 33175
imp 33176 11
imp 33177 11
imp 18341 33178
imp 33179 11
imp 33180 11
all 33181
imp 33182 11
imp 33183 11
all 33184
imp 33185 11
imp 33186 11
all 33187
imp 33188 11
imp 33189 11
all 33190
imp 33191 11
* 8 394
+ 18771 33193
+ 32656 33194
* 91 33195
+ 32971 1742
+ 32652 33197
* 98 33198
+ 33196 33199
* 6 394
+ 32976 33201
+ 33202 19202
+ 33203 33194
* 0 33204
* 3 394
+ 32967 33206
+ 33207 19209
+ 33208 33197
* 96 33209
+ 33205 33210
+ 33200 33211
* 1571 119
+ 33213 15327
+ 33214 15015
+ 33212 33215
* 98 33195
* 91 33198
+ 33217 33218
* 96 33204
* 0 33209
+ 33220 33221
+ 33219 33222
* 1536 119
+ 33224 15163
+ 33225 15006
+ 33223 33226
= 33216 33227
* 91 33204
* 98 33209
+ 33229 33230
* 96 33195
* 0 33198
+ 33232 33233
+ 33231 33234
+ 33235 33211
* 731 119
+ 33237 14988
+ 15337 33238
+ 33239 15015
+ 33236 33240
* 98 33204
* 91 33209
+ 33242 33243
* 0 33195
* 96 33198
+ 33245 33246
+ 33244 33247
+ 33248 33222
* 1561 119
+ 33250 14996
+ 15342 33251
+ 33252 15006
+ 33249 33253
= 33241 33254
imp 33255 11
imp 33228 33256
imp 33257 11
+ 32056 20189
+ 33259 1
+ 32060 20192
+ 33261 18
= 33260 33262
+ 32066 20197
+ 33264 1
+ 32071 20201
+ 33266 1
= 33265 33267
imp 33268 11
imp 33263 33269
imp 33270 11
imp 33271 11
all 33272
imp 33273 11
imp 33274 11
all 33275
imp 33276 11
imp 33277 11
all 33278
imp 33279 11
imp 33280 11
all 33281
imp 33282 11
imp 33283 11
all 33284
imp 33285 11
imp 33286 11
all 33287
imp 33288 11
imp 33289 11
all 33290
imp 33291 11
imp 33292 11
all 33293
imp 33294 11
+ 1898 2011
+ 32788 33296
+ 33297 20189
+ 33298 1
+ 1889 2021
+ 32793 33300
+ 33301 20192
+ 33302 18
= 33299 33303
+ 1915 1998
+ 33305 32783
+ 33306 33296
+ 33307 20197
+ 33308 1
+ 1905 1989
+ 33310 32779
+ 33311 33300
+ 33312 20201
+ 33313 1
= 33309 33314
imp 33315 11
imp 33304 33316
imp 33317 11
imp 33318 11
all 33319
imp 33320 11
imp 33321 11
all 33322
imp 33323 11
imp 33324 11
all 33325
imp 33326 11
imp 33327 11
all 33328
imp 33329 11
imp 33330 11
all 33331
imp 33332 11
imp 33333 11
all 33334
imp 33335 11
imp 33336 11
all 33337
imp 33338 11
imp 33339 11
all 33340
imp 33341 11
= 1089 2056
imp 33343 11
imp 32826 33344
imp 33345 11
imp 33346 11
imp 33347 11
imp 32106 33348
imp 33349 11
imp 33350 11
imp 3495 33351
imp 33352 11
imp 33353 11
imp 33342 33354
imp 33355 11
imp 33356 11
imp 33295 33357
imp 33358 11
imp 33359 11
imp 32101 33360
imp 33361 11
imp 33362 11
imp 20253 33363
imp 33364 11
imp 33365 11
imp 22065 33366
imp 33367 11
imp 33368 11
imp 33258 33369
imp 33370 11
imp 33371 11
imp 33192 33372
imp 33373 11
imp 33374 11
imp 33168 33375
imp 33376 11
imp 33377 11
imp 33149 33378
imp 33379 11
imp 33380 11
imp 33134 33381
imp 33382 11
imp 33383 11
imp 33125 33384
imp 33385 11
imp 33386 11
all 33387
imp 33388 11
imp 33389 11
all 33390
imp 33391 11
imp 33392 11
all 33393
imp 33394 11
spec 33105 16 14896
+ 32890 1547
+ 33397 16511
+ 32886 1532
+ 33399 16516
= 33398 33400
+ 1532 32890
+ 33402 1547
+ 33403 16522
+ 1547 32886
+ 33405 1532
+ 33406 16526
= 33404 33407
imp 33408 11
imp 33401 33409
imp 33410 11
+ 32201 16533
+ 32203 16536
= 33412 33413
+ 32207 16541
+ 32210 16545
= 33415 33416
imp 33417 11
imp 33414 33418
imp 33419 11
+ 1587 1621
+ 33421 16552
+ 1597 1631
+ 33423 16555
= 33422 33424
+ 1621 1597
+ 33426 1621
+ 33427 16560
+ 1631 1587
+ 33429 1631
+ 33430 16564
= 33428 33431
imp 33432 11
imp 33425 33433
imp 33434 11
+ 16363 1671
+ 33436 4881
+ 16363 1666
+ 33438 5378
= 33437 33439
+ 872 32927
+ 33441 1671
+ 33442 1536
+ 872 32923
+ 33444 1666
+ 33445 1551
= 33443 33446
imp 33447 11
imp 33440 33448
imp 33449 11
+ 16285 405
+ 16290 415
= 33451 33452
+ 16297 123
+ 16303 126
= 33454 33455
imp 33456 11
imp 33453 33457
imp 33458 11
imp 33459 11
imp 17909 33460
imp 33461 11
imp 33462 11
all 33463
imp 33464 11
imp 33465 11
all 33466
imp 33467 11
imp 33468 11
all 33469
imp 33470 11
imp 33471 11
all 33472
imp 33473 11
+ 32972 1752
* 98 33475
+ 32968 1744
* 96 33477
+ 33476 33478
* 8 385
+ 33201 33480
+ 33481 18765
+ 33482 1752
* 3 33483
* 6 385
+ 33193 33485
+ 33486 18772
+ 33487 1744
* 0 33488
+ 33484 33489
+ 33479 33490
* 1561 126
* 1571 123
+ 33492 33493
+ 33494 15165
+ 33491 33495
* 96 33475
* 98 33477
+ 33497 33498
* 0 33483
* 3 33488
+ 33500 33501
+ 33499 33502
* 1571 126
* 1561 123
+ 33504 33505
+ 33506 15170
+ 33503 33507
= 33496 33508
* 98 33483
* 96 33488
+ 33510 33511
* 0 33475
* 3 33477
+ 33513 33514
+ 33512 33515
+ 33516 33490
* 733 126
* 731 123
+ 33518 33519
+ 15175 33520
+ 33521 15165
+ 33517 33522
* 96 33483
* 98 33488
+ 33524 33525
* 3 33475
* 0 33477
+ 33527 33528
+ 33526 33529
+ 33530 33502
* 731 126
* 733 123
+ 33532 33533
+ 15181 33534
+ 33535 15170
+ 33531 33536
= 33523 33537
imp 33538 11
imp 33509 33539
imp 33540 11
+ 32419 19721
+ 33542 1
+ 32422 19724
+ 33544 18
= 33543 33545
+ 32427 19729
+ 33547 1
+ 32431 19733
+ 33549 1
= 33548 33550
imp 33551 11
imp 33546 33552
imp 33553 11
imp 33554 11
all 33555
imp 33556 11
imp 33557 11
all 33558
imp 33559 11
imp 33560 11
all 33561
imp 33562 11
imp 33563 11
all 33564
imp 33565 11
imp 33566 11
all 33567
imp 33568 11
imp 33569 11
all 33570
imp 33571 11
imp 33572 11
all 33573
imp 33574 11
imp 33575 11
all 33576
imp 33577 11
+ 1906 2023
+ 33579 19721
+ 33580 1
+ 1916 2013
+ 33582 19724
+ 33583 18
= 33581 33584
+ 1991 1899
+ 33586 2023
+ 33587 19729
+ 33588 1
+ 2000 1890
+ 33590 2013
+ 33591 19733
+ 33592 1
= 33589 33593
imp 33594 11
imp 33585 33595
imp 33596 11
imp 33597 11
all 33598
imp 33599 11
imp 33600 11
all 33601
imp 33602 11
imp 33603 11
all 33604
imp 33605 11
imp 33606 11
all 33607
imp 33608 11
imp 33609 11
all 33610
imp 33611 11
imp 33612 11
all 33613
imp 33614 11
imp 33615 11
all 33616
imp 33617 11
imp 33618 11
all 33619
imp 33620 11
imp 2058 11
imp 1090 33622
imp 33623 11
imp 33624 11
imp 33625 11
imp 32465 33626
imp 33627 11
imp 33628 11
imp 2876 33629
imp 33630 11
imp 33631 11
imp 33621 33632
imp 33633 11
imp 33634 11
imp 33578 33635
imp 33636 11
imp 33637 11
imp 32461 33638
imp 33639 11
imp 33640 11
imp 19785 33641
imp 33642 11
imp 33643 11
imp 21596 33644
imp 33645 11
imp 33646 11
imp 33541 33647
imp 33648 11
imp 33649 11
imp 33474 33650
imp 33651 11
imp 33652 11
imp 33450 33653
imp 33654 11
imp 33655 11
imp 33435 33656
imp 33657 11
imp 33658 11
imp 33420 33659
imp 33660 11
imp 33661 11
imp 33411 33662
imp 33663 11
imp 33664 11
all 33665
imp 33666 11
imp 33667 11
all 33668
imp 33669 11
spec 33393 19 14896
+ 1531 1370
+ 33112 33672
+ 33673 16080
+ 1368 1533
+ 33109 33675
+ 33676 16085
= 33674 33677
+ 33675 33112
+ 33679 33672
+ 33680 16092
+ 33672 33109
+ 33682 33675
+ 33683 16097
= 33681 33684
imp 33685 11
imp 33678 33686
imp 33687 11
+ 32557 16104
+ 32559 16107
= 33689 33690
+ 32563 16112
+ 32566 16116
= 33692 33693
imp 33694 11
imp 33691 33695
imp 33696 11
+ 17569 16787
+ 33698 16123
+ 17573 16791
+ 33700 16126
= 33699 33701
+ 16787 17573
+ 33703 16787
+ 33704 16131
+ 16791 17569
+ 33706 16791
+ 33707 16135
= 33705 33708
imp 33709 11
imp 33702 33710
imp 33711 11
+ 1665 857
+ 15920 33713
+ 33714 1551
+ 864 1656
+ 15920 33716
+ 33717 4881
= 33715 33718
+ 15910 33153
+ 33720 33713
+ 33721 1571
+ 15910 33150
+ 33723 33716
+ 33724 1536
= 33722 33725
imp 33726 11
imp 33719 33727
imp 33728 11
+ 15835 116
+ 15841 405
= 33730 33731
+ 15849 123
+ 15856 119
= 33733 33734
imp 33735 11
imp 33732 33736
imp 33737 11
imp 33738 11
imp 17475 33739
imp 33740 11
imp 33741 11
all 33742
imp 33743 11
imp 33744 11
all 33745
imp 33746 11
imp 33747 11
all 33748
imp 33749 11
imp 33750 11
all 33751
imp 33752 11
+ 1772 1768
+ 33197 33754
* 96 33755
+ 1743 1753
+ 33194 33757
* 0 33758
+ 33756 33759
+ 33480 1759
+ 33761 18326
+ 33762 33754
* 6 33763
+ 1751 32249
+ 33765 18332
+ 33766 33757
* 3 33767
+ 33764 33768
+ 33760 33769
+ 33519 14995
+ 15008 14991
+ 33771 33772
+ 33770 33773
* 0 33755
* 96 33758
+ 33775 33776
* 3 33763
* 6 33767
+ 33778 33779
+ 33777 33780
+ 33505 14987
+ 15017 14999
+ 33782 33783
+ 33781 33784
= 33774 33785
* 96 33763
* 0 33767
+ 33787 33788
* 3 33755
* 6 33758
+ 33790 33791
+ 33789 33792
+ 33793 33769
+ 14996 15005
* 736 123
+ 33796 15016
+ 33795 33797
+ 33798 33772
+ 33794 33799
* 0 33763
* 96 33767
+ 33801 33802
* 6 33755
* 3 33758
+ 33804 33805
+ 33803 33806
+ 33807 33780
+ 14988 15014
+ 33533 15007
+ 33809 33810
+ 33811 33783
+ 33808 33812
= 33800 33813
imp 33814 11
imp 33786 33815
imp 33816 11
+ 32780 19244
+ 33818 1
+ 32784 19248
+ 33820 18
= 33819 33821
+ 32790 19254
+ 33823 1
+ 32795 19259
+ 33825 1
= 33824 33826
imp 33827 11
imp 33822 33828
imp 33829 11
imp 33830 11
all 33831
imp 33832 11
imp 33833 11
all 33834
imp 33835 11
imp 33836 11
all 33837
imp 33838 11
imp 33839 11
all 33840
imp 33841 11
imp 33842 11
all 33843
imp 33844 11
imp 33845 11
all 33846
imp 33847 11
imp 33848 11
all 33849
imp 33850 11
imp 33851 11
all 33852
imp 33853 11
+ 2012 2001
+ 33305 33855
+ 33856 19244
+ 33857 1
+ 2022 1992
+ 33310 33859
+ 33860 19248
+ 33861 18
= 33858 33862
+ 1999 2018
+ 33864 33300
+ 33865 33855
+ 33866 19254
+ 33867 1
+ 1990 2008
+ 33869 33296
+ 33870 33859
+ 33871 19259
+ 33872 1
= 33868 33873
imp 33874 11
imp 33863 33875
imp 33876 11
imp 33877 11
all 33878
imp 33879 11
imp 33880 11
all 33881
imp 33882 11
imp 33883 11
all 33884
imp 33885 11
imp 33886 11
all 33887
imp 33888 11
imp 33889 11
all 33890
imp 33891 11
imp 33892 11
all 33893
imp 33894 11
imp 33895 11
all 33896
imp 33897 11
imp 33898 11
all 33899
imp 33900 11
= 2057 2059
imp 33902 11
imp 33343 33903
imp 33904 11
imp 33905 11
imp 33906 11
imp 32830 33907
imp 33908 11
imp 33909 11
imp 2200 33910
imp 33911 11
imp 33912 11
imp 33901 33913
imp 33914 11
imp 33915 11
imp 33854 33916
imp 33917 11
imp 33918 11
imp 32825 33919
imp 33920 11
imp 33921 11
imp 19311 33922
imp 33923 11
imp 33924 11
imp 21125 33925
imp 33926 11
imp 33927 11
imp 33817 33928
imp 33929 11
imp 33930 11
imp 33753 33931
imp 33932 11
imp 33933 11
imp 33729 33934
imp 33935 11
imp 33936 11
imp 33712 33937
imp 33938 11
imp 33939 11
imp 33697 33940
imp 33941 11
imp 33942 11
imp 33688 33943
imp 33944 11
imp 33945 11
all 33946
imp 33947 11
spec 33668 22 14896
spec 33946 24 14896
mp 15686 33950 14896
intro 33951
mp 33948 33949 33952
intro 33953
mp 33670 33671 33954
intro 33955
mp 33395 33396 33956
intro 33957
mp 33107 33108 33958
intro 33959
mp 32884 32885 33960
intro 33961
mp 32522 32523 33962
intro 33963
mp 32166 32167 33964
intro 33965
mp 31797 31798 33966
intro 33967
mp 31590 31591 33968
intro 33969
mp 31301 31302 33970
intro 33971
mp 31030 31031 33972
intro 33973
mp 30737 30738 33974
intro 33975
mp 30494 30495 33976
intro 33977
mp 30167 30168 33978
intro 33979
mp 29855 29856 33980
intro 33981
mp 29530 29531 33982
intro 33983
mp 29320 29321 33984
intro 33985
mp 29049 29050 33986
intro 33987
mp 28785 28786 33988
intro 33989
mp 28516 28517 33990
intro 33991
mp 28387 28388 33992
intro 33993
mp 28250 28251 33994
intro 33995
mp 28111 28112 33996
intro 33997
mp 27972 14896 33998
intro 33999
gen 34000
mp 15688 14896 34001
intro 34002
dne 34003
mp 27811 14896 34004
intro 34005
gen 34006
mp 15691 14896 34007
intro 34008
dne 34009
mp 27651 14896 34010
intro 34011
gen 34012
mp 15694 14896 34013
intro 34014
dne 34015
mp 27491 14896 34016
intro 34017
gen 34018
mp 15697 14896 34019
intro 34020
dne 34021
mp 27331 14896 34022
intro 34023
gen 34024
mp 15700 14896 34025
intro 34026
dne 34027
mp 27171 14896 34028
intro 34029
gen 34030
mp 15703 14896 34031
intro 34032
dne 34033
mp 27011 14896 34034
intro 34035
gen 34036
mp 15706 14896 34037
intro 34038
dne 34039
mp 26851 14896 34040
intro 34041
gen 34042
mp 15709 14896 34043
intro 34044
dne 34045
mp 26691 14896 34046
intro 34047
gen 34048
mp 15712 14896 34049
intro 34050
dne 34051
mp 26531 14896 34052
intro 34053
gen 34054
mp 15715 14896 34055
intro 34056
dne 34057
mp 26372 14896 34058
intro 34059
gen 34060
mp 15718 14896 34061
intro 34062
dne 34063
mp 26215 14896 34064
intro 34065
gen 34066
mp 15721 14896 34067
intro 34068
dne 34069
mp 26059 14896 34070
intro 34071
gen 34072
mp 15724 14896 34073
intro 34074
dne 34075
mp 25908 14896 34076
intro 34077
gen 34078
mp 15727 14896 34079
intro 34080
dne 34081
mp 25761 14896 34082
intro 34083
gen 34084
mp 15730 14896 34085
intro 34086
dne 34087
mp 25618 14896 34088
intro 34089
gen 34090
mp 15733 14896 34091
intro 34092
dne 34093
mp 25475 14896 34094
intro 34095
gen 34096
mp 15736 14896 34097
intro 34098
dne 34099
mp 25356 14896 34100
intro 34101
gen 34102
mp 15739 14896 34103
intro 34104
dne 34105
mp 25238 14896 34106
intro 34107
gen 34108
mp 15742 14896 34109
intro 34110
dne 34111
mp 25121 14896 34112
intro 34113
gen 34114
mp 15745 25005 34115
intro 34116
dne 34117
mp 15598 14896 34118
intro 34119
gen 34120
mp 1044 14896 34121
intro 34122
dne 34123
mp 15438 14896 34124
intro 34125
gen 34126
mp 1047 14896 34127
intro 34128
dne 34129
mp 15278 14896 34130
intro 34131
gen 34132
mp 1050 14896 34133
intro 34134
dne 34135
mp 15114 14896 34136
intro 34137
gen 34138
mp 1053 14926 34139
intro 34140
dne 34141
intro 34142
mp 571 14896 14896
intro 34144
intro 34145
mp 573 14896 34146
intro 34147
dne 34148
mp 571 34143 34149
intro 34150
mp 528 14896 14896
intro 34152
intro 34153
mp 573 14896 34154
intro 34155
dne 34156
mp 528 34151 34157
intro 34158
mp 574 14896 14896
intro 34160
intro 34161
mp 576 14896 34162
intro 34163
dne 34164
mp 574 34159 34165
intro 34166
mp 435 14896 14896
intro 34168
intro 34169
mp 576 14896 34170
intro 34171
dne 34172
mp 435 34167 34173
intro 34174
mp 577 14896 14896
intro 34176
intro 34177
mp 579 14896 34178
intro 34179
dne 34180
mp 577 34175 34181
intro 34182
mp 338 14896 14896
intro 34184
intro 34185
mp 579 14896 34186
intro 34187
dne 34188
mp 338 34183 34189
intro 34190
mp 580 14896 14896
intro 34192
intro 34193
mp 582 14896 34194
intro 34195
dne 34196
mp 580 34191 34197
intro 34198
mp 271 14896 14896
intro 34200
intro 34201
mp 582 14896 34202
intro 34203
dne 34204
mp 271 34199 34205
intro 34206
mp 583 14896 14896
intro 34208
intro 34209
mp 585 14896 34210
intro 34211
dne 34212
mp 583 34207 34213
intro 34214
mp 220 14896 14896
intro 34216
intro 34217
mp 585 14896 34218
intro 34219
dne 34220
mp 220 34215 34221
intro 34222
mp 586 14896 14896
intro 34224
intro 34225
mp 588 14896 34226
intro 34227
dne 34228
mp 586 34223 34229
intro 34230
mp 115 14896 14896
intro 34232
intro 34233
mp 588 14896 34234
intro 34235
dne 34236
mp 115 34231 34237
intro 34238
mp 589 14896 14896
intro 34240
intro 34241
mp 591 14896 34242
intro 34243
dne 34244
mp 589 34239 34245
intro 34246
mp 90 14896 14896
intro 34248
intro 34249
mp 591 14896 34250
intro 34251
dne 34252
mp 90 34247 34253
intro 34254
mp 592 14896 14896
intro 34256
intro 34257
mp 594 14896 34258
intro 34259
dne 34260
mp 592 34255 34261
intro 34262
mp 64 14896 14896
intro 34264
intro 34265
mp 594 14896 34266
intro 34267
dne 34268
mp 64 34263 34269
intro 34270
mp 595 14896 14896
intro 34272
intro 34273
mp 597 14896 34274
intro 34275
dne 34276
mp 595 34271 34277
intro 34278
mp 15 14896 14896
intro 34280
intro 34281
mp 597 14896 34282
intro 34283
dne 34284
mp 15 34279 34285
intro 34286
mp 598 34287 14896
intro 34288
gen 34289
gen 34290
gen 34291
gen 34292
gen 34293
gen 34294
gen 34295
gen 34296
gen 34297
gen 34298
gen 34299
gen 34300
gen 34301
gen 34302
gen 34303
gen 34304
gen 34305
gen 34306
gen 34307
gen 34308
gen 34309
gen 34310
gen 34311
gen 34312
gen 34313
gen 34314
gen 34315
gen 34316
intro 34317
intro 34318
intro 34319
intro 14896
mp 2193 34320 34321
intro 34322
mp 1084 34323 34321"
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
