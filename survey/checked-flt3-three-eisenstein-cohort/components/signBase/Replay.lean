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
* 24 1
* 15 4
+ 64 65
* 35 8
* 45 11
+ 67 68
+ 66 69
v n6
+ 70 71
* 15 1
* 24 4
+ 73 74
* 45 8
* 35 11
+ 76 77
+ 75 78
v n7
+ 79 80
= 72 81
* 24 8
* 15 11
+ 83 84
* 45 1
* 35 4
+ 86 87
+ 85 88
+ 89 69
v n4
+ 90 91
* 15 8
* 24 11
+ 93 94
* 35 1
* 45 4
+ 96 97
+ 95 98
+ 99 78
v n5
+ 100 101
= 92 102
imp 103 48
imp 82 104
imp 105 48
imp 106 48
all 107
imp 108 48
imp 109 48
all 110
imp 111 48
imp 112 48
all 113
imp 114 48
imp 115 48
all 116
imp 117 48
+ 14 71
+ 23 80
= 119 120
+ 34 91
+ 44 101
= 122 123
imp 124 48
imp 121 125
imp 126 48
imp 127 48
all 128
imp 129 48
imp 130 48
all 131
imp 132 48
imp 133 48
all 134
imp 135 48
imp 136 48
all 137
imp 138 48
imp 118 139
imp 63 140
all 141
all 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
v n19
* 154 1
v n18
* 156 4
+ 155 157
v n16
* 159 8
v n17
* 161 11
+ 160 162
+ 158 163
+ 164 3
* 156 1
* 154 4
+ 166 167
* 161 8
* 159 11
+ 169 170
+ 168 171
+ 172 0
= 165 173
* 154 8
* 156 11
+ 175 176
* 161 1
* 159 4
+ 178 179
+ 177 180
+ 181 163
+ 182 7
* 156 8
* 154 11
+ 184 185
* 159 1
* 161 4
+ 187 188
+ 186 189
+ 190 171
+ 191 10
= 183 192
imp 193 48
imp 174 194
imp 195 48
imp 196 48
all 197
imp 198 48
imp 199 48
all 200
imp 201 48
imp 202 48
all 203
imp 204 48
imp 205 48
all 206
imp 207 48
+ 164 15
+ 172 24
= 209 210
+ 182 35
+ 191 45
= 212 213
imp 214 48
imp 211 215
imp 216 48
imp 217 48
all 218
imp 219 48
imp 220 48
all 221
imp 222 48
imp 223 48
all 224
imp 225 48
imp 226 48
all 227
imp 228 48
* 80 154
* 71 156
+ 230 231
* 91 161
* 101 159
+ 233 234
+ 232 235
* 1 0
* 4 3
+ 237 238
* 11 10
* 8 7
+ 240 241
+ 239 242
+ 236 243
+ 244 15
* 71 154
* 80 156
+ 246 247
* 101 161
* 91 159
+ 249 250
+ 248 251
* 4 0
* 1 3
+ 253 254
* 8 10
* 11 7
+ 256 257
+ 255 258
+ 252 259
+ 260 24
= 245 261
* 80 161
* 71 159
+ 263 264
* 101 154
* 91 156
+ 266 267
+ 265 268
+ 269 235
* 1 10
* 4 7
+ 271 272
* 8 0
* 11 3
+ 274 275
+ 273 276
+ 277 242
+ 270 278
+ 279 35
* 71 161
* 80 159
+ 281 282
* 91 154
* 101 156
+ 284 285
+ 283 286
+ 287 251
* 4 10
* 1 7
+ 289 290
* 11 0
* 8 3
+ 292 293
+ 291 294
+ 295 258
+ 288 296
+ 297 45
= 280 298
imp 299 48
imp 262 300
imp 301 48
imp 302 48
all 303
imp 304 48
imp 305 48
all 306
imp 307 48
imp 308 48
all 309
imp 310 48
imp 311 48
all 312
imp 313 48
imp 314 48
all 315
imp 316 48
imp 317 48
all 318
imp 319 48
imp 320 48
all 321
imp 322 48
imp 323 48
all 324
imp 325 48
+ 164 71
+ 172 80
= 327 328
+ 182 91
+ 191 101
= 330 331
imp 332 48
imp 329 333
imp 334 48
imp 335 48
all 336
imp 337 48
imp 338 48
all 339
imp 340 48
imp 341 48
all 342
imp 343 48
imp 344 48
all 345
imp 346 48
imp 326 347
imp 229 348
imp 208 349
all 350
all 351
all 352
all 353
all 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
* 80 0
* 71 3
+ 367 368
* 91 10
* 101 7
+ 370 371
+ 369 372
* 1 24
* 4 15
+ 374 375
* 11 45
* 8 35
+ 377 378
+ 376 379
+ 373 380
z
+ 381 382
* 71 0
* 80 3
+ 384 385
* 101 10
* 91 7
+ 387 388
+ 386 389
* 4 24
* 1 15
+ 391 392
* 8 45
* 11 35
+ 394 395
+ 393 396
+ 390 397
s 382
+ 398 399
= 383 400
* 80 10
* 71 7
+ 402 403
* 101 0
* 91 3
+ 405 406
+ 404 407
+ 408 372
* 1 45
* 4 35
+ 410 411
* 8 24
* 11 15
+ 413 414
+ 412 415
+ 416 379
+ 409 417
+ 418 382
* 71 10
* 80 7
+ 420 421
* 91 0
* 101 3
+ 423 424
+ 422 425
+ 426 389
* 4 45
* 1 35
+ 428 429
* 11 24
* 8 15
+ 431 432
+ 430 433
+ 434 396
+ 427 435
+ 436 382
= 419 437
imp 438 48
imp 401 439
imp 440 48
imp 441 48
all 442
imp 443 48
imp 444 48
all 445
imp 446 48
imp 447 48
all 448
imp 449 48
imp 450 48
all 451
imp 452 48
imp 453 48
all 454
imp 455 48
imp 456 48
all 457
imp 458 48
imp 459 48
all 460
imp 461 48
imp 462 48
all 463
imp 464 48
* 80 24
* 71 15
+ 466 467
* 91 45
* 101 35
+ 469 470
+ 468 471
+ 472 243
+ 473 382
* 71 24
* 80 15
+ 475 476
* 101 45
* 91 35
+ 478 479
+ 477 480
+ 481 259
+ 482 399
= 474 483
* 80 45
* 71 35
+ 485 486
* 101 24
* 91 15
+ 488 489
+ 487 490
+ 491 471
+ 492 278
+ 493 382
* 71 45
* 80 35
+ 495 496
* 91 24
* 101 15
+ 498 499
+ 497 500
+ 501 480
+ 502 296
+ 503 382
= 494 504
imp 505 48
imp 484 506
imp 507 48
imp 508 48
all 509
imp 510 48
imp 511 48
all 512
imp 513 48
imp 514 48
all 515
imp 516 48
imp 517 48
all 518
imp 519 48
imp 520 48
all 521
imp 522 48
imp 523 48
all 524
imp 525 48
imp 526 48
all 527
imp 528 48
imp 529 48
all 530
imp 531 48
imp 465 532
all 533
all 534
all 535
all 536
all 537
all 538
all 539
all 540
+ 236 380
+ 542 382
+ 252 397
+ 544 399
= 543 545
+ 270 417
+ 547 382
+ 288 435
+ 549 382
= 548 550
imp 551 48
imp 546 552
imp 553 48
imp 554 48
all 555
imp 556 48
imp 557 48
all 558
imp 559 48
imp 560 48
all 561
imp 562 48
imp 563 48
all 564
imp 565 48
imp 566 48
all 567
imp 568 48
imp 569 48
all 570
imp 571 48
imp 572 48
all 573
imp 574 48
imp 575 48
all 576
imp 577 48
imp 63 578
imp 465 579
all 580
all 581
all 582
all 583
all 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
* 1 154
* 4 156
+ 593 594
* 11 161
* 8 159
+ 596 597
+ 595 598
+ 373 599
+ 600 382
* 4 154
* 1 156
+ 602 603
* 8 161
* 11 159
+ 605 606
+ 604 607
+ 390 608
+ 609 399
= 601 610
* 1 161
* 4 159
+ 612 613
* 8 154
* 11 156
+ 615 616
+ 614 617
+ 618 598
+ 409 619
+ 620 382
* 4 161
* 1 159
+ 622 623
* 11 154
* 8 156
+ 625 626
+ 624 627
+ 628 607
+ 427 629
+ 630 382
= 621 631
imp 632 48
imp 611 633
imp 634 48
imp 635 48
all 636
imp 637 48
imp 638 48
all 639
imp 640 48
imp 641 48
all 642
imp 643 48
imp 644 48
all 645
imp 646 48
imp 647 48
all 648
imp 649 48
imp 650 48
all 651
imp 652 48
imp 653 48
all 654
imp 655 48
imp 656 48
all 657
imp 658 48
imp 139 659
imp 465 660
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
+ 244 382
+ 260 399
= 674 675
+ 279 382
+ 297 382
= 677 678
imp 679 48
imp 676 680
imp 681 48
imp 682 48
all 683
imp 684 48
imp 685 48
all 686
imp 687 48
imp 688 48
all 689
imp 690 48
imp 691 48
all 692
imp 693 48
imp 694 48
all 695
imp 696 48
imp 697 48
all 698
imp 699 48
imp 700 48
all 701
imp 702 48
imp 703 48
all 704
imp 705 48
* 15 80
* 24 71
+ 707 708
* 45 101
* 35 91
+ 710 711
+ 709 712
+ 14 713
* 24 80
* 15 71
+ 715 716
* 35 101
* 45 91
+ 718 719
+ 717 720
+ 23 721
= 714 722
* 15 101
* 24 91
+ 724 725
* 35 80
* 45 71
+ 727 728
+ 726 729
+ 730 712
+ 34 731
* 24 101
* 15 91
+ 733 734
* 45 80
* 35 71
+ 736 737
+ 735 738
+ 739 720
+ 44 740
= 732 741
imp 742 48
imp 723 743
imp 744 48
imp 745 48
all 746
imp 747 48
imp 748 48
all 749
imp 750 48
imp 751 48
all 752
imp 753 48
imp 754 48
all 755
imp 756 48
imp 757 139
imp 706 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
imp 771 48
imp 673 772
imp 773 48
imp 774 48
imp 592 775
imp 776 48
imp 777 48
imp 541 778
imp 779 48
imp 780 48
imp 366 781
imp 782 48
imp 783 48
imp 153 784
imp 785 48
* 24 24
* 15 15
+ 787 788
* 35 45
* 45 35
+ 790 791
+ 789 792
+ 793 4
* 15 24
* 24 15
+ 795 796
* 45 45
* 35 35
+ 798 799
+ 797 800
+ 801 1
= 794 802
* 24 45
* 15 35
+ 804 805
* 45 24
* 35 15
+ 807 808
+ 806 809
+ 810 792
+ 811 11
* 15 45
* 24 35
+ 813 814
* 35 24
* 45 15
+ 816 817
+ 815 818
+ 819 800
+ 820 8
= 812 821
imp 822 48
imp 803 823
imp 824 48
+ 380 71
+ 397 80
= 826 827
+ 417 91
+ 435 101
= 829 830
imp 831 48
imp 828 832
imp 833 48
imp 834 48
imp 825 835
imp 836 48
imp 837 48
all 838
imp 839 48
imp 840 48
all 841
imp 842 48
imp 843 48
all 844
imp 845 48
imp 846 48
all 847
imp 848 48
imp 849 118
all 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
* 154 154
* 156 156
+ 859 860
* 159 161
* 161 159
+ 862 863
+ 861 864
+ 865 4
* 156 154
* 154 156
+ 867 868
* 161 161
* 159 159
+ 870 871
+ 869 872
+ 873 1
= 866 874
* 154 161
* 156 159
+ 876 877
* 161 154
* 159 156
+ 879 880
+ 878 881
+ 882 864
+ 883 11
* 156 161
* 154 159
+ 885 886
* 159 154
* 161 156
+ 888 889
+ 887 890
+ 891 872
+ 892 8
= 884 893
imp 894 48
imp 875 895
imp 896 48
+ 599 3
+ 608 0
= 898 899
+ 619 7
+ 629 10
= 901 902
imp 903 48
imp 900 904
imp 905 48
imp 906 48
imp 897 907
imp 908 48
imp 909 48
all 910
imp 911 48
imp 912 48
all 913
imp 914 48
imp 915 48
all 916
imp 917 48
imp 918 48
all 919
imp 920 48
+ 721 4
+ 713 1
= 922 923
+ 740 11
+ 731 8
= 925 926
imp 927 48
imp 924 928
imp 929 48
imp 930 347
imp 921 931
all 932
all 933
all 934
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
* 382 1
* 399 4
+ 949 950
* 382 8
* 399 11
+ 952 953
+ 951 954
+ 955 71
* 399 1
* 382 4
+ 957 958
* 399 8
* 382 11
+ 960 961
+ 959 962
+ 963 80
= 956 964
+ 954 959
+ 966 954
+ 967 91
+ 962 951
+ 969 962
+ 970 101
= 968 971
imp 972 48
imp 965 973
imp 974 48
imp 975 48
all 976
imp 977 48
imp 978 48
all 979
imp 980 48
imp 981 48
all 982
imp 983 48
imp 984 48
all 985
imp 986 48
imp 987 48
+ 955 15
+ 963 24
= 989 990
+ 967 35
+ 970 45
= 992 993
imp 994 48
imp 991 995
imp 996 48
imp 997 48
all 998
imp 999 48
imp 1000 48
all 1001
imp 1002 48
imp 1003 48
all 1004
imp 1005 48
imp 1006 48
all 1007
imp 1008 48
imp 1009 48
imp 988 1010
imp 118 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
+ 955 80
+ 963 71
= 1021 1022
+ 967 101
+ 970 91
= 1024 1025
imp 1026 48
imp 1023 1027
imp 1028 48
imp 1029 48
all 1030
imp 1031 48
imp 1032 48
all 1033
imp 1034 48
imp 1035 48
all 1036
imp 1037 48
imp 1038 48
all 1039
imp 1040 48
imp 1041 48
imp 988 1042
all 1043
all 1044
all 1045
all 1046
+ 392 391
+ 395 394
+ 1048 1049
+ 373 1050
+ 1051 382
+ 375 374
+ 378 377
+ 1053 1054
+ 390 1055
+ 1056 399
= 1052 1057
+ 429 428
+ 432 431
+ 1059 1060
+ 1061 1049
+ 409 1062
+ 1063 382
+ 411 410
+ 414 413
+ 1065 1066
+ 1067 1054
+ 427 1068
+ 1069 382
= 1064 1070
imp 1071 48
imp 1058 1072
imp 1073 48
imp 1074 48
all 1075
imp 1076 48
imp 1077 48
all 1078
imp 1079 48
imp 1080 48
all 1081
imp 1082 48
imp 1083 48
all 1084
imp 1085 48
imp 1086 48
all 1087
imp 1088 48
imp 1089 48
all 1090
imp 1091 48
imp 1092 48
all 1093
imp 1094 48
imp 1095 48
all 1096
imp 1097 48
imp 465 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
imp 1107 48
imp 1047 1108
imp 1109 48
imp 1110 48
imp 1020 1111
imp 1112 48
imp 1113 48
imp 948 1114
imp 1115 48
imp 1116 48
imp 858 1117
imp 1118 48
imp 786 1119"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n5
+ 75 17
v n4
v n3
+ 77 78
= 76 79
+ 78 1
= 81 18
+ 75 1
+ 77 5
= 83 84
imp 82 85
imp 80 86
all 87
all 88
all 89
all 90
all 91
all 92
v n11
v n6
+ 94 95
v n10
v n7
+ 97 98
= 96 99
v n9
+ 101 77
v n8
+ 103 75
= 102 104
bot
imp 105 106
imp 100 107
imp 108 106
+ 98 17
+ 95 78
= 110 111
imp 85 106
imp 112 113
imp 114 106
+ 94 17
+ 97 78
= 116 117
+ 101 1
+ 103 5
= 119 120
imp 121 106
imp 118 122
imp 123 106
imp 115 124
imp 109 125
all 126
all 127
all 128
all 129
all 130
all 131
all 132
all 133
all 134
all 135
all 136
all 137
v n15
* 139 78
v n14
* 141 17
+ 140 142
v n12
* 144 5
v n13
* 146 1
+ 145 147
+ 143 148
+ 149 97
* 141 78
* 139 17
+ 151 152
* 146 5
* 144 1
+ 154 155
+ 153 156
+ 157 94
= 150 158
* 139 5
* 141 1
+ 160 161
* 146 78
* 144 17
+ 163 164
+ 162 165
+ 166 148
+ 167 103
* 141 5
* 139 1
+ 169 170
* 144 78
* 146 17
+ 172 173
+ 171 174
+ 175 156
+ 176 101
= 168 177
imp 178 106
imp 159 179
imp 180 106
imp 181 106
all 182
imp 183 106
imp 184 106
all 185
imp 186 106
imp 187 106
all 188
imp 189 106
imp 190 106
all 191
imp 192 106
+ 149 95
+ 157 98
= 194 195
+ 167 77
+ 176 75
= 197 198
imp 199 106
imp 196 200
imp 201 106
imp 202 106
all 203
imp 204 106
imp 205 106
all 206
imp 207 106
imp 208 106
all 209
imp 210 106
imp 211 106
all 212
imp 213 106
imp 115 214
imp 193 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
all 227
+ 5 17
+ 1 78
= 229 230
imp 82 231
all 232
all 233
all 234
all 235
+ 78 95
+ 17 98
= 237 238
+ 5 77
+ 1 75
= 240 241
imp 242 106
imp 239 243
imp 244 106
imp 115 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
+ 98 77
+ 95 75
= 255 256
+ 98 78
+ 77 1
+ 258 259
+ 95 17
+ 75 5
+ 261 262
= 260 263
imp 82 264
imp 257 265
all 266
all 267
all 268
all 269
all 270
all 271
all 272
all 273
* 76 5
* 79 1
+ 275 276
* 77 5
* 75 1
+ 278 279
* 78 5
+ 281 57
+ 280 282
+ 277 283
* 79 5
* 76 1
+ 285 286
* 75 5
* 77 1
+ 288 289
* 78 1
+ 56 291
+ 290 292
+ 287 293
= 284 294
all 295
all 296
all 297
all 298
all 299
all 300
+ 98 75
+ 302 17
* 303 5
+ 95 77
+ 305 78
* 306 1
+ 304 307
* 95 5
* 98 1
+ 309 310
+ 311 280
+ 312 282
+ 308 313
* 306 5
* 303 1
+ 315 316
* 98 5
* 95 1
+ 318 319
+ 320 290
+ 321 292
+ 317 322
= 314 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
= 18 81
imp 82 333
all 334
all 335
all 336
all 337
+ 146 97
+ 101 98
+ 340 77
+ 339 341
+ 25 94
+ 342 343
+ 144 103
+ 345 95
+ 75 78
+ 347 5
+ 346 348
+ 344 349
+ 144 94
+ 103 95
+ 352 75
+ 351 353
+ 78 5
+ 355 97
+ 354 356
+ 146 101
+ 358 98
+ 77 17
+ 360 1
+ 359 361
+ 357 362
= 350 363
all 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376
all 377
+ 146 94
+ 379 17
+ 101 95
+ 380 381
+ 1 77
+ 383 98
+ 382 384
+ 144 97
+ 386 103
+ 387 348
+ 385 388
+ 386 78
+ 103 98
+ 390 391
+ 5 75
+ 393 95
+ 392 394
+ 379 101
+ 396 361
+ 395 397
= 389 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411
all 412
+ 347 1
* 98 414
+ 360 5
* 95 416
+ 415 417
* 95 75
* 98 77
+ 419 420
* 95 78
* 98 17
+ 422 423
+ 421 424
+ 425 320
+ 418 426
* 95 414
* 98 416
+ 428 429
* 98 75
* 95 77
+ 431 432
* 98 78
* 95 17
+ 434 435
+ 433 436
+ 437 311
+ 430 438
= 427 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
* 75 78
* 77 17
+ 449 450
* 451 5
* 77 78
* 75 17
+ 453 454
* 455 1
+ 452 456
* 77 282
* 75 292
+ 458 459
+ 457 460
* 455 5
* 451 1
+ 462 463
* 75 282
* 77 292
+ 465 466
+ 464 467
= 461 468
all 469
all 470
all 471
all 472
all 473
all 474
* 75 81
* 77 18
+ 476 477
+ 455 290
+ 478 479
* 77 81
* 75 18
+ 481 482
+ 451 280
+ 483 484
= 480 485
all 486
all 487
all 488
all 489
all 490
all 491
* 94 98
* 97 95
+ 493 494
* 103 75
* 101 77
+ 496 497
+ 495 498
* 499 78
* 97 98
* 94 95
+ 501 502
* 101 75
* 103 77
+ 504 505
+ 503 506
* 507 17
+ 500 508
* 97 75
* 94 77
+ 510 511
* 103 98
* 101 95
+ 513 514
+ 512 515
+ 516 506
* 517 5
* 94 75
* 97 77
+ 519 520
* 101 98
* 103 95
+ 522 523
+ 521 524
+ 525 498
* 526 1
+ 518 527
+ 509 528
+ 436 280
* 97 530
+ 424 290
* 94 532
+ 531 533
+ 320 451
+ 535 280
* 101 536
+ 311 455
+ 538 290
* 103 539
+ 537 540
+ 534 541
+ 529 542
* 507 78
* 499 17
+ 544 545
* 526 5
* 517 1
+ 547 548
+ 546 549
* 94 530
* 97 532
+ 551 552
* 103 536
* 101 539
+ 554 555
+ 553 556
+ 550 557
= 543 558
* 499 5
* 507 1
+ 560 561
* 526 78
* 517 17
+ 563 564
+ 562 565
+ 566 528
* 97 536
* 94 539
+ 568 569
* 103 530
* 101 532
+ 571 572
+ 570 573
+ 574 541
+ 567 575
* 507 5
* 499 1
+ 577 578
* 517 78
* 526 17
+ 580 581
+ 579 582
+ 583 549
* 94 536
* 97 539
+ 585 586
* 101 530
* 103 532
+ 588 589
+ 587 590
+ 591 556
+ 584 592
= 576 593
imp 594 106
imp 559 595
imp 596 106
all 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
= 293 283
imp 80 610
all 611
all 612
all 613
all 614
all 615
all 616
= 530 532
imp 82 618
imp 257 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
+ 139 97
+ 141 94
= 629 630
+ 146 103
+ 144 101
= 632 633
imp 634 106
imp 631 635
imp 636 106
* 139 98
* 141 95
+ 638 639
* 144 75
* 146 77
+ 641 642
+ 640 643
* 97 78
* 94 17
+ 645 646
* 101 5
* 103 1
+ 648 649
+ 647 650
+ 644 651
* 141 98
* 139 95
+ 653 654
* 146 75
* 144 77
+ 656 657
+ 655 658
* 94 78
* 97 17
+ 660 661
* 103 5
* 101 1
+ 663 664
+ 662 665
+ 659 666
= 652 667
* 139 75
* 141 77
+ 669 670
* 146 98
* 144 95
+ 672 673
+ 671 674
+ 675 643
* 97 5
* 94 1
+ 677 678
* 103 78
* 101 17
+ 680 681
+ 679 682
+ 683 650
+ 676 684
* 141 75
* 139 77
+ 686 687
* 144 98
* 146 95
+ 689 690
+ 688 691
+ 692 658
* 94 5
* 97 1
+ 694 695
* 101 78
* 103 17
+ 697 698
+ 696 699
+ 700 665
+ 693 701
= 685 702
imp 703 106
imp 668 704
imp 705 106
imp 115 706
imp 637 707
all 708
all 709
all 710
all 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
+ 149 507
+ 157 499
= 725 726
+ 167 517
+ 176 526
= 728 729
imp 730 106
imp 727 731
imp 732 106
imp 733 106
all 734
imp 735 106
imp 736 106
all 737
imp 738 106
imp 739 106
all 740
imp 741 106
imp 742 106
all 743
imp 744 106
imp 193 745
all 746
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
* 94 94
* 97 97
+ 759 760
* 103 101
* 101 103
+ 762 763
+ 761 764
+ 765 17
* 97 94
* 94 97
+ 767 768
* 101 101
* 103 103
+ 770 771
+ 769 772
+ 773 78
= 766 774
* 94 101
* 97 103
+ 776 777
* 101 94
* 103 97
+ 779 780
+ 778 781
+ 782 764
+ 783 1
* 97 101
* 94 103
+ 785 786
* 103 94
* 101 97
+ 788 789
+ 787 790
+ 791 772
+ 792 5
= 784 793
imp 794 106
imp 775 795
imp 796 106
* 78 94
* 17 97
+ 798 799
* 1 101
* 5 103
+ 801 802
+ 800 803
+ 804 95
* 17 94
* 78 97
+ 806 807
* 5 101
* 1 103
+ 809 810
+ 808 811
+ 812 98
= 805 813
* 78 101
* 17 103
+ 815 816
* 5 94
* 1 97
+ 818 819
+ 817 820
+ 821 803
+ 822 77
* 17 101
* 78 103
+ 824 825
* 1 94
* 5 97
+ 827 828
+ 826 829
+ 830 811
+ 831 75
= 823 832
imp 833 106
imp 814 834
imp 835 106
imp 836 106
imp 797 837
imp 838 106
imp 839 106
all 840
imp 841 106
imp 842 106
all 843
imp 844 106
imp 845 106
all 846
imp 847 106
imp 848 106
all 849
imp 850 106
+ 666 95
+ 651 98
= 852 853
+ 701 77
+ 684 75
= 855 856
imp 857 106
imp 854 858
imp 859 106
imp 860 106
all 861
imp 862 106
imp 863 106
all 864
imp 865 106
imp 866 106
all 867
imp 868 106
imp 869 106
all 870
imp 871 106
imp 851 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
v n19
* 882 882
v n18
* 884 884
+ 883 885
v n16
v n17
* 887 888
* 888 887
+ 889 890
+ 886 891
+ 892 17
* 884 882
* 882 884
+ 894 895
* 888 888
* 887 887
+ 897 898
+ 896 899
+ 900 78
= 893 901
* 882 888
* 884 887
+ 903 904
* 888 882
* 887 884
+ 906 907
+ 905 908
+ 909 891
+ 910 1
* 884 888
* 882 887
+ 912 913
* 887 882
* 888 884
+ 915 916
+ 914 917
+ 918 899
+ 919 5
= 911 920
imp 921 106
imp 902 922
imp 923 106
* 78 882
* 17 884
+ 925 926
* 1 888
* 5 887
+ 928 929
+ 927 930
+ 931 141
* 17 882
* 78 884
+ 933 934
* 5 888
* 1 887
+ 936 937
+ 935 938
+ 939 139
= 932 940
* 78 888
* 17 887
+ 942 943
* 5 882
* 1 884
+ 945 946
+ 944 947
+ 948 930
+ 949 144
* 17 888
* 78 887
+ 951 952
* 1 882
* 5 884
+ 954 955
+ 953 956
+ 957 938
+ 958 146
= 950 959
imp 960 106
imp 941 961
imp 962 106
imp 963 106
imp 924 964
imp 965 106
imp 966 106
all 967
imp 968 106
imp 969 106
all 970
imp 971 106
imp 972 106
all 973
imp 974 106
imp 975 106
all 976
imp 977 106
+ 499 17
+ 507 78
= 979 980
+ 526 1
+ 517 5
= 982 983
imp 984 106
imp 981 985
imp 986 106
* 882 78
* 884 17
+ 988 989
* 887 5
* 888 1
+ 991 992
+ 990 993
+ 994 95
* 884 78
* 882 17
+ 996 997
* 888 5
* 887 1
+ 999 1000
+ 998 1001
+ 1002 98
= 995 1003
* 882 5
* 884 1
+ 1005 1006
* 888 78
* 887 17
+ 1008 1009
+ 1007 1010
+ 1011 993
+ 1012 77
* 884 5
* 882 1
+ 1014 1015
* 887 78
* 888 17
+ 1017 1018
+ 1016 1019
+ 1020 1001
+ 1021 75
= 1013 1022
imp 1023 106
imp 1004 1024
imp 1025 106
imp 1026 106
all 1027
imp 1028 106
imp 1029 106
all 1030
imp 1031 106
imp 1032 106
all 1033
imp 1034 106
imp 1035 106
all 1036
imp 1037 106
imp 987 1038
imp 978 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
imp 872 214
imp 193 1057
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
+ 994 141
+ 1002 139
= 1071 1072
+ 1012 144
+ 1021 146
= 1074 1075
imp 1076 106
imp 1073 1077
imp 1078 106
imp 1079 106
all 1080
imp 1081 106
imp 1082 106
all 1083
imp 1084 106
imp 1085 106
all 1086
imp 1087 106
imp 1088 106
all 1089
imp 1090 106
+ 994 97
+ 1002 94
= 1092 1093
+ 1012 103
+ 1021 101
= 1095 1096
imp 1097 106
imp 1094 1098
imp 1099 106
imp 1100 106
all 1101
imp 1102 106
imp 1103 106
all 1104
imp 1105 106
imp 1106 106
all 1107
imp 1108 106
imp 1109 106
all 1110
imp 1111 106
* 98 882
* 95 884
+ 1113 1114
* 77 888
* 75 887
+ 1116 1117
+ 1115 1118
* 78 139
* 17 141
+ 1120 1121
* 1 146
* 5 144
+ 1123 1124
+ 1122 1125
+ 1119 1126
+ 1127 97
* 95 882
* 98 884
+ 1129 1130
* 75 888
* 77 887
+ 1132 1133
+ 1131 1134
* 17 139
* 78 141
+ 1136 1137
* 5 146
* 1 144
+ 1139 1140
+ 1138 1141
+ 1135 1142
+ 1143 94
= 1128 1144
* 98 888
* 95 887
+ 1146 1147
* 75 882
* 77 884
+ 1149 1150
+ 1148 1151
+ 1152 1118
* 78 146
* 17 144
+ 1154 1155
* 5 139
* 1 141
+ 1157 1158
+ 1156 1159
+ 1160 1125
+ 1153 1161
+ 1162 103
* 95 888
* 98 887
+ 1164 1165
* 77 882
* 75 884
+ 1167 1168
+ 1166 1169
+ 1170 1134
* 17 146
* 78 144
+ 1172 1173
* 1 139
* 5 141
+ 1175 1176
+ 1174 1177
+ 1178 1141
+ 1171 1179
+ 1180 101
= 1163 1181
imp 1182 106
imp 1145 1183
imp 1184 106
imp 1185 106
all 1186
imp 1187 106
imp 1188 106
all 1189
imp 1190 106
imp 1191 106
all 1192
imp 1193 106
imp 1194 106
all 1195
imp 1196 106
imp 1197 106
all 1198
imp 1199 106
imp 1200 106
all 1201
imp 1202 106
imp 1203 106
all 1204
imp 1205 106
imp 1206 106
all 1207
imp 1208 106
imp 1209 1038
imp 1112 1210
imp 1091 1211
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
* 98 139
* 95 141
+ 1229 1230
* 77 146
* 75 144
+ 1232 1233
+ 1231 1234
+ 1235 804
+ 1236 0
* 95 139
* 98 141
+ 1238 1239
* 75 146
* 77 144
+ 1241 1242
+ 1240 1243
+ 1244 812
s 0
+ 1245 1246
= 1237 1247
* 98 146
* 95 144
+ 1249 1250
* 75 139
* 77 141
+ 1252 1253
+ 1251 1254
+ 1255 1234
+ 1256 822
+ 1257 0
* 95 146
* 98 144
+ 1259 1260
* 77 139
* 75 141
+ 1262 1263
+ 1261 1264
+ 1265 1243
+ 1266 831
+ 1267 0
= 1258 1268
imp 1269 106
imp 1248 1270
imp 1271 106
imp 1272 106
all 1273
imp 1274 106
imp 1275 106
all 1276
imp 1277 106
imp 1278 106
all 1279
imp 1280 106
imp 1281 106
all 1282
imp 1283 106
imp 1284 106
all 1285
imp 1286 106
imp 1287 106
all 1288
imp 1289 106
imp 1290 106
all 1291
imp 1292 106
imp 1293 106
all 1294
imp 1295 106
* 98 94
* 95 97
+ 1297 1298
* 77 101
* 75 103
+ 1300 1301
+ 1299 1302
+ 1303 1126
+ 1304 0
* 95 94
* 98 97
+ 1306 1307
* 75 101
* 77 103
+ 1309 1310
+ 1308 1311
+ 1312 1142
+ 1313 1246
= 1305 1314
* 98 101
* 95 103
+ 1316 1317
* 75 94
* 77 97
+ 1319 1320
+ 1318 1321
+ 1322 1302
+ 1323 1161
+ 1324 0
* 95 101
* 98 103
+ 1326 1327
* 77 94
* 75 97
+ 1329 1330
+ 1328 1331
+ 1332 1311
+ 1333 1179
+ 1334 0
= 1325 1335
imp 1336 106
imp 1315 1337
imp 1338 106
imp 1339 106
all 1340
imp 1341 106
imp 1342 106
all 1343
imp 1344 106
imp 1345 106
all 1346
imp 1347 106
imp 1348 106
all 1349
imp 1350 106
imp 1351 106
all 1352
imp 1353 106
imp 1354 106
all 1355
imp 1356 106
imp 1357 106
all 1358
imp 1359 106
imp 1360 106
all 1361
imp 1362 106
imp 1296 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
+ 1119 804
+ 1373 0
+ 1135 812
+ 1375 1246
= 1374 1376
+ 1153 822
+ 1378 0
+ 1171 831
+ 1380 0
= 1379 1381
imp 1382 106
imp 1377 1383
imp 1384 106
imp 1385 106
all 1386
imp 1387 106
imp 1388 106
all 1389
imp 1390 106
imp 1391 106
all 1392
imp 1393 106
imp 1394 106
all 1395
imp 1396 106
imp 1397 106
all 1398
imp 1399 106
imp 1400 106
all 1401
imp 1402 106
imp 1403 106
all 1404
imp 1405 106
imp 1406 106
all 1407
imp 1408 106
imp 193 1409
imp 1296 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
+ 1235 931
+ 1424 0
+ 1244 939
+ 1426 1246
= 1425 1427
+ 1256 949
+ 1429 0
+ 1266 958
+ 1431 0
= 1430 1432
imp 1433 106
imp 1428 1434
imp 1435 106
imp 1436 106
all 1437
imp 1438 106
imp 1439 106
all 1440
imp 1441 106
imp 1442 106
all 1443
imp 1444 106
imp 1445 106
all 1446
imp 1447 106
imp 1448 106
all 1449
imp 1450 106
imp 1451 106
all 1452
imp 1453 106
imp 1454 106
all 1455
imp 1456 106
imp 1457 106
all 1458
imp 1459 106
imp 214 1460
imp 1296 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
+ 1127 0
+ 1143 1246
= 1475 1476
+ 1162 0
+ 1180 0
= 1478 1479
imp 1480 106
imp 1477 1481
imp 1482 106
imp 1483 106
all 1484
imp 1485 106
imp 1486 106
all 1487
imp 1488 106
imp 1489 106
all 1490
imp 1491 106
imp 1492 106
all 1493
imp 1494 106
imp 1495 106
all 1496
imp 1497 106
imp 1498 106
all 1499
imp 1500 106
imp 1501 106
all 1502
imp 1503 106
imp 1504 106
all 1505
imp 1506 106
imp 745 214
imp 1507 1508
all 1509
all 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
all 1518
all 1519
all 1520
imp 1521 106
imp 1474 1522
imp 1523 106
imp 1524 106
imp 1423 1525
imp 1526 106
imp 1527 106
imp 1372 1528
imp 1529 106
imp 1530 106
imp 1228 1531
imp 1532 106
imp 1533 106
imp 1070 1534
imp 1535 106
imp 1536 1070
* 0 78
* 1246 17
+ 1538 1539
* 0 5
* 1246 1
+ 1541 1542
+ 1540 1543
+ 1544 95
* 1246 78
* 0 17
+ 1546 1547
* 1246 5
+ 1549 42
+ 1548 1550
+ 1551 98
= 1545 1552
+ 1543 1548
+ 1554 1543
+ 1555 77
+ 1550 1540
+ 1557 1550
+ 1558 75
= 1556 1559
imp 1560 106
imp 1553 1561
imp 1562 106
imp 1563 106
all 1564
imp 1565 106
imp 1566 106
all 1567
imp 1568 106
imp 1569 106
all 1570
imp 1571 106
imp 1572 106
all 1573
imp 1574 106
imp 1575 106
+ 1544 97
+ 1551 94
= 1577 1578
+ 1555 103
+ 1558 101
= 1580 1581
imp 1582 106
imp 1579 1583
imp 1584 106
imp 1585 106
all 1586
imp 1587 106
imp 1588 106
all 1589
imp 1590 106
imp 1591 106
all 1592
imp 1593 106
imp 1594 106
all 1595
imp 1596 106
imp 1597 106
imp 1576 1598
imp 872 1599
all 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1536 1608
+ 423 422
+ 289 288
+ 1610 1611
+ 1612 530
+ 435 434
+ 279 278
+ 1614 1615
+ 1616 532
= 1613 1617
+ 310 309
+ 454 453
+ 1619 1620
+ 1621 1611
+ 1622 536
+ 319 318
+ 450 449
+ 1624 1625
+ 1626 1615
+ 1627 539
= 1623 1628
imp 1629 106
imp 1618 1630
imp 1631 106
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
all 1638
all 1639
= 111 110
= 84 83
imp 1642 106
imp 1641 1643
imp 1644 106
imp 115 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
all 1653
+ 1544 98
+ 1551 95
= 1655 1656
+ 1555 75
+ 1558 77
= 1658 1659
imp 1660 106
imp 1657 1661
imp 1662 106
imp 1663 106
all 1664
imp 1665 106
imp 1666 106
all 1667
imp 1668 106
imp 1669 106
all 1670
imp 1671 106
imp 1672 106
all 1673
imp 1674 106
imp 1675 106
imp 1576 1676
all 1677
all 1678
all 1679
all 1680
+ 139 98
+ 97 17
+ 1682 1683
+ 141 95
+ 94 78
+ 1685 1686
= 1684 1687
+ 146 75
+ 103 1
+ 1689 1690
+ 144 77
+ 101 5
+ 1692 1693
= 1691 1694
imp 1695 106
imp 1688 1696
imp 1697 106
imp 115 1698
imp 637 1699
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
all 1711
all 1712
all 1713
all 1714
all 1715
+ 78 17
+ 17 78
= 1717 1718
imp 14 106
imp 1719 1720
imp 1721 106
all 1722
all 1723
all 1724
all 1725
+ 807 806
+ 810 809
+ 1727 1728
+ 1235 1729
+ 1730 0
+ 799 798
+ 802 801
+ 1732 1733
+ 1244 1734
+ 1735 1246
= 1731 1736
+ 825 824
+ 828 827
+ 1738 1739
+ 1740 1728
+ 1256 1741
+ 1742 0
+ 816 815
+ 819 818
+ 1744 1745
+ 1746 1733
+ 1266 1747
+ 1748 0
= 1743 1749
imp 1750 106
imp 1737 1751
imp 1752 106
imp 1753 106
all 1754
imp 1755 106
imp 1756 106
all 1757
imp 1758 106
imp 1759 106
all 1760
imp 1761 106
imp 1762 106
all 1763
imp 1764 106
imp 1765 106
all 1766
imp 1767 106
imp 1768 106
all 1769
imp 1770 106
imp 1771 106
all 1772
imp 1773 106
imp 1774 106
all 1775
imp 1776 106
imp 1296 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
imp 1786 106
imp 1681 1787
imp 1788 106
imp 1789 106
imp 1608 1790
imp 1791 106
imp 1792 106
imp 1056 1793
imp 1794 106
hyp
mp 881 1796 1796
mp 1056 1796 1796
mp 1536 1796 1796
mp 1608 1796 1799
mp 1681 1796 1796
mp 1786 1801 1796
intro 1802
mp 1789 1800 1803
intro 1804
mp 1792 1798 1805
intro 1806
mp 1795 1797 1807
intro 1808
intro 1809
intro 1810
+ 1165 1238
+ 1253 1241
+ 1812 1813
+ 798 1155
+ 801 828
+ 1815 1816
+ 1814 1817
+ 1818 0
+ 1147 1229
+ 1263 1232
+ 1820 1821
+ 806 1173
+ 809 819
+ 1823 1824
+ 1822 1825
+ 1826 1246
= 1819 1827
+ 1239 1259
+ 1117 1262
+ 1829 1830
+ 1831 1813
+ 815 799
+ 818 1140
+ 1833 1834
+ 1835 1816
+ 1832 1836
+ 1837 0
+ 1230 1249
+ 1133 1252
+ 1839 1840
+ 1841 1821
+ 824 807
+ 827 1124
+ 1843 1844
+ 1845 1824
+ 1842 1846
+ 1847 0
= 1838 1848
imp 1849 106
imp 1828 1850
imp 1851 106
imp 1852 106
all 1853
imp 1854 106
imp 1855 106
all 1856
imp 1857 106
imp 1858 106
all 1859
imp 1860 106
imp 1861 106
all 1862
imp 1863 106
imp 1864 106
all 1865
imp 1866 106
imp 1867 106
all 1868
imp 1869 106
imp 1870 106
all 1871
imp 1872 106
imp 1873 106
all 1874
imp 1875 106
+ 1148 1264
+ 1173 1172
+ 1878 1745
+ 1877 1879
+ 1880 0
+ 1166 1254
+ 1155 1154
+ 1883 1739
+ 1882 1884
+ 1885 1246
= 1881 1886
+ 1231 1134
+ 1888 1264
+ 1124 1123
+ 1727 1890
+ 1891 1745
+ 1889 1892
+ 1893 0
+ 1240 1118
+ 1895 1254
+ 1140 1139
+ 1732 1897
+ 1898 1739
+ 1896 1899
+ 1900 0
= 1894 1901
imp 1902 106
imp 1887 1903
imp 1904 106
imp 1905 106
all 1906
imp 1907 106
imp 1908 106
all 1909
imp 1910 106
imp 1911 106
all 1912
imp 1913 106
imp 1914 106
all 1915
imp 1916 106
imp 1917 106
all 1918
imp 1919 106
imp 1920 106
all 1921
imp 1922 106
imp 1923 106
all 1924
imp 1925 106
imp 1926 106
all 1927
imp 1928 106
+ 1130 1164
+ 1930 1840
+ 1154 1121
+ 1932 1844
+ 1931 1933
+ 1934 0
+ 1114 1146
+ 1936 1830
+ 1172 1137
+ 1938 1834
+ 1937 1939
+ 1940 1246
= 1935 1941
+ 1168 1116
+ 1812 1943
+ 1944 1840
+ 1139 1158
+ 1815 1946
+ 1947 1844
+ 1945 1948
+ 1949 0
+ 1150 1132
+ 1820 1951
+ 1952 1830
+ 1123 1176
+ 1823 1954
+ 1955 1834
+ 1953 1956
+ 1957 0
= 1950 1958
imp 1959 106
imp 1942 1960
imp 1961 106
imp 1962 106
all 1963
imp 1964 106
imp 1965 106
all 1966
imp 1967 106
imp 1968 106
all 1969
imp 1970 106
imp 1971 106
all 1972
imp 1973 106
imp 1974 106
all 1975
imp 1976 106
imp 1977 106
all 1978
imp 1979 106
imp 1980 106
all 1981
imp 1982 106
imp 1983 106
all 1984
imp 1985 106
+ 1137 1136
+ 1987 1897
+ 1119 1988
+ 1989 0
+ 1121 1120
+ 1991 1890
+ 1135 1992
+ 1993 1246
= 1990 1994
+ 1176 1175
+ 1878 1996
+ 1997 1897
+ 1153 1998
+ 1999 0
+ 1158 1157
+ 1883 2001
+ 2002 1890
+ 1171 2003
+ 2004 0
= 2000 2005
imp 2006 106
imp 1995 2007
imp 2008 106
imp 2009 106
all 2010
imp 2011 106
imp 2012 106
all 2013
imp 2014 106
imp 2015 106
all 2016
imp 2017 106
imp 2018 106
all 2019
imp 2020 106
imp 2021 106
all 2022
imp 2023 106
imp 2024 106
all 2025
imp 2026 106
imp 2027 106
all 2028
imp 2029 106
imp 2030 106
all 2031
imp 2032 106
v n20
* 98 2034
+ 2035 1129
+ 2036 1951
+ 1120 943
+ 2038 1954
+ 2037 2039
+ 2040 0
* 95 2034
+ 2042 1113
+ 2043 1943
+ 1136 952
+ 2045 1946
+ 2044 2046
+ 2047 1246
= 2041 2048
* 75 2034
+ 2050 1167
+ 1930 2051
+ 2052 1951
+ 1157 937
+ 1932 2054
+ 2055 1954
+ 2053 2056
+ 2057 0
* 77 2034
+ 2059 1149
+ 1936 2060
+ 2061 1943
+ 1175 929
+ 1938 2063
+ 2064 1946
+ 2062 2065
+ 2066 0
= 2058 2067
imp 2068 106
imp 2049 2069
imp 2070 106
imp 2071 106
all 2072
imp 2073 106
imp 2074 106
all 2075
imp 2076 106
imp 2077 106
all 2078
imp 2079 106
imp 2080 106
all 2081
imp 2082 106
imp 2083 106
all 2084
imp 2085 106
imp 2086 106
all 2087
imp 2088 106
imp 2089 106
all 2090
imp 2091 106
imp 2092 106
all 2093
imp 2094 106
v n21
* 98 2096
+ 2097 2042
+ 2098 1169
+ 952 951
+ 2100 2001
+ 2099 2101
+ 2102 0
* 95 2096
+ 2104 2035
+ 2105 1151
+ 943 942
+ 2107 1996
+ 2106 2108
+ 2109 1246
= 2103 2110
* 75 2096
+ 2112 2059
+ 1115 2113
+ 2114 1169
+ 929 928
+ 1987 2116
+ 2117 2001
+ 2115 2118
+ 2119 0
* 77 2096
+ 2121 2050
+ 1131 2122
+ 2123 1151
+ 937 936
+ 1991 2125
+ 2126 1996
+ 2124 2127
+ 2128 0
= 2120 2129
imp 2130 106
imp 2111 2131
imp 2132 106
imp 2133 106
all 2134
imp 2135 106
imp 2136 106
all 2137
imp 2138 106
imp 2139 106
all 2140
imp 2141 106
imp 2142 106
all 2143
imp 2144 106
imp 2145 106
all 2146
imp 2147 106
imp 2148 106
all 2149
imp 2150 106
imp 2151 106
all 2152
imp 2153 106
imp 2154 106
all 2155
imp 2156 106
v n22
* 98 2158
+ 2159 2104
+ 2160 2060
+ 942 926
+ 2162 2063
+ 2161 2163
+ 2164 0
* 95 2158
+ 2166 2097
+ 2167 2051
+ 951 934
+ 2169 2054
+ 2168 2170
+ 2171 1246
= 2165 2172
* 75 2158
+ 2174 2121
+ 2036 2175
+ 2176 2060
+ 936 946
+ 2038 2178
+ 2179 2063
+ 2177 2180
+ 2181 0
* 77 2158
+ 2183 2112
+ 2043 2184
+ 2185 2051
+ 928 955
+ 2045 2187
+ 2188 2054
+ 2186 2189
+ 2190 0
= 2182 2191
imp 2192 106
imp 2173 2193
imp 2194 106
imp 2195 106
all 2196
imp 2197 106
imp 2198 106
all 2199
imp 2200 106
imp 2201 106
all 2202
imp 2203 106
imp 2204 106
all 2205
imp 2206 106
imp 2207 106
all 2208
imp 2209 106
imp 2210 106
all 2211
imp 2212 106
imp 2213 106
all 2214
imp 2215 106
imp 2216 106
all 2217
imp 2218 106
v n23
* 98 2220
+ 2221 2166
+ 2222 2122
+ 934 933
+ 2224 2125
+ 2223 2225
+ 2226 0
* 95 2220
+ 2228 2159
+ 2229 2113
+ 926 925
+ 2231 2116
+ 2230 2232
+ 2233 1246
= 2227 2234
* 75 2220
+ 2236 2183
+ 2098 2237
+ 2238 2122
+ 955 954
+ 2100 2240
+ 2241 2125
+ 2239 2242
+ 2243 0
* 77 2220
+ 2245 2174
+ 2105 2246
+ 2247 2113
+ 946 945
+ 2107 2249
+ 2250 2116
+ 2248 2251
+ 2252 0
= 2244 2253
imp 2254 106
imp 2235 2255
imp 2256 106
imp 2257 106
all 2258
imp 2259 106
imp 2260 106
all 2261
imp 2262 106
imp 2263 106
all 2264
imp 2265 106
imp 2266 106
all 2267
imp 2268 106
imp 2269 106
all 2270
imp 2271 106
imp 2272 106
all 2273
imp 2274 106
imp 2275 106
all 2276
imp 2277 106
imp 2278 106
all 2279
imp 2280 106
* 141 2158
+ 2282 2104
+ 2283 2060
+ 2284 2163
+ 2285 0
* 141 2096
+ 2166 2287
+ 2288 2051
+ 2289 2170
+ 2290 1246
= 2286 2291
* 141 2034
+ 2293 1129
+ 2294 2175
+ 2295 2060
+ 2296 2180
+ 2297 0
* 141 882
+ 2042 2299
+ 2300 2184
+ 2301 2051
+ 2302 2189
+ 2303 0
= 2298 2304
imp 2305 106
imp 2292 2306
imp 2307 106
imp 2308 106
all 2309
imp 2310 106
imp 2311 106
all 2312
imp 2313 106
imp 2314 106
all 2315
imp 2316 106
imp 2317 106
all 2318
imp 2319 106
imp 2320 106
all 2321
imp 2322 106
imp 2323 106
all 2324
imp 2325 106
imp 2326 106
all 2327
imp 2328 106
spec 2279 98 1796
* 146 2096
* 144 2034
+ 2331 2332
+ 2333 1169
+ 2334 2101
+ 2335 0
* 144 2096
* 146 2034
+ 2337 2338
+ 2339 1151
+ 2340 2108
+ 2341 1246
= 2336 2342
* 146 882
* 144 884
+ 2344 2345
+ 2346 2113
+ 2347 1169
+ 2348 2118
+ 2349 0
* 144 882
* 146 884
+ 2351 2352
+ 2353 2122
+ 2354 1151
+ 2355 2127
+ 2356 0
= 2350 2357
imp 2358 106
imp 2343 2359
imp 2360 106
imp 2361 106
all 2362
imp 2363 106
imp 2364 106
all 2365
imp 2366 106
imp 2367 106
all 2368
imp 2369 106
imp 2370 106
all 2371
imp 2372 106
imp 2373 106
all 2374
imp 2375 106
imp 2376 106
all 2377
imp 2378 106
spec 2327 95 1796
* 94 882
+ 2332 2381
* 97 888
+ 1150 2383
+ 2382 2384
+ 2385 2039
+ 2386 0
* 94 2034
+ 2388 2351
* 97 884
+ 2390 1116
+ 2389 2391
+ 2392 2046
+ 2393 1246
= 2387 2394
* 94 888
+ 2345 2396
* 97 2034
+ 2398 1167
+ 2397 2399
+ 2400 2384
+ 2401 2056
+ 2402 0
* 94 884
* 144 888
+ 2404 2405
* 97 882
+ 2059 2407
+ 2406 2408
+ 2409 2391
+ 2410 2065
+ 2411 0
= 2403 2412
imp 2413 106
imp 2395 2414
imp 2415 106
imp 2416 106
all 2417
imp 2418 106
imp 2419 106
all 2420
imp 2421 106
imp 2422 106
all 2423
imp 2424 106
imp 2425 106
all 2426
imp 2427 106
imp 2428 106
all 2429
imp 2430 106
spec 2377 75 1796
+ 2381 2390
* 103 888
* 101 887
+ 2434 2435
+ 2433 2436
+ 2437 1988
+ 2438 0
+ 2407 2404
* 101 888
* 103 887
+ 2441 2442
+ 2440 2443
+ 2444 1992
+ 2445 1246
= 2439 2446
* 97 887
+ 2396 2448
* 101 882
* 103 884
+ 2450 2451
+ 2449 2452
+ 2453 2436
+ 2454 1998
+ 2455 0
* 94 887
+ 2383 2457
* 103 882
* 101 884
+ 2459 2460
+ 2458 2461
+ 2462 2443
+ 2463 2003
+ 2464 0
= 2456 2465
imp 2466 106
imp 2447 2467
imp 2468 106
imp 2469 106
all 2470
imp 2471 106
imp 2472 106
all 2473
imp 2474 106
imp 2475 106
all 2476
imp 2477 106
imp 2478 106
all 2479
imp 2480 106
spec 2429 77 1796
+ 2390 2441
* 103 139
+ 1165 2484
+ 2483 2485
+ 1241 1121
+ 2487 1844
+ 2486 2488
+ 2489 0
+ 2460 2383
+ 2442 1229
+ 2491 2492
+ 1172 1263
+ 2494 1834
+ 2493 2495
+ 2496 1246
= 2490 2497
* 101 139
+ 2448 2499
+ 2451 1146
+ 2500 2501
+ 2502 2485
+ 1319 1155
+ 2504 1946
+ 2505 1844
+ 2503 2506
+ 2507 0
* 97 139
+ 2435 2509
+ 1130 2434
+ 2510 2511
+ 2512 2492
+ 806 1233
+ 2514 1954
+ 2515 1834
+ 2513 2516
+ 2517 0
= 2508 2518
imp 2519 106
imp 2498 2520
imp 2521 106
imp 2522 106
all 2523
imp 2524 106
imp 2525 106
all 2526
imp 2527 106
imp 2528 106
all 2529
imp 2530 106
spec 2479 17 1796
+ 2443 1240
+ 1242 1241
+ 2534 1745
+ 2533 2535
+ 2536 0
+ 2436 1231
+ 1233 1232
+ 2539 1739
+ 2538 2540
+ 2541 1246
= 2537 2542
* 103 141
+ 2499 2544
+ 2545 1148
+ 2546 1240
+ 1320 1319
+ 2548 1890
+ 2549 1745
+ 2547 2550
+ 2551 0
* 101 141
+ 2484 2553
+ 2554 1166
+ 2555 1231
+ 1330 1329
+ 2557 1897
+ 2558 1739
+ 2556 2559
+ 2560 0
= 2552 2561
imp 2562 106
imp 2543 2563
imp 2564 106
imp 2565 106
all 2566
imp 2567 106
imp 2568 106
all 2569
imp 2570 106
spec 2529 78 1796
+ 1263 1259
+ 2492 2573
+ 798 1242
+ 2575 1816
+ 2574 2576
+ 2577 0
+ 1230 1241
+ 2485 2579
+ 1329 1173
+ 2581 1824
+ 2580 2582
+ 2583 1246
= 2578 2584
+ 2544 1249
+ 1147 1252
+ 2586 2587
+ 2588 2573
+ 815 1320
+ 2590 1834
+ 2591 1816
+ 2589 2592
+ 2593 0
* 103 146
+ 1239 2595
+ 1117 1238
+ 2596 2597
+ 2598 2579
+ 1300 807
+ 2600 1844
+ 2601 1824
+ 2599 2602
+ 2603 0
= 2594 2604
imp 2605 106
imp 2585 2606
imp 2607 106
imp 2608 106
all 2609
imp 2610 106
spec 2569 1 1796
+ 1235 1734
+ 2613 0
+ 1244 1729
+ 2615 1246
= 2614 2616
+ 1256 1747
+ 2618 0
+ 1266 1741
+ 2620 0
= 2619 2621
imp 2622 106
imp 2617 2623
imp 2624 106
spec 2609 5 1796
+ 2613 1245
+ 2615 1236
= 2627 2628
+ 2618 1267
+ 2620 1257
= 2630 2631
imp 2632 106
imp 2629 2633
imp 2634 106
+ 824 828
+ 2575 2636
+ 2574 2637
+ 1173 1329
+ 799 809
+ 2639 2640
+ 2580 2641
+ 2638 2642
+ 809 799
+ 2581 2644
+ 2580 2645
+ 1242 798
+ 828 824
+ 2647 2648
+ 2574 2649
+ 2646 2650
= 2643 2651
+ 818 1155
+ 2590 2653
+ 2654 2636
+ 2589 2655
+ 807 1300
+ 1124 806
+ 2657 2658
+ 2659 2640
+ 2599 2660
+ 2656 2661
+ 806 1124
+ 2600 2663
+ 2664 2644
+ 2599 2665
+ 1320 815
+ 1155 818
+ 2667 2668
+ 2669 2648
+ 2589 2670
+ 2666 2671
= 2662 2672
imp 2673 106
imp 2652 2674
imp 2675 106
+ 2650 0
+ 2642 1246
= 2677 2678
+ 2671 1
+ 2661 0
= 2680 2681
imp 2682 106
imp 2679 2683
imp 2684 106
+ 2638 0
+ 2646 1246
= 2686 2687
+ 2656 1
+ 2666 0
= 2689 2690
imp 2691 106
imp 2688 2692
imp 2693 106
imp 2685 2694
imp 2676 2695
+ 2534 1727
+ 2533 2697
+ 1234 800
+ 2538 2699
+ 2698 2700
+ 2539 1732
+ 2538 2702
+ 1243 808
+ 2533 2704
+ 2703 2705
= 2701 2706
+ 2548 1883
+ 2708 1727
+ 2547 2709
+ 1331 1174
+ 2711 800
+ 2556 2712
+ 2710 2713
+ 2557 1878
+ 2715 1732
+ 2556 2716
+ 1321 1156
+ 2718 808
+ 2547 2719
+ 2717 2720
= 2714 2721
imp 2722 106
imp 2707 2723
imp 2724 106
+ 2705 0
+ 2700 1246
= 2726 2727
+ 2720 1
+ 2713 5
= 2729 2730
imp 2731 106
imp 2728 2732
imp 2733 106
+ 2698 0
+ 2703 1246
= 2735 2736
+ 2710 1
+ 2717 5
= 2738 2739
imp 2740 106
imp 2737 2741
imp 2742 106
imp 2734 2743
imp 2725 2744
all 2745
+ 1241 1230
+ 2747 2581
+ 2486 2748
+ 2573 2647
+ 2493 2750
+ 2749 2751
+ 1259 1263
+ 2753 2575
+ 2493 2754
+ 2579 2639
+ 2486 2756
+ 2755 2757
= 2752 2758
+ 1319 1250
+ 1154 1253
+ 2760 2761
+ 2762 2581
+ 2503 2763
+ 1233 1306
+ 1137 1232
+ 2765 2766
+ 2767 2647
+ 2513 2768
+ 2764 2769
+ 1306 1233
+ 1232 1137
+ 2771 2772
+ 2773 2575
+ 2513 2774
+ 1250 1319
+ 1253 1154
+ 2776 2777
+ 2778 2639
+ 2503 2779
+ 2775 2780
= 2770 2781
imp 2782 106
imp 2759 2783
imp 2784 106
+ 2757 17
+ 2751 1246
= 2786 2787
+ 2780 1
+ 2769 5
= 2789 2790
imp 2791 106
imp 2788 2792
imp 2793 106
+ 2749 17
+ 2755 1246
= 2795 2796
+ 2764 1
+ 2775 5
= 2798 2799
imp 2800 106
imp 2797 2801
imp 2802 106
imp 2794 2803
imp 2785 2804
all 2805
all 2806
+ 1230 1229
+ 2808 2539
+ 2437 2809
+ 2444 1244
+ 2810 2811
+ 1239 1238
+ 2813 2534
+ 2444 2814
+ 2437 1235
+ 2815 2816
= 2812 2817
+ 1250 1249
+ 1253 1252
+ 2819 2820
+ 2821 2539
+ 2454 2822
+ 2463 1266
+ 2823 2824
+ 1260 1259
+ 1263 1262
+ 2826 2827
+ 2828 2534
+ 2463 2829
+ 2454 1256
+ 2830 2831
= 2825 2832
imp 2833 106
imp 2818 2834
imp 2835 106
+ 2816 17
+ 2811 78
= 2837 2838
+ 2831 1
+ 2824 5
= 2840 2841
imp 2842 106
imp 2839 2843
imp 2844 106
+ 2810 17
+ 2815 78
= 2846 2847
+ 2823 1
+ 2830 5
= 2849 2850
imp 2851 106
imp 2848 2852
imp 2853 106
imp 2845 2854
imp 2836 2855
all 2856
all 2857
all 2858
+ 2382 2491
+ 1229 2442
+ 2861 2753
+ 2860 2862
+ 2389 2483
+ 2864 2580
+ 2863 2865
+ 2484 1165
+ 2867 2747
+ 2864 2868
+ 2860 2574
+ 2869 2870
= 2866 2871
+ 2398 2450
+ 2397 2873
+ 2874 2491
+ 1249 2544
+ 1252 1147
+ 2876 2877
+ 2878 2753
+ 2875 2879
+ 2880 77
* 101 2034
+ 2882 2407
+ 2406 2883
+ 2884 2483
+ 2595 1239
+ 1238 1117
+ 2886 2887
+ 2888 2747
+ 2885 2889
+ 2875 2589
+ 2890 2891
= 2881 2892
imp 2893 106
imp 2872 2894
imp 2895 106
+ 2870 17
+ 2865 78
= 2897 2898
+ 2891 1
= 2900 84
imp 2901 106
imp 2899 2902
imp 2903 106
+ 2863 17
+ 2869 78
= 2905 2906
+ 2880 1
+ 2890 5
= 2908 2909
imp 2910 106
imp 2907 2911
imp 2912 106
imp 2904 2913
imp 2896 2914
all 2915
all 2916
all 2917
all 2918
+ 2333 2440
+ 2442 2441
+ 2921 2813
+ 2920 2922
+ 2339 2433
+ 2924 2538
+ 2923 2925
+ 2435 2434
+ 2927 2808
+ 2924 2928
+ 2920 2533
+ 2929 2930
= 2926 2931
* 94 2096
+ 2933 2398
+ 2346 2934
+ 2935 2440
+ 2544 2499
+ 1147 1146
+ 2937 2938
+ 2939 2813
+ 2936 2940
+ 2941 77
* 97 2096
+ 2943 2388
+ 2353 2944
+ 2945 2433
+ 2553 2484
+ 1165 1164
+ 2947 2948
+ 2949 2808
+ 2946 2950
+ 2951 75
= 2942 2952
imp 2953 106
imp 2932 2954
imp 2955 106
+ 2930 17
+ 2925 78
= 2957 2958
imp 2959 113
imp 2960 106
+ 2923 17
+ 2929 78
= 2962 2963
+ 2941 1
+ 2951 5
= 2965 2966
imp 2967 106
imp 2964 2968
imp 2969 106
imp 2961 2970
imp 2956 2971
all 2972
all 2973
all 2974
all 2975
all 2976
+ 2282 2331
+ 2978 2389
+ 2441 2390
+ 2980 2867
+ 2979 2981
+ 2982 95
* 146 2158
+ 2984 2287
+ 2985 2382
+ 2383 2460
+ 2987 2861
+ 2986 2988
+ 2979 2486
+ 2989 2990
= 2983 2991
+ 2293 2344
* 144 2158
+ 2994 2933
+ 2993 2995
+ 2996 2389
+ 2499 2448
+ 1146 2451
+ 2998 2999
+ 3000 2867
+ 2997 3001
+ 3002 77
+ 2338 2299
* 94 2158
+ 3005 2337
+ 3004 3006
+ 3007 2382
+ 2509 2435
+ 2434 1130
+ 3009 3010
+ 3011 2861
+ 3008 3012
+ 3013 75
= 3003 3014
imp 3015 106
imp 2992 3016
imp 3017 106
+ 2990 17
= 3019 111
imp 3020 113
imp 3021 106
+ 2982 17
+ 2989 78
= 3023 3024
+ 3002 1
+ 3013 5
= 3026 3027
imp 3028 106
imp 3025 3029
imp 3030 106
imp 3022 3031
imp 3018 3032
all 3033
all 3034
all 3035
all 3036
all 3037
all 3038
* 139 2220
+ 3040 2282
+ 3041 2339
+ 2390 2381
+ 3043 2927
+ 3042 3044
+ 3045 95
* 141 2220
* 139 2158
+ 3047 3048
+ 3049 2333
+ 2404 2407
+ 3051 2921
+ 3050 3052
+ 3053 98
= 3046 3054
* 139 2096
+ 3056 2293
* 146 2220
+ 3058 2994
+ 3057 3059
+ 3060 2339
+ 2448 2396
+ 2451 2450
+ 3062 3063
+ 3064 2927
+ 3061 3065
+ 3066 77
* 139 2034
+ 2287 3068
* 144 2220
+ 3070 2984
+ 3069 3071
+ 3072 2333
+ 2457 2383
+ 2460 2459
+ 3074 3075
+ 3076 2921
+ 3073 3077
+ 3078 75
= 3067 3079
imp 3080 106
imp 3055 3081
imp 3082 106
+ 3045 17
+ 3053 78
= 3084 3085
+ 3066 1
+ 3078 5
= 3087 3088
imp 3089 106
imp 3086 3090
imp 3091 106
imp 115 3092
imp 3083 3093
all 3094
all 3095
all 3096
all 3097
all 3098
all 3099
all 3100
v n24
* 887 3102
+ 3103 3040
+ 3104 2985
+ 2381 2332
+ 3106 2987
+ 3105 3107
+ 3108 95
* 139 3102
* 887 2220
+ 3110 3111
+ 3112 2978
+ 2351 2388
+ 3114 2980
+ 3113 3115
+ 3116 98
= 3109 3117
* 887 2158
+ 3119 3056
* 141 3102
+ 3121 3058
+ 3120 3122
+ 3123 2985
+ 2396 2345
+ 2450 2398
+ 3125 3126
+ 3127 2987
+ 3124 3128
+ 3129 77
= 3130 104
imp 3131 106
imp 3118 3132
imp 3133 106
+ 3108 17
+ 3116 78
= 3135 3136
+ 3129 1
= 3138 120
imp 3139 106
imp 3137 3140
imp 3141 106
imp 115 3142
imp 3134 3143
all 3144
all 3145
all 3146
all 3147
all 3148
all 3149
all 3150
all 3151
v n25
* 888 3153
+ 3154 3103
+ 3155 3049
+ 2332 2331
+ 3157 3051
+ 3156 3158
+ 3159 95
* 887 3153
* 888 3102
+ 3161 3162
+ 3163 3041
+ 2338 2337
+ 3165 3043
+ 3164 3166
+ 3167 98
= 3160 3168
imp 3169 107
imp 3170 106
+ 3159 17
+ 3167 78
= 3172 3173
imp 3174 122
imp 3175 106
imp 115 3176
imp 3171 3177
all 3178
all 3179
all 3180
all 3181
all 3182
all 3183
all 3184
all 3185
all 3186
v n26
* 884 3188
+ 3189 3154
+ 3190 3112
+ 2331 2282
+ 3192 3114
+ 3191 3193
+ 3194 95
= 3195 99
imp 3196 107
imp 3197 106
+ 3194 17
= 3199 117
imp 3200 122
imp 3201 106
imp 115 3202
imp 3198 3203
all 3204
all 3205
all 3206
all 3207
all 3208
all 3209
all 3210
all 3211
all 3212
all 3213
spec 137 2613 1796
spec 3214 2615 3215
spec 3187 2618 3216
spec 3152 2620 3217
spec 3101 1236 3218
spec 3039 1245 3219
spec 2977 1257 3220
spec 2919 1267 3221
spec 2859 1246 3222
spec 2807 0 3223
spec 2746 0 3224
spec 2696 0 3225
+ 1734 812
+ 1729 804
= 3227 3228
+ 1747 831
+ 1741 822
= 3230 3231
imp 3232 106
imp 3229 3233
imp 3234 106
+ 1235 1244
+ 1244 1235
= 3236 3237
+ 1256 1266
+ 1266 1256
= 3239 3240
imp 3241 106
imp 3238 3242
imp 3243 106
+ 2574 2580
+ 2580 2574
= 3245 3246
+ 2589 2599
+ 2599 2589
= 3248 3249
imp 3250 106
imp 3247 3251
imp 3252 106
+ 2637 2641
+ 2645 2649
= 3254 3255
+ 2655 1
+ 2665 2670
= 3257 3258
imp 3259 106
imp 3256 3260
imp 3261 106
+ 2599 1
+ 2656 3263
= 3264 2672
imp 3265 106
imp 2652 3266
imp 3267 106
imp 3262 3268
imp 3253 3269
+ 2533 2538
+ 2538 2533
= 3271 3272
+ 2547 2556
+ 2556 2547
= 3274 3275
imp 3276 106
imp 3273 3277
imp 3278 106
+ 2697 2699
+ 2702 2704
= 3280 3281
+ 2709 1
+ 2716 5
= 3283 3284
imp 3285 106
imp 3282 3286
imp 3287 106
+ 2556 1
+ 2710 3289
+ 2547 5
+ 2717 3291
= 3290 3292
imp 3293 106
imp 2707 3294
imp 3295 106
imp 3288 3296
imp 3279 3297
all 3298
+ 2486 2493
+ 2493 2486
= 3300 3301
+ 2503 2513
+ 2513 2503
= 3303 3304
imp 3305 106
imp 3302 3306
imp 3307 106
+ 2748 17
+ 2754 2756
= 3309 3310
+ 2763 1
+ 2774 5
= 3312 3313
imp 3314 106
imp 3311 3315
imp 3316 106
+ 2493 17
+ 2749 3318
= 3319 2758
+ 2513 1
+ 2764 3321
+ 2503 5
+ 2775 3323
= 3322 3324
imp 3325 106
imp 3320 3326
imp 3327 106
imp 3317 3328
imp 3308 3329
all 3330
all 3331
+ 2437 2444
+ 2444 2437
= 3333 3334
+ 2454 2463
+ 2463 2454
= 3336 3337
imp 3338 106
imp 3335 3339
imp 3340 106
+ 2809 17
+ 2814 78
= 3342 3343
+ 2822 1
+ 2829 5
= 3345 3346
imp 3347 106
imp 3344 3348
imp 3349 106
+ 2444 17
+ 2810 3351
+ 2437 78
+ 2815 3353
= 3352 3354
+ 2463 1
+ 2823 3356
+ 2454 5
+ 2830 3358
= 3357 3359
imp 3360 106
imp 3355 3361
imp 3362 106
imp 3350 3363
imp 3341 3364
all 3365
all 3366
all 3367
+ 2860 2864
+ 2864 2860
= 3369 3370
+ 2875 2885
+ 2885 2875
= 3372 3373
imp 3374 106
imp 3371 3375
imp 3376 106
+ 2862 17
+ 2868 78
= 3378 3379
+ 2879 1
= 3381 84
imp 3382 106
imp 3380 3383
imp 3384 106
+ 2864 17
+ 2863 3386
+ 2860 78
+ 2869 3388
= 3387 3389
+ 2885 1
+ 2880 3391
+ 2885 77
+ 2875 5
+ 3393 3394
= 3392 3395
imp 3396 106
imp 3390 3397
imp 3398 106
imp 3385 3399
imp 3377 3400
all 3401
all 3402
all 3403
all 3404
+ 2920 2924
+ 2924 2920
= 3406 3407
+ 2936 2946
+ 2946 2936
= 3409 3410
imp 3411 106
imp 3408 3412
imp 3413 106
+ 2922 17
+ 2928 78
= 3415 3416
imp 3417 113
imp 3418 106
+ 2924 17
+ 2923 3420
+ 2920 78
+ 2929 3422
= 3421 3423
+ 2936 75
+ 2946 1
+ 3425 3426
+ 2946 77
+ 2936 5
+ 3428 3429
= 3427 3430
imp 3431 106
imp 3424 3432
imp 3433 106
imp 3419 3434
imp 3414 3435
all 3436
all 3437
all 3438
all 3439
all 3440
+ 2979 2986
+ 2986 2979
= 3442 3443
+ 2997 3008
+ 3008 2997
= 3445 3446
imp 3447 106
imp 3444 3448
imp 3449 106
+ 2981 17
= 3451 111
imp 3452 113
imp 3453 106
+ 2986 17
+ 2982 3455
+ 2986 95
+ 2979 78
+ 3457 3458
= 3456 3459
+ 2997 75
+ 3008 1
+ 3461 3462
+ 3008 77
+ 2997 5
+ 3464 3465
= 3463 3466
imp 3467 106
imp 3460 3468
imp 3469 106
imp 3454 3470
imp 3450 3471
all 3472
all 3473
all 3474
all 3475
all 3476
all 3477
+ 3042 3050
+ 3050 3042
= 3479 3480
+ 3061 3073
+ 3073 3061
= 3482 3483
imp 3484 106
imp 3481 3485
imp 3486 106
+ 3042 98
+ 3050 17
+ 3488 3489
+ 3050 95
+ 3042 78
+ 3491 3492
= 3490 3493
+ 3061 75
+ 3073 1
+ 3495 3496
+ 3073 77
+ 3061 5
+ 3498 3499
= 3497 3500
imp 3501 106
imp 3494 3502
imp 3503 106
imp 115 3504
imp 3487 3505
all 3506
all 3507
all 3508
all 3509
all 3510
all 3511
all 3512
+ 3105 3113
+ 3113 3105
= 3514 3515
+ 3124 103
* 887 2096
+ 3048 3518
* 146 3102
+ 3520 3047
+ 3519 3521
+ 3522 2978
+ 3523 3124
= 3517 3524
imp 3525 106
imp 3516 3526
imp 3527 106
+ 3105 98
+ 3113 17
+ 3529 3530
+ 3113 95
+ 3105 78
+ 3532 3533
= 3531 3534
+ 3124 75
+ 3536 1690
+ 3523 77
+ 3124 5
+ 3538 3539
= 3537 3540
imp 3541 106
imp 3535 3542
imp 3543 106
imp 115 3544
imp 3528 3545
all 3546
all 3547
all 3548
all 3549
all 3550
all 3551
all 3552
all 3553
+ 3156 3164
+ 3164 3156
= 3555 3556
* 888 2220
+ 3558 3119
* 139 3153
+ 3560 3121
+ 3559 3561
+ 3562 3049
+ 3563 103
* 888 2158
+ 3111 3565
* 141 3153
+ 3567 3110
+ 3566 3568
+ 3569 3041
+ 3570 101
= 3564 3571
imp 3572 106
imp 3557 3573
imp 3574 106
+ 3156 98
+ 3164 17
+ 3576 3577
+ 3164 95
+ 3156 78
+ 3579 3580
= 3578 3581
+ 3563 75
+ 3583 1690
+ 3570 77
+ 3585 1693
= 3584 3586
imp 3587 106
imp 3582 3588
imp 3589 106
imp 115 3590
imp 3575 3591
all 3592
all 3593
all 3594
all 3595
all 3596
all 3597
all 3598
all 3599
all 3600
+ 3191 97
* 888 3188
* 884 3153
+ 3603 3604
+ 3605 3104
+ 3606 3191
= 3602 3607
* 884 3102
+ 3609 3558
* 887 3188
+ 3611 3560
+ 3610 3612
+ 3613 3112
+ 3614 103
* 884 2220
+ 3162 3616
* 139 3188
+ 3618 3161
+ 3617 3619
+ 3620 3104
+ 3621 101
= 3615 3622
imp 3623 106
imp 3608 3624
imp 3625 106
+ 3191 98
+ 3627 1683
+ 3606 95
+ 3191 78
+ 3629 3630
= 3628 3631
+ 3614 75
+ 3633 1690
+ 3621 77
+ 3635 1693
= 3634 3636
imp 3637 106
imp 3632 3638
imp 3639 106
imp 115 3640
imp 3626 3641
all 3642
all 3643
all 3644
all 3645
all 3646
all 3647
all 3648
all 3649
all 3650
all 3651
v n27
* 882 3653
+ 3654 3189
+ 3655 3163
+ 3656 97
* 884 3653
* 882 3188
+ 3658 3659
+ 3660 3155
+ 3661 94
= 3657 3662
* 882 3153
+ 3664 3609
* 888 3653
+ 3666 3611
+ 3665 3667
+ 3668 3163
+ 3669 103
* 882 3102
+ 3604 3671
* 887 3653
+ 3673 3603
+ 3672 3674
+ 3675 3155
+ 3676 101
= 3670 3677
imp 3678 106
imp 3663 3679
imp 3680 106
+ 3656 98
+ 3682 1683
+ 3661 95
+ 3684 1686
= 3683 3685
+ 3669 75
+ 3687 1690
+ 3676 77
+ 3689 1693
= 3688 3690
imp 3691 106
imp 3686 3692
imp 3693 106
imp 115 3694
imp 3681 3695
all 3696
all 3697
all 3698
all 3699
all 3700
all 3701
all 3702
all 3703
all 3704
all 3705
all 3706
v n28
* 2034 3708
+ 3709 3654
+ 3710 3605
+ 3711 97
* 882 3708
* 2034 3653
+ 3713 3714
+ 3715 3190
+ 3716 94
= 3712 3717
* 2034 3188
+ 3719 3664
* 884 3708
+ 3721 3666
+ 3720 3722
+ 3723 3605
+ 3724 103
= 3725 633
imp 3726 106
imp 3718 3727
imp 3728 106
+ 3711 98
+ 3730 1683
+ 3716 95
+ 3732 1686
= 3731 3733
+ 3724 75
+ 3735 1690
= 3736 1694
imp 3737 106
imp 3734 3738
imp 3739 106
imp 115 3740
imp 3729 3741
all 3742
all 3743
all 3744
all 3745
all 3746
all 3747
all 3748
all 3749
all 3750
all 3751
all 3752
all 3753
v n29
* 2096 3755
+ 3756 3709
+ 3757 3660
+ 3758 97
* 2034 3755
* 2096 3708
+ 3760 3761
+ 3762 3655
+ 3763 94
= 3759 3764
imp 3765 635
imp 3766 106
+ 3758 98
+ 3768 1683
+ 3763 95
+ 3770 1686
= 3769 3771
imp 3772 1696
imp 3773 106
imp 115 3774
imp 3767 3775
all 3776
all 3777
all 3778
all 3779
all 3780
all 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
v n30
* 2158 3790
+ 3791 3756
+ 3792 3715
+ 3793 97
= 3794 630
imp 3795 635
imp 3796 106
+ 3793 98
+ 3798 1683
= 3799 1687
imp 3800 1696
imp 3801 106
imp 115 3802
imp 3797 3803
all 3804
all 3805
all 3806
all 3807
all 3808
all 3809
all 3810
all 3811
all 3812
all 3813
all 3814
all 3815
all 3816
all 3817
spec 1715 1235 1796
spec 3818 1244 3819
spec 3789 1256 3820
spec 3754 1266 3821
spec 3707 1235 3822
spec 3652 1244 3823
spec 3601 1256 3824
spec 3554 1266 3825
spec 3513 1734 3826
spec 3478 1729 3827
spec 3441 1747 3828
spec 3405 1741 3829
spec 3368 804 3830
spec 3332 812 3831
spec 3299 822 3832
spec 3270 831 3833
+ 2589 1
+ 1 2589
= 3835 3836
imp 3837 106
imp 3247 3838
imp 3839 106
imp 3273 1720
imp 3841 106
all 3842
+ 2486 17
+ 17 2486
= 3844 3845
imp 3846 1720
imp 3847 106
all 3848
all 3849
spec 1725 1235 1796
spec 3850 1244 3851
spec 3843 1256 3852
spec 3840 1266 3853
mp 3244 3834 3854
= 3254 1
+ 807 798
+ 806 3857
+ 799 3858
+ 809 3859
+ 802 3860
+ 801 3861
+ 810 3862
= 1 3255
= 3255 1
+ 809 808
+ 810 3866
+ 802 1732
+ 801 3868
+ 3867 3869
+ 799 2639
+ 809 3871
+ 824 2575
+ 828 3873
+ 3872 3874
= 3875 1
+ 3866 3869
+ 810 3877
+ 3871 3874
+ 809 3879
+ 809 1
= 3880 3881
= 3879 1
+ 802 3859
+ 801 3884
+ 809 3885
+ 1329 1242
+ 1173 3887
+ 798 3888
+ 824 3889
+ 828 3890
+ 799 3891
= 3892 1
+ 809 3884
+ 801 3894
+ 799 3890
+ 828 3896
+ 828 1
= 3897 3898
+ 824 1
+ 799 3900
+ 799 1
+ 824 3902
= 3901 3903
+ 798 8
+ 798 1
+ 5 3906
= 3905 3907
all 3908
spec 34 809 1796
spec 3909 802 3910
spec 3904 3859 3911
refl 3895
law 3913
subst 3899 3894 3861 3912 3914
+ 799 3898
+ 828 3902
= 3916 3917
spec 3909 801 3910
spec 3918 3884 3919
subst 3893 3895 3862 3915 3920
+ 808 3869
+ 809 3922
+ 2639 3874
+ 799 3924
= 3925 3902
= 3924 1
+ 799 3857
+ 802 3928
+ 801 3929
+ 806 3930
+ 798 3887
+ 824 3932
+ 828 3933
+ 1173 3934
= 3935 1
+ 806 3929
+ 801 3937
+ 1173 3933
+ 828 3939
= 3940 3898
= 3939 1
+ 806 3928
+ 802 3943
+ 1173 3932
+ 824 3945
= 3946 3900
+ 1173 3906
+ 1173 1
+ 798 3949
= 3948 3950
+ 1232 8
+ 1232 1
+ 5 3953
= 3952 3954
all 3955
spec 34 806 1796
spec 3956 799 3957
spec 3951 3857 3958
refl 3944
law 3960
subst 3947 3943 3859 3959 3961
+ 1173 3900
+ 824 3949
= 3963 3964
spec 3956 802 3957
spec 3965 3928 3966
subst 3942 3944 3884 3962 3967
refl 3938
law 3969
subst 3941 3937 3884 3968 3970
+ 1173 3898
+ 828 3949
= 3972 3973
spec 3956 801 3957
spec 3974 3929 3975
subst 3936 3938 3885 3971 3976
+ 807 3869
+ 806 3978
+ 1329 3874
+ 1173 3980
= 3981 3949
= 3980 1
+ 807 3868
+ 801 3984
+ 1329 3873
+ 828 3986
= 3987 3898
= 3986 1
+ 807 1732
+ 802 3990
+ 1329 2575
+ 824 3992
= 3993 3900
+ 1329 3906
+ 1329 1
+ 798 3996
= 3995 3997
+ 1233 8
+ 1233 1
+ 5 4000
= 3999 4001
all 4002
spec 34 807 1796
spec 4003 799 4004
spec 3998 798 4005
refl 3991
law 4007
subst 3994 3990 3928 4006 4008
+ 1329 3900
+ 824 3996
= 4010 4011
spec 4003 802 4004
spec 4012 1732 4013
subst 3989 3991 3929 4009 4014
refl 3985
law 4016
subst 3988 3984 3929 4015 4017
+ 1329 3898
+ 828 3996
= 4019 4020
spec 4003 801 4004
spec 4021 3868 4022
subst 3983 3985 3930 4018 4023
refl 3979
law 4025
subst 3982 3978 3930 4024 4026
+ 2639 1
+ 1173 3996
= 4028 4029
+ 1232 5
+ 4031 1
= 4032 3952
all 4033
spec 23 806 1796
spec 4034 807 4035
spec 4030 3869 4036
subst 3927 3979 3931 4027 4037
subst 3927 3931 3885 3977 4038
refl 3923
law 4040
subst 3926 3922 3885 4039 4041
+ 3871 1
+ 799 4028
= 4043 4044
+ 798 5
+ 4046 1
= 4047 3905
all 4048
spec 23 809 1796
spec 4049 808 4050
spec 4045 3869 4051
subst 3883 3923 3886 4042 4052
subst 3883 3886 3862 3921 4053
refl 3878
law 4055
subst 3882 3877 3862 4054 4056
+ 3872 1
+ 809 4043
= 4058 4059
+ 799 5
+ 4061 1
+ 799 8
= 4062 4063
all 4064
spec 23 810 1796
spec 4065 3866 4066
spec 4060 3869 4067
subst 3876 3878 3863 4057 4068
+ 3867 804
+ 3872 2649
= 4071 4058
= 2649 1
+ 1732 803
+ 2575 2648
= 4075 1
+ 802 798
+ 801 4077
+ 799 4078
+ 824 1242
+ 828 4080
+ 798 4081
= 4082 1
+ 799 4077
+ 801 4084
+ 798 4080
+ 828 4086
= 4087 3898
+ 798 3900
+ 824 3906
= 4089 4090
+ 1242 8
+ 1242 1
+ 5 4093
= 4092 4094
all 4095
spec 34 799 1796
spec 4096 802 4097
spec 4091 798 4098
refl 4085
law 4100
subst 4088 4084 3868 4099 4101
+ 798 3898
+ 828 3906
= 4103 4104
spec 4096 801 4097
spec 4105 4077 4106
subst 4083 4085 3869 4102 4107
+ 798 803
+ 799 4109
+ 1242 2648
+ 798 4111
= 4112 3906
= 4111 1
+ 798 802
+ 801 4115
+ 1242 824
+ 828 4117
= 4118 3898
+ 1 1242
= 4093 4120
spec 15 798 1796
spec 4121 802 4122
refl 4116
law 4124
subst 4119 4115 4077 4123 4125
+ 1242 3898
+ 828 4093
= 4127 4128
+ 1241 8
+ 1241 1
+ 5 4131
= 4130 4132
all 4133
spec 34 798 1796
spec 4134 801 4135
spec 4129 802 4136
subst 4114 4116 4078 4126 4137
refl 4110
law 4139
subst 4113 4109 4078 4138 4140
+ 2575 1
+ 798 4093
= 4142 4143
+ 1242 5
+ 4145 1
= 4146 4092
all 4147
spec 23 799 1796
spec 4148 798 4149
spec 4144 803 4150
subst 4076 4110 4079 4141 4151
subst 4076 4079 3869 4108 4152
+ 1 2648
= 2649 4154
spec 4121 799 4122
refl 804
law 4157
subst 4155 800 1732 4156 4158
subst 4073 4074 3869 4153 4159
refl 4070
law 4161
subst 4072 804 3869 4160 4162
+ 1 2649
= 3255 4164
= 2645 1
+ 808 1728
+ 2639 2644
= 4168 1
+ 809 807
+ 810 4170
+ 806 4171
+ 799 1329
+ 809 4173
+ 1173 4174
= 4175 1
+ 806 4170
+ 810 4177
+ 1173 4173
+ 809 4179
= 4180 3881
+ 1173 3902
+ 799 3949
= 4182 4183
spec 3956 809 3957
spec 4184 807 4185
refl 4178
law 4187
subst 4181 4177 3866 4186 4188
+ 1173 3881
+ 809 3949
= 4190 4191
spec 3956 810 3957
spec 4192 4170 4193
subst 4176 4178 3867 4189 4194
+ 807 1728
+ 806 4196
+ 1329 2644
+ 1173 4198
= 4199 3949
= 4198 1
+ 807 809
+ 810 4202
+ 1329 799
+ 809 4204
= 4205 3881
+ 1 1329
= 3996 4207
spec 15 807 1796
spec 4208 809 4209
refl 4203
law 4211
subst 4206 4202 4170 4210 4212
+ 1329 3881
+ 809 3996
= 4214 4215
spec 4003 810 4004
spec 4216 809 4217
subst 4201 4203 4171 4213 4218
refl 4197
law 4220
subst 4200 4196 4171 4219 4221
spec 4030 1728 4036
subst 4169 4197 4172 4222 4223
subst 4169 4172 3867 4195 4224
+ 1 2644
= 2645 4226
spec 4208 806 4209
refl 1729
law 4229
subst 4227 1727 808 4228 4230
subst 4166 4167 3867 4225 4231
refl 3228
law 4233
subst 4165 1729 3867 4232 4234
subst 3865 4070 3870 4163 4235
subst 3865 3870 3863 4069 4236
subst 3864 3228 3863 4237 4234
+ 3869 3867
+ 3874 3872
= 4240 1
+ 810 3861
+ 801 4242
+ 828 3881
+ 809 3898
= 4244 4245
+ 806 8
+ 806 1
+ 5 4248
= 4247 4249
all 4250
spec 34 801 1796
spec 4251 810 4252
spec 4246 3861 4253
+ 3868 3867
+ 801 4255
+ 3873 3872
+ 828 4257
= 4258 3898
= 4257 1
+ 810 3860
+ 802 4261
+ 824 3881
+ 809 3900
= 4263 4264
+ 807 8
+ 807 1
+ 5 4267
= 4266 4268
all 4269
spec 34 802 1796
spec 4270 810 4271
spec 4265 3860 4272
+ 1732 3867
+ 802 4274
+ 2575 3872
+ 824 4276
= 4277 3900
= 4276 1
+ 809 3858
+ 810 4280
+ 799 4281
+ 799 3888
+ 809 4283
+ 798 4284
= 4285 1
+ 799 4280
+ 810 4287
+ 798 4283
+ 809 4289
= 4290 3881
+ 798 3902
+ 799 3906
= 4292 4293
spec 4096 809 4097
spec 4294 3858 4295
refl 4288
law 4297
subst 4291 4287 3860 4296 4298
+ 798 3881
+ 809 3906
= 4300 4301
spec 4096 810 4097
spec 4302 4280 4303
subst 4286 4288 4261 4299 4304
+ 798 3867
+ 799 4306
+ 1242 3872
+ 798 4308
= 4309 3906
= 4308 1
+ 798 3866
+ 810 4312
+ 1242 3871
+ 809 4314
= 4315 3881
= 4314 1
+ 798 808
+ 809 4318
+ 1242 2639
+ 799 4320
= 4321 3902
= 4320 1
+ 798 807
+ 806 4324
+ 1242 1329
+ 1173 4326
= 4327 3949
spec 4121 807 4122
refl 4325
law 4330
subst 4328 4324 3857 4329 4331
+ 1242 3949
+ 1173 4093
= 4333 4334
spec 4134 806 4135
spec 4335 807 4336
subst 4323 4325 3858 4332 4337
refl 4319
law 4339
subst 4322 4318 3858 4338 4340
+ 1242 3902
+ 799 4093
= 4342 4343
spec 4134 809 4135
spec 4344 808 4345
subst 4317 4319 4280 4341 4346
refl 4313
law 4348
subst 4316 4312 4280 4347 4349
+ 1242 3881
+ 809 4093
= 4351 4352
spec 4134 810 4135
spec 4353 3866 4354
subst 4311 4313 4281 4350 4355
refl 4307
law 4357
subst 4310 4306 4281 4356 4358
spec 4144 3867 4150
subst 4279 4307 4282 4359 4360
subst 4279 4282 4261 4305 4361
refl 4275
law 4363
subst 4278 4274 4261 4362 4364
+ 3873 1
+ 824 4142
= 4366 4367
+ 807 5
+ 4369 1
= 4370 4266
all 4371
spec 23 802 1796
spec 4372 1732 4373
spec 4368 3867 4374
subst 4260 4275 4262 4365 4375
subst 4260 4262 4242 4273 4376
refl 4256
law 4378
subst 4259 4255 4242 4377 4379
+ 3874 1
+ 828 4366
= 4381 4382
+ 806 5
+ 4384 1
= 4385 4247
all 4386
spec 23 801 1796
spec 4387 3868 4388
spec 4383 3867 4389
subst 4241 4256 4243 4380 4390
subst 4241 4243 3863 4254 4391
+ 3869 812
+ 3874 2641
= 4394 4381
= 2641 1
= 2641 4028
+ 1 799
= 3902 4398
spec 15 809 1796
spec 4399 810 4400
refl 812
law 4402
subst 4397 811 1728 4401 4403
subst 4396 4167 3867 4225 4404
refl 4393
law 4406
subst 4395 812 3867 4405 4407
+ 1 2641
= 3254 4409
= 2637 1
= 2637 4142
+ 1 824
= 3900 4413
spec 15 802 1796
spec 4414 801 4415
refl 1734
law 4417
subst 4412 1733 803 4416 4418
subst 4411 4074 3869 4153 4419
refl 3227
law 4421
subst 4410 1734 3869 4420 4422
subst 3856 4393 4239 4408 4423
subst 3856 4239 3863 4392 4424
subst 3856 3863 3228 4238 4425
mp 3229 1796 4426
+ 2655 2660
= 4428 1
+ 825 815
+ 824 4430
+ 816 4431
+ 818 4432
+ 828 4433
+ 809 4434
+ 802 4435
+ 827 4436
+ 819 4437
+ 801 4438
+ 810 4439
= 1 3258
= 3258 1
+ 828 826
+ 809 4443
+ 827 4444
+ 810 4445
+ 818 1744
+ 802 4447
+ 819 4448
+ 801 4449
+ 4446 4450
+ 806 2657
+ 799 4452
+ 1124 4453
+ 809 4454
+ 1155 2590
+ 824 4456
+ 818 4457
+ 828 4458
+ 4455 4459
= 4460 1
+ 4445 4450
+ 810 4462
+ 4454 4459
+ 809 4464
= 4465 3881
= 4464 1
+ 819 4436
+ 801 4468
+ 827 4469
+ 1300 1320
+ 807 4471
+ 815 4472
+ 1155 4473
+ 806 4474
+ 799 4475
+ 824 4476
+ 818 4477
+ 828 4478
+ 1124 4479
= 4480 1
+ 827 4468
+ 801 4482
+ 1124 4478
+ 828 4484
= 4485 3898
+ 818 1
+ 1124 4487
+ 1124 1
+ 818 4489
= 4488 4490
+ 1172 8
+ 1172 1
+ 5 4493
= 4492 4494
all 4495
spec 34 827 1796
spec 4496 819 4497
spec 4491 4436 4498
refl 4483
law 4500
subst 4486 4482 4438 4499 4501
+ 1124 3898
+ 828 4489
= 4503 4504
spec 4496 801 4497
spec 4505 4468 4506
subst 4481 4483 4439 4502 4507
+ 4444 4450
+ 827 4509
+ 4453 4459
+ 1124 4511
= 4512 4489
= 4511 1
+ 802 4434
+ 819 4515
+ 801 4516
+ 809 4517
+ 824 4475
+ 818 4519
+ 828 4520
+ 799 4521
= 4522 1
+ 809 4516
+ 801 4524
+ 799 4520
+ 828 4526
= 4527 3898
= 4526 1
+ 809 4515
+ 819 4530
+ 799 4519
+ 818 4532
= 4533 4487
spec 3904 4434 3911
refl 4531
law 4536
subst 4534 4530 4436 4535 4537
+ 799 4487
+ 818 3902
= 4539 4540
spec 3909 819 3910
spec 4541 4515 4542
subst 4529 4531 4468 4538 4543
refl 4525
law 4545
subst 4528 4524 4468 4544 4546
spec 3918 4516 3919
subst 4523 4525 4469 4547 4548
+ 4443 4450
+ 809 4550
+ 4452 4459
+ 799 4552
= 4553 3902
= 4552 1
+ 802 4433
+ 819 4556
+ 801 4557
+ 828 4558
+ 824 4474
+ 818 4560
+ 828 4561
+ 806 4562
= 4563 1
+ 828 4557
+ 801 4565
+ 806 4561
+ 828 4567
= 4568 3898
= 4567 1
+ 828 4556
+ 819 4571
+ 806 4560
+ 818 4573
= 4574 4487
+ 806 3900
+ 824 4248
= 4576 4577
+ 1173 8
+ 5 3949
= 4579 4580
all 4581
spec 34 828 1796
spec 4582 802 4583
spec 4578 4433 4584
refl 4572
law 4586
subst 4575 4571 4515 4585 4587
+ 806 4487
+ 818 4248
= 4589 4590
spec 4582 819 4583
spec 4591 4556 4592
subst 4570 4572 4516 4588 4593
refl 4566
law 4595
subst 4569 4565 4516 4594 4596
+ 806 3898
+ 828 4248
= 4598 4599
spec 4582 801 4583
spec 4600 4557 4601
subst 4564 4566 4517 4597 4602
+ 826 4450
+ 828 4604
+ 2657 4459
+ 806 4606
= 4607 4248
= 4606 1
+ 816 4430
+ 818 4610
+ 802 4611
+ 819 4612
+ 801 4613
+ 824 4614
+ 815 4471
+ 1155 4616
+ 824 4617
+ 818 4618
+ 828 4619
+ 807 4620
= 4621 1
+ 824 4613
+ 801 4623
+ 807 4619
+ 828 4625
= 4626 3898
= 4625 1
+ 824 4612
+ 819 4629
+ 807 4618
+ 818 4631
= 4632 4487
= 4631 1
+ 824 4611
+ 802 4635
+ 807 4617
+ 824 4637
= 4638 3900
= 4637 1
+ 824 4610
+ 818 4641
+ 807 4616
+ 1155 4643
+ 1155 1
= 4644 4645
+ 815 1
+ 807 4647
+ 815 4267
= 4648 4649
+ 1329 8
+ 5 3996
= 4651 4652
all 4653
spec 34 824 1796
spec 4654 816 4655
spec 4650 4430 4656
refl 4642
law 4658
subst 4646 4641 4432 4657 4659
+ 807 4645
+ 1155 4267
= 4661 4662
spec 4654 818 4655
spec 4663 4610 4664
subst 4640 4642 4433 4660 4665
refl 4636
law 4667
subst 4639 4635 4433 4666 4668
+ 807 3900
+ 824 4267
= 4670 4671
spec 4654 802 4655
spec 4672 4611 4673
subst 4634 4636 4556 4669 4674
refl 4630
law 4676
subst 4633 4629 4556 4675 4677
+ 807 4487
+ 818 4267
= 4679 4680
spec 4654 819 4655
spec 4681 4612 4682
subst 4628 4630 4557 4678 4683
refl 4624
law 4685
subst 4627 4623 4557 4684 4686
+ 807 3898
+ 828 4267
= 4688 4689
spec 4654 801 4655
spec 4690 4613 4691
subst 4622 4624 4558 4687 4692
+ 825 4450
+ 824 4694
+ 1300 4459
+ 807 4696
= 4697 4267
= 4696 1
+ 825 4449
+ 801 4700
+ 1300 4458
+ 828 4702
= 4703 3898
= 4702 1
+ 825 4448
+ 819 4706
+ 1300 4457
+ 818 4708
= 4709 4487
= 4708 1
+ 825 4447
+ 802 4712
+ 1300 4456
+ 824 4714
= 4715 3900
= 4714 1
+ 825 1744
+ 818 4718
+ 1300 2590
+ 1155 4720
= 4721 4645
+ 1300 4647
+ 1300 1
+ 815 4724
= 4723 4725
+ 1330 8
+ 1330 1
+ 5 4728
= 4727 4729
all 4730
spec 34 825 1796
spec 4731 816 4732
spec 4726 815 4733
refl 4719
law 4735
subst 4722 4718 4610 4734 4736
+ 1300 4645
+ 1155 4724
= 4738 4739
spec 4731 818 4732
spec 4740 1744 4741
subst 4717 4719 4611 4737 4742
refl 4713
law 4744
subst 4716 4712 4611 4743 4745
+ 1300 3900
+ 824 4724
= 4747 4748
spec 4731 802 4732
spec 4749 4447 4750
subst 4711 4713 4612 4746 4751
refl 4707
law 4753
subst 4710 4706 4612 4752 4754
+ 1300 4487
+ 818 4724
= 4756 4757
spec 4731 819 4732
spec 4758 4448 4759
subst 4705 4707 4613 4755 4760
refl 4701
law 4762
subst 4704 4700 4613 4761 4763
+ 1300 3898
+ 828 4724
= 4765 4766
spec 4731 801 4732
spec 4767 4449 4768
subst 4699 4701 4614 4764 4769
refl 4695
law 4771
subst 4698 4694 4614 4770 4772
+ 2657 1
+ 807 4724
= 4774 4775
+ 1329 5
+ 4777 1
= 4778 4651
all 4779
spec 23 824 1796
spec 4780 825 4781
spec 4776 4450 4782
subst 4609 4695 4615 4773 4783
subst 4609 4615 4558 4693 4784
refl 4605
law 4786
subst 4608 4604 4558 4785 4787
+ 4452 1
+ 806 4774
= 4789 4790
+ 1173 5
+ 4792 1
= 4793 4579
all 4794
spec 23 828 1796
spec 4795 826 4796
spec 4791 4450 4797
subst 4555 4605 4559 4788 4798
subst 4555 4559 4517 4603 4799
refl 4551
law 4801
subst 4554 4550 4517 4800 4802
+ 4453 1
+ 799 4789
= 4804 4805
spec 4049 4443 4050
spec 4806 4450 4807
subst 4514 4551 4518 4803 4808
subst 4514 4518 4469 4549 4809
refl 4510
law 4811
subst 4513 4509 4469 4810 4812
+ 4454 1
+ 1124 4804
= 4814 4815
+ 1172 5
+ 4817 1
= 4818 4492
all 4819
spec 23 827 1796
spec 4820 4444 4821
spec 4816 4450 4822
subst 4467 4510 4470 4813 4823
subst 4467 4470 4439 4508 4824
refl 4463
law 4826
subst 4466 4462 4439 4825 4827
+ 4455 1
+ 809 4814
= 4829 4830
spec 4065 4445 4066
spec 4831 4450 4832
subst 4461 4463 4440 4828 4833
+ 4446 822
+ 4455 2670
= 4836 4829
= 2670 1
+ 819 4447
+ 4839 803
+ 818 4456
+ 4841 2648
= 4842 1
+ 801 4448
+ 819 4844
+ 818 3898
+ 828 4487
= 4846 4847
+ 1155 8
+ 5 4645
= 4849 4850
all 4851
spec 34 819 1796
spec 4852 801 4853
spec 4848 4448 4854
+ 4447 803
+ 819 4856
+ 4456 2648
+ 818 4858
= 4859 4487
= 4858 1
+ 802 1744
+ 801 4862
+ 818 4863
+ 824 2590
+ 828 4865
+ 1155 4866
= 4867 1
+ 818 4862
+ 801 4869
+ 1155 4865
+ 828 4871
= 4872 3898
+ 1155 3900
+ 824 4645
= 4874 4875
+ 1154 8
+ 1154 1
+ 5 4878
= 4877 4879
all 4880
spec 34 818 1796
spec 4881 802 4882
spec 4876 1744 4883
refl 4870
law 4885
subst 4873 4869 4448 4884 4886
+ 1155 3898
+ 828 4645
= 4888 4889
spec 4881 801 4882
spec 4890 4862 4891
subst 4868 4870 4844 4887 4892
+ 1744 803
+ 818 4894
+ 2590 2648
+ 1155 4896
= 4897 4645
= 4896 1
+ 802 815
+ 801 4900
+ 816 4901
+ 824 1320
+ 828 4903
+ 815 4904
= 4905 1
+ 816 4900
+ 801 4907
+ 815 4903
+ 828 4909
= 4910 3898
+ 815 3900
+ 824 4647
= 4912 4913
+ 1320 8
+ 1320 1
+ 5 4916
= 4915 4917
all 4918
spec 34 816 1796
spec 4919 802 4920
spec 4914 815 4921
refl 4908
law 4923
subst 4911 4907 4862 4922 4924
+ 815 3898
+ 828 4647
= 4926 4927
spec 4919 801 4920
spec 4928 4900 4929
subst 4906 4908 4863 4925 4930
+ 815 803
+ 816 4932
+ 1320 2648
+ 815 4934
= 4935 4647
= 4934 1
+ 815 802
+ 801 4938
+ 1320 824
+ 828 4940
= 4941 3898
+ 1 1320
= 4916 4943
spec 15 815 1796
spec 4944 802 4945
refl 4939
law 4947
subst 4942 4938 4900 4946 4948
+ 1320 3898
+ 828 4916
= 4950 4951
+ 1319 8
+ 1319 1
+ 5 4954
= 4953 4955
all 4956
spec 34 815 1796
spec 4957 801 4958
spec 4952 802 4959
subst 4937 4939 4901 4949 4960
refl 4933
law 4962
subst 4936 4932 4901 4961 4963
+ 2590 1
+ 815 4916
= 4965 4966
+ 1320 5
+ 4968 1
= 4969 4915
all 4970
spec 23 816 1796
spec 4971 815 4972
spec 4967 803 4973
subst 4899 4933 4902 4964 4974
subst 4899 4902 4863 4931 4975
refl 4895
law 4977
subst 4898 4894 4863 4976 4978
+ 4456 1
+ 1155 4965
= 4980 4981
+ 1154 5
+ 4983 1
= 4984 4877
all 4985
spec 23 818 1796
spec 4986 1744 4987
spec 4982 803 4988
subst 4861 4895 4864 4979 4989
subst 4861 4864 4844 4893 4990
refl 4857
law 4992
subst 4860 4856 4844 4991 4993
+ 4841 1
+ 818 4980
= 4995 4996
+ 1155 5
+ 4998 1
= 4999 4849
all 5000
spec 23 819 1796
spec 5001 4447 5002
spec 4997 803 5003
subst 4843 4857 4845 4994 5004
subst 4843 4845 4450 4855 5005
= 2670 4154
= 2669 1
= 2654 1
+ 818 815
+ 819 5010
+ 816 5011
+ 1155 1320
+ 818 5013
+ 815 5014
= 5015 1
+ 816 5010
+ 819 5017
+ 815 5013
+ 818 5019
= 5020 4487
+ 815 4645
+ 1155 4647
= 5022 5023
spec 4919 818 4920
spec 5024 815 5025
refl 5018
law 5027
subst 5021 5017 4447 5026 5028
+ 815 4487
+ 818 4647
= 5030 5031
spec 4919 819 4920
spec 5032 5010 5033
subst 5016 5018 4839 5029 5034
+ 815 1745
+ 816 5036
+ 1320 2653
+ 815 5038
= 5039 4647
= 5038 1
+ 815 818
+ 819 5042
+ 1320 1155
+ 818 5044
= 5045 4487
spec 4944 818 4945
refl 5043
law 5048
subst 5046 5042 5010 5047 5049
+ 1320 4487
+ 818 4916
= 5051 5052
spec 4957 819 4958
spec 5053 818 5054
subst 5041 5043 5011 5050 5055
refl 5037
law 5057
subst 5040 5036 5011 5056 5058
spec 4967 1745 4973
subst 5009 5037 5012 5059 5060
subst 5009 5012 4839 5035 5061
+ 1744 820
+ 2590 2668
= 5064 4965
+ 1 1155
= 4645 5066
spec 15 818 1796
spec 5067 819 5068
refl 5063
law 5070
subst 5065 820 1745 5069 5071
+ 1 2668
= 2669 5073
spec 4944 816 4945
refl 821
law 5076
subst 5074 817 1744 5075 5077
subst 5008 5063 1746 5072 5078
subst 5008 1746 4839 5062 5079
refl 822
law 5081
subst 5007 821 4839 5080 5082
subst 4838 4840 4450 5006 5083
refl 4835
law 5085
subst 4837 822 4450 5084 5086
+ 1 2670
= 3258 5088
= 2665 1
+ 827 4443
+ 5091 1728
+ 1124 4452
+ 5093 2644
= 5094 1
+ 810 4444
+ 827 5096
+ 1124 3881
+ 809 4489
= 5098 5099
spec 4496 810 4497
spec 5100 4444 5101
+ 4443 1728
+ 827 5103
+ 4452 2644
+ 1124 5105
= 5106 4489
= 5105 1
+ 809 826
+ 810 5109
+ 828 5110
+ 799 2657
+ 809 5112
+ 806 5113
= 5114 1
+ 828 5109
+ 810 5116
+ 806 5112
+ 809 5118
= 5119 3881
+ 806 3902
+ 799 4248
= 5121 5122
spec 4582 809 4583
spec 5123 826 5124
refl 5117
law 5126
subst 5120 5116 4444 5125 5127
+ 806 3881
+ 809 4248
= 5129 5130
spec 4582 810 4583
spec 5131 5109 5132
subst 5115 5117 5096 5128 5133
+ 826 1728
+ 828 5135
+ 2657 2644
+ 806 5137
= 5138 4248
= 5137 1
+ 809 825
+ 810 5141
+ 824 5142
+ 799 1300
+ 809 5144
+ 807 5145
= 5146 1
+ 824 5141
+ 810 5148
+ 807 5144
+ 809 5150
= 5151 3881
+ 807 3902
+ 799 4267
= 5153 5154
spec 4654 809 4655
spec 5155 825 5156
refl 5149
law 5158
subst 5152 5148 5109 5157 5159
+ 807 3881
+ 809 4267
= 5161 5162
spec 4654 810 4655
spec 5163 5141 5164
subst 5147 5149 5110 5160 5165
+ 825 1728
+ 824 5167
+ 1300 2644
+ 807 5169
= 5170 4267
= 5169 1
+ 825 809
+ 810 5173
+ 1300 799
+ 809 5175
= 5176 3881
+ 1 1300
= 4724 5178
spec 15 825 1796
spec 5179 809 5180
refl 5174
law 5182
subst 5177 5173 5141 5181 5183
+ 1300 3881
+ 809 4724
= 5185 5186
spec 4731 810 4732
spec 5187 809 5188
subst 5172 5174 5142 5184 5189
refl 5168
law 5191
subst 5171 5167 5142 5190 5192
spec 4776 1728 4782
subst 5140 5168 5143 5193 5194
subst 5140 5143 5110 5166 5195
refl 5136
law 5197
subst 5139 5135 5110 5196 5198
spec 4791 1728 4797
subst 5108 5136 5111 5199 5200
subst 5108 5111 5096 5134 5201
refl 5104
law 5203
subst 5107 5103 5096 5202 5204
+ 5093 1
+ 1124 4789
= 5206 5207
spec 4820 4443 4821
spec 5208 1728 5209
subst 5095 5104 5097 5205 5210
subst 5095 5097 4446 5102 5211
= 2665 4226
= 2664 1
= 2659 1
+ 828 825
+ 827 5216
+ 824 5217
+ 806 1300
+ 1124 5219
+ 807 5220
= 5221 1
+ 824 5216
+ 827 5223
+ 807 5219
+ 1124 5225
= 5226 4489
+ 807 4248
+ 806 4267
= 5228 5229
spec 4654 828 4655
spec 5230 825 5231
refl 5224
law 5233
subst 5227 5223 4443 5232 5234
+ 807 4489
+ 1124 4267
= 5236 5237
spec 4654 827 4655
spec 5238 5216 5239
subst 5222 5224 5091 5235 5240
+ 825 829
+ 824 5242
+ 1300 2658
+ 807 5244
= 5245 4267
= 5244 1
+ 825 828
+ 827 5248
+ 1300 806
+ 1124 5250
= 5251 4489
spec 5179 828 5180
refl 5249
law 5254
subst 5252 5248 5216 5253 5255
+ 1300 4489
+ 1124 4724
= 5257 5258
spec 4731 827 4732
spec 5259 828 5260
subst 5247 5249 5217 5256 5261
refl 5243
law 5263
subst 5246 5242 5217 5262 5264
spec 4776 829 4782
subst 5215 5243 5218 5265 5266
subst 5215 5218 5091 5241 5267
+ 826 1739
+ 2657 2663
= 5270 4774
+ 1 806
= 4248 5272
spec 15 828 1796
spec 5273 827 5274
refl 5269
law 5276
subst 5271 1739 829 5275 5277
+ 1 2663
= 2664 5279
spec 5179 824 5180
refl 1740
law 5282
subst 5280 1738 826 5281 5283
subst 5214 5269 830 5278 5284
subst 5214 830 5091 5268 5285
refl 1741
law 5287
subst 5213 1740 5091 5286 5288
subst 5090 5092 4446 5212 5289
refl 3231
law 5291
subst 5089 1741 4446 5290 5292
subst 4442 4835 4451 5087 5293
subst 4442 4451 4440 4834 5294
subst 4441 3231 4440 5295 5292
+ 4450 4446
+ 4459 4455
= 5298 1
+ 810 4438
+ 801 5300
spec 4246 4438 4253
+ 4449 4446
+ 801 5303
+ 4458 4455
+ 828 5305
= 5306 3898
= 5305 1
+ 810 4437
+ 819 5309
+ 818 3881
+ 809 4487
= 5311 5312
spec 4852 810 4853
spec 5313 4437 5314
+ 4448 4446
+ 819 5316
+ 4457 4455
+ 818 5318
= 5319 4487
= 5318 1
+ 827 4435
+ 810 5322
+ 802 5323
+ 1124 4476
+ 809 5325
+ 824 5326
= 5327 1
+ 802 5322
+ 810 5329
+ 824 5325
+ 809 5331
= 5332 3881
+ 824 4489
+ 1124 3900
= 5334 5335
spec 4270 827 4271
spec 5336 4435 5337
refl 5330
law 5339
subst 5333 5329 4437 5338 5340
spec 4265 5322 4272
subst 5328 5330 5309 5341 5342
+ 4447 4446
+ 802 5344
+ 4456 4455
+ 824 5346
= 5347 3900
= 5346 1
+ 828 4432
+ 809 5350
+ 827 5351
+ 810 5352
+ 818 5353
+ 806 4473
+ 799 5355
+ 1124 5356
+ 809 5357
+ 1155 5358
= 5359 1
+ 818 5352
+ 810 5361
+ 1155 5357
+ 809 5363
= 5364 3881
= 5363 1
+ 818 5351
+ 827 5367
+ 1155 5356
+ 1124 5369
= 5370 4489
= 5369 1
+ 818 5350
+ 809 5373
+ 1155 5355
+ 799 5375
= 5376 3902
+ 1155 4248
+ 806 4645
= 5378 5379
spec 4881 828 4882
spec 5380 4432 5381
refl 5374
law 5383
subst 5377 5373 4434 5382 5384
+ 1155 3902
+ 799 4645
= 5386 5387
spec 4881 809 4882
spec 5388 5350 5389
subst 5372 5374 4435 5385 5390
refl 5368
law 5392
subst 5371 5367 4435 5391 5393
+ 1155 4489
+ 1124 4645
= 5395 5396
spec 4881 827 4882
spec 5397 5351 5398
subst 5366 5368 5322 5394 5399
refl 5362
law 5401
subst 5365 5361 5322 5400 5402
+ 1155 3881
+ 809 4645
= 5404 5405
spec 4881 810 4882
spec 5406 5352 5407
subst 5360 5362 5323 5403 5408
+ 1744 4446
+ 818 5410
+ 2590 4455
+ 1155 5412
= 5413 4645
= 5412 1
+ 828 4431
+ 809 5416
+ 827 5417
+ 810 5418
+ 816 5419
+ 806 4472
+ 799 5421
+ 1124 5422
+ 809 5423
+ 815 5424
= 5425 1
+ 816 5418
+ 810 5427
+ 815 5423
+ 809 5429
= 5430 3881
= 5429 1
+ 816 5417
+ 827 5433
+ 815 5422
+ 1124 5435
= 5436 4489
= 5435 1
+ 816 5416
+ 809 5439
+ 815 5421
+ 799 5441
= 5442 3902
+ 815 4248
+ 806 4647
= 5444 5445
spec 4919 828 4920
spec 5446 4431 5447
refl 5440
law 5449
subst 5443 5439 5350 5448 5450
+ 815 3902
+ 799 4647
= 5452 5453
spec 4919 809 4920
spec 5454 5416 5455
subst 5438 5440 5351 5451 5456
refl 5434
law 5458
subst 5437 5433 5351 5457 5459
+ 815 4489
+ 1124 4647
= 5461 5462
spec 4919 827 4920
spec 5463 5417 5464
subst 5432 5434 5352 5460 5465
refl 5428
law 5467
subst 5431 5427 5352 5466 5468
+ 815 3881
+ 809 4647
= 5470 5471
spec 4919 810 4920
spec 5472 5418 5473
subst 5426 5428 5353 5469 5474
+ 815 4446
+ 816 5476
+ 1320 4455
+ 815 5478
= 5479 4647
= 5478 1
+ 815 4445
+ 810 5482
+ 1320 4454
+ 809 5484
= 5485 3881
= 5484 1
+ 815 4444
+ 827 5488
+ 1320 4453
+ 1124 5490
= 5491 4489
= 5490 1
+ 815 4443
+ 809 5494
+ 1320 4452
+ 799 5496
= 5497 3902
= 5496 1
+ 815 826
+ 828 5500
+ 1320 2657
+ 806 5502
= 5503 4248
= 5502 1
+ 815 825
+ 824 5506
+ 1320 1300
+ 807 5508
= 5509 4267
spec 4944 825 4945
refl 5507
law 5512
subst 5510 5506 4430 5511 5513
+ 1320 4267
+ 807 4916
= 5515 5516
spec 4957 824 4958
spec 5517 825 5518
subst 5505 5507 4431 5514 5519
refl 5501
law 5521
subst 5504 5500 4431 5520 5522
+ 1320 4248
+ 806 4916
= 5524 5525
spec 4957 828 4958
spec 5526 826 5527
subst 5499 5501 5416 5523 5528
refl 5495
law 5530
subst 5498 5494 5416 5529 5531
+ 1320 3902
+ 799 4916
= 5533 5534
spec 4957 809 4958
spec 5535 4443 5536
subst 5493 5495 5417 5532 5537
refl 5489
law 5539
subst 5492 5488 5417 5538 5540
+ 1320 4489
+ 1124 4916
= 5542 5543
spec 4957 827 4958
spec 5544 4444 5545
subst 5487 5489 5418 5541 5546
refl 5483
law 5548
subst 5486 5482 5418 5547 5549
+ 1320 3881
+ 809 4916
= 5551 5552
spec 4957 810 4958
spec 5553 4445 5554
subst 5481 5483 5419 5550 5555
refl 5477
law 5557
subst 5480 5476 5419 5556 5558
spec 4967 4446 4973
subst 5415 5477 5420 5559 5560
subst 5415 5420 5353 5475 5561
refl 5411
law 5563
subst 5414 5410 5353 5562 5564
spec 4982 4446 4988
subst 5349 5411 5354 5565 5566
subst 5349 5354 5323 5409 5567
refl 5345
law 5569
subst 5348 5344 5323 5568 5570
+ 4457 1
+ 824 4980
= 5572 5573
spec 4372 4447 4373
spec 5574 4446 5575
subst 5321 5345 5324 5571 5576
subst 5321 5324 5309 5343 5577
refl 5317
law 5579
subst 5320 5316 5309 5578 5580
+ 4458 1
+ 818 5572
= 5582 5583
spec 5001 4448 5002
spec 5584 4446 5585
subst 5308 5317 5310 5581 5586
subst 5308 5310 5300 5315 5587
refl 5304
law 5589
subst 5307 5303 5300 5588 5590
+ 4459 1
+ 828 5582
= 5592 5593
spec 4387 4449 4388
spec 5594 4446 5595
subst 5299 5304 5301 5591 5596
subst 5299 5301 4440 5302 5597
+ 4450 831
+ 4459 2660
= 5600 5592
= 2660 1
+ 5091 811
+ 5093 2640
= 5604 5206
refl 5603
law 5606
subst 5605 811 1728 4401 5607
+ 1 2640
= 2660 5609
refl 831
law 5611
subst 5610 830 5091 5268 5612
subst 5602 5603 5092 5608 5613
subst 5602 5092 4446 5212 5614
refl 5599
law 5616
subst 5601 831 4446 5615 5617
+ 1 2660
= 4428 5619
= 2655 1
+ 4839 1733
+ 4841 2636
= 5623 4995
refl 5622
law 5625
subst 5624 1733 803 4416 5626
+ 1 2636
= 2655 5628
refl 1747
law 5630
subst 5629 1746 4839 5062 5631
subst 5621 5622 4840 5627 5632
subst 5621 4840 4450 5006 5633
refl 3230
law 5635
subst 5620 1747 4450 5634 5636
subst 4429 5599 5297 5618 5637
subst 4429 5297 4440 5598 5638
subst 4429 4440 3231 5296 5639
mp 3232 4427 5640
intro 5641
mp 3235 3855 5642
mp 2635 3226 5643
mp 1272 5644 1796
mp 2625 2626 5645
intro 5646
mp 2611 2612 5647
intro 5648
mp 2571 2572 5649
intro 5650
mp 2531 2532 5651
intro 5652
mp 2481 2482 5653
intro 5654
mp 2431 2432 5655
intro 5656
mp 2379 2380 5657
intro 5658
mp 2329 2330 5659
intro 5660
mp 2281 1796 5661
intro 5662
gen 5663
mp 1274 1796 5664
intro 5665
dne 5666
mp 2219 1796 5667
intro 5668
gen 5669
mp 1277 1796 5670
intro 5671
dne 5672
mp 2157 1796 5673
intro 5674
gen 5675
mp 1280 1796 5676
intro 5677
dne 5678
mp 2095 1796 5679
intro 5680
gen 5681
mp 1283 1796 5682
intro 5683
dne 5684
mp 2033 1796 5685
intro 5686
gen 5687
mp 1286 1796 5688
intro 5689
dne 5690
mp 1986 1796 5691
intro 5692
gen 5693
mp 1289 1796 5694
intro 5695
dne 5696
mp 1929 1796 5697
intro 5698
gen 5699
mp 1292 1796 5700
intro 5701
dne 5702
mp 1876 1796 5703
intro 5704
gen 5705
mp 1295 1796 5706
intro 5707
dne 5708
intro 5709
gen 5710
gen 5711
gen 5712
gen 5713
gen 5714
gen 5715
gen 5716
gen 5717
mp 1786 1811 5718
intro 5719
= 259 383
spec 15 78 1796
spec 5721 17 5722
mp 1719 1796 5723
+ 1 17
= 25 5725
spec 15 5 1796
spec 5726 1 5727
mp 14 5724 5728
intro 5729
gen 5730
gen 5731
gen 5732
gen 5733
mp 1726 5720 5734
intro 5735
+ 887 94
+ 139 144
= 5737 5738
= 1690 255
+ 887 103
+ 94 1
+ 5741 5742
+ 1682 1692
= 5743 5744
imp 5740 5745
imp 5739 5746
+ 888 144
+ 887 146
= 5748 5749
+ 888 101
+ 144 1
+ 5751 5752
+ 146 5
+ 5741 5754
= 5753 5755
imp 121 5756
imp 5750 5757
all 5758
+ 884 146
+ 888 141
= 5760 5761
+ 97 1
= 5763 18
+ 884 97
+ 146 1
+ 5765 5766
+ 888 17
+ 141 5
+ 5768 5769
= 5767 5770
imp 5764 5771
imp 5762 5772
all 5773
all 5774
+ 882 141
+ 884 139
= 5776 5777
+ 882 78
+ 141 1
+ 5779 5780
+ 884 17
+ 139 5
+ 5782 5783
= 5781 5784
imp 82 5785
imp 5778 5786
all 5787
all 5788
all 5789
+ 2034 77
+ 882 887
= 5791 5792
+ 2034 78
+ 5794 259
+ 882 17
+ 887 5
+ 5796 5797
= 5795 5798
imp 82 5799
imp 5793 5800
all 5801
all 5802
all 5803
all 5804
+ 2096 77
+ 2034 75
= 5806 5807
+ 2096 78
+ 5809 259
+ 2034 17
+ 5811 262
= 5810 5812
imp 82 5813
imp 5808 5814
all 5815
all 5816
all 5817
all 5818
all 5819
+ 2158 77
= 5821 256
+ 2158 78
+ 5823 259
= 5824 263
imp 82 5825
imp 5822 5826
all 5827
all 5828
all 5829
all 5830
all 5831
all 5832
spec 273 139 1796
spec 5833 141 5834
spec 5820 94 5835
spec 5805 97 5836
spec 5790 98 5837
spec 5775 95 5838
spec 5759 78 5839
spec 5747 17 5840
mp 631 5841 1796
mp 112 5842 1796
mp 1688 1796 5843
+ 141 101
= 5845 339
+ 95 1
= 5847 76
+ 1685 119
+ 1689 1683
= 5849 5850
imp 5848 5851
imp 5846 5852
+ 98 1
+ 95 5
= 5854 5855
+ 1682 5763
+ 94 5
+ 1685 5858
= 5857 5859
imp 5856 5860
imp 631 5861
all 5862
= 1690 18
+ 139 17
+ 144 5
+ 5865 5866
= 5743 5867
imp 5864 5868
imp 5739 5869
all 5870
all 5871
+ 888 78
+ 5873 5752
+ 887 17
+ 5875 5754
= 5874 5876
imp 82 5877
imp 5750 5878
all 5879
all 5880
all 5881
+ 884 77
= 5883 5761
+ 884 78
+ 5885 259
= 5886 5770
imp 82 5887
imp 5884 5888
all 5889
all 5890
all 5891
all 5892
+ 882 77
+ 884 75
= 5894 5895
+ 5779 259
+ 5782 262
= 5897 5898
imp 82 5899
imp 5896 5900
all 5901
all 5902
all 5903
all 5904
all 5905
= 5791 256
= 5795 263
imp 82 5908
imp 5907 5909
all 5910
all 5911
all 5912
all 5913
all 5914
all 5915
spec 273 146 1796
spec 5916 144 5917
spec 5906 101 5918
spec 5893 103 5919
spec 5882 75 5920
spec 5872 77 5921
spec 5863 5 5922
spec 5853 1 5923
mp 634 5924 1796
mp 85 5925 1796
mp 1695 5844 5926
intro 5927
intro 5928
mp 85 1796 1796
intro 5930
intro 5931
mp 114 1796 5932
intro 5933
dne 5934
mp 85 5929 5935
intro 5936
mp 112 1796 1796
intro 5938
intro 5939
mp 114 1796 5940
intro 5941
dne 5942
mp 112 5937 5943
intro 5944
mp 115 5945 1796
intro 5946
mp 634 1796 1796
intro 5948
intro 5949
mp 636 1796 5950
intro 5951
dne 5952
mp 634 5947 5953
intro 5954
mp 631 1796 1796
intro 5956
intro 5957
mp 636 1796 5958
intro 5959
dne 5960
mp 631 5955 5961
intro 5962
mp 637 5963 1796
intro 5964
intro 5965
gen 5966
gen 5967
gen 5968
gen 5969
gen 5970
gen 5971
gen 5972
gen 5973
gen 5974
gen 5975
gen 5976
gen 5977
gen 5978
gen 5979
gen 5980
gen 5981
mp 1716 5736 5982
intro 5983
* 0 75
+ 5985 1539
+ 5986 1543
+ 5987 101
* 1246 75
+ 5989 1547
+ 5990 1550
+ 5991 97
= 5988 5992
+ 1543 5990
+ 5994 1543
+ 5995 98
+ 1550 5986
+ 5997 1550
+ 5998 103
= 5996 5999
imp 6000 106
imp 5993 6001
imp 6002 106
imp 6003 106
all 6004
imp 6005 106
imp 6006 106
all 6007
imp 6008 106
imp 6009 106
all 6010
imp 6011 106
spec 1595 17 1796
* 0 77
+ 6014 5989
+ 6015 1543
+ 6016 103
* 1246 77
+ 6018 5985
+ 6019 1550
+ 6020 101
= 6017 6021
+ 1543 6019
+ 6023 1543
+ 6024 95
+ 1550 6015
+ 6026 1550
+ 6027 98
= 6025 6028
imp 6029 106
imp 6022 6030
imp 6031 106
imp 6032 106
all 6033
imp 6034 106
imp 6035 106
all 6036
imp 6037 106
spec 6010 78 1796
+ 1538 6018
+ 6040 1543
+ 6041 98
+ 1546 6014
+ 6043 1550
+ 6044 103
= 6042 6045
+ 1543 6043
+ 6047 1543
+ 6048 75
+ 1550 6040
+ 6050 1550
+ 6051 95
= 6049 6052
imp 6053 106
imp 6046 6054
imp 6055 106
imp 6056 106
all 6057
imp 6058 106
spec 6036 1 1796
+ 1547 1546
+ 42 1549
+ 6061 6062
+ 6063 95
+ 1539 1538
+ 1542 1541
+ 6065 6066
+ 6067 98
= 6064 6068
+ 6062 6065
+ 6070 6062
+ 6071 77
+ 6066 6061
+ 6073 6066
+ 6074 75
= 6072 6075
imp 6076 106
imp 6069 6077
imp 6078 106
spec 6057 5 1796
= 1656 1655
= 1659 1658
imp 6082 106
imp 6081 6083
imp 6084 106
+ 6063 1544
+ 6067 1551
= 6086 6087
+ 6071 1555
+ 6074 1558
= 6089 6090
imp 6091 106
imp 6088 6092
imp 6093 106
+ 1541 1539
+ 6040 6095
+ 6014 1546
+ 1547 1549
+ 6097 6098
+ 6096 6099
+ 1549 1547
+ 6043 6101
+ 6018 1538
+ 1539 1541
+ 6103 6104
+ 6102 6105
= 6100 6106
+ 6095 6043
+ 6108 6095
+ 6098 6103
+ 6110 6098
+ 6109 6111
+ 6101 6040
+ 6113 6101
+ 6104 6097
+ 6115 6104
+ 6114 6116
= 6112 6117
imp 6118 106
imp 6107 6119
imp 6120 106
+ 6105 98
+ 6099 103
= 6122 6123
+ 6116 1
+ 6111 95
= 6125 6126
imp 6127 106
imp 6124 6128
imp 6129 106
+ 6096 98
+ 6102 103
= 6131 6132
+ 6109 1
+ 6114 95
= 6134 6135
imp 6136 106
imp 6133 6137
imp 6138 106
imp 6130 6139
imp 6121 6140
+ 6015 6061
+ 5985 6018
+ 6143 1540
+ 6142 6144
+ 6019 6065
+ 5989 6014
+ 6147 1548
+ 6146 6148
= 6145 6149
+ 6061 6019
+ 6151 6061
+ 1540 6147
+ 6153 1540
+ 6152 6154
+ 6065 6015
+ 6156 6065
+ 1548 6143
+ 6158 1548
+ 6157 6159
= 6155 6160
imp 6161 106
imp 6150 6162
imp 6163 106
+ 6148 103
+ 6144 101
= 6165 6166
+ 6159 1
+ 6154 5
= 6168 6169
imp 6170 106
imp 6167 6171
imp 6172 106
+ 6142 103
+ 6146 101
= 6174 6175
+ 6152 1
+ 6157 5
= 6177 6178
imp 6179 106
imp 6176 6180
imp 6181 106
imp 6173 6182
imp 6164 6183
all 6184
* 1246 95
+ 5985 6186
+ 6187 6040
* 0 95
+ 6189 5989
+ 6190 6097
+ 6188 6191
+ 5989 6189
+ 6193 6043
+ 6186 5985
+ 6195 6103
+ 6194 6196
= 6192 6197
+ 6040 6193
+ 6199 6040
+ 6097 6195
+ 6201 6097
+ 6200 6202
+ 6043 6187
+ 6204 6043
+ 6103 6190
+ 6206 6103
+ 6205 6207
= 6203 6208
imp 6209 106
imp 6198 6210
imp 6211 106
+ 6196 17
+ 6191 97
= 6213 6214
+ 6207 1
+ 6202 5
= 6216 6217
imp 6218 106
imp 6215 6219
imp 6220 106
+ 6188 17
+ 6194 97
= 6222 6223
+ 6200 1
+ 6205 5
= 6225 6226
imp 6227 106
imp 6224 6228
imp 6229 106
imp 6221 6230
imp 6212 6231
all 6232
all 6233
* 1246 98
+ 6189 6235
+ 6236 6015
* 0 98
+ 6238 6186
+ 6239 6143
+ 6237 6240
+ 6186 6238
+ 6242 6019
+ 6235 6189
+ 6244 6147
+ 6243 6245
= 6241 6246
+ 6015 6242
+ 6248 6015
+ 6143 6244
+ 6250 6143
+ 6249 6251
+ 6019 6236
+ 6253 6019
+ 6147 6239
+ 6255 6147
+ 6254 6256
= 6252 6257
imp 6258 106
imp 6247 6259
imp 6260 106
+ 6245 17
+ 6240 78
= 6262 6263
+ 6256 1
+ 6251 5
= 6265 6266
imp 6267 106
imp 6264 6268
imp 6269 106
+ 6237 17
+ 6243 78
= 6271 6272
+ 6249 1
+ 6254 5
= 6274 6275
imp 6276 106
imp 6273 6277
imp 6278 106
imp 6270 6279
imp 6261 6280
all 6281
all 6282
all 6283
* 1246 103
+ 6238 6285
+ 6286 6187
* 0 103
+ 6288 6235
+ 6289 6190
+ 6287 6290
+ 6235 6288
+ 6292 6193
+ 6285 6238
+ 6294 6195
+ 6293 6295
= 6291 6296
+ 6187 6292
+ 6298 6187
+ 6299 77
+ 6193 6286
+ 6301 6193
+ 6195 6289
+ 6303 6195
+ 6302 6304
= 6300 6305
imp 6306 106
imp 6297 6307
imp 6308 106
+ 6295 17
+ 6290 78
= 6310 6311
+ 6304 1
= 6313 84
imp 6314 106
imp 6312 6315
imp 6316 106
+ 6287 17
+ 6293 78
= 6318 6319
+ 6299 1
+ 6302 5
= 6321 6322
imp 6323 106
imp 6320 6324
imp 6325 106
imp 6317 6326
imp 6309 6327
all 6328
all 6329
all 6330
all 6331
* 1246 101
+ 6288 6333
+ 6334 6236
* 0 101
+ 6336 6285
+ 6337 6239
+ 6335 6338
+ 6285 6336
+ 6340 6242
+ 6333 6288
+ 6342 6244
+ 6341 6343
= 6339 6344
+ 6236 6340
+ 6346 6236
+ 6347 77
+ 6242 6334
+ 6349 6242
+ 6350 75
= 6348 6351
imp 6352 106
imp 6345 6353
imp 6354 106
+ 6343 17
+ 6338 78
= 6356 6357
imp 6358 113
imp 6359 106
+ 6335 17
+ 6341 78
= 6361 6362
+ 6347 1
+ 6350 5
= 6364 6365
imp 6366 106
imp 6363 6367
imp 6368 106
imp 6360 6369
imp 6355 6370
all 6371
all 6372
all 6373
all 6374
all 6375
* 1246 97
+ 6336 6377
+ 6378 6286
+ 6379 95
* 0 97
+ 6333 6381
+ 6382 6292
+ 6377 6336
+ 6384 6294
+ 6383 6385
= 6380 6386
+ 6286 6382
+ 6388 6286
+ 6389 77
+ 6292 6378
+ 6391 6292
+ 6392 75
= 6390 6393
imp 6394 106
imp 6387 6395
imp 6396 106
+ 6385 17
= 6398 111
imp 6399 113
imp 6400 106
+ 6379 17
+ 6383 78
= 6402 6403
+ 6389 1
+ 6392 5
= 6405 6406
imp 6407 106
imp 6404 6408
imp 6409 106
imp 6401 6410
imp 6397 6411
all 6412
all 6413
all 6414
all 6415
all 6416
all 6417
* 1246 94
+ 6381 6419
+ 6420 6334
+ 6421 95
* 0 94
+ 6377 6423
+ 6424 6340
+ 6425 98
= 6422 6426
+ 6334 6424
+ 6428 6334
+ 6429 77
+ 6340 6420
+ 6431 6340
+ 6432 75
= 6430 6433
imp 6434 106
imp 6427 6435
imp 6436 106
+ 6421 17
+ 6425 78
= 6438 6439
+ 6429 1
+ 6432 5
= 6441 6442
imp 6443 106
imp 6440 6444
imp 6445 106
imp 115 6446
imp 6437 6447
all 6448
all 6449
all 6450
all 6451
all 6452
all 6453
all 6454
* 1246 144
+ 6423 6456
+ 6457 6378
+ 6458 95
* 0 144
+ 6419 6460
+ 6461 6382
+ 6462 98
= 6459 6463
+ 6378 6461
+ 6465 6378
+ 6466 77
= 6467 104
imp 6468 106
imp 6464 6469
imp 6470 106
+ 6458 17
+ 6462 78
= 6472 6473
+ 6466 1
= 6475 120
imp 6476 106
imp 6474 6477
imp 6478 106
imp 115 6479
imp 6471 6480
all 6481
all 6482
all 6483
all 6484
all 6485
all 6486
all 6487
all 6488
* 1246 146
+ 6460 6490
+ 6491 6420
+ 6492 95
* 0 146
+ 6456 6494
+ 6495 6424
+ 6496 98
= 6493 6497
imp 6498 107
imp 6499 106
+ 6492 17
+ 6496 78
= 6501 6502
imp 6503 122
imp 6504 106
imp 115 6505
imp 6500 6506
all 6507
all 6508
all 6509
all 6510
all 6511
all 6512
all 6513
all 6514
all 6515
* 1246 141
+ 6494 6517
+ 6518 6457
+ 6519 95
= 6520 99
imp 6521 107
imp 6522 106
+ 6519 17
= 6524 117
imp 6525 122
imp 6526 106
imp 115 6527
imp 6523 6528
all 6529
all 6530
all 6531
all 6532
all 6533
all 6534
all 6535
all 6536
all 6537
all 6538
spec 137 6063 1796
spec 6539 6067 6540
spec 6516 6071 6541
spec 6489 6074 6542
spec 6455 1551 6543
spec 6418 1544 6544
spec 6376 1558 6545
spec 6332 1555 6546
spec 6284 98 6547
spec 6234 95 6548
spec 6185 75 6549
spec 6141 77 6550
+ 42 1539
+ 6040 6552
+ 1547 1542
+ 6097 6554
+ 6553 6555
+ 1542 1547
+ 6043 6557
+ 1539 42
+ 6103 6559
+ 6558 6560
= 6556 6561
+ 6552 6043
+ 6563 6552
+ 6554 6103
+ 6565 6554
+ 6564 6566
+ 6557 6040
+ 6568 6557
+ 6559 6097
+ 6570 6559
+ 6569 6571
= 6567 6572
imp 6573 106
imp 6562 6574
imp 6575 106
+ 6015 6062
+ 6143 1543
+ 6577 6578
+ 6019 6066
+ 6147 1550
+ 6580 6581
= 6579 6582
+ 6062 6019
+ 6584 6062
+ 1543 6147
+ 6586 1543
+ 6585 6587
+ 6066 6015
+ 6589 6066
+ 1550 6143
+ 6591 1550
+ 6590 6592
= 6588 6593
imp 6594 106
imp 6583 6595
imp 6596 106
all 6597
+ 1547 6186
+ 6599 6062
+ 6189 1539
+ 6601 1543
+ 6600 6602
+ 1539 6189
+ 6604 6066
+ 6186 1547
+ 6606 1550
+ 6605 6607
= 6603 6608
+ 6062 6604
+ 6610 6062
+ 1543 6606
+ 6612 1543
+ 6611 6613
+ 6066 6599
+ 6615 6066
+ 1550 6601
+ 6617 1550
+ 6616 6618
= 6614 6619
imp 6620 106
imp 6609 6621
imp 6622 106
all 6623
all 6624
all 6094
all 6626
all 6627
+ 289 1549
+ 6061 6629
+ 278 1542
+ 1540 6631
+ 6630 6632
+ 1542 278
+ 6065 6634
+ 1549 289
+ 1548 6636
+ 6635 6637
= 6633 6638
+ 1539 453
+ 6062 6640
+ 6641 6629
+ 1546 450
+ 1543 6643
+ 6644 6631
+ 6642 6645
+ 450 1546
+ 6066 6647
+ 6648 6634
+ 453 1539
+ 1550 6650
+ 6651 6636
+ 6649 6652
= 6646 6653
imp 6654 106
imp 6639 6655
imp 6656 106
all 6657
all 6658
all 6659
all 6660
+ 6061 1611
+ 1540 280
+ 6662 6663
+ 6065 1615
+ 1548 290
+ 6665 6666
= 6664 6667
+ 6062 1620
+ 6669 1611
+ 1543 451
+ 6671 280
+ 6670 6672
+ 6066 1625
+ 6674 1615
+ 1550 455
+ 6676 290
+ 6675 6677
= 6673 6678
imp 6679 106
imp 6668 6680
imp 6681 106
all 6682
all 6683
all 6684
all 6685
all 6686
+ 1547 422
+ 6688 1611
+ 1538 435
+ 6690 280
+ 6689 6691
+ 435 1538
+ 6693 1615
+ 422 1547
+ 6695 290
+ 6694 6696
= 6692 6697
+ 42 309
+ 6699 1620
+ 6700 1611
+ 1541 319
+ 6702 451
+ 6703 280
+ 6701 6704
+ 319 1541
+ 6706 1625
+ 6707 1615
+ 309 42
+ 6709 455
+ 6710 290
+ 6708 6711
= 6705 6712
imp 6713 106
imp 6698 6714
imp 6715 106
all 6716
all 6717
all 6718
all 6719
all 6720
all 6721
spec 1639 0 1796
spec 6722 1246 6723
spec 6687 1246 6724
spec 6661 0 6725
spec 6628 78 6726
spec 6625 17 6727
spec 6598 5 6728
spec 6576 1 6729
mp 6094 6551 6730
+ 98 95
+ 95 98
= 6732 6733
+ 75 77
+ 77 75
= 6735 6736
imp 6737 106
imp 6734 6738
imp 6739 106
+ 6116 75
= 6741 6126
imp 6742 106
imp 6124 6743
imp 6744 106
+ 98 103
= 391 6746
+ 75 95
= 5847 6748
imp 6749 106
imp 6747 6750
imp 6751 106
imp 6752 6130
imp 6745 6753
+ 6159 95
+ 6154 98
= 6755 6756
imp 6757 106
imp 6167 6758
imp 6759 106
+ 101 103
+ 103 101
= 6761 6762
imp 5856 106
imp 6763 6764
imp 6765 106
imp 6766 6173
imp 6760 6767
all 6768
+ 6196 101
= 6770 6214
+ 6207 98
+ 6202 103
= 6772 6773
imp 6774 106
imp 6771 6775
imp 6776 106
+ 101 97
= 1683 6778
+ 98 5
= 1690 6780
imp 6781 106
imp 6779 6782
imp 6783 106
imp 6784 6221
imp 6777 6785
all 6786
all 6787
+ 6245 97
+ 6240 94
= 6789 6790
+ 6256 103
+ 6251 101
= 6792 6793
imp 6794 106
imp 6791 6795
imp 6796 106
imp 124 6270
imp 6797 6798
all 6799
all 6800
all 6801
+ 6295 94
+ 6290 144
= 6803 6804
+ 6304 77
+ 6190 6294
+ 6807 6190
+ 6808 97
= 6806 6809
imp 6810 106
imp 6805 6811
imp 6812 106
+ 144 17
= 6814 1686
= 5763 84
imp 6816 106
imp 6815 6817
imp 6818 106
+ 6808 5
= 6313 6820
imp 6821 106
imp 6312 6822
imp 6823 106
imp 6819 6824
imp 6813 6825
all 6826
all 6827
all 6828
all 6829
+ 6343 144
+ 6338 146
= 6831 6832
+ 6244 6337
+ 6834 6244
+ 6835 77
+ 6239 6342
+ 6837 6239
+ 6838 75
= 6836 6839
imp 6840 106
imp 6833 6841
imp 6842 106
+ 146 17
+ 144 78
= 6844 6845
imp 6846 113
imp 6847 106
+ 6835 1
+ 6838 5
= 6849 6850
imp 6851 106
imp 6358 6852
imp 6853 106
imp 6848 6854
imp 6843 6855
all 6856
all 6857
all 6858
all 6859
all 6860
+ 6385 95
+ 6381 6333
+ 6863 6289
+ 6864 141
= 6862 6865
+ 6294 6863
+ 6867 6294
+ 6868 77
+ 6289 6384
+ 6870 6289
+ 6871 75
= 6869 6872
imp 6873 106
imp 6866 6874
imp 6875 106
+ 141 17
= 6877 111
imp 6878 113
imp 6879 106
+ 6864 78
= 6398 6881
+ 6868 1
+ 6871 5
= 6883 6884
imp 6885 106
imp 6882 6886
imp 6887 106
imp 6880 6888
imp 6876 6889
all 6890
all 6891
all 6892
all 6893
all 6894
all 6895
+ 6419 6381
+ 6897 6342
+ 6898 95
+ 6423 6377
+ 6900 6337
+ 6901 98
= 6899 6902
+ 6342 6900
+ 6904 6342
+ 6905 77
+ 6337 6897
+ 6907 6337
+ 6908 75
= 6906 6909
imp 6910 106
imp 6903 6911
imp 6912 106
+ 6898 17
+ 6901 78
= 6914 6915
+ 6905 1
+ 6908 5
= 6917 6918
imp 6919 106
imp 6916 6920
imp 6921 106
imp 115 6922
imp 6913 6923
all 6924
all 6925
all 6926
all 6927
all 6928
all 6929
all 6930
+ 6456 6423
+ 6932 6384
+ 6933 95
+ 6460 6419
+ 6935 6863
+ 6936 98
= 6934 6937
+ 6384 6935
+ 6939 6384
+ 6940 77
= 6941 104
imp 6942 106
imp 6938 6943
imp 6944 106
+ 6933 17
+ 6936 78
= 6946 6947
+ 6940 1
= 6949 120
imp 6950 106
imp 6948 6951
imp 6952 106
imp 115 6953
imp 6945 6954
all 6955
all 6956
all 6957
all 6958
all 6959
all 6960
all 6961
all 6962
+ 6490 6460
+ 6964 6897
+ 6965 95
+ 6494 6456
+ 6967 6900
+ 6968 98
= 6966 6969
imp 6970 107
imp 6971 106
+ 6965 17
+ 6968 78
= 6973 6974
imp 6975 122
imp 6976 106
imp 115 6977
imp 6972 6978
all 6979
all 6980
all 6981
all 6982
all 6983
all 6984
all 6985
all 6986
all 6987
+ 6517 6494
+ 6989 6932
+ 6990 95
= 6991 99
imp 6992 107
imp 6993 106
+ 6990 17
= 6995 117
imp 6996 122
imp 6997 106
imp 115 6998
imp 6994 6999
all 7000
all 7001
all 7002
all 7003
all 7004
all 7005
all 7006
all 7007
all 7008
all 7009
spec 137 1551 1796
spec 7010 1544 7011
spec 6988 1558 7012
spec 6963 1555 7013
spec 6931 98 7014
spec 6896 95 7015
spec 6861 75 7016
spec 6830 77 7017
spec 6802 98 7018
spec 6788 95 7019
spec 6769 75 7020
spec 6754 77 7021
= 6123 6122
+ 6111 1
= 7024 6741
imp 7025 106
imp 7023 7026
imp 7027 106
= 6741 7024
imp 7029 106
imp 6124 7030
imp 7031 106
imp 7028 7032
= 6166 6165
+ 6154 1
+ 6159 5
= 7035 7036
imp 7037 106
imp 7034 7038
imp 7039 106
= 7036 7035
imp 7041 106
imp 6167 7042
imp 7043 106
imp 7040 7044
all 7045
+ 6191 17
= 7047 6770
+ 6202 1
+ 6207 5
= 7049 7050
imp 7051 106
imp 7048 7052
imp 7053 106
= 6770 7047
= 7050 7049
imp 7056 106
imp 7055 7057
imp 7058 106
imp 7054 7059
all 7060
all 7061
+ 6240 17
+ 6245 78
= 7063 7064
+ 6251 1
+ 6256 5
= 7066 7067
imp 7068 106
imp 7065 7069
imp 7070 106
= 7064 7063
= 7067 7066
imp 7073 106
imp 7072 7074
imp 7075 106
imp 7071 7076
all 7077
all 7078
all 7079
+ 6290 17
+ 6295 78
= 7081 7082
+ 6808 1
= 7084 84
imp 7085 106
imp 7083 7086
imp 7087 106
= 7082 7081
= 84 7084
imp 7090 106
imp 7089 7091
imp 7092 106
imp 7088 7093
all 7094
all 7095
all 7096
all 7097
+ 6338 17
+ 6343 78
= 7099 7100
imp 7101 113
imp 7102 106
= 7100 7099
imp 7104 1643
imp 7105 106
imp 7103 7106
all 7107
all 7108
all 7109
all 7110
all 7111
+ 6864 17
= 7113 111
imp 7114 113
imp 7115 106
= 111 7113
imp 7117 1643
imp 7118 106
imp 7116 7119
all 7120
all 7121
all 7122
all 7123
all 7124
all 7125
spec 1653 1544 1796
spec 7126 1551 7127
spec 7112 1555 7128
spec 7098 1558 7129
spec 7080 95 7130
spec 7062 98 7131
spec 7046 77 7132
spec 7033 75 7133
mp 1663 7134 1796
mp 6085 7022 7135
+ 1 103
= 1690 7137
spec 15 98 1796
spec 7138 95 7139
mp 6734 1796 7140
+ 1 95
= 5847 7142
spec 15 75 1796
spec 7143 77 7144
mp 6737 7141 7145
intro 7146
mp 6740 7136 7147
mp 6085 6731 7148
mp 6079 6080 7149
intro 7150
mp 6059 6060 7151
intro 7152
mp 6038 6039 7153
intro 7154
mp 6012 6013 7155
intro 7156
mp 1597 1796 7157
mp 106 1796 7158
intro 7159
gen 7160
mp 1665 1796 7161
intro 7162
dne 7163
mp 106 1796 7164
intro 7165
gen 7166
mp 1668 1796 7167
intro 7168
dne 7169
mp 106 1796 7170
intro 7171
gen 7172
mp 1671 1796 7173
intro 7174
dne 7175
mp 106 1796 7176
intro 7177
gen 7178
mp 1674 1796 7179
intro 7180
dne 7181
intro 7182
intro 7183
gen 7184
gen 7185
gen 7186
gen 7187
mp 1681 5984 7188
intro 7189
= 255 1690
imp 5740 7191
= 120 119
imp 121 7193
all 7194
= 18 5763
imp 5764 7196
all 7197
all 7198
spec 337 98 1796
spec 7199 95 7200
spec 7195 78 7201
spec 7192 17 7202
mp 112 7203 1796
mp 1641 1796 7204
= 76 5847
imp 5848 7206
= 5855 5854
imp 5856 7208
all 7209
= 18 1690
imp 5864 7211
all 7212
all 7213
spec 337 75 1796
spec 7214 77 7215
spec 7210 5 7216
spec 7207 1 7217
mp 85 7218 1796
mp 1642 7205 7219
intro 7220
intro 7221
mp 85 7222 5935
intro 7223
mp 112 7224 5943
intro 7225
mp 115 7226 1796
intro 7227
gen 7228
gen 7229
gen 7230
gen 7231
gen 7232
gen 7233
gen 7234
gen 7235
mp 1654 7190 7236
intro 7237
+ 680 420
+ 288 435
+ 7239 7240
+ 505 434
+ 454 309
+ 7242 7243
+ 7241 7244
= 7245 1
* 1 77
* 1 75
* 5 77
* 5 75
* 17 95
* 17 98
* 78 95
* 78 98
+ 7253 7254
+ 7252 7255
+ 7251 7256
+ 7250 7257
+ 7249 7258
+ 7248 7259
+ 7247 7260
+ 434 505
+ 309 454
+ 7262 7263
+ 420 680
+ 435 288
+ 7265 7266
+ 7264 7267
= 1 7268
= 7268 1
+ 7251 7254
+ 7249 7271
+ 7248 7272
+ 7252 7253
+ 7250 7274
+ 7247 7275
+ 7273 7276
* 5 95
* 17 75
+ 7254 1310
+ 7279 7280
+ 7278 7281
* 77 98
+ 825 7283
+ 7251 7284
+ 7250 7285
+ 7282 7286
= 7287 1
+ 7247 7259
+ 7248 7289
+ 7250 1
+ 7278 7291
+ 7278 1
+ 7250 7293
= 7292 7294
+ 7252 8
+ 7252 1
+ 5 7297
= 7296 7298
all 7299
spec 34 7248 1796
spec 7300 7247 7301
spec 7295 7259 7302
+ 7272 7276
+ 7248 7304
+ 7281 7286
+ 7278 7306
= 7307 7293
= 7306 1
+ 7247 7258
+ 7249 7310
+ 7279 7291
+ 7279 1
+ 7250 7313
= 7312 7314
+ 7253 8
+ 7253 1
+ 5 7317
= 7316 7318
all 7319
spec 34 7249 1796
spec 7320 7247 7321
spec 7315 7258 7322
+ 7271 7276
+ 7249 7324
+ 7280 7286
+ 7279 7326
= 7327 7313
= 7326 1
+ 7250 7256
+ 7247 7330
+ 7251 7331
+ 7283 1310
+ 825 7333
+ 7251 7334
+ 7250 7335
+ 7254 7336
= 7337 1
+ 7251 7330
+ 7247 7339
+ 7254 7335
+ 7250 7341
= 7342 7291
+ 7251 1
+ 7254 7344
+ 7254 1
+ 7251 7346
= 7345 7347
+ 1310 8
+ 1310 1
+ 5 7350
= 7349 7351
all 7352
spec 34 7251 1796
spec 7353 7250 7354
spec 7348 7256 7355
refl 7340
law 7357
subst 7343 7339 7258 7356 7358
+ 7254 7291
+ 7250 7346
= 7360 7361
spec 7353 7247 7354
spec 7362 7330 7363
subst 7338 7340 7310 7359 7364
+ 7254 7276
+ 7251 7366
+ 1310 7286
+ 7254 7368
= 7369 7346
= 7368 1
+ 7254 7275
+ 7247 7372
+ 1310 7285
+ 7250 7374
= 7375 7291
= 7374 1
+ 7254 7274
+ 7250 7378
+ 1310 7284
+ 7251 7380
= 7381 7344
= 7380 1
+ 7254 7253
+ 7252 7384
+ 1310 7283
+ 825 7386
+ 825 1
= 7387 7388
+ 1 1310
= 7350 7390
spec 15 7254 1796
spec 7391 7253 7392
refl 7385
law 7394
subst 7389 7384 7255 7393 7395
+ 1310 7388
+ 825 7350
= 7397 7398
+ 1309 8
+ 1309 1
+ 5 7401
= 7400 7402
all 7403
spec 34 7254 1796
spec 7404 7252 7405
spec 7399 7253 7406
subst 7383 7385 7256 7396 7407
refl 7379
law 7409
subst 7382 7378 7256 7408 7410
+ 1310 7344
+ 7251 7350
= 7412 7413
spec 7404 7250 7405
spec 7414 7274 7415
subst 7377 7379 7330 7411 7416
refl 7373
law 7418
subst 7376 7372 7330 7417 7419
+ 1310 7291
+ 7250 7350
= 7421 7422
spec 7404 7247 7405
spec 7423 7275 7424
subst 7371 7373 7331 7420 7425
refl 7367
law 7427
subst 7370 7366 7331 7426 7428
+ 7280 1
+ 7254 7350
= 7430 7431
+ 1310 5
+ 7433 1
= 7434 7349
all 7435
spec 23 7251 1796
spec 7436 7254 7437
spec 7432 7276 7438
subst 7329 7367 7332 7429 7439
subst 7329 7332 7310 7365 7440
refl 7325
law 7442
subst 7328 7324 7310 7441 7443
+ 7281 1
+ 7279 7430
= 7445 7446
+ 7253 5
+ 7448 1
= 7449 7316
all 7450
spec 23 7249 1796
spec 7451 7271 7452
spec 7447 7276 7453
subst 7309 7325 7311 7444 7454
subst 7309 7311 7289 7323 7455
refl 7305
law 7457
subst 7308 7304 7289 7456 7458
+ 7282 1
+ 7278 7445
= 7460 7461
+ 7252 5
+ 7463 1
= 7464 7296
all 7465
spec 23 7248 1796
spec 7466 7272 7467
spec 7462 7276 7468
subst 7288 7305 7290 7459 7469
subst 7288 7290 7261 7303 7470
+ 7273 532
+ 7282 7267
= 7473 7460
= 7267 1
+ 7247 7250
+ 7274 7476
+ 7250 7251
+ 7284 7478
= 7479 1
+ 7250 7253
+ 7247 7481
+ 7252 7482
+ 7251 7283
+ 7250 7484
+ 825 7485
= 7486 1
+ 7252 7481
+ 7247 7488
+ 825 7484
+ 7250 7490
= 7491 7291
+ 825 7344
+ 7251 7388
= 7493 7494
+ 1300 8
+ 5 4724
= 7496 7497
all 7498
spec 34 7252 1796
spec 7499 7250 7500
spec 7495 7253 7501
refl 7489
law 7503
subst 7492 7488 7275 7502 7504
+ 825 7291
+ 7250 7388
= 7506 7507
spec 7499 7247 7500
spec 7508 7481 7509
subst 7487 7489 7276 7505 7510
+ 7253 7476
+ 7252 7512
+ 7283 7478
+ 825 7514
= 7515 7388
= 7514 1
+ 7253 7250
+ 7247 7518
+ 7283 7251
+ 7250 7520
= 7521 7291
+ 7283 1
+ 1 7283
= 7523 7524
spec 15 7253 1796
spec 7525 7250 7526
refl 7519
law 7528
subst 7522 7518 7481 7527 7529
+ 7283 7291
+ 7250 7523
= 7531 7532
+ 1301 8
+ 1301 1
+ 5 7535
= 7534 7536
all 7537
spec 34 7253 1796
spec 7538 7247 7539
spec 7533 7250 7540
subst 7517 7519 7482 7530 7541
refl 7513
law 7543
subst 7516 7512 7482 7542 7544
+ 7284 1
+ 825 7523
= 7546 7547
+ 1300 5
+ 7549 1
= 7550 7496
all 7551
spec 23 7252 1796
spec 7552 7253 7553
spec 7548 7476 7554
subst 7480 7513 7483 7545 7555
subst 7480 7483 7276 7511 7556
+ 7274 290
+ 7284 7266
= 7559 7546
= 7266 1
+ 7250 7247
+ 1 7251
= 7344 7563
spec 15 7250 1796
spec 7564 7247 7565
+ 7250 289
+ 7251 288
= 7568 7344
= 279 7248
spec 53 77 1796
spec 7570 1 7571
refl 7567
law 7573
subst 7569 289 7247 7572 7574
+ 1 288
= 7266 7576
* 1 95
= 319 7578
spec 53 75 1796
spec 7579 5 7580
refl 290
law 7582
subst 7577 288 7250 7581 7583
subst 7561 7567 7562 7575 7584
subst 7561 7562 7476 7566 7585
refl 7558
law 7587
subst 7560 290 7476 7586 7588
+ 1 7266
= 7267 7590
= 7265 1
+ 7253 7252
spec 7525 7252 7526
+ 7253 423
+ 7283 680
= 7596 7523
= 649 810
spec 53 98 1796
spec 7598 17 7599
refl 7595
law 7601
subst 7597 423 7252 7600 7602
+ 1 680
= 7265 7604
* 1 98
= 310 7606
spec 53 95 1796
spec 7607 78 7608
refl 424
law 7610
subst 7605 422 7253 7609 7611
subst 7592 7595 7593 7603 7612
subst 7592 7593 7274 7594 7613
refl 532
law 7615
subst 7591 424 7274 7614 7616
subst 7475 7558 7477 7589 7617
subst 7475 7477 7276 7557 7618
refl 7472
law 7620
subst 7474 532 7276 7619 7621
+ 1 7267
= 7268 7623
= 7264 1
+ 7248 7249
+ 7271 7626
+ 7278 7279
+ 7280 7628
= 7629 1
+ 7249 7254
+ 7248 7631
+ 7251 7632
+ 7279 1310
+ 7278 7634
+ 7254 7635
= 7636 1
+ 7251 7631
+ 7248 7638
+ 7254 7634
+ 7278 7640
= 7641 7293
+ 7254 7313
+ 7279 7346
= 7643 7644
spec 7353 7249 7354
spec 7645 7254 7646
refl 7639
law 7648
subst 7642 7638 7272 7647 7649
+ 7254 7293
+ 7278 7346
= 7651 7652
spec 7353 7248 7354
spec 7653 7631 7654
subst 7637 7639 7273 7650 7655
+ 7254 7626
+ 7251 7657
+ 1310 7628
+ 7254 7659
= 7660 7346
= 7659 1
+ 7254 7249
+ 7248 7663
+ 1310 7279
+ 7278 7665
= 7666 7293
spec 7391 7249 7392
refl 7664
law 7669
subst 7667 7663 7631 7668 7670
+ 1310 7293
+ 7278 7350
= 7672 7673
spec 7404 7248 7405
spec 7674 7249 7675
subst 7662 7664 7632 7671 7676
refl 7658
law 7678
subst 7661 7657 7632 7677 7679
spec 7432 7626 7438
subst 7630 7658 7633 7680 7681
subst 7630 7633 7273 7656 7682
+ 7271 1615
+ 7280 7263
= 7685 7430
= 7263 1
+ 7248 278
+ 7278 454
= 7689 7293
spec 7570 5 7571
refl 7688
law 7692
subst 7690 278 7249 7691 7693
+ 1 454
= 7263 7695
spec 7579 1 7580
refl 1615
law 7698
subst 7696 279 7248 7697 7699
subst 7687 7688 7626 7694 7700
refl 7684
law 7702
subst 7686 1615 7626 7701 7703
+ 1 7263
= 7264 7705
= 7262 1
+ 7251 434
+ 7254 505
= 7709 7346
spec 7598 78 7599
refl 7708
law 7712
subst 7710 434 7254 7711 7713
+ 1 505
= 7262 7715
spec 7607 17 7608
refl 1614
law 7718
subst 7716 435 7251 7717 7719
subst 7707 7708 7271 7714 7720
refl 1616
law 7722
subst 7706 1614 7271 7721 7723
subst 7625 7684 7627 7704 7724
subst 7625 7627 7273 7683 7725
refl 1617
law 7727
subst 7624 1616 7273 7726 7728
subst 7270 7472 7277 7622 7729
subst 7270 7277 7261 7471 7730
subst 7269 1617 7261 7731 7728
+ 7276 7273
+ 7286 7282
= 7734 1
+ 7275 7273
+ 7247 7736
+ 7285 7282
+ 7250 7738
= 7739 7291
= 7738 1
+ 7249 7257
+ 7248 7742
+ 7250 7743
+ 7254 7334
+ 7279 7745
+ 7278 7746
+ 7251 7747
= 7748 1
+ 7250 7742
+ 7248 7750
+ 7251 7746
+ 7278 7752
= 7753 7293
+ 7251 7313
+ 7279 7344
= 7755 7756
+ 7254 8
+ 5 7346
= 7758 7759
all 7760
spec 34 7250 1796
spec 7761 7249 7762
spec 7757 7257 7763
refl 7751
law 7765
subst 7754 7750 7259 7764 7766
+ 7251 7293
+ 7278 7344
= 7768 7769
spec 7761 7248 7762
spec 7770 7742 7771
subst 7749 7751 7260 7767 7772
+ 7274 7273
+ 7250 7774
+ 7284 7282
+ 7251 7776
= 7777 7344
= 7776 1
+ 7251 7255
+ 7249 7780
+ 7248 7781
+ 7252 7782
+ 7254 7333
+ 7279 7784
+ 7278 7785
+ 825 7786
= 7787 1
+ 7252 7781
+ 7248 7789
+ 825 7785
+ 7278 7791
= 7792 7293
= 7791 1
+ 7252 7780
+ 7249 7795
+ 825 7784
+ 7279 7797
= 7798 7313
+ 825 7346
+ 7254 7388
= 7800 7801
spec 7499 7251 7500
spec 7802 7255 7803
refl 7796
law 7805
subst 7799 7795 7257 7804 7806
+ 825 7313
+ 7279 7388
= 7808 7809
spec 7499 7249 7500
spec 7810 7780 7811
subst 7794 7796 7742 7807 7812
refl 7790
law 7814
subst 7793 7789 7742 7813 7815
+ 825 7293
+ 7278 7388
= 7817 7818
spec 7499 7248 7500
spec 7819 7781 7820
subst 7788 7790 7743 7816 7821
+ 7253 7273
+ 7252 7823
+ 7283 7282
+ 825 7825
= 7826 7388
= 7825 1
+ 7253 7272
+ 7248 7829
+ 7283 7281
+ 7278 7831
= 7832 7293
= 7831 1
+ 7253 7271
+ 7249 7835
+ 7283 7280
+ 7279 7837
= 7838 7313
+ 7283 7346
+ 7254 7523
= 7840 7841
spec 7538 7251 7539
spec 7842 7254 7843
refl 7836
law 7845
subst 7839 7835 7780 7844 7846
+ 7283 7313
+ 7279 7523
= 7848 7849
spec 7538 7249 7539
spec 7850 7271 7851
subst 7834 7836 7781 7847 7852
refl 7830
law 7854
subst 7833 7829 7781 7853 7855
+ 7283 7293
+ 7278 7523
= 7857 7858
spec 7538 7248 7539
spec 7859 7272 7860
subst 7828 7830 7782 7856 7861
refl 7824
law 7863
subst 7827 7823 7782 7862 7864
spec 7548 7273 7554
subst 7779 7824 7783 7865 7866
subst 7779 7783 7743 7822 7867
refl 7775
law 7869
subst 7778 7774 7743 7868 7870
+ 7285 1
+ 7251 7546
= 7872 7873
+ 7254 5
+ 7875 1
= 7876 7758
all 7877
spec 23 7250 1796
spec 7878 7274 7879
spec 7874 7273 7880
subst 7741 7775 7744 7871 7881
subst 7741 7744 7260 7773 7882
refl 7737
law 7884
subst 7740 7736 7260 7883 7885
+ 7286 1
+ 7250 7872
= 7887 7888
+ 7251 5
+ 7890 1
+ 7251 8
= 7891 7892
all 7893
spec 23 7247 1796
spec 7894 7275 7895
spec 7889 7273 7896
subst 7735 7737 7261 7886 7897
+ 7276 530
+ 7286 7244
= 7900 7887
= 7244 1
+ 7271 280
+ 7280 7243
= 7904 7430
= 7243 1
+ 7249 7248
+ 1 7279
= 7313 7908
spec 15 7249 1796
spec 7909 7248 7910
+ 7249 279
+ 7279 309
= 7913 7313
refl 7912
law 7915
subst 7914 279 7248 7697 7916
+ 1 309
= 7243 7918
refl 280
law 7920
subst 7919 278 7249 7691 7921
subst 7906 7912 7907 7917 7922
subst 7906 7907 7626 7911 7923
refl 7903
law 7925
subst 7905 280 7626 7924 7926
+ 1 7243
= 7244 7928
= 7242 1
+ 7254 7251
spec 7391 7251 7392
+ 7254 435
+ 1310 434
= 7934 7350
refl 7933
law 7936
subst 7935 435 7251 7717 7937
+ 1 434
= 7242 7939
refl 436
law 7941
subst 7940 434 7254 7711 7942
subst 7930 7933 7931 7938 7943
subst 7930 7931 7271 7932 7944
refl 530
law 7946
subst 7929 436 7271 7945 7947
subst 7902 7903 7627 7927 7948
subst 7902 7627 7273 7683 7949
refl 7899
law 7951
subst 7901 530 7273 7950 7952
+ 1 7244
= 7245 7954
= 7241 1
+ 7274 1611
+ 7284 7240
= 7958 7546
= 7240 1
+ 7247 288
+ 7250 435
= 7962 7291
refl 7961
law 7964
subst 7963 288 7250 7581 7965
+ 1 435
= 7240 7967
refl 1611
law 7969
subst 7968 289 7247 7572 7970
subst 7960 7961 7476 7966 7971
refl 7957
law 7973
subst 7959 1611 7476 7972 7974
+ 1 7240
= 7241 7976
= 7239 1
+ 7252 422
+ 825 420
= 7980 7388
refl 7979
law 7982
subst 7981 422 7253 7609 7983
+ 1 420
= 7239 7985
refl 1610
law 7987
subst 7986 423 7252 7600 7988
subst 7978 7979 7274 7984 7989
refl 1612
law 7991
subst 7977 1610 7274 7990 7992
subst 7956 7957 7477 7975 7993
subst 7956 7477 7276 7557 7994
refl 1613
law 7996
subst 7955 1612 7276 7995 7997
subst 7246 7899 7733 7953 7998
subst 7246 7733 7261 7898 7999
subst 7246 7261 1617 7732 8000
mp 1618 1796 8001
+ 663 423
* 75 77
+ 422 8004
+ 8003 8005
+ 8006 7240
+ 698 318
+ 432 449
+ 8008 8009
+ 8010 7243
+ 8007 8011
= 8012 1
* 5 98
* 17 77
* 78 77
* 78 75
+ 8016 8017
+ 7279 8018
+ 8015 8019
+ 8014 8020
+ 7278 8021
+ 7250 8022
+ 7249 8023
+ 7606 8024
+ 7578 8025
+ 7248 8026
+ 7247 8027
+ 318 698
+ 449 432
+ 8029 8030
+ 8031 7263
+ 423 663
+ 8004 422
+ 8033 8034
+ 8035 7266
+ 8032 8036
= 1 8037
= 8037 1
+ 8015 8017
+ 8014 8040
+ 7249 8041
+ 7578 8042
+ 7248 8043
+ 7279 8016
+ 7278 8045
+ 7250 8046
+ 7606 8047
+ 7247 8048
+ 8044 8049
* 77 95
+ 8017 8051
+ 816 8052
+ 7279 8053
+ 8014 8054
+ 7278 8055
* 77 75
+ 7253 8057
+ 7252 8058
+ 7251 8059
+ 802 8060
+ 7250 8061
+ 8056 8062
= 8063 1
+ 7247 8026
+ 7248 8065
spec 7295 8026 7302
+ 8043 8049
+ 7248 8068
+ 8055 8062
+ 7278 8070
= 8071 7293
= 8070 1
+ 7247 8025
+ 7578 8074
+ 8014 7291
+ 8014 1
+ 7250 8077
= 8076 8078
+ 816 8
+ 816 1
+ 5 8081
= 8080 8082
all 8083
spec 34 7578 1796
spec 8084 7247 8085
spec 8079 8025 8086
+ 8042 8049
+ 7578 8088
+ 8054 8062
+ 8014 8090
= 8091 8077
= 8090 1
+ 7606 8023
+ 7247 8094
+ 7249 8095
+ 8057 8051
+ 7253 8097
+ 8017 8098
+ 816 8099
+ 7252 8100
+ 7251 8101
+ 802 8102
+ 7250 8103
+ 7279 8104
= 8105 1
+ 7249 8094
+ 7247 8107
+ 7279 8103
+ 7250 8109
= 8110 7291
+ 802 1
+ 7279 8112
+ 802 7313
= 8113 8114
spec 7320 7606 7321
spec 8115 8023 8116
refl 8108
law 8118
subst 8111 8107 8025 8117 8119
spec 7315 8094 7322
subst 8106 8108 8074 8120 8121
+ 8041 8049
+ 7249 8123
+ 8053 8062
+ 7279 8125
= 8126 7313
= 8125 1
+ 7278 8020
+ 7250 8129
+ 7606 8130
+ 7247 8131
+ 8014 8132
+ 7252 8099
+ 7251 8134
+ 802 8135
+ 7250 8136
+ 816 8137
= 8138 1
+ 8014 8131
+ 7247 8140
+ 816 8136
+ 7250 8142
= 8143 7291
= 8142 1
+ 8014 8130
+ 7606 8146
+ 816 8135
+ 802 8148
= 8149 8112
= 8148 1
+ 8014 8129
+ 7250 8152
+ 816 8134
+ 7251 8154
= 8155 7344
+ 816 7297
+ 7252 8081
= 8157 8158
+ 815 8
+ 5 4647
= 8160 8161
all 8162
spec 34 8014 1796
spec 8163 7278 8164
spec 8159 8020 8165
refl 8153
law 8167
subst 8156 8152 8022 8166 8168
+ 816 7344
+ 7251 8081
= 8170 8171
spec 8163 7250 8164
spec 8172 8129 8173
subst 8151 8153 8023 8169 8174
refl 8147
law 8176
subst 8150 8146 8023 8175 8177
+ 816 8112
+ 802 8081
= 8179 8180
spec 8163 7606 8164
spec 8181 8130 8182
subst 8145 8147 8094 8178 8183
refl 8141
law 8185
subst 8144 8140 8094 8184 8186
+ 816 7291
+ 7250 8081
= 8188 8189
spec 8163 7247 8164
spec 8190 8131 8191
subst 8139 8141 8095 8187 8192
+ 8040 8049
+ 8014 8194
+ 8052 8062
+ 816 8196
= 8197 8081
= 8196 1
+ 7278 8019
+ 7250 8200
+ 7606 8201
+ 7247 8202
+ 8015 8203
+ 7252 8098
+ 7251 8205
+ 802 8206
+ 7250 8207
+ 8017 8208
= 8209 1
+ 8015 8202
+ 7247 8211
+ 8017 8207
+ 7250 8213
= 8214 7291
= 8213 1
+ 8015 8201
+ 7606 8217
+ 8017 8206
+ 802 8219
= 8220 8112
= 8219 1
+ 8015 8200
+ 7250 8223
+ 8017 8205
+ 7251 8225
= 8226 7344
+ 8017 7297
+ 8017 1
+ 7252 8229
= 8228 8230
+ 8051 8
+ 8051 1
+ 5 8233
= 8232 8234
all 8235
spec 34 8015 1796
spec 8236 7278 8237
spec 8231 8019 8238
refl 8224
law 8240
subst 8227 8223 8129 8239 8241
+ 8017 7344
+ 7251 8229
= 8243 8244
spec 8236 7250 8237
spec 8245 8200 8246
subst 8222 8224 8130 8242 8247
refl 8218
law 8249
subst 8221 8217 8130 8248 8250
+ 8017 8112
+ 802 8229
= 8252 8253
spec 8236 7606 8237
spec 8254 8201 8255
subst 8216 8218 8131 8251 8256
refl 8212
law 8258
subst 8215 8211 8131 8257 8259
+ 8017 7291
+ 7250 8229
= 8261 8262
spec 8236 7247 8237
spec 8263 8202 8264
subst 8210 8212 8132 8260 8265
+ 8017 8049
+ 8015 8267
+ 8051 8062
+ 8017 8269
= 8270 8229
= 8269 1
+ 8017 8048
+ 7247 8273
+ 8051 8061
+ 7250 8275
= 8276 7291
= 8275 1
+ 8017 8047
+ 7606 8279
+ 8051 8060
+ 802 8281
= 8282 8112
= 8281 1
+ 8017 8046
+ 7250 8285
+ 8051 8059
+ 7251 8287
= 8288 7344
= 8287 1
+ 8017 8045
+ 7278 8291
+ 8051 8058
+ 7252 8293
= 8294 7297
= 8293 1
+ 8017 8016
+ 7279 8297
+ 8051 8057
+ 7253 8299
= 8300 7317
+ 1 8051
= 8233 8302
spec 15 8017 1796
spec 8303 8016 8304
refl 8298
law 8306
subst 8301 8297 8018 8305 8307
+ 8051 7317
+ 7253 8233
= 8309 8310
* 75 98
+ 8312 8
+ 8312 1
+ 5 8314
= 8313 8315
all 8316
spec 34 8017 1796
spec 8317 7279 8318
spec 8311 8016 8319
subst 8296 8298 8019 8308 8320
refl 8292
law 8322
subst 8295 8291 8019 8321 8323
+ 8051 7297
+ 7252 8233
= 8325 8326
spec 8317 7278 8318
spec 8327 8045 8328
subst 8290 8292 8200 8324 8329
refl 8286
law 8331
subst 8289 8285 8200 8330 8332
+ 8051 7344
+ 7251 8233
= 8334 8335
spec 8317 7250 8318
spec 8336 8046 8337
subst 8284 8286 8201 8333 8338
refl 8280
law 8340
subst 8283 8279 8201 8339 8341
+ 8051 8112
+ 802 8233
= 8343 8344
spec 8317 7606 8318
spec 8345 8047 8346
subst 8278 8280 8202 8342 8347
refl 8274
law 8349
subst 8277 8273 8202 8348 8350
+ 8051 7291
+ 7250 8233
= 8352 8353
spec 8317 7247 8318
spec 8354 8048 8355
subst 8272 8274 8203 8351 8356
refl 8268
law 8358
subst 8271 8267 8203 8357 8359
+ 8052 1
+ 8017 8233
= 8361 8362
+ 8051 5
+ 8364 1
= 8365 8232
all 8366
spec 23 8015 1796
spec 8367 8017 8368
spec 8363 8049 8369
subst 8199 8268 8204 8360 8370
subst 8199 8204 8132 8266 8371
refl 8195
law 8373
subst 8198 8194 8132 8372 8374
+ 8053 1
+ 816 8361
= 8376 8377
+ 815 5
+ 8379 1
= 8380 8160
all 8381
spec 23 8014 1796
spec 8382 8040 8383
spec 8378 8049 8384
subst 8128 8195 8133 8375 8385
subst 8128 8133 8095 8193 8386
refl 8124
law 8388
subst 8127 8123 8095 8387 8389
+ 8054 1
+ 7279 8376
= 8391 8392
spec 7451 8041 7452
spec 8393 8049 8394
subst 8093 8124 8096 8390 8395
subst 8093 8096 8074 8122 8396
refl 8089
law 8398
subst 8092 8088 8074 8397 8399
+ 8055 1
+ 8014 8391
= 8401 8402
+ 816 5
+ 8404 1
= 8405 8080
all 8406
spec 23 7578 1796
spec 8407 8042 8408
spec 8403 8049 8409
subst 8073 8089 8075 8400 8410
subst 8073 8075 8065 8087 8411
refl 8069
law 8413
subst 8072 8068 8065 8412 8414
+ 8056 1
+ 7278 8401
= 8416 8417
spec 7466 8043 7467
spec 8418 8049 8419
subst 8064 8069 8066 8415 8420
subst 8064 8066 8028 8067 8421
+ 8044 539
+ 8056 8036
= 8424 8416
= 8036 1
+ 7606 8046
+ 8427 7476
+ 802 8059
+ 8429 7478
= 8430 1
+ 7247 8047
+ 7606 8432
+ 802 7291
+ 7250 8112
= 8434 8435
+ 824 8
+ 5 3900
= 8437 8438
all 8439
spec 34 7606 1796
spec 8440 7247 8441
spec 8436 8047 8442
+ 8046 7476
+ 7606 8444
+ 8059 7478
+ 802 8446
= 8447 8112
= 8446 1
+ 7250 8045
+ 7247 8450
+ 7278 8451
+ 7251 8058
+ 7250 8453
+ 7252 8454
= 8455 1
+ 7278 8450
+ 7247 8457
+ 7252 8453
+ 7250 8459
= 8460 7291
+ 7252 7344
+ 7251 7297
= 8462 8463
+ 825 8
+ 5 7388
= 8465 8466
all 8467
spec 34 7278 1796
spec 8468 7250 8469
spec 8464 8045 8470
refl 8458
law 8472
subst 8461 8457 8047 8471 8473
+ 7252 7291
+ 7250 7297
= 8475 8476
spec 8468 7247 8469
spec 8477 8450 8478
subst 8456 8458 8432 8474 8479
+ 8045 7476
+ 7278 8481
+ 8058 7478
+ 7252 8483
= 8484 7297
= 8483 1
+ 7250 8016
+ 7247 8487
+ 7279 8488
+ 7251 8057
+ 7250 8490
+ 7253 8491
= 8492 1
+ 7279 8487
+ 7247 8494
+ 7253 8490
+ 7250 8496
= 8497 7291
+ 7253 7344
+ 7251 7317
= 8499 8500
+ 7283 8
+ 5 7523
= 8502 8503
all 8504
spec 34 7279 1796
spec 8505 7250 8506
spec 8501 8016 8507
refl 8495
law 8509
subst 8498 8494 8450 8508 8510
+ 7253 7291
+ 7250 7317
= 8512 8513
spec 8505 7247 8506
spec 8514 8487 8515
subst 8493 8495 8451 8511 8516
+ 8016 7476
+ 7279 8518
+ 8057 7478
+ 7253 8520
= 8521 7317
= 8520 1
+ 8016 7250
+ 7247 8524
+ 8057 7251
+ 7250 8526
= 8527 7291
+ 8057 1
+ 1 8057
= 8529 8530
spec 15 8016 1796
spec 8531 7250 8532
refl 8525
law 8534
subst 8528 8524 8487 8533 8535
+ 8057 7291
+ 7250 8529
= 8537 8538
* 75 95
+ 8540 8
+ 8540 1
+ 5 8542
= 8541 8543
all 8544
spec 34 8016 1796
spec 8545 7247 8546
spec 8539 7250 8547
subst 8523 8525 8488 8536 8548
refl 8519
law 8550
subst 8522 8518 8488 8549 8551
+ 8058 1
+ 7253 8529
= 8553 8554
+ 7283 5
+ 8556 1
= 8557 8502
all 8558
spec 23 7279 1796
spec 8559 8016 8560
spec 8555 7476 8561
subst 8486 8519 8489 8552 8562
subst 8486 8489 8451 8517 8563
refl 8482
law 8565
subst 8485 8481 8451 8564 8566
+ 8059 1
+ 7252 8553
= 8568 8569
+ 825 5
+ 8571 1
= 8572 8465
all 8573
spec 23 7278 1796
spec 8574 8045 8575
spec 8570 7476 8576
subst 8449 8482 8452 8567 8577
subst 8449 8452 8432 8480 8578
refl 8445
law 8580
subst 8448 8444 8432 8579 8581
+ 8429 1
+ 802 8568
= 8583 8584
+ 824 5
+ 8586 1
= 8587 8437
all 8588
spec 23 7606 1796
spec 8589 8046 8590
spec 8585 7476 8591
subst 8431 8445 8433 8582 8592
subst 8431 8433 8049 8443 8593
+ 8427 290
+ 8429 7266
= 8596 8583
refl 8595
law 8598
subst 8597 290 7476 7586 8599
= 8036 7590
= 8035 1
+ 7606 7278
+ 8603 8045
+ 802 7252
+ 8605 1
+ 802 7297
= 8606 8607
spec 8589 7278 8590
spec 8608 8045 8609
+ 8603 455
+ 8605 8034
= 8612 8606
= 8034 1
+ 8016 7279
spec 8531 7279 8532
+ 8016 454
+ 8057 422
= 8618 8529
spec 7579 17 7580
refl 8617
law 8621
subst 8619 454 7279 8620 8622
+ 1 422
= 8034 8624
spec 7570 78 7571
refl 455
law 8627
subst 8625 453 8016 8626 8628
subst 8614 8617 8615 8623 8629
subst 8614 8615 8045 8616 8630
refl 8611
law 8632
subst 8613 455 8045 8631 8633
+ 1 8034
= 8035 8635
= 8033 1
+ 7278 7606
+ 1 7252
= 7297 8639
spec 15 7278 1796
spec 8640 7606 8641
+ 7278 310
+ 7252 663
= 8644 7297
spec 7598 1 7599
refl 8643
law 8647
subst 8645 310 7606 8646 8648
+ 1 663
= 8033 8650
spec 7607 5 7608
refl 311
law 8653
subst 8651 309 7278 8652 8654
subst 8637 8643 8638 8649 8655
subst 8637 8638 8603 8642 8656
refl 538
law 8658
subst 8636 311 8603 8657 8659
subst 8602 8611 8604 8634 8660
subst 8602 8604 8427 8610 8661
refl 539
law 8663
subst 8601 538 8427 8662 8664
subst 8426 8595 8428 8600 8665
subst 8426 8428 8049 8594 8666
refl 8423
law 8668
subst 8425 539 8049 8667 8669
+ 1 8036
= 8037 8671
= 8032 1
+ 7578 8041
+ 8674 7626
+ 8014 8053
+ 8676 7628
= 8677 1
+ 7248 8042
+ 7578 8679
+ 8014 7293
+ 7278 8077
= 8681 8682
spec 8084 7248 8085
spec 8683 8042 8684
+ 8041 7626
+ 7578 8686
+ 8053 7628
+ 8014 8688
= 8689 8077
= 8688 1
+ 7249 8040
+ 7248 8692
+ 8014 8693
+ 7279 8052
+ 7278 8695
+ 816 8696
= 8697 1
+ 8014 8692
+ 7248 8699
+ 816 8695
+ 7278 8701
= 8702 7293
+ 816 7313
+ 7279 8081
= 8704 8705
spec 8163 7249 8164
spec 8706 8040 8707
refl 8700
law 8709
subst 8703 8699 8042 8708 8710
+ 816 7293
+ 7278 8081
= 8712 8713
spec 8163 7248 8164
spec 8714 8692 8715
subst 8698 8700 8679 8711 8716
+ 8040 7626
+ 8014 8718
+ 8052 7628
+ 816 8720
= 8721 8081
= 8720 1
+ 7249 8017
+ 7248 8724
+ 8015 8725
+ 7279 8051
+ 7278 8727
+ 8017 8728
= 8729 1
+ 8015 8724
+ 7248 8731
+ 8017 8727
+ 7278 8733
= 8734 7293
+ 8017 7313
+ 7279 8229
= 8736 8737
spec 8236 7249 8237
spec 8738 8017 8739
refl 8732
law 8741
subst 8735 8731 8692 8740 8742
+ 8017 7293
+ 7278 8229
= 8744 8745
spec 8236 7248 8237
spec 8746 8724 8747
subst 8730 8732 8693 8743 8748
+ 8017 7626
+ 8015 8750
+ 8051 7628
+ 8017 8752
= 8753 8229
= 8752 1
+ 8017 7249
+ 7248 8756
+ 8051 7279
+ 7278 8758
= 8759 7293
spec 8303 7249 8304
refl 8757
law 8762
subst 8760 8756 8724 8761 8763
+ 8051 7293
+ 7278 8233
= 8765 8766
spec 8317 7248 8318
spec 8767 7249 8768
subst 8755 8757 8725 8764 8769
refl 8751
law 8771
subst 8754 8750 8725 8770 8772
spec 8363 7626 8369
subst 8723 8751 8726 8773 8774
subst 8723 8726 8693 8749 8775
refl 8719
law 8777
subst 8722 8718 8693 8776 8778
spec 8378 7626 8384
subst 8691 8719 8694 8779 8780
subst 8691 8694 8679 8717 8781
refl 8687
law 8783
subst 8690 8686 8679 8782 8784
+ 8676 1
+ 8014 8376
= 8786 8787
spec 8407 8041 8408
spec 8788 7626 8789
subst 8678 8687 8680 8785 8790
subst 8678 8680 8044 8685 8791
+ 8674 1615
+ 8676 7263
= 8794 8786
refl 8793
law 8796
subst 8795 1615 7626 7701 8797
= 8032 7705
= 8031 1
+ 7578 8014
+ 8801 8040
+ 8014 816
+ 8803 1
+ 8014 8081
= 8804 8805
spec 8407 8014 8408
spec 8806 8040 8807
+ 8801 1625
+ 8803 8030
= 8810 8804
= 8030 1
+ 8015 449
+ 8017 432
= 8814 8229
spec 7579 78 7580
refl 8813
law 8817
subst 8815 449 8017 8816 8818
+ 1 432
= 8030 8820
spec 7570 17 7571
refl 1625
law 8823
subst 8821 450 8015 8822 8824
subst 8812 8813 8040 8819 8825
refl 8809
law 8827
subst 8811 1625 8040 8826 8828
+ 1 8030
= 8031 8830
= 8029 1
+ 7578 318
+ 8014 698
= 8834 8077
spec 7598 5 7599
refl 8833
law 8837
subst 8835 318 8014 8836 8838
+ 1 698
= 8029 8840
spec 7607 1 7608
refl 1624
law 8843
subst 8841 319 7578 8842 8844
subst 8832 8833 8801 8839 8845
refl 1626
law 8847
subst 8831 1624 8801 8846 8848
subst 8800 8809 8802 8829 8849
subst 8800 8802 8674 8808 8850
refl 1627
law 8852
subst 8799 1626 8674 8851 8853
subst 8673 8793 8675 8798 8854
subst 8673 8675 8044 8792 8855
refl 1628
law 8857
subst 8672 1627 8044 8856 8858
subst 8039 8423 8050 8670 8859
subst 8039 8050 8028 8422 8860
subst 8038 1628 8028 8861 8858
+ 8049 8044
+ 8062 8056
= 8864 1
+ 8048 8044
+ 7247 8866
+ 8061 8056
+ 7250 8868
= 8869 7291
= 8868 1
+ 7578 8024
+ 7248 8872
+ 7606 8873
+ 7279 8102
+ 8014 8875
+ 7278 8876
+ 802 8877
= 8878 1
+ 7606 8872
+ 7248 8880
+ 802 8876
+ 7278 8882
= 8883 7293
+ 802 8077
+ 8014 8112
= 8885 8886
spec 8440 7578 8441
spec 8887 8024 8888
refl 8881
law 8890
subst 8884 8880 8026 8889 8891
+ 802 7293
+ 7278 8112
= 8893 8894
spec 8440 7248 8441
spec 8895 8872 8896
subst 8879 8881 8027 8892 8897
+ 8047 8044
+ 7606 8899
+ 8060 8056
+ 802 8901
= 8902 8112
= 8901 1
+ 7249 8022
+ 7578 8905
+ 7248 8906
+ 7250 8907
+ 7279 8101
+ 8014 8909
+ 7278 8910
+ 7251 8911
= 8912 1
+ 7250 8906
+ 7248 8914
+ 7251 8910
+ 7278 8916
= 8917 7293
= 8916 1
+ 7250 8905
+ 7578 8920
+ 7251 8909
+ 8014 8922
= 8923 8077
spec 7757 8022 7763
refl 8921
law 8926
subst 8924 8920 8024 8925 8927
+ 7251 8077
+ 8014 7344
= 8929 8930
spec 7761 7578 7762
spec 8931 8905 8932
subst 8919 8921 8872 8928 8933
refl 8915
law 8935
subst 8918 8914 8872 8934 8936
spec 7770 8906 7771
subst 8913 8915 8873 8937 8938
+ 8046 8044
+ 7250 8940
+ 8059 8056
+ 7251 8942
= 8943 7344
= 8942 1
+ 7249 8021
+ 7578 8946
+ 7248 8947
+ 7278 8948
+ 7279 8100
+ 8014 8950
+ 7278 8951
+ 7252 8952
= 8953 1
+ 7278 8947
+ 7248 8955
+ 7252 8951
+ 7278 8957
= 8958 7293
= 8957 1
+ 7278 8946
+ 7578 8961
+ 7252 8950
+ 8014 8963
= 8964 8077
+ 7252 7313
+ 7279 7297
= 8966 8967
spec 8468 7249 8469
spec 8968 8021 8969
refl 8962
law 8971
subst 8965 8961 8905 8970 8972
+ 7252 8077
+ 8014 7297
= 8974 8975
spec 8468 7578 8469
spec 8976 8946 8977
subst 8960 8962 8906 8973 8978
refl 8956
law 8980
subst 8959 8955 8906 8979 8981
+ 7252 7293
+ 7278 7297
= 8983 8984
spec 8468 7248 8469
spec 8985 8947 8986
subst 8954 8956 8907 8982 8987
+ 8045 8044
+ 7278 8989
+ 8058 8056
+ 7252 8991
= 8992 7297
= 8991 1
+ 8015 8018
+ 8014 8995
+ 7249 8996
+ 7578 8997
+ 7248 8998
+ 7279 8999
+ 8017 8097
+ 816 9001
+ 7279 9002
+ 8014 9003
+ 7278 9004
+ 7253 9005
= 9006 1
+ 7279 8998
+ 7248 9008
+ 7253 9004
+ 7278 9010
= 9011 7293
= 9010 1
+ 7279 8997
+ 7578 9014
+ 7253 9003
+ 8014 9016
= 9017 8077
= 9016 1
+ 7279 8996
+ 7249 9020
+ 7253 9002
+ 7279 9022
= 9023 7313
= 9022 1
+ 7279 8995
+ 8014 9026
+ 7253 9001
+ 816 9028
= 9029 8081
+ 7253 8229
+ 8017 7317
= 9031 9032
spec 8505 8015 8506
spec 9033 8018 9034
refl 9027
law 9036
subst 9030 9026 8020 9035 9037
+ 7253 8081
+ 816 7317
= 9039 9040
spec 8505 8014 8506
spec 9041 8995 9042
subst 9025 9027 8021 9038 9043
refl 9021
law 9045
subst 9024 9020 8021 9044 9046
+ 7253 7313
+ 7279 7317
= 9048 9049
spec 8505 7249 8506
spec 9050 8996 9051
subst 9019 9021 8946 9047 9052
refl 9015
law 9054
subst 9018 9014 8946 9053 9055
+ 7253 8077
+ 8014 7317
= 9057 9058
spec 8505 7578 8506
spec 9059 8997 9060
subst 9013 9015 8947 9056 9061
refl 9009
law 9063
subst 9012 9008 8947 9062 9064
+ 7253 7293
+ 7278 7317
= 9066 9067
spec 8505 7248 8506
spec 9068 8998 9069
subst 9007 9009 8948 9065 9070
+ 8016 8044
+ 7279 9072
+ 8057 8056
+ 7253 9074
= 9075 7317
= 9074 1
+ 8016 8043
+ 7248 9078
+ 8057 8055
+ 7278 9080
= 9081 7293
= 9080 1
+ 8016 8042
+ 7578 9084
+ 8057 8054
+ 8014 9086
= 9087 8077
= 9086 1
+ 8016 8041
+ 7249 9090
+ 8057 8053
+ 7279 9092
= 9093 7313
= 9092 1
+ 8016 8040
+ 8014 9096
+ 8057 8052
+ 816 9098
= 9099 8081
+ 8057 8229
+ 8017 8529
= 9101 9102
spec 8545 8015 8546
spec 9103 8017 9104
refl 9097
law 9106
subst 9100 9096 8995 9105 9107
+ 8057 8081
+ 816 8529
= 9109 9110
spec 8545 8014 8546
spec 9111 8040 9112
subst 9095 9097 8996 9108 9113
refl 9091
law 9115
subst 9094 9090 8996 9114 9116
+ 8057 7313
+ 7279 8529
= 9118 9119
spec 8545 7249 8546
spec 9120 8041 9121
subst 9089 9091 8997 9117 9122
refl 9085
law 9124
subst 9088 9084 8997 9123 9125
+ 8057 8077
+ 8014 8529
= 9127 9128
spec 8545 7578 8546
spec 9129 8042 9130
subst 9083 9085 8998 9126 9131
refl 9079
law 9133
subst 9082 9078 8998 9132 9134
+ 8057 7293
+ 7278 8529
= 9136 9137
spec 8545 7248 8546
spec 9138 8043 9139
subst 9077 9079 8999 9135 9140
refl 9073
law 9142
subst 9076 9072 8999 9141 9143
spec 8555 8044 8561
subst 8994 9073 9000 9144 9145
subst 8994 9000 8948 9071 9146
refl 8990
law 9148
subst 8993 8989 8948 9147 9149
spec 8570 8044 8576
subst 8945 8990 8949 9150 9151
subst 8945 8949 8907 8988 9152
refl 8941
law 9154
subst 8944 8940 8907 9153 9155
+ 8060 1
+ 7251 8568
= 9157 9158
spec 7878 8046 7879
spec 9159 8044 9160
subst 8904 8941 8908 9156 9161
subst 8904 8908 8873 8939 9162
refl 8900
law 9164
subst 8903 8899 8873 9163 9165
+ 8061 1
+ 802 9157
= 9167 9168
spec 8589 8047 8590
spec 9169 8044 9170
subst 8871 8900 8874 9166 9171
subst 8871 8874 8027 8898 9172
refl 8867
law 9174
subst 8870 8866 8027 9173 9175
+ 8062 1
+ 7250 9167
= 9177 9178
spec 7894 8048 7895
spec 9179 8044 9180
subst 8865 8867 8028 9176 9181
+ 8049 536
+ 8062 8011
= 9184 9177
= 8011 1
+ 8674 280
+ 8676 7243
= 9188 8786
refl 9187
law 9190
subst 9189 280 7626 7924 9191
= 8011 7928
= 8010 1
+ 8801 451
+ 8803 8009
= 9196 8804
= 8009 1
+ 8017 8015
spec 8303 8015 8304
+ 8017 450
+ 8051 449
= 9202 8233
refl 9201
law 9204
subst 9203 450 8015 8822 9205
+ 1 449
= 8009 9207
refl 451
law 9209
subst 9208 449 8017 8816 9210
subst 9198 9201 9199 9206 9211
subst 9198 9199 8040 9200 9212
refl 9195
law 9214
subst 9197 451 8040 9213 9215
+ 1 8009
= 8010 9217
= 8008 1
+ 8014 7578
+ 1 816
= 8081 9221
spec 15 8014 1796
spec 9222 7578 9223
+ 8014 319
+ 816 318
= 9226 8081
refl 9225
law 9228
subst 9227 319 7578 8842 9229
+ 1 318
= 8008 9231
refl 320
law 9233
subst 9232 318 8014 8836 9234
subst 9219 9225 9220 9230 9235
subst 9219 9220 8801 9224 9236
refl 535
law 9238
subst 9218 320 8801 9237 9239
subst 9194 9195 8802 9216 9240
subst 9194 8802 8674 8808 9241
refl 536
law 9243
subst 9193 535 8674 9242 9244
subst 9186 9187 8675 9192 9245
subst 9186 8675 8044 8792 9246
refl 9183
law 9248
subst 9185 536 8044 9247 9249
+ 1 8011
= 8012 9251
= 8007 1
+ 8427 1611
+ 8429 7240
= 9255 8583
refl 9254
law 9257
subst 9256 1611 7476 7972 9258
= 8007 7976
= 8006 1
+ 8603 1620
+ 8605 8005
= 9263 8606
= 8005 1
+ 7279 453
+ 7253 8004
= 9267 7317
refl 9266
law 9269
subst 9268 453 8016 8626 9270
+ 1 8004
= 8005 9272
refl 1620
law 9274
subst 9273 454 7279 8620 9275
subst 9265 9266 8045 9271 9276
refl 9262
law 9278
subst 9264 1620 8045 9277 9279
+ 1 8005
= 8006 9281
= 8003 1
+ 7606 309
+ 802 423
= 9285 8112
refl 9284
law 9287
subst 9286 309 7278 8652 9288
+ 1 423
= 8003 9290
refl 1619
law 9292
subst 9291 310 7606 8646 9293
subst 9283 9284 8603 9289 9294
refl 1621
law 9296
subst 9282 1619 8603 9295 9297
subst 9261 9262 8604 9280 9298
subst 9261 8604 8427 8610 9299
refl 1622
law 9301
subst 9260 1621 8427 9300 9302
subst 9253 9254 8428 9259 9303
subst 9253 8428 8049 8594 9304
refl 1623
law 9306
subst 9252 1622 8049 9305 9307
subst 8013 9183 8863 9250 9308
subst 8013 8863 8028 9182 9309
subst 8013 8028 1628 8862 9310
mp 1629 8002 9311
intro 9312
gen 9313
gen 9314
gen 9315
gen 9316
gen 9317
gen 9318
gen 9319
gen 9320
mp 1640 7238 9321
intro 9322
+ 1544 94
+ 1551 144
= 9324 9325
+ 1555 101
+ 1558 97
= 9327 9328
imp 9329 106
imp 9326 9330
imp 9331 106
imp 9332 106
all 9333
imp 9334 106
imp 9335 106
all 9336
imp 9337 106
imp 9338 106
all 9339
imp 9340 106
imp 9341 106
all 9342
imp 9343 106
+ 172 646
+ 648 695
+ 9345 9346
+ 9347 98
+ 660 164
+ 677 664
+ 9349 9350
+ 9351 103
= 9348 9352
+ 145 678
+ 645 681
+ 9354 9355
+ 9356 9346
+ 9357 77
+ 694 155
+ 697 661
+ 9359 9360
+ 9361 9350
+ 9362 95
= 9358 9363
imp 9364 106
imp 9353 9365
imp 9366 106
imp 9367 106
all 9368
imp 9369 106
imp 9370 106
all 9371
imp 9372 106
imp 9373 106
all 9374
imp 9375 106
imp 9376 106
all 9377
imp 9378 106
+ 1551 103
= 1655 9380
+ 1558 95
= 1556 9382
imp 9383 106
imp 9381 9384
imp 9385 106
imp 9386 106
all 9387
imp 9388 106
imp 9389 106
all 9390
imp 9391 106
imp 9392 106
all 9393
imp 9394 106
imp 9395 106
all 9396
imp 9397 106
imp 9379 9398
imp 9344 9399
+ 1544 144
+ 1551 146
= 9401 9402
+ 1555 97
+ 1558 94
= 9404 9405
imp 9406 106
imp 9403 9407
imp 9408 106
imp 9409 106
all 9410
imp 9411 106
imp 9412 106
all 9413
imp 9414 106
imp 9415 106
all 9416
imp 9417 106
imp 9418 106
all 9419
imp 9420 106
+ 165 679
+ 9422 103
+ 174 696
+ 9424 101
= 9423 9425
+ 156 662
+ 9427 679
+ 9428 77
+ 148 647
+ 9430 696
+ 9431 75
= 9429 9432
imp 9433 106
imp 9426 9434
imp 9435 106
imp 9436 106
all 9437
imp 9438 106
imp 9439 106
all 9440
imp 9441 106
imp 9442 106
all 9443
imp 9444 106
imp 9445 106
all 9446
imp 9447 106
+ 1544 103
+ 1551 101
= 9449 9450
imp 9451 1561
imp 9452 106
imp 9453 106
all 9454
imp 9455 106
imp 9456 106
all 9457
imp 9458 106
imp 9459 106
all 9460
imp 9461 106
imp 9462 106
all 9463
imp 9464 106
imp 9448 9465
imp 9421 9466
all 9467
+ 1544 146
+ 1551 141
= 9469 9470
+ 1555 94
+ 1558 144
= 9472 9473
imp 9474 106
imp 9471 9475
imp 9476 106
imp 9477 106
all 9478
imp 9479 106
imp 9480 106
all 9481
imp 9482 106
imp 9483 106
all 9484
imp 9485 106
imp 9486 106
all 9487
imp 9488 106
+ 151 173
+ 9490 9359
+ 9491 95
+ 163 142
+ 9493 9354
+ 9494 97
= 9492 9495
+ 169 147
+ 9497 9345
+ 9498 9359
+ 9499 77
+ 154 161
+ 9501 9349
+ 9502 9354
+ 9503 75
= 9500 9504
imp 9505 106
imp 9496 9506
imp 9507 106
imp 9508 106
all 9509
imp 9510 106
imp 9511 106
all 9512
imp 9513 106
imp 9514 106
all 9515
imp 9516 106
imp 9517 106
all 9518
imp 9519 106
+ 1551 97
= 1545 9521
imp 9522 1561
imp 9523 106
imp 9524 106
all 9525
imp 9526 106
imp 9527 106
all 9528
imp 9529 106
imp 9530 106
all 9531
imp 9532 106
imp 9533 106
all 9534
imp 9535 106
imp 9520 9536
imp 9489 9537
all 9538
all 9539
+ 1544 141
+ 1551 139
= 9541 9542
+ 1555 144
+ 1558 146
= 9544 9545
imp 9546 106
imp 9543 9547
imp 9548 106
imp 9549 106
all 9550
imp 9551 106
imp 9552 106
all 9553
imp 9554 106
imp 9555 106
all 9556
imp 9557 106
imp 9558 106
all 9559
imp 9560 106
imp 214 1575
imp 9561 9562
all 9563
all 9564
all 9565
+ 1544 139
+ 1551 887
= 9567 9568
+ 1558 141
= 1580 9570
imp 9571 106
imp 9569 9572
imp 9573 106
imp 9574 106
all 9575
imp 9576 106
imp 9577 106
all 9578
imp 9579 106
imp 9580 106
all 9581
imp 9582 106
imp 9583 106
all 9584
imp 9585 106
+ 1017 152
+ 663 161
+ 9587 9588
+ 9589 95
+ 140 1009
+ 169 649
+ 9591 9592
+ 9593 98
= 9590 9594
+ 991 170
+ 151 698
+ 9596 9597
+ 9598 9588
+ 9599 77
+ 160 1000
+ 680 142
+ 9601 9602
+ 9603 9592
+ 9604 75
= 9600 9605
imp 9606 106
imp 9595 9607
imp 9608 106
imp 9609 106
all 9610
imp 9611 106
imp 9612 106
all 9613
imp 9614 106
imp 9615 106
all 9616
imp 9617 106
imp 9618 106
all 9619
imp 9620 106
imp 9621 1575
imp 9586 9622
all 9623
all 9624
all 9625
all 9626
+ 1544 887
+ 1551 888
= 9628 9629
imp 9630 1583
imp 9631 106
imp 9632 106
all 9633
imp 9634 106
imp 9635 106
all 9636
imp 9637 106
imp 9638 106
all 9639
imp 9640 106
imp 9641 106
all 9642
imp 9643 106
+ 1010 665
+ 9645 95
+ 1019 650
+ 9647 98
= 9646 9648
+ 1001 699
+ 9650 665
+ 9651 77
+ 993 682
+ 9653 650
+ 9654 75
= 9652 9655
imp 9656 106
imp 9649 9657
imp 9658 106
imp 9659 106
all 9660
imp 9661 106
imp 9662 106
all 9663
imp 9664 106
imp 9665 106
all 9666
imp 9667 106
imp 9668 106
all 9669
imp 9670 106
imp 9671 1575
imp 9644 9672
all 9673
all 9674
all 9675
all 9676
all 9677
+ 1551 884
= 1577 9679
imp 9680 1583
imp 9681 106
imp 9682 106
all 9683
imp 9684 106
imp 9685 106
all 9686
imp 9687 106
imp 9688 106
all 9689
imp 9690 106
imp 9691 106
all 9692
imp 9693 106
+ 996 661
+ 9695 665
+ 9696 95
+ 645 989
+ 9698 650
+ 9699 98
= 9697 9700
+ 1014 695
+ 9702 699
+ 9703 665
+ 9704 77
+ 677 1006
+ 9706 682
+ 9707 650
+ 9708 75
= 9705 9709
imp 9710 106
imp 9701 9711
imp 9712 106
imp 9713 106
all 9714
imp 9715 106
imp 9716 106
all 9717
imp 9718 106
imp 9719 106
all 9720
imp 9721 106
imp 9722 106
all 9723
imp 9724 106
imp 9725 1575
imp 9694 9726
all 9727
all 9728
all 9729
all 9730
all 9731
all 9732
imp 872 1575
imp 1597 9734
all 9735
all 9736
all 9737
all 9738
all 9739
all 9740
all 9741
+ 145 1542
+ 1540 9743
+ 9744 97
+ 1549 155
+ 1548 9746
+ 9747 94
= 9745 9748
+ 1546 164
+ 1543 9750
+ 9751 9743
+ 9752 103
+ 172 1539
+ 1550 9754
+ 9755 9746
+ 9756 101
= 9753 9757
imp 9758 106
imp 9749 9759
imp 9760 106
imp 9761 106
all 9762
imp 9763 106
imp 9764 106
all 9765
imp 9766 106
imp 9767 106
all 9768
imp 9769 106
imp 9770 106
all 9771
imp 9772 106
+ 9744 95
+ 9747 98
= 9774 9775
+ 9752 77
+ 9756 75
= 9777 9778
imp 9779 106
imp 9776 9780
imp 9781 106
imp 9782 106
all 9783
imp 9784 106
imp 9785 106
all 9786
imp 9787 106
imp 9788 106
all 9789
imp 9790 106
imp 9791 106
all 9792
imp 9793 106
imp 872 9794
imp 9773 9795
all 9796
all 9797
all 9798
all 9799
all 9800
all 9801
all 9802
all 9803
+ 1540 148
+ 9805 97
+ 1548 156
+ 9807 94
= 9806 9808
+ 1543 165
+ 9810 148
+ 9811 103
+ 1550 174
+ 9813 156
+ 9814 101
= 9812 9815
imp 9816 106
imp 9809 9817
imp 9818 106
imp 9819 106
all 9820
imp 9821 106
imp 9822 106
all 9823
imp 9824 106
imp 9825 106
all 9826
imp 9827 106
imp 9828 106
all 9829
imp 9830 106
+ 9805 95
+ 9807 98
= 9832 9833
+ 9811 77
+ 9814 75
= 9835 9836
imp 9837 106
imp 9834 9838
imp 9839 106
imp 9840 106
all 9841
imp 9842 106
imp 9843 106
all 9844
imp 9845 106
imp 9846 106
all 9847
imp 9848 106
imp 9849 106
all 9850
imp 9851 106
imp 872 9852
imp 9831 9853
all 9854
all 9855
all 9856
all 9857
all 9858
all 9859
all 9860
all 9861
all 9862
+ 1538 142
+ 9864 148
+ 9865 97
+ 151 1547
+ 9867 156
+ 9868 94
= 9866 9869
+ 1541 161
+ 9871 165
+ 9872 148
+ 9873 103
+ 169 42
+ 9875 174
+ 9876 156
+ 9877 101
= 9874 9878
imp 9879 106
imp 9870 9880
imp 9881 106
imp 9882 106
all 9883
imp 9884 106
imp 9885 106
all 9886
imp 9887 106
imp 9888 106
all 9889
imp 9890 106
imp 9891 106
all 9892
imp 9893 106
+ 9865 95
+ 9868 98
= 9895 9896
+ 9873 77
+ 9877 75
= 9898 9899
imp 9900 106
imp 9897 9901
imp 9902 106
imp 9903 106
all 9904
imp 9905 106
imp 9906 106
all 9907
imp 9908 106
imp 9909 106
all 9910
imp 9911 106
imp 9912 106
all 9913
imp 9914 106
imp 872 9915
imp 9894 9916
all 9917
all 9918
all 9919
all 9920
all 9921
all 9922
all 9923
all 9924
all 9925
all 9926
spec 1069 0 1799
spec 9927 1246 9928
spec 9863 1246 9929
spec 9804 0 9930
spec 9742 98 9931
spec 9733 95 9932
spec 9678 75 9933
spec 9627 77 9934
spec 9566 78 9935
spec 9540 17 9936
spec 9468 5 9937
spec 9400 1 9938
mp 1597 9939 1796
mp 872 9940 1796
mp 1575 1796 9941
intro 9942
intro 9943
intro 9944
gen 9945
gen 9946
gen 9947
gen 9948
gen 9949
gen 9950
gen 9951
gen 9952
intro 9953
mp 1609 9323 9954
intro 9955
mp 1070 1796 1796
intro 9957
intro 9958
mp 1535 1796 9959
intro 9960
dne 9961
intro 9962
mp 1537 9956 9963
intro 9964
* 141 94
* 139 97
+ 9966 9967
* 146 101
* 144 103
+ 9969 9970
+ 9968 9971
+ 994 9972
* 139 94
* 141 97
+ 9974 9975
* 144 101
* 146 103
+ 9977 9978
+ 9976 9979
+ 1002 9980
= 9973 9981
* 141 101
* 139 103
+ 9983 9984
* 144 94
* 146 97
+ 9986 9987
+ 9985 9988
+ 9989 9971
+ 1012 9990
* 139 101
* 141 103
+ 9992 9993
* 146 94
* 144 97
+ 9995 9996
+ 9994 9997
+ 9998 9979
+ 1021 9999
= 9991 10000
imp 10001 106
imp 9982 10002
imp 10003 106
imp 10004 106
all 10005
imp 10006 106
imp 10007 106
all 10008
imp 10009 106
imp 10010 106
all 10011
imp 10012 106
imp 10013 106
all 10014
imp 10015 106
* 2034 78
+ 10017 997
+ 999 1006
+ 10018 10019
* 139 144
* 887 94
+ 10021 10022
+ 9975 9969
+ 10023 10024
+ 10020 10025
* 2034 17
+ 988 10027
+ 1014 992
+ 10028 10029
* 887 144
+ 10031 9974
+ 9987 9983
+ 10032 10033
+ 10030 10034
= 10026 10035
* 2034 5
+ 10037 1015
+ 996 1018
+ 10038 10039
+ 10040 10019
* 887 101
+ 9967 10042
* 146 144
+ 10044 9966
+ 10043 10045
+ 10046 10024
+ 10041 10047
* 2034 1
+ 1005 10049
+ 1008 989
+ 10050 10051
+ 10052 10029
* 887 97
+ 10054 9992
* 141 144
+ 10056 9995
+ 10055 10057
+ 10058 10033
+ 10053 10059
= 10048 10060
imp 10061 106
imp 10036 10062
imp 10063 106
imp 10064 106
all 10065
imp 10066 106
imp 10067 106
all 10068
imp 10069 106
imp 10070 106
all 10071
imp 10072 106
imp 10073 106
all 10074
imp 10075 106
+ 9970 493
+ 514 510
+ 10077 10078
+ 10079 78
+ 786 689
+ 494 504
+ 10081 10082
+ 10083 77
= 10080 10084
+ 673 519
+ 777 522
+ 10086 10087
+ 10088 10078
+ 10089 1
+ 502 641
+ 763 501
+ 10091 10092
+ 10093 10082
+ 10094 17
= 10090 10095
imp 10096 106
imp 10085 10097
imp 10098 106
+ 10020 98
+ 10030 103
= 10100 10101
+ 10041 77
+ 10053 95
= 10103 10104
imp 10105 106
imp 10102 10106
imp 10107 106
imp 10108 106
all 10109
imp 10110 106
imp 10111 106
all 10112
imp 10113 106
imp 10114 106
all 10115
imp 10116 106
imp 10117 106
all 10118
imp 10119 106
imp 10099 10120
imp 10076 10121
* 2096 78
+ 10123 10027
+ 10124 1016
* 887 146
* 888 144
+ 10126 10127
+ 10128 9976
+ 10125 10129
* 2096 17
+ 10017 10131
+ 10132 1007
* 888 146
+ 10134 10031
+ 10135 9968
+ 10133 10136
= 10130 10137
* 2096 5
+ 10139 10049
+ 10140 990
+ 10141 1016
* 888 97
+ 10022 10143
* 141 146
+ 10145 10021
+ 10144 10146
+ 10147 9976
+ 10142 10148
* 2096 1
+ 10037 10150
+ 10151 998
+ 10152 1007
* 888 94
+ 10154 10054
* 139 146
+ 10156 10056
+ 10155 10157
+ 10158 9968
+ 10153 10159
= 10149 10160
imp 10161 106
imp 10138 10162
imp 10163 106
imp 10164 106
all 10165
imp 10166 106
imp 10167 106
all 10168
imp 10169 106
imp 10170 106
all 10171
imp 10172 106
imp 10173 106
all 10174
imp 10175 106
+ 9971 503
+ 10177 77
+ 9979 495
+ 10179 75
= 10178 10180
+ 674 778
+ 10182 503
+ 10183 1
+ 691 787
+ 10185 495
+ 10186 5
= 10184 10187
imp 10188 106
imp 10181 10189
imp 10190 106
+ 10125 103
+ 10133 101
= 10192 10193
+ 10142 77
+ 10153 75
= 10195 10196
imp 10197 106
imp 10194 10198
imp 10199 106
imp 10200 106
all 10201
imp 10202 106
imp 10203 106
all 10204
imp 10205 106
imp 10206 106
all 10207
imp 10208 106
imp 10209 106
all 10210
imp 10211 106
imp 10191 10212
imp 10176 10213
all 10214
* 2158 78
+ 10216 10131
+ 10217 10050
* 888 141
* 884 146
+ 10219 10220
+ 10221 10032
+ 10218 10222
* 2158 17
+ 10123 10224
+ 10225 10038
* 884 141
+ 10227 10134
+ 10228 10023
+ 10226 10229
= 10223 10230
* 2158 5
+ 10232 10150
+ 10233 10018
+ 10234 10050
* 884 94
+ 10127 10236
* 139 141
+ 10238 10126
+ 10237 10239
+ 10240 10032
+ 10235 10241
* 2158 1
+ 10139 10243
+ 10244 10028
+ 10245 10038
* 884 144
+ 10247 10154
* 887 141
+ 10249 10156
+ 10248 10250
+ 10251 10023
+ 10246 10252
= 10242 10253
imp 10254 106
imp 10231 10255
imp 10256 106
imp 10257 106
all 10258
imp 10259 106
imp 10260 106
all 10261
imp 10262 106
imp 10263 106
all 10264
imp 10265 106
imp 10266 106
all 10267
imp 10268 106
+ 10024 10081
+ 10270 17
+ 10033 10077
+ 10272 95
= 10271 10273
+ 9993 672
+ 9996 776
+ 10275 10276
+ 10277 10081
+ 10278 1
+ 9978 653
+ 768 9977
+ 10280 10281
+ 10282 10077
+ 10283 5
= 10279 10284
imp 10285 106
imp 10274 10286
imp 10287 106
+ 10218 95
+ 10226 97
= 10289 10290
+ 10235 77
+ 10246 75
= 10292 10293
imp 10294 106
imp 10291 10295
imp 10296 106
imp 10297 106
all 10298
imp 10299 106
imp 10300 106
all 10301
imp 10302 106
imp 10303 106
all 10304
imp 10305 106
imp 10306 106
all 10307
imp 10308 106
imp 10288 10309
imp 10269 10310
all 10311
all 10312
* 2220 78
+ 10314 10224
+ 10315 10151
* 884 139
* 882 141
+ 10317 10318
+ 10319 10135
+ 10316 10320
* 2220 17
+ 10216 10322
+ 10323 10140
* 882 139
+ 10325 10227
+ 10326 10128
+ 10324 10327
= 10321 10328
* 2220 5
+ 10330 10243
+ 10331 10124
+ 10332 10151
* 882 144
+ 10220 10334
* 887 139
+ 10336 10219
+ 10335 10337
+ 10338 10135
+ 10333 10339
* 2220 1
+ 10232 10341
+ 10342 10132
+ 10343 10140
* 882 146
+ 10345 10247
* 888 139
+ 10347 10249
+ 10346 10348
+ 10349 10128
+ 10344 10350
= 10340 10351
imp 10352 106
imp 10329 10353
imp 10354 106
imp 10355 106
all 10356
imp 10357 106
imp 10358 106
all 10359
imp 10360 106
imp 10361 106
all 10362
imp 10363 106
imp 10364 106
all 10365
imp 10366 106
+ 9980 17
+ 9972 78
= 10368 10369
+ 9999 1
+ 9990 5
= 10371 10372
imp 10373 106
imp 10370 10374
imp 10375 106
+ 10316 95
+ 10324 98
= 10377 10378
+ 10333 77
+ 10344 75
= 10380 10381
imp 10382 106
imp 10379 10383
imp 10384 106
imp 10385 106
all 10386
imp 10387 106
imp 10388 106
all 10389
imp 10390 106
imp 10391 106
all 10392
imp 10393 106
imp 10394 106
all 10395
imp 10396 106
imp 10376 10397
imp 10367 10398
all 10399
all 10400
all 10401
* 3102 78
+ 10403 10322
+ 10404 10244
* 2034 139
+ 913 10406
+ 10407 10228
+ 10405 10408
* 3102 17
+ 10314 10410
+ 10411 10233
* 2034 887
+ 10413 10325
+ 10414 10221
+ 10412 10415
= 10409 10416
* 3102 5
+ 10418 10341
+ 10419 10217
+ 10420 10244
+ 10421 103
* 3102 1
+ 10330 10423
+ 10424 10225
+ 10425 10233
* 2034 141
+ 10427 10345
+ 904 10347
+ 10428 10429
+ 10430 10221
+ 10426 10431
= 10422 10432
imp 10433 106
imp 10417 10434
imp 10435 106
imp 10436 106
all 10437
imp 10438 106
imp 10439 106
all 10440
imp 10441 106
imp 10442 106
all 10443
imp 10444 106
imp 10445 106
all 10446
imp 10447 106
+ 10034 17
+ 10025 78
= 10449 10450
+ 10059 1
= 10452 84
imp 10453 106
imp 10451 10454
imp 10455 106
+ 10405 95
+ 10412 98
= 10457 10458
+ 10421 77
+ 10426 75
= 10460 10461
imp 10462 106
imp 10459 10463
imp 10464 106
imp 10465 106
all 10466
imp 10467 106
imp 10468 106
all 10469
imp 10470 106
imp 10471 106
all 10472
imp 10473 106
imp 10474 106
all 10475
imp 10476 106
imp 10456 10477
imp 10448 10478
all 10479
all 10480
all 10481
all 10482
* 3153 78
+ 10484 10410
+ 10485 10342
* 2034 888
* 2096 887
+ 10487 10488
+ 10489 10326
+ 10486 10490
* 3153 17
+ 10403 10492
+ 10493 10331
* 2096 888
+ 10495 10413
+ 10496 10319
+ 10494 10497
= 10491 10498
* 3153 5
+ 10500 10423
+ 10501 10315
+ 10502 10342
+ 10503 103
* 3153 1
+ 10418 10505
+ 10506 10323
+ 10507 10331
+ 10508 101
= 10504 10509
imp 10510 106
imp 10499 10511
imp 10512 106
imp 10513 106
all 10514
imp 10515 106
imp 10516 106
all 10517
imp 10518 106
imp 10519 106
all 10520
imp 10521 106
imp 10522 106
all 10523
imp 10524 106
+ 10136 17
+ 10129 78
= 10526 10527
imp 10528 113
imp 10529 106
+ 10486 95
+ 10494 98
= 10531 10532
+ 10503 77
+ 10508 75
= 10534 10535
imp 10536 106
imp 10533 10537
imp 10538 106
imp 10539 106
all 10540
imp 10541 106
imp 10542 106
all 10543
imp 10544 106
imp 10545 106
all 10546
imp 10547 106
imp 10548 106
all 10549
imp 10550 106
imp 10530 10551
imp 10525 10552
all 10553
all 10554
all 10555
all 10556
all 10557
* 3188 78
+ 10559 10492
+ 10560 10424
+ 10561 97
* 3188 17
+ 10484 10563
+ 10564 10419
* 2158 884
+ 10566 10495
+ 10567 10407
+ 10565 10568
= 10562 10569
* 3188 5
+ 10571 10505
+ 10572 10404
+ 10573 10424
+ 10574 103
* 3188 1
+ 10500 10576
+ 10577 10411
+ 10578 10419
+ 10579 101
= 10575 10580
imp 10581 106
imp 10570 10582
imp 10583 106
imp 10584 106
all 10585
imp 10586 106
imp 10587 106
all 10588
imp 10589 106
imp 10590 106
all 10591
imp 10592 106
imp 10593 106
all 10594
imp 10595 106
+ 10229 17
= 10597 111
imp 10598 113
imp 10599 106
+ 10561 95
+ 10565 98
= 10601 10602
+ 10574 77
+ 10579 75
= 10604 10605
imp 10606 106
imp 10603 10607
imp 10608 106
imp 10609 106
all 10610
imp 10611 106
imp 10612 106
all 10613
imp 10614 106
imp 10615 106
all 10616
imp 10617 106
imp 10618 106
all 10619
imp 10620 106
imp 10600 10621
imp 10596 10622
all 10623
all 10624
all 10625
all 10626
all 10627
all 10628
* 3653 78
+ 10630 10563
+ 10631 10506
+ 10632 97
* 3653 17
+ 10559 10634
+ 10635 10501
+ 10636 94
= 10633 10637
* 3653 5
+ 10639 10576
+ 10640 10485
+ 10641 10506
+ 10642 103
* 3653 1
+ 10571 10644
+ 10645 10493
+ 10646 10501
+ 10647 101
= 10643 10648
imp 10649 106
imp 10638 10650
imp 10651 106
imp 10652 106
all 10653
imp 10654 106
imp 10655 106
all 10656
imp 10657 106
imp 10658 106
all 10659
imp 10660 106
imp 10661 106
all 10662
imp 10663 106
+ 10632 95
+ 10636 98
= 10665 10666
+ 10642 77
+ 10647 75
= 10668 10669
imp 10670 106
imp 10667 10671
imp 10672 106
imp 10673 106
all 10674
imp 10675 106
imp 10676 106
all 10677
imp 10678 106
imp 10679 106
all 10680
imp 10681 106
imp 10682 106
all 10683
imp 10684 106
imp 115 10685
imp 10664 10686
all 10687
all 10688
all 10689
all 10690
all 10691
all 10692
all 10693
* 3708 78
+ 10695 10634
+ 145 10576
+ 10696 10697
+ 10698 97
* 3708 17
+ 10630 10700
+ 10571 155
+ 10701 10702
+ 10703 94
= 10699 10704
* 3708 5
+ 10706 10644
+ 10559 164
+ 10707 10708
+ 10709 10697
+ 10710 103
* 3708 1
+ 10639 10712
+ 172 10563
+ 10713 10714
+ 10715 10702
+ 10716 101
= 10711 10717
imp 10718 106
imp 10705 10719
imp 10720 106
imp 10721 106
all 10722
imp 10723 106
imp 10724 106
all 10725
imp 10726 106
imp 10727 106
all 10728
imp 10729 106
imp 10730 106
all 10731
imp 10732 106
+ 10698 95
+ 10703 98
= 10734 10735
+ 10710 77
+ 10716 75
= 10737 10738
imp 10739 106
imp 10736 10740
imp 10741 106
imp 10742 106
all 10743
imp 10744 106
imp 10745 106
all 10746
imp 10747 106
imp 10748 106
all 10749
imp 10750 106
imp 10751 106
all 10752
imp 10753 106
imp 115 10754
imp 10733 10755
all 10756
all 10757
all 10758
all 10759
all 10760
all 10761
all 10762
all 10763
* 3755 78
+ 10765 10700
+ 10766 148
+ 10767 97
* 3755 17
+ 10695 10769
+ 10770 156
+ 10771 94
= 10768 10772
* 3755 5
+ 10774 10712
+ 10775 165
+ 10776 148
+ 10777 103
* 3755 1
+ 10706 10779
+ 10780 174
+ 10781 156
+ 10782 101
= 10778 10783
imp 10784 106
imp 10773 10785
imp 10786 106
imp 10787 106
all 10788
imp 10789 106
imp 10790 106
all 10791
imp 10792 106
imp 10793 106
all 10794
imp 10795 106
imp 10796 106
all 10797
imp 10798 106
+ 10767 95
+ 10771 98
= 10800 10801
+ 10777 77
+ 10782 75
= 10803 10804
imp 10805 106
imp 10802 10806
imp 10807 106
imp 10808 106
all 10809
imp 10810 106
imp 10811 106
all 10812
imp 10813 106
imp 10814 106
all 10815
imp 10816 106
imp 10817 106
all 10818
imp 10819 106
imp 115 10820
imp 10799 10821
all 10822
all 10823
all 10824
all 10825
all 10826
all 10827
all 10828
all 10829
all 10830
* 3790 78
+ 10832 142
+ 10833 148
+ 10834 97
* 3790 17
+ 151 10836
+ 10837 156
+ 10838 94
= 10835 10839
* 3790 5
+ 10841 161
+ 10842 165
+ 10843 148
+ 10844 103
* 3790 1
+ 169 10846
+ 10847 174
+ 10848 156
+ 10849 101
= 10845 10850
imp 10851 106
imp 10840 10852
imp 10853 106
imp 10854 106
all 10855
imp 10856 106
imp 10857 106
all 10858
imp 10859 106
imp 10860 106
all 10861
imp 10862 106
imp 10863 106
all 10864
imp 10865 106
+ 10834 95
+ 10838 98
= 10867 10868
+ 10844 77
+ 10849 75
= 10870 10871
imp 10872 106
imp 10869 10873
imp 10874 106
imp 10875 106
all 10876
imp 10877 106
imp 10878 106
all 10879
imp 10880 106
imp 10881 106
all 10882
imp 10883 106
imp 10884 106
all 10885
imp 10886 106
imp 115 10887
imp 10866 10888
all 10889
all 10890
all 10891
all 10892
all 10893
all 10894
all 10895
all 10896
all 10897
all 10898
spec 227 139 1796
spec 10899 141 10900
spec 10831 146 10901
spec 10764 144 10902
spec 10694 499 10903
spec 10629 507 10904
spec 10558 526 10905
spec 10483 517 10906
spec 10402 78 10907
spec 10313 17 10908
spec 10215 5 10909
spec 10122 1 10910
+ 10020 139
+ 10030 887
= 10912 10913
+ 10041 146
+ 10053 141
= 10915 10916
imp 10917 106
imp 10914 10918
imp 10919 106
imp 10920 106
all 10921
imp 10922 106
imp 10923 106
all 10924
imp 10925 106
imp 10926 106
all 10927
imp 10928 106
imp 10929 106
all 10930
imp 10931 106
+ 9975 642
+ 10023 10933
+ 10020 10934
+ 9987 670
+ 10032 10936
+ 10030 10937
= 10935 10938
* 887 77
+ 9967 10940
+ 10941 10045
+ 10942 10933
+ 10041 10943
+ 10054 687
+ 10945 10057
+ 10946 10936
+ 10053 10947
= 10944 10948
imp 10949 106
imp 10939 10950
imp 10951 106
imp 10952 106
all 10953
imp 10954 106
imp 10955 106
all 10956
imp 10957 106
imp 10958 106
all 10959
imp 10960 106
imp 10961 106
all 10962
imp 10963 106
imp 10932 10964
+ 10125 887
+ 10133 888
= 10966 10967
+ 10142 141
+ 10153 139
= 10969 10970
imp 10971 106
imp 10968 10972
imp 10973 106
imp 10974 106
all 10975
imp 10976 106
imp 10977 106
all 10978
imp 10979 106
imp 10980 106
all 10981
imp 10982 106
imp 10983 106
all 10984
imp 10985 106
+ 10128 671
+ 10125 10987
+ 10135 688
+ 10133 10989
= 10988 10990
* 887 75
* 888 77
+ 10992 10993
+ 10994 10146
+ 10995 671
+ 10142 10996
* 888 75
+ 10998 10940
+ 10999 10157
+ 11000 688
+ 10153 11001
= 10997 11002
imp 11003 106
imp 10991 11004
imp 11005 106
imp 11006 106
all 11007
imp 11008 106
imp 11009 106
all 11010
imp 11011 106
imp 11012 106
all 11013
imp 11014 106
imp 11015 106
all 11016
imp 11017 106
imp 10986 11018
all 11019
+ 10218 888
+ 10226 884
= 11021 11022
+ 10235 139
+ 10246 887
= 11024 11025
imp 11026 106
imp 11023 11027
imp 11028 106
imp 11029 106
all 11030
imp 11031 106
imp 11032 106
all 11033
imp 11034 106
imp 11035 106
all 11036
imp 11037 106
imp 11038 106
all 11039
imp 11040 106
* 884 95
+ 10219 11042
+ 10992 687
+ 11043 11044
+ 10218 11045
* 888 95
+ 10227 11047
+ 669 10940
+ 11048 11049
+ 10226 11050
= 11046 11051
* 884 77
+ 10998 11053
* 887 95
+ 10238 11055
+ 11054 11056
+ 11057 11044
+ 10235 11058
* 884 75
+ 11060 10993
+ 10249 654
+ 11061 11062
+ 11063 11049
+ 10246 11064
= 11059 11065
imp 11066 106
imp 11052 11067
imp 11068 106
imp 11069 106
all 11070
imp 11071 106
imp 11072 106
all 11073
imp 11074 106
imp 11075 106
all 11076
imp 11077 106
imp 11078 106
all 11079
imp 11080 106
imp 11041 11081
all 11082
all 11083
+ 10316 884
+ 10324 882
= 11085 11086
+ 10333 887
+ 10344 888
= 11088 11089
imp 11090 106
imp 11087 11091
imp 11092 106
imp 11093 106
all 11094
imp 11095 106
imp 11096 106
all 11097
imp 11098 106
imp 11099 106
all 11100
imp 11101 106
imp 11102 106
all 11103
imp 11104 106
* 884 98
* 882 95
+ 11106 11107
+ 11108 10999
+ 10316 11109
* 882 98
+ 11111 11042
+ 11112 10994
+ 10324 11113
= 11110 11114
* 882 77
+ 11060 11116
* 887 98
+ 11118 11047
+ 11117 11119
+ 11120 10999
+ 10333 11121
* 882 75
+ 11123 11053
* 888 98
+ 11125 11055
+ 11124 11126
+ 11127 10994
+ 10344 11128
= 11122 11129
imp 11130 106
imp 11115 11131
imp 11132 106
imp 11133 106
all 11134
imp 11135 106
imp 11136 106
all 11137
imp 11138 106
imp 11139 106
all 11140
imp 11141 106
imp 11142 106
all 11143
imp 11144 106
imp 11105 11145
all 11146
all 11147
all 11148
+ 10405 882
+ 10412 2034
= 11150 11151
+ 10426 884
= 10422 11153
imp 11154 106
imp 11152 11155
imp 11156 106
imp 11157 106
all 11158
imp 11159 106
imp 11160 106
all 11161
imp 11162 106
imp 11163 106
all 11164
imp 11165 106
imp 11166 106
all 11167
imp 11168 106
* 2034 95
+ 11111 11170
+ 11060 505
+ 11171 11172
+ 10405 11173
* 2034 98
+ 11175 11107
+ 496 11053
+ 11176 11177
+ 10412 11178
= 11174 11179
* 2034 77
+ 11123 11181
+ 513 11042
+ 11182 11183
+ 11184 11172
+ 10421 11185
* 2034 75
+ 11187 11116
+ 11106 523
+ 11188 11189
+ 11190 11177
+ 10426 11191
= 11186 11192
imp 11193 106
imp 11180 11194
imp 11195 106
imp 11196 106
all 11197
imp 11198 106
imp 11199 106
all 11200
imp 11201 106
imp 11202 106
all 11203
imp 11204 106
imp 11205 106
all 11206
imp 11207 106
imp 11169 11208
all 11209
all 11210
all 11211
all 11212
+ 10486 2034
+ 10494 2096
= 11214 11215
imp 11216 10511
imp 11217 106
imp 11218 106
all 11219
imp 11220 106
imp 11221 106
all 11222
imp 11223 106
imp 11224 106
all 11225
imp 11226 106
imp 11227 106
all 11228
imp 11229 106
* 2096 95
+ 11175 11231
+ 11232 506
+ 10486 11233
* 2096 98
+ 11235 11170
+ 11236 498
+ 10494 11237
= 11234 11238
* 2096 77
+ 11187 11240
+ 11241 515
+ 11242 506
+ 10503 11243
* 2096 75
+ 11245 11181
+ 11246 524
+ 11247 498
+ 10508 11248
= 11244 11249
imp 11250 106
imp 11239 11251
imp 11252 106
imp 11253 106
all 11254
imp 11255 106
imp 11256 106
all 11257
imp 11258 106
imp 11259 106
all 11260
imp 11261 106
imp 11262 106
all 11263
imp 11264 106
imp 11230 11265
all 11266
all 11267
all 11268
all 11269
all 11270
+ 10565 2158
= 10562 11272
imp 11273 10582
imp 11274 106
imp 11275 106
all 11276
imp 11277 106
imp 11278 106
all 11279
imp 11280 106
imp 11281 106
all 11282
imp 11283 106
imp 11284 106
all 11285
imp 11286 106
* 2158 95
+ 501 11288
+ 11289 506
+ 10561 11290
* 2158 98
+ 11292 494
+ 11293 498
+ 10565 11294
= 11291 11295
* 2158 77
+ 510 11297
+ 11298 515
+ 11299 506
+ 10574 11300
* 2158 75
+ 11302 520
+ 11303 524
+ 11304 498
+ 10579 11305
= 11301 11306
imp 11307 106
imp 11296 11308
imp 11309 106
imp 11310 106
all 11311
imp 11312 106
imp 11313 106
all 11314
imp 11315 106
imp 11316 106
all 11317
imp 11318 106
imp 11319 106
all 11320
imp 11321 106
imp 11287 11322
all 11323
all 11324
all 11325
all 11326
all 11327
all 11328
+ 10632 507
+ 10636 499
= 11330 11331
+ 10642 517
+ 10647 526
= 11333 11334
imp 11335 106
imp 11332 11336
imp 11337 106
imp 11338 106
all 11339
imp 11340 106
imp 11341 106
all 11342
imp 11343 106
imp 11344 106
all 11345
imp 11346 106
imp 11347 106
all 11348
imp 11349 106
imp 10664 11350
all 11351
all 11352
all 11353
all 11354
all 11355
all 11356
all 11357
+ 10698 507
+ 10703 499
= 11359 11360
+ 10710 517
+ 10716 526
= 11362 11363
imp 11364 106
imp 11361 11365
imp 11366 106
imp 11367 106
all 11368
imp 11369 106
imp 11370 106
all 11371
imp 11372 106
imp 11373 106
all 11374
imp 11375 106
imp 11376 106
all 11377
imp 11378 106
imp 10733 11379
all 11380
all 11381
all 11382
all 11383
all 11384
all 11385
all 11386
all 11387
+ 10767 507
+ 10771 499
= 11389 11390
+ 10777 517
+ 10782 526
= 11392 11393
imp 11394 106
imp 11391 11395
imp 11396 106
imp 11397 106
all 11398
imp 11399 106
imp 11400 106
all 11401
imp 11402 106
imp 11403 106
all 11404
imp 11405 106
imp 11406 106
all 11407
imp 11408 106
imp 10799 11409
all 11410
all 11411
all 11412
all 11413
all 11414
all 11415
all 11416
all 11417
all 11418
+ 10834 507
+ 10838 499
= 11420 11421
+ 10844 517
+ 10849 526
= 11423 11424
imp 11425 106
imp 11422 11426
imp 11427 106
imp 11428 106
all 11429
imp 11430 106
imp 11431 106
all 11432
imp 11433 106
imp 11434 106
all 11435
imp 11436 106
imp 11437 106
all 11438
imp 11439 106
imp 10866 11440
all 11441
all 11442
all 11443
all 11444
all 11445
all 11446
all 11447
all 11448
all 11449
all 11450
spec 757 139 1796
spec 11451 141 11452
spec 11419 146 11453
spec 11388 144 11454
spec 11358 94 11455
spec 11329 97 11456
spec 11271 101 11457
spec 11213 103 11458
spec 11149 98 11459
spec 11084 95 11460
spec 11020 75 11461
spec 10965 77 11462
* 2034 2034
+ 11464 883
+ 916 912
+ 11465 11466
+ 11467 17
* 882 2034
* 2034 882
+ 11469 11470
+ 885 897
+ 11471 11472
+ 11473 78
= 11468 11474
* 2034 884
+ 11476 903
* 884 2034
+ 11478 906
+ 11477 11479
+ 11480 11466
+ 11481 1
+ 895 10487
* 888 2034
+ 11484 894
+ 11483 11485
+ 11486 11472
+ 11487 5
= 11482 11488
imp 11489 106
imp 11475 11490
imp 11491 106
* 78 2034
+ 11493 933
+ 946 936
+ 11494 11495
+ 11496 139
* 17 2034
+ 11498 925
+ 955 928
+ 11499 11500
+ 11501 887
= 11497 11502
+ 934 951
* 5 2034
+ 11505 954
+ 11504 11506
+ 11507 11495
+ 11508 77
+ 926 942
* 1 2034
+ 11511 945
+ 11510 11512
+ 11513 11500
+ 11514 141
= 11509 11515
imp 11516 106
imp 11503 11517
imp 11518 106
imp 11519 106
imp 11492 11520
imp 11521 106
imp 11522 106
all 11523
imp 11524 106
imp 11525 106
all 11526
imp 11527 106
imp 11528 106
all 11529
imp 11530 106
imp 11531 106
all 11532
imp 11533 106
= 10103 10916
imp 11535 106
imp 10914 11536
imp 11537 106
imp 11538 106
all 11539
imp 11540 106
imp 11541 106
all 11542
imp 11543 106
imp 11544 106
all 11545
imp 11546 106
imp 11547 106
all 11548
imp 11549 106
imp 11534 11550
* 2096 2096
+ 11552 11464
+ 11553 896
+ 11554 17
* 2034 2096
* 2096 2034
+ 11556 11557
+ 11558 886
+ 11559 78
= 11555 11560
* 2096 882
+ 11562 11476
* 882 2096
+ 11564 11478
+ 11563 11565
+ 11566 896
+ 11567 1
* 2096 884
+ 11470 11569
* 884 2096
+ 11571 11469
+ 11570 11572
+ 11573 886
+ 11574 5
= 11568 11575
imp 11576 106
imp 11561 11577
imp 11578 106
* 78 2096
+ 11580 11498
+ 11581 956
+ 11582 887
* 17 2096
+ 11584 11493
+ 11585 947
+ 11586 888
= 11583 11587
* 5 2096
+ 11589 11511
+ 927 11590
+ 11591 956
+ 11592 77
* 1 2096
+ 11594 11505
+ 935 11595
+ 11596 947
+ 11597 75
= 11593 11598
imp 11599 106
imp 11588 11600
imp 11601 106
imp 11602 106
imp 11579 11603
imp 11604 106
imp 11605 106
all 11606
imp 11607 106
imp 11608 106
all 11609
imp 11610 106
imp 11611 106
all 11612
imp 11613 106
imp 11614 106
all 11615
imp 11616 106
imp 10968 10198
imp 11618 106
imp 11619 106
all 11620
imp 11621 106
imp 11622 106
all 11623
imp 11624 106
imp 11625 106
all 11626
imp 11627 106
imp 11628 106
all 11629
imp 11630 106
imp 11617 11631
all 11632
* 2158 2158
+ 11634 11552
+ 11635 11471
+ 11636 17
* 2096 2158
* 2158 2096
+ 11638 11639
+ 11640 11465
+ 11641 78
= 11637 11642
* 2158 2034
+ 11644 11562
* 2034 2158
+ 11646 11564
+ 11645 11647
+ 11648 11471
+ 11649 1
* 2158 882
+ 11557 11651
* 882 2158
+ 11653 11556
+ 11652 11654
+ 11655 11465
+ 11656 5
= 11650 11657
imp 11658 106
imp 11643 11659
imp 11660 106
* 78 2158
+ 11662 11584
+ 11663 11512
+ 11664 95
* 17 2158
+ 11666 11580
+ 11667 11506
+ 11668 884
= 11665 11669
* 5 2158
+ 11671 11594
+ 11494 11672
+ 11673 11512
+ 11674 77
* 1 2158
+ 11676 11589
+ 11499 11677
+ 11678 11506
+ 11679 75
= 11675 11680
imp 11681 106
imp 11670 11682
imp 11683 106
imp 11684 106
imp 11661 11685
imp 11686 106
imp 11687 106
all 11688
imp 11689 106
imp 11690 106
all 11691
imp 11692 106
imp 11693 106
all 11694
imp 11695 106
imp 11696 106
all 11697
imp 11698 106
= 10289 11022
imp 11700 10295
imp 11701 106
imp 11702 106
all 11703
imp 11704 106
imp 11705 106
all 11706
imp 11707 106
imp 11708 106
all 11709
imp 11710 106
imp 11711 106
all 11712
imp 11713 106
imp 11699 11714
all 11715
all 11716
* 2220 2220
+ 11718 11634
+ 11719 11558
+ 11720 17
* 2158 2220
* 2220 2158
+ 11722 11723
+ 11724 11553
+ 11725 78
= 11721 11726
* 2220 2096
+ 11728 11644
* 2096 2220
+ 11730 11646
+ 11729 11731
+ 11732 11558
+ 11733 1
* 2220 2034
+ 11639 11735
* 2034 2220
+ 11737 11638
+ 11736 11738
+ 11739 11553
+ 11740 5
= 11734 11741
imp 11742 106
imp 11727 11743
imp 11744 106
* 78 2220
+ 11746 11666
+ 11747 11595
+ 11748 95
* 17 2220
+ 11750 11662
+ 11751 11590
+ 11752 98
= 11749 11753
* 5 2220
+ 11755 11676
+ 11581 11756
+ 11757 11595
+ 11758 77
* 1 2220
+ 11760 11671
+ 11585 11761
+ 11762 11590
+ 11763 75
= 11759 11764
imp 11765 106
imp 11754 11766
imp 11767 106
imp 11768 106
imp 11745 11769
imp 11770 106
imp 11771 106
all 11772
imp 11773 106
imp 11774 106
all 11775
imp 11776 106
imp 11777 106
all 11778
imp 11779 106
imp 11780 106
all 11781
imp 11782 106
imp 11783 10397
all 11784
all 11785
all 11786
* 3102 3102
+ 11788 11718
* 103 2158
* 2158 103
+ 11790 11791
+ 11789 11792
+ 11793 17
* 2220 3102
* 3102 2220
+ 11795 11796
+ 11634 771
+ 11797 11798
+ 11799 78
= 11794 11800
* 3102 2158
* 2220 103
+ 11802 11803
* 2158 3102
* 103 2220
+ 11805 11806
+ 11804 11807
+ 11808 11792
+ 11809 1
* 3102 103
+ 11723 11811
* 103 3102
+ 11813 11722
+ 11812 11814
+ 11815 11798
+ 11816 5
= 11810 11817
imp 11818 106
imp 11801 11819
imp 11820 106
* 78 3102
+ 11822 11750
+ 11676 802
+ 11823 11824
+ 11825 95
* 17 3102
+ 11827 11746
+ 11671 810
+ 11828 11829
+ 11830 98
= 11826 11831
+ 11662 816
* 5 3102
+ 11834 11760
+ 11833 11835
+ 11836 11824
+ 11837 77
+ 11666 825
* 1 3102
+ 11840 11755
+ 11839 11841
+ 11842 11829
+ 11843 75
= 11838 11844
imp 11845 106
imp 11832 11846
imp 11847 106
imp 11848 106
imp 11821 11849
imp 11850 106
imp 11851 106
all 11852
imp 11853 106
imp 11854 106
all 11855
imp 11856 106
imp 11857 106
all 11858
imp 11859 106
imp 11860 106
all 11861
imp 11862 106
+ 663 10243
+ 10404 11864
+ 11865 95
+ 10232 649
+ 10411 11867
+ 11868 98
= 11866 11869
+ 10216 698
+ 10419 11871
+ 11872 11864
+ 11873 77
+ 680 10224
+ 10424 11875
+ 11876 11867
+ 11877 75
= 11874 11878
imp 11879 106
imp 11870 11880
imp 11881 106
imp 11882 106
all 11883
imp 11884 106
imp 11885 106
all 11886
imp 11887 106
imp 11888 106
all 11889
imp 11890 106
imp 11891 106
all 11892
imp 11893 106
imp 11863 11894
all 11895
all 11896
all 11897
all 11898
* 3153 3153
+ 11900 11788
+ 11901 764
+ 11902 17
* 3102 3153
* 3153 3102
+ 11904 11905
+ 11906 772
+ 11907 78
= 11903 11908
* 3153 101
+ 11910 11811
* 101 3153
+ 11912 11813
+ 11911 11913
+ 11914 764
+ 11915 1
* 3102 101
* 3153 103
+ 11917 11918
* 103 3153
* 101 3102
+ 11920 11921
+ 11919 11922
+ 11923 772
+ 11924 5
= 11916 11925
imp 11926 106
imp 11909 11927
imp 11928 106
* 78 3153
+ 11930 11827
+ 11931 803
+ 11932 95
* 17 3153
+ 11934 11822
+ 11935 811
+ 11936 98
= 11933 11937
* 5 3153
+ 11939 11840
+ 817 11940
+ 11941 803
+ 11942 77
* 1 3153
+ 11944 11834
+ 826 11945
+ 11946 811
+ 11947 75
= 11943 11948
imp 11949 106
imp 11938 11950
imp 11951 106
imp 11952 106
imp 11929 11953
imp 11954 106
imp 11955 106
all 11956
imp 11957 106
imp 11958 106
all 11959
imp 11960 106
imp 11961 106
all 11962
imp 11963 106
imp 11964 106
all 11965
imp 11966 106
+ 10485 665
+ 11968 95
+ 10493 650
+ 11970 98
= 11969 11971
+ 10501 699
+ 11973 665
+ 11974 77
+ 10506 682
+ 11976 650
+ 11977 75
= 11975 11978
imp 11979 106
imp 11972 11980
imp 11981 106
imp 11982 106
all 11983
imp 11984 106
imp 11985 106
all 11986
imp 11987 106
imp 11988 106
all 11989
imp 11990 106
imp 11991 106
all 11992
imp 11993 106
imp 11967 11994
all 11995
all 11996
all 11997
all 11998
all 11999
* 3188 3188
+ 12001 760
+ 12002 764
+ 12003 17
* 97 3188
* 3188 97
+ 12005 12006
+ 12007 772
+ 12008 78
= 12004 12009
* 3188 101
+ 12011 777
* 101 3188
+ 12013 780
+ 12012 12014
+ 12015 764
+ 12016 1
* 3188 103
+ 785 12018
* 103 3188
+ 12020 789
+ 12019 12021
+ 12022 772
+ 12023 5
= 12017 12024
imp 12025 106
imp 12010 12026
imp 12027 106
* 78 3188
+ 12029 799
+ 12030 803
+ 12031 95
* 17 3188
+ 12033 807
+ 12034 811
+ 12035 98
= 12032 12036
* 5 3188
+ 12038 819
+ 817 12039
+ 12040 803
+ 12041 77
* 1 3188
+ 12043 828
+ 826 12044
+ 12045 811
+ 12046 75
= 12042 12047
imp 12048 106
imp 12037 12049
imp 12050 106
imp 12051 106
imp 12028 12052
imp 12053 106
imp 12054 106
all 12055
imp 12056 106
imp 12057 106
all 12058
imp 12059 106
imp 12060 106
all 12061
imp 12062 106
imp 12063 106
all 12064
imp 12065 106
+ 10559 661
+ 12067 665
+ 12068 95
+ 645 10563
+ 12070 650
+ 12071 98
= 12069 12072
+ 10571 695
+ 12074 699
+ 12075 665
+ 12076 77
+ 677 10576
+ 12078 682
+ 12079 650
+ 12080 75
= 12077 12081
imp 12082 106
imp 12073 12083
imp 12084 106
imp 12085 106
all 12086
imp 12087 106
imp 12088 106
all 12089
imp 12090 106
imp 12091 106
all 12092
imp 12093 106
imp 12094 106
all 12095
imp 12096 106
imp 12066 12097
all 12098
all 12099
all 12100
all 12101
all 12102
all 12103
spec 880 139 1796
spec 12104 141 12105
spec 12000 146 12106
spec 11899 144 12107
spec 11787 94 12108
spec 11717 97 12109
spec 11633 101 12110
spec 11551 103 12111
mp 978 12112 1796
mp 1091 11463 12113
mp 10016 10911 12114
mp 987 12115 1796
intro 12116
intro 12117
gen 12118
gen 12119
gen 12120
gen 12121
gen 12122
gen 12123
gen 12124
gen 12125
gen 12126
gen 12127
gen 12128
gen 12129
gen 12130
gen 12131
gen 12132
gen 12133
mp 1056 9965 12134
intro 12135
+ 9357 75
= 12137 9363
imp 12138 106
imp 9353 12139
imp 12140 106
imp 12141 106
all 12142
imp 12143 106
imp 12144 106
all 12145
imp 12146 106
imp 12147 106
all 12148
imp 12149 106
imp 12150 106
all 12151
imp 12152 106
+ 9428 95
+ 9431 98
= 12154 12155
imp 12156 106
imp 9426 12157
imp 12158 106
imp 12159 106
all 12160
imp 12161 106
imp 12162 106
all 12163
imp 12164 106
imp 12165 106
all 12166
imp 12167 106
imp 12168 106
all 12169
imp 12170 106
+ 9491 101
= 12172 9495
+ 9499 98
+ 9503 103
= 12174 12175
imp 12176 106
imp 12173 12177
imp 12178 106
imp 12179 106
all 12180
imp 12181 106
imp 12182 106
all 12183
imp 12184 106
imp 12185 106
all 12186
imp 12187 106
imp 12188 106
all 12189
imp 12190 106
+ 149 1244
+ 157 1235
= 12192 12193
+ 167 1266
+ 176 1256
= 12195 12196
imp 12197 106
imp 12194 12198
imp 12199 106
imp 12200 106
all 12201
imp 12202 106
imp 12203 106
all 12204
imp 12205 106
imp 12206 106
all 12207
imp 12208 106
imp 12209 106
all 12210
imp 12211 106
+ 9587 9501
+ 12213 2580
+ 9591 9497
+ 12215 2574
= 12214 12216
+ 9596 9490
+ 12218 9501
+ 12219 2599
+ 9601 9493
+ 12221 9497
+ 12222 2589
= 12220 12223
imp 12224 106
imp 12217 12225
imp 12226 106
imp 12227 106
all 12228
imp 12229 106
imp 12230 106
all 12231
imp 12232 106
imp 12233 106
all 12234
imp 12235 106
imp 12236 106
all 12237
imp 12238 106
+ 2649 98
+ 2641 103
= 12240 12241
+ 2670 1
+ 2660 95
= 12243 12244
imp 12245 106
imp 12242 12246
imp 12247 106
+ 12213 94
+ 12215 144
= 12249 12250
+ 12219 77
+ 12222 97
= 12252 12253
imp 12254 106
imp 12251 12255
imp 12256 106
imp 12257 106
all 12258
imp 12259 106
imp 12260 106
all 12261
imp 12262 106
imp 12263 106
all 12264
imp 12265 106
imp 12266 106
all 12267
imp 12268 106
imp 12248 12269
imp 12239 12270
+ 1010 171
+ 12272 2538
+ 1019 162
+ 12274 2533
= 12273 12275
+ 1001 143
+ 12277 171
+ 12278 2556
+ 993 153
+ 12280 162
+ 12281 2547
= 12279 12282
imp 12283 106
imp 12276 12284
imp 12285 106
imp 12286 106
all 12287
imp 12288 106
imp 12289 106
all 12290
imp 12291 106
imp 12292 106
all 12293
imp 12294 106
imp 12295 106
all 12296
imp 12297 106
+ 2704 103
+ 2699 101
= 12299 12300
+ 2719 1
+ 2712 5
= 12302 12303
imp 12304 106
imp 12301 12305
imp 12306 106
+ 12272 144
+ 12274 146
= 12308 12309
+ 12278 77
+ 12281 75
= 12311 12312
imp 12313 106
imp 12310 12314
imp 12315 106
imp 12316 106
all 12317
imp 12318 106
imp 12319 106
all 12320
imp 12321 106
imp 12322 106
all 12323
imp 12324 106
imp 12325 106
all 12326
imp 12327 106
imp 12307 12328
imp 12298 12329
all 12330
+ 10039 9601
+ 12332 2493
+ 10051 9596
+ 12334 2486
= 12333 12335
+ 10029 9587
+ 12337 9601
+ 12338 2513
+ 10019 9591
+ 12340 9596
+ 12341 2503
= 12339 12342
imp 12343 106
imp 12336 12344
imp 12345 106
imp 12346 106
all 12347
imp 12348 106
imp 12349 106
all 12350
imp 12351 106
imp 12352 106
all 12353
imp 12354 106
imp 12355 106
all 12356
imp 12357 106
+ 2756 17
+ 2750 97
= 12359 12360
+ 2779 1
+ 2768 5
= 12362 12363
imp 12364 106
imp 12361 12365
imp 12366 106
+ 12332 95
+ 12334 141
= 12368 12369
+ 12338 77
+ 12341 75
= 12371 12372
imp 12373 106
imp 12370 12374
imp 12375 106
imp 12376 106
all 12377
imp 12378 106
imp 12379 106
all 12380
imp 12381 106
imp 12382 106
all 12383
imp 12384 106
imp 12385 106
all 12386
imp 12387 106
imp 12367 12388
imp 12358 12389
all 12390
all 12391
+ 994 2444
+ 1002 2437
= 12393 12394
+ 1012 2463
+ 1021 2454
= 12396 12397
imp 12398 106
imp 12395 12399
imp 12400 106
imp 12401 106
all 12402
imp 12403 106
imp 12404 106
all 12405
imp 12406 106
imp 12407 106
all 12408
imp 12409 106
imp 12410 106
all 12411
imp 12412 106
+ 1235 17
+ 1244 78
= 12414 12415
+ 1256 1
+ 1266 5
= 12417 12418
imp 12419 106
imp 12416 12420
imp 12421 106
imp 12422 1038
imp 12413 12423
all 12424
all 12425
all 12426
+ 10020 2864
+ 10030 2860
= 12428 12429
+ 10041 103
+ 10053 2875
= 12431 12432
imp 12433 106
imp 12430 12434
imp 12435 106
imp 12436 106
all 12437
imp 12438 106
imp 12439 106
all 12440
imp 12441 106
imp 12442 106
all 12443
imp 12444 106
imp 12445 106
all 12446
imp 12447 106
+ 2574 17
+ 2580 78
= 12449 12450
= 3835 84
imp 12452 106
imp 12451 12453
imp 12454 106
+ 10020 95
+ 10030 98
= 12456 12457
+ 10053 75
= 10103 12459
imp 12460 106
imp 12458 12461
imp 12462 106
imp 12463 106
all 12464
imp 12465 106
imp 12466 106
all 12467
imp 12468 106
imp 12469 106
all 12470
imp 12471 106
imp 12472 106
all 12473
imp 12474 106
imp 12455 12475
imp 12448 12476
all 12477
all 12478
all 12479
all 12480
+ 10125 2924
+ 10133 2920
= 12482 12483
+ 10142 103
+ 10153 101
= 12485 12486
imp 12487 106
imp 12484 12488
imp 12489 106
imp 12490 106
all 12491
imp 12492 106
imp 12493 106
all 12494
imp 12495 106
imp 12496 106
all 12497
imp 12498 106
imp 12499 106
all 12500
imp 12501 106
+ 2533 17
+ 2538 78
= 12503 12504
imp 12505 113
imp 12506 106
+ 10125 95
+ 10133 98
= 12508 12509
imp 12510 10198
imp 12511 106
imp 12512 106
all 12513
imp 12514 106
imp 12515 106
all 12516
imp 12517 106
imp 12518 106
all 12519
imp 12520 106
imp 12521 106
all 12522
imp 12523 106
imp 12507 12524
imp 12502 12525
all 12526
all 12527
all 12528
all 12529
all 12530
+ 10218 97
+ 10226 2979
= 12532 12533
+ 10235 103
+ 10246 101
= 12535 12536
imp 12537 106
imp 12534 12538
imp 12539 106
imp 12540 106
all 12541
imp 12542 106
imp 12543 106
all 12544
imp 12545 106
imp 12546 106
all 12547
imp 12548 106
imp 12549 106
all 12550
imp 12551 106
= 3844 111
imp 12553 113
imp 12554 106
+ 10226 98
= 10289 12556
imp 12557 10295
imp 12558 106
imp 12559 106
all 12560
imp 12561 106
imp 12562 106
all 12563
imp 12564 106
imp 12565 106
all 12566
imp 12567 106
imp 12568 106
all 12569
imp 12570 106
imp 12555 12571
imp 12552 12572
all 12573
all 12574
all 12575
all 12576
all 12577
all 12578
+ 10316 97
+ 10324 94
= 12580 12581
+ 10333 103
+ 10344 101
= 12583 12584
imp 12585 106
imp 12582 12586
imp 12587 106
imp 12588 106
all 12589
imp 12590 106
imp 12591 106
all 12592
imp 12593 106
imp 12594 106
all 12595
imp 12596 106
imp 12597 106
all 12598
imp 12599 106
imp 115 10397
imp 12600 12601
all 12602
all 12603
all 12604
all 12605
all 12606
all 12607
all 12608
+ 145 10243
+ 10404 12610
+ 12611 97
+ 10232 155
+ 10411 12613
+ 12614 94
= 12612 12615
+ 10216 164
+ 10419 12617
+ 12618 12610
+ 12619 103
+ 172 10224
+ 10424 12621
+ 12622 12613
+ 12623 101
= 12620 12624
imp 12625 106
imp 12616 12626
imp 12627 106
imp 12628 106
all 12629
imp 12630 106
imp 12631 106
all 12632
imp 12633 106
imp 12634 106
all 12635
imp 12636 106
imp 12637 106
all 12638
imp 12639 106
+ 12611 95
+ 12614 98
= 12641 12642
+ 12619 77
+ 12623 75
= 12644 12645
imp 12646 106
imp 12643 12647
imp 12648 106
imp 12649 106
all 12650
imp 12651 106
imp 12652 106
all 12653
imp 12654 106
imp 12655 106
all 12656
imp 12657 106
imp 12658 106
all 12659
imp 12660 106
imp 115 12661
imp 12640 12662
all 12663
all 12664
all 12665
all 12666
all 12667
all 12668
all 12669
all 12670
+ 10485 148
+ 12672 97
+ 10493 156
+ 12674 94
= 12673 12675
+ 10501 165
+ 12677 148
+ 12678 103
+ 10506 174
+ 12680 156
+ 12681 101
= 12679 12682
imp 12683 106
imp 12676 12684
imp 12685 106
imp 12686 106
all 12687
imp 12688 106
imp 12689 106
all 12690
imp 12691 106
imp 12692 106
all 12693
imp 12694 106
imp 12695 106
all 12696
imp 12697 106
+ 12672 95
+ 12674 98
= 12699 12700
+ 12678 77
+ 12681 75
= 12702 12703
imp 12704 106
imp 12701 12705
imp 12706 106
imp 12707 106
all 12708
imp 12709 106
imp 12710 106
all 12711
imp 12712 106
imp 12713 106
all 12714
imp 12715 106
imp 12716 106
all 12717
imp 12718 106
imp 115 12719
imp 12698 12720
all 12721
all 12722
all 12723
all 12724
all 12725
all 12726
all 12727
all 12728
all 12729
+ 10559 142
+ 12731 148
+ 12732 97
+ 151 10563
+ 12734 156
+ 12735 94
= 12733 12736
+ 10571 161
+ 12738 165
+ 12739 148
+ 12740 103
+ 169 10576
+ 12742 174
+ 12743 156
+ 12744 101
= 12741 12745
imp 12746 106
imp 12737 12747
imp 12748 106
imp 12749 106
all 12750
imp 12751 106
imp 12752 106
all 12753
imp 12754 106
imp 12755 106
all 12756
imp 12757 106
imp 12758 106
all 12759
imp 12760 106
+ 12732 95
+ 12735 98
= 12762 12763
+ 12740 77
+ 12744 75
= 12765 12766
imp 12767 106
imp 12764 12768
imp 12769 106
imp 12770 106
all 12771
imp 12772 106
imp 12773 106
all 12774
imp 12775 106
imp 12776 106
all 12777
imp 12778 106
imp 12779 106
all 12780
imp 12781 106
imp 115 12782
imp 12761 12783
all 12784
all 12785
all 12786
all 12787
all 12788
all 12789
all 12790
all 12791
all 12792
all 12793
spec 227 94 1796
spec 12794 97 12795
spec 12730 101 12796
spec 12671 103 12797
spec 12609 804 12798
spec 12579 812 12799
spec 12531 822 12800
spec 12481 831 12801
spec 12427 98 12802
spec 12392 95 12803
spec 12331 75 12804
spec 12271 77 12805
+ 12213 98
+ 12215 103
= 12807 12808
+ 12219 75
+ 12222 95
= 12810 12811
imp 12812 106
imp 12809 12813
imp 12814 106
imp 12815 106
all 12816
imp 12817 106
imp 12818 106
all 12819
imp 12820 106
imp 12821 106
all 12822
imp 12823 106
imp 12824 106
all 12825
imp 12826 106
+ 1230 8004
+ 2485 12828
+ 12213 12829
+ 1263 432
+ 2492 12831
+ 12215 12832
= 12830 12833
+ 1239 505
+ 12835 2597
+ 12836 12828
+ 12219 12837
+ 2544 420
+ 12839 2587
+ 12840 12831
+ 12222 12841
= 12838 12842
imp 12843 106
imp 12834 12844
imp 12845 106
imp 12846 106
all 12847
imp 12848 106
imp 12849 106
all 12850
imp 12851 106
imp 12852 106
all 12853
imp 12854 106
imp 12855 106
all 12856
imp 12857 106
imp 12827 12858
+ 12272 103
+ 12274 101
= 12860 12861
+ 12278 95
+ 12281 98
= 12863 12864
imp 12865 106
imp 12862 12866
imp 12867 106
imp 12868 106
all 12869
imp 12870 106
imp 12871 106
all 12872
imp 12873 106
imp 12874 106
all 12875
imp 12876 106
imp 12877 106
all 12878
imp 12879 106
+ 2436 433
+ 12272 12881
+ 2443 421
+ 12274 12883
= 12882 12884
+ 498 1166
+ 12886 433
+ 12278 12887
+ 506 1148
+ 12889 421
+ 12281 12890
= 12888 12891
imp 12892 106
imp 12885 12893
imp 12894 106
imp 12895 106
all 12896
imp 12897 106
imp 12898 106
all 12899
imp 12900 106
imp 12901 106
all 12902
imp 12903 106
imp 12904 106
all 12905
imp 12906 106
imp 12880 12907
all 12908
+ 12332 101
+ 12334 97
= 12910 12911
+ 12338 98
+ 12341 103
= 12913 12914
imp 12915 106
imp 12912 12916
imp 12917 106
imp 12918 106
all 12919
imp 12920 106
imp 12921 106
all 12922
imp 12923 106
imp 12924 106
all 12925
imp 12926 106
imp 12927 106
all 12928
imp 12929 106
+ 2460 494
+ 496 420
+ 12931 12932
+ 12332 12933
+ 2390 514
+ 431 505
+ 12935 12936
+ 12334 12937
= 12934 12938
+ 504 520
+ 1130 523
+ 12940 12941
+ 12942 12932
+ 12338 12943
+ 510 497
* 98 95
+ 2451 12946
+ 12945 12947
+ 12948 12936
+ 12341 12949
= 12944 12950
imp 12951 106
imp 12939 12952
imp 12953 106
imp 12954 106
all 12955
imp 12956 106
imp 12957 106
all 12958
imp 12959 106
imp 12960 106
all 12961
imp 12962 106
imp 12963 106
all 12964
imp 12965 106
imp 12930 12966
all 12967
all 12968
+ 994 507
+ 1002 499
= 12970 12971
+ 1012 517
+ 1021 526
= 12973 12974
imp 12975 106
imp 12972 12976
imp 12977 106
imp 12978 106
all 12979
imp 12980 106
imp 12981 106
all 12982
imp 12983 106
imp 12984 106
all 12985
imp 12986 106
imp 12987 106
all 12988
imp 12989 106
imp 1112 12990
all 12991
all 12992
all 12993
+ 10020 94
+ 10030 144
= 12995 12996
+ 10053 97
= 12431 12998
imp 12999 106
imp 12997 13000
imp 13001 106
imp 13002 106
all 13003
imp 13004 106
imp 13005 106
all 13006
imp 13007 106
imp 13008 106
all 13009
imp 13010 106
imp 13011 106
all 13012
imp 13013 106
+ 493 673
+ 510 505
+ 13015 13016
+ 10020 13017
+ 689 502
+ 496 520
+ 13019 13020
+ 10030 13021
= 13018 13022
+ 519 657
+ 513 494
+ 13024 13025
+ 13026 13016
+ 10041 13027
+ 641 511
+ 501 523
+ 13029 13030
+ 13031 13020
+ 10053 13032
= 13028 13033
imp 13034 106
imp 13023 13035
imp 13036 106
imp 13037 106
all 13038
imp 13039 106
imp 13040 106
all 13041
imp 13042 106
imp 13043 106
all 13044
imp 13045 106
imp 13046 106
all 13047
imp 13048 106
imp 13014 13049
all 13050
all 13051
all 13052
all 13053
+ 10125 144
+ 10133 146
= 13055 13056
imp 13057 12488
imp 13058 106
imp 13059 106
all 13060
imp 13061 106
imp 13062 106
all 13063
imp 13064 106
imp 13065 106
all 13066
imp 13067 106
imp 13068 106
all 13069
imp 13070 106
+ 691 506
+ 10125 13072
+ 674 498
+ 10133 13074
= 13073 13075
+ 643 515
+ 13077 506
+ 10142 13078
+ 658 524
+ 13080 498
+ 10153 13081
= 13079 13082
imp 13083 106
imp 13076 13084
imp 13085 106
imp 13086 106
all 13087
imp 13088 106
imp 13089 106
all 13090
imp 13091 106
imp 13092 106
all 13093
imp 13094 106
imp 13095 106
all 13096
imp 13097 106
imp 13071 13098
all 13099
all 13100
all 13101
all 13102
all 13103
+ 10226 141
= 12532 13105
imp 13106 12538
imp 13107 106
imp 13108 106
all 13109
imp 13110 106
imp 13111 106
all 13112
imp 13113 106
imp 13114 106
all 13115
imp 13116 106
imp 13117 106
all 13118
imp 13119 106
+ 501 639
+ 13121 506
+ 10218 13122
+ 653 494
+ 13124 498
+ 10226 13125
= 13123 13126
+ 510 670
+ 13128 515
+ 13129 506
+ 10235 13130
+ 686 520
+ 13132 524
+ 13133 498
+ 10246 13134
= 13131 13135
imp 13136 106
imp 13127 13137
imp 13138 106
imp 13139 106
all 13140
imp 13141 106
imp 13142 106
all 13143
imp 13144 106
imp 13145 106
all 13146
imp 13147 106
imp 13148 106
all 13149
imp 13150 106
imp 13120 13151
all 13152
all 13153
all 13154
all 13155
all 13156
all 13157
+ 10316 507
+ 10324 499
= 13159 13160
+ 10333 517
+ 10344 526
= 13162 13163
imp 13164 106
imp 13161 13165
imp 13166 106
imp 13167 106
all 13168
imp 13169 106
imp 13170 106
all 13171
imp 13172 106
imp 13173 106
all 13174
imp 13175 106
imp 13176 106
all 13177
imp 13178 106
imp 12600 13179
all 13180
all 13181
all 13182
all 13183
all 13184
all 13185
all 13186
+ 12611 507
+ 12614 499
= 13188 13189
+ 12619 517
+ 12623 526
= 13191 13192
imp 13193 106
imp 13190 13194
imp 13195 106
imp 13196 106
all 13197
imp 13198 106
imp 13199 106
all 13200
imp 13201 106
imp 13202 106
all 13203
imp 13204 106
imp 13205 106
all 13206
imp 13207 106
imp 12640 13208
all 13209
all 13210
all 13211
all 13212
all 13213
all 13214
all 13215
all 13216
+ 12672 507
+ 12674 499
= 13218 13219
+ 12678 517
+ 12681 526
= 13221 13222
imp 13223 106
imp 13220 13224
imp 13225 106
imp 13226 106
all 13227
imp 13228 106
imp 13229 106
all 13230
imp 13231 106
imp 13232 106
all 13233
imp 13234 106
imp 13235 106
all 13236
imp 13237 106
imp 12698 13238
all 13239
all 13240
all 13241
all 13242
all 13243
all 13244
all 13245
all 13246
all 13247
+ 12732 507
+ 12735 499
= 13249 13250
+ 12740 517
+ 12744 526
= 13252 13253
imp 13254 106
imp 13251 13255
imp 13256 106
imp 13257 106
all 13258
imp 13259 106
imp 13260 106
all 13261
imp 13262 106
imp 13263 106
all 13264
imp 13265 106
imp 13266 106
all 13267
imp 13268 106
imp 12761 13269
all 13270
all 13271
all 13272
all 13273
all 13274
all 13275
all 13276
all 13277
all 13278
all 13279
spec 757 94 1796
spec 13280 97 13281
spec 13248 101 13282
spec 13217 103 13283
spec 13187 78 13284
spec 13158 17 13285
spec 13104 5 13286
spec 13054 1 13287
spec 12994 94 13288
spec 12969 97 13289
spec 12909 101 13290
spec 12859 103 13291
* 141 141
+ 13293 173
+ 13294 9359
+ 13295 75
* 146 141
+ 13297 142
+ 13298 9354
+ 13299 95
= 13296 13300
* 144 141
+ 13302 646
+ 9497 13303
+ 13304 9359
+ 13305 78
* 94 141
+ 13307 164
+ 9501 13308
+ 13309 9354
+ 13310 77
= 13306 13311
imp 13312 106
imp 13301 13313
imp 13314 106
imp 13315 106
all 13316
imp 13317 106
imp 13318 106
all 13319
imp 13320 106
imp 13321 106
all 13322
imp 13323 106
spec 212 94 1796
* 146 146
* 144 144
+ 13326 13327
+ 13328 679
+ 13329 77
* 144 146
+ 13331 10044
+ 13332 696
+ 13333 75
= 13330 13334
* 94 146
* 97 144
+ 13336 13337
+ 156 13338
+ 13339 679
+ 13340 17
* 97 146
* 94 144
+ 13342 13343
+ 148 13344
+ 13345 696
+ 13346 78
= 13341 13347
imp 13348 106
imp 13335 13349
imp 13350 106
imp 13351 106
all 13352
imp 13353 106
imp 13354 106
all 13355
imp 13356 106
spec 13322 97 1796
+ 13327 759
+ 789 695
+ 13359 13360
+ 13361 78
+ 13343 9986
+ 760 664
+ 13363 13364
+ 13365 77
= 13362 13366
+ 9996 678
+ 13337 779
+ 13368 13369
+ 13370 13360
+ 13371 5
+ 768 155
* 101 144
+ 13374 767
+ 13373 13375
+ 13376 13364
+ 13377 17
= 13372 13378
imp 13379 106
imp 13367 13380
imp 13381 106
imp 13382 106
all 13383
imp 13384 106
spec 13355 101 1796
spec 13383 103 1796
mp 797 13387 1796
intro 13388
mp 13385 13386 13389
intro 13390
mp 13357 13358 13391
intro 13392
mp 13324 13325 13393
intro 13394
mp 214 13292 13395
mp 12212 12806 13396
mp 836 13397 1796
intro 13398
mp 836 1796 1796
intro 13400
intro 13401
mp 838 1796 13402
intro 13403
dne 13404
mp 836 13399 13405
intro 13406
mp 797 1796 1796
intro 13408
intro 13409
mp 838 1796 13410
intro 13411
dne 13412
mp 797 13407 13413
intro 13414
mp 839 13415 1796
mp 193 1796 13416
intro 13417
gen 13418
mp 841 1796 13419
intro 13420
dne 13421
mp 12191 1796 13422
intro 13423
gen 13424
mp 844 1796 13425
intro 13426
dne 13427
mp 12171 1796 13428
intro 13429
gen 13430
mp 847 1796 13431
intro 13432
dne 13433
mp 12153 1796 13434
intro 13435
gen 13436
mp 850 1796 13437
intro 13438
dne 13439
intro 13440
gen 13441
gen 13442
gen 13443
gen 13444
gen 13445
gen 13446
gen 13447
gen 13448
mp 881 12136 13449
intro 13450
+ 12213 10083
+ 12215 10079
= 13452 13453
+ 12219 10094
+ 12222 10089
= 13455 13456
imp 13457 106
imp 13454 13458
imp 13459 106
imp 13460 106
all 13461
imp 13462 106
imp 13463 106
all 13464
imp 13465 106
imp 13466 106
all 13467
imp 13468 106
imp 13469 106
all 13470
imp 13471 106
+ 12272 10179
+ 12274 10177
= 13473 13474
+ 12278 10186
+ 12281 10183
= 13476 13477
imp 13478 106
imp 13475 13479
imp 13480 106
imp 13481 106
all 13482
imp 13483 106
imp 13484 106
all 13485
imp 13486 106
imp 13487 106
all 13488
imp 13489 106
imp 13490 106
all 13491
imp 13492 106
+ 12332 10272
+ 12334 10270
= 13494 13495
+ 12338 10283
+ 12341 10278
= 13497 13498
imp 13499 106
imp 13496 13500
imp 13501 106
imp 13502 106
all 13503
imp 13504 106
imp 13505 106
all 13506
imp 13507 106
imp 13508 106
all 13509
imp 13510 106
imp 13511 106
all 13512
imp 13513 106
+ 1298 1309
+ 13515 7284
* 884 13516
+ 13517 1018
+ 13518 9601
+ 13519 10272
* 888 13516
+ 13521 989
+ 13522 9596
+ 13523 10270
= 13520 13524
* 887 13516
+ 13526 152
+ 10029 13527
+ 13528 9601
+ 13529 10283
* 139 13516
+ 13531 1009
+ 10019 13532
+ 13533 9596
+ 13534 10278
= 13530 13535
imp 13536 106
imp 13525 13537
imp 13538 106
imp 13539 106
all 13540
imp 13541 106
imp 13542 106
all 13543
imp 13544 106
imp 13545 106
all 13546
imp 13547 106
+ 7931 7626
spec 10014 13549 1796
+ 1311 7274
* 888 13551
+ 1302 7931
* 887 13553
+ 13552 13554
+ 13555 171
+ 13556 10179
* 887 13551
* 888 13553
+ 13558 13559
+ 13560 162
+ 13561 10177
= 13557 13562
* 139 13551
* 141 13553
+ 13564 13565
+ 1001 13566
+ 13567 171
+ 13568 10186
* 141 13551
* 139 13553
+ 13570 13571
+ 993 13572
+ 13573 162
+ 13574 10183
= 13569 13575
imp 13576 106
imp 13563 13577
imp 13578 106
imp 13579 106
all 13580
imp 13581 106
imp 13582 106
all 13583
imp 13584 106
+ 7274 7562
spec 13546 13586 1796
+ 1310 7254
+ 13588 7628
* 887 13589
+ 7251 7250
+ 7284 13591
* 139 13592
+ 13590 13593
+ 8051 8017
+ 816 8014
+ 13595 13596
+ 13597 7628
* 146 13598
+ 13599 161
+ 13594 13600
+ 13601 10083
* 139 13589
* 887 13592
+ 13603 13604
* 141 13598
+ 13606 147
+ 13605 13607
+ 13608 10079
= 13602 13609
* 887 13598
+ 13611 170
* 141 13589
* 146 13592
+ 13613 13614
+ 13612 13615
+ 13616 13600
+ 13617 10094
* 139 13598
+ 13619 1000
* 146 13589
* 141 13592
+ 13621 13622
+ 13620 13623
+ 13624 13607
+ 13625 10089
= 13618 13626
imp 13627 106
imp 13610 13628
imp 13629 106
imp 13630 106
all 13631
imp 13632 106
+ 9199 9220
+ 13634 7626
spec 13583 13635 1796
* 139 13549
* 141 13586
+ 13637 13638
* 144 13635
+ 8045 8603
+ 13641 7562
* 146 13642
+ 13640 13643
+ 13639 13644
+ 13645 507
* 141 13549
* 139 13586
+ 13647 13648
* 146 13635
* 144 13642
+ 13650 13651
+ 13649 13652
+ 13653 499
= 13646 13654
* 139 13635
* 141 13642
+ 13656 13657
* 146 13549
* 144 13586
+ 13659 13660
+ 13658 13661
+ 13662 13644
+ 13663 517
* 141 13635
* 139 13642
+ 13665 13666
* 144 13549
* 146 13586
+ 13668 13669
+ 13667 13670
+ 13671 13652
+ 13672 526
= 13664 13673
imp 13674 106
imp 13655 13675
imp 13676 106
spec 13631 13642 1796
* 149 98
* 157 95
+ 13679 13680
* 176 75
* 167 77
+ 13682 13683
+ 13681 13684
+ 13685 507
* 157 98
* 149 95
+ 13687 13688
* 167 75
* 176 77
+ 13690 13691
+ 13689 13692
+ 13693 499
= 13686 13694
* 149 75
* 157 77
+ 13696 13697
* 167 98
* 176 95
+ 13699 13700
+ 13698 13701
+ 13702 13684
+ 13703 517
* 157 75
* 149 77
+ 13705 13706
* 176 98
* 167 95
+ 13708 13709
+ 13707 13710
+ 13711 13692
+ 13712 526
= 13704 13713
imp 13714 106
imp 13695 13715
imp 13716 106
+ 13645 13693
+ 13653 13685
= 13718 13719
+ 13663 13712
+ 13672 13703
= 13721 13722
imp 13723 106
imp 13720 13724
imp 13725 106
+ 8058 8605
+ 13727 13591
* 141 13728
+ 13599 13729
+ 13594 13730
+ 687 1017
+ 142 154
+ 13732 13733
* 13734 103
+ 10940 140
+ 173 169
+ 13736 13737
* 13738 98
+ 13735 13739
+ 1009 160
+ 670 163
+ 13741 13742
+ 13743 13737
* 13744 95
+ 152 991
+ 642 151
+ 13746 13747
+ 13748 13733
* 13749 75
+ 13745 13750
+ 13740 13751
+ 13731 13752
* 146 13728
+ 13606 13754
+ 13605 13755
* 13738 103
* 13734 98
+ 13757 13758
* 13749 95
* 13744 75
+ 13760 13761
+ 13759 13762
+ 13756 13763
= 13753 13764
* 139 13728
+ 13611 13766
+ 13767 13615
+ 13768 13730
* 13734 95
* 13738 75
+ 13770 13771
* 13749 103
* 13744 98
+ 13773 13774
+ 13772 13775
+ 13776 13751
+ 13769 13777
* 887 13728
+ 13619 13779
+ 13780 13623
+ 13781 13755
* 13738 95
* 13734 75
+ 13783 13784
* 13744 103
* 13749 98
+ 13786 13787
+ 13785 13788
+ 13789 13762
+ 13782 13790
= 13778 13791
imp 13792 106
imp 13765 13793
imp 13794 106
+ 13763 10083
+ 13752 10079
= 13796 13797
+ 13790 1
+ 13777 10089
= 13799 13800
imp 13801 106
imp 13798 13802
imp 13803 106
+ 13731 10083
+ 13756 10079
= 13805 13806
+ 13769 1
+ 13782 10089
= 13808 13809
imp 13810 106
imp 13807 13811
imp 13812 106
imp 13804 13813
imp 13795 13814
+ 8312 8051
+ 13816 817
+ 13817 7274
* 141 13818
+ 7283 8540
+ 13820 826
+ 13821 7931
* 139 13822
+ 13819 13823
+ 13555 13824
+ 10994 143
* 13826 101
+ 10999 153
* 13828 103
+ 13827 13829
+ 1010 671
+ 13831 153
* 13832 98
+ 1019 688
+ 13834 143
* 13835 95
+ 13833 13836
+ 13830 13837
+ 13825 13838
* 139 13818
* 141 13822
+ 13840 13841
+ 13560 13842
* 13828 101
* 13826 103
+ 13844 13845
* 13835 98
* 13832 95
+ 13847 13848
+ 13846 13849
+ 13843 13850
= 13839 13851
* 888 13818
* 887 13822
+ 13853 13854
+ 13855 13566
+ 13856 13824
* 13826 98
* 13828 95
+ 13858 13859
* 13835 101
* 13832 103
+ 13861 13862
+ 13860 13863
+ 13864 13837
+ 13857 13865
* 887 13818
* 888 13822
+ 13867 13868
+ 13869 13572
+ 13870 13842
* 13828 98
* 13826 95
+ 13872 13873
* 13832 101
* 13835 103
+ 13875 13876
+ 13874 13877
+ 13878 13849
+ 13871 13879
= 13866 13880
imp 13881 106
imp 13852 13882
imp 13883 106
+ 13850 10179
+ 13838 10177
= 13885 13886
+ 13879 1
+ 13865 5
= 13888 13889
imp 13890 106
imp 13887 13891
imp 13892 106
+ 13825 10179
+ 13843 10177
= 13894 13895
+ 13857 1
+ 13871 5
= 13897 13898
imp 13899 106
imp 13896 13900
imp 13901 106
imp 13893 13902
imp 13884 13903
all 13904
+ 1330 1326
+ 13906 13588
* 888 13907
+ 13517 13908
+ 1317 8312
+ 13910 2667
+ 13911 7284
* 139 13912
* 95 98
+ 1301 13914
+ 13915 2657
+ 13916 13588
* 887 13917
+ 13913 13918
+ 13909 13919
+ 11047 11060
+ 13921 13736
* 13922 97
+ 11042 10998
+ 13924 13732
* 13925 101
+ 13923 13926
+ 11053 1008
+ 11055 669
+ 13928 13929
+ 13930 13732
* 13931 103
+ 10993 996
+ 654 10992
+ 13933 13934
+ 13935 13736
* 13936 98
+ 13932 13937
+ 13927 13938
+ 13920 13939
* 884 13907
+ 13521 13941
* 887 13912
* 139 13917
+ 13943 13944
+ 13942 13945
* 13925 97
* 13922 101
+ 13947 13948
* 13936 103
* 13931 98
+ 13950 13951
+ 13949 13952
+ 13946 13953
= 13940 13954
* 884 13912
* 888 13917
+ 13956 13957
* 139 13907
+ 13526 13959
+ 13958 13960
+ 13961 13919
* 13922 103
* 13925 98
+ 13963 13964
* 13936 97
* 13931 101
+ 13966 13967
+ 13965 13968
+ 13969 13938
+ 13962 13970
* 888 13912
* 884 13917
+ 13972 13973
* 887 13907
+ 13531 13975
+ 13974 13976
+ 13977 13945
* 13925 103
* 13922 98
+ 13979 13980
* 13931 97
* 13936 101
+ 13982 13983
+ 13981 13984
+ 13985 13952
+ 13978 13986
= 13971 13987
imp 13988 106
imp 13955 13989
imp 13990 106
+ 13953 17
+ 13939 10270
= 13992 13993
+ 13986 1
+ 13970 5
= 13995 13996
imp 13997 106
imp 13994 13998
imp 13999 106
+ 13920 17
+ 13946 10270
= 14001 14002
+ 13962 1
+ 13978 5
= 14004 14005
imp 14006 106
imp 14003 14007
imp 14008 106
imp 14000 14009
imp 13991 14010
all 14011
all 14012
* 882 1303
* 884 1312
+ 14014 14015
* 887 1323
* 888 1333
+ 14017 14018
+ 14016 14019
* 11109 94
* 11113 97
+ 14021 14022
* 11128 101
* 11121 103
+ 14024 14025
+ 14023 14026
+ 14020 14027
* 884 1303
* 882 1312
+ 14029 14030
* 888 1323
* 887 1333
+ 14032 14033
+ 14031 14034
* 11113 94
* 11109 97
+ 14036 14037
* 11121 101
* 11128 103
+ 14039 14040
+ 14038 14041
+ 14035 14042
= 14028 14043
* 882 1323
* 884 1333
+ 14045 14046
* 888 1303
* 887 1312
+ 14048 14049
+ 14047 14050
+ 14051 14019
* 11109 101
* 11113 103
+ 14053 14054
* 11121 94
* 11128 97
+ 14056 14057
+ 14055 14058
+ 14059 14026
+ 14052 14060
* 884 1323
* 882 1333
+ 14062 14063
* 887 1303
* 888 1312
+ 14065 14066
+ 14064 14067
+ 14068 14034
* 11113 101
* 11109 103
+ 14070 14071
* 11128 94
* 11121 97
+ 14073 14074
+ 14072 14075
+ 14076 14041
+ 14069 14077
= 14061 14078
imp 14079 106
imp 14044 14080
imp 14081 106
+ 14042 17
+ 14027 78
= 14083 14084
+ 14077 1
+ 14060 5
= 14086 14087
imp 14088 106
imp 14085 14089
imp 14090 106
+ 14020 17
+ 14035 78
= 14092 14093
+ 14052 1
+ 14069 5
= 14095 14096
imp 14097 106
imp 14094 14098
imp 14099 106
imp 14091 14100
imp 14082 14101
all 14102
all 14103
all 14104
* 103 144
+ 14106 1297
+ 14107 13906
* 2034 14108
+ 1260 788
+ 14110 13515
* 882 14111
+ 14109 14112
+ 780 1316
+ 14114 2776
+ 14115 13906
* 888 14116
+ 1307 762
+ 14118 2765
+ 14119 13515
* 884 14120
+ 14117 14121
+ 14113 14122
* 882 103
+ 14124 11175
+ 14125 13924
* 14126 144
* 2034 103
+ 14128 11111
+ 14129 13921
* 14130 94
+ 14127 14131
+ 11170 11123
* 884 103
+ 14134 11125
+ 14133 14135
+ 14136 13921
* 14137 97
+ 11107 11187
* 888 103
+ 14140 11106
+ 14139 14141
+ 14142 13924
* 14143 101
+ 14138 14144
+ 14132 14145
+ 14123 14146
* 882 14108
* 2034 14111
+ 14148 14149
* 884 14116
* 888 14120
+ 14151 14152
+ 14150 14153
* 14130 144
* 14126 94
+ 14155 14156
* 14143 97
* 14137 101
+ 14158 14159
+ 14157 14160
+ 14154 14161
= 14147 14162
* 2034 14116
* 882 14120
+ 14164 14165
* 884 14108
* 888 14111
+ 14167 14168
+ 14166 14169
+ 14170 14122
+ 14171 77
* 882 14116
* 2034 14120
+ 14173 14174
* 888 14108
* 884 14111
+ 14176 14177
+ 14175 14178
+ 14179 14153
* 14130 97
* 14126 101
+ 14181 14182
* 14137 144
* 14143 94
+ 14184 14185
+ 14183 14186
+ 14187 14160
+ 14180 14188
= 14172 14189
imp 14190 106
imp 14163 14191
imp 14192 106
+ 14161 17
+ 14146 78
= 14194 14195
+ 14188 1
= 14197 84
imp 14198 106
imp 14196 14199
imp 14200 106
+ 14123 17
+ 14154 78
= 14202 14203
+ 14171 1
+ 14180 5
= 14205 14206
imp 14207 106
imp 14204 14208
imp 14209 106
imp 14201 14210
imp 14193 14211
all 14212
all 14213
all 14214
all 14215
* 101 146
+ 14217 14106
+ 14218 1308
* 2096 14219
+ 2595 13374
+ 14221 1299
* 2034 14222
+ 14220 14223
+ 781 1251
+ 14225 1308
* 884 14226
+ 790 1261
+ 14228 1299
* 882 14229
+ 14227 14230
+ 14224 14231
* 2034 101
* 2096 103
+ 14233 14234
+ 14235 11112
* 14236 146
* 2096 101
+ 14238 14128
+ 14239 11108
* 14240 144
+ 14237 14241
* 882 101
+ 14243 14134
+ 11236 14244
+ 14245 11108
* 14246 94
* 884 101
+ 14248 14124
+ 11232 14249
+ 14250 11112
* 14251 97
+ 14247 14252
+ 14242 14253
+ 14232 14254
* 2034 14219
* 2096 14222
+ 14256 14257
* 882 14226
* 884 14229
+ 14259 14260
+ 14258 14261
* 14240 146
* 14236 144
+ 14263 14264
* 14251 94
* 14246 97
+ 14266 14267
+ 14265 14268
+ 14262 14269
= 14255 14270
* 2096 14226
* 2034 14229
+ 14272 14273
* 882 14219
* 884 14222
+ 14275 14276
+ 14274 14277
+ 14278 14231
+ 14279 77
* 2034 14226
* 2096 14229
+ 14281 14282
* 884 14219
* 882 14222
+ 14284 14285
+ 14283 14286
+ 14287 14261
+ 14288 75
= 14280 14289
imp 14290 106
imp 14271 14291
imp 14292 106
+ 14269 17
+ 14254 78
= 14294 14295
imp 14296 113
imp 14297 106
+ 14232 17
+ 14262 78
= 14299 14300
+ 14279 1
+ 14288 5
= 14302 14303
imp 14304 106
imp 14301 14305
imp 14306 106
imp 14298 14307
imp 14293 14308
all 14309
all 14310
all 14311
all 14312
all 14313
* 97 141
+ 14315 14217
+ 14316 14110
* 2158 14317
+ 2553 13342
+ 14319 14107
* 2096 14320
+ 14318 14321
+ 13369 2586
+ 14323 14110
* 882 14324
+ 13375 2596
+ 14326 14107
* 2034 14327
+ 14325 14328
+ 14322 14329
+ 14330 95
* 2096 14317
* 2158 14320
+ 14332 14333
* 2034 14324
* 882 14327
+ 14335 14336
+ 14334 14337
* 2158 97
+ 14339 14238
+ 14340 14125
* 14341 141
* 2096 97
* 2158 101
+ 14343 14344
+ 14345 14129
* 14346 146
+ 14342 14347
+ 14234 11292
* 882 97
+ 14350 14233
+ 14349 14351
+ 14352 14129
* 14353 144
+ 11791 11235
* 2034 97
+ 14356 14243
+ 14355 14357
+ 14358 14125
* 14359 94
+ 14354 14360
+ 14348 14361
+ 14338 14362
= 14331 14363
* 2158 14324
* 2096 14327
+ 14365 14366
* 2034 14317
* 882 14320
+ 14368 14369
+ 14367 14370
+ 14371 14329
+ 14372 77
* 2096 14324
* 2158 14327
+ 14374 14375
* 882 14317
* 2034 14320
+ 14377 14378
+ 14376 14379
+ 14380 14337
+ 14381 75
= 14373 14382
imp 14383 106
imp 14364 14384
imp 14385 106
+ 14362 17
= 14387 111
imp 14388 113
imp 14389 106
+ 14330 17
+ 14338 78
= 14391 14392
+ 14372 1
+ 14381 5
= 14394 14395
imp 14396 106
imp 14393 14397
imp 14398 106
imp 14390 14399
imp 14386 14400
all 14401
all 14402
all 14403
all 14404
all 14405
all 14406
* 94 139
+ 14408 14315
+ 14409 14221
* 2220 14410
+ 2509 13307
+ 14412 14218
* 2158 14413
+ 14411 14414
+ 13338 2545
+ 14416 14221
* 2034 14417
+ 13344 2554
+ 14419 14218
* 2096 14420
+ 14418 14421
+ 14415 14422
+ 14423 95
* 2158 14410
* 2220 14413
+ 14425 14426
* 2096 14417
* 2034 14420
+ 14428 14429
+ 14427 14430
+ 14431 98
= 14424 14432
* 2220 14417
* 2158 14420
+ 14434 14435
* 2096 14410
* 2034 14413
+ 14437 14438
+ 14436 14439
+ 14440 14422
+ 14441 77
* 2158 14417
* 2220 14420
+ 14443 14444
* 2034 14410
* 2096 14413
+ 14446 14447
+ 14445 14448
+ 14449 14430
+ 14450 75
= 14442 14451
imp 14452 106
imp 14433 14453
imp 14454 106
+ 14423 17
+ 14431 78
= 14456 14457
+ 14441 1
+ 14450 5
= 14459 14460
imp 14461 106
imp 14458 14462
imp 14463 106
imp 115 14464
imp 14455 14465
all 14466
all 14467
all 14468
all 14469
all 14470
all 14471
all 14472
* 144 887
+ 14474 14408
+ 14475 14319
* 3102 14476
* 144 139
+ 2457 14478
+ 14479 14316
* 2220 14480
+ 14477 14481
+ 13302 13336
+ 14483 2500
+ 14484 14319
* 2096 14485
+ 13307 13331
+ 14487 2510
+ 14488 14316
* 2158 14489
+ 14486 14490
+ 14482 14491
+ 14492 95
* 2220 14476
* 3102 14480
+ 14494 14495
* 2158 14485
* 2096 14489
+ 14497 14498
+ 14496 14499
+ 14500 98
= 14493 14501
* 3102 14485
* 2220 14489
+ 14503 14504
* 2158 14476
* 2096 14480
+ 14506 14507
+ 14505 14508
+ 14509 14491
+ 14510 77
= 14511 104
imp 14512 106
imp 14502 14513
imp 14514 106
+ 14492 17
+ 14500 78
= 14516 14517
+ 14510 1
= 14519 120
imp 14520 106
imp 14518 14521
imp 14522 106
imp 115 14523
imp 14515 14524
all 14525
all 14526
all 14527
all 14528
all 14529
all 14530
all 14531
all 14532
* 146 888
+ 14534 14474
+ 14535 14412
* 3153 14536
* 146 887
+ 2405 14538
+ 14539 14409
* 3102 14540
+ 14537 14541
* 146 139
+ 14543 13302
+ 14544 2449
+ 14545 14412
* 2158 14546
+ 14478 13297
+ 14548 2458
+ 14549 14409
* 2220 14550
+ 14547 14551
+ 14542 14552
+ 14553 95
* 3102 14536
* 3153 14540
+ 14555 14556
* 2220 14546
* 2158 14550
+ 14558 14559
+ 14557 14560
+ 14561 98
= 14554 14562
imp 14563 107
imp 14564 106
+ 14553 17
+ 14561 78
= 14566 14567
imp 14568 122
imp 14569 106
imp 115 14570
imp 14565 14571
all 14572
all 14573
all 14574
all 14575
all 14576
all 14577
all 14578
all 14579
all 14580
* 141 884
+ 14582 14534
+ 14583 14479
* 3188 14584
* 141 888
+ 2352 14586
+ 14587 14475
* 3153 14588
+ 14585 14589
* 141 887
+ 14591 14543
+ 14592 2397
+ 14593 14479
* 2220 14594
* 141 139
+ 14538 14596
+ 14597 2406
+ 14598 14475
* 3102 14599
+ 14595 14600
+ 14590 14601
+ 14602 95
= 14603 99
imp 14604 107
imp 14605 106
+ 14602 17
= 14607 117
imp 14608 122
imp 14609 106
imp 115 14610
imp 14606 14611
all 14612
all 14613
all 14614
all 14615
all 14616
all 14617
all 14618
all 14619
all 14620
all 14621
spec 137 13645 1796
spec 14622 13653 14623
spec 14581 13663 14624
spec 14533 13672 14625
spec 14473 13685 14626
spec 14407 13693 14627
spec 14314 13703 14628
spec 14216 13712 14629
spec 14105 499 14630
spec 14013 507 14631
spec 13905 526 14632
spec 13815 517 14633
+ 13685 13653
+ 13693 13645
= 14635 14636
+ 13703 13672
+ 13712 13663
= 14638 14639
imp 14640 106
imp 14637 14641
imp 14642 106
+ 13763 13756
+ 13752 13731
= 14644 14645
+ 13777 13769
= 13799 14647
imp 14648 106
imp 14646 14649
imp 14650 106
+ 1 13790
= 13778 14652
imp 14653 106
imp 13765 14654
imp 14655 106
imp 14651 14656
+ 13850 13843
+ 13838 13825
= 14658 14659
imp 14660 13891
imp 14661 106
+ 5 13865
+ 1 13879
= 14663 14664
imp 14665 106
imp 13852 14666
imp 14667 106
imp 14662 14668
all 14669
+ 13939 13920
= 13992 14671
imp 14672 13998
imp 14673 106
+ 17 13953
= 13940 14675
+ 5 13970
+ 1 13986
= 14677 14678
imp 14679 106
imp 14676 14680
imp 14681 106
imp 14674 14682
all 14683
all 14684
+ 78 14027
+ 17 14042
= 14686 14687
+ 5 14060
+ 1 14077
= 14689 14690
imp 14691 106
imp 14688 14692
imp 14693 106
imp 14091 14694
all 14695
all 14696
all 14697
+ 78 14146
+ 17 14161
= 14699 14700
+ 1 14188
= 240 14702
imp 14703 106
imp 14701 14704
imp 14705 106
imp 14201 14706
all 14707
all 14708
all 14709
all 14710
+ 78 14254
+ 17 14269
= 14712 14713
imp 14714 243
imp 14715 106
imp 14298 14716
all 14717
all 14718
all 14719
all 14720
all 14721
+ 17 14362
= 237 14723
imp 14724 243
imp 14725 106
imp 14390 14726
all 14727
all 14728
all 14729
all 14730
all 14731
all 14732
spec 253 13685 1796
spec 14733 13693 14734
spec 14722 13703 14735
spec 14711 13712 14736
spec 14698 13645 14737
spec 14685 13653 14738
spec 14670 13663 14739
spec 14657 13672 14740
* 13744 1
+ 13760 14742
+ 13759 14743
+ 7278 57
+ 13588 14745
* 139 14746
+ 7251 46
+ 7284 14748
* 887 14749
+ 14747 14750
+ 8051 291
+ 14752 13596
+ 14753 14745
* 141 14754
+ 7253 289
+ 14756 8605
+ 14757 14748
* 146 14758
+ 14755 14759
+ 14751 14760
+ 14744 14761
* 13749 1
+ 13745 14763
+ 13740 14764
* 887 14746
* 139 14749
+ 14766 14767
* 146 14754
* 141 14758
+ 14769 14770
+ 14768 14771
+ 14765 14772
= 14762 14773
* 13734 1
+ 13783 14775
+ 14776 13788
+ 14777 14743
* 139 14754
* 887 14758
+ 14779 14780
* 146 14746
* 141 14749
+ 14782 14783
+ 14781 14784
+ 14785 14760
+ 14778 14786
* 13738 1
+ 13770 14788
+ 14789 13775
+ 14790 14764
* 887 14754
* 139 14758
+ 14792 14793
* 141 14746
* 146 14749
+ 14795 14796
+ 14794 14797
+ 14798 14771
+ 14791 14799
= 14787 14800
imp 14801 106
imp 14774 14802
imp 14803 106
* 13835 5
* 13832 1
+ 14805 14806
+ 13846 14807
+ 1311 292
* 887 14809
+ 1302 282
* 888 14811
+ 14810 14812
+ 290 817
+ 14814 292
* 139 14815
+ 280 826
+ 14817 282
* 141 14818
+ 14816 14819
+ 14813 14820
+ 14808 14821
* 13832 5
* 13835 1
+ 14823 14824
+ 13830 14825
* 888 14809
* 887 14811
+ 14827 14828
* 141 14815
* 139 14818
+ 14830 14831
+ 14829 14832
+ 14826 14833
= 14822 14834
* 13828 5
* 13826 1
+ 14836 14837
+ 14838 13877
+ 14839 14807
* 887 14815
* 888 14818
+ 14841 14842
* 141 14809
* 139 14811
+ 14844 14845
+ 14843 14846
+ 14847 14820
+ 14840 14848
* 13826 5
* 13828 1
+ 14850 14851
+ 14852 13863
+ 14853 14825
* 888 14815
* 887 14818
+ 14855 14856
* 139 14809
* 141 14811
+ 14858 14859
+ 14857 14860
+ 14861 14832
+ 14854 14862
= 14849 14863
imp 14864 106
imp 14835 14865
imp 14866 106
all 14867
* 13922 17
+ 13947 14869
* 13936 5
* 13931 1
+ 14871 14872
+ 14870 14873
+ 1298 454
+ 281 289
+ 14875 14876
* 888 14877
+ 1330 435
+ 278 291
+ 14879 14880
* 884 14881
+ 14878 14882
+ 309 279
* 78 17
+ 1320 14885
+ 14884 14886
+ 14887 14876
* 887 14888
+ 288 319
+ 807 450
+ 14890 14891
+ 14892 14880
* 139 14893
+ 14889 14894
+ 14883 14895
+ 14874 14896
* 13925 17
+ 13923 14898
* 13931 5
* 13936 1
+ 14900 14901
+ 14899 14902
* 884 14877
* 888 14881
+ 14904 14905
* 139 14888
* 887 14893
+ 14907 14908
+ 14906 14909
+ 14903 14910
= 14897 14911
* 13925 5
* 13922 1
+ 14913 14914
* 13936 17
+ 13982 14916
+ 14915 14917
+ 14918 14873
* 888 14888
* 884 14893
+ 14920 14921
* 139 14877
* 887 14881
+ 14923 14924
+ 14922 14925
+ 14926 14895
+ 14919 14927
* 13922 5
* 13925 1
+ 14929 14930
* 13931 17
+ 13966 14932
+ 14931 14933
+ 14934 14902
* 884 14888
* 888 14893
+ 14936 14937
* 887 14877
* 139 14881
+ 14939 14940
+ 14938 14941
+ 14942 14909
+ 14935 14943
= 14928 14944
imp 14945 106
imp 14912 14946
imp 14947 106
all 14948
all 14949
* 11113 78
* 11109 17
+ 14951 14952
* 11121 5
* 11128 1
+ 14954 14955
+ 14953 14956
* 884 530
* 882 532
+ 14958 14959
* 888 536
* 887 539
+ 14961 14962
+ 14960 14963
+ 14957 14964
* 11109 78
* 11113 17
+ 14966 14967
* 11128 5
* 11121 1
+ 14969 14970
+ 14968 14971
* 882 530
* 884 532
+ 14973 14974
* 887 536
* 888 539
+ 14976 14977
+ 14975 14978
+ 14972 14979
= 14965 14980
* 11113 5
* 11109 1
+ 14982 14983
* 11128 78
* 11121 17
+ 14985 14986
+ 14984 14987
+ 14988 14956
* 884 536
* 882 539
+ 14990 14991
* 887 530
* 888 532
+ 14993 14994
+ 14992 14995
+ 14996 14963
+ 14989 14997
* 11109 5
* 11113 1
+ 14999 15000
* 11121 78
* 11128 17
+ 15002 15003
+ 15001 15004
+ 15005 14971
* 882 536
* 884 539
+ 15007 15008
* 888 530
* 887 532
+ 15010 15011
+ 15009 15012
+ 15013 14978
+ 15006 15014
= 14998 15015
imp 15016 106
imp 14981 15017
imp 15018 106
all 15019
all 15020
all 15021
+ 11047 11053
+ 14129 15023
* 15024 78
+ 11042 10993
+ 14125 15026
* 15027 17
+ 15025 15028
+ 11107 11181
+ 15030 14141
+ 15031 15026
* 15032 5
+ 11170 11116
+ 15034 14135
+ 15035 15023
* 15036 1
+ 15033 15037
+ 15029 15038
+ 680 423
+ 278 319
+ 15040 15041
* 882 15042
+ 434 698
+ 309 289
+ 15044 15045
* 2034 15046
+ 15043 15047
+ 663 310
+ 422 450
+ 15049 15050
+ 15051 15041
* 884 15052
+ 318 649
+ 453 435
+ 15054 15055
+ 15056 15045
* 888 15057
+ 15053 15058
+ 15048 15059
+ 15039 15060
* 15027 78
* 15024 17
+ 15062 15063
* 15036 5
* 15032 1
+ 15065 15066
+ 15064 15067
* 2034 15042
* 882 15046
+ 15069 15070
* 888 15052
* 884 15057
+ 15072 15073
+ 15071 15074
+ 15068 15075
= 15061 15076
* 15024 5
* 15027 1
+ 15078 15079
* 15036 78
* 15032 17
+ 15081 15082
+ 15080 15083
+ 15084 15038
* 882 15052
* 2034 15057
+ 15086 15087
* 888 15042
* 884 15046
+ 15089 15090
+ 15088 15091
+ 15092 15059
+ 15085 15093
* 15027 5
* 15024 1
+ 15095 15096
* 15032 78
* 15036 17
+ 15098 15099
+ 15097 15100
+ 15101 15067
* 2034 15052
* 882 15057
+ 15103 15104
* 884 15042
* 888 15046
+ 15106 15107
+ 15105 15108
+ 15109 15074
+ 15102 15110
= 15094 15111
imp 15112 106
imp 15077 15113
imp 15114 106
all 15115
all 15116
all 15117
all 15118
+ 14239 11117
* 15120 78
+ 14235 11124
* 15122 17
+ 15121 15123
+ 11241 14249
+ 15125 11124
* 15126 5
+ 11246 14244
+ 15128 11117
* 15129 1
+ 15127 15130
+ 15124 15131
+ 699 280
* 2034 15133
+ 682 290
* 2096 15135
+ 15134 15136
+ 650 451
+ 15138 280
* 882 15139
+ 665 455
+ 15141 290
* 884 15142
+ 15140 15143
+ 15137 15144
+ 15132 15145
* 15122 78
* 15120 17
+ 15147 15148
* 15129 5
* 15126 1
+ 15150 15151
+ 15149 15152
* 2096 15133
* 2034 15135
+ 15154 15155
* 884 15139
* 882 15142
+ 15157 15158
+ 15156 15159
+ 15153 15160
= 15146 15161
* 15120 5
* 15122 1
+ 15163 15164
* 15129 78
* 15126 17
+ 15166 15167
+ 15165 15168
+ 15169 15131
* 2034 15139
* 2096 15142
+ 15171 15172
* 884 15133
* 882 15135
+ 15174 15175
+ 15173 15176
+ 15177 15144
+ 15170 15178
* 15122 5
* 15120 1
+ 15180 15181
* 15126 78
* 15129 17
+ 15183 15184
+ 15182 15185
+ 15186 15152
* 2096 15139
* 2034 15142
+ 15188 15189
* 882 15133
* 884 15135
+ 15191 15192
+ 15190 15193
+ 15194 15159
+ 15187 15195
= 15179 15196
imp 15197 106
imp 15162 15198
imp 15199 106
all 15200
all 15201
all 15202
all 15203
all 15204
+ 14339 11231
+ 15206 11182
* 15207 78
+ 14343 11288
+ 15209 11188
* 15210 17
+ 15208 15211
+ 11245 11297
+ 14350 11170
+ 15213 15214
+ 15215 11188
* 15216 5
+ 11302 11240
+ 14356 11107
+ 15218 15219
+ 15220 11182
* 15221 1
+ 15217 15222
+ 15212 15223
+ 645 435
+ 15225 280
* 2096 15226
+ 422 661
+ 15228 290
* 2158 15229
+ 15227 15230
+ 677 319
+ 15232 451
+ 15233 280
* 2034 15234
+ 309 695
+ 15236 455
+ 15237 290
* 882 15238
+ 15235 15239
+ 15231 15240
+ 15224 15241
* 15210 78
* 15207 17
+ 15243 15244
* 15221 5
* 15216 1
+ 15246 15247
+ 15245 15248
* 2158 15226
* 2096 15229
+ 15250 15251
* 882 15234
* 2034 15238
+ 15253 15254
+ 15252 15255
+ 15249 15256
= 15242 15257
* 15207 5
* 15210 1
+ 15259 15260
* 15221 78
* 15216 17
+ 15262 15263
+ 15261 15264
+ 15265 15223
* 2096 15234
* 2158 15238
+ 15267 15268
* 882 15226
* 2034 15229
+ 15270 15271
+ 15269 15272
+ 15273 15240
+ 15266 15274
* 15210 5
* 15207 1
+ 15276 15277
* 15216 78
* 15221 17
+ 15279 15280
+ 15278 15281
+ 15282 15248
* 2158 15234
* 2096 15238
+ 15284 15285
* 2034 15226
* 882 15229
+ 15287 15288
+ 15286 15289
+ 15290 15255
+ 15283 15291
= 15275 15292
imp 15293 106
imp 15258 15294
imp 15295 106
all 15296
all 15297
all 15298
all 15299
all 15300
all 15301
* 2220 98
+ 15303 11288
+ 15304 11241
* 15305 78
* 2220 95
+ 11292 15307
+ 15308 11246
* 15309 17
+ 15306 15310
* 2220 77
+ 11302 15312
+ 15313 11232
+ 15314 11246
* 15315 5
* 2220 75
+ 15317 11297
+ 15318 11236
+ 15319 11241
* 15320 1
+ 15316 15321
+ 15311 15322
* 2158 530
* 2220 532
+ 15324 15325
* 2096 536
* 2034 539
+ 15327 15328
+ 15326 15329
+ 15323 15330
* 15309 78
* 15305 17
+ 15332 15333
* 15320 5
* 15315 1
+ 15335 15336
+ 15334 15337
* 2220 530
* 2158 532
+ 15339 15340
* 2034 536
* 2096 539
+ 15342 15343
+ 15341 15344
+ 15338 15345
= 15331 15346
* 15305 5
* 15309 1
+ 15348 15349
* 15320 78
* 15315 17
+ 15351 15352
+ 15350 15353
+ 15354 15322
* 2158 536
* 2220 539
+ 15356 15357
* 2034 530
* 2096 532
+ 15359 15360
+ 15358 15361
+ 15362 15329
+ 15355 15363
* 15309 5
* 15305 1
+ 15365 15366
* 15315 78
* 15320 17
+ 15368 15369
+ 15367 15370
+ 15371 15337
* 2220 536
* 2158 539
+ 15373 15374
* 2096 530
* 2034 532
+ 15376 15377
+ 15375 15378
+ 15379 15344
+ 15372 15380
= 15364 15381
imp 15382 106
imp 15347 15383
imp 15384 106
all 15385
all 15386
all 15387
all 15388
all 15389
all 15390
all 15391
* 3102 98
+ 15393 15307
+ 496 11297
+ 15394 15395
* 15396 78
* 3102 95
+ 15303 15398
+ 11302 505
+ 15399 15400
* 15401 17
+ 15397 15402
* 3102 77
+ 15317 15404
+ 513 11288
+ 15405 15406
+ 15407 15400
* 15408 5
* 3102 75
+ 15410 15312
+ 11292 523
+ 15411 15412
+ 15413 15395
* 15414 1
+ 15409 15415
+ 15403 15416
* 3102 532
+ 15339 15418
+ 15356 540
+ 15419 15420
+ 15417 15421
* 15401 78
* 15396 17
+ 15423 15424
* 15414 5
* 15408 1
+ 15426 15427
+ 15425 15428
* 3102 530
+ 15430 15325
+ 554 15374
+ 15431 15432
+ 15429 15433
= 15422 15434
* 15396 5
* 15401 1
+ 15436 15437
* 15414 78
* 15408 17
+ 15439 15440
+ 15438 15441
+ 15442 15416
* 3102 539
+ 15373 15444
+ 571 15340
+ 15445 15446
+ 15447 15420
+ 15443 15448
* 15401 5
* 15396 1
+ 15450 15451
* 15408 78
* 15414 17
+ 15453 15454
+ 15452 15455
+ 15456 15428
* 3102 536
+ 15458 15357
+ 15324 589
+ 15459 15460
+ 15461 15432
+ 15457 15462
= 15449 15463
imp 15464 106
imp 15435 15465
imp 15466 106
all 15467
all 15468
all 15469
all 15470
all 15471
all 15472
all 15473
all 15474
* 3153 98
+ 15476 15398
+ 15477 498
* 15478 78
* 3153 95
+ 15393 15480
+ 15481 506
* 15482 17
+ 15479 15483
* 3153 77
+ 15410 15485
+ 15486 515
+ 15487 506
* 15488 5
* 3153 75
+ 15490 15404
+ 15491 524
+ 15492 498
* 15493 1
+ 15489 15494
+ 15484 15495
* 3153 532
+ 15430 15497
+ 15498 541
+ 15496 15499
* 15482 78
* 15478 17
+ 15501 15502
* 15493 5
* 15488 1
+ 15504 15505
+ 15503 15506
* 3153 530
+ 15508 15418
+ 15509 556
+ 15507 15510
= 15500 15511
* 15478 5
* 15482 1
+ 15513 15514
* 15493 78
* 15488 17
+ 15516 15517
+ 15515 15518
+ 15519 15495
* 3153 539
+ 15458 15521
+ 15522 573
+ 15523 541
+ 15520 15524
* 15482 5
* 15478 1
+ 15526 15527
* 15488 78
* 15493 17
+ 15529 15530
+ 15528 15531
+ 15532 15506
* 3153 536
+ 15534 15444
+ 15535 590
+ 15536 556
+ 15533 15537
= 15525 15538
imp 15539 106
imp 15512 15540
imp 15541 106
all 15542
all 15543
all 15544
all 15545
all 15546
all 15547
all 15548
all 15549
all 15550
* 3188 98
+ 15552 494
+ 15553 498
* 15554 78
* 3188 95
+ 501 15556
+ 15557 506
* 15558 17
+ 15555 15559
* 3188 77
+ 510 15561
+ 15562 515
+ 15563 506
* 15564 5
* 3188 75
+ 15566 520
+ 15567 524
+ 15568 498
* 15569 1
+ 15565 15570
+ 15560 15571
* 3188 532
+ 531 15573
+ 15574 541
+ 15572 15575
* 15558 78
* 15554 17
+ 15577 15578
* 15569 5
* 15564 1
+ 15580 15581
+ 15579 15582
* 3188 530
+ 15584 552
+ 15585 556
+ 15583 15586
= 15576 15587
* 15554 5
* 15558 1
+ 15589 15590
* 15569 78
* 15564 17
+ 15592 15593
+ 15591 15594
+ 15595 15571
* 3188 539
+ 568 15597
+ 15598 573
+ 15599 541
+ 15596 15600
* 15558 5
* 15554 1
+ 15602 15603
* 15564 78
* 15569 17
+ 15605 15606
+ 15604 15607
+ 15608 15582
* 3188 536
+ 15610 586
+ 15611 590
+ 15612 556
+ 15609 15613
= 15601 15614
imp 15615 106
imp 15588 15616
imp 15617 106
all 15618
all 15619
all 15620
all 15621
all 15622
all 15623
all 15624
all 15625
all 15626
all 15627
spec 608 139 1796
spec 15628 141 15629
spec 15551 146 15630
spec 15475 144 15631
spec 15392 78 15632
spec 15302 17 15633
spec 15205 5 15634
spec 15119 1 15635
spec 15022 98 15636
spec 14950 95 15637
spec 14868 75 15638
spec 14804 77 15639
mp 14643 14741 15640
mp 13726 14634 15641
+ 13738 94
+ 13734 144
= 15643 15644
+ 13744 101
+ 13749 97
= 15646 15647
imp 15648 106
imp 15645 15649
imp 15650 106
+ 494 664
+ 10081 15652
+ 13763 15653
+ 514 695
+ 10077 15655
+ 13752 15656
= 15654 15657
+ 502 155
+ 15659 10092
+ 15660 15652
+ 13790 15661
+ 673 678
+ 15663 10087
+ 15664 15655
+ 13777 15665
= 15662 15666
imp 15667 106
imp 15658 15668
imp 15669 106
imp 6752 15670
imp 15651 15671
+ 13828 144
+ 13826 146
= 15673 15674
+ 13832 97
+ 13835 94
= 15676 15677
imp 15678 106
imp 15675 15679
imp 15680 106
+ 9979 696
+ 13850 15682
+ 9971 679
+ 13838 15684
= 15683 15685
+ 148 787
+ 15687 696
+ 13879 15688
+ 156 778
+ 15690 679
+ 13865 15691
= 15689 15692
imp 15693 106
imp 15686 15694
imp 15695 106
imp 6766 15696
imp 15681 15697
all 15698
+ 13925 146
+ 13922 141
= 15700 15701
+ 13931 94
+ 13936 144
= 15703 15704
imp 15705 106
imp 15702 15706
imp 15707 106
+ 9987 142
+ 15709 9354
+ 13953 15710
+ 9975 173
+ 15712 9359
+ 13939 15713
= 15711 15714
+ 768 164
+ 9501 15716
+ 15717 9354
+ 13986 15718
+ 9996 646
+ 9497 15720
+ 15721 9359
+ 13970 15722
= 15719 15723
imp 15724 106
imp 15715 15725
imp 15726 106
imp 6784 15727
imp 15708 15728
all 15729
all 15730
+ 11113 141
+ 11109 139
= 15732 15733
+ 11128 144
+ 11121 146
= 15735 15736
imp 15737 106
imp 15734 15738
imp 15739 106
+ 14042 157
+ 14027 149
= 15741 15742
+ 14077 176
+ 14060 167
= 15744 15745
imp 15746 106
imp 15743 15747
imp 15748 106
imp 124 15749
imp 15740 15750
all 15751
all 15752
all 15753
+ 14130 139
+ 14126 887
= 15755 15756
+ 14137 146
+ 14143 141
= 15758 15759
imp 15760 106
imp 15757 15761
imp 15762 106
* 14137 77
+ 14158 15764
+ 14157 15765
+ 15766 12215
* 14143 77
+ 14138 15768
+ 14132 15769
+ 15770 12213
= 15767 15771
* 14126 77
+ 14181 15773
+ 15774 14186
+ 15775 15765
+ 15776 12222
* 14126 97
* 14130 77
+ 15778 15779
* 14143 144
* 14137 94
+ 15781 15782
+ 15780 15783
+ 15784 15769
+ 15785 12219
= 15777 15786
imp 15787 106
imp 15772 15788
imp 15789 106
imp 6819 15790
imp 15763 15791
all 15792
all 15793
all 15794
all 15795
+ 14240 887
+ 14236 888
= 15797 15798
+ 14246 141
+ 14251 139
= 15800 15801
imp 15802 106
imp 15799 15803
imp 15804 106
* 14251 75
* 14246 77
+ 15806 15807
+ 14265 15808
+ 15809 12274
* 14246 75
* 14251 77
+ 15811 15812
+ 14242 15813
+ 15814 12272
= 15810 15815
* 14240 75
* 14236 77
+ 15817 15818
* 14246 146
* 14251 144
+ 15820 15821
+ 15819 15822
+ 15823 15808
+ 15824 12281
* 14236 75
* 14240 77
+ 15826 15827
* 14251 146
* 14246 144
+ 15829 15830
+ 15828 15831
+ 15832 15813
+ 15833 12278
= 15825 15834
imp 15835 106
imp 15816 15836
imp 15837 106
imp 6848 15838
imp 15805 15839
all 15840
all 15841
all 15842
all 15843
all 15844
+ 14341 888
+ 14346 884
= 15846 15847
+ 14359 139
+ 14353 887
= 15849 15850
imp 15851 106
imp 15848 15852
imp 15853 106
* 14346 95
+ 14342 15855
* 14353 75
* 14359 77
+ 15857 15858
+ 15856 15859
+ 15860 12334
* 14346 141
* 14341 95
+ 15862 15863
* 14359 75
* 14353 77
+ 15865 15866
+ 15864 15867
+ 15868 12332
= 15861 15869
* 14341 75
* 14346 77
+ 15871 15872
* 14359 141
* 14353 95
+ 15874 15875
+ 15873 15876
+ 15877 15859
+ 15878 12341
* 14346 75
* 14341 77
+ 15880 15881
* 14353 141
* 14359 95
+ 15883 15884
+ 15882 15885
+ 15886 15867
+ 15887 12338
= 15879 15888
imp 15889 106
imp 15870 15890
imp 15891 106
imp 6880 15892
imp 15854 15893
all 15894
all 15895
all 15896
all 15897
all 15898
all 15899
* 2220 94
+ 15901 14339
+ 15902 14235
+ 15903 884
* 2158 94
* 2220 97
+ 15905 15906
+ 15907 14239
+ 15908 882
= 15904 15909
* 2220 101
+ 15911 11791
* 2096 94
+ 15913 14356
+ 15912 15914
+ 15915 14235
+ 15916 887
+ 14344 11803
* 2034 94
+ 15919 14343
+ 15918 15920
+ 15921 14239
+ 15922 888
= 15917 15923
imp 15924 106
imp 15910 15925
imp 15926 106
* 15903 98
* 15908 95
+ 15928 15929
* 15922 75
* 15916 77
+ 15931 15932
+ 15930 15933
+ 15934 1002
* 15908 98
* 15903 95
+ 15936 15937
* 15916 75
* 15922 77
+ 15939 15940
+ 15938 15941
+ 15942 994
= 15935 15943
* 15903 75
* 15908 77
+ 15945 15946
* 15916 98
* 15922 95
+ 15948 15949
+ 15947 15950
+ 15951 15933
+ 15952 1021
* 15908 75
* 15903 77
+ 15954 15955
* 15922 98
* 15916 95
+ 15957 15958
+ 15956 15959
+ 15960 15941
+ 15961 1012
= 15953 15962
imp 15963 106
imp 15944 15964
imp 15965 106
imp 115 15966
imp 15927 15967
all 15968
all 15969
all 15970
all 15971
all 15972
all 15973
all 15974
* 3102 144
+ 15976 15901
+ 15977 14345
+ 15978 882
* 2220 144
* 3102 94
+ 15980 15981
+ 15982 14340
+ 15983 2034
= 15979 15984
* 3102 97
+ 15986 15911
* 2158 144
+ 15988 15913
+ 15987 15989
+ 15990 14345
+ 15991 103
+ 15906 11917
* 2096 144
+ 15994 15905
+ 15993 15995
+ 15996 14340
+ 15997 884
= 15992 15998
imp 15999 106
imp 15985 16000
imp 16001 106
* 15978 98
* 15983 95
+ 16003 16004
* 15997 75
* 15991 77
+ 16006 16007
+ 16005 16008
+ 1014 649
+ 10028 16010
+ 16009 16011
* 15983 98
* 15978 95
+ 16013 16014
* 15991 75
* 15997 77
+ 16016 16017
+ 16015 16018
+ 663 1006
+ 10018 16020
+ 16019 16021
= 16012 16022
* 15978 75
* 15983 77
+ 16024 16025
* 15991 98
* 15997 95
+ 16027 16028
+ 16026 16029
+ 16030 16008
+ 680 989
+ 10050 16032
+ 16033 16010
+ 16031 16034
* 15983 75
* 15978 77
+ 16036 16037
* 15997 98
* 15991 95
+ 16039 16040
+ 16038 16041
+ 16042 16018
+ 996 698
+ 10038 16044
+ 16045 16020
+ 16043 16046
= 16035 16047
imp 16048 106
imp 16023 16049
imp 16050 106
imp 115 16051
imp 16002 16052
all 16053
all 16054
all 16055
all 16056
all 16057
all 16058
all 16059
all 16060
* 3153 146
+ 16062 15976
+ 16063 15907
+ 16064 2034
* 3102 146
* 3153 144
+ 16066 16067
+ 16068 15902
+ 16069 2096
= 16065 16070
* 3153 94
+ 16072 15986
* 2220 146
+ 16074 15988
+ 16073 16075
+ 16076 15907
+ 16077 103
* 3153 97
+ 15981 16079
* 2158 146
+ 16081 15980
+ 16080 16082
+ 16083 15902
+ 16084 101
= 16078 16085
imp 16086 106
imp 16071 16087
imp 16088 106
* 16064 98
* 16069 95
+ 16090 16091
* 16084 75
* 16077 77
+ 16093 16094
+ 16092 16095
+ 10132 650
+ 16096 16097
* 16069 98
* 16064 95
+ 16099 16100
* 16077 75
* 16084 77
+ 16102 16103
+ 16101 16104
+ 10124 665
+ 16105 16106
= 16098 16107
* 16064 75
* 16069 77
+ 16109 16110
* 16077 98
* 16084 95
+ 16112 16113
+ 16111 16114
+ 16115 16095
+ 10151 682
+ 16117 650
+ 16116 16118
* 16069 75
* 16064 77
+ 16120 16121
* 16084 98
* 16077 95
+ 16123 16124
+ 16122 16125
+ 16126 16104
+ 10140 699
+ 16128 665
+ 16127 16129
= 16119 16130
imp 16131 106
imp 16108 16132
imp 16133 106
imp 115 16134
imp 16089 16135
all 16136
all 16137
all 16138
all 16139
all 16140
all 16141
all 16142
all 16143
all 16144
* 3188 141
+ 16146 16062
+ 16147 15982
+ 16148 97
* 3153 141
* 3188 146
+ 16150 16151
+ 16152 15977
+ 16153 2158
= 16149 16154
* 3188 144
+ 16156 16072
* 3102 141
+ 16158 16074
+ 16157 16159
+ 16160 15982
+ 16161 103
* 3188 94
+ 16067 16163
* 2220 141
+ 16165 16066
+ 16164 16166
+ 16167 15977
+ 16168 101
= 16162 16169
imp 16170 106
imp 16155 16171
imp 16172 106
* 16148 98
* 16153 95
+ 16174 16175
* 16168 75
* 16161 77
+ 16177 16178
+ 16176 16179
+ 645 10224
+ 16181 650
+ 16180 16182
* 16153 98
* 16148 95
+ 16184 16185
* 16161 75
* 16168 77
+ 16187 16188
+ 16186 16189
+ 10216 661
+ 16191 665
+ 16190 16192
= 16183 16193
* 16148 75
* 16153 77
+ 16195 16196
* 16161 98
* 16168 95
+ 16198 16199
+ 16197 16200
+ 16201 16179
+ 677 10243
+ 16203 682
+ 16204 650
+ 16202 16205
* 16153 75
* 16148 77
+ 16207 16208
* 16168 98
* 16161 95
+ 16210 16211
+ 16209 16212
+ 16213 16189
+ 10232 695
+ 16215 699
+ 16216 665
+ 16214 16217
= 16206 16218
imp 16219 106
imp 16194 16220
imp 16221 106
imp 115 16222
imp 16173 16223
all 16224
all 16225
all 16226
all 16227
all 16228
all 16229
all 16230
all 16231
all 16232
all 16233
* 3653 139
+ 16235 16146
+ 16236 16068
+ 16237 97
* 3188 139
* 3653 141
+ 16239 16240
+ 16241 16063
+ 16242 94
= 16238 16243
* 3653 146
+ 16245 16156
* 3153 139
+ 16247 16158
+ 16246 16248
+ 16249 16068
+ 16250 103
* 3653 144
+ 16151 16252
* 3102 139
+ 16254 16150
+ 16253 16255
+ 16256 16063
+ 16257 101
= 16251 16258
imp 16259 106
imp 16244 16260
imp 16261 106
* 16237 98
* 16242 95
+ 16263 16264
* 16257 75
* 16250 77
+ 16266 16267
+ 16265 16268
+ 16269 651
* 16242 98
* 16237 95
+ 16271 16272
* 16250 75
* 16257 77
+ 16274 16275
+ 16273 16276
+ 16277 666
= 16270 16278
* 16237 75
* 16242 77
+ 16280 16281
* 16250 98
* 16257 95
+ 16283 16284
+ 16282 16285
+ 16286 16268
+ 16287 684
* 16242 75
* 16237 77
+ 16289 16290
* 16257 98
* 16250 95
+ 16292 16293
+ 16291 16294
+ 16295 16276
+ 16296 701
= 16288 16297
imp 16298 106
imp 16279 16299
imp 16300 106
imp 115 16301
imp 16262 16302
all 16303
all 16304
all 16305
all 16306
all 16307
all 16308
all 16309
all 16310
all 16311
all 16312
all 16313
* 3708 887
+ 16315 16235
+ 16316 16152
+ 16317 97
* 3653 887
* 3708 139
+ 16319 16320
+ 16321 16147
+ 16322 94
= 16318 16323
* 3708 141
+ 16325 16245
* 3188 887
+ 16327 16247
+ 16326 16328
+ 16329 16152
+ 16330 103
= 16331 633
imp 16332 106
imp 16324 16333
imp 16334 106
* 16317 98
* 16322 95
+ 16336 16337
* 16330 77
+ 641 16339
+ 16338 16340
+ 16341 651
* 16322 98
* 16317 95
+ 16343 16344
* 16330 75
+ 16346 657
+ 16345 16347
+ 16348 666
= 16342 16349
* 16317 75
* 16322 77
+ 16351 16352
* 16330 98
+ 16354 673
+ 16353 16355
+ 16356 16340
+ 16357 684
* 16322 75
* 16317 77
+ 16359 16360
* 16330 95
+ 689 16362
+ 16361 16363
+ 16364 16347
+ 16365 701
= 16358 16366
imp 16367 106
imp 16350 16368
imp 16369 106
imp 115 16370
imp 16335 16371
all 16372
all 16373
all 16374
all 16375
all 16376
all 16377
all 16378
all 16379
all 16380
all 16381
all 16382
all 16383
* 3755 888
+ 16385 16315
+ 16386 16241
+ 16387 97
* 3708 888
* 3755 887
+ 16389 16390
+ 16391 16236
+ 16392 94
= 16388 16393
imp 16394 635
imp 16395 106
* 16387 98
* 16392 95
+ 16397 16398
+ 16399 643
+ 16400 651
* 16392 98
* 16387 95
+ 16402 16403
+ 16404 658
+ 16405 666
= 16401 16406
* 16387 75
* 16392 77
+ 16408 16409
+ 16410 674
+ 16411 643
+ 16412 684
* 16392 75
* 16387 77
+ 16414 16415
+ 16416 691
+ 16417 658
+ 16418 701
= 16413 16419
imp 16420 106
imp 16407 16421
imp 16422 106
imp 115 16423
imp 16396 16424
all 16425
all 16426
all 16427
all 16428
all 16429
all 16430
all 16431
all 16432
all 16433
all 16434
all 16435
all 16436
all 16437
* 3790 884
+ 16439 16385
+ 16440 16321
+ 16441 97
= 16442 630
imp 16443 635
imp 16444 106
* 16441 98
+ 16446 639
+ 16447 643
+ 16448 651
* 16441 95
+ 653 16450
+ 16451 658
+ 16452 666
= 16449 16453
* 16441 75
+ 16455 670
+ 16456 674
+ 16457 643
+ 16458 684
* 16441 77
+ 686 16460
+ 16461 691
+ 16462 658
+ 16463 701
= 16459 16464
imp 16465 106
imp 16454 16466
imp 16467 106
imp 115 16468
imp 16445 16469
all 16470
all 16471
all 16472
all 16473
all 16474
all 16475
all 16476
all 16477
all 16478
all 16479
all 16480
all 16481
all 16482
all 16483
spec 723 149 1796
spec 16484 157 16485
spec 16438 167 16486
spec 16384 176 16487
spec 16314 94 16488
spec 16234 97 16489
spec 16145 101 16490
spec 16061 103 16491
spec 15975 98 16492
spec 15900 95 16493
spec 15845 75 16494
spec 15796 77 16495
spec 15754 98 16496
spec 15731 95 16497
spec 15699 75 16498
spec 15672 77 16499
mp 181 16500 1796
mp 6740 16501 7147
mp 13717 15642 16502
mp 13677 13678 16503
intro 16504
mp 13633 13636 16505
intro 16506
mp 13585 13587 16507
intro 16508
mp 13548 13550 16509
intro 16510
mp 10016 1796 16511
intro 16512
gen 16513
mp 183 1796 16514
intro 16515
dne 16516
mp 13514 1796 16517
intro 16518
gen 16519
mp 186 1796 16520
intro 16521
dne 16522
mp 13493 1796 16523
intro 16524
gen 16525
mp 189 1796 16526
intro 16527
dne 16528
mp 13472 1796 16529
intro 16530
gen 16531
mp 192 1796 16532
intro 16533
dne 16534
intro 16535
gen 16536
gen 16537
gen 16538
gen 16539
gen 16540
gen 16541
gen 16542
gen 16543
gen 16544
gen 16545
gen 16546
gen 16547
mp 758 13451 16548
intro 16549
+ 643 650
+ 658 665
= 16551 16552
+ 640 647
+ 655 662
= 16554 16555
* 887 103
+ 16557 638
+ 511 172
+ 16558 16559
+ 9984 11118
+ 657 660
+ 16561 16562
= 16560 16563
+ 690 686
+ 16565 1
+ 639 656
+ 681 677
+ 16567 16568
= 16566 16569
+ 16558 16565
+ 16559 1
+ 16571 16572
+ 16561 16567
+ 16562 16568
+ 16574 16575
= 16573 16576
imp 16570 16577
imp 16564 16578
* 888 101
+ 16580 16557
+ 16581 643
+ 10042 14140
+ 16583 658
= 16582 16584
+ 655 1
+ 640 5
= 16586 16587
+ 16581 655
+ 643 1
+ 16589 16590
+ 16583 640
+ 658 5
+ 16592 16593
= 16591 16594
imp 16588 16595
imp 16585 16596
all 16597
* 884 97
+ 16599 16580
+ 16600 16565
+ 10143 14248
+ 16602 16567
= 16601 16603
+ 16561 1
= 16605 18
+ 16600 16561
+ 16607 16566
+ 16602 17
+ 16567 5
+ 16609 16610
= 16608 16611
imp 16606 16612
imp 16604 16613
all 16614
all 16615
* 882 94
+ 16617 16599
+ 16618 655
+ 10236 14350
+ 16620 640
= 16619 16621
+ 16618 78
+ 16623 16586
+ 16620 17
+ 16625 16587
= 16624 16626
imp 82 16627
imp 16622 16628
all 16629
all 16630
all 16631
* 2034 144
+ 16633 16617
+ 16634 77
+ 10334 15919
+ 16636 16558
= 16635 16637
+ 16634 78
+ 16639 259
+ 16636 17
+ 16558 5
+ 16641 16642
= 16640 16643
imp 82 16644
imp 16638 16645
all 16646
all 16647
all 16648
all 16649
* 2096 146
+ 16651 16633
+ 16652 77
* 2034 146
+ 16654 15994
+ 16655 75
= 16653 16656
+ 16652 78
+ 16658 259
+ 16655 17
+ 16660 262
= 16659 16661
imp 82 16662
imp 16657 16663
all 16664
all 16665
all 16666
all 16667
all 16668
* 2158 141
+ 16670 16651
+ 16671 77
= 16672 256
+ 16671 78
+ 16674 259
= 16675 263
imp 82 16676
imp 16673 16677
all 16678
all 16679
all 16680
all 16681
all 16682
all 16683
spec 273 640 1796
spec 16684 655 16685
spec 16669 662 16686
spec 16650 647 16687
spec 16632 643 16688
spec 16616 658 16689
spec 16598 665 16690
spec 16579 650 16691
+ 511 155
+ 16558 16693
+ 657 678
+ 16561 16695
= 16694 16696
imp 5740 16697
imp 5739 16698
+ 16581 148
+ 16583 156
= 16700 16701
imp 121 16702
imp 5750 16703
all 16704
+ 16599 1018
+ 16706 9501
+ 10143 989
+ 16708 9497
= 16707 16709
imp 5764 16710
imp 5762 16711
all 16712
all 16713
+ 990 171
+ 998 162
= 16715 16716
imp 82 16717
imp 5778 16718
all 16719
all 16720
all 16721
+ 278 1000
+ 10018 16723
+ 991 289
+ 10028 16725
= 16724 16726
imp 82 16727
imp 5793 16728
all 16729
all 16730
all 16731
all 16732
+ 10124 280
+ 10132 290
= 16734 16735
imp 82 16736
imp 5808 16737
all 16738
all 16739
all 16740
all 16741
all 16742
+ 10216 435
+ 16744 280
+ 422 10224
+ 16746 290
= 16745 16747
imp 82 16748
imp 5822 16749
all 16750
all 16751
all 16752
all 16753
all 16754
all 16755
spec 627 139 1796
spec 16756 141 16757
spec 16743 94 16758
spec 16733 97 16759
spec 16722 98 16760
spec 16714 95 16761
spec 16705 78 16762
spec 16699 17 16763
mp 631 16764 1796
mp 112 16765 1796
mp 16556 16692 16766
= 16552 16551
+ 16567 1
+ 661 648
+ 16565 16770
= 16769 16771
= 16771 16769
imp 16772 16773
+ 640 1
+ 655 5
= 16775 16776
= 16776 16775
imp 16777 16778
all 16779
+ 16558 1
= 16781 18
= 18 16781
imp 16782 16783
all 16784
all 16785
spec 337 658 1796
spec 16786 643 16787
spec 16780 650 16788
spec 16774 665 16789
+ 681 695
+ 16567 16791
+ 661 664
+ 16565 16793
= 16792 16794
imp 5848 16795
imp 5846 16796
+ 640 679
+ 655 696
= 16798 16799
imp 5856 16800
imp 631 16801
all 16802
+ 16557 152
+ 16804 9359
+ 9984 1009
+ 16806 9354
= 16805 16807
imp 5864 16808
imp 5739 16809
all 16810
all 16811
+ 1010 148
+ 1019 156
= 16813 16814
imp 82 16815
imp 5750 16816
all 16817
all 16818
all 16819
+ 278 161
+ 10039 16821
+ 169 289
+ 10051 16823
= 16822 16824
imp 82 16825
imp 5884 16826
all 16827
all 16828
all 16829
all 16830
+ 990 280
+ 998 290
= 16832 16833
imp 82 16834
imp 5896 16835
all 16836
all 16837
all 16838
all 16839
all 16840
+ 10017 435
+ 16842 280
+ 422 10027
+ 16844 290
= 16843 16845
imp 82 16846
imp 5907 16847
all 16848
all 16849
all 16850
all 16851
all 16852
all 16853
spec 627 146 1796
spec 16854 144 16855
spec 16841 101 16856
spec 16831 103 16857
spec 16820 75 16858
spec 16812 77 16859
spec 16803 5 16860
spec 16797 1 16861
mp 634 16862 1796
mp 85 16863 1796
mp 16768 16790 16864
mp 16553 16767 16865
mp 668 1796 16866
+ 675 683
+ 692 700
= 16868 16869
+ 13929 10275
+ 646 145
+ 497 645
+ 16872 16873
+ 16871 16874
+ 13934 10280
+ 164 694
+ 520 697
+ 16877 16878
+ 16876 16879
= 16875 16880
+ 16871 16565
+ 16874 1
+ 16882 16883
+ 16876 16567
+ 16879 16568
+ 16885 16886
= 16884 16887
imp 16570 16888
imp 16881 16889
+ 11126 9994
+ 174 512
+ 16891 16892
+ 11119 9985
+ 165 521
+ 16894 16895
= 16893 16896
+ 16891 655
+ 16892 1
+ 16898 16899
+ 16894 640
+ 16895 5
+ 16901 16902
= 16900 16903
imp 16588 16904
imp 16897 16905
all 16906
+ 14135 10055
+ 13747 10091
+ 16908 16909
+ 14141 10043
+ 13742 10086
+ 16911 16912
= 16910 16913
+ 16908 16561
+ 16909 1
+ 16915 16916
+ 16911 17
+ 16912 5
+ 16918 16919
= 16917 16920
imp 16606 16921
imp 16914 16922
all 16923
all 16924
+ 14244 10155
+ 16926 692
+ 14249 10144
+ 16928 675
= 16927 16929
+ 16926 78
+ 692 1
+ 16931 16932
+ 16928 17
+ 675 5
+ 16934 16935
= 16933 16936
imp 82 16937
imp 16930 16938
all 16939
all 16940
all 16941
+ 14357 10248
+ 16943 77
+ 14351 10237
+ 16945 16871
= 16944 16946
+ 16943 78
+ 16948 259
+ 16945 17
+ 16871 5
+ 16950 16951
= 16949 16952
imp 82 16953
imp 16947 16954
all 16955
all 16956
all 16957
all 16958
+ 15914 10346
+ 16960 77
+ 15920 10335
+ 16962 75
= 16961 16963
+ 16960 78
+ 16965 259
+ 16962 17
+ 16967 262
= 16966 16968
imp 82 16969
imp 16964 16970
all 16971
all 16972
all 16973
all 16974
all 16975
+ 15989 10428
+ 16977 77
= 16978 256
+ 16977 78
+ 16980 259
= 16981 263
imp 82 16982
imp 16979 16983
all 16984
all 16985
all 16986
all 16987
all 16988
all 16989
spec 273 675 1796
spec 16990 692 16991
spec 16976 700 16992
spec 16959 683 16993
spec 16942 643 16994
spec 16925 658 16995
spec 16907 665 16996
spec 16890 650 16997
+ 674 682
+ 691 699
= 16999 17000
+ 671 679
+ 688 696
= 17002 17003
+ 13929 16872
+ 13934 16877
= 17005 17006
+ 10275 1
+ 10280 16878
= 17008 17009
+ 16872 1
+ 16871 17011
= 17012 16880
imp 17010 17013
imp 17007 17014
+ 11126 174
+ 11119 165
= 17016 17017
+ 9994 1
+ 9985 5
= 17019 17020
+ 174 1
+ 16891 17022
+ 165 5
+ 16894 17024
= 17023 17025
imp 17021 17026
imp 17018 17027
all 17028
+ 14135 13747
+ 14141 13742
= 17030 17031
+ 10055 1
= 17033 18
+ 13747 1
+ 16908 17035
+ 14141 17
+ 13742 5
+ 17037 17038
= 17036 17039
imp 17034 17040
imp 17032 17041
all 17042
all 17043
+ 14244 688
+ 14249 671
= 17045 17046
+ 14244 78
+ 688 1
+ 17048 17049
+ 14249 17
+ 671 5
+ 17051 17052
= 17050 17053
imp 82 17054
imp 17047 17055
all 17056
all 17057
all 17058
+ 14357 77
+ 14351 13929
= 17060 17061
+ 14357 78
+ 17063 259
+ 14351 17
+ 13929 5
+ 17065 17066
= 17064 17067
imp 82 17068
imp 17062 17069
all 17070
all 17071
all 17072
all 17073
+ 15914 77
+ 15920 75
= 17075 17076
+ 15914 78
+ 17078 259
+ 15920 17
+ 17080 262
= 17079 17081
imp 82 17082
imp 17077 17083
all 17084
all 17085
all 17086
all 17087
all 17088
+ 15989 77
= 17090 256
+ 15989 78
+ 17092 259
= 17093 263
imp 82 17094
imp 17091 17095
all 17096
all 17097
all 17098
all 17099
all 17100
all 17101
spec 273 671 1796
spec 17102 688 17103
spec 17089 696 17104
spec 17074 679 17105
spec 17059 674 17106
spec 17044 691 17107
spec 17029 699 17108
spec 17015 682 17109
+ 646 155
+ 13929 17111
+ 164 678
+ 13934 17113
= 17112 17114
imp 5848 17115
imp 5739 17116
+ 11126 148
+ 11119 156
= 17118 17119
imp 5856 17120
imp 5750 17121
all 17122
+ 14134 1018
+ 17124 9501
+ 14140 989
+ 17126 9497
= 17125 17127
imp 5864 17128
imp 5762 17129
all 17130
all 17131
spec 16722 75 16760
spec 17132 77 17133
spec 17123 5 17134
spec 17117 1 17135
mp 631 17136 1796
mp 85 17137 1796
mp 17004 17110 17138
+ 497 695
+ 10275 17140
+ 520 664
+ 10280 17142
= 17141 17143
imp 5740 17144
imp 5846 17145
+ 9994 679
+ 9985 696
= 17147 17148
imp 121 17149
imp 631 17150
all 17151
+ 10054 152
+ 17153 9359
+ 9967 1009
+ 17155 9354
= 17154 17156
imp 5764 17157
imp 5739 17158
all 17159
all 17160
spec 16820 98 16858
spec 17161 95 17162
spec 17152 78 17163
spec 17146 17 17164
mp 634 17165 1796
mp 112 17166 1796
mp 17001 17139 17167
mp 16870 16998 17168
mp 16553 17169 16865
mp 703 16867 17170
intro 17171
intro 17172
mp 85 17173 5935
intro 17174
mp 112 17175 5943
intro 17176
mp 115 17177 1796
intro 17178
mp 634 17179 5953
intro 17180
mp 631 17181 5961
intro 17182
mp 637 17183 1796
intro 17184
intro 17185
gen 17186
gen 17187
gen 17188
gen 17189
gen 17190
gen 17191
gen 17192
gen 17193
gen 17194
gen 17195
gen 17196
gen 17197
gen 17198
gen 17199
gen 17200
gen 17201
mp 724 16550 17202
intro 17203
= 484 479
+ 436 455
+ 424 451
= 17206 17207
+ 7242 8034
+ 7265 8009
= 17209 17210
+ 8009 1
+ 8034 7266
= 17212 17213
+ 7242 1
= 17215 7267
imp 17214 17216
imp 17211 17217
+ 506 421
+ 498 433
= 17219 17220
+ 433 1
+ 421 5
= 17222 17223
+ 506 1
+ 498 5
= 17225 17226
imp 17224 17227
imp 17221 17228
all 17229
+ 10082 17
+ 523 431
+ 10078 17232
= 17231 17233
+ 17232 1
= 17235 18
+ 10082 1
+ 10078 5
= 17237 17238
imp 17236 17239
imp 17234 17240
all 17241
all 17242
+ 495 17
+ 503 78
= 17244 17245
+ 495 1
+ 503 5
= 17247 17248
imp 82 17249
imp 17246 17250
all 17251
all 17252
all 17253
+ 10077 17
= 17255 79
+ 10077 1
= 17257 84
imp 82 17258
imp 17256 17259
all 17260
all 17261
all 17262
all 17263
spec 92 436 1796
spec 17264 424 17265
spec 17254 451 17266
spec 17243 455 17267
spec 17230 290 17268
spec 17218 280 17269
= 104 6732
+ 505 310
+ 8004 319
+ 17272 17273
+ 420 649
+ 432 279
+ 17275 17276
= 17274 17277
imp 17271 17278
= 381 391
+ 650 311
+ 665 320
= 17281 17282
imp 17280 17283
all 17284
= 1683 6761
+ 56 649
+ 9350 17287
+ 663 57
+ 9346 17289
= 17288 17290
imp 17286 17291
all 17292
all 17293
+ 696 292
+ 679 282
= 17295 17296
imp 118 17297
all 17298
all 17299
all 17300
= 6814 79
+ 145 289
+ 17303 292
+ 278 155
+ 17305 282
= 17304 17306
imp 17302 17307
all 17308
all 17309
all 17310
all 17311
spec 616 98 1796
spec 17312 95 17313
spec 17301 75 17314
spec 17294 77 17315
spec 17285 78 17316
spec 17279 17 17317
mp 257 17318 1796
mp 17208 17270 17319
+ 9199 280
+ 8045 290
= 17321 17322
+ 451 8045
+ 455 9199
= 17324 17325
+ 8009 8058
+ 8034 13595
= 17327 17328
+ 13595 1
+ 8058 7266
= 17330 17331
imp 17332 17214
imp 17329 17333
+ 433 13820
+ 421 13816
= 17335 17336
+ 13816 1
+ 13820 5
= 17338 17339
imp 17340 17224
imp 17337 17341
all 17342
+ 17232 17
+ 12946 496
+ 17345 13910
= 17344 17346
+ 13910 1
= 17348 18
+ 17345 5
= 17235 17350
imp 17349 17351
imp 17347 17352
all 17353
all 17354
+ 524 17
+ 515 78
= 17356 17357
+ 524 1
+ 515 5
= 17359 17360
imp 82 17361
imp 17358 17362
all 17363
all 17364
all 17365
+ 10087 17
= 17367 79
+ 10087 1
= 17369 84
imp 82 17370
imp 17368 17371
all 17372
all 17373
all 17374
all 17375
spec 92 451 1796
spec 17376 455 17377
spec 17366 9199 17378
spec 17355 8045 17379
spec 17343 290 17380
spec 17334 280 17381
= 17327 1
= 1 17328
= 17328 1
+ 8045 8040
+ 8058 8052
= 17387 1
+ 7279 9096
+ 7253 9098
= 17390 7317
refl 17389
law 17392
subst 17391 9096 8995 9105 17393
spec 8555 8040 8561
subst 17388 17389 9026 17394 17395
subst 17388 9026 8020 9035 17396
+ 8045 9199
+ 8058 13595
= 17399 8553
refl 17398
law 17401
subst 17400 9199 8040 9200 17402
+ 1 13595
= 17328 17404
refl 17325
law 17406
subst 17405 455 8045 8631 17407
subst 17385 17398 17386 17403 17408
subst 17385 17386 8020 17397 17409
subst 17384 17325 8020 17410 17407
+ 8040 8045
+ 8052 8058
= 17413 1
+ 8015 8291
+ 8017 8293
= 17416 8229
refl 17415
law 17418
subst 17417 8291 8019 8321 17419
spec 8363 8045 8369
subst 17414 17415 8020 17420 17421
+ 1 8058
= 17327 17423
refl 17324
law 17425
subst 17424 451 8040 9213 17426
subst 17383 17412 8020 17422 17427
subst 17383 8020 17325 17411 17428
mp 17326 17382 17429
+ 7562 280
+ 7626 290
= 17431 17432
+ 9199 7626
+ 8045 7562
= 17434 17435
+ 13595 7628
+ 8058 13591
= 17437 17438
+ 13591 1
+ 7628 7266
= 17440 17441
imp 17442 17332
imp 17439 17443
+ 13816 7274
+ 13820 7931
= 17445 17446
+ 7931 1
+ 7274 5
= 17448 17449
imp 17450 17340
imp 17447 17451
all 17452
+ 13910 17
+ 13915 13588
= 17454 17455
+ 13588 1
= 17457 18
+ 13915 5
= 17348 17459
imp 17458 17460
imp 17456 17461
all 17462
all 17463
+ 1318 17
+ 1328 78
= 17465 17466
+ 1318 1
+ 1328 5
= 17468 17469
imp 82 17470
imp 17467 17471
all 17472
all 17473
all 17474
+ 14114 17
= 17476 79
+ 14114 1
= 17478 84
imp 82 17479
imp 17477 17480
all 17481
all 17482
all 17483
all 17484
spec 92 9199 1796
spec 17485 8045 17486
spec 17475 7562 17487
spec 17464 7626 17488
spec 17453 290 17489
spec 17444 280 17490
= 84 1717
+ 14752 14745
+ 14756 14748
= 17493 17494
imp 17492 17495
= 261 6735
+ 56 289
+ 14884 17498
+ 278 57
+ 14890 17500
= 17499 17501
imp 17497 17502
all 17503
all 17504
+ 320 292
+ 311 282
= 17506 17507
imp 112 17508
all 17509
all 17510
all 17511
+ 103 17
= 17513 79
+ 663 289
+ 17515 292
+ 278 649
+ 17517 282
= 17516 17518
imp 17514 17519
all 17520
all 17521
all 17522
all 17523
spec 616 78 1796
spec 17524 17 17525
spec 17512 5 17526
spec 17505 1 17527
spec 612 75 17528
spec 17496 77 17529
mp 82 17530 1796
mp 17436 17491 17531
+ 13591 7243
= 17533 1
+ 7249 7250
+ 7248 17535
+ 7247 17536
= 1 17441
= 17441 1
+ 7626 7476
+ 7628 7478
= 17541 1
+ 7247 17535
+ 7248 17543
spec 7295 17535 7302
+ 7249 7476
+ 7248 17546
+ 7279 7478
+ 7278 17548
= 17549 7293
spec 7315 7250 7322
refl 17547
law 17552
subst 17550 17546 17543 17551 17553
+ 7628 1
+ 7278 7313
= 17555 17556
spec 7466 7249 7467
spec 17557 7476 17558
subst 17542 17547 17544 17554 17559
subst 17542 17544 17537 17545 17560
= 17441 17555
refl 17432
law 17563
subst 17562 290 7476 7586 17564
subst 17539 17540 17537 17561 17565
subst 17538 17432 17537 17566 17564
+ 7476 7626
+ 7478 7628
= 17569 1
+ 7250 7626
+ 7247 17571
+ 7251 7628
+ 7250 17573
= 17574 7291
= 17573 1
+ 7250 7249
+ 7248 17577
+ 7251 7279
+ 7278 17579
= 17580 7293
spec 7564 7249 7565
refl 17578
law 17583
subst 17581 17577 17535 17582 17584
spec 7770 7249 7771
subst 17576 17578 17536 17585 17586
refl 17572
law 17588
subst 17575 17571 17536 17587 17589
+ 7478 1
+ 7250 7344
= 17591 17592
spec 7894 7250 7895
spec 17593 7626 17594
subst 17570 17572 17537 17590 17595
+ 7476 280
+ 7478 7243
= 17598 17591
refl 17597
law 17600
subst 17599 280 7626 7924 17601
= 17533 7928
refl 17431
law 17604
subst 17603 7562 7476 7566 17605
subst 17534 17597 17568 17602 17606
subst 17534 17568 17537 17596 17607
subst 17534 17537 17432 17567 17608
mp 17433 17532 17609
mp 17323 17430 17610
mp 17205 17320 17611
intro 17612
intro 17613
gen 17614
gen 17615
gen 17616
gen 17617
gen 17618
gen 17619
gen 17620
gen 17621
mp 628 17204 17622
intro 17623
+ 14885 278
+ 7266 17625
= 17626 1
* 111 17
* 6735 5
+ 17628 17629
= 17630 1
+ 285 276
* 6735 17
+ 17633 17629
= 17634 1
* 111 5
+ 17633 17636
= 17637 1
* 1 17
* 5 78
+ 17640 7249
+ 7248 17641
+ 17639 17642
+ 450 281
+ 7243 17644
= 1 17645
= 17645 1
+ 17639 17640
+ 7626 17648
+ 17640 8015
+ 7628 17650
= 17651 1
+ 17639 17641
+ 7248 17653
+ 17640 1
+ 7278 17655
+ 17640 7293
= 17656 17657
spec 7300 17639 7301
spec 17658 17641 17659
+ 7249 17648
+ 7248 17661
+ 7279 17650
+ 7278 17663
= 17664 7293
= 17663 1
+ 7249 17640
+ 17639 17667
+ 7279 8015
+ 17640 17669
= 17670 17655
spec 7909 17640 7910
refl 17668
law 17673
subst 17671 17667 17641 17672 17674
+ 7279 17655
+ 17640 7313
= 17676 17677
spec 7320 17639 7321
spec 17678 17640 17679
subst 17666 17668 17653 17675 17680
refl 17662
law 17682
subst 17665 17661 17653 17681 17683
spec 17557 17648 17558
subst 17652 17662 17654 17684 17685
subst 17652 17654 17643 17660 17686
+ 7626 282
+ 7628 17644
= 17689 17555
= 17644 1
+ 17640 17639
+ 8015 1
+ 1 8015
= 17693 17694
spec 15 17640 1796
spec 17695 17639 17696
+ 17640 57
+ 8015 281
= 17699 17693
* 1 78
= 291 17701
spec 53 17 1796
spec 17702 1 17703
refl 17698
law 17705
subst 17700 57 17639 17704 17706
+ 1 281
= 17644 17708
= 289 7247
spec 53 78 1796
spec 17710 5 17711
refl 282
law 17713
subst 17709 281 17640 17712 17714
subst 17691 17698 17692 17707 17715
subst 17691 17692 17648 17697 17716
refl 17688
law 17718
subst 17690 282 17648 17717 17719
+ 1 17644
= 17645 17721
refl 283
law 17723
subst 17722 280 7626 7924 17724
subst 17647 17688 17649 17720 17725
subst 17647 17649 17643 17687 17726
subst 17646 283 17643 17727 17724
+ 17639 7248
+ 17641 17729
+ 8015 7279
+ 17640 7278
+ 17731 17732
= 17733 1
+ 17639 7626
+ 17640 17735
+ 17640 7628
+ 8015 17737
= 17738 1
+ 17640 7626
+ 17639 17740
+ 8015 7628
+ 17640 17742
= 17743 17655
+ 8015 7293
+ 7278 17693
= 17745 17746
+ 8017 8
+ 5 8229
= 17748 17749
all 17750
spec 34 17640 1796
spec 17751 7248 17752
spec 17747 7249 17753
refl 17741
law 17755
subst 17744 17740 17642 17754 17756
+ 8015 17655
+ 17640 17693
= 17758 17759
spec 17751 17639 17752
spec 17760 7626 17761
subst 17739 17741 17643 17757 17762
+ 7249 17729
+ 17640 17764
+ 7279 17732
+ 8015 17766
= 17767 17693
= 17766 1
+ 17639 7907
+ 7279 7278
+ 17640 17771
= 17772 17655
refl 17770
law 17774
subst 17773 7907 7626 7911 17775
spec 17678 7248 17679
subst 17769 17770 17735 17776 17777
refl 17765
law 17779
subst 17768 17764 17735 17778 17780
+ 17731 1
+ 8015 7313
= 17782 17783
+ 8017 5
+ 17785 1
= 17786 17748
all 17787
spec 23 17640 1796
spec 17788 7249 17789
spec 17784 17729 17790
subst 17734 17765 17736 17781 17791
subst 17734 17736 17643 17763 17792
+ 17641 286
+ 17731 17636
= 17795 17782
= 17636 1
+ 17 75
* 17798 1
* 237 5
= 17800 1
+ 57 279
+ 281 309
= 17803 1
+ 17639 279
+ 17640 309
= 17806 17655
refl 17805
law 17808
subst 17807 279 7248 7697 17809
= 17803 7918
refl 17802
law 17812
subst 17811 57 17639 17704 17813
subst 17804 17805 17729 17810 17814
* 237 1
+ 291 319
= 17816 17817
* 84 1
+ 289 46
= 17819 17820
all 17821
spec 67 17 1796
spec 17822 75 17823
spec 17818 1 17824
subst 17801 17802 17729 17815 17825
= 17636 51
spec 7143 17 7144
refl 286
law 17829
subst 17827 76 17798 17828 17830
subst 17797 17799 17729 17826 17831
refl 17794
law 17833
subst 17796 286 17729 17832 17834
+ 1 17636
= 17637 17836
= 17633 1
+ 78 77
* 17839 5
* 6736 17
= 17841 1
+ 281 278
+ 450 454
= 17844 1
+ 17640 278
+ 8015 454
= 17847 17693
refl 17846
law 17849
subst 17848 278 7249 7691 17850
= 17844 7695
refl 17843
law 17853
subst 17852 281 17640 17712 17854
subst 17845 17846 17641 17851 17855
* 6736 1
+ 289 279
= 17857 17858
* 262 1
+ 279 46
= 17860 17861
all 17862
spec 67 78 1796
spec 17863 77 17864
spec 17859 5 17865
subst 17842 17843 17641 17856 17866
= 17633 17639
= 83 241
spec 15 77 1796
spec 17869 78 17870
refl 285
law 17872
subst 17868 79 17839 17871 17873
subst 17838 17840 17641 17867 17874
refl 287
law 17876
subst 17837 285 17641 17875 17877
subst 17638 17794 17730 17835 17878
subst 17638 17730 17643 17793 17879
subst 17638 17643 283 17728 17880
+ 17633 51
= 17634 17882
= 1 111
refl 76
law 17885
subst 17884 76 79 1796 17886
refl 17632
law 17888
subst 17883 79 76 17887 17889
subst 17635 287 283 17881 17890
+ 17639 17629
= 17630 17892
refl 277
law 17894
subst 17893 76 79 1796 17895
subst 17631 17632 283 17891 17896
* 5 17
+ 17898 7250
+ 7247 17899
+ 17701 17900
= 1 17630
+ 17701 7247
+ 17899 17903
* 17 78
+ 17905 7251
+ 17906 17535
= 17907 1
+ 17701 7476
+ 17898 17909
+ 7249 7478
+ 17905 17911
= 17912 1
+ 17898 7476
+ 17701 17914
+ 17905 7478
+ 7249 17916
+ 7249 1
= 17917 17918
+ 17905 7291
+ 17905 1
+ 7250 17921
= 17920 17922
+ 8016 8
+ 8016 1
+ 5 17925
= 17924 17926
all 17927
spec 34 17898 1796
spec 17928 7247 17929
spec 17923 7250 17930
refl 17915
law 17932
subst 17919 17914 17900 17931 17933
+ 17905 17918
+ 7249 17921
= 17935 17936
spec 17928 17701 17929
spec 17937 7476 17938
subst 17913 17915 17901 17934 17939
+ 7250 17903
+ 17898 17941
+ 7251 17535
+ 17905 17943
= 17944 17921
= 17943 1
+ 17701 7562
+ 7249 13591
= 17948 17918
refl 17947
law 17950
subst 17949 7562 7476 7566 17951
+ 7251 17918
+ 7249 7344
= 17953 17954
spec 7761 17701 7762
spec 17955 7247 17956
subst 17946 17947 17909 17952 17957
refl 17942
law 17959
subst 17945 17941 17909 17958 17960
+ 17906 1
+ 17905 7344
= 17962 17963
+ 8016 5
+ 17965 1
= 17966 17924
all 17967
spec 23 17898 1796
spec 17968 7250 17969
spec 17964 17903 17970
subst 17908 17942 17910 17961 17971
subst 17908 17910 17901 17940 17972
+ 17899 276
+ 17906 17629
= 17975 17962
= 17629 1
* 17839 1
* 6736 5
= 17979 1
+ 291 289
+ 278 288
= 17982 1
+ 17701 289
+ 7249 288
= 17985 17918
refl 17984
law 17987
subst 17986 289 7247 7572 17988
= 17982 7576
spec 17710 1 17711
refl 17981
law 17992
subst 17990 291 17701 17991 17993
subst 17983 17984 17903 17989 17994
spec 17859 1 17865
subst 17980 17981 17903 17995 17996
= 17629 51
refl 276
law 17999
subst 17998 79 17839 17871 18000
subst 17977 17978 17903 17997 18001
refl 17974
law 18003
subst 17976 276 17903 18002 18004
+ 1 17629
= 17630 18006
= 17628 1
* 17798 5
* 237 17
= 18010 1
+ 56 288
+ 14885 435
= 18013 1
+ 17898 288
+ 17905 435
= 18016 17921
refl 18015
law 18018
subst 18017 288 7250 7581 18019
= 18013 7967
spec 17702 5 17703
refl 18012
law 18023
subst 18021 56 17898 18022 18024
subst 18014 18015 17899 18020 18025
spec 17818 5 17824
subst 18011 18012 17899 18026 18027
= 17628 17639
refl 275
law 18030
subst 18029 76 17798 17828 18031
subst 18008 18009 17899 18028 18032
subst 18007 275 17899 18033 17895
subst 17631 17974 17904 18005 18034
subst 17631 17904 17901 17973 18035
subst 17902 277 17901 18036 17895
+ 17701 17898
+ 7476 18038
+ 7249 17905
+ 7478 18040
= 18041 1
+ 17701 17899
+ 7247 18043
+ 7250 17918
+ 7249 7291
= 18045 18046
+ 5 7344
= 7892 18048
all 18049
spec 34 7247 1796
spec 18050 17701 18051
spec 18047 17899 18052
+ 7250 18038
+ 7247 18054
+ 7251 18040
+ 7250 18056
= 18057 7291
= 18056 1
+ 7250 17898
+ 17701 18060
+ 7251 17905
+ 7249 18062
= 18063 17918
spec 7564 17898 7565
refl 18061
law 18066
subst 18064 18060 17899 18065 18067
spec 17955 17898 17956
subst 18059 18061 18043 18068 18069
refl 18055
law 18071
subst 18058 18054 18043 18070 18072
spec 17593 18038 17594
subst 18042 18055 18044 18073 18074
subst 18042 18044 17901 18053 18075
+ 7476 292
+ 7478 17625
= 18078 17591
= 17625 1
+ 17898 17701
+ 1 17905
= 17921 18082
spec 15 17898 1796
spec 18083 17701 18084
+ 17898 291
+ 17905 278
= 18087 17921
refl 18086
law 18089
subst 18088 291 17701 17991 18090
+ 1 278
= 17625 18092
refl 292
law 18094
subst 18093 56 17898 18022 18095
subst 18080 18086 18081 18091 18096
subst 18080 18081 18038 18085 18097
refl 18077
law 18099
subst 18079 292 18038 18098 18100
+ 1 17625
= 17626 18102
refl 293
law 18104
subst 18103 290 7476 7586 18105
subst 17627 18077 18039 18101 18106
subst 17627 18039 17901 18076 18107
subst 17627 17901 277 18037 18108
subst 17627 277 283 17897 18109
intro 18110
gen 18111
gen 18112
gen 18113
gen 18114
gen 18115
gen 18116
mp 617 17624 18117
intro 18118
* 10079 77
* 10083 78
+ 18120 18121
* 10094 17
* 10089 5
+ 18123 18124
+ 18122 18125
* 94 7244
* 144 7267
+ 18127 18128
* 97 8011
* 101 8036
+ 18130 18131
+ 18129 18132
+ 18126 18133
= 18134 1
* 1 1310
* 1 1300
* 1 1320
* 1 1329
* 1 1301
* 1 1309
* 1 1330
* 1 1319
* 1 1317
* 1 1326
* 1 1327
* 1 1316
* 5 1310
* 5 1300
* 5 1320
* 5 1329
* 5 1301
* 5 1309
* 5 1330
* 5 1319
* 5 1317
* 5 1326
* 5 1327
* 5 1316
* 17 1310
* 17 1300
* 17 1301
* 17 1309
* 17 1298
* 17 1306
* 17 1307
* 17 1297
* 78 1310
* 78 1300
* 78 1301
* 78 1309
* 78 1298
* 78 1306
* 78 1307
* 78 1297
+ 18174 18175
+ 18173 18176
+ 18172 18177
+ 18171 18178
+ 18170 18179
+ 18169 18180
+ 18168 18181
+ 18167 18182
+ 18166 18183
+ 18165 18184
+ 18164 18185
+ 18163 18186
+ 18162 18187
+ 18161 18188
+ 18160 18189
+ 18159 18190
+ 18158 18191
+ 18157 18192
+ 18156 18193
+ 18155 18194
+ 18154 18195
+ 18153 18196
+ 18152 18197
+ 18151 18198
+ 18150 18199
+ 18149 18200
+ 18148 18201
+ 18147 18202
+ 18146 18203
+ 18145 18204
+ 18144 18205
+ 18143 18206
+ 18142 18207
+ 18141 18208
+ 18140 18209
+ 18139 18210
+ 18138 18211
+ 18137 18212
+ 18136 18213
* 10083 77
* 10079 78
+ 18215 18216
* 10089 17
* 10094 5
+ 18218 18219
+ 18217 18220
* 144 7244
* 94 7267
+ 18222 18223
* 101 8011
* 97 8036
+ 18225 18226
+ 18224 18227
+ 18221 18228
= 1 18229
= 18229 1
+ 18173 18174
+ 18171 18232
+ 18168 18233
+ 18167 18234
+ 18164 18235
+ 18162 18236
+ 18161 18237
+ 18159 18238
+ 18156 18239
+ 18155 18240
+ 18152 18241
+ 18150 18242
+ 18149 18243
+ 18146 18244
+ 18145 18245
+ 18142 18246
+ 18141 18247
+ 18139 18248
+ 18136 18249
+ 18172 18175
+ 18170 18251
+ 18169 18252
+ 18166 18253
+ 18165 18254
+ 18163 18255
+ 18160 18256
+ 18158 18257
+ 18157 18258
+ 18154 18259
+ 18153 18260
+ 18151 18261
+ 18148 18262
+ 18147 18263
+ 18144 18264
+ 18143 18265
+ 18140 18266
+ 18138 18267
+ 18137 18268
+ 18250 18269
* 5 1233
* 5 1298
* 5 1306
* 5 1307
* 5 762
* 17 1330
* 17 1319
* 17 1326
* 17 1250
* 17 1316
* 17 780
* 78 1330
* 78 1326
* 78 14106
* 77 1309
* 77 1298
* 77 1260
* 77 788
+ 18287 18288
+ 18286 18289
+ 18285 18290
+ 18284 18291
+ 18175 18292
+ 18283 18293
+ 18282 18294
+ 18281 18295
+ 18280 18296
+ 18279 18297
+ 18278 18298
+ 18277 18299
+ 18276 18300
+ 18275 18301
+ 18274 18302
+ 18273 18303
+ 18272 18304
+ 18271 18305
+ 18153 18306
* 5 1250
* 5 780
* 17 1233
* 17 762
* 78 1260
* 78 788
* 77 1330
* 77 1326
* 77 1297
* 77 14106
+ 18316 18317
+ 18315 18318
+ 18314 18319
+ 18313 18320
+ 18312 18321
+ 18172 18322
+ 18171 18323
+ 18311 18324
+ 18166 18325
+ 18165 18326
+ 18164 18327
+ 18310 18328
+ 18163 18329
+ 18309 18330
+ 18159 18331
+ 18308 18332
+ 18157 18333
+ 18155 18334
+ 18154 18335
+ 18307 18336
= 18337 1
+ 18249 18269
+ 18136 18339
+ 18306 18336
+ 18153 18341
+ 18153 1
= 18342 18343
= 18341 1
+ 18138 18210
+ 18137 18346
+ 18139 18347
+ 18288 18317
+ 18287 18349
+ 18316 18350
+ 18286 18351
+ 18315 18352
+ 18314 18353
+ 18285 18354
+ 18284 18355
+ 18313 18356
+ 18312 18357
+ 18175 18358
+ 18172 18359
+ 18283 18360
+ 18282 18361
+ 18171 18362
+ 18281 18363
+ 18311 18364
+ 18166 18365
+ 18280 18366
+ 18279 18367
+ 18165 18368
+ 18164 18369
+ 18278 18370
+ 18310 18371
+ 18277 18372
+ 18276 18373
+ 18163 18374
+ 18309 18375
+ 18275 18376
+ 18274 18377
+ 18159 18378
+ 18308 18379
+ 18273 18380
+ 18272 18381
+ 18157 18382
+ 18155 18383
+ 18154 18384
+ 18271 18385
= 18386 1
+ 18139 18346
+ 18137 18388
+ 18271 18384
+ 18154 18390
+ 18154 1
= 18391 18392
+ 18155 1
+ 18271 18394
+ 18271 1
+ 18155 18396
= 18395 18397
* 17 1259
+ 18399 8
+ 18399 1
+ 5 18401
= 18400 18402
all 18403
spec 34 18139 1796
spec 18404 18138 18405
spec 18398 18210 18406
refl 18389
law 18408
subst 18393 18388 18212 18407 18409
+ 18271 18392
+ 18154 18396
= 18411 18412
spec 18404 18137 18405
spec 18413 18346 18414
subst 18387 18389 18213 18410 18415
+ 18248 18269
+ 18139 18417
+ 18305 18336
+ 18271 18419
= 18420 18396
= 18419 1
+ 18140 18208
+ 18138 18423
+ 18137 18424
+ 18141 18425
+ 18157 18381
+ 18155 18427
+ 18154 18428
+ 18272 18429
= 18430 1
+ 18141 18424
+ 18137 18432
+ 18272 18428
+ 18154 18434
= 18435 18392
= 18434 1
+ 18141 18423
+ 18138 18438
+ 18272 18427
+ 18155 18440
= 18441 18394
+ 18157 1
+ 18272 18443
+ 18272 1
+ 18157 18445
= 18444 18446
+ 18167 8
+ 18167 1
+ 5 18449
= 18448 18450
all 18451
spec 34 18141 1796
spec 18452 18140 18453
spec 18447 18208 18454
refl 18439
law 18456
subst 18442 18438 18210 18455 18457
+ 18272 18394
+ 18155 18445
= 18459 18460
spec 18452 18138 18453
spec 18461 18423 18462
subst 18437 18439 18346 18458 18463
refl 18433
law 18465
subst 18436 18432 18346 18464 18466
+ 18272 18392
+ 18154 18445
= 18468 18469
spec 18452 18137 18453
spec 18470 18424 18471
subst 18431 18433 18347 18467 18472
+ 18247 18269
+ 18141 18474
+ 18304 18336
+ 18272 18476
= 18477 18445
= 18476 1
+ 18140 18207
+ 18138 18480
+ 18137 18481
+ 18142 18482
+ 18157 18380
+ 18155 18484
+ 18154 18485
+ 18273 18486
= 18487 1
+ 18142 18481
+ 18137 18489
+ 18273 18485
+ 18154 18491
= 18492 18392
= 18491 1
+ 18142 18480
+ 18138 18495
+ 18273 18484
+ 18155 18497
= 18498 18394
+ 18273 18443
+ 18273 1
+ 18157 18501
= 18500 18502
* 17 1260
+ 18504 8
+ 18504 1
+ 5 18506
= 18505 18507
all 18508
spec 34 18142 1796
spec 18509 18140 18510
spec 18503 18207 18511
refl 18496
law 18513
subst 18499 18495 18423 18512 18514
+ 18273 18394
+ 18155 18501
= 18516 18517
spec 18509 18138 18510
spec 18518 18480 18519
subst 18494 18496 18424 18515 18520
refl 18490
law 18522
subst 18493 18489 18424 18521 18523
+ 18273 18392
+ 18154 18501
= 18525 18526
spec 18509 18137 18510
spec 18527 18481 18528
subst 18488 18490 18425 18524 18529
+ 18246 18269
+ 18142 18531
+ 18303 18336
+ 18273 18533
= 18534 18501
= 18533 1
+ 18144 18204
+ 18143 18537
+ 18140 18538
+ 18138 18539
+ 18137 18540
+ 18145 18541
+ 18159 18377
+ 18308 18543
+ 18157 18544
+ 18155 18545
+ 18154 18546
+ 18274 18547
= 18548 1
+ 18145 18540
+ 18137 18550
+ 18274 18546
+ 18154 18552
= 18553 18392
= 18552 1
+ 18145 18539
+ 18138 18556
+ 18274 18545
+ 18155 18558
= 18559 18394
= 18558 1
+ 18145 18538
+ 18140 18562
+ 18274 18544
+ 18157 18564
= 18565 18443
= 18564 1
+ 18145 18537
+ 18143 18568
+ 18274 18543
+ 18308 18570
+ 18308 1
= 18571 18572
+ 18159 1
+ 18274 18574
+ 18274 1
+ 18159 18576
= 18575 18577
* 17 788
+ 18579 8
+ 18579 1
+ 5 18581
= 18580 18582
all 18583
spec 34 18145 1796
spec 18584 18144 18585
spec 18578 18204 18586
refl 18569
law 18588
subst 18573 18568 18206 18587 18589
+ 18274 18572
+ 18308 18576
= 18591 18592
spec 18584 18143 18585
spec 18593 18537 18594
subst 18567 18569 18207 18590 18595
refl 18563
law 18597
subst 18566 18562 18207 18596 18598
+ 18274 18443
+ 18157 18576
= 18600 18601
spec 18584 18140 18585
spec 18602 18538 18603
subst 18561 18563 18480 18599 18604
refl 18557
law 18606
subst 18560 18556 18480 18605 18607
+ 18274 18394
+ 18155 18576
= 18609 18610
spec 18584 18138 18585
spec 18611 18539 18612
subst 18555 18557 18481 18608 18613
refl 18551
law 18615
subst 18554 18550 18481 18614 18616
+ 18274 18392
+ 18154 18576
= 18618 18619
spec 18584 18137 18585
spec 18620 18540 18621
subst 18549 18551 18482 18617 18622
+ 18245 18269
+ 18145 18624
+ 18302 18336
+ 18274 18626
= 18627 18576
= 18626 1
+ 18144 18203
+ 18143 18630
+ 18140 18631
+ 18138 18632
+ 18137 18633
+ 18146 18634
+ 18159 18376
+ 18308 18636
+ 18157 18637
+ 18155 18638
+ 18154 18639
+ 18275 18640
= 18641 1
+ 18146 18633
+ 18137 18643
+ 18275 18639
+ 18154 18645
= 18646 18392
= 18645 1
+ 18146 18632
+ 18138 18649
+ 18275 18638
+ 18155 18651
= 18652 18394
= 18651 1
+ 18146 18631
+ 18140 18655
+ 18275 18637
+ 18157 18657
= 18658 18443
= 18657 1
+ 18146 18630
+ 18143 18661
+ 18275 18636
+ 18308 18663
= 18664 18572
+ 18275 18574
+ 18275 1
+ 18159 18667
= 18666 18668
* 17 789
+ 18670 8
+ 18670 1
+ 5 18672
= 18671 18673
all 18674
spec 34 18146 1796
spec 18675 18144 18676
spec 18669 18203 18677
refl 18662
law 18679
subst 18665 18661 18537 18678 18680
+ 18275 18572
+ 18308 18667
= 18682 18683
spec 18675 18143 18676
spec 18684 18630 18685
subst 18660 18662 18538 18681 18686
refl 18656
law 18688
subst 18659 18655 18538 18687 18689
+ 18275 18443
+ 18157 18667
= 18691 18692
spec 18675 18140 18676
spec 18693 18631 18694
subst 18654 18656 18539 18690 18695
refl 18650
law 18697
subst 18653 18649 18539 18696 18698
+ 18275 18394
+ 18155 18667
= 18700 18701
spec 18675 18138 18676
spec 18702 18632 18703
subst 18648 18650 18540 18699 18704
refl 18644
law 18706
subst 18647 18643 18540 18705 18707
+ 18275 18392
+ 18154 18667
= 18709 18710
spec 18675 18137 18676
spec 18711 18633 18712
subst 18642 18644 18541 18708 18713
+ 18244 18269
+ 18146 18715
+ 18301 18336
+ 18275 18717
= 18718 18667
= 18717 1
+ 18148 18200
+ 18147 18721
+ 18144 18722
+ 18143 18723
+ 18140 18724
+ 18138 18725
+ 18137 18726
+ 18149 18727
+ 18163 18373
+ 18309 18729
+ 18159 18730
+ 18308 18731
+ 18157 18732
+ 18155 18733
+ 18154 18734
+ 18276 18735
= 18736 1
+ 18149 18726
+ 18137 18738
+ 18276 18734
+ 18154 18740
= 18741 18392
= 18740 1
+ 18149 18725
+ 18138 18744
+ 18276 18733
+ 18155 18746
= 18747 18394
= 18746 1
+ 18149 18724
+ 18140 18750
+ 18276 18732
+ 18157 18752
= 18753 18443
= 18752 1
+ 18149 18723
+ 18143 18756
+ 18276 18731
+ 18308 18758
= 18759 18572
= 18758 1
+ 18149 18722
+ 18144 18762
+ 18276 18730
+ 18159 18764
= 18765 18574
= 18764 1
+ 18149 18721
+ 18147 18768
+ 18276 18729
+ 18309 18770
+ 18309 1
= 18771 18772
+ 18163 1
+ 18276 18774
+ 18276 1
+ 18163 18776
= 18775 18777
+ 18173 8
+ 18173 1
+ 5 18780
= 18779 18781
all 18782
spec 34 18149 1796
spec 18783 18148 18784
spec 18778 18200 18785
refl 18769
law 18787
subst 18773 18768 18202 18786 18788
+ 18276 18772
+ 18309 18776
= 18790 18791
spec 18783 18147 18784
spec 18792 18721 18793
subst 18767 18769 18203 18789 18794
refl 18763
law 18796
subst 18766 18762 18203 18795 18797
+ 18276 18574
+ 18159 18776
= 18799 18800
spec 18783 18144 18784
spec 18801 18722 18802
subst 18761 18763 18630 18798 18803
refl 18757
law 18805
subst 18760 18756 18630 18804 18806
+ 18276 18572
+ 18308 18776
= 18808 18809
spec 18783 18143 18784
spec 18810 18723 18811
subst 18755 18757 18631 18807 18812
refl 18751
law 18814
subst 18754 18750 18631 18813 18815
+ 18276 18443
+ 18157 18776
= 18817 18818
spec 18783 18140 18784
spec 18819 18724 18820
subst 18749 18751 18632 18816 18821
refl 18745
law 18823
subst 18748 18744 18632 18822 18824
+ 18276 18394
+ 18155 18776
= 18826 18827
spec 18783 18138 18784
spec 18828 18725 18829
subst 18743 18745 18633 18825 18830
refl 18739
law 18832
subst 18742 18738 18633 18831 18833
+ 18276 18392
+ 18154 18776
= 18835 18836
spec 18783 18137 18784
spec 18837 18726 18838
subst 18737 18739 18634 18834 18839
+ 18243 18269
+ 18149 18841
+ 18300 18336
+ 18276 18843
= 18844 18776
= 18843 1
+ 18148 18199
+ 18147 18847
+ 18144 18848
+ 18143 18849
+ 18140 18850
+ 18138 18851
+ 18137 18852
+ 18150 18853
+ 18163 18372
+ 18309 18855
+ 18159 18856
+ 18308 18857
+ 18157 18858
+ 18155 18859
+ 18154 18860
+ 18277 18861
= 18862 1
+ 18150 18852
+ 18137 18864
+ 18277 18860
+ 18154 18866
= 18867 18392
= 18866 1
+ 18150 18851
+ 18138 18870
+ 18277 18859
+ 18155 18872
= 18873 18394
= 18872 1
+ 18150 18850
+ 18140 18876
+ 18277 18858
+ 18157 18878
= 18879 18443
= 18878 1
+ 18150 18849
+ 18143 18882
+ 18277 18857
+ 18308 18884
= 18885 18572
= 18884 1
+ 18150 18848
+ 18144 18888
+ 18277 18856
+ 18159 18890
= 18891 18574
= 18890 1
+ 18150 18847
+ 18147 18894
+ 18277 18855
+ 18309 18896
= 18897 18772
+ 18277 18774
+ 18277 1
+ 18163 18900
= 18899 18901
* 78 1250
+ 18903 8
+ 18903 1
+ 5 18905
= 18904 18906
all 18907
spec 34 18150 1796
spec 18908 18148 18909
spec 18902 18199 18910
refl 18895
law 18912
subst 18898 18894 18721 18911 18913
+ 18277 18772
+ 18309 18900
= 18915 18916
spec 18908 18147 18909
spec 18917 18847 18918
subst 18893 18895 18722 18914 18919
refl 18889
law 18921
subst 18892 18888 18722 18920 18922
+ 18277 18574
+ 18159 18900
= 18924 18925
spec 18908 18144 18909
spec 18926 18848 18927
subst 18887 18889 18723 18923 18928
refl 18883
law 18930
subst 18886 18882 18723 18929 18931
+ 18277 18572
+ 18308 18900
= 18933 18934
spec 18908 18143 18909
spec 18935 18849 18936
subst 18881 18883 18724 18932 18937
refl 18877
law 18939
subst 18880 18876 18724 18938 18940
+ 18277 18443
+ 18157 18900
= 18942 18943
spec 18908 18140 18909
spec 18944 18850 18945
subst 18875 18877 18725 18941 18946
refl 18871
law 18948
subst 18874 18870 18725 18947 18949
+ 18277 18394
+ 18155 18900
= 18951 18952
spec 18908 18138 18909
spec 18953 18851 18954
subst 18869 18871 18726 18950 18955
refl 18865
law 18957
subst 18868 18864 18726 18956 18958
+ 18277 18392
+ 18154 18900
= 18960 18961
spec 18908 18137 18909
spec 18962 18852 18963
subst 18863 18865 18727 18959 18964
+ 18242 18269
+ 18150 18966
+ 18299 18336
+ 18277 18968
= 18969 18900
= 18968 1
+ 18151 18197
+ 18148 18972
+ 18147 18973
+ 18144 18974
+ 18143 18975
+ 18140 18976
+ 18138 18977
+ 18137 18978
+ 18152 18979
+ 18310 18370
+ 18163 18981
+ 18309 18982
+ 18159 18983
+ 18308 18984
+ 18157 18985
+ 18155 18986
+ 18154 18987
+ 18278 18988
= 18989 1
+ 18152 18978
+ 18137 18991
+ 18278 18987
+ 18154 18993
= 18994 18392
= 18993 1
+ 18152 18977
+ 18138 18997
+ 18278 18986
+ 18155 18999
= 19000 18394
= 18999 1
+ 18152 18976
+ 18140 19003
+ 18278 18985
+ 18157 19005
= 19006 18443
= 19005 1
+ 18152 18975
+ 18143 19009
+ 18278 18984
+ 18308 19011
= 19012 18572
= 19011 1
+ 18152 18974
+ 18144 19015
+ 18278 18983
+ 18159 19017
= 19018 18574
= 19017 1
+ 18152 18973
+ 18147 19021
+ 18278 18982
+ 18309 19023
= 19024 18772
= 19023 1
+ 18152 18972
+ 18148 19027
+ 18278 18981
+ 18163 19029
= 19030 18774
+ 18310 1
+ 18278 19032
+ 18278 1
+ 18310 19034
= 19033 19035
+ 18174 8
+ 18174 1
+ 5 19038
= 19037 19039
all 19040
spec 34 18152 1796
spec 19041 18151 19042
spec 19036 18197 19043
refl 19028
law 19045
subst 19031 19027 18199 19044 19046
+ 18278 18774
+ 18163 19034
= 19048 19049
spec 19041 18148 19042
spec 19050 18972 19051
subst 19026 19028 18847 19047 19052
refl 19022
law 19054
subst 19025 19021 18847 19053 19055
+ 18278 18772
+ 18309 19034
= 19057 19058
spec 19041 18147 19042
spec 19059 18973 19060
subst 19020 19022 18848 19056 19061
refl 19016
law 19063
subst 19019 19015 18848 19062 19064
+ 18278 18574
+ 18159 19034
= 19066 19067
spec 19041 18144 19042
spec 19068 18974 19069
subst 19014 19016 18849 19065 19070
refl 19010
law 19072
subst 19013 19009 18849 19071 19073
+ 18278 18572
+ 18308 19034
= 19075 19076
spec 19041 18143 19042
spec 19077 18975 19078
subst 19008 19010 18850 19074 19079
refl 19004
law 19081
subst 19007 19003 18850 19080 19082
+ 18278 18443
+ 18157 19034
= 19084 19085
spec 19041 18140 19042
spec 19086 18976 19087
subst 19002 19004 18851 19083 19088
refl 18998
law 19090
subst 19001 18997 18851 19089 19091
+ 18278 18394
+ 18155 19034
= 19093 19094
spec 19041 18138 19042
spec 19095 18977 19096
subst 18996 18998 18852 19092 19097
refl 18992
law 19099
subst 18995 18991 18852 19098 19100
+ 18278 18392
+ 18154 19034
= 19102 19103
spec 19041 18137 19042
spec 19104 18978 19105
subst 18990 18992 18853 19101 19106
+ 18241 18269
+ 18152 19108
+ 18298 18336
+ 18278 19110
= 19111 19034
= 19110 1
+ 18154 18194
+ 18153 19114
+ 18151 19115
+ 18148 19116
+ 18147 19117
+ 18144 19118
+ 18143 19119
+ 18140 19120
+ 18138 19121
+ 18137 19122
+ 18155 19123
+ 18165 18367
+ 18164 19125
+ 18310 19126
+ 18163 19127
+ 18309 19128
+ 18159 19129
+ 18308 19130
+ 18157 19131
+ 18155 19132
+ 18154 19133
+ 18279 19134
= 19135 1
+ 18155 19122
+ 18137 19137
+ 18279 19133
+ 18154 19139
= 19140 18392
= 19139 1
+ 18155 19121
+ 18138 19143
+ 18279 19132
+ 18155 19145
= 19146 18394
= 19145 1
+ 18155 19120
+ 18140 19149
+ 18279 19131
+ 18157 19151
= 19152 18443
= 19151 1
+ 18155 19119
+ 18143 19155
+ 18279 19130
+ 18308 19157
= 19158 18572
= 19157 1
+ 18155 19118
+ 18144 19161
+ 18279 19129
+ 18159 19163
= 19164 18574
= 19163 1
+ 18155 19117
+ 18147 19167
+ 18279 19128
+ 18309 19169
= 19170 18772
= 19169 1
+ 18155 19116
+ 18148 19173
+ 18279 19127
+ 18163 19175
= 19176 18774
= 19175 1
+ 18155 19115
+ 18151 19179
+ 18279 19126
+ 18310 19181
= 19182 19032
= 19181 1
+ 18155 19114
+ 18153 19185
+ 18279 19125
+ 18164 19187
+ 18164 1
= 19188 19189
+ 18165 1
+ 18279 19191
+ 18279 1
+ 18165 19193
= 19192 19194
* 78 1249
+ 19196 8
+ 19196 1
+ 5 19198
= 19197 19199
all 19200
spec 34 18155 1796
spec 19201 18154 19202
spec 19195 18194 19203
refl 19186
law 19205
subst 19190 19185 18196 19204 19206
+ 18279 19189
+ 18164 19193
= 19208 19209
spec 19201 18153 19202
spec 19210 19114 19211
subst 19184 19186 18197 19207 19212
refl 19180
law 19214
subst 19183 19179 18197 19213 19215
+ 18279 19032
+ 18310 19193
= 19217 19218
spec 19201 18151 19202
spec 19219 19115 19220
subst 19178 19180 18972 19216 19221
refl 19174
law 19223
subst 19177 19173 18972 19222 19224
+ 18279 18774
+ 18163 19193
= 19226 19227
spec 19201 18148 19202
spec 19228 19116 19229
subst 19172 19174 18973 19225 19230
refl 19168
law 19232
subst 19171 19167 18973 19231 19233
+ 18279 18772
+ 18309 19193
= 19235 19236
spec 19201 18147 19202
spec 19237 19117 19238
subst 19166 19168 18974 19234 19239
refl 19162
law 19241
subst 19165 19161 18974 19240 19242
+ 18279 18574
+ 18159 19193
= 19244 19245
spec 19201 18144 19202
spec 19246 19118 19247
subst 19160 19162 18975 19243 19248
refl 19156
law 19250
subst 19159 19155 18975 19249 19251
+ 18279 18572
+ 18308 19193
= 19253 19254
spec 19201 18143 19202
spec 19255 19119 19256
subst 19154 19156 18976 19252 19257
refl 19150
law 19259
subst 19153 19149 18976 19258 19260
+ 18279 18443
+ 18157 19193
= 19262 19263
spec 19201 18140 19202
spec 19264 19120 19265
subst 19148 19150 18977 19261 19266
refl 19144
law 19268
subst 19147 19143 18977 19267 19269
+ 18279 18394
+ 18155 19193
= 19271 19272
spec 19201 18138 19202
spec 19273 19121 19274
subst 19142 19144 18978 19270 19275
refl 19138
law 19277
subst 19141 19137 18978 19276 19278
+ 18279 18392
+ 18154 19193
= 19280 19281
spec 19201 18137 19202
spec 19282 19122 19283
subst 19136 19138 18979 19279 19284
+ 18240 18269
+ 18155 19286
+ 18297 18336
+ 18279 19288
= 19289 19193
= 19288 1
+ 18154 18193
+ 18153 19292
+ 18151 19293
+ 18148 19294
+ 18147 19295
+ 18144 19296
+ 18143 19297
+ 18140 19298
+ 18138 19299
+ 18137 19300
+ 18156 19301
+ 18165 18366
+ 18164 19303
+ 18310 19304
+ 18163 19305
+ 18309 19306
+ 18159 19307
+ 18308 19308
+ 18157 19309
+ 18155 19310
+ 18154 19311
+ 18280 19312
= 19313 1
+ 18156 19300
+ 18137 19315
+ 18280 19311
+ 18154 19317
= 19318 18392
= 19317 1
+ 18156 19299
+ 18138 19321
+ 18280 19310
+ 18155 19323
= 19324 18394
= 19323 1
+ 18156 19298
+ 18140 19327
+ 18280 19309
+ 18157 19329
= 19330 18443
= 19329 1
+ 18156 19297
+ 18143 19333
+ 18280 19308
+ 18308 19335
= 19336 18572
= 19335 1
+ 18156 19296
+ 18144 19339
+ 18280 19307
+ 18159 19341
= 19342 18574
= 19341 1
+ 18156 19295
+ 18147 19345
+ 18280 19306
+ 18309 19347
= 19348 18772
= 19347 1
+ 18156 19294
+ 18148 19351
+ 18280 19305
+ 18163 19353
= 19354 18774
= 19353 1
+ 18156 19293
+ 18151 19357
+ 18280 19304
+ 18310 19359
= 19360 19032
= 19359 1
+ 18156 19292
+ 18153 19363
+ 18280 19303
+ 18164 19365
= 19366 19189
+ 18280 19191
+ 18280 1
+ 18165 19369
= 19368 19370
* 78 780
+ 19372 8
+ 19372 1
+ 5 19374
= 19373 19375
all 19376
spec 34 18156 1796
spec 19377 18154 19378
spec 19371 18193 19379
refl 19364
law 19381
subst 19367 19363 19114 19380 19382
+ 18280 19189
+ 18164 19369
= 19384 19385
spec 19377 18153 19378
spec 19386 19292 19387
subst 19362 19364 19115 19383 19388
refl 19358
law 19390
subst 19361 19357 19115 19389 19391
+ 18280 19032
+ 18310 19369
= 19393 19394
spec 19377 18151 19378
spec 19395 19293 19396
subst 19356 19358 19116 19392 19397
refl 19352
law 19399
subst 19355 19351 19116 19398 19400
+ 18280 18774
+ 18163 19369
= 19402 19403
spec 19377 18148 19378
spec 19404 19294 19405
subst 19350 19352 19117 19401 19406
refl 19346
law 19408
subst 19349 19345 19117 19407 19409
+ 18280 18772
+ 18309 19369
= 19411 19412
spec 19377 18147 19378
spec 19413 19295 19414
subst 19344 19346 19118 19410 19415
refl 19340
law 19417
subst 19343 19339 19118 19416 19418
+ 18280 18574
+ 18159 19369
= 19420 19421
spec 19377 18144 19378
spec 19422 19296 19423
subst 19338 19340 19119 19419 19424
refl 19334
law 19426
subst 19337 19333 19119 19425 19427
+ 18280 18572
+ 18308 19369
= 19429 19430
spec 19377 18143 19378
spec 19431 19297 19432
subst 19332 19334 19120 19428 19433
refl 19328
law 19435
subst 19331 19327 19120 19434 19436
+ 18280 18443
+ 18157 19369
= 19438 19439
spec 19377 18140 19378
spec 19440 19298 19441
subst 19326 19328 19121 19437 19442
refl 19322
law 19444
subst 19325 19321 19121 19443 19445
+ 18280 18394
+ 18155 19369
= 19447 19448
spec 19377 18138 19378
spec 19449 19299 19450
subst 19320 19322 19122 19446 19451
refl 19316
law 19453
subst 19319 19315 19122 19452 19454
+ 18280 18392
+ 18154 19369
= 19456 19457
spec 19377 18137 19378
spec 19458 19300 19459
subst 19314 19316 19123 19455 19460
+ 18239 18269
+ 18156 19462
+ 18296 18336
+ 18280 19464
= 19465 19369
= 19464 1
+ 18158 18190
+ 18157 19468
+ 18154 19469
+ 18153 19470
+ 18151 19471
+ 18148 19472
+ 18147 19473
+ 18144 19474
+ 18143 19475
+ 18140 19476
+ 18138 19477
+ 18137 19478
+ 18159 19479
+ 18311 18363
+ 18166 19481
+ 18165 19482
+ 18164 19483
+ 18310 19484
+ 18163 19485
+ 18309 19486
+ 18159 19487
+ 18308 19488
+ 18157 19489
+ 18155 19490
+ 18154 19491
+ 18281 19492
= 19493 1
+ 18159 19478
+ 18137 19495
+ 18281 19491
+ 18154 19497
= 19498 18392
= 19497 1
+ 18159 19477
+ 18138 19501
+ 18281 19490
+ 18155 19503
= 19504 18394
= 19503 1
+ 18159 19476
+ 18140 19507
+ 18281 19489
+ 18157 19509
= 19510 18443
= 19509 1
+ 18159 19475
+ 18143 19513
+ 18281 19488
+ 18308 19515
= 19516 18572
= 19515 1
+ 18159 19474
+ 18144 19519
+ 18281 19487
+ 18159 19521
= 19522 18574
= 19521 1
+ 18159 19473
+ 18147 19525
+ 18281 19486
+ 18309 19527
= 19528 18772
= 19527 1
+ 18159 19472
+ 18148 19531
+ 18281 19485
+ 18163 19533
= 19534 18774
= 19533 1
+ 18159 19471
+ 18151 19537
+ 18281 19484
+ 18310 19539
= 19540 19032
= 19539 1
+ 18159 19470
+ 18153 19543
+ 18281 19483
+ 18164 19545
= 19546 19189
= 19545 1
+ 18159 19469
+ 18154 19549
+ 18281 19482
+ 18165 19551
= 19552 19191
= 19551 1
+ 18159 19468
+ 18157 19555
+ 18281 19481
+ 18166 19557
+ 18166 1
= 19558 19559
+ 18311 1
+ 18281 19561
+ 18281 1
+ 18311 19563
= 19562 19564
* 78 779
+ 19566 8
+ 19566 1
+ 5 19568
= 19567 19569
all 19570
spec 34 18159 1796
spec 19571 18158 19572
spec 19565 18190 19573
refl 19556
law 19575
subst 19560 19555 18192 19574 19576
+ 18281 19559
+ 18166 19563
= 19578 19579
spec 19571 18157 19572
spec 19580 19468 19581
subst 19554 19556 18193 19577 19582
refl 19550
law 19584
subst 19553 19549 18193 19583 19585
+ 18281 19191
+ 18165 19563
= 19587 19588
spec 19571 18154 19572
spec 19589 19469 19590
subst 19548 19550 19292 19586 19591
refl 19544
law 19593
subst 19547 19543 19292 19592 19594
+ 18281 19189
+ 18164 19563
= 19596 19597
spec 19571 18153 19572
spec 19598 19470 19599
subst 19542 19544 19293 19595 19600
refl 19538
law 19602
subst 19541 19537 19293 19601 19603
+ 18281 19032
+ 18310 19563
= 19605 19606
spec 19571 18151 19572
spec 19607 19471 19608
subst 19536 19538 19294 19604 19609
refl 19532
law 19611
subst 19535 19531 19294 19610 19612
+ 18281 18774
+ 18163 19563
= 19614 19615
spec 19571 18148 19572
spec 19616 19472 19617
subst 19530 19532 19295 19613 19618
refl 19526
law 19620
subst 19529 19525 19295 19619 19621
+ 18281 18772
+ 18309 19563
= 19623 19624
spec 19571 18147 19572
spec 19625 19473 19626
subst 19524 19526 19296 19622 19627
refl 19520
law 19629
subst 19523 19519 19296 19628 19630
+ 18281 18574
+ 18159 19563
= 19632 19633
spec 19571 18144 19572
spec 19634 19474 19635
subst 19518 19520 19297 19631 19636
refl 19514
law 19638
subst 19517 19513 19297 19637 19639
+ 18281 18572
+ 18308 19563
= 19641 19642
spec 19571 18143 19572
spec 19643 19475 19644
subst 19512 19514 19298 19640 19645
refl 19508
law 19647
subst 19511 19507 19298 19646 19648
+ 18281 18443
+ 18157 19563
= 19650 19651
spec 19571 18140 19572
spec 19652 19476 19653
subst 19506 19508 19299 19649 19654
refl 19502
law 19656
subst 19505 19501 19299 19655 19657
+ 18281 18394
+ 18155 19563
= 19659 19660
spec 19571 18138 19572
spec 19661 19477 19662
subst 19500 19502 19300 19658 19663
refl 19496
law 19665
subst 19499 19495 19300 19664 19666
+ 18281 18392
+ 18154 19563
= 19668 19669
spec 19571 18137 19572
spec 19670 19478 19671
subst 19494 19496 19301 19667 19672
+ 18238 18269
+ 18159 19674
+ 18295 18336
+ 18281 19676
= 19677 19563
= 19676 1
+ 18160 18188
+ 18158 19680
+ 18157 19681
+ 18154 19682
+ 18153 19683
+ 18151 19684
+ 18148 19685
+ 18147 19686
+ 18144 19687
+ 18143 19688
+ 18140 19689
+ 18138 19690
+ 18137 19691
+ 18161 19692
+ 18171 18361
+ 18311 19694
+ 18166 19695
+ 18165 19696
+ 18164 19697
+ 18310 19698
+ 18163 19699
+ 18309 19700
+ 18159 19701
+ 18308 19702
+ 18157 19703
+ 18155 19704
+ 18154 19705
+ 18282 19706
= 19707 1
+ 18161 19691
+ 18137 19709
+ 18282 19705
+ 18154 19711
= 19712 18392
= 19711 1
+ 18161 19690
+ 18138 19715
+ 18282 19704
+ 18155 19717
= 19718 18394
= 19717 1
+ 18161 19689
+ 18140 19721
+ 18282 19703
+ 18157 19723
= 19724 18443
= 19723 1
+ 18161 19688
+ 18143 19727
+ 18282 19702
+ 18308 19729
= 19730 18572
= 19729 1
+ 18161 19687
+ 18144 19733
+ 18282 19701
+ 18159 19735
= 19736 18574
= 19735 1
+ 18161 19686
+ 18147 19739
+ 18282 19700
+ 18309 19741
= 19742 18772
= 19741 1
+ 18161 19685
+ 18148 19745
+ 18282 19699
+ 18163 19747
= 19748 18774
= 19747 1
+ 18161 19684
+ 18151 19751
+ 18282 19698
+ 18310 19753
= 19754 19032
= 19753 1
+ 18161 19683
+ 18153 19757
+ 18282 19697
+ 18164 19759
= 19760 19189
= 19759 1
+ 18161 19682
+ 18154 19763
+ 18282 19696
+ 18165 19765
= 19766 19191
= 19765 1
+ 18161 19681
+ 18157 19769
+ 18282 19695
+ 18166 19771
= 19772 19559
= 19771 1
+ 18161 19680
+ 18158 19775
+ 18282 19694
+ 18311 19777
= 19778 19561
+ 18171 1
+ 18282 19780
+ 18282 1
+ 18171 19782
= 19781 19783
* 77 1306
+ 19785 8
+ 19785 1
+ 5 19787
= 19786 19788
all 19789
spec 34 18161 1796
spec 19790 18160 19791
spec 19784 18188 19792
refl 19776
law 19794
subst 19779 19775 18190 19793 19795
+ 18282 19561
+ 18311 19782
= 19797 19798
spec 19790 18158 19791
spec 19799 19680 19800
subst 19774 19776 19468 19796 19801
refl 19770
law 19803
subst 19773 19769 19468 19802 19804
+ 18282 19559
+ 18166 19782
= 19806 19807
spec 19790 18157 19791
spec 19808 19681 19809
subst 19768 19770 19469 19805 19810
refl 19764
law 19812
subst 19767 19763 19469 19811 19813
+ 18282 19191
+ 18165 19782
= 19815 19816
spec 19790 18154 19791
spec 19817 19682 19818
subst 19762 19764 19470 19814 19819
refl 19758
law 19821
subst 19761 19757 19470 19820 19822
+ 18282 19189
+ 18164 19782
= 19824 19825
spec 19790 18153 19791
spec 19826 19683 19827
subst 19756 19758 19471 19823 19828
refl 19752
law 19830
subst 19755 19751 19471 19829 19831
+ 18282 19032
+ 18310 19782
= 19833 19834
spec 19790 18151 19791
spec 19835 19684 19836
subst 19750 19752 19472 19832 19837
refl 19746
law 19839
subst 19749 19745 19472 19838 19840
+ 18282 18774
+ 18163 19782
= 19842 19843
spec 19790 18148 19791
spec 19844 19685 19845
subst 19744 19746 19473 19841 19846
refl 19740
law 19848
subst 19743 19739 19473 19847 19849
+ 18282 18772
+ 18309 19782
= 19851 19852
spec 19790 18147 19791
spec 19853 19686 19854
subst 19738 19740 19474 19850 19855
refl 19734
law 19857
subst 19737 19733 19474 19856 19858
+ 18282 18574
+ 18159 19782
= 19860 19861
spec 19790 18144 19791
spec 19862 19687 19863
subst 19732 19734 19475 19859 19864
refl 19728
law 19866
subst 19731 19727 19475 19865 19867
+ 18282 18572
+ 18308 19782
= 19869 19870
spec 19790 18143 19791
spec 19871 19688 19872
subst 19726 19728 19476 19868 19873
refl 19722
law 19875
subst 19725 19721 19476 19874 19876
+ 18282 18443
+ 18157 19782
= 19878 19879
spec 19790 18140 19791
spec 19880 19689 19881
subst 19720 19722 19477 19877 19882
refl 19716
law 19884
subst 19719 19715 19477 19883 19885
+ 18282 18394
+ 18155 19782
= 19887 19888
spec 19790 18138 19791
spec 19889 19690 19890
subst 19714 19716 19478 19886 19891
refl 19710
law 19893
subst 19713 19709 19478 19892 19894
+ 18282 18392
+ 18154 19782
= 19896 19897
spec 19790 18137 19791
spec 19898 19691 19899
subst 19708 19710 19479 19895 19900
+ 18237 18269
+ 18161 19902
+ 18294 18336
+ 18282 19904
= 19905 19782
= 19904 1
+ 18160 18187
+ 18158 19908
+ 18157 19909
+ 18154 19910
+ 18153 19911
+ 18151 19912
+ 18148 19913
+ 18147 19914
+ 18144 19915
+ 18143 19916
+ 18140 19917
+ 18138 19918
+ 18137 19919
+ 18162 19920
+ 18171 18360
+ 18311 19922
+ 18166 19923
+ 18165 19924
+ 18164 19925
+ 18310 19926
+ 18163 19927
+ 18309 19928
+ 18159 19929
+ 18308 19930
+ 18157 19931
+ 18155 19932
+ 18154 19933
+ 18283 19934
= 19935 1
+ 18162 19919
+ 18137 19937
+ 18283 19933
+ 18154 19939
= 19940 18392
= 19939 1
+ 18162 19918
+ 18138 19943
+ 18283 19932
+ 18155 19945
= 19946 18394
= 19945 1
+ 18162 19917
+ 18140 19949
+ 18283 19931
+ 18157 19951
= 19952 18443
= 19951 1
+ 18162 19916
+ 18143 19955
+ 18283 19930
+ 18308 19957
= 19958 18572
= 19957 1
+ 18162 19915
+ 18144 19961
+ 18283 19929
+ 18159 19963
= 19964 18574
= 19963 1
+ 18162 19914
+ 18147 19967
+ 18283 19928
+ 18309 19969
= 19970 18772
= 19969 1
+ 18162 19913
+ 18148 19973
+ 18283 19927
+ 18163 19975
= 19976 18774
= 19975 1
+ 18162 19912
+ 18151 19979
+ 18283 19926
+ 18310 19981
= 19982 19032
= 19981 1
+ 18162 19911
+ 18153 19985
+ 18283 19925
+ 18164 19987
= 19988 19189
= 19987 1
+ 18162 19910
+ 18154 19991
+ 18283 19924
+ 18165 19993
= 19994 19191
= 19993 1
+ 18162 19909
+ 18157 19997
+ 18283 19923
+ 18166 19999
= 20000 19559
= 19999 1
+ 18162 19908
+ 18158 20003
+ 18283 19922
+ 18311 20005
= 20006 19561
+ 18283 19780
+ 18283 1
+ 18171 20009
= 20008 20010
* 77 1307
+ 20012 8
+ 20012 1
+ 5 20014
= 20013 20015
all 20016
spec 34 18162 1796
spec 20017 18160 20018
spec 20011 18187 20019
refl 20004
law 20021
subst 20007 20003 19680 20020 20022
+ 18283 19561
+ 18311 20009
= 20024 20025
spec 20017 18158 20018
spec 20026 19908 20027
subst 20002 20004 19681 20023 20028
refl 19998
law 20030
subst 20001 19997 19681 20029 20031
+ 18283 19559
+ 18166 20009
= 20033 20034
spec 20017 18157 20018
spec 20035 19909 20036
subst 19996 19998 19682 20032 20037
refl 19992
law 20039
subst 19995 19991 19682 20038 20040
+ 18283 19191
+ 18165 20009
= 20042 20043
spec 20017 18154 20018
spec 20044 19910 20045
subst 19990 19992 19683 20041 20046
refl 19986
law 20048
subst 19989 19985 19683 20047 20049
+ 18283 19189
+ 18164 20009
= 20051 20052
spec 20017 18153 20018
spec 20053 19911 20054
subst 19984 19986 19684 20050 20055
refl 19980
law 20057
subst 19983 19979 19684 20056 20058
+ 18283 19032
+ 18310 20009
= 20060 20061
spec 20017 18151 20018
spec 20062 19912 20063
subst 19978 19980 19685 20059 20064
refl 19974
law 20066
subst 19977 19973 19685 20065 20067
+ 18283 18774
+ 18163 20009
= 20069 20070
spec 20017 18148 20018
spec 20071 19913 20072
subst 19972 19974 19686 20068 20073
refl 19968
law 20075
subst 19971 19967 19686 20074 20076
+ 18283 18772
+ 18309 20009
= 20078 20079
spec 20017 18147 20018
spec 20080 19914 20081
subst 19966 19968 19687 20077 20082
refl 19962
law 20084
subst 19965 19961 19687 20083 20085
+ 18283 18574
+ 18159 20009
= 20087 20088
spec 20017 18144 20018
spec 20089 19915 20090
subst 19960 19962 19688 20086 20091
refl 19956
law 20093
subst 19959 19955 19688 20092 20094
+ 18283 18572
+ 18308 20009
= 20096 20097
spec 20017 18143 20018
spec 20098 19916 20099
subst 19954 19956 19689 20095 20100
refl 19950
law 20102
subst 19953 19949 19689 20101 20103
+ 18283 18443
+ 18157 20009
= 20105 20106
spec 20017 18140 20018
spec 20107 19917 20108
subst 19948 19950 19690 20104 20109
refl 19944
law 20111
subst 19947 19943 19690 20110 20112
+ 18283 18394
+ 18155 20009
= 20114 20115
spec 20017 18138 20018
spec 20116 19918 20117
subst 19942 19944 19691 20113 20118
refl 19938
law 20120
subst 19941 19937 19691 20119 20121
+ 18283 18392
+ 18154 20009
= 20123 20124
spec 20017 18137 20018
spec 20125 19919 20126
subst 19936 19938 19692 20122 20127
+ 18236 18269
+ 18162 20129
+ 18293 18336
+ 18283 20131
= 20132 20009
= 20131 1
+ 18163 18185
+ 18160 20135
+ 18158 20136
+ 18157 20137
+ 18154 20138
+ 18153 20139
+ 18151 20140
+ 18148 20141
+ 18147 20142
+ 18144 20143
+ 18143 20144
+ 18140 20145
+ 18138 20146
+ 18137 20147
+ 18164 20148
+ 18172 18358
+ 18171 20150
+ 18311 20151
+ 18166 20152
+ 18165 20153
+ 18164 20154
+ 18310 20155
+ 18163 20156
+ 18309 20157
+ 18159 20158
+ 18308 20159
+ 18157 20160
+ 18155 20161
+ 18154 20162
+ 18175 20163
= 20164 1
+ 18164 20147
+ 18137 20166
+ 18175 20162
+ 18154 20168
= 20169 18392
= 20168 1
+ 18164 20146
+ 18138 20172
+ 18175 20161
+ 18155 20174
= 20175 18394
= 20174 1
+ 18164 20145
+ 18140 20178
+ 18175 20160
+ 18157 20180
= 20181 18443
= 20180 1
+ 18164 20144
+ 18143 20184
+ 18175 20159
+ 18308 20186
= 20187 18572
= 20186 1
+ 18164 20143
+ 18144 20190
+ 18175 20158
+ 18159 20192
= 20193 18574
= 20192 1
+ 18164 20142
+ 18147 20196
+ 18175 20157
+ 18309 20198
= 20199 18772
= 20198 1
+ 18164 20141
+ 18148 20202
+ 18175 20156
+ 18163 20204
= 20205 18774
= 20204 1
+ 18164 20140
+ 18151 20208
+ 18175 20155
+ 18310 20210
= 20211 19032
= 20210 1
+ 18164 20139
+ 18153 20214
+ 18175 20154
+ 18164 20216
= 20217 19189
= 20216 1
+ 18164 20138
+ 18154 20220
+ 18175 20153
+ 18165 20222
= 20223 19191
= 20222 1
+ 18164 20137
+ 18157 20226
+ 18175 20152
+ 18166 20228
= 20229 19559
= 20228 1
+ 18164 20136
+ 18158 20232
+ 18175 20151
+ 18311 20234
= 20235 19561
= 20234 1
+ 18164 20135
+ 18160 20238
+ 18175 20150
+ 18171 20240
= 20241 19780
+ 18172 1
+ 18175 20243
+ 18175 1
+ 18172 20245
= 20244 20246
+ 18317 8
+ 18317 1
+ 5 20249
= 20248 20250
all 20251
spec 34 18164 1796
spec 20252 18163 20253
spec 20247 18185 20254
refl 20239
law 20256
subst 20242 20238 18187 20255 20257
+ 18175 19780
+ 18171 20245
= 20259 20260
spec 20252 18160 20253
spec 20261 20135 20262
subst 20237 20239 19908 20258 20263
refl 20233
law 20265
subst 20236 20232 19908 20264 20266
+ 18175 19561
+ 18311 20245
= 20268 20269
spec 20252 18158 20253
spec 20270 20136 20271
subst 20231 20233 19909 20267 20272
refl 20227
law 20274
subst 20230 20226 19909 20273 20275
+ 18175 19559
+ 18166 20245
= 20277 20278
spec 20252 18157 20253
spec 20279 20137 20280
subst 20225 20227 19910 20276 20281
refl 20221
law 20283
subst 20224 20220 19910 20282 20284
+ 18175 19191
+ 18165 20245
= 20286 20287
spec 20252 18154 20253
spec 20288 20138 20289
subst 20219 20221 19911 20285 20290
refl 20215
law 20292
subst 20218 20214 19911 20291 20293
+ 18175 19189
+ 18164 20245
= 20295 20296
spec 20252 18153 20253
spec 20297 20139 20298
subst 20213 20215 19912 20294 20299
refl 20209
law 20301
subst 20212 20208 19912 20300 20302
+ 18175 19032
+ 18310 20245
= 20304 20305
spec 20252 18151 20253
spec 20306 20140 20307
subst 20207 20209 19913 20303 20308
refl 20203
law 20310
subst 20206 20202 19913 20309 20311
+ 18175 18774
+ 18163 20245
= 20313 20314
spec 20252 18148 20253
spec 20315 20141 20316
subst 20201 20203 19914 20312 20317
refl 20197
law 20319
subst 20200 20196 19914 20318 20320
+ 18175 18772
+ 18309 20245
= 20322 20323
spec 20252 18147 20253
spec 20324 20142 20325
subst 20195 20197 19915 20321 20326
refl 20191
law 20328
subst 20194 20190 19915 20327 20329
+ 18175 18574
+ 18159 20245
= 20331 20332
spec 20252 18144 20253
spec 20333 20143 20334
subst 20189 20191 19916 20330 20335
refl 20185
law 20337
subst 20188 20184 19916 20336 20338
+ 18175 18572
+ 18308 20245
= 20340 20341
spec 20252 18143 20253
spec 20342 20144 20343
subst 20183 20185 19917 20339 20344
refl 20179
law 20346
subst 20182 20178 19917 20345 20347
+ 18175 18443
+ 18157 20245
= 20349 20350
spec 20252 18140 20253
spec 20351 20145 20352
subst 20177 20179 19918 20348 20353
refl 20173
law 20355
subst 20176 20172 19918 20354 20356
+ 18175 18394
+ 18155 20245
= 20358 20359
spec 20252 18138 20253
spec 20360 20146 20361
subst 20171 20173 19919 20357 20362
refl 20167
law 20364
subst 20170 20166 19919 20363 20365
+ 18175 18392
+ 18154 20245
= 20367 20368
spec 20252 18137 20253
spec 20369 20147 20370
subst 20165 20167 19920 20366 20371
+ 18235 18269
+ 18164 20373
+ 18292 18336
+ 18175 20375
= 20376 20245
= 20375 1
+ 18166 18182
+ 18165 20379
+ 18163 20380
+ 18160 20381
+ 18158 20382
+ 18157 20383
+ 18154 20384
+ 18153 20385
+ 18151 20386
+ 18148 20387
+ 18147 20388
+ 18144 20389
+ 18143 20390
+ 18140 20391
+ 18138 20392
+ 18137 20393
+ 18167 20394
+ 18313 18355
+ 18312 20396
+ 18172 20397
+ 18171 20398
+ 18311 20399
+ 18166 20400
+ 18165 20401
+ 18164 20402
+ 18310 20403
+ 18163 20404
+ 18309 20405
+ 18159 20406
+ 18308 20407
+ 18157 20408
+ 18155 20409
+ 18154 20410
+ 18284 20411
= 20412 1
+ 18167 20393
+ 18137 20414
+ 18284 20410
+ 18154 20416
= 20417 18392
= 20416 1
+ 18167 20392
+ 18138 20420
+ 18284 20409
+ 18155 20422
= 20423 18394
= 20422 1
+ 18167 20391
+ 18140 20426
+ 18284 20408
+ 18157 20428
= 20429 18443
= 20428 1
+ 18167 20390
+ 18143 20432
+ 18284 20407
+ 18308 20434
= 20435 18572
= 20434 1
+ 18167 20389
+ 18144 20438
+ 18284 20406
+ 18159 20440
= 20441 18574
= 20440 1
+ 18167 20388
+ 18147 20444
+ 18284 20405
+ 18309 20446
= 20447 18772
= 20446 1
+ 18167 20387
+ 18148 20450
+ 18284 20404
+ 18163 20452
= 20453 18774
= 20452 1
+ 18167 20386
+ 18151 20456
+ 18284 20403
+ 18310 20458
= 20459 19032
= 20458 1
+ 18167 20385
+ 18153 20462
+ 18284 20402
+ 18164 20464
= 20465 19189
= 20464 1
+ 18167 20384
+ 18154 20468
+ 18284 20401
+ 18165 20470
= 20471 19191
= 20470 1
+ 18167 20383
+ 18157 20474
+ 18284 20400
+ 18166 20476
= 20477 19559
= 20476 1
+ 18167 20382
+ 18158 20480
+ 18284 20399
+ 18311 20482
= 20483 19561
= 20482 1
+ 18167 20381
+ 18160 20486
+ 18284 20398
+ 18171 20488
= 20489 19780
= 20488 1
+ 18167 20380
+ 18163 20492
+ 18284 20397
+ 18172 20494
= 20495 20243
= 20494 1
+ 18167 20379
+ 18165 20498
+ 18284 20396
+ 18312 20500
+ 18312 1
= 20501 20502
+ 18313 1
+ 18284 20504
+ 18284 1
+ 18313 20506
= 20505 20507
* 77 14217
+ 20509 8
+ 20509 1
+ 5 20511
= 20510 20512
all 20513
spec 34 18167 1796
spec 20514 18166 20515
spec 20508 18182 20516
refl 20499
law 20518
subst 20503 20498 18184 20517 20519
+ 18284 20502
+ 18312 20506
= 20521 20522
spec 20514 18165 20515
spec 20523 20379 20524
subst 20497 20499 18185 20520 20525
refl 20493
law 20527
subst 20496 20492 18185 20526 20528
+ 18284 20243
+ 18172 20506
= 20530 20531
spec 20514 18163 20515
spec 20532 20380 20533
subst 20491 20493 20135 20529 20534
refl 20487
law 20536
subst 20490 20486 20135 20535 20537
+ 18284 19780
+ 18171 20506
= 20539 20540
spec 20514 18160 20515
spec 20541 20381 20542
subst 20485 20487 20136 20538 20543
refl 20481
law 20545
subst 20484 20480 20136 20544 20546
+ 18284 19561
+ 18311 20506
= 20548 20549
spec 20514 18158 20515
spec 20550 20382 20551
subst 20479 20481 20137 20547 20552
refl 20475
law 20554
subst 20478 20474 20137 20553 20555
+ 18284 19559
+ 18166 20506
= 20557 20558
spec 20514 18157 20515
spec 20559 20383 20560
subst 20473 20475 20138 20556 20561
refl 20469
law 20563
subst 20472 20468 20138 20562 20564
+ 18284 19191
+ 18165 20506
= 20566 20567
spec 20514 18154 20515
spec 20568 20384 20569
subst 20467 20469 20139 20565 20570
refl 20463
law 20572
subst 20466 20462 20139 20571 20573
+ 18284 19189
+ 18164 20506
= 20575 20576
spec 20514 18153 20515
spec 20577 20385 20578
subst 20461 20463 20140 20574 20579
refl 20457
law 20581
subst 20460 20456 20140 20580 20582
+ 18284 19032
+ 18310 20506
= 20584 20585
spec 20514 18151 20515
spec 20586 20386 20587
subst 20455 20457 20141 20583 20588
refl 20451
law 20590
subst 20454 20450 20141 20589 20591
+ 18284 18774
+ 18163 20506
= 20593 20594
spec 20514 18148 20515
spec 20595 20387 20596
subst 20449 20451 20142 20592 20597
refl 20445
law 20599
subst 20448 20444 20142 20598 20600
+ 18284 18772
+ 18309 20506
= 20602 20603
spec 20514 18147 20515
spec 20604 20388 20605
subst 20443 20445 20143 20601 20606
refl 20439
law 20608
subst 20442 20438 20143 20607 20609
+ 18284 18574
+ 18159 20506
= 20611 20612
spec 20514 18144 20515
spec 20613 20389 20614
subst 20437 20439 20144 20610 20615
refl 20433
law 20617
subst 20436 20432 20144 20616 20618
+ 18284 18572
+ 18308 20506
= 20620 20621
spec 20514 18143 20515
spec 20622 20390 20623
subst 20431 20433 20145 20619 20624
refl 20427
law 20626
subst 20430 20426 20145 20625 20627
+ 18284 18443
+ 18157 20506
= 20629 20630
spec 20514 18140 20515
spec 20631 20391 20632
subst 20425 20427 20146 20628 20633
refl 20421
law 20635
subst 20424 20420 20146 20634 20636
+ 18284 18394
+ 18155 20506
= 20638 20639
spec 20514 18138 20515
spec 20640 20392 20641
subst 20419 20421 20147 20637 20642
refl 20415
law 20644
subst 20418 20414 20147 20643 20645
+ 18284 18392
+ 18154 20506
= 20647 20648
spec 20514 18137 20515
spec 20649 20393 20650
subst 20413 20415 20148 20646 20651
+ 18234 18269
+ 18167 20653
+ 18291 18336
+ 18284 20655
= 20656 20506
= 20655 1
+ 18166 18181
+ 18165 20659
+ 18163 20660
+ 18160 20661
+ 18158 20662
+ 18157 20663
+ 18154 20664
+ 18153 20665
+ 18151 20666
+ 18148 20667
+ 18147 20668
+ 18144 20669
+ 18143 20670
+ 18140 20671
+ 18138 20672
+ 18137 20673
+ 18168 20674
+ 18313 18354
+ 18312 20676
+ 18172 20677
+ 18171 20678
+ 18311 20679
+ 18166 20680
+ 18165 20681
+ 18164 20682
+ 18310 20683
+ 18163 20684
+ 18309 20685
+ 18159 20686
+ 18308 20687
+ 18157 20688
+ 18155 20689
+ 18154 20690
+ 18285 20691
= 20692 1
+ 18168 20673
+ 18137 20694
+ 18285 20690
+ 18154 20696
= 20697 18392
= 20696 1
+ 18168 20672
+ 18138 20700
+ 18285 20689
+ 18155 20702
= 20703 18394
= 20702 1
+ 18168 20671
+ 18140 20706
+ 18285 20688
+ 18157 20708
= 20709 18443
= 20708 1
+ 18168 20670
+ 18143 20712
+ 18285 20687
+ 18308 20714
= 20715 18572
= 20714 1
+ 18168 20669
+ 18144 20718
+ 18285 20686
+ 18159 20720
= 20721 18574
= 20720 1
+ 18168 20668
+ 18147 20724
+ 18285 20685
+ 18309 20726
= 20727 18772
= 20726 1
+ 18168 20667
+ 18148 20730
+ 18285 20684
+ 18163 20732
= 20733 18774
= 20732 1
+ 18168 20666
+ 18151 20736
+ 18285 20683
+ 18310 20738
= 20739 19032
= 20738 1
+ 18168 20665
+ 18153 20742
+ 18285 20682
+ 18164 20744
= 20745 19189
= 20744 1
+ 18168 20664
+ 18154 20748
+ 18285 20681
+ 18165 20750
= 20751 19191
= 20750 1
+ 18168 20663
+ 18157 20754
+ 18285 20680
+ 18166 20756
= 20757 19559
= 20756 1
+ 18168 20662
+ 18158 20760
+ 18285 20679
+ 18311 20762
= 20763 19561
= 20762 1
+ 18168 20661
+ 18160 20766
+ 18285 20678
+ 18171 20768
= 20769 19780
= 20768 1
+ 18168 20660
+ 18163 20772
+ 18285 20677
+ 18172 20774
= 20775 20243
= 20774 1
+ 18168 20659
+ 18165 20778
+ 18285 20676
+ 18312 20780
= 20781 20502
+ 18285 20504
+ 18285 1
+ 18313 20784
= 20783 20785
* 75 1298
+ 20787 8
+ 20787 1
+ 5 20789
= 20788 20790
all 20791
spec 34 18168 1796
spec 20792 18166 20793
spec 20786 18181 20794
refl 20779
law 20796
subst 20782 20778 20379 20795 20797
+ 18285 20502
+ 18312 20784
= 20799 20800
spec 20792 18165 20793
spec 20801 20659 20802
subst 20777 20779 20380 20798 20803
refl 20773
law 20805
subst 20776 20772 20380 20804 20806
+ 18285 20243
+ 18172 20784
= 20808 20809
spec 20792 18163 20793
spec 20810 20660 20811
subst 20771 20773 20381 20807 20812
refl 20767
law 20814
subst 20770 20766 20381 20813 20815
+ 18285 19780
+ 18171 20784
= 20817 20818
spec 20792 18160 20793
spec 20819 20661 20820
subst 20765 20767 20382 20816 20821
refl 20761
law 20823
subst 20764 20760 20382 20822 20824
+ 18285 19561
+ 18311 20784
= 20826 20827
spec 20792 18158 20793
spec 20828 20662 20829
subst 20759 20761 20383 20825 20830
refl 20755
law 20832
subst 20758 20754 20383 20831 20833
+ 18285 19559
+ 18166 20784
= 20835 20836
spec 20792 18157 20793
spec 20837 20663 20838
subst 20753 20755 20384 20834 20839
refl 20749
law 20841
subst 20752 20748 20384 20840 20842
+ 18285 19191
+ 18165 20784
= 20844 20845
spec 20792 18154 20793
spec 20846 20664 20847
subst 20747 20749 20385 20843 20848
refl 20743
law 20850
subst 20746 20742 20385 20849 20851
+ 18285 19189
+ 18164 20784
= 20853 20854
spec 20792 18153 20793
spec 20855 20665 20856
subst 20741 20743 20386 20852 20857
refl 20737
law 20859
subst 20740 20736 20386 20858 20860
+ 18285 19032
+ 18310 20784
= 20862 20863
spec 20792 18151 20793
spec 20864 20666 20865
subst 20735 20737 20387 20861 20866
refl 20731
law 20868
subst 20734 20730 20387 20867 20869
+ 18285 18774
+ 18163 20784
= 20871 20872
spec 20792 18148 20793
spec 20873 20667 20874
subst 20729 20731 20388 20870 20875
refl 20725
law 20877
subst 20728 20724 20388 20876 20878
+ 18285 18772
+ 18309 20784
= 20880 20881
spec 20792 18147 20793
spec 20882 20668 20883
subst 20723 20725 20389 20879 20884
refl 20719
law 20886
subst 20722 20718 20389 20885 20887
+ 18285 18574
+ 18159 20784
= 20889 20890
spec 20792 18144 20793
spec 20891 20669 20892
subst 20717 20719 20390 20888 20893
refl 20713
law 20895
subst 20716 20712 20390 20894 20896
+ 18285 18572
+ 18308 20784
= 20898 20899
spec 20792 18143 20793
spec 20900 20670 20901
subst 20711 20713 20391 20897 20902
refl 20707
law 20904
subst 20710 20706 20391 20903 20905
+ 18285 18443
+ 18157 20784
= 20907 20908
spec 20792 18140 20793
spec 20909 20671 20910
subst 20705 20707 20392 20906 20911
refl 20701
law 20913
subst 20704 20700 20392 20912 20914
+ 18285 18394
+ 18155 20784
= 20916 20917
spec 20792 18138 20793
spec 20918 20672 20919
subst 20699 20701 20393 20915 20920
refl 20695
law 20922
subst 20698 20694 20393 20921 20923
+ 18285 18392
+ 18154 20784
= 20925 20926
spec 20792 18137 20793
spec 20927 20673 20928
subst 20693 20695 20394 20924 20929
+ 18233 18269
+ 18168 20931
+ 18290 18336
+ 18285 20933
= 20934 20784
= 20933 1
+ 18170 18178
+ 18169 20937
+ 18166 20938
+ 18165 20939
+ 18163 20940
+ 18160 20941
+ 18158 20942
+ 18157 20943
+ 18154 20944
+ 18153 20945
+ 18151 20946
+ 18148 20947
+ 18147 20948
+ 18144 20949
+ 18143 20950
+ 18140 20951
+ 18138 20952
+ 18137 20953
+ 18171 20954
+ 18315 18351
+ 18314 20956
+ 18313 20957
+ 18312 20958
+ 18172 20959
+ 18171 20960
+ 18311 20961
+ 18166 20962
+ 18165 20963
+ 18164 20964
+ 18310 20965
+ 18163 20966
+ 18309 20967
+ 18159 20968
+ 18308 20969
+ 18157 20970
+ 18155 20971
+ 18154 20972
+ 18286 20973
= 20974 1
+ 18171 20953
+ 18137 20976
+ 18286 20972
+ 18154 20978
= 20979 18392
= 20978 1
+ 18171 20952
+ 18138 20982
+ 18286 20971
+ 18155 20984
= 20985 18394
= 20984 1
+ 18171 20951
+ 18140 20988
+ 18286 20970
+ 18157 20990
= 20991 18443
= 20990 1
+ 18171 20950
+ 18143 20994
+ 18286 20969
+ 18308 20996
= 20997 18572
= 20996 1
+ 18171 20949
+ 18144 21000
+ 18286 20968
+ 18159 21002
= 21003 18574
= 21002 1
+ 18171 20948
+ 18147 21006
+ 18286 20967
+ 18309 21008
= 21009 18772
= 21008 1
+ 18171 20947
+ 18148 21012
+ 18286 20966
+ 18163 21014
= 21015 18774
= 21014 1
+ 18171 20946
+ 18151 21018
+ 18286 20965
+ 18310 21020
= 21021 19032
= 21020 1
+ 18171 20945
+ 18153 21024
+ 18286 20964
+ 18164 21026
= 21027 19189
= 21026 1
+ 18171 20944
+ 18154 21030
+ 18286 20963
+ 18165 21032
= 21033 19191
= 21032 1
+ 18171 20943
+ 18157 21036
+ 18286 20962
+ 18166 21038
= 21039 19559
= 21038 1
+ 18171 20942
+ 18158 21042
+ 18286 20961
+ 18311 21044
= 21045 19561
= 21044 1
+ 18171 20941
+ 18160 21048
+ 18286 20960
+ 18171 21050
= 21051 19780
= 21050 1
+ 18171 20940
+ 18163 21054
+ 18286 20959
+ 18172 21056
= 21057 20243
= 21056 1
+ 18171 20939
+ 18165 21060
+ 18286 20958
+ 18312 21062
= 21063 20502
= 21062 1
+ 18171 20938
+ 18166 21066
+ 18286 20957
+ 18313 21068
= 21069 20504
= 21068 1
+ 18171 20937
+ 18169 21072
+ 18286 20956
+ 18314 21074
+ 18314 1
= 21075 21076
+ 18315 1
+ 18286 21078
+ 18286 1
+ 18315 21080
= 21079 21081
* 75 1297
+ 21083 8
+ 21083 1
+ 5 21085
= 21084 21086
all 21087
spec 34 18171 1796
spec 21088 18170 21089
spec 21082 18178 21090
refl 21073
law 21092
subst 21077 21072 18180 21091 21093
+ 18286 21076
+ 18314 21080
= 21095 21096
spec 21088 18169 21089
spec 21097 20937 21098
subst 21071 21073 18181 21094 21099
refl 21067
law 21101
subst 21070 21066 18181 21100 21102
+ 18286 20504
+ 18313 21080
= 21104 21105
spec 21088 18166 21089
spec 21106 20938 21107
subst 21065 21067 20659 21103 21108
refl 21061
law 21110
subst 21064 21060 20659 21109 21111
+ 18286 20502
+ 18312 21080
= 21113 21114
spec 21088 18165 21089
spec 21115 20939 21116
subst 21059 21061 20660 21112 21117
refl 21055
law 21119
subst 21058 21054 20660 21118 21120
+ 18286 20243
+ 18172 21080
= 21122 21123
spec 21088 18163 21089
spec 21124 20940 21125
subst 21053 21055 20661 21121 21126
refl 21049
law 21128
subst 21052 21048 20661 21127 21129
+ 18286 19780
+ 18171 21080
= 21131 21132
spec 21088 18160 21089
spec 21133 20941 21134
subst 21047 21049 20662 21130 21135
refl 21043
law 21137
subst 21046 21042 20662 21136 21138
+ 18286 19561
+ 18311 21080
= 21140 21141
spec 21088 18158 21089
spec 21142 20942 21143
subst 21041 21043 20663 21139 21144
refl 21037
law 21146
subst 21040 21036 20663 21145 21147
+ 18286 19559
+ 18166 21080
= 21149 21150
spec 21088 18157 21089
spec 21151 20943 21152
subst 21035 21037 20664 21148 21153
refl 21031
law 21155
subst 21034 21030 20664 21154 21156
+ 18286 19191
+ 18165 21080
= 21158 21159
spec 21088 18154 21089
spec 21160 20944 21161
subst 21029 21031 20665 21157 21162
refl 21025
law 21164
subst 21028 21024 20665 21163 21165
+ 18286 19189
+ 18164 21080
= 21167 21168
spec 21088 18153 21089
spec 21169 20945 21170
subst 21023 21025 20666 21166 21171
refl 21019
law 21173
subst 21022 21018 20666 21172 21174
+ 18286 19032
+ 18310 21080
= 21176 21177
spec 21088 18151 21089
spec 21178 20946 21179
subst 21017 21019 20667 21175 21180
refl 21013
law 21182
subst 21016 21012 20667 21181 21183
+ 18286 18774
+ 18163 21080
= 21185 21186
spec 21088 18148 21089
spec 21187 20947 21188
subst 21011 21013 20668 21184 21189
refl 21007
law 21191
subst 21010 21006 20668 21190 21192
+ 18286 18772
+ 18309 21080
= 21194 21195
spec 21088 18147 21089
spec 21196 20948 21197
subst 21005 21007 20669 21193 21198
refl 21001
law 21200
subst 21004 21000 20669 21199 21201
+ 18286 18574
+ 18159 21080
= 21203 21204
spec 21088 18144 21089
spec 21205 20949 21206
subst 20999 21001 20670 21202 21207
refl 20995
law 21209
subst 20998 20994 20670 21208 21210
+ 18286 18572
+ 18308 21080
= 21212 21213
spec 21088 18143 21089
spec 21214 20950 21215
subst 20993 20995 20671 21211 21216
refl 20989
law 21218
subst 20992 20988 20671 21217 21219
+ 18286 18443
+ 18157 21080
= 21221 21222
spec 21088 18140 21089
spec 21223 20951 21224
subst 20987 20989 20672 21220 21225
refl 20983
law 21227
subst 20986 20982 20672 21226 21228
+ 18286 18394
+ 18155 21080
= 21230 21231
spec 21088 18138 21089
spec 21232 20952 21233
subst 20981 20983 20673 21229 21234
refl 20977
law 21236
subst 20980 20976 20673 21235 21237
+ 18286 18392
+ 18154 21080
= 21239 21240
spec 21088 18137 21089
spec 21241 20953 21242
subst 20975 20977 20674 21238 21243
+ 18232 18269
+ 18171 21245
+ 18289 18336
+ 18286 21247
= 21248 21080
= 21247 1
+ 18172 18176
+ 18170 21251
+ 18169 21252
+ 18166 21253
+ 18165 21254
+ 18163 21255
+ 18160 21256
+ 18158 21257
+ 18157 21258
+ 18154 21259
+ 18153 21260
+ 18151 21261
+ 18148 21262
+ 18147 21263
+ 18144 21264
+ 18143 21265
+ 18140 21266
+ 18138 21267
+ 18137 21268
+ 18173 21269
+ 18316 18349
+ 18315 21271
+ 18314 21272
+ 18313 21273
+ 18312 21274
+ 18172 21275
+ 18171 21276
+ 18311 21277
+ 18166 21278
+ 18165 21279
+ 18164 21280
+ 18310 21281
+ 18163 21282
+ 18309 21283
+ 18159 21284
+ 18308 21285
+ 18157 21286
+ 18155 21287
+ 18154 21288
+ 18287 21289
= 21290 1
+ 18173 21268
+ 18137 21292
+ 18287 21288
+ 18154 21294
= 21295 18392
= 21294 1
+ 18173 21267
+ 18138 21298
+ 18287 21287
+ 18155 21300
= 21301 18394
= 21300 1
+ 18173 21266
+ 18140 21304
+ 18287 21286
+ 18157 21306
= 21307 18443
= 21306 1
+ 18173 21265
+ 18143 21310
+ 18287 21285
+ 18308 21312
= 21313 18572
= 21312 1
+ 18173 21264
+ 18144 21316
+ 18287 21284
+ 18159 21318
= 21319 18574
= 21318 1
+ 18173 21263
+ 18147 21322
+ 18287 21283
+ 18309 21324
= 21325 18772
= 21324 1
+ 18173 21262
+ 18148 21328
+ 18287 21282
+ 18163 21330
= 21331 18774
= 21330 1
+ 18173 21261
+ 18151 21334
+ 18287 21281
+ 18310 21336
= 21337 19032
= 21336 1
+ 18173 21260
+ 18153 21340
+ 18287 21280
+ 18164 21342
= 21343 19189
= 21342 1
+ 18173 21259
+ 18154 21346
+ 18287 21279
+ 18165 21348
= 21349 19191
= 21348 1
+ 18173 21258
+ 18157 21352
+ 18287 21278
+ 18166 21354
= 21355 19559
= 21354 1
+ 18173 21257
+ 18158 21358
+ 18287 21277
+ 18311 21360
= 21361 19561
= 21360 1
+ 18173 21256
+ 18160 21364
+ 18287 21276
+ 18171 21366
= 21367 19780
= 21366 1
+ 18173 21255
+ 18163 21370
+ 18287 21275
+ 18172 21372
= 21373 20243
= 21372 1
+ 18173 21254
+ 18165 21376
+ 18287 21274
+ 18312 21378
= 21379 20502
= 21378 1
+ 18173 21253
+ 18166 21382
+ 18287 21273
+ 18313 21384
= 21385 20504
= 21384 1
+ 18173 21252
+ 18169 21388
+ 18287 21272
+ 18314 21390
= 21391 21076
= 21390 1
+ 18173 21251
+ 18170 21394
+ 18287 21271
+ 18315 21396
= 21397 21078
+ 18316 1
+ 18287 21399
+ 18287 1
+ 18316 21401
= 21400 21402
* 75 2595
+ 21404 8
+ 21404 1
+ 5 21406
= 21405 21407
all 21408
spec 34 18173 1796
spec 21409 18172 21410
spec 21403 18176 21411
refl 21395
law 21413
subst 21398 21394 18178 21412 21414
+ 18287 21078
+ 18315 21401
= 21416 21417
spec 21409 18170 21410
spec 21418 21251 21419
subst 21393 21395 20937 21415 21420
refl 21389
law 21422
subst 21392 21388 20937 21421 21423
+ 18287 21076
+ 18314 21401
= 21425 21426
spec 21409 18169 21410
spec 21427 21252 21428
subst 21387 21389 20938 21424 21429
refl 21383
law 21431
subst 21386 21382 20938 21430 21432
+ 18287 20504
+ 18313 21401
= 21434 21435
spec 21409 18166 21410
spec 21436 21253 21437
subst 21381 21383 20939 21433 21438
refl 21377
law 21440
subst 21380 21376 20939 21439 21441
+ 18287 20502
+ 18312 21401
= 21443 21444
spec 21409 18165 21410
spec 21445 21254 21446
subst 21375 21377 20940 21442 21447
refl 21371
law 21449
subst 21374 21370 20940 21448 21450
+ 18287 20243
+ 18172 21401
= 21452 21453
spec 21409 18163 21410
spec 21454 21255 21455
subst 21369 21371 20941 21451 21456
refl 21365
law 21458
subst 21368 21364 20941 21457 21459
+ 18287 19780
+ 18171 21401
= 21461 21462
spec 21409 18160 21410
spec 21463 21256 21464
subst 21363 21365 20942 21460 21465
refl 21359
law 21467
subst 21362 21358 20942 21466 21468
+ 18287 19561
+ 18311 21401
= 21470 21471
spec 21409 18158 21410
spec 21472 21257 21473
subst 21357 21359 20943 21469 21474
refl 21353
law 21476
subst 21356 21352 20943 21475 21477
+ 18287 19559
+ 18166 21401
= 21479 21480
spec 21409 18157 21410
spec 21481 21258 21482
subst 21351 21353 20944 21478 21483
refl 21347
law 21485
subst 21350 21346 20944 21484 21486
+ 18287 19191
+ 18165 21401
= 21488 21489
spec 21409 18154 21410
spec 21490 21259 21491
subst 21345 21347 20945 21487 21492
refl 21341
law 21494
subst 21344 21340 20945 21493 21495
+ 18287 19189
+ 18164 21401
= 21497 21498
spec 21409 18153 21410
spec 21499 21260 21500
subst 21339 21341 20946 21496 21501
refl 21335
law 21503
subst 21338 21334 20946 21502 21504
+ 18287 19032
+ 18310 21401
= 21506 21507
spec 21409 18151 21410
spec 21508 21261 21509
subst 21333 21335 20947 21505 21510
refl 21329
law 21512
subst 21332 21328 20947 21511 21513
+ 18287 18774
+ 18163 21401
= 21515 21516
spec 21409 18148 21410
spec 21517 21262 21518
subst 21327 21329 20948 21514 21519
refl 21323
law 21521
subst 21326 21322 20948 21520 21522
+ 18287 18772
+ 18309 21401
= 21524 21525
spec 21409 18147 21410
spec 21526 21263 21527
subst 21321 21323 20949 21523 21528
refl 21317
law 21530
subst 21320 21316 20949 21529 21531
+ 18287 18574
+ 18159 21401
= 21533 21534
spec 21409 18144 21410
spec 21535 21264 21536
subst 21315 21317 20950 21532 21537
refl 21311
law 21539
subst 21314 21310 20950 21538 21540
+ 18287 18572
+ 18308 21401
= 21542 21543
spec 21409 18143 21410
spec 21544 21265 21545
subst 21309 21311 20951 21541 21546
refl 21305
law 21548
subst 21308 21304 20951 21547 21549
+ 18287 18443
+ 18157 21401
= 21551 21552
spec 21409 18140 21410
spec 21553 21266 21554
subst 21303 21305 20952 21550 21555
refl 21299
law 21557
subst 21302 21298 20952 21556 21558
+ 18287 18394
+ 18155 21401
= 21560 21561
spec 21409 18138 21410
spec 21562 21267 21563
subst 21297 21299 20953 21559 21564
refl 21293
law 21566
subst 21296 21292 20953 21565 21567
+ 18287 18392
+ 18154 21401
= 21569 21570
spec 21409 18137 21410
spec 21571 21268 21572
subst 21291 21293 20954 21568 21573
+ 18174 18269
+ 18173 21575
+ 18288 18336
+ 18287 21577
= 21578 21401
= 21577 1
+ 18174 18268
+ 18137 21581
+ 18288 18335
+ 18154 21583
= 21584 18392
= 21583 1
+ 18174 18267
+ 18138 21587
+ 18288 18334
+ 18155 21589
= 21590 18394
= 21589 1
+ 18174 18266
+ 18140 21593
+ 18288 18333
+ 18157 21595
= 21596 18443
= 21595 1
+ 18174 18265
+ 18143 21599
+ 18288 18332
+ 18308 21601
= 21602 18572
= 21601 1
+ 18174 18264
+ 18144 21605
+ 18288 18331
+ 18159 21607
= 21608 18574
= 21607 1
+ 18174 18263
+ 18147 21611
+ 18288 18330
+ 18309 21613
= 21614 18772
= 21613 1
+ 18174 18262
+ 18148 21617
+ 18288 18329
+ 18163 21619
= 21620 18774
= 21619 1
+ 18174 18261
+ 18151 21623
+ 18288 18328
+ 18310 21625
= 21626 19032
= 21625 1
+ 18174 18260
+ 18153 21629
+ 18288 18327
+ 18164 21631
= 21632 19189
= 21631 1
+ 18174 18259
+ 18154 21635
+ 18288 18326
+ 18165 21637
= 21638 19191
= 21637 1
+ 18174 18258
+ 18157 21641
+ 18288 18325
+ 18166 21643
= 21644 19559
= 21643 1
+ 18174 18257
+ 18158 21647
+ 18288 18324
+ 18311 21649
= 21650 19561
= 21649 1
+ 18174 18256
+ 18160 21653
+ 18288 18323
+ 18171 21655
= 21656 19780
= 21655 1
+ 18174 18255
+ 18163 21659
+ 18288 18322
+ 18172 21661
= 21662 20243
= 21661 1
+ 18174 18254
+ 18165 21665
+ 18288 18321
+ 18312 21667
= 21668 20502
= 21667 1
+ 18174 18253
+ 18166 21671
+ 18288 18320
+ 18313 21673
= 21674 20504
= 21673 1
+ 18174 18252
+ 18169 21677
+ 18288 18319
+ 18314 21679
= 21680 21076
= 21679 1
+ 18174 18251
+ 18170 21683
+ 18288 18318
+ 18315 21685
= 21686 21078
+ 18288 21399
+ 18288 1
+ 18316 21689
= 21688 21690
* 75 13374
+ 21692 8
+ 21692 1
+ 5 21694
= 21693 21695
all 21696
spec 34 18174 1796
spec 21697 18172 21698
spec 21691 18175 21699
refl 21684
law 21701
subst 21687 21683 21251 21700 21702
+ 18288 21078
+ 18315 21689
= 21704 21705
spec 21697 18170 21698
spec 21706 18251 21707
subst 21682 21684 21252 21703 21708
refl 21678
law 21710
subst 21681 21677 21252 21709 21711
+ 18288 21076
+ 18314 21689
= 21713 21714
spec 21697 18169 21698
spec 21715 18252 21716
subst 21676 21678 21253 21712 21717
refl 21672
law 21719
subst 21675 21671 21253 21718 21720
+ 18288 20504
+ 18313 21689
= 21722 21723
spec 21697 18166 21698
spec 21724 18253 21725
subst 21670 21672 21254 21721 21726
refl 21666
law 21728
subst 21669 21665 21254 21727 21729
+ 18288 20502
+ 18312 21689
= 21731 21732
spec 21697 18165 21698
spec 21733 18254 21734
subst 21664 21666 21255 21730 21735
refl 21660
law 21737
subst 21663 21659 21255 21736 21738
+ 18288 20243
+ 18172 21689
= 21740 21741
spec 21697 18163 21698
spec 21742 18255 21743
subst 21658 21660 21256 21739 21744
refl 21654
law 21746
subst 21657 21653 21256 21745 21747
+ 18288 19780
+ 18171 21689
= 21749 21750
spec 21697 18160 21698
spec 21751 18256 21752
subst 21652 21654 21257 21748 21753
refl 21648
law 21755
subst 21651 21647 21257 21754 21756
+ 18288 19561
+ 18311 21689
= 21758 21759
spec 21697 18158 21698
spec 21760 18257 21761
subst 21646 21648 21258 21757 21762
refl 21642
law 21764
subst 21645 21641 21258 21763 21765
+ 18288 19559
+ 18166 21689
= 21767 21768
spec 21697 18157 21698
spec 21769 18258 21770
subst 21640 21642 21259 21766 21771
refl 21636
law 21773
subst 21639 21635 21259 21772 21774
+ 18288 19191
+ 18165 21689
= 21776 21777
spec 21697 18154 21698
spec 21778 18259 21779
subst 21634 21636 21260 21775 21780
refl 21630
law 21782
subst 21633 21629 21260 21781 21783
+ 18288 19189
+ 18164 21689
= 21785 21786
spec 21697 18153 21698
spec 21787 18260 21788
subst 21628 21630 21261 21784 21789
refl 21624
law 21791
subst 21627 21623 21261 21790 21792
+ 18288 19032
+ 18310 21689
= 21794 21795
spec 21697 18151 21698
spec 21796 18261 21797
subst 21622 21624 21262 21793 21798
refl 21618
law 21800
subst 21621 21617 21262 21799 21801
+ 18288 18774
+ 18163 21689
= 21803 21804
spec 21697 18148 21698
spec 21805 18262 21806
subst 21616 21618 21263 21802 21807
refl 21612
law 21809
subst 21615 21611 21263 21808 21810
+ 18288 18772
+ 18309 21689
= 21812 21813
spec 21697 18147 21698
spec 21814 18263 21815
subst 21610 21612 21264 21811 21816
refl 21606
law 21818
subst 21609 21605 21264 21817 21819
+ 18288 18574
+ 18159 21689
= 21821 21822
spec 21697 18144 21698
spec 21823 18264 21824
subst 21604 21606 21265 21820 21825
refl 21600
law 21827
subst 21603 21599 21265 21826 21828
+ 18288 18572
+ 18308 21689
= 21830 21831
spec 21697 18143 21698
spec 21832 18265 21833
subst 21598 21600 21266 21829 21834
refl 21594
law 21836
subst 21597 21593 21266 21835 21837
+ 18288 18443
+ 18157 21689
= 21839 21840
spec 21697 18140 21698
spec 21841 18266 21842
subst 21592 21594 21267 21838 21843
refl 21588
law 21845
subst 21591 21587 21267 21844 21846
+ 18288 18394
+ 18155 21689
= 21848 21849
spec 21697 18138 21698
spec 21850 18267 21851
subst 21586 21588 21268 21847 21852
refl 21582
law 21854
subst 21585 21581 21268 21853 21855
+ 18288 18392
+ 18154 21689
= 21857 21858
spec 21697 18137 21698
spec 21859 18268 21860
subst 21580 21582 21269 21856 21861
refl 21576
law 21863
subst 21579 21575 21269 21862 21864
+ 18289 1
+ 18287 21689
= 21866 21867
+ 21404 5
+ 21869 1
= 21870 21405
all 21871
spec 23 18173 1796
spec 21872 18174 21873
spec 21868 18269 21874
subst 21250 21576 21270 21865 21875
subst 21250 21270 20954 21574 21876
refl 21246
law 21878
subst 21249 21245 20954 21877 21879
+ 18290 1
+ 18286 21866
= 21881 21882
+ 21083 5
+ 21884 1
= 21885 21084
all 21886
spec 23 18171 1796
spec 21887 18232 21888
spec 21883 18269 21889
subst 20936 21246 20955 21880 21890
subst 20936 20955 20674 21244 21891
refl 20932
law 21893
subst 20935 20931 20674 21892 21894
+ 18291 1
+ 18285 21881
= 21896 21897
+ 20787 5
+ 21899 1
= 21900 20788
all 21901
spec 23 18168 1796
spec 21902 18233 21903
spec 21898 18269 21904
subst 20658 20932 20675 21895 21905
subst 20658 20675 20394 20930 21906
refl 20654
law 21908
subst 20657 20653 20394 21907 21909
+ 18292 1
+ 18284 21896
= 21911 21912
+ 20509 5
+ 21914 1
= 21915 20510
all 21916
spec 23 18167 1796
spec 21917 18234 21918
spec 21913 18269 21919
subst 20378 20654 20395 21910 21920
subst 20378 20395 20148 20652 21921
refl 20374
law 21923
subst 20377 20373 20148 21922 21924
+ 18293 1
+ 18175 21911
= 21926 21927
+ 18317 5
+ 21929 1
= 21930 20248
all 21931
spec 23 18164 1796
spec 21932 18235 21933
spec 21928 18269 21934
subst 20134 20374 20149 21925 21935
subst 20134 20149 19920 20372 21936
refl 20130
law 21938
subst 20133 20129 19920 21937 21939
+ 18294 1
+ 18283 21926
= 21941 21942
+ 20012 5
+ 21944 1
= 21945 20013
all 21946
spec 23 18162 1796
spec 21947 18236 21948
spec 21943 18269 21949
subst 19907 20130 19921 21940 21950
subst 19907 19921 19692 20128 21951
refl 19903
law 21953
subst 19906 19902 19692 21952 21954
+ 18295 1
+ 18282 21941
= 21956 21957
+ 19785 5
+ 21959 1
= 21960 19786
all 21961
spec 23 18161 1796
spec 21962 18237 21963
spec 21958 18269 21964
subst 19679 19903 19693 21955 21965
subst 19679 19693 19479 19901 21966
refl 19675
law 21968
subst 19678 19674 19479 21967 21969
+ 18296 1
+ 18281 21956
= 21971 21972
+ 19566 5
+ 21974 1
= 21975 19567
all 21976
spec 23 18159 1796
spec 21977 18238 21978
spec 21973 18269 21979
subst 19467 19675 19480 21970 21980
subst 19467 19480 19301 19673 21981
refl 19463
law 21983
subst 19466 19462 19301 21982 21984
+ 18297 1
+ 18280 21971
= 21986 21987
+ 19372 5
+ 21989 1
= 21990 19373
all 21991
spec 23 18156 1796
spec 21992 18239 21993
spec 21988 18269 21994
subst 19291 19463 19302 21985 21995
subst 19291 19302 19123 19461 21996
refl 19287
law 21998
subst 19290 19286 19123 21997 21999
+ 18298 1
+ 18279 21986
= 22001 22002
+ 19196 5
+ 22004 1
= 22005 19197
all 22006
spec 23 18155 1796
spec 22007 18240 22008
spec 22003 18269 22009
subst 19113 19287 19124 22000 22010
subst 19113 19124 18979 19285 22011
refl 19109
law 22013
subst 19112 19108 18979 22012 22014
+ 18299 1
+ 18278 22001
= 22016 22017
+ 18174 5
+ 22019 1
= 22020 19037
all 22021
spec 23 18152 1796
spec 22022 18241 22023
spec 22018 18269 22024
subst 18971 19109 18980 22015 22025
subst 18971 18980 18853 19107 22026
refl 18967
law 22028
subst 18970 18966 18853 22027 22029
+ 18300 1
+ 18277 22016
= 22031 22032
+ 18903 5
+ 22034 1
= 22035 18904
all 22036
spec 23 18150 1796
spec 22037 18242 22038
spec 22033 18269 22039
subst 18846 18967 18854 22030 22040
subst 18846 18854 18727 18965 22041
refl 18842
law 22043
subst 18845 18841 18727 22042 22044
+ 18301 1
+ 18276 22031
= 22046 22047
+ 18173 5
+ 22049 1
= 22050 18779
all 22051
spec 23 18149 1796
spec 22052 18243 22053
spec 22048 18269 22054
subst 18720 18842 18728 22045 22055
subst 18720 18728 18634 18840 22056
refl 18716
law 22058
subst 18719 18715 18634 22057 22059
+ 18302 1
+ 18275 22046
= 22061 22062
+ 18670 5
+ 22064 1
= 22065 18671
all 22066
spec 23 18146 1796
spec 22067 18244 22068
spec 22063 18269 22069
subst 18629 18716 18635 22060 22070
subst 18629 18635 18541 18714 22071
refl 18625
law 22073
subst 18628 18624 18541 22072 22074
+ 18303 1
+ 18274 22061
= 22076 22077
+ 18579 5
+ 22079 1
= 22080 18580
all 22081
spec 23 18145 1796
spec 22082 18245 22083
spec 22078 18269 22084
subst 18536 18625 18542 22075 22085
subst 18536 18542 18482 18623 22086
refl 18532
law 22088
subst 18535 18531 18482 22087 22089
+ 18304 1
+ 18273 22076
= 22091 22092
+ 18504 5
+ 22094 1
= 22095 18505
all 22096
spec 23 18142 1796
spec 22097 18246 22098
spec 22093 18269 22099
subst 18479 18532 18483 22090 22100
subst 18479 18483 18425 18530 22101
refl 18475
law 22103
subst 18478 18474 18425 22102 22104
+ 18305 1
+ 18272 22091
= 22106 22107
+ 18167 5
+ 22109 1
= 22110 18448
all 22111
spec 23 18141 1796
spec 22112 18247 22113
spec 22108 18269 22114
subst 18422 18475 18426 22105 22115
subst 18422 18426 18347 18473 22116
refl 18418
law 22118
subst 18421 18417 18347 22117 22119
+ 18306 1
+ 18271 22106
= 22121 22122
+ 18399 5
+ 22124 1
= 22125 18400
all 22126
spec 23 18139 1796
spec 22127 18248 22128
spec 22123 18269 22129
subst 18345 18418 18348 22120 22130
subst 18345 18348 18213 18416 22131
refl 18340
law 22133
subst 18344 18339 18213 22132 22134
+ 18307 1
+ 18153 22121
= 22136 22137
+ 18164 5
+ 22139 1
+ 18164 8
= 22140 22141
all 22142
spec 23 18136 1796
spec 22143 18249 22144
spec 22138 18269 22145
subst 18338 18340 18214 22135 22146
+ 18250 557
+ 18307 18228
= 22149 22136
= 18228 1
+ 18166 18251
+ 18165 22152
+ 18154 22153
+ 18151 22154
+ 18143 22155
+ 18138 22156
+ 18169 18170
+ 18163 22158
+ 18160 22159
+ 18158 22160
+ 18157 22161
+ 18153 22162
+ 18148 22163
+ 18147 22164
+ 18144 22165
+ 18140 22166
+ 18137 22167
+ 22157 22168
+ 18313 18318
+ 18312 22170
+ 18165 22171
+ 18310 22172
+ 18308 22173
+ 18155 22174
+ 18314 18315
+ 18172 22176
+ 18171 22177
+ 18311 22178
+ 18166 22179
+ 18164 22180
+ 18163 22181
+ 18309 22182
+ 18159 22183
+ 18157 22184
+ 18154 22185
+ 22175 22186
= 22187 1
+ 18137 18267
+ 18138 22189
+ 18155 18392
+ 18154 18394
= 22191 22192
+ 18279 8
+ 5 19193
= 22194 22195
all 22196
spec 34 18138 1796
spec 22197 18137 22198
spec 22193 18267 22199
+ 22156 22168
+ 18138 22201
+ 22174 22186
+ 18155 22203
= 22204 18394
= 22203 1
+ 18140 18265
+ 18137 22207
+ 18143 22208
+ 18157 18332
+ 18154 22210
+ 18308 22211
= 22212 1
+ 18143 22207
+ 18137 22214
+ 18308 22210
+ 18154 22216
= 22217 18392
+ 18308 18443
+ 18157 18572
= 22219 22220
* 17 1249
+ 22222 8
+ 22222 1
+ 5 22224
= 22223 22225
all 22226
spec 34 18143 1796
spec 22227 18140 22228
spec 22221 18265 22229
refl 22215
law 22231
subst 22218 22214 18267 22230 22232
+ 18308 18392
+ 18154 18572
= 22234 22235
spec 22227 18137 22228
spec 22236 22207 22237
subst 22213 22215 22189 22233 22238
+ 22155 22168
+ 18143 22240
+ 22173 22186
+ 18308 22242
= 22243 18572
= 22242 1
+ 18148 18261
+ 18147 22246
+ 18144 22247
+ 18140 22248
+ 18137 22249
+ 18151 22250
+ 18163 18328
+ 18309 22252
+ 18159 22253
+ 18157 22254
+ 18154 22255
+ 18310 22256
= 22257 1
+ 18151 22249
+ 18137 22259
+ 18310 22255
+ 18154 22261
= 22262 18392
= 22261 1
+ 18151 22248
+ 18140 22265
+ 18310 22254
+ 18157 22267
= 22268 18443
= 22267 1
+ 18151 22247
+ 18144 22271
+ 18310 22253
+ 18159 22273
= 22274 18574
= 22273 1
+ 18151 22246
+ 18147 22277
+ 18310 22252
+ 18309 22279
= 22280 18772
+ 18310 18774
+ 18163 19032
= 22282 22283
* 78 1259
+ 22285 8
+ 22285 1
+ 5 22287
= 22286 22288
all 22289
spec 34 18151 1796
spec 22290 18148 22291
spec 22284 18261 22292
refl 22278
law 22294
subst 22281 22277 18263 22293 22295
+ 18310 18772
+ 18309 19032
= 22297 22298
spec 22290 18147 22291
spec 22299 22246 22300
subst 22276 22278 18264 22296 22301
refl 22272
law 22303
subst 22275 22271 18264 22302 22304
+ 18310 18574
+ 18159 19032
= 22306 22307
spec 22290 18144 22291
spec 22308 22247 22309
subst 22270 22272 18265 22305 22310
refl 22266
law 22312
subst 22269 22265 18265 22311 22313
+ 18310 18443
+ 18157 19032
= 22315 22316
spec 22290 18140 22291
spec 22317 22248 22318
subst 22264 22266 22207 22314 22319
refl 22260
law 22321
subst 22263 22259 22207 22320 22322
+ 18310 18392
+ 18154 19032
= 22324 22325
spec 22290 18137 22291
spec 22326 22249 22327
subst 22258 22260 22208 22323 22328
+ 22154 22168
+ 18151 22330
+ 22172 22186
+ 18310 22332
= 22333 19032
= 22332 1
+ 18153 18259
+ 18148 22336
+ 18147 22337
+ 18144 22338
+ 18140 22339
+ 18137 22340
+ 18154 22341
+ 18164 18326
+ 18163 22343
+ 18309 22344
+ 18159 22345
+ 18157 22346
+ 18154 22347
+ 18165 22348
= 22349 1
+ 18154 22340
+ 18137 22351
+ 18165 22347
+ 18154 22353
= 22354 18392
= 22353 1
+ 18154 22339
+ 18140 22357
+ 18165 22346
+ 18157 22359
= 22360 18443
= 22359 1
+ 18154 22338
+ 18144 22363
+ 18165 22345
+ 18159 22365
= 22366 18574
= 22365 1
+ 18154 22337
+ 18147 22369
+ 18165 22344
+ 18309 22371
= 22372 18772
= 22371 1
+ 18154 22336
+ 18148 22375
+ 18165 22343
+ 18163 22377
= 22378 18774
+ 18165 19189
+ 18164 19191
= 22380 22381
+ 18312 8
+ 5 20502
= 22383 22384
all 22385
spec 34 18154 1796
spec 22386 18153 22387
spec 22382 18259 22388
refl 22376
law 22390
subst 22379 22375 18261 22389 22391
+ 18165 18774
+ 18163 19191
= 22393 22394
spec 22386 18148 22387
spec 22395 22336 22396
subst 22374 22376 22246 22392 22397
refl 22370
law 22399
subst 22373 22369 22246 22398 22400
+ 18165 18772
+ 18309 19191
= 22402 22403
spec 22386 18147 22387
spec 22404 22337 22405
subst 22368 22370 22247 22401 22406
refl 22364
law 22408
subst 22367 22363 22247 22407 22409
+ 18165 18574
+ 18159 19191
= 22411 22412
spec 22386 18144 22387
spec 22413 22338 22414
subst 22362 22364 22248 22410 22415
refl 22358
law 22417
subst 22361 22357 22248 22416 22418
+ 18165 18443
+ 18157 19191
= 22420 22421
spec 22386 18140 22387
spec 22422 22339 22423
subst 22356 22358 22249 22419 22424
refl 22352
law 22426
subst 22355 22351 22249 22425 22427
+ 18165 18392
+ 18154 19191
= 22429 22430
spec 22386 18137 22387
spec 22431 22340 22432
subst 22350 22352 22250 22428 22433
+ 22153 22168
+ 18154 22435
+ 22171 22186
+ 18165 22437
= 22438 19191
= 22437 1
+ 18163 18254
+ 18160 22441
+ 18158 22442
+ 18157 22443
+ 18153 22444
+ 18148 22445
+ 18147 22446
+ 18144 22447
+ 18140 22448
+ 18137 22449
+ 18165 22450
+ 18172 18321
+ 18171 22452
+ 18311 22453
+ 18166 22454
+ 18164 22455
+ 18163 22456
+ 18309 22457
+ 18159 22458
+ 18157 22459
+ 18154 22460
+ 18312 22461
= 22462 1
+ 18165 22449
+ 18137 22464
+ 18312 22460
+ 18154 22466
= 22467 18392
= 22466 1
+ 18165 22448
+ 18140 22470
+ 18312 22459
+ 18157 22472
= 22473 18443
= 22472 1
+ 18165 22447
+ 18144 22476
+ 18312 22458
+ 18159 22478
= 22479 18574
= 22478 1
+ 18165 22446
+ 18147 22482
+ 18312 22457
+ 18309 22484
= 22485 18772
= 22484 1
+ 18165 22445
+ 18148 22488
+ 18312 22456
+ 18163 22490
= 22491 18774
= 22490 1
+ 18165 22444
+ 18153 22494
+ 18312 22455
+ 18164 22496
= 22497 19189
= 22496 1
+ 18165 22443
+ 18157 22500
+ 18312 22454
+ 18166 22502
= 22503 19559
= 22502 1
+ 18165 22442
+ 18158 22506
+ 18312 22453
+ 18311 22508
= 22509 19561
= 22508 1
+ 18165 22441
+ 18160 22512
+ 18312 22452
+ 18171 22514
= 22515 19780
+ 18312 20243
+ 18172 20502
= 22517 22518
* 77 2595
+ 22520 8
+ 22520 1
+ 5 22522
= 22521 22523
all 22524
spec 34 18165 1796
spec 22525 18163 22526
spec 22519 18254 22527
refl 22513
law 22529
subst 22516 22512 18256 22528 22530
+ 18312 19780
+ 18171 20502
= 22532 22533
spec 22525 18160 22526
spec 22534 22441 22535
subst 22511 22513 18257 22531 22536
refl 22507
law 22538
subst 22510 22506 18257 22537 22539
+ 18312 19561
+ 18311 20502
= 22541 22542
spec 22525 18158 22526
spec 22543 22442 22544
subst 22505 22507 18258 22540 22545
refl 22501
law 22547
subst 22504 22500 18258 22546 22548
+ 18312 19559
+ 18166 20502
= 22550 22551
spec 22525 18157 22526
spec 22552 22443 22553
subst 22499 22501 18259 22549 22554
refl 22495
law 22556
subst 22498 22494 18259 22555 22557
+ 18312 19189
+ 18164 20502
= 22559 22560
spec 22525 18153 22526
spec 22561 22444 22562
subst 22493 22495 22336 22558 22563
refl 22489
law 22565
subst 22492 22488 22336 22564 22566
+ 18312 18774
+ 18163 20502
= 22568 22569
spec 22525 18148 22526
spec 22570 22445 22571
subst 22487 22489 22337 22567 22572
refl 22483
law 22574
subst 22486 22482 22337 22573 22575
+ 18312 18772
+ 18309 20502
= 22577 22578
spec 22525 18147 22526
spec 22579 22446 22580
subst 22481 22483 22338 22576 22581
refl 22477
law 22583
subst 22480 22476 22338 22582 22584
+ 18312 18574
+ 18159 20502
= 22586 22587
spec 22525 18144 22526
spec 22588 22447 22589
subst 22475 22477 22339 22585 22590
refl 22471
law 22592
subst 22474 22470 22339 22591 22593
+ 18312 18443
+ 18157 20502
= 22595 22596
spec 22525 18140 22526
spec 22597 22448 22598
subst 22469 22471 22340 22594 22599
refl 22465
law 22601
subst 22468 22464 22340 22600 22602
+ 18312 18392
+ 18154 20502
= 22604 22605
spec 22525 18137 22526
spec 22606 22449 22607
subst 22463 22465 22341 22603 22608
+ 22152 22168
+ 18165 22610
+ 22170 22186
+ 18312 22612
= 22613 20502
= 22612 1
+ 18163 18253
+ 18160 22616
+ 18158 22617
+ 18157 22618
+ 18153 22619
+ 18148 22620
+ 18147 22621
+ 18144 22622
+ 18140 22623
+ 18137 22624
+ 18166 22625
+ 18172 18320
+ 18171 22627
+ 18311 22628
+ 18166 22629
+ 18164 22630
+ 18163 22631
+ 18309 22632
+ 18159 22633
+ 18157 22634
+ 18154 22635
+ 18313 22636
= 22637 1
+ 18166 22624
+ 18137 22639
+ 18313 22635
+ 18154 22641
= 22642 18392
= 22641 1
+ 18166 22623
+ 18140 22645
+ 18313 22634
+ 18157 22647
= 22648 18443
= 22647 1
+ 18166 22622
+ 18144 22651
+ 18313 22633
+ 18159 22653
= 22654 18574
= 22653 1
+ 18166 22621
+ 18147 22657
+ 18313 22632
+ 18309 22659
= 22660 18772
= 22659 1
+ 18166 22620
+ 18148 22663
+ 18313 22631
+ 18163 22665
= 22666 18774
= 22665 1
+ 18166 22619
+ 18153 22669
+ 18313 22630
+ 18164 22671
= 22672 19189
= 22671 1
+ 18166 22618
+ 18157 22675
+ 18313 22629
+ 18166 22677
= 22678 19559
= 22677 1
+ 18166 22617
+ 18158 22681
+ 18313 22628
+ 18311 22683
= 22684 19561
= 22683 1
+ 18166 22616
+ 18160 22687
+ 18313 22627
+ 18171 22689
= 22690 19780
+ 18313 20243
+ 18172 20504
= 22692 22693
* 77 13374
+ 22695 8
+ 22695 1
+ 5 22697
= 22696 22698
all 22699
spec 34 18166 1796
spec 22700 18163 22701
spec 22694 18253 22702
refl 22688
law 22704
subst 22691 22687 22441 22703 22705
+ 18313 19780
+ 18171 20504
= 22707 22708
spec 22700 18160 22701
spec 22709 22616 22710
subst 22686 22688 22442 22706 22711
refl 22682
law 22713
subst 22685 22681 22442 22712 22714
+ 18313 19561
+ 18311 20504
= 22716 22717
spec 22700 18158 22701
spec 22718 22617 22719
subst 22680 22682 22443 22715 22720
refl 22676
law 22722
subst 22679 22675 22443 22721 22723
+ 18313 19559
+ 18166 20504
= 22725 22726
spec 22700 18157 22701
spec 22727 22618 22728
subst 22674 22676 22444 22724 22729
refl 22670
law 22731
subst 22673 22669 22444 22730 22732
+ 18313 19189
+ 18164 20504
= 22734 22735
spec 22700 18153 22701
spec 22736 22619 22737
subst 22668 22670 22445 22733 22738
refl 22664
law 22740
subst 22667 22663 22445 22739 22741
+ 18313 18774
+ 18163 20504
= 22743 22744
spec 22700 18148 22701
spec 22745 22620 22746
subst 22662 22664 22446 22742 22747
refl 22658
law 22749
subst 22661 22657 22446 22748 22750
+ 18313 18772
+ 18309 20504
= 22752 22753
spec 22700 18147 22701
spec 22754 22621 22755
subst 22656 22658 22447 22751 22756
refl 22652
law 22758
subst 22655 22651 22447 22757 22759
+ 18313 18574
+ 18159 20504
= 22761 22762
spec 22700 18144 22701
spec 22763 22622 22764
subst 22650 22652 22448 22760 22765
refl 22646
law 22767
subst 22649 22645 22448 22766 22768
+ 18313 18443
+ 18157 20504
= 22770 22771
spec 22700 18140 22701
spec 22772 22623 22773
subst 22644 22646 22449 22769 22774
refl 22640
law 22776
subst 22643 22639 22449 22775 22777
+ 18313 18392
+ 18154 20504
= 22779 22780
spec 22700 18137 22701
spec 22781 22624 22782
subst 22638 22640 22450 22778 22783
+ 18251 22168
+ 18166 22785
+ 18318 22186
+ 18313 22787
= 22788 20504
= 22787 1
+ 18170 18175
+ 18169 22791
+ 18163 22792
+ 18160 22793
+ 18158 22794
+ 18157 22795
+ 18153 22796
+ 18148 22797
+ 18147 22798
+ 18144 22799
+ 18140 22800
+ 18137 22801
+ 18172 22802
+ 18315 18317
+ 18314 22804
+ 18172 22805
+ 18171 22806
+ 18311 22807
+ 18166 22808
+ 18164 22809
+ 18163 22810
+ 18309 22811
+ 18159 22812
+ 18157 22813
+ 18154 22814
+ 18316 22815
= 22816 1
+ 18172 22801
+ 18137 22818
+ 18316 22814
+ 18154 22820
= 22821 18392
= 22820 1
+ 18172 22800
+ 18140 22824
+ 18316 22813
+ 18157 22826
= 22827 18443
= 22826 1
+ 18172 22799
+ 18144 22830
+ 18316 22812
+ 18159 22832
= 22833 18574
= 22832 1
+ 18172 22798
+ 18147 22836
+ 18316 22811
+ 18309 22838
= 22839 18772
= 22838 1
+ 18172 22797
+ 18148 22842
+ 18316 22810
+ 18163 22844
= 22845 18774
= 22844 1
+ 18172 22796
+ 18153 22848
+ 18316 22809
+ 18164 22850
= 22851 19189
= 22850 1
+ 18172 22795
+ 18157 22854
+ 18316 22808
+ 18166 22856
= 22857 19559
= 22856 1
+ 18172 22794
+ 18158 22860
+ 18316 22807
+ 18311 22862
= 22863 19561
= 22862 1
+ 18172 22793
+ 18160 22866
+ 18316 22806
+ 18171 22868
= 22869 19780
= 22868 1
+ 18172 22792
+ 18163 22872
+ 18316 22805
+ 18172 22874
= 22875 20243
= 22874 1
+ 18172 22791
+ 18169 22878
+ 18316 22804
+ 18314 22880
= 22881 21076
+ 18316 21078
+ 18315 21399
= 22883 22884
* 75 14106
+ 22886 8
+ 22886 1
+ 5 22888
= 22887 22889
all 22890
spec 34 18172 1796
spec 22891 18170 22892
spec 22885 18175 22893
refl 22879
law 22895
subst 22882 22878 18252 22894 22896
+ 18316 21076
+ 18314 21399
= 22898 22899
spec 22891 18169 22892
spec 22900 22791 22901
subst 22877 22879 18253 22897 22902
refl 22873
law 22904
subst 22876 22872 18253 22903 22905
+ 18316 20243
+ 18172 21399
= 22907 22908
spec 22891 18163 22892
spec 22909 22792 22910
subst 22871 22873 22616 22906 22911
refl 22867
law 22913
subst 22870 22866 22616 22912 22914
+ 18316 19780
+ 18171 21399
= 22916 22917
spec 22891 18160 22892
spec 22918 22793 22919
subst 22865 22867 22617 22915 22920
refl 22861
law 22922
subst 22864 22860 22617 22921 22923
+ 18316 19561
+ 18311 21399
= 22925 22926
spec 22891 18158 22892
spec 22927 22794 22928
subst 22859 22861 22618 22924 22929
refl 22855
law 22931
subst 22858 22854 22618 22930 22932
+ 18316 19559
+ 18166 21399
= 22934 22935
spec 22891 18157 22892
spec 22936 22795 22937
subst 22853 22855 22619 22933 22938
refl 22849
law 22940
subst 22852 22848 22619 22939 22941
+ 18316 19189
+ 18164 21399
= 22943 22944
spec 22891 18153 22892
spec 22945 22796 22946
subst 22847 22849 22620 22942 22947
refl 22843
law 22949
subst 22846 22842 22620 22948 22950
+ 18316 18774
+ 18163 21399
= 22952 22953
spec 22891 18148 22892
spec 22954 22797 22955
subst 22841 22843 22621 22951 22956
refl 22837
law 22958
subst 22840 22836 22621 22957 22959
+ 18316 18772
+ 18309 21399
= 22961 22962
spec 22891 18147 22892
spec 22963 22798 22964
subst 22835 22837 22622 22960 22965
refl 22831
law 22967
subst 22834 22830 22622 22966 22968
+ 18316 18574
+ 18159 21399
= 22970 22971
spec 22891 18144 22892
spec 22972 22799 22973
subst 22829 22831 22623 22969 22974
refl 22825
law 22976
subst 22828 22824 22623 22975 22977
+ 18316 18443
+ 18157 21399
= 22979 22980
spec 22891 18140 22892
spec 22981 22800 22982
subst 22823 22825 22624 22978 22983
refl 22819
law 22985
subst 22822 22818 22624 22984 22986
+ 18316 18392
+ 18154 21399
= 22988 22989
spec 22891 18137 22892
spec 22990 22801 22991
subst 22817 22819 22625 22987 22992
+ 18175 22168
+ 18172 22994
+ 18317 22186
+ 18316 22996
= 22997 21399
= 22996 1
+ 18175 22167
+ 18137 23000
+ 18317 22185
+ 18154 23002
= 23003 18392
= 23002 1
+ 18175 22166
+ 18140 23006
+ 18317 22184
+ 18157 23008
= 23009 18443
= 23008 1
+ 18175 22165
+ 18144 23012
+ 18317 22183
+ 18159 23014
= 23015 18574
= 23014 1
+ 18175 22164
+ 18147 23018
+ 18317 22182
+ 18309 23020
= 23021 18772
= 23020 1
+ 18175 22163
+ 18148 23024
+ 18317 22181
+ 18163 23026
= 23027 18774
= 23026 1
+ 18175 22162
+ 18153 23030
+ 18317 22180
+ 18164 23032
= 23033 19189
= 23032 1
+ 18175 22161
+ 18157 23036
+ 18317 22179
+ 18166 23038
= 23039 19559
= 23038 1
+ 18175 22160
+ 18158 23042
+ 18317 22178
+ 18311 23044
= 23045 19561
= 23044 1
+ 18175 22159
+ 18160 23048
+ 18317 22177
+ 18171 23050
= 23051 19780
= 23050 1
+ 18175 22158
+ 18163 23054
+ 18317 22176
+ 18172 23056
= 23057 20243
= 23056 1
+ 18175 18170
+ 18169 23060
+ 18317 18315
+ 18314 23062
= 23063 21076
+ 1 18317
= 20249 23065
spec 15 18175 1796
spec 23066 18170 23067
refl 23061
law 23069
subst 23064 23060 22791 23068 23070
+ 18317 21076
+ 18314 20249
= 23072 23073
* 75 14217
+ 23075 8
+ 23075 1
+ 5 23077
= 23076 23078
all 23079
spec 34 18175 1796
spec 23080 18169 23081
spec 23074 18170 23082
subst 23059 23061 22792 23071 23083
refl 23055
law 23085
subst 23058 23054 22792 23084 23086
+ 18317 20243
+ 18172 20249
= 23088 23089
spec 23080 18163 23081
spec 23090 22158 23091
subst 23053 23055 22793 23087 23092
refl 23049
law 23094
subst 23052 23048 22793 23093 23095
+ 18317 19780
+ 18171 20249
= 23097 23098
spec 23080 18160 23081
spec 23099 22159 23100
subst 23047 23049 22794 23096 23101
refl 23043
law 23103
subst 23046 23042 22794 23102 23104
+ 18317 19561
+ 18311 20249
= 23106 23107
spec 23080 18158 23081
spec 23108 22160 23109
subst 23041 23043 22795 23105 23110
refl 23037
law 23112
subst 23040 23036 22795 23111 23113
+ 18317 19559
+ 18166 20249
= 23115 23116
spec 23080 18157 23081
spec 23117 22161 23118
subst 23035 23037 22796 23114 23119
refl 23031
law 23121
subst 23034 23030 22796 23120 23122
+ 18317 19189
+ 18164 20249
= 23124 23125
spec 23080 18153 23081
spec 23126 22162 23127
subst 23029 23031 22797 23123 23128
refl 23025
law 23130
subst 23028 23024 22797 23129 23131
+ 18317 18774
+ 18163 20249
= 23133 23134
spec 23080 18148 23081
spec 23135 22163 23136
subst 23023 23025 22798 23132 23137
refl 23019
law 23139
subst 23022 23018 22798 23138 23140
+ 18317 18772
+ 18309 20249
= 23142 23143
spec 23080 18147 23081
spec 23144 22164 23145
subst 23017 23019 22799 23141 23146
refl 23013
law 23148
subst 23016 23012 22799 23147 23149
+ 18317 18574
+ 18159 20249
= 23151 23152
spec 23080 18144 23081
spec 23153 22165 23154
subst 23011 23013 22800 23150 23155
refl 23007
law 23157
subst 23010 23006 22800 23156 23158
+ 18317 18443
+ 18157 20249
= 23160 23161
spec 23080 18140 23081
spec 23162 22166 23163
subst 23005 23007 22801 23159 23164
refl 23001
law 23166
subst 23004 23000 22801 23165 23167
+ 18317 18392
+ 18154 20249
= 23169 23170
spec 23080 18137 23081
spec 23171 22167 23172
subst 22999 23001 22802 23168 23173
refl 22995
law 23175
subst 22998 22994 22802 23174 23176
+ 18318 1
+ 18316 20249
= 23178 23179
+ 22886 5
+ 23181 1
= 23182 22887
all 23183
spec 23 18172 1796
spec 23184 18175 23185
spec 23180 22168 23186
subst 22790 22995 22803 23177 23187
subst 22790 22803 22625 22993 23188
refl 22786
law 23190
subst 22789 22785 22625 23189 23191
+ 22170 1
+ 18313 23178
= 23193 23194
+ 22695 5
+ 23196 1
= 23197 22696
all 23198
spec 23 18166 1796
spec 23199 18251 23200
spec 23195 22168 23201
subst 22615 22786 22626 23192 23202
subst 22615 22626 22450 22784 23203
refl 22611
law 23205
subst 22614 22610 22450 23204 23206
+ 22171 1
+ 18312 23193
= 23208 23209
+ 22520 5
+ 23211 1
= 23212 22521
all 23213
spec 23 18165 1796
spec 23214 22152 23215
spec 23210 22168 23216
subst 22440 22611 22451 23207 23217
subst 22440 22451 22341 22609 23218
refl 22436
law 23220
subst 22439 22435 22341 23219 23221
+ 22172 1
+ 18165 23208
= 23223 23224
+ 18312 5
+ 23226 1
= 23227 22383
all 23228
spec 23 18154 1796
spec 23229 22153 23230
spec 23225 22168 23231
subst 22335 22436 22342 23222 23232
subst 22335 22342 22250 22434 23233
refl 22331
law 23235
subst 22334 22330 22250 23234 23236
+ 22173 1
+ 18310 23223
= 23238 23239
+ 22285 5
+ 23241 1
= 23242 22286
all 23243
spec 23 18151 1796
spec 23244 22154 23245
spec 23240 22168 23246
subst 22245 22331 22251 23237 23247
subst 22245 22251 22208 22329 23248
refl 22241
law 23250
subst 22244 22240 22208 23249 23251
+ 22174 1
+ 18308 23238
= 23253 23254
+ 22222 5
+ 23256 1
= 23257 22223
all 23258
spec 23 18143 1796
spec 23259 22155 23260
spec 23255 22168 23261
subst 22206 22241 22209 23252 23262
subst 22206 22209 22189 22239 23263
refl 22202
law 23265
subst 22205 22201 22189 23264 23266
+ 22175 1
+ 18155 23253
= 23268 23269
+ 18279 5
+ 23271 1
= 23272 22194
all 23273
spec 23 18138 1796
spec 23274 22156 23275
spec 23270 22168 23276
subst 22188 22202 22190 23267 23277
subst 22188 22190 18269 22200 23278
+ 22157 556
+ 22175 18227
= 23281 23268
= 18227 1
+ 18160 18170
+ 18158 23284
+ 18148 23285
+ 18144 23286
+ 18140 23287
+ 18163 18169
+ 18157 23289
+ 18153 23290
+ 18147 23291
+ 18137 23292
+ 23288 23293
+ 18171 18315
+ 18311 23295
+ 18163 23296
+ 18159 23297
+ 18157 23298
+ 18172 18314
+ 18166 23300
+ 18164 23301
+ 18309 23302
+ 18154 23303
+ 23299 23304
= 23305 1
+ 18137 22166
+ 18140 23307
+ 18157 18392
+ 18154 18443
= 23309 23310
+ 18166 8
+ 5 19559
= 23312 23313
all 23314
spec 34 18140 1796
spec 23315 18137 23316
spec 23311 22166 23317
+ 23287 23293
+ 18140 23319
+ 23298 23304
+ 18157 23321
= 23322 18443
= 23321 1
+ 18137 22165
+ 18144 23325
+ 18159 18392
+ 18154 18574
= 23327 23328
+ 18281 8
+ 5 19563
= 23330 23331
all 23332
spec 34 18144 1796
spec 23333 18137 23334
spec 23329 22165 23335
+ 23286 23293
+ 18144 23337
+ 23297 23304
+ 18159 23339
= 23340 18574
= 23339 1
+ 18147 22163
+ 18137 23343
+ 18148 23344
+ 18309 22181
+ 18154 23346
+ 18163 23347
= 23348 1
+ 18148 23343
+ 18137 23350
+ 18163 23346
+ 18154 23352
= 23353 18392
+ 18163 18772
+ 18309 18774
= 23355 23356
+ 18172 8
+ 5 20243
= 23358 23359
all 23360
spec 34 18148 1796
spec 23361 18147 23362
spec 23357 22163 23363
refl 23351
law 23365
subst 23354 23350 22165 23364 23366
+ 18163 18392
+ 18154 18774
= 23368 23369
spec 23361 18137 23362
spec 23370 23343 23371
subst 23349 23351 23325 23367 23372
+ 23285 23293
+ 18148 23374
+ 23296 23304
+ 18163 23376
= 23377 18774
= 23376 1
+ 18157 22160
+ 18153 23380
+ 18147 23381
+ 18137 23382
+ 18158 23383
+ 18166 22178
+ 18164 23385
+ 18309 23386
+ 18154 23387
+ 18311 23388
= 23389 1
+ 18158 23382
+ 18137 23391
+ 18311 23387
+ 18154 23393
= 23394 18392
= 23393 1
+ 18158 23381
+ 18147 23397
+ 18311 23386
+ 18309 23399
= 23400 18772
= 23399 1
+ 18158 23380
+ 18153 23403
+ 18311 23385
+ 18164 23405
= 23406 19189
+ 18311 19559
+ 18166 19561
= 23408 23409
* 78 789
+ 23411 8
+ 23411 1
+ 5 23413
= 23412 23414
all 23415
spec 34 18158 1796
spec 23416 18157 23417
spec 23410 22160 23418
refl 23404
law 23420
subst 23407 23403 22162 23419 23421
+ 18311 19189
+ 18164 19561
= 23423 23424
spec 23416 18153 23417
spec 23425 23380 23426
subst 23402 23404 22163 23422 23427
refl 23398
law 23429
subst 23401 23397 22163 23428 23430
+ 18311 18772
+ 18309 19561
= 23432 23433
spec 23416 18147 23417
spec 23434 23381 23435
subst 23396 23398 23343 23431 23436
refl 23392
law 23438
subst 23395 23391 23343 23437 23439
+ 18311 18392
+ 18154 19561
= 23441 23442
spec 23416 18137 23417
spec 23443 23382 23444
subst 23390 23392 23344 23440 23445
+ 23284 23293
+ 18158 23447
+ 23295 23304
+ 18311 23449
= 23450 19561
= 23449 1
+ 18157 22159
+ 18153 23453
+ 18147 23454
+ 18137 23455
+ 18160 23456
+ 18166 22177
+ 18164 23458
+ 18309 23459
+ 18154 23460
+ 18171 23461
= 23462 1
+ 18160 23455
+ 18137 23464
+ 18171 23460
+ 18154 23466
= 23467 18392
= 23466 1
+ 18160 23454
+ 18147 23470
+ 18171 23459
+ 18309 23472
= 23473 18772
= 23472 1
+ 18160 23453
+ 18153 23476
+ 18171 23458
+ 18164 23478
= 23479 19189
+ 18171 19559
+ 18166 19780
= 23481 23482
+ 18286 8
+ 5 21080
= 23484 23485
all 23486
spec 34 18160 1796
spec 23487 18157 23488
spec 23483 22159 23489
refl 23477
law 23491
subst 23480 23476 23380 23490 23492
+ 18171 19189
+ 18164 19780
= 23494 23495
spec 23487 18153 23488
spec 23496 23453 23497
subst 23475 23477 23381 23493 23498
refl 23471
law 23500
subst 23474 23470 23381 23499 23501
+ 18171 18772
+ 18309 19780
= 23503 23504
spec 23487 18147 23488
spec 23505 23454 23506
subst 23469 23471 23382 23502 23507
refl 23465
law 23509
subst 23468 23464 23382 23508 23510
+ 18171 18392
+ 18154 19780
= 23512 23513
spec 23487 18137 23488
spec 23514 23455 23515
subst 23463 23465 23383 23511 23516
+ 18170 23293
+ 18160 23518
+ 18315 23304
+ 18171 23520
= 23521 19780
= 23520 1
+ 18170 23292
+ 18137 23524
+ 18315 23303
+ 18154 23526
= 23527 18392
= 23526 1
+ 18170 23291
+ 18147 23530
+ 18315 23302
+ 18309 23532
= 23533 18772
= 23532 1
+ 18170 23290
+ 18153 23536
+ 18315 23301
+ 18164 23538
= 23539 19189
= 23538 1
+ 18170 23289
+ 18157 23542
+ 18315 23300
+ 18166 23544
= 23545 19559
= 23544 1
+ 18170 18169
+ 18163 23548
+ 18315 18314
+ 18172 23550
= 23551 20243
+ 1 18315
= 21078 23553
spec 15 18170 1796
spec 23554 18169 23555
refl 23549
law 23557
subst 23552 23548 22158 23556 23558
+ 18315 20243
+ 18172 21078
= 23560 23561
* 75 1307
+ 23563 8
+ 23563 1
+ 5 23565
= 23564 23566
all 23567
spec 34 18170 1796
spec 23568 18163 23569
spec 23562 18169 23570
subst 23547 23549 22159 23559 23571
refl 23543
law 23573
subst 23546 23542 22159 23572 23574
+ 18315 19559
+ 18166 21078
= 23576 23577
spec 23568 18157 23569
spec 23578 23289 23579
subst 23541 23543 23453 23575 23580
refl 23537
law 23582
subst 23540 23536 23453 23581 23583
+ 18315 19189
+ 18164 21078
= 23585 23586
spec 23568 18153 23569
spec 23587 23290 23588
subst 23535 23537 23454 23584 23589
refl 23531
law 23591
subst 23534 23530 23454 23590 23592
+ 18315 18772
+ 18309 21078
= 23594 23595
spec 23568 18147 23569
spec 23596 23291 23597
subst 23529 23531 23455 23593 23598
refl 23525
law 23600
subst 23528 23524 23455 23599 23601
+ 18315 18392
+ 18154 21078
= 23603 23604
spec 23568 18137 23569
spec 23605 23292 23606
subst 23523 23525 23456 23602 23607
refl 23519
law 23609
subst 23522 23518 23456 23608 23610
+ 23295 1
+ 18171 21078
= 23612 23613
+ 18286 5
+ 23615 1
= 23616 23484
all 23617
spec 23 18160 1796
spec 23618 18170 23619
spec 23614 23293 23620
subst 23452 23519 23457 23611 23621
subst 23452 23457 23383 23517 23622
refl 23448
law 23624
subst 23451 23447 23383 23623 23625
+ 23296 1
+ 18311 23612
= 23627 23628
+ 23411 5
+ 23630 1
= 23631 23412
all 23632
spec 23 18158 1796
spec 23633 23284 23634
spec 23629 23293 23635
subst 23379 23448 23384 23626 23636
subst 23379 23384 23344 23446 23637
refl 23375
law 23639
subst 23378 23374 23344 23638 23640
+ 23297 1
+ 18163 23627
= 23642 23643
+ 18172 5
+ 23645 1
= 23646 23358
all 23647
spec 23 18148 1796
spec 23648 23285 23649
spec 23644 23293 23650
subst 23342 23375 23345 23641 23651
subst 23342 23345 23325 23373 23652
refl 23338
law 23654
subst 23341 23337 23325 23653 23655
+ 23298 1
+ 18159 23642
= 23657 23658
+ 18281 5
+ 23660 1
= 23661 23330
all 23662
spec 23 18144 1796
spec 23663 23286 23664
spec 23659 23293 23665
subst 23324 23338 23326 23656 23666
subst 23324 23326 23307 23336 23667
refl 23320
law 23669
subst 23323 23319 23307 23668 23670
+ 23299 1
+ 18157 23657
= 23672 23673
+ 18166 5
+ 23675 1
= 23676 23312
all 23677
spec 23 18140 1796
spec 23678 23287 23679
spec 23674 23293 23680
subst 23306 23320 23308 23671 23681
subst 23306 23308 22168 23318 23682
+ 23288 555
+ 23299 18226
= 23685 23672
= 18226 1
* 101 8049
* 97 8062
= 23689 1
* 101 7247
* 101 8048
+ 23691 23692
* 97 7250
* 97 8061
+ 23694 23695
= 23696 1
+ 18137 23692
+ 18154 23695
= 23699 18392
= 23695 1
* 101 7606
* 101 8047
+ 23702 23703
* 97 802
* 97 8060
+ 23705 23706
= 23707 1
+ 18147 23703
+ 18309 23706
= 23710 18772
= 23706 1
* 101 7250
* 101 8046
+ 23713 23714
* 97 7251
* 97 8059
+ 23716 23717
= 23718 1
+ 18153 23714
+ 18164 23717
= 23721 19189
= 23717 1
* 101 7278
* 101 8045
+ 23724 23725
* 97 7252
* 97 8058
+ 23727 23728
= 23729 1
+ 18157 23725
+ 18166 23728
= 23732 19559
= 23728 1
* 101 7279
* 101 8016
+ 23735 23736
* 97 7253
* 97 8057
+ 23738 23739
= 23740 1
+ 18163 23736
+ 18172 23739
= 23743 20243
= 23739 1
* 78 497
* 77 510
= 23747 289
= 695 819
spec 53 101 1796
spec 23749 77 23750
refl 23746
law 23752
subst 23748 497 1300 23751 23753
* 815 77
* 1320 1
* 77 695
= 23756 23757
* 288 1
* 75 46
= 23759 23760
all 23761
spec 73 78 1796
spec 23762 101 23763
spec 23758 77 23764
* 697 77
* 520 75
= 23767 7248
spec 23749 78 23750
refl 23766
law 23770
subst 23768 697 815 23769 23771
= 1 23767
* 520 1
* 97 289
= 23774 23775
* 694 1
* 94 46
= 23777 23778
all 23779
spec 73 101 1796
spec 23780 78 23781
spec 23776 77 23782
subst 23773 23766 23736 23783 23771
subst 23745 23766 23755 23772 23784
subst 23745 23755 23746 23765 23785
subst 23745 23746 18169 23754 23786
refl 23742
law 23788
subst 23744 23736 18169 23787 23789
+ 1 23739
= 23740 23791
= 23738 1
* 17 504
* 78 494
= 23795 291
spec 23749 75 23750
refl 23794
law 23798
subst 23796 504 1309 23797 23799
* 824 75
* 807 1
* 78 695
= 23802 23803
* 278 1
* 77 46
= 23805 23806
all 23807
spec 73 17 1796
spec 23808 101 23809
spec 23804 75 23810
* 681 75
* 645 95
= 23813 7578
spec 23749 17 23750
refl 23812
law 23816
subst 23814 681 824 23815 23817
= 1 23813
* 645 1
* 97 291
= 23820 23821
spec 23780 17 23781
spec 23822 75 23823
subst 23819 23812 23735 23824 23817
subst 23793 23812 23801 23818 23825
subst 23793 23801 23794 23811 23826
subst 23793 23794 18163 23800 23827
refl 23737
law 23829
subst 23792 23735 18163 23828 23830
subst 23741 23742 23289 23790 23831
* 97 7317
+ 23738 695
= 23833 23834
* 94 8
+ 694 678
= 23836 23837
all 23838
spec 61 101 1796
spec 23839 7279 23840
spec 23835 8016 23841
subst 23734 23737 23289 23832 23842
refl 23731
law 23844
subst 23733 23725 23289 23843 23845
+ 1 23728
= 23729 23847
= 23727 1
* 5 514
* 17 501
= 23851 57
spec 23749 95 23750
refl 23850
law 23854
subst 23852 514 1326 23853 23855
* 809 95
* 799 1
* 17 695
= 23858 23859
* 281 1
* 78 46
= 23861 23862
all 23863
spec 73 5 1796
spec 23864 101 23865
spec 23860 95 23866
* 648 95
* 661 98
= 23869 7606
spec 23749 5 23750
refl 23868
law 23872
subst 23870 648 809 23871 23873
= 1 23869
* 661 1
* 97 57
= 23876 23877
spec 23780 5 23781
spec 23878 95 23879
subst 23875 23868 23724 23880 23873
subst 23849 23868 23857 23874 23881
subst 23849 23857 23850 23867 23882
subst 23849 23850 18157 23856 23883
refl 23726
law 23885
subst 23848 23724 18157 23884 23886
subst 23730 23731 23290 23846 23887
* 97 7297
+ 23727 695
= 23889 23890
spec 23839 7278 23840
spec 23891 8045 23892
subst 23723 23726 23290 23888 23893
refl 23720
law 23895
subst 23722 23714 23290 23894 23896
+ 1 23717
= 23718 23898
= 23716 1
* 5 504
* 17 494
= 23902 57
refl 23901
law 23904
subst 23903 504 1309 23797 23905
* 809 75
spec 23860 75 23866
* 648 75
* 661 95
= 23910 7578
refl 23909
law 23912
subst 23911 648 809 23871 23913
= 1 23910
spec 23878 75 23879
subst 23915 23909 23713 23916 23913
subst 23900 23909 23907 23914 23917
subst 23900 23907 23901 23908 23918
subst 23900 23901 18153 23906 23919
refl 23715
law 23921
subst 23899 23713 18153 23920 23922
subst 23719 23720 23291 23897 23923
* 97 7344
+ 23716 695
= 23925 23926
spec 23839 7250 23840
spec 23927 8046 23928
subst 23712 23715 23291 23924 23929
refl 23709
law 23931
subst 23711 23703 23291 23930 23932
+ 1 23706
= 23707 23934
= 23705 1
* 1 522
* 5 777
= 23938 46
spec 23749 98 23750
refl 23937
law 23941
subst 23939 522 1316 23940 23942
* 801 98
* 828 1
* 5 695
= 23945 23946
spec 73 1 1796
spec 72 101 23948
spec 23947 98 23949
* 664 98
* 677 103
= 23952 810
spec 23749 1 23750
refl 23951
law 23955
subst 23953 664 801 23954 23956
= 1 23952
* 677 1
* 97 46
= 23959 23960
spec 23780 1 23781
spec 23961 98 23962
subst 23958 23951 23702 23963 23956
subst 23936 23951 23944 23957 23964
subst 23936 23944 23937 23950 23965
subst 23936 23937 18147 23943 23966
refl 23704
law 23968
subst 23935 23702 18147 23967 23969
subst 23708 23709 23292 23933 23970
* 97 8112
+ 23705 695
= 23972 23973
spec 23839 7606 23840
spec 23974 8047 23975
subst 23701 23704 23292 23971 23976
refl 23698
law 23978
subst 23700 23692 23292 23977 23979
+ 1 23695
= 23696 23981
= 23694 1
* 1 497
* 5 510
= 23985 46
refl 23984
law 23987
subst 23986 497 1300 23751 23988
* 801 77
spec 23947 77 23949
* 664 77
* 677 75
= 23993 7248
refl 23992
law 23995
subst 23994 664 801 23954 23996
= 1 23993
spec 23961 77 23962
subst 23998 23992 23691 23999 23996
subst 23983 23992 23990 23997 24000
subst 23983 23990 23984 23991 24001
subst 23983 23984 18137 23989 24002
refl 23693
law 24004
subst 23982 23691 18137 24003 24005
subst 23697 23698 23293 23980 24006
* 97 7291
+ 23694 695
= 24008 24009
spec 23839 7247 23840
spec 24010 8048 24011
subst 23690 23693 23293 24007 24012
= 18226 695
refl 555
law 24015
subst 24014 539 8049 8667 24016
subst 23687 23688 23293 24013 24017
refl 23684
law 24019
subst 23686 555 23293 24018 24020
+ 1 18226
= 18227 24022
= 18225 1
* 103 8044
* 101 8056
= 24026 1
* 103 7248
* 103 8043
+ 24028 24029
* 101 8055
+ 23724 24031
= 24032 1
+ 18140 24029
+ 18157 24031
= 24035 18443
= 24031 1
* 103 7578
* 103 8042
+ 24038 24039
* 101 8014
* 101 8054
+ 24041 24042
= 24043 1
+ 18144 24039
+ 18159 24042
= 24046 18574
= 24042 1
* 103 7249
* 103 8041
+ 24049 24050
* 101 8053
+ 23735 24052
= 24053 1
+ 18148 24050
+ 18163 24052
= 24056 18774
= 24052 1
* 103 8014
* 103 8040
+ 24059 24060
* 101 816
* 101 8052
+ 24062 24063
= 24064 1
+ 18158 24060
+ 18311 24063
= 24067 19561
= 24063 1
* 103 8015
* 103 8017
+ 24070 24071
* 101 8017
* 101 8051
+ 24073 24074
= 24075 1
+ 18160 24071
+ 18171 24074
= 24078 19780
= 24074 1
* 78 496
* 77 514
= 24082 289
= 664 801
spec 53 103 1796
spec 24084 75 24085
refl 24081
law 24087
subst 24083 496 1301 24086 24088
* 825 75
* 1300 1
* 77 664
= 24091 24092
spec 23762 103 23763
spec 24093 75 24094
* 680 75
* 497 95
= 24097 7578
spec 24084 78 24085
refl 24096
law 24100
subst 24098 680 825 24099 24101
= 1 24097
* 497 1
* 101 289
= 24104 24105
all 23961
spec 73 103 1796
spec 24107 78 24108
spec 24106 75 24109
subst 24103 24096 24071 24110 24101
subst 24080 24096 24090 24102 24111
subst 24080 24090 24081 24095 24112
subst 24080 24081 18170 24089 24113
refl 24077
law 24115
subst 24079 24071 18170 24114 24116
+ 1 24074
= 24075 24118
= 24073 1
* 17 505
* 78 504
= 24122 291
spec 24084 77 24085
refl 24121
law 24125
subst 24123 505 1310 24124 24126
* 816 77
* 815 1
* 78 664
= 24129 24130
spec 23808 103 23809
spec 24131 77 24132
* 698 77
* 697 75
= 24135 7248
spec 24084 17 24085
refl 24134
law 24138
subst 24136 698 816 24137 24139
= 1 24135
* 697 1
* 101 291
= 24142 24143
spec 24107 17 24108
spec 24144 77 24145
subst 24141 24134 24070 24146 24139
subst 24120 24134 24128 24140 24147
subst 24120 24128 24121 24133 24148
subst 24120 24121 18160 24127 24149
refl 24072
law 24151
subst 24119 24070 18160 24150 24152
subst 24076 24077 23284 24117 24153
* 101 8229
+ 24073 664
= 24155 24156
* 97 8
+ 677 695
= 24158 24159
all 24160
spec 61 103 1796
spec 24161 8015 24162
spec 24157 8017 24163
subst 24069 24072 23284 24154 24164
refl 24066
law 24166
subst 24068 24060 23284 24165 24167
+ 1 24063
= 24064 24169
= 24062 1
* 5 513
* 17 763
= 24173 57
spec 24084 98 24085
refl 24172
law 24176
subst 24174 513 1327 24175 24177
* 802 98
* 824 1
* 17 664
= 24180 24181
spec 23864 103 23865
spec 24182 98 24183
* 663 98
* 681 103
= 24186 810
spec 24084 5 24085
refl 24185
law 24189
subst 24187 663 802 24188 24190
= 1 24186
* 681 1
* 101 57
= 24193 24194
spec 24107 5 24108
spec 24195 98 24196
subst 24192 24185 24059 24197 24190
subst 24171 24185 24179 24191 24198
subst 24171 24179 24172 24184 24199
subst 24171 24172 18158 24178 24200
refl 24061
law 24202
subst 24170 24059 18158 24201 24203
subst 24065 24066 23285 24168 24204
* 101 8081
+ 24062 664
= 24206 24207
spec 24161 8014 24162
spec 24208 8040 24209
subst 24058 24061 23285 24205 24210
refl 24055
law 24212
subst 24057 24050 23285 24211 24213
+ 1 24052
= 24053 24215
= 23735 1
* 5 505
= 23794 57
refl 24218
law 24220
subst 24219 505 1310 24124 24221
* 802 77
spec 24182 77 24183
* 663 77
= 23812 7248
refl 24225
law 24227
subst 24226 663 802 24188 24228
= 1 23812
spec 24195 77 24196
subst 24230 24225 24049 24231 24228
subst 24217 24225 24223 24229 24232
subst 24217 24223 24218 24224 24233
subst 24217 24218 18148 24222 24234
refl 24051
law 24236
subst 24216 24049 18148 24235 24237
subst 24054 24055 23286 24214 24238
* 101 7313
+ 23735 664
= 24240 24241
spec 24161 7249 24162
spec 24242 8041 24243
subst 24048 24051 23286 24239 24244
refl 24045
law 24246
subst 24047 24039 23286 24245 24247
+ 1 24042
= 24043 24249
= 24041 1
* 1 523
* 5 522
= 24253 46
spec 24084 95 24085
refl 24252
law 24256
subst 24254 523 1317 24255 24257
* 810 95
* 809 1
* 5 664
= 24260 24261
spec 72 103 23948
spec 24262 95 24263
* 649 95
* 648 98
= 24266 7606
spec 24084 1 24085
refl 24265
law 24269
subst 24267 649 810 24268 24270
= 1 24266
* 648 1
* 101 46
= 24273 24274
spec 24107 1 24108
spec 24275 95 24276
subst 24272 24265 24038 24277 24270
subst 24251 24265 24259 24271 24278
subst 24251 24259 24252 24264 24279
subst 24251 24252 18144 24258 24280
refl 24040
law 24282
subst 24250 24038 18144 24281 24283
subst 24044 24045 23287 24248 24284
* 101 8077
+ 24041 664
= 24286 24287
spec 24161 7578 24162
spec 24288 8042 24289
subst 24037 24040 23287 24285 24290
refl 24034
law 24292
subst 24036 24029 23287 24291 24293
+ 1 24031
= 24032 24295
= 23724 1
* 1 496
= 23850 46
refl 24298
law 24300
subst 24299 496 1301 24086 24301
* 810 75
spec 24262 75 24263
* 649 75
= 23868 7578
refl 24305
law 24307
subst 24306 649 810 24268 24308
= 1 23868
spec 24275 75 24276
subst 24310 24305 24028 24311 24308
subst 24297 24305 24303 24309 24312
subst 24297 24303 24298 24304 24313
subst 24297 24298 18140 24302 24314
refl 24030
law 24316
subst 24296 24028 18140 24315 24317
subst 24033 24034 23288 24294 24318
* 101 7293
+ 23724 664
= 24320 24321
spec 24161 7248 24162
spec 24322 8043 24323
subst 24027 24030 23288 24319 24324
= 18225 664
refl 554
law 24327
subst 24326 536 8044 9247 24328
subst 24024 24025 23288 24325 24329
refl 556
law 24331
subst 24023 554 23288 24330 24332
subst 23283 23684 23294 24021 24333
subst 23283 23294 22168 23683 24334
refl 23280
law 24336
subst 23282 556 22168 24335 24337
+ 1 18227
= 18228 24339
= 18224 1
+ 18165 18175
+ 18151 24342
+ 18143 24343
+ 18166 18172
+ 18154 24345
+ 18138 24346
+ 24344 24347
+ 18312 18317
+ 18310 24349
+ 18308 24350
+ 18313 18316
+ 18165 24352
+ 18155 24353
+ 24351 24354
= 24355 1
+ 18138 22155
+ 18143 24357
+ 18308 18394
+ 18155 18572
= 24359 24360
spec 22227 18138 22228
spec 24361 22155 24362
+ 24343 24347
+ 18143 24364
+ 24350 24354
+ 18308 24366
= 24367 18572
= 24366 1
+ 18138 22154
+ 18151 24370
+ 18310 18394
+ 18155 19032
= 24372 24373
spec 22290 18138 22291
spec 24374 22154 24375
+ 24342 24347
+ 18151 24377
+ 24349 24354
+ 18310 24379
= 24380 19032
= 24379 1
+ 18154 22152
+ 18138 24383
+ 18165 24384
+ 18165 22170
+ 18155 24386
+ 18312 24387
= 24388 1
+ 18165 24383
+ 18138 24390
+ 18312 24386
+ 18155 24392
= 24393 18394
+ 18312 19191
+ 18165 20502
= 24395 24396
spec 22525 18154 22526
spec 24397 22152 24398
refl 24391
law 24400
subst 24394 24390 22154 24399 24401
+ 18312 18394
+ 18155 20502
= 24403 24404
spec 22525 18138 22526
spec 24405 24383 24406
subst 24389 24391 24370 24402 24407
+ 18175 24347
+ 18165 24409
+ 18317 24354
+ 18312 24411
= 24412 20502
= 24411 1
+ 18175 24346
+ 18138 24415
+ 18317 24353
+ 18155 24417
= 24418 18394
= 24417 1
+ 18175 24345
+ 18154 24421
+ 18317 24352
+ 18165 24423
= 24424 19191
= 24423 1
+ 18175 18172
+ 18166 24427
+ 18317 18316
+ 18313 24429
= 24430 20504
spec 23066 18172 23067
refl 24428
law 24433
subst 24431 24427 18251 24432 24434
+ 18317 20504
+ 18313 20249
= 24436 24437
spec 23080 18166 23081
spec 24438 18172 24439
subst 24426 24428 22152 24435 24440
refl 24422
law 24442
subst 24425 24421 22152 24441 24443
+ 18317 19191
+ 18165 20249
= 24445 24446
spec 23080 18154 23081
spec 24447 24345 24448
subst 24420 24422 24383 24444 24449
refl 24416
law 24451
subst 24419 24415 24383 24450 24452
+ 18317 18394
+ 18155 20249
= 24454 24455
spec 23080 18138 23081
spec 24456 24346 24457
subst 24414 24416 24384 24453 24458
refl 24410
law 24460
subst 24413 24409 24384 24459 24461
+ 24349 1
+ 18312 20249
= 24463 24464
spec 23214 18175 23215
spec 24465 24347 24466
subst 24382 24410 24385 24462 24467
subst 24382 24385 24370 24408 24468
refl 24378
law 24470
subst 24381 24377 24370 24469 24471
+ 24350 1
+ 18310 24463
= 24473 24474
spec 23244 24342 23245
spec 24475 24347 24476
subst 24369 24378 24371 24472 24477
subst 24369 24371 24357 24376 24478
refl 24365
law 24480
subst 24368 24364 24357 24479 24481
+ 24351 1
+ 18308 24473
= 24483 24484
spec 23259 24343 23260
spec 24485 24347 24486
subst 24356 24365 24358 24482 24487
subst 24356 24358 22157 24363 24488
+ 24344 552
+ 24351 18223
= 24491 24483
= 18223 1
* 97 7276
* 94 7286
= 24495 1
* 97 7247
* 97 7275
+ 24497 24498
* 94 7250
* 94 7285
+ 24500 24501
= 24502 1
+ 18138 24498
+ 18155 24501
= 24505 18394
= 24501 1
* 97 7274
+ 23694 24508
* 94 7251
* 94 7284
+ 24510 24511
= 24512 1
+ 18154 24508
+ 18165 24511
= 24515 19191
= 24511 1
+ 23727 23738
* 94 825
* 94 7283
+ 24519 24520
= 24521 1
+ 18166 23738
+ 18313 24520
= 24524 20504
= 24520 1
* 77 493
= 24527 289
= 678 827
spec 53 97 1796
spec 24529 95 24530
refl 23795
law 24532
subst 24528 494 1298 24531 24533
* 807 95
* 1329 1
* 77 678
= 24536 24537
spec 23762 97 23763
spec 24538 95 24539
* 511 98
= 24541 7606
spec 24529 78 24530
refl 23813
law 24544
subst 24542 645 807 24543 24545
= 1 24541
* 511 1
* 94 289
= 24548 24549
* 145 1
* 144 46
= 24551 24552
all 24553
spec 73 97 1796
spec 24554 78 24555
spec 24550 95 24556
subst 24547 23813 23738 24557 24545
subst 24526 23813 24535 24546 24558
subst 24526 24535 23795 24540 24559
subst 24526 23795 18172 24534 24560
refl 24523
law 24562
subst 24525 23738 18172 24561 24563
+ 1 24520
= 24521 24565
= 24519 1
* 78 786
= 24568 291
spec 24529 98 24530
refl 23851
law 24571
subst 24569 501 1307 24570 24572
* 799 98
* 798 1
* 78 678
= 24575 24576
spec 23808 97 23809
spec 24577 98 24578
* 660 103
= 24580 810
spec 24529 17 24530
refl 23869
law 24583
subst 24581 661 799 24582 24584
= 1 24580
* 660 1
* 94 291
= 24587 24588
spec 24554 17 24555
spec 24589 98 24590
subst 24586 23869 23727 24591 24584
subst 24567 23869 24574 24585 24592
subst 24567 24574 23851 24579 24593
subst 24567 23851 18166 24573 24594
refl 24518
law 24596
subst 24566 23727 18166 24595 24597
subst 24522 24523 24345 24564 24598
* 94 7388
+ 24519 678
= 24600 24601
* 144 8
+ 145 155
= 24603 24604
all 24605
spec 61 97 1796
spec 24606 7252 24607
spec 24602 7253 24608
subst 24517 24518 24345 24599 24609
refl 24514
law 24611
subst 24516 24508 24345 24610 24612
+ 1 24511
= 24512 24614
= 24510 1
* 17 502
= 24617 57
spec 24529 75 24530
refl 23985
law 24620
subst 24618 510 1330 24619 24621
* 828 75
* 806 1
* 17 678
= 24624 24625
spec 23864 97 23865
spec 24626 75 24627
* 646 95
= 24629 7578
spec 24529 5 24530
refl 23993
law 24632
subst 24630 677 828 24631 24633
= 1 24629
* 646 1
* 94 57
= 24636 24637
spec 24554 5 24555
spec 24638 75 24639
subst 24635 23993 23694 24640 24633
subst 24616 23993 24623 24634 24641
subst 24616 24623 23985 24628 24642
subst 24616 23985 18154 24622 24643
refl 24509
law 24645
subst 24615 23694 18154 24644 24646
subst 24513 24514 24346 24613 24647
* 94 7344
+ 24510 678
= 24649 24650
spec 24606 7250 24607
spec 24651 7274 24652
subst 24507 24509 24346 24648 24653
refl 24504
law 24655
subst 24506 24498 24346 24654 24656
+ 1 24501
= 24502 24658
= 24500 1
* 1 520
* 5 519
= 24662 46
spec 24529 77 24530
refl 24661
law 24665
subst 24663 520 1320 24664 24666
* 819 77
* 818 1
* 5 678
= 24669 24670
spec 72 97 23948
spec 24671 77 24672
* 695 77
* 694 75
= 24675 7248
spec 24529 1 24530
refl 24674
law 24678
subst 24676 695 819 24677 24679
= 1 24675
spec 24554 1 24555
spec 23779 77 24682
subst 24681 24674 24497 24683 24679
subst 24660 24674 24668 24680 24684
subst 24660 24668 24661 24673 24685
subst 24660 24661 18138 24667 24686
refl 24499
law 24688
subst 24659 24497 18138 24687 24689
subst 24503 24504 24347 24657 24690
* 94 7291
+ 24500 678
= 24692 24693
spec 24606 7247 24607
spec 24694 7275 24695
subst 24496 24499 24347 24691 24696
= 18223 678
refl 552
law 24699
subst 24698 532 7276 7619 24700
subst 24493 24494 24347 24697 24701
refl 24490
law 24703
subst 24492 552 24347 24702 24704
+ 1 18223
= 18224 24706
= 18222 1
* 94 7273
* 144 7282
= 24710 1
* 94 7248
* 94 7272
+ 24712 24713
* 144 7278
* 144 7281
+ 24715 24716
= 24717 1
+ 18143 24713
+ 18308 24716
= 24720 18572
= 24716 1
* 94 7249
* 94 7271
+ 24723 24724
* 144 7279
* 144 7280
+ 24726 24727
= 24728 1
+ 18151 24724
+ 18310 24727
= 24731 19032
= 24727 1
* 94 7254
+ 24510 24734
* 144 7254
* 144 1310
+ 24736 24737
= 24738 1
+ 18165 24734
+ 18312 24737
= 24741 20502
= 24737 1
* 78 493
* 77 9970
= 24745 289
= 155 1140
spec 53 94 1796
spec 24747 98 24748
refl 24744
law 24750
subst 24746 493 1297 24749 24751
* 798 98
* 1242 1
* 77 155
= 24754 24755
spec 23762 94 23763
spec 24756 98 24757
* 660 98
* 657 103
= 24760 810
spec 24747 78 24748
refl 24759
law 24763
subst 24761 660 798 24762 24764
= 1 24760
* 657 1
* 144 289
= 24767 24768
* 154 1
* 146 46
= 24770 24771
all 24772
spec 73 94 1796
spec 24773 78 24774
spec 24769 98 24775
subst 24766 24759 24734 24776 24764
subst 24743 24759 24753 24765 24777
subst 24743 24753 24744 24758 24778
subst 24743 24744 18175 24752 24779
refl 24740
law 24781
subst 24742 24734 18175 24780 24782
+ 1 24737
= 24738 24784
= 24736 1
* 78 689
= 24787 291
spec 24747 95 24748
refl 24617
law 24790
subst 24788 502 1306 24789 24791
* 806 95
* 1173 1
* 78 155
= 24794 24795
spec 23808 94 23809
spec 24796 95 24797
* 172 98
= 24799 7606
spec 24747 17 24748
refl 24629
law 24802
subst 24800 646 806 24801 24803
= 1 24799
* 172 1
* 144 291
= 24806 24807
spec 24773 17 24774
spec 24808 95 24809
subst 24805 24629 24510 24810 24803
subst 24786 24629 24793 24804 24811
subst 24786 24793 24617 24798 24812
subst 24786 24617 18165 24792 24813
refl 24735
law 24815
subst 24785 24510 18165 24814 24816
subst 24739 24740 24342 24783 24817
* 144 7346
+ 24736 155
= 24819 24820
* 146 8
+ 154 147
= 24822 24823
all 24824
spec 61 94 1796
spec 24825 7251 24826
spec 24821 7254 24827
subst 24733 24735 24342 24818 24828
refl 24730
law 24830
subst 24732 24724 24342 24829 24831
+ 1 24727
= 24728 24833
= 24726 1
* 5 511
* 17 641
= 24837 57
spec 24747 77 24748
refl 24836
law 24840
subst 24838 511 1329 24839 24841
* 818 77
* 1155 1
* 17 155
= 24844 24845
spec 23864 94 23865
spec 24846 77 24847
* 694 77
* 164 75
= 24850 7248
spec 24747 5 24748
refl 24849
law 24853
subst 24851 694 818 24852 24854
= 1 24850
* 164 1
* 144 57
= 24857 24858
spec 24773 5 24774
spec 24859 77 24860
subst 24856 24849 24723 24861 24854
subst 24835 24849 24843 24855 24862
subst 24835 24843 24836 24848 24863
subst 24835 24836 18151 24842 24864
refl 24725
law 24866
subst 24834 24723 18151 24865 24867
subst 24729 24730 24343 24832 24868
* 144 7313
+ 24726 155
= 24870 24871
spec 24825 7249 24826
spec 24872 7271 24873
subst 24722 24725 24343 24869 24874
refl 24719
law 24876
subst 24721 24713 24343 24875 24877
+ 1 24716
= 24717 24879
= 24715 1
* 1 519
* 5 673
= 24883 46
spec 24747 75 24748
refl 24882
law 24886
subst 24884 519 1319 24885 24887
* 827 75
* 1124 1
* 5 155
= 24890 24891
spec 72 94 23948
spec 24892 75 24893
* 678 75
* 145 95
= 24896 7578
spec 24747 1 24748
refl 24895
law 24899
subst 24897 678 827 24898 24900
= 1 24896
spec 24773 1 24774
spec 24553 75 24903
subst 24902 24895 24712 24904 24900
subst 24881 24895 24889 24901 24905
subst 24881 24889 24882 24894 24906
subst 24881 24882 18143 24888 24907
refl 24714
law 24909
subst 24880 24712 18143 24908 24910
subst 24718 24719 24344 24878 24911
* 144 7293
+ 24715 155
= 24913 24914
spec 24825 7248 24826
spec 24915 7272 24916
subst 24711 24714 24344 24912 24917
= 18222 155
refl 551
law 24920
subst 24919 530 7273 7950 24921
subst 24708 24709 24344 24918 24922
refl 553
law 24924
subst 24707 551 24344 24923 24925
subst 24341 24490 24348 24705 24926
subst 24341 24348 22157 24489 24927
refl 557
law 24929
subst 24340 553 22157 24928 24930
subst 22151 23280 22169 24338 24931
subst 22151 22169 18269 23279 24932
refl 22148
law 24934
subst 22150 557 18269 24933 24935
+ 1 18228
= 18229 24937
= 18221 1
+ 18156 18159
+ 18155 24940
+ 18152 24941
+ 18150 24942
+ 18149 24943
+ 18146 24944
+ 18145 24945
+ 18142 24946
+ 18141 24947
+ 18139 24948
+ 18136 24949
+ 18238 24950
+ 18280 18281
+ 18279 24952
+ 18278 24953
+ 18277 24954
+ 18276 24955
+ 18275 24956
+ 18274 24957
+ 18273 24958
+ 18272 24959
+ 18271 24960
+ 18153 24961
+ 18295 24962
= 24963 1
+ 18159 18237
+ 18156 24965
+ 18155 24966
+ 18152 24967
+ 18150 24968
+ 18149 24969
+ 18146 24970
+ 18145 24971
+ 18142 24972
+ 18141 24973
+ 18139 24974
+ 18136 24975
+ 18161 24976
+ 18281 18294
+ 18280 24978
+ 18279 24979
+ 18278 24980
+ 18277 24981
+ 18276 24982
+ 18275 24983
+ 18274 24984
+ 18273 24985
+ 18272 24986
+ 18271 24987
+ 18153 24988
+ 18282 24989
= 24990 1
+ 18161 24975
+ 18136 24992
+ 18282 24988
+ 18153 24994
= 24995 18343
= 24994 1
+ 18161 24974
+ 18139 24998
+ 18282 24987
+ 18271 25000
= 25001 18396
= 25000 1
+ 18161 24973
+ 18141 25004
+ 18282 24986
+ 18272 25006
= 25007 18445
= 25006 1
+ 18161 24972
+ 18142 25010
+ 18282 24985
+ 18273 25012
= 25013 18501
= 25012 1
+ 18161 24971
+ 18145 25016
+ 18282 24984
+ 18274 25018
= 25019 18576
= 25018 1
+ 18161 24970
+ 18146 25022
+ 18282 24983
+ 18275 25024
= 25025 18667
= 25024 1
+ 18161 24969
+ 18149 25028
+ 18282 24982
+ 18276 25030
= 25031 18776
= 25030 1
+ 18161 24968
+ 18150 25034
+ 18282 24981
+ 18277 25036
= 25037 18900
= 25036 1
+ 18161 24967
+ 18152 25040
+ 18282 24980
+ 18278 25042
= 25043 19034
= 25042 1
+ 18161 24966
+ 18155 25046
+ 18282 24979
+ 18279 25048
= 25049 19193
= 25048 1
+ 18161 24965
+ 18156 25052
+ 18282 24978
+ 18280 25054
= 25055 19369
+ 18282 19563
+ 18281 19782
= 25057 25058
spec 19790 18159 19791
spec 25059 18237 25060
refl 25053
law 25062
subst 25056 25052 18239 25061 25063
+ 18282 19369
+ 18280 19782
= 25065 25066
spec 19790 18156 19791
spec 25067 24965 25068
subst 25051 25053 18240 25064 25069
refl 25047
law 25071
subst 25050 25046 18240 25070 25072
+ 18282 19193
+ 18279 19782
= 25074 25075
spec 19790 18155 19791
spec 25076 24966 25077
subst 25045 25047 18241 25073 25078
refl 25041
law 25080
subst 25044 25040 18241 25079 25081
+ 18282 19034
+ 18278 19782
= 25083 25084
spec 19790 18152 19791
spec 25085 24967 25086
subst 25039 25041 18242 25082 25087
refl 25035
law 25089
subst 25038 25034 18242 25088 25090
+ 18282 18900
+ 18277 19782
= 25092 25093
spec 19790 18150 19791
spec 25094 24968 25095
subst 25033 25035 18243 25091 25096
refl 25029
law 25098
subst 25032 25028 18243 25097 25099
+ 18282 18776
+ 18276 19782
= 25101 25102
spec 19790 18149 19791
spec 25103 24969 25104
subst 25027 25029 18244 25100 25105
refl 25023
law 25107
subst 25026 25022 18244 25106 25108
+ 18282 18667
+ 18275 19782
= 25110 25111
spec 19790 18146 19791
spec 25112 24970 25113
subst 25021 25023 18245 25109 25114
refl 25017
law 25116
subst 25020 25016 18245 25115 25117
+ 18282 18576
+ 18274 19782
= 25119 25120
spec 19790 18145 19791
spec 25121 24971 25122
subst 25015 25017 18246 25118 25123
refl 25011
law 25125
subst 25014 25010 18246 25124 25126
+ 18282 18501
+ 18273 19782
= 25128 25129
spec 19790 18142 19791
spec 25130 24972 25131
subst 25009 25011 18247 25127 25132
refl 25005
law 25134
subst 25008 25004 18247 25133 25135
+ 18282 18445
+ 18272 19782
= 25137 25138
spec 19790 18141 19791
spec 25139 24973 25140
subst 25003 25005 18248 25136 25141
refl 24999
law 25143
subst 25002 24998 18248 25142 25144
+ 18282 18396
+ 18271 19782
= 25146 25147
spec 19790 18139 19791
spec 25148 24974 25149
subst 24997 24999 18249 25145 25150
refl 24993
law 25152
subst 24996 24992 18249 25151 25153
+ 18282 18343
+ 18153 19782
= 25155 25156
spec 19790 18136 19791
spec 25157 24975 25158
subst 24991 24993 18250 25154 25159
+ 18237 24950
+ 18161 25161
+ 18294 24962
+ 18282 25163
= 25164 19782
= 25163 1
+ 18159 18236
+ 18156 25167
+ 18155 25168
+ 18152 25169
+ 18150 25170
+ 18149 25171
+ 18146 25172
+ 18145 25173
+ 18142 25174
+ 18141 25175
+ 18139 25176
+ 18136 25177
+ 18162 25178
+ 18281 18293
+ 18280 25180
+ 18279 25181
+ 18278 25182
+ 18277 25183
+ 18276 25184
+ 18275 25185
+ 18274 25186
+ 18273 25187
+ 18272 25188
+ 18271 25189
+ 18153 25190
+ 18283 25191
= 25192 1
+ 18162 25177
+ 18136 25194
+ 18283 25190
+ 18153 25196
= 25197 18343
= 25196 1
+ 18162 25176
+ 18139 25200
+ 18283 25189
+ 18271 25202
= 25203 18396
= 25202 1
+ 18162 25175
+ 18141 25206
+ 18283 25188
+ 18272 25208
= 25209 18445
= 25208 1
+ 18162 25174
+ 18142 25212
+ 18283 25187
+ 18273 25214
= 25215 18501
= 25214 1
+ 18162 25173
+ 18145 25218
+ 18283 25186
+ 18274 25220
= 25221 18576
= 25220 1
+ 18162 25172
+ 18146 25224
+ 18283 25185
+ 18275 25226
= 25227 18667
= 25226 1
+ 18162 25171
+ 18149 25230
+ 18283 25184
+ 18276 25232
= 25233 18776
= 25232 1
+ 18162 25170
+ 18150 25236
+ 18283 25183
+ 18277 25238
= 25239 18900
= 25238 1
+ 18162 25169
+ 18152 25242
+ 18283 25182
+ 18278 25244
= 25245 19034
= 25244 1
+ 18162 25168
+ 18155 25248
+ 18283 25181
+ 18279 25250
= 25251 19193
= 25250 1
+ 18162 25167
+ 18156 25254
+ 18283 25180
+ 18280 25256
= 25257 19369
+ 18283 19563
+ 18281 20009
= 25259 25260
spec 20017 18159 20018
spec 25261 18236 25262
refl 25255
law 25264
subst 25258 25254 24965 25263 25265
+ 18283 19369
+ 18280 20009
= 25267 25268
spec 20017 18156 20018
spec 25269 25167 25270
subst 25253 25255 24966 25266 25271
refl 25249
law 25273
subst 25252 25248 24966 25272 25274
+ 18283 19193
+ 18279 20009
= 25276 25277
spec 20017 18155 20018
spec 25278 25168 25279
subst 25247 25249 24967 25275 25280
refl 25243
law 25282
subst 25246 25242 24967 25281 25283
+ 18283 19034
+ 18278 20009
= 25285 25286
spec 20017 18152 20018
spec 25287 25169 25288
subst 25241 25243 24968 25284 25289
refl 25237
law 25291
subst 25240 25236 24968 25290 25292
+ 18283 18900
+ 18277 20009
= 25294 25295
spec 20017 18150 20018
spec 25296 25170 25297
subst 25235 25237 24969 25293 25298
refl 25231
law 25300
subst 25234 25230 24969 25299 25301
+ 18283 18776
+ 18276 20009
= 25303 25304
spec 20017 18149 20018
spec 25305 25171 25306
subst 25229 25231 24970 25302 25307
refl 25225
law 25309
subst 25228 25224 24970 25308 25310
+ 18283 18667
+ 18275 20009
= 25312 25313
spec 20017 18146 20018
spec 25314 25172 25315
subst 25223 25225 24971 25311 25316
refl 25219
law 25318
subst 25222 25218 24971 25317 25319
+ 18283 18576
+ 18274 20009
= 25321 25322
spec 20017 18145 20018
spec 25323 25173 25324
subst 25217 25219 24972 25320 25325
refl 25213
law 25327
subst 25216 25212 24972 25326 25328
+ 18283 18501
+ 18273 20009
= 25330 25331
spec 20017 18142 20018
spec 25332 25174 25333
subst 25211 25213 24973 25329 25334
refl 25207
law 25336
subst 25210 25206 24973 25335 25337
+ 18283 18445
+ 18272 20009
= 25339 25340
spec 20017 18141 20018
spec 25341 25175 25342
subst 25205 25207 24974 25338 25343
refl 25201
law 25345
subst 25204 25200 24974 25344 25346
+ 18283 18396
+ 18271 20009
= 25348 25349
spec 20017 18139 20018
spec 25350 25176 25351
subst 25199 25201 24975 25347 25352
refl 25195
law 25354
subst 25198 25194 24975 25353 25355
+ 18283 18343
+ 18153 20009
= 25357 25358
spec 20017 18136 20018
spec 25359 25177 25360
subst 25193 25195 24976 25356 25361
+ 18236 24950
+ 18162 25363
+ 18293 24962
+ 18283 25365
= 25366 20009
= 25365 1
+ 18159 18235
+ 18156 25369
+ 18155 25370
+ 18152 25371
+ 18150 25372
+ 18149 25373
+ 18146 25374
+ 18145 25375
+ 18142 25376
+ 18141 25377
+ 18139 25378
+ 18136 25379
+ 18164 25380
+ 18281 18292
+ 18280 25382
+ 18279 25383
+ 18278 25384
+ 18277 25385
+ 18276 25386
+ 18275 25387
+ 18274 25388
+ 18273 25389
+ 18272 25390
+ 18271 25391
+ 18153 25392
+ 18175 25393
= 25394 1
+ 18164 25379
+ 18136 25396
+ 18175 25392
+ 18153 25398
= 25399 18343
= 25398 1
+ 18164 25378
+ 18139 25402
+ 18175 25391
+ 18271 25404
= 25405 18396
= 25404 1
+ 18164 25377
+ 18141 25408
+ 18175 25390
+ 18272 25410
= 25411 18445
= 25410 1
+ 18164 25376
+ 18142 25414
+ 18175 25389
+ 18273 25416
= 25417 18501
= 25416 1
+ 18164 25375
+ 18145 25420
+ 18175 25388
+ 18274 25422
= 25423 18576
= 25422 1
+ 18164 25374
+ 18146 25426
+ 18175 25387
+ 18275 25428
= 25429 18667
= 25428 1
+ 18164 25373
+ 18149 25432
+ 18175 25386
+ 18276 25434
= 25435 18776
= 25434 1
+ 18164 25372
+ 18150 25438
+ 18175 25385
+ 18277 25440
= 25441 18900
= 25440 1
+ 18164 25371
+ 18152 25444
+ 18175 25384
+ 18278 25446
= 25447 19034
= 25446 1
+ 18164 25370
+ 18155 25450
+ 18175 25383
+ 18279 25452
= 25453 19193
= 25452 1
+ 18164 25369
+ 18156 25456
+ 18175 25382
+ 18280 25458
= 25459 19369
+ 18175 19563
+ 18281 20245
= 25461 25462
spec 20252 18159 20253
spec 25463 18235 25464
refl 25457
law 25466
subst 25460 25456 25167 25465 25467
+ 18175 19369
+ 18280 20245
= 25469 25470
spec 20252 18156 20253
spec 25471 25369 25472
subst 25455 25457 25168 25468 25473
refl 25451
law 25475
subst 25454 25450 25168 25474 25476
+ 18175 19193
+ 18279 20245
= 25478 25479
spec 20252 18155 20253
spec 25480 25370 25481
subst 25449 25451 25169 25477 25482
refl 25445
law 25484
subst 25448 25444 25169 25483 25485
+ 18175 19034
+ 18278 20245
= 25487 25488
spec 20252 18152 20253
spec 25489 25371 25490
subst 25443 25445 25170 25486 25491
refl 25439
law 25493
subst 25442 25438 25170 25492 25494
+ 18175 18900
+ 18277 20245
= 25496 25497
spec 20252 18150 20253
spec 25498 25372 25499
subst 25437 25439 25171 25495 25500
refl 25433
law 25502
subst 25436 25432 25171 25501 25503
+ 18175 18776
+ 18276 20245
= 25505 25506
spec 20252 18149 20253
spec 25507 25373 25508
subst 25431 25433 25172 25504 25509
refl 25427
law 25511
subst 25430 25426 25172 25510 25512
+ 18175 18667
+ 18275 20245
= 25514 25515
spec 20252 18146 20253
spec 25516 25374 25517
subst 25425 25427 25173 25513 25518
refl 25421
law 25520
subst 25424 25420 25173 25519 25521
+ 18175 18576
+ 18274 20245
= 25523 25524
spec 20252 18145 20253
spec 25525 25375 25526
subst 25419 25421 25174 25522 25527
refl 25415
law 25529
subst 25418 25414 25174 25528 25530
+ 18175 18501
+ 18273 20245
= 25532 25533
spec 20252 18142 20253
spec 25534 25376 25535
subst 25413 25415 25175 25531 25536
refl 25409
law 25538
subst 25412 25408 25175 25537 25539
+ 18175 18445
+ 18272 20245
= 25541 25542
spec 20252 18141 20253
spec 25543 25377 25544
subst 25407 25409 25176 25540 25545
refl 25403
law 25547
subst 25406 25402 25176 25546 25548
+ 18175 18396
+ 18271 20245
= 25550 25551
spec 20252 18139 20253
spec 25552 25378 25553
subst 25401 25403 25177 25549 25554
refl 25397
law 25556
subst 25400 25396 25177 25555 25557
+ 18175 18343
+ 18153 20245
= 25559 25560
spec 20252 18136 20253
spec 25561 25379 25562
subst 25395 25397 25178 25558 25563
+ 18235 24950
+ 18164 25565
+ 18292 24962
+ 18175 25567
= 25568 20245
= 25567 1
+ 18159 18234
+ 18156 25571
+ 18155 25572
+ 18152 25573
+ 18150 25574
+ 18149 25575
+ 18146 25576
+ 18145 25577
+ 18142 25578
+ 18141 25579
+ 18139 25580
+ 18136 25581
+ 18167 25582
+ 18281 18291
+ 18280 25584
+ 18279 25585
+ 18278 25586
+ 18277 25587
+ 18276 25588
+ 18275 25589
+ 18274 25590
+ 18273 25591
+ 18272 25592
+ 18271 25593
+ 18153 25594
+ 18284 25595
= 25596 1
+ 18167 25581
+ 18136 25598
+ 18284 25594
+ 18153 25600
= 25601 18343
= 25600 1
+ 18167 25580
+ 18139 25604
+ 18284 25593
+ 18271 25606
= 25607 18396
= 25606 1
+ 18167 25579
+ 18141 25610
+ 18284 25592
+ 18272 25612
= 25613 18445
= 25612 1
+ 18167 25578
+ 18142 25616
+ 18284 25591
+ 18273 25618
= 25619 18501
= 25618 1
+ 18167 25577
+ 18145 25622
+ 18284 25590
+ 18274 25624
= 25625 18576
= 25624 1
+ 18167 25576
+ 18146 25628
+ 18284 25589
+ 18275 25630
= 25631 18667
= 25630 1
+ 18167 25575
+ 18149 25634
+ 18284 25588
+ 18276 25636
= 25637 18776
= 25636 1
+ 18167 25574
+ 18150 25640
+ 18284 25587
+ 18277 25642
= 25643 18900
= 25642 1
+ 18167 25573
+ 18152 25646
+ 18284 25586
+ 18278 25648
= 25649 19034
= 25648 1
+ 18167 25572
+ 18155 25652
+ 18284 25585
+ 18279 25654
= 25655 19193
= 25654 1
+ 18167 25571
+ 18156 25658
+ 18284 25584
+ 18280 25660
= 25661 19369
+ 18284 19563
+ 18281 20506
= 25663 25664
spec 20514 18159 20515
spec 25665 18234 25666
refl 25659
law 25668
subst 25662 25658 25369 25667 25669
+ 18284 19369
+ 18280 20506
= 25671 25672
spec 20514 18156 20515
spec 25673 25571 25674
subst 25657 25659 25370 25670 25675
refl 25653
law 25677
subst 25656 25652 25370 25676 25678
+ 18284 19193
+ 18279 20506
= 25680 25681
spec 20514 18155 20515
spec 25682 25572 25683
subst 25651 25653 25371 25679 25684
refl 25647
law 25686
subst 25650 25646 25371 25685 25687
+ 18284 19034
+ 18278 20506
= 25689 25690
spec 20514 18152 20515
spec 25691 25573 25692
subst 25645 25647 25372 25688 25693
refl 25641
law 25695
subst 25644 25640 25372 25694 25696
+ 18284 18900
+ 18277 20506
= 25698 25699
spec 20514 18150 20515
spec 25700 25574 25701
subst 25639 25641 25373 25697 25702
refl 25635
law 25704
subst 25638 25634 25373 25703 25705
+ 18284 18776
+ 18276 20506
= 25707 25708
spec 20514 18149 20515
spec 25709 25575 25710
subst 25633 25635 25374 25706 25711
refl 25629
law 25713
subst 25632 25628 25374 25712 25714
+ 18284 18667
+ 18275 20506
= 25716 25717
spec 20514 18146 20515
spec 25718 25576 25719
subst 25627 25629 25375 25715 25720
refl 25623
law 25722
subst 25626 25622 25375 25721 25723
+ 18284 18576
+ 18274 20506
= 25725 25726
spec 20514 18145 20515
spec 25727 25577 25728
subst 25621 25623 25376 25724 25729
refl 25617
law 25731
subst 25620 25616 25376 25730 25732
+ 18284 18501
+ 18273 20506
= 25734 25735
spec 20514 18142 20515
spec 25736 25578 25737
subst 25615 25617 25377 25733 25738
refl 25611
law 25740
subst 25614 25610 25377 25739 25741
+ 18284 18445
+ 18272 20506
= 25743 25744
spec 20514 18141 20515
spec 25745 25579 25746
subst 25609 25611 25378 25742 25747
refl 25605
law 25749
subst 25608 25604 25378 25748 25750
+ 18284 18396
+ 18271 20506
= 25752 25753
spec 20514 18139 20515
spec 25754 25580 25755
subst 25603 25605 25379 25751 25756
refl 25599
law 25758
subst 25602 25598 25379 25757 25759
+ 18284 18343
+ 18153 20506
= 25761 25762
spec 20514 18136 20515
spec 25763 25581 25764
subst 25597 25599 25380 25760 25765
+ 18234 24950
+ 18167 25767
+ 18291 24962
+ 18284 25769
= 25770 20506
= 25769 1
+ 18159 18233
+ 18156 25773
+ 18155 25774
+ 18152 25775
+ 18150 25776
+ 18149 25777
+ 18146 25778
+ 18145 25779
+ 18142 25780
+ 18141 25781
+ 18139 25782
+ 18136 25783
+ 18168 25784
+ 18281 18290
+ 18280 25786
+ 18279 25787
+ 18278 25788
+ 18277 25789
+ 18276 25790
+ 18275 25791
+ 18274 25792
+ 18273 25793
+ 18272 25794
+ 18271 25795
+ 18153 25796
+ 18285 25797
= 25798 1
+ 18168 25783
+ 18136 25800
+ 18285 25796
+ 18153 25802
= 25803 18343
= 25802 1
+ 18168 25782
+ 18139 25806
+ 18285 25795
+ 18271 25808
= 25809 18396
= 25808 1
+ 18168 25781
+ 18141 25812
+ 18285 25794
+ 18272 25814
= 25815 18445
= 25814 1
+ 18168 25780
+ 18142 25818
+ 18285 25793
+ 18273 25820
= 25821 18501
= 25820 1
+ 18168 25779
+ 18145 25824
+ 18285 25792
+ 18274 25826
= 25827 18576
= 25826 1
+ 18168 25778
+ 18146 25830
+ 18285 25791
+ 18275 25832
= 25833 18667
= 25832 1
+ 18168 25777
+ 18149 25836
+ 18285 25790
+ 18276 25838
= 25839 18776
= 25838 1
+ 18168 25776
+ 18150 25842
+ 18285 25789
+ 18277 25844
= 25845 18900
= 25844 1
+ 18168 25775
+ 18152 25848
+ 18285 25788
+ 18278 25850
= 25851 19034
= 25850 1
+ 18168 25774
+ 18155 25854
+ 18285 25787
+ 18279 25856
= 25857 19193
= 25856 1
+ 18168 25773
+ 18156 25860
+ 18285 25786
+ 18280 25862
= 25863 19369
+ 18285 19563
+ 18281 20784
= 25865 25866
spec 20792 18159 20793
spec 25867 18233 25868
refl 25861
law 25870
subst 25864 25860 25571 25869 25871
+ 18285 19369
+ 18280 20784
= 25873 25874
spec 20792 18156 20793
spec 25875 25773 25876
subst 25859 25861 25572 25872 25877
refl 25855
law 25879
subst 25858 25854 25572 25878 25880
+ 18285 19193
+ 18279 20784
= 25882 25883
spec 20792 18155 20793
spec 25884 25774 25885
subst 25853 25855 25573 25881 25886
refl 25849
law 25888
subst 25852 25848 25573 25887 25889
+ 18285 19034
+ 18278 20784
= 25891 25892
spec 20792 18152 20793
spec 25893 25775 25894
subst 25847 25849 25574 25890 25895
refl 25843
law 25897
subst 25846 25842 25574 25896 25898
+ 18285 18900
+ 18277 20784
= 25900 25901
spec 20792 18150 20793
spec 25902 25776 25903
subst 25841 25843 25575 25899 25904
refl 25837
law 25906
subst 25840 25836 25575 25905 25907
+ 18285 18776
+ 18276 20784
= 25909 25910
spec 20792 18149 20793
spec 25911 25777 25912
subst 25835 25837 25576 25908 25913
refl 25831
law 25915
subst 25834 25830 25576 25914 25916
+ 18285 18667
+ 18275 20784
= 25918 25919
spec 20792 18146 20793
spec 25920 25778 25921
subst 25829 25831 25577 25917 25922
refl 25825
law 25924
subst 25828 25824 25577 25923 25925
+ 18285 18576
+ 18274 20784
= 25927 25928
spec 20792 18145 20793
spec 25929 25779 25930
subst 25823 25825 25578 25926 25931
refl 25819
law 25933
subst 25822 25818 25578 25932 25934
+ 18285 18501
+ 18273 20784
= 25936 25937
spec 20792 18142 20793
spec 25938 25780 25939
subst 25817 25819 25579 25935 25940
refl 25813
law 25942
subst 25816 25812 25579 25941 25943
+ 18285 18445
+ 18272 20784
= 25945 25946
spec 20792 18141 20793
spec 25947 25781 25948
subst 25811 25813 25580 25944 25949
refl 25807
law 25951
subst 25810 25806 25580 25950 25952
+ 18285 18396
+ 18271 20784
= 25954 25955
spec 20792 18139 20793
spec 25956 25782 25957
subst 25805 25807 25581 25953 25958
refl 25801
law 25960
subst 25804 25800 25581 25959 25961
+ 18285 18343
+ 18153 20784
= 25963 25964
spec 20792 18136 20793
spec 25965 25783 25966
subst 25799 25801 25582 25962 25967
+ 18233 24950
+ 18168 25969
+ 18290 24962
+ 18285 25971
= 25972 20784
= 25971 1
+ 18159 18232
+ 18156 25975
+ 18155 25976
+ 18152 25977
+ 18150 25978
+ 18149 25979
+ 18146 25980
+ 18145 25981
+ 18142 25982
+ 18141 25983
+ 18139 25984
+ 18136 25985
+ 18171 25986
+ 18281 18289
+ 18280 25988
+ 18279 25989
+ 18278 25990
+ 18277 25991
+ 18276 25992
+ 18275 25993
+ 18274 25994
+ 18273 25995
+ 18272 25996
+ 18271 25997
+ 18153 25998
+ 18286 25999
= 26000 1
+ 18171 25985
+ 18136 26002
+ 18286 25998
+ 18153 26004
= 26005 18343
= 26004 1
+ 18171 25984
+ 18139 26008
+ 18286 25997
+ 18271 26010
= 26011 18396
= 26010 1
+ 18171 25983
+ 18141 26014
+ 18286 25996
+ 18272 26016
= 26017 18445
= 26016 1
+ 18171 25982
+ 18142 26020
+ 18286 25995
+ 18273 26022
= 26023 18501
= 26022 1
+ 18171 25981
+ 18145 26026
+ 18286 25994
+ 18274 26028
= 26029 18576
= 26028 1
+ 18171 25980
+ 18146 26032
+ 18286 25993
+ 18275 26034
= 26035 18667
= 26034 1
+ 18171 25979
+ 18149 26038
+ 18286 25992
+ 18276 26040
= 26041 18776
= 26040 1
+ 18171 25978
+ 18150 26044
+ 18286 25991
+ 18277 26046
= 26047 18900
= 26046 1
+ 18171 25977
+ 18152 26050
+ 18286 25990
+ 18278 26052
= 26053 19034
= 26052 1
+ 18171 25976
+ 18155 26056
+ 18286 25989
+ 18279 26058
= 26059 19193
= 26058 1
+ 18171 25975
+ 18156 26062
+ 18286 25988
+ 18280 26064
= 26065 19369
+ 18286 19563
+ 18281 21080
= 26067 26068
spec 21088 18159 21089
spec 26069 18232 26070
refl 26063
law 26072
subst 26066 26062 25773 26071 26073
+ 18286 19369
+ 18280 21080
= 26075 26076
spec 21088 18156 21089
spec 26077 25975 26078
subst 26061 26063 25774 26074 26079
refl 26057
law 26081
subst 26060 26056 25774 26080 26082
+ 18286 19193
+ 18279 21080
= 26084 26085
spec 21088 18155 21089
spec 26086 25976 26087
subst 26055 26057 25775 26083 26088
refl 26051
law 26090
subst 26054 26050 25775 26089 26091
+ 18286 19034
+ 18278 21080
= 26093 26094
spec 21088 18152 21089
spec 26095 25977 26096
subst 26049 26051 25776 26092 26097
refl 26045
law 26099
subst 26048 26044 25776 26098 26100
+ 18286 18900
+ 18277 21080
= 26102 26103
spec 21088 18150 21089
spec 26104 25978 26105
subst 26043 26045 25777 26101 26106
refl 26039
law 26108
subst 26042 26038 25777 26107 26109
+ 18286 18776
+ 18276 21080
= 26111 26112
spec 21088 18149 21089
spec 26113 25979 26114
subst 26037 26039 25778 26110 26115
refl 26033
law 26117
subst 26036 26032 25778 26116 26118
+ 18286 18667
+ 18275 21080
= 26120 26121
spec 21088 18146 21089
spec 26122 25980 26123
subst 26031 26033 25779 26119 26124
refl 26027
law 26126
subst 26030 26026 25779 26125 26127
+ 18286 18576
+ 18274 21080
= 26129 26130
spec 21088 18145 21089
spec 26131 25981 26132
subst 26025 26027 25780 26128 26133
refl 26021
law 26135
subst 26024 26020 25780 26134 26136
+ 18286 18501
+ 18273 21080
= 26138 26139
spec 21088 18142 21089
spec 26140 25982 26141
subst 26019 26021 25781 26137 26142
refl 26015
law 26144
subst 26018 26014 25781 26143 26145
+ 18286 18445
+ 18272 21080
= 26147 26148
spec 21088 18141 21089
spec 26149 25983 26150
subst 26013 26015 25782 26146 26151
refl 26009
law 26153
subst 26012 26008 25782 26152 26154
+ 18286 18396
+ 18271 21080
= 26156 26157
spec 21088 18139 21089
spec 26158 25984 26159
subst 26007 26009 25783 26155 26160
refl 26003
law 26162
subst 26006 26002 25783 26161 26163
+ 18286 18343
+ 18153 21080
= 26165 26166
spec 21088 18136 21089
spec 26167 25985 26168
subst 26001 26003 25784 26164 26169
+ 18232 24950
+ 18171 26171
+ 18289 24962
+ 18286 26173
= 26174 21080
= 26173 1
+ 18159 18174
+ 18156 26177
+ 18155 26178
+ 18152 26179
+ 18150 26180
+ 18149 26181
+ 18146 26182
+ 18145 26183
+ 18142 26184
+ 18141 26185
+ 18139 26186
+ 18136 26187
+ 18173 26188
+ 18281 18288
+ 18280 26190
+ 18279 26191
+ 18278 26192
+ 18277 26193
+ 18276 26194
+ 18275 26195
+ 18274 26196
+ 18273 26197
+ 18272 26198
+ 18271 26199
+ 18153 26200
+ 18287 26201
= 26202 1
+ 18173 26187
+ 18136 26204
+ 18287 26200
+ 18153 26206
= 26207 18343
= 26206 1
+ 18173 26186
+ 18139 26210
+ 18287 26199
+ 18271 26212
= 26213 18396
= 26212 1
+ 18173 26185
+ 18141 26216
+ 18287 26198
+ 18272 26218
= 26219 18445
= 26218 1
+ 18173 26184
+ 18142 26222
+ 18287 26197
+ 18273 26224
= 26225 18501
= 26224 1
+ 18173 26183
+ 18145 26228
+ 18287 26196
+ 18274 26230
= 26231 18576
= 26230 1
+ 18173 26182
+ 18146 26234
+ 18287 26195
+ 18275 26236
= 26237 18667
= 26236 1
+ 18173 26181
+ 18149 26240
+ 18287 26194
+ 18276 26242
= 26243 18776
= 26242 1
+ 18173 26180
+ 18150 26246
+ 18287 26193
+ 18277 26248
= 26249 18900
= 26248 1
+ 18173 26179
+ 18152 26252
+ 18287 26192
+ 18278 26254
= 26255 19034
= 26254 1
+ 18173 26178
+ 18155 26258
+ 18287 26191
+ 18279 26260
= 26261 19193
= 26260 1
+ 18173 26177
+ 18156 26264
+ 18287 26190
+ 18280 26266
= 26267 19369
+ 18287 19563
+ 18281 21401
= 26269 26270
spec 21409 18159 21410
spec 26271 18174 26272
refl 26265
law 26274
subst 26268 26264 25975 26273 26275
+ 18287 19369
+ 18280 21401
= 26277 26278
spec 21409 18156 21410
spec 26279 26177 26280
subst 26263 26265 25976 26276 26281
refl 26259
law 26283
subst 26262 26258 25976 26282 26284
+ 18287 19193
+ 18279 21401
= 26286 26287
spec 21409 18155 21410
spec 26288 26178 26289
subst 26257 26259 25977 26285 26290
refl 26253
law 26292
subst 26256 26252 25977 26291 26293
+ 18287 19034
+ 18278 21401
= 26295 26296
spec 21409 18152 21410
spec 26297 26179 26298
subst 26251 26253 25978 26294 26299
refl 26247
law 26301
subst 26250 26246 25978 26300 26302
+ 18287 18900
+ 18277 21401
= 26304 26305
spec 21409 18150 21410
spec 26306 26180 26307
subst 26245 26247 25979 26303 26308
refl 26241
law 26310
subst 26244 26240 25979 26309 26311
+ 18287 18776
+ 18276 21401
= 26313 26314
spec 21409 18149 21410
spec 26315 26181 26316
subst 26239 26241 25980 26312 26317
refl 26235
law 26319
subst 26238 26234 25980 26318 26320
+ 18287 18667
+ 18275 21401
= 26322 26323
spec 21409 18146 21410
spec 26324 26182 26325
subst 26233 26235 25981 26321 26326
refl 26229
law 26328
subst 26232 26228 25981 26327 26329
+ 18287 18576
+ 18274 21401
= 26331 26332
spec 21409 18145 21410
spec 26333 26183 26334
subst 26227 26229 25982 26330 26335
refl 26223
law 26337
subst 26226 26222 25982 26336 26338
+ 18287 18501
+ 18273 21401
= 26340 26341
spec 21409 18142 21410
spec 26342 26184 26343
subst 26221 26223 25983 26339 26344
refl 26217
law 26346
subst 26220 26216 25983 26345 26347
+ 18287 18445
+ 18272 21401
= 26349 26350
spec 21409 18141 21410
spec 26351 26185 26352
subst 26215 26217 25984 26348 26353
refl 26211
law 26355
subst 26214 26210 25984 26354 26356
+ 18287 18396
+ 18271 21401
= 26358 26359
spec 21409 18139 21410
spec 26360 26186 26361
subst 26209 26211 25985 26357 26362
refl 26205
law 26364
subst 26208 26204 25985 26363 26365
+ 18287 18343
+ 18153 21401
= 26367 26368
spec 21409 18136 21410
spec 26369 26187 26370
subst 26203 26205 25986 26366 26371
+ 18174 24950
+ 18173 26373
+ 18288 24962
+ 18287 26375
= 26376 21401
= 26375 1
+ 18174 24949
+ 18136 26379
+ 18288 24961
+ 18153 26381
= 26382 18343
= 26381 1
+ 18174 24948
+ 18139 26385
+ 18288 24960
+ 18271 26387
= 26388 18396
= 26387 1
+ 18174 24947
+ 18141 26391
+ 18288 24959
+ 18272 26393
= 26394 18445
= 26393 1
+ 18174 24946
+ 18142 26397
+ 18288 24958
+ 18273 26399
= 26400 18501
= 26399 1
+ 18174 24945
+ 18145 26403
+ 18288 24957
+ 18274 26405
= 26406 18576
= 26405 1
+ 18174 24944
+ 18146 26409
+ 18288 24956
+ 18275 26411
= 26412 18667
= 26411 1
+ 18174 24943
+ 18149 26415
+ 18288 24955
+ 18276 26417
= 26418 18776
= 26417 1
+ 18174 24942
+ 18150 26421
+ 18288 24954
+ 18277 26423
= 26424 18900
= 26423 1
+ 18174 24941
+ 18152 26427
+ 18288 24953
+ 18278 26429
= 26430 19034
= 26429 1
+ 18174 24940
+ 18155 26433
+ 18288 24952
+ 18279 26435
= 26436 19193
= 26435 1
+ 18174 18159
+ 18156 26439
+ 18288 18281
+ 18280 26441
= 26442 19369
+ 1 18288
= 21689 26444
spec 15 18174 1796
spec 26445 18159 26446
refl 26440
law 26448
subst 26443 26439 26177 26447 26449
+ 18288 19369
+ 18280 21689
= 26451 26452
spec 21697 18156 21698
spec 26453 18159 26454
subst 26438 26440 26178 26450 26455
refl 26434
law 26457
subst 26437 26433 26178 26456 26458
+ 18288 19193
+ 18279 21689
= 26460 26461
spec 21697 18155 21698
spec 26462 24940 26463
subst 26432 26434 26179 26459 26464
refl 26428
law 26466
subst 26431 26427 26179 26465 26467
+ 18288 19034
+ 18278 21689
= 26469 26470
spec 21697 18152 21698
spec 26471 24941 26472
subst 26426 26428 26180 26468 26473
refl 26422
law 26475
subst 26425 26421 26180 26474 26476
+ 18288 18900
+ 18277 21689
= 26478 26479
spec 21697 18150 21698
spec 26480 24942 26481
subst 26420 26422 26181 26477 26482
refl 26416
law 26484
subst 26419 26415 26181 26483 26485
+ 18288 18776
+ 18276 21689
= 26487 26488
spec 21697 18149 21698
spec 26489 24943 26490
subst 26414 26416 26182 26486 26491
refl 26410
law 26493
subst 26413 26409 26182 26492 26494
+ 18288 18667
+ 18275 21689
= 26496 26497
spec 21697 18146 21698
spec 26498 24944 26499
subst 26408 26410 26183 26495 26500
refl 26404
law 26502
subst 26407 26403 26183 26501 26503
+ 18288 18576
+ 18274 21689
= 26505 26506
spec 21697 18145 21698
spec 26507 24945 26508
subst 26402 26404 26184 26504 26509
refl 26398
law 26511
subst 26401 26397 26184 26510 26512
+ 18288 18501
+ 18273 21689
= 26514 26515
spec 21697 18142 21698
spec 26516 24946 26517
subst 26396 26398 26185 26513 26518
refl 26392
law 26520
subst 26395 26391 26185 26519 26521
+ 18288 18445
+ 18272 21689
= 26523 26524
spec 21697 18141 21698
spec 26525 24947 26526
subst 26390 26392 26186 26522 26527
refl 26386
law 26529
subst 26389 26385 26186 26528 26530
+ 18288 18396
+ 18271 21689
= 26532 26533
spec 21697 18139 21698
spec 26534 24948 26535
subst 26384 26386 26187 26531 26536
refl 26380
law 26538
subst 26383 26379 26187 26537 26539
+ 18288 18343
+ 18153 21689
= 26541 26542
spec 21697 18136 21698
spec 26543 24949 26544
subst 26378 26380 26188 26540 26545
refl 26374
law 26547
subst 26377 26373 26188 26546 26548
spec 21868 24950 21874
subst 26176 26374 26189 26549 26550
subst 26176 26189 25986 26372 26551
refl 26172
law 26553
subst 26175 26171 25986 26552 26554
spec 21883 24950 21889
subst 25974 26172 25987 26555 26556
subst 25974 25987 25784 26170 26557
refl 25970
law 26559
subst 25973 25969 25784 26558 26560
spec 21898 24950 21904
subst 25772 25970 25785 26561 26562
subst 25772 25785 25582 25968 26563
refl 25768
law 26565
subst 25771 25767 25582 26564 26566
spec 21913 24950 21919
subst 25570 25768 25583 26567 26568
subst 25570 25583 25380 25766 26569
refl 25566
law 26571
subst 25569 25565 25380 26570 26572
spec 21928 24950 21934
subst 25368 25566 25381 26573 26574
subst 25368 25381 25178 25564 26575
refl 25364
law 26577
subst 25367 25363 25178 26576 26578
spec 21943 24950 21949
subst 25166 25364 25179 26579 26580
subst 25166 25179 24976 25362 26581
refl 25162
law 26583
subst 25165 25161 24976 26582 26584
spec 21958 24950 21964
subst 24964 25162 24977 26585 26586
subst 24964 24977 18250 25160 26587
+ 18238 549
+ 18295 18220
= 26590 21956
= 18220 1
+ 18145 18146
+ 18142 26593
+ 18141 26594
+ 18139 26595
+ 18136 26596
+ 24944 26597
+ 18274 18275
+ 18273 26599
+ 18272 26600
+ 18271 26601
+ 18153 26602
+ 24956 26603
= 26604 1
+ 18146 24943
+ 18145 26606
+ 18142 26607
+ 18141 26608
+ 18139 26609
+ 18136 26610
+ 18149 26611
+ 18275 24955
+ 18274 26613
+ 18273 26614
+ 18272 26615
+ 18271 26616
+ 18153 26617
+ 18276 26618
= 26619 1
+ 18149 26610
+ 18136 26621
+ 18276 26617
+ 18153 26623
= 26624 18343
= 26623 1
+ 18149 26609
+ 18139 26627
+ 18276 26616
+ 18271 26629
= 26630 18396
= 26629 1
+ 18149 26608
+ 18141 26633
+ 18276 26615
+ 18272 26635
= 26636 18445
= 26635 1
+ 18149 26607
+ 18142 26639
+ 18276 26614
+ 18273 26641
= 26642 18501
= 26641 1
+ 18149 26606
+ 18145 26645
+ 18276 26613
+ 18274 26647
= 26648 18576
+ 18276 18667
+ 18275 18776
= 26650 26651
spec 18783 18146 18784
spec 26652 24943 26653
refl 26646
law 26655
subst 26649 26645 24945 26654 26656
+ 18276 18576
+ 18274 18776
= 26658 26659
spec 18783 18145 18784
spec 26660 26606 26661
subst 26644 26646 24946 26657 26662
refl 26640
law 26664
subst 26643 26639 24946 26663 26665
+ 18276 18501
+ 18273 18776
= 26667 26668
spec 18783 18142 18784
spec 26669 26607 26670
subst 26638 26640 24947 26666 26671
refl 26634
law 26673
subst 26637 26633 24947 26672 26674
+ 18276 18445
+ 18272 18776
= 26676 26677
spec 18783 18141 18784
spec 26678 26608 26679
subst 26632 26634 24948 26675 26680
refl 26628
law 26682
subst 26631 26627 24948 26681 26683
+ 18276 18396
+ 18271 18776
= 26685 26686
spec 18783 18139 18784
spec 26687 26609 26688
subst 26626 26628 24949 26684 26689
refl 26622
law 26691
subst 26625 26621 24949 26690 26692
+ 18276 18343
+ 18153 18776
= 26694 26695
spec 18783 18136 18784
spec 26696 26610 26697
subst 26620 26622 24950 26693 26698
+ 24943 26597
+ 18149 26700
+ 24955 26603
+ 18276 26702
= 26703 18776
= 26702 1
+ 18146 24942
+ 18145 26706
+ 18142 26707
+ 18141 26708
+ 18139 26709
+ 18136 26710
+ 18150 26711
+ 18275 24954
+ 18274 26713
+ 18273 26714
+ 18272 26715
+ 18271 26716
+ 18153 26717
+ 18277 26718
= 26719 1
+ 18150 26710
+ 18136 26721
+ 18277 26717
+ 18153 26723
= 26724 18343
= 26723 1
+ 18150 26709
+ 18139 26727
+ 18277 26716
+ 18271 26729
= 26730 18396
= 26729 1
+ 18150 26708
+ 18141 26733
+ 18277 26715
+ 18272 26735
= 26736 18445
= 26735 1
+ 18150 26707
+ 18142 26739
+ 18277 26714
+ 18273 26741
= 26742 18501
= 26741 1
+ 18150 26706
+ 18145 26745
+ 18277 26713
+ 18274 26747
= 26748 18576
+ 18277 18667
+ 18275 18900
= 26750 26751
spec 18908 18146 18909
spec 26752 24942 26753
refl 26746
law 26755
subst 26749 26745 26606 26754 26756
+ 18277 18576
+ 18274 18900
= 26758 26759
spec 18908 18145 18909
spec 26760 26706 26761
subst 26744 26746 26607 26757 26762
refl 26740
law 26764
subst 26743 26739 26607 26763 26765
+ 18277 18501
+ 18273 18900
= 26767 26768
spec 18908 18142 18909
spec 26769 26707 26770
subst 26738 26740 26608 26766 26771
refl 26734
law 26773
subst 26737 26733 26608 26772 26774
+ 18277 18445
+ 18272 18900
= 26776 26777
spec 18908 18141 18909
spec 26778 26708 26779
subst 26732 26734 26609 26775 26780
refl 26728
law 26782
subst 26731 26727 26609 26781 26783
+ 18277 18396
+ 18271 18900
= 26785 26786
spec 18908 18139 18909
spec 26787 26709 26788
subst 26726 26728 26610 26784 26789
refl 26722
law 26791
subst 26725 26721 26610 26790 26792
+ 18277 18343
+ 18153 18900
= 26794 26795
spec 18908 18136 18909
spec 26796 26710 26797
subst 26720 26722 26611 26793 26798
+ 24942 26597
+ 18150 26800
+ 24954 26603
+ 18277 26802
= 26803 18900
= 26802 1
+ 18146 24941
+ 18145 26806
+ 18142 26807
+ 18141 26808
+ 18139 26809
+ 18136 26810
+ 18152 26811
+ 18275 24953
+ 18274 26813
+ 18273 26814
+ 18272 26815
+ 18271 26816
+ 18153 26817
+ 18278 26818
= 26819 1
+ 18152 26810
+ 18136 26821
+ 18278 26817
+ 18153 26823
= 26824 18343
= 26823 1
+ 18152 26809
+ 18139 26827
+ 18278 26816
+ 18271 26829
= 26830 18396
= 26829 1
+ 18152 26808
+ 18141 26833
+ 18278 26815
+ 18272 26835
= 26836 18445
= 26835 1
+ 18152 26807
+ 18142 26839
+ 18278 26814
+ 18273 26841
= 26842 18501
= 26841 1
+ 18152 26806
+ 18145 26845
+ 18278 26813
+ 18274 26847
= 26848 18576
+ 18278 18667
+ 18275 19034
= 26850 26851
spec 19041 18146 19042
spec 26852 24941 26853
refl 26846
law 26855
subst 26849 26845 26706 26854 26856
+ 18278 18576
+ 18274 19034
= 26858 26859
spec 19041 18145 19042
spec 26860 26806 26861
subst 26844 26846 26707 26857 26862
refl 26840
law 26864
subst 26843 26839 26707 26863 26865
+ 18278 18501
+ 18273 19034
= 26867 26868
spec 19041 18142 19042
spec 26869 26807 26870
subst 26838 26840 26708 26866 26871
refl 26834
law 26873
subst 26837 26833 26708 26872 26874
+ 18278 18445
+ 18272 19034
= 26876 26877
spec 19041 18141 19042
spec 26878 26808 26879
subst 26832 26834 26709 26875 26880
refl 26828
law 26882
subst 26831 26827 26709 26881 26883
+ 18278 18396
+ 18271 19034
= 26885 26886
spec 19041 18139 19042
spec 26887 26809 26888
subst 26826 26828 26710 26884 26889
refl 26822
law 26891
subst 26825 26821 26710 26890 26892
+ 18278 18343
+ 18153 19034
= 26894 26895
spec 19041 18136 19042
spec 26896 26810 26897
subst 26820 26822 26711 26893 26898
+ 24941 26597
+ 18152 26900
+ 24953 26603
+ 18278 26902
= 26903 19034
= 26902 1
+ 18146 24940
+ 18145 26906
+ 18142 26907
+ 18141 26908
+ 18139 26909
+ 18136 26910
+ 18155 26911
+ 18275 24952
+ 18274 26913
+ 18273 26914
+ 18272 26915
+ 18271 26916
+ 18153 26917
+ 18279 26918
= 26919 1
+ 18155 26910
+ 18136 26921
+ 18279 26917
+ 18153 26923
= 26924 18343
= 26923 1
+ 18155 26909
+ 18139 26927
+ 18279 26916
+ 18271 26929
= 26930 18396
= 26929 1
+ 18155 26908
+ 18141 26933
+ 18279 26915
+ 18272 26935
= 26936 18445
= 26935 1
+ 18155 26907
+ 18142 26939
+ 18279 26914
+ 18273 26941
= 26942 18501
= 26941 1
+ 18155 26906
+ 18145 26945
+ 18279 26913
+ 18274 26947
= 26948 18576
+ 18279 18667
+ 18275 19193
= 26950 26951
spec 19201 18146 19202
spec 26952 24940 26953
refl 26946
law 26955
subst 26949 26945 26806 26954 26956
+ 18279 18576
+ 18274 19193
= 26958 26959
spec 19201 18145 19202
spec 26960 26906 26961
subst 26944 26946 26807 26957 26962
refl 26940
law 26964
subst 26943 26939 26807 26963 26965
+ 18279 18501
+ 18273 19193
= 26967 26968
spec 19201 18142 19202
spec 26969 26907 26970
subst 26938 26940 26808 26966 26971
refl 26934
law 26973
subst 26937 26933 26808 26972 26974
+ 18279 18445
+ 18272 19193
= 26976 26977
spec 19201 18141 19202
spec 26978 26908 26979
subst 26932 26934 26809 26975 26980
refl 26928
law 26982
subst 26931 26927 26809 26981 26983
+ 18279 18396
+ 18271 19193
= 26985 26986
spec 19201 18139 19202
spec 26987 26909 26988
subst 26926 26928 26810 26984 26989
refl 26922
law 26991
subst 26925 26921 26810 26990 26992
+ 18279 18343
+ 18153 19193
= 26994 26995
spec 19201 18136 19202
spec 26996 26910 26997
subst 26920 26922 26811 26993 26998
+ 24940 26597
+ 18155 27000
+ 24952 26603
+ 18279 27002
= 27003 19193
= 27002 1
+ 18146 18159
+ 18145 27006
+ 18142 27007
+ 18141 27008
+ 18139 27009
+ 18136 27010
+ 18156 27011
+ 18275 18281
+ 18274 27013
+ 18273 27014
+ 18272 27015
+ 18271 27016
+ 18153 27017
+ 18280 27018
= 27019 1
+ 18156 27010
+ 18136 27021
+ 18280 27017
+ 18153 27023
= 27024 18343
= 27023 1
+ 18156 27009
+ 18139 27027
+ 18280 27016
+ 18271 27029
= 27030 18396
= 27029 1
+ 18156 27008
+ 18141 27033
+ 18280 27015
+ 18272 27035
= 27036 18445
= 27035 1
+ 18156 27007
+ 18142 27039
+ 18280 27014
+ 18273 27041
= 27042 18501
= 27041 1
+ 18156 27006
+ 18145 27045
+ 18280 27013
+ 18274 27047
= 27048 18576
+ 18280 18667
+ 18275 19369
= 27050 27051
spec 19377 18146 19378
spec 27052 18159 27053
refl 27046
law 27055
subst 27049 27045 26906 27054 27056
+ 18280 18576
+ 18274 19369
= 27058 27059
spec 19377 18145 19378
spec 27060 27006 27061
subst 27044 27046 26907 27057 27062
refl 27040
law 27064
subst 27043 27039 26907 27063 27065
+ 18280 18501
+ 18273 19369
= 27067 27068
spec 19377 18142 19378
spec 27069 27007 27070
subst 27038 27040 26908 27066 27071
refl 27034
law 27073
subst 27037 27033 26908 27072 27074
+ 18280 18445
+ 18272 19369
= 27076 27077
spec 19377 18141 19378
spec 27078 27008 27079
subst 27032 27034 26909 27075 27080
refl 27028
law 27082
subst 27031 27027 26909 27081 27083
+ 18280 18396
+ 18271 19369
= 27085 27086
spec 19377 18139 19378
spec 27087 27009 27088
subst 27026 27028 26910 27084 27089
refl 27022
law 27091
subst 27025 27021 26910 27090 27092
+ 18280 18343
+ 18153 19369
= 27094 27095
spec 19377 18136 19378
spec 27096 27010 27097
subst 27020 27022 26911 27093 27098
+ 18159 26597
+ 18156 27100
+ 18281 26603
+ 18280 27102
= 27103 19369
= 27102 1
+ 18159 26596
+ 18136 27106
+ 18281 26602
+ 18153 27108
= 27109 18343
= 27108 1
+ 18159 26595
+ 18139 27112
+ 18281 26601
+ 18271 27114
= 27115 18396
= 27114 1
+ 18159 26594
+ 18141 27118
+ 18281 26600
+ 18272 27120
= 27121 18445
= 27120 1
+ 18159 26593
+ 18142 27124
+ 18281 26599
+ 18273 27126
= 27127 18501
= 27126 1
+ 18159 18146
+ 18145 27130
+ 18281 18275
+ 18274 27132
= 27133 18576
+ 1 18281
= 19563 27135
spec 15 18159 1796
spec 27136 18146 27137
refl 27131
law 27139
subst 27134 27130 27006 27138 27140
+ 18281 18576
+ 18274 19563
= 27142 27143
spec 19571 18145 19572
spec 27144 18146 27145
subst 27129 27131 27007 27141 27146
refl 27125
law 27148
subst 27128 27124 27007 27147 27149
+ 18281 18501
+ 18273 19563
= 27151 27152
spec 19571 18142 19572
spec 27153 26593 27154
subst 27123 27125 27008 27150 27155
refl 27119
law 27157
subst 27122 27118 27008 27156 27158
+ 18281 18445
+ 18272 19563
= 27160 27161
spec 19571 18141 19572
spec 27162 26594 27163
subst 27117 27119 27009 27159 27164
refl 27113
law 27166
subst 27116 27112 27009 27165 27167
+ 18281 18396
+ 18271 19563
= 27169 27170
spec 19571 18139 19572
spec 27171 26595 27172
subst 27111 27113 27010 27168 27173
refl 27107
law 27175
subst 27110 27106 27010 27174 27176
+ 18281 18343
+ 18153 19563
= 27178 27179
spec 19571 18136 19572
spec 27180 26596 27181
subst 27105 27107 27011 27177 27182
refl 27101
law 27184
subst 27104 27100 27011 27183 27185
+ 24952 1
+ 18280 19563
= 27187 27188
spec 21992 18159 21993
spec 27189 26597 27190
subst 27005 27101 27012 27186 27191
subst 27005 27012 26911 27099 27192
refl 27001
law 27194
subst 27004 27000 26911 27193 27195
+ 24953 1
+ 18279 27187
= 27197 27198
spec 22007 24940 22008
spec 27199 26597 27200
subst 26905 27001 26912 27196 27201
subst 26905 26912 26811 26999 27202
refl 26901
law 27204
subst 26904 26900 26811 27203 27205
+ 24954 1
+ 18278 27197
= 27207 27208
spec 22022 24941 22023
spec 27209 26597 27210
subst 26805 26901 26812 27206 27211
subst 26805 26812 26711 26899 27212
refl 26801
law 27214
subst 26804 26800 26711 27213 27215
+ 24955 1
+ 18277 27207
= 27217 27218
spec 22037 24942 22038
spec 27219 26597 27220
subst 26705 26801 26712 27216 27221
subst 26705 26712 26611 26799 27222
refl 26701
law 27224
subst 26704 26700 26611 27223 27225
+ 24956 1
+ 18276 27217
= 27227 27228
spec 22052 24943 22053
spec 27229 26597 27230
subst 26605 26701 26612 27226 27231
subst 26605 26612 24950 26699 27232
+ 24944 548
+ 24956 18219
= 27235 27227
= 18219 1
+ 1330 1328
+ 1309 27238
+ 1329 27239
+ 1310 27240
* 27241 1
+ 1306 14118
+ 1298 27243
+ 1233 27244
+ 1309 27245
* 27246 5
= 27247 1
* 1310 1
* 27240 1
+ 27249 27250
* 1309 5
* 27245 5
+ 27252 27253
= 27254 1
+ 18136 27250
+ 18153 27253
= 27257 18343
= 27253 1
* 27239 1
+ 24536 27260
* 1233 5
* 27244 5
+ 27262 27263
= 27264 1
+ 18139 27260
+ 18271 27263
= 27267 18396
= 27263 1
* 1309 1
* 27238 1
+ 27270 27271
* 1298 5
* 27243 5
+ 27273 27274
= 27275 1
+ 18141 27271
+ 18272 27274
= 27278 18445
= 27274 1
* 1330 1
* 1328 1
+ 27281 27282
* 1306 5
* 14118 5
+ 27284 27285
= 27286 1
+ 18142 27282
+ 18273 27285
= 27289 18501
= 27285 1
* 1326 1
* 1327 1
+ 27292 27293
* 1307 5
* 762 5
+ 27295 27296
= 27297 1
+ 18145 27293
+ 18274 27296
= 27300 18576
= 27296 1
* 98 810
* 103 809
= 27304 1
* 7606 103
* 802 1
* 5 649
= 27307 27308
spec 72 98 23948
spec 27309 103 27310
* 310 103
* 663 101
= 27313 801
refl 27312
law 27315
subst 27314 310 7606 8646 27316
= 1 27313
* 663 1
* 103 46
= 27319 27320
all 24275
spec 73 98 1796
spec 27322 1 27323
spec 27321 103 27324
subst 27318 27312 27303 27325 27316
subst 27305 27312 27306 27317 27326
subst 27305 27306 18146 27311 27327
* 98 649
* 103 648
= 27330 649
refl 27329
law 27332
subst 27331 649 810 24268 27333
* 762 1
* 103 664
= 27335 27336
spec 27322 103 27323
spec 27337 1 27338
subst 27302 27329 27303 27334 27339
subst 27302 27303 18146 27328 27340
refl 27299
law 27342
subst 27301 27293 18146 27341 27343
+ 1 27296
= 27297 27345
= 27295 1
* 95 801
* 98 828
= 27349 1
* 7578 101
* 8014 1
* 5 310
= 27352 27353
spec 72 95 23948
spec 27354 101 27355
* 319 101
* 318 97
= 27358 819
refl 27357
law 27360
subst 27359 319 7578 8842 27361
= 1 27358
* 318 1
* 98 46
= 27364 27365
all 27321
spec 73 95 1796
spec 27367 1 27368
spec 27366 101 27369
subst 27363 27357 27348 27370 27361
subst 27350 27357 27351 27362 27371
subst 27350 27351 18145 27356 27372
* 95 664
* 98 677
= 27375 310
refl 27374
law 27377
subst 27376 664 801 23954 27378
* 1307 1
* 98 695
= 27380 27381
spec 27367 101 27368
spec 27382 1 27383
subst 27347 27374 27348 27379 27384
subst 27347 27348 18145 27373 27385
refl 27294
law 27387
subst 27346 27292 18145 27386 27388
subst 27298 27299 26593 27344 27389
* 14118 1
+ 27380 27335
= 27391 27392
+ 788 5
* 27394 1
* 788 1
+ 27396 46
= 27395 27397
all 27398
spec 67 1326 1796
spec 27399 1327 27400
spec 27393 1 27401
subst 27291 27294 26593 27390 27402
refl 27288
law 27404
subst 27290 27282 26593 27403 27405
+ 1 27285
= 27286 27407
= 27284 1
* 75 819
* 95 818
= 27411 1
* 7248 97
* 7278 1
* 5 319
= 27414 27415
spec 72 75 23948
spec 27416 97 27417
* 279 97
* 309 94
= 27420 827
refl 27419
law 27422
subst 27421 279 7248 7697 27423
= 1 27420
* 309 1
* 95 46
= 27426 27427
all 27366
spec 73 75 1796
spec 27429 1 27430
spec 27428 97 27431
subst 27425 27419 27410 27432 27423
subst 27412 27419 27413 27424 27433
subst 27412 27413 18142 27418 27434
* 75 695
* 95 694
= 27437 319
refl 27436
law 27439
subst 27438 695 819 24677 27440
* 1306 1
* 95 678
= 27442 27443
spec 27429 97 27430
spec 27444 1 27445
subst 27409 27436 27410 27441 27446
subst 27409 27410 18142 27435 27447
refl 27283
law 27449
subst 27408 27281 18142 27448 27450
subst 27287 27288 26594 27406 27451
* 27243 1
+ 27442 27391
= 27453 27454
+ 1260 5
* 27456 1
* 1260 1
+ 27458 46
= 27457 27459
all 27460
spec 67 1330 1796
spec 27461 1328 27462
spec 27455 1 27463
subst 27280 27283 26594 27452 27464
refl 27277
law 27466
subst 27279 27271 26594 27465 27467
+ 1 27274
= 27275 27469
= 27273 1
* 75 801
* 95 828
= 27473 1
* 7248 101
spec 27416 101 27417
* 279 101
* 309 97
= 27478 819
refl 27477
law 27480
subst 27479 279 7248 7697 27481
= 1 27478
spec 27428 101 27431
subst 27483 27477 27472 27484 27481
subst 27474 27477 27475 27482 27485
subst 27474 27475 18141 27476 27486
* 75 664
* 95 677
= 27489 319
refl 27488
law 27491
subst 27490 664 801 23954 27492
* 1298 1
* 95 695
= 27494 27495
spec 27429 101 27430
spec 27496 1 27497
subst 27471 27488 27472 27493 27498
subst 27471 27472 18141 27487 27499
refl 27272
law 27501
subst 27470 27270 18141 27500 27502
subst 27276 27277 26595 27468 27503
* 27244 1
+ 27494 27453
= 27505 27506
+ 1297 5
* 27508 1
* 1297 1
+ 27510 46
= 27509 27511
all 27512
spec 67 1309 1796
spec 27513 27238 27514
spec 27507 1 27515
subst 27269 27272 26595 27504 27516
refl 27266
law 27518
subst 27268 27260 26595 27517 27519
+ 1 27263
= 27264 27521
= 27262 1
* 77 827
* 75 1124
= 27525 1
* 7247 94
* 7250 1
* 5 279
= 27528 27529
spec 72 77 23948
spec 27530 94 27531
* 289 94
* 288 144
= 27534 1140
refl 27533
law 27536
subst 27535 289 7247 7572 27537
= 1 27534
all 27428
spec 73 77 1796
spec 27540 1 27541
spec 23761 94 27542
subst 27539 27533 27524 27543 27537
subst 27526 27533 27527 27538 27544
subst 27526 27527 18139 27532 27545
* 75 145
= 27547 279
refl 24537
law 27549
subst 27548 678 827 24898 27550
* 1233 1
* 75 155
= 27552 27553
spec 27540 94 27541
spec 27554 1 27555
subst 27523 24537 27524 27551 27556
subst 27523 27524 18139 27546 27557
refl 27261
law 27559
subst 27522 24536 18139 27558 27560
subst 27265 27266 26596 27520 27561
* 27245 1
+ 27552 27505
= 27563 27564
+ 1259 5
* 27566 1
* 1259 1
+ 27568 46
= 27567 27569
all 27570
spec 67 1329 1796
spec 27571 27239 27572
spec 27565 1 27573
subst 27259 27261 26596 27562 27574
refl 27256
law 27576
subst 27258 27250 26596 27575 27577
+ 1 27253
= 27254 27579
= 27252 1
* 77 810
* 75 809
= 27583 1
* 7247 103
spec 27530 103 27531
* 289 103
* 288 101
= 27588 801
refl 27587
law 27590
subst 27589 289 7247 7572 27591
= 1 27588
spec 23761 103 27542
subst 27593 27587 27582 27594 27591
subst 27584 27587 27585 27592 27595
subst 27584 27585 18136 27586 27596
* 77 649
* 75 648
= 27599 279
refl 27598
law 27601
subst 27600 649 810 24268 27602
= 27270 27488
spec 27540 103 27541
spec 27604 1 27605
subst 27581 27598 27582 27603 27606
subst 27581 27582 18136 27597 27607
refl 27251
law 27609
subst 27580 27249 18136 27608 27610
subst 27255 27256 26597 27578 27611
* 27246 1
+ 27270 27563
= 27613 27614
+ 1298 5
* 27616 1
+ 27494 46
= 27617 27618
all 27619
spec 67 1310 1796
spec 27620 27240 27621
spec 27615 1 27622
subst 27248 27251 26597 27612 27623
= 18219 51
= 10094 1
+ 1329 27238
+ 1310 1309
+ 27627 27628
+ 1233 27243
+ 1309 1298
+ 27630 27631
= 27632 1
+ 1310 27239
+ 1329 27634
+ 1233 7401
+ 1309 4000
= 27636 27637
+ 1259 8
+ 1259 1
+ 5 27640
= 27639 27641
all 27642
spec 34 1329 1796
spec 27643 1310 27644
spec 27638 27239 27645
+ 27238 27628
+ 1329 27647
+ 27243 27631
+ 1233 27649
= 27650 4000
= 27649 1
+ 1309 1328
+ 1310 27653
+ 1330 27654
+ 1298 14118
+ 1309 27656
+ 1306 27657
= 27658 1
+ 1330 27653
+ 1310 27660
+ 1306 27656
+ 1309 27662
= 27663 7401
+ 1298 1
+ 1306 27665
+ 1306 1
+ 1298 27667
= 27666 27668
+ 1260 8
+ 1260 1
+ 5 27671
= 27670 27672
all 27673
spec 34 1330 1796
spec 27674 1309 27675
spec 27669 1328 27676
refl 27661
law 27678
subst 27664 27660 27239 27677 27679
+ 1306 7401
+ 1309 27667
= 27681 27682
spec 27674 1310 27675
spec 27683 27653 27684
subst 27659 27661 27634 27680 27685
+ 1328 27628
+ 1330 27687
+ 14118 27631
+ 1306 27689
= 27690 27667
= 27689 1
+ 1309 1327
+ 1310 27693
+ 1326 27694
+ 1298 762
+ 1309 27696
+ 1307 27697
= 27698 1
+ 1326 27693
+ 1310 27700
+ 1307 27696
+ 1309 27702
= 27703 7401
+ 1307 27665
+ 1307 1
+ 1298 27706
= 27705 27707
+ 788 8
+ 788 1
+ 5 27710
= 27709 27711
all 27712
spec 34 1326 1796
spec 27713 1309 27714
spec 27708 1327 27715
refl 27701
law 27717
subst 27704 27700 27653 27716 27718
+ 1307 7401
+ 1309 27706
= 27720 27721
spec 27713 1310 27714
spec 27722 27693 27723
subst 27699 27701 27654 27719 27724
+ 1327 27628
+ 1326 27726
+ 762 27631
+ 1307 27728
= 27729 27706
= 27728 1
+ 1327 1309
+ 1310 27732
+ 762 1298
+ 1309 27734
= 27735 7401
+ 762 1
+ 1 762
= 27737 27738
spec 15 1327 1796
spec 27739 1309 27740
refl 27733
law 27742
subst 27736 27732 27693 27741 27743
+ 762 7401
+ 1309 27737
= 27745 27746
+ 789 8
+ 789 1
+ 5 27749
= 27748 27750
all 27751
spec 34 1327 1796
spec 27752 1310 27753
spec 27747 1309 27754
subst 27731 27733 27694 27744 27755
refl 27727
law 27757
subst 27730 27726 27694 27756 27758
+ 14118 1
+ 1307 27737
= 27760 27761
+ 27394 1
= 27763 27709
all 27764
spec 23 1326 1796
spec 27765 1327 27766
spec 27762 27628 27767
subst 27692 27727 27695 27759 27768
subst 27692 27695 27654 27725 27769
refl 27688
law 27771
subst 27691 27687 27654 27770 27772
+ 27243 1
+ 1306 27760
= 27774 27775
+ 27456 1
= 27777 27670
all 27778
spec 23 1330 1796
spec 27779 1328 27780
spec 27776 27628 27781
subst 27652 27688 27655 27773 27782
subst 27652 27655 27634 27686 27783
refl 27648
law 27785
subst 27651 27647 27634 27784 27786
+ 27630 1
+ 1233 27774
= 27788 27789
+ 27566 1
= 27791 27639
all 27792
spec 23 1329 1796
spec 27793 27238 27794
spec 27790 27628 27795
subst 27633 27648 27635 27787 27796
subst 27633 27635 27241 27646 27797
+ 27627 506
+ 27630 10082
= 27800 27788
= 10082 1
+ 1 1298
= 27665 27803
spec 15 1309 1796
spec 27804 1310 27805
+ 1309 505
+ 1298 504
= 27808 27665
refl 27807
law 27810
subst 27809 505 1310 24124 27811
+ 1 504
= 10082 27813
refl 506
law 27815
subst 27814 504 1309 23797 27816
subst 27802 27807 1311 27812 27817
subst 27802 1311 27628 27806 27818
refl 27799
law 27820
subst 27801 506 27628 27819 27821
+ 1 10082
= 10094 27823
= 10093 1
+ 1331 1328
+ 2765 1
+ 1233 27667
= 27827 27828
spec 27793 1330 27794
spec 27829 1328 27830
+ 1331 515
+ 2765 10092
= 27833 27827
= 10092 1
+ 1327 1326
spec 27739 1326 27740
+ 1327 514
+ 762 501
= 27839 27737
refl 27838
law 27841
subst 27840 514 1326 23853 27842
+ 1 501
= 10092 27844
refl 515
law 27846
subst 27845 513 1327 24175 27847
subst 27835 27838 27836 27843 27848
subst 27835 27836 1328 27837 27849
refl 27832
law 27851
subst 27834 515 1328 27850 27852
+ 1 10092
= 10093 27854
= 10091 1
+ 1 1306
= 27667 27857
spec 15 1330 1796
spec 27858 1329 27859
+ 1330 511
+ 1306 641
= 27862 27667
refl 27861
law 27864
subst 27863 511 1329 24839 27865
+ 1 641
= 10091 27867
refl 512
law 27869
subst 27868 510 1330 24619 27870
subst 27856 27861 2557 27866 27871
subst 27856 2557 1331 27860 27872
refl 516
law 27874
subst 27855 512 1331 27873 27875
subst 27825 27832 27826 27853 27876
subst 27825 27826 27627 27831 27877
refl 517
law 27879
subst 27824 516 27627 27878 27880
subst 27626 27799 27629 27822 27881
subst 27626 27629 27241 27798 27882
refl 548
law 27884
subst 27625 517 27241 27883 27885
subst 27237 27242 26597 27624 27886
refl 27234
law 27888
subst 27236 548 26597 27887 27889
+ 1 18219
= 18220 27891
= 18218 1
+ 1317 1316
+ 1319 27894
+ 1301 27895
+ 1320 27896
+ 1300 27897
* 27898 5
+ 1316 780
+ 1250 27900
+ 1326 27901
+ 1319 27902
+ 1330 27903
* 27904 17
= 27905 1
* 1300 5
* 27897 5
+ 27907 27908
* 1330 17
* 27903 17
+ 27910 27911
= 27912 1
+ 18149 27908
+ 18276 27911
= 27915 18776
= 27911 1
* 1320 5
* 27896 5
+ 27918 27919
* 1319 17
* 27902 17
+ 27921 27922
= 27923 1
+ 18150 27919
+ 18277 27922
= 27926 18900
= 27922 1
* 1301 5
* 27895 5
+ 27929 27930
* 1326 17
* 27901 17
+ 27932 27933
= 27934 1
+ 18152 27930
+ 18278 27933
= 27937 19034
= 27933 1
* 1319 5
* 27894 5
+ 27940 27941
* 1250 17
* 27900 17
+ 27943 27944
= 27945 1
+ 18155 27941
+ 18279 27944
= 27948 19193
= 27944 1
* 1317 5
* 1316 5
+ 27951 27952
* 1316 17
* 780 17
+ 27954 27955
= 27956 1
+ 18156 27952
+ 18280 27955
= 27959 19369
= 27955 1
* 98 809
* 103 799
= 27963 1
* 8014 101
* 816 1
* 17 649
= 27966 27967
spec 23864 98 23865
spec 27968 101 27969
* 318 101
* 698 97
= 27972 819
refl 27971
law 27974
subst 27973 318 8014 8836 27975
= 1 27972
* 698 1
* 103 57
= 27978 27979
spec 27322 5 27323
spec 27980 101 27981
subst 27977 27971 27962 27982 27975
subst 27964 27971 27965 27976 27983
subst 27964 27965 18159 27970 27984
* 98 648
* 103 661
= 27987 649
refl 27986
law 27989
subst 27988 648 809 23871 27990
* 780 1
* 103 695
= 27992 27993
spec 27322 101 27323
spec 27994 5 27995
subst 27961 27986 27962 27991 27996
subst 27961 27962 18159 27985 27997
refl 27958
law 27999
subst 27960 27952 18159 27998 28000
+ 1 27955
= 27956 28002
= 27954 1
* 95 802
* 98 824
= 28006 1
* 7278 103
* 7252 1
* 17 310
= 28009 28010
spec 23864 95 23865
spec 28011 103 28012
* 309 103
* 423 101
= 28015 801
refl 28014
law 28017
subst 28016 309 7278 8652 28018
= 1 28015
* 423 1
* 98 57
= 28021 28022
spec 27367 5 27368
spec 28023 103 28024
subst 28020 28014 28005 28025 28018
subst 28007 28014 28008 28019 28026
subst 28007 28008 18156 28013 28027
* 95 663
* 98 681
= 28030 310
refl 28029
law 28032
subst 28031 663 802 24188 28033
* 1316 1
* 98 664
= 28035 28036
spec 27367 103 27368
spec 28037 5 28038
subst 28004 28029 28005 28034 28039
subst 28004 28005 18156 28028 28040
refl 27953
law 28042
subst 28003 27951 18156 28041 28043
subst 27957 27958 24940 28001 28044
* 27900 1
+ 28035 27992
= 28046 28047
+ 780 5
* 28049 1
+ 27992 46
= 28050 28051
all 28052
spec 67 1317 1796
spec 28053 1316 28054
spec 28048 5 28055
subst 27950 27953 24940 28045 28056
refl 27947
law 28058
subst 27949 27941 24940 28057 28059
+ 1 27944
= 27945 28061
= 27943 1
* 75 818
* 95 1155
= 28065 1
* 7250 94
* 7251 1
* 17 319
= 28068 28069
spec 23864 75 23865
spec 28070 94 28071
* 288 94
* 435 144
= 28074 1140
refl 28073
law 28076
subst 28075 288 7250 7581 28077
= 1 28074
* 435 1
* 95 57
= 28080 28081
spec 27429 5 27430
spec 28082 94 28083
subst 28079 28073 28064 28084 28077
subst 28066 28073 28067 28078 28085
subst 28066 28067 18155 28072 28086
* 75 694
* 95 164
= 28089 319
refl 28088
law 28091
subst 28090 694 818 24852 28092
* 1250 1
* 95 155
= 28094 28095
spec 27429 94 27430
spec 28096 5 28097
subst 28063 28088 28064 28093 28098
subst 28063 28064 18155 28087 28099
refl 27942
law 28101
subst 28062 27940 18155 28100 28102
subst 27946 27947 24941 28060 28103
* 27901 1
+ 28094 28046
= 28105 28106
+ 1249 5
* 28108 1
* 1249 1
+ 28110 46
= 28109 28111
all 28112
spec 67 1319 1796
spec 28113 27894 28114
spec 28107 5 28115
subst 27939 27942 24941 28104 28116
refl 27936
law 28118
subst 27938 27930 24941 28117 28119
+ 1 27933
= 27934 28121
= 27932 1
* 75 802
* 95 824
= 28125 1
* 7250 103
spec 28070 103 28071
* 288 103
* 435 101
= 28130 801
refl 28129
law 28132
subst 28131 288 7250 7581 28133
= 1 28130
spec 28082 103 28083
subst 28135 28129 28124 28136 28133
subst 28126 28129 28127 28134 28137
subst 28126 28127 18152 28128 28138
* 75 663
* 95 681
= 28141 319
refl 28140
law 28143
subst 28142 663 802 24188 28144
= 27292 27374
spec 27429 103 27430
spec 28146 5 28147
subst 28123 28140 28124 28145 28148
subst 28123 28124 18152 28139 28149
refl 27931
law 28151
subst 28122 27929 18152 28150 28152
subst 27935 27936 24942 28120 28153
* 27902 1
+ 27292 28105
= 28155 28156
+ 1307 5
* 28158 1
+ 27380 46
= 28159 28160
all 28161
spec 67 1301 1796
spec 28162 27895 28163
spec 28157 5 28164
subst 27928 27931 24942 28154 28165
refl 27925
law 28167
subst 27927 27919 24942 28166 28168
+ 1 27922
= 27923 28170
= 27921 1
* 77 828
* 75 806
= 28174 1
* 7249 97
* 7279 1
* 17 279
= 28177 28178
spec 23864 77 23865
spec 28179 97 28180
* 278 97
* 454 94
= 28183 827
refl 28182
law 28185
subst 28184 278 7249 7691 28186
= 1 28183
* 454 1
* 75 57
= 28189 28190
spec 27540 5 27541
spec 28191 97 28192
subst 28188 28182 28173 28193 28186
subst 28175 28182 28176 28187 28194
subst 28175 28176 18150 28181 28195
* 77 677
* 75 646
= 28198 279
refl 28197
law 28200
subst 28199 677 828 24631 28201
* 1319 1
* 75 678
= 28203 28204
spec 27540 97 27541
spec 28205 5 28206
subst 28172 28197 28173 28202 28207
subst 28172 28173 18150 28196 28208
refl 27920
law 28210
subst 28171 27918 18150 28209 28211
subst 27924 27925 24943 28169 28212
* 27903 1
+ 28203 28155
= 28214 28215
+ 1250 5
* 28217 1
+ 28094 46
= 28218 28219
all 28220
spec 67 1320 1796
spec 28221 27896 28222
spec 28216 5 28223
subst 27917 27920 24943 28213 28224
refl 27914
law 28226
subst 27916 27908 24943 28225 28227
+ 1 27911
= 27912 28229
= 27910 1
* 77 809
* 75 799
= 28233 1
* 7249 101
spec 28179 101 28180
* 278 101
* 454 97
= 28238 819
refl 28237
law 28240
subst 28239 278 7249 7691 28241
= 1 28238
spec 28191 101 28192
subst 28243 28237 28232 28244 28241
subst 28234 28237 28235 28242 28245
subst 28234 28235 18149 28236 28246
* 77 648
* 75 661
= 28249 279
refl 28248
law 28251
subst 28250 648 809 23871 28252
= 27281 27436
spec 27540 101 27541
spec 28254 5 28255
subst 28231 28248 28232 28253 28256
subst 28231 28232 18149 28247 28257
refl 27909
law 28259
subst 28230 27907 18149 28258 28260
subst 27913 27914 24944 28228 28261
* 27904 1
+ 27281 28214
= 28263 28264
+ 1306 5
* 28266 1
+ 27442 46
= 28267 28268
all 28269
spec 67 1300 1796
spec 28270 27897 28271
spec 28265 5 28272
subst 27906 27909 24944 28262 28273
= 18218 17639
= 10089 1
+ 1320 27895
+ 28277 1302
+ 1319 27901
+ 28279 13906
= 28280 1
+ 1300 27896
+ 1320 28282
+ 1319 4728
+ 1330 4954
= 28284 28285
+ 1250 8
+ 1250 1
+ 5 28288
= 28287 28289
all 28290
spec 34 1320 1796
spec 28291 1300 28292
spec 28286 27896 28293
+ 27895 1302
+ 1320 28295
+ 27901 13906
+ 1319 28297
= 28298 4954
= 28297 1
+ 1301 27894
+ 1300 28301
+ 1319 28302
+ 1326 27900
+ 1330 28304
+ 1250 28305
= 28306 1
+ 1319 28301
+ 1300 28308
+ 1250 28304
+ 1330 28310
= 28311 4728
+ 1326 1
+ 1250 28313
+ 1326 28288
= 28314 28315
+ 1249 8
+ 1249 1
+ 5 28318
= 28317 28319
all 28320
spec 34 1319 1796
spec 28321 1301 28322
spec 28316 27894 28323
refl 28309
law 28325
subst 28312 28308 27896 28324 28326
+ 1250 4728
+ 1330 28288
= 28328 28329
spec 28321 1300 28322
spec 28330 28301 28331
subst 28307 28309 28282 28327 28332
+ 27894 1302
+ 1319 28334
+ 27900 13906
+ 1250 28336
= 28337 28288
= 28336 1
+ 1301 1316
+ 1300 28340
+ 1317 28341
+ 1326 780
+ 1330 28343
+ 1316 28344
= 28345 1
+ 1317 28340
+ 1300 28347
+ 1316 28343
+ 1330 28349
= 28350 4728
+ 1316 28313
+ 1316 1
+ 1326 28353
= 28352 28354
+ 780 8
+ 780 1
+ 5 28357
= 28356 28358
all 28359
spec 34 1317 1796
spec 28360 1301 28361
spec 28355 1316 28362
refl 28348
law 28364
subst 28351 28347 28301 28363 28365
+ 1316 4728
+ 1330 28353
= 28367 28368
spec 28360 1300 28361
spec 28369 28340 28370
subst 28346 28348 28302 28366 28371
+ 1316 1302
+ 1317 28373
+ 780 13906
+ 1316 28375
= 28376 28353
= 28375 1
+ 1316 1301
+ 1300 28379
+ 780 1326
+ 1330 28381
= 28382 4728
+ 1 780
= 28357 28384
spec 15 1316 1796
spec 28385 1301 28386
refl 28380
law 28388
subst 28383 28379 28340 28387 28389
+ 780 4728
+ 1330 28357
= 28391 28392
+ 779 8
+ 779 1
+ 5 28395
= 28394 28396
all 28397
spec 34 1316 1796
spec 28398 1300 28399
spec 28393 1301 28400
subst 28378 28380 28341 28390 28401
refl 28374
law 28403
subst 28377 28373 28341 28402 28404
+ 27900 1
+ 1316 28357
= 28406 28407
+ 28049 1
= 28409 28356
all 28410
spec 23 1317 1796
spec 28411 1316 28412
spec 28408 1302 28413
subst 28339 28374 28342 28405 28414
subst 28339 28342 28302 28372 28415
refl 28335
law 28417
subst 28338 28334 28302 28416 28418
+ 27901 1
+ 1250 28406
= 28420 28421
+ 28108 1
= 28423 28317
all 28424
spec 23 1319 1796
spec 28425 27894 28426
spec 28422 1302 28427
subst 28300 28335 28303 28419 28428
subst 28300 28303 28282 28333 28429
refl 28296
law 28431
subst 28299 28295 28282 28430 28432
+ 28279 1
+ 1319 28420
= 28434 28435
+ 28217 1
= 28437 28287
all 28438
spec 23 1320 1796
spec 28439 27895 28440
spec 28436 1302 28441
subst 28281 28296 28283 28433 28442
subst 28281 28283 27898 28294 28443
+ 28277 498
+ 28279 10078
= 28446 28434
= 10078 1
+ 1301 1300
+ 1 1326
= 28313 28450
spec 15 1301 1796
spec 28451 1300 28452
+ 1301 497
+ 1326 510
= 28455 28313
refl 28454
law 28457
subst 28456 497 1300 23751 28458
+ 1 510
= 10078 28460
refl 498
law 28462
subst 28461 496 1301 24086 28463
subst 28448 28454 28449 28459 28464
subst 28448 28449 1302 28453 28465
refl 28445
law 28467
subst 28447 498 1302 28466 28468
+ 1 10078
= 10089 28470
= 10088 1
+ 2548 27894
+ 2760 1
+ 1319 28288
= 28474 28475
spec 28439 1319 28440
spec 28476 27894 28477
+ 2548 524
+ 2760 10087
= 28480 28474
= 10087 1
spec 28385 1317 28386
+ 1316 523
+ 780 522
= 28485 28357
refl 28484
law 28487
subst 28486 523 1317 24255 28488
+ 1 522
= 10087 28490
refl 524
law 28492
subst 28491 522 1316 23940 28493
subst 28482 28484 1318 28489 28494
subst 28482 1318 27894 28483 28495
refl 28479
law 28497
subst 28481 524 27894 28496 28498
+ 1 10087
= 10088 28500
= 10086 1
+ 1 1250
= 28288 28503
spec 15 1319 1796
spec 28504 1320 28505
+ 1319 520
+ 1250 519
= 28508 28288
refl 28507
law 28510
subst 28509 520 1320 24664 28511
+ 1 519
= 10086 28513
refl 521
law 28515
subst 28514 519 1319 24885 28516
subst 28502 28507 1321 28512 28517
subst 28502 1321 2548 28506 28518
refl 525
law 28520
subst 28501 521 2548 28519 28521
subst 28472 28479 28473 28499 28522
subst 28472 28473 28277 28478 28523
refl 526
law 28525
subst 28471 525 28277 28524 28526
subst 28276 28445 28278 28469 28527
subst 28276 28278 27898 28444 28528
refl 547
law 28530
subst 28275 526 27898 28529 28531
subst 27893 27899 24944 28274 28532
refl 549
law 28534
subst 27892 547 24944 28533 28535
subst 26592 27234 26598 27890 28536
subst 26592 26598 24950 27233 28537
refl 26589
law 28539
subst 26591 549 24950 28538 28540
+ 1 18220
= 18221 28542
= 18217 1
+ 18164 18167
+ 18162 28545
+ 18161 28546
+ 18234 28547
+ 18175 18284
+ 18283 28549
+ 18282 28550
+ 18291 28551
= 28552 1
+ 18167 18233
+ 18164 28554
+ 18162 28555
+ 18161 28556
+ 18168 28557
+ 18284 18290
+ 18175 28559
+ 18283 28560
+ 18282 28561
+ 18285 28562
= 28563 1
+ 18168 28556
+ 18161 28565
+ 18285 28561
+ 18282 28567
= 28568 19782
= 28567 1
+ 18168 28555
+ 18162 28571
+ 18285 28560
+ 18283 28573
= 28574 20009
= 28573 1
+ 18168 28554
+ 18164 28577
+ 18285 28559
+ 18175 28579
= 28580 20245
+ 18285 20506
+ 18284 20784
= 28582 28583
spec 20792 18167 20793
spec 28584 18233 28585
refl 28578
law 28587
subst 28581 28577 18235 28586 28588
+ 18285 20245
+ 18175 20784
= 28590 28591
spec 20792 18164 20793
spec 28592 28554 28593
subst 28576 28578 18236 28589 28594
refl 28572
law 28596
subst 28575 28571 18236 28595 28597
+ 18285 20009
+ 18283 20784
= 28599 28600
spec 20792 18162 20793
spec 28601 28555 28602
subst 28570 28572 18237 28598 28603
refl 28566
law 28605
subst 28569 28565 18237 28604 28606
+ 18285 19782
+ 18282 20784
= 28608 28609
spec 20792 18161 20793
spec 28610 28556 28611
subst 28564 28566 18238 28607 28612
+ 18233 28547
+ 18168 28614
+ 18290 28551
+ 18285 28616
= 28617 20784
= 28616 1
+ 18167 18232
+ 18164 28620
+ 18162 28621
+ 18161 28622
+ 18171 28623
+ 18284 18289
+ 18175 28625
+ 18283 28626
+ 18282 28627
+ 18286 28628
= 28629 1
+ 18171 28622
+ 18161 28631
+ 18286 28627
+ 18282 28633
= 28634 19782
= 28633 1
+ 18171 28621
+ 18162 28637
+ 18286 28626
+ 18283 28639
= 28640 20009
= 28639 1
+ 18171 28620
+ 18164 28643
+ 18286 28625
+ 18175 28645
= 28646 20245
+ 18286 20506
+ 18284 21080
= 28648 28649
spec 21088 18167 21089
spec 28650 18232 28651
refl 28644
law 28653
subst 28647 28643 28554 28652 28654
+ 18286 20245
+ 18175 21080
= 28656 28657
spec 21088 18164 21089
spec 28658 28620 28659
subst 28642 28644 28555 28655 28660
refl 28638
law 28662
subst 28641 28637 28555 28661 28663
+ 18286 20009
+ 18283 21080
= 28665 28666
spec 21088 18162 21089
spec 28667 28621 28668
subst 28636 28638 28556 28664 28669
refl 28632
law 28671
subst 28635 28631 28556 28670 28672
+ 18286 19782
+ 18282 21080
= 28674 28675
spec 21088 18161 21089
spec 28676 28622 28677
subst 28630 28632 28557 28673 28678
+ 18232 28547
+ 18171 28680
+ 18289 28551
+ 18286 28682
= 28683 21080
= 28682 1
+ 18167 18174
+ 18164 28686
+ 18162 28687
+ 18161 28688
+ 18173 28689
+ 18284 18288
+ 18175 28691
+ 18283 28692
+ 18282 28693
+ 18287 28694
= 28695 1
+ 18173 28688
+ 18161 28697
+ 18287 28693
+ 18282 28699
= 28700 19782
= 28699 1
+ 18173 28687
+ 18162 28703
+ 18287 28692
+ 18283 28705
= 28706 20009
= 28705 1
+ 18173 28686
+ 18164 28709
+ 18287 28691
+ 18175 28711
= 28712 20245
+ 18287 20506
+ 18284 21401
= 28714 28715
spec 21409 18167 21410
spec 28716 18174 28717
refl 28710
law 28719
subst 28713 28709 28620 28718 28720
+ 18287 20245
+ 18175 21401
= 28722 28723
spec 21409 18164 21410
spec 28724 28686 28725
subst 28708 28710 28621 28721 28726
refl 28704
law 28728
subst 28707 28703 28621 28727 28729
+ 18287 20009
+ 18283 21401
= 28731 28732
spec 21409 18162 21410
spec 28733 28687 28734
subst 28702 28704 28622 28730 28735
refl 28698
law 28737
subst 28701 28697 28622 28736 28738
+ 18287 19782
+ 18282 21401
= 28740 28741
spec 21409 18161 21410
spec 28742 28688 28743
subst 28696 28698 28623 28739 28744
+ 18174 28547
+ 18173 28746
+ 18288 28551
+ 18287 28748
= 28749 21401
= 28748 1
+ 18174 28546
+ 18161 28752
+ 18288 28550
+ 18282 28754
= 28755 19782
= 28754 1
+ 18174 28545
+ 18162 28758
+ 18288 28549
+ 18283 28760
= 28761 20009
= 28760 1
+ 18174 18167
+ 18164 28764
+ 18288 18284
+ 18175 28766
= 28767 20245
spec 26445 18167 26446
refl 28765
law 28770
subst 28768 28764 28686 28769 28771
+ 18288 20245
+ 18175 21689
= 28773 28774
spec 21697 18164 21698
spec 28775 18167 28776
subst 28763 28765 28687 28772 28777
refl 28759
law 28779
subst 28762 28758 28687 28778 28780
+ 18288 20009
+ 18283 21689
= 28782 28783
spec 21697 18162 21698
spec 28784 28545 28785
subst 28757 28759 28688 28781 28786
refl 28753
law 28788
subst 28756 28752 28688 28787 28789
+ 18288 19782
+ 18282 21689
= 28791 28792
spec 21697 18161 21698
spec 28793 28546 28794
subst 28751 28753 28689 28790 28795
refl 28747
law 28797
subst 28750 28746 28689 28796 28798
spec 21868 28547 21874
subst 28685 28747 28690 28799 28800
subst 28685 28690 28623 28745 28801
refl 28681
law 28803
subst 28684 28680 28623 28802 28804
spec 21883 28547 21889
subst 28619 28681 28624 28805 28806
subst 28619 28624 28557 28679 28807
refl 28615
law 28809
subst 28618 28614 28557 28808 28810
spec 21898 28547 21904
subst 28553 28615 28558 28811 28812
subst 28553 28558 18238 28613 28813
+ 18234 545
+ 18291 18216
= 28816 21896
= 18216 1
+ 1298 1297
+ 1301 28819
+ 1300 28820
* 28821 17
+ 1297 14106
+ 1326 28823
+ 1330 28824
* 28825 78
= 28826 1
* 1300 17
* 28820 17
+ 28828 28829
* 1330 78
* 28824 78
+ 28831 28832
= 28833 1
+ 18161 28829
+ 18282 28832
= 28836 19782
= 28832 1
* 1301 17
* 28819 17
+ 28839 28840
* 1326 78
* 28823 78
+ 28842 28843
= 28844 1
+ 18162 28840
+ 18283 28843
= 28847 20009
= 28843 1
* 1298 17
* 1297 17
+ 28850 28851
* 1297 78
* 14106 78
+ 28853 28854
= 28855 1
+ 18164 28851
+ 18175 28854
= 28858 20245
= 28854 1
* 98 806
* 103 1173
= 28862 1
* 7252 94
* 825 1
* 78 649
= 28865 28866
spec 23808 98 23809
spec 28867 94 28868
* 423 94
* 680 144
= 28871 1140
refl 28870
law 28873
subst 28872 423 7252 7600 28874
= 1 28871
* 680 1
* 103 291
= 28877 28878
spec 27322 17 27323
spec 28879 94 28880
subst 28876 28870 28861 28881 28874
subst 28863 28870 28864 28875 28882
subst 28863 28864 18167 28869 28883
* 98 646
* 103 172
= 28886 649
refl 28885
law 28888
subst 28887 646 806 24801 28889
* 14106 1
* 103 155
= 28891 28892
spec 27322 94 27323
spec 28893 17 28894
subst 28860 28885 28861 28890 28895
subst 28860 28861 18167 28884 28896
refl 28857
law 28898
subst 28859 28851 18167 28897 28899
+ 1 28854
= 28855 28901
= 28853 1
* 95 799
* 98 798
= 28905 1
* 7251 97
* 7254 1
* 78 310
= 28908 28909
spec 23808 95 23809
spec 28910 97 28911
* 435 97
* 434 94
= 28914 827
refl 28913
law 28916
subst 28915 435 7251 7717 28917
= 1 28914
* 434 1
* 98 291
= 28920 28921
spec 27367 17 27368
spec 28922 97 28923
subst 28919 28913 28904 28924 28917
subst 28906 28913 28907 28918 28925
subst 28906 28907 18164 28912 28926
* 95 661
* 98 660
= 28929 310
refl 28928
law 28931
subst 28930 661 799 24582 28932
* 98 678
= 27510 28934
spec 27367 97 27368
spec 28935 17 28936
subst 28903 28928 28904 28933 28937
subst 28903 28904 18164 28927 28938
refl 28852
law 28940
subst 28902 28850 18164 28939 28941
subst 28856 28857 28545 28900 28942
* 28823 1
+ 27510 28891
= 28944 28945
+ 14106 5
* 28947 1
+ 28891 46
= 28948 28949
all 28950
spec 67 1298 1796
spec 28951 1297 28952
spec 28946 17 28953
subst 28849 28852 28545 28943 28954
refl 28846
law 28956
subst 28848 28840 28545 28955 28957
+ 1 28843
= 28844 28959
= 28842 1
* 75 816
* 95 815
= 28963 1
* 7279 103
* 7253 1
* 78 319
= 28966 28967
spec 23808 75 23809
spec 28968 103 28969
* 454 103
* 422 101
= 28972 801
refl 28971
law 28974
subst 28973 454 7279 8620 28975
= 1 28972
* 422 1
* 95 291
= 28978 28979
spec 27429 17 27430
spec 28980 103 28981
subst 28977 28971 28962 28982 28975
subst 28964 28971 28965 28976 28983
subst 28964 28965 18162 28970 28984
* 75 698
* 95 697
= 28987 319
refl 28986
law 28989
subst 28988 698 816 24137 28990
spec 28146 17 28147
subst 28961 28986 28962 28991 28992
subst 28961 28962 18162 28985 28993
refl 28841
law 28995
subst 28960 28839 18162 28994 28996
subst 28845 28846 28546 28958 28997
* 28824 1
+ 27292 28944
= 28999 29000
spec 28162 28819 28163
spec 29001 17 29002
subst 28838 28841 28546 28998 29003
refl 28835
law 29005
subst 28837 28829 28546 29004 29006
+ 1 28832
= 28833 29008
= 28831 1
* 77 824
* 75 807
= 29012 1
* 8015 101
* 8017 1
* 78 279
= 29015 29016
spec 23808 77 23809
spec 29017 101 29018
* 450 101
* 449 97
= 29021 819
refl 29020
law 29023
subst 29022 450 8015 8822 29024
= 1 29021
* 449 1
* 75 291
= 29027 29028
spec 27540 17 27541
spec 29029 101 29030
subst 29026 29020 29011 29031 29024
subst 29013 29020 29014 29025 29032
subst 29013 29014 18161 29019 29033
* 77 681
* 75 645
= 29036 279
refl 29035
law 29038
subst 29037 681 824 23815 29039
spec 28254 17 28255
subst 29010 29035 29011 29040 29041
subst 29010 29011 18161 29034 29042
refl 28830
law 29044
subst 29009 28828 18161 29043 29045
subst 28834 28835 28547 29007 29046
* 28825 1
+ 27281 28999
= 29048 29049
spec 28270 28820 28271
spec 29050 17 29051
subst 28827 28830 28547 29047 29052
= 18216 17701
= 10079 1
+ 28819 1302
+ 28823 13906
= 29057 1
+ 1301 1297
+ 1300 29059
+ 1298 29060
+ 1326 14106
+ 1330 29062
+ 1297 29063
= 29064 1
+ 1298 29059
+ 1300 29066
+ 1297 29062
+ 1330 29068
= 29069 4728
+ 1297 28313
+ 1297 1
+ 1326 29072
= 29071 29073
+ 14106 8
+ 14106 1
+ 5 29076
= 29075 29077
all 29078
spec 34 1298 1796
spec 29079 1301 29080
spec 29074 1297 29081
refl 29067
law 29083
subst 29070 29066 28820 29082 29084
+ 1297 4728
+ 1330 29072
= 29086 29087
spec 29079 1300 29080
spec 29088 29059 29089
subst 29065 29067 28821 29085 29090
+ 1297 1302
+ 1298 29092
+ 14106 13906
+ 1297 29094
= 29095 29072
= 29094 1
+ 1297 1301
+ 1300 29098
+ 14106 1326
+ 1330 29100
= 29101 4728
+ 1 14106
= 29076 29103
spec 15 1297 1796
spec 29104 1301 29105
refl 29099
law 29107
subst 29102 29098 29059 29106 29108
+ 14106 4728
+ 1330 29076
= 29110 29111
+ 14217 8
+ 14217 1
+ 5 29114
= 29113 29115
all 29116
spec 34 1297 1796
spec 29117 1300 29118
spec 29112 1301 29119
subst 29097 29099 29060 29109 29120
refl 29093
law 29122
subst 29096 29092 29060 29121 29123
+ 28823 1
+ 1297 29076
= 29125 29126
+ 28947 1
= 29128 29075
all 29129
spec 23 1298 1796
spec 29130 1297 29131
spec 29127 1302 29132
subst 29058 29093 29061 29124 29133
subst 29058 29061 28821 29091 29134
+ 28819 498
+ 28823 10078
= 29137 29125
refl 29136
law 29139
subst 29138 498 1302 28466 29140
= 10079 28470
= 10077 1
spec 29104 1298 29105
+ 1297 494
+ 14106 493
= 29146 29076
refl 29145
law 29148
subst 29147 494 1298 24531 29149
+ 1 493
= 10077 29151
refl 495
law 29153
subst 29152 493 1297 24749 29154
subst 29143 29145 1299 29150 29155
subst 29143 1299 28819 29144 29156
refl 499
law 29158
subst 29142 495 28819 29157 29159
subst 29055 29136 29056 29141 29160
subst 29055 29056 28821 29135 29161
refl 545
law 29163
subst 29054 499 28821 29162 29164
subst 28818 28822 28547 29053 29165
refl 28815
law 29167
subst 28817 545 28547 29166 29168
+ 1 18216
= 18217 29170
= 18215 1
+ 1309 1308
+ 1310 29173
* 29174 78
+ 1298 14110
+ 1309 29176
* 29177 77
= 29178 1
* 1310 78
* 29173 78
+ 29180 29181
* 1309 77
* 29176 77
+ 29183 29184
= 29185 1
+ 18168 29181
+ 18285 29184
= 29188 20784
= 29184 1
* 1309 78
* 1308 78
+ 29191 29192
* 1298 77
* 14110 77
+ 29194 29195
= 29196 1
+ 18171 29192
+ 18286 29195
= 29199 21080
= 29195 1
* 1306 78
* 1307 78
+ 29202 29203
* 1260 77
* 788 77
+ 29205 29206
= 29207 1
+ 18173 29203
+ 18287 29206
= 29210 21401
= 29206 1
* 98 807
* 103 1329
= 29214 1
* 7254 97
= 27249 27598
spec 23762 98 23763
spec 29217 97 29218
* 434 97
* 505 94
= 29221 827
refl 29220
law 29223
subst 29222 434 7254 7711 29224
= 1 29221
* 505 1
* 103 289
= 29227 29228
spec 27322 78 27323
spec 29229 97 29230
subst 29226 29220 29213 29231 29224
subst 29215 29220 29216 29225 29232
subst 29215 29216 18174 29219 29233
* 98 645
* 103 511
= 29236 649
refl 29235
law 29238
subst 29237 645 807 24543 29239
* 103 678
= 27396 29241
spec 27322 97 27323
spec 29242 78 29243
subst 29212 29235 29213 29240 29244
subst 29212 29213 18174 29234 29245
refl 29209
law 29247
subst 29211 29203 18174 29246 29248
+ 1 29206
= 29207 29250
= 29205 1
* 95 798
* 98 1242
= 29254 1
* 7253 94
* 7283 1
* 77 310
= 29257 29258
spec 23762 95 23763
spec 29259 94 29260
* 422 94
* 420 144
= 29263 1140
refl 29262
law 29265
subst 29264 422 7253 7609 29266
= 1 29263
* 420 1
* 98 289
= 29269 29270
spec 27367 78 27368
spec 29271 94 29272
subst 29268 29262 29253 29273 29266
subst 29255 29262 29256 29267 29274
subst 29255 29256 18173 29261 29275
* 95 660
* 98 657
= 29278 310
refl 29277
law 29280
subst 29279 660 798 24762 29281
* 98 155
= 27458 29283
spec 27367 94 27368
spec 29284 78 29285
subst 29252 29277 29253 29282 29286
subst 29252 29253 18173 29276 29287
refl 29204
law 29289
subst 29251 29202 18173 29288 29290
subst 29208 29209 18232 29249 29291
* 14110 1
+ 27458 27396
= 29293 29294
+ 2595 5
* 29296 1
* 2595 1
+ 29298 46
= 29297 29299
all 29300
spec 67 1306 1796
spec 29301 1307 29302
spec 29295 78 29303
subst 29201 29204 18232 29292 29304
refl 29198
law 29306
subst 29200 29192 18232 29305 29307
+ 1 29195
= 29196 29309
= 29194 1
* 75 815
* 95 1320
= 29313 1
* 8017 101
* 8051 1
* 77 319
= 29316 29317
spec 23762 75 23763
spec 29318 101 29319
* 449 101
* 432 97
= 29322 819
refl 29321
law 29324
subst 29323 449 8017 8816 29325
= 1 29322
* 432 1
* 95 289
= 29328 29329
spec 27429 78 27430
spec 29330 101 29331
subst 29327 29321 29312 29332 29325
subst 29314 29321 29315 29326 29333
subst 29314 29315 18171 29320 29334
* 75 697
* 95 520
= 29337 319
refl 29336
law 29339
subst 29338 697 815 23769 29340
spec 27496 78 27497
subst 29311 29336 29312 29341 29342
subst 29311 29312 18171 29335 29343
refl 29193
law 29345
subst 29310 29191 18171 29344 29346
subst 29197 29198 18233 29308 29347
* 29176 1
+ 27494 29293
= 29349 29350
spec 27513 1308 27514
spec 29351 78 29352
subst 29190 29193 18233 29348 29353
refl 29187
law 29355
subst 29189 29181 18233 29354 29356
+ 1 29184
= 29185 29358
= 29183 1
* 77 825
* 75 1300
= 29362 1
* 8016 103
* 8057 1
* 77 279
= 29365 29366
spec 23762 77 23763
spec 29367 103 29368
* 453 103
* 8004 101
= 29371 801
refl 29370
law 29373
subst 29372 453 8016 8626 29374
= 1 29371
* 8004 1
* 75 289
= 29377 29378
spec 27540 78 27541
spec 29379 103 29380
subst 29376 29370 29361 29381 29374
subst 29363 29370 29364 29375 29382
subst 29363 29364 18168 29369 29383
* 77 680
* 75 497
= 29386 279
refl 29385
law 29388
subst 29387 680 825 24099 29389
spec 27604 78 27605
subst 29360 29385 29361 29390 29391
subst 29360 29361 18168 29384 29392
refl 29182
law 29394
subst 29359 29180 18168 29393 29395
subst 29186 29187 18234 29357 29396
* 29177 1
+ 27270 29349
= 29398 29399
spec 27620 29173 27621
spec 29400 78 29401
subst 29179 29182 18234 29397 29402
= 18215 7247
= 10083 1
+ 1308 27628
+ 14110 27631
= 29407 1
+ 1309 1307
+ 1310 29409
+ 1306 29410
+ 1298 788
+ 1309 29412
+ 1260 29413
= 29414 1
+ 1306 29409
+ 1310 29416
+ 1260 29412
+ 1309 29418
= 29419 7401
+ 1260 27665
+ 1298 27671
= 29421 29422
+ 2595 8
+ 2595 1
+ 5 29425
= 29424 29426
all 29427
spec 34 1306 1796
spec 29428 1309 29429
spec 29423 1307 29430
refl 29417
law 29432
subst 29420 29416 29173 29431 29433
+ 1260 7401
+ 1309 27671
= 29435 29436
spec 29428 1310 29429
spec 29437 29409 29438
subst 29415 29417 29174 29434 29439
+ 1307 27628
+ 1306 29441
+ 788 27631
+ 1260 29443
= 29444 27671
= 29443 1
+ 1307 1309
+ 1310 29447
+ 788 1298
+ 1309 29449
= 29450 7401
+ 1 788
= 27710 29452
spec 15 1307 1796
spec 29453 1309 29454
refl 29448
law 29456
subst 29451 29447 29409 29455 29457
+ 788 7401
+ 1309 27710
= 29459 29460
+ 13374 8
+ 13374 1
+ 5 29463
= 29462 29464
all 29465
spec 34 1307 1796
spec 29466 1310 29467
spec 29461 1309 29468
subst 29446 29448 29410 29458 29469
refl 29442
law 29471
subst 29445 29441 29410 29470 29472
+ 14110 1
+ 1260 27710
= 29474 29475
+ 29296 1
= 29477 29424
all 29478
spec 23 1306 1796
spec 29479 1307 29480
spec 29476 27628 29481
subst 29408 29442 29411 29473 29482
subst 29408 29411 29174 29440 29483
+ 1308 506
+ 14110 10082
= 29486 29474
refl 29485
law 29488
subst 29487 506 27628 27819 29489
= 10083 27823
= 10081 1
+ 1307 1306
spec 29453 1306 29454
+ 1307 502
+ 788 689
= 29496 27710
refl 29495
law 29498
subst 29497 502 1306 24789 29499
+ 1 689
= 10081 29501
refl 503
law 29503
subst 29502 501 1307 24570 29504
subst 29492 29495 29493 29500 29505
subst 29492 29493 1308 29494 29506
refl 507
law 29508
subst 29491 503 1308 29507 29509
subst 29405 29485 29406 29490 29510
subst 29405 29406 29174 29484 29511
refl 544
law 29513
subst 29404 507 29174 29512 29514
subst 29172 29175 18234 29403 29515
refl 546
law 29517
subst 29171 544 18234 29516 29518
subst 28544 28815 28548 29169 29519
subst 28544 28548 18238 28814 29520
refl 550
law 29522
subst 28543 546 18238 29521 29523
subst 24939 26589 24951 28541 29524
subst 24939 24951 18250 26588 29525
refl 558
law 29527
subst 24938 550 18250 29526 29528
subst 18231 22148 18270 24936 29529
subst 18231 18270 18214 22147 29530
subst 18230 558 18214 29531 29528
+ 18269 18250
+ 18336 18307
= 29534 1
+ 18136 18212
+ 18137 29536
+ 18154 18343
+ 18153 18392
= 29538 29539
+ 18165 8
+ 5 19191
= 29541 29542
all 29543
spec 34 18137 1796
spec 29544 18136 29545
spec 29540 18212 29546
+ 18268 18250
+ 18137 29548
+ 18335 18307
+ 18154 29550
= 29551 18392
= 29550 1
+ 18136 18211
+ 18138 29554
+ 18155 18343
+ 18153 18394
= 29556 29557
spec 22197 18136 22198
spec 29558 18211 29559
+ 18267 18250
+ 18138 29561
+ 18334 18307
+ 18155 29563
= 29564 18394
= 29563 1
+ 18139 18209
+ 18136 29567
+ 18140 29568
+ 18271 18382
+ 18153 29570
+ 18157 29571
= 29572 1
+ 18140 29567
+ 18136 29574
+ 18157 29570
+ 18153 29576
= 29577 18343
+ 18157 18396
+ 18271 18443
= 29579 29580
spec 23315 18139 23316
spec 29581 18209 29582
refl 29575
law 29584
subst 29578 29574 18211 29583 29585
+ 18157 18343
+ 18153 18443
= 29587 29588
spec 23315 18136 23316
spec 29589 29567 29590
subst 29573 29575 29554 29586 29591
+ 18266 18250
+ 18140 29593
+ 18333 18307
+ 18157 29595
= 29596 18443
= 29595 1
+ 18142 18206
+ 18141 29599
+ 18139 29600
+ 18136 29601
+ 18143 29602
+ 18273 18379
+ 18272 29604
+ 18271 29605
+ 18153 29606
+ 18308 29607
= 29608 1
+ 18143 29601
+ 18136 29610
+ 18308 29606
+ 18153 29612
= 29613 18343
= 29612 1
+ 18143 29600
+ 18139 29616
+ 18308 29605
+ 18271 29618
= 29619 18396
= 29618 1
+ 18143 29599
+ 18141 29622
+ 18308 29604
+ 18272 29624
= 29625 18445
+ 18308 18501
+ 18273 18572
= 29627 29628
spec 22227 18142 22228
spec 29629 18206 29630
refl 29623
law 29632
subst 29626 29622 18208 29631 29633
+ 18308 18445
+ 18272 18572
= 29635 29636
spec 22227 18141 22228
spec 29637 29599 29638
subst 29621 29623 18209 29634 29639
refl 29617
law 29641
subst 29620 29616 18209 29640 29642
+ 18308 18396
+ 18271 18572
= 29644 29645
spec 22227 18139 22228
spec 29646 29600 29647
subst 29615 29617 29567 29643 29648
refl 29611
law 29650
subst 29614 29610 29567 29649 29651
+ 18308 18343
+ 18153 18572
= 29653 29654
spec 22227 18136 22228
spec 29655 29601 29656
subst 29609 29611 29568 29652 29657
+ 18265 18250
+ 18143 29659
+ 18332 18307
+ 18308 29661
= 29662 18572
= 29661 1
+ 18142 18205
+ 18141 29665
+ 18139 29666
+ 18136 29667
+ 18144 29668
+ 18273 18378
+ 18272 29670
+ 18271 29671
+ 18153 29672
+ 18159 29673
= 29674 1
+ 18144 29667
+ 18136 29676
+ 18159 29672
+ 18153 29678
= 29679 18343
= 29678 1
+ 18144 29666
+ 18139 29682
+ 18159 29671
+ 18271 29684
= 29685 18396
= 29684 1
+ 18144 29665
+ 18141 29688
+ 18159 29670
+ 18272 29690
= 29691 18445
+ 18159 18501
+ 18273 18574
= 29693 29694
spec 23333 18142 23334
spec 29695 18205 29696
refl 29689
law 29698
subst 29692 29688 29599 29697 29699
+ 18159 18445
+ 18272 18574
= 29701 29702
spec 23333 18141 23334
spec 29703 29665 29704
subst 29687 29689 29600 29700 29705
refl 29683
law 29707
subst 29686 29682 29600 29706 29708
+ 18159 18396
+ 18271 18574
= 29710 29711
spec 23333 18139 23334
spec 29712 29666 29713
subst 29681 29683 29601 29709 29714
refl 29677
law 29716
subst 29680 29676 29601 29715 29717
+ 18159 18343
+ 18153 18574
= 29719 29720
spec 23333 18136 23334
spec 29721 29667 29722
subst 29675 29677 29602 29718 29723
+ 18264 18250
+ 18144 29725
+ 18331 18307
+ 18159 29727
= 29728 18574
= 29727 1
+ 18146 18202
+ 18145 29731
+ 18142 29732
+ 18141 29733
+ 18139 29734
+ 18136 29735
+ 18147 29736
+ 18275 18375
+ 18274 29738
+ 18273 29739
+ 18272 29740
+ 18271 29741
+ 18153 29742
+ 18309 29743
= 29744 1
+ 18147 29735
+ 18136 29746
+ 18309 29742
+ 18153 29748
= 29749 18343
= 29748 1
+ 18147 29734
+ 18139 29752
+ 18309 29741
+ 18271 29754
= 29755 18396
= 29754 1
+ 18147 29733
+ 18141 29758
+ 18309 29740
+ 18272 29760
= 29761 18445
= 29760 1
+ 18147 29732
+ 18142 29764
+ 18309 29739
+ 18273 29766
= 29767 18501
= 29766 1
+ 18147 29731
+ 18145 29770
+ 18309 29738
+ 18274 29772
= 29773 18576
+ 18309 18667
+ 18275 18772
= 29775 29776
* 17 779
+ 29778 8
+ 29778 1
+ 5 29780
= 29779 29781
all 29782
spec 34 18147 1796
spec 29783 18146 29784
spec 29777 18202 29785
refl 29771
law 29787
subst 29774 29770 18204 29786 29788
+ 18309 18576
+ 18274 18772
= 29790 29791
spec 29783 18145 29784
spec 29792 29731 29793
subst 29769 29771 18205 29789 29794
refl 29765
law 29796
subst 29768 29764 18205 29795 29797
+ 18309 18501
+ 18273 18772
= 29799 29800
spec 29783 18142 29784
spec 29801 29732 29802
subst 29763 29765 29665 29798 29803
refl 29759
law 29805
subst 29762 29758 29665 29804 29806
+ 18309 18445
+ 18272 18772
= 29808 29809
spec 29783 18141 29784
spec 29810 29733 29811
subst 29757 29759 29666 29807 29812
refl 29753
law 29814
subst 29756 29752 29666 29813 29815
+ 18309 18396
+ 18271 18772
= 29817 29818
spec 29783 18139 29784
spec 29819 29734 29820
subst 29751 29753 29667 29816 29821
refl 29747
law 29823
subst 29750 29746 29667 29822 29824
+ 18309 18343
+ 18153 18772
= 29826 29827
spec 29783 18136 29784
spec 29828 29735 29829
subst 29745 29747 29668 29825 29830
+ 18263 18250
+ 18147 29832
+ 18330 18307
+ 18309 29834
= 29835 18772
= 29834 1
+ 18146 18201
+ 18145 29838
+ 18142 29839
+ 18141 29840
+ 18139 29841
+ 18136 29842
+ 18148 29843
+ 18275 18374
+ 18274 29845
+ 18273 29846
+ 18272 29847
+ 18271 29848
+ 18153 29849
+ 18163 29850
= 29851 1
+ 18148 29842
+ 18136 29853
+ 18163 29849
+ 18153 29855
= 29856 18343
= 29855 1
+ 18148 29841
+ 18139 29859
+ 18163 29848
+ 18271 29861
= 29862 18396
= 29861 1
+ 18148 29840
+ 18141 29865
+ 18163 29847
+ 18272 29867
= 29868 18445
= 29867 1
+ 18148 29839
+ 18142 29871
+ 18163 29846
+ 18273 29873
= 29874 18501
= 29873 1
+ 18148 29838
+ 18145 29877
+ 18163 29845
+ 18274 29879
= 29880 18576
+ 18163 18667
+ 18275 18774
= 29882 29883
spec 23361 18146 23362
spec 29884 18201 29885
refl 29878
law 29887
subst 29881 29877 29731 29886 29888
+ 18163 18576
+ 18274 18774
= 29890 29891
spec 23361 18145 23362
spec 29892 29838 29893
subst 29876 29878 29732 29889 29894
refl 29872
law 29896
subst 29875 29871 29732 29895 29897
+ 18163 18501
+ 18273 18774
= 29899 29900
spec 23361 18142 23362
spec 29901 29839 29902
subst 29870 29872 29733 29898 29903
refl 29866
law 29905
subst 29869 29865 29733 29904 29906
+ 18163 18445
+ 18272 18774
= 29908 29909
spec 23361 18141 23362
spec 29910 29840 29911
subst 29864 29866 29734 29907 29912
refl 29860
law 29914
subst 29863 29859 29734 29913 29915
+ 18163 18396
+ 18271 18774
= 29917 29918
spec 23361 18139 23362
spec 29919 29841 29920
subst 29858 29860 29735 29916 29921
refl 29854
law 29923
subst 29857 29853 29735 29922 29924
+ 18163 18343
+ 18153 18774
= 29926 29927
spec 23361 18136 23362
spec 29928 29842 29929
subst 29852 29854 29736 29925 29930
+ 18262 18250
+ 18148 29932
+ 18329 18307
+ 18163 29934
= 29935 18774
= 29934 1
+ 18150 18198
+ 18149 29938
+ 18146 29939
+ 18145 29940
+ 18142 29941
+ 18141 29942
+ 18139 29943
+ 18136 29944
+ 18151 29945
+ 18277 18371
+ 18276 29947
+ 18275 29948
+ 18274 29949
+ 18273 29950
+ 18272 29951
+ 18271 29952
+ 18153 29953
+ 18310 29954
= 29955 1
+ 18151 29944
+ 18136 29957
+ 18310 29953
+ 18153 29959
= 29960 18343
= 29959 1
+ 18151 29943
+ 18139 29963
+ 18310 29952
+ 18271 29965
= 29966 18396
= 29965 1
+ 18151 29942
+ 18141 29969
+ 18310 29951
+ 18272 29971
= 29972 18445
= 29971 1
+ 18151 29941
+ 18142 29975
+ 18310 29950
+ 18273 29977
= 29978 18501
= 29977 1
+ 18151 29940
+ 18145 29981
+ 18310 29949
+ 18274 29983
= 29984 18576
= 29983 1
+ 18151 29939
+ 18146 29987
+ 18310 29948
+ 18275 29989
= 29990 18667
= 29989 1
+ 18151 29938
+ 18149 29993
+ 18310 29947
+ 18276 29995
= 29996 18776
+ 18310 18900
+ 18277 19032
= 29998 29999
spec 22290 18150 22291
spec 30000 18198 30001
refl 29994
law 30003
subst 29997 29993 18200 30002 30004
+ 18310 18776
+ 18276 19032
= 30006 30007
spec 22290 18149 22291
spec 30008 29938 30009
subst 29992 29994 18201 30005 30010
refl 29988
law 30012
subst 29991 29987 18201 30011 30013
+ 18310 18667
+ 18275 19032
= 30015 30016
spec 22290 18146 22291
spec 30017 29939 30018
subst 29986 29988 29838 30014 30019
refl 29982
law 30021
subst 29985 29981 29838 30020 30022
+ 18310 18576
+ 18274 19032
= 30024 30025
spec 22290 18145 22291
spec 30026 29940 30027
subst 29980 29982 29839 30023 30028
refl 29976
law 30030
subst 29979 29975 29839 30029 30031
+ 18310 18501
+ 18273 19032
= 30033 30034
spec 22290 18142 22291
spec 30035 29941 30036
subst 29974 29976 29840 30032 30037
refl 29970
law 30039
subst 29973 29969 29840 30038 30040
+ 18310 18445
+ 18272 19032
= 30042 30043
spec 22290 18141 22291
spec 30044 29942 30045
subst 29968 29970 29841 30041 30046
refl 29964
law 30048
subst 29967 29963 29841 30047 30049
+ 18310 18396
+ 18271 19032
= 30051 30052
spec 22290 18139 22291
spec 30053 29943 30054
subst 29962 29964 29842 30050 30055
refl 29958
law 30057
subst 29961 29957 29842 30056 30058
+ 18310 18343
+ 18153 19032
= 30060 30061
spec 22290 18136 22291
spec 30062 29944 30063
subst 29956 29958 29843 30059 30064
+ 18261 18250
+ 18151 30066
+ 18328 18307
+ 18310 30068
= 30069 19032
= 30068 1
+ 18152 18196
+ 18150 30072
+ 18149 30073
+ 18146 30074
+ 18145 30075
+ 18142 30076
+ 18141 30077
+ 18139 30078
+ 18136 30079
+ 18153 30080
+ 18278 18369
+ 18277 30082
+ 18276 30083
+ 18275 30084
+ 18274 30085
+ 18273 30086
+ 18272 30087
+ 18271 30088
+ 18153 30089
+ 18164 30090
= 30091 1
+ 18153 30079
+ 18136 30093
+ 18164 30089
+ 18153 30095
= 30096 18343
= 30095 1
+ 18153 30078
+ 18139 30099
+ 18164 30088
+ 18271 30101
= 30102 18396
= 30101 1
+ 18153 30077
+ 18141 30105
+ 18164 30087
+ 18272 30107
= 30108 18445
= 30107 1
+ 18153 30076
+ 18142 30111
+ 18164 30086
+ 18273 30113
= 30114 18501
= 30113 1
+ 18153 30075
+ 18145 30117
+ 18164 30085
+ 18274 30119
= 30120 18576
= 30119 1
+ 18153 30074
+ 18146 30123
+ 18164 30084
+ 18275 30125
= 30126 18667
= 30125 1
+ 18153 30073
+ 18149 30129
+ 18164 30083
+ 18276 30131
= 30132 18776
= 30131 1
+ 18153 30072
+ 18150 30135
+ 18164 30082
+ 18277 30137
= 30138 18900
+ 18164 19034
+ 18278 19189
= 30140 30141
+ 18175 8
+ 5 20245
= 30143 30144
all 30145
spec 34 18153 1796
spec 30146 18152 30147
spec 30142 18196 30148
refl 30136
law 30150
subst 30139 30135 18198 30149 30151
+ 18164 18900
+ 18277 19189
= 30153 30154
spec 30146 18150 30147
spec 30155 30072 30156
subst 30134 30136 29938 30152 30157
refl 30130
law 30159
subst 30133 30129 29938 30158 30160
+ 18164 18776
+ 18276 19189
= 30162 30163
spec 30146 18149 30147
spec 30164 30073 30165
subst 30128 30130 29939 30161 30166
refl 30124
law 30168
subst 30127 30123 29939 30167 30169
+ 18164 18667
+ 18275 19189
= 30171 30172
spec 30146 18146 30147
spec 30173 30074 30174
subst 30122 30124 29940 30170 30175
refl 30118
law 30177
subst 30121 30117 29940 30176 30178
+ 18164 18576
+ 18274 19189
= 30180 30181
spec 30146 18145 30147
spec 30182 30075 30183
subst 30116 30118 29941 30179 30184
refl 30112
law 30186
subst 30115 30111 29941 30185 30187
+ 18164 18501
+ 18273 19189
= 30189 30190
spec 30146 18142 30147
spec 30191 30076 30192
subst 30110 30112 29942 30188 30193
refl 30106
law 30195
subst 30109 30105 29942 30194 30196
+ 18164 18445
+ 18272 19189
= 30198 30199
spec 30146 18141 30147
spec 30200 30077 30201
subst 30104 30106 29943 30197 30202
refl 30100
law 30204
subst 30103 30099 29943 30203 30205
+ 18164 18396
+ 18271 19189
= 30207 30208
spec 30146 18139 30147
spec 30209 30078 30210
subst 30098 30100 29944 30206 30211
refl 30094
law 30213
subst 30097 30093 29944 30212 30214
+ 18164 18343
+ 18153 19189
= 30216 30217
spec 30146 18136 30147
spec 30218 30079 30219
subst 30092 30094 29945 30215 30220
+ 18260 18250
+ 18153 30222
+ 18327 18307
+ 18164 30224
= 30225 19189
= 30224 1
+ 18152 18195
+ 18150 30228
+ 18149 30229
+ 18146 30230
+ 18145 30231
+ 18142 30232
+ 18141 30233
+ 18139 30234
+ 18136 30235
+ 18154 30236
+ 18278 18368
+ 18277 30238
+ 18276 30239
+ 18275 30240
+ 18274 30241
+ 18273 30242
+ 18272 30243
+ 18271 30244
+ 18153 30245
+ 18165 30246
= 30247 1
+ 18154 30235
+ 18136 30249
+ 18165 30245
+ 18153 30251
= 30252 18343
= 30251 1
+ 18154 30234
+ 18139 30255
+ 18165 30244
+ 18271 30257
= 30258 18396
= 30257 1
+ 18154 30233
+ 18141 30261
+ 18165 30243
+ 18272 30263
= 30264 18445
= 30263 1
+ 18154 30232
+ 18142 30267
+ 18165 30242
+ 18273 30269
= 30270 18501
= 30269 1
+ 18154 30231
+ 18145 30273
+ 18165 30241
+ 18274 30275
= 30276 18576
= 30275 1
+ 18154 30230
+ 18146 30279
+ 18165 30240
+ 18275 30281
= 30282 18667
= 30281 1
+ 18154 30229
+ 18149 30285
+ 18165 30239
+ 18276 30287
= 30288 18776
= 30287 1
+ 18154 30228
+ 18150 30291
+ 18165 30238
+ 18277 30293
= 30294 18900
+ 18165 19034
+ 18278 19191
= 30296 30297
spec 22386 18152 22387
spec 30298 18195 30299
refl 30292
law 30301
subst 30295 30291 30072 30300 30302
+ 18165 18900
+ 18277 19191
= 30304 30305
spec 22386 18150 22387
spec 30306 30228 30307
subst 30290 30292 30073 30303 30308
refl 30286
law 30310
subst 30289 30285 30073 30309 30311
+ 18165 18776
+ 18276 19191
= 30313 30314
spec 22386 18149 22387
spec 30315 30229 30316
subst 30284 30286 30074 30312 30317
refl 30280
law 30319
subst 30283 30279 30074 30318 30320
+ 18165 18667
+ 18275 19191
= 30322 30323
spec 22386 18146 22387
spec 30324 30230 30325
subst 30278 30280 30075 30321 30326
refl 30274
law 30328
subst 30277 30273 30075 30327 30329
+ 18165 18576
+ 18274 19191
= 30331 30332
spec 22386 18145 22387
spec 30333 30231 30334
subst 30272 30274 30076 30330 30335
refl 30268
law 30337
subst 30271 30267 30076 30336 30338
+ 18165 18501
+ 18273 19191
= 30340 30341
spec 22386 18142 22387
spec 30342 30232 30343
subst 30266 30268 30077 30339 30344
refl 30262
law 30346
subst 30265 30261 30077 30345 30347
+ 18165 18445
+ 18272 19191
= 30349 30350
spec 22386 18141 22387
spec 30351 30233 30352
subst 30260 30262 30078 30348 30353
refl 30256
law 30355
subst 30259 30255 30078 30354 30356
+ 18165 18396
+ 18271 19191
= 30358 30359
spec 22386 18139 22387
spec 30360 30234 30361
subst 30254 30256 30079 30357 30362
refl 30250
law 30364
subst 30253 30249 30079 30363 30365
+ 18165 18343
+ 18153 19191
= 30367 30368
spec 22386 18136 22387
spec 30369 30235 30370
subst 30248 30250 30080 30366 30371
+ 18259 18250
+ 18154 30373
+ 18326 18307
+ 18165 30375
= 30376 19191
= 30375 1
+ 18156 18192
+ 18155 30379
+ 18152 30380
+ 18150 30381
+ 18149 30382
+ 18146 30383
+ 18145 30384
+ 18142 30385
+ 18141 30386
+ 18139 30387
+ 18136 30388
+ 18157 30389
+ 18280 18365
+ 18279 30391
+ 18278 30392
+ 18277 30393
+ 18276 30394
+ 18275 30395
+ 18274 30396
+ 18273 30397
+ 18272 30398
+ 18271 30399
+ 18153 30400
+ 18166 30401
= 30402 1
+ 18157 30388
+ 18136 30404
+ 18166 30400
+ 18153 30406
= 30407 18343
= 30406 1
+ 18157 30387
+ 18139 30410
+ 18166 30399
+ 18271 30412
= 30413 18396
= 30412 1
+ 18157 30386
+ 18141 30416
+ 18166 30398
+ 18272 30418
= 30419 18445
= 30418 1
+ 18157 30385
+ 18142 30422
+ 18166 30397
+ 18273 30424
= 30425 18501
= 30424 1
+ 18157 30384
+ 18145 30428
+ 18166 30396
+ 18274 30430
= 30431 18576
= 30430 1
+ 18157 30383
+ 18146 30434
+ 18166 30395
+ 18275 30436
= 30437 18667
= 30436 1
+ 18157 30382
+ 18149 30440
+ 18166 30394
+ 18276 30442
= 30443 18776
= 30442 1
+ 18157 30381
+ 18150 30446
+ 18166 30393
+ 18277 30448
= 30449 18900
= 30448 1
+ 18157 30380
+ 18152 30452
+ 18166 30392
+ 18278 30454
= 30455 19034
= 30454 1
+ 18157 30379
+ 18155 30458
+ 18166 30391
+ 18279 30460
= 30461 19193
+ 18166 19369
+ 18280 19559
= 30463 30464
+ 18313 8
+ 5 20504
= 30466 30467
all 30468
spec 34 18157 1796
spec 30469 18156 30470
spec 30465 18192 30471
refl 30459
law 30473
subst 30462 30458 18194 30472 30474
+ 18166 19193
+ 18279 19559
= 30476 30477
spec 30469 18155 30470
spec 30478 30379 30479
subst 30457 30459 18195 30475 30480
refl 30453
law 30482
subst 30456 30452 18195 30481 30483
+ 18166 19034
+ 18278 19559
= 30485 30486
spec 30469 18152 30470
spec 30487 30380 30488
subst 30451 30453 30228 30484 30489
refl 30447
law 30491
subst 30450 30446 30228 30490 30492
+ 18166 18900
+ 18277 19559
= 30494 30495
spec 30469 18150 30470
spec 30496 30381 30497
subst 30445 30447 30229 30493 30498
refl 30441
law 30500
subst 30444 30440 30229 30499 30501
+ 18166 18776
+ 18276 19559
= 30503 30504
spec 30469 18149 30470
spec 30505 30382 30506
subst 30439 30441 30230 30502 30507
refl 30435
law 30509
subst 30438 30434 30230 30508 30510
+ 18166 18667
+ 18275 19559
= 30512 30513
spec 30469 18146 30470
spec 30514 30383 30515
subst 30433 30435 30231 30511 30516
refl 30429
law 30518
subst 30432 30428 30231 30517 30519
+ 18166 18576
+ 18274 19559
= 30521 30522
spec 30469 18145 30470
spec 30523 30384 30524
subst 30427 30429 30232 30520 30525
refl 30423
law 30527
subst 30426 30422 30232 30526 30528
+ 18166 18501
+ 18273 19559
= 30530 30531
spec 30469 18142 30470
spec 30532 30385 30533
subst 30421 30423 30233 30529 30534
refl 30417
law 30536
subst 30420 30416 30233 30535 30537
+ 18166 18445
+ 18272 19559
= 30539 30540
spec 30469 18141 30470
spec 30541 30386 30542
subst 30415 30417 30234 30538 30543
refl 30411
law 30545
subst 30414 30410 30234 30544 30546
+ 18166 18396
+ 18271 19559
= 30548 30549
spec 30469 18139 30470
spec 30550 30387 30551
subst 30409 30411 30235 30547 30552
refl 30405
law 30554
subst 30408 30404 30235 30553 30555
+ 18166 18343
+ 18153 19559
= 30557 30558
spec 30469 18136 30470
spec 30559 30388 30560
subst 30403 30405 30236 30556 30561
+ 18258 18250
+ 18157 30563
+ 18325 18307
+ 18166 30565
= 30566 19559
= 30565 1
+ 18156 18191
+ 18155 30569
+ 18152 30570
+ 18150 30571
+ 18149 30572
+ 18146 30573
+ 18145 30574
+ 18142 30575
+ 18141 30576
+ 18139 30577
+ 18136 30578
+ 18158 30579
+ 18280 18364
+ 18279 30581
+ 18278 30582
+ 18277 30583
+ 18276 30584
+ 18275 30585
+ 18274 30586
+ 18273 30587
+ 18272 30588
+ 18271 30589
+ 18153 30590
+ 18311 30591
= 30592 1
+ 18158 30578
+ 18136 30594
+ 18311 30590
+ 18153 30596
= 30597 18343
= 30596 1
+ 18158 30577
+ 18139 30600
+ 18311 30589
+ 18271 30602
= 30603 18396
= 30602 1
+ 18158 30576
+ 18141 30606
+ 18311 30588
+ 18272 30608
= 30609 18445
= 30608 1
+ 18158 30575
+ 18142 30612
+ 18311 30587
+ 18273 30614
= 30615 18501
= 30614 1
+ 18158 30574
+ 18145 30618
+ 18311 30586
+ 18274 30620
= 30621 18576
= 30620 1
+ 18158 30573
+ 18146 30624
+ 18311 30585
+ 18275 30626
= 30627 18667
= 30626 1
+ 18158 30572
+ 18149 30630
+ 18311 30584
+ 18276 30632
= 30633 18776
= 30632 1
+ 18158 30571
+ 18150 30636
+ 18311 30583
+ 18277 30638
= 30639 18900
= 30638 1
+ 18158 30570
+ 18152 30642
+ 18311 30582
+ 18278 30644
= 30645 19034
= 30644 1
+ 18158 30569
+ 18155 30648
+ 18311 30581
+ 18279 30650
= 30651 19193
+ 18311 19369
+ 18280 19561
= 30653 30654
spec 23416 18156 23417
spec 30655 18191 30656
refl 30649
law 30658
subst 30652 30648 30379 30657 30659
+ 18311 19193
+ 18279 19561
= 30661 30662
spec 23416 18155 23417
spec 30663 30569 30664
subst 30647 30649 30380 30660 30665
refl 30643
law 30667
subst 30646 30642 30380 30666 30668
+ 18311 19034
+ 18278 19561
= 30670 30671
spec 23416 18152 23417
spec 30672 30570 30673
subst 30641 30643 30381 30669 30674
refl 30637
law 30676
subst 30640 30636 30381 30675 30677
+ 18311 18900
+ 18277 19561
= 30679 30680
spec 23416 18150 23417
spec 30681 30571 30682
subst 30635 30637 30382 30678 30683
refl 30631
law 30685
subst 30634 30630 30382 30684 30686
+ 18311 18776
+ 18276 19561
= 30688 30689
spec 23416 18149 23417
spec 30690 30572 30691
subst 30629 30631 30383 30687 30692
refl 30625
law 30694
subst 30628 30624 30383 30693 30695
+ 18311 18667
+ 18275 19561
= 30697 30698
spec 23416 18146 23417
spec 30699 30573 30700
subst 30623 30625 30384 30696 30701
refl 30619
law 30703
subst 30622 30618 30384 30702 30704
+ 18311 18576
+ 18274 19561
= 30706 30707
spec 23416 18145 23417
spec 30708 30574 30709
subst 30617 30619 30385 30705 30710
refl 30613
law 30712
subst 30616 30612 30385 30711 30713
+ 18311 18501
+ 18273 19561
= 30715 30716
spec 23416 18142 23417
spec 30717 30575 30718
subst 30611 30613 30386 30714 30719
refl 30607
law 30721
subst 30610 30606 30386 30720 30722
+ 18311 18445
+ 18272 19561
= 30724 30725
spec 23416 18141 23417
spec 30726 30576 30727
subst 30605 30607 30387 30723 30728
refl 30601
law 30730
subst 30604 30600 30387 30729 30731
+ 18311 18396
+ 18271 19561
= 30733 30734
spec 23416 18139 23417
spec 30735 30577 30736
subst 30599 30601 30388 30732 30737
refl 30595
law 30739
subst 30598 30594 30388 30738 30740
+ 18311 18343
+ 18153 19561
= 30742 30743
spec 23416 18136 23417
spec 30744 30578 30745
subst 30593 30595 30389 30741 30746
+ 18257 18250
+ 18158 30748
+ 18324 18307
+ 18311 30750
= 30751 19561
= 30750 1
+ 18159 18189
+ 18156 30754
+ 18155 30755
+ 18152 30756
+ 18150 30757
+ 18149 30758
+ 18146 30759
+ 18145 30760
+ 18142 30761
+ 18141 30762
+ 18139 30763
+ 18136 30764
+ 18160 30765
+ 18281 18362
+ 18280 30767
+ 18279 30768
+ 18278 30769
+ 18277 30770
+ 18276 30771
+ 18275 30772
+ 18274 30773
+ 18273 30774
+ 18272 30775
+ 18271 30776
+ 18153 30777
+ 18171 30778
= 30779 1
+ 18160 30764
+ 18136 30781
+ 18171 30777
+ 18153 30783
= 30784 18343
= 30783 1
+ 18160 30763
+ 18139 30787
+ 18171 30776
+ 18271 30789
= 30790 18396
= 30789 1
+ 18160 30762
+ 18141 30793
+ 18171 30775
+ 18272 30795
= 30796 18445
= 30795 1
+ 18160 30761
+ 18142 30799
+ 18171 30774
+ 18273 30801
= 30802 18501
= 30801 1
+ 18160 30760
+ 18145 30805
+ 18171 30773
+ 18274 30807
= 30808 18576
= 30807 1
+ 18160 30759
+ 18146 30811
+ 18171 30772
+ 18275 30813
= 30814 18667
= 30813 1
+ 18160 30758
+ 18149 30817
+ 18171 30771
+ 18276 30819
= 30820 18776
= 30819 1
+ 18160 30757
+ 18150 30823
+ 18171 30770
+ 18277 30825
= 30826 18900
= 30825 1
+ 18160 30756
+ 18152 30829
+ 18171 30769
+ 18278 30831
= 30832 19034
= 30831 1
+ 18160 30755
+ 18155 30835
+ 18171 30768
+ 18279 30837
= 30838 19193
= 30837 1
+ 18160 30754
+ 18156 30841
+ 18171 30767
+ 18280 30843
= 30844 19369
+ 18171 19563
+ 18281 19780
= 30846 30847
spec 23487 18159 23488
spec 30848 18189 30849
refl 30842
law 30851
subst 30845 30841 18191 30850 30852
+ 18171 19369
+ 18280 19780
= 30854 30855
spec 23487 18156 23488
spec 30856 30754 30857
subst 30840 30842 30569 30853 30858
refl 30836
law 30860
subst 30839 30835 30569 30859 30861
+ 18171 19193
+ 18279 19780
= 30863 30864
spec 23487 18155 23488
spec 30865 30755 30866
subst 30834 30836 30570 30862 30867
refl 30830
law 30869
subst 30833 30829 30570 30868 30870
+ 18171 19034
+ 18278 19780
= 30872 30873
spec 23487 18152 23488
spec 30874 30756 30875
subst 30828 30830 30571 30871 30876
refl 30824
law 30878
subst 30827 30823 30571 30877 30879
+ 18171 18900
+ 18277 19780
= 30881 30882
spec 23487 18150 23488
spec 30883 30757 30884
subst 30822 30824 30572 30880 30885
refl 30818
law 30887
subst 30821 30817 30572 30886 30888
+ 18171 18776
+ 18276 19780
= 30890 30891
spec 23487 18149 23488
spec 30892 30758 30893
subst 30816 30818 30573 30889 30894
refl 30812
law 30896
subst 30815 30811 30573 30895 30897
+ 18171 18667
+ 18275 19780
= 30899 30900
spec 23487 18146 23488
spec 30901 30759 30902
subst 30810 30812 30574 30898 30903
refl 30806
law 30905
subst 30809 30805 30574 30904 30906
+ 18171 18576
+ 18274 19780
= 30908 30909
spec 23487 18145 23488
spec 30910 30760 30911
subst 30804 30806 30575 30907 30912
refl 30800
law 30914
subst 30803 30799 30575 30913 30915
+ 18171 18501
+ 18273 19780
= 30917 30918
spec 23487 18142 23488
spec 30919 30761 30920
subst 30798 30800 30576 30916 30921
refl 30794
law 30923
subst 30797 30793 30576 30922 30924
+ 18171 18445
+ 18272 19780
= 30926 30927
spec 23487 18141 23488
spec 30928 30762 30929
subst 30792 30794 30577 30925 30930
refl 30788
law 30932
subst 30791 30787 30577 30931 30933
+ 18171 18396
+ 18271 19780
= 30935 30936
spec 23487 18139 23488
spec 30937 30763 30938
subst 30786 30788 30578 30934 30939
refl 30782
law 30941
subst 30785 30781 30578 30940 30942
+ 18171 18343
+ 18153 19780
= 30944 30945
spec 23487 18136 23488
spec 30946 30764 30947
subst 30780 30782 30579 30943 30948
+ 18256 18250
+ 18160 30950
+ 18323 18307
+ 18171 30952
= 30953 19780
= 30952 1
+ 18162 18186
+ 18161 30956
+ 18159 30957
+ 18156 30958
+ 18155 30959
+ 18152 30960
+ 18150 30961
+ 18149 30962
+ 18146 30963
+ 18145 30964
+ 18142 30965
+ 18141 30966
+ 18139 30967
+ 18136 30968
+ 18163 30969
+ 18283 18359
+ 18282 30971
+ 18281 30972
+ 18280 30973
+ 18279 30974
+ 18278 30975
+ 18277 30976
+ 18276 30977
+ 18275 30978
+ 18274 30979
+ 18273 30980
+ 18272 30981
+ 18271 30982
+ 18153 30983
+ 18172 30984
= 30985 1
+ 18163 30968
+ 18136 30987
+ 18172 30983
+ 18153 30989
= 30990 18343
= 30989 1
+ 18163 30967
+ 18139 30993
+ 18172 30982
+ 18271 30995
= 30996 18396
= 30995 1
+ 18163 30966
+ 18141 30999
+ 18172 30981
+ 18272 31001
= 31002 18445
= 31001 1
+ 18163 30965
+ 18142 31005
+ 18172 30980
+ 18273 31007
= 31008 18501
= 31007 1
+ 18163 30964
+ 18145 31011
+ 18172 30979
+ 18274 31013
= 31014 18576
= 31013 1
+ 18163 30963
+ 18146 31017
+ 18172 30978
+ 18275 31019
= 31020 18667
= 31019 1
+ 18163 30962
+ 18149 31023
+ 18172 30977
+ 18276 31025
= 31026 18776
= 31025 1
+ 18163 30961
+ 18150 31029
+ 18172 30976
+ 18277 31031
= 31032 18900
= 31031 1
+ 18163 30960
+ 18152 31035
+ 18172 30975
+ 18278 31037
= 31038 19034
= 31037 1
+ 18163 30959
+ 18155 31041
+ 18172 30974
+ 18279 31043
= 31044 19193
= 31043 1
+ 18163 30958
+ 18156 31047
+ 18172 30973
+ 18280 31049
= 31050 19369
= 31049 1
+ 18163 30957
+ 18159 31053
+ 18172 30972
+ 18281 31055
= 31056 19563
= 31055 1
+ 18163 30956
+ 18161 31059
+ 18172 30971
+ 18282 31061
= 31062 19782
+ 18172 20009
+ 18283 20243
= 31064 31065
+ 18316 8
+ 5 21399
= 31067 31068
all 31069
spec 34 18163 1796
spec 31070 18162 31071
spec 31066 18186 31072
refl 31060
law 31074
subst 31063 31059 18188 31073 31075
+ 18172 19782
+ 18282 20243
= 31077 31078
spec 31070 18161 31071
spec 31079 30956 31080
subst 31058 31060 18189 31076 31081
refl 31054
law 31083
subst 31057 31053 18189 31082 31084
+ 18172 19563
+ 18281 20243
= 31086 31087
spec 31070 18159 31071
spec 31088 30957 31089
subst 31052 31054 30754 31085 31090
refl 31048
law 31092
subst 31051 31047 30754 31091 31093
+ 18172 19369
+ 18280 20243
= 31095 31096
spec 31070 18156 31071
spec 31097 30958 31098
subst 31046 31048 30755 31094 31099
refl 31042
law 31101
subst 31045 31041 30755 31100 31102
+ 18172 19193
+ 18279 20243
= 31104 31105
spec 31070 18155 31071
spec 31106 30959 31107
subst 31040 31042 30756 31103 31108
refl 31036
law 31110
subst 31039 31035 30756 31109 31111
+ 18172 19034
+ 18278 20243
= 31113 31114
spec 31070 18152 31071
spec 31115 30960 31116
subst 31034 31036 30757 31112 31117
refl 31030
law 31119
subst 31033 31029 30757 31118 31120
+ 18172 18900
+ 18277 20243
= 31122 31123
spec 31070 18150 31071
spec 31124 30961 31125
subst 31028 31030 30758 31121 31126
refl 31024
law 31128
subst 31027 31023 30758 31127 31129
+ 18172 18776
+ 18276 20243
= 31131 31132
spec 31070 18149 31071
spec 31133 30962 31134
subst 31022 31024 30759 31130 31135
refl 31018
law 31137
subst 31021 31017 30759 31136 31138
+ 18172 18667
+ 18275 20243
= 31140 31141
spec 31070 18146 31071
spec 31142 30963 31143
subst 31016 31018 30760 31139 31144
refl 31012
law 31146
subst 31015 31011 30760 31145 31147
+ 18172 18576
+ 18274 20243
= 31149 31150
spec 31070 18145 31071
spec 31151 30964 31152
subst 31010 31012 30761 31148 31153
refl 31006
law 31155
subst 31009 31005 30761 31154 31156
+ 18172 18501
+ 18273 20243
= 31158 31159
spec 31070 18142 31071
spec 31160 30965 31161
subst 31004 31006 30762 31157 31162
refl 31000
law 31164
subst 31003 30999 30762 31163 31165
+ 18172 18445
+ 18272 20243
= 31167 31168
spec 31070 18141 31071
spec 31169 30966 31170
subst 30998 31000 30763 31166 31171
refl 30994
law 31173
subst 30997 30993 30763 31172 31174
+ 18172 18396
+ 18271 20243
= 31176 31177
spec 31070 18139 31071
spec 31178 30967 31179
subst 30992 30994 30764 31175 31180
refl 30988
law 31182
subst 30991 30987 30764 31181 31183
+ 18172 18343
+ 18153 20243
= 31185 31186
spec 31070 18136 31071
spec 31187 30968 31188
subst 30986 30988 30765 31184 31189
+ 18255 18250
+ 18163 31191
+ 18322 18307
+ 18172 31193
= 31194 20243
= 31193 1
+ 18164 18184
+ 18162 31197
+ 18161 31198
+ 18159 31199
+ 18156 31200
+ 18155 31201
+ 18152 31202
+ 18150 31203
+ 18149 31204
+ 18146 31205
+ 18145 31206
+ 18142 31207
+ 18141 31208
+ 18139 31209
+ 18136 31210
+ 18165 31211
+ 18175 18357
+ 18283 31213
+ 18282 31214
+ 18281 31215
+ 18280 31216
+ 18279 31217
+ 18278 31218
+ 18277 31219
+ 18276 31220
+ 18275 31221
+ 18274 31222
+ 18273 31223
+ 18272 31224
+ 18271 31225
+ 18153 31226
+ 18312 31227
= 31228 1
+ 18165 31210
+ 18136 31230
+ 18312 31226
+ 18153 31232
= 31233 18343
= 31232 1
+ 18165 31209
+ 18139 31236
+ 18312 31225
+ 18271 31238
= 31239 18396
= 31238 1
+ 18165 31208
+ 18141 31242
+ 18312 31224
+ 18272 31244
= 31245 18445
= 31244 1
+ 18165 31207
+ 18142 31248
+ 18312 31223
+ 18273 31250
= 31251 18501
= 31250 1
+ 18165 31206
+ 18145 31254
+ 18312 31222
+ 18274 31256
= 31257 18576
= 31256 1
+ 18165 31205
+ 18146 31260
+ 18312 31221
+ 18275 31262
= 31263 18667
= 31262 1
+ 18165 31204
+ 18149 31266
+ 18312 31220
+ 18276 31268
= 31269 18776
= 31268 1
+ 18165 31203
+ 18150 31272
+ 18312 31219
+ 18277 31274
= 31275 18900
= 31274 1
+ 18165 31202
+ 18152 31278
+ 18312 31218
+ 18278 31280
= 31281 19034
= 31280 1
+ 18165 31201
+ 18155 31284
+ 18312 31217
+ 18279 31286
= 31287 19193
= 31286 1
+ 18165 31200
+ 18156 31290
+ 18312 31216
+ 18280 31292
= 31293 19369
= 31292 1
+ 18165 31199
+ 18159 31296
+ 18312 31215
+ 18281 31298
= 31299 19563
= 31298 1
+ 18165 31198
+ 18161 31302
+ 18312 31214
+ 18282 31304
= 31305 19782
= 31304 1
+ 18165 31197
+ 18162 31308
+ 18312 31213
+ 18283 31310
= 31311 20009
+ 18312 20245
+ 18175 20502
= 31313 31314
spec 22525 18164 22526
spec 31315 18184 31316
refl 31309
law 31318
subst 31312 31308 18186 31317 31319
+ 18312 20009
+ 18283 20502
= 31321 31322
spec 22525 18162 22526
spec 31323 31197 31324
subst 31307 31309 30956 31320 31325
refl 31303
law 31327
subst 31306 31302 30956 31326 31328
+ 18312 19782
+ 18282 20502
= 31330 31331
spec 22525 18161 22526
spec 31332 31198 31333
subst 31301 31303 30957 31329 31334
refl 31297
law 31336
subst 31300 31296 30957 31335 31337
+ 18312 19563
+ 18281 20502
= 31339 31340
spec 22525 18159 22526
spec 31341 31199 31342
subst 31295 31297 30958 31338 31343
refl 31291
law 31345
subst 31294 31290 30958 31344 31346
+ 18312 19369
+ 18280 20502
= 31348 31349
spec 22525 18156 22526
spec 31350 31200 31351
subst 31289 31291 30959 31347 31352
refl 31285
law 31354
subst 31288 31284 30959 31353 31355
+ 18312 19193
+ 18279 20502
= 31357 31358
spec 22525 18155 22526
spec 31359 31201 31360
subst 31283 31285 30960 31356 31361
refl 31279
law 31363
subst 31282 31278 30960 31362 31364
+ 18312 19034
+ 18278 20502
= 31366 31367
spec 22525 18152 22526
spec 31368 31202 31369
subst 31277 31279 30961 31365 31370
refl 31273
law 31372
subst 31276 31272 30961 31371 31373
+ 18312 18900
+ 18277 20502
= 31375 31376
spec 22525 18150 22526
spec 31377 31203 31378
subst 31271 31273 30962 31374 31379
refl 31267
law 31381
subst 31270 31266 30962 31380 31382
+ 18312 18776
+ 18276 20502
= 31384 31385
spec 22525 18149 22526
spec 31386 31204 31387
subst 31265 31267 30963 31383 31388
refl 31261
law 31390
subst 31264 31260 30963 31389 31391
+ 18312 18667
+ 18275 20502
= 31393 31394
spec 22525 18146 22526
spec 31395 31205 31396
subst 31259 31261 30964 31392 31397
refl 31255
law 31399
subst 31258 31254 30964 31398 31400
+ 18312 18576
+ 18274 20502
= 31402 31403
spec 22525 18145 22526
spec 31404 31206 31405
subst 31253 31255 30965 31401 31406
refl 31249
law 31408
subst 31252 31248 30965 31407 31409
+ 18312 18501
+ 18273 20502
= 31411 31412
spec 22525 18142 22526
spec 31413 31207 31414
subst 31247 31249 30966 31410 31415
refl 31243
law 31417
subst 31246 31242 30966 31416 31418
+ 18312 18445
+ 18272 20502
= 31420 31421
spec 22525 18141 22526
spec 31422 31208 31423
subst 31241 31243 30967 31419 31424
refl 31237
law 31426
subst 31240 31236 30967 31425 31427
+ 18312 18396
+ 18271 20502
= 31429 31430
spec 22525 18139 22526
spec 31431 31209 31432
subst 31235 31237 30968 31428 31433
refl 31231
law 31435
subst 31234 31230 30968 31434 31436
+ 18312 18343
+ 18153 20502
= 31438 31439
spec 22525 18136 22526
spec 31440 31210 31441
subst 31229 31231 30969 31437 31442
+ 18254 18250
+ 18165 31444
+ 18321 18307
+ 18312 31446
= 31447 20502
= 31446 1
+ 18164 18183
+ 18162 31450
+ 18161 31451
+ 18159 31452
+ 18156 31453
+ 18155 31454
+ 18152 31455
+ 18150 31456
+ 18149 31457
+ 18146 31458
+ 18145 31459
+ 18142 31460
+ 18141 31461
+ 18139 31462
+ 18136 31463
+ 18166 31464
+ 18175 18356
+ 18283 31466
+ 18282 31467
+ 18281 31468
+ 18280 31469
+ 18279 31470
+ 18278 31471
+ 18277 31472
+ 18276 31473
+ 18275 31474
+ 18274 31475
+ 18273 31476
+ 18272 31477
+ 18271 31478
+ 18153 31479
+ 18313 31480
= 31481 1
+ 18166 31463
+ 18136 31483
+ 18313 31479
+ 18153 31485
= 31486 18343
= 31485 1
+ 18166 31462
+ 18139 31489
+ 18313 31478
+ 18271 31491
= 31492 18396
= 31491 1
+ 18166 31461
+ 18141 31495
+ 18313 31477
+ 18272 31497
= 31498 18445
= 31497 1
+ 18166 31460
+ 18142 31501
+ 18313 31476
+ 18273 31503
= 31504 18501
= 31503 1
+ 18166 31459
+ 18145 31507
+ 18313 31475
+ 18274 31509
= 31510 18576
= 31509 1
+ 18166 31458
+ 18146 31513
+ 18313 31474
+ 18275 31515
= 31516 18667
= 31515 1
+ 18166 31457
+ 18149 31519
+ 18313 31473
+ 18276 31521
= 31522 18776
= 31521 1
+ 18166 31456
+ 18150 31525
+ 18313 31472
+ 18277 31527
= 31528 18900
= 31527 1
+ 18166 31455
+ 18152 31531
+ 18313 31471
+ 18278 31533
= 31534 19034
= 31533 1
+ 18166 31454
+ 18155 31537
+ 18313 31470
+ 18279 31539
= 31540 19193
= 31539 1
+ 18166 31453
+ 18156 31543
+ 18313 31469
+ 18280 31545
= 31546 19369
= 31545 1
+ 18166 31452
+ 18159 31549
+ 18313 31468
+ 18281 31551
= 31552 19563
= 31551 1
+ 18166 31451
+ 18161 31555
+ 18313 31467
+ 18282 31557
= 31558 19782
= 31557 1
+ 18166 31450
+ 18162 31561
+ 18313 31466
+ 18283 31563
= 31564 20009
+ 18313 20245
+ 18175 20504
= 31566 31567
spec 22700 18164 22701
spec 31568 18183 31569
refl 31562
law 31571
subst 31565 31561 31197 31570 31572
+ 18313 20009
+ 18283 20504
= 31574 31575
spec 22700 18162 22701
spec 31576 31450 31577
subst 31560 31562 31198 31573 31578
refl 31556
law 31580
subst 31559 31555 31198 31579 31581
+ 18313 19782
+ 18282 20504
= 31583 31584
spec 22700 18161 22701
spec 31585 31451 31586
subst 31554 31556 31199 31582 31587
refl 31550
law 31589
subst 31553 31549 31199 31588 31590
+ 18313 19563
+ 18281 20504
= 31592 31593
spec 22700 18159 22701
spec 31594 31452 31595
subst 31548 31550 31200 31591 31596
refl 31544
law 31598
subst 31547 31543 31200 31597 31599
+ 18313 19369
+ 18280 20504
= 31601 31602
spec 22700 18156 22701
spec 31603 31453 31604
subst 31542 31544 31201 31600 31605
refl 31538
law 31607
subst 31541 31537 31201 31606 31608
+ 18313 19193
+ 18279 20504
= 31610 31611
spec 22700 18155 22701
spec 31612 31454 31613
subst 31536 31538 31202 31609 31614
refl 31532
law 31616
subst 31535 31531 31202 31615 31617
+ 18313 19034
+ 18278 20504
= 31619 31620
spec 22700 18152 22701
spec 31621 31455 31622
subst 31530 31532 31203 31618 31623
refl 31526
law 31625
subst 31529 31525 31203 31624 31626
+ 18313 18900
+ 18277 20504
= 31628 31629
spec 22700 18150 22701
spec 31630 31456 31631
subst 31524 31526 31204 31627 31632
refl 31520
law 31634
subst 31523 31519 31204 31633 31635
+ 18313 18776
+ 18276 20504
= 31637 31638
spec 22700 18149 22701
spec 31639 31457 31640
subst 31518 31520 31205 31636 31641
refl 31514
law 31643
subst 31517 31513 31205 31642 31644
+ 18313 18667
+ 18275 20504
= 31646 31647
spec 22700 18146 22701
spec 31648 31458 31649
subst 31512 31514 31206 31645 31650
refl 31508
law 31652
subst 31511 31507 31206 31651 31653
+ 18313 18576
+ 18274 20504
= 31655 31656
spec 22700 18145 22701
spec 31657 31459 31658
subst 31506 31508 31207 31654 31659
refl 31502
law 31661
subst 31505 31501 31207 31660 31662
+ 18313 18501
+ 18273 20504
= 31664 31665
spec 22700 18142 22701
spec 31666 31460 31667
subst 31500 31502 31208 31663 31668
refl 31496
law 31670
subst 31499 31495 31208 31669 31671
+ 18313 18445
+ 18272 20504
= 31673 31674
spec 22700 18141 22701
spec 31675 31461 31676
subst 31494 31496 31209 31672 31677
refl 31490
law 31679
subst 31493 31489 31209 31678 31680
+ 18313 18396
+ 18271 20504
= 31682 31683
spec 22700 18139 22701
spec 31684 31462 31685
subst 31488 31490 31210 31681 31686
refl 31484
law 31688
subst 31487 31483 31210 31687 31689
+ 18313 18343
+ 18153 20504
= 31691 31692
spec 22700 18136 22701
spec 31693 31463 31694
subst 31482 31484 31211 31690 31695
+ 18253 18250
+ 18166 31697
+ 18320 18307
+ 18313 31699
= 31700 20504
= 31699 1
+ 18168 18180
+ 18167 31703
+ 18164 31704
+ 18162 31705
+ 18161 31706
+ 18159 31707
+ 18156 31708
+ 18155 31709
+ 18152 31710
+ 18150 31711
+ 18149 31712
+ 18146 31713
+ 18145 31714
+ 18142 31715
+ 18141 31716
+ 18139 31717
+ 18136 31718
+ 18169 31719
+ 18285 18353
+ 18284 31721
+ 18175 31722
+ 18283 31723
+ 18282 31724
+ 18281 31725
+ 18280 31726
+ 18279 31727
+ 18278 31728
+ 18277 31729
+ 18276 31730
+ 18275 31731
+ 18274 31732
+ 18273 31733
+ 18272 31734
+ 18271 31735
+ 18153 31736
+ 18314 31737
= 31738 1
+ 18169 31718
+ 18136 31740
+ 18314 31736
+ 18153 31742
= 31743 18343
= 31742 1
+ 18169 31717
+ 18139 31746
+ 18314 31735
+ 18271 31748
= 31749 18396
= 31748 1
+ 18169 31716
+ 18141 31752
+ 18314 31734
+ 18272 31754
= 31755 18445
= 31754 1
+ 18169 31715
+ 18142 31758
+ 18314 31733
+ 18273 31760
= 31761 18501
= 31760 1
+ 18169 31714
+ 18145 31764
+ 18314 31732
+ 18274 31766
= 31767 18576
= 31766 1
+ 18169 31713
+ 18146 31770
+ 18314 31731
+ 18275 31772
= 31773 18667
= 31772 1
+ 18169 31712
+ 18149 31776
+ 18314 31730
+ 18276 31778
= 31779 18776
= 31778 1
+ 18169 31711
+ 18150 31782
+ 18314 31729
+ 18277 31784
= 31785 18900
= 31784 1
+ 18169 31710
+ 18152 31788
+ 18314 31728
+ 18278 31790
= 31791 19034
= 31790 1
+ 18169 31709
+ 18155 31794
+ 18314 31727
+ 18279 31796
= 31797 19193
= 31796 1
+ 18169 31708
+ 18156 31800
+ 18314 31726
+ 18280 31802
= 31803 19369
= 31802 1
+ 18169 31707
+ 18159 31806
+ 18314 31725
+ 18281 31808
= 31809 19563
= 31808 1
+ 18169 31706
+ 18161 31812
+ 18314 31724
+ 18282 31814
= 31815 19782
= 31814 1
+ 18169 31705
+ 18162 31818
+ 18314 31723
+ 18283 31820
= 31821 20009
= 31820 1
+ 18169 31704
+ 18164 31824
+ 18314 31722
+ 18175 31826
= 31827 20245
= 31826 1
+ 18169 31703
+ 18167 31830
+ 18314 31721
+ 18284 31832
= 31833 20506
+ 18314 20784
+ 18285 21076
= 31835 31836
* 75 1306
+ 31838 8
+ 31838 1
+ 5 31840
= 31839 31841
all 31842
spec 34 18169 1796
spec 31843 18168 31844
spec 31837 18180 31845
refl 31831
law 31847
subst 31834 31830 18182 31846 31848
+ 18314 20506
+ 18284 21076
= 31850 31851
spec 31843 18167 31844
spec 31852 31703 31853
subst 31829 31831 18183 31849 31854
refl 31825
law 31856
subst 31828 31824 18183 31855 31857
+ 18314 20245
+ 18175 21076
= 31859 31860
spec 31843 18164 31844
spec 31861 31704 31862
subst 31823 31825 31450 31858 31863
refl 31819
law 31865
subst 31822 31818 31450 31864 31866
+ 18314 20009
+ 18283 21076
= 31868 31869
spec 31843 18162 31844
spec 31870 31705 31871
subst 31817 31819 31451 31867 31872
refl 31813
law 31874
subst 31816 31812 31451 31873 31875
+ 18314 19782
+ 18282 21076
= 31877 31878
spec 31843 18161 31844
spec 31879 31706 31880
subst 31811 31813 31452 31876 31881
refl 31807
law 31883
subst 31810 31806 31452 31882 31884
+ 18314 19563
+ 18281 21076
= 31886 31887
spec 31843 18159 31844
spec 31888 31707 31889
subst 31805 31807 31453 31885 31890
refl 31801
law 31892
subst 31804 31800 31453 31891 31893
+ 18314 19369
+ 18280 21076
= 31895 31896
spec 31843 18156 31844
spec 31897 31708 31898
subst 31799 31801 31454 31894 31899
refl 31795
law 31901
subst 31798 31794 31454 31900 31902
+ 18314 19193
+ 18279 21076
= 31904 31905
spec 31843 18155 31844
spec 31906 31709 31907
subst 31793 31795 31455 31903 31908
refl 31789
law 31910
subst 31792 31788 31455 31909 31911
+ 18314 19034
+ 18278 21076
= 31913 31914
spec 31843 18152 31844
spec 31915 31710 31916
subst 31787 31789 31456 31912 31917
refl 31783
law 31919
subst 31786 31782 31456 31918 31920
+ 18314 18900
+ 18277 21076
= 31922 31923
spec 31843 18150 31844
spec 31924 31711 31925
subst 31781 31783 31457 31921 31926
refl 31777
law 31928
subst 31780 31776 31457 31927 31929
+ 18314 18776
+ 18276 21076
= 31931 31932
spec 31843 18149 31844
spec 31933 31712 31934
subst 31775 31777 31458 31930 31935
refl 31771
law 31937
subst 31774 31770 31458 31936 31938
+ 18314 18667
+ 18275 21076
= 31940 31941
spec 31843 18146 31844
spec 31942 31713 31943
subst 31769 31771 31459 31939 31944
refl 31765
law 31946
subst 31768 31764 31459 31945 31947
+ 18314 18576
+ 18274 21076
= 31949 31950
spec 31843 18145 31844
spec 31951 31714 31952
subst 31763 31765 31460 31948 31953
refl 31759
law 31955
subst 31762 31758 31460 31954 31956
+ 18314 18501
+ 18273 21076
= 31958 31959
spec 31843 18142 31844
spec 31960 31715 31961
subst 31757 31759 31461 31957 31962
refl 31753
law 31964
subst 31756 31752 31461 31963 31965
+ 18314 18445
+ 18272 21076
= 31967 31968
spec 31843 18141 31844
spec 31969 31716 31970
subst 31751 31753 31462 31966 31971
refl 31747
law 31973
subst 31750 31746 31462 31972 31974
+ 18314 18396
+ 18271 21076
= 31976 31977
spec 31843 18139 31844
spec 31978 31717 31979
subst 31745 31747 31463 31975 31980
refl 31741
law 31982
subst 31744 31740 31463 31981 31983
+ 18314 18343
+ 18153 21076
= 31985 31986
spec 31843 18136 31844
spec 31987 31718 31988
subst 31739 31741 31464 31984 31989
+ 18252 18250
+ 18169 31991
+ 18319 18307
+ 18314 31993
= 31994 21076
= 31993 1
+ 18168 18179
+ 18167 31997
+ 18164 31998
+ 18162 31999
+ 18161 32000
+ 18159 32001
+ 18156 32002
+ 18155 32003
+ 18152 32004
+ 18150 32005
+ 18149 32006
+ 18146 32007
+ 18145 32008
+ 18142 32009
+ 18141 32010
+ 18139 32011
+ 18136 32012
+ 18170 32013
+ 18285 18352
+ 18284 32015
+ 18175 32016
+ 18283 32017
+ 18282 32018
+ 18281 32019
+ 18280 32020
+ 18279 32021
+ 18278 32022
+ 18277 32023
+ 18276 32024
+ 18275 32025
+ 18274 32026
+ 18273 32027
+ 18272 32028
+ 18271 32029
+ 18153 32030
+ 18315 32031
= 32032 1
+ 18170 32012
+ 18136 32034
+ 18315 32030
+ 18153 32036
= 32037 18343
= 32036 1
+ 18170 32011
+ 18139 32040
+ 18315 32029
+ 18271 32042
= 32043 18396
= 32042 1
+ 18170 32010
+ 18141 32046
+ 18315 32028
+ 18272 32048
= 32049 18445
= 32048 1
+ 18170 32009
+ 18142 32052
+ 18315 32027
+ 18273 32054
= 32055 18501
= 32054 1
+ 18170 32008
+ 18145 32058
+ 18315 32026
+ 18274 32060
= 32061 18576
= 32060 1
+ 18170 32007
+ 18146 32064
+ 18315 32025
+ 18275 32066
= 32067 18667
= 32066 1
+ 18170 32006
+ 18149 32070
+ 18315 32024
+ 18276 32072
= 32073 18776
= 32072 1
+ 18170 32005
+ 18150 32076
+ 18315 32023
+ 18277 32078
= 32079 18900
= 32078 1
+ 18170 32004
+ 18152 32082
+ 18315 32022
+ 18278 32084
= 32085 19034
= 32084 1
+ 18170 32003
+ 18155 32088
+ 18315 32021
+ 18279 32090
= 32091 19193
= 32090 1
+ 18170 32002
+ 18156 32094
+ 18315 32020
+ 18280 32096
= 32097 19369
= 32096 1
+ 18170 32001
+ 18159 32100
+ 18315 32019
+ 18281 32102
= 32103 19563
= 32102 1
+ 18170 32000
+ 18161 32106
+ 18315 32018
+ 18282 32108
= 32109 19782
= 32108 1
+ 18170 31999
+ 18162 32112
+ 18315 32017
+ 18283 32114
= 32115 20009
= 32114 1
+ 18170 31998
+ 18164 32118
+ 18315 32016
+ 18175 32120
= 32121 20245
= 32120 1
+ 18170 31997
+ 18167 32124
+ 18315 32015
+ 18284 32126
= 32127 20506
+ 18315 20784
+ 18285 21078
= 32129 32130
spec 23568 18168 23569
spec 32131 18179 32132
refl 32125
law 32134
subst 32128 32124 31703 32133 32135
+ 18315 20506
+ 18284 21078
= 32137 32138
spec 23568 18167 23569
spec 32139 31997 32140
subst 32123 32125 31704 32136 32141
refl 32119
law 32143
subst 32122 32118 31704 32142 32144
+ 18315 20245
+ 18175 21078
= 32146 32147
spec 23568 18164 23569
spec 32148 31998 32149
subst 32117 32119 31705 32145 32150
refl 32113
law 32152
subst 32116 32112 31705 32151 32153
+ 18315 20009
+ 18283 21078
= 32155 32156
spec 23568 18162 23569
spec 32157 31999 32158
subst 32111 32113 31706 32154 32159
refl 32107
law 32161
subst 32110 32106 31706 32160 32162
+ 18315 19782
+ 18282 21078
= 32164 32165
spec 23568 18161 23569
spec 32166 32000 32167
subst 32105 32107 31707 32163 32168
refl 32101
law 32170
subst 32104 32100 31707 32169 32171
+ 18315 19563
+ 18281 21078
= 32173 32174
spec 23568 18159 23569
spec 32175 32001 32176
subst 32099 32101 31708 32172 32177
refl 32095
law 32179
subst 32098 32094 31708 32178 32180
+ 18315 19369
+ 18280 21078
= 32182 32183
spec 23568 18156 23569
spec 32184 32002 32185
subst 32093 32095 31709 32181 32186
refl 32089
law 32188
subst 32092 32088 31709 32187 32189
+ 18315 19193
+ 18279 21078
= 32191 32192
spec 23568 18155 23569
spec 32193 32003 32194
subst 32087 32089 31710 32190 32195
refl 32083
law 32197
subst 32086 32082 31710 32196 32198
+ 18315 19034
+ 18278 21078
= 32200 32201
spec 23568 18152 23569
spec 32202 32004 32203
subst 32081 32083 31711 32199 32204
refl 32077
law 32206
subst 32080 32076 31711 32205 32207
+ 18315 18900
+ 18277 21078
= 32209 32210
spec 23568 18150 23569
spec 32211 32005 32212
subst 32075 32077 31712 32208 32213
refl 32071
law 32215
subst 32074 32070 31712 32214 32216
+ 18315 18776
+ 18276 21078
= 32218 32219
spec 23568 18149 23569
spec 32220 32006 32221
subst 32069 32071 31713 32217 32222
refl 32065
law 32224
subst 32068 32064 31713 32223 32225
+ 18315 18667
+ 18275 21078
= 32227 32228
spec 23568 18146 23569
spec 32229 32007 32230
subst 32063 32065 31714 32226 32231
refl 32059
law 32233
subst 32062 32058 31714 32232 32234
+ 18315 18576
+ 18274 21078
= 32236 32237
spec 23568 18145 23569
spec 32238 32008 32239
subst 32057 32059 31715 32235 32240
refl 32053
law 32242
subst 32056 32052 31715 32241 32243
+ 18315 18501
+ 18273 21078
= 32245 32246
spec 23568 18142 23569
spec 32247 32009 32248
subst 32051 32053 31716 32244 32249
refl 32047
law 32251
subst 32050 32046 31716 32250 32252
+ 18315 18445
+ 18272 21078
= 32254 32255
spec 23568 18141 23569
spec 32256 32010 32257
subst 32045 32047 31717 32253 32258
refl 32041
law 32260
subst 32044 32040 31717 32259 32261
+ 18315 18396
+ 18271 21078
= 32263 32264
spec 23568 18139 23569
spec 32265 32011 32266
subst 32039 32041 31718 32262 32267
refl 32035
law 32269
subst 32038 32034 31718 32268 32270
+ 18315 18343
+ 18153 21078
= 32272 32273
spec 23568 18136 23569
spec 32274 32012 32275
subst 32033 32035 31719 32271 32276
+ 18251 18250
+ 18170 32278
+ 18318 18307
+ 18315 32280
= 32281 21078
= 32280 1
+ 18171 18177
+ 18168 32284
+ 18167 32285
+ 18164 32286
+ 18162 32287
+ 18161 32288
+ 18159 32289
+ 18156 32290
+ 18155 32291
+ 18152 32292
+ 18150 32293
+ 18149 32294
+ 18146 32295
+ 18145 32296
+ 18142 32297
+ 18141 32298
+ 18139 32299
+ 18136 32300
+ 18172 32301
+ 18286 18350
+ 18285 32303
+ 18284 32304
+ 18175 32305
+ 18283 32306
+ 18282 32307
+ 18281 32308
+ 18280 32309
+ 18279 32310
+ 18278 32311
+ 18277 32312
+ 18276 32313
+ 18275 32314
+ 18274 32315
+ 18273 32316
+ 18272 32317
+ 18271 32318
+ 18153 32319
+ 18316 32320
= 32321 1
+ 18172 32300
+ 18136 32323
+ 18316 32319
+ 18153 32325
= 32326 18343
= 32325 1
+ 18172 32299
+ 18139 32329
+ 18316 32318
+ 18271 32331
= 32332 18396
= 32331 1
+ 18172 32298
+ 18141 32335
+ 18316 32317
+ 18272 32337
= 32338 18445
= 32337 1
+ 18172 32297
+ 18142 32341
+ 18316 32316
+ 18273 32343
= 32344 18501
= 32343 1
+ 18172 32296
+ 18145 32347
+ 18316 32315
+ 18274 32349
= 32350 18576
= 32349 1
+ 18172 32295
+ 18146 32353
+ 18316 32314
+ 18275 32355
= 32356 18667
= 32355 1
+ 18172 32294
+ 18149 32359
+ 18316 32313
+ 18276 32361
= 32362 18776
= 32361 1
+ 18172 32293
+ 18150 32365
+ 18316 32312
+ 18277 32367
= 32368 18900
= 32367 1
+ 18172 32292
+ 18152 32371
+ 18316 32311
+ 18278 32373
= 32374 19034
= 32373 1
+ 18172 32291
+ 18155 32377
+ 18316 32310
+ 18279 32379
= 32380 19193
= 32379 1
+ 18172 32290
+ 18156 32383
+ 18316 32309
+ 18280 32385
= 32386 19369
= 32385 1
+ 18172 32289
+ 18159 32389
+ 18316 32308
+ 18281 32391
= 32392 19563
= 32391 1
+ 18172 32288
+ 18161 32395
+ 18316 32307
+ 18282 32397
= 32398 19782
= 32397 1
+ 18172 32287
+ 18162 32401
+ 18316 32306
+ 18283 32403
= 32404 20009
= 32403 1
+ 18172 32286
+ 18164 32407
+ 18316 32305
+ 18175 32409
= 32410 20245
= 32409 1
+ 18172 32285
+ 18167 32413
+ 18316 32304
+ 18284 32415
= 32416 20506
= 32415 1
+ 18172 32284
+ 18168 32419
+ 18316 32303
+ 18285 32421
= 32422 20784
+ 18316 21080
+ 18286 21399
= 32424 32425
spec 22891 18171 22892
spec 32426 18177 32427
refl 32420
law 32429
subst 32423 32419 18179 32428 32430
+ 18316 20784
+ 18285 21399
= 32432 32433
spec 22891 18168 22892
spec 32434 32284 32435
subst 32418 32420 31997 32431 32436
refl 32414
law 32438
subst 32417 32413 31997 32437 32439
+ 18316 20506
+ 18284 21399
= 32441 32442
spec 22891 18167 22892
spec 32443 32285 32444
subst 32412 32414 31998 32440 32445
refl 32408
law 32447
subst 32411 32407 31998 32446 32448
+ 18316 20245
+ 18175 21399
= 32450 32451
spec 22891 18164 22892
spec 32452 32286 32453
subst 32406 32408 31999 32449 32454
refl 32402
law 32456
subst 32405 32401 31999 32455 32457
+ 18316 20009
+ 18283 21399
= 32459 32460
spec 22891 18162 22892
spec 32461 32287 32462
subst 32400 32402 32000 32458 32463
refl 32396
law 32465
subst 32399 32395 32000 32464 32466
+ 18316 19782
+ 18282 21399
= 32468 32469
spec 22891 18161 22892
spec 32470 32288 32471
subst 32394 32396 32001 32467 32472
refl 32390
law 32474
subst 32393 32389 32001 32473 32475
+ 18316 19563
+ 18281 21399
= 32477 32478
spec 22891 18159 22892
spec 32479 32289 32480
subst 32388 32390 32002 32476 32481
refl 32384
law 32483
subst 32387 32383 32002 32482 32484
+ 18316 19369
+ 18280 21399
= 32486 32487
spec 22891 18156 22892
spec 32488 32290 32489
subst 32382 32384 32003 32485 32490
refl 32378
law 32492
subst 32381 32377 32003 32491 32493
+ 18316 19193
+ 18279 21399
= 32495 32496
spec 22891 18155 22892
spec 32497 32291 32498
subst 32376 32378 32004 32494 32499
refl 32372
law 32501
subst 32375 32371 32004 32500 32502
+ 18316 19034
+ 18278 21399
= 32504 32505
spec 22891 18152 22892
spec 32506 32292 32507
subst 32370 32372 32005 32503 32508
refl 32366
law 32510
subst 32369 32365 32005 32509 32511
+ 18316 18900
+ 18277 21399
= 32513 32514
spec 22891 18150 22892
spec 32515 32293 32516
subst 32364 32366 32006 32512 32517
refl 32360
law 32519
subst 32363 32359 32006 32518 32520
+ 18316 18776
+ 18276 21399
= 32522 32523
spec 22891 18149 22892
spec 32524 32294 32525
subst 32358 32360 32007 32521 32526
refl 32354
law 32528
subst 32357 32353 32007 32527 32529
+ 18316 18667
+ 18275 21399
= 32531 32532
spec 22891 18146 22892
spec 32533 32295 32534
subst 32352 32354 32008 32530 32535
refl 32348
law 32537
subst 32351 32347 32008 32536 32538
+ 18316 18576
+ 18274 21399
= 32540 32541
spec 22891 18145 22892
spec 32542 32296 32543
subst 32346 32348 32009 32539 32544
refl 32342
law 32546
subst 32345 32341 32009 32545 32547
+ 18316 18501
+ 18273 21399
= 32549 32550
spec 22891 18142 22892
spec 32551 32297 32552
subst 32340 32342 32010 32548 32553
refl 32336
law 32555
subst 32339 32335 32010 32554 32556
+ 18316 18445
+ 18272 21399
= 32558 32559
spec 22891 18141 22892
spec 32560 32298 32561
subst 32334 32336 32011 32557 32562
refl 32330
law 32564
subst 32333 32329 32011 32563 32565
+ 18316 18396
+ 18271 21399
= 32567 32568
spec 22891 18139 22892
spec 32569 32299 32570
subst 32328 32330 32012 32566 32571
refl 32324
law 32573
subst 32327 32323 32012 32572 32574
+ 18316 18343
+ 18153 21399
= 32576 32577
spec 22891 18136 22892
spec 32578 32300 32579
subst 32322 32324 32013 32575 32580
+ 18175 18250
+ 18172 32582
+ 18317 18307
+ 18316 32584
= 32585 21399
= 32584 1
+ 18175 18249
+ 18136 32588
+ 18317 18306
+ 18153 32590
= 32591 18343
= 32590 1
+ 18175 18248
+ 18139 32594
+ 18317 18305
+ 18271 32596
= 32597 18396
= 32596 1
+ 18175 18247
+ 18141 32600
+ 18317 18304
+ 18272 32602
= 32603 18445
= 32602 1
+ 18175 18246
+ 18142 32606
+ 18317 18303
+ 18273 32608
= 32609 18501
= 32608 1
+ 18175 18245
+ 18145 32612
+ 18317 18302
+ 18274 32614
= 32615 18576
= 32614 1
+ 18175 18244
+ 18146 32618
+ 18317 18301
+ 18275 32620
= 32621 18667
= 32620 1
+ 18175 18243
+ 18149 32624
+ 18317 18300
+ 18276 32626
= 32627 18776
= 32626 1
+ 18175 18242
+ 18150 32630
+ 18317 18299
+ 18277 32632
= 32633 18900
= 32632 1
+ 18175 18241
+ 18152 32636
+ 18317 18298
+ 18278 32638
= 32639 19034
= 32638 1
+ 18175 18240
+ 18155 32642
+ 18317 18297
+ 18279 32644
= 32645 19193
= 32644 1
+ 18175 18239
+ 18156 32648
+ 18317 18296
+ 18280 32650
= 32651 19369
= 32650 1
+ 18175 18238
+ 18159 32654
+ 18317 18295
+ 18281 32656
= 32657 19563
= 32656 1
+ 18175 18237
+ 18161 32660
+ 18317 18294
+ 18282 32662
= 32663 19782
= 32662 1
+ 18175 18236
+ 18162 32666
+ 18317 18293
+ 18283 32668
= 32669 20009
= 32668 1
+ 18175 18235
+ 18164 32672
+ 18317 18292
+ 18175 32674
= 32675 20245
= 32674 1
+ 18175 18234
+ 18167 32678
+ 18317 18291
+ 18284 32680
= 32681 20506
= 32680 1
+ 18175 18233
+ 18168 32684
+ 18317 18290
+ 18285 32686
= 32687 20784
= 32686 1
+ 18175 18232
+ 18171 32690
+ 18317 18289
+ 18286 32692
= 32693 21080
= 32692 1
+ 18175 18174
+ 18173 32696
+ 18317 18288
+ 18287 32698
= 32699 21401
spec 23066 18174 23067
refl 32697
law 32702
subst 32700 32696 18176 32701 32703
+ 18317 21401
+ 18287 20249
= 32705 32706
spec 23080 18173 23081
spec 32707 18174 32708
subst 32695 32697 18177 32704 32709
refl 32691
law 32711
subst 32694 32690 18177 32710 32712
+ 18317 21080
+ 18286 20249
= 32714 32715
spec 23080 18171 23081
spec 32716 18232 32717
subst 32689 32691 32284 32713 32718
refl 32685
law 32720
subst 32688 32684 32284 32719 32721
+ 18317 20784
+ 18285 20249
= 32723 32724
spec 23080 18168 23081
spec 32725 18233 32726
subst 32683 32685 32285 32722 32727
refl 32679
law 32729
subst 32682 32678 32285 32728 32730
+ 18317 20506
+ 18284 20249
= 32732 32733
spec 23080 18167 23081
spec 32734 18234 32735
subst 32677 32679 32286 32731 32736
refl 32673
law 32738
subst 32676 32672 32286 32737 32739
+ 18317 20245
+ 18175 20249
= 32741 32742
spec 23080 18164 23081
spec 32743 18235 32744
subst 32671 32673 32287 32740 32745
refl 32667
law 32747
subst 32670 32666 32287 32746 32748
+ 18317 20009
+ 18283 20249
= 32750 32751
spec 23080 18162 23081
spec 32752 18236 32753
subst 32665 32667 32288 32749 32754
refl 32661
law 32756
subst 32664 32660 32288 32755 32757
+ 18317 19782
+ 18282 20249
= 32759 32760
spec 23080 18161 23081
spec 32761 18237 32762
subst 32659 32661 32289 32758 32763
refl 32655
law 32765
subst 32658 32654 32289 32764 32766
+ 18317 19563
+ 18281 20249
= 32768 32769
spec 23080 18159 23081
spec 32770 18238 32771
subst 32653 32655 32290 32767 32772
refl 32649
law 32774
subst 32652 32648 32290 32773 32775
+ 18317 19369
+ 18280 20249
= 32777 32778
spec 23080 18156 23081
spec 32779 18239 32780
subst 32647 32649 32291 32776 32781
refl 32643
law 32783
subst 32646 32642 32291 32782 32784
+ 18317 19193
+ 18279 20249
= 32786 32787
spec 23080 18155 23081
spec 32788 18240 32789
subst 32641 32643 32292 32785 32790
refl 32637
law 32792
subst 32640 32636 32292 32791 32793
+ 18317 19034
+ 18278 20249
= 32795 32796
spec 23080 18152 23081
spec 32797 18241 32798
subst 32635 32637 32293 32794 32799
refl 32631
law 32801
subst 32634 32630 32293 32800 32802
+ 18317 18900
+ 18277 20249
= 32804 32805
spec 23080 18150 23081
spec 32806 18242 32807
subst 32629 32631 32294 32803 32808
refl 32625
law 32810
subst 32628 32624 32294 32809 32811
+ 18317 18776
+ 18276 20249
= 32813 32814
spec 23080 18149 23081
spec 32815 18243 32816
subst 32623 32625 32295 32812 32817
refl 32619
law 32819
subst 32622 32618 32295 32818 32820
+ 18317 18667
+ 18275 20249
= 32822 32823
spec 23080 18146 23081
spec 32824 18244 32825
subst 32617 32619 32296 32821 32826
refl 32613
law 32828
subst 32616 32612 32296 32827 32829
+ 18317 18576
+ 18274 20249
= 32831 32832
spec 23080 18145 23081
spec 32833 18245 32834
subst 32611 32613 32297 32830 32835
refl 32607
law 32837
subst 32610 32606 32297 32836 32838
+ 18317 18501
+ 18273 20249
= 32840 32841
spec 23080 18142 23081
spec 32842 18246 32843
subst 32605 32607 32298 32839 32844
refl 32601
law 32846
subst 32604 32600 32298 32845 32847
+ 18317 18445
+ 18272 20249
= 32849 32850
spec 23080 18141 23081
spec 32851 18247 32852
subst 32599 32601 32299 32848 32853
refl 32595
law 32855
subst 32598 32594 32299 32854 32856
+ 18317 18396
+ 18271 20249
= 32858 32859
spec 23080 18139 23081
spec 32860 18248 32861
subst 32593 32595 32300 32857 32862
refl 32589
law 32864
subst 32592 32588 32300 32863 32865
+ 18317 18343
+ 18153 20249
= 32867 32868
spec 23080 18136 23081
spec 32869 18249 32870
subst 32587 32589 32301 32866 32871
refl 32583
law 32873
subst 32586 32582 32301 32872 32874
spec 23180 18250 23186
subst 32283 32583 32302 32875 32876
subst 32283 32302 32013 32581 32877
refl 32279
law 32879
subst 32282 32278 32013 32878 32880
+ 18319 1
+ 18315 23178
= 32882 32883
+ 23563 5
+ 32885 1
= 32886 23564
all 32887
spec 23 18170 1796
spec 32888 18251 32889
spec 32884 18250 32890
subst 31996 32279 32014 32881 32891
subst 31996 32014 31719 32277 32892
refl 31992
law 32894
subst 31995 31991 31719 32893 32895
+ 18320 1
+ 18314 32882
= 32897 32898
+ 31838 5
+ 32900 1
= 32901 31839
all 32902
spec 23 18169 1796
spec 32903 18252 32904
spec 32899 18250 32905
subst 31702 31992 31720 32896 32906
subst 31702 31720 31464 31990 32907
refl 31698
law 32909
subst 31701 31697 31464 32908 32910
+ 18321 1
+ 18313 32897
= 32912 32913
spec 23199 18253 23200
spec 32914 18250 32915
subst 31449 31698 31465 32911 32916
subst 31449 31465 31211 31696 32917
refl 31445
law 32919
subst 31448 31444 31211 32918 32920
+ 18322 1
+ 18312 32912
= 32922 32923
spec 23214 18254 23215
spec 32924 18250 32925
subst 31196 31445 31212 32921 32926
subst 31196 31212 30969 31443 32927
refl 31192
law 32929
subst 31195 31191 30969 32928 32930
+ 18323 1
+ 18172 32922
= 32932 32933
+ 18316 5
+ 32935 1
= 32936 31067
all 32937
spec 23 18163 1796
spec 32938 18255 32939
spec 32934 18250 32940
subst 30955 31192 30970 32931 32941
subst 30955 30970 30765 31190 32942
refl 30951
law 32944
subst 30954 30950 30765 32943 32945
+ 18324 1
+ 18171 32932
= 32947 32948
spec 23618 18256 23619
spec 32949 18250 32950
subst 30753 30951 30766 32946 32951
subst 30753 30766 30579 30949 32952
refl 30749
law 32954
subst 30752 30748 30579 32953 32955
+ 18325 1
+ 18311 32947
= 32957 32958
spec 23633 18257 23634
spec 32959 18250 32960
subst 30568 30749 30580 32956 32961
subst 30568 30580 30389 30747 32962
refl 30564
law 32964
subst 30567 30563 30389 32963 32965
+ 18326 1
+ 18166 32957
= 32967 32968
+ 18313 5
+ 32970 1
= 32971 30466
all 32972
spec 23 18157 1796
spec 32973 18258 32974
spec 32969 18250 32975
subst 30378 30564 30390 32966 32976
subst 30378 30390 30236 30562 32977
refl 30374
law 32979
subst 30377 30373 30236 32978 32980
+ 18327 1
+ 18165 32967
= 32982 32983
spec 23229 18259 23230
spec 32984 18250 32985
subst 30227 30374 30237 32981 32986
subst 30227 30237 30080 30372 32987
refl 30223
law 32989
subst 30226 30222 30080 32988 32990
+ 18328 1
+ 18164 32982
= 32992 32993
+ 18175 5
+ 32995 1
= 32996 30143
all 32997
spec 23 18153 1796
spec 32998 18260 32999
spec 32994 18250 33000
subst 30071 30223 30081 32991 33001
subst 30071 30081 29945 30221 33002
refl 30067
law 33004
subst 30070 30066 29945 33003 33005
+ 18329 1
+ 18310 32992
= 33007 33008
spec 23244 18261 23245
spec 33009 18250 33010
subst 29937 30067 29946 33006 33011
subst 29937 29946 29843 30065 33012
refl 29933
law 33014
subst 29936 29932 29843 33013 33015
+ 18330 1
+ 18163 33007
= 33017 33018
spec 23648 18262 23649
spec 33019 18250 33020
subst 29837 29933 29844 33016 33021
subst 29837 29844 29736 29931 33022
refl 29833
law 33024
subst 29836 29832 29736 33023 33025
+ 18331 1
+ 18309 33017
= 33027 33028
+ 29778 5
+ 33030 1
= 33031 29779
all 33032
spec 23 18147 1796
spec 33033 18263 33034
spec 33029 18250 33035
subst 29730 29833 29737 33026 33036
subst 29730 29737 29668 29831 33037
refl 29726
law 33039
subst 29729 29725 29668 33038 33040
+ 18332 1
+ 18159 33027
= 33042 33043
spec 23663 18264 23664
spec 33044 18250 33045
subst 29664 29726 29669 33041 33046
subst 29664 29669 29602 29724 33047
refl 29660
law 33049
subst 29663 29659 29602 33048 33050
+ 18333 1
+ 18308 33042
= 33052 33053
spec 23259 18265 23260
spec 33054 18250 33055
subst 29598 29660 29603 33051 33056
subst 29598 29603 29568 29658 33057
refl 29594
law 33059
subst 29597 29593 29568 33058 33060
+ 18334 1
+ 18157 33052
= 33062 33063
spec 23678 18266 23679
spec 33064 18250 33065
subst 29566 29594 29569 33061 33066
subst 29566 29569 29554 29592 33067
refl 29562
law 33069
subst 29565 29561 29554 33068 33070
+ 18335 1
+ 18155 33062
= 33072 33073
spec 23274 18267 23275
spec 33074 18250 33075
subst 29553 29562 29555 33071 33076
subst 29553 29555 29536 29560 33077
refl 29549
law 33079
subst 29552 29548 29536 33078 33080
+ 18336 1
+ 18154 33072
= 33082 33083
+ 18165 5
+ 33085 1
= 33086 29541
all 33087
spec 23 18137 1796
spec 33088 18268 33089
spec 33084 18250 33090
subst 29535 29549 29537 33081 33091
subst 29535 29537 18214 29547 33092
+ 18269 542
+ 18336 18133
= 33095 33082
= 18133 1
+ 18155 28621
+ 18150 33098
+ 18142 33099
+ 18139 33100
+ 18168 18171
+ 18162 33102
+ 18161 33103
+ 18159 33104
+ 18156 33105
+ 18152 33106
+ 18149 33107
+ 18146 33108
+ 18145 33109
+ 18141 33110
+ 18136 33111
+ 33101 33112
+ 18279 28626
+ 18277 33114
+ 18273 33115
+ 18271 33116
+ 18285 18286
+ 18283 33118
+ 18282 33119
+ 18281 33120
+ 18280 33121
+ 18278 33122
+ 18276 33123
+ 18275 33124
+ 18274 33125
+ 18272 33126
+ 18153 33127
+ 33117 33128
= 33129 1
+ 18136 18248
+ 18139 33131
+ 18271 18343
+ 18153 18396
= 33133 33134
spec 18404 18136 18405
spec 33135 18248 33136
+ 33100 33112
+ 18139 33138
+ 33116 33128
+ 18271 33140
= 33141 18396
= 33140 1
+ 18141 18246
+ 18136 33144
+ 18142 33145
+ 18272 18303
+ 18153 33147
+ 18273 33148
= 33149 1
+ 18142 33144
+ 18136 33151
+ 18273 33147
+ 18153 33153
= 33154 18343
+ 18273 18445
+ 18272 18501
= 33156 33157
spec 18509 18141 18510
spec 33158 18246 33159
refl 33152
law 33161
subst 33155 33151 18248 33160 33162
+ 18273 18343
+ 18153 18501
= 33164 33165
spec 18509 18136 18510
spec 33166 33144 33167
subst 33150 33152 33131 33163 33168
+ 33099 33112
+ 18142 33170
+ 33115 33128
+ 18273 33172
= 33173 18501
= 33172 1
+ 18149 18242
+ 18146 33176
+ 18145 33177
+ 18141 33178
+ 18136 33179
+ 18150 33180
+ 18276 18299
+ 18275 33182
+ 18274 33183
+ 18272 33184
+ 18153 33185
+ 18277 33186
= 33187 1
+ 18150 33179
+ 18136 33189
+ 18277 33185
+ 18153 33191
= 33192 18343
= 33191 1
+ 18150 33178
+ 18141 33195
+ 18277 33184
+ 18272 33197
= 33198 18445
= 33197 1
+ 18150 33177
+ 18145 33201
+ 18277 33183
+ 18274 33203
= 33204 18576
= 33203 1
+ 18150 33176
+ 18146 33207
+ 18277 33182
+ 18275 33209
= 33210 18667
+ 18277 18776
+ 18276 18900
= 33212 33213
spec 18908 18149 18909
spec 33214 18242 33215
refl 33208
law 33217
subst 33211 33207 18244 33216 33218
spec 26752 33176 26753
subst 33206 33208 18245 33219 33220
refl 33202
law 33222
subst 33205 33201 18245 33221 33223
spec 26760 33177 26761
subst 33200 33202 18246 33224 33225
refl 33196
law 33227
subst 33199 33195 18246 33226 33228
spec 26778 33178 26779
subst 33194 33196 33144 33229 33230
refl 33190
law 33232
subst 33193 33189 33144 33231 33233
spec 26796 33179 26797
subst 33188 33190 33145 33234 33235
+ 33098 33112
+ 18150 33237
+ 33114 33128
+ 18277 33239
= 33240 18900
= 33239 1
+ 18152 18240
+ 18149 33243
+ 18146 33244
+ 18145 33245
+ 18141 33246
+ 18136 33247
+ 18155 33248
+ 18278 18297
+ 18276 33250
+ 18275 33251
+ 18274 33252
+ 18272 33253
+ 18153 33254
+ 18279 33255
= 33256 1
+ 18155 33247
+ 18136 33258
+ 18279 33254
+ 18153 33260
= 33261 18343
= 33260 1
+ 18155 33246
+ 18141 33264
+ 18279 33253
+ 18272 33266
= 33267 18445
= 33266 1
+ 18155 33245
+ 18145 33270
+ 18279 33252
+ 18274 33272
= 33273 18576
= 33272 1
+ 18155 33244
+ 18146 33276
+ 18279 33251
+ 18275 33278
= 33279 18667
= 33278 1
+ 18155 33243
+ 18149 33282
+ 18279 33250
+ 18276 33284
= 33285 18776
+ 18279 19034
+ 18278 19193
= 33287 33288
spec 19201 18152 19202
spec 33289 18240 33290
refl 33283
law 33292
subst 33286 33282 18242 33291 33293
+ 18279 18776
+ 18276 19193
= 33295 33296
spec 19201 18149 19202
spec 33297 33243 33298
subst 33281 33283 33176 33294 33299
refl 33277
law 33301
subst 33280 33276 33176 33300 33302
spec 26952 33244 26953
subst 33275 33277 33177 33303 33304
refl 33271
law 33306
subst 33274 33270 33177 33305 33307
spec 26960 33245 26961
subst 33269 33271 33178 33308 33309
refl 33265
law 33311
subst 33268 33264 33178 33310 33312
spec 26978 33246 26979
subst 33263 33265 33179 33313 33314
refl 33259
law 33316
subst 33262 33258 33179 33315 33317
spec 26996 33247 26997
subst 33257 33259 33180 33318 33319
+ 28621 33112
+ 18155 33321
+ 28626 33128
+ 18279 33323
= 33324 19193
= 33323 1
+ 18162 18235
+ 18161 33327
+ 18159 33328
+ 18156 33329
+ 18152 33330
+ 18149 33331
+ 18146 33332
+ 18145 33333
+ 18141 33334
+ 18136 33335
+ 18164 33336
+ 18283 18292
+ 18282 33338
+ 18281 33339
+ 18280 33340
+ 18278 33341
+ 18276 33342
+ 18275 33343
+ 18274 33344
+ 18272 33345
+ 18153 33346
+ 18175 33347
= 33348 1
+ 18164 33335
+ 18136 33350
+ 18175 33346
+ 18153 33352
= 33353 18343
= 33352 1
+ 18164 33334
+ 18141 33356
+ 18175 33345
+ 18272 33358
= 33359 18445
= 33358 1
+ 18164 33333
+ 18145 33362
+ 18175 33344
+ 18274 33364
= 33365 18576
= 33364 1
+ 18164 33332
+ 18146 33368
+ 18175 33343
+ 18275 33370
= 33371 18667
= 33370 1
+ 18164 33331
+ 18149 33374
+ 18175 33342
+ 18276 33376
= 33377 18776
= 33376 1
+ 18164 33330
+ 18152 33380
+ 18175 33341
+ 18278 33382
= 33383 19034
= 33382 1
+ 18164 33329
+ 18156 33386
+ 18175 33340
+ 18280 33388
= 33389 19369
= 33388 1
+ 18164 33328
+ 18159 33392
+ 18175 33339
+ 18281 33394
= 33395 19563
= 33394 1
+ 18164 33327
+ 18161 33398
+ 18175 33338
+ 18282 33400
= 33401 19782
+ 18175 20009
+ 18283 20245
= 33403 33404
spec 20252 18162 20253
spec 33405 18235 33406
refl 33399
law 33408
subst 33402 33398 18237 33407 33409
+ 18175 19782
+ 18282 20245
= 33411 33412
spec 20252 18161 20253
spec 33413 33327 33414
subst 33397 33399 18238 33410 33415
refl 33393
law 33417
subst 33396 33392 18238 33416 33418
spec 25463 33328 25464
subst 33391 33393 18239 33419 33420
refl 33387
law 33422
subst 33390 33386 18239 33421 33423
spec 25471 33329 25472
subst 33385 33387 18240 33424 33425
refl 33381
law 33427
subst 33384 33380 18240 33426 33428
spec 25489 33330 25490
subst 33379 33381 33243 33429 33430
refl 33375
law 33432
subst 33378 33374 33243 33431 33433
spec 25507 33331 25508
subst 33373 33375 33244 33434 33435
refl 33369
law 33437
subst 33372 33368 33244 33436 33438
spec 25516 33332 25517
subst 33367 33369 33245 33439 33440
refl 33363
law 33442
subst 33366 33362 33245 33441 33443
spec 25525 33333 25526
subst 33361 33363 33246 33444 33445
refl 33357
law 33447
subst 33360 33356 33246 33446 33448
spec 25543 33334 25544
subst 33355 33357 33247 33449 33450
refl 33351
law 33452
subst 33354 33350 33247 33451 33453
spec 25561 33335 25562
subst 33349 33351 33248 33454 33455
+ 28620 33112
+ 18164 33457
+ 28625 33128
+ 18175 33459
= 33460 20245
= 33459 1
+ 18162 18234
+ 18161 33463
+ 18159 33464
+ 18156 33465
+ 18152 33466
+ 18149 33467
+ 18146 33468
+ 18145 33469
+ 18141 33470
+ 18136 33471
+ 18167 33472
+ 18283 18291
+ 18282 33474
+ 18281 33475
+ 18280 33476
+ 18278 33477
+ 18276 33478
+ 18275 33479
+ 18274 33480
+ 18272 33481
+ 18153 33482
+ 18284 33483
= 33484 1
+ 18167 33471
+ 18136 33486
+ 18284 33482
+ 18153 33488
= 33489 18343
= 33488 1
+ 18167 33470
+ 18141 33492
+ 18284 33481
+ 18272 33494
= 33495 18445
= 33494 1
+ 18167 33469
+ 18145 33498
+ 18284 33480
+ 18274 33500
= 33501 18576
= 33500 1
+ 18167 33468
+ 18146 33504
+ 18284 33479
+ 18275 33506
= 33507 18667
= 33506 1
+ 18167 33467
+ 18149 33510
+ 18284 33478
+ 18276 33512
= 33513 18776
= 33512 1
+ 18167 33466
+ 18152 33516
+ 18284 33477
+ 18278 33518
= 33519 19034
= 33518 1
+ 18167 33465
+ 18156 33522
+ 18284 33476
+ 18280 33524
= 33525 19369
= 33524 1
+ 18167 33464
+ 18159 33528
+ 18284 33475
+ 18281 33530
= 33531 19563
= 33530 1
+ 18167 33463
+ 18161 33534
+ 18284 33474
+ 18282 33536
= 33537 19782
+ 18284 20009
+ 18283 20506
= 33539 33540
spec 20514 18162 20515
spec 33541 18234 33542
refl 33535
law 33544
subst 33538 33534 33327 33543 33545
+ 18284 19782
+ 18282 20506
= 33547 33548
spec 20514 18161 20515
spec 33549 33463 33550
subst 33533 33535 33328 33546 33551
refl 33529
law 33553
subst 33532 33528 33328 33552 33554
spec 25665 33464 25666
subst 33527 33529 33329 33555 33556
refl 33523
law 33558
subst 33526 33522 33329 33557 33559
spec 25673 33465 25674
subst 33521 33523 33330 33560 33561
refl 33517
law 33563
subst 33520 33516 33330 33562 33564
spec 25691 33466 25692
subst 33515 33517 33331 33565 33566
refl 33511
law 33568
subst 33514 33510 33331 33567 33569
spec 25709 33467 25710
subst 33509 33511 33332 33570 33571
refl 33505
law 33573
subst 33508 33504 33332 33572 33574
spec 25718 33468 25719
subst 33503 33505 33333 33575 33576
refl 33499
law 33578
subst 33502 33498 33333 33577 33579
spec 25727 33469 25728
subst 33497 33499 33334 33580 33581
refl 33493
law 33583
subst 33496 33492 33334 33582 33584
spec 25745 33470 25746
subst 33491 33493 33335 33585 33586
refl 33487
law 33588
subst 33490 33486 33335 33587 33589
spec 25763 33471 25764
subst 33485 33487 33336 33590 33591
+ 18232 33112
+ 18167 33593
+ 18289 33128
+ 18284 33595
= 33596 20506
= 33595 1
+ 18171 18174
+ 18168 33599
+ 18162 33600
+ 18161 33601
+ 18159 33602
+ 18156 33603
+ 18152 33604
+ 18149 33605
+ 18146 33606
+ 18145 33607
+ 18141 33608
+ 18136 33609
+ 18173 33610
+ 18286 18288
+ 18285 33612
+ 18283 33613
+ 18282 33614
+ 18281 33615
+ 18280 33616
+ 18278 33617
+ 18276 33618
+ 18275 33619
+ 18274 33620
+ 18272 33621
+ 18153 33622
+ 18287 33623
= 33624 1
+ 18173 33609
+ 18136 33626
+ 18287 33622
+ 18153 33628
= 33629 18343
= 33628 1
+ 18173 33608
+ 18141 33632
+ 18287 33621
+ 18272 33634
= 33635 18445
= 33634 1
+ 18173 33607
+ 18145 33638
+ 18287 33620
+ 18274 33640
= 33641 18576
= 33640 1
+ 18173 33606
+ 18146 33644
+ 18287 33619
+ 18275 33646
= 33647 18667
= 33646 1
+ 18173 33605
+ 18149 33650
+ 18287 33618
+ 18276 33652
= 33653 18776
= 33652 1
+ 18173 33604
+ 18152 33656
+ 18287 33617
+ 18278 33658
= 33659 19034
= 33658 1
+ 18173 33603
+ 18156 33662
+ 18287 33616
+ 18280 33664
= 33665 19369
= 33664 1
+ 18173 33602
+ 18159 33668
+ 18287 33615
+ 18281 33670
= 33671 19563
= 33670 1
+ 18173 33601
+ 18161 33674
+ 18287 33614
+ 18282 33676
= 33677 19782
= 33676 1
+ 18173 33600
+ 18162 33680
+ 18287 33613
+ 18283 33682
= 33683 20009
= 33682 1
+ 18173 33599
+ 18168 33686
+ 18287 33612
+ 18285 33688
= 33689 20784
+ 18287 21080
+ 18286 21401
= 33691 33692
spec 21409 18171 21410
spec 33693 18174 33694
refl 33687
law 33696
subst 33690 33686 18233 33695 33697
+ 18287 20784
+ 18285 21401
= 33699 33700
spec 21409 18168 21410
spec 33701 33599 33702
subst 33685 33687 18234 33698 33703
refl 33681
law 33705
subst 33684 33680 18234 33704 33706
spec 28733 33600 28734
subst 33679 33681 33463 33707 33708
refl 33675
law 33710
subst 33678 33674 33463 33709 33711
spec 28742 33601 28743
subst 33673 33675 33464 33712 33713
refl 33669
law 33715
subst 33672 33668 33464 33714 33716
spec 26271 33602 26272
subst 33667 33669 33465 33717 33718
refl 33663
law 33720
subst 33666 33662 33465 33719 33721
spec 26279 33603 26280
subst 33661 33663 33466 33722 33723
refl 33657
law 33725
subst 33660 33656 33466 33724 33726
spec 26297 33604 26298
subst 33655 33657 33467 33727 33728
refl 33651
law 33730
subst 33654 33650 33467 33729 33731
spec 26315 33605 26316
subst 33649 33651 33468 33732 33733
refl 33645
law 33735
subst 33648 33644 33468 33734 33736
spec 26324 33606 26325
subst 33643 33645 33469 33737 33738
refl 33639
law 33740
subst 33642 33638 33469 33739 33741
spec 26333 33607 26334
subst 33637 33639 33470 33742 33743
refl 33633
law 33745
subst 33636 33632 33470 33744 33746
spec 26351 33608 26352
subst 33631 33633 33471 33747 33748
refl 33627
law 33750
subst 33630 33626 33471 33749 33751
spec 26369 33609 26370
subst 33625 33627 33472 33752 33753
+ 18174 33112
+ 18173 33755
+ 18288 33128
+ 18287 33757
= 33758 21401
= 33757 1
+ 18174 33111
+ 18136 33761
+ 18288 33127
+ 18153 33763
= 33764 18343
= 33763 1
+ 18174 33110
+ 18141 33767
+ 18288 33126
+ 18272 33769
= 33770 18445
= 33769 1
+ 18174 33109
+ 18145 33773
+ 18288 33125
+ 18274 33775
= 33776 18576
= 33775 1
+ 18174 33108
+ 18146 33779
+ 18288 33124
+ 18275 33781
= 33782 18667
= 33781 1
+ 18174 33107
+ 18149 33785
+ 18288 33123
+ 18276 33787
= 33788 18776
= 33787 1
+ 18174 33106
+ 18152 33791
+ 18288 33122
+ 18278 33793
= 33794 19034
= 33793 1
+ 18174 33105
+ 18156 33797
+ 18288 33121
+ 18280 33799
= 33800 19369
= 33799 1
+ 18174 33104
+ 18159 33803
+ 18288 33120
+ 18281 33805
= 33806 19563
= 33805 1
+ 18174 33103
+ 18161 33809
+ 18288 33119
+ 18282 33811
= 33812 19782
= 33811 1
+ 18174 33102
+ 18162 33815
+ 18288 33118
+ 18283 33817
= 33818 20009
= 33817 1
+ 18174 18171
+ 18168 33821
+ 18288 18286
+ 18285 33823
= 33824 20784
spec 26445 18171 26446
refl 33822
law 33827
subst 33825 33821 33599 33826 33828
+ 18288 20784
+ 18285 21689
= 33830 33831
spec 21697 18168 21698
spec 33832 18171 33833
subst 33820 33822 33600 33829 33834
refl 33816
law 33836
subst 33819 33815 33600 33835 33837
spec 28784 33102 28785
subst 33814 33816 33601 33838 33839
refl 33810
law 33841
subst 33813 33809 33601 33840 33842
spec 28793 33103 28794
subst 33808 33810 33602 33843 33844
refl 33804
law 33846
subst 33807 33803 33602 33845 33847
+ 18288 19563
+ 18281 21689
= 33849 33850
spec 21697 18159 21698
spec 33851 33104 33852
subst 33802 33804 33603 33848 33853
refl 33798
law 33855
subst 33801 33797 33603 33854 33856
spec 26453 33105 26454
subst 33796 33798 33604 33857 33858
refl 33792
law 33860
subst 33795 33791 33604 33859 33861
spec 26471 33106 26472
subst 33790 33792 33605 33862 33863
refl 33786
law 33865
subst 33789 33785 33605 33864 33866
spec 26489 33107 26490
subst 33784 33786 33606 33867 33868
refl 33780
law 33870
subst 33783 33779 33606 33869 33871
spec 26498 33108 26499
subst 33778 33780 33607 33872 33873
refl 33774
law 33875
subst 33777 33773 33607 33874 33876
spec 26507 33109 26508
subst 33772 33774 33608 33877 33878
refl 33768
law 33880
subst 33771 33767 33608 33879 33881
spec 26525 33110 26526
subst 33766 33768 33609 33882 33883
refl 33762
law 33885
subst 33765 33761 33609 33884 33886
spec 26543 33111 26544
subst 33760 33762 33610 33887 33888
refl 33756
law 33890
subst 33759 33755 33610 33889 33891
spec 21868 33112 21874
subst 33598 33756 33611 33892 33893
subst 33598 33611 33472 33754 33894
refl 33594
law 33896
subst 33597 33593 33472 33895 33897
+ 28625 1
+ 18284 21866
= 33899 33900
spec 21917 18232 21918
spec 33901 33112 33902
subst 33462 33594 33473 33898 33903
subst 33462 33473 33336 33592 33904
refl 33458
law 33906
subst 33461 33457 33336 33905 33907
+ 28626 1
+ 18175 33899
= 33909 33910
spec 21932 28620 21933
spec 33911 33112 33912
subst 33326 33458 33337 33908 33913
subst 33326 33337 33248 33456 33914
refl 33322
law 33916
subst 33325 33321 33248 33915 33917
+ 33114 1
+ 18279 33909
= 33919 33920
spec 22007 28621 22008
spec 33921 33112 33922
subst 33242 33322 33249 33918 33923
subst 33242 33249 33180 33320 33924
refl 33238
law 33926
subst 33241 33237 33180 33925 33927
+ 33115 1
+ 18277 33919
= 33929 33930
spec 22037 33098 22038
spec 33931 33112 33932
subst 33175 33238 33181 33928 33933
subst 33175 33181 33145 33236 33934
refl 33171
law 33936
subst 33174 33170 33145 33935 33937
+ 33116 1
+ 18273 33929
= 33939 33940
spec 22097 33099 22098
spec 33941 33112 33942
subst 33143 33171 33146 33938 33943
subst 33143 33146 33131 33169 33944
refl 33139
law 33946
subst 33142 33138 33131 33945 33947
+ 33117 1
+ 18271 33939
= 33949 33950
spec 22127 33100 22128
spec 33951 33112 33952
subst 33130 33139 33132 33948 33953
subst 33130 33132 18250 33137 33954
+ 33101 541
+ 33117 18132
= 33957 33949
= 18132 1
+ 18161 18171
+ 18159 33960
+ 18149 33961
+ 18145 33962
+ 18141 33963
+ 18162 18168
+ 18156 33965
+ 18152 33966
+ 18146 33967
+ 18136 33968
+ 33964 33969
+ 18282 18286
+ 18281 33971
+ 18276 33972
+ 18274 33973
+ 18272 33974
+ 18283 18285
+ 18280 33976
+ 18278 33977
+ 18275 33978
+ 18153 33979
+ 33975 33980
= 33981 1
+ 18136 33110
+ 18141 33983
+ 18272 18343
+ 18153 18445
= 33985 33986
spec 18452 18136 18453
spec 33987 33110 33988
+ 33963 33969
+ 18141 33990
+ 33974 33980
+ 18272 33992
= 33993 18445
= 33992 1
+ 18136 33109
+ 18145 33996
+ 18274 18343
+ 18153 18576
= 33998 33999
spec 18584 18136 18585
spec 34000 33109 34001
+ 33962 33969
+ 18145 34003
+ 33973 33980
+ 18274 34005
= 34006 18576
= 34005 1
+ 18146 33107
+ 18136 34009
+ 18149 34010
+ 18275 33123
+ 18153 34012
+ 18276 34013
= 34014 1
+ 18149 34009
+ 18136 34016
+ 18276 34012
+ 18153 34018
= 34019 18343
spec 26652 33107 26653
refl 34017
law 34022
subst 34020 34016 33109 34021 34023
spec 26696 34009 26697
subst 34015 34017 33996 34024 34025
+ 33961 33969
+ 18149 34027
+ 33972 33980
+ 18276 34029
= 34030 18776
= 34029 1
+ 18156 33104
+ 18152 34033
+ 18146 34034
+ 18136 34035
+ 18159 34036
+ 18280 33120
+ 18278 34038
+ 18275 34039
+ 18153 34040
+ 18281 34041
= 34042 1
+ 18159 34035
+ 18136 34044
+ 18281 34040
+ 18153 34046
= 34047 18343
= 34046 1
+ 18159 34034
+ 18146 34050
+ 18281 34039
+ 18275 34052
= 34053 18667
= 34052 1
+ 18159 34033
+ 18152 34056
+ 18281 34038
+ 18278 34058
= 34059 19034
+ 18281 19369
= 34061 27188
spec 19571 18156 19572
spec 34062 33104 34063
refl 34057
law 34065
subst 34060 34056 33106 34064 34066
+ 18281 19034
+ 18278 19563
= 34068 34069
spec 19571 18152 19572
spec 34070 34033 34071
subst 34055 34057 33107 34067 34072
refl 34051
law 34074
subst 34054 34050 33107 34073 34075
+ 18281 18667
+ 18275 19563
= 34077 34078
spec 19571 18146 19572
spec 34079 34034 34080
subst 34049 34051 34009 34076 34081
refl 34045
law 34083
subst 34048 34044 34009 34082 34084
spec 27180 34035 27181
subst 34043 34045 34010 34085 34086
+ 33960 33969
+ 18159 34088
+ 33971 33980
+ 18281 34090
= 34091 19563
= 34090 1
+ 18156 33103
+ 18152 34094
+ 18146 34095
+ 18136 34096
+ 18161 34097
+ 18280 33119
+ 18278 34099
+ 18275 34100
+ 18153 34101
+ 18282 34102
= 34103 1
+ 18161 34096
+ 18136 34105
+ 18282 34101
+ 18153 34107
= 34108 18343
= 34107 1
+ 18161 34095
+ 18146 34111
+ 18282 34100
+ 18275 34113
= 34114 18667
= 34113 1
+ 18161 34094
+ 18152 34117
+ 18282 34099
+ 18278 34119
= 34120 19034
spec 25067 33103 25068
refl 34118
law 34123
subst 34121 34117 34033 34122 34124
spec 25085 34094 25086
subst 34116 34118 34034 34125 34126
refl 34112
law 34128
subst 34115 34111 34034 34127 34129
spec 25112 34095 25113
subst 34110 34112 34035 34130 34131
refl 34106
law 34133
subst 34109 34105 34035 34132 34134
spec 25157 34096 25158
subst 34104 34106 34036 34135 34136
+ 18171 33969
+ 18161 34138
+ 18286 33980
+ 18282 34140
= 34141 19782
= 34140 1
+ 18171 33968
+ 18136 34144
+ 18286 33979
+ 18153 34146
= 34147 18343
= 34146 1
+ 18171 33967
+ 18146 34150
+ 18286 33978
+ 18275 34152
= 34153 18667
= 34152 1
+ 18171 33966
+ 18152 34156
+ 18286 33977
+ 18278 34158
= 34159 19034
= 34158 1
+ 18171 33965
+ 18156 34162
+ 18286 33976
+ 18280 34164
= 34165 19369
= 34164 1
+ 18171 18168
+ 18162 34168
+ 18286 18285
+ 18283 34170
= 34171 20009
+ 1 18286
= 21080 34173
spec 15 18171 1796
spec 34174 18168 34175
refl 34169
law 34177
subst 34172 34168 33102 34176 34178
spec 28667 18168 28668
subst 34167 34169 33103 34179 34180
refl 34163
law 34182
subst 34166 34162 33103 34181 34183
spec 26077 33965 26078
subst 34161 34163 34094 34184 34185
refl 34157
law 34187
subst 34160 34156 34094 34186 34188
spec 26095 33966 26096
subst 34155 34157 34095 34189 34190
refl 34151
law 34192
subst 34154 34150 34095 34191 34193
spec 26122 33967 26123
subst 34149 34151 34096 34194 34195
refl 34145
law 34197
subst 34148 34144 34096 34196 34198
spec 26167 33968 26168
subst 34143 34145 34097 34199 34200
refl 34139
law 34202
subst 34142 34138 34097 34201 34203
+ 33971 1
= 34205 28675
spec 21962 18171 21963
spec 34206 33969 34207
subst 34093 34139 34098 34204 34208
subst 34093 34098 34036 34137 34209
refl 34089
law 34211
subst 34092 34088 34036 34210 34212
+ 33972 1
+ 18281 34205
= 34214 34215
spec 21977 33960 21978
spec 34216 33969 34217
subst 34032 34089 34037 34213 34218
subst 34032 34037 34010 34087 34219
refl 34028
law 34221
subst 34031 34027 34010 34220 34222
+ 33973 1
+ 18276 34214
= 34224 34225
spec 22052 33961 22053
spec 34226 33969 34227
subst 34008 34028 34011 34223 34228
subst 34008 34011 33996 34026 34229
refl 34004
law 34231
subst 34007 34003 33996 34230 34232
+ 33974 1
+ 18274 34224
= 34234 34235
spec 22082 33962 22083
spec 34236 33969 34237
subst 33995 34004 33997 34233 34238
subst 33995 33997 33983 34002 34239
refl 33991
law 34241
subst 33994 33990 33983 34240 34242
+ 33975 1
+ 18272 34234
= 34244 34245
spec 22112 33963 22113
spec 34246 33969 34247
subst 33982 33991 33984 34243 34248
subst 33982 33984 33112 33989 34249
+ 33964 540
+ 33975 18131
= 34252 34244
= 18131 1
* 103 8049
* 101 8062
= 34256 1
* 103 7247
* 103 8048
+ 34258 34259
* 101 8061
+ 23713 34261
= 34262 1
+ 18136 34259
+ 18153 34261
= 34265 18343
= 34261 1
* 103 7606
* 103 8047
+ 34268 34269
* 101 802
* 101 8060
+ 34271 34272
= 34273 1
+ 18146 34269
+ 18275 34272
= 34276 18667
= 34272 1
* 103 7250
* 103 8046
+ 34279 34280
* 101 7251
* 101 8059
+ 34282 34283
= 34284 1
+ 18152 34280
+ 18278 34283
= 34287 19034
= 34283 1
* 103 7278
* 103 8045
+ 34290 34291
* 101 7252
* 101 8058
+ 34293 34294
= 34295 1
+ 18156 34291
+ 18280 34294
= 34298 19369
= 34294 1
* 103 7279
* 103 8016
+ 34301 34302
* 101 7253
* 101 8057
+ 34304 34305
= 34306 1
+ 18162 34302
+ 18283 34305
= 34309 20009
= 34305 1
* 78 505
* 77 504
= 34313 289
refl 34312
law 34315
subst 34314 505 1310 24124 34316
* 825 77
spec 24093 77 24094
* 680 77
* 497 75
= 34321 7248
refl 34320
law 34323
subst 34322 680 825 24099 34324
= 1 34321
spec 24106 77 24109
subst 34326 34320 34302 34327 34324
subst 34311 34320 34318 34325 34328
subst 34311 34318 34312 34319 34329
subst 34311 34312 18168 34317 34330
refl 34308
law 34332
subst 34310 34302 18168 34331 34333
+ 1 34305
= 34306 34335
= 34304 1
* 17 496
* 78 514
= 34339 291
refl 34338
law 34341
subst 34340 496 1301 24086 34342
* 816 75
spec 24131 75 24132
* 698 75
* 697 95
= 34347 7578
refl 34346
law 34349
subst 34348 698 816 24137 34350
= 1 34347
spec 24144 75 24145
subst 34352 34346 34301 34353 34350
subst 34337 34346 34344 34351 34354
subst 34337 34344 34338 34345 34355
subst 34337 34338 18162 34343 34356
refl 34303
law 34358
subst 34336 34301 18162 34357 34359
subst 34307 34308 33965 34334 34360
* 101 7317
+ 34304 664
= 34362 34363
spec 24161 7279 24162
spec 34364 8016 34365
subst 34300 34303 33965 34361 34366
refl 34297
law 34368
subst 34299 34291 33965 34367 34369
+ 1 34294
= 34295 34371
= 34293 1
* 5 523
* 17 522
= 34375 57
refl 34374
law 34377
subst 34376 523 1317 24255 34378
* 802 95
spec 24182 95 24183
* 663 95
* 681 98
= 34383 7606
refl 34382
law 34385
subst 34384 663 802 24188 34386
= 1 34383
spec 24195 95 24196
subst 34388 34382 34290 34389 34386
subst 34373 34382 34380 34387 34390
subst 34373 34380 34374 34381 34391
subst 34373 34374 18156 34379 34392
refl 34292
law 34394
subst 34372 34290 18156 34393 34395
subst 34296 34297 33966 34370 34396
* 101 7297
+ 34293 664
= 34398 34399
spec 24161 7278 24162
spec 34400 8045 34401
subst 34289 34292 33966 34397 34402
refl 34286
law 34404
subst 34288 34280 33966 34403 34405
+ 1 34283
= 34284 34407
= 34282 1
* 5 496
* 17 514
= 34411 57
refl 34410
law 34413
subst 34412 496 1301 24086 34414
* 802 75
spec 24182 75 24183
* 663 75
* 681 95
= 34419 7578
refl 34418
law 34421
subst 34420 663 802 24188 34422
= 1 34419
spec 24195 75 24196
subst 34424 34418 34279 34425 34422
subst 34409 34418 34416 34423 34426
subst 34409 34416 34410 34417 34427
subst 34409 34410 18152 34415 34428
refl 34281
law 34430
subst 34408 34279 18152 34429 34431
subst 34285 34286 33967 34406 34432
* 101 7344
+ 34282 664
= 34434 34435
spec 24161 7250 24162
spec 34436 8046 34437
subst 34278 34281 33967 34433 34438
refl 34275
law 34440
subst 34277 34269 33967 34439 34441
+ 1 34272
= 34273 34443
= 34271 1
* 1 513
* 5 763
= 34447 46
refl 34446
law 34449
subst 34448 513 1327 24175 34450
* 810 98
spec 24262 98 24263
* 649 98
* 648 103
= 34455 810
refl 34454
law 34457
subst 34456 649 810 24268 34458
= 1 34455
spec 24275 98 24276
subst 34460 34454 34268 34461 34458
subst 34445 34454 34452 34459 34462
subst 34445 34452 34446 34453 34463
subst 34445 34446 18146 34451 34464
refl 34270
law 34466
subst 34444 34268 18146 34465 34467
subst 34274 34275 33968 34442 34468
* 101 8112
+ 34271 664
= 34470 34471
spec 24161 7606 24162
spec 34472 8047 34473
subst 34267 34270 33968 34469 34474
refl 34264
law 34476
subst 34266 34259 33968 34475 34477
+ 1 34261
= 34262 34479
= 23713 1
* 1 505
= 23901 46
refl 34482
law 34484
subst 34483 505 1310 24124 34485
* 810 77
spec 24262 77 24263
* 649 77
= 23909 7248
refl 34489
law 34491
subst 34490 649 810 24268 34492
= 1 23909
spec 24275 77 24276
subst 34494 34489 34258 34495 34492
subst 34481 34489 34487 34493 34496
subst 34481 34487 34482 34488 34497
subst 34481 34482 18136 34486 34498
refl 34260
law 34500
subst 34480 34258 18136 34499 34501
subst 34263 34264 33969 34478 34502
* 101 7291
+ 23713 664
= 34504 34505
spec 24161 7247 24162
spec 34506 8048 34507
subst 34257 34260 33969 34503 34508
= 18131 664
refl 540
law 34511
subst 34510 539 8049 8667 34512
subst 34254 34255 33969 34509 34513
refl 34251
law 34515
subst 34253 540 33969 34514 34516
+ 1 18131
= 18132 34518
= 18130 1
* 101 8044
* 97 8056
= 34522 1
* 101 7248
* 101 8043
+ 34524 34525
* 97 7278
* 97 8055
+ 34527 34528
= 34529 1
+ 18141 34525
+ 18272 34528
= 34532 18445
= 34528 1
* 101 7578
* 101 8042
+ 34535 34536
* 97 8014
* 97 8054
+ 34538 34539
= 34540 1
+ 18145 34536
+ 18274 34539
= 34543 18576
= 34539 1
* 101 7249
* 101 8041
+ 34546 34547
* 97 7279
* 97 8053
+ 34549 34550
= 34551 1
+ 18149 34547
+ 18276 34550
= 34554 18776
= 34550 1
* 101 8040
+ 24041 34557
* 97 816
* 97 8052
+ 34559 34560
= 34561 1
+ 18159 34557
+ 18281 34560
= 34564 19563
= 34560 1
* 101 8015
+ 34567 24073
* 97 8017
* 97 8051
+ 34569 34570
= 34571 1
+ 18161 24073
+ 18282 34570
= 34574 19782
= 34570 1
* 77 494
= 34577 289
refl 24122
law 34579
subst 34578 504 1309 23797 34580
* 815 75
spec 23758 75 23764
* 520 95
= 34584 7578
refl 24135
law 34586
subst 34585 697 815 23769 34587
= 1 34584
spec 23776 75 23782
subst 34589 24135 24073 34590 34587
subst 34576 24135 34582 34588 34591
subst 34576 34582 24122 34583 34592
subst 34576 24122 18171 34581 34593
refl 34573
law 34595
subst 34575 24073 18171 34594 34596
+ 1 34570
= 34571 34598
= 34569 1
* 17 497
* 78 510
= 34602 291
refl 34601
law 34604
subst 34603 497 1300 23751 34605
* 824 77
spec 23804 77 23810
* 681 77
* 645 75
= 34610 7248
refl 34609
law 34612
subst 34611 681 824 23815 34613
= 1 34610
spec 23822 77 23823
subst 34615 34609 34567 34616 34613
subst 34600 34609 34607 34614 34617
subst 34600 34607 34601 34608 34618
subst 34600 34601 18161 34606 34619
refl 34568
law 34621
subst 34599 34567 18161 34620 34622
subst 34572 34573 33960 34597 34623
* 97 8229
+ 34569 695
= 34625 34626
spec 23839 8015 23840
spec 34627 8017 34628
subst 34566 34568 33960 34624 34629
refl 34563
law 34631
subst 34565 34557 33960 34630 34632
+ 1 34560
= 34561 34634
= 34559 1
* 17 777
= 34637 57
refl 24253
law 34639
subst 34638 522 1316 23940 34640
* 809 98
spec 23860 98 23866
* 661 103
= 34644 810
refl 24266
law 34646
subst 34645 648 809 23871 34647
= 1 34644
spec 23878 98 23879
subst 34649 24266 24041 34650 34647
subst 34636 24266 34642 34648 34651
subst 34636 34642 24253 34643 34652
subst 34636 24253 18159 34641 34653
refl 34558
law 34655
subst 34635 24041 18159 34654 34656
subst 34562 34563 33961 34633 34657
* 97 8081
+ 34559 695
= 34659 34660
spec 23839 8014 23840
spec 34661 8040 34662
subst 34556 34558 33961 34658 34663
refl 34553
law 34665
subst 34555 34547 33961 34664 34666
+ 1 34550
= 34551 34668
= 34549 1
* 5 497
* 17 510
= 34672 57
refl 34671
law 34674
subst 34673 497 1300 23751 34675
* 809 77
spec 23860 77 23866
* 648 77
* 661 75
= 34680 7248
refl 34679
law 34682
subst 34681 648 809 23871 34683
= 1 34680
spec 23878 77 23879
subst 34685 34679 34546 34686 34683
subst 34670 34679 34677 34684 34687
subst 34670 34677 34671 34678 34688
subst 34670 34671 18149 34676 34689
refl 34548
law 34691
subst 34669 34546 18149 34690 34692
subst 34552 34553 33962 34667 34693
* 97 7313
+ 34549 695
= 34695 34696
spec 23839 7249 23840
spec 34697 8041 34698
subst 34545 34548 33962 34694 34699
refl 34542
law 34701
subst 34544 34536 33962 34700 34702
+ 1 34539
= 34540 34704
= 34538 1
* 1 514
* 5 501
= 34708 46
refl 34707
law 34710
subst 34709 514 1326 23853 34711
* 801 95
spec 23947 95 23949
* 664 95
* 677 98
= 34716 7606
refl 34715
law 34718
subst 34717 664 801 23954 34719
= 1 34716
spec 23961 95 23962
subst 34721 34715 34535 34722 34719
subst 34706 34715 34713 34720 34723
subst 34706 34713 34707 34714 34724
subst 34706 34707 18145 34712 34725
refl 34537
law 34727
subst 34705 34535 18145 34726 34728
subst 34541 34542 33963 34703 34729
* 97 8077
+ 34538 695
= 34731 34732
spec 23839 7578 23840
spec 34733 8042 34734
subst 34534 34537 33963 34730 34735
refl 34531
law 34737
subst 34533 34525 33963 34736 34738
+ 1 34528
= 34529 34740
= 34527 1
* 1 504
* 5 494
= 34744 46
refl 34743
law 34746
subst 34745 504 1309 23797 34747
* 801 75
spec 23947 75 23949
* 664 75
* 677 95
= 34752 7578
refl 34751
law 34754
subst 34753 664 801 23954 34755
= 1 34752
spec 23961 75 23962
subst 34757 34751 34524 34758 34755
subst 34742 34751 34749 34756 34759
subst 34742 34749 34743 34750 34760
subst 34742 34743 18141 34748 34761
refl 34526
law 34763
subst 34741 34524 18141 34762 34764
subst 34530 34531 33964 34739 34765
* 97 7293
+ 34527 695
= 34767 34768
spec 23839 7248 23840
spec 34769 8043 34770
subst 34523 34526 33964 34766 34771
= 18130 695
refl 537
law 34774
subst 34773 536 8044 9247 34775
subst 34520 34521 33964 34772 34776
refl 541
law 34778
subst 34519 537 33964 34777 34779
subst 33959 34251 33970 34517 34780
subst 33959 33970 33112 34250 34781
refl 33956
law 34783
subst 33958 541 33112 34782 34784
+ 1 18132
= 18133 34786
= 18129 1
+ 18164 18174
+ 18150 34789
+ 18142 34790
+ 18167 18173
+ 18155 34792
+ 18139 34793
+ 34791 34794
+ 18175 18288
+ 18277 34796
+ 18273 34797
+ 18284 18287
+ 18279 34799
+ 18271 34800
+ 34798 34801
= 34802 1
+ 18139 33099
+ 18142 34804
+ 18273 18396
+ 18271 18501
= 34806 34807
spec 18509 18139 18510
spec 34808 33099 34809
+ 34790 34794
+ 18142 34811
+ 34797 34801
+ 18273 34813
= 34814 18501
= 34813 1
+ 18139 33098
+ 18150 34817
spec 26787 33098 26788
+ 34789 34794
+ 18150 34820
+ 34796 34801
+ 18277 34822
= 34823 18900
= 34822 1
+ 18155 28620
+ 18139 34826
+ 18164 34827
+ 18279 28625
+ 18271 34829
+ 18175 34830
= 34831 1
+ 18164 34826
+ 18139 34833
+ 18175 34829
+ 18271 34835
= 34836 18396
spec 25480 28620 25481
refl 34834
law 34839
subst 34837 34833 33098 34838 34840
spec 25552 34826 25553
subst 34832 34834 34817 34841 34842
+ 18174 34794
+ 18164 34844
+ 18288 34801
+ 18175 34846
= 34847 20245
= 34846 1
+ 18174 34793
+ 18139 34850
+ 18288 34800
+ 18271 34852
= 34853 18396
= 34852 1
+ 18174 34792
+ 18155 34856
+ 18288 34799
+ 18279 34858
= 34859 19193
= 34858 1
+ 18174 18173
+ 18167 34862
+ 18288 18287
+ 18284 34864
= 34865 20506
spec 26445 18173 26446
refl 34863
law 34868
subst 34866 34862 18232 34867 34869
+ 18288 20506
+ 18284 21689
= 34871 34872
spec 21697 18167 21698
spec 34873 18173 34874
subst 34861 34863 28620 34870 34875
refl 34857
law 34877
subst 34860 34856 28620 34876 34878
spec 26462 34792 26463
subst 34855 34857 34826 34879 34880
refl 34851
law 34882
subst 34854 34850 34826 34881 34883
spec 26534 34793 26535
subst 34849 34851 34827 34884 34885
refl 34845
law 34887
subst 34848 34844 34827 34886 34888
+ 34796 1
= 34890 28774
spec 21932 18174 21933
spec 34891 34794 34892
subst 34825 34845 34828 34889 34893
subst 34825 34828 34817 34843 34894
refl 34821
law 34896
subst 34824 34820 34817 34895 34897
+ 34797 1
+ 18277 34890
= 34899 34900
spec 22037 34789 22038
spec 34901 34794 34902
subst 34816 34821 34818 34898 34903
subst 34816 34818 34804 34819 34904
refl 34812
law 34906
subst 34815 34811 34804 34905 34907
+ 34798 1
+ 18273 34899
= 34909 34910
spec 22097 34790 22098
spec 34911 34794 34912
subst 34803 34812 34805 34908 34913
subst 34803 34805 33101 34810 34914
+ 34791 533
+ 34798 18128
= 34917 34909
= 18128 1
* 94 7276
* 144 7286
= 34921 1
* 94 7247
* 94 7275
+ 34923 34924
* 144 7250
* 144 7285
+ 34926 34927
= 34928 1
+ 18139 34924
+ 18271 34927
= 34931 18396
= 34927 1
* 94 7274
+ 24500 34934
* 144 7251
* 144 7284
+ 34936 34937
= 34938 1
+ 18155 34934
+ 18279 34937
= 34941 19193
= 34937 1
* 94 7252
* 94 7253
+ 34944 34945
* 144 825
* 144 7283
+ 34947 34948
= 34949 1
+ 18167 34945
+ 18284 34948
= 34952 20506
= 34948 1
* 78 502
* 77 689
= 34956 289
refl 34955
law 34958
subst 34957 502 1306 24789 34959
* 798 95
spec 24756 95 24757
* 660 95
* 657 98
= 34964 7606
refl 34963
law 34966
subst 34965 660 798 24762 34967
= 1 34964
spec 24769 95 24775
subst 34969 34963 34945 34970 34967
subst 34954 34963 34961 34968 34971
subst 34954 34961 34955 34962 34972
subst 34954 34955 18173 34960 34973
refl 34951
law 34975
subst 34953 34945 18173 34974 34976
+ 1 34948
= 34949 34978
= 34947 1
* 17 493
* 78 9970
= 34982 291
refl 34981
law 34984
subst 34983 493 1297 24749 34985
* 806 98
spec 24796 98 24797
* 646 98
* 172 103
= 34990 810
refl 34989
law 34992
subst 34991 646 806 24801 34993
= 1 34990
spec 24808 98 24809
subst 34995 34989 34944 34996 34993
subst 34980 34989 34987 34994 34997
subst 34980 34987 34981 34988 34998
subst 34980 34981 18167 34986 34999
refl 34946
law 35001
subst 34979 34944 18167 35000 35002
subst 34950 34951 34792 34977 35003
* 144 7388
+ 34947 155
= 35005 35006
spec 24825 7252 24826
spec 35007 7253 35008
subst 34943 34946 34792 35004 35009
refl 34940
law 35011
subst 34942 34934 34792 35010 35012
+ 1 34937
= 34938 35014
= 34936 1
* 17 673
= 35017 57
refl 24662
law 35019
subst 35018 519 1319 24885 35020
* 818 75
spec 24846 75 24847
* 164 95
= 35024 7578
refl 24675
law 35026
subst 35025 694 818 24852 35027
= 1 35024
spec 24859 75 24860
subst 35029 24675 24500 35030 35027
subst 35016 24675 35022 35028 35031
subst 35016 35022 24662 35023 35032
subst 35016 24662 18155 35021 35033
refl 34935
law 35035
subst 35015 24500 18155 35034 35036
subst 34939 34940 34793 35013 35037
* 144 7344
+ 34936 155
= 35039 35040
spec 24825 7250 24826
spec 35041 7274 35042
subst 34933 34935 34793 35038 35043
refl 34930
law 35045
subst 34932 34924 34793 35044 35046
+ 1 34927
= 34928 35048
= 34926 1
* 1 511
* 5 641
= 35052 46
refl 35051
law 35054
subst 35053 511 1329 24839 35055
* 827 77
spec 24892 77 24893
* 678 77
* 145 75
= 35060 7248
refl 35059
law 35062
subst 35061 678 827 24898 35063
= 1 35060
spec 24553 77 24903
subst 35065 35059 34923 35066 35063
subst 35050 35059 35057 35064 35067
subst 35050 35057 35051 35058 35068
subst 35050 35051 18139 35056 35069
refl 34925
law 35071
subst 35049 34923 18139 35070 35072
subst 34929 34930 34794 35047 35073
* 144 7291
+ 34926 155
= 35075 35076
spec 24825 7247 24826
spec 35077 7275 35078
subst 34922 34925 34794 35074 35079
= 18128 155
refl 533
law 35082
subst 35081 532 7276 7619 35083
subst 34919 34920 34794 35080 35084
refl 34916
law 35086
subst 34918 533 34794 35085 35087
+ 1 18128
= 18129 35089
= 18127 1
* 97 7273
* 94 7282
= 35093 1
* 97 7248
* 97 7272
+ 35095 35096
* 94 7278
* 94 7281
+ 35098 35099
= 35100 1
+ 18142 35096
+ 18273 35099
= 35103 18501
= 35099 1
* 97 7249
* 97 7271
+ 35106 35107
* 94 7279
* 94 7280
+ 35109 35110
= 35111 1
+ 18150 35107
+ 18277 35110
= 35114 18900
= 35110 1
* 97 7254
+ 23716 35117
* 94 1310
+ 24734 35119
= 35120 1
+ 18164 35117
+ 18175 35119
= 35123 20245
= 35119 1
* 78 501
* 77 786
= 35127 289
refl 35126
law 35129
subst 35128 501 1307 24570 35130
* 807 98
spec 24538 98 24539
* 645 98
* 511 103
= 35135 810
refl 35134
law 35137
subst 35136 645 807 24543 35138
= 1 35135
spec 24550 98 24556
subst 35140 35134 35117 35141 35138
subst 35125 35134 35132 35139 35142
subst 35125 35132 35126 35133 35143
subst 35125 35126 18174 35131 35144
refl 35122
law 35146
subst 35124 35117 18174 35145 35147
+ 1 35119
= 35120 35149
= 24734 1
= 24744 291
refl 23902
law 35153
subst 35152 494 1298 24531 35154
* 799 95
spec 24577 95 24578
= 24759 7606
refl 23910
law 35159
subst 35158 661 799 24582 35160
= 1 24759
spec 24589 95 24590
subst 35162 23910 23716 35163 35160
subst 35151 23910 35156 35161 35164
subst 35151 35156 23902 35157 35165
subst 35151 23902 18164 35155 35166
refl 35118
law 35168
subst 35150 23716 18164 35167 35169
subst 35121 35122 34789 35148 35170
* 94 7346
+ 24734 678
= 35172 35173
spec 24606 7251 24607
spec 35174 7254 35175
subst 35116 35118 34789 35171 35176
refl 35113
law 35178
subst 35115 35107 34789 35177 35179
+ 1 35110
= 35111 35181
= 35109 1
* 5 520
* 17 519
= 35185 57
refl 35184
law 35187
subst 35186 520 1320 24664 35188
* 828 77
spec 24626 77 24627
* 677 77
* 646 75
= 35193 7248
refl 35192
law 35195
subst 35194 677 828 24631 35196
= 1 35193
spec 24638 77 24639
subst 35198 35192 35106 35199 35196
subst 35183 35192 35190 35197 35200
subst 35183 35190 35184 35191 35201
subst 35183 35184 18150 35189 35202
refl 35108
law 35204
subst 35182 35106 18150 35203 35205
subst 35112 35113 34790 35180 35206
* 94 7313
+ 35109 678
= 35208 35209
spec 24606 7249 24607
spec 35210 7271 35211
subst 35105 35108 34790 35207 35212
refl 35102
law 35214
subst 35104 35096 34790 35213 35215
+ 1 35099
= 35100 35217
= 35098 1
* 1 510
* 5 502
= 35221 46
refl 35220
law 35223
subst 35222 510 1330 24619 35224
* 819 75
spec 24671 75 24672
* 695 75
* 694 95
= 35229 7578
refl 35228
law 35231
subst 35230 695 819 24677 35232
= 1 35229
spec 23779 75 24682
subst 35234 35228 35095 35235 35232
subst 35219 35228 35226 35233 35236
subst 35219 35226 35220 35227 35237
subst 35219 35220 18142 35225 35238
refl 35097
law 35240
subst 35218 35095 18142 35239 35241
subst 35101 35102 34791 35216 35242
* 94 7293
+ 35098 678
= 35244 35245
spec 24606 7248 24607
spec 35246 7272 35247
subst 35094 35097 34791 35243 35248
= 18127 678
refl 531
law 35251
subst 35250 530 7273 7950 35252
subst 35091 35092 34791 35249 35253
refl 534
law 35255
subst 35090 531 34791 35254 35256
subst 34788 34916 34795 35088 35257
subst 34788 34795 33101 34915 35258
refl 542
law 35260
subst 34787 534 33101 35259 35261
subst 33097 33956 33113 34785 35262
subst 33097 33113 18250 33955 35263
refl 33094
law 35265
subst 33096 542 18250 35264 35266
+ 1 18133
= 18134 35268
= 18126 1
+ 18157 18158
+ 18154 35271
+ 18153 35272
+ 18151 35273
+ 18148 35274
+ 18147 35275
+ 18144 35276
+ 18143 35277
+ 18140 35278
+ 18138 35279
+ 18137 35280
+ 18257 35281
+ 18166 18311
+ 18165 35283
+ 18164 35284
+ 18310 35285
+ 18163 35286
+ 18309 35287
+ 18159 35288
+ 18308 35289
+ 18157 35290
+ 18155 35291
+ 18154 35292
+ 18324 35293
= 35294 1
+ 18158 18256
+ 18157 35296
+ 18154 35297
+ 18153 35298
+ 18151 35299
+ 18148 35300
+ 18147 35301
+ 18144 35302
+ 18143 35303
+ 18140 35304
+ 18138 35305
+ 18137 35306
+ 18160 35307
+ 18311 18323
+ 18166 35309
+ 18165 35310
+ 18164 35311
+ 18310 35312
+ 18163 35313
+ 18309 35314
+ 18159 35315
+ 18308 35316
+ 18157 35317
+ 18155 35318
+ 18154 35319
+ 18171 35320
= 35321 1
+ 18160 35306
+ 18137 35323
+ 18171 35319
+ 18154 35325
= 35326 18392
= 35325 1
+ 18160 35305
+ 18138 35329
+ 18171 35318
+ 18155 35331
= 35332 18394
= 35331 1
+ 18160 35304
+ 18140 35335
+ 18171 35317
+ 18157 35337
= 35338 18443
= 35337 1
+ 18160 35303
+ 18143 35341
+ 18171 35316
+ 18308 35343
= 35344 18572
= 35343 1
+ 18160 35302
+ 18144 35347
+ 18171 35315
+ 18159 35349
= 35350 18574
= 35349 1
+ 18160 35301
+ 18147 35353
+ 18171 35314
+ 18309 35355
= 35356 18772
= 35355 1
+ 18160 35300
+ 18148 35359
+ 18171 35313
+ 18163 35361
= 35362 18774
= 35361 1
+ 18160 35299
+ 18151 35365
+ 18171 35312
+ 18310 35367
= 35368 19032
= 35367 1
+ 18160 35298
+ 18153 35371
+ 18171 35311
+ 18164 35373
= 35374 19189
= 35373 1
+ 18160 35297
+ 18154 35377
+ 18171 35310
+ 18165 35379
= 35380 19191
= 35379 1
+ 18160 35296
+ 18157 35383
+ 18171 35309
+ 18166 35385
= 35386 19559
+ 18171 19561
+ 18311 19780
= 35388 35389
spec 23487 18158 23488
spec 35390 18256 35391
refl 35384
law 35393
subst 35387 35383 18258 35392 35394
spec 23483 35296 23489
subst 35382 35384 18259 35395 35396
refl 35378
law 35398
subst 35381 35377 18259 35397 35399
+ 18171 19191
+ 18165 19780
= 35401 35402
spec 23487 18154 23488
spec 35403 35297 35404
subst 35376 35378 18260 35400 35405
refl 35372
law 35407
subst 35375 35371 18260 35406 35408
spec 23496 35298 23497
subst 35370 35372 18261 35409 35410
refl 35366
law 35412
subst 35369 35365 18261 35411 35413
+ 18171 19032
+ 18310 19780
= 35415 35416
spec 23487 18151 23488
spec 35417 35299 35418
subst 35364 35366 18262 35414 35419
refl 35360
law 35421
subst 35363 35359 18262 35420 35422
+ 18171 18774
+ 18163 19780
= 35424 35425
spec 23487 18148 23488
spec 35426 35300 35427
subst 35358 35360 18263 35423 35428
refl 35354
law 35430
subst 35357 35353 18263 35429 35431
spec 23505 35301 23506
subst 35352 35354 18264 35432 35433
refl 35348
law 35435
subst 35351 35347 18264 35434 35436
+ 18171 18574
+ 18159 19780
= 35438 35439
spec 23487 18144 23488
spec 35440 35302 35441
subst 35346 35348 18265 35437 35442
refl 35342
law 35444
subst 35345 35341 18265 35443 35445
+ 18171 18572
+ 18308 19780
= 35447 35448
spec 23487 18143 23488
spec 35449 35303 35450
subst 35340 35342 18266 35446 35451
refl 35336
law 35453
subst 35339 35335 18266 35452 35454
+ 18171 18443
+ 18157 19780
= 35456 35457
spec 23487 18140 23488
spec 35458 35304 35459
subst 35334 35336 18267 35455 35460
refl 35330
law 35462
subst 35333 35329 18267 35461 35463
+ 18171 18394
+ 18155 19780
= 35465 35466
spec 23487 18138 23488
spec 35467 35305 35468
subst 35328 35330 18268 35464 35469
refl 35324
law 35471
subst 35327 35323 18268 35470 35472
spec 23514 35306 23515
subst 35322 35324 18269 35473 35474
+ 18256 35281
+ 18160 35476
+ 18323 35293
+ 18171 35478
= 35479 19780
= 35478 1
+ 18158 18255
+ 18157 35482
+ 18154 35483
+ 18153 35484
+ 18151 35485
+ 18148 35486
+ 18147 35487
+ 18144 35488
+ 18143 35489
+ 18140 35490
+ 18138 35491
+ 18137 35492
+ 18163 35493
+ 18311 18322
+ 18166 35495
+ 18165 35496
+ 18164 35497
+ 18310 35498
+ 18163 35499
+ 18309 35500
+ 18159 35501
+ 18308 35502
+ 18157 35503
+ 18155 35504
+ 18154 35505
+ 18172 35506
= 35507 1
+ 18163 35492
+ 18137 35509
+ 18172 35505
+ 18154 35511
= 35512 18392
= 35511 1
+ 18163 35491
+ 18138 35515
+ 18172 35504
+ 18155 35517
= 35518 18394
= 35517 1
+ 18163 35490
+ 18140 35521
+ 18172 35503
+ 18157 35523
= 35524 18443
= 35523 1
+ 18163 35489
+ 18143 35527
+ 18172 35502
+ 18308 35529
= 35530 18572
= 35529 1
+ 18163 35488
+ 18144 35533
+ 18172 35501
+ 18159 35535
= 35536 18574
= 35535 1
+ 18163 35487
+ 18147 35539
+ 18172 35500
+ 18309 35541
= 35542 18772
= 35541 1
+ 18163 35486
+ 18148 35545
+ 18172 35499
+ 18163 35547
= 35548 18774
= 35547 1
+ 18163 35485
+ 18151 35551
+ 18172 35498
+ 18310 35553
= 35554 19032
= 35553 1
+ 18163 35484
+ 18153 35557
+ 18172 35497
+ 18164 35559
= 35560 19189
= 35559 1
+ 18163 35483
+ 18154 35563
+ 18172 35496
+ 18165 35565
= 35566 19191
= 35565 1
+ 18163 35482
+ 18157 35569
+ 18172 35495
+ 18166 35571
= 35572 19559
+ 18172 19561
+ 18311 20243
= 35574 35575
spec 31070 18158 31071
spec 35576 18255 35577
refl 35570
law 35579
subst 35573 35569 35296 35578 35580
+ 18172 19559
+ 18166 20243
= 35582 35583
spec 31070 18157 31071
spec 35584 35482 35585
subst 35568 35570 35297 35581 35586
refl 35564
law 35588
subst 35567 35563 35297 35587 35589
+ 18172 19191
+ 18165 20243
= 35591 35592
spec 31070 18154 31071
spec 35593 35483 35594
subst 35562 35564 35298 35590 35595
refl 35558
law 35597
subst 35561 35557 35298 35596 35598
+ 18172 19189
+ 18164 20243
= 35600 35601
spec 31070 18153 31071
spec 35602 35484 35603
subst 35556 35558 35299 35599 35604
refl 35552
law 35606
subst 35555 35551 35299 35605 35607
+ 18172 19032
+ 18310 20243
= 35609 35610
spec 31070 18151 31071
spec 35611 35485 35612
subst 35550 35552 35300 35608 35613
refl 35546
law 35615
subst 35549 35545 35300 35614 35616
+ 18172 18774
+ 18163 20243
= 35618 35619
spec 31070 18148 31071
spec 35620 35486 35621
subst 35544 35546 35301 35617 35622
refl 35540
law 35624
subst 35543 35539 35301 35623 35625
+ 18172 18772
+ 18309 20243
= 35627 35628
spec 31070 18147 31071
spec 35629 35487 35630
subst 35538 35540 35302 35626 35631
refl 35534
law 35633
subst 35537 35533 35302 35632 35634
+ 18172 18574
+ 18159 20243
= 35636 35637
spec 31070 18144 31071
spec 35638 35488 35639
subst 35532 35534 35303 35635 35640
refl 35528
law 35642
subst 35531 35527 35303 35641 35643
+ 18172 18572
+ 18308 20243
= 35645 35646
spec 31070 18143 31071
spec 35647 35489 35648
subst 35526 35528 35304 35644 35649
refl 35522
law 35651
subst 35525 35521 35304 35650 35652
+ 18172 18443
+ 18157 20243
= 35654 35655
spec 31070 18140 31071
spec 35656 35490 35657
subst 35520 35522 35305 35653 35658
refl 35516
law 35660
subst 35519 35515 35305 35659 35661
+ 18172 18394
+ 18155 20243
= 35663 35664
spec 31070 18138 31071
spec 35665 35491 35666
subst 35514 35516 35306 35662 35667
refl 35510
law 35669
subst 35513 35509 35306 35668 35670
+ 18172 18392
+ 18154 20243
= 35672 35673
spec 31070 18137 31071
spec 35674 35492 35675
subst 35508 35510 35307 35671 35676
+ 18255 35281
+ 18163 35678
+ 18322 35293
+ 18172 35680
= 35681 20243
= 35680 1
+ 18158 18254
+ 18157 35684
+ 18154 35685
+ 18153 35686
+ 18151 35687
+ 18148 35688
+ 18147 35689
+ 18144 35690
+ 18143 35691
+ 18140 35692
+ 18138 35693
+ 18137 35694
+ 18165 35695
+ 18311 18321
+ 18166 35697
+ 18165 35698
+ 18164 35699
+ 18310 35700
+ 18163 35701
+ 18309 35702
+ 18159 35703
+ 18308 35704
+ 18157 35705
+ 18155 35706
+ 18154 35707
+ 18312 35708
= 35709 1
+ 18165 35694
+ 18137 35711
+ 18312 35707
+ 18154 35713
= 35714 18392
= 35713 1
+ 18165 35693
+ 18138 35717
+ 18312 35706
+ 18155 35719
= 35720 18394
= 35719 1
+ 18165 35692
+ 18140 35723
+ 18312 35705
+ 18157 35725
= 35726 18443
= 35725 1
+ 18165 35691
+ 18143 35729
+ 18312 35704
+ 18308 35731
= 35732 18572
= 35731 1
+ 18165 35690
+ 18144 35735
+ 18312 35703
+ 18159 35737
= 35738 18574
= 35737 1
+ 18165 35689
+ 18147 35741
+ 18312 35702
+ 18309 35743
= 35744 18772
= 35743 1
+ 18165 35688
+ 18148 35747
+ 18312 35701
+ 18163 35749
= 35750 18774
= 35749 1
+ 18165 35687
+ 18151 35753
+ 18312 35700
+ 18310 35755
= 35756 19032
= 35755 1
+ 18165 35686
+ 18153 35759
+ 18312 35699
+ 18164 35761
= 35762 19189
= 35761 1
+ 18165 35685
+ 18154 35765
+ 18312 35698
+ 18165 35767
= 35768 19191
= 35767 1
+ 18165 35684
+ 18157 35771
+ 18312 35697
+ 18166 35773
= 35774 19559
spec 22543 18254 22544
refl 35772
law 35777
subst 35775 35771 35482 35776 35778
spec 22552 35684 22553
subst 35770 35772 35483 35779 35780
refl 35766
law 35782
subst 35769 35765 35483 35781 35783
spec 24397 35685 24398
subst 35764 35766 35484 35784 35785
refl 35760
law 35787
subst 35763 35759 35484 35786 35788
spec 22561 35686 22562
subst 35758 35760 35485 35789 35790
refl 35754
law 35792
subst 35757 35753 35485 35791 35793
+ 18312 19032
+ 18310 20502
= 35795 35796
spec 22525 18151 22526
spec 35797 35687 35798
subst 35752 35754 35486 35794 35799
refl 35748
law 35801
subst 35751 35747 35486 35800 35802
spec 22570 35688 22571
subst 35746 35748 35487 35803 35804
refl 35742
law 35806
subst 35745 35741 35487 35805 35807
spec 22579 35689 22580
subst 35740 35742 35488 35808 35809
refl 35736
law 35811
subst 35739 35735 35488 35810 35812
spec 22588 35690 22589
subst 35734 35736 35489 35813 35814
refl 35730
law 35816
subst 35733 35729 35489 35815 35817
+ 18312 18572
+ 18308 20502
= 35819 35820
spec 22525 18143 22526
spec 35821 35691 35822
subst 35728 35730 35490 35818 35823
refl 35724
law 35825
subst 35727 35723 35490 35824 35826
spec 22597 35692 22598
subst 35722 35724 35491 35827 35828
refl 35718
law 35830
subst 35721 35717 35491 35829 35831
spec 24405 35693 24406
subst 35716 35718 35492 35832 35833
refl 35712
law 35835
subst 35715 35711 35492 35834 35836
spec 22606 35694 22607
subst 35710 35712 35493 35837 35838
+ 18254 35281
+ 18165 35840
+ 18321 35293
+ 18312 35842
= 35843 20502
= 35842 1
+ 18158 18253
+ 18157 35846
+ 18154 35847
+ 18153 35848
+ 18151 35849
+ 18148 35850
+ 18147 35851
+ 18144 35852
+ 18143 35853
+ 18140 35854
+ 18138 35855
+ 18137 35856
+ 18166 35857
+ 18311 18320
+ 18166 35859
+ 18165 35860
+ 18164 35861
+ 18310 35862
+ 18163 35863
+ 18309 35864
+ 18159 35865
+ 18308 35866
+ 18157 35867
+ 18155 35868
+ 18154 35869
+ 18313 35870
= 35871 1
+ 18166 35856
+ 18137 35873
+ 18313 35869
+ 18154 35875
= 35876 18392
= 35875 1
+ 18166 35855
+ 18138 35879
+ 18313 35868
+ 18155 35881
= 35882 18394
= 35881 1
+ 18166 35854
+ 18140 35885
+ 18313 35867
+ 18157 35887
= 35888 18443
= 35887 1
+ 18166 35853
+ 18143 35891
+ 18313 35866
+ 18308 35893
= 35894 18572
= 35893 1
+ 18166 35852
+ 18144 35897
+ 18313 35865
+ 18159 35899
= 35900 18574
= 35899 1
+ 18166 35851
+ 18147 35903
+ 18313 35864
+ 18309 35905
= 35906 18772
= 35905 1
+ 18166 35850
+ 18148 35909
+ 18313 35863
+ 18163 35911
= 35912 18774
= 35911 1
+ 18166 35849
+ 18151 35915
+ 18313 35862
+ 18310 35917
= 35918 19032
= 35917 1
+ 18166 35848
+ 18153 35921
+ 18313 35861
+ 18164 35923
= 35924 19189
= 35923 1
+ 18166 35847
+ 18154 35927
+ 18313 35860
+ 18165 35929
= 35930 19191
= 35929 1
+ 18166 35846
+ 18157 35933
+ 18313 35859
+ 18166 35935
= 35936 19559
spec 22718 18253 22719
refl 35934
law 35939
subst 35937 35933 35684 35938 35940
spec 22727 35846 22728
subst 35932 35934 35685 35941 35942
refl 35928
law 35944
subst 35931 35927 35685 35943 35945
+ 18313 19191
+ 18165 20504
= 35947 35948
spec 22700 18154 22701
spec 35949 35847 35950
subst 35926 35928 35686 35946 35951
refl 35922
law 35953
subst 35925 35921 35686 35952 35954
spec 22736 35848 22737
subst 35920 35922 35687 35955 35956
refl 35916
law 35958
subst 35919 35915 35687 35957 35959
+ 18313 19032
+ 18310 20504
= 35961 35962
spec 22700 18151 22701
spec 35963 35849 35964
subst 35914 35916 35688 35960 35965
refl 35910
law 35967
subst 35913 35909 35688 35966 35968
spec 22745 35850 22746
subst 35908 35910 35689 35969 35970
refl 35904
law 35972
subst 35907 35903 35689 35971 35973
spec 22754 35851 22755
subst 35902 35904 35690 35974 35975
refl 35898
law 35977
subst 35901 35897 35690 35976 35978
spec 22763 35852 22764
subst 35896 35898 35691 35979 35980
refl 35892
law 35982
subst 35895 35891 35691 35981 35983
+ 18313 18572
+ 18308 20504
= 35985 35986
spec 22700 18143 22701
spec 35987 35853 35988
subst 35890 35892 35692 35984 35989
refl 35886
law 35991
subst 35889 35885 35692 35990 35992
spec 22772 35854 22773
subst 35884 35886 35693 35993 35994
refl 35880
law 35996
subst 35883 35879 35693 35995 35997
+ 18313 18394
+ 18155 20504
= 35999 36000
spec 22700 18138 22701
spec 36001 35855 36002
subst 35878 35880 35694 35998 36003
refl 35874
law 36005
subst 35877 35873 35694 36004 36006
spec 22781 35856 22782
subst 35872 35874 35695 36007 36008
+ 18253 35281
+ 18166 36010
+ 18320 35293
+ 18313 36012
= 36013 20504
= 36012 1
+ 18158 18252
+ 18157 36016
+ 18154 36017
+ 18153 36018
+ 18151 36019
+ 18148 36020
+ 18147 36021
+ 18144 36022
+ 18143 36023
+ 18140 36024
+ 18138 36025
+ 18137 36026
+ 18169 36027
+ 18311 18319
+ 18166 36029
+ 18165 36030
+ 18164 36031
+ 18310 36032
+ 18163 36033
+ 18309 36034
+ 18159 36035
+ 18308 36036
+ 18157 36037
+ 18155 36038
+ 18154 36039
+ 18314 36040
= 36041 1
+ 18169 36026
+ 18137 36043
+ 18314 36039
+ 18154 36045
= 36046 18392
= 36045 1
+ 18169 36025
+ 18138 36049
+ 18314 36038
+ 18155 36051
= 36052 18394
= 36051 1
+ 18169 36024
+ 18140 36055
+ 18314 36037
+ 18157 36057
= 36058 18443
= 36057 1
+ 18169 36023
+ 18143 36061
+ 18314 36036
+ 18308 36063
= 36064 18572
= 36063 1
+ 18169 36022
+ 18144 36067
+ 18314 36035
+ 18159 36069
= 36070 18574
= 36069 1
+ 18169 36021
+ 18147 36073
+ 18314 36034
+ 18309 36075
= 36076 18772
= 36075 1
+ 18169 36020
+ 18148 36079
+ 18314 36033
+ 18163 36081
= 36082 18774
= 36081 1
+ 18169 36019
+ 18151 36085
+ 18314 36032
+ 18310 36087
= 36088 19032
= 36087 1
+ 18169 36018
+ 18153 36091
+ 18314 36031
+ 18164 36093
= 36094 19189
= 36093 1
+ 18169 36017
+ 18154 36097
+ 18314 36030
+ 18165 36099
= 36100 19191
= 36099 1
+ 18169 36016
+ 18157 36103
+ 18314 36029
+ 18166 36105
= 36106 19559
+ 18314 19561
+ 18311 21076
= 36108 36109
spec 31843 18158 31844
spec 36110 18252 36111
refl 36104
law 36113
subst 36107 36103 35846 36112 36114
+ 18314 19559
+ 18166 21076
= 36116 36117
spec 31843 18157 31844
spec 36118 36016 36119
subst 36102 36104 35847 36115 36120
refl 36098
law 36122
subst 36101 36097 35847 36121 36123
+ 18314 19191
+ 18165 21076
= 36125 36126
spec 31843 18154 31844
spec 36127 36017 36128
subst 36096 36098 35848 36124 36129
refl 36092
law 36131
subst 36095 36091 35848 36130 36132
+ 18314 19189
+ 18164 21076
= 36134 36135
spec 31843 18153 31844
spec 36136 36018 36137
subst 36090 36092 35849 36133 36138
refl 36086
law 36140
subst 36089 36085 35849 36139 36141
+ 18314 19032
+ 18310 21076
= 36143 36144
spec 31843 18151 31844
spec 36145 36019 36146
subst 36084 36086 35850 36142 36147
refl 36080
law 36149
subst 36083 36079 35850 36148 36150
+ 18314 18774
+ 18163 21076
= 36152 36153
spec 31843 18148 31844
spec 36154 36020 36155
subst 36078 36080 35851 36151 36156
refl 36074
law 36158
subst 36077 36073 35851 36157 36159
+ 18314 18772
+ 18309 21076
= 36161 36162
spec 31843 18147 31844
spec 36163 36021 36164
subst 36072 36074 35852 36160 36165
refl 36068
law 36167
subst 36071 36067 35852 36166 36168
+ 18314 18574
+ 18159 21076
= 36170 36171
spec 31843 18144 31844
spec 36172 36022 36173
subst 36066 36068 35853 36169 36174
refl 36062
law 36176
subst 36065 36061 35853 36175 36177
+ 18314 18572
+ 18308 21076
= 36179 36180
spec 31843 18143 31844
spec 36181 36023 36182
subst 36060 36062 35854 36178 36183
refl 36056
law 36185
subst 36059 36055 35854 36184 36186
+ 18314 18443
+ 18157 21076
= 36188 36189
spec 31843 18140 31844
spec 36190 36024 36191
subst 36054 36056 35855 36187 36192
refl 36050
law 36194
subst 36053 36049 35855 36193 36195
+ 18314 18394
+ 18155 21076
= 36197 36198
spec 31843 18138 31844
spec 36199 36025 36200
subst 36048 36050 35856 36196 36201
refl 36044
law 36203
subst 36047 36043 35856 36202 36204
+ 18314 18392
+ 18154 21076
= 36206 36207
spec 31843 18137 31844
spec 36208 36026 36209
subst 36042 36044 35857 36205 36210
+ 18252 35281
+ 18169 36212
+ 18319 35293
+ 18314 36214
= 36215 21076
= 36214 1
+ 18158 18251
+ 18157 36218
+ 18154 36219
+ 18153 36220
+ 18151 36221
+ 18148 36222
+ 18147 36223
+ 18144 36224
+ 18143 36225
+ 18140 36226
+ 18138 36227
+ 18137 36228
+ 18170 36229
+ 18311 18318
+ 18166 36231
+ 18165 36232
+ 18164 36233
+ 18310 36234
+ 18163 36235
+ 18309 36236
+ 18159 36237
+ 18308 36238
+ 18157 36239
+ 18155 36240
+ 18154 36241
+ 18315 36242
= 36243 1
+ 18170 36228
+ 18137 36245
+ 18315 36241
+ 18154 36247
= 36248 18392
= 36247 1
+ 18170 36227
+ 18138 36251
+ 18315 36240
+ 18155 36253
= 36254 18394
= 36253 1
+ 18170 36226
+ 18140 36257
+ 18315 36239
+ 18157 36259
= 36260 18443
= 36259 1
+ 18170 36225
+ 18143 36263
+ 18315 36238
+ 18308 36265
= 36266 18572
= 36265 1
+ 18170 36224
+ 18144 36269
+ 18315 36237
+ 18159 36271
= 36272 18574
= 36271 1
+ 18170 36223
+ 18147 36275
+ 18315 36236
+ 18309 36277
= 36278 18772
= 36277 1
+ 18170 36222
+ 18148 36281
+ 18315 36235
+ 18163 36283
= 36284 18774
= 36283 1
+ 18170 36221
+ 18151 36287
+ 18315 36234
+ 18310 36289
= 36290 19032
= 36289 1
+ 18170 36220
+ 18153 36293
+ 18315 36233
+ 18164 36295
= 36296 19189
= 36295 1
+ 18170 36219
+ 18154 36299
+ 18315 36232
+ 18165 36301
= 36302 19191
= 36301 1
+ 18170 36218
+ 18157 36305
+ 18315 36231
+ 18166 36307
= 36308 19559
+ 18315 19561
+ 18311 21078
= 36310 36311
spec 23568 18158 23569
spec 36312 18251 36313
refl 36306
law 36315
subst 36309 36305 36016 36314 36316
spec 23578 36218 23579
subst 36304 36306 36017 36317 36318
refl 36300
law 36320
subst 36303 36299 36017 36319 36321
+ 18315 19191
+ 18165 21078
= 36323 36324
spec 23568 18154 23569
spec 36325 36219 36326
subst 36298 36300 36018 36322 36327
refl 36294
law 36329
subst 36297 36293 36018 36328 36330
spec 23587 36220 23588
subst 36292 36294 36019 36331 36332
refl 36288
law 36334
subst 36291 36287 36019 36333 36335
+ 18315 19032
+ 18310 21078
= 36337 36338
spec 23568 18151 23569
spec 36339 36221 36340
subst 36286 36288 36020 36336 36341
refl 36282
law 36343
subst 36285 36281 36020 36342 36344
+ 18315 18774
+ 18163 21078
= 36346 36347
spec 23568 18148 23569
spec 36348 36222 36349
subst 36280 36282 36021 36345 36350
refl 36276
law 36352
subst 36279 36275 36021 36351 36353
spec 23596 36223 23597
subst 36274 36276 36022 36354 36355
refl 36270
law 36357
subst 36273 36269 36022 36356 36358
+ 18315 18574
+ 18159 21078
= 36360 36361
spec 23568 18144 23569
spec 36362 36224 36363
subst 36268 36270 36023 36359 36364
refl 36264
law 36366
subst 36267 36263 36023 36365 36367
+ 18315 18572
+ 18308 21078
= 36369 36370
spec 23568 18143 23569
spec 36371 36225 36372
subst 36262 36264 36024 36368 36373
refl 36258
law 36375
subst 36261 36257 36024 36374 36376
+ 18315 18443
+ 18157 21078
= 36378 36379
spec 23568 18140 23569
spec 36380 36226 36381
subst 36256 36258 36025 36377 36382
refl 36252
law 36384
subst 36255 36251 36025 36383 36385
+ 18315 18394
+ 18155 21078
= 36387 36388
spec 23568 18138 23569
spec 36389 36227 36390
subst 36250 36252 36026 36386 36391
refl 36246
law 36393
subst 36249 36245 36026 36392 36394
spec 23605 36228 23606
subst 36244 36246 36027 36395 36396
+ 18251 35281
+ 18170 36398
+ 18318 35293
+ 18315 36400
= 36401 21078
= 36400 1
+ 18158 18175
+ 18157 36404
+ 18154 36405
+ 18153 36406
+ 18151 36407
+ 18148 36408
+ 18147 36409
+ 18144 36410
+ 18143 36411
+ 18140 36412
+ 18138 36413
+ 18137 36414
+ 18172 36415
+ 18311 18317
+ 18166 36417
+ 18165 36418
+ 18164 36419
+ 18310 36420
+ 18163 36421
+ 18309 36422
+ 18159 36423
+ 18308 36424
+ 18157 36425
+ 18155 36426
+ 18154 36427
+ 18316 36428
= 36429 1
+ 18172 36414
+ 18137 36431
+ 18316 36427
+ 18154 36433
= 36434 18392
= 36433 1
+ 18172 36413
+ 18138 36437
+ 18316 36426
+ 18155 36439
= 36440 18394
= 36439 1
+ 18172 36412
+ 18140 36443
+ 18316 36425
+ 18157 36445
= 36446 18443
= 36445 1
+ 18172 36411
+ 18143 36449
+ 18316 36424
+ 18308 36451
= 36452 18572
= 36451 1
+ 18172 36410
+ 18144 36455
+ 18316 36423
+ 18159 36457
= 36458 18574
= 36457 1
+ 18172 36409
+ 18147 36461
+ 18316 36422
+ 18309 36463
= 36464 18772
= 36463 1
+ 18172 36408
+ 18148 36467
+ 18316 36421
+ 18163 36469
= 36470 18774
= 36469 1
+ 18172 36407
+ 18151 36473
+ 18316 36420
+ 18310 36475
= 36476 19032
= 36475 1
+ 18172 36406
+ 18153 36479
+ 18316 36419
+ 18164 36481
= 36482 19189
= 36481 1
+ 18172 36405
+ 18154 36485
+ 18316 36418
+ 18165 36487
= 36488 19191
= 36487 1
+ 18172 36404
+ 18157 36491
+ 18316 36417
+ 18166 36493
= 36494 19559
spec 22927 18175 22928
refl 36492
law 36497
subst 36495 36491 36218 36496 36498
spec 22936 36404 22937
subst 36490 36492 36219 36499 36500
refl 36486
law 36502
subst 36489 36485 36219 36501 36503
+ 18316 19191
+ 18165 21399
= 36505 36506
spec 22891 18154 22892
spec 36507 36405 36508
subst 36484 36486 36220 36504 36509
refl 36480
law 36511
subst 36483 36479 36220 36510 36512
spec 22945 36406 22946
subst 36478 36480 36221 36513 36514
refl 36474
law 36516
subst 36477 36473 36221 36515 36517
+ 18316 19032
+ 18310 21399
= 36519 36520
spec 22891 18151 22892
spec 36521 36407 36522
subst 36472 36474 36222 36518 36523
refl 36468
law 36525
subst 36471 36467 36222 36524 36526
spec 22954 36408 22955
subst 36466 36468 36223 36527 36528
refl 36462
law 36530
subst 36465 36461 36223 36529 36531
spec 22963 36409 22964
subst 36460 36462 36224 36532 36533
refl 36456
law 36535
subst 36459 36455 36224 36534 36536
spec 22972 36410 22973
subst 36454 36456 36225 36537 36538
refl 36450
law 36540
subst 36453 36449 36225 36539 36541
+ 18316 18572
+ 18308 21399
= 36543 36544
spec 22891 18143 22892
spec 36545 36411 36546
subst 36448 36450 36226 36542 36547
refl 36444
law 36549
subst 36447 36443 36226 36548 36550
spec 22981 36412 22982
subst 36442 36444 36227 36551 36552
refl 36438
law 36554
subst 36441 36437 36227 36553 36555
+ 18316 18394
+ 18155 21399
= 36557 36558
spec 22891 18138 22892
spec 36559 36413 36560
subst 36436 36438 36228 36556 36561
refl 36432
law 36563
subst 36435 36431 36228 36562 36564
spec 22990 36414 22991
subst 36430 36432 36229 36565 36566
+ 18175 35281
+ 18172 36568
+ 18317 35293
+ 18316 36570
= 36571 21399
= 36570 1
+ 18175 35280
+ 18137 36574
+ 18317 35292
+ 18154 36576
= 36577 18392
= 36576 1
+ 18175 35279
+ 18138 36580
+ 18317 35291
+ 18155 36582
= 36583 18394
= 36582 1
+ 18175 35278
+ 18140 36586
+ 18317 35290
+ 18157 36588
= 36589 18443
= 36588 1
+ 18175 35277
+ 18143 36592
+ 18317 35289
+ 18308 36594
= 36595 18572
= 36594 1
+ 18175 35276
+ 18144 36598
+ 18317 35288
+ 18159 36600
= 36601 18574
= 36600 1
+ 18175 35275
+ 18147 36604
+ 18317 35287
+ 18309 36606
= 36607 18772
= 36606 1
+ 18175 35274
+ 18148 36610
+ 18317 35286
+ 18163 36612
= 36613 18774
= 36612 1
+ 18175 35273
+ 18151 36616
+ 18317 35285
+ 18310 36618
= 36619 19032
= 36618 1
+ 18175 35272
+ 18153 36622
+ 18317 35284
+ 18164 36624
= 36625 19189
= 36624 1
+ 18175 35271
+ 18154 36628
+ 18317 35283
+ 18165 36630
= 36631 19191
= 36630 1
+ 18175 18158
+ 18157 36634
+ 18317 18311
+ 18166 36636
= 36637 19559
spec 23066 18158 23067
refl 36635
law 36640
subst 36638 36634 36404 36639 36641
spec 23117 18158 23118
subst 36633 36635 36405 36642 36643
refl 36629
law 36645
subst 36632 36628 36405 36644 36646
spec 24447 35271 24448
subst 36627 36629 36406 36647 36648
refl 36623
law 36650
subst 36626 36622 36406 36649 36651
spec 23126 35272 23127
subst 36621 36623 36407 36652 36653
refl 36617
law 36655
subst 36620 36616 36407 36654 36656
+ 18317 19032
+ 18310 20249
= 36658 36659
spec 23080 18151 23081
spec 36660 35273 36661
subst 36615 36617 36408 36657 36662
refl 36611
law 36664
subst 36614 36610 36408 36663 36665
spec 23135 35274 23136
subst 36609 36611 36409 36666 36667
refl 36605
law 36669
subst 36608 36604 36409 36668 36670
spec 23144 35275 23145
subst 36603 36605 36410 36671 36672
refl 36599
law 36674
subst 36602 36598 36410 36673 36675
spec 23153 35276 23154
subst 36597 36599 36411 36676 36677
refl 36593
law 36679
subst 36596 36592 36411 36678 36680
+ 18317 18572
+ 18308 20249
= 36682 36683
spec 23080 18143 23081
spec 36684 35277 36685
subst 36591 36593 36412 36681 36686
refl 36587
law 36688
subst 36590 36586 36412 36687 36689
spec 23162 35278 23163
subst 36585 36587 36413 36690 36691
refl 36581
law 36693
subst 36584 36580 36413 36692 36694
spec 24456 35279 24457
subst 36579 36581 36414 36695 36696
refl 36575
law 36698
subst 36578 36574 36414 36697 36699
spec 23171 35280 23172
subst 36573 36575 36415 36700 36701
refl 36569
law 36703
subst 36572 36568 36415 36702 36704
spec 23180 35281 23186
subst 36403 36569 36416 36705 36706
subst 36403 36416 36229 36567 36707
refl 36399
law 36709
subst 36402 36398 36229 36708 36710
spec 32884 35281 32890
subst 36217 36399 36230 36711 36712
subst 36217 36230 36027 36397 36713
refl 36213
law 36715
subst 36216 36212 36027 36714 36716
spec 32899 35281 32905
subst 36015 36213 36028 36717 36718
subst 36015 36028 35857 36211 36719
refl 36011
law 36721
subst 36014 36010 35857 36720 36722
spec 32914 35281 32915
subst 35845 36011 35858 36723 36724
subst 35845 35858 35695 36009 36725
refl 35841
law 36727
subst 35844 35840 35695 36726 36728
spec 32924 35281 32925
subst 35683 35841 35696 36729 36730
subst 35683 35696 35493 35839 36731
refl 35679
law 36733
subst 35682 35678 35493 36732 36734
spec 32934 35281 32940
subst 35481 35679 35494 36735 36736
subst 35481 35494 35307 35677 36737
refl 35477
law 36739
subst 35480 35476 35307 36738 36740
spec 32949 35281 32950
subst 35295 35477 35308 36741 36742
subst 35295 35308 18269 35475 36743
+ 18257 528
+ 18324 18125
= 36746 32947
= 18125 1
+ 18144 18147
+ 18143 36749
+ 18140 36750
+ 18138 36751
+ 18137 36752
+ 35275 36753
+ 18159 18309
+ 18308 36755
+ 18157 36756
+ 18155 36757
+ 18154 36758
+ 35287 36759
= 36760 1
+ 18147 35274
+ 18144 36762
+ 18143 36763
+ 18140 36764
+ 18138 36765
+ 18137 36766
+ 18148 36767
+ 18309 35286
+ 18159 36769
+ 18308 36770
+ 18157 36771
+ 18155 36772
+ 18154 36773
+ 18163 36774
= 36775 1
+ 18148 36766
+ 18137 36777
+ 18163 36773
+ 18154 36779
= 36780 18392
= 36779 1
+ 18148 36765
+ 18138 36783
+ 18163 36772
+ 18155 36785
= 36786 18394
= 36785 1
+ 18148 36764
+ 18140 36789
+ 18163 36771
+ 18157 36791
= 36792 18443
= 36791 1
+ 18148 36763
+ 18143 36795
+ 18163 36770
+ 18308 36797
= 36798 18572
= 36797 1
+ 18148 36762
+ 18144 36801
+ 18163 36769
+ 18159 36803
= 36804 18574
spec 23357 35274 23363
refl 36802
law 36807
subst 36805 36801 35276 36806 36808
+ 18163 18574
+ 18159 18774
= 36810 36811
spec 23361 18144 23362
spec 36812 36762 36813
subst 36800 36802 35277 36809 36814
refl 36796
law 36816
subst 36799 36795 35277 36815 36817
+ 18163 18572
+ 18308 18774
= 36819 36820
spec 23361 18143 23362
spec 36821 36763 36822
subst 36794 36796 35278 36818 36823
refl 36790
law 36825
subst 36793 36789 35278 36824 36826
+ 18163 18443
+ 18157 18774
= 36828 36829
spec 23361 18140 23362
spec 36830 36764 36831
subst 36788 36790 35279 36827 36832
refl 36784
law 36834
subst 36787 36783 35279 36833 36835
+ 18163 18394
+ 18155 18774
= 36837 36838
spec 23361 18138 23362
spec 36839 36765 36840
subst 36782 36784 35280 36836 36841
refl 36778
law 36843
subst 36781 36777 35280 36842 36844
spec 23370 36766 23371
subst 36776 36778 35281 36845 36846
+ 35274 36753
+ 18148 36848
+ 35286 36759
+ 18163 36850
= 36851 18774
= 36850 1
+ 18147 35273
+ 18144 36854
+ 18143 36855
+ 18140 36856
+ 18138 36857
+ 18137 36858
+ 18151 36859
+ 18309 35285
+ 18159 36861
+ 18308 36862
+ 18157 36863
+ 18155 36864
+ 18154 36865
+ 18310 36866
= 36867 1
+ 18151 36858
+ 18137 36869
+ 18310 36865
+ 18154 36871
= 36872 18392
= 36871 1
+ 18151 36857
+ 18138 36875
+ 18310 36864
+ 18155 36877
= 36878 18394
= 36877 1
+ 18151 36856
+ 18140 36881
+ 18310 36863
+ 18157 36883
= 36884 18443
= 36883 1
+ 18151 36855
+ 18143 36887
+ 18310 36862
+ 18308 36889
= 36890 18572
= 36889 1
+ 18151 36854
+ 18144 36893
+ 18310 36861
+ 18159 36895
= 36896 18574
spec 22299 35273 22300
refl 36894
law 36899
subst 36897 36893 36762 36898 36900
spec 22308 36854 22309
subst 36892 36894 36763 36901 36902
refl 36888
law 36904
subst 36891 36887 36763 36903 36905
+ 18310 18572
+ 18308 19032
= 36907 36908
spec 22290 18143 22291
spec 36909 36855 36910
subst 36886 36888 36764 36906 36911
refl 36882
law 36913
subst 36885 36881 36764 36912 36914
spec 22317 36856 22318
subst 36880 36882 36765 36915 36916
refl 36876
law 36918
subst 36879 36875 36765 36917 36919
spec 24374 36857 24375
subst 36874 36876 36766 36920 36921
refl 36870
law 36923
subst 36873 36869 36766 36922 36924
spec 22326 36858 22327
subst 36868 36870 36767 36925 36926
+ 35273 36753
+ 18151 36928
+ 35285 36759
+ 18310 36930
= 36931 19032
= 36930 1
+ 18147 35272
+ 18144 36934
+ 18143 36935
+ 18140 36936
+ 18138 36937
+ 18137 36938
+ 18153 36939
+ 18309 35284
+ 18159 36941
+ 18308 36942
+ 18157 36943
+ 18155 36944
+ 18154 36945
+ 18164 36946
= 36947 1
+ 18153 36938
+ 18137 36949
+ 18164 36945
+ 18154 36951
= 36952 18392
= 36951 1
+ 18153 36937
+ 18138 36955
+ 18164 36944
+ 18155 36957
= 36958 18394
= 36957 1
+ 18153 36936
+ 18140 36961
+ 18164 36943
+ 18157 36963
= 36964 18443
= 36963 1
+ 18153 36935
+ 18143 36967
+ 18164 36942
+ 18308 36969
= 36970 18572
= 36969 1
+ 18153 36934
+ 18144 36973
+ 18164 36941
+ 18159 36975
= 36976 18574
+ 18164 18772
+ 18309 19189
= 36978 36979
spec 30146 18147 30147
spec 36980 35272 36981
refl 36974
law 36983
subst 36977 36973 36854 36982 36984
+ 18164 18574
+ 18159 19189
= 36986 36987
spec 30146 18144 30147
spec 36988 36934 36989
subst 36972 36974 36855 36985 36990
refl 36968
law 36992
subst 36971 36967 36855 36991 36993
+ 18164 18572
+ 18308 19189
= 36995 36996
spec 30146 18143 30147
spec 36997 36935 36998
subst 36966 36968 36856 36994 36999
refl 36962
law 37001
subst 36965 36961 36856 37000 37002
+ 18164 18443
+ 18157 19189
= 37004 37005
spec 30146 18140 30147
spec 37006 36936 37007
subst 36960 36962 36857 37003 37008
refl 36956
law 37010
subst 36959 36955 36857 37009 37011
+ 18164 18394
+ 18155 19189
= 37013 37014
spec 30146 18138 30147
spec 37015 36937 37016
subst 36954 36956 36858 37012 37017
refl 36950
law 37019
subst 36953 36949 36858 37018 37020
+ 18164 18392
+ 18154 19189
= 37022 37023
spec 30146 18137 30147
spec 37024 36938 37025
subst 36948 36950 36859 37021 37026
+ 35272 36753
+ 18153 37028
+ 35284 36759
+ 18164 37030
= 37031 19189
= 37030 1
+ 18147 35271
+ 18144 37034
+ 18143 37035
+ 18140 37036
+ 18138 37037
+ 18137 37038
+ 18154 37039
+ 18309 35283
+ 18159 37041
+ 18308 37042
+ 18157 37043
+ 18155 37044
+ 18154 37045
+ 18165 37046
= 37047 1
+ 18154 37038
+ 18137 37049
+ 18165 37045
+ 18154 37051
= 37052 18392
= 37051 1
+ 18154 37037
+ 18138 37055
+ 18165 37044
+ 18155 37057
= 37058 18394
= 37057 1
+ 18154 37036
+ 18140 37061
+ 18165 37043
+ 18157 37063
= 37064 18443
= 37063 1
+ 18154 37035
+ 18143 37067
+ 18165 37042
+ 18308 37069
= 37070 18572
= 37069 1
+ 18154 37034
+ 18144 37073
+ 18165 37041
+ 18159 37075
= 37076 18574
spec 22404 35271 22405
refl 37074
law 37079
subst 37077 37073 36934 37078 37080
spec 22413 37034 22414
subst 37072 37074 36935 37081 37082
refl 37068
law 37084
subst 37071 37067 36935 37083 37085
+ 18165 18572
+ 18308 19191
= 37087 37088
spec 22386 18143 22387
spec 37089 37035 37090
subst 37066 37068 36936 37086 37091
refl 37062
law 37093
subst 37065 37061 36936 37092 37094
spec 22422 37036 22423
subst 37060 37062 36937 37095 37096
refl 37056
law 37098
subst 37059 37055 36937 37097 37099
+ 18165 18394
+ 18155 19191
= 37101 37102
spec 22386 18138 22387
spec 37103 37037 37104
subst 37054 37056 36938 37100 37105
refl 37050
law 37107
subst 37053 37049 36938 37106 37108
spec 22431 37038 22432
subst 37048 37050 36939 37109 37110
+ 35271 36753
+ 18154 37112
+ 35283 36759
+ 18165 37114
= 37115 19191
= 37114 1
+ 18147 18158
+ 18144 37118
+ 18143 37119
+ 18140 37120
+ 18138 37121
+ 18137 37122
+ 18157 37123
+ 18309 18311
+ 18159 37125
+ 18308 37126
+ 18157 37127
+ 18155 37128
+ 18154 37129
+ 18166 37130
= 37131 1
+ 18157 37122
+ 18137 37133
+ 18166 37129
+ 18154 37135
= 37136 18392
= 37135 1
+ 18157 37121
+ 18138 37139
+ 18166 37128
+ 18155 37141
= 37142 18394
= 37141 1
+ 18157 37120
+ 18140 37145
+ 18166 37127
+ 18157 37147
= 37148 18443
= 37147 1
+ 18157 37119
+ 18143 37151
+ 18166 37126
+ 18308 37153
= 37154 18572
= 37153 1
+ 18157 37118
+ 18144 37157
+ 18166 37125
+ 18159 37159
= 37160 18574
+ 18166 18772
+ 18309 19559
= 37162 37163
spec 30469 18147 30470
spec 37164 18158 37165
refl 37158
law 37167
subst 37161 37157 37034 37166 37168
+ 18166 18574
+ 18159 19559
= 37170 37171
spec 30469 18144 30470
spec 37172 37118 37173
subst 37156 37158 37035 37169 37174
refl 37152
law 37176
subst 37155 37151 37035 37175 37177
+ 18166 18572
+ 18308 19559
= 37179 37180
spec 30469 18143 30470
spec 37181 37119 37182
subst 37150 37152 37036 37178 37183
refl 37146
law 37185
subst 37149 37145 37036 37184 37186
+ 18166 18443
+ 18157 19559
= 37188 37189
spec 30469 18140 30470
spec 37190 37120 37191
subst 37144 37146 37037 37187 37192
refl 37140
law 37194
subst 37143 37139 37037 37193 37195
+ 18166 18394
+ 18155 19559
= 37197 37198
spec 30469 18138 30470
spec 37199 37121 37200
subst 37138 37140 37038 37196 37201
refl 37134
law 37203
subst 37137 37133 37038 37202 37204
+ 18166 18392
+ 18154 19559
= 37206 37207
spec 30469 18137 30470
spec 37208 37122 37209
subst 37132 37134 37039 37205 37210
+ 18158 36753
+ 18157 37212
+ 18311 36759
+ 18166 37214
= 37215 19559
= 37214 1
+ 18158 36752
+ 18137 37218
+ 18311 36758
+ 18154 37220
= 37221 18392
= 37220 1
+ 18158 36751
+ 18138 37224
+ 18311 36757
+ 18155 37226
= 37227 18394
= 37226 1
+ 18158 36750
+ 18140 37230
+ 18311 36756
+ 18157 37232
= 37233 18443
= 37232 1
+ 18158 36749
+ 18143 37236
+ 18311 36755
+ 18308 37238
= 37239 18572
= 37238 1
+ 18158 18147
+ 18144 37242
+ 18311 18309
+ 18159 37244
= 37245 18574
+ 1 18311
= 19561 37247
spec 15 18158 1796
spec 37248 18147 37249
refl 37243
law 37251
subst 37246 37242 37118 37250 37252
+ 18311 18574
+ 18159 19561
= 37254 37255
spec 23416 18144 23417
spec 37256 18147 37257
subst 37241 37243 37119 37253 37258
refl 37237
law 37260
subst 37240 37236 37119 37259 37261
+ 18311 18572
+ 18308 19561
= 37263 37264
spec 23416 18143 23417
spec 37265 36749 37266
subst 37235 37237 37120 37262 37267
refl 37231
law 37269
subst 37234 37230 37120 37268 37270
+ 18311 18443
+ 18157 19561
= 37272 37273
spec 23416 18140 23417
spec 37274 36750 37275
subst 37229 37231 37121 37271 37276
refl 37225
law 37278
subst 37228 37224 37121 37277 37279
+ 18311 18394
+ 18155 19561
= 37281 37282
spec 23416 18138 23417
spec 37283 36751 37284
subst 37223 37225 37122 37280 37285
refl 37219
law 37287
subst 37222 37218 37122 37286 37288
spec 23443 36752 23444
subst 37217 37219 37123 37289 37290
refl 37213
law 37292
subst 37216 37212 37123 37291 37293
+ 35283 1
= 37295 23409
spec 32973 18158 32974
spec 37296 36753 37297
subst 37117 37213 37124 37294 37298
subst 37117 37124 37039 37211 37299
refl 37113
law 37301
subst 37116 37112 37039 37300 37302
+ 35284 1
+ 18165 37295
= 37304 37305
spec 23229 35271 23230
spec 37306 36753 37307
subst 37033 37113 37040 37303 37308
subst 37033 37040 36939 37111 37309
refl 37029
law 37311
subst 37032 37028 36939 37310 37312
+ 35285 1
+ 18164 37304
= 37314 37315
spec 32998 35272 32999
spec 37316 36753 37317
subst 36933 37029 36940 37313 37318
subst 36933 36940 36859 37027 37319
refl 36929
law 37321
subst 36932 36928 36859 37320 37322
+ 35286 1
+ 18310 37314
= 37324 37325
spec 23244 35273 23245
spec 37326 36753 37327
subst 36853 36929 36860 37323 37328
subst 36853 36860 36767 36927 37329
refl 36849
law 37331
subst 36852 36848 36767 37330 37332
+ 35287 1
+ 18163 37324
= 37334 37335
spec 23648 35274 23649
spec 37336 36753 37337
subst 36761 36849 36768 37333 37338
subst 36761 36768 35281 36847 37339
+ 35275 527
+ 35287 18124
= 37342 37334
= 18124 1
* 27898 1
* 27904 5
= 37346 1
* 27897 1
+ 24091 37348
* 1330 5
* 27903 5
+ 37350 37351
= 37352 1
+ 18137 37348
+ 18154 37351
= 37355 18392
= 37351 1
* 27896 1
+ 23756 37358
* 27902 5
+ 27940 37360
= 37361 1
+ 18138 37358
+ 18155 37360
= 37364 18394
= 37360 1
* 1301 1
* 27895 1
+ 37367 37368
* 1326 5
* 27901 5
+ 37370 37371
= 37372 1
+ 18140 37368
+ 18157 37371
= 37375 18443
= 37371 1
* 27894 1
+ 28203 37378
* 1250 5
* 27900 5
+ 37380 37381
= 37382 1
+ 18143 37378
+ 18308 37381
= 37385 18572
= 37381 1
* 1317 1
+ 37388 28035
* 780 5
+ 27952 37390
= 37391 1
+ 18144 28035
+ 18159 37390
= 37394 18574
= 37390 1
* 98 801
* 103 828
= 37398 1
* 7606 101
spec 27309 101 27310
* 310 101
* 663 97
= 37403 819
refl 37402
law 37405
subst 37404 310 7606 8646 37406
= 1 37403
spec 27321 101 27324
subst 37408 37402 37397 37409 37406
subst 37399 37402 37400 37407 37410
subst 37399 37400 18147 37401 37411
* 103 677
= 37413 649
refl 28036
law 37415
subst 37414 664 801 23954 37416
spec 27994 1 27995
subst 37396 28036 37397 37417 37418
subst 37396 37397 18147 37412 37419
refl 37393
law 37421
subst 37395 28035 18147 37420 37422
+ 1 37390
= 37391 37424
= 27952 1
* 95 810
= 27962 1
* 7578 103
spec 27354 103 27355
* 319 103
= 27971 801
refl 37431
law 37433
subst 37432 319 7578 8842 37434
= 1 27971
spec 27366 103 27369
subst 37436 37431 37427 37437 37434
subst 37428 37431 37429 37435 37438
subst 37428 37429 18144 37430 37439
* 95 649
= 27986 310
refl 37441
law 37443
subst 37442 649 810 24268 37444
spec 28037 1 28038
subst 37426 37441 37427 37445 37446
subst 37426 37427 18144 37440 37447
refl 37389
law 37449
subst 37425 37388 18144 37448 37450
subst 37392 37393 36749 37423 37451
spec 28048 1 28055
subst 37387 37389 36749 37452 37453
refl 37384
law 37455
subst 37386 37378 36749 37454 37456
+ 1 37381
= 37382 37458
= 37380 1
* 75 827
* 95 1124
= 37462 1
* 7248 94
spec 27416 94 27417
* 279 94
* 309 144
= 37467 1140
refl 37466
law 37469
subst 37468 279 7248 7697 37470
= 1 37467
spec 27428 94 27431
subst 37472 37466 37461 37473 37470
subst 37463 37466 37464 37471 37474
subst 37463 37464 18143 37465 37475
* 95 145
= 37477 319
refl 28204
law 37479
subst 37478 678 827 24898 37480
spec 28096 1 28097
subst 37460 28204 37461 37481 37482
subst 37460 37461 18143 37476 37483
refl 37379
law 37485
subst 37459 28203 18143 37484 37486
subst 37383 37384 36750 37457 37487
spec 28107 1 28115
subst 37377 37379 36750 37488 37489
refl 37374
law 37491
subst 37376 37368 36750 37490 37492
+ 1 37371
= 37372 37494
= 37370 1
* 75 810
* 95 809
= 37498 1
* 7248 103
spec 27416 103 27417
* 279 103
* 309 101
= 37503 801
refl 37502
law 37505
subst 37504 279 7248 7697 37506
= 1 37503
spec 27428 103 27431
subst 37508 37502 37497 37509 37506
subst 37499 37502 37500 37507 37510
subst 37499 37500 18140 37501 37511
* 75 649
* 95 648
= 37514 319
refl 37513
law 37516
subst 37515 649 810 24268 37517
spec 28146 1 28147
subst 37496 37513 37497 37518 37519
subst 37496 37497 18140 37512 37520
refl 37369
law 37522
subst 37495 37367 18140 37521 37523
subst 37373 37374 36751 37493 37524
spec 28157 1 28164
subst 37366 37369 36751 37525 37526
refl 37363
law 37528
subst 37365 37358 36751 37527 37529
+ 1 37360
= 37361 37531
= 27940 1
* 77 819
= 28064 1
* 7247 97
spec 27530 97 27531
* 289 97
= 28073 827
refl 37538
law 37540
subst 37539 289 7247 7572 37541
= 1 28073
spec 23761 97 27542
subst 37543 37538 37534 37544 37541
subst 37535 37538 37536 37542 37545
subst 37535 37536 18138 37537 37546
= 28088 279
refl 23757
law 37549
subst 37548 695 819 24677 37550
spec 28205 1 28206
subst 37533 23757 37534 37551 37552
subst 37533 37534 18138 37547 37553
refl 37359
law 37555
subst 37532 23756 18138 37554 37556
subst 37362 37363 36752 37530 37557
spec 28216 1 28223
subst 37357 37359 36752 37558 37559
refl 37354
law 37561
subst 37356 37348 36752 37560 37562
+ 1 37351
= 37352 37564
= 37350 1
* 77 801
* 75 828
= 37568 1
* 7247 101
spec 27530 101 27531
* 289 101
* 288 97
= 37573 819
refl 37572
law 37575
subst 37574 289 7247 7572 37576
= 1 37573
spec 23761 101 27542
subst 37578 37572 37567 37579 37576
subst 37569 37572 37570 37577 37580
subst 37569 37570 18137 37571 37581
* 75 677
= 37583 279
refl 24092
law 37585
subst 37584 664 801 23954 37586
spec 28254 1 28255
subst 37566 24092 37567 37587 37588
subst 37566 37567 18137 37582 37589
refl 37349
law 37591
subst 37565 24091 18137 37590 37592
subst 37353 37354 36753 37563 37593
spec 28265 1 28272
subst 37347 37349 36753 37594 37595
= 18124 51
refl 527
law 37598
subst 37597 526 27898 28529 37599
subst 37344 37345 36753 37596 37600
refl 37341
law 37602
subst 37343 527 36753 37601 37603
+ 1 18124
= 18125 37605
= 18123 1
* 27241 5
* 27246 17
= 37609 1
* 1310 5
* 27240 5
+ 37611 37612
* 1309 17
* 27245 17
+ 37614 37615
= 37616 1
+ 18148 37612
+ 18163 37615
= 37619 18774
= 37615 1
* 1329 5
* 27239 5
+ 37622 37623
* 1233 17
* 27244 17
+ 37625 37626
= 37627 1
+ 18151 37623
+ 18310 37626
= 37630 19032
= 37626 1
* 27238 5
+ 27252 37633
* 27243 17
+ 28850 37635
= 37636 1
+ 18153 37633
+ 18164 37635
= 37639 19189
= 37635 1
* 1328 5
+ 37350 37642
* 1306 17
* 14118 17
+ 37644 37645
= 37646 1
+ 18154 37642
+ 18165 37645
= 37649 19191
= 37645 1
* 1327 5
+ 37370 37652
* 1307 17
* 762 17
+ 37654 37655
= 37656 1
+ 18157 37652
+ 18166 37655
= 37659 19559
= 37655 1
* 98 802
* 103 824
= 37663 1
* 8014 103
spec 27968 103 27969
* 318 103
* 698 101
= 37668 801
refl 37667
law 37670
subst 37669 318 8014 8836 37671
= 1 37668
spec 27980 103 27981
subst 37673 37667 37662 37674 37671
subst 37664 37667 37665 37672 37675
subst 37664 37665 18158 37666 37676
* 98 663
* 103 681
= 37679 649
refl 37678
law 37681
subst 37680 663 802 24188 37682
spec 27337 5 27338
subst 37661 37678 37662 37683 37684
subst 37661 37662 18158 37677 37685
refl 37658
law 37687
subst 37660 37652 18158 37686 37688
+ 1 37655
= 37656 37690
= 37654 1
* 98 799
= 37693 1
* 7278 101
spec 28011 101 28012
* 423 97
= 37697 819
refl 37503
law 37699
subst 37698 309 7278 8652 37700
= 1 37697
spec 28023 101 28024
subst 37702 37503 37498 37703 37700
subst 37694 37503 37695 37701 37704
subst 37694 37695 18157 37696 37705
* 98 661
= 37707 310
refl 37514
law 37709
subst 37708 648 809 23871 37710
spec 27382 5 27383
subst 37692 37514 37498 37711 37712
subst 37692 37498 18157 37706 37713
refl 37653
law 37715
subst 37691 37370 18157 37714 37716
subst 37657 37658 35271 37689 37717
spec 27393 5 27401
subst 37651 37653 35271 37718 37719
refl 37648
law 37721
subst 37650 37642 35271 37720 37722
+ 1 37645
= 37646 37724
= 37644 1
* 95 806
= 37727 1
* 7250 97
spec 28070 97 28071
* 435 94
= 37731 827
refl 37573
law 37733
subst 37732 288 7250 7581 37734
= 1 37731
spec 28082 97 28083
subst 37736 37573 37568 37737 37734
subst 37728 37573 37729 37735 37738
subst 37728 37729 18154 37730 37739
* 95 646
= 37741 319
refl 37583
law 37743
subst 37742 677 828 24631 37744
spec 27444 5 27445
subst 37726 37583 37568 37745 37746
subst 37726 37568 18154 37740 37747
refl 37643
law 37749
subst 37725 37350 18154 37748 37750
subst 37647 37648 35272 37723 37751
spec 27455 5 27463
subst 37641 37643 35272 37752 37753
refl 37638
law 37755
subst 37640 37633 35272 37754 37756
+ 1 37635
= 37636 37758
= 28850 1
= 28904 1
* 7250 101
spec 28070 101 28071
= 28913 819
refl 27588
law 37765
subst 37764 288 7250 7581 37766
= 1 28913
spec 28082 101 28083
subst 37768 27588 27583 37769 37766
subst 37761 27588 37762 37767 37770
subst 37761 37762 18153 37763 37771
= 28928 319
refl 27599
law 37774
subst 37773 648 809 23871 37775
spec 27496 5 27497
subst 37760 27599 27583 37776 37777
subst 37760 27583 18153 37772 37778
refl 37634
law 37780
subst 37759 27252 18153 37779 37781
subst 37637 37638 35273 37757 37782
spec 27507 5 27515
subst 37632 37634 35273 37783 37784
refl 37629
law 37786
subst 37631 37623 35273 37785 37787
+ 1 37626
= 37627 37789
= 37625 1
* 77 818
* 75 1155
= 37793 1
* 7249 94
spec 28179 94 28180
* 278 94
* 454 144
= 37798 1140
refl 37797
law 37800
subst 37799 278 7249 7691 37801
= 1 37798
spec 28191 94 28192
subst 37803 37797 37792 37804 37801
subst 37794 37797 37795 37802 37805
subst 37794 37795 18151 37796 37806
* 77 694
* 75 164
= 37809 279
refl 37808
law 37811
subst 37810 694 818 24852 37812
spec 27554 5 27555
subst 37791 37808 37792 37813 37814
subst 37791 37792 18151 37807 37815
refl 37624
law 37817
subst 37790 37622 18151 37816 37818
subst 37628 37629 35274 37788 37819
spec 27565 5 27573
subst 37621 37624 35274 37820 37821
refl 37618
law 37823
subst 37620 37612 35274 37822 37824
+ 1 37615
= 37616 37826
= 37614 1
* 77 802
* 75 824
= 37830 1
* 7249 103
spec 28179 103 28180
* 278 103
* 454 101
= 37835 801
refl 37834
law 37837
subst 37836 278 7249 7691 37838
= 1 37835
spec 28191 103 28192
subst 37840 37834 37829 37841 37838
subst 37831 37834 37832 37839 37842
subst 37831 37832 18148 37833 37843
* 77 663
* 75 681
= 37846 279
refl 37845
law 37848
subst 37847 663 802 24188 37849
spec 27604 5 27605
subst 37828 37845 37829 37850 37851
subst 37828 37829 18148 37844 37852
refl 37613
law 37854
subst 37827 37611 18148 37853 37855
subst 37617 37618 35275 37825 37856
spec 27615 5 27622
subst 37610 37613 35275 37857 37858
= 18123 17639
refl 518
law 37861
subst 37860 517 27241 27883 37862
subst 37607 37608 35275 37859 37863
refl 528
law 37865
subst 37606 518 35275 37864 37866
subst 36748 37341 36754 37604 37867
subst 36748 36754 35281 37340 37868
refl 36745
law 37870
subst 36747 528 35281 37869 37871
+ 1 18125
= 18126 37873
= 18122 1
+ 18165 18166
+ 18163 37876
+ 18160 37877
+ 18253 37878
+ 18312 18313
+ 18172 37880
+ 18171 37881
+ 18320 37882
= 37883 1
+ 18166 18252
+ 18165 37885
+ 18163 37886
+ 18160 37887
+ 18169 37888
+ 18313 18319
+ 18312 37890
+ 18172 37891
+ 18171 37892
+ 18314 37893
= 37894 1
+ 18169 37887
+ 18160 37896
+ 18314 37892
+ 18171 37898
= 37899 19780
= 37898 1
+ 18169 37886
+ 18163 37902
+ 18314 37891
+ 18172 37904
= 37905 20243
= 37904 1
+ 18169 37885
+ 18165 37908
+ 18314 37890
+ 18312 37910
= 37911 20502
+ 18314 20504
+ 18313 21076
= 37913 37914
spec 31843 18166 31844
spec 37915 18252 37916
refl 37909
law 37918
subst 37912 37908 18254 37917 37919
+ 18314 20502
+ 18312 21076
= 37921 37922
spec 31843 18165 31844
spec 37923 37885 37924
subst 37907 37909 18255 37920 37925
refl 37903
law 37927
subst 37906 37902 18255 37926 37928
+ 18314 20243
+ 18172 21076
= 37930 37931
spec 31843 18163 31844
spec 37932 37886 37933
subst 37901 37903 18256 37929 37934
refl 37897
law 37936
subst 37900 37896 18256 37935 37937
+ 18314 19780
+ 18171 21076
= 37939 37940
spec 31843 18160 31844
spec 37941 37887 37942
subst 37895 37897 18257 37938 37943
+ 18252 37878
+ 18169 37945
+ 18319 37882
+ 18314 37947
= 37948 21076
= 37947 1
+ 18163 22153
+ 18160 37951
+ 18170 37952
+ 18172 22171
+ 18171 37954
+ 18315 37955
= 37956 1
+ 18170 37951
+ 18160 37958
+ 18315 37954
+ 18171 37960
= 37961 19780
= 37960 1
+ 18170 22153
+ 18163 37964
+ 18315 22171
+ 18172 37966
= 37967 20243
= 37966 1
+ 18170 22152
+ 18165 37970
+ 18315 22170
+ 18312 37972
= 37973 20502
+ 18315 20504
+ 18313 21078
= 37975 37976
spec 23568 18166 23569
spec 37977 18251 37978
refl 37971
law 37980
subst 37974 37970 37885 37979 37981
+ 18315 20502
+ 18312 21078
= 37983 37984
spec 23568 18165 23569
spec 37985 22152 37986
subst 37969 37971 37886 37982 37987
refl 37965
law 37989
subst 37968 37964 37886 37988 37990
spec 23562 22153 23570
subst 37963 37965 37887 37991 37992
refl 37959
law 37994
subst 37962 37958 37887 37993 37995
+ 18315 19780
= 37997 23613
spec 23568 18160 23569
spec 37998 37951 37999
subst 37957 37959 37888 37996 38000
+ 18251 37878
+ 18170 38002
+ 18318 37882
+ 18315 38004
= 38005 21078
= 38004 1
+ 18166 18175
+ 18165 38008
+ 18163 38009
+ 18160 38010
+ 18172 38011
+ 18313 18317
+ 18312 38013
+ 18172 38014
+ 18171 38015
+ 18316 38016
= 38017 1
+ 18172 38010
+ 18160 38019
+ 18316 38015
+ 18171 38021
= 38022 19780
= 38021 1
+ 18172 38009
+ 18163 38025
+ 18316 38014
+ 18172 38027
= 38028 20243
= 38027 1
+ 18172 38008
+ 18165 38031
+ 18316 38013
+ 18312 38033
= 38034 20502
+ 18316 20504
+ 18313 21399
= 38036 38037
spec 22891 18166 22892
spec 38038 18175 38039
refl 38032
law 38041
subst 38035 38031 22152 38040 38042
+ 18316 20502
+ 18312 21399
= 38044 38045
spec 22891 18165 22892
spec 38046 38008 38047
subst 38030 38032 22153 38043 38048
refl 38026
law 38050
subst 38029 38025 22153 38049 38051
spec 22909 38009 22910
subst 38024 38026 37951 38052 38053
refl 38020
law 38055
subst 38023 38019 37951 38054 38056
spec 22918 38010 22919
subst 38018 38020 37952 38057 38058
+ 18175 37878
+ 18172 38060
+ 18317 37882
+ 18316 38062
= 38063 21399
= 38062 1
+ 18175 37877
+ 18160 38066
+ 18317 37881
+ 18171 38068
= 38069 19780
= 38068 1
+ 18175 37876
+ 18163 38072
+ 18317 37880
+ 18172 38074
= 38075 20243
= 38074 1
+ 18175 18166
+ 18165 38078
+ 18317 18313
+ 18312 38080
= 38081 20502
spec 23066 18166 23067
refl 38079
law 38084
subst 38082 38078 38008 38083 38085
+ 18317 20502
= 38087 24464
spec 23080 18165 23081
spec 38088 18166 38089
subst 38077 38079 38009 38086 38090
refl 38073
law 38092
subst 38076 38072 38009 38091 38093
spec 23090 37876 23091
subst 38071 38073 38010 38094 38095
refl 38067
law 38097
subst 38070 38066 38010 38096 38098
spec 23099 37877 23100
subst 38065 38067 38011 38099 38100
refl 38061
law 38102
subst 38064 38060 38011 38101 38103
spec 23180 37878 23186
subst 38007 38061 38012 38104 38105
subst 38007 38012 37952 38059 38106
refl 38003
law 38108
subst 38006 38002 37952 38107 38109
spec 32884 37878 32890
subst 37950 38003 37953 38110 38111
subst 37950 37953 37888 38001 38112
refl 37946
law 38114
subst 37949 37945 37888 38113 38115
spec 32899 37878 32905
subst 37884 37946 37889 38116 38117
subst 37884 37889 18257 37944 38118
+ 18253 508
+ 18320 18121
= 38121 32897
= 18121 1
* 29174 17
* 29177 78
= 38125 1
* 1310 17
* 29173 17
+ 38127 38128
* 29176 78
+ 29191 38130
= 38131 1
+ 18160 38128
+ 18171 38130
= 38134 19780
= 38130 1
* 1308 17
+ 37614 38137
* 1298 78
* 14110 78
+ 38139 38140
= 38141 1
+ 18163 38137
+ 18172 38140
= 38144 20243
= 38140 1
+ 37644 37654
* 1260 78
* 788 78
+ 38148 38149
= 38150 1
+ 18165 37654
+ 18312 38149
= 38153 20502
= 38149 1
* 103 798
= 38156 1
* 7252 97
spec 28867 97 28868
* 680 94
= 38160 827
refl 37697
law 38162
subst 38161 423 7252 7600 38163
= 1 38160
spec 28879 97 28880
subst 38165 37697 37693 38166 38163
subst 38157 37697 38158 38164 38167
subst 38157 38158 18166 38159 38168
* 103 660
= 38170 649
refl 37707
law 38172
subst 38171 661 799 24582 38173
spec 29242 17 29243
subst 38155 37707 37693 38174 38175
subst 38155 37693 18166 38169 38176
refl 38152
law 38178
subst 38154 37654 18166 38177 38179
+ 1 38149
= 38150 38181
= 38148 1
* 98 1173
= 38184 1
* 7251 94
spec 28910 94 28911
* 434 144
= 38188 1140
refl 37731
law 38190
subst 38189 435 7251 7717 38191
= 1 38188
spec 28922 94 28923
subst 38193 37731 37727 38194 38191
subst 38185 37731 38186 38192 38195
subst 38185 38186 18165 38187 38196
* 98 172
= 38198 310
refl 37741
law 38200
subst 38199 646 806 24801 38201
spec 29284 17 29285
subst 38183 37741 37727 38202 38203
subst 38183 37727 18165 38197 38204
refl 38147
law 38206
subst 38182 37644 18165 38205 38207
subst 38151 38152 37876 38180 38208
spec 29295 17 29303
subst 38146 38147 37876 38209 38210
refl 38143
law 38212
subst 38145 38137 37876 38211 38213
+ 1 38140
= 38141 38215
= 38139 1
* 95 807
= 38218 1
* 7279 101
spec 28968 101 28969
* 422 97
= 38222 819
refl 37835
law 38224
subst 38223 454 7279 8620 38225
= 1 38222
spec 28980 101 28981
subst 38227 37835 37830 38228 38225
subst 38219 37835 38220 38226 38229
subst 38219 38220 18163 38221 38230
* 95 645
= 38232 319
refl 37846
law 38234
subst 38233 681 824 23815 38235
spec 27496 17 27497
subst 38217 37846 37830 38236 38237
subst 38217 37830 18163 38231 38238
refl 38138
law 38240
subst 38216 37614 18163 38239 38241
subst 38142 38143 37877 38214 38242
spec 29351 17 29352
subst 38136 38138 37877 38243 38244
refl 38133
law 38246
subst 38135 38128 37877 38245 38247
+ 1 38130
= 38131 38249
= 29191 1
* 77 816
= 29312 1
* 8015 103
spec 29017 103 29018
* 450 103
= 29321 801
refl 38256
law 38258
subst 38257 450 8015 8822 38259
= 1 29321
spec 29029 103 29030
subst 38261 38256 38252 38262 38259
subst 38253 38256 38254 38260 38263
subst 38253 38254 18160 38255 38264
* 77 698
= 29336 279
refl 38266
law 38268
subst 38267 698 816 24137 38269
spec 27604 17 27605
subst 38251 38266 38252 38270 38271
subst 38251 38252 18160 38265 38272
refl 38129
law 38274
subst 38250 38127 18160 38273 38275
subst 38132 38133 37878 38248 38276
spec 29400 17 29401
subst 38126 38129 37878 38277 38278
= 18121 17701
refl 508
law 38281
subst 38280 507 29174 29512 38282
subst 38123 38124 37878 38279 38283
refl 38120
law 38285
subst 38122 508 37878 38284 38286
+ 1 18121
= 18122 38288
= 18120 1
* 28821 78
* 28825 77
= 38292 1
* 1300 78
* 28820 78
+ 38294 38295
* 1330 77
* 28824 77
+ 38297 38298
= 38299 1
+ 18169 38295
+ 18314 38298
= 38302 21076
= 38298 1
* 1301 78
* 28819 78
+ 38305 38306
* 1326 77
* 28823 77
+ 38308 38309
= 38310 1
+ 18170 38306
+ 18315 38309
= 38313 21078
= 38309 1
+ 38139 28853
* 1297 77
* 14106 77
+ 38317 38318
= 38319 1
+ 18172 28853
+ 18316 38318
= 38322 21399
= 38318 1
* 103 1242
= 38325 1
* 7254 94
spec 29217 94 29218
* 505 144
= 38329 1140
refl 28914
law 38331
subst 38330 434 7254 7711 38332
= 1 38329
spec 29229 94 29230
subst 38334 28914 28905 38335 38332
subst 38326 28914 38327 38333 38336
subst 38326 38327 18175 38328 38337
* 103 657
= 38339 649
refl 28929
law 38341
subst 38340 660 798 24762 38342
spec 28893 78 28894
subst 38324 28929 28905 38343 38344
subst 38324 28905 18175 38338 38345
refl 38321
law 38347
subst 38323 28853 18175 38346 38348
+ 1 38318
= 38319 38350
= 38317 1
* 98 1329
= 38353 1
* 7253 97
spec 29259 97 29260
* 420 94
= 38357 827
refl 38222
law 38359
subst 38358 422 7253 7609 38360
= 1 38357
spec 29271 97 29272
subst 38362 38222 38218 38363 38360
subst 38354 38222 38355 38361 38364
subst 38354 38355 18172 38356 38365
* 98 511
= 38367 310
refl 38232
law 38369
subst 38368 645 807 24543 38370
spec 28935 78 28936
subst 38352 38232 38218 38371 38372
subst 38352 38218 18172 38366 38373
refl 38316
law 38375
subst 38351 38139 18172 38374 38376
subst 38320 38321 18251 38349 38377
spec 28946 78 28953
subst 38315 38316 18251 38378 38379
refl 38312
law 38381
subst 38314 38306 18251 38380 38382
+ 1 38309
= 38310 38384
= 38308 1
* 75 825
* 95 1300
= 38388 1
* 8017 103
spec 29318 103 29319
* 449 103
* 432 101
= 38393 801
refl 38392
law 38395
subst 38394 449 8017 8816 38396
= 1 38393
spec 29330 103 29331
subst 38398 38392 38387 38399 38396
subst 38389 38392 38390 38397 38400
subst 38389 38390 18170 38391 38401
* 75 680
* 95 497
= 38404 319
refl 38403
law 38406
subst 38405 680 825 24099 38407
spec 28146 78 28147
subst 38386 38403 38387 38408 38409
subst 38386 38387 18170 38402 38410
refl 38307
law 38412
subst 38385 38305 18170 38411 38413
subst 38311 38312 18252 38383 38414
spec 29001 78 29002
subst 38304 38307 18252 38415 38416
refl 38301
law 38418
subst 38303 38295 18252 38417 38419
+ 1 38298
= 38299 38421
= 38297 1
* 77 815
* 75 1320
= 38425 1
* 8016 101
spec 29367 101 29368
* 453 101
* 8004 97
= 38430 819
refl 38429
law 38432
subst 38431 453 8016 8626 38433
= 1 38430
spec 29379 101 29380
subst 38435 38429 38424 38436 38433
subst 38426 38429 38427 38434 38437
subst 38426 38427 18169 38428 38438
* 77 697
* 75 520
= 38441 279
refl 38440
law 38443
subst 38442 697 815 23769 38444
spec 28254 78 28255
subst 38423 38440 38424 38445 38446
subst 38423 38424 18169 38439 38447
refl 38296
law 38449
subst 38422 38294 18169 38448 38450
subst 38300 38301 18253 38420 38451
spec 29050 78 29051
subst 38293 38296 18253 38452 38453
= 18120 7247
refl 500
law 38456
subst 38455 499 28821 29162 38457
subst 38290 38291 18253 38454 38458
refl 509
law 38460
subst 38289 500 18253 38459 38461
subst 37875 38120 37879 38287 38462
subst 37875 37879 18257 38119 38463
refl 529
law 38465
subst 37874 509 18257 38464 38466
subst 35270 36745 35282 37872 38467
subst 35270 35282 18269 36744 38468
refl 543
law 38470
subst 35269 529 18269 38469 38471
subst 18135 33094 29533 35267 38472
subst 18135 29533 18214 33093 38473
subst 18135 18214 558 29532 38474
mp 559 1796 38475
* 495 5
* 503 1
+ 38477 38478
* 498 5
* 506 1
+ 38480 38481
+ 38479 38482
* 521 78
* 512 17
+ 38484 38485
* 524 78
* 515 17
+ 38487 38488
+ 38486 38489
* 498 78
* 506 17
+ 38491 38492
+ 38490 38493
+ 38483 38494
* 512 5
* 521 1
+ 38496 38497
* 515 5
* 524 1
+ 38499 38500
+ 38498 38501
* 506 5
* 498 1
+ 38503 38504
+ 38502 38505
+ 38495 38506
+ 38507 575
* 503 5
* 495 1
+ 38509 38510
+ 38511 38505
* 512 78
* 521 17
+ 38513 38514
* 515 78
* 524 17
+ 38516 38517
+ 38515 38518
* 506 78
* 498 17
+ 38520 38521
+ 38519 38522
+ 38512 38523
* 521 5
* 512 1
+ 38525 38526
* 524 5
* 515 1
+ 38528 38529
+ 38527 38530
+ 38531 38482
+ 38524 38532
+ 38533 592
= 38508 38534
+ 567 38533
+ 584 38507
= 38536 38537
* 10079 17
* 10083 5
+ 38539 38540
* 10089 77
* 10094 78
+ 38542 38543
+ 38541 38544
+ 38545 18125
* 10081 17
* 10077 5
+ 38547 38548
* 10082 17
* 10078 5
+ 38550 38551
+ 38549 38552
* 10091 77
* 10086 78
+ 38554 38555
* 10092 77
* 10087 78
+ 38557 38558
+ 38556 38559
* 10082 77
* 10078 78
+ 38561 38562
+ 38560 38563
+ 38553 38564
* 10086 17
* 10091 5
+ 38566 38567
* 10087 17
* 10092 5
+ 38569 38570
+ 38568 38571
* 10078 17
* 10082 5
+ 38573 38574
+ 38572 38575
+ 38565 38576
+ 38546 38577
* 10083 17
* 10079 5
+ 38579 38580
* 10094 77
* 10089 78
+ 38582 38583
+ 38581 38584
+ 38585 18220
* 10077 17
* 10081 5
+ 38587 38588
+ 38589 38575
* 10086 77
* 10091 78
+ 38591 38592
* 10087 77
* 10092 78
+ 38594 38595
+ 38593 38596
* 10078 77
* 10082 78
+ 38598 38599
+ 38597 38600
+ 38590 38601
* 10091 17
* 10086 5
+ 38603 38604
* 10092 17
* 10087 5
+ 38606 38607
+ 38605 38608
+ 38609 38552
+ 38602 38610
+ 38586 38611
= 38578 38612
+ 38611 1
* 144 8011
* 94 8036
+ 38615 38616
* 97 7244
* 101 7267
+ 38618 38619
+ 38617 38620
+ 38621 18227
+ 38577 38622
= 38614 38623
+ 38546 1
+ 38586 38622
= 38625 38626
imp 38624 38627
imp 38613 38628
* 10177 78
* 10179 17
+ 38630 38631
* 10183 75
* 10186 77
+ 38633 38634
+ 38632 38635
* 10186 78
* 10183 17
+ 38637 38638
+ 38636 38639
* 9979 78
* 9971 17
+ 38641 38642
* 495 78
* 503 17
+ 38644 38645
+ 38643 38646
* 691 75
* 674 77
+ 38648 38649
* 787 75
* 778 77
+ 38651 38652
+ 38650 38653
* 495 75
* 503 77
+ 38655 38656
+ 38654 38657
+ 38647 38658
* 674 78
* 691 17
+ 38660 38661
* 778 78
* 787 17
+ 38663 38664
+ 38662 38665
* 503 78
* 495 17
+ 38667 38668
+ 38666 38669
+ 38659 38670
+ 38640 38671
* 10179 78
* 10177 17
+ 38673 38674
* 10186 75
* 10183 77
+ 38676 38677
+ 38675 38678
* 10183 78
* 10186 17
+ 38680 38681
+ 38679 38682
* 9971 78
* 9979 17
+ 38684 38685
+ 38686 38669
* 674 75
* 691 77
+ 38688 38689
* 778 75
* 787 77
+ 38691 38692
+ 38690 38693
* 503 75
* 495 77
+ 38695 38696
+ 38694 38697
+ 38687 38698
* 691 78
* 674 17
+ 38700 38701
* 787 78
* 778 17
+ 38703 38704
+ 38702 38705
+ 38706 38646
+ 38699 38707
+ 38683 38708
= 38672 38709
+ 38708 1
+ 38671 5
= 38711 38712
+ 38640 1
+ 38683 5
= 38714 38715
imp 38713 38716
imp 38710 38717
all 38718
* 10270 77
* 10272 78
+ 38720 38721
* 10278 95
* 10283 75
+ 38723 38724
+ 38722 38725
* 10283 77
* 10278 78
+ 38727 38728
+ 38726 38729
+ 38730 17
* 10272 77
* 10270 78
+ 38732 38733
* 10283 95
* 10278 75
+ 38735 38736
+ 38734 38737
* 10278 77
* 10283 78
+ 38739 38740
+ 38738 38741
* 10024 77
* 10033 78
+ 38743 38744
* 10081 77
* 10077 78
+ 38746 38747
+ 38745 38748
* 10275 95
* 10280 75
+ 38750 38751
* 10276 95
* 10281 75
+ 38753 38754
+ 38752 38755
* 10081 95
* 10077 75
+ 38757 38758
+ 38756 38759
+ 38749 38760
* 10280 77
* 10275 78
+ 38762 38763
* 10281 77
* 10276 78
+ 38765 38766
+ 38764 38767
* 10077 77
* 10081 78
+ 38769 38770
+ 38768 38771
+ 38761 38772
+ 38742 38773
= 38731 38774
+ 38773 1
= 38776 18
+ 38730 1
+ 38742 5
= 38778 38779
imp 38777 38780
imp 38775 38781
all 38782
all 38783
* 9980 75
* 9972 77
+ 38785 38786
* 9999 98
* 9990 95
+ 38788 38789
+ 38787 38790
* 9990 75
* 9999 77
+ 38792 38793
+ 38791 38794
+ 38795 17
* 9972 75
* 9980 77
+ 38797 38798
* 9990 98
* 9999 95
+ 38800 38801
+ 38799 38802
* 9999 75
* 9990 77
+ 38804 38805
+ 38803 38806
+ 38807 78
= 38796 38808
+ 38795 1
+ 38807 5
= 38810 38811
imp 82 38812
imp 38809 38813
all 38814
all 38815
all 38816
* 10034 95
* 10025 75
+ 38818 38819
* 10059 103
* 10047 98
+ 38821 38822
+ 38820 38823
* 10047 95
* 10059 75
+ 38825 38826
+ 38824 38827
+ 38828 17
= 38829 79
+ 38828 1
= 38831 84
imp 82 38832
imp 38830 38833
all 38834
all 38835
all 38836
all 38837
spec 92 567 1796
spec 38838 584 38839
spec 38817 38507 38840
spec 38784 38533 38841
spec 38719 592 38842
spec 38629 575 38843
+ 528 38532
+ 549 38506
= 38845 38846
+ 566 38524
+ 583 38495
= 38848 38849
+ 38545 38565
+ 38585 38602
= 38851 38852
+ 18125 1
+ 18220 38610
= 38854 38855
+ 38565 1
+ 38546 38857
= 38858 38612
imp 38856 38859
imp 38853 38860
+ 38636 38659
+ 38679 38699
= 38862 38863
+ 38639 1
+ 38682 5
= 38865 38866
+ 38659 1
+ 38640 38868
+ 38699 5
+ 38683 38870
= 38869 38871
imp 38867 38872
imp 38864 38873
all 38874
* 10033 77
* 10024 78
+ 38876 38877
+ 38878 38771
* 10280 95
* 10275 75
+ 38880 38881
* 10281 95
* 10276 75
+ 38883 38884
+ 38882 38885
* 10077 95
* 10081 75
+ 38887 38888
+ 38886 38889
+ 38879 38890
+ 38726 38891
+ 38738 38761
= 38892 38893
+ 38729 1
= 38895 18
+ 38891 1
+ 38730 38897
+ 38738 17
+ 38761 5
+ 38899 38900
= 38898 38901
imp 38896 38902
imp 38894 38903
all 38904
all 38905
* 9968 75
* 9976 77
+ 38907 38908
* 9971 75
* 9979 77
+ 38910 38911
+ 38909 38912
* 9985 98
* 9994 95
+ 38914 38915
* 9988 98
* 9997 95
+ 38917 38918
+ 38916 38919
* 9971 98
* 9979 95
+ 38921 38922
+ 38920 38923
+ 38913 38924
+ 38791 38925
* 9976 75
* 9968 77
+ 38927 38928
* 9979 75
* 9971 77
+ 38930 38931
+ 38929 38932
* 9994 98
* 9985 95
+ 38934 38935
* 9997 98
* 9988 95
+ 38937 38938
+ 38936 38939
* 9979 98
* 9971 95
+ 38941 38942
+ 38940 38943
+ 38933 38944
+ 38803 38945
= 38926 38946
+ 38791 78
+ 38925 1
+ 38948 38949
+ 38803 17
+ 38945 5
+ 38951 38952
= 38950 38953
imp 82 38954
imp 38947 38955
all 38956
all 38957
all 38958
+ 38824 77
* 10025 95
* 10034 75
+ 38961 38962
* 10047 103
* 10059 98
+ 38964 38965
+ 38963 38966
* 10032 95
* 10023 75
+ 38968 38969
* 10033 95
* 10024 75
+ 38971 38972
+ 38970 38973
* 10055 103
* 10043 98
+ 38975 38976
* 10057 103
* 10045 98
+ 38978 38979
+ 38977 38980
* 10033 103
* 10024 98
+ 38982 38983
+ 38981 38984
+ 38974 38985
+ 38967 38986
= 38960 38987
+ 38824 78
+ 38989 259
+ 38967 17
+ 38986 5
+ 38991 38992
= 38990 38993
imp 82 38994
imp 38988 38995
all 38996
all 38997
all 38998
all 38999
* 10136 98
* 10129 95
+ 39001 39002
* 10159 101
* 10148 103
+ 39004 39005
+ 39003 39006
+ 39007 77
* 10129 98
* 10136 95
+ 39009 39010
* 10148 101
* 10159 103
+ 39012 39013
+ 39011 39014
+ 39015 75
= 39008 39016
+ 39007 78
+ 39018 259
+ 39015 17
+ 39020 262
= 39019 39021
imp 82 39022
imp 39017 39023
all 39024
all 39025
all 39026
all 39027
all 39028
* 10229 103
* 10222 98
+ 39030 39031
* 10252 97
* 10241 101
+ 39033 39034
+ 39032 39035
+ 39036 77
= 39037 256
+ 39036 78
+ 39039 259
= 39040 263
imp 82 39041
imp 39038 39042
all 39043
all 39044
all 39045
all 39046
all 39047
all 39048
spec 273 566 1796
spec 39049 583 39050
spec 39029 38495 39051
spec 39000 38524 39052
spec 38959 528 39053
spec 38906 549 39054
spec 38875 38506 39055
spec 38861 38532 39056
+ 565 38523
+ 582 38494
= 39058 39059
+ 562 38512
+ 579 38483
= 39061 39062
+ 38541 38553
+ 38581 38590
= 39064 39065
+ 38544 1
+ 38584 38601
= 39067 39068
+ 38553 1
+ 38545 39070
= 39071 38852
imp 39069 39072
imp 39066 39073
+ 38632 38647
+ 38675 38687
= 39075 39076
+ 38635 1
+ 38678 5
= 39078 39079
+ 38647 1
+ 38636 39081
+ 38687 5
+ 38679 39083
= 39082 39084
imp 39080 39085
imp 39077 39086
all 39087
+ 38722 38879
+ 38734 38749
= 39089 39090
+ 38725 1
= 39092 18
+ 38879 1
+ 38726 39094
+ 38734 17
+ 38749 5
+ 39096 39097
= 39095 39098
imp 39093 39099
imp 39091 39100
all 39101
all 39102
+ 38787 38913
+ 38799 38933
= 39104 39105
+ 38787 78
+ 38913 1
+ 39107 39108
+ 38799 17
+ 38933 5
+ 39110 39111
= 39109 39112
imp 82 39113
imp 39106 39114
all 39115
all 39116
all 39117
+ 38820 77
+ 38963 38974
= 39119 39120
+ 38820 78
+ 39122 259
+ 38963 17
+ 38974 5
+ 39124 39125
= 39123 39126
imp 82 39127
imp 39121 39128
all 39129
all 39130
all 39131
all 39132
+ 39003 77
+ 39011 75
= 39134 39135
+ 39003 78
+ 39137 259
+ 39011 17
+ 39139 262
= 39138 39140
imp 82 39141
imp 39136 39142
all 39143
all 39144
all 39145
all 39146
all 39147
+ 39032 77
= 39149 256
+ 39032 78
+ 39151 259
= 39152 263
imp 82 39153
imp 39150 39154
all 39155
all 39156
all 39157
all 39158
all 39159
all 39160
spec 273 562 1796
spec 39161 579 39162
spec 39148 38483 39163
spec 39133 38512 39164
spec 39118 565 39165
spec 39103 582 39166
spec 39088 38494 39167
spec 39074 38523 39168
* 10083 1
+ 38539 39170
* 10077 1
+ 38547 39172
* 10078 1
+ 38550 39174
+ 39173 39175
+ 39171 39176
* 10079 1
+ 38579 39178
* 10081 1
+ 38587 39180
* 10082 1
+ 38573 39182
+ 39181 39183
+ 39179 39184
= 39177 39185
* 10177 5
* 10179 1
+ 39187 39188
* 9979 5
* 9971 1
+ 39190 39191
+ 39192 38479
+ 39189 39193
* 10179 5
* 10177 1
+ 39195 39196
* 9971 5
* 9979 1
+ 39198 39199
+ 39200 38511
+ 39197 39201
= 39194 39202
all 39203
+ 10024 17
* 39205 5
* 10272 1
+ 39206 39207
* 10033 5
* 10024 1
+ 39209 39210
+ 38548 57
+ 39211 39212
+ 39208 39213
* 10272 5
* 39205 1
+ 39215 39216
* 10024 5
* 10033 1
+ 39218 39219
+ 56 39172
+ 39220 39221
+ 39217 39222
= 39214 39223
all 39224
all 39225
+ 9976 17
* 39227 5
+ 9968 78
* 39229 1
+ 39228 39230
* 9968 5
* 9976 1
+ 39232 39233
+ 39234 282
+ 39231 39235
* 39229 5
* 39227 1
+ 39237 39238
* 9976 5
* 9968 1
+ 39240 39241
+ 39242 292
+ 39239 39243
= 39236 39244
all 39245
all 39246
all 39247
+ 10032 17
* 39249 5
+ 39250 276
* 10032 1
+ 278 39252
+ 39253 282
+ 39251 39254
* 39249 1
+ 285 39256
* 10032 5
+ 39258 289
+ 39259 292
+ 39257 39260
= 39255 39261
all 39262
all 39263
all 39264
all 39265
spec 300 495 1796
spec 39266 503 39267
spec 39248 506 39268
spec 39226 498 39269
spec 39204 5 39270
spec 39186 1 39271
mp 39063 39169 39272
* 10094 1
+ 38542 39274
* 10086 1
+ 38554 39276
* 10087 1
+ 38557 39278
+ 39277 39279
+ 38561 39174
+ 39280 39281
+ 39275 39282
* 10089 1
+ 38582 39284
* 10091 1
+ 38591 39286
* 10092 1
+ 38594 39288
+ 39287 39289
+ 38598 39182
+ 39290 39291
+ 39285 39292
= 39283 39293
* 10183 5
* 10186 1
+ 39295 39296
* 691 5
* 674 1
+ 39298 39299
* 787 5
* 778 1
+ 39301 39302
+ 39300 39303
+ 39304 38479
+ 39297 39305
* 10186 5
* 10183 1
+ 39307 39308
* 674 5
* 691 1
+ 39310 39311
* 778 5
* 787 1
+ 39313 39314
+ 39312 39315
+ 39316 38511
+ 39309 39317
= 39306 39318
all 39319
+ 10277 17
* 39321 5
* 10283 1
+ 39322 39323
* 10280 5
* 10275 1
+ 39325 39326
* 10281 5
* 10276 1
+ 39328 39329
+ 39327 39330
+ 39331 39212
+ 39324 39332
* 10283 5
* 39321 1
+ 39334 39335
* 10275 5
* 10280 1
+ 39337 39338
* 10276 5
* 10281 1
+ 39340 39341
+ 39339 39342
+ 39343 39221
+ 39336 39344
= 39333 39345
all 39346
all 39347
+ 9998 17
* 39349 5
+ 9989 78
* 39351 1
+ 39350 39352
* 9985 5
* 9994 1
+ 39354 39355
* 9988 5
* 9997 1
+ 39357 39358
+ 39356 39359
+ 39360 282
+ 39353 39361
* 39351 5
* 39349 1
+ 39363 39364
* 9994 5
* 9985 1
+ 39366 39367
* 9997 5
* 9988 1
+ 39369 39370
+ 39368 39371
+ 39372 292
+ 39365 39373
= 39362 39374
all 39375
all 39376
all 39377
+ 10058 17
* 39379 5
+ 10043 77
+ 39381 78
* 39382 1
+ 39380 39383
* 10043 5
* 10055 1
+ 39385 39386
* 10057 1
+ 278 39388
+ 39387 39389
+ 39390 282
+ 39384 39391
* 39382 5
* 39379 1
+ 39393 39394
* 10055 5
* 10043 1
+ 39396 39397
* 10057 5
+ 39399 289
+ 39398 39400
+ 39401 292
+ 39395 39402
= 39392 39403
all 39404
all 39405
all 39406
all 39407
+ 10155 75
+ 39409 17
* 39410 5
+ 10144 77
+ 39412 78
* 39413 1
+ 39411 39414
* 10144 5
* 10155 1
+ 39416 39417
+ 39418 280
+ 39419 282
+ 39415 39420
* 39413 5
* 39410 1
+ 39422 39423
* 10155 5
* 10144 1
+ 39425 39426
+ 39427 290
+ 39428 292
+ 39424 39429
= 39421 39430
all 39431
all 39432
all 39433
all 39434
all 39435
+ 10248 75
+ 39437 17
* 39438 5
+ 39439 307
* 10248 1
+ 309 39441
+ 39442 280
+ 39443 282
+ 39440 39444
* 39438 1
+ 315 39446
* 10248 5
+ 39448 319
+ 39449 290
+ 39450 292
+ 39447 39451
= 39445 39452
all 39453
all 39454
all 39455
all 39456
all 39457
all 39458
spec 331 521 1796
spec 39459 512 39460
spec 39436 524 39461
spec 39408 515 39462
spec 39378 506 39463
spec 39348 498 39464
spec 39320 78 39465
spec 39294 17 39466
mp 39060 39273 39467
mp 38850 39057 39468
= 38846 38845
+ 18220 1
+ 18125 38576
= 39471 39472
= 39472 39471
imp 39473 39474
+ 38682 1
+ 38639 5
= 39476 39477
= 39477 39476
imp 39478 39479
all 39480
+ 38741 1
= 39482 18
= 18 39482
imp 39483 39484
all 39485
all 39486
spec 337 549 1796
spec 39487 528 39488
spec 39481 38532 39489
spec 39475 38506 39490
+ 18218 39274
+ 38603 39276
+ 38606 39278
+ 39493 39494
+ 39495 39175
+ 39492 39496
+ 18123 39284
+ 38566 39286
+ 38569 39288
+ 39499 39500
+ 39501 39183
+ 39498 39502
= 39497 39503
spec 39320 5 39465
spec 39504 1 39505
mp 39470 39491 39506
mp 38847 39469 39507
mp 38538 38844 39508
+ 38479 38486
+ 39510 38489
+ 38493 38498
+ 39512 38501
+ 39511 39513
+ 39514 575
+ 38511 38515
+ 39516 38518
+ 38522 38527
+ 39518 38530
+ 39517 39519
+ 39520 592
= 39515 39521
+ 38507 39520
+ 38533 39514
= 39523 39524
+ 38549 38556
+ 39526 38559
+ 38563 38568
+ 39528 38571
+ 39527 39529
+ 38611 39530
+ 38589 38593
+ 39532 38596
+ 38600 38605
+ 39534 38608
+ 39533 39535
+ 38577 39536
= 39531 39537
+ 39536 1
+ 39530 38622
= 39539 39540
imp 39541 38624
imp 39538 39542
+ 38643 38650
+ 39544 38653
+ 38657 38662
+ 39546 38665
+ 39545 39547
+ 38708 39548
+ 38686 38690
+ 39550 38693
+ 38697 38702
+ 39552 38705
+ 39551 39553
+ 38671 39554
= 39549 39555
+ 39554 1
+ 39548 5
= 39557 39558
imp 39559 38713
imp 39556 39560
all 39561
+ 38773 17
* 10275 77
* 10280 78
+ 39564 39565
* 10276 77
* 10281 78
+ 39567 39568
+ 39566 39569
+ 39570 38748
+ 38891 39571
+ 38745 38752
+ 39573 38755
+ 38759 38764
+ 39575 38767
+ 39574 39576
+ 39572 39577
= 39563 39578
+ 39577 1
= 39580 18
+ 39572 5
= 38776 39582
imp 39581 39583
imp 39579 39584
all 39585
all 39586
* 9985 75
* 9994 77
+ 39588 39589
* 9988 75
* 9997 77
+ 39591 39592
+ 39590 39593
+ 39594 38912
+ 38945 39595
+ 39596 17
* 9994 75
* 9985 77
+ 39598 39599
* 9997 75
* 9988 77
+ 39601 39602
+ 39600 39603
+ 39604 38932
+ 38925 39605
+ 39606 78
= 39597 39607
+ 39596 1
+ 39606 5
= 39609 39610
imp 82 39611
imp 39608 39612
all 39613
all 39614
all 39615
* 10043 95
* 10055 75
+ 39617 39618
* 10045 95
* 10057 75
+ 39620 39621
+ 39619 39622
* 10024 95
* 10033 75
+ 39624 39625
+ 39623 39626
+ 38986 39627
+ 39628 17
= 39629 79
+ 39628 1
= 39631 84
imp 82 39632
imp 39630 39633
all 39634
all 39635
all 39636
all 39637
spec 92 38507 1796
spec 39638 38533 39639
spec 39616 39514 39640
spec 39587 39520 39641
spec 39562 592 39642
spec 39543 575 39643
+ 38605 1
+ 39645 38552
+ 38602 39646
+ 39647 39530
+ 39534 1
+ 39533 39649
+ 38577 39650
= 39648 39651
+ 38702 1
+ 39653 38646
+ 38699 39654
+ 39546 5
+ 39545 39656
+ 39655 39657
+ 38662 5
+ 39659 38669
+ 38659 39660
+ 39552 1
+ 39551 39662
+ 39661 39663
= 39658 39664
all 39665
+ 25 38771
+ 38761 39667
+ 38878 38882
+ 39669 38885
+ 38889 39566
+ 39671 5
+ 39670 39672
+ 39668 39673
+ 39566 5
+ 39675 38748
+ 38891 39676
+ 38759 17
+ 39678 1
+ 39574 39679
+ 39677 39680
= 39674 39681
all 39682
all 39683
+ 25 38912
+ 38945 39685
+ 38909 38916
+ 39687 38919
+ 38923 78
+ 39689 5
+ 39688 39690
+ 39686 39691
+ 355 38932
+ 38925 39693
+ 38929 38936
+ 39695 38939
+ 38943 17
+ 39697 1
+ 39696 39698
+ 39694 39699
= 39692 39700
all 39701
all 39702
all 39703
+ 38981 77
+ 38974 39705
+ 25 39626
+ 39706 39707
* 10023 95
* 10032 75
+ 39709 39710
* 10043 103
* 10055 98
+ 39712 39713
+ 39711 39714
* 10045 103
* 10057 98
+ 39716 39717
+ 39715 39718
* 10024 103
* 10033 98
+ 39720 39721
+ 39722 78
+ 39723 5
+ 39719 39724
+ 39708 39725
+ 39711 39626
+ 39714 39718
+ 39728 39722
+ 39727 39729
+ 355 38973
+ 39730 39731
+ 38970 38977
+ 39733 38980
+ 39734 361
+ 39732 39735
= 39726 39736
all 39737
all 39738
all 39739
all 39740
* 10135 98
* 10128 95
+ 39742 39743
* 9968 98
* 9976 95
+ 39745 39746
+ 39744 39747
* 10155 101
* 10144 103
+ 39749 39750
* 10157 101
* 10146 103
+ 39752 39753
+ 39751 39754
+ 39755 77
+ 39748 39756
* 9976 98
* 9968 95
+ 39758 39759
+ 25 39760
+ 39757 39761
* 10128 98
* 10135 95
+ 39763 39764
* 10144 101
* 10155 103
+ 39766 39767
+ 39765 39768
* 10146 101
* 10157 103
+ 39770 39771
+ 39769 39772
+ 39773 348
+ 39762 39774
+ 39765 39760
+ 39768 39772
+ 39777 75
+ 39776 39778
+ 355 39747
+ 39779 39780
+ 39744 39751
+ 39782 39754
+ 39783 361
+ 39781 39784
= 39775 39785
all 39786
all 39787
all 39788
all 39789
all 39790
* 10228 103
* 10221 98
+ 39792 39793
* 10023 103
* 10032 98
+ 39795 39796
+ 39794 39797
* 10248 97
* 10237 101
+ 39799 39800
* 10250 97
* 10239 101
+ 39802 39803
+ 39801 39804
+ 39805 77
+ 39798 39806
* 10032 103
* 10023 98
+ 39808 39809
+ 25 39810
+ 39807 39811
* 10221 103
* 10228 98
+ 39813 39814
* 10237 97
* 10248 101
+ 39816 39817
+ 39815 39818
+ 39819 95
+ 39820 348
+ 39812 39821
+ 39815 39810
+ 39818 95
+ 39824 75
+ 39823 39825
+ 355 39797
+ 39826 39827
+ 39794 39801
+ 39829 39804
+ 39830 361
+ 39828 39831
= 39822 39832
all 39833
all 39834
all 39835
all 39836
all 39837
all 39838
* 10326 101
* 10319 103
+ 39840 39841
* 10128 101
* 10135 103
+ 39843 39844
+ 39842 39845
* 10346 94
* 10335 97
+ 39847 39848
+ 39849 98
+ 39850 77
+ 39846 39851
* 10135 101
* 10128 103
+ 39853 39854
+ 25 39855
+ 39852 39856
* 10319 101
* 10326 103
+ 39858 39859
* 10335 94
* 10346 97
+ 39861 39862
+ 39860 39863
+ 39864 95
+ 39865 348
+ 39857 39866
+ 39860 39855
+ 39863 95
+ 39869 75
+ 39868 39870
+ 355 39845
+ 39871 39872
+ 39842 39849
+ 39874 98
+ 39875 361
+ 39873 39876
= 39867 39877
all 39878
all 39879
all 39880
all 39881
all 39882
all 39883
all 39884
* 10414 97
* 10407 101
+ 39886 39887
* 10221 97
* 10228 101
+ 39889 39890
+ 39888 39891
* 10428 144
+ 10318 16654
* 39894 94
+ 39893 39895
+ 39896 98
+ 39897 77
+ 39892 39898
* 10228 97
* 10221 101
+ 39900 39901
+ 25 39902
+ 39899 39903
* 10407 97
* 10414 101
+ 39905 39906
+ 39907 103
+ 39908 95
+ 39909 348
+ 39904 39910
+ 39907 39902
+ 39912 353
+ 355 39891
+ 39913 39914
+ 39888 39896
+ 39916 98
+ 39917 361
+ 39915 39918
= 39911 39919
all 39920
all 39921
all 39922
all 39923
all 39924
all 39925
all 39926
all 39927
* 10496 94
* 10489 97
+ 39929 39930
* 10319 94
* 10326 97
+ 39932 39933
+ 39931 39934
+ 39935 341
* 10326 94
* 10319 97
+ 39937 39938
+ 25 39939
+ 39936 39940
* 10489 94
* 10496 97
+ 39942 39943
+ 39944 103
+ 39945 95
+ 39946 348
+ 39941 39947
+ 39944 39939
+ 39949 353
+ 355 39934
+ 39950 39951
+ 39931 101
+ 39953 98
+ 39954 361
+ 39952 39955
= 39948 39956
all 39957
all 39958
all 39959
all 39960
all 39961
all 39962
all 39963
all 39964
all 39965
* 10567 144
* 2158 888
+ 11569 39968
* 39969 94
+ 39967 39970
+ 39971 97
+ 39972 341
* 10414 144
* 10407 94
+ 39974 39975
+ 25 39976
+ 39973 39977
* 39969 144
* 10567 94
+ 39979 39980
+ 39981 103
+ 39982 95
+ 39983 348
+ 39978 39984
+ 39981 39976
+ 39986 353
+ 39987 356
+ 39971 101
+ 39989 98
+ 39990 361
+ 39988 39991
= 39985 39992
all 39993
all 39994
all 39995
all 39996
all 39997
all 39998
all 39999
all 40000
all 40001
all 40002
* 2220 882
+ 40004 10566
* 40005 146
* 2220 884
+ 11651 40007
* 40008 144
+ 40006 40009
+ 40010 97
+ 40011 341
+ 40012 343
* 40008 146
* 40005 144
+ 40014 40015
+ 40016 103
+ 40017 95
+ 40018 348
+ 40013 40019
+ 40016 94
+ 40021 353
+ 40022 356
+ 40010 101
+ 40024 98
+ 40025 361
+ 40023 40026
= 40020 40027
all 40028
all 40029
all 40030
all 40031
all 40032
all 40033
all 40034
all 40035
all 40036
all 40037
all 40038
* 3102 2034
+ 40040 40004
* 40041 141
* 3102 882
+ 11735 40043
* 40044 146
+ 40042 40045
+ 40046 97
+ 40047 341
+ 40048 343
+ 40049 349
+ 40046 101
+ 40051 98
+ 40052 361
+ 357 40053
= 40050 40054
all 40055
all 40056
all 40057
all 40058
all 40059
all 40060
all 40061
all 40062
all 40063
all 40064
all 40065
all 40066
spec 377 38479 1796
spec 40067 38511 40068
spec 40039 38505 40069
spec 40003 38482 40070
spec 39966 38486 40071
spec 39928 38515 40072
spec 39885 38489 40073
spec 39839 38518 40074
spec 39791 38522 40075
spec 39741 38493 40076
spec 39704 38527 40077
spec 39684 38498 40078
spec 39666 38530 40079
spec 39652 38501 40080
mp 39525 39644 40081
+ 39510 38498
+ 38489 38482
+ 40083 40084
+ 38501 38493
+ 40086 38505
+ 40085 40087
+ 40088 575
+ 39516 38527
+ 38518 38505
+ 40090 40091
+ 38530 38522
+ 40093 38482
+ 40092 40094
+ 40095 592
= 40089 40096
+ 39514 40095
+ 39520 40088
= 40098 40099
+ 39526 38568
+ 38559 38552
+ 40101 40102
+ 38571 38563
+ 40104 38575
+ 40103 40105
+ 39536 40106
+ 39532 38605
+ 38596 38575
+ 40108 40109
+ 38608 38600
+ 40111 38552
+ 40110 40112
+ 39530 40113
= 40107 40114
+ 40113 1
+ 40106 38622
= 40116 40117
imp 40118 39541
imp 40115 40119
+ 39544 38662
+ 38653 38646
+ 40121 40122
+ 38665 38657
+ 40124 38669
+ 40123 40125
+ 39554 40126
+ 39550 38702
+ 38693 38669
+ 40128 40129
+ 38705 38697
+ 40131 38646
+ 40130 40132
+ 39548 40133
= 40127 40134
+ 40133 1
+ 40126 5
= 40136 40137
imp 40138 39559
imp 40135 40139
all 40140
+ 39577 17
+ 39671 39569
+ 39670 40143
+ 39573 38764
+ 38755 38748
+ 40145 40146
+ 38767 38759
+ 40148 38771
+ 40147 40149
+ 40144 40150
= 40142 40151
+ 40150 1
= 40153 18
+ 40144 5
= 39580 40155
imp 40154 40156
imp 40152 40157
all 40158
all 40159
+ 38943 39590
+ 40161 39593
+ 39696 40162
+ 40163 17
+ 38923 39600
+ 40165 39603
+ 39688 40166
+ 40167 78
= 40164 40168
+ 40163 1
+ 40167 5
= 40170 40171
imp 82 40172
imp 40169 40173
all 40174
all 40175
all 40176
+ 38984 39619
+ 40178 39622
+ 39734 40179
+ 40180 17
= 40181 79
+ 40180 1
= 40183 84
imp 82 40184
imp 40182 40185
all 40186
all 40187
all 40188
all 40189
spec 92 39514 1796
spec 40190 39520 40191
spec 40177 40088 40192
spec 40160 40095 40193
spec 40141 592 40194
spec 40120 575 40195
+ 40088 39520
+ 40095 39514
= 40197 40198
+ 40106 39536
= 40116 40200
+ 1 40113
= 40107 40202
imp 40201 40203
+ 5 40126
+ 1 40133
= 40205 40206
imp 40138 40207
all 40208
+ 1 40150
= 229 40210
imp 40154 40211
all 40212
all 40213
spec 235 40088 1796
spec 40214 40095 40215
spec 40209 39514 40216
spec 40204 39520 40217
+ 1 38600
+ 40219 38552
+ 40110 40220
+ 40221 39530
+ 40106 39650
= 40222 40223
+ 1 38697
+ 40225 38646
+ 40130 40226
+ 40227 39657
+ 5 38657
+ 40229 38669
+ 40123 40230
+ 40231 39663
= 40228 40232
all 40233
+ 39573 17
+ 40235 40146
+ 1 38759
+ 40237 38771
+ 40236 40238
+ 40239 39673
+ 39669 39566
+ 38885 38771
+ 40241 40242
+ 5 38889
+ 40244 38748
+ 40243 40245
+ 40246 39680
= 40240 40247
all 40248
all 40249
+ 39695 17
+ 38939 38932
+ 40251 40252
+ 1 38943
+ 40254 38912
+ 40253 40255
+ 40256 39691
+ 39687 78
+ 38919 38912
+ 40258 40259
+ 5 38923
+ 40261 38932
+ 40260 40262
+ 40263 39699
= 40257 40264
all 40265
all 40266
all 40267
+ 39733 17
+ 38980 38973
+ 40269 40270
+ 383 39626
+ 40271 40272
+ 40273 39725
+ 39715 78
+ 39718 39626
+ 40275 40276
+ 5 39722
+ 40278 38973
+ 40277 40279
+ 40280 39735
= 40274 40281
all 40282
all 40283
all 40284
all 40285
+ 39782 17
+ 39754 39747
+ 40287 40288
+ 383 39760
+ 40289 40290
+ 40291 39774
+ 39769 78
+ 39772 39760
+ 40293 40294
+ 393 39747
+ 40295 40296
+ 40297 39784
= 40292 40298
all 40299
all 40300
all 40301
all 40302
all 40303
+ 39829 17
+ 39804 95
+ 40305 40306
+ 383 39810
+ 40307 40308
* 10239 97
* 10250 101
+ 40310 40311
+ 39819 40312
+ 40313 348
+ 40309 40314
+ 39819 78
+ 40312 39810
+ 40316 40317
+ 40318 394
+ 40319 39831
= 40315 40320
all 40321
all 40322
all 40323
all 40324
all 40325
all 40326
+ 39874 17
* 10348 94
* 10337 97
+ 40329 40330
+ 40331 95
+ 40328 40332
+ 40333 384
* 10337 94
* 10348 97
+ 40335 40336
+ 39864 40337
+ 40338 348
+ 40334 40339
+ 39864 78
+ 40337 98
+ 40341 40342
+ 40343 394
+ 39874 40331
+ 40345 361
+ 40344 40346
= 40340 40347
all 40348
all 40349
all 40350
all 40351
all 40352
all 40353
all 40354
+ 39916 17
* 10429 144
+ 890 10317
* 40358 94
+ 40357 40359
+ 40360 95
+ 40356 40361
+ 40362 384
* 39894 144
* 10428 94
+ 40364 40365
+ 39907 40366
+ 40367 103
+ 40368 348
+ 40363 40369
+ 40367 78
+ 40371 391
+ 40372 394
+ 39916 40360
+ 40374 361
+ 40373 40375
= 40370 40376
all 40377
all 40378
all 40379
all 40380
all 40381
all 40382
all 40383
all 40384
* 2096 139
+ 40386 10427
* 40387 146
* 2096 141
+ 10406 40389
* 40390 144
+ 40388 40391
+ 39931 40392
+ 40393 17
+ 40394 381
+ 40395 384
* 40390 146
* 40387 144
+ 40397 40398
+ 39944 40399
+ 40400 103
+ 40401 348
+ 40396 40402
+ 40400 78
+ 40404 391
+ 40405 394
+ 40393 101
+ 40407 361
+ 40406 40408
= 40403 40409
all 40410
all 40411
all 40412
all 40413
all 40414
all 40415
all 40416
all 40417
all 40418
* 2158 887
+ 40420 40386
* 40421 141
* 2158 139
+ 10488 40423
* 40424 146
+ 40422 40425
+ 39971 40426
+ 40427 17
+ 40428 381
+ 40429 384
+ 39981 97
+ 40431 103
+ 40432 348
+ 40430 40433
+ 40431 78
+ 40435 391
+ 40436 394
+ 40427 101
+ 40438 361
+ 40437 40439
= 40434 40440
all 40441
all 40442
all 40443
all 40444
all 40445
all 40446
all 40447
all 40448
all 40449
all 40450
+ 40010 94
+ 40452 17
+ 40453 381
+ 40454 384
+ 40016 97
+ 40456 103
+ 40457 348
+ 40455 40458
+ 40456 78
+ 40460 391
+ 40461 394
+ 40452 101
+ 40463 361
+ 40462 40464
= 40459 40465
all 40466
all 40467
all 40468
all 40469
all 40470
all 40471
all 40472
all 40473
all 40474
all 40475
all 40476
+ 40046 94
+ 40478 17
+ 40479 381
+ 40480 384
+ 40481 388
+ 40478 101
+ 40483 361
+ 395 40484
= 40482 40485
all 40486
all 40487
all 40488
all 40489
all 40490
all 40491
all 40492
all 40493
all 40494
all 40495
all 40496
all 40497
spec 412 38479 1796
spec 40498 38511 40499
spec 40477 38486 40500
spec 40451 38515 40501
spec 40419 38489 40502
spec 40385 38518 40503
spec 40355 38505 40504
spec 40327 38482 40505
spec 40304 38522 40506
spec 40286 38493 40507
spec 40268 38527 40508
spec 40250 38498 40509
spec 40234 38530 40510
spec 40224 38501 40511
mp 40199 40218 40512
mp 40100 40196 40513
+ 592 40095
+ 575 40088
= 40515 40516
+ 38622 1
* 94 8011
* 144 8036
+ 40519 40520
* 101 7244
* 97 7267
+ 40522 40523
+ 40521 40524
+ 40525 18132
+ 40526 40113
= 40518 40527
+ 40113 40526
+ 1 38622
= 40529 40530
imp 40528 40531
+ 699 433
+ 40533 424
* 146 40534
+ 682 421
+ 40536 436
* 144 40537
+ 40535 40538
+ 506 424
* 94 40540
+ 498 436
* 97 40542
+ 40541 40543
+ 40539 40544
* 97 40534
* 94 40537
+ 40546 40547
+ 40545 40548
+ 40549 1
* 144 40534
* 146 40537
+ 40551 40552
* 97 40540
* 94 40542
+ 40554 40555
+ 40553 40556
* 94 40534
* 97 40537
+ 40558 40559
+ 40557 40560
+ 40561 5
= 40550 40562
+ 5 40561
+ 1 40549
= 40564 40565
imp 40563 40566
all 40567
+ 16878 17232
+ 40569 7265
* 141 40570
+ 16873 17345
+ 40572 7242
* 146 40573
+ 40571 40574
+ 10082 7265
* 144 40576
+ 10078 7242
* 94 40578
+ 40577 40579
+ 40575 40580
* 94 40570
* 144 40573
+ 40582 40583
+ 40581 40584
+ 40585 1
= 40586 18
+ 1 40585
= 229 40588
imp 40587 40589
all 40590
all 40591
spec 235 592 1796
spec 40592 575 40593
spec 40568 40088 40594
spec 40532 40095 40595
+ 556 40094
+ 541 40087
= 40597 40598
+ 591 40092
+ 574 40085
= 40600 40601
+ 38621 40103
+ 40525 40110
= 40603 40604
+ 18227 1
+ 18132 40112
= 40606 40607
+ 40103 1
+ 38622 40609
= 40610 40527
imp 40608 40611
imp 40605 40612
+ 40545 40123
+ 40557 40130
= 40614 40615
+ 40548 1
+ 40560 5
= 40617 40618
+ 40123 1
+ 40549 40620
+ 40130 5
+ 40561 40622
= 40621 40623
imp 40619 40624
imp 40616 40625
all 40626
+ 40581 40243
* 146 40570
* 141 40573
+ 40629 40630
* 94 40576
* 144 40578
+ 40632 40633
+ 40631 40634
+ 40635 40147
= 40628 40636
+ 40584 1
= 40638 18
+ 40243 1
+ 40585 40640
+ 40635 17
+ 40147 5
+ 40642 40643
= 40641 40644
imp 40639 40645
imp 40637 40646
all 40647
all 40648
* 139 526
* 141 517
+ 40650 40651
* 146 499
* 144 507
+ 40653 40654
+ 40652 40655
+ 39687 39600
+ 40657 40259
+ 40656 40658
* 141 526
* 139 517
+ 40660 40661
* 144 499
* 146 507
+ 40663 40664
+ 40662 40665
+ 39695 39590
+ 40667 40252
+ 40666 40668
= 40659 40669
+ 40656 78
+ 40658 1
+ 40671 40672
+ 40666 17
+ 40668 5
+ 40674 40675
= 40673 40676
imp 82 40677
imp 40670 40678
all 40679
all 40680
all 40681
* 887 10089
* 139 10094
+ 40683 40684
* 141 10079
* 146 10083
+ 40686 40687
+ 40685 40688
+ 40689 77
* 139 10089
* 887 10094
+ 40691 40692
* 146 10079
* 141 10083
+ 40694 40695
+ 40693 40696
+ 39733 39619
+ 40698 40270
+ 40697 40699
= 40690 40700
+ 40689 78
+ 40702 259
+ 40697 17
+ 40699 5
+ 40704 40705
= 40703 40706
imp 82 40707
imp 40701 40708
all 40709
all 40710
all 40711
all 40712
* 888 10183
* 887 10186
+ 40714 40715
* 139 10177
* 141 10179
+ 40717 40718
+ 40716 40719
+ 40720 77
* 887 10183
* 888 10186
+ 40722 40723
* 141 10177
* 139 10179
+ 40725 40726
+ 40724 40727
+ 40728 75
= 40721 40729
+ 40720 78
+ 40731 259
+ 40728 17
+ 40733 262
= 40732 40734
imp 82 40735
imp 40730 40736
all 40737
all 40738
all 40739
all 40740
all 40741
* 884 10278
* 888 10283
+ 40743 40744
* 887 10270
* 139 10272
+ 40746 40747
+ 40745 40748
+ 40749 77
= 40750 256
+ 40749 78
+ 40752 259
= 40753 263
imp 82 40754
imp 40751 40755
all 40756
all 40757
all 40758
all 40759
all 40760
all 40761
spec 273 591 1796
spec 40762 574 40763
spec 40742 40085 40764
spec 40713 40092 40765
spec 40682 556 40766
spec 40649 541 40767
spec 40627 40087 40768
spec 40613 40094 40769
+ 590 40091
+ 573 40084
= 40771 40772
+ 587 40090
+ 570 40083
= 40774 40775
+ 38617 40101
+ 40521 40108
= 40777 40778
+ 38620 1
+ 40524 40109
= 40780 40781
+ 40101 1
+ 38621 40783
= 40784 40604
imp 40782 40785
imp 40779 40786
+ 40539 40121
+ 40553 40128
= 40788 40789
+ 40544 1
+ 40556 5
= 40791 40792
+ 40121 1
+ 40545 40794
+ 40128 5
+ 40557 40796
= 40795 40797
imp 40793 40798
imp 40790 40799
all 40800
+ 40575 40241
+ 40631 40145
= 40802 40803
+ 40580 1
= 40805 18
+ 40241 1
+ 40581 40807
+ 40631 17
+ 40145 5
+ 40809 40810
= 40808 40811
imp 40806 40812
imp 40804 40813
all 40814
all 40815
+ 40652 40657
+ 40662 40667
= 40817 40818
+ 40652 78
+ 40657 1
+ 40820 40821
+ 40662 17
+ 40667 5
+ 40823 40824
= 40822 40825
imp 82 40826
imp 40819 40827
all 40828
all 40829
all 40830
+ 40685 77
+ 40693 40698
= 40832 40833
+ 40685 78
+ 40835 259
+ 40693 17
+ 40698 5
+ 40837 40838
= 40836 40839
imp 82 40840
imp 40834 40841
all 40842
all 40843
all 40844
all 40845
+ 40716 77
+ 40724 75
= 40847 40848
+ 40716 78
+ 40850 259
+ 40724 17
+ 40852 262
= 40851 40853
imp 82 40854
imp 40849 40855
all 40856
all 40857
all 40858
all 40859
all 40860
+ 40745 77
= 40862 256
+ 40745 78
+ 40864 259
= 40865 263
imp 82 40866
imp 40863 40867
all 40868
all 40869
all 40870
all 40871
all 40872
all 40873
spec 273 587 1796
spec 40874 570 40875
spec 40861 40083 40876
spec 40846 40090 40877
spec 40831 590 40878
spec 40816 573 40879
spec 40801 40084 40880
spec 40787 40091 40881
* 94 320
* 97 311
+ 40883 40884
* 94 451
* 97 455
+ 40886 40887
+ 40885 40888
* 97 290
* 94 280
+ 40890 40891
+ 40889 40892
+ 40893 40090
* 97 320
* 94 311
+ 40895 40896
* 97 451
* 94 455
+ 40898 40899
+ 40897 40900
* 94 290
* 97 280
+ 40902 40903
+ 40901 40904
+ 40905 40083
= 40894 40906
+ 587 40905
+ 570 40893
= 40908 40909
* 94 8008
* 144 8033
+ 40911 40912
* 94 8009
* 144 8034
+ 40914 40915
+ 40913 40916
* 144 7266
* 94 7243
+ 40918 40919
+ 40917 40920
+ 38617 40921
* 144 8008
* 94 8033
+ 40923 40924
* 144 8009
* 94 8034
+ 40926 40927
+ 40925 40928
* 94 7266
* 144 7243
+ 40930 40931
+ 40929 40932
+ 40521 40933
= 40922 40934
+ 40933 1
+ 40921 40108
= 40936 40937
+ 38617 1
= 40939 40778
imp 40938 40940
imp 40935 40941
* 144 699
* 146 682
+ 40943 40944
* 144 433
* 146 421
+ 40946 40947
+ 40945 40948
* 146 436
* 144 424
+ 40950 40951
+ 40949 40952
+ 40539 40953
* 146 699
* 144 682
+ 40955 40956
* 146 433
* 144 421
+ 40958 40959
+ 40957 40960
* 144 436
* 146 424
+ 40962 40963
+ 40961 40964
+ 40553 40965
= 40954 40966
+ 40965 1
+ 40953 5
= 40968 40969
+ 40539 1
+ 40553 5
= 40971 40972
imp 40970 40973
imp 40967 40974
all 40975
+ 40575 17
* 141 16878
* 146 16873
+ 40978 40979
* 141 17232
* 146 17345
+ 40981 40982
+ 40980 40983
* 146 7242
* 141 7265
+ 40985 40986
+ 40984 40987
+ 40631 40988
= 40977 40989
+ 40988 1
= 40991 18
+ 40575 1
+ 40631 5
= 40993 40994
imp 40992 40995
imp 40990 40996
all 40997
all 40998
+ 40652 17
+ 40662 78
= 41000 41001
+ 40652 1
+ 40662 5
= 41003 41004
imp 82 41005
imp 41002 41006
all 41007
all 41008
all 41009
+ 40685 17
= 41011 79
+ 40685 1
= 41013 84
imp 82 41014
imp 41012 41015
all 41016
all 41017
all 41018
all 41019
spec 92 587 1796
spec 41020 570 41021
spec 41010 40893 41022
spec 40999 40905 41023
spec 40976 40083 41024
spec 40942 40090 41025
+ 8010 1
* 144 41027
+ 41028 38616
+ 40918 678
+ 40917 41030
+ 41029 41031
* 94 41027
+ 41033 40520
+ 40930 155
+ 40929 41035
+ 41034 41036
= 41032 41037
+ 40533 1
* 146 41039
+ 40536 5
* 144 41041
+ 41040 41042
+ 40949 156
+ 41043 41044
* 144 41039
* 146 41041
+ 41046 41047
+ 40961 148
+ 41048 41049
= 41045 41050
all 41051
+ 40569 1
* 141 41053
+ 16873 17
+ 41055 5
* 146 41056
+ 41054 41057
* 146 16878
* 141 16873
+ 41059 41060
* 146 17232
+ 41062 142
+ 41061 41063
+ 41064 9497
+ 41058 41065
* 146 41053
* 141 41056
+ 41067 41068
+ 40981 173
+ 40980 41070
+ 41071 9501
+ 41069 41072
= 41066 41073
all 41074
all 41075
+ 521 78
+ 41077 1
* 139 41078
+ 512 17
+ 41080 5
* 141 41081
+ 41079 41082
* 141 521
* 139 512
+ 41084 41085
+ 41086 153
+ 41087 162
+ 41083 41088
* 141 41078
* 139 41081
+ 41090 41091
* 139 521
* 141 512
+ 41093 41094
+ 41095 143
+ 41096 171
+ 41092 41097
= 41089 41098
all 41099
all 41100
all 41101
+ 10086 78
+ 41103 1
* 887 41104
* 139 416
+ 41105 41106
* 139 10086
+ 41108 10940
+ 41109 9591
+ 41110 9596
+ 41107 41111
* 139 41104
* 887 416
+ 41113 41114
* 887 10086
+ 41116 687
+ 41117 9587
+ 41118 9601
+ 41115 41119
= 41112 41120
all 41121
all 41122
all 41123
all 41124
* 888 414
+ 41126 41114
+ 10994 1019
+ 41128 1001
+ 41127 41129
* 887 414
* 888 416
+ 41131 41132
+ 10999 1010
+ 41134 993
+ 41133 41135
= 41130 41136
all 41137
all 41138
all 41139
all 41140
all 41141
* 884 414
+ 41143 417
+ 419 11053
+ 422 989
+ 41145 41146
+ 1014 319
+ 41147 41148
+ 41144 41149
* 884 416
+ 428 41151
+ 11060 432
+ 996 435
+ 41153 41154
+ 309 1006
+ 41155 41156
+ 41152 41157
= 41150 41158
all 41159
all 41160
all 41161
all 41162
all 41163
all 41164
spec 447 94 1796
spec 41165 97 41166
spec 41142 320 41167
spec 41125 311 41168
spec 41102 451 41169
spec 41076 455 41170
spec 41052 290 41171
spec 41038 280 41172
mp 40910 41026 41173
+ 40892 38527
+ 40904 38498
= 41175 41176
+ 40889 39516
+ 40901 39510
= 41178 41179
+ 40929 39526
+ 40917 39532
= 41181 41182
+ 40932 1
+ 40920 38605
= 41184 41185
+ 39526 1
+ 40933 41187
= 41188 40937
imp 41186 41189
imp 41183 41190
+ 40961 39544
+ 40949 39550
= 41192 41193
+ 40964 1
+ 40952 5
= 41195 41196
+ 39544 1
+ 40965 41198
+ 39550 5
+ 40953 41200
= 41199 41201
imp 41197 41202
imp 41194 41203
all 41204
+ 40984 39669
* 141 17345
+ 41062 41207
+ 41061 41208
+ 41209 39573
= 41206 41210
+ 40987 1
= 41212 18
+ 39669 1
+ 40988 41214
+ 41209 17
+ 39573 5
+ 41216 41217
= 41215 41218
imp 41213 41219
imp 41211 41220
all 41221
all 41222
* 139 524
* 141 515
+ 41224 41225
+ 41095 41226
+ 41227 39687
* 141 524
* 139 515
+ 41229 41230
+ 41086 41231
+ 41232 39695
= 41228 41233
+ 41227 78
+ 39687 1
+ 41235 41236
+ 41232 17
+ 39695 5
+ 41238 41239
= 41237 41240
imp 82 41241
imp 41234 41242
all 41243
all 41244
all 41245
* 139 10091
+ 41116 41247
* 887 10087
* 139 10092
+ 41249 41250
+ 41248 41251
+ 41252 77
* 887 10091
+ 41108 41254
* 139 10087
* 887 10092
+ 41256 41257
+ 41255 41258
+ 41259 39733
= 41253 41260
+ 41252 78
+ 41262 259
+ 41259 17
+ 39733 5
+ 41264 41265
= 41263 41266
imp 82 41267
imp 41261 41268
all 41269
all 41270
all 41271
all 41272
* 888 674
* 887 691
+ 41274 41275
* 888 778
* 887 787
+ 41277 41278
+ 41276 41279
+ 41280 77
* 887 674
* 888 691
+ 41282 41283
* 887 778
* 888 787
+ 41285 41286
+ 41284 41287
+ 41288 75
= 41281 41289
+ 41280 78
+ 41291 259
+ 41288 17
+ 41293 262
= 41292 41294
imp 82 41295
imp 41290 41296
all 41297
all 41298
all 41299
all 41300
all 41301
* 884 10275
* 888 10280
+ 41303 41304
* 884 10276
* 888 10281
+ 41306 41307
+ 41305 41308
+ 41309 77
= 41310 256
+ 41309 78
+ 41312 259
= 41313 263
imp 82 41314
imp 41311 41315
all 41316
all 41317
all 41318
all 41319
all 41320
all 41321
spec 273 40889 1796
spec 41322 40901 41323
spec 41302 39510 41324
spec 41273 39516 41325
spec 41246 40892 41326
spec 41223 40904 41327
spec 41205 38498 41328
spec 41191 38527 41329
+ 40888 38515
+ 40900 38486
= 41331 41332
+ 40885 38511
+ 40897 38479
= 41334 41335
+ 40925 38549
+ 40913 38589
= 41337 41338
+ 40928 1
+ 40916 38593
= 41340 41341
+ 38549 1
+ 40929 41343
= 41344 41182
imp 41342 41345
imp 41339 41346
+ 40957 38643
+ 40945 38686
= 41348 41349
+ 40960 1
+ 40948 5
= 41351 41352
+ 38643 1
+ 40961 41354
+ 38686 5
+ 40949 41356
= 41355 41357
imp 41353 41358
imp 41350 41359
all 41360
+ 40980 38878
+ 41061 38745
= 41362 41363
+ 40983 1
= 41365 18
+ 38878 1
+ 40984 41367
+ 41061 17
+ 38745 5
+ 41369 41370
= 41368 41371
imp 41366 41372
imp 41364 41373
all 41374
all 41375
+ 41095 38909
+ 41086 38929
= 41377 41378
+ 41095 78
+ 38909 1
+ 41380 41381
+ 41086 17
+ 38929 5
+ 41383 41384
= 41382 41385
imp 82 41386
imp 41379 41387
all 41388
all 41389
all 41390
+ 41248 77
+ 41255 38970
= 41392 41393
+ 41248 78
+ 41395 259
+ 41255 17
+ 38970 5
+ 41397 41398
= 41396 41399
imp 82 41400
imp 41394 41401
all 41402
all 41403
all 41404
all 41405
+ 41276 77
+ 41284 75
= 41407 41408
+ 41276 78
+ 41410 259
+ 41284 17
+ 41412 262
= 41411 41413
imp 82 41414
imp 41409 41415
all 41416
all 41417
all 41418
all 41419
all 41420
+ 41305 77
= 41422 256
+ 41305 78
+ 41424 259
= 41425 263
imp 82 41426
imp 41423 41427
all 41428
all 41429
all 41430
all 41431
all 41432
all 41433
spec 273 40885 1796
spec 41434 40897 41435
spec 41421 38479 41436
spec 41406 38511 41437
spec 41391 40888 41438
spec 41376 40900 41439
spec 41361 38486 41440
spec 41347 38515 41441
+ 38479 40897
+ 38511 40885
= 41443 41444
+ 38589 1
+ 38549 40925
= 41446 41447
+ 1 38589
= 41337 41449
imp 41448 41450
+ 38686 1
+ 38643 5
= 41452 41453
+ 5 38643
+ 1 38686
= 41455 41456
imp 41454 41457
all 41458
+ 38745 1
= 41460 18
+ 1 38745
= 229 41462
imp 41461 41463
all 41464
all 41465
spec 235 38479 1796
spec 41466 38511 41467
spec 41459 40885 41468
spec 41451 40897 41469
+ 698 310
* 94 41471
+ 423 649
* 144 41473
+ 41472 41474
+ 39181 41475
* 144 41471
* 94 41473
+ 41477 41478
+ 39173 41479
= 41476 41480
* 144 650
* 146 665
+ 41482 41483
+ 39200 41484
* 146 650
* 144 665
+ 41486 41487
+ 39192 41488
= 41485 41489
all 41490
* 15712 5
* 15709 1
+ 41492 41493
+ 677 57
* 146 41495
+ 56 695
* 141 41497
+ 41496 41498
+ 41494 41499
* 15709 5
* 15712 1
+ 41501 41502
* 141 41495
* 146 41497
+ 41504 41505
+ 41503 41506
= 41500 41507
all 41508
all 41509
* 143 5
* 153 1
+ 41511 41512
* 141 282
* 139 292
+ 41514 41515
+ 41513 41516
* 153 5
* 143 1
+ 41518 41519
* 139 282
* 141 292
+ 41521 41522
+ 41520 41523
= 41517 41524
all 41525
all 41526
all 41527
+ 1017 450
* 41529 5
+ 453 1009
* 41531 1
+ 41530 41532
* 887 292
+ 458 41534
+ 41533 41535
* 41531 5
* 41529 1
+ 41537 41538
* 887 282
+ 41540 466
+ 41539 41541
= 41536 41542
all 41543
all 41544
all 41545
all 41546
spec 474 94 1796
spec 41547 97 41548
spec 41528 98 41549
spec 41510 95 41550
spec 41491 5 41551
spec 41481 1 41552
mp 41445 41470 41553
mp 41336 41442 41554
+ 38486 40900
+ 38515 40888
= 41556 41557
+ 38593 1
+ 38556 40928
= 41559 41560
+ 40928 38556
+ 1 38593
= 41562 41563
imp 41561 41564
+ 38690 1
+ 38650 5
= 41566 41567
+ 5 38650
+ 1 38690
= 41569 41570
imp 41568 41571
all 41572
+ 38752 1
= 41574 18
+ 1 38752
= 229 41576
imp 41575 41577
all 41578
all 41579
spec 235 38486 1796
spec 41580 38515 41581
spec 41573 40888 41582
spec 41565 40900 41583
* 94 17276
* 144 17273
+ 41585 41586
+ 39287 41587
* 144 17276
* 94 17273
+ 41589 41590
+ 39277 41591
= 41588 41592
* 144 320
* 146 311
+ 41594 41595
+ 39312 41596
* 146 320
* 144 311
+ 41598 41599
+ 39300 41600
= 41597 41601
all 41602
+ 9993 173
* 41604 5
+ 9978 142
* 41606 1
+ 41605 41607
* 146 17289
* 141 17287
+ 41609 41610
+ 41608 41611
* 41606 5
* 41604 1
+ 41613 41614
* 141 17289
* 146 17287
+ 41616 41617
+ 41615 41618
= 41612 41619
all 41620
all 41621
spec 41528 75 41549
spec 41622 77 41623
spec 41603 78 41624
spec 41593 17 41625
mp 41558 41584 41626
mp 41333 41555 41627
mp 41180 41330 41628
= 41176 41175
+ 40920 1
+ 40932 38568
= 41631 41632
= 41632 41631
imp 41633 41634
+ 40952 1
+ 40964 5
= 41636 41637
= 41637 41636
imp 41638 41639
all 41640
* 141 7242
* 146 7265
+ 41642 41643
+ 41644 1
= 41645 18
= 18 41645
imp 41646 41647
all 41648
all 41649
spec 337 40904 1796
spec 41650 40892 41651
spec 41641 38527 41652
spec 41635 38498 41653
+ 38527 40892
+ 38498 40904
= 41655 41656
+ 38568 1
+ 38605 40920
= 41658 41659
+ 1 38568
= 41185 41661
imp 41660 41662
+ 38662 1
+ 38702 5
= 41664 41665
+ 5 38702
+ 1 38662
= 41667 41668
imp 41666 41669
all 41670
+ 39566 1
= 41672 18
+ 1 39566
= 229 41674
imp 41673 41675
all 41676
all 41677
spec 235 38527 1796
spec 41678 38498 41679
spec 41671 40904 41680
spec 41663 40892 41681
+ 435 279
* 94 41683
+ 454 319
* 144 41685
+ 41684 41686
+ 39499 41687
* 144 41683
* 94 41685
+ 41689 41690
+ 39493 41691
= 41688 41692
spec 41603 5 41624
spec 41693 1 41694
mp 41657 41682 41695
mp 41630 41654 41696
mp 41177 41629 41697
mp 40907 41174 41698
mp 40776 40882 41699
* 101 436
* 103 424
+ 41701 41702
* 103 290
* 101 280
+ 41704 41705
+ 41703 41706
+ 41707 40091
* 103 436
* 101 424
+ 41709 41710
* 101 290
* 103 280
+ 41712 41713
+ 41711 41714
+ 41715 40084
= 41708 41716
+ 590 41715
+ 573 41707
= 41718 41719
* 101 7242
* 97 7265
+ 41721 41722
* 97 7266
* 101 7243
+ 41724 41725
+ 41723 41726
+ 38620 41727
* 97 7242
* 101 7265
+ 41729 41730
* 101 7266
* 97 7243
+ 41732 41733
+ 41731 41734
+ 40524 41735
= 41728 41736
+ 41735 1
+ 41727 40109
= 41738 41739
imp 41740 40782
imp 41737 41741
* 97 506
* 94 498
+ 41743 41744
* 94 436
* 97 424
+ 41746 41747
+ 41745 41748
+ 40544 41749
* 94 506
* 97 498
+ 41751 41752
* 97 436
* 94 424
+ 41754 41755
+ 41753 41756
+ 40556 41757
= 41750 41758
+ 41757 1
+ 41749 5
= 41760 41761
imp 41762 40793
imp 41759 41763
all 41764
+ 40580 17
* 144 10082
* 94 10078
+ 41767 41768
* 94 7242
* 144 7265
+ 41770 41771
+ 41769 41772
+ 40634 41773
= 41766 41774
+ 41773 1
= 41776 18
+ 40634 5
= 40805 41778
imp 41777 41779
imp 41775 41780
all 41781
all 41782
+ 40655 17
+ 40665 78
= 41784 41785
+ 40655 1
+ 40665 5
= 41787 41788
imp 82 41789
imp 41786 41790
all 41791
all 41792
all 41793
+ 40688 17
= 41795 79
+ 40688 1
= 41797 84
imp 82 41798
imp 41796 41799
all 41800
all 41801
all 41802
all 41803
spec 92 590 1796
spec 41804 573 41805
spec 41794 41707 41806
spec 41783 41715 41807
spec 41765 40084 41808
spec 41742 40091 41809
* 97 17215
+ 41811 38619
+ 41724 664
+ 41723 41813
+ 41812 41814
* 101 17215
+ 41816 40523
+ 41732 695
+ 41731 41818
+ 41817 41819
= 41815 41820
* 94 17225
* 97 17226
+ 41822 41823
+ 41745 696
+ 41824 41825
* 97 17225
* 94 17226
+ 41827 41828
+ 41753 679
+ 41829 41830
= 41826 41831
all 41832
* 144 17237
* 94 18
+ 41834 41835
* 94 10082
+ 41837 164
+ 41838 9354
+ 41836 41839
* 94 17237
* 144 18
+ 41841 41842
+ 41767 646
+ 41844 9359
+ 41843 41845
= 41840 41846
all 41847
all 41848
* 146 81
+ 41850 41842
+ 174 156
+ 41851 41852
* 144 81
* 146 18
+ 41854 41855
+ 165 148
+ 41856 41857
= 41853 41858
all 41859
all 41860
all 41861
* 141 81
+ 41863 477
+ 453 142
+ 41865 16823
+ 41864 41866
* 141 18
+ 481 41868
+ 151 450
+ 41870 16821
+ 41869 41871
= 41867 41872
all 41873
all 41874
all 41875
all 41876
spec 491 101 1796
spec 41877 103 41878
spec 41862 436 41879
spec 41849 424 41880
spec 41833 290 41881
spec 41821 280 41882
mp 41720 41810 41883
+ 41706 38505
+ 41714 38482
= 41885 41886
+ 41703 38518
+ 41711 38489
= 41888 41889
+ 41731 38559
+ 41723 38596
= 41891 41892
+ 41734 1
+ 41726 38575
= 41894 41895
+ 38559 1
+ 41735 41897
= 41898 41739
imp 41896 41899
imp 41893 41900
+ 41753 38653
+ 41745 38693
= 41902 41903
+ 41756 1
+ 41748 5
= 41905 41906
+ 38653 1
+ 41757 41908
+ 38693 5
+ 41749 41910
= 41909 41911
imp 41907 41912
imp 41904 41913
all 41914
+ 41769 38885
* 144 10078
+ 41837 41917
+ 41918 38755
= 41916 41919
+ 41772 1
= 41921 18
+ 38885 1
+ 41773 41923
+ 41918 17
+ 38755 5
+ 41925 41926
= 41924 41927
imp 41922 41928
imp 41920 41929
all 41930
all 41931
* 146 495
* 144 503
+ 41933 41934
+ 41935 38919
* 144 495
* 146 503
+ 41937 41938
+ 41939 38939
= 41936 41940
+ 41935 78
+ 38919 1
+ 41942 41943
+ 41939 17
+ 38939 5
+ 41945 41946
= 41944 41947
imp 82 41948
imp 41941 41949
all 41950
all 41951
all 41952
* 141 10077
* 146 10081
+ 41954 41955
+ 41956 77
* 146 10077
* 141 10081
+ 41958 41959
+ 41960 38980
= 41957 41961
+ 41956 78
+ 41963 259
+ 41960 17
+ 38980 5
+ 41965 41966
= 41964 41967
imp 82 41968
imp 41962 41969
all 41970
all 41971
all 41972
all 41973
* 139 9971
* 141 9979
+ 41975 41976
+ 41977 77
* 141 9971
* 139 9979
+ 41979 41980
+ 41981 75
= 41978 41982
+ 41977 78
+ 41984 259
+ 41981 17
+ 41986 262
= 41985 41987
imp 82 41988
imp 41983 41989
all 41990
all 41991
all 41992
all 41993
all 41994
* 887 10024
* 139 10033
+ 41996 41997
+ 41998 77
= 41999 256
+ 41998 78
+ 42001 259
= 42002 263
imp 82 42003
imp 42000 42004
all 42005
all 42006
all 42007
all 42008
all 42009
all 42010
spec 273 41703 1796
spec 42011 41711 42012
spec 41995 38489 42013
spec 41974 38518 42014
spec 41953 41706 42015
spec 41932 41714 42016
spec 41915 38482 42017
spec 41901 38505 42018
+ 38489 41711
+ 38518 41703
= 42020 42021
+ 38596 1
+ 38559 41731
= 42023 42024
+ 1 38596
= 41891 42026
imp 42025 42027
+ 38693 1
+ 38653 5
= 42029 42030
+ 5 38653
+ 1 38693
= 42032 42033
imp 42031 42034
all 42035
+ 38755 1
= 42037 18
+ 1 38755
= 229 42039
imp 42038 42040
all 42041
all 42042
spec 235 38489 1796
spec 42043 38518 42044
spec 42036 41703 42045
spec 42028 41711 42046
* 101 17272
* 97 17275
+ 42048 42049
+ 39289 42050
* 97 17272
* 101 17275
+ 42052 42053
+ 39279 42054
= 42051 42055
* 97 650
* 94 665
+ 42057 42058
+ 39315 42059
* 94 650
* 97 665
+ 42061 42062
+ 39303 42063
= 42060 42064
all 42065
* 15720 5
* 15716 1
+ 42067 42068
* 94 41495
* 144 41497
+ 42070 42071
+ 42069 42072
* 15716 5
* 15720 1
+ 42074 42075
* 144 41495
* 94 41497
+ 42077 42078
+ 42076 42079
= 42073 42080
all 42081
all 42082
* 165 5
* 174 1
+ 42084 42085
* 144 282
* 146 292
+ 42087 42088
+ 42086 42089
* 174 5
* 165 1
+ 42091 42092
* 146 282
* 144 292
+ 42094 42095
+ 42093 42096
= 42090 42097
all 42098
all 42099
all 42100
* 41870 5
* 41865 1
+ 42102 42103
+ 458 41522
+ 42104 42105
* 41865 5
* 41870 1
+ 42107 42108
+ 41514 466
+ 42109 42110
= 42106 42111
all 42112
all 42113
all 42114
all 42115
spec 474 101 1796
spec 42116 103 42117
spec 42101 98 42118
spec 42083 95 42119
spec 42066 78 42120
spec 42056 17 42121
mp 42022 42047 42122
mp 41890 42019 42123
= 41886 41885
+ 41726 1
+ 41734 38552
= 42126 42127
= 42127 42126
imp 42128 42129
+ 41748 1
+ 41756 5
= 42131 42132
= 42132 42131
imp 42133 42134
all 42135
* 144 7242
* 94 7265
+ 42137 42138
+ 42139 1
= 42140 18
= 18 42140
imp 42141 42142
all 42143
all 42144
spec 337 41714 1796
spec 42145 41706 42146
spec 42136 38505 42147
spec 42130 38482 42148
+ 38505 41706
+ 38482 41714
= 42150 42151
+ 38552 1
+ 38575 41726
= 42153 42154
+ 1 38552
= 41895 42156
imp 42155 42157
+ 38646 1
+ 38669 5
= 42159 42160
+ 5 38669
+ 1 38646
= 42162 42163
imp 42161 42164
all 42165
+ 38771 1
= 42167 18
+ 1 38771
= 229 42169
imp 42168 42170
all 42171
all 42172
spec 235 38505 1796
spec 42173 38482 42174
spec 42166 41714 42175
spec 42158 41706 42176
* 101 41683
* 97 41685
+ 42178 42179
+ 39175 42180
* 97 41683
* 101 41685
+ 42182 42183
+ 39183 42184
= 42181 42185
all 41445
+ 9970 646
* 42188 5
+ 786 164
* 42190 1
+ 42189 42191
* 94 17289
* 144 17287
+ 42193 42194
+ 42192 42195
* 42190 5
* 42188 1
+ 42197 42198
* 144 17289
* 94 17287
+ 42200 42201
+ 42199 42202
= 42196 42203
all 42204
all 42205
spec 42101 75 42118
spec 42206 77 42207
spec 42187 5 42208
spec 42186 1 42209
mp 42152 42177 42210
mp 42125 42149 42211
mp 41887 42124 42212
mp 41717 41884 42213
mp 40773 41700 42214
mp 40602 40770 42215
= 40598 40597
+ 18132 1
+ 18227 40105
= 42218 42219
= 42219 42218
imp 42220 42221
+ 40560 1
+ 40548 5
= 42223 42224
= 42224 42223
imp 42225 42226
all 42227
* 144 40570
* 94 40573
+ 42229 42230
+ 42231 1
= 42232 18
= 18 42232
imp 42233 42234
all 42235
all 42236
spec 337 541 1796
spec 42237 556 42238
spec 42228 40094 42239
spec 42222 40087 42240
* 101 320
* 103 311
+ 42242 42243
* 101 451
* 103 455
+ 42245 42246
+ 42244 42247
+ 42248 41706
+ 42249 40087
* 103 320
* 101 311
+ 42251 42252
* 103 451
* 101 455
+ 42254 42255
+ 42253 42256
+ 42257 41714
+ 42258 40094
= 42250 42259
+ 541 42258
+ 556 42249
= 42261 42262
* 101 8008
* 97 8033
+ 42264 42265
* 101 8009
* 97 8034
+ 42267 42268
+ 42266 42269
+ 42270 41726
+ 18132 42271
* 97 8008
* 101 8033
+ 42273 42274
* 97 8009
* 101 8034
+ 42276 42277
+ 42275 42278
+ 42279 41734
+ 18227 42280
= 42272 42281
+ 42280 1
+ 42271 40105
= 42283 42284
imp 42285 42220
imp 42282 42286
* 97 699
* 94 682
+ 42288 42289
* 97 433
* 94 421
+ 42291 42292
+ 42290 42293
+ 42294 41748
+ 40560 42295
* 94 699
* 97 682
+ 42297 42298
* 94 433
* 97 421
+ 42300 42301
+ 42299 42302
+ 42303 41756
+ 40548 42304
= 42296 42305
+ 42304 1
+ 42295 5
= 42307 42308
imp 42309 42225
imp 42306 42310
all 42311
+ 42231 17
* 144 16878
* 94 16873
+ 42314 42315
* 144 17232
* 94 17345
+ 42317 42318
+ 42316 42319
+ 42320 41772
+ 40584 42321
= 42313 42322
+ 42321 1
= 42324 18
+ 40584 5
= 42232 42326
imp 42325 42327
imp 42323 42328
all 42329
all 42330
* 146 526
* 144 517
+ 42332 42333
+ 42334 17
* 144 526
* 146 517
+ 42336 42337
+ 42338 78
= 42335 42339
+ 42334 1
+ 42338 5
= 42341 42342
imp 82 42343
imp 42340 42344
all 42345
all 42346
all 42347
* 141 10089
* 146 10094
+ 42349 42350
+ 42351 17
= 42352 79
+ 42351 1
= 42354 84
imp 82 42355
imp 42353 42356
all 42357
all 42358
all 42359
all 42360
spec 92 541 1796
spec 42361 556 42362
spec 42348 42249 42363
spec 42331 42258 42364
spec 42312 40094 42365
spec 42287 40087 42366
* 97 41027
+ 42368 18131
+ 42270 41813
+ 42369 42370
* 101 41027
+ 42372 18226
+ 42279 41818
+ 42373 42374
= 42371 42375
* 94 41039
* 97 41041
+ 42377 42378
+ 42294 696
+ 42379 42380
* 97 41039
* 94 41041
+ 42382 42383
+ 42303 679
+ 42384 42385
= 42381 42386
all 42387
* 144 41053
* 94 41056
+ 42389 42390
* 94 16878
* 144 16873
+ 42392 42393
* 94 17232
+ 42395 164
+ 42394 42396
+ 42397 9354
+ 42391 42398
* 94 41053
* 144 41056
+ 42400 42401
+ 42317 646
+ 42316 42403
+ 42404 9359
+ 42402 42405
= 42399 42406
all 42407
all 42408
* 146 41078
* 144 41081
+ 42410 42411
* 144 521
* 146 512
+ 42413 42414
+ 42415 174
+ 42416 156
+ 42412 42417
* 144 41078
* 146 41081
+ 42419 42420
* 146 521
* 144 512
+ 42422 42423
+ 42424 165
+ 42425 148
+ 42421 42426
= 42418 42427
all 42428
all 42429
all 42430
* 141 41104
* 146 416
+ 42432 42433
* 146 10086
+ 42435 670
+ 42436 9493
+ 42437 9497
+ 42434 42438
* 146 41104
* 141 416
+ 42440 42441
* 141 10086
+ 42443 642
+ 42444 9490
+ 42445 9501
+ 42442 42446
= 42439 42447
all 42448
all 42449
all 42450
all 42451
* 139 414
+ 42453 42441
+ 688 153
+ 42455 162
+ 42454 42456
* 141 414
+ 42458 41106
+ 671 143
+ 42460 171
+ 42459 42461
= 42457 42462
all 42463
all 42464
all 42465
all 42466
all 42467
+ 41131 417
+ 419 10940
+ 422 1009
+ 42470 42471
+ 991 319
+ 42472 42473
+ 42469 42474
+ 428 41114
+ 10992 432
+ 1017 435
+ 42477 42478
+ 309 1000
+ 42479 42480
+ 42476 42481
= 42475 42482
all 42483
all 42484
all 42485
all 42486
all 42487
all 42488
spec 447 101 1796
spec 42489 103 42490
spec 42468 320 42491
spec 42452 311 42492
spec 42431 451 42493
spec 42409 455 42494
spec 42388 290 42495
spec 42376 280 42496
mp 42263 42367 42497
+ 42248 40086
+ 42257 40093
= 42499 42500
+ 42279 40111
+ 42270 40104
= 42502 42503
+ 40111 1
+ 42280 42505
= 42506 42284
imp 41896 42507
imp 42504 42508
+ 42303 40131
+ 42294 40124
= 42510 42511
+ 40131 1
+ 42304 42513
+ 40124 5
+ 42295 42515
= 42514 42516
imp 41907 42517
imp 42512 42518
all 42519
+ 42320 40148
* 144 17345
+ 42395 42522
+ 42394 42523
+ 39569 38889
+ 42524 42525
= 42521 42526
+ 40148 1
+ 42321 42528
+ 42524 17
+ 42525 5
+ 42530 42531
= 42529 42532
imp 41922 42533
imp 42527 42534
all 42535
all 42536
* 146 524
* 144 515
+ 42538 42539
+ 42424 42540
+ 39593 38943
+ 42541 42542
* 144 524
* 146 515
+ 42544 42545
+ 42415 42546
+ 39603 38923
+ 42547 42548
= 42543 42549
+ 42541 78
+ 42542 1
+ 42551 42552
+ 42547 17
+ 42548 5
+ 42554 42555
= 42553 42556
imp 82 42557
imp 42550 42558
all 42559
all 42560
all 42561
* 146 10091
+ 42443 42563
* 141 10087
* 146 10092
+ 42565 42566
+ 42564 42567
+ 42568 77
* 141 10091
+ 42435 42570
* 146 10087
* 141 10092
+ 42572 42573
+ 42571 42574
* 10057 95
* 10045 75
+ 42576 42577
+ 42578 39722
+ 42575 42579
= 42569 42580
+ 42568 78
+ 42582 259
+ 42575 17
+ 42579 5
+ 42584 42585
= 42583 42586
imp 82 42587
imp 42581 42588
all 42589
all 42590
all 42591
all 42592
* 139 674
* 141 691
+ 42594 42595
* 139 778
* 141 787
+ 42597 42598
+ 42596 42599
+ 42600 77
* 141 674
* 139 691
+ 42602 42603
* 141 778
* 139 787
+ 42605 42606
+ 42604 42607
+ 42608 75
= 42601 42609
+ 42600 78
+ 42611 259
+ 42608 17
+ 42613 262
= 42612 42614
imp 82 42615
imp 42610 42616
all 42617
all 42618
all 42619
all 42620
all 42621
* 887 10275
* 139 10280
+ 42623 42624
* 887 10276
* 139 10281
+ 42626 42627
+ 42625 42628
+ 42629 77
= 42630 256
+ 42629 78
+ 42632 259
= 42633 263
imp 82 42634
imp 42631 42635
all 42636
all 42637
all 42638
all 42639
all 42640
all 42641
spec 273 42248 1796
spec 42642 42257 42643
spec 42622 40093 42644
spec 42593 40086 42645
spec 42562 41706 42646
spec 42537 41714 42647
spec 42520 38482 42648
spec 42509 38505 42649
+ 42247 38493
+ 42256 38522
= 42651 42652
+ 42244 38501
+ 42253 38530
= 42654 42655
+ 42275 38608
+ 42266 38571
= 42657 42658
+ 42278 1
+ 42269 38563
= 42660 42661
+ 38608 1
+ 42279 42663
= 42664 42503
imp 42662 42665
imp 42659 42666
+ 42299 38705
+ 42290 38665
= 42668 42669
+ 42302 1
+ 42293 5
= 42671 42672
+ 38705 1
+ 42303 42674
+ 38665 5
+ 42294 42676
= 42675 42677
imp 42673 42678
imp 42670 42679
all 42680
+ 42316 38767
+ 42394 39569
= 42682 42683
+ 42319 1
= 42685 18
+ 38767 1
+ 42320 42687
+ 42394 17
+ 39569 5
+ 42689 42690
= 42688 42691
imp 42686 42692
imp 42684 42693
all 42694
all 42695
+ 42424 39593
+ 42415 39603
= 42697 42698
+ 42424 78
+ 39593 1
+ 42700 42701
+ 42415 17
+ 39603 5
+ 42703 42704
= 42702 42705
imp 82 42706
imp 42699 42707
all 42708
all 42709
all 42710
+ 42564 77
+ 42571 42578
= 42712 42713
+ 42564 78
+ 42715 259
+ 42571 17
+ 42578 5
+ 42717 42718
= 42716 42719
imp 82 42720
imp 42714 42721
all 42722
all 42723
all 42724
all 42725
+ 42596 77
+ 42604 75
= 42727 42728
+ 42596 78
+ 42730 259
+ 42604 17
+ 42732 262
= 42731 42733
imp 82 42734
imp 42729 42735
all 42736
all 42737
all 42738
all 42739
all 42740
+ 42625 77
= 42742 256
+ 42625 78
+ 42744 259
= 42745 263
imp 82 42746
imp 42743 42747
all 42748
all 42749
all 42750
all 42751
all 42752
all 42753
spec 273 42244 1796
spec 42754 42253 42755
spec 42741 38530 42756
spec 42726 38501 42757
spec 42711 42247 42758
spec 42696 42256 42759
spec 42681 38522 42760
spec 42667 38493 42761
+ 38530 42253
+ 38501 42244
= 42763 42764
+ 38571 1
+ 38608 42275
= 42766 42767
+ 1 38571
= 42657 42769
imp 42768 42770
+ 38665 1
+ 38705 5
= 42772 42773
+ 5 38705
+ 1 38665
= 42775 42776
imp 42774 42777
all 42778
+ 39569 1
= 42780 18
+ 1 39569
= 229 42782
imp 42781 42783
all 42784
all 42785
spec 235 38530 1796
spec 42786 38501 42787
spec 42779 42244 42788
spec 42771 42253 42789
* 101 41471
* 97 41473
+ 42791 42792
+ 39500 42793
* 97 41471
* 101 41473
+ 42795 42796
+ 39494 42797
= 42794 42798
spec 42066 5 42120
spec 42799 1 42800
mp 42765 42790 42801
mp 42656 42762 42802
+ 38522 42256
+ 38493 42247
= 42804 42805
+ 38563 1
+ 38600 42278
= 42807 42808
+ 42278 38600
+ 1 38563
= 42810 42811
imp 42809 42812
+ 38657 1
+ 38697 5
= 42814 42815
+ 5 38697
+ 1 38657
= 42817 42818
imp 42816 42819
all 42820
+ 38889 1
= 42822 18
+ 1 38889
= 229 42824
imp 42823 42825
all 42826
all 42827
spec 235 38522 1796
spec 42828 38493 42829
spec 42821 42247 42830
spec 42813 42256 42831
* 101 17276
* 97 17273
+ 42833 42834
+ 39281 42835
* 97 17276
* 101 17273
+ 42837 42838
+ 39291 42839
= 42836 42840
spec 42187 78 42208
spec 42841 17 42842
mp 42806 42832 42843
mp 42653 42803 42844
mp 42501 42650 42845
mp 41887 42846 42212
mp 42260 42498 42847
mp 42217 42241 42848
mp 40599 42216 42849
mp 40517 40596 42850
mp 40097 40514 42851
mp 39522 40082 42852
mp 38535 39509 42853
mp 594 38476 42854
intro 42855
gen 42856
gen 42857
gen 42858
gen 42859
gen 42860
gen 42861
gen 42862
gen 42863
gen 42864
gen 42865
gen 42866
gen 42867
mp 609 18119 42868
intro 42869
* 95 84
* 75 1717
+ 42871 42872
+ 42873 17213
= 42874 1
+ 7250 8020
+ 7249 42876
+ 7248 42877
+ 7247 42878
* 75 84
* 95 1717
+ 42880 42881
+ 8009 7243
+ 42882 42883
= 1 42884
= 42884 1
+ 8451 8693
+ 8454 8696
= 42888 1
+ 8450 8693
+ 7247 42890
+ 8453 8696
+ 7250 42892
= 42893 7291
= 42892 1
+ 7249 8020
+ 7248 42896
+ 7250 42897
+ 7279 8099
+ 7278 42899
+ 7251 42900
= 42901 1
+ 7250 42896
+ 7248 42903
+ 7251 42899
+ 7278 42905
= 42906 7293
spec 7757 8020 7763
refl 42904
law 42909
subst 42907 42903 42877 42908 42910
spec 7770 42896 7771
subst 42902 42904 42878 42911 42912
+ 8045 8693
+ 7250 42914
+ 8058 8696
+ 7251 42916
= 42917 7344
= 42916 1
+ 7249 8995
+ 7248 42920
+ 7279 42921
+ 7279 9001
+ 7278 42923
+ 7253 42924
= 42925 1
+ 7279 42920
+ 7248 42927
+ 7253 42923
+ 7278 42929
= 42930 7293
= 42929 1
+ 7249 9026
+ 7279 9028
= 42934 7313
refl 42933
law 42936
subst 42935 9026 8020 9035 42937
spec 9050 8995 9051
subst 42932 42933 42896 42938 42939
refl 42928
law 42941
subst 42931 42927 42896 42940 42942
spec 9068 42920 9069
subst 42926 42928 42897 42943 42944
+ 8016 8693
+ 7279 42946
+ 8057 8696
+ 7253 42948
= 42949 7317
= 42948 1
+ 8016 8692
+ 7248 42952
+ 8057 8695
+ 7278 42954
= 42955 7293
= 42954 1
+ 7249 9096
+ 7279 9098
= 42959 7313
refl 42958
law 42961
subst 42960 9096 8995 9105 42962
spec 9120 8040 9121
subst 42957 42958 42920 42963 42964
refl 42953
law 42966
subst 42956 42952 42920 42965 42967
spec 9138 8692 9139
subst 42951 42953 42921 42968 42969
refl 42947
law 42971
subst 42950 42946 42921 42970 42972
spec 8555 8693 8561
subst 42919 42947 42922 42973 42974
subst 42919 42922 42897 42945 42975
refl 42915
law 42977
subst 42918 42914 42897 42976 42978
+ 8453 1
+ 7251 8553
= 42980 42981
spec 7878 8045 7879
spec 42982 8693 42983
subst 42895 42915 42898 42979 42984
subst 42895 42898 42878 42913 42985
refl 42891
law 42987
subst 42894 42890 42878 42986 42988
+ 8454 1
+ 7250 42980
= 42990 42991
spec 7894 8450 7895
spec 42992 8693 42993
subst 42889 42891 42879 42989 42994
+ 8451 484
+ 8454 42883
= 42997 42990
= 42883 1
+ 8040 280
+ 8052 7243
= 43001 8361
refl 43000
law 43003
subst 43002 280 7626 7924 43004
= 42883 7928
refl 484
law 43007
subst 43006 451 8040 9213 43008
subst 42999 43000 8718 43005 43009
subst 42999 8718 8693 8776 43010
refl 42996
law 43012
subst 42998 484 8693 43011 43013
+ 1 42883
= 42884 43015
= 42882 1
+ 7247 8016
+ 7250 7279
+ 43018 43019
+ 7250 8057
+ 7251 7253
+ 43021 43022
= 43023 1
+ 8016 43019
+ 7247 43025
+ 8057 43022
+ 7250 43027
= 43028 7291
= 43027 1
+ 7250 8615
+ 8057 7253
+ 7251 43032
= 43033 7344
refl 43031
law 43035
subst 43034 8615 8045 8616 43036
+ 8057 7344
+ 7251 8529
= 43038 43039
spec 8545 7250 8546
spec 43040 7279 43041
subst 43030 43031 8450 43037 43042
refl 43026
law 43044
subst 43029 43025 8450 43043 43045
+ 43021 1
= 43047 8538
spec 7894 8016 7895
spec 43048 43019 43049
subst 43024 43026 8451 43046 43050
+ 43018 482
+ 43021 42881
= 43053 43047
= 42881 1
* 75 229
* 95 1718
= 43057 1
+ 288 454
+ 435 422
= 43060 1
+ 7250 454
+ 7251 422
= 43063 7344
refl 43062
law 43065
subst 43064 454 7279 8620 43066
= 43060 8624
refl 43059
law 43069
subst 43068 288 7250 7581 43070
subst 43061 43062 43019 43067 43071
* 95 25
+ 435 319
= 43073 43074
* 98 8
+ 318 310
= 43076 43077
all 43078
spec 61 75 1796
spec 43079 5 43080
spec 43075 17 43081
subst 43058 43059 43019 43072 43082
= 42881 319
= 81 230
spec 15 17 1796
spec 43085 5 43086
refl 482
law 43088
subst 43084 18 229 43087 43089
subst 43055 43056 43019 43083 43090
refl 43052
law 43092
subst 43054 482 43019 43091 43093
+ 1 42881
= 42882 43095
= 42880 1
* 77 230
* 75 240
= 43099 1
+ 289 453
+ 288 8004
= 43102 1
+ 7247 453
+ 7250 8004
= 43105 7291
refl 43104
law 43107
subst 43106 453 8016 8626 43108
= 43102 9272
refl 43101
law 43111
subst 43110 289 7247 7572 43112
subst 43103 43104 43018 43109 43113
* 75 8
+ 288 279
= 43115 43116
* 95 8
+ 309 319
= 43118 43119
all 43120
spec 61 77 1796
spec 43121 1 43122
spec 43117 78 43123
subst 43100 43101 43018 43114 43124
= 42880 279
spec 5721 1 5722
refl 481
law 43128
subst 43126 81 230 43127 43129
subst 43097 43098 43018 43125 43130
refl 483
law 43132
subst 43096 481 43018 43131 43133
subst 43017 43052 43020 43094 43134
subst 43017 43020 8451 43051 43135
refl 485
law 43137
subst 43016 483 8451 43136 43138
subst 42886 42996 42887 43014 43139
subst 42886 42887 42879 42995 43140
subst 42885 485 42879 43141 43138
+ 8693 8451
+ 8696 8454
= 43144 1
+ 7247 42877
+ 7248 43146
spec 7295 42877 7302
+ 8692 8451
+ 7248 43149
+ 8695 8454
+ 7278 43151
= 43152 7293
= 43151 1
+ 7247 42876
+ 7249 43155
spec 7315 42876 7322
+ 8040 8451
+ 7249 43158
+ 8052 8454
+ 7279 43160
= 43161 7313
= 43160 1
+ 7250 8019
+ 7247 43164
+ 8015 43165
+ 7251 8098
+ 7250 43167
+ 8017 43168
= 43169 1
+ 8015 43164
+ 7247 43171
+ 8017 43167
+ 7250 43173
= 43174 7291
spec 8245 8019 8246
refl 43172
law 43177
subst 43175 43171 42876 43176 43178
spec 8263 43164 8264
subst 43170 43172 43155 43179 43180
+ 8017 8451
+ 8015 43182
+ 8051 8454
+ 8017 43184
= 43185 8229
= 43184 1
+ 8017 8450
+ 7247 43188
+ 8051 8453
+ 7250 43190
= 43191 7291
= 43190 1
+ 7250 8291
+ 7251 8293
= 43195 7344
refl 43194
law 43197
subst 43196 8291 8019 8321 43198
spec 8336 8045 8337
subst 43193 43194 43164 43199 43200
refl 43189
law 43202
subst 43192 43188 43164 43201 43203
spec 8354 8450 8355
subst 43187 43189 43165 43204 43205
refl 43183
law 43207
subst 43186 43182 43165 43206 43208
spec 8363 8451 8369
subst 43163 43183 43166 43209 43210
subst 43163 43166 43155 43181 43211
refl 43159
law 43213
subst 43162 43158 43155 43212 43214
+ 8695 1
+ 7279 8361
= 43216 43217
spec 7451 8040 7452
spec 43218 8451 43219
subst 43154 43159 43156 43215 43220
subst 43154 43156 43146 43157 43221
refl 43150
law 43223
subst 43153 43149 43146 43222 43224
+ 8696 1
+ 7278 43216
= 43226 43227
spec 7466 8692 7467
spec 43228 8451 43229
subst 43145 43150 43147 43225 43230
subst 43145 43147 42879 43148 43231
+ 8693 479
+ 8696 17213
= 43234 43226
= 17213 1
= 17331 8553
refl 17322
law 43238
subst 43237 290 7476 7586 43239
= 17213 7590
refl 479
law 43242
subst 43241 455 8045 8631 43243
subst 43236 17322 8481 43240 43244
subst 43236 8481 8451 8564 43245
refl 43233
law 43247
subst 43235 479 8451 43246 43248
+ 1 17213
= 42874 43250
= 42873 1
+ 7248 8017
+ 7249 8015
+ 43253 43254
+ 7278 8051
+ 7279 8017
+ 43256 43257
= 43258 1
+ 8017 43254
+ 7248 43260
+ 8051 43257
+ 7278 43262
= 43263 7293
= 43262 1
+ 7249 9199
+ 7279 13595
= 43267 7313
refl 43266
law 43269
subst 43268 9199 8040 9200 43270
+ 8051 7313
+ 7279 8233
= 43272 43273
spec 8317 7249 8318
spec 43274 8015 43275
subst 43265 43266 8692 43271 43276
refl 43261
law 43278
subst 43264 43260 8692 43277 43279
+ 43256 1
= 43281 8766
spec 7466 8017 7467
spec 43282 43254 43283
subst 43259 43261 8693 43280 43284
+ 43253 477
+ 43256 42872
= 43287 43281
= 42872 1
* 77 229
* 75 1718
= 43291 1
+ 278 450
+ 454 449
= 43294 1
+ 7249 450
+ 7279 449
= 43297 7313
refl 43296
law 43299
subst 43298 450 8015 8822 43300
= 43294 9207
refl 43293
law 43303
subst 43302 278 7249 7691 43304
subst 43295 43296 43254 43301 43305
* 75 25
+ 454 279
= 43307 43308
spec 43121 5 43122
spec 43309 17 43310
subst 43292 43293 43254 43306 43311
= 42872 279
refl 477
law 43314
subst 43313 18 229 43087 43315
subst 43289 43290 43254 43312 43316
refl 43286
law 43318
subst 43288 477 43254 43317 43319
+ 1 42872
= 42873 43321
= 42871 1
* 75 230
* 95 240
= 43325 1
+ 279 449
+ 309 432
= 43328 1
+ 7248 449
+ 7278 432
= 43331 7293
refl 43330
law 43333
subst 43332 449 8017 8816 43334
= 43328 8820
refl 43327
law 43337
subst 43336 279 7248 7697 43338
subst 43329 43330 43253 43335 43339
spec 43079 1 43080
spec 43120 78 43341
subst 43326 43327 43253 43340 43342
= 42871 319
refl 476
law 43345
subst 43344 81 230 43127 43346
subst 43323 43324 43253 43343 43347
refl 478
law 43349
subst 43322 476 43253 43348 43350
subst 43252 43286 43255 43320 43351
subst 43252 43255 8693 43285 43352
refl 480
law 43354
subst 43251 478 8693 43353 43355
subst 42875 43233 43143 43249 43356
subst 42875 43143 42879 43232 43357
subst 42875 42879 485 43142 43358
gen 43359
gen 43360
gen 43361
gen 43362
gen 43363
gen 43364
mp 492 42870 43365
intro 43366
* 8009 17
* 8034 5
+ 43368 43369
* 75 17644
* 95 17625
+ 43371 43372
+ 43370 43373
= 43374 1
* 1 8015
* 1 7279
* 1 8016
* 1 8017
* 5 8015
* 5 7279
* 5 8016
* 5 8017
+ 43382 43383
+ 43381 43384
+ 43380 43385
+ 43379 43386
+ 43378 43387
+ 43377 43388
+ 43376 43389
* 8034 17
* 8009 5
+ 43391 43392
* 95 17644
* 75 17625
+ 43394 43395
+ 43393 43396
= 1 43397
= 43397 1
+ 43381 43382
+ 43379 43400
+ 43376 43401
+ 43380 43383
+ 43378 43403
+ 43377 43404
+ 43402 43405
* 5 8051
* 17 7253
* 17 8057
+ 43408 43409
+ 43407 43410
+ 43383 43411
* 5 7253
* 5 8057
* 17 8017
* 17 8051
+ 43415 43416
+ 43414 43417
+ 43413 43418
+ 43412 43419
= 43420 1
+ 43401 43405
+ 43376 43422
+ 43411 43419
+ 43383 43424
+ 43383 1
= 43425 43426
= 43424 1
+ 43378 43386
+ 43377 43429
+ 43379 43430
+ 43409 43416
+ 43408 43432
+ 43415 43433
+ 43414 43434
+ 43413 43435
+ 43407 43436
= 43437 1
+ 43379 43429
+ 43377 43439
+ 43407 43435
+ 43413 43441
+ 43413 1
= 43442 43443
+ 43414 1
+ 43407 43445
+ 43407 1
+ 43414 43447
= 43446 43448
* 17 8312
+ 43450 8
+ 43450 1
+ 5 43452
= 43451 43453
all 43454
spec 34 43379 1796
spec 43455 43378 43456
spec 43449 43386 43457
refl 43440
law 43459
subst 43444 43439 43388 43458 43460
+ 43407 43443
+ 43413 43447
= 43462 43463
spec 43455 43377 43456
spec 43464 43429 43465
subst 43438 43440 43389 43461 43466
+ 43400 43405
+ 43379 43468
+ 43410 43419
+ 43407 43470
= 43471 43447
= 43470 1
+ 43380 43384
+ 43378 43474
+ 43377 43475
+ 43381 43476
+ 43415 43432
+ 43414 43478
+ 43413 43479
+ 43408 43480
= 43481 1
+ 43381 43475
+ 43377 43483
+ 43408 43479
+ 43413 43485
= 43486 43443
= 43485 1
+ 43381 43474
+ 43378 43489
+ 43408 43478
+ 43414 43491
= 43492 43445
+ 43415 1
+ 43408 43494
+ 43408 1
+ 43415 43496
= 43495 43497
* 78 7283
+ 43499 8
+ 43499 1
+ 5 43501
= 43500 43502
all 43503
spec 34 43381 1796
spec 43504 43380 43505
spec 43498 43384 43506
refl 43490
law 43508
subst 43493 43489 43386 43507 43509
+ 43408 43445
+ 43414 43496
= 43511 43512
spec 43504 43378 43505
spec 43513 43474 43514
subst 43488 43490 43429 43510 43515
refl 43484
law 43517
subst 43487 43483 43429 43516 43518
+ 43408 43443
+ 43413 43496
= 43520 43521
spec 43504 43377 43505
spec 43522 43475 43523
subst 43482 43484 43430 43519 43524
+ 43382 43405
+ 43381 43526
+ 43409 43419
+ 43408 43528
= 43529 43496
= 43528 1
+ 43382 43404
+ 43377 43532
+ 43409 43418
+ 43413 43534
= 43535 43443
= 43534 1
+ 43382 43403
+ 43378 43538
+ 43409 43417
+ 43414 43540
= 43541 43445
+ 43409 43494
+ 43409 1
+ 43415 43544
= 43543 43545
* 78 8540
+ 43547 8
+ 43547 1
+ 5 43549
= 43548 43550
all 43551
spec 34 43382 1796
spec 43552 43380 43553
spec 43546 43383 43554
refl 43539
law 43556
subst 43542 43538 43474 43555 43557
+ 43409 43445
+ 43414 43544
= 43559 43560
spec 43552 43378 43553
spec 43561 43403 43562
subst 43537 43539 43475 43558 43563
refl 43533
law 43565
subst 43536 43532 43475 43564 43566
+ 43409 43443
+ 43413 43544
= 43568 43569
spec 43552 43377 43553
spec 43570 43404 43571
subst 43531 43533 43476 43567 43572
refl 43527
law 43574
subst 43530 43526 43476 43573 43575
+ 43410 1
+ 43408 43544
= 43577 43578
+ 43499 5
+ 43580 1
= 43581 43500
all 43582
spec 23 43381 1796
spec 43583 43382 43584
spec 43579 43405 43585
subst 43473 43527 43477 43576 43586
subst 43473 43477 43430 43525 43587
refl 43469
law 43589
subst 43472 43468 43430 43588 43590
+ 43411 1
+ 43407 43577
= 43592 43593
+ 43450 5
+ 43595 1
= 43596 43451
all 43597
spec 23 43379 1796
spec 43598 43400 43599
spec 43594 43405 43600
subst 43428 43469 43431 43591 43601
subst 43428 43431 43389 43467 43602
refl 43423
law 43604
subst 43427 43422 43389 43603 43605
+ 43412 1
+ 43383 43592
= 43607 43608
+ 43416 5
+ 43610 1
+ 43416 8
= 43611 43612
all 43613
spec 23 43376 1796
spec 43614 43401 43615
spec 43609 43405 43616
subst 43421 43423 43390 43606 43617
+ 43402 467
+ 43412 43396
= 43620 43607
= 43396 1
+ 43377 43383
+ 43378 43380
+ 43623 43624
+ 43413 43416
+ 43414 43415
+ 43626 43627
= 43628 1
+ 43383 43624
+ 43377 43630
+ 43416 43627
+ 43413 43632
= 43633 43443
= 43632 1
+ 43383 43380
+ 43378 43636
+ 43416 43415
+ 43414 43638
= 43639 43445
+ 43416 1
+ 1 43416
= 43641 43642
spec 15 43383 1796
spec 43643 43380 43644
refl 43637
law 43646
subst 43640 43636 43403 43645 43647
+ 43416 43445
+ 43414 43641
= 43649 43650
* 78 8312
+ 43652 8
+ 43652 1
+ 5 43654
= 43653 43655
all 43656
spec 34 43383 1796
spec 43657 43378 43658
spec 43651 43380 43659
subst 43635 43637 43404 43648 43660
refl 43631
law 43662
subst 43634 43630 43404 43661 43663
+ 43626 1
+ 43413 43641
= 43665 43666
* 17 7283
+ 43668 5
+ 43669 1
+ 43668 8
= 43670 43671
all 43672
spec 23 43377 1796
spec 43673 43383 43674
spec 43667 43624 43675
subst 43629 43631 43405 43664 43676
+ 43623 466
+ 43626 43395
= 43679 43665
= 43395 1
* 77 18038
* 75 18040
= 43683 1
* 77 17701
* 77 17898
+ 43685 43686
* 75 7249
* 75 17905
+ 43688 43689
= 43690 1
+ 43378 43686
+ 43414 43689
= 43693 43445
= 43689 1
* 5 450
* 17 449
= 43697 57
refl 43696
law 43699
subst 43698 450 8015 8822 43700
* 7249 17
spec 28179 17 28180
* 278 17
* 454 78
= 43705 17701
refl 43704
law 43707
subst 43706 278 7249 7691 43708
= 1 43705
spec 28191 17 28192
subst 43710 43704 43686 43711 43708
subst 43695 43704 43702 43709 43712
subst 43695 43702 43696 43703 43713
subst 43695 43696 43380 43701 43714
refl 43692
law 43716
subst 43694 43686 43380 43715 43717
+ 1 43689
= 43690 43719
= 43688 1
* 1 453
* 5 8004
= 43723 46
refl 43722
law 43725
subst 43724 453 8016 8626 43726
* 7247 78
spec 27530 78 27531
* 289 78
* 288 77
= 43731 7247
refl 43730
law 43733
subst 43732 289 7247 7572 43734
= 1 43731
spec 23761 78 27542
subst 43736 43730 43685 43737 43734
subst 43721 43730 43728 43735 43738
subst 43721 43728 43722 43729 43739
subst 43721 43722 43378 43727 43740
refl 43687
law 43742
subst 43720 43685 43378 43741 43743
subst 43691 43692 43624 43718 43744
* 75 17918
+ 43688 279
= 43746 43747
spec 43121 17701 43122
spec 43748 17898 43749
subst 43684 43687 43624 43745 43750
= 43395 279
refl 466
law 43753
subst 43752 292 18038 18098 43754
subst 43681 43682 43624 43751 43755
refl 43678
law 43757
subst 43680 466 43624 43756 43758
+ 1 43395
= 43396 43760
= 43394 1
* 75 17648
* 95 17650
= 43764 1
* 75 17639
* 75 17640
+ 43766 43767
* 95 17640
* 95 8015
+ 43769 43770
= 43771 1
+ 43377 43767
+ 43413 43770
= 43774 43443
= 43770 1
* 5 449
* 17 432
= 43778 57
refl 43777
law 43780
subst 43779 449 8017 8816 43781
* 7250 78
spec 28070 78 28071
* 288 78
* 435 77
= 43786 7247
refl 43785
law 43788
subst 43787 288 7250 7581 43789
= 1 43786
spec 28082 78 28083
subst 43791 43785 43767 43792 43789
subst 43776 43785 43783 43790 43793
subst 43776 43783 43777 43784 43794
subst 43776 43777 43383 43782 43795
refl 43773
law 43797
subst 43775 43767 43383 43796 43798
+ 1 43770
= 43771 43800
= 43769 1
* 1 454
* 5 422
= 43804 46
refl 43803
law 43806
subst 43805 454 7279 8620 43807
* 7248 17
spec 27416 17 27417
* 279 17
* 309 78
= 43812 17701
refl 43811
law 43814
subst 43813 279 7248 7697 43815
= 1 43812
spec 27428 17 27431
subst 43817 43811 43766 43818 43815
subst 43802 43811 43809 43816 43819
subst 43802 43809 43803 43810 43820
subst 43802 43803 43377 43808 43821
refl 43768
law 43823
subst 43801 43766 43377 43822 43824
subst 43772 43773 43623 43799 43825
* 95 17655
+ 43769 319
= 43827 43828
spec 43079 17639 43080
spec 43829 17640 43830
subst 43765 43768 43623 43826 43831
= 43394 319
refl 465
law 43834
subst 43833 282 17648 17717 43835
subst 43762 43763 43623 43832 43836
refl 467
law 43838
subst 43761 465 43623 43837 43839
subst 43622 43678 43625 43759 43840
subst 43622 43625 43405 43677 43841
refl 43619
law 43843
subst 43621 467 43405 43842 43844
+ 1 43396
= 43397 43846
= 43393 1
+ 43376 43379
+ 43400 43849
+ 43383 43407
+ 43410 43851
= 43852 1
+ 43379 43382
+ 43376 43854
+ 43381 43855
+ 43407 43409
+ 43383 43857
+ 43408 43858
= 43859 1
+ 43381 43854
+ 43376 43861
+ 43408 43857
+ 43383 43863
= 43864 43426
+ 43408 43447
+ 43407 43496
= 43866 43867
spec 43504 43379 43505
spec 43868 43382 43869
refl 43862
law 43871
subst 43865 43861 43401 43870 43872
+ 43408 43426
+ 43383 43496
= 43874 43875
spec 43504 43376 43505
spec 43876 43854 43877
subst 43860 43862 43402 43873 43878
+ 43382 43849
+ 43381 43880
+ 43409 43851
+ 43408 43882
= 43883 43496
= 43882 1
+ 43382 43379
+ 43376 43886
+ 43409 43407
+ 43383 43888
= 43889 43426
+ 1 43409
= 43544 43891
spec 15 43382 1796
spec 43892 43379 43893
refl 43887
law 43895
subst 43890 43886 43854 43894 43896
+ 43409 43426
+ 43383 43544
= 43898 43899
spec 43552 43376 43553
spec 43900 43379 43901
subst 43885 43887 43855 43897 43902
refl 43881
law 43904
subst 43884 43880 43855 43903 43905
spec 43579 43849 43585
subst 43853 43881 43856 43906 43907
subst 43853 43856 43402 43879 43908
+ 43400 463
+ 43410 43392
= 43911 43577
= 43392 1
* 8040 1
* 8052 5
= 43915 1
* 8015 1
+ 43917 29015
* 8017 5
* 8051 5
+ 43919 43920
= 43921 1
+ 43376 29015
+ 43383 43920
= 43924 43426
= 43920 1
* 78 7248
* 77 7278
= 43928 1
* 17701 75
* 7249 1
* 5 289
= 43931 43932
spec 72 78 23948
spec 43933 75 43934
* 291 75
* 278 95
= 43937 7578
refl 43936
law 43939
subst 43938 291 17701 17991 43940
= 1 43937
spec 23762 1 23763
spec 23807 75 43943
subst 43942 43936 43927 43944 43940
subst 43929 43936 43930 43941 43945
subst 43929 43930 43379 43935 43946
* 77 309
= 43948 289
refl 29016
law 43950
subst 43949 279 7248 7697 43951
spec 29318 1 29319
subst 43926 29016 43927 43952 43953
subst 43926 43927 43379 43947 43954
refl 43923
law 43956
subst 43925 29015 43379 43955 43957
+ 1 43920
= 43921 43959
= 43919 1
* 17 7247
* 78 7250
= 43963 1
* 17639 77
* 17640 1
* 5 291
= 43966 43967
spec 72 17 23948
spec 43968 77 43969
* 57 77
* 281 75
= 43972 7248
refl 43971
law 43974
subst 43973 57 17639 17704 43975
= 1 43972
spec 23808 1 23809
spec 23863 77 43978
subst 43977 43971 43962 43979 43975
subst 43964 43971 43965 43976 43980
subst 43964 43965 43376 43970 43981
* 17 289
* 78 288
= 43984 291
refl 43983
law 43986
subst 43985 289 7247 7572 43987
spec 29017 1 29018
subst 43961 43983 43962 43988 43989
subst 43961 43962 43376 43982 43990
refl 43918
law 43992
subst 43960 43917 43376 43991 43993
subst 43922 43923 43849 43958 43994
* 8052 1
+ 29015 29316
= 43996 43997
* 8364 1
+ 29316 46
= 43999 44000
all 44001
spec 67 8015 1796
spec 44002 8017 44003
spec 43998 1 44004
subst 43916 43918 43849 43995 44005
= 43392 51
refl 463
law 44008
subst 44007 451 8040 9213 44009
subst 43913 43914 43849 44006 44010
refl 43910
law 44012
subst 43912 463 43849 44011 44013
+ 1 43392
= 43393 44015
= 43391 1
* 8045 5
* 8058 17
= 44019 1
* 7279 5
* 8016 5
+ 44021 44022
* 7253 17
* 8057 17
+ 44024 44025
= 44026 1
+ 43381 44022
+ 43408 44025
= 44029 43496
= 44025 1
* 78 7249
* 77 7279
= 44033 1
* 17640 77
= 43917 43983
spec 23864 78 23865
spec 44036 77 44037
* 281 77
* 450 75
= 44040 7248
refl 44039
law 44042
subst 44041 281 17640 17712 44043
= 1 44040
* 450 1
* 77 57
= 44046 44047
spec 23762 5 23763
spec 44048 77 44049
subst 44045 44039 44032 44050 44043
subst 44034 44039 44035 44044 44051
subst 44034 44035 43382 44038 44052
* 78 278
* 77 454
= 44055 289
refl 44054
law 44057
subst 44056 278 7249 7691 44058
spec 29367 5 29368
subst 44031 44054 44032 44059 44060
subst 44031 44032 43382 44053 44061
refl 44028
law 44063
subst 44030 44022 43382 44062 44064
+ 1 44025
= 44026 44066
= 44024 1
* 17 7250
* 78 7251
= 44070 1
* 17898 75
* 17905 1
* 17 291
= 44073 44074
spec 23864 17 23865
spec 44075 75 44076
* 56 75
* 14885 95
= 44079 7578
refl 44078
law 44081
subst 44080 56 17898 18022 44082
= 1 44079
* 14885 1
* 78 57
= 44085 44086
spec 23808 5 23809
spec 44087 75 44088
subst 44084 44078 44069 44089 44082
subst 44071 44078 44072 44083 44090
subst 44071 44072 43381 44077 44091
* 17 288
* 78 435
= 44094 291
refl 44093
law 44096
subst 44095 288 7250 7581 44097
spec 28968 5 28969
subst 44068 44093 44069 44098 44099
subst 44068 44069 43381 44092 44100
refl 44023
law 44102
subst 44067 44021 43381 44101 44103
subst 44027 44028 43400 44065 44104
* 8058 1
+ 28966 29365
= 44106 44107
* 8556 1
+ 29257 46
= 44109 44110
all 44111
spec 67 7279 1796
spec 44112 8016 44113
spec 44108 5 44114
subst 44020 44023 43400 44105 44115
= 43391 17639
refl 462
law 44118
subst 44117 455 8045 8631 44119
subst 44017 44018 43400 44116 44120
refl 464
law 44122
subst 44016 462 43400 44121 44123
subst 43848 43910 43850 44014 44124
subst 43848 43850 43402 43909 44125
refl 468
law 44127
subst 43847 464 43402 44126 44128
subst 43399 43619 43406 43845 44129
subst 43399 43406 43390 43618 44130
subst 43398 468 43390 44131 44128
+ 43405 43402
+ 43419 43412
= 44134 1
+ 43376 43388
+ 43377 44136
+ 43413 43426
+ 43383 43443
= 44138 44139
+ 43668 1
+ 5 44141
= 43671 44142
all 44143
spec 34 43377 1796
spec 44144 43376 44145
spec 44140 43388 44146
+ 43404 43402
+ 43377 44148
+ 43418 43412
+ 43413 44150
= 44151 43443
= 44150 1
+ 43376 43387
+ 43378 44154
+ 43414 43426
+ 43383 43445
= 44156 44157
* 17 8540
+ 44159 8
+ 44159 1
+ 5 44161
= 44160 44162
all 44163
spec 34 43378 1796
spec 44164 43376 44165
spec 44158 43387 44166
+ 43403 43402
+ 43378 44168
+ 43417 43412
+ 43414 44170
= 44171 43445
= 44170 1
+ 43379 43385
+ 43376 44174
+ 43380 44175
+ 43407 43433
+ 43383 44177
+ 43415 44178
= 44179 1
+ 43380 44174
+ 43376 44181
+ 43415 44177
+ 43383 44183
= 44184 43426
+ 43415 43447
+ 43407 43494
= 44186 44187
* 78 8051
+ 44189 8
+ 44189 1
+ 5 44191
= 44190 44192
all 44193
spec 34 43380 1796
spec 44194 43379 44195
spec 44188 43385 44196
refl 44182
law 44198
subst 44185 44181 43387 44197 44199
+ 43415 43426
+ 43383 43494
= 44201 44202
spec 44194 43376 44195
spec 44203 44174 44204
subst 44180 44182 44154 44200 44205
+ 43383 43402
+ 43380 44207
+ 43416 43412
+ 43415 44209
= 44210 43494
= 44209 1
+ 43383 43401
+ 43376 44213
+ 43416 43411
+ 43383 44215
= 44216 43426
= 44215 1
+ 43383 43400
+ 43379 44219
+ 43416 43410
+ 43407 44221
= 44222 43447
= 44221 1
+ 43383 43382
+ 43381 44225
+ 43416 43409
+ 43408 44227
= 44228 43496
spec 43643 43382 43644
refl 44226
law 44231
subst 44229 44225 43384 44230 44232
+ 43416 43496
+ 43408 43641
= 44234 44235
spec 43657 43381 43658
spec 44236 43382 44237
subst 44224 44226 43385 44233 44238
refl 44220
law 44240
subst 44223 44219 43385 44239 44241
+ 43416 43447
+ 43407 43641
= 44243 44244
spec 43657 43379 43658
spec 44245 43400 44246
subst 44218 44220 44174 44242 44247
refl 44214
law 44249
subst 44217 44213 44174 44248 44250
+ 43416 43426
+ 43383 43641
= 44252 44253
spec 43657 43376 43658
spec 44254 43401 44255
subst 44212 44214 44175 44251 44256
refl 44208
law 44258
subst 44211 44207 44175 44257 44259
+ 43417 1
+ 43415 43641
= 44261 44262
+ 44189 5
+ 44264 1
= 44265 44190
all 44266
spec 23 43380 1796
spec 44267 43383 44268
spec 44263 43402 44269
subst 44173 44208 44176 44260 44270
subst 44173 44176 44154 44206 44271
refl 44169
law 44273
subst 44172 44168 44154 44272 44274
+ 43418 1
+ 43414 44261
= 44276 44277
+ 44159 5
+ 44279 1
= 44280 44160
all 44281
spec 23 43378 1796
spec 44282 43403 44283
spec 44278 43402 44284
subst 44153 44169 44155 44275 44285
subst 44153 44155 44136 44167 44286
refl 44149
law 44288
subst 44152 44148 44136 44287 44289
+ 43419 1
+ 43413 44276
= 44291 44292
spec 43673 43404 43674
spec 44293 43402 44294
subst 44135 44149 44137 44290 44295
subst 44135 44137 43390 44147 44296
+ 43405 460
+ 43419 43373
= 44299 44291
= 43373 1
+ 43376 43382
+ 43379 43381
+ 44302 44303
+ 43383 43409
+ 43407 43408
+ 44305 44306
= 44307 1
+ 43382 44303
+ 43376 44309
+ 43409 44306
+ 43383 44311
= 44312 43426
= 44311 1
+ 43382 43381
+ 43379 44315
+ 43409 43408
+ 43407 44317
= 44318 43447
spec 43892 43381 43893
refl 44316
law 44321
subst 44319 44315 43400 44320 44322
+ 43409 43447
+ 43407 43544
= 44324 44325
spec 43552 43379 43553
spec 44326 43381 44327
subst 44314 44316 43401 44323 44328
refl 44310
law 44330
subst 44313 44309 43401 44329 44331
+ 44305 1
= 44333 43899
spec 43614 43382 43615
spec 44334 44303 44335
subst 44308 44310 43402 44332 44336
+ 44302 459
+ 44305 43372
= 44339 44333
= 43372 1
* 75 18038
* 95 18040
= 44343 1
* 75 17701
* 75 17898
+ 44345 44346
* 95 7249
* 95 17905
+ 44348 44349
= 44350 1
+ 43379 44346
+ 43407 44349
= 44353 43447
= 44349 1
* 5 454
* 17 422
= 44357 57
refl 44356
law 44359
subst 44358 454 7279 8620 44360
* 7250 17
spec 28070 17 28071
* 288 17
* 435 78
= 44365 17701
refl 44364
law 44367
subst 44366 288 7250 7581 44368
= 1 44365
spec 28082 17 28083
subst 44370 44364 44346 44371 44368
subst 44355 44364 44362 44369 44372
subst 44355 44362 44356 44363 44373
subst 44355 44356 43381 44361 44374
refl 44352
law 44376
subst 44354 44346 43381 44375 44377
+ 1 44349
= 44350 44379
= 44348 1
* 1 449
* 5 432
= 44383 46
refl 44382
law 44385
subst 44384 449 8017 8816 44386
* 7248 78
spec 27416 78 27417
* 279 78
* 309 77
= 44391 7247
refl 44390
law 44393
subst 44392 279 7248 7697 44394
= 1 44391
spec 27428 78 27431
subst 44396 44390 44345 44397 44394
subst 44381 44390 44388 44395 44398
subst 44381 44388 44382 44389 44399
subst 44381 44382 43379 44387 44400
refl 44347
law 44402
subst 44380 44345 43379 44401 44403
subst 44351 44352 44303 44378 44404
* 95 17918
+ 44348 319
= 44406 44407
spec 43079 17701 43080
spec 44408 17898 44409
subst 44344 44347 44303 44405 44410
= 43372 319
refl 459
law 44413
subst 44412 292 18038 18098 44414
subst 44341 44342 44303 44411 44415
refl 44338
law 44417
subst 44340 459 44303 44416 44418
+ 1 43372
= 43373 44420
= 43371 1
* 77 17648
* 75 17650
= 44424 1
* 77 17639
* 77 17640
+ 44426 44427
* 75 8015
+ 43767 44429
= 44430 1
+ 43376 44427
+ 43383 44429
= 44433 43426
= 44429 1
* 5 453
* 17 8004
= 44437 57
refl 44436
law 44439
subst 44438 453 8016 8626 44440
* 7249 78
spec 28179 78 28180
* 278 78
* 454 77
= 44445 7247
refl 44444
law 44447
subst 44446 278 7249 7691 44448
= 1 44445
spec 28191 78 28192
subst 44450 44444 44427 44451 44448
subst 44435 44444 44442 44449 44452
subst 44435 44442 44436 44443 44453
subst 44435 44436 43382 44441 44454
refl 44432
law 44456
subst 44434 44427 43382 44455 44457
+ 1 44429
= 44430 44459
= 43767 1
* 1 450
= 43777 46
refl 44462
law 44464
subst 44463 450 8015 8822 44465
* 7247 17
spec 27530 17 27531
* 289 17
= 43785 17701
refl 44469
law 44471
subst 44470 289 7247 7572 44472
= 1 43785
spec 23761 17 27542
subst 44474 44469 44426 44475 44472
subst 44461 44469 44467 44473 44476
subst 44461 44467 44462 44468 44477
subst 44461 44462 43376 44466 44478
refl 44428
law 44480
subst 44460 44426 43376 44479 44481
subst 44431 44432 44302 44458 44482
* 75 17655
+ 43767 279
= 44484 44485
spec 43121 17639 43122
spec 44486 17640 44487
subst 44425 44428 44302 44483 44488
= 43371 279
refl 458
law 44491
subst 44490 282 17648 17717 44492
subst 44422 44423 44302 44489 44493
refl 460
law 44495
subst 44421 458 44302 44494 44496
subst 44301 44338 44304 44419 44497
subst 44301 44304 43402 44337 44498
refl 44298
law 44500
subst 44300 460 43402 44499 44501
+ 1 43373
= 43374 44503
= 43370 1
+ 43377 43378
+ 43403 44506
+ 43413 43414
+ 43417 44508
= 44509 1
+ 43378 43383
+ 43377 44511
+ 43380 44512
+ 43414 43416
+ 43413 44514
+ 43415 44515
= 44516 1
+ 43380 44511
+ 43377 44518
+ 43415 44514
+ 43413 44520
= 44521 43443
+ 43415 43445
+ 43414 43494
= 44523 44524
spec 44194 43378 44195
spec 44525 43383 44526
refl 44519
law 44528
subst 44522 44518 43404 44527 44529
+ 43415 43443
+ 43413 43494
= 44531 44532
spec 44194 43377 44195
spec 44533 44511 44534
subst 44517 44519 43405 44530 44535
+ 43383 44506
+ 43380 44537
+ 43416 44508
+ 43415 44539
= 44540 43494
= 44539 1
+ 43383 43378
+ 43377 44543
+ 43416 43414
+ 43413 44545
= 44546 43443
spec 43643 43378 43644
refl 44544
law 44549
subst 44547 44543 44511 44548 44550
+ 43416 43443
= 44552 43666
spec 43657 43377 43658
spec 44553 43378 44554
subst 44542 44544 44512 44551 44555
refl 44538
law 44557
subst 44541 44537 44512 44556 44558
spec 44263 44506 44269
subst 44510 44538 44513 44559 44560
subst 44510 44513 43405 44536 44561
+ 43403 456
+ 43417 43369
= 44564 44261
= 43369 1
* 8045 1
* 8058 5
= 44568 1
* 8016 1
+ 28177 44570
* 7253 5
* 8057 5
+ 44572 44573
= 44574 1
+ 43377 44570
+ 43413 44573
= 44577 43443
= 44573 1
* 78 7247
* 77 7250
= 44581 1
* 17701 77
spec 43933 77 43934
* 291 77
* 278 75
= 44586 7248
refl 44585
law 44588
subst 44587 291 17701 17991 44589
= 1 44586
spec 23807 77 43943
subst 44591 44585 44580 44592 44589
subst 44582 44585 44583 44590 44593
subst 44582 44583 43378 44584 44594
* 78 289
* 77 288
= 44597 289
refl 44596
law 44599
subst 44598 289 7247 7572 44600
spec 29367 1 29368
subst 44579 44596 44580 44601 44602
subst 44579 44580 43378 44595 44603
refl 44576
law 44605
subst 44578 44570 43378 44604 44606
+ 1 44573
= 44574 44608
= 44572 1
* 17 7248
* 78 7278
= 44612 1
* 17639 75
spec 43968 75 43969
* 57 75
* 281 95
= 44617 7578
refl 44616
law 44619
subst 44618 57 17639 17704 44620
= 1 44617
spec 23863 75 43978
subst 44622 44616 44611 44623 44620
subst 44613 44616 44614 44621 44624
subst 44613 44614 43377 44615 44625
* 78 309
= 44627 291
refl 28178
law 44629
subst 44628 279 7248 7697 44630
spec 28968 1 28969
subst 44610 28178 44611 44631 44632
subst 44610 44611 43377 44626 44633
refl 44571
law 44635
subst 44609 28177 43377 44634 44636
subst 44575 44576 44506 44607 44637
spec 44108 1 44114
subst 44569 44571 44506 44638 44639
= 43369 51
refl 456
law 44642
subst 44641 455 8045 8631 44643
subst 44566 44567 44506 44640 44644
refl 44563
law 44646
subst 44565 456 44506 44645 44647
+ 1 43369
= 43370 44649
= 43368 1
* 8040 5
* 8052 17
= 44653 1
* 8015 5
+ 44655 43919
* 8017 17
* 8051 17
+ 44657 44658
= 44659 1
+ 43380 43919
+ 43415 44658
= 44662 43494
= 44658 1
* 77 7251
= 44665 1
* 17640 75
spec 44036 75 44037
* 450 95
= 44669 7578
refl 43972
law 44671
subst 44670 281 17640 17712 44672
= 1 44669
spec 44048 75 44049
subst 44674 43972 43963 44675 44672
subst 44666 43972 44667 44673 44676
subst 44666 44667 43383 44668 44677
* 77 435
= 44679 289
refl 43984
law 44681
subst 44680 288 7250 7581 44682
spec 29318 5 29319
subst 44664 43984 43963 44683 44684
subst 44664 43963 43383 44678 44685
refl 44661
law 44687
subst 44663 43919 43383 44686 44688
+ 1 44658
= 44659 44690
= 44657 1
* 17 7249
* 78 7279
= 44694 1
* 17898 77
spec 44075 77 44076
* 56 77
* 14885 75
= 44699 7248
refl 44698
law 44701
subst 44700 56 17898 18022 44702
= 1 44699
spec 44087 77 44088
subst 44704 44698 44693 44705 44702
subst 44695 44698 44696 44703 44706
subst 44695 44696 43380 44697 44707
* 17 278
* 78 454
= 44710 291
refl 44709
law 44712
subst 44711 278 7249 7691 44713
spec 29017 5 29018
subst 44692 44709 44693 44714 44715
subst 44692 44693 43380 44708 44716
refl 44656
law 44718
subst 44691 44655 43380 44717 44719
subst 44660 44661 43403 44689 44720
spec 43998 5 44004
subst 44654 44656 43403 44721 44722
= 43368 17639
refl 452
law 44725
subst 44724 451 8040 9213 44726
subst 44651 44652 43403 44723 44727
refl 457
law 44729
subst 44650 452 43403 44728 44730
subst 44505 44563 44507 44648 44731
subst 44505 44507 43405 44562 44732
refl 461
law 44734
subst 44504 457 43405 44733 44735
subst 43375 44298 44133 44502 44736
subst 43375 44133 43390 44297 44737
subst 43375 43390 468 44132 44738
gen 44739
gen 44740
gen 44741
gen 44742
gen 44743
gen 44744
mp 475 43367 44745
intro 44746
+ 305 5
* 103 44748
+ 347 17
* 98 44750
+ 44749 44751
+ 17345 7265
+ 44753 8008
+ 44752 44754
= 44755 1
+ 8540 8312
+ 7283 44757
+ 8051 44758
+ 7254 44759
+ 7253 44760
+ 7252 44761
+ 7251 44762
+ 8014 44763
+ 7278 44764
+ 7606 44765
+ 7578 44766
* 98 44748
* 103 44750
+ 44768 44769
+ 17232 7242
+ 44771 8033
+ 44770 44772
= 1 44773
= 44773 1
+ 7253 13820
+ 7252 44776
+ 8014 44777
+ 7578 44778
+ 8051 8312
+ 7254 44780
+ 7251 44781
+ 7278 44782
+ 7606 44783
+ 44779 44784
+ 7283 13915
+ 825 44786
+ 816 44787
+ 8014 44788
+ 8312 1317
+ 1310 44790
+ 7254 44791
+ 7252 44792
+ 802 44793
+ 44789 44794
= 44795 1
+ 44778 44784
+ 7578 44797
+ 44788 44794
+ 8014 44799
= 44800 8077
= 44799 1
+ 7278 44763
+ 7606 44803
+ 8014 44804
+ 13914 1317
+ 1301 44806
+ 8312 44807
+ 1310 44808
+ 7283 44809
+ 825 44810
+ 7254 44811
+ 7252 44812
+ 802 44813
+ 816 44814
= 44815 1
+ 8014 44803
+ 7606 44817
+ 816 44813
+ 802 44819
= 44820 8112
spec 8159 44763 8165
refl 44818
law 44823
subst 44821 44817 44765 44822 44824
spec 8181 44803 8182
subst 44816 44818 44766 44825 44826
+ 44777 44784
+ 8014 44828
+ 44787 44794
+ 816 44830
= 44831 8081
= 44830 1
+ 7251 44761
+ 7278 44834
+ 7606 44835
+ 7252 44836
+ 7254 44810
+ 7252 44838
+ 802 44839
+ 825 44840
= 44841 1
+ 7252 44835
+ 7606 44843
+ 825 44839
+ 802 44845
= 44846 8112
= 44845 1
+ 7252 44834
+ 7278 44849
+ 825 44838
+ 7252 44851
= 44852 7297
spec 7802 44761 7803
refl 44850
law 44855
subst 44853 44849 44763 44854 44856
+ 825 7297
+ 7252 7388
= 44858 44859
spec 7499 7278 7500
spec 44860 44834 44861
subst 44848 44850 44803 44857 44862
refl 44844
law 44864
subst 44847 44843 44803 44863 44865
+ 825 8112
+ 802 7388
= 44867 44868
spec 7499 7606 7500
spec 44869 44835 44870
subst 44842 44844 44804 44866 44871
+ 44776 44784
+ 7252 44873
+ 44786 44794
+ 825 44875
= 44876 7388
= 44875 1
+ 7251 44760
+ 7278 44879
+ 7606 44880
+ 7253 44881
+ 7254 44809
+ 7252 44883
+ 802 44884
+ 7283 44885
= 44886 1
+ 7253 44880
+ 7606 44888
+ 7283 44884
+ 802 44890
= 44891 8112
= 44890 1
+ 7253 44879
+ 7278 44894
+ 7283 44883
+ 7252 44896
= 44897 7297
spec 7842 44760 7843
refl 44895
law 44900
subst 44898 44894 44834 44899 44901
+ 7283 7297
+ 7252 7523
= 44903 44904
spec 7538 7278 7539
spec 44905 44879 44906
subst 44893 44895 44835 44902 44907
refl 44889
law 44909
subst 44892 44888 44835 44908 44910
+ 7283 8112
+ 802 7523
= 44912 44913
spec 7538 7606 7539
spec 44914 44880 44915
subst 44887 44889 44836 44911 44916
+ 13820 44784
+ 7253 44918
+ 13915 44794
+ 7283 44920
= 44921 7523
= 44920 1
+ 8051 44757
+ 7254 44924
+ 7251 44925
+ 7278 44926
+ 7606 44927
+ 7283 44928
+ 8312 44806
+ 1310 44930
+ 7254 44931
+ 7252 44932
+ 802 44933
+ 1301 44934
= 44935 1
+ 7283 44927
+ 7606 44937
+ 1301 44933
+ 802 44939
= 44940 8112
= 44939 1
+ 7283 44926
+ 7278 44943
+ 1301 44932
+ 7252 44945
= 44946 7297
= 44945 1
+ 7283 44925
+ 7251 44949
+ 1301 44931
+ 7254 44951
= 44952 7346
= 44951 1
+ 7283 44924
+ 7254 44955
+ 1301 44930
+ 1310 44957
= 44958 7350
+ 1301 8314
+ 8312 7535
= 44960 44961
+ 1326 8
+ 5 28313
= 44963 44964
all 44965
spec 34 7283 1796
spec 44966 8051 44967
spec 44962 44757 44968
refl 44956
law 44970
subst 44959 44955 44759 44969 44971
+ 1301 7350
+ 1310 7535
= 44973 44974
spec 44966 7254 44967
spec 44975 44924 44976
subst 44954 44956 44760 44972 44977
refl 44950
law 44979
subst 44953 44949 44760 44978 44980
+ 1301 7346
+ 7254 7535
= 44982 44983
spec 44966 7251 44967
spec 44984 44925 44985
subst 44948 44950 44879 44981 44986
refl 44944
law 44988
subst 44947 44943 44879 44987 44989
+ 1301 7297
+ 7252 7535
= 44991 44992
spec 44966 7278 44967
spec 44993 44926 44994
subst 44942 44944 44880 44990 44995
refl 44938
law 44997
subst 44941 44937 44880 44996 44998
+ 1301 8112
+ 802 7535
= 45000 45001
spec 44966 7606 44967
spec 45002 44927 45003
subst 44936 44938 44881 44999 45004
+ 8540 44784
+ 7283 45006
+ 13914 44794
+ 1301 45008
= 45009 7535
= 45008 1
+ 8540 44783
+ 7606 45012
+ 13914 44793
+ 802 45014
= 45015 8112
= 45014 1
+ 8540 44782
+ 7278 45018
+ 13914 44792
+ 7252 45020
= 45021 7297
= 45020 1
+ 8540 44781
+ 7251 45024
+ 13914 44791
+ 7254 45026
= 45027 7346
= 45026 1
+ 8540 44780
+ 7254 45030
+ 13914 44790
+ 1310 45032
= 45033 7350
+ 13914 8314
+ 13914 1
+ 8312 45036
= 45035 45037
+ 1327 8
+ 1327 1
+ 5 45040
= 45039 45041
all 45042
spec 34 8540 1796
spec 45043 8051 45044
spec 45038 8312 45045
refl 45031
law 45047
subst 45034 45030 44924 45046 45048
+ 13914 7350
+ 1310 45036
= 45050 45051
spec 45043 7254 45044
spec 45052 44780 45053
subst 45029 45031 44925 45049 45054
refl 45025
law 45056
subst 45028 45024 44925 45055 45057
+ 13914 7346
+ 7254 45036
= 45059 45060
spec 45043 7251 45044
spec 45061 44781 45062
subst 45023 45025 44926 45058 45063
refl 45019
law 45065
subst 45022 45018 44926 45064 45066
+ 13914 7297
+ 7252 45036
= 45068 45069
spec 45043 7278 45044
spec 45070 44782 45071
subst 45017 45019 44927 45067 45072
refl 45013
law 45074
subst 45016 45012 44927 45073 45075
+ 13914 8112
+ 802 45036
= 45077 45078
spec 45043 7606 45044
spec 45079 44783 45080
subst 45011 45013 44928 45076 45081
refl 45007
law 45083
subst 45010 45006 44928 45082 45084
+ 13915 1
+ 1301 45036
= 45086 45087
+ 1326 5
+ 45089 1
= 45090 44963
all 45091
spec 23 7283 1796
spec 45092 8540 45093
spec 45088 44784 45094
subst 44923 45007 44929 45085 45095
subst 44923 44929 44881 45005 45096
refl 44919
law 45098
subst 44922 44918 44881 45097 45099
+ 44786 1
+ 7283 45086
= 45101 45102
+ 1301 5
+ 45104 1
= 45105 7534
all 45106
spec 23 7253 1796
spec 45107 13820 45108
spec 45103 44784 45109
subst 44878 44919 44882 45100 45110
subst 44878 44882 44836 44917 45111
refl 44874
law 45113
subst 44877 44873 44836 45112 45114
+ 44787 1
+ 825 45101
= 45116 45117
spec 7552 44776 7553
spec 45118 44784 45119
subst 44833 44874 44837 45115 45120
subst 44833 44837 44804 44872 45121
refl 44829
law 45123
subst 44832 44828 44804 45122 45124
+ 44788 1
+ 816 45116
= 45126 45127
spec 8382 44777 8383
spec 45128 44784 45129
subst 44802 44829 44805 45125 45130
subst 44802 44805 44766 44827 45131
refl 44798
law 45133
subst 44801 44797 44766 45132 45134
+ 44789 1
+ 8014 45126
= 45136 45137
spec 8407 44778 8408
spec 45138 44784 45139
subst 44796 44798 44767 45135 45140
+ 44779 438
+ 44789 44772
= 45143 45136
= 44772 1
+ 44782 8603
+ 44792 8605
= 45147 1
+ 7278 44781
+ 7606 45149
+ 7251 45150
+ 7252 44791
+ 802 45152
+ 7254 45153
= 45154 1
+ 7251 45149
+ 7606 45156
+ 7254 45152
+ 802 45158
= 45159 8112
+ 7254 7297
+ 7252 7346
= 45161 45162
spec 7353 7278 7354
spec 45163 44781 45164
refl 45157
law 45166
subst 45160 45156 44783 45165 45167
+ 7254 8112
+ 802 7346
= 45169 45170
spec 7353 7606 7354
spec 45171 45149 45172
subst 45155 45157 44784 45168 45173
+ 44781 8603
+ 7251 45175
+ 44791 8605
+ 7254 45177
= 45178 7346
= 45177 1
+ 7278 44780
+ 7606 45181
+ 7254 45182
+ 7252 44790
+ 802 45184
+ 1310 45185
= 45186 1
+ 7254 45181
+ 7606 45188
+ 1310 45184
+ 802 45190
= 45191 8112
+ 1310 7297
+ 7252 7350
= 45193 45194
spec 7404 7278 7405
spec 45195 44780 45196
refl 45189
law 45198
subst 45192 45188 45149 45197 45199
+ 1310 8112
+ 802 7350
= 45201 45202
spec 7404 7606 7405
spec 45203 45181 45204
subst 45187 45189 45150 45200 45205
+ 44780 8603
+ 7254 45207
+ 44790 8605
+ 1310 45209
= 45210 7350
= 45209 1
+ 7278 8312
+ 7606 45213
+ 8051 45214
+ 7252 1317
+ 802 45216
+ 8312 45217
= 45218 1
+ 8051 45213
+ 7606 45220
+ 8312 45216
+ 802 45222
= 45223 8112
+ 8312 7297
+ 7252 8314
= 45225 45226
+ 1317 8
+ 1317 1
+ 5 45229
= 45228 45230
all 45231
spec 34 8051 1796
spec 45232 7278 45233
spec 45227 8312 45234
refl 45221
law 45236
subst 45224 45220 45181 45235 45237
+ 8312 8112
+ 802 8314
= 45239 45240
spec 45232 7606 45233
spec 45241 45213 45242
subst 45219 45221 45182 45238 45243
+ 8312 8603
+ 8051 45245
+ 1317 8605
+ 8312 45247
= 45248 8314
= 45247 1
+ 8312 7278
+ 7606 45251
+ 1317 7252
+ 802 45253
= 45254 8112
+ 1 1317
= 45229 45256
spec 15 8312 1796
spec 45257 7278 45258
refl 45252
law 45260
subst 45255 45251 45213 45259 45261
+ 1317 8112
+ 802 45229
= 45263 45264
+ 1316 8
+ 5 28353
= 45266 45267
all 45268
spec 34 8312 1796
spec 45269 7606 45270
spec 45265 7278 45271
subst 45250 45252 45214 45262 45272
refl 45246
law 45274
subst 45249 45245 45214 45273 45275
+ 44790 1
+ 8312 45229
= 45277 45278
+ 1317 5
+ 45280 1
= 45281 45228
all 45282
spec 23 8051 1796
spec 45283 8312 45284
spec 45279 8603 45285
subst 45212 45246 45215 45276 45286
subst 45212 45215 45182 45244 45287
refl 45208
law 45289
subst 45211 45207 45182 45288 45290
+ 44791 1
+ 1310 45277
= 45292 45293
+ 1309 5
+ 45295 1
= 45296 7400
all 45297
spec 23 7254 1796
spec 45298 44780 45299
spec 45294 8603 45300
subst 45180 45208 45183 45291 45301
subst 45180 45183 45150 45206 45302
refl 45176
law 45304
subst 45179 45175 45150 45303 45305
+ 44792 1
+ 7254 45292
= 45307 45308
spec 7436 44781 7437
spec 45309 8603 45310
subst 45148 45176 45151 45306 45311
subst 45148 45151 44784 45174 45312
+ 44782 311
+ 44792 8033
= 45315 45307
refl 45314
law 45317
subst 45316 311 8603 8657 45318
+ 1 8033
= 44772 45320
= 44771 1
+ 44780 7271
+ 44790 7280
= 45324 1
+ 7254 8312
+ 7251 45326
+ 8051 45327
+ 1310 1317
+ 7254 45329
+ 8312 45330
= 45331 1
+ 8051 45326
+ 7251 45333
+ 8312 45329
+ 7254 45335
= 45336 7346
+ 8312 7350
+ 1310 8314
= 45338 45339
spec 45232 7254 45233
spec 45340 8312 45341
refl 45334
law 45343
subst 45337 45333 44781 45342 45344
+ 8312 7346
+ 7254 8314
= 45346 45347
spec 45232 7251 45233
spec 45348 45326 45349
subst 45332 45334 44782 45345 45350
+ 8312 7271
+ 8051 45352
+ 1317 7280
+ 8312 45354
= 45355 8314
= 45354 1
+ 8312 7254
+ 7251 45358
+ 1317 1310
+ 7254 45360
= 45361 7346
spec 45257 7254 45258
refl 45359
law 45364
subst 45362 45358 45326 45363 45365
+ 1317 7346
+ 7254 45229
= 45367 45368
spec 45269 7251 45270
spec 45369 7254 45370
subst 45357 45359 45327 45366 45371
refl 45353
law 45373
subst 45356 45352 45327 45372 45374
spec 45279 7271 45285
subst 45325 45353 45328 45375 45376
subst 45325 45328 44782 45351 45377
+ 44780 436
+ 44790 7242
= 45380 45277
refl 45379
law 45382
subst 45381 436 7271 7945 45383
+ 1 7242
= 44771 45385
= 17232 1
spec 45257 8051 45258
+ 8312 432
+ 1317 431
= 45390 45229
spec 7607 77 7608
refl 45389
law 45393
subst 45391 432 8051 45392 45394
+ 1 431
= 17232 45396
spec 7598 75 7599
refl 433
law 45399
subst 45397 431 8312 45398 45400
subst 45387 45389 13816 45395 45401
subst 45387 13816 44780 45388 45402
refl 437
law 45404
subst 45386 433 44780 45403 45405
subst 45322 45379 45323 45384 45406
subst 45322 45323 44782 45378 45407
refl 438
law 45409
subst 45321 437 44782 45408 45410
subst 45145 45314 45146 45319 45411
subst 45145 45146 44784 45313 45412
refl 45142
law 45414
subst 45144 438 44784 45413 45415
+ 1 44772
= 44773 45417
= 44770 1
+ 7253 8540
+ 7578 45420
+ 7252 7283
+ 8014 45422
+ 45421 45423
+ 7283 13914
+ 8014 45425
+ 825 1301
+ 816 45427
+ 45426 45428
= 45429 1
+ 45420 45423
+ 7578 45431
+ 45425 45428
+ 8014 45433
= 45434 8077
= 45433 1
+ 7252 13820
+ 8014 45437
+ 7253 45438
+ 825 13915
+ 816 45440
+ 7283 45441
= 45442 1
+ 7253 45437
+ 8014 45444
+ 7283 45440
+ 816 45446
= 45447 8081
+ 7283 7388
= 45449 7547
spec 7538 7252 7539
spec 45450 13820 45451
refl 45445
law 45453
subst 45448 45444 44777 45452 45454
+ 7283 8081
+ 816 7523
= 45456 45457
spec 7538 8014 7539
spec 45458 45437 45459
subst 45443 45445 44778 45455 45460
+ 8540 45423
+ 7253 45462
+ 13914 45428
+ 7283 45464
= 45465 7523
= 45464 1
+ 8540 45422
+ 8014 45468
+ 13914 45427
+ 816 45470
= 45471 8081
= 45470 1
+ 8540 7283
+ 7252 45474
+ 13914 1301
+ 825 45476
= 45477 7388
+ 1 13914
= 45036 45479
spec 15 8540 1796
spec 45480 7283 45481
refl 45475
law 45483
subst 45478 45474 13820 45482 45484
+ 13914 7388
+ 825 45036
= 45486 45487
spec 45043 7252 45044
spec 45488 7283 45489
subst 45473 45475 45437 45485 45490
refl 45469
law 45492
subst 45472 45468 45437 45491 45493
+ 13914 8081
+ 816 45036
= 45495 45496
spec 45043 8014 45044
spec 45497 45422 45498
subst 45467 45469 45438 45494 45499
refl 45463
law 45501
subst 45466 45462 45438 45500 45502
+ 45425 1
+ 7283 45036
= 45504 45505
spec 45107 8540 45108
spec 45506 45423 45507
subst 45436 45463 45439 45503 45508
subst 45436 45439 44778 45461 45509
refl 45432
law 45511
subst 45435 45431 44778 45510 45512
+ 45426 1
+ 8014 45504
= 45514 45515
spec 8407 45420 8408
spec 45516 45423 45517
subst 45430 45432 44779 45513 45518
+ 45421 429
+ 45426 44769
= 45521 45514
= 44769 1
+ 17 77
+ 5 45524
* 98 45525
+ 78 75
+ 17 45527
* 103 45528
= 45529 1
* 98 45524
+ 318 45531
* 103 45527
+ 698 45533
= 45534 1
+ 8014 45531
+ 816 45533
= 45537 8081
= 45533 1
+ 423 420
+ 680 496
= 45541 1
+ 7252 420
+ 825 496
= 45544 7388
spec 7598 77 7599
refl 45543
law 45547
subst 45545 420 7283 45546 45548
+ 1 496
= 45541 45550
refl 45540
law 45552
subst 45551 423 7252 7600 45553
subst 45542 45543 45422 45549 45554
* 103 81
+ 680 649
= 45556 45557
* 101 8
+ 648 664
= 45559 45560
all 45561
spec 61 98 1796
spec 45562 17 45563
spec 45558 77 45564
subst 45539 45540 45422 45555 45565
refl 45536
law 45567
subst 45538 45531 45422 45566 45568
+ 1 45533
= 45534 45570
refl 45532
law 45572
subst 45571 318 8014 8836 45573
subst 45535 45536 45423 45569 45574
* 103 25
+ 698 649
= 45576 45577
spec 45562 5 45563
spec 45578 45524 45579
subst 45530 45532 45423 45575 45580
= 44769 649
= 44750 1
+ 45524 5
+ 45527 17
= 45585 1
+ 17 240
+ 78 25
+ 17 81
= 45588 45589
+ 77 8
+ 5 259
= 45591 45592
all 45593
spec 34 17 1796
spec 45594 5 45595
spec 45590 77 45596
+ 17 84
+ 78 76
= 45599 81
spec 17869 5 17870
refl 45598
law 45602
subst 45600 84 240 45601 45603
+ 45527 1
+ 78 83
= 45605 45606
+ 84 1
= 45608 45591
all 45609
spec 23 17 1796
spec 45610 77 45611
spec 45607 5 45612
subst 45586 45598 45587 45604 45613
subst 45586 45587 45525 45597 45614
= 44750 5725
spec 17869 17 17870
refl 416
law 45618
subst 45616 360 45524 45617 45619
subst 45583 45584 45525 45615 45620
refl 429
law 45622
subst 45582 416 45525 45621 45623
subst 45523 45526 45423 45581 45624
refl 45520
law 45626
subst 45522 429 45423 45625 45627
+ 1 44769
= 44770 45629
= 44768 1
+ 1 45527
* 95 45632
+ 77 95
+ 5 45634
* 98 45635
= 45636 1
* 95 45527
+ 319 45638
* 98 45634
+ 318 45640
= 45641 1
+ 7578 45638
+ 8014 45640
= 45644 8077
= 45640 1
+ 422 419
+ 420 12946
= 45648 1
+ 7253 419
+ 7283 12946
= 45651 7523
spec 7607 75 7608
refl 45650
law 45654
subst 45652 419 8540 45653 45655
+ 1 12946
= 45648 45657
refl 45647
law 45659
subst 45658 422 7253 7609 45660
subst 45649 45650 45420 45656 45661
* 98 259
+ 420 310
= 45663 45664
* 103 8
+ 663 649
= 45666 45667
all 45668
spec 61 95 1796
spec 45669 78 45670
spec 45665 75 45671
subst 45646 45647 45420 45662 45672
refl 45643
law 45674
subst 45645 45638 45420 45673 45675
+ 1 45640
= 45641 45677
refl 45639
law 45679
subst 45678 319 7578 8842 45680
subst 45642 45643 45421 45676 45681
spec 45669 1 45670
spec 43078 45527 45683
subst 45637 45639 45421 45682 45684
= 44768 310
= 44748 1
+ 45634 5
= 45688 1
+ 78 241
+ 75 8
+ 5 83
= 45691 45692
all 45693
spec 34 78 1796
spec 45694 1 45695
spec 45593 75 45696
+ 77 5855
= 45698 259
spec 7143 1 7144
refl 45606
law 45701
subst 45699 83 241 45700 45702
+ 45634 1
+ 77 5847
= 45704 45705
+ 262 1
= 45707 45691
all 45708
spec 23 78 1796
spec 45709 75 45710
spec 45706 1 45711
subst 45689 45606 45690 45703 45712
subst 45689 45690 45632 45697 45713
= 44748 13
spec 7143 78 7144
refl 414
law 45717
subst 45715 347 45527 45716 45718
subst 45687 45605 45632 45714 45719
refl 428
law 45721
subst 45686 414 45632 45720 45722
subst 45631 45633 45421 45685 45723
refl 430
law 45725
subst 45630 428 45421 45724 45726
subst 45419 45520 45424 45628 45727
subst 45419 45424 44779 45519 45728
refl 439
law 45730
subst 45418 430 44779 45729 45731
subst 44775 45142 44785 45416 45732
subst 44775 44785 44767 45141 45733
subst 44774 439 44767 45734 45731
+ 44784 44779
+ 44794 44789
= 45737 1
+ 7578 44765
+ 7606 45739
spec 8887 44765 8888
+ 44783 44779
+ 7606 45742
+ 44793 44789
+ 802 45744
= 45745 8112
= 45744 1
+ 7578 44764
+ 7278 45748
spec 8976 44764 8977
+ 44782 44779
+ 7278 45751
+ 44792 44789
+ 7252 45753
= 45754 7297
= 45753 1
+ 8014 44762
+ 7578 45757
+ 7251 45758
+ 816 44811
+ 8014 45760
+ 7254 45761
= 45762 1
+ 7251 45757
+ 7578 45764
+ 7254 45760
+ 8014 45766
= 45767 8077
+ 7254 8081
+ 816 7346
= 45769 45770
spec 7353 8014 7354
spec 45771 44762 45772
refl 45765
law 45774
subst 45768 45764 44764 45773 45775
+ 7254 8077
+ 8014 7346
= 45777 45778
spec 7353 7578 7354
spec 45779 45757 45780
subst 45763 45765 45748 45776 45781
+ 44781 44779
+ 7251 45783
+ 44791 44789
+ 7254 45785
= 45786 7346
= 45785 1
+ 7253 44759
+ 7252 45789
+ 8014 45790
+ 7578 45791
+ 7254 45792
+ 7283 44808
+ 825 45794
+ 816 45795
+ 8014 45796
+ 1310 45797
= 45798 1
+ 7254 45791
+ 7578 45800
+ 1310 45796
+ 8014 45802
= 45803 8077
= 45802 1
+ 7254 45790
+ 8014 45806
+ 1310 45795
+ 816 45808
= 45809 8081
= 45808 1
+ 7254 45789
+ 7252 45812
+ 1310 45794
+ 825 45814
= 45815 7388
+ 1310 7523
+ 7283 7350
= 45817 45818
spec 7404 7253 7405
spec 45819 44759 45820
refl 45813
law 45822
subst 45816 45812 44761 45821 45823
spec 7399 45789 7406
subst 45811 45813 44762 45824 45825
refl 45807
law 45827
subst 45810 45806 44762 45826 45828
+ 1310 8081
+ 816 7350
= 45830 45831
spec 7404 8014 7405
spec 45832 45790 45833
subst 45805 45807 45757 45829 45834
refl 45801
law 45836
subst 45804 45800 45757 45835 45837
+ 1310 8077
+ 8014 7350
= 45839 45840
spec 7404 7578 7405
spec 45841 45791 45842
subst 45799 45801 45758 45838 45843
+ 44780 44779
+ 7254 45845
+ 44790 44789
+ 1310 45847
= 45848 7350
= 45847 1
+ 7253 44758
+ 7252 45851
+ 8014 45852
+ 7578 45853
+ 8051 45854
+ 7283 44807
+ 825 45856
+ 816 45857
+ 8014 45858
+ 8312 45859
= 45860 1
+ 8051 45853
+ 7578 45862
+ 8312 45858
+ 8014 45864
= 45865 8077
= 45864 1
+ 8051 45852
+ 8014 45868
+ 8312 45857
+ 816 45870
= 45871 8081
= 45870 1
+ 8051 45851
+ 7252 45874
+ 8312 45856
+ 825 45876
= 45877 7388
+ 8312 7523
+ 7283 8314
= 45879 45880
spec 45232 7253 45233
spec 45881 44758 45882
refl 45875
law 45884
subst 45878 45874 45789 45883 45885
+ 8312 7388
+ 825 8314
= 45887 45888
spec 45232 7252 45233
spec 45889 45851 45890
subst 45873 45875 45790 45886 45891
refl 45869
law 45893
subst 45872 45868 45790 45892 45894
+ 8312 8081
+ 816 8314
= 45896 45897
spec 45232 8014 45233
spec 45898 45852 45899
subst 45867 45869 45791 45895 45900
refl 45863
law 45902
subst 45866 45862 45791 45901 45903
+ 8312 8077
+ 8014 8314
= 45905 45906
spec 45232 7578 45233
spec 45907 45853 45908
subst 45861 45863 45792 45904 45909
+ 8312 44779
+ 8051 45911
+ 1317 44789
+ 8312 45913
= 45914 8314
= 45913 1
+ 8312 44778
+ 7578 45917
+ 1317 44788
+ 8014 45919
= 45920 8077
= 45919 1
+ 8312 44777
+ 8014 45923
+ 1317 44787
+ 816 45925
= 45926 8081
= 45925 1
+ 8312 44776
+ 7252 45929
+ 1317 44786
+ 825 45931
= 45932 7388
= 45931 1
+ 8312 13820
+ 7253 45935
+ 1317 13915
+ 7283 45937
= 45938 7523
= 45937 1
+ 8312 8540
+ 7283 45941
+ 1317 13914
+ 1301 45943
= 45944 7535
spec 45257 8540 45258
refl 45942
law 45947
subst 45945 45941 44757 45946 45948
+ 1317 7535
+ 1301 45229
= 45950 45951
spec 45269 7283 45270
spec 45952 8540 45953
subst 45940 45942 44758 45949 45954
refl 45936
law 45956
subst 45939 45935 44758 45955 45957
+ 1317 7523
+ 7283 45229
= 45959 45960
spec 45269 7253 45270
spec 45961 13820 45962
subst 45934 45936 45851 45958 45963
refl 45930
law 45965
subst 45933 45929 45851 45964 45966
+ 1317 7388
+ 825 45229
= 45968 45969
spec 45269 7252 45270
spec 45970 44776 45971
subst 45928 45930 45852 45967 45972
refl 45924
law 45974
subst 45927 45923 45852 45973 45975
+ 1317 8081
+ 816 45229
= 45977 45978
spec 45269 8014 45270
spec 45979 44777 45980
subst 45922 45924 45853 45976 45981
refl 45918
law 45983
subst 45921 45917 45853 45982 45984
+ 1317 8077
+ 8014 45229
= 45986 45987
spec 45269 7578 45270
spec 45988 44778 45989
subst 45916 45918 45854 45985 45990
refl 45912
law 45992
subst 45915 45911 45854 45991 45993
spec 45279 44779 45285
subst 45850 45912 45855 45994 45995
subst 45850 45855 45792 45910 45996
refl 45846
law 45998
subst 45849 45845 45792 45997 45999
spec 45294 44779 45300
subst 45788 45846 45793 46000 46001
subst 45788 45793 45758 45844 46002
refl 45784
law 46004
subst 45787 45783 45758 46003 46005
spec 45309 44779 45310
subst 45756 45784 45759 46006 46007
subst 45756 45759 45748 45782 46008
refl 45752
law 46010
subst 45755 45751 45748 46009 46011
+ 44793 1
+ 7252 45307
= 46013 46014
spec 8574 44782 8575
spec 46015 44779 46016
subst 45747 45752 45749 46012 46017
subst 45747 45749 45739 45750 46018
refl 45743
law 46020
subst 45746 45742 45739 46019 46021
+ 44794 1
+ 802 46013
= 46023 46024
spec 8589 44783 8590
spec 46025 44779 46026
subst 45738 45743 45740 46022 46027
subst 45738 45740 44767 45741 46028
+ 44784 426
+ 44794 44754
= 46031 46023
= 44754 1
+ 44777 8801
+ 44787 8803
= 46035 1
+ 8014 44776
+ 7578 46037
+ 7252 46038
+ 816 44786
+ 8014 46040
+ 825 46041
= 46042 1
+ 7252 46037
+ 7578 46044
+ 825 46040
+ 8014 46046
= 46047 8077
+ 825 8081
+ 816 7388
= 46049 46050
spec 7499 8014 7500
spec 46051 44776 46052
refl 46045
law 46054
subst 46048 46044 44778 46053 46055
+ 825 8077
+ 8014 7388
= 46057 46058
spec 7499 7578 7500
spec 46059 46037 46060
subst 46043 46045 44779 46056 46061
+ 44776 8801
+ 7252 46063
+ 44786 8803
+ 825 46065
= 46066 7388
= 46065 1
+ 8014 13820
+ 7578 46069
+ 7253 46070
+ 816 13915
+ 8014 46072
+ 7283 46073
= 46074 1
+ 7253 46069
+ 7578 46076
+ 7283 46072
+ 8014 46078
= 46079 8077
spec 45458 13820 45459
refl 46077
law 46082
subst 46080 46076 46037 46081 46083
+ 7283 8077
+ 8014 7523
= 46085 46086
spec 7538 7578 7539
spec 46087 46069 46088
subst 46075 46077 46038 46084 46089
+ 13820 8801
+ 7253 46091
+ 13915 8803
+ 7283 46093
= 46094 7523
= 46093 1
+ 8014 8540
+ 7578 46097
+ 7283 46098
+ 816 13914
+ 8014 46100
+ 1301 46101
= 46102 1
+ 7283 46097
+ 7578 46104
+ 1301 46100
+ 8014 46106
= 46107 8077
+ 1301 8081
+ 816 7535
= 46109 46110
spec 44966 8014 44967
spec 46111 8540 46112
refl 46105
law 46114
subst 46108 46104 46069 46113 46115
+ 1301 8077
+ 8014 7535
= 46117 46118
spec 44966 7578 44967
spec 46119 46097 46120
subst 46103 46105 46070 46116 46121
+ 8540 8801
+ 7283 46123
+ 13914 8803
+ 1301 46125
= 46126 7535
= 46125 1
+ 8540 8014
+ 7578 46129
+ 13914 816
+ 8014 46131
= 46132 8077
spec 45480 8014 45481
refl 46130
law 46135
subst 46133 46129 46097 46134 46136
+ 13914 8077
+ 8014 45036
= 46138 46139
spec 45043 7578 45044
spec 46140 8014 46141
subst 46128 46130 46098 46137 46142
refl 46124
law 46144
subst 46127 46123 46098 46143 46145
spec 45088 8801 45094
subst 46096 46124 46099 46146 46147
subst 46096 46099 46070 46122 46148
refl 46092
law 46150
subst 46095 46091 46070 46149 46151
spec 45103 8801 45109
subst 46068 46092 46071 46152 46153
subst 46068 46071 46038 46090 46154
refl 46064
law 46156
subst 46067 46063 46038 46155 46157
spec 45118 8801 45119
subst 46036 46064 46039 46158 46159
subst 46036 46039 44779 46062 46160
+ 44777 320
+ 44787 8008
= 46163 45116
refl 46162
law 46165
subst 46164 320 8801 9237 46166
+ 1 8008
= 44754 46168
= 44753 1
+ 13820 7274
+ 13915 7284
= 46172 1
+ 7252 45420
+ 7283 46174
+ 825 45425
+ 1301 46176
= 46177 1
+ 7283 45420
+ 7252 46179
+ 1301 45425
+ 825 46181
= 46182 7388
+ 1301 7523
+ 7283 7535
= 46184 46185
spec 44966 7253 44967
spec 46186 8540 46187
refl 46180
law 46189
subst 46183 46179 44776 46188 46190
+ 1301 7388
+ 825 7535
= 46192 46193
spec 44966 7252 44967
spec 46194 45420 46195
subst 46178 46180 44777 46191 46196
+ 8540 7274
+ 7283 46198
+ 13914 7284
+ 1301 46200
= 46201 7535
= 46200 1
+ 8540 7253
+ 7252 46204
+ 13914 7283
+ 825 46206
= 46207 7388
spec 45480 7253 45481
refl 46205
law 46210
subst 46208 46204 45420 46209 46211
spec 45488 7253 45489
subst 46203 46205 46174 46212 46213
refl 46199
law 46215
subst 46202 46198 46174 46214 46216
spec 45088 7274 45094
subst 46173 46199 46175 46217 46218
subst 46173 46175 44777 46197 46219
+ 13820 424
+ 13915 7265
= 46222 45086
refl 46221
law 46224
subst 46223 424 7274 7614 46225
+ 1 7265
= 44753 46227
= 17345 1
+ 8540 420
+ 13914 496
= 46231 45036
refl 46230
law 46233
subst 46232 420 7283 45546 46234
= 17345 45550
refl 421
law 46237
subst 46236 419 8540 45653 46238
subst 46229 46230 45474 46235 46239
subst 46229 45474 13820 45482 46240
refl 425
law 46242
subst 46228 421 13820 46241 46243
subst 46170 46221 46171 46226 46244
subst 46170 46171 44777 46220 46245
refl 426
law 46247
subst 46169 425 44777 46246 46248
subst 46033 46162 46034 46167 46249
subst 46033 46034 44779 46161 46250
refl 46030
law 46252
subst 46032 426 44779 46251 46253
+ 1 44754
= 44755 46255
= 44752 1
+ 7606 45326
+ 7251 8051
+ 7278 46259
+ 46258 46260
+ 802 45329
+ 7252 45326
+ 46262 46263
= 46264 1
+ 45326 46260
+ 7606 46266
+ 45329 46263
+ 802 46268
= 46269 8112
= 46268 1
+ 7251 44780
+ 7278 46272
+ 7254 46273
+ 7254 44790
+ 7252 46275
+ 1310 46276
= 46277 1
+ 7254 46272
+ 7278 46279
+ 1310 46275
+ 7252 46281
= 46282 7297
+ 1310 7346
= 46284 7431
spec 7404 7251 7405
spec 46285 44780 46286
refl 46280
law 46288
subst 46283 46279 44782 46287 46289
spec 45195 46272 45196
subst 46278 46280 44783 46290 46291
+ 8312 46260
+ 7254 46293
+ 1317 46263
+ 1310 46295
= 46296 7350
= 46295 1
+ 8312 46259
+ 7278 46299
+ 1317 45326
+ 7252 46301
= 46302 7297
= 46301 1
+ 7251 13816
+ 7254 13910
= 46306 7346
refl 46305
law 46308
subst 46307 13816 44780 45388 46309
spec 45369 8051 45370
subst 46304 46305 46272 46310 46311
refl 46300
law 46313
subst 46303 46299 46272 46312 46314
+ 1317 7297
+ 7252 45229
= 46316 46317
spec 45269 7278 45270
spec 46318 46259 46319
subst 46298 46300 46273 46315 46320
refl 46294
law 46322
subst 46297 46293 46273 46321 46323
+ 45329 1
+ 1310 45229
= 46325 46326
spec 45298 8312 45299
spec 46327 46260 46328
subst 46271 46294 46274 46324 46329
subst 46271 46274 44783 46292 46330
refl 46267
law 46332
subst 46270 46266 44783 46331 46333
+ 46262 1
+ 802 46325
= 46335 46336
spec 8589 45326 8590
spec 46337 46260 46338
subst 46265 46267 44784 46334 46339
+ 46258 417
+ 46262 44751
= 46342 46335
= 44751 1
* 95 45525
* 98 45528
= 46346 1
* 95 45524
+ 309 46348
* 98 45527
+ 423 46350
= 46351 1
+ 7278 46348
+ 7252 46350
= 46354 7297
= 46350 1
+ 435 432
+ 434 431
= 46358 1
+ 7251 432
+ 7254 431
= 46361 7346
refl 46360
law 46363
subst 46362 432 8051 45392 46364
= 46358 45396
refl 46357
law 46367
subst 46366 435 7251 7717 46368
subst 46359 46360 46259 46365 46369
* 98 81
+ 434 310
= 46371 46372
spec 45669 17 45670
spec 46373 77 46374
subst 46356 46357 46259 46370 46375
refl 46353
law 46377
subst 46355 46348 46259 46376 46378
+ 1 46350
= 46351 46380
refl 46349
law 46382
subst 46381 309 7278 8652 46383
subst 46352 46353 46260 46379 46384
* 98 25
+ 423 310
= 46386 46387
spec 45669 5 45670
spec 46388 45524 46389
subst 46347 46349 46260 46385 46390
= 44751 310
refl 417
law 46393
subst 46392 416 45525 45621 46394
subst 46344 46345 46260 46391 46395
refl 46341
law 46397
subst 46343 417 46260 46396 46398
+ 1 44751
= 44752 46400
= 44749 1
* 98 45632
* 103 45635
= 46404 1
+ 310 46350
* 103 45634
+ 663 46407
= 46408 1
+ 7606 46350
+ 802 46407
= 46411 8112
= 46407 1
+ 505 523
= 46414 1
+ 1310 523
= 46416 7350
refl 46361
law 46418
subst 46417 431 8312 45398 46419
+ 1 523
= 46414 46421
refl 46358
law 46423
subst 46422 434 7254 7711 46424
subst 46415 46361 45326 46420 46425
* 103 259
+ 505 649
= 46427 46428
spec 45562 78 45563
spec 46429 75 46430
subst 46413 46358 45326 46426 46431
refl 46410
law 46433
subst 46412 46350 45326 46432 46434
+ 1 46407
= 46408 46436
refl 46406
law 46438
subst 46437 310 7606 8646 46439
subst 46409 46410 46258 46435 46440
spec 45562 1 45563
spec 45668 45527 46442
subst 46405 46406 46258 46441 46443
= 44749 649
refl 415
law 46446
subst 46445 414 45632 45720 46447
subst 46402 46403 46258 46444 46448
refl 418
law 46450
subst 46401 415 46258 46449 46451
subst 46257 46341 46261 46399 46452
subst 46257 46261 44784 46340 46453
refl 427
law 46455
subst 46256 418 44784 46454 46456
subst 44756 46030 45736 46254 46457
subst 44756 45736 44767 46029 46458
subst 44756 44767 439 45735 46459
gen 46460
gen 46461
gen 46462
gen 46463
gen 46464
gen 46465
gen 46466
gen 46467
mp 448 44747 46468
intro 46469
+ 141 144
+ 46471 78
+ 46472 99
+ 393 103
+ 46473 46474
+ 305 17
+ 396 46476
+ 46475 46477
= 46478 1
+ 144 146
+ 94 46480
+ 97 46481
+ 101 46482
+ 103 46483
+ 98 46484
+ 95 46485
+ 75 46486
+ 77 46487
+ 78 46488
+ 17 46489
+ 5 46490
+ 1 46491
+ 379 77
+ 46493 6761
+ 17 95
+ 46495 98
+ 46494 46496
+ 46471 97
+ 46498 348
+ 46497 46499
= 1 46500
= 46500 1
+ 97 144
+ 103 46503
+ 98 46504
+ 95 46505
+ 75 46506
+ 78 46507
+ 5 46508
+ 94 146
+ 101 46510
+ 77 46511
+ 17 46512
+ 1 46513
+ 46509 46514
+ 103 46511
+ 98 46516
+ 95 46517
+ 77 46518
+ 17 46519
+ 144 141
+ 97 46521
+ 75 46522
+ 78 46523
+ 5 46524
+ 46520 46525
= 46526 1
+ 1 46490
+ 5 46528
+ 78 8
+ 5 81
= 46530 46531
all 46532
spec 34 5 1796
spec 46533 1 46534
spec 32 46490 46535
+ 46508 46514
+ 5 46537
+ 46519 46525
+ 17 46539
= 46540 25
= 46539 1
+ 17 46488
+ 1 46543
+ 78 46544
+ 146 141
+ 144 46546
+ 94 46547
+ 97 46548
+ 101 46549
+ 103 46550
+ 98 46551
+ 95 46552
+ 75 46553
+ 78 46554
+ 5 46555
+ 77 46556
= 46557 1
+ 78 46543
+ 1 46559
+ 77 46555
+ 5 46561
= 46562 8
+ 77 81
+ 78 259
= 46564 46565
spec 45694 17 45695
spec 46566 46488 46567
refl 46560
law 46569
subst 46563 46559 46490 46568 46570
spec 45593 46543 45696
subst 46558 46560 46528 46571 46572
+ 46507 46514
+ 78 46574
+ 46518 46525
+ 77 46576
= 46577 259
= 46576 1
+ 77 46486
+ 17 46580
+ 1 46581
+ 75 46582
+ 75 46552
+ 78 46584
+ 5 46585
+ 95 46586
= 46587 1
+ 75 46581
+ 1 46589
+ 95 46585
+ 5 46591
= 46592 8
= 46591 1
+ 75 46580
+ 17 46595
+ 95 46584
+ 78 46597
= 46598 81
+ 95 83
+ 75 5847
= 46600 46601
+ 98 8
+ 5 5854
= 46603 46604
all 46605
spec 34 75 1796
spec 46606 77 46607
spec 46602 46486 46608
refl 46596
law 46610
subst 46599 46595 46488 46609 46611
+ 95 81
+ 78 5847
= 46613 46614
spec 46606 17 46607
spec 46615 46580 46616
subst 46594 46596 46543 46612 46617
refl 46590
law 46619
subst 46593 46589 46543 46618 46620
+ 95 8
+ 5 5847
= 46622 46623
spec 46606 1 46607
spec 46624 46581 46625
subst 46588 46590 46544 46621 46626
+ 46506 46514
+ 75 46628
+ 46517 46525
+ 95 46630
= 46631 5847
= 46630 1
+ 77 46485
+ 17 46634
+ 1 46635
+ 95 46636
+ 75 46551
+ 78 46638
+ 5 46639
+ 98 46640
= 46641 1
+ 95 46635
+ 1 46643
+ 98 46639
+ 5 46645
= 46646 8
= 46645 1
+ 95 46634
+ 17 46649
+ 98 46638
+ 78 46651
= 46652 81
+ 98 83
+ 75 5854
= 46654 46655
+ 103 8
+ 5 1690
= 46657 46658
all 46659
spec 34 95 1796
spec 46660 77 46661
spec 46656 46485 46662
refl 46650
law 46664
subst 46653 46649 46580 46663 46665
+ 98 81
+ 78 5854
= 46667 46668
spec 46660 17 46661
spec 46669 46634 46670
subst 46648 46650 46581 46666 46671
refl 46644
law 46673
subst 46647 46643 46581 46672 46674
spec 46660 1 46661
spec 46605 46635 46676
subst 46642 46644 46582 46675 46677
+ 46505 46514
+ 95 46679
+ 46516 46525
+ 98 46681
= 46682 5854
= 46681 1
+ 77 46484
+ 17 46685
+ 1 46686
+ 98 46687
+ 75 46550
+ 78 46689
+ 5 46690
+ 103 46691
= 46692 1
+ 98 46686
+ 1 46694
+ 103 46690
+ 5 46696
= 46697 8
= 46696 1
+ 98 46685
+ 17 46700
+ 103 46689
+ 78 46702
= 46703 81
+ 103 83
+ 75 1690
= 46705 46706
+ 101 8
+ 5 119
= 46708 46709
all 46710
spec 34 98 1796
spec 46711 77 46712
spec 46707 46484 46713
refl 46701
law 46715
subst 46704 46700 46634 46714 46716
+ 103 81
+ 78 1690
= 46718 46719
spec 46711 17 46712
spec 46720 46685 46721
subst 46699 46701 46635 46717 46722
refl 46695
law 46724
subst 46698 46694 46635 46723 46725
spec 46711 1 46712
spec 46659 46686 46727
subst 46693 46695 46636 46726 46728
+ 46504 46514
+ 98 46730
+ 46511 46525
+ 103 46732
= 46733 1690
= 46732 1
+ 77 46483
+ 17 46736
+ 1 46737
+ 103 46738
+ 75 46549
+ 78 46740
+ 5 46741
+ 101 46742
= 46743 1
+ 103 46737
+ 1 46745
+ 101 46741
+ 5 46747
= 46748 8
= 46747 1
+ 103 46736
+ 17 46751
+ 101 46740
+ 78 46753
= 46754 81
+ 101 83
+ 75 119
= 46756 46757
+ 97 8
+ 5 5763
= 46759 46760
all 46761
spec 34 103 1796
spec 46762 77 46763
spec 46758 46483 46764
refl 46752
law 46766
subst 46755 46751 46685 46765 46767
+ 101 81
+ 78 119
= 46769 46770
spec 46762 17 46763
spec 46771 46736 46772
subst 46750 46752 46686 46768 46773
refl 46746
law 46775
subst 46749 46745 46686 46774 46776
spec 46762 1 46763
spec 46710 46737 46778
subst 46744 46746 46687 46777 46779
+ 46503 46514
+ 103 46781
+ 46510 46525
+ 101 46783
= 46784 119
= 46783 1
+ 101 46481
+ 77 46787
+ 17 46788
+ 1 46789
+ 97 46790
+ 97 46547
+ 75 46792
+ 78 46793
+ 5 46794
+ 94 46795
= 46796 1
+ 97 46789
+ 1 46798
+ 94 46794
+ 5 46800
= 46801 8
= 46800 1
+ 97 46788
+ 17 46804
+ 94 46793
+ 78 46806
= 46807 81
= 46806 1
+ 97 46787
+ 77 46810
+ 94 46792
+ 75 46812
= 46813 83
+ 94 5763
+ 97 5742
= 46815 46816
+ 144 8
+ 5 5752
= 46818 46819
all 46820
spec 34 97 1796
spec 46821 101 46822
spec 46817 46481 46823
refl 46811
law 46825
subst 46814 46810 46483 46824 46826
+ 94 83
+ 75 5742
= 46828 46829
spec 46821 77 46822
spec 46830 46787 46831
subst 46809 46811 46736 46827 46832
refl 46805
law 46834
subst 46808 46804 46736 46833 46835
+ 94 81
+ 78 5742
= 46837 46838
spec 46821 17 46822
spec 46839 46788 46840
subst 46803 46805 46737 46836 46841
refl 46799
law 46843
subst 46802 46798 46737 46842 46844
+ 94 8
+ 5 5742
= 46846 46847
spec 46821 1 46822
spec 46848 46789 46849
subst 46797 46799 46738 46845 46850
+ 144 46514
+ 97 46852
+ 146 46525
+ 94 46854
= 46855 5742
= 46854 1
+ 144 46513
+ 1 46858
+ 146 46524
+ 5 46860
= 46861 8
= 46860 1
+ 144 46512
+ 17 46864
+ 146 46523
+ 78 46866
= 46867 81
= 46866 1
+ 144 46511
+ 77 46870
+ 146 46522
+ 75 46872
= 46873 83
= 46872 1
+ 144 46510
+ 101 46876
+ 146 46521
+ 97 46878
= 46879 5763
+ 146 5752
+ 144 5766
= 46881 46882
+ 141 8
+ 5 5780
= 46884 46885
all 46886
spec 34 144 1796
spec 46887 94 46888
spec 46883 146 46889
refl 46877
law 46891
subst 46880 46876 46481 46890 46892
+ 146 5763
+ 97 5766
= 46894 46895
spec 46887 101 46888
spec 46896 46510 46897
subst 46875 46877 46787 46893 46898
refl 46871
law 46900
subst 46874 46870 46787 46899 46901
+ 146 83
+ 75 5766
= 46903 46904
spec 46887 77 46888
spec 46905 46511 46906
subst 46869 46871 46788 46902 46907
refl 46865
law 46909
subst 46868 46864 46788 46908 46910
+ 146 81
+ 78 5766
= 46912 46913
spec 46887 17 46888
spec 46914 46512 46915
subst 46863 46865 46789 46911 46916
refl 46859
law 46918
subst 46862 46858 46789 46917 46919
+ 146 8
+ 5 5766
= 46921 46922
spec 46887 1 46888
spec 46923 46513 46924
subst 46857 46859 46790 46920 46925
refl 46853
law 46927
subst 46856 46852 46790 46926 46928
+ 46510 1
+ 94 5766
= 46930 46931
+ 5866 1
= 46933 46818
all 46934
spec 23 97 1796
spec 46935 144 46936
spec 46932 46514 46937
subst 46786 46853 46791 46929 46938
subst 46786 46791 46738 46851 46939
refl 46782
law 46941
subst 46785 46781 46738 46940 46942
+ 46511 1
+ 101 46930
= 46944 46945
+ 97 5
+ 46947 1
= 46948 46759
all 46949
spec 23 103 1796
spec 46950 46503 46951
spec 46946 46514 46952
subst 46735 46782 46739 46943 46953
subst 46735 46739 46687 46780 46954
refl 46731
law 46956
subst 46734 46730 46687 46955 46957
+ 46516 1
+ 103 46944
= 46959 46960
+ 1693 1
= 46962 46708
all 46963
spec 23 98 1796
spec 46964 46504 46965
spec 46961 46514 46966
subst 46684 46731 46688 46958 46967
subst 46684 46688 46636 46729 46968
refl 46680
law 46970
subst 46683 46679 46636 46969 46971
+ 46517 1
+ 98 46959
= 46973 46974
+ 120 1
= 46976 46657
all 46977
spec 23 95 1796
spec 46978 46505 46979
spec 46975 46514 46980
subst 46633 46680 46637 46972 46981
subst 46633 46637 46582 46678 46982
refl 46629
law 46984
subst 46632 46628 46582 46983 46985
+ 46518 1
+ 95 46973
= 46987 46988
+ 6780 1
= 46990 46603
all 46991
spec 23 75 1796
spec 46992 46506 46993
spec 46989 46514 46994
subst 46579 46629 46583 46986 46995
subst 46579 46583 46544 46627 46996
refl 46575
law 46998
subst 46578 46574 46544 46997 46999
+ 46519 1
+ 77 46987
= 47001 47002
spec 45709 46507 45710
spec 47003 46514 47004
subst 46542 46575 46545 47000 47005
subst 46542 46545 46528 46573 47006
refl 46538
law 47008
subst 46541 46537 46528 47007 47009
+ 46520 1
+ 17 47001
= 47011 47012
+ 355 1
= 47014 46530
all 47015
spec 23 5 1796
spec 47016 46508 47017
spec 47013 46514 47018
subst 46527 46538 46529 47010 47019
subst 46527 46529 46492 46536 47020
+ 46509 397
+ 46520 46499
= 47023 47011
= 46499 1
+ 1 45524
+ 46511 47026
+ 5 45527
+ 46522 47028
= 47029 1
+ 77 46510
+ 17 47031
+ 1 47032
+ 101 47033
+ 75 46521
+ 78 47035
+ 5 47036
+ 97 47037
= 47038 1
+ 101 47032
+ 1 47040
+ 97 47036
+ 5 47042
= 47043 8
= 47042 1
+ 101 47031
+ 17 47046
+ 97 47035
+ 78 47048
= 47049 81
+ 97 83
+ 75 5763
= 47051 47052
all 46848
spec 34 101 1796
spec 47054 77 47055
spec 47053 46510 47056
refl 47047
law 47058
subst 47050 47046 46512 47057 47059
+ 97 81
+ 78 5763
= 47061 47062
spec 47054 17 47055
spec 47063 47031 47064
subst 47045 47047 46513 47060 47065
refl 47041
law 47067
subst 47044 47040 46513 47066 47068
spec 47054 1 47055
spec 46761 47032 47070
subst 47039 47041 46514 47069 47071
+ 46510 47026
+ 101 47073
+ 46521 47028
+ 97 47075
= 47076 5763
= 47075 1
+ 77 146
+ 17 47079
+ 1 47080
+ 94 47081
+ 75 141
+ 78 47083
+ 5 47084
+ 144 47085
= 47086 1
+ 94 47080
+ 1 47088
+ 144 47084
+ 5 47090
= 47091 8
= 47090 1
+ 94 47079
+ 17 47094
+ 144 47083
+ 78 47096
= 47097 81
+ 144 83
+ 75 5752
= 47099 47100
all 46923
spec 34 94 1796
spec 47102 77 47103
spec 47101 146 47104
refl 47095
law 47106
subst 47098 47094 47031 47105 47107
+ 144 81
+ 78 5752
= 47109 47110
spec 47102 17 47103
spec 47111 47079 47112
subst 47093 47095 47032 47108 47113
refl 47089
law 47115
subst 47092 47088 47032 47114 47116
spec 47102 1 47103
spec 46820 47080 47118
subst 47087 47089 47033 47117 47119
+ 146 47026
+ 94 47121
+ 141 47028
+ 144 47123
= 47124 5752
= 47123 1
+ 146 45524
+ 1 47127
+ 141 45527
+ 5 47129
= 47130 8
= 47129 1
+ 146 77
+ 17 47133
+ 141 75
+ 78 47135
= 47136 81
+ 1 141
= 5780 47138
spec 15 146 1796
spec 47139 77 47140
refl 47134
law 47142
subst 47137 47133 47079 47141 47143
+ 141 81
+ 78 5780
= 47145 47146
+ 139 8
+ 139 1
+ 5 47149
= 47148 47150
all 47151
spec 34 146 1796
spec 47152 17 47153
spec 47147 77 47154
subst 47132 47134 47080 47144 47155
refl 47128
law 47157
subst 47131 47127 47080 47156 47158
spec 47152 1 47153
spec 46886 45524 47160
subst 47126 47128 47081 47159 47161
refl 47122
law 47163
subst 47125 47121 47081 47162 47164
+ 46521 1
+ 144 5780
= 47166 47167
+ 5754 1
= 47169 46921
all 47170
spec 23 94 1796
spec 47171 146 47172
spec 47168 47026 47173
subst 47078 47122 47082 47165 47174
subst 47078 47082 47033 47120 47175
refl 47074
law 47177
subst 47077 47073 47033 47176 47178
+ 46522 1
+ 97 47166
= 47180 47181
+ 5858 1
= 47183 46846
all 47184
spec 23 101 1796
spec 47185 46510 47186
spec 47182 47026 47187
subst 47030 47074 47034 47179 47188
subst 47030 47034 46514 47072 47189
+ 46511 361
+ 46522 348
= 47192 47180
= 348 1
+ 45524 1
+ 45527 5
= 47196 1
+ 17 383
spec 45594 1 45595
spec 46532 77 47199
+ 17 259
+ 78 262
= 47202 81
spec 17869 1 17870
refl 47201
law 47205
subst 47203 259 383 47204 47206
spec 45607 1 45612
subst 47197 47201 47198 47207 47208
subst 47197 47198 47026 47200 47209
= 348 13
refl 361
law 47212
subst 47211 360 45524 45617 47213
subst 47194 47195 47026 47210 47214
refl 47191
law 47216
subst 47193 361 47026 47215 47217
+ 1 348
= 46499 47219
= 46498 1
+ 46510 101
+ 46521 97
= 47223 1
+ 101 146
+ 94 47225
+ 144 5763
+ 97 5752
= 47227 47228
spec 47102 101 47103
spec 47229 146 47230
+ 94 358
+ 141 97
+ 144 47233
= 47234 5752
spec 47139 101 47140
refl 47232
law 47237
subst 47235 358 47225 47236 47238
spec 47168 101 47173
subst 47224 47232 47226 47239 47240
subst 47224 47226 46511 47231 47241
+ 1 97
= 46498 47243
spec 47139 94 47140
refl 396
law 47246
subst 47244 379 46510 47245 47247
subst 47221 47222 46511 47242 47248
refl 397
law 47250
subst 47220 396 46511 47249 47251
subst 47025 47191 47027 47218 47252
subst 47025 47027 46514 47190 47253
refl 47022
law 47255
subst 47024 397 46514 47254 47256
+ 1 46499
= 46500 47258
= 46497 1
+ 78 46505
+ 5 6748
+ 47261 47262
+ 77 46516
+ 17 6733
+ 47264 47265
= 47266 1
+ 5 46507
+ 78 47268
+ 77 25
= 47270 47201
spec 45694 5 45695
spec 47271 46507 47272
+ 46505 47262
+ 78 47274
+ 46516 47265
+ 77 47276
= 47277 259
= 47276 1
+ 95 46504
+ 75 47280
+ 5 47281
+ 98 47282
+ 98 46511
+ 95 47284
+ 17 47285
+ 103 47286
= 47287 1
+ 98 47281
+ 5 47289
+ 103 47285
+ 17 47291
= 47292 25
= 47291 1
+ 98 47280
+ 75 47295
+ 103 47284
+ 95 47297
= 47298 5847
+ 103 5854
+ 98 1690
= 47300 47301
spec 46711 95 46712
spec 47302 46504 47303
refl 47296
law 47305
subst 47299 47295 46506 47304 47306
+ 103 5847
+ 95 1690
= 47308 47309
spec 46711 75 46712
spec 47310 47280 47311
subst 47294 47296 46507 47307 47312
refl 47290
law 47314
subst 47293 47289 46507 47313 47315
+ 103 25
+ 17 1690
= 47317 47318
spec 46711 5 46712
spec 47319 47281 47320
subst 47288 47290 47268 47316 47321
+ 46504 47262
+ 98 47323
+ 46511 47265
+ 103 47325
= 47326 1690
= 47325 1
+ 95 46503
+ 75 47329
+ 5 47330
+ 103 47331
+ 98 46510
+ 95 47333
+ 17 47334
+ 101 47335
= 47336 1
+ 103 47330
+ 5 47338
+ 101 47334
+ 17 47340
= 47341 25
= 47340 1
+ 103 47329
+ 75 47344
+ 101 47333
+ 95 47346
= 47347 5847
+ 101 5854
+ 98 119
= 47349 47350
spec 46762 95 46763
spec 47351 46503 47352
refl 47345
law 47354
subst 47348 47344 47280 47353 47355
+ 101 5847
+ 95 119
= 47357 47358
spec 46762 75 46763
spec 47359 47329 47360
subst 47343 47345 47281 47356 47361
refl 47339
law 47363
subst 47342 47338 47281 47362 47364
+ 101 25
+ 17 119
= 47366 47367
spec 46762 5 46763
spec 47368 47330 47369
subst 47337 47339 47282 47365 47370
+ 46503 47262
+ 103 47372
+ 46510 47265
+ 101 47374
= 47375 119
= 47374 1
+ 95 144
+ 75 47378
+ 5 47379
+ 97 47380
+ 98 146
+ 95 47382
+ 17 47383
+ 94 47384
= 47385 1
+ 97 47379
+ 5 47387
+ 94 47383
+ 17 47389
= 47390 25
= 47389 1
+ 97 47378
+ 75 47393
+ 94 47382
+ 95 47395
= 47396 5847
+ 94 5854
+ 98 5742
= 47398 47399
spec 46821 95 46822
spec 47400 144 47401
refl 47394
law 47403
subst 47397 47393 47329 47402 47404
+ 94 5847
+ 95 5742
= 47406 47407
spec 46821 75 46822
spec 47408 47378 47409
subst 47392 47394 47330 47405 47410
refl 47388
law 47412
subst 47391 47387 47330 47411 47413
+ 94 25
+ 17 5742
= 47415 47416
spec 46821 5 46822
spec 47417 47379 47418
subst 47386 47388 47331 47414 47419
+ 144 47262
+ 97 47421
+ 146 47265
+ 94 47423
= 47424 5742
= 47423 1
+ 144 6748
+ 5 47427
+ 146 6733
+ 17 47429
= 47430 25
= 47429 1
+ 144 95
+ 75 47433
+ 146 98
+ 95 47435
= 47436 5847
+ 1 146
= 5766 47438
spec 15 144 1796
spec 47439 95 47440
refl 47434
law 47442
subst 47437 47433 47378 47441 47443
+ 146 5847
+ 95 5766
= 47445 47446
spec 46887 75 46888
spec 47447 95 47448
subst 47432 47434 47379 47444 47449
refl 47428
law 47451
subst 47431 47427 47379 47450 47452
+ 146 25
+ 17 5766
= 47454 47455
spec 46887 5 46888
spec 47456 6748 47457
subst 47426 47428 47380 47453 47458
refl 47422
law 47460
subst 47425 47421 47380 47459 47461
spec 46932 47262 46937
subst 47377 47422 47381 47462 47463
subst 47377 47381 47331 47420 47464
refl 47373
law 47466
subst 47376 47372 47331 47465 47467
spec 46946 47262 46952
subst 47328 47373 47332 47468 47469
subst 47328 47332 47282 47371 47470
refl 47324
law 47472
subst 47327 47323 47282 47471 47473
spec 46961 47262 46966
subst 47279 47324 47283 47474 47475
subst 47279 47283 47268 47322 47476
refl 47275
law 47478
subst 47278 47274 47268 47477 47479
+ 47264 1
+ 77 46959
= 47481 47482
spec 45709 46505 45710
spec 47483 47262 47484
subst 47267 47275 47269 47480 47485
subst 47267 47269 46509 47273 47486
+ 47261 394
+ 47264 46496
= 47489 47481
+ 46495 1
+ 17 5847
= 47491 47492
spec 47016 75 47017
spec 47493 95 47494
refl 47488
law 47496
subst 47490 394 47262 47495 47497
+ 1 46496
= 46497 47499
= 46494 1
+ 78 46503
+ 47502 6746
+ 47031 6762
= 47504 1
+ 46503 6746
+ 78 47506
+ 46510 6762
+ 77 47508
= 47509 259
= 47508 1
+ 103 144
+ 98 47512
+ 97 47513
+ 103 47225
+ 94 47515
= 47516 1
+ 97 47512
+ 98 47518
+ 103 47226
= 47520 1690
+ 94 119
+ 101 5742
= 47522 47523
spec 46821 103 46822
spec 47524 144 47525
refl 47519
law 47527
subst 47521 47518 46504 47526 47528
+ 94 1690
+ 103 5742
= 47530 47531
spec 46821 98 46822
spec 47532 47512 47533
subst 47517 47519 46505 47529 47534
+ 144 6746
+ 97 47536
+ 146 6762
+ 94 47538
= 47539 5742
= 47538 1
+ 98 345
+ 103 358
= 47543 1690
spec 47439 103 47440
refl 47542
law 47546
subst 47544 345 47512 47545 47547
+ 146 1690
+ 103 5766
= 47549 47550
spec 46887 98 46888
spec 47551 103 47552
subst 47541 47542 47513 47548 47553
refl 47537
law 47555
subst 47540 47536 47513 47554 47556
spec 46932 6746 46937
subst 47511 47537 47514 47557 47558
subst 47511 47514 46505 47535 47559
refl 47507
law 47561
subst 47510 47506 46505 47560 47562
+ 47031 1
+ 77 46930
= 47564 47565
spec 45709 46503 45710
spec 47566 6746 47567
subst 47505 47507 47261 47563 47568
+ 47502 391
+ 47031 6761
= 47571 47564
+ 1 101
= 119 47573
spec 15 103 1796
spec 47574 98 47575
refl 47570
law 47577
subst 47572 391 6746 47576 47578
+ 1 6761
= 46494 47580
= 46493 1
+ 46503 78
+ 46510 77
= 47584 1
+ 78 144
+ 97 47586
+ 94 259
+ 77 5742
= 47588 47589
spec 46821 78 46822
spec 47590 144 47591
+ 97 6845
+ 94 47133
= 47594 5742
spec 47439 78 47440
refl 47593
law 47597
subst 47595 6845 47586 47596 47598
spec 46932 78 46937
subst 47585 47593 47587 47599 47600
subst 47585 47587 47502 47592 47601
= 46493 383
spec 47439 97 47440
refl 390
law 47605
subst 47603 386 46503 47604 47606
subst 47582 47583 47502 47602 47607
refl 392
law 47609
subst 47581 390 47502 47608 47610
subst 47501 47570 47503 47579 47611
subst 47501 47503 47261 47569 47612
refl 395
law 47614
subst 47500 392 47261 47613 47615
subst 47260 47488 47263 47498 47616
subst 47260 47263 46509 47487 47617
refl 398
law 47619
subst 47259 395 46509 47618 47620
subst 46502 47022 46515 47257 47621
subst 46502 46515 46492 47021 47622
subst 46501 398 46492 47623 47620
+ 77 47285
+ 17 47625
+ 1 47626
+ 75 46504
+ 78 47628
+ 5 47629
+ 47627 47630
+ 103 46522
+ 98 47632
+ 75 47633
+ 78 47634
+ 5 47635
+ 95 46511
+ 77 47637
+ 17 47638
+ 47636 47639
= 47640 1
+ 47626 47630
+ 1 47642
+ 47635 47639
+ 5 47644
= 47645 8
= 47644 1
+ 5 46489
+ 17 47648
spec 45590 46489 45596
+ 47625 47630
+ 17 47651
+ 47634 47639
+ 78 47653
= 47654 81
= 47653 1
+ 78 46487
+ 5 47657
+ 77 47658
+ 77 46553
+ 17 47660
+ 75 47661
= 47662 1
+ 77 47657
+ 5 47664
+ 75 47660
+ 17 47666
= 47667 25
+ 75 259
+ 77 83
= 47669 47670
all 46624
spec 34 77 1796
spec 47672 78 47673
spec 47671 46487 47674
refl 47665
law 47676
subst 47668 47664 46489 47675 47677
+ 75 25
+ 17 83
= 47679 47680
spec 47672 5 47673
spec 47681 47657 47682
subst 47663 47665 47648 47678 47683
+ 47285 47630
+ 77 47685
+ 47633 47639
+ 75 47687
= 47688 83
= 47687 1
+ 75 46485
+ 78 47691
+ 5 47692
+ 95 47693
+ 95 46551
+ 77 47695
+ 17 47696
+ 98 47697
= 47698 1
+ 95 47692
+ 5 47700
+ 98 47696
+ 17 47702
= 47703 25
= 47702 1
+ 95 47691
+ 78 47706
+ 98 47695
+ 77 47708
= 47709 259
+ 98 5847
+ 95 5854
= 47711 47712
spec 46660 75 46661
spec 47713 46485 47714
refl 47707
law 47716
subst 47710 47706 46487 47715 47717
+ 98 259
+ 77 5854
= 47719 47720
spec 46660 78 46661
spec 47721 47691 47722
subst 47705 47707 47657 47718 47723
refl 47701
law 47725
subst 47704 47700 47657 47724 47726
+ 98 25
+ 17 5854
= 47728 47729
spec 46660 5 46661
spec 47730 47692 47731
subst 47699 47701 47658 47727 47732
+ 47284 47630
+ 95 47734
+ 47632 47639
+ 98 47736
= 47737 5854
= 47736 1
+ 75 46484
+ 78 47740
+ 5 47741
+ 98 47742
+ 95 46550
+ 77 47744
+ 17 47745
+ 103 47746
= 47747 1
+ 98 47741
+ 5 47749
+ 103 47745
+ 17 47751
= 47752 25
= 47751 1
+ 98 47740
+ 78 47755
+ 103 47744
+ 77 47757
= 47758 259
spec 47310 46484 47311
refl 47756
law 47761
subst 47759 47755 47691 47760 47762
+ 103 259
+ 77 1690
= 47764 47765
spec 46711 78 46712
spec 47766 47740 47767
subst 47754 47756 47692 47763 47768
refl 47750
law 47770
subst 47753 47749 47692 47769 47771
spec 47319 47741 47320
subst 47748 47750 47693 47772 47773
+ 46511 47630
+ 98 47775
+ 46522 47639
+ 103 47777
= 47778 1690
= 47777 1
+ 103 46482
+ 75 47781
+ 78 47782
+ 5 47783
+ 101 47784
+ 101 46548
+ 95 47786
+ 77 47787
+ 17 47788
+ 97 47789
= 47790 1
+ 101 47783
+ 5 47792
+ 97 47788
+ 17 47794
= 47795 25
= 47794 1
+ 101 47782
+ 78 47798
+ 97 47787
+ 77 47800
= 47801 259
= 47800 1
+ 101 47781
+ 75 47804
+ 97 47786
+ 95 47806
= 47807 5847
+ 97 119
+ 101 5763
= 47809 47810
spec 47054 103 47055
spec 47811 46482 47812
refl 47805
law 47814
subst 47808 47804 46484 47813 47815
+ 97 5847
+ 95 5763
= 47817 47818
spec 47054 75 47055
spec 47819 47781 47820
subst 47803 47805 47740 47816 47821
refl 47799
law 47823
subst 47802 47798 47740 47822 47824
+ 97 259
+ 77 5763
= 47826 47827
spec 47054 78 47055
spec 47828 47782 47829
subst 47797 47799 47741 47825 47830
refl 47793
law 47832
subst 47796 47792 47741 47831 47833
+ 97 25
+ 17 5763
= 47835 47836
spec 47054 5 47055
spec 47837 47783 47838
subst 47791 47793 47742 47834 47839
+ 46510 47630
+ 101 47841
+ 46521 47639
+ 97 47843
= 47844 5763
= 47843 1
+ 97 46480
+ 103 47847
+ 75 47848
+ 78 47849
+ 5 47850
+ 94 47851
+ 94 46546
+ 101 47853
+ 95 47854
+ 77 47855
+ 17 47856
+ 144 47857
= 47858 1
+ 94 47850
+ 5 47860
+ 144 47856
+ 17 47862
= 47863 25
= 47862 1
+ 94 47849
+ 78 47866
+ 144 47855
+ 77 47868
= 47869 259
= 47868 1
+ 94 47848
+ 75 47872
+ 144 47854
+ 95 47874
= 47875 5847
= 47874 1
+ 94 47847
+ 103 47878
+ 144 47853
+ 101 47880
= 47881 119
+ 144 5742
+ 94 5752
= 47883 47884
spec 47102 97 47103
spec 47885 46480 47886
refl 47879
law 47888
subst 47882 47878 46482 47887 47889
+ 144 119
+ 101 5752
= 47891 47892
spec 47102 103 47103
spec 47893 47847 47894
subst 47877 47879 47781 47890 47895
refl 47873
law 47897
subst 47876 47872 47781 47896 47898
+ 144 5847
+ 95 5752
= 47900 47901
spec 47102 75 47103
spec 47902 47848 47903
subst 47871 47873 47782 47899 47904
refl 47867
law 47906
subst 47870 47866 47782 47905 47907
+ 144 259
+ 77 5752
= 47909 47910
spec 47102 78 47103
spec 47911 47849 47912
subst 47865 47867 47783 47908 47913
refl 47861
law 47915
subst 47864 47860 47783 47914 47916
+ 144 25
+ 17 5752
= 47918 47919
spec 47102 5 47103
spec 47920 47850 47921
subst 47859 47861 47784 47917 47922
+ 146 47630
+ 94 47924
+ 141 47639
+ 144 47926
= 47927 5752
= 47926 1
+ 146 47629
+ 5 47930
+ 141 47638
+ 17 47932
= 47933 25
= 47932 1
+ 146 47628
+ 78 47936
+ 141 47637
+ 77 47938
= 47939 259
= 47938 1
+ 146 46504
+ 75 47942
+ 141 46511
+ 95 47944
= 47945 5847
= 47944 1
+ 146 46503
+ 103 47948
+ 141 46510
+ 101 47950
= 47951 119
= 47950 1
+ 146 144
+ 97 47954
+ 141 146
+ 94 47956
= 47957 5742
spec 47139 144 47140
refl 47955
law 47960
subst 47958 47954 46480 47959 47961
+ 141 5742
+ 94 5780
= 47963 47964
spec 47152 97 47153
spec 47965 144 47966
subst 47953 47955 47847 47962 47967
refl 47949
law 47969
subst 47952 47948 47847 47968 47970
+ 141 119
+ 101 5780
= 47972 47973
spec 47152 103 47153
spec 47974 46503 47975
subst 47947 47949 47848 47971 47976
refl 47943
law 47978
subst 47946 47942 47848 47977 47979
+ 141 5847
+ 95 5780
= 47981 47982
spec 47152 75 47153
spec 47983 46504 47984
subst 47941 47943 47849 47980 47985
refl 47937
law 47987
subst 47940 47936 47849 47986 47988
+ 141 259
+ 77 5780
= 47990 47991
spec 47152 78 47153
spec 47992 47628 47993
subst 47935 47937 47850 47989 47994
refl 47931
law 47996
subst 47934 47930 47850 47995 47997
+ 141 25
+ 17 5780
= 47999 48000
spec 47152 5 47153
spec 48001 47629 48002
subst 47929 47931 47851 47998 48003
refl 47925
law 48005
subst 47928 47924 47851 48004 48006
spec 47168 47630 47173
subst 47846 47925 47852 48007 48008
subst 47846 47852 47784 47923 48009
refl 47842
law 48011
subst 47845 47841 47784 48010 48012
spec 47182 47630 47187
subst 47780 47842 47785 48013 48014
subst 47780 47785 47742 47840 48015
refl 47776
law 48017
subst 47779 47775 47742 48016 48018
+ 47632 1
+ 103 47180
= 48020 48021
spec 46964 46511 46965
spec 48022 47630 48023
subst 47739 47776 47743 48019 48024
subst 47739 47743 47693 47774 48025
refl 47735
law 48027
subst 47738 47734 47693 48026 48028
+ 47633 1
+ 98 48020
= 48030 48031
spec 46978 47284 46979
spec 48032 47630 48033
subst 47690 47735 47694 48029 48034
subst 47690 47694 47658 47733 48035
refl 47686
law 48037
subst 47689 47685 47658 48036 48038
+ 47634 1
+ 75 48030
= 48040 48041
+ 5855 1
= 48043 46622
all 48044
spec 23 77 1796
spec 48045 47285 48046
spec 48042 47630 48047
subst 47656 47686 47659 48039 48048
subst 47656 47659 47648 47684 48049
refl 47652
law 48051
subst 47655 47651 47648 48050 48052
+ 47635 1
+ 78 48040
= 48054 48055
spec 45610 47625 45611
spec 48056 47630 48057
subst 47647 47652 47649 48053 48058
subst 47647 47649 46491 47650 48059
refl 47643
law 48061
subst 47646 47642 46491 48060 48062
+ 47636 1
+ 5 48054
= 48064 48065
spec 23 1 1796
spec 22 47626 48067
spec 48066 47630 48068
subst 47641 47643 46492 48063 48069
+ 47627 388
+ 47636 46477
= 48072 48064
= 46477 1
+ 46504 47028
+ 17 45634
+ 46511 48076
= 48077 1
+ 75 46503
+ 78 48079
+ 5 48080
+ 103 48081
+ 95 46510
+ 77 48083
+ 17 48084
+ 101 48085
= 48086 1
+ 103 48080
+ 5 48088
+ 101 48084
+ 17 48090
= 48091 25
= 48090 1
+ 103 48079
+ 78 48094
+ 101 48083
+ 77 48096
= 48097 259
spec 47359 46503 47360
refl 48095
law 48100
subst 48098 48094 47628 48099 48101
+ 101 259
+ 77 119
= 48103 48104
spec 46762 78 46763
spec 48105 48079 48106
subst 48093 48095 47629 48102 48107
refl 48089
law 48109
subst 48092 48088 47629 48108 48110
spec 47368 48080 47369
subst 48087 48089 47630 48111 48112
+ 46503 47028
+ 103 48114
+ 46510 48076
+ 101 48116
= 48117 119
= 48116 1
+ 75 144
+ 78 48120
+ 5 48121
+ 97 48122
+ 95 146
+ 77 48124
+ 17 48125
+ 94 48126
= 48127 1
+ 97 48121
+ 5 48129
+ 94 48125
+ 17 48131
= 48132 25
= 48131 1
+ 97 48120
+ 78 48135
+ 94 48124
+ 77 48137
= 48138 259
spec 47408 144 47409
refl 48136
law 48141
subst 48139 48135 48079 48140 48142
spec 47590 48120 47591
subst 48134 48136 48080 48143 48144
refl 48130
law 48146
subst 48133 48129 48080 48145 48147
spec 47417 48121 47418
subst 48128 48130 48081 48148 48149
+ 144 47028
+ 97 48151
+ 146 48076
+ 94 48153
= 48154 5742
= 48153 1
+ 144 45527
+ 5 48157
+ 146 45634
+ 17 48159
= 48160 25
= 48159 1
+ 144 75
+ 78 48163
+ 146 95
+ 77 48165
= 48166 259
spec 47439 75 47440
refl 48164
law 48169
subst 48167 48163 48120 48168 48170
+ 146 259
+ 77 5766
= 48172 48173
spec 46887 78 46888
spec 48174 75 48175
subst 48162 48164 48121 48171 48176
refl 48158
law 48178
subst 48161 48157 48121 48177 48179
spec 47456 45527 47457
subst 48156 48158 48122 48180 48181
refl 48152
law 48183
subst 48155 48151 48122 48182 48184
spec 46932 47028 46937
subst 48119 48152 48123 48185 48186
subst 48119 48123 48081 48150 48187
refl 48115
law 48189
subst 48118 48114 48081 48188 48190
spec 46946 47028 46952
subst 48078 48115 48082 48191 48192
subst 48078 48082 47630 48113 48193
+ 46504 348
+ 46511 46476
= 48196 46944
= 46476 1
+ 45634 17
= 48199 1
+ 78 393
spec 47271 75 47272
+ 77 261
= 48203 259
spec 7143 5 7144
refl 47202
law 48206
subst 48204 262 393 48205 48207
spec 45706 5 45711
subst 48200 47202 48201 48208 48209
subst 48200 48201 47028 48202 48210
= 46476 5725
refl 348
law 48213
subst 48212 347 45527 45716 48214
subst 48198 47196 47028 48211 48215
refl 48195
law 48217
subst 48197 348 47028 48216 48218
+ 1 46476
= 46477 48220
= 396 1
+ 46503 103
= 47222 1
+ 97 345
= 47232 5742
refl 48225
law 48227
subst 48226 345 47512 47545 48228
spec 46932 103 46937
subst 48224 48225 47518 48229 48230
subst 48224 47518 46504 47526 48231
= 396 47573
refl 387
law 48234
subst 48233 386 46503 47604 48235
subst 48222 48223 46504 48232 48236
refl 388
law 48238
subst 48221 387 46504 48237 48239
subst 48074 48195 48075 48219 48240
subst 48074 48075 47630 48194 48241
refl 48071
law 48243
subst 48073 388 47630 48242 48244
+ 1 46477
= 46478 48246
= 46475 1
+ 17 47637
+ 77 98
+ 1 48250
+ 48249 48251
+ 98 46522
+ 78 48253
+ 75 103
+ 5 48255
+ 48254 48256
= 48257 1
+ 1 47625
+ 17 48259
spec 46532 47625 47199
+ 47637 48251
+ 17 48262
+ 48253 48256
+ 78 48264
= 48265 81
= 48264 1
+ 77 47284
+ 1 48268
+ 95 48269
+ 75 47632
+ 5 48271
+ 98 48272
= 48273 1
+ 95 48268
+ 1 48275
+ 98 48271
+ 5 48277
= 48278 8
spec 46656 47284 46662
refl 48276
law 48281
subst 48279 48275 47625 48280 48282
spec 46605 48268 46676
subst 48274 48276 48259 48283 48284
+ 46511 48251
+ 95 48286
+ 46522 48256
+ 98 48288
= 48289 5854
= 48288 1
+ 77 47333
+ 1 48292
+ 101 48293
+ 103 46521
+ 75 48295
+ 5 48296
+ 97 48297
= 48298 1
+ 101 48292
+ 1 48300
+ 97 48296
+ 5 48302
= 48303 8
= 48302 1
+ 77 47346
+ 97 48295
+ 75 48307
= 48308 83
+ 97 1690
+ 103 5763
= 48310 48311
spec 47054 98 47055
spec 48312 46510 48313
refl 48306
law 48315
subst 48309 47346 47284 48314 48316
spec 47053 47333 47056
subst 48305 48306 48268 48317 48318
refl 48301
law 48320
subst 48304 48300 48268 48319 48321
spec 46761 48292 47070
subst 48299 48301 48269 48322 48323
+ 46510 48251
+ 101 48325
+ 46521 48256
+ 97 48327
= 48328 5763
= 48327 1
+ 77 47382
+ 1 48331
+ 94 48332
+ 103 141
+ 75 48334
+ 5 48335
+ 144 48336
= 48337 1
+ 94 48331
+ 1 48339
+ 144 48335
+ 5 48341
= 48342 8
= 48341 1
+ 77 47395
+ 144 48334
+ 75 48346
= 48347 83
+ 144 1690
+ 103 5752
= 48349 48350
spec 47102 98 47103
spec 48351 146 48352
refl 48345
law 48354
subst 48348 47395 47333 48353 48355
spec 47101 47382 47104
subst 48344 48345 48292 48356 48357
refl 48340
law 48359
subst 48343 48339 48292 48358 48360
spec 46820 48331 47118
subst 48338 48340 48293 48361 48362
+ 146 48251
+ 94 48364
+ 141 48256
+ 144 48366
= 48367 5752
= 48366 1
+ 146 48250
+ 1 48370
+ 141 48255
+ 5 48372
= 48373 8
= 48372 1
+ 77 47435
+ 141 103
+ 75 48377
= 48378 83
spec 47139 98 47140
refl 48376
law 48381
subst 48379 47435 47382 48380 48382
+ 141 83
+ 75 5780
= 48384 48385
spec 47152 77 47153
spec 48386 98 48387
subst 48375 48376 48331 48383 48388
refl 48371
law 48390
subst 48374 48370 48331 48389 48391
spec 46886 48250 47160
subst 48369 48371 48332 48392 48393
refl 48365
law 48395
subst 48368 48364 48332 48394 48396
spec 47168 48251 47173
subst 48330 48365 48333 48397 48398
subst 48330 48333 48293 48363 48399
refl 48326
law 48401
subst 48329 48325 48293 48400 48402
spec 47182 48251 47187
subst 48291 48326 48294 48403 48404
subst 48291 48294 48269 48324 48405
refl 48287
law 48407
subst 48290 48286 48269 48406 48408
+ 48253 1
+ 98 47180
= 48410 48411
spec 46978 46511 46979
spec 48412 48251 48413
subst 48267 48287 48270 48409 48414
subst 48267 48270 48259 48285 48415
refl 48263
law 48417
subst 48266 48262 48259 48416 48418
+ 48254 1
+ 78 48410
= 48420 48421
spec 45610 47637 45611
spec 48422 48251 48423
subst 48258 48263 48260 48419 48424
subst 48258 48260 47627 48261 48425
+ 48249 384
+ 48254 46474
= 48428 48420
+ 393 1
= 48430 45692
spec 22 77 48067
spec 48431 98 48432
refl 48427
law 48434
subst 48429 384 48251 48433 48435
+ 1 46474
= 46475 48437
= 46473 1
+ 17 46510
+ 95 101
+ 48440 48441
+ 78 46521
+ 98 97
+ 48443 48444
= 48445 1
+ 46510 48441
+ 17 48447
+ 46521 48444
+ 78 48449
= 48450 81
= 48449 1
+ 95 47225
+ 94 48453
+ 97 141
+ 98 48455
+ 144 48456
= 48457 1
+ 95 47226
+ 144 48455
+ 98 48460
= 48461 5854
refl 48459
law 48463
subst 48462 47226 46511 47231 48464
+ 144 5854
+ 98 5752
= 48466 48467
spec 47102 95 47103
spec 48468 47225 48469
subst 48458 48459 47637 48465 48470
+ 146 48441
+ 94 48472
+ 141 48444
+ 144 48474
= 48475 5752
= 48474 1
+ 95 358
+ 98 47233
= 48479 5854
refl 48478
law 48481
subst 48480 358 47225 47236 48482
+ 141 5854
+ 98 5780
= 48484 48485
spec 47152 95 47153
spec 48486 101 48487
subst 48477 48478 48453 48483 48488
refl 48473
law 48490
subst 48476 48472 48453 48489 48491
spec 47168 48441 47173
subst 48452 48473 48454 48492 48493
subst 48452 48454 47637 48471 48494
refl 48448
law 48496
subst 48451 48447 47637 48495 48497
+ 48443 1
+ 78 47166
= 48499 48500
spec 45610 46510 45611
spec 48501 48441 48502
subst 48446 48448 48249 48498 48503
+ 48440 381
+ 48443 99
= 48506 48499
= 5763 47243
spec 15 101 1796
spec 48508 95 48509
refl 48505
law 48511
subst 48507 381 48441 48510 48512
+ 1 99
= 46473 48514
= 46472 1
+ 46510 17
+ 46521 78
= 48518 1
+ 17 146
+ 94 48520
spec 47111 146 47112
+ 94 6844
+ 141 78
+ 144 48524
= 48525 5752
spec 47139 17 47140
refl 48523
law 48528
subst 48526 6844 48520 48527 48529
spec 47168 17 47173
subst 48519 48523 48521 48530 48531
subst 48519 48521 48440 48522 48532
= 46472 230
refl 380
law 48535
subst 48534 379 46510 47245 48536
subst 48516 48517 48440 48533 48537
refl 382
law 48539
subst 48515 380 48440 48538 48540
subst 48439 48505 48442 48513 48541
subst 48439 48442 48249 48504 48542
refl 385
law 48544
subst 48438 382 48249 48543 48545
subst 48248 48427 48252 48436 48546
subst 48248 48252 47627 48426 48547
refl 389
law 48549
subst 48247 385 47627 48548 48550
subst 46479 48071 47631 48245 48551
subst 46479 47631 46492 48070 48552
subst 46479 46492 398 47624 48553
gen 48554
gen 48555
gen 48556
gen 48557
gen 48558
gen 48559
gen 48560
gen 48561
gen 48562
gen 48563
gen 48564
gen 48565
gen 48566
gen 48567
mp 413 46470 48568
intro 48569
+ 97 103
+ 48571 75
+ 630 48572
+ 355 144
+ 48573 48574
+ 359 46476
+ 48575 48576
= 48577 1
+ 340 95
+ 47954 48579
+ 360 94
+ 48580 48581
+ 47233 103
+ 48583 348
+ 48582 48584
= 1 48585
= 48585 1
+ 94 144
+ 97 48588
+ 103 48589
+ 95 48590
+ 75 48591
+ 78 48592
+ 5 48593
+ 98 47225
+ 77 48595
+ 17 48596
+ 1 48597
+ 48594 48598
+ 98 46787
+ 95 48600
+ 77 48601
+ 17 48602
+ 103 48455
+ 75 48604
+ 78 48605
+ 5 48606
+ 48603 48607
= 48608 1
+ 48593 48598
+ 5 48610
+ 48602 48607
+ 17 48612
= 48613 25
= 48612 1
+ 48592 48598
+ 78 48616
+ 48601 48607
+ 77 48618
= 48619 259
= 48618 1
+ 48591 48598
+ 75 48622
+ 48600 48607
+ 95 48624
= 48625 5847
= 48624 1
+ 48590 48598
+ 95 48628
+ 46787 48607
+ 98 48630
= 48631 5854
= 48630 1
+ 98 46483
+ 77 48634
+ 17 48635
+ 1 48636
+ 103 48637
+ 103 46549
+ 75 48639
+ 78 48640
+ 5 48641
+ 101 48642
= 48643 1
+ 103 48636
+ 1 48645
+ 101 48641
+ 5 48647
= 48648 8
= 48647 1
+ 103 48635
+ 17 48651
+ 101 48640
+ 78 48653
= 48654 81
= 48653 1
+ 103 48634
+ 77 48657
+ 101 48639
+ 75 48659
= 48660 83
+ 101 1690
+ 103 119
= 48662 48663
spec 46762 98 46763
spec 48664 46483 48665
refl 48658
law 48667
subst 48661 48657 46485 48666 48668
spec 46758 48634 46764
subst 48656 48658 46634 48669 48670
refl 48652
law 48672
subst 48655 48651 46634 48671 48673
spec 46771 48635 46772
subst 48650 48652 46635 48674 48675
refl 48646
law 48677
subst 48649 48645 46635 48676 48678
spec 46710 48636 46778
subst 48644 48646 46636 48679 48680
+ 48589 48598
+ 103 48682
+ 46481 48607
+ 101 48684
= 48685 119
= 48684 1
+ 77 48600
+ 17 48688
+ 1 48689
+ 97 48690
+ 103 46792
+ 75 48692
+ 78 48693
+ 5 48694
+ 94 48695
= 48696 1
+ 97 48689
+ 1 48698
+ 94 48694
+ 5 48700
= 48701 8
= 48700 1
+ 97 48688
+ 17 48704
+ 94 48693
+ 78 48706
= 48707 81
= 48706 1
+ 97 48600
+ 77 48710
+ 94 48692
+ 75 48712
= 48713 83
= 48712 1
+ 98 46810
+ 103 46812
= 48717 1690
refl 48716
law 48719
subst 48718 46810 46483 46824 48720
spec 47532 46787 47533
subst 48715 48716 48634 48721 48722
refl 48711
law 48724
subst 48714 48710 48634 48723 48725
spec 46830 48600 46831
subst 48709 48711 48635 48726 48727
refl 48705
law 48729
subst 48708 48704 48635 48728 48730
spec 46839 48688 46840
subst 48703 48705 48636 48731 48732
refl 48699
law 48734
subst 48702 48698 48636 48733 48735
spec 46848 48689 46849
subst 48697 48699 48637 48736 48737
+ 48588 48598
+ 97 48739
+ 46480 48607
+ 94 48741
= 48742 5742
= 48741 1
+ 101 46480
+ 98 48745
+ 77 48746
+ 17 48747
+ 1 48748
+ 94 48749
+ 97 46546
+ 103 48751
+ 75 48752
+ 78 48753
+ 5 48754
+ 144 48755
= 48756 1
+ 94 48748
+ 1 48758
+ 144 48754
+ 5 48760
= 48761 8
= 48760 1
+ 94 48747
+ 17 48764
+ 144 48753
+ 78 48766
= 48767 81
= 48766 1
+ 94 48746
+ 77 48770
+ 144 48752
+ 75 48772
= 48773 83
= 48772 1
+ 94 48745
+ 98 48776
+ 144 48751
+ 103 48778
= 48779 1690
spec 47229 46480 47230
refl 48777
law 48782
subst 48780 48776 46787 48781 48783
spec 48351 48745 48352
subst 48775 48777 48600 48784 48785
refl 48771
law 48787
subst 48774 48770 48600 48786 48788
spec 47101 48746 47104
subst 48769 48771 48688 48789 48790
refl 48765
law 48792
subst 48768 48764 48688 48791 48793
spec 47111 48747 47112
subst 48763 48765 48689 48794 48795
refl 48759
law 48797
subst 48762 48758 48689 48796 48798
spec 46820 48748 47118
subst 48757 48759 48690 48799 48800
+ 144 48598
+ 94 48802
+ 146 48607
+ 144 48804
= 48805 5752
= 48804 1
+ 144 48597
+ 1 48808
+ 146 48606
+ 5 48810
= 48811 8
= 48810 1
+ 144 48596
+ 17 48814
+ 146 48605
+ 78 48816
= 48817 81
= 48816 1
+ 144 48595
+ 77 48820
+ 146 48604
+ 75 48822
= 48823 83
= 48822 1
+ 144 47225
+ 98 48826
+ 146 48455
+ 103 48828
= 48829 1690
spec 46896 146 46897
refl 48827
law 48832
subst 48830 48826 48745 48831 48833
spec 47551 47225 47552
subst 48825 48827 48746 48834 48835
refl 48821
law 48837
subst 48824 48820 48746 48836 48838
spec 46905 48595 46906
subst 48819 48821 48747 48839 48840
refl 48815
law 48842
subst 48818 48814 48747 48841 48843
spec 46914 48596 46915
subst 48813 48815 48748 48844 48845
refl 48809
law 48847
subst 48812 48808 48748 48846 48848
spec 46923 48597 46924
subst 48807 48809 48749 48849 48850
refl 48803
law 48852
subst 48806 48802 48749 48851 48853
+ 46480 1
= 48855 46882
spec 47171 144 47172
spec 48856 48598 48857
subst 48744 48803 48750 48854 48858
subst 48744 48750 48690 48801 48859
refl 48740
law 48861
subst 48743 48739 48690 48860 48862
+ 46481 1
+ 94 48855
= 48864 48865
spec 46935 48588 46936
spec 48866 48598 48867
subst 48687 48740 48691 48863 48868
subst 48687 48691 48637 48738 48869
refl 48683
law 48871
subst 48686 48682 48637 48870 48872
+ 46787 1
+ 101 48864
= 48874 48875
spec 46950 48589 46951
spec 48876 48598 48877
subst 48633 48683 48638 48873 48878
subst 48633 48638 46636 48681 48879
refl 48629
law 48881
subst 48632 48628 46636 48880 48882
+ 48600 1
+ 98 48874
= 48884 48885
spec 46978 48590 46979
spec 48886 48598 48887
subst 48627 48629 46637 48883 48888
subst 48627 46637 46582 46678 48889
refl 48623
law 48891
subst 48626 48622 46582 48890 48892
+ 48601 1
+ 95 48884
= 48894 48895
spec 46992 48591 46993
spec 48896 48598 48897
subst 48621 48623 46583 48893 48898
subst 48621 46583 46544 46627 48899
refl 48617
law 48901
subst 48620 48616 46544 48900 48902
+ 48602 1
+ 77 48894
= 48904 48905
spec 45709 48592 45710
spec 48906 48598 48907
subst 48615 48617 46545 48903 48908
subst 48615 46545 46528 46573 48909
refl 48611
law 48911
subst 48614 48610 46528 48910 48912
+ 48603 1
+ 17 48904
= 48914 48915
spec 47016 48593 47017
spec 48916 48598 48917
subst 48609 48611 46529 48913 48918
subst 48609 46529 46492 46536 48919
+ 48594 362
+ 48603 48584
= 48922 48914
= 48584 1
+ 48595 47026
+ 48604 47028
= 48926 1
+ 77 47225
+ 17 48928
+ 1 48929
+ 98 48930
+ 75 48455
+ 78 48932
+ 5 48933
+ 103 48934
= 48935 1
+ 98 48929
+ 1 48937
+ 103 48933
+ 5 48939
= 48940 8
= 48939 1
+ 98 48928
+ 17 48943
+ 103 48932
+ 78 48945
= 48946 81
spec 46707 47225 46713
refl 48944
law 48949
subst 48947 48943 48596 48948 48950
spec 46720 48928 46721
subst 48942 48944 48597 48951 48952
refl 48938
law 48954
subst 48941 48937 48597 48953 48955
spec 46659 48929 46727
subst 48936 48938 48598 48956 48957
+ 47225 47026
+ 98 48959
+ 48455 47028
+ 103 48961
= 48962 1690
= 48961 1
+ 101 47081
+ 97 47085
= 48966 1
+ 101 47080
+ 1 48968
+ 97 47084
+ 5 48970
= 48971 8
= 48970 1
+ 101 47079
+ 17 48974
+ 97 47083
+ 78 48976
= 48977 81
spec 47053 146 47056
refl 48975
law 48980
subst 48978 48974 48928 48979 48981
spec 47063 47079 47064
subst 48973 48975 48929 48982 48983
refl 48969
law 48985
subst 48972 48968 48929 48984 48986
spec 46761 47080 47070
subst 48967 48969 48930 48987 48988
+ 101 47121
+ 97 47123
= 48991 5763
refl 48990
law 48993
subst 48992 47121 47081 47162 48994
+ 48455 1
+ 97 5780
= 48996 48997
spec 47185 146 47186
spec 48998 47026 48999
subst 48964 48990 48965 48995 49000
subst 48964 48965 48930 48989 49001
refl 48960
law 49003
subst 48963 48959 48930 49002 49004
+ 48604 1
+ 103 48996
= 49006 49007
spec 46964 47225 46965
spec 49008 47026 49009
subst 48927 48960 48931 49005 49010
subst 48927 48931 48598 48958 49011
+ 48595 361
+ 48604 348
= 49014 49006
refl 49013
law 49016
subst 49015 361 47026 47215 49017
= 48584 47219
= 48583 1
+ 47225 98
+ 48455 103
= 49022 1
+ 101 47382
spec 48312 146 48313
+ 101 47435
+ 97 48377
= 49027 5763
refl 49026
law 49029
subst 49028 47435 47382 48380 49030
spec 48998 98 48999
subst 49023 49026 49024 49031 49032
subst 49023 49024 48595 49025 49033
= 48583 7137
refl 359
law 49036
subst 49035 358 47225 47236 49037
subst 49020 49021 48595 49034 49038
refl 362
law 49040
subst 49019 359 48595 49039 49041
subst 48924 49013 48925 49018 49042
subst 48924 48925 48598 49012 49043
refl 48921
law 49045
subst 48923 362 48598 49044 49046
+ 1 48584
= 48585 49048
= 48582 1
+ 103 48588
+ 95 49051
+ 75 49052
+ 78 97
+ 5 49054
+ 49053 49055
+ 95 48746
+ 77 94
+ 17 49058
+ 49057 49059
= 49060 1
+ 78 48591
+ 5 49062
+ 75 49063
+ 95 48689
= 49065 1
+ 75 49062
+ 5 49067
+ 95 48688
+ 17 49069
= 49070 25
+ 95 259
= 49072 45705
spec 46606 78 46607
spec 49073 48591 49074
refl 49068
law 49076
subst 49071 49067 48593 49075 49077
+ 95 25
= 49079 47492
spec 46606 5 46607
spec 49080 49062 49081
subst 49066 49068 48594 49078 49082
+ 49052 49055
+ 75 49084
+ 48746 49059
+ 95 49086
= 49087 5847
= 49086 1
+ 78 48590
+ 5 49090
+ 95 49091
+ 98 46789
= 49093 1
+ 95 49090
+ 5 49095
+ 98 46788
+ 17 49097
= 49098 25
spec 47721 48590 47722
refl 49096
law 49101
subst 49099 49095 49062 49100 49102
spec 47730 49090 47731
subst 49094 49096 49063 49103 49104
+ 49051 49055
+ 95 49106
+ 48745 49059
+ 98 49108
= 49109 5854
= 49108 1
+ 78 48589
+ 5 49112
+ 103 49113
+ 77 46481
+ 17 49115
+ 101 49116
= 49117 1
+ 103 49112
+ 5 49119
+ 101 49115
+ 17 49121
= 49122 25
spec 48105 48589 48106
refl 49120
law 49125
subst 49123 49119 49090 49124 49126
spec 47368 49112 47369
subst 49118 49120 49091 49127 49128
+ 48588 49055
+ 103 49130
+ 46480 49059
+ 101 49132
= 49133 119
= 49132 1
+ 5 47502
+ 94 49136
+ 144 47032
= 49138 1
+ 94 47502
+ 5 49140
+ 144 47031
+ 17 49142
= 49143 25
= 49142 1
+ 94 46503
+ 78 49146
+ 77 46876
= 49148 259
spec 47885 144 47886
refl 49147
law 49151
subst 49149 49146 48589 49150 49152
spec 47911 46503 47912
subst 49145 49147 49112 49153 49154
refl 49141
law 49156
subst 49144 49140 49112 49155 49157
spec 47920 47502 47921
subst 49139 49141 49113 49158 49159
+ 144 49055
+ 94 49161
+ 146 49059
+ 144 49163
= 49164 5752
= 49163 1
+ 144 49054
+ 5 49167
+ 146 49058
+ 17 49169
= 49170 25
= 49169 1
+ 78 386
+ 77 379
= 49174 259
refl 49173
law 49176
subst 49175 386 46503 47604 49177
spec 48174 97 48175
subst 49172 49173 47502 49178 49179
refl 49168
law 49181
subst 49171 49167 47502 49180 49182
spec 47456 49054 47457
subst 49166 49168 49136 49183 49184
refl 49162
law 49186
subst 49165 49161 49136 49185 49187
spec 48856 49055 48857
subst 49135 49162 49137 49188 49189
subst 49135 49137 49113 49160 49190
refl 49131
law 49192
subst 49134 49130 49113 49191 49193
+ 48745 1
+ 101 48855
= 49195 49196
spec 46950 48588 46951
spec 49197 49055 49198
subst 49111 49131 49114 49194 49199
subst 49111 49114 49091 49129 49200
refl 49107
law 49202
subst 49110 49106 49091 49201 49203
+ 48746 1
+ 98 49195
= 49205 49206
spec 46978 49051 46979
spec 49207 49055 49208
subst 49089 49107 49092 49204 49209
subst 49089 49092 49063 49105 49210
refl 49085
law 49212
subst 49088 49084 49063 49211 49213
+ 49057 1
+ 95 49205
= 49215 49216
spec 46992 49052 46993
spec 49217 49055 49218
subst 49061 49085 49064 49214 49219
subst 49061 49064 48594 49083 49220
+ 49053 356
+ 49057 48581
= 49223 49215
= 48581 1
+ 5 78
+ 49226 97
= 47195 47201
spec 47016 78 47017
spec 49228 97 49229
+ 1 94
= 48581 49231
spec 5721 5 5722
refl 356
law 49234
subst 49232 355 49226 49233 49235
subst 49225 49227 49055 49230 49236
refl 49222
law 49238
subst 49224 356 49055 49237 49239
+ 1 48581
= 48582 49241
= 48580 1
+ 95 103
+ 75 49244
+ 48588 49245
+ 98 101
+ 95 49247
+ 46480 49248
= 49249 1
+ 95 47512
+ 75 49251
+ 94 49252
+ 95 48595
+ 144 49254
= 49255 1
+ 94 49251
+ 75 49257
+ 95 48820
= 49259 5847
= 48820 1
+ 94 47512
+ 95 49262
= 48827 5854
spec 47893 144 47894
refl 49263
law 49266
subst 49264 49262 49051 49265 49267
spec 48468 47512 48469
subst 49261 49263 49052 49268 49269
refl 49258
law 49271
subst 49260 49257 49052 49270 49272
spec 47902 49251 47903
subst 49256 49258 49053 49273 49274
+ 144 49245
+ 94 49276
+ 146 49248
+ 144 49278
= 49279 5752
= 49278 1
+ 144 49244
+ 75 49282
+ 146 49247
+ 95 49284
= 49285 5847
= 49284 1
+ 95 345
+ 98 358
= 49289 5854
refl 49288
law 49291
subst 49290 345 47512 47545 49292
+ 146 5854
+ 98 5766
= 49294 49295
spec 46887 95 46888
spec 49296 103 49297
subst 49287 49288 49251 49293 49298
refl 49283
law 49300
subst 49286 49282 49251 49299 49301
spec 47447 49244 47448
subst 49281 49283 49252 49302 49303
refl 49277
law 49305
subst 49280 49276 49252 49304 49306
spec 48856 49245 48857
subst 49250 49277 49253 49307 49308
subst 49250 49253 49053 49275 49309
+ 48588 353
+ 46480 48579
= 49312 48855
= 48579 1
+ 49244 75
+ 49247 95
= 49316 1
+ 95 48255
spec 47713 103 47714
+ 95 104
+ 98 381
= 49321 5854
spec 47574 75 47575
refl 49320
law 49324
subst 49322 104 48255 49323 49325
+ 49247 1
= 49327 47350
spec 46978 103 46979
spec 49328 75 49329
subst 49317 49320 49318 49326 49330
subst 49317 49318 49245 49319 49331
= 48579 7142
spec 47574 95 47575
refl 353
law 49335
subst 49333 352 49244 49334 49336
subst 49314 49315 49245 49332 49337
refl 49311
law 49339
subst 49313 353 49245 49338 49340
+ 1 48579
= 48580 49342
spec 47439 94 47440
refl 354
law 49345
subst 49343 351 48588 49344 49346
subst 49243 49311 49246 49341 49347
subst 49243 49246 49053 49310 49348
refl 357
law 49350
subst 49242 354 49053 49349 49351
subst 49050 49222 49056 49240 49352
subst 49050 49056 48594 49221 49353
refl 363
law 49355
subst 49049 357 48594 49354 49356
subst 48587 48921 48599 49047 49357
subst 48587 48599 46492 48920 49358
subst 48586 363 46492 49359 49356
+ 97 46510
+ 101 49361
+ 98 49362
+ 77 49363
+ 17 49364
+ 1 49365
+ 78 49252
+ 5 49367
+ 49366 49368
+ 94 46521
+ 97 49370
+ 103 49371
+ 75 49372
+ 78 49373
+ 5 49374
+ 77 49254
+ 17 49376
+ 49375 49377
= 49378 1
+ 49365 49368
+ 1 49380
+ 49374 49377
+ 5 49382
= 49383 8
= 49382 1
+ 49364 49368
+ 17 49386
+ 49373 49377
+ 78 49388
= 49389 81
= 49388 1
+ 49363 49368
+ 77 49392
+ 49372 49377
+ 75 49394
= 49395 83
= 49394 1
+ 95 46484
+ 75 49398
+ 78 49399
+ 5 49400
+ 98 49401
+ 98 46550
+ 95 49403
+ 77 49404
+ 17 49405
+ 103 49406
= 49407 1
+ 98 49400
+ 5 49409
+ 103 49405
+ 17 49411
= 49412 25
= 49411 1
+ 98 49399
+ 78 49415
+ 103 49404
+ 77 49417
= 49418 259
= 49417 1
+ 98 49398
+ 75 49421
+ 103 49403
+ 95 49423
= 49424 5847
spec 47302 46484 47303
refl 49422
law 49427
subst 49425 49421 46486 49426 49428
spec 47310 49398 47311
subst 49420 49422 46487 49429 49430
refl 49416
law 49432
subst 49419 49415 46487 49431 49433
spec 47766 49399 47767
subst 49414 49416 47657 49434 49435
refl 49410
law 49437
subst 49413 49409 47657 49436 49438
spec 47319 49400 47320
subst 49408 49410 47658 49439 49440
+ 49362 49368
+ 98 49442
+ 49371 49377
+ 103 49444
= 49445 1690
= 49444 1
+ 95 47781
+ 75 49448
+ 78 49449
+ 5 49450
+ 101 49451
+ 98 47786
+ 95 49453
+ 77 49454
+ 17 49455
+ 97 49456
= 49457 1
+ 101 49450
+ 5 49459
+ 97 49455
+ 17 49461
= 49462 25
= 49461 1
+ 101 49449
+ 78 49465
+ 97 49454
+ 77 49467
= 49468 259
= 49467 1
+ 101 49448
+ 75 49471
+ 97 49453
+ 95 49473
= 49474 5847
= 49473 1
+ 95 47804
+ 98 47806
= 49478 5854
refl 49477
law 49480
subst 49479 47804 46484 47813 49481
+ 97 5854
+ 98 5763
= 49483 49484
spec 47054 95 47055
spec 49485 47781 49486
subst 49476 49477 49398 49482 49487
refl 49472
law 49489
subst 49475 49471 49398 49488 49490
spec 47819 49448 47820
subst 49470 49472 49399 49491 49492
refl 49466
law 49494
subst 49469 49465 49399 49493 49495
spec 47828 49449 47829
subst 49464 49466 49400 49496 49497
refl 49460
law 49499
subst 49463 49459 49400 49498 49500
spec 47837 49450 47838
subst 49458 49460 49401 49501 49502
+ 49361 49368
+ 101 49504
+ 49370 49377
+ 97 49506
= 49507 5763
= 49506 1
+ 103 46481
+ 95 49510
+ 75 49511
+ 78 49512
+ 5 49513
+ 97 49514
+ 101 46547
+ 98 49516
+ 95 49517
+ 77 49518
+ 17 49519
+ 94 49520
= 49521 1
+ 97 49513
+ 5 49523
+ 94 49519
+ 17 49525
= 49526 25
= 49525 1
+ 97 49512
+ 78 49529
+ 94 49518
+ 77 49531
= 49532 259
= 49531 1
+ 97 49511
+ 75 49535
+ 94 49517
+ 95 49537
= 49538 5847
= 49537 1
+ 97 49510
+ 95 49541
+ 94 49516
+ 98 49543
= 49544 5854
spec 47524 46481 47525
refl 49542
law 49547
subst 49545 49541 47781 49546 49548
spec 47400 49510 47401
subst 49540 49542 49448 49549 49550
refl 49536
law 49552
subst 49539 49535 49448 49551 49553
spec 47408 49511 47409
subst 49534 49536 49449 49554 49555
refl 49530
law 49557
subst 49533 49529 49449 49556 49558
spec 47590 49512 47591
subst 49528 49530 49450 49559 49560
refl 49524
law 49562
subst 49527 49523 49450 49561 49563
spec 47417 49513 47418
subst 49522 49524 49451 49564 49565
+ 46510 49368
+ 97 49567
+ 46521 49377
+ 94 49569
= 49570 5742
= 49569 1
+ 103 46480
+ 95 49573
+ 75 49574
+ 78 49575
+ 5 49576
+ 94 49577
+ 101 46546
+ 98 49579
+ 95 49580
+ 77 49581
+ 17 49582
+ 144 49583
= 49584 1
+ 94 49576
+ 5 49586
+ 144 49582
+ 17 49588
= 49589 25
= 49588 1
+ 94 49575
+ 78 49592
+ 144 49581
+ 77 49594
= 49595 259
= 49594 1
+ 94 49574
+ 75 49598
+ 144 49580
+ 95 49600
= 49601 5847
= 49600 1
+ 94 49573
+ 95 49604
+ 144 49579
+ 98 49606
= 49607 5854
spec 47893 46480 47894
refl 49605
law 49610
subst 49608 49604 49510 49609 49611
spec 48468 49573 48469
subst 49603 49605 49511 49612 49613
refl 49599
law 49615
subst 49602 49598 49511 49614 49616
spec 47902 49574 47903
subst 49597 49599 49512 49617 49618
refl 49593
law 49620
subst 49596 49592 49512 49619 49621
spec 47911 49575 47912
subst 49591 49593 49513 49622 49623
refl 49587
law 49625
subst 49590 49586 49513 49624 49626
spec 47920 49576 47921
subst 49585 49587 49514 49627 49628
+ 146 49368
+ 94 49630
+ 141 49377
+ 144 49632
= 49633 5752
= 49632 1
+ 146 49367
+ 5 49636
+ 141 49376
+ 17 49638
= 49639 25
= 49638 1
+ 146 49252
+ 78 49642
+ 141 49254
+ 77 49644
= 49645 259
= 49644 1
+ 146 49251
+ 75 49648
+ 141 48595
+ 95 49650
= 49651 5847
= 49650 1
+ 146 47512
+ 95 49654
+ 141 47225
+ 98 49656
= 49657 5854
= 49656 1
+ 103 47954
+ 101 47956
= 49661 119
refl 49660
law 49663
subst 49662 47954 46480 47959 49664
spec 47974 144 47975
subst 49659 49660 49573 49665 49666
refl 49655
law 49668
subst 49658 49654 49573 49667 49669
spec 48486 47512 48487
subst 49653 49655 49574 49670 49671
refl 49649
law 49673
subst 49652 49648 49574 49672 49674
spec 47983 49251 47984
subst 49647 49649 49575 49675 49676
refl 49643
law 49678
subst 49646 49642 49575 49677 49679
spec 47992 49252 47993
subst 49641 49643 49576 49680 49681
refl 49637
law 49683
subst 49640 49636 49576 49682 49684
spec 48001 49367 48002
subst 49635 49637 49577 49685 49686
refl 49631
law 49688
subst 49634 49630 49577 49687 49689
spec 47168 49368 47173
subst 49572 49631 49578 49690 49691
subst 49572 49578 49514 49629 49692
refl 49568
law 49694
subst 49571 49567 49514 49693 49695
+ 49370 1
+ 94 47166
= 49697 49698
spec 46935 46510 46936
spec 49699 49368 49700
subst 49509 49568 49515 49696 49701
subst 49509 49515 49451 49566 49702
refl 49505
law 49704
subst 49508 49504 49451 49703 49705
+ 49371 1
+ 97 49697
= 49707 49708
spec 47185 49361 47186
spec 49709 49368 49710
subst 49447 49505 49452 49706 49711
subst 49447 49452 49401 49503 49712
refl 49443
law 49714
subst 49446 49442 49401 49713 49715
+ 49372 1
+ 103 49707
= 49717 49718
spec 46964 49362 46965
spec 49719 49368 49720
subst 49397 49443 49402 49716 49721
subst 49397 49402 47658 49441 49722
refl 49393
law 49724
subst 49396 49392 47658 49723 49725
+ 49373 1
+ 75 49717
= 49727 49728
spec 48045 49363 48046
spec 49729 49368 49730
subst 49391 49393 47659 49726 49731
subst 49391 47659 47648 47684 49732
refl 49387
law 49734
subst 49390 49386 47648 49733 49735
+ 49374 1
+ 78 49727
= 49737 49738
spec 45610 49364 45611
spec 49739 49368 49740
subst 49385 49387 47649 49736 49741
subst 49385 47649 46491 47650 49742
refl 49381
law 49744
subst 49384 49380 46491 49743 49745
+ 49375 1
+ 5 49737
= 49747 49748
spec 22 49365 48067
spec 49749 49368 49750
subst 49379 49381 46492 49746 49751
+ 49366 349
+ 49375 48576
= 49754 49747
= 48576 1
+ 49251 47028
+ 48595 48076
= 49758 1
+ 75 47512
+ 78 49760
+ 5 49761
+ 95 49762
+ 77 48453
+ 17 49764
+ 98 49765
= 49766 1
+ 95 49761
+ 5 49768
+ 98 49764
+ 17 49770
= 49771 25
= 49770 1
+ 95 49760
+ 78 49774
+ 98 48453
+ 77 49776
= 49777 259
spec 47713 47512 47714
refl 49775
law 49780
subst 49778 49774 49252 49779 49781
spec 47721 49760 47722
subst 49773 49775 49367 49782 49783
refl 49769
law 49785
subst 49772 49768 49367 49784 49786
spec 47730 49761 47731
subst 49767 49769 49368 49787 49788
+ 47512 47028
+ 95 49790
+ 47225 48076
+ 98 49792
= 49793 5854
= 49792 1
+ 103 48122
+ 101 48126
= 49797 1
+ 103 48121
+ 5 49799
+ 101 48125
+ 17 49801
= 49802 25
= 49801 1
+ 103 48120
+ 78 49805
+ 101 48124
+ 77 49807
= 49808 259
spec 47359 144 47360
refl 49806
law 49811
subst 49809 49805 49760 49810 49812
spec 48105 48120 48106
subst 49804 49806 49761 49813 49814
refl 49800
law 49816
subst 49803 49799 49761 49815 49817
spec 47368 48121 47369
subst 49798 49800 49762 49818 49819
+ 103 48151
+ 101 48153
= 49822 119
refl 49821
law 49824
subst 49823 48151 48122 48182 49825
+ 47225 1
+ 101 5766
= 49827 49828
spec 46950 144 46951
spec 49829 47028 49830
subst 49795 49821 49796 49826 49831
subst 49795 49796 49762 49820 49832
refl 49791
law 49834
subst 49794 49790 49762 49833 49835
+ 48595 1
+ 98 49827
= 49837 49838
spec 46978 47512 46979
spec 49839 47028 49840
subst 49759 49791 49763 49836 49841
subst 49759 49763 49368 49789 49842
+ 49251 348
+ 48595 46476
= 49845 49837
refl 49844
law 49847
subst 49846 348 47028 48216 49848
= 48576 48220
= 359 1
+ 47512 95
= 49021 1
+ 103 47378
spec 47351 144 47352
+ 103 47433
= 49026 119
refl 49856
law 49858
subst 49857 47433 47378 47441 49859
spec 49829 95 49830
subst 49853 49856 49854 49860 49861
subst 49853 49854 49251 49855 49862
+ 1 98
= 359 49864
refl 346
law 49866
subst 49865 345 47512 47545 49867
subst 49851 49852 49251 49863 49868
refl 349
law 49870
subst 49850 346 49251 49869 49871
subst 49756 49844 49757 49849 49872
subst 49756 49757 49368 49843 49873
refl 49753
law 49875
subst 49755 349 49368 49874 49876
+ 1 48576
= 48577 49878
= 48575 1
+ 97 146
+ 101 49881
+ 98 49882
+ 77 49883
+ 17 94
+ 1 49885
+ 49884 49886
+ 94 141
+ 97 49888
+ 103 49889
+ 75 49890
+ 5 47586
+ 49891 49892
= 49893 1
+ 17 49363
+ 1 49895
+ 77 49896
+ 78 49372
+ 5 49898
+ 75 49899
= 49900 1
+ 77 49895
+ 1 49902
+ 75 49898
+ 5 49904
= 49905 8
+ 75 81
= 49907 45606
spec 47672 17 47673
spec 49908 49363 49909
refl 49903
law 49911
subst 49906 49902 49365 49910 49912
spec 47672 1 47673
spec 45693 49895 49914
subst 49901 49903 49366 49913 49915
+ 49883 49886
+ 77 49917
+ 49890 49892
+ 75 49919
= 49920 83
= 49919 1
+ 17 49362
+ 1 49923
+ 98 49924
+ 78 49371
+ 5 49926
+ 103 49927
= 49928 1
+ 98 49923
+ 1 49930
+ 103 49926
+ 5 49932
= 49933 8
spec 46720 49362 46721
refl 49931
law 49936
subst 49934 49930 49895 49935 49937
spec 46659 49923 46727
subst 49929 49931 49896 49938 49939
+ 49882 49886
+ 98 49941
+ 49889 49892
+ 103 49943
= 49944 1690
= 49943 1
+ 17 49361
+ 1 49947
+ 101 49948
+ 78 49370
+ 5 49950
+ 97 49951
= 49952 1
+ 101 49947
+ 1 49954
+ 97 49950
+ 5 49956
= 49957 8
spec 47063 49361 47064
refl 49955
law 49960
subst 49958 49954 49923 49959 49961
spec 46761 49947 47070
subst 49953 49955 49924 49962 49963
+ 49881 49886
+ 101 49965
+ 49888 49892
+ 97 49967
= 49968 5763
= 49967 1
+ 1 48440
+ 97 49971
+ 5 48443
+ 94 49973
= 49974 1
+ 97 48440
+ 1 49976
+ 94 48443
+ 5 49978
= 49979 8
spec 46839 46510 46840
refl 49977
law 49982
subst 49980 49976 49947 49981 49983
spec 46848 48440 46849
subst 49975 49977 49948 49984 49985
+ 146 49886
+ 97 49987
+ 141 49892
+ 94 49989
= 49990 5742
= 49989 1
+ 146 49885
+ 1 49993
+ 141 47586
+ 5 49995
= 49996 8
= 49995 1
+ 17 379
+ 78 46471
= 50000 81
refl 49999
law 50002
subst 50001 379 46510 47245 50003
spec 47147 94 47154
subst 49998 49999 48440 50004 50005
refl 49994
law 50007
subst 49997 49993 48440 50006 50008
spec 46886 49885 47160
subst 49992 49994 49971 50009 50010
refl 49988
law 50012
subst 49991 49987 49971 50011 50013
+ 49888 1
= 50015 47964
spec 46935 146 46936
spec 50016 49886 50017
subst 49970 49988 49972 50014 50018
subst 49970 49972 49948 49986 50019
refl 49966
law 50021
subst 49969 49965 49948 50020 50022
+ 49889 1
+ 97 50015
= 50024 50025
spec 47185 49881 47186
spec 50026 49886 50027
subst 49946 49966 49949 50023 50028
subst 49946 49949 49924 49964 50029
refl 49942
law 50031
subst 49945 49941 49924 50030 50032
+ 49890 1
+ 103 50024
= 50034 50035
spec 46964 49882 46965
spec 50036 49886 50037
subst 49922 49942 49925 50033 50038
subst 49922 49925 49896 49940 50039
refl 49918
law 50041
subst 49921 49917 49896 50040 50042
+ 49891 1
+ 75 50034
= 50044 50045
spec 48045 49883 48046
spec 50046 49886 50047
subst 49894 49918 49897 50043 50048
subst 49894 49897 49366 49916 50049
+ 49884 343
+ 49891 48574
= 50052 50044
= 48574 1
+ 5725 94
+ 49226 1
= 50056 46531
spec 22 17 48067
spec 50057 94 50058
+ 1 144
= 48574 50060
spec 43085 1 43086
refl 343
law 50063
subst 50061 25 5725 50062 50064
subst 50054 50055 49886 50059 50065
refl 50051
law 50067
subst 50053 343 49886 50066 50068
+ 1 48574
= 48575 50070
= 48573 1
+ 77 49247
+ 49881 50073
+ 103 97
+ 75 50075
+ 49888 50076
= 50077 1
+ 97 48596
+ 94 48605
= 50080 1
+ 97 48595
+ 77 50082
+ 94 48604
+ 75 50084
= 50085 83
= 50084 1
+ 97 47225
+ 98 50088
+ 94 48455
+ 103 50090
= 50091 1690
spec 46817 146 46823
refl 50089
law 50094
subst 50092 50088 49882 50093 50095
spec 47532 47225 47533
subst 50087 50089 49883 50096 50097
refl 50083
law 50099
subst 50086 50082 49883 50098 50100
spec 46830 48595 46831
subst 50081 50083 49884 50101 50102
+ 146 50073
+ 97 50104
+ 141 50076
+ 94 50106
= 50107 5742
= 50106 1
+ 77 49284
+ 141 50075
+ 75 50111
= 50112 83
= 50111 1
+ 103 47233
= 50115 1690
refl 49289
law 50117
subst 50116 358 47225 47236 50118
+ 141 1690
+ 103 5780
= 50120 50121
spec 47152 98 47153
spec 50122 101 50123
subst 50114 49289 48595 50119 50124
refl 50110
law 50126
subst 50113 49284 48595 50125 50127
spec 48386 49247 48387
subst 50109 50110 48596 50128 50129
refl 50105
law 50131
subst 50108 50104 48596 50130 50132
spec 50016 50073 50017
subst 50078 50105 50079 50133 50134
subst 50078 50079 49884 50103 50135
+ 49881 341
+ 49888 48572
= 50138 50015
= 48572 1
+ 49247 77
+ 50075 75
= 50142 1
+ 77 101
+ 98 50144
spec 46707 101 46713
+ 98 102
+ 97 75
+ 103 50148
= 50149 1690
spec 48508 77 48509
refl 50147
law 50152
subst 50150 102 50144 50151 50153
+ 50075 1
= 50155 48311
spec 46964 101 46965
spec 50156 77 50157
subst 50143 50147 50145 50154 50158
subst 50143 50145 50073 50146 50159
= 48572 241
spec 48508 98 48509
refl 341
law 50163
subst 50161 340 49247 50162 50164
subst 50140 50141 50073 50160 50165
refl 50137
law 50167
subst 50139 341 50073 50166 50168
+ 1 48572
= 48573 50170
spec 47139 97 47140
refl 342
law 50173
subst 50171 339 49881 50172 50174
subst 50072 50137 50074 50169 50175
subst 50072 50074 49884 50136 50176
refl 344
law 50178
subst 50071 342 49884 50177 50179
subst 49880 50051 49887 50069 50180
subst 49880 49887 49366 50050 50181
refl 350
law 50183
subst 49879 344 49366 50182 50184
subst 48578 49753 49369 49877 50185
subst 48578 49369 46492 49752 50186
subst 48578 46492 363 49360 50187
gen 50188
gen 50189
gen 50190
gen 50191
gen 50192
gen 50193
gen 50194
gen 50195
gen 50196
gen 50197
gen 50198
gen 50199
gen 50200
gen 50201
mp 378 48570 50202
intro 50203
= 1717 1
refl 81
law 50206
= 1 84
subst 50208 81 18 1796 50207
subst 50205 81 81 50207 50209
refl 18
law 50211
subst 50205 18 81 50210 50212
intro 50213
gen 50214
gen 50215
gen 50216
gen 50217
mp 338 50204 50218
intro 50219
+ 352 78
* 50221 17
+ 302 77
* 50223 5
+ 50222 50224
+ 8033 7243
+ 50226 17644
+ 50225 50227
= 50228 1
+ 7278 8014
+ 7250 50230
+ 7249 50231
+ 17640 50232
+ 17898 50233
+ 7606 50234
+ 7578 50235
+ 7248 50236
+ 7247 50237
+ 17701 50238
+ 17639 50239
* 50223 17
* 50221 5
+ 50241 50242
+ 8008 7266
+ 50244 17625
+ 50243 50245
= 1 50246
= 50246 1
+ 7249 7278
+ 17640 50249
+ 7606 50250
+ 7248 50251
+ 17639 50252
+ 7250 8014
+ 17898 50254
+ 7578 50255
+ 7247 50256
+ 17701 50257
+ 50253 50258
+ 7279 7252
+ 8015 50260
+ 802 50261
+ 7278 50262
+ 17640 50263
+ 7251 816
+ 17905 50265
+ 8014 50266
+ 7250 50267
+ 7249 50268
+ 50264 50269
= 50270 1
+ 50252 50258
+ 17639 50272
+ 50263 50269
+ 17640 50274
= 50275 17655
= 50274 1
+ 7247 50236
+ 17701 50278
+ 7248 50279
+ 7252 816
+ 7251 50281
+ 7279 50282
+ 8015 50283
+ 17905 50284
+ 802 50285
+ 8014 50286
+ 7250 50287
+ 7249 50288
+ 7278 50289
= 50290 1
+ 7248 50278
+ 17701 50292
+ 7278 50288
+ 7249 50294
= 50295 17918
spec 7295 50236 7302
refl 50293
law 50298
subst 50296 50292 50238 50297 50299
+ 7278 17918
+ 7249 7293
= 50301 50302
spec 7300 17701 7301
spec 50303 50278 50304
subst 50291 50293 50239 50300 50305
+ 50251 50258
+ 7248 50307
+ 50262 50269
+ 7278 50309
= 50310 7293
= 50309 1
+ 7578 50234
+ 7247 50313
+ 17701 50314
+ 7606 50315
+ 8014 50285
+ 7250 50317
+ 7249 50318
+ 802 50319
= 50320 1
+ 7606 50314
+ 17701 50322
+ 802 50318
+ 7249 50324
= 50325 17918
= 50324 1
+ 7606 50313
+ 7247 50328
+ 802 50317
+ 7250 50330
= 50331 7291
spec 8887 50234 8888
refl 50329
law 50334
subst 50332 50328 50236 50333 50335
spec 8436 50313 8442
subst 50327 50329 50278 50336 50337
refl 50323
law 50339
subst 50326 50322 50278 50338 50340
+ 802 17918
+ 7249 8112
= 50342 50343
spec 8440 17701 8441
spec 50344 50314 50345
subst 50321 50323 50279 50341 50346
+ 50250 50258
+ 7606 50348
+ 50261 50269
+ 802 50350
= 50351 8112
= 50350 1
+ 17898 50232
+ 7578 50354
+ 7247 50355
+ 17701 50356
+ 17640 50357
+ 17905 50283
+ 8014 50359
+ 7250 50360
+ 7249 50361
+ 8015 50362
= 50363 1
+ 17640 50356
+ 17701 50365
+ 8015 50361
+ 7249 50367
= 50368 17918
= 50367 1
+ 17640 50355
+ 7247 50371
+ 8015 50360
+ 7250 50373
= 50374 7291
= 50373 1
+ 17640 50354
+ 7578 50377
+ 8015 50359
+ 8014 50379
= 50380 8077
+ 8015 17921
+ 17905 17693
= 50382 50383
spec 17751 17898 17752
spec 50384 50232 50385
refl 50378
law 50387
subst 50381 50377 50234 50386 50388
+ 8015 8077
+ 8014 17693
= 50390 50391
spec 17751 7578 17752
spec 50392 50354 50393
subst 50376 50378 50313 50389 50394
refl 50372
law 50396
subst 50375 50371 50313 50395 50397
+ 8015 7291
+ 7250 17693
= 50399 50400
spec 17751 7247 17752
spec 50401 50355 50402
subst 50370 50372 50314 50398 50403
refl 50366
law 50405
subst 50369 50365 50314 50404 50406
+ 8015 17918
+ 7249 17693
= 50408 50409
spec 17751 17701 17752
spec 50410 50356 50411
subst 50364 50366 50315 50407 50412
+ 50249 50258
+ 17640 50414
+ 50260 50269
+ 8015 50416
= 50417 17693
= 50416 1
+ 17898 50231
+ 7578 50420
+ 7247 50421
+ 17701 50422
+ 7249 50423
+ 17905 50282
+ 8014 50425
+ 7250 50426
+ 7249 50427
+ 7279 50428
= 50429 1
+ 7249 50422
+ 17701 50431
+ 7279 50427
+ 7249 50433
= 50434 17918
= 50433 1
+ 7249 50421
+ 7247 50437
+ 7279 50426
+ 7250 50439
= 50440 7291
= 50439 1
+ 7249 50420
+ 7578 50443
+ 7279 50425
+ 8014 50445
= 50446 8077
+ 7279 17921
+ 17905 7313
= 50448 50449
spec 7320 17898 7321
spec 50450 50231 50451
refl 50444
law 50453
subst 50447 50443 50354 50452 50454
+ 7279 8077
+ 8014 7313
= 50456 50457
spec 7320 7578 7321
spec 50458 50420 50459
subst 50442 50444 50355 50455 50460
refl 50438
law 50462
subst 50441 50437 50355 50461 50463
spec 7315 50421 7322
subst 50436 50438 50356 50464 50465
refl 50432
law 50467
subst 50435 50431 50356 50466 50468
+ 7279 17918
+ 7249 7313
= 50470 50471
spec 7320 17701 7321
spec 50472 50422 50473
subst 50430 50432 50357 50469 50474
+ 7278 50258
+ 7249 50476
+ 7252 50269
+ 7279 50478
= 50479 7313
= 50478 1
+ 7278 50257
+ 17701 50482
+ 7252 50268
+ 7249 50484
= 50485 17918
= 50484 1
+ 7278 50256
+ 7247 50488
+ 7252 50267
+ 7250 50490
= 50491 7291
= 50490 1
+ 7278 50255
+ 7578 50494
+ 7252 50266
+ 8014 50496
= 50497 8077
= 50496 1
+ 7278 50254
+ 17898 50500
+ 7252 50265
+ 17905 50502
= 50503 17921
spec 8464 8014 8470
refl 50501
law 50506
subst 50504 50500 50231 50505 50507
+ 7252 17921
+ 17905 7297
= 50509 50510
spec 8468 17898 8469
spec 50511 50254 50512
subst 50499 50501 50420 50508 50513
refl 50495
law 50515
subst 50498 50494 50420 50514 50516
spec 8976 50255 8977
subst 50493 50495 50421 50517 50518
refl 50489
law 50520
subst 50492 50488 50421 50519 50521
spec 8477 50256 8478
subst 50487 50489 50422 50522 50523
refl 50483
law 50525
subst 50486 50482 50422 50524 50526
+ 7252 17918
+ 7249 7297
= 50528 50529
spec 8468 17701 8469
spec 50530 50257 50531
subst 50481 50483 50423 50527 50532
refl 50477
law 50534
subst 50480 50476 50423 50533 50535
+ 50260 1
= 50537 8967
spec 7451 7278 7452
spec 50538 50258 50539
subst 50419 50477 50424 50536 50540
subst 50419 50424 50357 50475 50541
refl 50415
law 50543
subst 50418 50414 50357 50542 50544
+ 50261 1
+ 8015 50537
= 50546 50547
spec 17788 50249 17789
spec 50548 50258 50549
subst 50353 50415 50358 50545 50550
subst 50353 50358 50315 50413 50551
refl 50349
law 50553
subst 50352 50348 50315 50552 50554
+ 50262 1
+ 802 50546
= 50556 50557
spec 8589 50250 8590
spec 50558 50258 50559
subst 50312 50349 50316 50555 50560
subst 50312 50316 50279 50347 50561
refl 50308
law 50563
subst 50311 50307 50279 50562 50564
+ 50263 1
+ 7278 50556
= 50566 50567
spec 7466 50251 7467
spec 50568 50258 50569
subst 50277 50308 50280 50565 50570
subst 50277 50280 50239 50306 50571
refl 50273
law 50573
subst 50276 50272 50239 50572 50574
+ 50264 1
+ 17640 50566
= 50576 50577
+ 8015 5
+ 50579 1
+ 8015 8
= 50580 50581
all 50582
spec 23 17639 1796
spec 50583 50252 50584
spec 50578 50258 50585
subst 50271 50273 50240 50575 50586
+ 50253 322
+ 50264 50245
= 50589 50576
= 50245 1
+ 7578 50254
+ 7247 50592
+ 50593 18038
+ 8014 50265
+ 7250 50595
+ 50596 18040
= 50597 1
+ 17701 50256
+ 7247 50599
spec 18047 50256 18052
+ 50592 18038
+ 7247 50602
+ 50595 18040
+ 7250 50604
= 50605 7291
= 50604 1
+ 17701 50255
+ 7578 50608
+ 8014 17918
+ 7249 8077
= 50610 50611
spec 8084 17701 8085
spec 50612 50255 50613
+ 50254 18038
+ 7578 50615
+ 50265 18040
+ 8014 50617
= 50618 8077
= 50617 1
+ 17898 8014
+ 17701 50621
+ 7250 50622
+ 17905 816
+ 7249 50624
+ 7251 50625
= 50626 1
+ 7250 50621
+ 17701 50628
+ 7251 50624
+ 7249 50630
= 50631 17918
+ 7251 17921
= 50633 17963
spec 7761 17898 7762
spec 50634 8014 50635
refl 50629
law 50637
subst 50632 50628 50255 50636 50638
spec 17955 50621 17956
subst 50627 50629 50608 50639 50640
+ 8014 18038
+ 7250 50642
+ 816 18040
+ 7251 50644
= 50645 7344
= 50644 1
+ 8014 17898
+ 17701 50648
+ 816 17905
+ 7249 50650
= 50651 17918
spec 9222 17898 9223
refl 50649
law 50654
subst 50652 50648 50621 50653 50655
+ 816 17918
+ 7249 8081
= 50657 50658
spec 8163 17701 8164
spec 50659 17898 50660
subst 50647 50649 50622 50656 50661
refl 50643
law 50663
subst 50646 50642 50622 50662 50664
+ 50265 1
= 50666 8171
spec 7878 8014 7879
spec 50667 18038 50668
subst 50620 50643 50623 50665 50669
subst 50620 50623 50608 50641 50670
refl 50616
law 50672
subst 50619 50615 50608 50671 50673
+ 50595 1
+ 8014 50666
= 50675 50676
spec 8407 50254 8408
spec 50677 18038 50678
subst 50607 50616 50609 50674 50679
subst 50607 50609 50599 50614 50680
refl 50603
law 50682
subst 50606 50602 50599 50681 50683
+ 50596 1
+ 7250 50675
= 50685 50686
spec 7894 50592 7895
spec 50687 18038 50688
subst 50598 50603 50600 50684 50689
subst 50598 50600 50258 50601 50690
+ 50593 292
+ 50596 17625
= 50693 50685
refl 50692
law 50695
subst 50694 292 18038 18098 50696
= 50245 18102
= 50244 1
+ 8801 7476
+ 8803 7478
= 50701 1
+ 7247 50254
+ 7578 50703
spec 8079 50254 8086
+ 8014 7476
+ 7578 50706
+ 816 7478
+ 8014 50708
= 50709 8077
= 50708 1
+ 8014 7250
+ 7247 50712
+ 816 7251
+ 7250 50714
= 50715 7291
spec 9222 7250 9223
refl 50713
law 50718
subst 50716 50712 50254 50717 50719
spec 8190 7250 8191
subst 50711 50713 50703 50720 50721
refl 50707
law 50723
subst 50710 50706 50703 50722 50724
spec 8806 7476 8807
subst 50702 50707 50704 50725 50726
subst 50702 50704 50593 50705 50727
+ 8801 290
+ 8803 7266
= 50730 8804
refl 50729
law 50732
subst 50731 290 7476 7586 50733
= 50244 7590
refl 321
law 50736
subst 50735 320 8801 9237 50737
subst 50699 50729 50700 50734 50738
subst 50699 50700 50593 50728 50739
refl 322
law 50741
subst 50698 321 50593 50740 50742
subst 50591 50692 50594 50697 50743
subst 50591 50594 50258 50691 50744
refl 50588
law 50746
subst 50590 322 50258 50745 50747
+ 1 50245
= 50246 50749
= 50243 1
+ 7248 7606
+ 17639 50752
+ 50250 50753
+ 7278 802
+ 17640 50755
+ 50261 50756
= 50757 1
+ 7606 50249
+ 7248 50759
+ 17639 50760
+ 17640 50761
+ 802 50260
+ 7278 50763
+ 17640 50764
+ 8015 50765
= 50766 1
+ 17640 50760
+ 17639 50768
+ 8015 50764
+ 17640 50770
= 50771 17655
= 50770 1
+ 17640 50759
+ 7248 50774
+ 8015 50763
+ 7278 50776
= 50777 7293
+ 8015 8112
+ 802 17693
= 50779 50780
spec 17751 7606 17752
spec 50781 50249 50782
refl 50775
law 50784
subst 50778 50774 50251 50783 50785
spec 17747 50759 17753
subst 50773 50775 50252 50786 50787
refl 50769
law 50789
subst 50772 50768 50252 50788 50790
spec 17760 50760 17761
subst 50767 50769 50253 50791 50792
+ 50249 50753
+ 17640 50794
+ 50260 50756
+ 8015 50796
= 50797 17693
= 50796 1
+ 7248 8603
+ 17639 50800
+ 7249 50801
+ 7278 8605
+ 17640 50803
+ 7279 50804
= 50805 1
+ 7249 50800
+ 17639 50807
+ 7279 50803
+ 17640 50809
= 50810 17655
= 50809 1
+ 7249 8603
+ 7248 50813
+ 7279 8605
+ 7278 50815
= 50816 7293
spec 8115 7278 8116
refl 50814
law 50819
subst 50817 50813 50759 50818 50820
+ 7279 7293
= 50822 17556
spec 7320 7248 7321
spec 50823 8603 50824
subst 50812 50814 50760 50821 50825
refl 50808
law 50827
subst 50811 50807 50760 50826 50828
spec 17678 50800 17679
subst 50806 50808 50761 50829 50830
+ 7278 50753
+ 7249 50832
+ 7252 50756
+ 7279 50834
= 50835 7313
= 50834 1
+ 7278 50752
+ 17639 50838
+ 7252 50755
+ 17640 50840
= 50841 17655
= 50840 1
+ 7248 8638
+ 7252 802
+ 7278 50845
= 50846 7293
refl 50844
law 50848
subst 50847 8638 8603 8642 50849
spec 8985 7606 8986
subst 50843 50844 50800 50850 50851
refl 50839
law 50853
subst 50842 50838 50800 50852 50854
+ 7252 17655
+ 17640 7297
= 50856 50857
spec 8468 17639 8469
spec 50858 50752 50859
subst 50837 50839 50801 50855 50860
refl 50833
law 50862
subst 50836 50832 50801 50861 50863
spec 50538 50753 50539
subst 50799 50833 50802 50864 50865
subst 50799 50802 50761 50831 50866
refl 50795
law 50868
subst 50798 50794 50761 50867 50869
spec 50548 50753 50549
subst 50758 50795 50762 50870 50871
subst 50758 50762 50253 50793 50872
+ 50250 316
+ 50261 50242
= 50875 50546
= 50242 1
+ 75 98
+ 17 50878
* 50879 1
+ 78 49244
* 50881 5
= 50882 1
* 50878 1
+ 57 50884
* 49244 5
+ 281 50886
= 50887 1
+ 17639 50884
+ 17640 50886
= 50890 17655
= 50886 1
+ 279 310
+ 309 663
= 50894 1
+ 7248 310
+ 7278 663
= 50897 7293
refl 50896
law 50899
subst 50898 310 7606 8646 50900
= 50894 8650
refl 50893
law 50903
subst 50902 279 7248 7697 50904
subst 50895 50896 50752 50901 50905
* 49244 1
+ 319 649
= 50907 50908
* 6780 1
+ 310 46
= 50910 50911
all 50912
spec 67 75 1796
spec 50913 98 50914
spec 50909 1 50915
subst 50892 50893 50752 50906 50916
refl 50889
law 50918
subst 50891 50884 50752 50917 50919
+ 1 50886
= 50887 50921
refl 50885
law 50923
subst 50922 57 17639 17704 50924
subst 50888 50889 50753 50920 50925
* 50881 1
+ 291 50907
= 50927 50928
spec 17822 50878 17823
spec 50929 1 50930
subst 50883 50885 50753 50926 50931
= 50242 51
= 50221 1
+ 50878 17
+ 49244 78
= 50936 1
+ 75 238
spec 46615 98 46616
+ 75 110
+ 103 78
+ 95 50941
= 50942 5847
spec 7138 17 7139
refl 50940
law 50945
subst 50943 110 238 50944 50946
+ 49244 1
= 50948 47309
spec 46992 98 46993
spec 50949 17 50950
subst 50937 50940 50938 50947 50951
subst 50937 50938 50879 50939 50952
= 50221 230
spec 7138 75 7139
refl 303
law 50956
subst 50954 302 50878 50955 50957
subst 50934 50935 50879 50953 50958
refl 316
law 50960
subst 50933 303 50879 50959 50961
subst 50877 50880 50753 50932 50962
refl 50874
law 50964
subst 50876 316 50753 50963 50965
+ 1 50242
= 50243 50967
= 50241 1
+ 78 45634
* 50970 5
+ 77 50878
* 50972 17
= 50973 1
* 45634 5
+ 281 50975
* 50878 17
+ 450 50977
= 50978 1
+ 17640 50975
+ 8015 50977
= 50981 17693
= 50977 1
+ 278 309
+ 454 423
= 50985 1
+ 7249 309
+ 7279 423
= 50988 7313
refl 50987
law 50990
subst 50989 309 7278 8652 50991
= 50985 9290
refl 50984
law 50994
subst 50993 278 7249 7691 50995
subst 50986 50987 50249 50992 50996
= 50884 50893
* 5855 1
+ 319 46
= 50999 51000
all 51001
spec 67 77 1796
spec 51002 95 51003
spec 50998 5 51004
subst 50983 50984 50249 50997 51005
refl 50980
law 51007
subst 50982 50975 50249 51006 51008
+ 1 50977
= 50978 51010
refl 50976
law 51012
subst 51011 281 17640 17712 51013
subst 50979 50980 50250 51009 51014
* 50972 1
+ 289 50884
= 51016 51017
spec 17863 45634 17864
spec 51018 5 51019
subst 50974 50976 50250 51015 51020
= 50241 17639
= 50223 1
+ 45634 78
+ 50878 77
= 51025 1
+ 77 237
spec 47671 95 47674
+ 77 111
+ 75 255
= 51030 83
= 5854 49864
spec 15 95 1796
spec 51032 78 51033
refl 51029
law 51035
subst 51031 111 237 51034 51036
+ 50878 1
= 51038 46655
spec 48045 95 48046
spec 51039 78 51040
subst 51026 51029 51027 51037 51041
subst 51026 51027 50970 51028 51042
= 50223 383
spec 51032 77 51033
refl 306
law 51046
subst 51044 305 45634 51045 51047
subst 51023 51024 50970 51043 51048
refl 315
law 51050
subst 51022 306 50970 51049 51051
subst 50969 50971 50250 51021 51052
refl 317
law 51054
subst 50968 315 50250 51053 51055
subst 50751 50874 50754 50966 51056
subst 50751 50754 50253 50873 51057
refl 323
law 51059
subst 50750 317 50253 51058 51060
subst 50248 50588 50259 50748 51061
subst 50248 50259 50240 50587 51062
subst 50247 323 50240 51063 51060
+ 50258 50253
+ 50269 50264
= 51066 1
+ 17639 50238
+ 17701 51068
+ 7249 17655
+ 17640 17918
= 51070 51071
+ 7279 8
+ 5 7313
= 51073 51074
all 51075
spec 34 17701 1796
spec 51076 17639 51077
spec 51072 50238 51078
+ 50257 50253
+ 17701 51080
+ 50268 50264
+ 7249 51082
= 51083 17918
= 51082 1
+ 17639 50237
+ 7247 51086
+ 7250 17655
+ 17640 7291
= 51088 51089
spec 18050 17639 18051
spec 51090 50237 51091
+ 50256 50253
+ 7247 51093
+ 50267 50264
+ 7250 51095
= 51096 7291
= 51095 1
+ 7248 50235
+ 17639 51099
+ 7578 51100
+ 7278 50286
+ 17640 51102
+ 8014 51103
= 51104 1
+ 7578 51099
+ 17639 51106
+ 8014 51102
+ 17640 51108
= 51109 17655
spec 8683 50235 8684
refl 51107
law 51112
subst 51110 51106 50237 51111 51113
+ 8014 17655
+ 17640 8077
= 51115 51116
spec 8084 17639 8085
spec 51117 51099 51118
subst 51105 51107 51086 51114 51119
+ 50255 50253
+ 7578 51121
+ 50266 50264
+ 8014 51123
= 51124 8077
= 51123 1
+ 7606 50233
+ 7248 51127
+ 17639 51128
+ 17898 51129
+ 802 50284
+ 7278 51131
+ 17640 51132
+ 17905 51133
= 51134 1
+ 17898 51128
+ 17639 51136
+ 17905 51132
+ 17640 51138
= 51139 17655
= 51138 1
+ 17898 51127
+ 7248 51142
+ 17905 51131
+ 7278 51144
= 51145 7293
+ 17905 8112
+ 802 17921
= 51147 51148
spec 17928 7606 17929
spec 51149 50233 51150
refl 51143
law 51152
subst 51146 51142 50235 51151 51153
+ 17905 7293
+ 7278 17921
= 51155 51156
spec 17928 7248 17929
spec 51157 51127 51158
subst 51141 51143 51099 51154 51159
refl 51137
law 51161
subst 51140 51136 51099 51160 51162
+ 17905 17655
+ 17640 17921
= 51164 51165
spec 17928 17639 17929
spec 51166 51128 51167
subst 51135 51137 51100 51163 51168
+ 50254 50253
+ 17898 51170
+ 50265 50264
+ 17905 51172
= 51173 17921
= 51172 1
+ 7249 50230
+ 17640 51176
+ 7606 51177
+ 7248 51178
+ 17639 51179
+ 7250 51180
+ 7279 50281
+ 8015 51182
+ 802 51183
+ 7278 51184
+ 17640 51185
+ 7251 51186
= 51187 1
+ 7250 51179
+ 17639 51189
+ 7251 51185
+ 17640 51191
= 51192 17655
= 51191 1
+ 7250 51178
+ 7248 51195
+ 7251 51184
+ 7278 51197
= 51198 7293
= 51197 1
+ 7250 51177
+ 7606 51201
+ 7251 51183
+ 802 51203
= 51204 8112
= 51203 1
+ 7250 51176
+ 17640 51207
+ 7251 51182
+ 8015 51209
= 51210 17693
spec 7757 50230 7763
refl 51208
law 51213
subst 51211 51207 50232 51212 51214
+ 7251 17693
+ 8015 7344
= 51216 51217
spec 7761 17640 7762
spec 51218 51176 51219
subst 51206 51208 50233 51215 51220
refl 51202
law 51222
subst 51205 51201 50233 51221 51223
+ 7251 8112
+ 802 7344
= 51225 51226
spec 7761 7606 7762
spec 51227 51177 51228
subst 51200 51202 51127 51224 51229
refl 51196
law 51231
subst 51199 51195 51127 51230 51232
spec 7770 51178 7771
subst 51194 51196 51128 51233 51234
refl 51190
law 51236
subst 51193 51189 51128 51235 51237
+ 7251 17655
+ 17640 7344
= 51239 51240
spec 7761 17639 7762
spec 51241 51179 51242
subst 51188 51190 51129 51238 51243
+ 8014 50253
+ 7250 51245
+ 816 50264
+ 7251 51247
= 51248 7344
= 51247 1
+ 8014 50252
+ 17639 51251
+ 816 50263
+ 17640 51253
= 51254 17655
= 51253 1
+ 8014 50251
+ 7248 51257
+ 816 50262
+ 7278 51259
= 51260 7293
= 51259 1
+ 8014 50250
+ 7606 51263
+ 816 50261
+ 802 51265
= 51266 8112
= 51265 1
+ 8014 50249
+ 17640 51269
+ 816 50260
+ 8015 51271
= 51272 17693
= 51271 1
+ 8014 7278
+ 7249 51275
+ 816 7252
+ 7279 51277
= 51278 7313
spec 9222 7278 9223
refl 51276
law 51281
subst 51279 51275 50230 51280 51282
spec 8706 7278 8707
subst 51274 51276 51176 51283 51284
refl 51270
law 51286
subst 51273 51269 51176 51285 51287
+ 816 17693
+ 8015 8081
= 51289 51290
spec 8163 17640 8164
spec 51291 50249 51292
subst 51268 51270 51177 51288 51293
refl 51264
law 51295
subst 51267 51263 51177 51294 51296
spec 8181 50250 8182
subst 51262 51264 51178 51297 51298
refl 51258
law 51300
subst 51261 51257 51178 51299 51301
spec 8714 50251 8715
subst 51256 51258 51179 51302 51303
refl 51252
law 51305
subst 51255 51251 51179 51304 51306
+ 816 17655
+ 17640 8081
= 51308 51309
spec 8163 17639 8164
spec 51310 50252 51311
subst 51250 51252 51180 51307 51312
refl 51246
law 51314
subst 51249 51245 51180 51313 51315
spec 50667 50253 50668
subst 51175 51246 51181 51316 51317
subst 51175 51181 51129 51244 51318
refl 51171
law 51320
subst 51174 51170 51129 51319 51321
+ 50266 1
+ 17905 50666
= 51323 51324
spec 17968 50254 17969
spec 51325 50253 51326
subst 51126 51171 51130 51322 51327
subst 51126 51130 51100 51169 51328
refl 51122
law 51330
subst 51125 51121 51100 51329 51331
+ 50267 1
+ 8014 51323
= 51333 51334
spec 8407 50255 8408
spec 51335 50253 51336
subst 51098 51122 51101 51332 51337
subst 51098 51101 51086 51120 51338
refl 51094
law 51340
subst 51097 51093 51086 51339 51341
+ 50268 1
+ 7250 51333
= 51343 51344
spec 7894 50256 7895
spec 51345 50253 51346
subst 51085 51094 51087 51342 51347
subst 51085 51087 51068 51092 51348
refl 51081
law 51350
subst 51084 51080 51068 51349 51351
+ 50269 1
+ 7249 51343
= 51353 51354
+ 7279 5
+ 51356 1
= 51357 51073
all 51358
spec 23 17701 1796
spec 51359 50257 51360
spec 51355 50253 51361
subst 51067 51081 51069 51352 51362
subst 51067 51069 50240 51079 51363
+ 50258 313
+ 50269 50227
= 51366 51353
= 50227 1
+ 50760 17648
+ 50764 17650
= 51370 1
+ 17639 50251
+ 7248 51372
spec 17658 50251 17659
+ 50759 17648
+ 7248 51375
+ 50763 17650
+ 7278 51377
= 51378 7293
= 51377 1
+ 17639 50250
+ 7606 51381
+ 802 17655
+ 17640 8112
= 51383 51384
spec 8440 17639 8441
spec 51385 50250 51386
+ 50249 17648
+ 7606 51388
+ 50260 17650
+ 802 51390
= 51391 8112
= 51390 1
+ 17639 17732
+ 7249 51394
+ 8015 7252
+ 17640 51396
+ 7279 51397
= 51398 1
+ 7249 17732
+ 17639 51400
+ 7279 51396
+ 17640 51402
= 51403 17655
+ 7279 17693
= 51405 17783
spec 7320 17640 7321
spec 51406 7278 51407
refl 51401
law 51409
subst 51404 51400 50250 51408 51410
spec 17678 17732 17679
subst 51399 51401 51381 51411 51412
+ 7278 17648
+ 7249 51414
+ 7252 17650
+ 7279 51416
= 51417 7313
= 51416 1
+ 7278 17640
+ 17639 51420
+ 7252 8015
+ 17640 51422
= 51423 17655
spec 8640 17640 8641
refl 51421
law 51426
subst 51424 51420 17732 51425 51427
spec 50858 17640 50859
subst 51419 51421 51394 51428 51429
refl 51415
law 51431
subst 51418 51414 51394 51430 51432
spec 50538 17648 50539
subst 51393 51415 51395 51433 51434
subst 51393 51395 51381 51413 51435
refl 51389
law 51437
subst 51392 51388 51381 51436 51438
+ 50763 1
+ 802 50537
= 51440 51441
spec 8589 50249 8590
spec 51442 17648 51443
subst 51380 51389 51382 51439 51444
subst 51380 51382 51372 51387 51445
refl 51376
law 51447
subst 51379 51375 51372 51446 51448
+ 50764 1
+ 7278 51440
= 51450 51451
spec 7466 50759 7467
spec 51452 17648 51453
subst 51371 51376 51373 51449 51454
subst 51371 51373 50253 51374 51455
+ 50760 282
+ 50764 17644
= 51458 51450
refl 51457
law 51460
subst 51459 282 17648 17717 51461
= 50227 17721
= 50226 1
+ 8603 7626
+ 8605 7628
= 51466 1
+ 7248 50249
+ 7606 51468
spec 8895 50249 8896
+ 7278 7626
+ 7606 51471
+ 7252 7628
+ 802 51473
= 51474 8112
= 51473 1
+ 7278 7249
+ 7248 51477
+ 7252 7279
+ 7278 51479
= 51480 7293
spec 8640 7249 8641
refl 51478
law 51483
subst 51481 51477 50249 51482 51484
spec 8985 7249 8986
subst 51476 51478 51468 51485 51486
refl 51472
law 51488
subst 51475 51471 51468 51487 51489
spec 8608 7626 8609
subst 51467 51472 51469 51490 51491
subst 51467 51469 50760 51470 51492
+ 8603 280
+ 8605 7243
= 51495 8606
refl 51494
law 51497
subst 51496 280 7626 7924 51498
= 50226 7928
refl 312
law 51501
subst 51500 311 8603 8657 51502
subst 51464 51494 51465 51499 51503
subst 51464 51465 50760 51493 51504
refl 313
law 51506
subst 51463 312 50760 51505 51507
subst 51368 51457 51369 51462 51508
subst 51368 51369 50253 51456 51509
refl 51365
law 51511
subst 51367 313 50253 51510 51512
+ 1 50227
= 50228 51514
= 50225 1
+ 7247 7578
+ 17701 51517
+ 50255 51518
+ 7249 50254
+ 50266 51520
= 51521 1
+ 17701 50593
+ 17898 51523
+ 7249 50596
+ 17905 51525
= 51526 1
+ 17898 50593
+ 17701 51528
+ 17905 50596
+ 7249 51530
= 51531 17918
= 51530 1
+ 17898 50592
+ 7247 51534
+ 17905 50595
+ 7250 51536
= 51537 7291
+ 17905 8077
+ 8014 17921
= 51539 51540
spec 17928 7578 17929
spec 51541 50254 51542
refl 51535
law 51544
subst 51538 51534 50256 51543 51545
spec 17923 50592 17930
subst 51533 51535 50257 51546 51547
refl 51529
law 51549
subst 51532 51528 50257 51548 51550
spec 17937 50593 17938
subst 51527 51529 50258 51551 51552
+ 50254 51518
+ 17898 51554
+ 50265 51520
+ 17905 51556
= 51557 17921
= 51556 1
+ 7247 8801
+ 17701 51560
+ 7250 51561
+ 7250 8803
+ 7249 51563
+ 7251 51564
= 51565 1
+ 7250 51560
+ 17701 51567
+ 7251 51563
+ 7249 51569
= 51570 17918
= 51569 1
+ 7250 8801
+ 7247 51573
+ 7251 8803
+ 7250 51575
= 51576 7291
spec 8931 8014 8932
refl 51574
law 51579
subst 51577 51573 50592 51578 51580
+ 7251 7291
= 51582 17592
spec 7761 7247 7762
spec 51583 8801 51584
subst 51572 51574 50593 51581 51585
refl 51568
law 51587
subst 51571 51567 50593 51586 51588
spec 17955 51560 17956
subst 51566 51568 51523 51589 51590
+ 8014 51518
+ 7250 51592
+ 816 51520
+ 7251 51594
= 51595 7344
= 51594 1
+ 8014 51517
+ 17701 51598
+ 816 50254
+ 7249 51600
= 51601 17918
= 51600 1
+ 7247 9220
+ 7250 13596
= 51605 7291
refl 51604
law 51607
subst 51606 9220 8801 9224 51608
spec 8190 7578 8191
subst 51603 51604 51560 51609 51610
refl 51599
law 51612
subst 51602 51598 51560 51611 51613
spec 50659 51517 50660
subst 51597 51599 51561 51614 51615
refl 51593
law 51617
subst 51596 51592 51561 51616 51618
spec 50667 51518 50668
subst 51559 51593 51562 51619 51620
subst 51559 51562 51523 51591 51621
refl 51555
law 51623
subst 51558 51554 51523 51622 51624
spec 51325 51518 51326
subst 51522 51555 51524 51625 51626
subst 51522 51524 50258 51553 51627
+ 50255 307
+ 50266 50224
= 51630 51323
= 50224 1
* 50970 1
* 50972 5
= 51634 1
* 45634 1
+ 291 51636
* 50878 5
+ 278 51638
= 51639 1
+ 17701 51636
+ 7249 51638
= 51642 17918
= 51638 1
+ 289 319
+ 288 318
= 51646 1
+ 7247 319
+ 7250 318
= 51649 7291
refl 51648
law 51651
subst 51650 319 7578 8842 51652
= 51646 9231
refl 51645
law 51655
subst 51654 289 7247 7572 51656
subst 51647 51648 51517 51653 51657
spec 50998 1 51004
subst 51644 51645 51517 51658 51659
refl 51641
law 51661
subst 51643 51636 51517 51660 51662
+ 1 51638
= 51639 51664
refl 51637
law 51666
subst 51665 291 17701 17991 51667
subst 51640 51641 51518 51663 51668
spec 51018 1 51019
subst 51635 51637 51518 51669 51670
= 50224 51
refl 307
law 51673
subst 51672 306 50970 51049 51674
subst 51632 51633 51518 51671 51675
refl 51629
law 51677
subst 51631 307 51518 51676 51678
+ 1 50224
= 50225 51680
= 50222 1
* 50879 5
* 50881 17
= 51684 1
+ 56 51638
* 49244 17
+ 14885 51687
= 51688 1
+ 17898 51638
+ 17905 51687
= 51691 17921
= 51687 1
+ 435 698
= 51694 1
+ 7251 698
= 51696 7344
refl 51649
law 51698
subst 51697 318 8014 8836 51699
= 51694 8840
refl 51646
law 51702
subst 51701 288 7250 7581 51703
subst 51695 51649 50254 51700 51704
spec 50909 5 50915
subst 51693 51646 50254 51705 51706
refl 51690
law 51708
subst 51692 51638 50254 51707 51709
+ 1 51687
= 51688 51711
refl 51686
law 51713
subst 51712 56 17898 18022 51714
subst 51689 51690 50255 51710 51715
spec 50929 5 50930
subst 51685 51686 50255 51716 51717
= 50222 17639
refl 304
law 51720
subst 51719 303 50879 50959 51721
subst 51682 51683 50255 51718 51722
refl 308
law 51724
subst 51681 304 50255 51723 51725
subst 51516 51629 51519 51679 51726
subst 51516 51519 50258 51628 51727
refl 314
law 51729
subst 51515 308 50258 51728 51730
subst 50229 51365 51065 51513 51731
subst 50229 51065 50240 51364 51732
subst 50229 50240 323 51064 51733
gen 51734
gen 51735
gen 51736
gen 51737
gen 51738
gen 51739
gen 51740
gen 51741
mp 332 50220 51742
intro 51743
+ 17630 17645
= 51745 1
+ 17640 17535
+ 17898 51747
+ 7248 51748
+ 7247 51749
+ 17701 51750
+ 17639 51751
+ 17637 17626
= 1 51753
= 51753 1
+ 17643 17901
+ 7278 17731
+ 17640 51757
+ 7250 17906
+ 7249 51759
+ 51758 51760
= 51761 1
+ 17642 17901
+ 17639 51763
+ 51757 51760
+ 17640 51765
= 51766 17655
= 51765 1
+ 7247 51748
+ 17701 51769
+ 7248 51770
+ 7279 7251
+ 8015 51772
+ 17905 51773
+ 7250 51774
+ 7249 51775
+ 7278 51776
= 51777 1
+ 7248 51769
+ 17701 51779
+ 7278 51775
+ 7249 51781
= 51782 17918
spec 7295 51748 7302
refl 51780
law 51785
subst 51783 51779 51750 51784 51786
spec 50303 51769 50304
subst 51778 51780 51751 51787 51788
+ 17641 17901
+ 7248 51790
+ 17731 51760
+ 7278 51792
= 51793 7293
= 51792 1
+ 17898 17535
+ 7247 51796
+ 17701 51797
+ 17640 51798
+ 17905 51772
+ 7250 51800
+ 7249 51801
+ 8015 51802
= 51803 1
+ 17640 51797
+ 17701 51805
+ 8015 51801
+ 7249 51807
= 51808 17918
= 51807 1
+ 17640 51796
+ 7247 51811
+ 8015 51800
+ 7250 51813
= 51814 7291
spec 50384 17535 50385
refl 51812
law 51817
subst 51815 51811 51748 51816 51818
spec 50401 51796 50402
subst 51810 51812 51769 51819 51820
refl 51806
law 51822
subst 51809 51805 51769 51821 51823
spec 50410 51797 50411
subst 51804 51806 51770 51824 51825
+ 7249 17901
+ 17640 51827
+ 7279 51760
+ 8015 51829
= 51830 17693
= 51829 1
+ 7249 17900
+ 17701 51833
+ 7279 51759
+ 7249 51835
= 51836 17918
= 51835 1
+ 7249 17899
+ 7247 51839
+ 7279 17906
+ 7250 51841
= 51842 7291
spec 50450 7250 50451
refl 51840
law 51845
subst 51843 51839 51796 51844 51846
spec 7315 17899 7322
subst 51838 51840 51797 51847 51848
refl 51834
law 51850
subst 51837 51833 51797 51849 51851
spec 50472 17900 50473
subst 51832 51834 51798 51852 51853
refl 51828
law 51855
subst 51831 51827 51798 51854 51856
spec 17784 17901 17790
subst 51795 51828 51799 51857 51858
subst 51795 51799 51770 51826 51859
refl 51791
law 51861
subst 51794 51790 51770 51860 51862
+ 51757 1
+ 7278 17782
= 51864 51865
spec 7466 17641 7467
spec 51866 17901 51867
subst 51768 51791 51771 51863 51868
subst 51768 51771 51751 51789 51869
refl 51764
law 51871
subst 51767 51763 51751 51870 51872
+ 51758 1
+ 17640 51864
= 51874 51875
spec 50583 17642 50584
spec 51876 17901 51877
subst 51762 51764 51752 51873 51878
+ 17643 293
+ 51758 17626
= 51881 51874
refl 51880
law 51883
subst 51882 293 17901 18108 51884
+ 1 17626
= 51753 51886
refl 294
law 51888
subst 51887 287 17643 17880 51889
subst 51755 51880 51756 51885 51890
subst 51755 51756 51752 51879 51891
subst 51754 294 51752 51892 51889
+ 17901 17643
+ 51760 51758
= 51895 1
+ 17639 51750
+ 17701 51897
spec 51072 51750 51078
+ 17900 17643
+ 17701 51900
+ 51759 51758
+ 7249 51902
= 51903 17918
= 51902 1
+ 17639 51749
+ 7247 51906
spec 51090 51749 51091
+ 17899 17643
+ 7247 51909
+ 17906 51758
+ 7250 51911
= 51912 7291
= 51911 1
+ 7248 51747
+ 17639 51915
+ 17898 51916
+ 7278 51773
+ 17640 51918
+ 17905 51919
= 51920 1
+ 17898 51915
+ 17639 51922
+ 17905 51918
+ 17640 51924
= 51925 17655
spec 51157 51747 51158
refl 51923
law 51928
subst 51926 51922 51749 51927 51929
spec 51166 51915 51167
subst 51921 51923 51906 51930 51931
+ 7250 17643
+ 17898 51933
+ 7251 51758
+ 17905 51935
= 51936 17921
= 51935 1
+ 7250 17642
+ 17639 51939
+ 7251 51757
+ 17640 51941
= 51942 17655
= 51941 1
+ 7250 17641
+ 7248 51945
+ 7251 17731
+ 7278 51947
= 51948 7293
= 51947 1
+ 17640 17577
+ 8015 17579
= 51952 17693
refl 51951
law 51954
subst 51953 17577 17535 17582 51955
spec 51218 7249 51219
subst 51950 51951 51747 51956 51957
refl 51946
law 51959
subst 51949 51945 51747 51958 51960
spec 7770 17641 7771
subst 51944 51946 51915 51961 51962
refl 51940
law 51964
subst 51943 51939 51915 51963 51965
spec 51241 17642 51242
subst 51938 51940 51916 51966 51967
refl 51934
law 51969
subst 51937 51933 51916 51968 51970
spec 17964 17643 17970
subst 51914 51934 51917 51971 51972
subst 51914 51917 51906 51932 51973
refl 51910
law 51975
subst 51913 51909 51906 51974 51976
+ 51759 1
+ 7250 17962
= 51978 51979
spec 7894 17899 7895
spec 51980 17643 51981
subst 51905 51910 51907 51977 51982
subst 51905 51907 51897 51908 51983
refl 51901
law 51985
subst 51904 51900 51897 51984 51986
+ 51760 1
+ 7249 51978
= 51988 51989
spec 51359 17900 51360
spec 51990 17643 51991
subst 51896 51901 51898 51987 51992
subst 51896 51898 51752 51899 51993
+ 17901 283
+ 51760 17645
= 51996 51988
refl 51995
law 51998
subst 51997 283 17643 17727 51999
+ 1 17645
= 51745 52001
refl 284
law 52003
subst 52002 277 17901 18036 52004
subst 51746 51995 51894 52000 52005
subst 51746 51894 51752 51994 52006
subst 51746 51752 294 51893 52007
gen 52008
gen 52009
gen 52010
gen 52011
gen 52012
gen 52013
mp 301 51744 52014
intro 52015
+ 103 77
+ 52017 262
= 52018 1
+ 255 81
+ 104 84
= 52021 1
+ 256 81
+ 6732 84
= 52024 1
+ 256 18
+ 6732 1717
= 52027 1
+ 17 6748
+ 5 52029
+ 258 261
= 1 52031
= 52031 1
+ 46495 393
+ 78 98
+ 52035 46495
= 52036 1
+ 17 47262
spec 45590 6748 45596
+ 95 393
+ 17 52040
+ 98 46495
+ 78 52042
= 52043 81
= 52042 1
+ 5 256
+ 17 6732
= 52047 25
spec 51032 75 51033
refl 52046
law 52050
subst 52048 256 6748 52049 52051
spec 47730 75 47731
subst 52045 52046 47262 52052 52053
refl 52041
law 52055
subst 52044 52040 47262 52054 52056
+ 52035 1
= 52058 46668
spec 45610 95 45611
spec 52059 393 52060
subst 52037 52041 52038 52057 52061
subst 52037 52038 52030 52039 52062
+ 46495 262
+ 52035 261
= 52065 52058
refl 52064
law 52067
subst 52066 262 393 48205 52068
+ 1 261
= 52031 52070
spec 51032 17 51033
refl 263
law 52073
subst 52071 261 46495 52072 52074
subst 52033 52064 52034 52069 52075
subst 52033 52034 52030 52063 52076
subst 52032 263 52030 52077 52074
+ 6748 229
+ 6733 1718
= 52080 1
+ 5 46495
+ 75 52082
+ 17 52035
+ 95 52084
= 52085 1
+ 75 46495
+ 5 52087
+ 95 52035
+ 17 52089
= 52090 25
spec 46615 95 46616
refl 52088
law 52093
subst 52091 52087 52029 52092 52094
spec 49080 46495 49081
subst 52086 52088 52030 52095 52096
+ 95 229
+ 75 52098
+ 98 1718
+ 95 52100
= 52101 5847
= 52100 1
+ 5 261
+ 17 258
= 52105 25
refl 52104
law 52107
subst 52106 261 46495 52072 52108
spec 47730 17 47731
subst 52103 52104 52082 52109 52110
refl 52099
law 52112
subst 52102 52098 52082 52111 52113
+ 6733 1
= 52115 47712
spec 46992 95 46993
spec 52116 229 52117
subst 52081 52099 52083 52114 52118
subst 52081 52083 52030 52097 52119
+ 6748 18
+ 6733 1717
= 52122 52115
refl 52121
law 52124
subst 52123 18 229 43087 52125
+ 1 1717
= 52027 52127
refl 52026
law 52129
subst 52128 256 6748 52049 52130
subst 52028 52121 52079 52126 52131
subst 52028 52079 52030 52120 52132
subst 52028 52030 263 52078 52133
+ 6732 1
= 52135 52027
subst 52136 18 81 50209 52130
subst 52025 52026 263 52134 52137
+ 1 84
= 52139 52024
= 1 104
refl 255
law 52142
subst 52141 255 256 1796 52143
refl 52023
law 52145
subst 52140 256 255 52144 52146
subst 52022 52023 263 52138 52147
+ 78 48250
+ 1 52149
= 1 52021
+ 48250 230
+ 48255 240
= 52153 1
+ 1 52035
+ 77 52155
+ 77 103
+ 5 52157
+ 75 52158
= 52159 1
+ 77 52035
+ 1 52161
+ 75 52157
+ 5 52163
= 52164 8
spec 47671 98 47674
refl 52162
law 52167
subst 52165 52161 52149 52166 52168
spec 45693 52035 49914
subst 52160 52162 52150 52169 52170
+ 98 230
+ 77 52172
+ 103 240
+ 75 52174
= 52175 83
= 52174 1
+ 1 258
+ 5 52017
= 52179 8
spec 7138 78 7139
refl 52178
law 52182
subst 52180 258 52035 52181 52183
spec 46659 78 46727
subst 52177 52178 52155 52184 52185
refl 52173
law 52187
subst 52176 52172 52155 52186 52188
+ 48255 1
= 52190 46706
spec 48045 98 48046
spec 52191 230 52192
subst 52154 52173 52156 52189 52193
subst 52154 52156 52150 52171 52194
+ 48250 81
+ 48255 84
= 52197 52190
refl 52196
law 52199
subst 52198 81 230 43127 52200
= 52021 52139
spec 7138 77 7139
refl 52020
law 52204
subst 52202 255 48250 52203 52205
subst 52022 52196 52152 52201 52206
subst 52022 52152 52150 52195 52207
subst 52151 52020 52150 52208 52205
+ 52035 383
+ 52157 393
= 52211 1
+ 78 48251
spec 45593 48250 45696
+ 98 383
+ 78 52215
+ 103 393
+ 77 52217
= 52218 259
= 52217 1
+ 1 255
+ 5 104
= 52222 8
refl 52221
law 52224
subst 52223 255 48250 52203 52225
spec 46659 77 46727
subst 52220 52221 48251 52226 52227
refl 52216
law 52229
subst 52219 52215 48251 52228 52230
+ 52157 1
= 52232 47765
spec 45709 98 45710
spec 52233 383 52234
subst 52212 52216 52213 52231 52235
subst 52212 52213 52150 52214 52236
+ 52035 259
+ 52157 262
= 52239 52232
refl 52238
law 52241
subst 52240 259 383 47204 52242
+ 1 262
= 52018 52244
refl 260
law 52246
subst 52245 258 52035 52181 52247
subst 52019 52238 52210 52243 52248
subst 52019 52210 52150 52237 52249
subst 52019 52150 52020 52209 52250
subst 52019 52020 263 52148 52251
intro 52252
intro 52253
gen 52254
gen 52255
gen 52256
gen 52257
gen 52258
gen 52259
gen 52260
gen 52261
mp 274 52016 52262
intro 52263
= 48250 7137
imp 5740 52265
+ 5 103
= 52267 47573
imp 121 52268
all 52269
= 229 47243
imp 5764 52271
all 52272
all 52273
spec 235 98 1796
spec 52274 95 52275
spec 52270 78 52276
spec 52266 17 52277
mp 112 52278 1796
mp 239 1796 52279
= 17798 7142
imp 5848 52281
+ 5 95
= 52283 49864
imp 5856 52284
all 52285
= 229 7137
imp 5864 52287
all 52288
all 52289
spec 235 75 1796
spec 52290 77 52291
spec 52286 5 52292
spec 52282 1 52293
mp 85 52294 1796
mp 242 52280 52295
intro 52296
intro 52297
mp 85 52298 5935
intro 52299
mp 112 52300 5943
intro 52301
mp 115 52302 1796
intro 52303
gen 52304
gen 52305
gen 52306
gen 52307
gen 52308
gen 52309
gen 52310
gen 52311
mp 254 52264 52312
intro 52313
= 1718 1
subst 50205 81 230 43127 50209
= 1 1717
subst 52317 18 229 43087 50212
subst 52315 18 230 52316 52318
intro 52319
gen 52320
gen 52321
gen 52322
gen 52323
mp 236 52314 52324
intro 52325
+ 11042 1018
+ 52327 9601
+ 52328 101
+ 11047 989
+ 52330 9596
+ 52331 97
= 52329 52332
+ 11055 152
+ 10029 52334
+ 52335 9601
+ 52336 98
+ 654 1009
+ 10019 52338
+ 52339 9596
+ 52340 103
= 52337 52341
imp 52342 106
imp 52333 52343
imp 52344 106
imp 52345 106
all 52346
imp 52347 106
imp 52348 106
all 52349
imp 52350 106
imp 52351 106
all 52352
imp 52353 106
spec 1110 78 1796
+ 10999 171
+ 52356 103
+ 10994 162
+ 52358 101
= 52357 52359
+ 1001 671
+ 52361 171
+ 52362 95
+ 993 688
+ 52364 162
+ 52365 98
= 52363 52366
imp 52367 106
imp 52360 52368
imp 52369 106
imp 52370 106
all 52371
imp 52372 106
imp 52373 106
all 52374
imp 52375 106
spec 52352 17 1796
+ 173 161
+ 13736 52378
+ 52379 98
+ 142 147
+ 13732 52381
+ 52382 103
= 52380 52383
+ 1009 170
+ 52385 13742
+ 52386 52378
+ 52387 75
+ 152 1000
+ 52389 13747
+ 52390 52381
+ 52391 95
= 52388 52392
imp 52393 106
imp 52384 52394
imp 52395 106
imp 52396 106
all 52397
imp 52398 106
spec 52374 5 1796
spec 52397 1 1796
+ 144 98
+ 94 103
= 52402 52403
= 5763 381
imp 52405 106
imp 52404 52406
imp 52407 106
+ 13738 98
+ 13734 103
= 52409 52410
+ 13744 1
+ 13749 95
= 52412 52413
imp 52414 106
imp 52411 52415
imp 52416 106
imp 52408 52417
imp 15651 52418
= 5742 46947
imp 52420 106
imp 634 52421
imp 52422 106
+ 13828 103
+ 13826 101
= 52424 52425
+ 13832 1
+ 13835 5
= 52427 52428
imp 52429 106
imp 52426 52430
imp 52431 106
imp 52423 52432
imp 15681 52433
all 52434
= 6877 339
= 5752 5858
imp 52437 106
imp 52436 52438
imp 52439 106
+ 13925 17
+ 13922 97
= 52441 52442
+ 13931 1
+ 13936 5
= 52444 52445
imp 52446 106
imp 52443 52447
imp 52448 106
imp 52440 52449
imp 15708 52450
all 52451
all 52452
= 5865 48524
= 5766 5866
imp 52455 106
imp 52454 52456
imp 52457 106
+ 11113 17
+ 11109 78
= 52459 52460
+ 11128 1
+ 11121 5
= 52462 52463
imp 52464 106
imp 52461 52465
imp 52466 106
imp 52458 52467
imp 15740 52468
all 52469
all 52470
all 52471
+ 14137 77
= 52473 15759
imp 52474 106
imp 15757 52475
imp 52476 106
+ 139 78
= 5875 52478
= 5780 84
imp 52480 106
imp 52479 52481
imp 52482 106
+ 14130 17
+ 14126 78
= 52484 52485
+ 14137 1
+ 14143 5
= 52487 52488
imp 52489 106
imp 52486 52490
imp 52491 106
imp 52483 52492
imp 52477 52493
all 52494
all 52495
all 52496
all 52497
+ 14246 77
+ 14251 75
= 52499 52500
imp 52501 106
imp 15799 52502
imp 52503 106
+ 887 78
= 5768 52505
imp 52506 113
imp 52507 106
+ 14240 17
+ 14236 78
= 52509 52510
+ 14246 1
+ 14251 5
= 52512 52513
imp 52514 106
imp 52511 52515
imp 52516 106
imp 52508 52517
imp 52504 52518
all 52519
all 52520
all 52521
all 52522
all 52523
+ 14341 95
= 52525 15847
+ 14359 77
+ 14353 75
= 52527 52528
imp 52529 106
imp 52526 52530
imp 52531 106
= 5782 111
imp 52533 113
imp 52534 106
+ 14341 17
+ 14346 78
= 52536 52537
+ 14359 1
+ 14353 5
= 52539 52540
imp 52541 106
imp 52538 52542
imp 52543 106
imp 52535 52544
imp 52532 52545
all 52546
all 52547
all 52548
all 52549
all 52550
all 52551
+ 15903 95
+ 15908 98
= 52553 52554
+ 15916 77
+ 15922 75
= 52556 52557
imp 52558 106
imp 52555 52559
imp 52560 106
+ 15903 17
+ 15908 78
= 52562 52563
+ 15916 1
+ 15922 5
= 52565 52566
imp 52567 106
imp 52564 52568
imp 52569 106
imp 115 52570
imp 52561 52571
all 52572
all 52573
all 52574
all 52575
all 52576
all 52577
all 52578
+ 15978 95
+ 15983 98
= 52580 52581
+ 15991 77
= 52583 104
imp 52584 106
imp 52582 52585
imp 52586 106
+ 15978 17
+ 15983 78
= 52588 52589
+ 15991 1
= 52591 120
imp 52592 106
imp 52590 52593
imp 52594 106
imp 115 52595
imp 52587 52596
all 52597
all 52598
all 52599
all 52600
all 52601
all 52602
all 52603
all 52604
+ 16064 95
+ 16069 98
= 52606 52607
imp 52608 107
imp 52609 106
+ 16064 17
+ 16069 78
= 52611 52612
imp 52613 122
imp 52614 106
imp 115 52615
imp 52610 52616
all 52617
all 52618
all 52619
all 52620
all 52621
all 52622
all 52623
all 52624
all 52625
+ 16148 95
= 52627 99
imp 52628 107
imp 52629 106
+ 16148 17
= 52631 117
imp 52632 122
imp 52633 106
imp 115 52634
imp 52630 52635
all 52636
all 52637
all 52638
all 52639
all 52640
all 52641
all 52642
all 52643
all 52644
all 52645
spec 137 149 1796
spec 52646 157 52647
spec 52626 167 52648
spec 52605 176 52649
spec 52579 94 52650
spec 52552 97 52651
spec 52524 101 52652
spec 52498 103 52653
spec 52472 98 52654
spec 52453 95 52655
spec 52435 75 52656
spec 52419 77 52657
mp 181 52658 1796
mp 109 52659 1796
mp 202 52401 52660
intro 52661
mp 52399 52400 52662
intro 52663
mp 52376 52377 52664
intro 52665
mp 52354 52355 52666
intro 52667
mp 1112 1796 52668
intro 52669
gen 52670
mp 183 1796 52671
intro 52672
dne 52673
mp 12930 1796 52674
intro 52675
gen 52676
mp 186 1796 52677
intro 52678
dne 52679
mp 12880 1796 52680
intro 52681
gen 52682
mp 189 1796 52683
intro 52684
dne 52685
mp 12827 1796 52686
intro 52687
gen 52688
mp 192 1796 52689
intro 52690
dne 52691
intro 52692
intro 52693
gen 52694
gen 52695
gen 52696
gen 52697
gen 52698
gen 52699
gen 52700
gen 52701
gen 52702
gen 52703
gen 52704
gen 52705
mp 228 52326 52706
intro 52707
+ 94 77
= 5752 52709
imp 5740 52710
imp 52404 52711
imp 121 52455
imp 634 52713
all 52714
= 5780 5754
imp 5764 52716
imp 52436 52717
all 52718
all 52719
= 47149 5769
imp 82 52721
imp 52454 52722
all 52723
all 52724
all 52725
= 5875 79
+ 887 1
= 52728 84
imp 82 52729
imp 52727 52730
all 52731
all 52732
all 52733
all 52734
spec 92 94 1796
spec 52735 97 52736
spec 52726 98 52737
spec 52720 95 52738
spec 52715 78 52739
spec 52712 17 52740
mp 100 52741 1796
mp 112 52742 1796
mp 118 1796 52743
= 50148 381
+ 101 17
= 5763 52746
imp 5848 52747
imp 52745 52748
imp 5856 52420
imp 100 52750
all 52751
= 6814 52403
imp 5864 52437
imp 52753 52754
all 52755
all 52756
imp 82 52455
imp 6846 52758
all 52759
all 52760
all 52761
= 6877 79
imp 82 52480
imp 52763 52764
all 52765
all 52766
all 52767
all 52768
spec 92 101 1796
spec 52769 103 52770
spec 52762 75 52771
spec 52757 77 52772
spec 52752 5 52773
spec 52749 1 52774
mp 105 52775 1796
mp 85 52776 1796
mp 121 52744 52777
intro 52778
intro 52779
mp 85 52780 5935
intro 52781
mp 112 52782 5943
intro 52783
mp 115 52784 1796
intro 52785
mp 105 1796 1796
intro 52787
intro 52788
mp 108 1796 52789
intro 52790
dne 52791
mp 105 52786 52792
intro 52793
mp 100 1796 1796
intro 52795
intro 52796
mp 108 1796 52797
intro 52798
dne 52799
mp 100 52794 52800
intro 52801
mp 109 52802 1796
intro 52803
intro 52804
gen 52805
gen 52806
gen 52807
gen 52808
gen 52809
gen 52810
gen 52811
gen 52812
gen 52813
gen 52814
gen 52815
gen 52816
mp 138 52708 52817
intro 52818
+ 83 1717
+ 84 1717
= 52820 52821
+ 76 1
= 48043 52823
= 5855 76
imp 52824 52825
+ 110 1
= 52827 8
= 110 5
imp 52828 52829
all 52830
spec 40 83 1796
spec 52831 84 52832
spec 52826 1717 52833
mp 52822 52834 1796
intro 52835
+ 5855 79
= 52837 1
+ 76 81
+ 111 84
= 52840 1
+ 79 18
+ 6735 1717
= 52843 1
+ 17 17839
+ 5 52845
+ 76 79
= 1 52847
= 52847 1
+ 240 1718
+ 17798 17839
= 52851 1
+ 77 1718
+ 5 52853
+ 75 17839
+ 17 52855
= 52856 25
= 52855 1
+ 17 79
+ 78 6735
= 52860 81
refl 52859
law 52862
subst 52861 79 17839 17871 52863
spec 49908 78 49909
subst 52858 52859 52845 52864 52865
refl 52854
law 52867
subst 52857 52853 52845 52866 52868
+ 17798 1
= 52870 47680
spec 47016 77 47017
spec 52871 1718 52872
subst 52852 52854 52846 52869 52873
+ 240 1717
+ 17798 79
= 52876 52870
refl 52875
law 52878
subst 52877 1717 1718 5723 52879
+ 1 79
= 52847 52881
refl 52821
law 52883
subst 52882 84 240 45601 52884
subst 52849 52875 52850 52880 52885
subst 52849 52850 52846 52874 52886
subst 52848 52821 52846 52887 52884
+ 17839 229
+ 6736 1718
= 52890 1
+ 78 45525
+ 77 45528
= 52893 1
+ 78 45524
+ 5 52895
+ 77 45527
+ 17 52897
= 52898 25
spec 46566 77 46567
refl 52896
law 52901
subst 52899 52895 52845 52900 52902
spec 47271 45524 47272
subst 52894 52896 52846 52903 52904
+ 77 229
+ 78 52906
+ 75 1718
+ 77 52908
= 52909 259
= 52908 1
+ 5 360
+ 17 347
= 52913 25
refl 52912
law 52915
subst 52914 360 45524 45617 52916
spec 47681 17 47682
subst 52911 52912 45525 52917 52918
refl 52907
law 52920
subst 52910 52906 45525 52919 52921
+ 6736 1
= 52923 47670
spec 45709 77 45710
spec 52924 229 52925
subst 52891 52907 52892 52922 52926
subst 52891 52892 52846 52905 52927
+ 17839 18
+ 6736 1717
= 52930 52923
refl 52929
law 52932
subst 52931 18 229 43087 52933
= 52843 52127
refl 52842
law 52936
subst 52935 79 17839 17871 52937
subst 52844 52929 52889 52934 52938
subst 52844 52889 52846 52928 52939
subst 52844 52846 52821 52888 52940
= 52139 52843
+ 6735 1
= 52943 52843
subst 52944 18 81 50209 52937
subst 52942 79 76 17887 52945
subst 52841 52842 52821 52941 52946
+ 1 45528
= 1 52840
+ 17798 230
+ 237 240
= 52951 1
+ 17 45632
spec 46532 45527 47199
+ 75 230
+ 17 52955
+ 95 240
+ 78 52957
= 52958 81
= 52957 1
+ 1 347
+ 5 305
= 52962 8
refl 52961
law 52964
subst 52963 347 45527 45716 52965
spec 46624 78 46625
subst 52960 52961 45632 52966 52967
refl 52956
law 52969
subst 52959 52955 45632 52968 52970
+ 237 1
= 52972 46614
spec 45610 75 45611
spec 52973 230 52974
subst 52952 52956 52953 52971 52975
subst 52952 52953 52948 52954 52976
+ 17798 81
+ 237 84
= 52979 52972
refl 52978
law 52981
subst 52980 81 230 43127 52982
= 52840 52139
refl 52839
law 52985
subst 52984 76 17798 17828 52986
subst 52841 52978 52950 52983 52987
subst 52841 52950 52948 52977 52988
subst 52949 52839 52948 52989 52986
+ 241 1718
+ 52283 17839
= 52992 1
+ 1 52908
+ 95 17839
+ 5 52995
= 52996 8
= 52995 1
+ 78 305
= 52999 81
refl 52913
law 53001
subst 53000 347 45527 45716 53002
spec 46615 78 46616
subst 52998 52913 45528 53003 53004
refl 52994
law 53006
subst 52997 52908 45528 53005 53007
+ 52283 1
= 53009 46623
spec 22 75 48067
spec 53010 1718 53011
subst 52993 52994 52948 53008 53012
+ 241 1717
+ 52283 79
= 53015 53009
refl 53014
law 53017
subst 53016 1717 1718 5723 53018
= 52837 52881
refl 52820
law 53021
subst 53020 83 241 45700 53022
subst 52838 53014 52991 53019 53023
subst 52838 52991 52948 53013 53024
subst 52838 52948 52839 52990 53025
subst 52838 52839 52821 52947 53026
mp 52822 52836 53027
intro 53028
intro 53029
gen 53030
gen 53031
gen 53032
gen 53033
gen 53034
gen 53035
mp 93 52819 53036
intro 53037
s 1
* 56 53039
* 5 53039
* 17 53041
= 53040 53042
imp 71 53043
all 53044
* 46 0
* 1 0
* 5 53047
= 53046 53048
ind 71
* 56 0
= 53051 1
= 0 1
* 5 0
* 17 0
= 53055 57
= 1 53054
mul0 1
law 53058
refl 53047
law 53060
subst 53057 53047 0 53059 53061
refl 53054
law 53063
subst 53056 0 53047 53062 53064
= 1 53055
mul0 5
law 53067
subst 53066 53054 0 53068 53064
subst 53053 53054 53048 53065 53069
mul0 46
law 53071
subst 53052 0 53048 53070 53072
mp 53049 53050 53073
* 14885 6
= 53075 1
+ 69 56
* 14885 5
+ 53078 14885
= 53079 1
+ 70 56
* 78 56
+ 53082 14885
= 53083 1
+ 46 5
* 17 53085
+ 56 17
* 78 53087
= 53088 291
* 17 6
= 1 53090
mulS 5 1
law 53092
refl 53041
law 53094
subst 53091 53041 53085 53093 53095
refl 53086
law 53097
subst 53089 53085 53041 53096 53098
= 1 53088
+ 56 1
* 78 53101
+ 53082 291
= 53102 53103
* 77 8
+ 278 289
= 53105 53106
all 53107
spec 61 17 1796
spec 53108 46 53109
spec 53104 5 53110
subst 53100 53086 53081 53111 53098
subst 53084 53086 53042 53099 53112
+ 1 14885
= 53079 53114
refl 53077
law 53116
subst 53115 69 70 1796 53117
subst 53080 53081 53042 53113 53118
mulS 56 1
law 53120
subst 53076 53077 53042 53119 53121
intro 53122
gen 53123
mp 53045 53074 53124
gen 53125
gen 53126
mp 74 53038 53127
intro 53128
* 1717 5
= 53130 1
* 1 18
* 5 1717
= 53133 1
+ 17639 51
+ 17640 17898
= 53136 1
+ 57 51
+ 281 17898
+ 281 1
= 53139 53140
spec 53 1 1796
spec 52 5 53142
refl 53138
law 53144
subst 53141 51 46 53143 53145
+ 1 17898
= 53136 53147
spec 52 17 53142
refl 53135
law 53150
subst 53148 17639 57 53149 53151
subst 53137 53138 64 53146 53152
* 5 81
+ 17640 46
= 53154 53155
spec 61 1 1796
spec 60 17 53157
spec 53156 5 53158
subst 53134 53135 64 53153 53159
* 1717 1
* 1 1717
= 53161 53162
spec 53 18 1796
spec 53163 1 53164
subst 53131 53132 64 53160 53165
gen 53166
gen 53167
gen 53168
mp 68 53129 53169
intro 53170
+ 5 53039
* 17 53172
* 17 53039
+ 56 53174
= 53173 53175
imp 59 53176
all 53177
+ 1 0
* 5 53179
+ 46 53054
= 53180 53181
ind 59
+ 5 0
* 17 53184
= 53185 1
= 56 1
+ 46 0
+ 56 0
= 53189 53101
refl 53188
law 53191
subst 53190 0 53054 53069 53192
= 1 53189
add0 46
law 53195
subst 53194 53188 46 53196 53192
subst 53187 53188 53181 53193 53197
= 53185 57
add0 1
law 53200
refl 53180
law 53202
subst 53199 53179 1 53201 53203
subst 53186 46 53181 53198 53204
mp 53182 53183 53205
+ 17 6
* 78 53207
= 53208 1
* 17 9
s 18
* 78 53211
= 53212 1
+ 55 17
* 78 18
+ 53215 78
= 53216 1
+ 58 17
+ 14885 281
+ 53219 78
= 53220 1
+ 57 17
+ 56 53222
+ 281 78
+ 14885 53224
+ 14885 1
= 53225 53226
* 78 6
= 1 53228
mulS 17 1
law 53230
refl 53174
law 53232
subst 53229 53174 53222 53231 53233
refl 53223
law 53235
subst 53227 53222 53174 53234 53236
+ 53219 1
+ 14885 53140
= 53238 53239
+ 453 5
+ 53241 1
+ 453 8
= 53242 53243
all 53244
spec 23 56 1796
spec 53245 57 53246
spec 53240 17 53247
subst 53221 53223 53175 53237 53248
= 53216 230
refl 53214
law 53251
subst 53250 55 58 1796 53252
subst 53217 53218 53175 53249 53253
mulS 17 8
law 53255
subst 53213 53214 53175 53254 53256
= 53208 291
addS 5 1
law 53259
refl 53173
law 53261
subst 53258 53172 9 53260 53262
subst 53209 53210 53175 53257 53263
intro 53264
gen 53265
mp 53178 53206 53266
gen 53267
gen 53268
mp 62 53171 53269
intro 53270
* 53039 5
= 53041 53272
imp 52 53273
all 53274
= 53047 42
ind 52
= 53054 1
= 1 1541
spec 43 1 1796
refl 42
law 53281
subst 53279 42 0 53280 53282
subst 53278 0 42 53283 53059
mp 53276 53277 53284
= 53090 1
= 53087 1
+ 51 5
* 6 17
= 1 53289
spec 49 1 1796
spec 48 5 53291
refl 53272
law 53293
subst 53290 53272 53288 53292 53294
= 53087 5725
refl 53085
law 53297
subst 53296 46 51 1796 53298
subst 53287 53288 53272 53295 53299
subst 53286 53085 53272 53300 53093
intro 53301
gen 53302
mp 53275 53285 53303
gen 53304
mp 54 53271 53305
intro 53306
* 6 53039
+ 53041 53039
= 53308 53309
imp 48 53310
all 53311
* 53039 0
+ 53047 0
= 53313 53314
ind 48
* 6 0
= 53317 1
+ 53054 0
= 1 53319
add0 53047
law 53321
refl 53314
law 53323
subst 53320 53314 53047 53322 53324
subst 53053 53047 53314 53325 53062
mul0 53039
law 53327
subst 53318 0 53314 53326 53328
mp 53315 53316 53329
s 17
* 53331 6
= 53332 1
+ 45 6
* 53331 5
+ 53335 53331
= 53336 1
+ 47 6
+ 56 5
+ 53339 53331
= 53340 1
+ 47 5
s 53342
+ 53339 17
s 53344
= 53345 1
+ 53085 1
s 53347
+ 53087 5
s 53349
= 53350 1
+ 53085 53039
+ 53087 6
+ 1 6
= 53353 53354
refl 53352
law 53356
subst 53355 53085 53041 53096 53357
= 1 53353
addS 53085 1
law 53360
subst 53359 53352 53348 53361 53357
subst 53351 53352 53309 53358 53362
= 53345 53039
+ 53339 1
+ 53101 5
= 53365 53366
+ 14885 5
+ 53368 1
+ 53226 5
= 53369 53370
all 53371
spec 29 46 1796
spec 53372 1 53373
spec 53367 5 53374
refl 53343
law 53376
subst 53364 53342 53347 53375 53377
subst 53346 53348 53309 53363 53378
addS 47 5
law 53380
subst 53341 53343 53309 53379 53381
+ 1 53331
= 53336 53383
refl 53334
law 53385
subst 53384 45 47 1796 53386
subst 53337 53338 53309 53382 53387
mulS 6 1
law 53389
subst 53333 53334 53309 53388 53390
intro 53391
gen 53392
mp 53312 53330 53393
gen 53394
mp 50 53307 53395
intro 53396
* 0 53039
= 53398 0
imp 43 53399
all 53400
* 0 0
= 53402 0
ind 43
mul0 0
law 53405
mp 53403 53404 53406
* 0 6
= 53408 1
+ 42 0
+ 1541 0
= 53411 1
add0 42
law 53413
subst 53412 42 0 1796 53414
mulS 0 1
law 53416
subst 53409 53410 0 53415 53417
intro 53418
gen 53419
mp 53401 53407 53420
mp 44 53397 53421
intro 53422
+ 17 53039
= 53424 53172
imp 53425 37
imp 38 53426
all 53427
= 53184 53179
= 5 1
imp 53429 53430
ind 38
= 17 1
+ 17 0
= 53434 1
subst 53435 53179 1 53201 1796
= 1 53434
add0 5
law 53438
refl 53184
law 53440
subst 53437 53184 5 53439 53441
subst 53433 53184 1 53436 53442
intro 53443
mp 53431 53432 53444
s 25
= 53446 9
inj 25 8
law 53448
s 355
= 53450 1
+ 78 6
= 53452 1
subst 53453 53172 9 53260 1796
= 1 53452
addS 17 1
law 53456
refl 53424
law 53458
subst 53455 53424 53446 53457 53459
subst 53451 53424 9 53454 53460
mp 53447 53449 53461
mp 36 1796 53462
intro 53463
intro 53464
gen 53465
mp 53428 53445 53466
gen 53467
gen 53468
mp 41 53423 53469
intro 53470
+ 78 18
= 53472 1
+ 1717 5
= 53474 1
+ 229 1
+ 1718 1
= 53477 45589
spec 47016 17 47017
spec 53478 1 53479
= 53474 13
refl 19
law 53482
subst 53481 18 229 43087 53483
subst 53475 53476 31 53480 53484
= 1 53474
+ 1717 1
= 53487 45588
spec 45610 5 45611
spec 53488 1 53489
subst 53486 19 20 53490 53483
subst 53473 19 31 53485 53491
gen 53492
gen 53493
gen 53494
mp 35 53471 53495
intro 53496
+ 17 13
+ 355 17
= 1 53499
spec 45610 1 45611
spec 47015 5 53501
refl 26
law 53503
subst 53500 26 53498 53502 53504
= 53472 81
refl 20
law 53507
subst 53506 8 13 5728 53508
subst 53473 53498 26 53505 53509
subst 53475 20 26 53510 53490
gen 53511
gen 53512
gen 53513
mp 30 53497 53514
intro 53515
+ 18 53039
+ 17 53172
= 53517 53518
imp 21 53519
all 53520
+ 8 0
+ 5 53179
= 53522 53523
ind 21
+ 18 0
= 53526 1
= 18 25
= 1 53184
refl 53179
law 53530
subst 53529 53179 1 53201 53531
refl 8
law 53533
subst 53528 1 53179 53532 53534
add0 8
law 53536
subst 53527 8 53523 53535 53537
mp 53524 53525 53538
+ 1717 6
= 53540 1
s 19
s 53474
= 53543 1
s 20
s 53472
= 53546 1
+ 17 9
+ 78 53211
= 53549 81
= 1 53207
refl 53172
law 53552
subst 53551 53172 9 53260 53553
refl 53548
law 53555
subst 53550 9 53172 53554 53556
= 1 53549
addS 17 8
law 53559
subst 53558 53548 53545 53560 53556
subst 53547 53548 53518 53557 53561
= 53543 53039
refl 53542
law 53564
subst 53563 19 20 1796 53565
subst 53544 53545 53518 53562 53566
addS 18 1
law 53568
subst 53541 53542 53518 53567 53569
intro 53570
gen 53571
mp 53521 53539 53572
gen 53573
gen 53574
mp 24 53516 53575
intro 53576
+ 53039 5
= 53172 53578
imp 14 53579
all 53580
= 53179 2
ind 14
= 53184 1
+ 0 5
= 1 53585
spec 3 1 1796
refl 2
law 53588
subst 53586 2 1 53587 53589
subst 53584 1 2 53590 53201
mp 53582 53583 53591
= 53207 1
= 53211 1
s 13
+ 6 17
= 1 53596
spec 11 1 1796
spec 10 5 53598
refl 53578
law 53600
subst 53597 53578 53595 53599 53601
= 53211 53039
refl 9
law 53604
subst 53603 8 13 1796 53605
subst 53594 53595 53578 53602 53606
subst 53593 9 53578 53607 53260
intro 53608
gen 53609
mp 53581 53592 53610
gen 53611
mp 16 53577 53612
intro 53613
+ 6 53039
s 53172
= 53615 53616
imp 10 53617
all 53618
+ 53039 0
s 53179
= 53620 53621
ind 10
+ 6 0
= 53624 1
= 6 53039
refl 53039
law 53627
subst 53626 1 53179 53532 53628
add0 53039
law 53630
subst 53625 53039 53621 53629 53631
mp 53622 53623 53632
+ 53331 6
= 53634 1
s 7
+ 53331 5
s 53637
= 53638 1
s 9
s 53211
= 53641 53039
refl 53640
law 53643
subst 53642 9 53172 53554 53644
= 53638 53039
refl 53636
law 53647
subst 53646 7 9 1796 53648
subst 53639 53640 53616 53645 53649
addS 6 1
law 53651
subst 53635 53636 53616 53650 53652
intro 53653
gen 53654
mp 53619 53633 53655
gen 53656
mp 12 53614 53657
intro 53658
+ 0 53039
= 53660 53039
imp 3 53661
all 53662
+ 0 0
= 53664 0
ind 3
add0 0
law 53667
mp 53665 53666 53668
+ 0 6
= 53670 1
s 2
s 53585
= 53673 53039
refl 53672
law 53675
subst 53674 2 1 1796 53676
addS 0 1
law 53678
subst 53671 53672 53039 53677 53679
intro 53680
gen 53681
mp 53663 53669 53682
mp 4 53659 53683"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n5) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n4)) → (((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n7) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n4 * n12) + (n5 * n13)) + ((n7 * n14) + (n6 * n15))) + n9) = ((((n5 * n12) + (n4 * n13)) + ((n6 * n14) + (n7 * n15))) + n8)) → (((((((n4 * n14) + (n5 * n15)) + ((n6 * n12) + (n7 * n13))) + ((n7 * n14) + (n6 * n15))) + n11) = (((((n5 * n14) + (n4 * n15)) + ((n7 * n12) + (n6 * n13))) + ((n6 * n14) + (n7 * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n9) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n8)) → (((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n11) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n5) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n4)) → (((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n7) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n9) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n8)) → (((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n11) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((((n16 * n4) + (n17 * n5)) + ((n19 * n6) + (n18 * n7))) + (((n20 * n8) + (n21 * n9)) + ((n23 * n10) + (n22 * n11)))) + n13) = (((((n17 * n4) + (n16 * n5)) + ((n18 * n6) + (n19 * n7))) + (((n21 * n8) + (n20 * n9)) + ((n22 * n10) + (n23 * n11)))) + n12)) → ((((((((n16 * n6) + (n17 * n7)) + ((n18 * n4) + (n19 * n5))) + ((n19 * n6) + (n18 * n7))) + ((((n20 * n10) + (n21 * n11)) + ((n22 * n8) + (n23 * n9))) + ((n23 * n10) + (n22 * n11)))) + n15) = ((((((n17 * n6) + (n16 * n7)) + ((n19 * n4) + (n18 * n5))) + ((n18 * n6) + (n19 * n7))) + ((((n21 * n10) + (n20 * n11)) + ((n23 * n8) + (n22 * n9))) + ((n22 * n10) + (n23 * n11)))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n13) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n12)) → (((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n15) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + (((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7)))) + 0) = (((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + (((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7)))) + (Nat.succ 0))) → ((((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + ((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7)))) + 0) = ((((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + ((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((((n8 * n4) + (n9 * n5)) + ((n11 * n6) + (n10 * n7))) + (((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3)))) + 0) = (((((n9 * n4) + (n8 * n5)) + ((n10 * n6) + (n11 * n7))) + (((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3)))) + (Nat.succ 0))) → ((((((((n8 * n6) + (n9 * n7)) + ((n10 * n4) + (n11 * n5))) + ((n11 * n6) + (n10 * n7))) + ((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3)))) + 0) = ((((((n9 * n6) + (n8 * n7)) + ((n11 * n4) + (n10 * n5))) + ((n10 * n6) + (n11 * n7))) + ((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + (((n16 * n8) + (n17 * n9)) + ((n19 * n10) + (n18 * n11)))) + 0) = (((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + (((n17 * n8) + (n16 * n9)) + ((n18 * n10) + (n19 * n11)))) + (Nat.succ 0))) → ((((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + ((((n16 * n10) + (n17 * n11)) + ((n18 * n8) + (n19 * n9))) + ((n19 * n10) + (n18 * n11)))) + 0) = ((((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + ((((n17 * n10) + (n16 * n11)) + ((n19 * n8) + (n18 * n9))) + ((n18 * n10) + (n19 * n11)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n5) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n4)) → (((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n7) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + (((n16 * n8) + (n17 * n9)) + ((n19 * n10) + (n18 * n11)))) + 0) = (((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + (((n17 * n8) + (n16 * n9)) + ((n18 * n10) + (n19 * n11)))) + (Nat.succ 0))) → ((((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + ((((n16 * n10) + (n17 * n11)) + ((n18 * n8) + (n19 * n9))) + ((n19 * n10) + (n18 * n11)))) + 0) = ((((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + ((((n17 * n10) + (n16 * n11)) + ((n19 * n8) + (n18 * n9))) + ((n18 * n10) + (n19 * n11)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + (((n16 * n8) + (n17 * n9)) + ((n19 * n10) + (n18 * n11)))) + 0) = (((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + (((n17 * n8) + (n16 * n9)) + ((n18 * n10) + (n19 * n11)))) + (Nat.succ 0))) → ((((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + ((((n16 * n10) + (n17 * n11)) + ((n18 * n8) + (n19 * n9))) + ((n19 * n10) + (n18 * n11)))) + 0) = ((((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + ((((n17 * n10) + (n16 * n11)) + ((n19 * n8) + (n18 * n9))) + ((n18 * n10) + (n19 * n11)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n9) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n8)) → (((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n11) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + (((n16 * n0) + (n17 * n1)) + ((n19 * n2) + (n18 * n3)))) + 0) = (((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + (((n17 * n0) + (n16 * n1)) + ((n18 * n2) + (n19 * n3)))) + (Nat.succ 0))) → ((((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + ((((n16 * n2) + (n17 * n3)) + ((n18 * n0) + (n19 * n1))) + ((n19 * n2) + (n18 * n3)))) + 0) = ((((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + ((((n17 * n2) + (n16 * n3)) + ((n19 * n0) + (n18 * n1))) + ((n18 * n2) + (n19 * n3)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + (((n16 * n4) + (n17 * n5)) + ((n19 * n6) + (n18 * n7)))) + 0) = (((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + (((n17 * n4) + (n16 * n5)) + ((n18 * n6) + (n19 * n7)))) + (Nat.succ 0))) → ((((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + ((((n16 * n6) + (n17 * n7)) + ((n18 * n4) + (n19 * n5))) + ((n19 * n6) + (n18 * n7)))) + 0) = ((((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + ((((n17 * n6) + (n16 * n7)) + ((n19 * n4) + (n18 * n5))) + ((n18 * n6) + (n19 * n7)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + (((n5 * n8) + (n4 * n9)) + ((n6 * n10) + (n7 * n11)))) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + (((n4 * n8) + (n5 * n9)) + ((n7 * n10) + (n6 * n11))))) → (((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + ((((n5 * n10) + (n4 * n11)) + ((n7 * n8) + (n6 * n9))) + ((n6 * n10) + (n7 * n11)))) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + ((((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))) + ((n7 * n10) + (n6 * n11))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n9) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n8)) → (((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n11) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10)) → False)) → False) → ((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) → (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))) + n5) = ((((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11))) + n4)) → (((((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11))) + n7) = (((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n17) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n16)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n19) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n18)) → False)) → False) → ((((((((n16 * n0) + (n17 * n1)) + ((n19 * n2) + (n18 * n3))) + n5) = ((((n17 * n0) + (n16 * n1)) + ((n18 * n2) + (n19 * n3))) + n4)) → (((((((n16 * n2) + (n17 * n3)) + ((n18 * n0) + (n19 * n1))) + ((n19 * n2) + (n18 * n3))) + n7) = (((((n17 * n2) + (n16 * n3)) + ((n19 * n0) + (n18 * n1))) + ((n18 * n2) + (n19 * n3))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((n4 * n8) + (n5 * n9)) + ((n7 * n10) + (n6 * n11))) + n13) = ((((n5 * n8) + (n4 * n9)) + ((n6 * n10) + (n7 * n11))) + n12)) → (((((((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))) + ((n7 * n10) + (n6 * n11))) + n15) = (((((n5 * n10) + (n4 * n11)) + ((n7 * n8) + (n6 * n9))) + ((n6 * n10) + (n7 * n11))) + n14)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n13) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n12)) → (((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n15) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))) + n5) = ((((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11))) + n4)) → (((((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11))) + n7) = (((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((0 * n4) + ((Nat.succ 0) * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))) + n1) = (((((Nat.succ 0) * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))) + n0)) → (((((((0 * n6) + ((Nat.succ 0) * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))) + n3) = ((((((Nat.succ 0) * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((0 * n4) + ((Nat.succ 0) * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))) + n0) = (((((Nat.succ 0) * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))) + n1)) → (((((((0 * n6) + ((Nat.succ 0) * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))) + n2) = ((((((Nat.succ 0) * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + (((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7)))) + 0) = (((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + (((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7)))) + (Nat.succ 0))) → ((((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + ((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7)))) + 0) = ((((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + ((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + (((n12 * n5) + (n13 * n4)) + ((n15 * n7) + (n14 * n6)))) + 0) = (((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + (((n13 * n5) + (n12 * n4)) + ((n14 * n7) + (n15 * n6)))) + (Nat.succ 0))) → ((((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + ((((n12 * n7) + (n13 * n6)) + ((n14 * n5) + (n15 * n4))) + ((n15 * n7) + (n14 * n6)))) + 0) = ((((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + ((((n13 * n7) + (n12 * n6)) + ((n15 * n5) + (n14 * n4))) + ((n14 * n7) + (n15 * n6)))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n5) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n4)) ∧ ((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n7) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n6))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n4 * n12) + (n5 * n13)) + ((n7 * n14) + (n6 * n15))) + n9) = ((((n5 * n12) + (n4 * n13)) + ((n6 * n14) + (n7 * n15))) + n8)) ∧ ((((((n4 * n14) + (n5 * n15)) + ((n6 * n12) + (n7 * n13))) + ((n7 * n14) + (n6 * n15))) + n11) = (((((n5 * n14) + (n4 * n15)) + ((n7 * n12) + (n6 * n13))) + ((n6 * n14) + (n7 * n15))) + n10))))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n9) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n8)) ∧ ((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n11) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n10))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n5) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n4)) ∧ ((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n7) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n6))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n9) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n8)) ∧ ((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n11) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n10))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((((((n16 * n4) + (n17 * n5)) + ((n19 * n6) + (n18 * n7))) + (((n20 * n8) + (n21 * n9)) + ((n23 * n10) + (n22 * n11)))) + n13) = (((((n17 * n4) + (n16 * n5)) + ((n18 * n6) + (n19 * n7))) + (((n21 * n8) + (n20 * n9)) + ((n22 * n10) + (n23 * n11)))) + n12)) ∧ (((((((n16 * n6) + (n17 * n7)) + ((n18 * n4) + (n19 * n5))) + ((n19 * n6) + (n18 * n7))) + ((((n20 * n10) + (n21 * n11)) + ((n22 * n8) + (n23 * n9))) + ((n23 * n10) + (n22 * n11)))) + n15) = ((((((n17 * n6) + (n16 * n7)) + ((n19 * n4) + (n18 * n5))) + ((n18 * n6) + (n19 * n7))) + ((((n21 * n10) + (n20 * n11)) + ((n23 * n8) + (n22 * n9))) + ((n22 * n10) + (n23 * n11)))) + n14))))))))))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n13) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n12)) ∧ ((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n15) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n14)))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + (((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7)))) + 0) = (((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + (((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7)))) + (Nat.succ 0))) ∧ (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + ((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7)))) + 0) = ((((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + ((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7)))) + 0))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n8 * n4) + (n9 * n5)) + ((n11 * n6) + (n10 * n7))) + (((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3)))) + 0) = (((((n9 * n4) + (n8 * n5)) + ((n10 * n6) + (n11 * n7))) + (((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3)))) + (Nat.succ 0))) ∧ (((((((n8 * n6) + (n9 * n7)) + ((n10 * n4) + (n11 * n5))) + ((n11 * n6) + (n10 * n7))) + ((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3)))) + 0) = ((((((n9 * n6) + (n8 * n7)) + ((n11 * n4) + (n10 * n5))) + ((n10 * n6) + (n11 * n7))) + ((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3)))) + 0)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + (((n16 * n8) + (n17 * n9)) + ((n19 * n10) + (n18 * n11)))) + 0) = (((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + (((n17 * n8) + (n16 * n9)) + ((n18 * n10) + (n19 * n11)))) + (Nat.succ 0))) ∧ (((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + ((((n16 * n10) + (n17 * n11)) + ((n18 * n8) + (n19 * n9))) + ((n19 * n10) + (n18 * n11)))) + 0) = ((((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + ((((n17 * n10) + (n16 * n11)) + ((n19 * n8) + (n18 * n9))) + ((n18 * n10) + (n19 * n11)))) + 0))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n5) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n4)) ∧ ((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n7) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n6))))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + (((n16 * n8) + (n17 * n9)) + ((n19 * n10) + (n18 * n11)))) + 0) = (((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + (((n17 * n8) + (n16 * n9)) + ((n18 * n10) + (n19 * n11)))) + (Nat.succ 0))) ∧ (((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + ((((n16 * n10) + (n17 * n11)) + ((n18 * n8) + (n19 * n9))) + ((n19 * n10) + (n18 * n11)))) + 0) = ((((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + ((((n17 * n10) + (n16 * n11)) + ((n19 * n8) + (n18 * n9))) + ((n18 * n10) + (n19 * n11)))) + 0))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + (((n16 * n8) + (n17 * n9)) + ((n19 * n10) + (n18 * n11)))) + 0) = (((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + (((n17 * n8) + (n16 * n9)) + ((n18 * n10) + (n19 * n11)))) + (Nat.succ 0))) ∧ (((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + ((((n16 * n10) + (n17 * n11)) + ((n18 * n8) + (n19 * n9))) + ((n19 * n10) + (n18 * n11)))) + 0) = ((((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + ((((n17 * n10) + (n16 * n11)) + ((n19 * n8) + (n18 * n9))) + ((n18 * n10) + (n19 * n11)))) + 0))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n9) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n8)) ∧ ((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n11) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n10))))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((((((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7))) + (((n16 * n0) + (n17 * n1)) + ((n19 * n2) + (n18 * n3)))) + 0) = (((((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7))) + (((n17 * n0) + (n16 * n1)) + ((n18 * n2) + (n19 * n3)))) + (Nat.succ 0))) ∧ (((((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7))) + ((((n16 * n2) + (n17 * n3)) + ((n18 * n0) + (n19 * n1))) + ((n19 * n2) + (n18 * n3)))) + 0) = ((((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7))) + ((((n17 * n2) + (n16 * n3)) + ((n19 * n0) + (n18 * n1))) + ((n18 * n2) + (n19 * n3)))) + 0))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((((((n12 * n0) + (n13 * n1)) + ((n15 * n2) + (n14 * n3))) + (((n16 * n4) + (n17 * n5)) + ((n19 * n6) + (n18 * n7)))) + 0) = (((((n13 * n0) + (n12 * n1)) + ((n14 * n2) + (n15 * n3))) + (((n17 * n4) + (n16 * n5)) + ((n18 * n6) + (n19 * n7)))) + (Nat.succ 0))) ∧ (((((((n12 * n2) + (n13 * n3)) + ((n14 * n0) + (n15 * n1))) + ((n15 * n2) + (n14 * n3))) + ((((n16 * n6) + (n17 * n7)) + ((n18 * n4) + (n19 * n5))) + ((n19 * n6) + (n18 * n7)))) + 0) = ((((((n13 * n2) + (n12 * n3)) + ((n15 * n0) + (n14 * n1))) + ((n14 * n2) + (n15 * n3))) + ((((n17 * n6) + (n16 * n7)) + ((n19 * n4) + (n18 * n5))) + ((n18 * n6) + (n19 * n7)))) + 0))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + (((n5 * n8) + (n4 * n9)) + ((n6 * n10) + (n7 * n11)))) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + (((n4 * n8) + (n5 * n9)) + ((n7 * n10) + (n6 * n11))))) ∧ ((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + ((((n5 * n10) + (n4 * n11)) + ((n7 * n8) + (n6 * n9))) + ((n6 * n10) + (n7 * n11)))) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + ((((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))) + ((n7 * n10) + (n6 * n11)))))))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((n0 * n12) + (n1 * n13)) + ((n3 * n14) + (n2 * n15))) + n9) = ((((n1 * n12) + (n0 * n13)) + ((n2 * n14) + (n3 * n15))) + n8)) ∧ ((((((n0 * n14) + (n1 * n15)) + ((n2 * n12) + (n3 * n13))) + ((n3 * n14) + (n2 * n15))) + n11) = (((((n1 * n14) + (n0 * n15)) + ((n3 * n12) + (n2 * n13))) + ((n2 * n14) + (n3 * n15))) + n10)))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n9) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n8)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n11) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n10))) ∧ ((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + n5) = ((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + n4)) ∧ ((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + n7) = (((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + n6)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))) + n5) = ((((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11))) + n4)) ∧ ((((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11))) + n7) = (((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11))) + n6)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n17) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n16)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n19) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n18))) ∧ ((((((n16 * n0) + (n17 * n1)) + ((n19 * n2) + (n18 * n3))) + n5) = ((((n17 * n0) + (n16 * n1)) + ((n18 * n2) + (n19 * n3))) + n4)) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n18 * n0) + (n19 * n1))) + ((n19 * n2) + (n18 * n3))) + n7) = (((((n17 * n2) + (n16 * n3)) + ((n19 * n0) + (n18 * n1))) + ((n18 * n2) + (n19 * n3))) + n6)))))))) → (((((((n4 * n8) + (n5 * n9)) + ((n7 * n10) + (n6 * n11))) + n13) = ((((n5 * n8) + (n4 * n9)) + ((n6 * n10) + (n7 * n11))) + n12)) ∧ ((((((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))) + ((n7 * n10) + (n6 * n11))) + n15) = (((((n5 * n10) + (n4 * n11)) + ((n7 * n8) + (n6 * n9))) + ((n6 * n10) + (n7 * n11))) + n14))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((((n0 * n16) + (n1 * n17)) + ((n3 * n18) + (n2 * n19))) + n13) = ((((n1 * n16) + (n0 * n17)) + ((n2 * n18) + (n3 * n19))) + n12)) ∧ ((((((n0 * n18) + (n1 * n19)) + ((n2 * n16) + (n3 * n17))) + ((n3 * n18) + (n2 * n19))) + n15) = (((((n1 * n18) + (n0 * n19)) + ((n3 * n16) + (n2 * n17))) + ((n2 * n18) + (n3 * n19))) + n14))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))) + n5) = ((((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11))) + n4)) ∧ ((((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11))) + n7) = (((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11))) + n6))))))) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6))))))) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n1) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n0)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n3) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n2))))))) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((0 * n4) + ((Nat.succ 0) * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))) + n1) = (((((Nat.succ 0) * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))) + n0)) ∧ ((((((0 * n6) + ((Nat.succ 0) * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))) + n3) = ((((((Nat.succ 0) * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))) + n2))))))) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((0 * n4) + ((Nat.succ 0) * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))) + n0) = (((((Nat.succ 0) * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))) + n1)) ∧ ((((((0 * n6) + ((Nat.succ 0) * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))) + n2) = ((((((Nat.succ 0) * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))) + n3))))))) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + (((n12 * n4) + (n13 * n5)) + ((n15 * n6) + (n14 * n7)))) + 0) = (((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + (((n13 * n4) + (n12 * n5)) + ((n14 * n6) + (n15 * n7)))) + (Nat.succ 0))) ∧ (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + ((((n12 * n6) + (n13 * n7)) + ((n14 * n4) + (n15 * n5))) + ((n15 * n6) + (n14 * n7)))) + 0) = ((((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + ((((n13 * n6) + (n12 * n7)) + ((n15 * n4) + (n14 * n5))) + ((n14 * n6) + (n15 * n7)))) + 0))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((((((n8 * n0) + (n9 * n1)) + ((n11 * n2) + (n10 * n3))) + (((n12 * n5) + (n13 * n4)) + ((n15 * n7) + (n14 * n6)))) + 0) = (((((n9 * n0) + (n8 * n1)) + ((n10 * n2) + (n11 * n3))) + (((n13 * n5) + (n12 * n4)) + ((n14 * n7) + (n15 * n6)))) + (Nat.succ 0))) ∧ (((((((n8 * n2) + (n9 * n3)) + ((n10 * n0) + (n11 * n1))) + ((n11 * n2) + (n10 * n3))) + ((((n12 * n7) + (n13 * n6)) + ((n14 * n5) + (n15 * n4))) + ((n15 * n7) + (n14 * n6)))) + 0) = ((((((n9 * n2) + (n8 * n3)) + ((n11 * n0) + (n10 * n1))) + ((n10 * n2) + (n11 * n3))) + ((((n13 * n7) + (n12 * n6)) + ((n15 * n5) + (n14 * n4))) + ((n14 * n7) + (n15 * n6)))) + 0))))))))))))))))))))))))) :=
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
