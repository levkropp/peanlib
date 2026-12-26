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
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
* 0 5
* 1 6
+ 9 10
+ 11 3
* 1 5
* 0 6
+ 13 14
s 3
+ 15 16
= 12 17
s 5
+ 19 6
s 16
= 20 21
bot
imp 22 23
all 24
imp 25 23
= 6 3
v n4
+ 28 3
+ 0 16
= 29 30
imp 31 23
imp 27 32
imp 33 23
imp 34 23
= 6 16
+ 28 16
+ 0 3
= 37 38
imp 39 23
imp 36 40
imp 41 23
imp 35 42
imp 43 23
imp 26 44
imp 45 23
imp 46 23
all 47
imp 48 23
imp 18 49
imp 8 50
imp 4 51
all 52
all 53
all 54
all 55
+ 16 6
= 57 16
imp 58 23
all 59
imp 60 23
* 3 3
* 16 5
+ 62 63
* 16 6
+ 16 65
= 64 66
imp 67 23
all 68
imp 69 23
imp 70 23
all 71
imp 72 23
imp 73 23
imp 61 74
imp 75 23
imp 76 23
imp 61 77
imp 78 23
s 1
+ 80 6
= 81 16
imp 82 23
all 83
imp 84 23
= 20 16
imp 86 23
all 87
imp 88 23
+ 2 63
= 90 66
imp 91 23
all 92
imp 93 23
imp 94 23
all 95
imp 96 23
imp 97 23
imp 89 98
imp 99 23
imp 100 23
imp 85 101
imp 102 23
= 81 21
imp 104 23
all 105
imp 106 23
+ 21 6
s 63
= 108 109
imp 110 23
all 111
imp 112 23
* 6 109
+ 114 16
= 1 115
imp 116 23
all 117
imp 118 23
imp 119 23
imp 113 120
imp 121 23
v n6
= 81 123
imp 124 23
all 125
imp 126 23
* 80 0
s 128
= 20 129
imp 130 23
all 131
imp 132 23
* 6 129
+ 134 5
= 28 135
imp 136 23
all 137
imp 138 23
imp 139 23
imp 133 140
imp 141 23
* 5 3
s 143
+ 144 6
s 80
* 146 0
s 147
= 145 148
imp 149 23
all 150
imp 151 23
* 6 148
+ 153 143
= 28 154
imp 155 23
all 156
imp 157 23
imp 158 23
imp 152 159
imp 160 23
imp 142 161
imp 127 162
all 163
all 164
s 0
+ 166 6
s 28
* 168 5
s 169
= 167 170
imp 171 23
all 172
imp 173 23
* 6 170
+ 175 0
= 1 176
imp 177 23
all 178
imp 179 23
imp 180 23
imp 174 181
imp 182 23
imp 183 23
imp 165 184
imp 185 23
imp 186 23
imp 122 187
imp 188 23
imp 189 23
all 190
imp 191 23
imp 192 23
all 193
imp 194 23
+ 1 63
v n5
+ 197 65
= 196 198
imp 199 23
all 200
imp 201 23
imp 202 23
all 203
imp 204 23
imp 205 23
imp 195 206
imp 207 23
imp 208 23
imp 107 209
imp 210 23
imp 211 23
all 212
imp 213 23
imp 214 23
all 215
imp 216 23
imp 103 217
all 218
all 219
imp 220 23
imp 79 221
imp 222 23
= 108 21
imp 224 23
all 225
imp 226 23
* 16 16
* 21 5
+ 228 229
* 21 6
+ 16 231
= 230 232
imp 233 23
all 234
imp 235 23
imp 236 23
all 237
imp 238 23
imp 239 23
imp 227 240
imp 241 23
imp 242 23
imp 227 243
imp 244 23
+ 2 229
= 246 232
imp 247 23
all 248
imp 249 23
imp 250 23
all 251
imp 252 23
imp 253 23
imp 26 254
imp 255 23
imp 256 23
imp 107 257
imp 258 23
* 5 16
s 260
+ 261 6
= 262 148
imp 263 23
all 264
imp 265 23
+ 153 260
= 28 267
imp 268 23
all 269
imp 270 23
imp 271 23
imp 266 272
imp 273 23
imp 142 274
imp 127 275
all 276
all 277
imp 278 184
imp 279 23
imp 280 23
imp 122 281
imp 282 23
imp 283 23
all 284
imp 285 23
imp 286 23
all 287
imp 288 23
+ 1 229
+ 197 231
= 290 291
imp 292 23
all 293
imp 294 23
imp 295 23
all 296
imp 297 23
imp 298 23
imp 289 299
imp 300 23
imp 301 23
imp 107 302
imp 303 23
imp 304 23
all 305
imp 306 23
imp 307 23
all 308
imp 309 23
imp 259 310
all 311
all 312
imp 313 23
imp 245 314
imp 315 23
s 21
s 317
+ 318 6
= 319 318
imp 320 23
all 321
imp 322 23
* 317 317
* 318 5
+ 324 325
* 318 6
+ 16 327
= 326 328
imp 329 23
all 330
imp 331 23
imp 332 23
all 333
imp 334 23
imp 335 23
imp 323 336
imp 337 23
imp 338 23
imp 323 339
imp 340 23
= 81 318
imp 342 23
all 343
imp 344 23
= 20 318
imp 346 23
all 347
imp 348 23
+ 2 325
= 350 328
imp 351 23
all 352
imp 353 23
imp 354 23
all 355
imp 356 23
imp 357 23
imp 349 358
imp 359 23
imp 360 23
imp 345 361
imp 362 23
* 5 317
s 364
+ 365 6
= 366 148
imp 367 23
all 368
imp 369 23
+ 153 364
= 28 371
imp 372 23
all 373
imp 374 23
imp 375 23
imp 370 376
imp 377 23
imp 142 378
imp 127 379
all 380
all 381
imp 382 184
imp 383 23
imp 384 23
imp 122 385
imp 386 23
imp 387 23
all 388
imp 389 23
imp 390 23
all 391
imp 392 23
+ 1 325
+ 197 327
= 394 395
imp 396 23
all 397
imp 398 23
imp 399 23
all 400
imp 401 23
imp 402 23
imp 393 403
imp 404 23
imp 405 23
imp 107 406
imp 407 23
imp 408 23
all 409
imp 410 23
imp 411 23
all 412
imp 413 23
imp 363 414
all 415
all 416
imp 417 23
imp 341 418
imp 419 23
s 318
s 421
s 422
s 423
= 81 424
imp 425 23
all 426
imp 427 23
= 20 424
imp 429 23
all 430
imp 431 23
* 424 5
+ 2 433
* 424 6
+ 16 435
= 434 436
imp 437 23
all 438
imp 439 23
imp 440 23
all 441
imp 442 23
imp 443 23
imp 432 444
imp 445 23
imp 446 23
imp 428 447
imp 448 23
* 1 1
+ 450 433
= 451 436
imp 452 23
all 453
imp 454 23
imp 455 23
all 456
imp 457 23
imp 458 23
imp 432 459
imp 460 23
imp 461 23
imp 432 462
imp 463 23
v n9
* 5 465
s 466
+ 467 6
= 468 148
imp 469 23
all 470
imp 471 23
+ 153 466
= 28 473
imp 474 23
all 475
imp 476 23
imp 477 23
imp 472 478
imp 479 23
imp 142 480
imp 127 481
all 482
all 483
imp 484 184
imp 485 23
imp 486 23
imp 122 487
imp 488 23
imp 489 23
all 490
imp 491 23
imp 492 23
all 493
imp 494 23
+ 1 433
+ 28 435
= 496 497
imp 498 23
all 499
imp 500 23
imp 501 23
all 502
imp 503 23
imp 504 23
imp 495 505
v n8
* 5 507
s 508
+ 509 6
= 510 148
imp 511 23
all 512
imp 513 23
+ 153 508
= 28 515
imp 516 23
all 517
imp 518 23
imp 519 23
imp 514 520
imp 521 23
imp 142 522
imp 127 523
all 524
all 525
imp 526 184
imp 527 23
imp 528 23
imp 122 529
imp 530 23
imp 531 23
all 532
imp 533 23
imp 534 23
all 535
imp 536 23
imp 537 505
imp 538 23
imp 506 539
imp 540 23
all 541
all 542
imp 543 23
imp 464 544
imp 545 23
imp 546 23
all 547
imp 548 23
imp 449 549
all 550
all 551
imp 552 23
imp 420 553
imp 554 23
imp 555 23
imp 316 556
imp 557 23
imp 558 23
imp 223 559
imp 560 23
= 1 3
imp 562 23
= 1 16
imp 564 23
* 318 0
= 81 566
imp 567 23
all 568
imp 569 23
= 20 566
imp 571 23
all 572
imp 573 23
* 318 28
* 575 5
+ 2 576
* 575 6
+ 16 578
= 577 579
imp 580 23
all 581
imp 582 23
imp 583 23
all 584
imp 585 23
imp 586 23
imp 574 587
imp 588 23
imp 589 23
imp 570 590
imp 591 23
= 20 575
imp 593 23
all 594
imp 595 23
* 318 197
* 597 5
+ 450 598
* 597 6
+ 16 600
= 599 601
imp 602 23
all 603
imp 604 23
imp 605 23
all 606
imp 607 23
imp 608 23
imp 596 609
imp 610 23
imp 611 23
imp 596 612
imp 613 23
v n7
* 318 615
* 616 5
+ 1 617
* 616 6
+ 28 619
= 618 620
imp 621 23
all 622
imp 623 23
imp 624 23
all 625
imp 626 23
imp 627 23
imp 495 628
imp 537 628
imp 630 23
imp 629 631
imp 632 23
all 633
all 634
imp 635 23
imp 614 636
imp 637 23
imp 638 23
all 639
imp 640 23
imp 592 641
imp 565 642
imp 563 643
all 644
all 645
all 646
= 327 3
imp 56 23
imp 648 649
imp 650 23
imp 651 23
imp 648 23
= 81 597
imp 654 23
all 655
imp 656 23
= 20 597
imp 658 23
all 659
imp 660 23
* 318 123
* 662 5
+ 2 663
* 662 6
+ 16 665
= 664 666
imp 667 23
all 668
imp 669 23
imp 670 23
all 671
imp 672 23
imp 673 23
imp 661 674
imp 675 23
imp 676 23
imp 657 677
imp 678 23
v n10
* 5 680
s 681
+ 682 6
= 683 148
imp 684 23
all 685
imp 686 23
+ 153 681
= 28 688
imp 689 23
all 690
imp 691 23
imp 692 23
imp 687 693
imp 694 23
imp 142 695
imp 127 696
all 697
all 698
imp 699 184
imp 700 23
imp 701 23
imp 122 702
imp 703 23
imp 704 23
all 705
imp 706 23
imp 707 23
all 708
imp 709 23
* 318 507
* 711 5
+ 1 712
* 711 6
+ 197 714
= 713 715
imp 716 23
all 717
imp 718 23
imp 719 23
all 720
imp 721 23
imp 722 23
imp 710 723
imp 724 23
imp 725 23
imp 495 723
imp 727 23
imp 726 728
imp 729 23
all 730
imp 731 23
imp 732 23
all 733
imp 734 23
imp 679 735
all 736
all 737
imp 738 23
imp 592 739
imp 740 23
imp 741 23
all 742
imp 743 23
imp 744 23
all 745
imp 746 23
imp 747 23
imp 653 748
imp 749 23
imp 652 750
imp 27 23
imp 752 36
imp 751 753
imp 753 751
imp 755 23
imp 754 756
imp 757 23
all 758
imp 647 759
imp 561 760
imp 56 761"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
= 7 5
imp 127 80
all 128
imp 129 80
imp 130 80
all 131
s 17
+ 133 1
= 134 5
imp 135 80
all 136
imp 137 80
imp 85 80
imp 138 139
all 140
all 141
= 1 0
imp 143 80
s 1
= 5 145
imp 146 80
all 147
imp 148 80
imp 144 149
all 150
imp 139 138
imp 89 152
all 153
all 154
= 134 93
imp 156 80
all 157
imp 158 80
= 7 93
imp 160 80
all 161
imp 162 80
* 93 17
* 108 5
+ 164 165
* 108 1
+ 51 167
= 166 168
imp 169 80
all 170
imp 171 80
imp 172 80
all 173
imp 174 80
imp 175 80
imp 163 176
imp 177 80
imp 178 80
imp 159 179
imp 180 80
= 7 108
imp 182 80
all 183
imp 184 80
* 17 17
v n5
* 187 5
+ 186 188
* 187 1
+ 51 190
= 189 191
imp 192 80
all 193
imp 194 80
imp 195 80
all 196
imp 197 80
imp 198 80
imp 185 199
imp 200 80
imp 201 80
imp 185 202
imp 203 80
s 51
+ 205 1
* 51 5
s 207
= 206 208
imp 209 80
all 210
imp 211 80
* 1 208
+ 213 51
= 17 214
imp 215 80
all 216
imp 217 80
imp 218 80
imp 212 219
imp 220 80
v n6
= 134 222
imp 223 80
all 224
imp 225 80
* 133 93
s 227
= 7 228
imp 229 80
all 230
imp 231 80
* 1 228
+ 233 5
= 108 234
imp 235 80
all 236
imp 237 80
imp 238 80
imp 232 239
imp 240 80
v n9
* 5 242
s 243
+ 244 1
s 133
* 246 93
s 247
= 245 248
imp 249 80
all 250
imp 251 80
* 1 248
+ 253 243
= 108 254
imp 255 80
all 256
imp 257 80
imp 258 80
imp 252 259
imp 260 80
imp 241 261
imp 226 262
all 263
all 264
s 93
+ 266 1
s 108
* 268 5
s 269
= 267 270
imp 271 80
all 272
imp 273 80
* 1 270
+ 275 93
= 17 276
imp 277 80
all 278
imp 279 80
imp 280 80
imp 274 281
imp 282 80
imp 283 80
imp 265 284
imp 285 80
imp 286 80
imp 221 287
imp 288 80
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
v n7
* 296 5
+ 17 297
* 296 1
+ 108 299
= 298 300
imp 301 80
all 302
imp 303 80
imp 304 80
all 305
imp 306 80
imp 307 80
imp 295 308
v n8
* 5 310
s 311
+ 312 1
= 313 248
imp 314 80
all 315
imp 316 80
+ 253 311
= 108 318
imp 319 80
all 320
imp 321 80
imp 322 80
imp 317 323
imp 324 80
imp 241 325
imp 226 326
all 327
all 328
imp 329 284
imp 330 80
imp 331 80
imp 221 332
imp 333 80
imp 334 80
all 335
imp 336 80
imp 337 80
all 338
imp 339 80
imp 340 308
imp 341 80
imp 309 342
imp 343 80
all 344
all 345
imp 346 80
imp 204 347
imp 348 80
imp 349 80
all 350
imp 351 80
imp 181 352
all 353
all 354
= 134 187
imp 356 80
all 357
imp 358 80
= 7 187
imp 360 80
all 361
imp 362 80
* 222 5
+ 164 364
* 222 1
+ 51 366
= 365 367
imp 368 80
all 369
imp 370 80
imp 371 80
all 372
imp 373 80
imp 374 80
imp 363 375
imp 376 80
imp 377 80
imp 359 378
imp 379 80
v n10
* 5 381
s 382
+ 383 1
= 384 248
imp 385 80
all 386
imp 387 80
+ 253 382
= 108 389
imp 390 80
all 391
imp 392 80
imp 393 80
imp 388 394
imp 395 80
imp 241 396
imp 226 397
all 398
all 399
imp 400 284
imp 401 80
imp 402 80
imp 221 403
imp 404 80
imp 405 80
all 406
imp 407 80
imp 408 80
all 409
imp 410 80
* 310 5
+ 17 412
* 310 1
+ 187 414
= 413 415
imp 416 80
all 417
imp 418 80
imp 419 80
all 420
imp 421 80
imp 422 80
imp 411 423
imp 424 80
imp 425 80
imp 295 423
imp 427 80
imp 426 428
imp 429 80
all 430
imp 431 80
imp 432 80
all 433
imp 434 80
imp 380 435
all 436
all 437
imp 438 80
imp 181 439
imp 440 80
imp 441 80
all 442
imp 443 80
imp 444 80
all 445
imp 446 80
imp 447 80
imp 355 448
all 449
+ 51 1
= 451 17
imp 452 80
all 453
imp 454 80
= 451 5
imp 456 80
all 457
imp 458 80
= 451 66
imp 460 80
all 461
imp 462 80
imp 459 463
imp 455 464
all 465
all 466
= 17 0
imp 468 80
= 17 51
imp 470 80
s 205
s 472
* 473 93
= 134 474
imp 475 80
all 476
imp 477 80
= 7 474
imp 479 80
all 480
imp 481 80
* 473 108
* 483 5
+ 164 484
* 483 1
+ 51 486
= 485 487
imp 488 80
all 489
imp 490 80
imp 491 80
all 492
imp 493 80
imp 494 80
imp 482 495
imp 496 80
imp 497 80
imp 478 498
imp 499 80
= 7 483
imp 501 80
all 502
imp 503 80
* 473 187
* 505 5
+ 186 506
* 505 1
+ 51 508
= 507 509
imp 510 80
all 511
imp 512 80
imp 513 80
all 514
imp 515 80
imp 516 80
imp 504 517
imp 518 80
imp 519 80
imp 504 520
imp 521 80
* 473 296
* 523 5
+ 17 524
* 523 1
+ 108 526
= 525 527
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 534 80
imp 295 535
imp 340 535
imp 537 80
imp 536 538
imp 539 80
all 540
all 541
imp 542 80
imp 522 543
imp 544 80
imp 545 80
all 546
imp 547 80
imp 500 548
imp 471 549
imp 469 550
all 551
all 552
all 553
* 473 1
= 555 0
= 164 0
= 56 0
+ 116 67
+ 559 0
* 93 1
+ 66 561
+ 562 51
= 560 563
= 7 205
imp 565 80
all 566
imp 567 80
+ 108 0
+ 93 51
= 569 570
imp 571 80
imp 143 572
imp 573 80
imp 574 80
= 1 51
+ 108 51
+ 93 0
= 577 578
imp 579 80
imp 576 580
imp 581 80
imp 575 582
imp 583 80
imp 568 584
imp 585 80
imp 586 80
all 587
imp 588 80
imp 564 589
imp 558 590
imp 557 591
all 592
all 593
all 594
all 595
imp 596 80
imp 556 597
imp 598 80
imp 599 80
imp 556 80
= 134 505
imp 602 80
all 603
imp 604 80
= 7 505
imp 606 80
all 607
imp 608 80
* 473 222
* 610 5
+ 164 611
* 610 1
+ 51 613
= 612 614
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
imp 621 80
imp 609 622
imp 623 80
imp 624 80
imp 605 625
imp 626 80
* 473 310
* 628 5
+ 17 629
* 628 1
+ 187 631
= 630 632
imp 633 80
all 634
imp 635 80
imp 636 80
all 637
imp 638 80
imp 639 80
imp 411 640
imp 641 80
imp 642 80
imp 295 640
imp 644 80
imp 643 645
imp 646 80
all 647
imp 648 80
imp 649 80
all 650
imp 651 80
imp 627 652
all 653
all 654
imp 655 80
imp 500 656
imp 657 80
imp 658 80
all 659
imp 660 80
imp 661 80
all 662
imp 663 80
imp 664 80
imp 601 665
imp 666 80
imp 600 667
imp 144 576
imp 668 669
imp 554 670
all 671
= 451 51
imp 673 80
all 674
imp 675 80
* 0 0
+ 677 207
+ 51 52
= 678 679
imp 680 80
all 681
imp 682 80
imp 683 80
all 684
imp 685 80
imp 686 80
imp 676 687
imp 688 80
imp 689 80
imp 676 690
imp 691 80
= 134 51
imp 693 80
all 694
imp 695 80
= 7 51
imp 697 80
all 698
imp 699 80
+ 164 207
= 701 679
imp 702 80
all 703
imp 704 80
imp 705 80
all 706
imp 707 80
imp 708 80
imp 700 709
imp 710 80
imp 711 80
imp 696 712
imp 713 80
= 134 205
imp 715 80
all 716
imp 717 80
* 5 0
s 719
+ 720 1
= 721 248
imp 722 80
all 723
imp 724 80
+ 253 719
= 108 726
imp 727 80
all 728
imp 729 80
imp 730 80
imp 725 731
imp 732 80
imp 241 733
imp 226 734
all 735
all 736
imp 737 284
imp 738 80
imp 739 80
imp 221 740
imp 741 80
imp 742 80
all 743
imp 744 80
imp 745 80
all 746
imp 747 80
+ 17 207
+ 187 52
= 749 750
imp 751 80
all 752
imp 753 80
imp 754 80
all 755
imp 756 80
imp 757 80
imp 748 758
imp 759 80
imp 760 80
imp 718 761
imp 762 80
imp 763 80
all 764
imp 765 80
imp 766 80
all 767
imp 768 80
imp 714 769
all 770
all 771
imp 772 80
imp 692 773
imp 774 80
= 206 205
imp 776 80
all 777
imp 778 80
* 51 51
* 205 5
+ 780 781
* 205 1
+ 51 783
= 782 784
imp 785 80
all 786
imp 787 80
imp 788 80
all 789
imp 790 80
imp 791 80
imp 779 792
imp 793 80
imp 794 80
imp 779 795
imp 796 80
+ 164 781
= 798 784
imp 799 80
all 800
imp 801 80
imp 802 80
all 803
imp 804 80
imp 805 80
imp 568 806
imp 807 80
imp 808 80
imp 718 809
imp 810 80
* 5 51
s 812
+ 813 1
= 814 248
imp 815 80
all 816
imp 817 80
+ 253 812
= 108 819
imp 820 80
all 821
imp 822 80
imp 823 80
imp 818 824
imp 825 80
imp 241 826
imp 226 827
all 828
all 829
imp 830 284
imp 831 80
imp 832 80
imp 221 833
imp 834 80
imp 835 80
all 836
imp 837 80
imp 838 80
all 839
imp 840 80
+ 17 781
+ 187 783
= 842 843
imp 844 80
all 845
imp 846 80
imp 847 80
all 848
imp 849 80
imp 850 80
imp 841 851
imp 852 80
imp 853 80
imp 718 854
imp 855 80
imp 856 80
all 857
imp 858 80
imp 859 80
all 860
imp 861 80
imp 811 862
all 863
all 864
imp 865 80
imp 797 866
imp 867 80
+ 473 1
= 869 473
imp 870 80
all 871
imp 872 80
* 472 472
* 473 5
+ 874 875
+ 51 555
= 876 877
imp 878 80
all 879
imp 880 80
imp 881 80
all 882
imp 883 80
imp 884 80
imp 873 885
imp 886 80
imp 887 80
imp 873 888
imp 889 80
= 134 473
imp 891 80
all 892
imp 893 80
= 7 473
imp 895 80
all 896
imp 897 80
+ 164 875
= 899 877
imp 900 80
all 901
imp 902 80
imp 903 80
all 904
imp 905 80
imp 906 80
imp 898 907
imp 908 80
imp 909 80
imp 894 910
imp 911 80
* 5 472
s 913
+ 914 1
= 915 248
imp 916 80
all 917
imp 918 80
+ 253 913
= 108 920
imp 921 80
all 922
imp 923 80
imp 924 80
imp 919 925
imp 926 80
imp 241 927
imp 226 928
all 929
all 930
imp 931 284
imp 932 80
imp 933 80
imp 221 934
imp 935 80
imp 936 80
all 937
imp 938 80
imp 939 80
all 940
imp 941 80
+ 17 875
+ 187 555
= 943 944
imp 945 80
all 946
imp 947 80
imp 948 80
all 949
imp 950 80
imp 951 80
imp 942 952
imp 953 80
imp 954 80
imp 718 955
imp 956 80
imp 957 80
all 958
imp 959 80
imp 960 80
all 961
imp 962 80
imp 912 963
all 964
all 965
imp 966 80
imp 890 967
imp 968 80
s 473
s 970
s 971
s 972
= 134 973
imp 974 80
all 975
imp 976 80
= 7 973
imp 978 80
all 979
imp 980 80
* 973 5
+ 164 982
* 973 1
+ 51 984
= 983 985
imp 986 80
all 987
imp 988 80
imp 989 80
all 990
imp 991 80
imp 992 80
imp 981 993
imp 994 80
imp 995 80
imp 977 996
imp 997 80
+ 186 982
= 999 985
imp 1000 80
all 1001
imp 1002 80
imp 1003 80
all 1004
imp 1005 80
imp 1006 80
imp 981 1007
imp 1008 80
imp 1009 80
imp 981 1010
imp 1011 80
+ 17 982
+ 108 984
= 1013 1014
imp 1015 80
all 1016
imp 1017 80
imp 1018 80
all 1019
imp 1020 80
imp 1021 80
imp 295 1022
imp 340 1022
imp 1024 80
imp 1023 1025
imp 1026 80
all 1027
all 1028
imp 1029 80
imp 1012 1030
imp 1031 80
imp 1032 80
all 1033
imp 1034 80
imp 998 1035
all 1036
all 1037
imp 1038 80
imp 969 1039
imp 1040 80
imp 1041 80
imp 868 1042
imp 1043 80
imp 1044 80
imp 775 1045
imp 1046 80
imp 411 952
imp 1048 80
imp 1049 80
imp 295 952
imp 1051 80
imp 1050 1052
imp 1053 80
all 1054
imp 1055 80
imp 1056 80
all 1057
imp 1058 80
imp 912 1059
all 1060
all 1061
imp 1062 80
imp 912 1063
imp 1064 80
imp 1065 80
all 1066
imp 1067 80
imp 1068 80
all 1069
imp 1070 80
imp 1047 1071
imp 669 668
imp 1047 1073
imp 596 1074
all 1075
imp 1073 80
imp 670 1077
imp 1078 80
imp 554 1079
imp 1047 1080
imp 596 1081
all 1082
hyp
spec 1082 1 1084
mp 596 1085 1084
mp 1047 1086 1084
mp 554 1087 1084
gen 1088
intro 1089
intro 1090
intro 1091
intro 1092
spec 671 1 1084
mp 554 1094 1084
mp 668 1095 1084
intro 1096
mp 670 1084 1097
spec 1075 1 1084
mp 596 1099 1084
mp 1047 1100 1084
mp 669 1101 1084
intro 1102
mp 1073 1098 1103
intro 1104
intro 1105
intro 1106
intro 1107
gen 1108
mp 1083 1093 1109
intro 1110
imp 143 597
imp 1112 80
imp 1113 80
imp 144 448
imp 1115 80
imp 1114 1116
= 473 1
* 473 51
= 1119 555
= 1 5
refl 1
law 1122
subst 1121 1 51 1084 1123
refl 1119
law 1125
subst 1120 51 1 1124 1126
+ 51 51
+ 51 1128
+ 51 1129
= 1 1119
= 1119 1
* 1130 51
= 1133 1
* 1129 51
+ 780 1135
= 1136 1
+ 51 1135
= 1138 451
= 1135 1
* 1128 51
+ 780 1141
= 1142 1
+ 51 1141
= 1144 451
= 1141 1
+ 780 780
= 1147 1
+ 51 780
= 1149 451
spec 53 51 1084
refl 1149
law 1152
subst 1150 780 51 1151 1153
+ 1 780
= 1147 1155
refl 1147
law 1157
subst 1156 780 51 1151 1158
subst 1148 1149 1128 1154 1159
* 1128 1
+ 52 52
= 1161 1162
+ 51 5
* 1164 1
+ 52 56
= 1165 1166
all 1167
spec 77 51 1084
spec 1168 51 1169
spec 1163 51 1170
subst 1146 1147 1128 1160 1171
refl 1144
law 1173
subst 1145 1141 1128 1172 1174
+ 1 1141
= 1142 1176
refl 1142
law 1178
subst 1177 780 51 1151 1179
subst 1143 1144 1129 1175 1180
* 1129 1
+ 52 1161
= 1182 1183
spec 1168 1128 1169
spec 1184 51 1185
subst 1140 1142 1129 1181 1186
refl 1138
law 1188
subst 1139 1135 1129 1187 1189
+ 1 1135
= 1136 1191
refl 1136
law 1193
subst 1192 780 51 1151 1194
subst 1137 1138 1130 1190 1195
* 1130 1
+ 52 1182
= 1197 1198
spec 1168 1129 1169
spec 1199 51 1200
subst 1134 1136 1130 1196 1201
* 1 51
= 1119 1203
+ 1129 51
= 1205 1
+ 1128 51
+ 51 1207
= 1208 451
+ 1128 1
+ 51 451
= 1210 1211
+ 1164 1
+ 51 8
= 1213 1214
all 1215
spec 23 51 1084
spec 1216 51 1217
spec 1212 51 1218
refl 1208
law 1220
subst 1209 1207 1129 1219 1221
+ 1129 1
+ 51 1210
= 1223 1224
spec 1216 1128 1217
spec 1225 51 1226
subst 1206 1208 1130 1222 1227
s 1129
= 1 1205
+ 1129 0
s 1231
= 1232 145
add0 1129
law 1234
refl 1232
law 1236
subst 1233 1231 1129 1235 1237
addS 1129 0
law 1239
subst 1206 1232 1229 1238 1240
refl 1205
law 1242
subst 1230 1205 1229 1241 1243
= 473 145
= 472 1
s 1128
= 1 1207
= 1207 1
+ 1128 0
s 1250
= 1251 145
add0 1128
law 1253
refl 1251
law 1255
subst 1252 1250 1128 1254 1256
addS 1128 0
law 1258
subst 1249 1251 1247 1257 1259
refl 1207
law 1261
subst 1248 1207 1247 1260 1262
= 472 145
= 1 1128
= 1128 1
+ 51 0
s 1267
= 1268 145
add0 51
law 1270
refl 1268
law 1272
subst 1269 1267 51 1271 1273
addS 51 0
law 1275
subst 1266 1268 205 1274 1276
refl 1128
law 1278
subst 1265 1128 205 1277 1279
refl 472
law 1281
subst 1264 205 1128 1280 1282
subst 1246 1247 1207 1263 1283
subst 1246 1207 1129 1219 1284
refl 473
law 1286
subst 1245 472 1129 1285 1287
subst 1118 1229 1205 1244 1288
subst 1118 1205 1130 1228 1289
subst 1204 473 1130 1290 1126
subst 1132 1133 1130 1202 1291
subst 1131 1119 1130 1292 1126
subst 1118 1130 1119 1293 1290
subst 1118 1119 555 1127 1294
= 473 0
imp 1296 80
= 0 473
= 451 473
imp 1299 80
all 1300
imp 1301 80
= 0 1
imp 1303 80
imp 459 1304
spec 141 0 1084
spec 1305 473 1306
+ 51 472
= 1308 473
spec 1300 472 1084
= 1308 1
= 1 473
subst 1312 473 1130 1290 1287
= 1308 451
refl 1308
law 1315
subst 1314 472 1129 1285 1316
subst 1311 1130 473 1313 1317
mp 1309 1310 1318
intro 1319
mp 1302 1307 1320
subst 1312 473 0 1084 1287
mp 1298 1321 1322
intro 1323
mp 1297 1084 1324
mp 1047 1084 1084
mp 1071 1325 1326
intro 1327
intro 1328
subst 1117 473 555 1295 1329
intro 1330
mp 144 1084 1084
mp 576 1331 1332
mp 668 1084 1333
intro 1334
* 473 0
= 1336 555
subst 1121 1 0 1084 1123
refl 1336
law 1339
subst 1337 0 1 1338 1340
= 1 1336
= 1336 1
* 1130 0
mul0 1130
law 1345
* 1 0
= 1336 1347
subst 1348 473 1130 1290 1340
subst 1343 1344 0 1346 1349
subst 1342 1336 0 1350 1340
subst 1303 1336 555 1341 1351
= 0 0
imp 1353 597
imp 1354 80
refl 0
law 1356
mp 1353 1084 1357
mp 596 1358 1084
intro 1359
mp 1355 1084 1360
intro 1361
dne 1362
intro 1363
subst 1117 0 555 1352 1364
mp 668 1084 1365
intro 1366
mp 144 1335 1367
intro 1368
dne 1369
intro 1370
intro 1371
intro 1372
gen 1373
mp 1076 1111 1374
intro 1375
* 472 17
+ 1377 875
= 1378 877
imp 1379 80
all 1380
imp 1381 80
imp 1382 80
all 1383
imp 1384 80
imp 1385 80
imp 898 1386
imp 1387 80
imp 1388 80
imp 873 1389
imp 1390 80
imp 955 1052
imp 1392 80
all 1393
imp 1394 80
imp 1395 80
all 1396
imp 1397 80
imp 912 1398
all 1399
all 1400
imp 1401 80
imp 1391 1402
imp 1403 80
imp 1404 80
all 1405
imp 1406 80
spec 1069 472 1084
imp 955 954
imp 1409 80
all 1410
imp 1411 80
imp 1412 80
all 1413
imp 1414 80
imp 912 1415
all 1416
all 1417
imp 1418 80
imp 890 1419
imp 1420 80
spec 1405 472 1084
mp 1044 1084 1084
intro 1423
intro 1424
mp 1046 1084 1425
intro 1426
dne 1427
mp 1041 1084 1084
intro 1429
intro 1430
mp 1043 1428 1431
intro 1432
dne 1433
mp 969 1084 1084
intro 1435
intro 1436
mp 1040 1434 1437
intro 1438
dne 1439
mp 890 1084 1084
intro 1441
intro 1442
mp 968 1440 1443
intro 1444
dne 1445
mp 890 1084 1446
= 267 473
imp 1448 80
all 1449
imp 1450 80
+ 114 875
= 1452 877
imp 1453 80
all 1454
imp 1455 80
imp 1456 80
all 1457
imp 1458 80
imp 1459 80
imp 898 1460
imp 1461 80
imp 1462 80
imp 1451 1463
imp 1464 80
+ 222 555
= 943 1466
imp 1467 80
all 1468
imp 1469 80
imp 1470 80
all 1471
imp 1472 80
imp 1473 80
imp 942 1474
imp 1475 80
imp 1476 80
imp 718 1477
imp 1478 80
imp 1479 80
all 1480
imp 1481 80
imp 1482 80
all 1483
imp 1484 80
imp 1465 1485
mp 966 1084 1084
intro 1487
intro 1488
mp 968 1440 1489
intro 1490
dne 1491
spec 965 5 1492
spec 1486 1 1493
mp 912 1494 1084
imp 1477 1476
imp 1496 80
all 1497
imp 1498 80
imp 1499 80
all 1500
imp 1501 80
+ 296 555
= 943 1503
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
all 1508
imp 1509 80
imp 1510 80
imp 942 1511
imp 1512 80
imp 1513 80
imp 1514 1513
imp 1515 80
all 1516
imp 1517 80
imp 1518 80
all 1519
imp 1520 80
= 134 296
imp 1522 80
all 1523
imp 1524 80
imp 1525 928
all 1526
all 1527
s 187
* 1529 5
s 1530
= 267 1531
imp 1532 80
all 1533
imp 1534 80
* 1 1531
+ 1536 93
= 17 1537
imp 1538 80
all 1539
imp 1540 80
imp 1541 80
imp 1535 1542
imp 1543 80
imp 1544 80
imp 1528 1545
imp 1546 80
imp 1547 80
imp 221 1548
imp 1549 80
imp 1550 80
all 1551
imp 1552 80
imp 1553 80
all 1554
imp 1555 80
imp 1556 1474
imp 1557 80
imp 1558 80
imp 1559 1558
imp 1560 80
all 1561
imp 1562 80
spec 1519 5 1084
spec 1561 1 1084
mp 942 1084 1084
mp 951 1566 1084
intro 1567
mp 954 1084 1568
intro 1569
dne 1570
intro 1571
mp 1409 1565 1572
intro 1573
mp 1563 1564 1574
intro 1575
intro 1576
mp 951 1084 1084
intro 1578
intro 1579
mp 953 1084 1580
intro 1581
dne 1582
mp 951 1577 1583
intro 1584
intro 1566
intro 1586
mp 953 1084 1587
intro 1588
dne 1589
mp 942 1585 1590
intro 1591
mp 954 1084 1084
intro 1593
intro 1594
mp 956 1084 1595
intro 1596
dne 1597
mp 954 1592 1598
intro 1599
mp 718 1084 1084
intro 1601
intro 1602
mp 956 1084 1603
intro 1604
dne 1605
mp 718 1600 1606
intro 1607
mp 957 1608 1084
mp 1521 1084 1609
intro 1610
gen 1611
mp 959 1084 1612
intro 1613
dne 1614
mp 1502 1084 1615
intro 1616
gen 1617
mp 962 1495 1618
intro 1619
dne 1620
intro 1621
gen 1622
gen 1623
mp 1418 1447 1624
intro 1625
mp 1421 1422 1626
intro 1627
mp 1407 1408 1628
intro 1629
intro 1630
mp 1072 1376 1631
intro 1632
imp 576 80
all 549
all 1635
spec 449 555 1084
= 93 0
imp 1638 80
= 93 51
imp 1640 80
= 267 483
imp 1642 80
all 1643
imp 1644 80
+ 114 506
= 1646 509
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 1653 80
imp 504 1654
imp 1655 80
imp 1656 80
imp 1645 1657
imp 1658 80
+ 186 611
= 1660 614
imp 1661 80
all 1662
imp 1663 80
imp 1664 80
all 1665
imp 1666 80
imp 1667 80
imp 609 1668
imp 1669 80
imp 1670 80
imp 609 1671
imp 1672 80
+ 108 631
= 630 1674
imp 1675 80
all 1676
imp 1677 80
imp 1678 80
all 1679
imp 1680 80
imp 1681 80
imp 411 1682
imp 340 1682
imp 1684 80
imp 1683 1685
imp 1686 80
all 1687
all 1688
imp 1689 80
imp 1673 1690
imp 1691 80
imp 1692 80
all 1693
imp 1694 80
imp 1659 1695
imp 1641 1696
imp 1639 1697
= 108 0
imp 1699 80
= 108 51
imp 1701 80
= 7 610
imp 1703 80
all 1704
imp 1705 80
+ 186 524
+ 51 526
= 1707 1708
imp 1709 80
all 1710
imp 1711 80
imp 1712 80
all 1713
imp 1714 80
imp 1715 80
imp 1706 1716
imp 1717 80
imp 1718 80
imp 1706 1719
imp 1720 80
* 473 242
* 1722 5
+ 17 1723
* 1722 1
+ 108 1725
= 1724 1726
imp 1727 80
all 1728
imp 1729 80
imp 1730 80
all 1731
imp 1732 80
imp 1733 80
imp 295 1734
imp 340 1734
imp 1736 80
imp 1735 1737
imp 1738 80
all 1739
all 1740
imp 1741 80
imp 1721 1742
imp 1743 80
imp 1744 80
all 1745
imp 1746 80
imp 627 1747
imp 1702 1748
imp 1700 1749
all 1750
spec 553 17 1084
spec 1751 5 1752
spec 1698 1 1753
mp 469 1754 1084
mp 471 1755 1084
mp 500 1756 1084
intro 1757
gen 1758
gen 1759
mp 1636 1637 1760
= 0 555
= 451 875
imp 1763 80
all 1764
imp 1765 80
spec 1305 555 1306
imp 459 1766
imp 1302 1768
spec 466 473 1084
spec 1769 1 1770
mp 1302 1771 1320
imp 1304 459
imp 83 1773
spec 154 0 1084
spec 1774 1 1775
spec 83 1 1084
mp 83 1776 1777
subst 143 0 1 1084 1357
mp 143 1084 1779
intro 1780
mp 1304 1778 1781
mp 459 1772 1782
mp 1766 1767 1783
= 1 875
refl 555
law 1786
subst 1785 555 0 1084 1787
mp 1762 1784 1788
intro 1789
mp 556 1084 1084
intro 1791
intro 1792
mp 598 1084 1793
intro 1794
dne 1795
mp 556 1790 1796
intro 1797
mp 600 1084 1798
mp 664 1084 1084
intro 1800
intro 1801
mp 666 1799 1802
intro 1803
dne 1804
mp 664 1761 1805
intro 1806
dne 1807
mp 669 1084 1808
intro 1809
intro 1084
mp 669 1084 1811
intro 1812
mp 1634 1810 1813
intro 1814
dne 1815
mp 669 1084 1816
intro 1817
mp 143 1084 1084
intro 1819
dne 1820
intro 1821
mp 669 1084 1822
intro 1823
mp 144 1818 1824
intro 1825
dne 1826
intro 1827
intro 1828
gen 1829
mp 672 1633 1830
intro 1831
+ 780 1
= 1833 66
imp 1834 80
all 1835
imp 1836 80
= 451 780
imp 1838 80
all 1839
imp 1840 80
= 1833 5
imp 1842 80
all 1843
imp 1844 80
imp 1845 459
imp 1841 1846
imp 89 459
imp 455 1848
all 1849
spec 106 51 1084
spec 1850 780 1851
spec 1847 56 1852
= 51 780
= 51 1
imp 1855 459
spec 91 51 1084
spec 1856 780 1857
= 1 780
refl 780
law 1860
subst 1859 780 51 1151 1861
mp 1854 1858 1862
mp 1841 1853 1863
= 451 93
imp 1865 80
all 1866
imp 1867 80
= 1833 116
imp 1869 80
all 1870
imp 1871 80
imp 459 1872
imp 1868 1873
= 451 108
imp 1875 80
all 1876
imp 1877 80
* 51 17
+ 1879 1
= 1880 165
imp 1881 80
all 1882
imp 1883 80
imp 89 1884
imp 1878 1885
all 1886
= 1880 116
imp 1888 80
all 1889
imp 1890 80
imp 89 1891
imp 1868 1892
all 1893
all 1894
spec 125 51 1084
spec 1895 5 1896
spec 1887 51 1897
spec 1874 1 1898
mp 455 1899 1084
mp 459 1900 1084
mp 1837 1864 1901
intro 1902
intro 1903
gen 1904
gen 1905
mp 467 1832 1906
intro 1907
= 267 108
imp 1909 80
all 1910
imp 1911 80
+ 114 188
= 1913 191
imp 1914 80
all 1915
imp 1916 80
imp 1917 80
all 1918
imp 1919 80
imp 1920 80
imp 185 1921
imp 1922 80
imp 1923 80
imp 1912 1924
imp 1925 80
+ 186 364
= 1927 367
imp 1928 80
all 1929
imp 1930 80
imp 1931 80
all 1932
imp 1933 80
imp 1934 80
imp 363 1935
imp 1936 80
imp 1937 80
imp 363 1938
imp 1939 80
+ 108 414
= 413 1941
imp 1942 80
all 1943
imp 1944 80
imp 1945 80
all 1946
imp 1947 80
imp 1948 80
imp 411 1949
imp 340 1949
imp 1951 80
imp 1950 1952
imp 1953 80
all 1954
all 1955
imp 1956 80
imp 1940 1957
imp 1958 80
imp 1959 80
all 1960
imp 1961 80
imp 1926 1962
= 7 222
imp 1964 80
all 1965
imp 1966 80
+ 186 297
+ 51 299
= 1968 1969
imp 1970 80
all 1971
imp 1972 80
imp 1973 80
all 1974
imp 1975 80
imp 1976 80
imp 1967 1977
imp 1978 80
imp 1979 80
imp 1967 1980
imp 1981 80
* 242 5
+ 17 1983
* 242 1
+ 108 1985
= 1984 1986
imp 1987 80
all 1988
imp 1989 80
imp 1990 80
all 1991
imp 1992 80
imp 1993 80
imp 295 1994
imp 340 1994
imp 1996 80
imp 1995 1997
imp 1998 80
all 1999
all 2000
imp 2001 80
imp 1982 2002
imp 2003 80
imp 2004 80
all 2005
imp 2006 80
imp 380 2007
all 2008
spec 2009 5 1084
spec 1963 1 2010
mp 181 2011 1084
imp 309 80
imp 2013 80
imp 2014 342
imp 2015 80
all 2016
imp 2017 80
imp 2018 80
all 2019
+ 164 297
= 2021 1969
imp 2022 80
all 2023
imp 2024 80
imp 2025 80
all 2026
imp 2027 80
imp 2028 80
imp 1967 2029
imp 2030 80
imp 2031 80
imp 226 2032
imp 2033 80
v n11
* 5 2035
s 2036
+ 2037 1
= 2038 248
imp 2039 80
all 2040
imp 2041 80
+ 253 2036
= 108 2043
imp 2044 80
all 2045
imp 2046 80
imp 2047 80
imp 2042 2048
imp 2049 80
imp 241 2050
imp 226 2051
all 2052
all 2053
imp 2054 284
imp 2055 80
imp 2056 80
imp 221 2057
imp 2058 80
imp 2059 80
all 2060
imp 2061 80
imp 2062 80
all 2063
imp 2064 80
+ 187 1985
= 1984 2066
imp 2067 80
all 2068
imp 2069 80
imp 2070 80
all 2071
imp 2072 80
imp 2073 80
imp 2065 2074
imp 2075 80
imp 2076 80
imp 411 2074
imp 2078 80
imp 2077 2079
imp 2080 80
all 2081
imp 2082 80
imp 2083 80
all 2084
imp 2085 80
imp 2034 2086
all 2087
spec 2088 1 1084
spec 436 1 2089
mp 204 2090 1084
imp 1525 397
all 2092
all 2093
imp 2094 1545
imp 2095 80
imp 2096 80
imp 221 2097
imp 2098 80
imp 2099 80
all 2100
imp 2101 80
imp 2102 80
all 2103
imp 2104 80
imp 2105 423
imp 1525 262
all 2107
all 2108
imp 2109 1545
imp 2110 80
imp 2111 80
imp 221 2112
imp 2113 80
imp 2114 80
all 2115
imp 2116 80
imp 2117 80
all 2118
imp 2119 80
imp 2120 423
imp 2121 80
imp 2106 2122
imp 2123 80
+ 222 1985
= 1984 2125
imp 2126 80
all 2127
imp 2128 80
imp 2129 80
all 2130
imp 2131 80
imp 2132 80
imp 2065 2133
imp 411 2133
imp 2135 80
imp 2134 2136
imp 2137 80
all 2138
spec 2139 5 1084
spec 2124 1 2140
mp 341 1084 1084
intro 2142
intro 2143
mp 343 2141 2144
intro 2145
dne 2146
mp 340 1084 1084
intro 2148
intro 2149
mp 341 1084 2150
intro 2151
dne 2152
mp 340 2147 2153
mp 307 1084 1084
intro 2155
intro 2156
mp 341 1084 2157
intro 2158
dne 2159
mp 307 2154 2160
intro 2161
mp 2014 1084 1084
mp 342 2162 2163
mp 80 1084 2164
intro 2165
mp 309 1084 1084
intro 2167
intro 2168
mp 343 2141 2169
intro 2170
dne 2171
mp 295 1084 1084
intro 2173
intro 2174
mp 309 1084 2175
intro 2176
dne 2177
mp 295 2172 2178
mp 309 1084 2157
intro 2180
dne 2181
mp 307 2179 2182
mp 80 1084 2183
intro 2184
mp 2014 2166 2185
intro 2186
dne 2187
mp 80 1084 2188
intro 2189
gen 2190
mp 2017 1084 2191
intro 2192
dne 2193
mp 80 1084 2194
intro 2195
gen 2196
mp 2020 2091 2197
intro 2198
dne 2199
intro 2200
mp 346 1084 1084
intro 2202
intro 2203
mp 348 1084 2204
intro 2205
dne 2206
mp 346 2201 2207
intro 2208
mp 204 1084 1084
intro 2210
intro 2211
mp 348 1084 2212
intro 2213
dne 2214
mp 204 2209 2215
intro 2216
mp 349 2217 1084
mp 80 1084 2218
intro 2219
gen 2220
mp 351 2012 2221
intro 2222
dne 2223
intro 2224
mp 438 1084 1084
intro 2226
intro 2227
mp 440 1084 2228
intro 2229
dne 2230
mp 438 2225 2231
intro 2232
mp 181 1084 1084
intro 2234
intro 2235
mp 440 1084 2236
intro 2237
dne 2238
mp 181 2233 2239
intro 2240
mp 441 2241 1084
mp 80 1084 2242
intro 2243
gen 2244
mp 443 1084 2245
intro 2246
dne 2247
mp 80 1084 2248
intro 2249
gen 2250
mp 446 1084 2251
intro 2252
dne 2253
intro 2254
intro 2255
gen 2256
mp 450 1908 2257
intro 2258
= 267 17
imp 2260 80
all 2261
imp 2262 80
spec 150 1 1084
mp 144 2264 1084
+ 268 1
= 2266 93
imp 2267 80
all 2268
imp 2269 80
spec 2268 1 1084
+ 268 5
= 2272 1
+ 93 5
= 1 93
+ 108 17
= 1 2276
refl 2274
law 2278
subst 2277 2274 17 1084 2279
refl 17
law 2281
subst 2275 17 2274 2280 2282
= 2272 109
= 1 17
refl 5
law 2286
subst 2285 5 145 1084 2287
+ 1 93
+ 51 2289
+ 93 145
+ 108 6
= 1 2292
= 2292 1
+ 93 451
+ 108 1164
= 2296 1
+ 51 94
+ 108 5
+ 51 2299
= 2300 451
+ 1 108
= 109 2302
spec 15 93 1084
spec 2303 1 2304
refl 2298
law 2306
subst 2301 94 2289 2305 2307
+ 108 451
+ 51 109
= 2309 2310
+ 187 8
+ 187 1
+ 5 2313
= 2312 2314
all 2315
spec 34 93 1084
spec 2316 51 2317
spec 2311 1 2318
subst 2297 2298 2290 2308 2319
= 2292 109
= 6 1
+ 1 51
spec 15 1 1084
spec 14 51 2324
+ 5 51
= 1 2326
= 2326 1
+ 1 0
s 2329
+ 5 0
s 2331
= 2332 145
add0 1
law 2334
refl 2330
law 2336
subst 2333 2329 1 2335 2337
addS 1 0
law 2339
subst 2328 2330 145 2338 2340
refl 2323
law 2342
subst 2327 2323 145 2341 2343
subst 2322 2323 451 2325 2344
refl 2291
law 2346
subst 2321 145 451 2345 2347
subst 2294 2295 2290 2320 2348
subst 2293 2291 2290 2349 2347
+ 51 93
+ 2351 1
+ 51 108
+ 2353 5
= 2354 1
+ 2353 1
= 2356 2310
spec 1216 93 1217
spec 2357 1 2358
subst 2355 2298 2290 2308 2359
= 2272 13
= 268 1
spec 2303 51 2304
= 1 577
= 577 1
s 578
s 569
= 2367 145
add0 93
law 2369
refl 2366
law 2371
subst 2368 578 93 2370 2372
addS 93 0
law 2374
subst 2365 2366 266 2373 2375
refl 570
law 2377
subst 2364 570 266 2376 2378
subst 2362 570 2351 2363 2379
refl 267
law 2381
subst 2361 266 2351 2380 2382
subst 2273 2352 2290 2360 2383
subst 2273 2290 2291 2350 2384
subst 2284 145 5 2288 2385
subst 2273 2274 17 2283 2386
mp 2260 2271 2387
intro 2388
mp 2270 1084 2389
intro 2390
gen 2391
mp 148 2265 2392
intro 2393
dne 2394
mp 2263 1084 2395
intro 2396
= 93 1
= 93 94
= 1 578
+ 17 0
add0 17
law 2402
refl 2401
law 2404
subst 2400 2401 17 2403 2405
subst 2399 0 1 1338 2406
subst 2398 25 5 1084 2407
mp 37 1084 2408
intro 2409
dne 2410
mp 2263 1084 2411
intro 2412
mp 144 2397 2413
intro 2414
dne 2415
mp 2263 1084 2416
intro 2417
gen 2418
mp 88 1084 2419
intro 2420
dne 2421
intro 2422
intro 2423
gen 2424
gen 2425
mp 155 2259 2426
intro 2427
= 145 0
imp 2429 80
= 6 145
imp 2431 80
all 2432
imp 2433 80
imp 2430 2434
imp 150 2435
all 2436
imp 1353 80
= 0 145
imp 2439 80
all 2440
imp 2441 80
imp 2438 2442
ind 150
intro 1358
dne 2445
intro 2446
mp 2443 2444 2447
= 145 145
spec 2432 1 1084
refl 145
law 2451
mp 2449 2450 2452
intro 2453
intro 2454
intro 2455
gen 2456
mp 2437 2448 2457
mp 151 2428 2458
intro 2459
= 134 17
imp 2461 80
all 2462
imp 2463 80
spec 131 5 1084
= 8 17
imp 2466 80
all 2467
imp 2468 80
= 267 5
imp 2470 80
all 2471
imp 2472 80
imp 89 2473
imp 2263 2474
= 2266 17
imp 2476 80
all 2477
imp 2478 80
= 2266 5
imp 2480 80
all 2481
imp 2482 80
imp 89 2483
imp 2479 2484
all 2485
spec 106 6 1084
spec 2486 1 2487
spec 2475 5 2488
mp 138 2489 1084
spec 91 1 1084
spec 90 5 2491
subst 2285 5 1 1084 2287
mp 1121 2492 2493
mp 2469 2490 2494
mp 2464 2465 2495
intro 2496
intro 2497
gen 2498
gen 2499
mp 142 2460 2500
intro 2501
nz 1
law 2503
+ 5 145
= 2505 2331
+ 1 6
= 2507 2329
= 6 0
imp 2508 2509
+ 1 133
= 2511 13
= 133 5
imp 2512 2513
all 2514
spec 46 145 1084
spec 2515 0 2516
spec 2510 5 2517
+ 17 6
= 2519 1
+ 133 5
= 2521 1
= 1 2401
add0 5
law 2524
refl 2331
law 2526
subst 2523 2331 5 2525 2527
subst 2522 5 2331 2528 1084
+ 51 13
= 1 2521
+ 51 17
+ 2532 5
= 2533 1
+ 51 18
= 2535 451
= 25 42
spec 15 5 1084
spec 2537 1 2538
refl 1214
law 2540
subst 2536 8 13 2539 2541
+ 2532 1
+ 51 25
= 2543 2544
spec 1216 5 1217
spec 2545 1 2546
subst 2534 1214 2530 2542 2547
= 2521 13
= 133 1
spec 2537 51 2538
+ 17 51
= 1 2552
= 2552 1
s 2401
= 2555 145
refl 2332
law 2557
subst 2556 2331 5 2525 2558
addS 5 0
law 2560
subst 2554 2332 6 2559 2561
refl 2326
law 2563
subst 2553 2326 6 2562 2564
subst 2550 2326 1164 2551 2565
refl 7
law 2567
subst 2549 6 1164 2566 2568
subst 2522 1213 2530 2548 2569
subst 2531 7 2530 2570 2568
+ 5 451
+ 17 1164
= 2573 1
+ 17 451
= 2575 2544
+ 93 8
+ 5 94
= 2577 2578
all 2579
spec 34 5 1084
spec 2580 51 2581
spec 2576 1 2582
subst 2574 1214 2530 2542 2583
= 2519 25
refl 2505
law 2586
subst 2585 145 451 2345 2587
subst 2520 2572 2530 2584 2588
subst 2520 2530 7 2571 2589
subst 2520 7 2331 2529 2590
mp 2506 2518 2591
mp 2429 2504 2592
mp 80 1084 2593
intro 2594
gen 2595
mp 129 1084 2596
intro 2597
dne 2598
intro 2599
gen 2600
mp 132 2502 2601
intro 2602
* 187 93
+ 2604 1
= 2605 114
imp 2606 80
all 2607
imp 2608 80
* 222 108
+ 2610 1
= 2611 2604
imp 2612 80
all 2613
imp 2614 80
* 5 93
+ 2616 167
+ 2604 2617
= 2618 114
spec 2613 2617 1084
* 17 108
+ 2621 61
+ 2610 2622
* 1 93
= 2623 2624
+ 187 5
= 1 187
+ 222 17
= 1 2628
refl 2626
law 2630
subst 2629 2626 108 1084 2631
refl 108
law 2633
subst 2627 108 2626 2632 2634
* 2628 5
+ 2621 2636
+ 2610 2637
* 2628 1
= 2638 2639
= 1 2299
refl 94
law 2642
subst 2641 94 17 1084 2643
subst 2275 17 94 2644 2282
= 2638 1
* 1 187
* 93 187
+ 2616 2648
+ 2647 2649
+ 61 2650
* 2626 94
* 2628 2299
= 1 2653
= 2653 1
+ 5 187
* 2656 2289
+ 17 222
+ 5 108
* 2658 2659
= 2660 1
+ 61 2616
+ 2647 2648
+ 2662 2663
* 5 17
+ 2665 2621
* 5 222
* 108 222
+ 2667 2668
+ 2666 2669
= 2670 1
+ 2616 2663
+ 61 2672
+ 2621 2669
+ 2665 2674
+ 2665 1
= 2675 2676
+ 2667 1
+ 2621 2678
+ 2621 1
+ 2667 2680
= 2679 2681
+ 2648 8
+ 2648 1
+ 5 2684
= 2683 2685
all 2686
spec 34 2616 1084
spec 2687 2647 2688
spec 2682 2648 2689
refl 2673
law 2691
subst 2677 2672 2650 2690 2692
+ 2666 1
+ 2665 2680
= 2694 2695
* 17 93
+ 2697 5
+ 2698 1
+ 2697 8
= 2699 2700
all 2701
spec 23 61 1084
spec 2702 2616 2703
spec 2696 2663 2704
subst 2671 2673 2651 2693 2705
* 5 2289
* 187 2289
+ 2707 2708
* 17 2659
* 222 2659
+ 2710 2711
= 2712 1
+ 2662 2708
+ 2666 2711
= 2715 2694
= 2711 1
+ 190 2604
+ 364 2610
= 2719 1
+ 2647 2604
+ 2667 2610
= 2722 2678
* 1 222
= 366 2724
spec 63 187 1084
spec 2725 93 2726
refl 2721
law 2728
subst 2723 2604 2648 2727 2729
+ 1 2610
= 2719 2731
spec 2725 1 2726
refl 2718
law 2734
subst 2732 190 2647 2733 2735
subst 2720 2721 2663 2730 2736
* 222 8
+ 364 366
= 2738 2739
* 296 8
+ 297 299
= 2741 2742
all 2743
spec 71 187 1084
spec 2744 1 2745
spec 2740 93 2746
subst 2717 2718 2663 2737 2747
refl 2714
law 2749
subst 2716 2708 2663 2748 2750
+ 1 2711
= 2712 2752
= 2710 1
+ 56 2616
+ 66 2621
+ 1 2621
= 2756 2757
* 1 17
= 67 2759
spec 63 5 1084
spec 2760 1 2761
refl 2755
law 2763
subst 2758 56 61 2762 2764
* 93 8
+ 116 561
= 2766 2767
all 2768
spec 71 5 1084
spec 2769 1 2770
spec 69 93 2771
subst 2754 2755 2662 2765 2772
refl 2709
law 2774
subst 2753 2707 2662 2773 2775
subst 2713 2714 2664 2751 2776
* 2658 1
+ 67 366
= 2778 2779
* 2274 1
+ 561 56
= 2781 2782
all 2783
spec 77 5 1084
spec 2784 187 2785
spec 2780 2289 2786
subst 2661 2709 2664 2777 2787
subst 2661 2664 2651 2706 2788
* 2656 94
* 2658 2299
= 2791 2778
refl 2790
law 2793
subst 2792 94 2289 2305 2794
* 1 2299
= 2653 2796
+ 222 1
+ 1 222
= 2798 2799
spec 15 187 1084
spec 2800 5 2801
refl 2652
law 2803
subst 2797 2626 2656 2802 2804
subst 2655 2790 2657 2795 2805
subst 2655 2657 2651 2789 2806
subst 2654 2652 2651 2807 2804
+ 2647 2616
+ 61 2809
+ 2648 2810
+ 2667 2621
+ 2665 2812
+ 2668 2813
= 2814 1
+ 2648 2809
+ 61 2816
+ 2668 2812
+ 2665 2818
= 2819 2676
= 2818 1
+ 2648 2616
+ 2647 2822
+ 2668 2621
+ 2667 2824
= 2825 2678
+ 2668 1
+ 1 2668
= 2827 2828
spec 15 2648 1084
spec 2829 2616 2830
refl 2823
law 2832
subst 2826 2822 2649 2831 2833
+ 2668 2678
+ 2667 2827
= 2835 2836
* 187 296
+ 2838 8
+ 2838 1
+ 5 2840
= 2839 2841
all 2842
spec 34 2648 1084
spec 2843 2647 2844
spec 2837 2616 2845
subst 2821 2823 2650 2834 2846
refl 2817
law 2848
subst 2820 2816 2650 2847 2849
+ 2668 2676
+ 2665 2827
= 2851 2852
spec 2843 61 2844
spec 2853 2809 2854
subst 2815 2817 2651 2850 2855
* 2626 1
+ 2616 2857
+ 2648 2858
+ 2668 2637
= 2860 2827
= 2637 1
+ 61 2647
+ 2616 2863
+ 2665 2667
+ 2621 2865
= 2866 1
+ 2616 2647
+ 61 2868
+ 2621 2667
+ 2665 2870
= 2871 2676
= 2680 2757
spec 15 2616 1084
spec 2873 2647 2874
refl 2869
law 2876
subst 2872 2868 2809 2875 2877
+ 2621 2676
= 2879 2695
spec 2687 61 2688
spec 2880 2647 2881
subst 2867 2869 2810 2878 2882
= 2637 2680
= 2636 1
* 2656 1
* 2658 5
= 2887 1
+ 56 190
+ 66 364
= 2890 1
+ 61 190
+ 2665 364
= 2893 2676
refl 2892
law 2895
subst 2894 190 2647 2733 2896
+ 1 364
= 2890 2898
refl 2889
law 2900
subst 2899 56 61 2762 2901
subst 2891 2892 2863 2897 2902
spec 2780 1 2786
subst 2888 2889 2863 2903 2904
= 2636 61
refl 2857
law 2907
subst 2906 2626 2656 2802 2908
subst 2885 2886 2863 2905 2909
refl 2858
law 2911
subst 2884 2857 2863 2910 2912
subst 2862 2864 2810 2883 2913
refl 2859
law 2915
subst 2861 2858 2810 2914 2916
+ 1 2637
= 2638 2918
+ 2604 2858
refl 2920
law 2921
subst 2919 2604 2648 2727 2922
subst 2646 2859 2811 2917 2923
subst 2646 2811 2651 2856 2924
subst 2646 2651 2652 2808 2925
subst 2640 94 17 2645 2926
subst 2625 2626 108 2635 2927
mp 2619 2620 2928
intro 2929
mp 2615 1084 2930
intro 2931
gen 2932
mp 97 1084 2933
intro 2934
dne 2935
mp 2609 1084 2936
intro 2937
gen 2938
mp 112 1084 2939
intro 2940
dne 2941
intro 2942
intro 2943
gen 2944
gen 2945
gen 2946
gen 2947
mp 126 2603 2948
intro 2949
= 109 17
imp 2951 80
all 2952
imp 2953 80
= 2313 93
imp 2955 80
all 2956
imp 2957 80
+ 108 8
= 2959 17
spec 2956 8 1084
+ 187 18
= 2962 1
= 2962 13
= 1 108
+ 187 17
= 1 2966
refl 2299
law 2968
subst 2967 2299 93 1084 2969
refl 93
law 2971
subst 2965 93 2299 2970 2972
+ 1 2659
+ 2299 1
+ 2966 5
= 1 2976
= 2976 1
+ 2659 1
+ 17 187
+ 2980 5
= 2981 1
+ 5 2302
spec 2580 1 2581
spec 32 108 2984
+ 5 109
+ 17 2626
= 2987 25
+ 1 187
= 2313 2989
spec 15 108 1084
spec 2990 1 2991
refl 2986
law 2993
subst 2988 109 2302 2992 2994
+ 2980 1
+ 17 2313
= 2996 2997
+ 2274 1
= 2999 2577
all 3000
spec 23 5 1084
spec 3001 108 3002
spec 2998 1 3003
subst 2982 2986 2983 2995 3004
subst 2982 2983 2974 2985 3005
= 2976 13
spec 2990 5 2991
refl 2975
law 3009
subst 3007 2299 2659 3008 3010
subst 2978 2979 2974 3006 3011
subst 2977 2975 2974 3012 3010
+ 108 13
+ 5 17
+ 187 3015
= 3016 1
+ 1 2299
+ 5 2966
= 3019 8
refl 3018
law 3021
subst 3020 2299 2659 3008 3022
+ 222 8
+ 5 2798
= 3024 3025
all 3026
spec 34 108 1084
spec 3027 1 3028
spec 2315 5 3029
subst 3017 3018 2974 3023 3030
= 2962 2313
refl 2959
law 3033
subst 3032 8 13 2539 3034
subst 2963 3014 2974 3031 3035
subst 2963 2974 2975 3013 3036
subst 2964 2299 93 2973 3037
subst 2963 94 17 2645 3038
mp 2960 2961 3039
intro 3040
mp 2958 1084 3041
intro 3042
gen 3043
mp 97 1084 3044
intro 3045
dne 3046
mp 2954 1084 3047
intro 3048
gen 3049
mp 97 1084 3050
intro 3051
dne 3052
intro 3053
intro 3054
gen 3055
gen 3056
gen 3057
mp 107 2950 3058
intro 3059
= 2331 1
spec 87 0 1084
= 2401 1
subst 3063 5 1 1084 2525
mp 3061 3062 3064
intro 3065
intro 3066
gen 3067
gen 3068
mp 92 3060 3069
intro 3070
spec 81 1 1084
spec 3 1 1084
mp 3 3072 3073
intro 3074
gen 3075
mp 84 3071 3076
intro 3077
+ 93 17
* 3079 5
= 3080 1
* 1 18
* 5 3079
= 3083 1
+ 2759 61
+ 2616 2665
= 3086 1
+ 67 61
+ 116 2665
+ 116 1
= 3089 3090
spec 63 1 1084
spec 62 5 3092
refl 3088
law 3094
subst 3091 61 56 3093 3095
+ 1 2665
= 3086 3097
spec 62 17 3092
refl 3085
law 3100
subst 3098 2759 67 3099 3101
subst 3087 3088 74 3096 3102
* 5 94
+ 2616 56
= 3104 3105
spec 71 1 1084
spec 70 17 3107
spec 3106 5 3108
subst 3084 3085 74 3103 3109
* 3079 1
* 1 3079
= 3111 3112
spec 63 18 1084
spec 3113 1 3114
subst 3081 3082 74 3110 3115
gen 3116
gen 3117
gen 3118
mp 78 3078 3119
intro 3120
* 17 2505
* 17 145
+ 66 3123
= 3122 3124
imp 69 3125
all 3126
* 5 2329
+ 56 719
= 3128 3129
ind 69
* 17 2331
= 3132 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3136 3137
* 17 0
= 1 3139
mul0 5
law 3141
refl 719
law 3143
subst 3140 719 0 3142 3144
refl 3135
law 3146
subst 3138 0 719 3145 3147
= 1 3136
add0 56
law 3150
subst 3149 3135 56 3151 3147
subst 3134 3135 3129 3148 3152
= 3132 67
refl 3128
law 3155
subst 3154 2329 1 2335 3156
subst 3133 56 3129 3153 3157
mp 3130 3131 3158
* 93 2519
= 3160 1
* 17 9
s 18
* 93 3163
= 3164 1
+ 65 17
* 93 18
+ 3167 93
= 3168 1
+ 68 17
+ 164 116
+ 3171 93
= 3172 1
+ 67 17
+ 66 3174
+ 116 93
+ 164 3176
+ 164 1
= 3177 3178
* 93 6
= 1 3180
mulS 17 1
law 3182
refl 3123
law 3184
subst 3181 3123 3174 3183 3185
refl 3175
law 3187
subst 3179 3174 3123 3186 3188
+ 3171 1
+ 164 3090
= 3190 3191
* 108 93
+ 3193 5
+ 3194 1
+ 3193 8
= 3195 3196
all 3197
spec 23 66 1084
spec 3198 67 3199
spec 3192 17 3200
subst 3173 3175 3124 3189 3201
= 3168 2289
refl 3166
law 3204
subst 3203 65 68 1084 3205
subst 3169 3170 3124 3202 3206
mulS 17 8
law 3208
subst 3165 3166 3124 3207 3209
= 3160 561
addS 5 1
law 3212
refl 3122
law 3214
subst 3211 2505 9 3213 3215
subst 3161 3162 3124 3210 3216
intro 3217
gen 3218
mp 3127 3159 3219
gen 3220
gen 3221
mp 72 3121 3222
intro 3223
* 5 145
* 145 5
= 3225 3226
imp 62 3227
all 3228
= 1347 48
ind 62
= 719 1
* 0 5
= 1 3233
spec 49 1 1084
refl 48
law 3236
subst 3234 48 0 3235 3237
mul0 1
law 3239
subst 3232 0 48 3238 3240
mp 3230 3231 3241
* 17 6
= 3243 1
+ 56 5
+ 66 17
= 3246 1
+ 61 5
* 6 17
= 1 3249
spec 59 1 1084
spec 58 5 3251
refl 3226
law 3253
subst 3250 3226 3248 3252 3254
= 3246 42
refl 3245
law 3257
subst 3256 56 61 1084 3258
subst 3247 3248 3226 3255 3259
mulS 5 1
law 3261
subst 3244 3245 3226 3260 3262
intro 3263
gen 3264
mp 3229 3242 3265
gen 3266
mp 64 3224 3267
intro 3268
* 6 145
+ 3225 145
= 3270 3271
imp 58 3272
all 3273
* 145 0
+ 1347 0
= 3275 3276
ind 58
* 6 0
= 3279 1
+ 719 0
= 1 3281
add0 1347
law 3283
refl 3276
law 3285
subst 3282 3276 1347 3284 3286
= 1 719
refl 1347
law 3289
subst 3288 1347 0 3240 3290
subst 1303 1347 3276 3287 3291
mul0 145
law 3293
subst 3280 0 3276 3292 3294
mp 3277 3278 3295
* 133 6
= 3297 1
+ 55 6
* 133 5
+ 3300 133
= 3301 1
+ 57 6
+ 66 5
+ 3304 133
= 3305 1
+ 57 5
s 3307
+ 3304 17
s 3309
= 3310 1
+ 3245 1
s 3312
+ 3246 5
s 3314
= 3315 1
+ 3245 145
+ 3246 6
= 3318 2507
= 1 3243
refl 3225
law 3321
subst 3320 3225 3245 3262 3322
refl 3317
law 3324
subst 3319 3245 3225 3323 3325
= 1 3318
addS 3245 1
law 3328
subst 3327 3317 3313 3329 3325
subst 3316 3317 3271 3326 3330
= 3310 145
+ 3304 1
+ 3137 5
= 3333 3334
+ 164 5
+ 3336 1
+ 3178 5
= 3337 3338
all 3339
spec 29 56 1084
spec 3340 1 3341
spec 3335 5 3342
refl 3308
law 3344
subst 3332 3307 3312 3343 3345
subst 3311 3313 3271 3331 3346
addS 57 5
law 3348
subst 3306 3308 3271 3347 3349
= 3301 2511
refl 3299
law 3352
subst 3351 55 57 1084 3353
subst 3302 3303 3271 3350 3354
mulS 6 1
law 3356
subst 3298 3299 3271 3355 3357
intro 3358
gen 3359
mp 3274 3296 3360
gen 3361
mp 60 3269 3362
intro 3363
* 51 145
= 3365 145
imp 53 3366
all 3367
* 51 0
= 3369 0
ind 53
mul0 51
law 3372
mp 3370 3371 3373
* 51 6
= 3375 1
+ 52 51
+ 207 51
= 3378 1
+ 52 0
s 3380
+ 207 0
s 3382
= 3383 1
s 52
= 208 145
refl 3385
law 3387
subst 3386 52 1 1084 3388
= 3383 145
add0 52
law 3391
refl 3381
law 3393
subst 3390 3380 52 3392 3394
subst 3384 3385 145 3389 3395
addS 52 0
law 3397
subst 3379 3381 145 3396 3398
mulS 51 1
law 3400
subst 3376 3377 145 3399 3401
intro 3402
gen 3403
mp 3368 3374 3404
mp 54 3364 3405
intro 3406
* 0 145
= 3408 0
imp 49 3409
all 3410
= 677 0
ind 49
mul0 0
law 3414
mp 3412 3413 3415
* 0 6
= 3417 1
+ 48 0
+ 3233 0
= 3420 1
add0 48
law 3422
subst 3421 48 0 1084 3423
mulS 0 1
law 3425
subst 3418 3419 0 3424 3426
intro 3427
gen 3428
mp 3411 3416 3429
mp 50 3407 3430
intro 3431
= 94 25
= 93 17
imp 3433 3434
= 109 8
= 108 5
imp 3436 3437
all 3438
spec 40 17 1084
spec 3439 5 3440
spec 3435 1 3441
= 2274 1
+ 5 93
= 3444 1
spec 14 5 2324
subst 3445 13 8 3446 1084
= 94 2289
spec 15 17 1084
spec 3448 1 3449
subst 3443 42 8 3447 3450
mp 36 3442 3451
intro 3452
gen 3453
gen 3454
gen 3455
mp 47 3432 3456
intro 3457
+ 17 145
= 3459 2505
imp 3460 37
imp 38 3461
all 3462
= 2331 2329
imp 3464 85
ind 38
= 17 1
subst 3063 2329 1 2335 1084
subst 3467 2331 1 3468 2528
intro 3469
mp 3465 3466 3470
s 25
= 3472 9
inj 25 8
law 3474
s 2274
= 3476 1
+ 93 6
= 3478 1
subst 3479 2505 9 3213 1084
= 1 3478
addS 17 1
law 3482
refl 3459
law 3484
subst 3481 3459 3472 3483 3485
subst 3477 3459 9 3480 3486
mp 3473 3475 3487
mp 36 1084 3488
intro 3489
intro 3490
gen 3491
mp 3463 3471 3492
gen 3493
gen 3494
mp 41 3458 3495
intro 3496
+ 93 18
= 3498 1
+ 3079 5
= 3500 1
+ 3015 1
+ 17 93
+ 3503 1
+ 17 94
= 3504 3505
spec 3001 17 3002
spec 3506 1 3507
= 3500 13
spec 3448 5 3449
refl 19
law 3511
subst 3509 18 3015 3510 3512
subst 3501 3502 31 3508 3513
= 1 3500
+ 3079 1
+ 93 25
= 3516 3517
= 2975 2959
all 3519
spec 23 17 1084
spec 3520 5 3521
spec 3518 1 3522
subst 3515 19 20 3523 3512
subst 3499 19 31 3514 3524
gen 3525
gen 3526
gen 3527
mp 35 3497 3528
intro 3529
+ 17 13
+ 2274 17
= 1 3532
spec 3520 1 3521
spec 3000 5 3534
refl 26
law 3536
subst 3533 26 3531 3535 3537
= 3498 94
refl 20
law 3540
subst 3539 8 13 2539 3541
subst 3499 3531 26 3538 3542
subst 3501 20 26 3543 3523
gen 3544
gen 3545
gen 3546
mp 30 3530 3547
intro 3548
+ 18 145
+ 17 2505
= 3550 3551
imp 21 3552
all 3553
+ 8 0
+ 5 2329
= 3555 3556
ind 21
+ 18 0
= 3559 1
= 18 25
= 1 2331
refl 2329
law 3563
subst 3562 2329 1 2335 3564
refl 8
law 3566
subst 3561 1 2329 3565 3567
add0 8
law 3569
subst 3560 8 3556 3568 3570
mp 3557 3558 3571
+ 3079 6
= 3573 1
s 19
s 3500
= 3576 1
s 20
s 3498
= 3579 1
+ 17 9
+ 93 3163
= 3582 94
= 1 2519
subst 3584 2505 9 3213 2587
refl 3581
law 3586
subst 3583 9 2505 3585 3587
= 1 3582
addS 17 8
law 3590
subst 3589 3581 3578 3591 3587
subst 3580 3581 3551 3588 3592
= 3576 145
refl 3575
law 3595
subst 3594 19 20 1084 3596
subst 3577 3578 3551 3593 3597
addS 18 1
law 3599
subst 3574 3575 3551 3598 3600
intro 3601
gen 3602
mp 3554 3572 3603
gen 3604
gen 3605
mp 24 3549 3606
intro 3607
+ 145 5
= 2505 3609
imp 14 3610
all 3611
= 2329 2
ind 14
+ 0 5
= 1 3615
refl 2
law 3617
subst 3616 2 1 3073 3618
subst 3061 1 2 3619 2335
mp 3613 3614 3620
= 3163 1
s 13
+ 6 17
= 1 3624
spec 11 1 1084
spec 10 5 3626
refl 3609
law 3628
subst 3625 3609 3623 3627 3629
= 3163 145
refl 9
law 3632
subst 3631 8 13 1084 3633
subst 3622 3623 3609 3630 3634
subst 2520 9 3609 3635 3213
intro 3636
gen 3637
mp 3612 3621 3638
gen 3639
mp 16 3608 3640
intro 3641
+ 6 145
s 2505
= 3643 3644
imp 10 3645
all 3646
+ 145 0
= 3648 2330
ind 10
+ 6 0
= 3651 1
subst 2431 1 2329 3565 2452
add0 145
law 3654
subst 3652 145 2330 3653 3655
mp 3649 3650 3656
+ 133 6
= 3658 1
s 7
s 2521
= 3661 1
s 9
s 3163
= 3664 145
refl 3663
law 3666
subst 3665 9 2505 3585 3667
= 3661 145
refl 3660
law 3670
subst 3669 7 9 1084 3671
subst 3662 3663 3644 3668 3672
addS 6 1
law 3674
subst 3659 3660 3644 3673 3675
intro 3676
gen 3677
mp 3647 3657 3678
gen 3679
mp 12 3642 3680
intro 3681
+ 0 145
= 3683 145
imp 3 3684
all 3685
+ 0 0
= 3687 0
ind 3
add0 0
law 3690
mp 3688 3689 3691
+ 0 6
= 3693 1
s 2
s 3615
= 3696 145
refl 3695
law 3698
subst 3697 2 1 1084 3699
addS 0 1
law 3701
subst 3694 3695 145 3700 3702
intro 3703
gen 3704
mp 3686 3692 3705
mp 4 3682 3706"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((((n0 * n2) + (n1 * n3)) + 0) = (((n1 * n2) + (n0 * n3)) + (Nat.succ 0))) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n4 = 0) → (((n0 + 0) = (n1 + (Nat.succ 0))) → False)) → False) → False) → (((n4 = (Nat.succ 0)) → (((n0 + (Nat.succ 0)) = (n1 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → (((((((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, ((((0 * 0) + ((Nat.succ 0) * n0)) = ((Nat.succ 0) + ((Nat.succ 0) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ 0) * n2)) = ((Nat.succ 0) + ((Nat.succ 0) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ 0) * n4)) = (n0 + ((Nat.succ 0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → (((((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ 0) * (Nat.succ 0)) + ((Nat.succ (Nat.succ 0)) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = (n0 + ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → (((((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = (n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))) → False)) → False) → False)) → False) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))) → False)) → False) → False)) → False) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))) → (∀ n0 : Nat, ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((((n0 * n2) + (n1 * n3)) + 0) = (((n1 * n2) + (n0 * n3)) + (Nat.succ 0))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((n4 = 0) ∧ ((n0 + 0) = (n1 + (Nat.succ 0)))) → False) → ((n4 = (Nat.succ 0)) ∧ ((n0 + (Nat.succ 0)) = (n1 + 0))))))))))))) → (((((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ (∃ n0 : Nat, (∃ n1 : Nat, (((0 * 0) + ((Nat.succ 0) * n0)) = ((Nat.succ 0) + ((Nat.succ 0) * n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ 0))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ 0) * n2)) = ((Nat.succ 0) + ((Nat.succ 0) * n3))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * 0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ 0) * n4)) = (n0 + ((Nat.succ 0) * n5))))))))))))) ∧ ((((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n0 : Nat, (∃ n1 : Nat, ((((Nat.succ 0) * (Nat.succ 0)) + ((Nat.succ (Nat.succ 0)) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n3))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = (n0 + ((Nat.succ (Nat.succ 0)) * n5))))))))))))) ∧ ((((∃ n0 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n0 : Nat, (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = (n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3))))))) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))))) → False)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))))))) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) → (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5))))))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))))))) → False))))))))))) → (∀ n0 : Nat, ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))))))))))))))))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) ∧ ((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))))))))))))))))))))))) :=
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
