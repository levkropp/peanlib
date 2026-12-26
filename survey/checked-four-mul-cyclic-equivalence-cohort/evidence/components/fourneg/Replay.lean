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
  peanis_table% "z
s 0
s 1
s 2
v n0
+ 3 4
v n2
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n1
= 5 12
imp 13 8
all 14
imp 15 8
* 12 4
v n3
= 17 18
imp 19 8
all 20
imp 21 8
= 17 6
imp 23 8
all 24
imp 25 8
= 4 1
imp 26 27
imp 22 28
all 29
s 6
+ 31 4
v n4
* 33 18
= 32 34
imp 35 8
all 36
imp 37 8
s 12
+ 39 4
= 40 34
imp 41 8
all 42
imp 43 8
* 18 6
v n5
* 46 33
* 47 12
+ 45 48
* 47 4
+ 1 50
= 49 51
imp 52 8
all 53
imp 54 8
imp 55 8
all 56
imp 57 8
imp 58 8
imp 44 59
imp 60 8
imp 61 8
imp 38 62
imp 63 8
= 40 47
imp 65 8
all 66
imp 67 8
* 6 6
v n6
* 70 46
* 71 12
+ 69 72
* 71 4
+ 1 74
= 73 75
imp 76 8
all 77
imp 78 8
imp 79 8
all 80
imp 81 8
imp 82 8
imp 68 83
imp 84 8
imp 85 8
imp 68 86
imp 87 8
+ 2 4
* 1 12
s 90
= 89 91
imp 92 8
all 93
imp 94 8
* 4 91
+ 96 1
= 6 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
= 32 70
imp 105 8
all 106
imp 107 8
* 31 18
s 109
= 40 110
imp 111 8
all 112
imp 113 8
* 4 110
+ 115 12
= 33 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 114 121
imp 122 8
v n9
* 12 124
s 125
+ 126 4
s 31
* 128 18
s 129
= 127 130
imp 131 8
all 132
imp 133 8
* 4 130
+ 135 125
= 33 136
imp 137 8
all 138
imp 139 8
imp 140 8
imp 134 141
imp 142 8
imp 123 143
imp 108 144
all 145
all 146
s 18
+ 148 4
s 33
* 150 12
s 151
= 149 152
imp 153 8
all 154
imp 155 8
* 4 152
+ 157 18
= 6 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 165 8
imp 147 166
imp 167 8
imp 168 8
imp 104 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n8
v n7
* 178 179
* 180 12
+ 6 181
* 180 4
+ 33 183
= 182 184
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
imp 177 192
* 12 178
s 194
+ 195 4
= 196 130
imp 197 8
all 198
imp 199 8
+ 135 194
= 33 201
imp 202 8
all 203
imp 204 8
imp 205 8
imp 200 206
imp 207 8
imp 123 208
imp 108 209
all 210
all 211
imp 212 166
imp 213 8
imp 214 8
imp 104 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 192
imp 224 8
imp 193 225
imp 226 8
all 227
all 228
imp 229 8
imp 88 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 64 235
all 236
all 237
imp 30 238
imp 16 239
imp 11 240
all 241
all 242
s 3
s 244
s 245
s 246
s 247
* 248 148
= 32 249
imp 250 8
all 251
imp 252 8
= 40 249
imp 254 8
all 255
imp 256 8
* 248 150
* 258 12
+ 45 259
* 258 4
+ 1 261
= 260 262
imp 263 8
all 264
imp 265 8
imp 266 8
all 267
imp 268 8
imp 269 8
imp 257 270
imp 271 8
imp 272 8
imp 253 273
imp 274 8
= 40 258
imp 276 8
all 277
imp 278 8
s 46
* 248 280
* 281 12
+ 69 282
* 281 4
+ 1 284
= 283 285
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
imp 279 293
imp 294 8
imp 295 8
imp 279 296
imp 297 8
s 179
* 248 299
* 300 12
+ 6 301
* 300 4
+ 33 303
= 302 304
imp 305 8
all 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
imp 177 312
imp 223 312
imp 314 8
imp 313 315
imp 316 8
all 317
all 318
imp 319 8
imp 298 320
imp 321 8
imp 322 8
all 323
imp 324 8
imp 275 325
all 326
all 327
all 328
= 6 0
imp 330 8
= 6 1
imp 332 8
* 244 18
= 32 334
imp 335 8
all 336
imp 337 8
= 40 334
imp 339 8
all 340
imp 341 8
* 244 33
* 343 12
+ 45 344
* 343 4
+ 1 346
= 345 347
imp 348 8
all 349
imp 350 8
imp 351 8
all 352
imp 353 8
imp 354 8
imp 342 355
imp 356 8
imp 357 8
imp 338 358
imp 359 8
= 40 343
imp 361 8
all 362
imp 363 8
* 244 46
* 365 12
+ 69 366
* 365 4
+ 1 368
= 367 369
imp 370 8
all 371
imp 372 8
imp 373 8
all 374
imp 375 8
imp 376 8
imp 364 377
imp 378 8
imp 379 8
imp 364 380
imp 381 8
* 244 179
* 383 12
+ 6 384
* 383 4
+ 33 386
= 385 387
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 394 8
imp 177 395
imp 223 395
imp 397 8
imp 396 398
imp 399 8
all 400
all 401
imp 402 8
imp 382 403
imp 404 8
imp 405 8
all 406
imp 407 8
imp 360 408
imp 333 409
imp 331 410
all 411
all 412
all 413
imp 329 414
imp 243 415"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 5 0
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
= 7 142
imp 302 89
all 303
imp 304 89
* 127 17
+ 306 1
= 307 142
imp 308 89
imp 305 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 301 314
imp 315 89
imp 297 316
imp 317 89
imp 285 318
all 319
all 320
all 321
all 322
imp 296 206
= 246 17
imp 325 89
all 326
imp 327 89
imp 328 288
imp 329 89
imp 324 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
= 1 127
imp 295 338
* 127 1
+ 340 5
= 341 142
imp 342 89
all 343
imp 344 89
imp 345 89
imp 280 346
imp 347 89
imp 301 348
imp 349 89
imp 339 350
imp 351 89
imp 285 352
all 353
all 354
all 355
all 356
= 1 17
imp 296 358
= 7 17
imp 360 89
all 361
imp 362 89
+ 70 5
= 364 127
imp 365 89
all 366
imp 367 89
imp 368 89
imp 363 369
imp 370 89
imp 328 371
imp 372 89
imp 359 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
imp 188 123
all 381
all 382
s 51
= 384 0
= 1 5
imp 385 386
= 246 384
imp 388 89
all 389
imp 390 89
= 7 384
imp 392 89
all 393
imp 394 89
* 384 1
+ 396 5
= 397 17
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
imp 391 404
imp 405 89
imp 387 406
imp 407 89
= 1 51
imp 207 409
imp 408 410
all 411
all 412
+ 1 1
= 5 414
imp 415 89
all 416
imp 417 89
= 396 5
imp 419 89
all 420
imp 421 89
imp 418 422
imp 422 418
imp 424 89
imp 423 425
imp 426 89
all 427
imp 231 89
all 429
imp 430 89
imp 431 206
all 432
= 340 17
imp 434 89
all 435
imp 436 89
= 340 18
imp 438 89
all 439
imp 440 89
= 340 5
imp 442 89
all 443
imp 444 89
imp 441 445
imp 437 446
all 447
all 448
all 449
imp 441 437
imp 445 451
all 452
all 453
all 454
+ 17 163
+ 0 340
= 456 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
= 70 5
imp 465 89
all 466
imp 467 89
imp 464 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
imp 215 363
all 496
all 497
s 142
+ 499 1
v n5
s 501
= 500 502
imp 503 89
all 504
imp 505 89
* 499 5
+ 507 127
= 508 501
* 499 1
+ 510 17
= 511 501
imp 512 219
imp 509 513
imp 506 514
all 515
all 516
all 517
all 518
all 519
all 520
+ 258 1
= 522 501
imp 523 89
all 524
imp 525 89
* 142 127
+ 527 17
= 528 501
imp 529 89
imp 526 530
imp 531 89
= 7 501
imp 533 89
all 534
imp 535 89
+ 472 1
= 537 501
imp 538 89
imp 536 539
imp 540 89
= 127 5
= 17 1
imp 543 89
imp 542 544
imp 545 89
imp 541 546
imp 532 547
all 548
all 549
all 550
all 551
all 552
all 553
imp 352 285
imp 318 555
imp 301 556
all 557
all 558
all 559
all 560
imp 352 282
imp 318 562
all 563
all 564
all 565
all 566
+ 142 340
= 456 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 375 575
all 576
all 577
all 578
= 25 69
imp 580 89
all 581
imp 582 89
imp 250 583
all 584
all 585
imp 207 123
imp 468 587
all 588
all 589
+ 17 142
* 501 5
+ 591 592
+ 17 127
* 501 1
+ 594 595
= 593 596
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
+ 142 592
+ 127 595
= 604 605
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 603 612
all 613
all 614
all 615
all 616
imp 612 603
all 618
all 619
all 620
all 621
imp 468 464
all 623
all 624
+ 127 17
+ 626 474
= 473 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 445
imp 445 634
imp 636 89
imp 635 637
imp 638 89
all 639
all 640
all 641
+ 594 1
= 643 5
imp 644 89
all 645
imp 646 89
imp 201 647
imp 482 648
all 649
all 650
all 651
+ 5 127
= 184 653
imp 654 89
all 655
imp 656 89
imp 657 123
imp 482 658
all 659
all 660
all 661
= 184 127
imp 663 89
all 664
imp 665 89
imp 280 119
imp 666 667
imp 482 668
all 669
all 670
all 671
+ 127 592
+ 17 595
= 673 674
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
= 604 674
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 681 688
imp 612 689
all 690
all 691
all 692
all 693
+ 17 340
= 456 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
all 702
all 703
* 0 5
+ 127 705
+ 17 48
= 706 707
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 119
imp 119 714
imp 716 89
imp 715 717
imp 718 89
all 719
all 720
= 142 0
= 5 127
imp 722 723
= 246 501
imp 725 89
all 726
imp 727 89
= 184 501
imp 729 89
all 730
imp 731 89
+ 595 17
= 733 142
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
imp 728 740
imp 741 89
imp 724 742
imp 743 89
imp 722 358
+ 595 5
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 536 751
imp 752 89
imp 728 753
imp 754 89
imp 745 755
imp 756 89
v n6
* 758 5
+ 501 759
* 758 1
+ 142 761
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 119
imp 119 769
imp 771 89
imp 770 772
imp 773 89
imp 757 774
imp 744 775
all 776
all 777
all 778
all 779
all 780
imp 295 723
+ 340 17
= 783 142
imp 784 89
all 785
imp 786 89
imp 787 89
imp 666 788
imp 789 89
imp 301 790
imp 791 89
imp 782 792
imp 793 89
imp 352 119
imp 794 795
all 796
all 797
all 798
all 799
= 364 0
imp 801 89
all 802
imp 803 89
imp 804 89
imp 363 805
imp 806 89
imp 328 807
imp 808 89
imp 324 809
imp 810 89
imp 811 206
all 812
all 813
= 70 127
imp 815 89
all 816
imp 817 89
imp 206 818
imp 818 206
imp 820 89
imp 819 821
imp 822 89
imp 375 823
all 824
all 825
all 826
+ 142 69
+ 127 70
= 828 829
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 296 338
= 364 142
imp 838 89
all 839
imp 840 89
imp 841 89
imp 363 842
imp 843 89
imp 328 844
imp 845 89
imp 837 846
imp 847 89
imp 848 358
all 849
imp 201 850
imp 836 851
all 852
all 853
all 854
imp 408 206
all 856
imp 418 857
imp 857 418
imp 859 89
imp 858 860
imp 861 89
all 862
imp 418 89
imp 408 409
all 865
imp 864 866
imp 866 864
imp 868 89
imp 867 869
imp 870 89
all 871
* 384 5
+ 873 51
= 396 874
imp 875 89
all 876
all 877
imp 877 89
imp 879 89
all 880
= 874 414
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
+ 396 51
= 5 888
imp 889 89
all 890
imp 891 89
imp 864 892
imp 892 864
imp 894 89
imp 893 895
imp 896 89
all 897
imp 892 89
imp 899 418
imp 418 899
imp 901 89
imp 900 902
imp 903 89
all 904
s 384
+ 906 1
= 907 17
imp 908 89
all 909
imp 910 89
= 907 5
imp 912 89
all 913
imp 914 89
= 59 127
imp 916 89
all 917
imp 918 89
= 59 17
imp 920 89
all 921
imp 922 89
imp 923 409
imp 919 924
all 925
= 184 527
imp 927 89
all 928
imp 929 89
= 7 527
imp 931 89
all 932
imp 933 89
* 501 142
* 935 5
+ 306 936
* 935 1
+ 51 938
= 937 939
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
imp 934 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
= 7 935
imp 953 89
all 954
imp 955 89
* 17 17
* 758 501
* 958 5
+ 957 959
* 958 1
+ 51 961
= 960 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
imp 956 970
imp 971 89
imp 972 89
imp 956 973
imp 974 89
+ 384 1
* 51 5
s 977
= 976 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 51
= 17 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
= 184 758
imp 992 89
all 993
imp 994 89
* 183 127
s 996
= 7 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 5
= 142 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
v n9
* 5 1011
s 1012
+ 1013 1
s 183
* 1015 127
s 1016
= 1014 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 1012
= 142 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1010 1030
imp 995 1031
all 1032
all 1033
s 507
= 522 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 127
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
imp 1048 89
imp 1034 1049
imp 1050 89
imp 1051 89
imp 991 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
v n8
v n7
* 1061 1062
* 1063 5
+ 17 1064
* 1063 1
+ 142 1066
= 1065 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1060 1075
* 5 1061
s 1077
+ 1078 1
= 1079 1017
imp 1080 89
all 1081
imp 1082 89
+ 1022 1077
= 142 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 1010 1091
imp 995 1092
all 1093
all 1094
imp 1095 1049
imp 1096 89
imp 1097 89
imp 991 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 1075
imp 1107 89
imp 1076 1108
imp 1109 89
all 1110
all 1111
imp 1112 89
imp 975 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 952 1118
all 1119
all 1120
imp 926 1121
imp 915 1122
imp 911 1123
all 1124
all 1125
s 906
s 1127
s 1128
s 1129
s 1130
* 1131 258
= 184 1132
imp 1133 89
all 1134
imp 1135 89
= 7 1132
imp 1137 89
all 1138
imp 1139 89
* 1131 499
* 1141 5
+ 306 1142
* 1141 1
+ 51 1144
= 1143 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1140 1153
imp 1154 89
imp 1155 89
imp 1136 1156
imp 1157 89
= 7 1141
imp 1159 89
all 1160
imp 1161 89
* 1131 502
* 1163 5
+ 957 1164
* 1163 1
+ 51 1166
= 1165 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1162 1175
imp 1176 89
imp 1177 89
imp 1162 1178
imp 1179 89
s 1062
* 1131 1181
* 1182 5
+ 17 1183
* 1182 1
+ 142 1185
= 1184 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1060 1194
imp 1106 1194
imp 1196 89
imp 1195 1197
imp 1198 89
all 1199
all 1200
imp 1201 89
imp 1180 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1158 1207
all 1208
all 1209
all 1210
imp 1211 1208
imp 1126 1212
all 1213
all 1214
all 1215
imp 1211 1124
imp 1126 1217
all 1218
all 1219
imp 409 89
imp 1221 915
imp 892 1222
all 1223
imp 468 445
imp 437 1225
all 1226
all 1227
all 1228
= 59 142
imp 1230 89
all 1231
imp 1232 89
imp 1233 924
all 1234
imp 926 1235
imp 437 1236
all 1237
all 1238
all 1239
imp 923 923
imp 102 1241
all 1242
imp 1243 89
imp 92 1244
imp 1245 89
imp 1246 89
imp 102 1247
imp 1248 89
all 1249
imp 919 923
imp 1233 1251
all 1252
imp 1253 89
imp 923 1254
imp 1255 89
imp 1256 89
imp 919 1257
imp 1258 89
imp 1233 923
imp 919 1260
all 1261
imp 1262 89
imp 919 1263
imp 1264 89
imp 1265 89
imp 923 1266
imp 1267 89
imp 1259 1268
all 1269
all 1270
all 1271
= 474 127
imp 1273 89
all 1274
imp 1275 89
imp 482 681
imp 1276 1277
all 1278
all 1279
all 1280
all 1281
= 59 501
imp 1283 89
all 1284
imp 1285 89
imp 1286 923
imp 1233 1287
all 1288
imp 1289 89
imp 1233 1290
imp 1291 89
imp 1292 89
imp 919 1293
imp 1294 89
imp 919 1287
all 1296
imp 1297 89
imp 1233 1298
imp 1299 89
imp 1300 89
imp 923 1301
imp 1302 89
imp 1295 1303
imp 612 1304
all 1305
all 1306
all 1307
all 1308
= 127 0
= 5 17
imp 1310 1311
= 246 142
imp 1313 89
all 1314
imp 1315 89
= 184 142
imp 1317 89
all 1318
imp 1319 89
+ 474 17
= 1321 127
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1316 1328
imp 1329 89
imp 1312 1330
imp 1331 89
imp 1286 1260
all 1333
imp 1334 89
imp 919 1335
imp 1336 89
imp 1337 89
imp 1233 1338
imp 1339 89
imp 1303 1340
imp 1332 1341
all 1342
all 1343
all 1344
all 1345
= 25 127
imp 1347 89
all 1348
imp 1349 89
imp 1259 89
all 1351
imp 1352 89
imp 1350 1353
all 1354
all 1355
all 1356
all 1353
all 1358
* 306 1
= 1360 163
imp 1361 89
all 1362
imp 1363 89
imp 468 1364
all 1365
all 1366
all 1367
imp 295 89
imp 1364 468
imp 1369 1370
all 1371
all 1372
all 1373
= 340 501
imp 1375 89
all 1376
imp 1377 89
= 340 142
imp 1379 89
all 1380
imp 1381 89
= 59 758
imp 1383 89
all 1384
imp 1385 89
imp 1286 1233
imp 1386 1387
all 1388
imp 1389 89
imp 1382 1390
imp 1391 89
imp 1392 89
imp 1378 1393
imp 1394 89
* 17 501
= 59 1396
imp 1397 89
all 1398
imp 1399 89
* 17 142
= 59 1401
imp 1402 89
all 1403
imp 1404 89
* 17 127
= 59 1406
imp 1407 89
all 1408
imp 1409 89
imp 1405 1410
imp 1400 1411
imp 1395 1412
all 1413
all 1414
all 1415
all 1416
all 1417
imp 119 468
all 1419
all 1420
= 55 17
imp 1422 89
all 1423
imp 1424 89
= 59 51
imp 1426 89
all 1427
imp 1428 89
imp 923 1429
imp 919 1430
all 1431
imp 1432 89
imp 97 1433
imp 1434 89
imp 1435 89
imp 1425 1436
imp 1437 89
imp 926 1438
all 1439
all 1440
= 340 69
imp 1442 89
all 1443
imp 1444 89
imp 437 1445
all 1446
all 1447
all 1448
imp 919 409
imp 923 1450
all 1451
= 59 306
imp 1453 89
all 1454
imp 1455 89
imp 1456 919
imp 919 1456
imp 1458 89
imp 1457 1459
imp 1460 89
imp 1452 1461
all 1462
all 1463
all 1464
imp 1233 409
imp 923 1466
all 1467
imp 1456 923
imp 923 1456
imp 1470 89
imp 1469 1471
imp 1472 89
imp 1468 1473
all 1474
all 1475
all 1476
imp 926 1452
all 1478
all 1479
= 59 527
imp 1481 89
all 1482
imp 1483 89
imp 1484 924
all 1485
imp 926 89
imp 1235 1487
imp 1488 89
imp 1486 1489
imp 1489 1486
imp 1491 89
imp 1490 1492
imp 1493 89
all 1494
all 1495
all 1496
= 48 5
imp 1498 89
all 1499
imp 1500 89
imp 1501 206
all 1502
imp 923 119
imp 468 1504
all 1505
all 1506
imp 1429 409
all 1508
+ 306 51
= 59 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 924
all 1515
all 1516
all 1517
= 59 384
imp 1519 89
all 1520
imp 1521 89
imp 1522 924
all 1523
imp 1524 892
imp 892 1524
imp 1526 89
imp 1525 1527
imp 1528 89
all 1529
= 17 51
imp 1531 89
* 1127 127
= 184 1533
imp 1534 89
all 1535
imp 1536 89
= 7 1533
imp 1538 89
all 1539
imp 1540 89
* 1127 142
* 1542 5
+ 306 1543
* 1542 1
+ 51 1545
= 1544 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1541 1554
imp 1555 89
imp 1556 89
imp 1537 1557
imp 1558 89
= 7 1542
imp 1560 89
all 1561
imp 1562 89
* 1127 501
* 1564 5
+ 957 1565
* 1564 1
+ 51 1567
= 1566 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1563 1576
imp 1577 89
imp 1578 89
imp 1563 1579
imp 1580 89
* 1127 1062
* 1582 5
+ 17 1583
* 1582 1
+ 142 1585
= 1584 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1060 1594
imp 1106 1594
imp 1596 89
imp 1595 1597
imp 1598 89
all 1599
all 1600
imp 1601 89
imp 1581 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1559 1607
imp 1532 1608
imp 1369 1609
imp 1211 1610
imp 1126 1611
all 1612
all 1613
all 1614
imp 1310 89
= 127 51
imp 1617 89
= 522 1542
imp 1619 89
all 1620
imp 1621 89
+ 161 1565
= 1623 1568
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1563 1631
imp 1632 89
imp 1633 89
imp 1622 1634
imp 1635 89
= 7 1564
imp 1637 89
all 1638
imp 1639 89
* 1127 758
* 1641 5
+ 957 1642
* 1641 1
+ 51 1644
= 1643 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1640 1653
imp 1654 89
imp 1655 89
imp 1640 1656
imp 1657 89
v n10
* 5 1659
s 1660
+ 1661 1
= 1662 1017
imp 1663 89
all 1664
imp 1665 89
+ 1022 1660
= 142 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1010 1674
imp 995 1675
all 1676
all 1677
imp 1678 1049
imp 1679 89
imp 1680 89
imp 991 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
* 1127 1061
* 1690 5
+ 17 1691
* 1690 1
+ 142 1693
= 1692 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1689 1702
imp 1106 1702
imp 1704 89
imp 1703 1705
imp 1706 89
all 1707
all 1708
imp 1709 89
imp 1658 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1636 1715
imp 1618 1716
imp 1616 1717
imp 1211 1718
imp 1126 1719
imp 722 89
= 142 51
imp 1722 89
= 184 1564
imp 1724 89
all 1725
imp 1726 89
+ 306 1642
= 1728 1645
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1640 1736
imp 1737 89
imp 1738 89
imp 1727 1739
imp 1740 89
= 7 1641
imp 1742 89
all 1743
imp 1744 89
+ 957 1583
+ 51 1585
= 1746 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1745 1755
imp 1756 89
imp 1757 89
imp 1745 1758
imp 1759 89
* 1127 1011
* 1761 5
+ 17 1762
* 1761 1
+ 142 1764
= 1763 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1060 1773
imp 1106 1773
imp 1775 89
imp 1774 1776
imp 1777 89
all 1778
all 1779
imp 1780 89
imp 1760 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1741 1786
imp 1723 1787
imp 1721 1788
imp 1211 1789
imp 1126 1790
all 1791
hyp
spec 1614 17 1793
spec 1792 5 1794
spec 1720 1 1795
mp 1126 1796 1793
mp 1211 1797 1793
gen 1798
gen 1799
gen 1800
intro 1801
intro 1802
intro 1803
= 127 888
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
= 127 414
imp 1810 89
all 1811
imp 1812 89
imp 1060 1702
imp 1814 89
imp 1703 1815
imp 1816 89
all 1817
all 1818
imp 1819 89
imp 1658 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
spec 213 1 1793
mp 207 1826 1793
v n11
* 5 1828
s 1829
+ 1830 1
= 1831 1017
imp 1832 89
all 1833
imp 1834 89
+ 1022 1829
= 142 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1010 1843
imp 995 1844
all 1845
all 1846
imp 1847 1049
imp 1848 89
imp 1849 89
imp 991 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 1773
imp 1689 1773
imp 1860 89
imp 1859 1861
imp 1862 89
all 1863
all 1864
imp 1865 89
imp 1760 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
+ 957 163
+ 51 340
= 1872 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 363 1881
imp 1882 89
imp 1883 89
imp 363 1884
imp 1885 89
v n12
* 5 1887
s 1888
+ 1889 1
= 1890 1017
imp 1891 89
all 1892
imp 1893 89
+ 1022 1888
= 142 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1894 1900
imp 1901 89
imp 1010 1902
imp 995 1903
all 1904
all 1905
imp 1906 1049
imp 1907 89
imp 1908 89
imp 991 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
+ 17 592
+ 142 595
= 1918 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1917 1927
imp 1858 1927
imp 1929 89
imp 1928 1930
imp 1931 89
all 1932
all 1933
imp 1934 89
imp 1886 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
* 1131 208
= 1 1564
= 1564 1
+ 5 5
* 1127 1944
+ 17 17
* 1127 1946
= 1947 1
* 1131 5
* 1131 17
* 1131 1
= 1950 1951
refl 1949
law 1953
subst 1952 5 208 1793 1954
+ 5 1944
+ 5 1956
+ 5 1957
+ 5 1958
+ 5 1959
+ 5 1960
= 1 1950
= 1950 1
+ 51 51
+ 51 1964
+ 51 1965
+ 51 1966
+ 51 1967
+ 51 1968
+ 51 1969
* 1970 5
* 1970 17
= 1972 1
* 1969 5
+ 977 1974
* 51 17
* 1969 17
+ 1976 1977
= 1978 1
+ 5 1974
+ 17 1977
= 1981 25
= 1977 1
* 1968 5
+ 977 1984
* 1968 17
+ 1976 1986
= 1987 1
+ 5 1984
+ 17 1986
= 1990 25
= 1986 1
* 1967 5
+ 977 1993
* 1967 17
+ 1976 1995
= 1996 1
+ 5 1993
+ 17 1995
= 1999 25
= 1995 1
* 1966 5
+ 977 2002
* 1966 17
+ 1976 2004
= 2005 1
+ 5 2002
+ 17 2004
= 2008 25
= 2004 1
* 1965 5
+ 977 2011
* 1965 17
+ 1976 2013
= 2014 1
+ 5 2011
+ 17 2013
= 2017 25
= 2013 1
* 1964 5
+ 977 2020
* 1964 17
+ 1976 2022
= 2023 1
+ 5 2020
+ 17 2022
= 2026 25
= 2022 1
+ 977 977
+ 1976 1976
= 2030 1
+ 5 977
+ 17 1976
= 2033 25
spec 56 5 1793
refl 2032
law 2036
subst 2034 977 5 2035 2037
+ 1 1976
= 2030 2039
refl 2029
law 2041
subst 2040 977 5 2035 2042
subst 2031 2032 1944 2038 2043
* 1964 1
+ 55 55
= 2045 2046
+ 51 5
* 2048 1
+ 55 59
= 2049 2050
all 2051
spec 80 51 1793
spec 2052 51 2053
spec 2047 5 2054
subst 2028 2029 1944 2044 2055
refl 2025
law 2057
subst 2027 2020 1944 2056 2058
+ 1 2022
= 2023 2060
refl 2021
law 2062
subst 2061 977 5 2035 2063
subst 2024 2025 1956 2059 2064
* 1965 1
+ 55 2045
= 2066 2067
spec 2052 1964 2053
spec 2068 5 2069
subst 2019 2021 1956 2065 2070
refl 2016
law 2072
subst 2018 2011 1956 2071 2073
+ 1 2013
= 2014 2075
refl 2012
law 2077
subst 2076 977 5 2035 2078
subst 2015 2016 1957 2074 2079
* 1966 1
+ 55 2066
= 2081 2082
spec 2052 1965 2053
spec 2083 5 2084
subst 2010 2012 1957 2080 2085
refl 2007
law 2087
subst 2009 2002 1957 2086 2088
+ 1 2004
= 2005 2090
refl 2003
law 2092
subst 2091 977 5 2035 2093
subst 2006 2007 1958 2089 2094
* 1967 1
+ 55 2081
= 2096 2097
spec 2052 1966 2053
spec 2098 5 2099
subst 2001 2003 1958 2095 2100
refl 1998
law 2102
subst 2000 1993 1958 2101 2103
+ 1 1995
= 1996 2105
refl 1994
law 2107
subst 2106 977 5 2035 2108
subst 1997 1998 1959 2104 2109
* 1968 1
+ 55 2096
= 2111 2112
spec 2052 1967 2053
spec 2113 5 2114
subst 1992 1994 1959 2110 2115
refl 1989
law 2117
subst 1991 1984 1959 2116 2118
+ 1 1986
= 1987 2120
refl 1985
law 2122
subst 2121 977 5 2035 2123
subst 1988 1989 1960 2119 2124
* 1969 1
+ 55 2111
= 2126 2127
spec 2052 1968 2053
spec 2128 5 2129
subst 1983 1985 1960 2125 2130
refl 1980
law 2132
subst 1982 1974 1960 2131 2133
+ 1 1977
= 1978 2135
refl 1975
law 2137
subst 2136 977 5 2035 2138
subst 1979 1980 1961 2134 2139
* 1970 1
+ 55 2126
= 2141 2142
spec 2052 1969 2053
spec 2143 5 2144
subst 1973 1975 1961 2140 2145
* 1 17
= 1950 2147
= 1131 1
+ 1969 51
= 2150 1
+ 1968 51
+ 51 2152
= 2153 246
= 2152 1
+ 1967 51
+ 51 2156
= 2157 246
= 2156 1
+ 1966 51
+ 51 2160
= 2161 246
= 2160 1
+ 1965 51
+ 51 2164
= 2165 246
= 2164 1
+ 1964 51
+ 51 2168
= 2169 246
+ 1964 1
+ 51 246
= 2171 2172
+ 2048 1
+ 51 8
= 2174 2175
all 2176
spec 23 51 1793
spec 2177 51 2178
spec 2173 51 2179
refl 2169
law 2181
subst 2170 2168 1965 2180 2182
+ 1965 1
+ 51 2171
= 2184 2185
spec 2177 1964 2178
spec 2186 51 2187
subst 2167 2169 1966 2183 2188
refl 2165
law 2190
subst 2166 2164 1966 2189 2191
+ 1966 1
+ 51 2184
= 2193 2194
spec 2177 1965 2178
spec 2195 51 2196
subst 2163 2165 1967 2192 2197
refl 2161
law 2199
subst 2162 2160 1967 2198 2200
+ 1967 1
+ 51 2193
= 2202 2203
spec 2177 1966 2178
spec 2204 51 2205
subst 2159 2161 1968 2201 2206
refl 2157
law 2208
subst 2158 2156 1968 2207 2209
+ 1968 1
+ 51 2202
= 2211 2212
spec 2177 1967 2178
spec 2213 51 2214
subst 2155 2157 1969 2210 2215
refl 2153
law 2217
subst 2154 2152 1969 2216 2218
+ 1969 1
+ 51 2211
= 2220 2221
spec 2177 1968 2178
spec 2222 51 2223
subst 2151 2153 1970 2219 2224
s 1969
= 1 2150
+ 1969 0
s 2228
= 2229 208
add0 1969
law 2231
refl 2229
law 2233
subst 2230 2228 1969 2232 2234
addS 1969 0
law 2236
subst 2151 2229 2226 2235 2237
refl 2150
law 2239
subst 2227 2150 2226 2238 2240
= 1131 208
= 1130 1
s 1968
= 1 2152
+ 1968 0
s 2246
= 2247 208
add0 1968
law 2249
refl 2247
law 2251
subst 2248 2246 1968 2250 2252
addS 1968 0
law 2254
subst 2155 2247 2244 2253 2255
refl 2152
law 2257
subst 2245 2152 2244 2256 2258
= 1130 208
= 1129 1
s 1967
= 1 2156
+ 1967 0
s 2264
= 2265 208
add0 1967
law 2267
refl 2265
law 2269
subst 2266 2264 1967 2268 2270
addS 1967 0
law 2272
subst 2159 2265 2262 2271 2273
refl 2156
law 2275
subst 2263 2156 2262 2274 2276
= 1129 208
= 1128 1
s 1966
= 1 2160
+ 1966 0
s 2282
= 2283 208
add0 1966
law 2285
refl 2283
law 2287
subst 2284 2282 1966 2286 2288
addS 1966 0
law 2290
subst 2163 2283 2280 2289 2291
refl 2160
law 2293
subst 2281 2160 2280 2292 2294
= 1128 208
= 1127 1
s 1965
= 1 2164
+ 1965 0
s 2300
= 2301 208
add0 1965
law 2303
refl 2301
law 2305
subst 2302 2300 1965 2304 2306
addS 1965 0
law 2308
subst 2167 2301 2298 2307 2309
refl 2164
law 2311
subst 2299 2164 2298 2310 2312
= 1127 208
= 906 1
s 1964
= 1 2168
= 2168 1
+ 1964 0
s 2319
= 2320 208
add0 1964
law 2322
refl 2320
law 2324
subst 2321 2319 1964 2323 2325
addS 1964 0
law 2327
subst 2318 2320 2316 2326 2328
refl 2168
law 2330
subst 2317 2168 2316 2329 2331
= 906 208
= 1 1964
= 1964 1
+ 51 0
s 2336
= 2337 208
add0 51
law 2339
refl 2337
law 2341
subst 2338 2336 51 2340 2342
addS 51 0
law 2344
subst 2335 2337 384 2343 2345
refl 1964
law 2347
subst 2334 1964 384 2346 2348
refl 906
law 2350
subst 2333 384 1964 2349 2351
subst 2315 2316 2168 2332 2352
subst 2315 2168 1965 2180 2353
refl 1127
law 2355
subst 2314 906 1965 2354 2356
subst 2297 2298 2164 2313 2357
subst 2297 2164 1966 2189 2358
refl 1128
law 2360
subst 2296 1127 1966 2359 2361
subst 2279 2280 2160 2295 2362
subst 2279 2160 1967 2198 2363
refl 1129
law 2365
subst 2278 1128 1967 2364 2366
subst 2261 2262 2156 2277 2367
subst 2261 2156 1968 2207 2368
refl 1130
law 2370
subst 2260 1129 1968 2369 2371
subst 2243 2244 2152 2259 2372
subst 2243 2152 1969 2216 2373
refl 1131
law 2375
subst 2242 1130 1969 2374 2376
subst 2149 2226 2150 2241 2377
subst 2149 2150 1970 2225 2378
subst 2148 1131 1970 2379 1954
subst 1963 1971 1961 2146 2380
subst 1962 1949 1961 2381 1954
* 1966 1944
* 1966 1946
= 2384 1
+ 1944 1959
+ 1946 1
+ 17 25
= 2387 2388
+ 127 8
= 174 2390
all 2391
spec 23 5 1793
spec 2392 5 2393
spec 2389 1959 2394
* 51 1944
* 1965 1944
+ 2396 2397
* 51 1946
* 1965 1946
+ 2399 2400
= 2401 1
+ 1944 2397
+ 1946 2400
= 2404 2387
= 2400 1
+ 1944 1957
spec 2389 1957 2394
* 1964 1944
+ 2396 2409
* 1964 1946
+ 2399 2411
= 2412 1
+ 1944 2409
+ 1946 2411
= 2415 2387
= 2411 1
+ 1944 1944
spec 2389 1944 2394
+ 2396 2396
+ 2399 2399
= 2421 1
+ 1944 2396
+ 1946 2399
= 2424 2387
= 2399 1
* 51 25
+ 1976 55
= 2427 2428
* 51 8
+ 977 55
= 2430 2431
all 2432
spec 74 51 1793
spec 2433 5 2434
spec 2429 5 2435
subst 2426 2029 1944 2044 2436
refl 2423
law 2438
subst 2425 2396 1944 2437 2439
+ 1 2399
= 2421 2441
refl 2420
law 2443
subst 2442 2396 1944 2437 2444
subst 2422 2423 2418 2440 2445
spec 2047 1944 2054
subst 2417 2420 2418 2446 2447
subst 2417 2418 1957 2419 2448
refl 2414
law 2450
subst 2416 2409 1957 2449 2451
+ 1 2411
= 2412 2453
refl 2410
law 2455
subst 2454 2396 1944 2437 2456
subst 2413 2414 2407 2452 2457
spec 2068 1944 2069
subst 2406 2410 2407 2458 2459
subst 2406 2407 1959 2408 2460
refl 2403
law 2462
subst 2405 2397 1959 2461 2463
+ 1 2400
= 2401 2465
refl 2398
law 2467
subst 2466 2396 1944 2437 2468
subst 2402 2403 2386 2464 2469
spec 2083 1944 2084
subst 2385 2398 2386 2470 2471
subst 2385 2386 1961 2395 2472
* 1 1946
= 1947 2474
refl 1945
law 2476
subst 2475 1127 1966 2359 2477
subst 1948 2383 1961 2473 2478
subst 1948 1961 1949 2382 2479
subst 1948 1949 1941 1955 2480
* 1127 1
= 1564 2482
refl 1542
law 2484
subst 2483 142 1944 1793 2485
subst 1943 1945 1941 2481 2486
subst 1942 1542 1941 2487 2485
* 1131 6
= 500 2489
imp 2490 89
all 2491
imp 2492 89
= 522 2489
imp 2494 89
all 2495
imp 2496 89
* 1131 183
* 2498 5
+ 935 2499
* 2498 1
+ 51 2501
= 2500 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2497 2510
imp 2511 89
imp 2512 89
imp 2493 2513
imp 2514 89
+ 502 1
= 2516 2498
imp 2517 89
all 2518
imp 2519 89
= 7 2498
imp 2521 89
all 2522
imp 2523 89
* 758 17
* 1132 5
+ 2525 2526
* 1132 1
+ 51 2528
= 2527 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2524 2537
imp 2538 89
imp 2539 89
imp 2520 2540
imp 2541 89
+ 957 1142
= 2543 1145
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 1140 2551
imp 2552 89
imp 2553 89
imp 1140 2554
imp 2555 89
s 758
* 1131 2557
* 2558 5
+ 17 2559
* 2558 1
+ 142 2561
= 2560 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 1917 2570
imp 1106 2570
imp 2572 89
imp 2571 2573
imp 2574 89
all 2575
all 2576
imp 2577 89
imp 2556 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2542 2583
imp 1211 2584
imp 1126 2585
spec 1215 1 1793
spec 1214 127 2587
spec 2586 17 2588
mp 1126 2589 1793
mp 1211 2590 1793
= 2516 5
imp 2592 89
all 2593
imp 2594 89
= 500 5
imp 2596 89
all 2597
imp 2598 89
+ 958 69
+ 51 70
= 2600 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2599 2609
imp 2610 89
imp 2611 89
imp 2595 2612
imp 2613 89
subst 2614 1542 1941 2487 1793
mp 2515 2591 2615
subst 1940 1941 1542 2488 2616
mp 1871 1793 2617
intro 2618
gen 2619
mp 211 1827 2620
intro 2621
dne 2622
intro 2623
= 142 1
= 1944 1
+ 0 5
= 2627 1
+ 0 0
add0 0
law 2630
= 2627 2
refl 2
law 2633
subst 2632 1 0 1793 2634
subst 2628 2629 0 2631 2635
= 1944 13
refl 414
law 2638
subst 2637 1 0 1793 2639
subst 2626 2 0 2636 2640
subst 2625 414 0 2641 1793
mp 1310 1793 2642
intro 2643
mp 207 2624 2644
mp 1825 1793 2645
intro 2646
gen 2647
mp 1812 1793 2648
intro 2649
dne 2650
intro 2651
imp 1809 1813
imp 1813 1809
imp 2654 89
imp 2653 2655
spec 904 17 1793
mp 2653 1793 1793
intro 2658
intro 2659
mp 2656 2657 2660
intro 2661
dne 2662
mp 1809 2663 1793
mp 1813 2652 2664
mp 1607 1793 2665
intro 2666
all 1787
= 59 1127
imp 2669 89
all 2670
imp 2671 89
imp 2672 1466
all 2673
= 907 127
imp 2675 89
all 2676
imp 2677 89
= 907 1127
imp 2679 89
all 2680
imp 2681 89
imp 2672 924
all 2683
all 1608
all 2685
imp 2684 2686
imp 915 2687
imp 2682 2688
imp 1211 2689
imp 1126 2690
spec 1219 1127 1793
spec 2691 17 2692
mp 1126 2693 1793
mp 1211 2694 1793
+ 906 51
= 2696 1127
spec 2680 51 1793
= 2696 1
= 1 1127
subst 2700 1127 1966 2359 2356
+ 1 51
= 2696 2702
refl 2696
law 2704
subst 2703 906 1965 2354 2705
subst 2699 2164 1966 2189 2706
subst 2699 1966 1127 2701 2707
mp 2697 2698 2708
intro 2709
mp 2682 2695 2710
spec 1223 17 1793
mp 1808 2712 1793
mp 1532 2713 1793
mp 2678 2711 2714
imp 1286 409
imp 923 2716
all 2717
* 384 384
= 2719 1
* 1964 1964
= 2721 1
+ 1964 1964
spec 2173 1964 2179
* 51 1964
+ 2725 2725
= 2726 1
+ 1964 2725
= 2728 2171
= 2725 1
* 51 51
+ 2731 2731
= 2732 1
+ 51 2731
= 2734 246
spec 56 51 1793
refl 2734
law 2737
subst 2735 2731 51 2736 2738
+ 1 2731
= 2732 2740
refl 2732
law 2742
subst 2741 2731 51 2736 2743
subst 2733 2734 1964 2739 2744
* 51 246
+ 2731 55
= 2746 2747
spec 2433 51 2434
spec 2748 51 2749
subst 2730 2732 1964 2745 2750
refl 2728
law 2752
subst 2729 2725 1964 2751 2753
+ 1 2725
= 2726 2755
refl 2726
law 2757
subst 2756 2725 1964 2751 2758
subst 2727 2728 2723 2754 2759
spec 2047 1964 2054
subst 2722 2726 2723 2760 2761
subst 2722 2723 1966 2724 2762
* 1964 384
= 2764 2045
refl 2764
law 2766
subst 2765 384 1964 2349 2767
* 1 384
= 2719 2769
refl 2719
law 2771
subst 2770 384 1964 2349 2772
subst 2720 2764 2721 2768 2773
subst 2720 2721 1966 2763 2774
subst 2720 1966 1127 2701 2775
imp 1522 1466
all 2777
imp 2778 89
imp 2778 2779
imp 2780 89
= 59 2719
imp 2782 89
all 2783
imp 2784 89
imp 2785 1466
all 2786
imp 2787 2781
imp 2781 2787
imp 2789 89
imp 2788 2790
imp 2785 924
all 2792
imp 1524 89
imp 1524 2794
imp 2795 89
imp 2793 2796
imp 2796 2793
imp 2798 89
imp 2797 2799
imp 2800 89
* 384 127
= 59 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 924
all 2807
imp 1524 1487
imp 2809 89
imp 2808 2810
imp 2810 2808
imp 2812 89
imp 2811 2813
imp 2814 89
all 2815
spec 1496 384 1793
spec 2816 384 2817
spec 2801 17 2818
mp 2789 1793 1793
intro 2820
intro 2821
mp 2791 2819 2822
intro 2823
dne 2824
imp 2778 1808
imp 1808 2778
imp 2827 89
imp 2826 2828
spec 1529 17 1793
mp 2827 1793 1793
intro 2831
intro 2832
mp 2829 2830 2833
intro 2834
dne 2835
mp 1808 2836 1793
mp 2778 1793 2837
mp 2778 2838 2837
intro 2839
mp 2781 2825 2840
subst 2718 2719 1127 2776 2841
mp 2674 2715 2842
spec 2668 5 2843
spec 1716 1 2844
mp 1559 2845 1793
mp 1607 1793 2846
intro 2847
mp 1809 2667 2848
intro 2849
dne 2850
intro 2851
intro 2852
intro 2853
intro 2854
intro 2855
gen 2856
gen 2857
gen 2858
mp 1615 1804 2859
intro 2860
spec 897 1 1793
mp 893 1793 1793
intro 2863
intro 2864
mp 896 2862 2865
intro 2866
dne 2867
= 51 384
= 976 384
imp 2870 89
all 2871
imp 2872 89
= 976 5
imp 2874 89
all 2875
imp 2876 89
= 51 1
imp 2878 89
imp 2877 2879
spec 204 51 1793
spec 2880 384 2881
+ 384 0
= 2883 384
spec 2871 0 1793
= 2883 1
= 1 384
refl 384
law 2888
subst 2887 384 1964 2349 2889
+ 1 0
= 2883 2891
refl 2883
law 2893
subst 2892 384 1964 2349 2894
subst 2886 2319 1964 2323 2895
subst 2886 1964 384 2890 2896
mp 2884 2885 2897
intro 2898
mp 2873 2882 2899
= 396 384
imp 2901 89
all 2902
imp 2903 89
spec 1523 384 1793
spec 92 384 1793
mp 2904 2905 2906
spec 427 1 1793
mp 423 1793 1793
intro 2909
intro 2910
mp 426 2908 2911
intro 2912
dne 2913
mp 418 2914 1793
mp 422 2907 2915
subst 2887 384 51 2916 2889
mp 2869 2900 2917
intro 2918
mp 864 2868 2919
intro 2920
mp 1525 1793 2921
imp 1522 1450
all 2923
+ 2769 51
* 5 384
+ 2926 51
= 2927 1
refl 5
law 2929
subst 358 5 888 1793 2930
+ 51 414
= 1 874
= 874 1
+ 414 51
+ 1944 51
= 2936 1
+ 1 246
+ 5 246
= 2939 2175
spec 34 1 1793
spec 33 51 2941
spec 2940 1 2942
+ 1 2702
+ 5 51
+ 5 2945
= 2946 8
spec 15 1 1793
spec 14 51 2948
refl 2944
law 2950
subst 2947 2702 246 2949 2951
+ 1944 1
+ 5 8
= 2953 2954
spec 23 1 1793
spec 22 1 2956
spec 2955 51 2957
subst 2937 2944 2938 2952 2958
subst 2937 2938 2932 2943 2959
= 874 2702
= 873 1
= 2020 1
= 2029 1
+ 1 55
= 2032 8
spec 56 1 1793
refl 2965
law 2968
subst 2966 55 1 2967 2969
+ 1 977
= 2029 2971
refl 2046
law 2973
subst 2972 55 1 2967 2974
subst 2964 2965 414 2970 2975
spec 2047 1 2054
subst 2963 2046 414 2976 2977
= 873 64
refl 396
law 2980
subst 2979 384 1964 2349 2981
subst 2962 2045 414 2978 2982
refl 888
law 2984
subst 2961 396 414 2983 2985
subst 2934 2935 2932 2960 2986
subst 2933 888 2932 2987 2985
= 2927 2702
= 2926 1
* 1 1964
* 5 1964
= 2992 1
+ 52 52
* 5 51
+ 2995 2995
= 2996 1
+ 1 52
+ 5 2995
= 2999 8
spec 53 1 1793
refl 2998
law 3002
subst 3000 52 1 3001 3003
+ 1 2995
= 2996 3005
refl 2994
law 3007
subst 3006 52 1 3001 3008
subst 2997 2998 414 3004 3009
* 5 246
+ 2995 59
= 3011 3012
spec 74 1 1793
spec 73 51 3014
spec 3013 51 3015
subst 2993 2994 414 3010 3016
= 2926 59
refl 2769
law 3019
subst 3018 384 1964 2349 3020
subst 2990 2991 414 3017 3021
refl 2925
law 3023
subst 2989 2769 414 3022 3024
subst 2928 2935 2932 2960 3025
subst 2928 2932 888 2988 3026
subst 2928 888 5 2931 3027
* 17 384
+ 3029 51
= 59 3030
imp 3031 89
all 3032
imp 3033 89
imp 1522 409
imp 3034 3035
all 3036
* 127 384
+ 3038 51
= 59 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 924
all 3044
imp 3043 409
imp 923 3046
all 3047
imp 3045 3048
spec 1479 2925 1793
spec 3049 384 3050
spec 1517 1 1793
spec 1516 384 3052
mp 3037 3051 3053
subst 1524 2925 5 3028 3054
mp 2924 1793 3055
intro 3056
gen 3057
mp 891 1793 3058
intro 3059
dne 3060
intro 3061
mp 1526 2922 3062
intro 3063
gen 3064
mp 1530 2861 3065
intro 3066
spec 1508 1 1793
= 70 527
imp 3069 89
all 3070
imp 3071 89
+ 527 5
= 70 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 468
imp 3072 3078
spec 449 1 1793
spec 448 69 3080
spec 3079 51 3081
* 5 17
= 1 306
* 1 127
= 340 3085
spec 66 17 1793
spec 3086 5 3087
refl 69
law 3089
subst 3084 69 3083 3088 3090
= 70 163
imp 3092 89
all 3093
imp 3094 89
imp 818 3095
spec 1448 1 1793
spec 1447 5 3097
spec 3096 17 3098
mp 923 3099 1793
subst 468 3083 69 3091 3100
mp 1456 3082 3101
mp 1514 3102 1793
mp 1429 3068 3103
intro 3104
intro 3105
gen 3106
gen 3107
gen 3108
mp 1518 3067 3109
intro 3110
spec 1506 1 1793
spec 1505 51 3112
mp 1429 3113 1793
spec 97 1 1793
mp 97 3114 3115
intro 3116
gen 3117
mp 1509 3111 3118
intro 3119
imp 296 89
= 8 127
imp 3122 89
all 3123
imp 3124 89
imp 3125 543
imp 136 3126
spec 229 5 1793
spec 3127 1 3128
imp 207 136
imp 445 3130
spec 589 5 1793
spec 3131 1 3132
mp 468 3133 1793
mp 207 3134 1793
mp 123 3129 3135
spec 589 1 1793
spec 588 5 3137
mp 923 3138 1793
mp 3121 3139 1793
mp 219 3136 3140
mp 119 1793 3141
intro 3142
subst 358 5 0 1793 2930
subst 119 0 5 3144 1793
intro 3145
= 48 17
imp 3147 89
all 3148
imp 3149 89
spec 1502 5 1793
subst 919 1 0 1793 1793
mp 3150 3151 3152
mp 296 3146 3153
refl 1
law 3155
subst 386 1 5 3154 3156
mp 119 1793 3157
intro 3158
mp 207 3143 3159
intro 3160
dne 3161
mp 119 1793 3162
intro 3163
subst 386 1 0 1793 3156
subst 543 0 1 3165 1793
intro 3166
spec 1502 1 1793
subst 923 5 0 1793 1793
mp 1501 3168 3169
mp 206 3167 3170
mp 119 1793 3171
intro 3172
mp 3121 3164 3173
intro 3174
dne 3175
intro 3176
intro 3177
gen 3178
gen 3179
mp 1507 3120 3180
intro 3181
spec 49 1 1793
= 1 705
refl 48
law 3185
subst 3184 48 5 1793 3186
subst 543 48 0 3183 3187
mp 296 1793 3188
intro 3189
gen 3190
mp 1500 1793 3191
intro 3192
dne 3193
intro 3194
gen 3195
mp 1503 3182 3196
intro 3197
= 340 306
imp 3199 89
all 3200
imp 3201 89
= 474 527
imp 3203 89
all 3204
imp 3205 89
= 59 935
imp 3207 89
all 3208
imp 3209 89
imp 3210 924
all 3211
imp 1286 924
all 3213
imp 3212 3214
imp 3206 3215
= 595 17
imp 3217 89
all 3218
imp 3219 89
imp 1386 924
all 3221
imp 926 3222
imp 3220 3223
all 3224
spec 1239 17 1793
spec 3225 69 3226
spec 3216 1 3227
= 69 69
spec 3200 5 1793
mp 3229 3230 3090
intro 3231
mp 3202 3228 3232
mp 1486 3233 1793
mp 1235 1793 3234
= 70 306
imp 3236 89
all 3237
imp 3238 89
= 340 527
imp 3240 89
all 3241
imp 3242 89
imp 3212 1235
imp 3243 3244
= 474 17
imp 3246 89
all 3247
imp 3248 89
imp 926 3214
imp 3249 3250
all 3251
spec 1239 5 1793
spec 3252 69 3253
spec 3245 1 3254
= 3083 69
spec 3237 17 1793
mp 3256 3257 3091
intro 3258
mp 3239 3255 3259
mp 1486 3260 1793
mp 926 3235 3261
intro 3262
intro 3263
mp 1490 1793 3264
imp 1233 1450
spec 3266 1 1793
imp 1484 919
imp 919 1484
imp 3269 89
imp 3268 3270
imp 1386 409
imp 923 3272
all 3273
imp 3210 1233
imp 1233 3210
imp 3276 89
imp 3275 3277
imp 3278 89
imp 3274 3279
= 59 1062
imp 3281 89
all 3282
imp 3283 89
imp 3284 409
imp 923 3285
all 3286
= 59 2525
imp 3288 89
all 3289
imp 3290 89
imp 3291 923
imp 923 3291
imp 3293 89
imp 3292 3294
imp 3295 89
imp 3287 3296
all 3297
spec 1476 127 1793
spec 3298 17 3299
spec 3280 1 3300
imp 919 2716
all 3302
imp 1235 926
imp 818 3304
spec 1239 1 1793
spec 1238 5 3306
spec 3305 127 3307
mp 923 3308 1793
imp 1286 1450
all 3310
imp 3222 3274
spec 1479 127 1793
spec 3312 5 3313
mp 3311 3314 1793
mp 3303 3309 3315
mp 2718 3301 3316
mp 3268 1793 1793
intro 3318
intro 3319
mp 3271 3317 3320
intro 3321
dne 3322
mp 1484 3323 1793
mp 919 3267 3324
mp 923 3325 1793
intro 3326
intro 3327
gen 3328
intro 3329
mp 926 1793 1793
intro 3331
intro 3332
mp 1488 1793 3333
intro 3334
dne 3335
mp 926 3330 3336
intro 3337
mp 1235 1793 1793
intro 3339
intro 3340
mp 1488 1793 3341
intro 3342
dne 3343
mp 1235 3338 3344
intro 3345
mp 1489 3346 1793
intro 3347
mp 1491 3265 3348
intro 3349
gen 3350
gen 3351
gen 3352
mp 1497 3198 3353
intro 3354
mp 919 3267 1793
mp 923 3356 1793
intro 3357
intro 3358
gen 3359
intro 3360
gen 3361
gen 3362
mp 1480 3355 3363
intro 3364
imp 1410 923
imp 923 1410
imp 3367 89
imp 3366 3368
* 127 142
= 59 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 919
imp 919 3374
imp 3376 89
imp 3375 3377
imp 3378 89
imp 2718 3379
= 59 161
imp 3381 89
all 3382
imp 3383 89
imp 3384 1233
imp 1233 3384
imp 3386 89
imp 3385 3387
imp 3388 89
imp 1452 3389
all 3390
spec 1464 5 1793
spec 3391 17 3392
spec 3380 1 3393
mp 1468 3394 1793
mp 3366 1793 1793
intro 3396
intro 3397
mp 3369 3395 3398
intro 3399
dne 3400
subst 468 69 3083 3088 1793
mp 1410 3401 3402
intro 3403
mp 1469 1793 3404
intro 3101
mp 1470 3405 3406
intro 3407
intro 3408
gen 3409
gen 3410
gen 3411
mp 1477 3365 3412
intro 3413
* 17 51
spec 53 17 1793
= 59 163
imp 3417 89
all 3418
imp 3419 89
imp 919 1429
imp 923 3421
all 3422
imp 3423 89
imp 1425 3424
imp 3425 89
imp 3426 89
imp 97 3427
imp 3428 89
= 55 127
imp 3430 89
all 3431
imp 3432 89
imp 1233 1429
imp 919 3434
all 3435
imp 3436 89
imp 3433 3437
imp 3438 89
imp 3439 89
imp 1425 3440
imp 3441 89
* 142 51
= 59 3443
imp 3444 89
all 3445
imp 3446 89
imp 1484 3447
imp 3384 3448
imp 3442 3449
= 55 142
imp 3451 89
all 3452
imp 3453 89
imp 1286 1429
imp 1233 3455
all 3456
imp 3457 89
imp 3454 3458
imp 3459 89
imp 3460 89
imp 3433 3461
imp 3462 89
= 59 3415
imp 3464 89
all 3465
imp 3466 89
imp 1405 3467
imp 1410 3468
imp 3463 3469
all 3470
imp 1386 1233
imp 1286 3472
all 3473
imp 3474 89
imp 1378 3475
imp 3476 89
imp 3477 89
imp 1382 3478
imp 3479 89
imp 1400 1410
imp 1405 3481
imp 3480 3482
all 3483
all 3484
spec 1417 1 1793
spec 1416 5 3486
spec 3485 51 3487
spec 3471 17 3488
spec 3450 1 3489
spec 1440 1 1793
spec 1439 5 3491
mp 1452 3492 1793
mp 3429 3490 3493
= 2147 70
spec 3418 17 1793
= 1 163
spec 3086 1 3087
refl 70
law 3499
subst 3497 70 2147 3498 3500
mp 3495 3496 3501
intro 3502
mp 3420 3494 3503
mp 1456 3504 1793
subst 468 3415 17 3416 3505
intro 3506
mp 1457 1793 3507
= 70 142
imp 3509 89
all 3510
imp 3511 89
= 70 472
imp 3513 89
all 3514
imp 3515 89
imp 3512 3516
spec 1447 17 3097
spec 3517 5 3518
mp 919 3519 1793
intro 3520
mp 1458 3508 3521
intro 3522
intro 3523
gen 3524
gen 3525
gen 3526
mp 1465 3414 3527
intro 3528
= 474 306
imp 3530 89
all 3531
imp 3532 89
* 127 64
= 3534 69
spec 3531 64 1793
* 142 3083
= 3537 1
* 340 5
* 472 17
= 3540 2147
refl 3539
law 3542
subst 3541 340 17 1793 3543
= 1 3540
* 472 1
* 142 59
= 3546 3547
* 592 1
* 501 59
= 3549 3550
all 3551
spec 86 127 1793
spec 3552 1 3553
spec 3548 5 3554
subst 3545 3539 3534 3555 3543
subst 3538 3539 69 3544 3556
mp 3535 3536 3557
intro 3558
mp 3533 1793 3559
intro 3560
gen 3561
mp 436 1793 3562
intro 3563
dne 3564
intro 3565
gen 3566
gen 3567
gen 3568
mp 1449 3529 3569
intro 3570
spec 97 5 1793
mp 1425 1793 3572
mp 97 1793 3115
spec 1420 1 1793
spec 1419 51 3575
mp 409 3576 3357
intro 3577
intro 3578
gen 3579
mp 1432 3574 3580
intro 3581
mp 1435 3573 3582
intro 3583
intro 3584
gen 3585
gen 3586
mp 1441 3571 3587
intro 3588
spec 92 5 1793
subst 445 5 1 1793 3590
intro 3591
gen 3592
gen 3593
mp 1421 3589 3594
intro 3595
* 127 758
= 59 3597
imp 3598 89
all 3599
imp 3600 89
* 127 501
= 59 3602
imp 3603 89
all 3604
imp 3605 89
* 142 1062
= 59 3607
imp 3608 89
all 3609
imp 3610 89
* 142 758
= 59 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 923
imp 3611 3617
all 3618
imp 3619 89
imp 3606 3620
imp 3621 89
imp 3622 89
imp 3601 3623
imp 3624 89
imp 3625 89
all 3626
* 501 1061
= 59 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 1251
all 3633
imp 3634 89
imp 923 3635
imp 3636 89
imp 3637 89
imp 3611 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
* 5 127
* 5 142
spec 1358 3645 1793
spec 3643 3644 3646
= 70 3370
imp 3648 89
all 3649
imp 3650 89
= 340 3602
imp 3652 89
all 3653
imp 3654 89
= 340 3597
imp 3656 89
all 3657
imp 3658 89
mp 3622 1793 1793
intro 3660
intro 3661
mp 3624 1793 3662
intro 3663
dne 3664
mp 3619 1793 1793
intro 3666
intro 3667
mp 3621 3665 3668
intro 3669
dne 3670
spec 3618 17 3671
= 1396 1396
spec 3657 501 1793
refl 1396
law 3675
mp 3673 3674 3676
intro 3677
mp 3659 3672 3678
= 1401 1401
spec 3653 142 1793
refl 1401
law 3682
mp 3680 3681 3683
intro 3684
mp 3655 3679 3685
* 142 501
= 340 3687
imp 3688 89
all 3689
imp 3690 89
= 70 3687
imp 3692 89
all 3693
imp 3694 89
= 474 5
imp 3696 89
all 3697
imp 3698 89
imp 445 3699
imp 1276 3700
= 595 5
imp 3702 89
all 3703
imp 3704 89
imp 468 3705
imp 3220 3706
all 3707
spec 1228 17 1793
spec 3708 5 3709
spec 3701 3370 3710
= 340 3612
imp 3712 89
all 3713
imp 3714 89
= 340 3607
imp 3716 89
all 3717
imp 3718 89
* 501 1062
= 59 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 919
imp 3632 3725
= 70 3612
imp 3727 89
all 3728
imp 3729 89
all 3726
imp 3731 89
imp 3730 3732
= 70 3607
imp 3734 89
all 3735
imp 3736 89
imp 3733 89
imp 3738 89
imp 3737 3739
mp 3738 1793 1793
intro 3741
intro 3742
mp 3740 1793 3743
intro 3744
dne 3745
mp 3731 1793 1793
intro 3747
intro 3748
mp 3733 3746 3749
intro 3750
dne 3751
spec 3726 17 3752
mp 3719 3753 1793
mp 3715 3754 1793
mp 437 3711 3755
* 501 758
= 59 3757
imp 3758 89
all 3759
imp 3760 89
* 501 17
* 3762 1
= 3763 592
imp 3764 89
all 3765
imp 3766 89
imp 468 3767
* 2525 1
= 3769 759
imp 3770 89
all 3771
imp 3772 89
imp 468 3773
all 3774
spec 1367 127 1793
spec 3775 1 3776
spec 3768 142 3777
= 59 1061
imp 3779 89
all 3780
imp 3781 89
imp 3284 1386
imp 3782 3783
= 595 758
imp 3785 89
all 3786
imp 3787 89
all 3784
imp 3789 89
imp 3788 3790
= 595 1062
imp 3792 89
all 3793
imp 3794 89
imp 3791 89
imp 3796 89
imp 3795 3797
mp 3796 1793 1793
intro 3799
intro 3800
mp 3798 1793 3801
intro 3802
dne 3803
mp 3789 1793 1793
intro 3805
intro 3806
mp 3791 3804 3807
intro 3808
dne 3809
spec 3784 1 3810
= 3546 3607
imp 3812 89
all 3813
imp 3814 89
imp 3767 468
imp 1721 3816
= 501 0
imp 3818 89
imp 3773 468
imp 3819 3820
all 3821
spec 1373 127 1793
spec 3822 1 3823
spec 3817 758 3824
mp 1616 3825 1793
= 1 472
refl 340
law 3828
subst 3827 340 5 1793 3829
mp 3737 1793 1793
intro 3831
intro 3832
mp 3740 1793 3833
intro 3834
dne 3835
subst 3632 5 340 3830 3836
mp 3815 3826 3837
mp 3284 3811 3838
= 3546 3612
imp 3840 89
all 3841
imp 3842 89
spec 3817 501 3824
mp 1616 3844 1793
mp 3730 1793 1793
intro 3846
intro 3847
mp 3733 3746 3848
intro 3849
dne 3850
subst 3724 5 340 3830 3851
mp 3843 3845 3852
mp 1386 3839 3853
mp 1286 3778 3854
subst 3761 340 5 1793 3855
mp 3695 3756 3856
mp 3691 1793 3857
intro 3858
gen 3859
mp 444 3686 3860
intro 3861
dne 3862
mp 3651 1793 3863
intro 3864
gen 3865
mp 3627 3647 3866
intro 3867
dne 3868
mp 1410 1793 3869
intro 3870
= 1 1406
= 3085 0
spec 49 17 1793
subst 3873 0 5 3144 3874
refl 3083
law 3876
subst 3872 3083 0 3875 3877
spec 102 1 1793
subst 468 0 3083 3878 3879
mp 1410 1793 3880
intro 3881
mp 3121 3871 3882
intro 3883
dne 3884
intro 3885
intro 3886
intro 3887
gen 3888
gen 3889
gen 3890
gen 3891
gen 3892
mp 1418 3596 3893
intro 3894
spec 435 1 1793
= 142 208
imp 3897 89
all 3898
spec 213 127 1793
mp 1616 3900 1793
= 163 17
* 163 208
= 3903 235
* 161 208
* 127 208
= 3905 3906
= 161 127
imp 3907 3908
* 501 127
* 3910 208
= 3911 236
= 3910 5
imp 3912 3913
all 3914
spec 244 163 1793
spec 3915 17 3916
spec 3909 1 3917
* 161 1
= 3919 340
* 161 501
= 3921 1
* 527 5
* 935 17
= 3924 1
* 1 501
= 595 3926
spec 66 142 1793
spec 3927 17 3928
subst 3925 161 1401 3929 1793
* 5 3370
= 1 3924
* 3370 5
* 3687 17
= 3934 1
* 127 3645
* 142 1396
= 3937 1
* 3644 142
* 1401 1
* 17 474
= 3940 3941
* 163 1
* 127 59
= 3943 3944
all 3945
spec 86 5 1793
spec 3946 127 3947
spec 3942 142 3948
* 163 142
= 3921 3926
* 1 142
= 474 3952
spec 66 127 1793
spec 3953 5 3954
refl 3950
law 3956
subst 3951 163 3644 3955 3957
= 1 3921
* 142 70
= 3919 3960
spec 3552 5 3553
spec 3961 142 3962
subst 3959 3950 3936 3963 3957
subst 3938 3950 3939 3958 3964
subst 3938 3939 3931 3949 3965
* 127 472
* 142 3762
= 3968 474
spec 3927 5 3928
refl 3967
law 3971
subst 3969 472 3645 3970 3972
* 3687 1
* 142 595
= 3974 3975
spec 3552 142 3553
spec 3976 5 3977
subst 3935 3967 3936 3973 3978
subst 3935 3936 3931 3966 3979
= 3924 2147
spec 3927 127 3928
refl 3923
law 3983
subst 3981 527 3370 3982 3984
subst 3925 3933 3931 3980 3985
subst 3932 3923 3931 3986 3984
subst 3922 3939 3931 3949 3958
subst 3922 3931 3923 3987 3988
subst 3922 3923 1401 3930 3989
subst 3920 142 208 1793 3990
mp 3904 3918 3991
mp 3902 1793 3992
intro 3993
gen 3994
mp 3899 3901 3995
intro 3996
dne 3997
mp 465 3896 3998
intro 3999
mp 437 1793 4000
intro 4001
gen 4002
mp 1363 1793 4003
intro 4004
dne 4005
intro 4006
intro 4007
gen 4008
gen 4009
gen 4010
mp 1374 3895 4011
intro 4012
* 527 1
= 4014 161
imp 4015 89
all 4016
imp 4017 89
spec 4016 1 1793
= 3923 1
* 127 70
* 142 163
= 4022 474
refl 4021
law 4024
subst 4023 70 5 1793 4025
* 1 1406
= 1 4022
= 4022 1
* 127 2147
* 142 3644
= 4031 1
* 1 306
* 5 527
= 4034 59
spec 3953 17 3954
refl 4033
law 4037
subst 4035 306 1406 4036 4038
* 3085 17
* 3645 1
* 5 474
= 4041 4042
spec 86 1 1793
spec 85 127 4044
spec 4043 17 4045
* 340 17
* 472 127
= 4048 3085
spec 3953 1 3954
refl 4047
law 4051
subst 4049 340 3085 4050 4052
= 1 4048
spec 3548 17 3554
subst 4054 4047 4030 4055 4052
subst 4032 4047 4040 4053 4056
subst 4032 4040 4033 4046 4057
subst 4032 4033 4027 4039 4058
subst 4023 70 2147 3498 4025
subst 4029 4030 4027 4059 4060
subst 4028 4021 4027 4061 4025
* 1406 1
= 3933 1
* 17 3085
= 3936 1
* 2147 127
* 3644 1
* 5 340
= 4068 4069
spec 85 17 4044
spec 4070 127 4071
* 70 127
= 3950 3952
refl 4073
law 4075
subst 4074 70 2147 3498 4076
= 1 3950
all 3548
spec 86 17 1793
spec 4079 1 4080
spec 3945 127 4081
subst 4078 4073 4065 4082 4076
subst 4066 4073 4067 4077 4083
subst 4066 4067 4027 4072 4084
* 17 340
= 3967 340
refl 4086
law 4088
subst 4087 340 3085 4050 4089
* 3370 1
* 127 474
= 4091 4092
spec 4079 127 4080
spec 4093 1 4094
subst 4064 4086 4065 4090 4095
subst 4064 4065 4027 4085 4096
= 3923 64
refl 1360
law 4099
subst 4098 306 1406 4036 4100
subst 4020 4063 4027 4097 4101
subst 4020 4027 4021 4062 4102
subst 4020 4021 163 4026 4103
mp 1361 4019 4104
intro 4105
mp 4018 1793 4106
intro 4107
gen 4108
mp 467 1793 4109
intro 4110
dne 4111
intro 4112
gen 4113
gen 4114
gen 4115
mp 1368 4013 4116
intro 4117
= 25 17
imp 4119 89
all 4120
imp 4121 89
= 128 127
imp 4123 89
all 4124
imp 4125 89
imp 1286 1251
all 4127
imp 4128 89
imp 923 4129
imp 4130 89
imp 4131 89
imp 1233 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4126 4137
= 25 142
imp 4139 89
all 4140
imp 4141 89
imp 4142 1353
all 4143
spec 1356 5 1793
spec 4144 5 4145
spec 4138 1 4146
spec 107 5 1793
mp 4122 4147 4148
gen 4149
gen 4150
mp 1359 4118 4151
intro 4152
= 25 258
imp 4154 89
all 4155
imp 4156 89
imp 4157 1353
all 4158
all 4159
imp 1356 4160
all 4161
= 25 0
imp 4163 89
all 4164
imp 4165 89
imp 4166 1353
all 4167
all 4168
ind 1356
imp 919 1241
all 4171
imp 4172 89
imp 92 4173
imp 4174 89
imp 4175 89
imp 923 4176
imp 4177 89
spec 1351 1 1793
= 70 17
imp 4180 89
all 4181
imp 4182 89
imp 919 919
imp 923 4184
all 4185
imp 4186 89
imp 4183 4187
imp 4188 89
imp 4189 89
imp 468 4190
imp 4191 89
spec 432 5 1793
mp 4166 4193 1793
subst 358 5 0 4194 2930
spec 1249 1 1793
subst 4192 0 5 4195 4196
mp 4178 4179 4197
intro 4198
intro 4199
gen 4200
gen 4201
mp 4169 4170 4202
imp 295 386
= 341 17
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 280 4209
imp 4210 89
imp 301 4211
imp 4212 89
imp 4204 4213
imp 4214 89
imp 4215 89
all 4216
spec 379 1 1793
spec 378 5 4218
imp 1340 89
all 4220
imp 4221 89
imp 1303 89
all 4223
= 8 142
imp 4225 89
all 4226
imp 4227 89
= 25 501
imp 4229 89
all 4230
imp 4231 89
imp 4232 1353
= 25 758
imp 4234 89
all 4235
imp 4236 89
imp 4237 1353
all 4238
spec 4239 1 1793
spec 4233 17 4240
= 7 499
imp 4242 89
all 4243
imp 4244 89
spec 382 1 1793
spec 381 127 4246
= 128 499
imp 4248 89
all 4249
imp 4250 89
= 143 5
imp 4252 89
all 4253
imp 4254 89
imp 4255 201
imp 1320 4256
= 522 17
imp 4258 89
all 4259
imp 4260 89
= 522 5
imp 4262 89
all 4263
imp 4264 89
imp 123 4265
imp 4261 4266
all 4267
spec 140 208 1793
spec 4268 17 4269
spec 4257 258 4270
mp 4212 1793 1793
intro 4272
intro 4273
mp 4214 1793 4274
intro 4275
dne 4276
= 0 17
imp 4278 89
= 2 127
imp 4280 89
all 4281
imp 4282 89
= 0 1
imp 4284 89
imp 4285 250
imp 112 4286
spec 225 0 1793
spec 4287 17 4288
spec 112 17 1793
mp 4283 4289 4290
refl 0
law 4292
subst 206 0 17 1793 4293
mp 295 1793 4294
intro 4295
mp 4279 4291 4296
mp 301 4277 4297
mp 280 1793 1793
intro 4299
intro 4300
mp 4210 4298 4301
intro 4302
dne 4303
mp 280 4271 4304
mp 4251 4305 1793
mp 4245 4247 4306
mp 4228 4241 4307
imp 1386 1287
all 4309
imp 4310 89
imp 1233 4311
imp 4312 89
imp 4313 89
imp 1286 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
spec 4317 1 1793
= 17 127
imp 722 4321
+ 595 127
= 4323 142
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 526 4328
imp 4329 89
imp 728 4330
imp 4331 89
imp 4322 4332
imp 4333 89
imp 1386 923
imp 1233 4335
all 4336
imp 4337 89
imp 1286 4338
imp 4339 89
imp 4340 89
imp 919 4341
imp 4342 89
imp 4343 4316
imp 4334 4344
= 5 142
imp 3818 4346
= 246 758
imp 4348 89
all 4349
imp 4350 89
+ 761 17
= 4352 501
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 995 4357
imp 4358 89
imp 4351 4359
imp 4360 89
imp 4347 4361
imp 4362 89
imp 3284 923
imp 919 4364
all 4365
imp 4366 89
imp 1386 4367
imp 4368 89
imp 4369 89
imp 923 4370
imp 4371 89
imp 3284 4335
all 4373
imp 4374 89
imp 1286 4375
imp 4376 89
imp 4377 89
imp 1386 4378
imp 4379 89
imp 4372 4380
imp 4363 4381
all 4382
= 758 0
imp 4384 1311
= 246 1062
imp 4386 89
all 4387
imp 4388 89
= 184 1062
imp 4390 89
all 4391
imp 4392 89
* 1062 1
+ 4394 17
= 4395 127
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4389 4402
imp 4403 89
imp 4385 4404
imp 4405 89
imp 3782 923
imp 919 4407
all 4408
imp 4409 89
imp 3284 4410
imp 4411 89
imp 4412 89
imp 923 4413
imp 4414 89
imp 3782 1260
all 4416
imp 4417 89
imp 919 4418
imp 4419 89
imp 4420 89
imp 3284 4421
imp 4422 89
imp 4415 4423
imp 4406 4424
all 4425
all 4426
spec 1345 127 1793
spec 4427 17 4428
spec 4383 5 4429
spec 4345 1 4430
mp 1332 4431 1793
mp 1303 4432 1793
mp 1340 4320 4433
intro 4434
mp 4319 1793 4435
intro 4436
gen 4437
mp 4224 4308 4438
intro 4439
dne 4440
mp 4222 1793 4441
intro 4442
gen 4443
mp 4217 4219 4444
intro 4445
dne 4446
mp 1353 1793 4447
intro 4448
subst 4192 0 5 3144 4196
mp 4178 4179 4450
intro 4451
mp 1353 1793 4452
intro 4453
mp 3121 4449 4454
intro 4455
dne 4456
intro 4457
gen 4458
gen 4459
intro 4460
gen 4461
mp 4162 4203 4462
mp 1357 4153 4463
intro 4464
imp 1286 4335
all 4466
imp 4467 89
imp 1286 4468
imp 4469 89
imp 4470 89
imp 1233 4471
imp 4472 89
imp 4473 4316
imp 1386 1251
all 4475
imp 4476 89
imp 923 4477
imp 4478 89
imp 4479 89
imp 1286 4480
imp 4481 89
imp 919 4335
all 4483
imp 4484 89
imp 1286 4485
imp 4486 89
imp 4487 89
imp 923 4488
imp 4489 89
imp 4482 4490
all 4491
spec 1271 17 1793
spec 4492 127 4493
spec 4474 1 4494
= 673 1919
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
+ 142 759
+ 501 761
= 4503 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4343 4473
imp 4511 4512
* 1062 5
+ 501 4514
+ 127 4394
= 4515 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 1286 4364
all 4524
imp 4525 89
imp 1386 4526
imp 4527 89
imp 4528 89
imp 1233 4529
imp 4530 89
imp 4531 4372
imp 4523 4532
all 4533
* 1061 5
+ 142 4535
* 1061 1
+ 127 4537
= 4536 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 1233 4407
all 4546
imp 4547 89
imp 3284 4548
imp 4549 89
imp 4550 89
imp 919 4551
imp 4552 89
imp 4553 4415
imp 4545 4554
all 4555
all 4556
spec 1308 127 1793
spec 4557 5 4558
spec 4534 17 4559
spec 4513 1 4560
imp 722 338
= 746 142
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 536 4567
imp 4568 89
imp 728 4569
imp 4570 89
imp 4562 4571
imp 4572 89
+ 17 759
= 4574 4504
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4573 4581
= 1 142
imp 296 4583
= 364 501
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 363 4589
imp 4590 89
imp 328 4591
imp 4592 89
imp 4584 4593
imp 4594 89
+ 758 340
= 456 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4595 4603
all 4604
spec 578 17 1793
spec 4605 127 4606
spec 4582 5 4607
mp 1332 4608 1793
mp 4502 4561 4609
mp 1303 4610 1793
mp 1295 4495 4611
intro 4612
intro 4613
gen 4614
gen 4615
gen 4616
gen 4617
mp 1346 4465 4618
intro 4619
+ 127 69
+ 0 70
= 4621 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
spec 470 1 1793
spec 469 5 4630
= 828 4622
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
+ 142 70
= 4621 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
+ 142 163
+ 501 340
= 4647 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
+ 501 163
= 4656 695
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
= 4647 695
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4663 4670
imp 4655 4671
+ 501 472
= 4673 484
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
= 4673 475
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 482 4687
imp 4680 4688
all 4689
spec 693 1 1793
spec 692 5 4691
spec 4690 17 4692
spec 4672 0 4693
= 456 4648
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4663 4701
spec 494 1 1793
spec 493 17 4703
spec 4702 5 4704
= 70 501
imp 4706 89
all 4707
imp 4708 89
+ 17 761
= 760 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 4663
imp 4709 4718
= 340 758
imp 4720 89
all 4721
imp 4722 89
+ 127 4514
+ 17 4394
= 4724 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 482
imp 4723 4733
all 4734
spec 1281 1 1793
spec 1280 127 4736
spec 4735 17 4737
spec 4719 5 4738
mp 1292 1793 1793
intro 4740
intro 4741
mp 1294 1793 4742
intro 4743
dne 4744
mp 1233 1793 1793
intro 4746
intro 4747
mp 1291 4745 4748
intro 4749
dne 4750
mp 1233 4739 4751
mp 612 4752 1793
mp 836 4705 4753
mp 4646 4694 4754
spec 624 1 1793
spec 623 17 4756
mp 919 1793 1793
intro 4758
intro 4759
mp 1294 1793 4760
intro 4761
dne 4762
mp 919 4757 4763
mp 4638 4755 4764
mp 4629 4631 4765
mp 923 1793 4766
mp 1233 1793 4751
imp 1386 919
imp 1286 4769
all 4770
imp 4771 89
imp 4709 4772
imp 4773 89
imp 4774 89
imp 3512 4775
mp 4774 1793 1793
intro 4777
intro 4778
mp 4776 1793 4779
intro 4780
dne 4781
mp 4771 1793 1793
intro 4783
intro 4784
mp 4773 4782 4785
intro 4786
dne 4787
spec 4770 1 4788
+ 501 69
= 4790 4622
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
spec 469 127 4630
= 4790 4639
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
+ 758 163
= 4806 4648
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 4806 695
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4663 4820
imp 4813 4821
+ 1062 472
= 4823 484
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
= 4823 475
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 482 4837
imp 4830 4838
all 4839
spec 692 127 4691
spec 4840 17 4841
spec 4822 0 4842
+ 501 70
= 828 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
spec 4702 127 4704
= 70 758
imp 4853 89
all 4854
imp 4855 89
= 4515 4725
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 4663
imp 4856 4864
= 340 1062
imp 4866 89
all 4867
imp 4868 89
+ 127 4535
+ 17 4537
= 4870 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 482
imp 4869 4879
all 4880
spec 1280 142 4736
spec 4881 17 4882
spec 4865 127 4883
mp 1286 4884 1793
+ 758 4514
= 4886 4725
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
+ 17 4514
+ 758 4394
= 4894 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4893 4902
+ 17 4535
= 4904 4538
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4878 4911
all 4912
spec 494 142 1793
spec 4913 127 4914
spec 4903 17 4915
mp 769 4916 1793
mp 4511 4885 4917
mp 4851 4852 4918
mp 4805 4843 4919
mp 919 4757 1793
mp 4638 4920 4921
mp 4797 4798 4922
mp 1233 4789 4923
mp 1286 4924 1793
intro 4925
intro 4926
gen 4927
mp 1297 4768 4928
intro 4929
mp 1300 4767 4930
intro 4931
intro 4932
intro 4933
gen 4934
gen 4935
gen 4936
gen 4937
mp 1309 4620 4938
intro 4939
+ 127 761
= 4503 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
+ 142 4394
= 4515 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
+ 758 4535
+ 501 4537
= 4957 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
* 1062 306
+ 501 4966
= 4967 4949
imp 4968 89
all 4969
imp 4970 89
spec 4963 69 1793
* 758 69
+ 142 4973
* 758 70
+ 127 4975
= 4974 4976
spec 4969 70 1793
= 4967 1
* 2525 5
+ 142 4980
* 1062 127
* 4982 17
+ 501 4983
= 4984 1
+ 501 2525
= 4986 1
= 4503 1
+ 127 3769
* 4982 5
+ 142 4990
= 4991 1
* 17 758
* 1 4993
+ 4994 127
* 1062 163
+ 142 4996
= 1 4997
= 4997 1
+ 127 4994
+ 1 142
= 143 5001
spec 15 127 1793
spec 5002 4994 5003
= 4997 143
= 4996 1
* 758 2147
* 1062 3644
= 5008 1
* 1 2525
* 5 4982
= 5011 59
* 1 1062
= 4394 5013
spec 66 758 1793
spec 5014 17 5015
refl 5010
law 5017
subst 5012 2525 4993 5016 5018
* 1 758
* 5020 17
* 5 1062
* 5022 1
* 5 4394
= 5023 5024
spec 85 758 4044
spec 5025 17 5026
* 761 17
* 4514 127
= 5029 3085
spec 5014 1 5015
refl 5028
law 5032
subst 5030 761 5020 5031 5033
= 1 5029
* 4514 1
* 1062 59
= 5036 5037
* 4535 1
* 1061 59
= 5039 5040
all 5041
spec 86 758 1793
spec 5042 1 5043
spec 5038 17 5044
subst 5035 5028 5007 5045 5033
subst 5009 5028 5021 5034 5046
subst 5009 5021 5010 5027 5047
subst 5009 5010 4994 5019 5048
= 4996 4394
refl 4975
law 5051
subst 5050 70 2147 3498 5052
subst 5006 5007 4994 5049 5053
refl 4976
law 5055
subst 5005 4975 4994 5054 5056
subst 4999 5000 4995 5004 5057
subst 4998 4976 4995 5058 5056
= 4991 143
= 4990 1
* 4993 1
* 127 1062
* 5063 5
= 5064 1
* 17 5020
* 127 5022
= 5067 1
* 2147 758
spec 4070 758 4071
* 70 758
* 163 1062
= 5072 5013
refl 5071
law 5074
subst 5073 70 2147 3498 5075
= 1 5072
spec 3945 758 4081
subst 5077 5071 5066 5078 5075
subst 5068 5071 5069 5076 5079
subst 5068 5069 4994 5070 5080
* 17 761
* 127 4514
= 5083 340
refl 5082
law 5085
subst 5084 761 5020 5031 5086
* 5063 1
* 127 4394
= 5088 5089
spec 4079 758 4080
spec 5090 1 5091
subst 5065 5082 5066 5087 5092
subst 5065 5066 4994 5081 5093
= 4990 64
refl 3769
law 5096
subst 5095 2525 4993 5016 5097
subst 5061 5062 4994 5094 5098
refl 4989
law 5100
subst 5060 3769 4994 5099 5101
subst 4992 5000 4995 5004 5102
subst 4992 4995 4976 5059 5103
+ 142 64
= 4503 5105
= 1 4982
refl 2525
law 5108
subst 5107 2525 501 1793 5109
refl 605
law 5111
subst 5106 501 2525 5110 5112
subst 4988 4989 4976 5104 5113
subst 4987 605 4976 5114 1793
+ 501 2147
= 4984 5116
refl 4981
law 5118
subst 5117 2525 501 1793 5119
subst 4985 604 4976 5115 5120
* 5 4993
+ 5122 142
= 1 4984
+ 142 5122
+ 501 1
+ 1 501
= 5126 5127
spec 15 142 1793
spec 5128 5122 5129
= 4984 5126
= 4983 1
* 4993 5
* 5063 17
= 5134 1
* 5 758
* 17 5136
* 17 1062
* 127 5138
= 5139 1
* 3083 758
= 4063 4086
spec 3946 17 3947
spec 5142 758 5143
* 69 758
* 306 1062
= 5146 5013
refl 5145
law 5148
subst 5147 69 3083 3088 5149
= 1 5146
= 1360 4021
spec 4079 5 4080
spec 5152 758 5153
subst 5151 5145 5137 5154 5149
subst 5140 5145 5141 5150 5155
subst 5140 5141 5122 5144 5156
* 17 759
* 1062 17
* 127 5159
= 5160 340
spec 5014 5 5015
refl 5158
law 5163
subst 5161 759 5136 5162 5164
spec 5090 5 5091
subst 5135 5158 5137 5165 5166
subst 5135 5137 5122 5157 5167
= 4983 2147
refl 4980
law 5170
subst 5169 2525 4993 5016 5171
subst 5132 5133 5122 5168 5172
subst 5131 4980 5122 5173 5119
subst 4985 5125 5123 5130 5174
subst 5124 4981 5123 5175 5119
= 4967 5126
= 4966 1
* 758 3083
* 1062 1406
= 5180 1
* 5 2525
* 17 4982
= 5183 70
refl 5182
law 5185
subst 5184 2525 4993 5016 5186
* 5136 17
* 5138 1
* 17 4394
= 5189 5190
spec 3946 758 3947
spec 5191 17 5192
* 759 17
* 5159 127
= 5195 3085
refl 5194
law 5197
subst 5196 759 5136 5162 5198
= 1 5195
* 5159 1
* 1062 70
= 5201 5202
spec 5042 5 5043
spec 5203 17 5204
subst 5200 5194 5179 5205 5198
subst 5181 5194 5188 5199 5206
subst 5181 5188 5182 5193 5207
subst 5181 5182 5122 5187 5208
= 4966 4394
refl 4973
law 5211
subst 5210 69 3083 3088 5212
subst 5178 5179 5122 5209 5213
refl 4974
law 5215
subst 5177 4973 5122 5214 5216
subst 4979 5125 5123 5130 5217
subst 4979 5123 4981 5176 5218
subst 4979 4981 4976 5121 5219
mp 4977 4978 5220
intro 5221
mp 4971 4972 5222
intro 5223
mp 4965 1793 5224
intro 5225
gen 5226
mp 608 1793 5227
intro 5228
dne 5229
mp 4956 1793 5230
intro 5231
gen 5232
mp 611 1793 5233
intro 5234
dne 5235
mp 4948 1793 5236
intro 5237
gen 5238
mp 1275 1793 5239
intro 5240
dne 5241
intro 5242
intro 5243
gen 5244
gen 5245
gen 5246
gen 5247
mp 1282 4940 5248
intro 5249
mp 1256 1793 1793
intro 5251
intro 5252
mp 1258 1793 5253
intro 5254
dne 5255
mp 923 1793 1793
intro 5257
intro 5258
mp 1255 5256 5259
intro 5260
dne 5261
mp 923 1793 5262
mp 1258 1793 4760
intro 5264
dne 5265
mp 919 1793 5266
imp 1233 919
imp 1286 5268
all 5269
imp 5270 89
imp 818 5271
imp 5272 89
imp 5273 89
imp 3512 5274
mp 5273 1793 1793
intro 5276
intro 5277
mp 5275 1793 5278
intro 5279
dne 5280
mp 5270 1793 1793
intro 5282
intro 5283
mp 5272 5281 5284
intro 5285
dne 5286
spec 5269 1 5287
mp 1233 5288 1793
mp 919 5289 1793
intro 5290
intro 5291
gen 5292
mp 1262 5267 5293
intro 5294
mp 1265 5263 5295
intro 5296
intro 5297
gen 5298
gen 5299
gen 5300
mp 1272 5250 5301
intro 5302
mp 102 1793 3879
spec 92 1 1793
mp 92 1793 5305
intro 1793
intro 5307
gen 5308
mp 1243 5306 5309
intro 5310
mp 1246 5304 5311
intro 5312
gen 5313
mp 1250 5303 5314
intro 5315
imp 3705 468
imp 4709 5317
spec 1228 1 1793
spec 1227 127 5319
spec 5318 17 5320
mp 1233 5321 1793
mp 1276 5322 1793
mp 919 3267 5323
mp 923 5324 1793
intro 5325
intro 5326
gen 5327
intro 5328
intro 5329
gen 5330
gen 5331
gen 5332
mp 1240 5316 5333
intro 5334
= 595 127
imp 5336 89
all 5337
imp 5338 89
= 3547 17
spec 5337 59 1793
* 501 69
= 5342 1
* 3762 5
= 5344 1
= 5344 64
refl 3546
law 5347
subst 5346 472 127 1793 5348
subst 5345 340 17 1793 5349
= 1 5344
* 501 70
= 3763 5352
* 759 1
* 758 59
= 5354 5355
all 5356
spec 86 142 1793
spec 5357 5 5358
spec 5353 1 5359
subst 5351 3546 3547 5360 5348
subst 5343 3546 17 5350 5361
mp 5340 5341 5362
intro 5363
mp 5339 1793 5364
intro 5365
gen 5366
mp 436 1793 5367
intro 5368
dne 5369
mp 3249 1793 5370
intro 5371
gen 5372
mp 436 1793 5373
intro 5374
dne 5375
intro 5376
intro 5377
gen 5378
gen 5379
gen 5380
mp 1229 5335 5381
intro 5382
s 396
s 873
= 5385 1
s 414
= 1 2936
+ 414 0
s 5389
+ 1944 0
s 5391
= 5392 208
add0 414
law 5394
refl 5390
law 5396
subst 5393 5389 414 5395 5397
addS 414 0
law 5399
subst 2937 5390 5387 5398 5400
refl 2935
law 5402
subst 5388 2935 5387 5401 5403
= 5385 208
refl 5384
law 5406
subst 5405 396 414 2983 5407
subst 5386 5387 2935 5404 5408
subst 5386 2935 2932 2960 5409
subst 5386 2932 888 2988 5410
subst 5386 888 5 2931 5411
= 976 873
imp 5413 89
all 5414
imp 5415 89
= 907 6
imp 5417 89
all 5418
imp 5419 89
imp 2877 5420
spec 190 384 1793
spec 5421 396 5422
* 384 17
= 8 5424
imp 5425 89
all 5426
imp 5427 89
* 384 51
= 5429 1
* 1964 51
= 5431 1
spec 2047 51 2054
subst 5432 2732 1964 2745 5433
= 5429 52
refl 5429
law 5436
subst 5435 384 1964 2349 5437
subst 5430 5431 1964 5434 5438
subst 5430 1964 384 2890 5439
+ 5429 1
= 5441 873
imp 5442 89
all 5443
imp 5444 89
imp 250 5445
imp 2873 5446
+ 5424 1
= 5448 873
imp 5449 89
all 5450
imp 5451 89
imp 123 5452
imp 2873 5453
all 5454
= 976 127
imp 5456 89
all 5457
imp 5458 89
= 5448 163
imp 5460 89
all 5461
imp 5462 89
imp 123 5463
imp 5459 5464
all 5465
all 5466
spec 172 384 1793
spec 5467 384 5468
spec 5455 51 5469
spec 5447 1 5470
spec 107 384 1793
mp 2873 5471 5472
spec 4287 1 4288
spec 112 1 1793
mp 112 5474 5475
subst 206 0 1 1793 4293
mp 206 1793 5477
intro 5478
mp 4285 5476 5479
mp 250 5473 5480
subst 5428 5429 384 5440 5481
mp 5416 5423 5482
subst 915 5384 5 5412 5483
intro 5484
= 5 51
* 384 0
+ 5487 51
= 5488 1
+ 0 51
spec 3 51 1793
= 5488 2702
= 5487 1
* 1964 0
mul0 1964
law 5495
* 1 0
= 5487 5497
refl 5487
law 5499
subst 5498 384 1964 2349 5500
subst 5493 5494 0 5496 5501
refl 5488
law 5503
subst 5492 5487 0 5502 5504
subst 5489 5490 51 5491 5505
= 874 888
subst 5507 1 0 1793 2985
subst 2934 5488 51 5506 5508
subst 543 888 51 5509 1793
mp 5486 1793 5510
intro 5511
mp 207 5485 5512
mp 911 1793 5513
intro 5514
gen 5515
mp 891 1793 5516
intro 5517
dne 5518
intro 5519
intro 5520
gen 5521
mp 1224 5383 5522
intro 5523
= 184 3910
imp 5525 89
all 5526
imp 5527 89
= 7 3910
imp 5529 89
all 5530
imp 5531 89
* 758 142
* 5533 5
+ 306 5534
* 5533 1
+ 51 5536
= 5535 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5532 5545
imp 5546 89
imp 5547 89
imp 5528 5548
imp 5549 89
= 7 5533
imp 5551 89
all 5552
imp 5553 89
* 1062 501
* 5555 5
+ 957 5556
* 5555 1
+ 51 5558
= 5557 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5554 5567
imp 5568 89
imp 5569 89
imp 5554 5570
imp 5571 89
* 1011 1062
* 5573 5
+ 17 5574
* 5573 1
+ 142 5576
= 5575 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 1060 5585
imp 1106 5585
imp 5587 89
imp 5586 5588
imp 5589 89
all 5590
all 5591
imp 5592 89
imp 5572 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5550 5598
all 5599
all 5600
imp 1235 5601
imp 915 5602
imp 2678 5603
spec 1125 5 1793
spec 5604 1 5605
intro 5606
intro 5607
gen 5608
gen 5609
mp 1220 5524 5610
intro 5611
= 522 1141
imp 5613 89
all 5614
imp 5615 89
+ 161 1164
= 5617 1167
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 1162 5625
imp 5626 89
imp 5627 89
imp 5616 5628
imp 5629 89
= 7 1163
imp 5631 89
all 5632
imp 5633 89
+ 957 2559
+ 51 2561
= 5635 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5634 5644
imp 5645 89
imp 5646 89
imp 5634 5647
imp 5648 89
s 1061
* 1131 5650
* 5651 5
+ 17 5652
* 5651 1
+ 142 5654
= 5653 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 1689 5663
imp 1106 5663
imp 5665 89
imp 5664 5666
imp 5667 89
all 5668
all 5669
imp 5670 89
imp 5649 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5630 5676
= 184 1163
imp 5678 89
all 5679
imp 5680 89
+ 306 2559
= 5682 5636
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5634 5690
imp 5691 89
imp 5692 89
imp 5681 5693
imp 5694 89
= 7 2558
imp 5696 89
all 5697
imp 5698 89
+ 957 1183
+ 51 1185
= 5700 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5699 5709
imp 5710 89
imp 5711 89
imp 5699 5712
imp 5713 89
s 1011
* 1131 5715
* 5716 5
+ 17 5717
* 5716 1
+ 142 5719
= 5718 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 1060 5728
imp 1106 5728
imp 5730 89
imp 5729 5731
imp 5732 89
all 5733
all 5734
imp 5735 89
imp 5714 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5695 5741
all 5742
spec 1210 17 1793
spec 5743 5 5744
spec 5677 1 5745
intro 5746
intro 5747
gen 5748
gen 5749
gen 5750
mp 1216 5612 5751
intro 5752
mp 864 2868 1793
mp 892 1793 5754
intro 5755
dne 5756
intro 5757
mp 900 1793 5758
mp 894 1793 1793
intro 5760
intro 5761
mp 896 2862 5762
intro 5763
dne 5764
mp 892 5765 1793
mp 418 5766 1793
intro 5767
intro 5768
mp 901 5759 5769
intro 5770
gen 5771
mp 905 5753 5772
intro 5773
imp 385 206
+ 873 1
= 5776 17
imp 5777 89
imp 395 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 391 5783
imp 5784 89
imp 5775 5785
imp 5786 89
imp 5787 89
all 5788
spec 336 1 1793
spec 335 384 5790
= 17 888
imp 5792 89
all 5793
imp 5794 89
imp 385 358
= 397 127
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 395 5801
imp 5802 89
imp 391 5803
imp 5804 89
imp 5796 5805
imp 5806 89
imp 5807 89
all 5808
imp 848 89
all 5810
imp 5811 89
spec 379 5 1793
spec 5812 384 5813
= 17 874
spec 1806 5 1793
+ 5424 51
= 1 5817
= 5817 1
imp 385 296
= 5448 127
imp 5821 89
imp 395 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 391 5827
imp 5828 89
imp 5820 5829
imp 5830 89
imp 385 295
+ 2802 1
= 5833 142
imp 5834 89
imp 395 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 391 5840
imp 5841 89
imp 5832 5842
imp 5843 89
imp 385 338
= 397 142
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 395 5850
imp 5851 89
imp 391 5852
imp 5853 89
imp 5845 5854
imp 5855 89
imp 5856 5821
imp 5844 5857
= 5448 501
imp 5859 89
imp 395 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 391 5865
imp 5866 89
imp 5820 5867
imp 5868 89
imp 385 4583
= 397 501
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 395 5875
imp 5876 89
imp 391 5877
imp 5878 89
imp 5870 5879
imp 5880 89
= 5776 142
imp 5881 5882
imp 5869 5883
all 5884
= 307 758
imp 5886 89
imp 305 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 301 5892
imp 5893 89
imp 297 5894
imp 5895 89
= 1 501
imp 295 5897
= 341 758
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 280 5903
imp 5904 89
imp 301 5905
imp 5906 89
imp 5898 5907
imp 5908 89
= 281 501
imp 5909 5910
imp 5896 5911
all 5912
all 5913
spec 566 17 1793
spec 5914 384 5915
spec 5885 5 5916
spec 5858 1 5917
mp 5831 5918 1793
mp 5807 5919 1793
= 5817 5448
imp 5856 409
imp 1813 89
all 5922
imp 5923 5924
imp 5924 5923
imp 5926 89
imp 5925 5927
spec 871 17 1793
mp 5925 1793 1793
intro 5930
intro 5931
mp 5928 5929 5932
intro 5933
dne 5934
mp 5923 5935 1793
spec 5922 1 5936
mp 5807 5937 1793
subst 386 1 51 5938 3156
refl 874
law 5940
subst 5921 51 1 5939 5941
subst 5819 5776 17 5920 5942
subst 5818 874 17 5943 5941
mp 5815 5816 5944
intro 5945
mp 1808 1793 5946
intro 5947
gen 5948
mp 5809 5814 5949
intro 5950
dne 5951
mp 5795 1793 5952
intro 5953
gen 5954
mp 5789 5791 5955
intro 5956
dne 5957
intro 5958
mp 893 1793 5959
= 17 414
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
spec 886 1 1793
subst 864 888 5 2931 5966
mp 5965 1793 5967
intro 5968
gen 5969
mp 891 1793 5970
intro 5971
dne 5972
intro 5973
mp 894 5960 5974
intro 5975
gen 5976
mp 898 5774 5977
intro 5978
spec 880 1 1793
imp 885 879
imp 879 885
imp 5982 89
imp 5981 5983
spec 427 888 1793
mp 5981 1793 1793
intro 5986
intro 5987
mp 5984 5985 5988
intro 5989
dne 5990
mp 885 5991 1793
mp 879 5980 5992
intro 5993
gen 5994
mp 887 5979 5995
intro 5996
= 396 5817
imp 5998 89
spec 877 5 1793
spec 5999 1 6000
mp 875 6001 1793
mp 89 1793 6002
intro 6003
gen 6004
mp 877 1793 6005
intro 6006
dne 6007
intro 6008
gen 6009
mp 881 5997 6010
intro 6011
imp 219 89
s 5817
+ 6014 1
= 6015 5817
imp 6016 89
all 6017
imp 6018 89
spec 196 874 1793
+ 5817 1
= 6021 5817
imp 6022 89
all 6023
imp 6024 89
+ 2802 51
s 6026
+ 6027 1
= 6028 6026
imp 6029 89
all 6030
imp 6031 89
+ 6026 1
= 6033 5
imp 6034 89
all 6035
imp 6036 89
= 6028 5
imp 6038 89
all 6039
imp 6040 89
imp 6037 6041
imp 6032 6042
* 384 142
+ 6044 51
s 6045
+ 6046 1
= 6047 17
imp 6048 89
all 6049
imp 6050 89
= 6047 5
imp 6052 89
all 6053
imp 6054 89
imp 123 6055
imp 6051 6056
all 6057
s 874
spec 140 6059 1793
spec 6058 874 6060
spec 6043 874 6061
* 384 183
+ 6063 1
= 6064 5817
imp 6065 89
all 6066
imp 6067 89
= 6015 6063
imp 6069 89
all 6070
imp 6071 89
* 384 258
= 6028 6073
imp 6074 89
all 6075
imp 6076 89
+ 6073 1
= 6078 5
imp 6079 89
all 6080
imp 6081 89
imp 6082 6041
imp 6077 6083
* 384 6
spec 6058 6085 6060
spec 6084 874 6086
= 6059 6085
= 6014 1
imp 6089 6041
spec 125 6059 1793
spec 6090 6085 6091
+ 51 1944
+ 51 6093
= 1 6063
= 6063 1
* 1964 2048
+ 51 17
* 1964 6098
= 6099 1
+ 2048 2048
+ 6098 6098
= 6102 1
+ 5 2048
+ 51 6104
+ 17 6098
+ 51 6106
= 6107 246
+ 17 246
+ 51 25
= 6109 6110
+ 5 128
= 2390 6112
all 6113
spec 34 5 1793
spec 6114 51 6115
spec 6111 5 6116
refl 6105
law 6118
subst 6108 6104 6093 6117 6119
+ 6098 1
= 6121 6110
spec 2177 5 2178
spec 6122 2048 6123
subst 6103 6105 6094 6120 6124
* 51 2048
+ 6126 6126
* 51 6098
+ 6128 6128
= 6129 1
+ 2048 6126
+ 6098 6128
= 6132 6121
= 6128 1
+ 2731 977
+ 2731 1976
= 6136 1
+ 51 977
+ 51 1976
= 6139 246
refl 6138
law 6141
subst 6140 977 5 2035 6142
= 6136 2039
refl 6135
law 6145
subst 6144 2731 51 2736 6146
subst 6137 6138 2048 6143 6147
spec 2748 5 2749
subst 6134 6135 2048 6148 6149
refl 6131
law 6151
subst 6133 6126 2048 6150 6152
+ 1 6128
= 6129 6154
refl 6127
law 6156
subst 6155 6126 2048 6150 6157
subst 6130 6131 6101 6153 6158
spec 2047 2048 2054
subst 6100 6127 6101 6159 6160
subst 6100 6101 6094 6125 6161
* 1964 6
* 1964 183
= 6164 2045
= 183 1
= 25 42
spec 15 5 1793
spec 6167 51 6168
+ 17 51
= 1 6170
= 6170 1
+ 5 0
s 6173
+ 17 0
s 6175
= 6176 208
add0 5
law 6178
refl 6174
law 6180
subst 6177 6173 5 6179 6181
addS 5 0
law 6183
subst 6172 6174 6 6182 6184
refl 2945
law 6186
subst 6171 2945 6 6185 6187
subst 6166 2945 2048 6169 6188
refl 6163
law 6190
subst 6165 6 2048 6189 6191
* 1 183
= 6063 6193
refl 6085
law 6195
subst 6194 384 1964 2349 6196
subst 6096 6163 6097 6192 6197
subst 6096 6097 6094 6162 6198
subst 6095 6085 6094 6199 6196
+ 6093 51
+ 51 1946
+ 6202 51
= 6203 1
+ 51 2936
+ 1946 51
+ 51 6206
= 6207 246
= 6206 1
+ 17 6170
= 6210 25
refl 2946
law 6212
subst 6211 2945 2048 6169 6213
spec 2389 51 2394
subst 6209 2946 6104 6214 6215
subst 6209 6104 6093 6117 6216
refl 6205
law 6218
subst 6208 2936 6093 6217 6219
+ 6202 1
+ 51 2387
= 6221 6222
spec 2177 1944 2178
spec 6223 51 6224
subst 6204 6205 6094 6220 6225
s 6093
= 1 6203
+ 6093 0
s 6229
+ 6202 0
s 6231
= 6232 208
add0 6093
law 6234
refl 6230
law 6236
subst 6233 6229 6093 6235 6237
addS 6093 0
law 6239
subst 6204 6230 6227 6238 6240
refl 6201
law 6242
subst 6228 6201 6227 6241 6243
= 6014 208
= 5817 2702
= 5424 1
= 5424 2147
refl 873
law 6249
subst 6248 384 1964 2349 6250
subst 6247 2020 1944 2056 6251
subst 6246 873 1944 6252 5941
subst 5819 2936 6093 6217 6253
refl 6059
law 6255
subst 6245 874 6093 6254 6256
subst 6089 6227 6201 6244 6257
subst 6089 6201 6094 6226 6258
subst 6089 6094 6085 6200 6259
mp 6088 6092 6260
mp 6072 6087 6261
= 5776 5817
imp 6263 89
all 6264
imp 6265 89
= 6064 873
imp 6267 89
all 6268
imp 6269 89
= 6078 5424
imp 6271 89
all 6272
imp 6273 89
= 5448 5
imp 6275 89
all 6276
imp 6277 89
imp 6278 6082
imp 6274 6279
* 384 499
+ 6281 1
= 6282 17
imp 6283 89
all 6284
imp 6285 89
= 6282 5
imp 6287 89
all 6288
imp 6289 89
imp 123 6290
imp 6286 6291
all 6292
spec 140 6085 1793
spec 6293 396 6294
spec 6280 874 6295
= 6078 873
imp 6297 89
all 6298
imp 6299 89
imp 4265 6300
imp 2873 6301
spec 5455 6 5469
spec 6302 1 6303
mp 2873 6304 5472
spec 497 1 1793
spec 496 5 6306
mp 6013 6307 1793
mp 201 6305 6308
mp 6270 6296 6309
imp 2962 6278
spec 125 396 1793
spec 6311 874 6312
mp 875 6313 1793
mp 6266 6310 6314
mp 6068 6262 6315
mp 6019 6062 6316
spec 107 874 1793
mp 6025 6317 6318
mp 6019 6020 6319
mp 89 1793 6320
intro 6321
s 5424
+ 6323 1
= 6324 5424
imp 6325 89
all 6326
imp 6327 89
spec 196 873 1793
= 5448 5424
imp 6330 89
all 6331
imp 6332 89
s 2802
+ 6334 1
= 6335 2802
imp 6336 89
all 6337
imp 6338 89
= 5833 5
imp 6340 89
all 6341
imp 6342 89
= 6335 5
imp 6344 89
all 6345
imp 6346 89
imp 6343 6347
imp 6339 6348
s 6044
+ 6350 1
= 6351 17
imp 6352 89
all 6353
imp 6354 89
= 6351 5
imp 6356 89
all 6357
imp 6358 89
imp 123 6359
imp 6355 6360
all 6361
spec 140 5385 1793
spec 6362 873 6363
spec 6349 873 6364
= 5776 5424
imp 6366 89
all 6367
imp 6368 89
= 6324 873
imp 6370 89
all 6371
imp 6372 89
= 6335 5424
imp 6374 89
all 6375
imp 6376 89
imp 6278 6347
imp 6377 6378
spec 6362 396 6363
spec 6379 873 6380
= 5385 396
= 6323 1
imp 6383 6347
spec 125 5385 1793
spec 6384 396 6385
= 1 873
subst 6387 396 874 1793 2981
subst 5818 874 6093 6254 5941
s 1944
= 1 6206
+ 1946 0
s 6392
= 6393 208
add0 1944
law 6395
refl 5392
law 6397
subst 6394 5391 1944 6396 6398
addS 1944 0
law 6400
subst 6209 5392 6390 6399 6401
refl 2936
law 6403
subst 6391 2936 6390 6402 6404
= 6323 208
refl 5385
law 6407
subst 6406 873 1944 6252 6408
subst 6383 6390 2936 6405 6409
subst 6383 2936 6093 6217 6410
subst 6383 6093 874 6389 6411
subst 6383 874 396 6388 6412
mp 6382 6386 6413
mp 6373 6381 6414
spec 5455 1 5469
spec 5454 5 6416
mp 2873 6417 5472
mp 219 6418 1793
mp 6369 6415 6419
mp 6328 6365 6420
spec 107 873 1793
mp 6333 6421 6422
mp 6328 6329 6423
mp 89 1793 6424
intro 6425
mp 6013 6322 6426
intro 6427
dne 6428
intro 6429
gen 6430
gen 6431
mp 878 6012 6432
intro 6433
imp 5807 410
spec 412 5 1793
spec 6435 1 6436
mp 408 6437 1793
= 396 17
imp 6439 89
all 6440
imp 6441 89
imp 5964 6442
imp 6442 5964
imp 6444 89
imp 6443 6445
spec 427 5 1793
mp 6444 1793 1793
intro 6448
intro 6449
mp 6446 6447 6450
intro 6451
dne 6452
imp 206 6442
imp 6442 206
imp 6455 89
imp 6454 6456
= 396 127
imp 6458 89
all 6459
imp 6460 89
imp 206 6461
imp 6461 206
imp 6463 89
imp 6462 6464
imp 6465 89
imp 5807 6466
imp 206 3512
imp 3512 206
imp 6469 89
imp 6468 6470
imp 6471 89
imp 848 6472
all 6473
spec 826 5 1793
spec 6474 384 6475
spec 6467 1 6476
mp 408 6477 1793
mp 6454 1793 1793
intro 6479
intro 6480
mp 6457 6478 6481
intro 6482
dne 6483
mp 206 6484 1793
mp 6442 6453 6485
mp 5964 1793 6486
intro 6487
mp 207 6438 6488
intro 6489
gen 6490
intro 6491
mp 867 1793 6492
imp 408 89
all 6494
spec 378 384 4218
= 0 51
= 246 51
imp 6498 89
all 6499
imp 6500 89
imp 250 4285
spec 204 0 1793
spec 6502 51 6503
spec 256 0 1793
mp 6501 6504 6505
imp 5807 409
spec 6507 1 1793
mp 408 6508 1793
imp 5807 206
all 6510
imp 5964 6511
imp 6511 5964
imp 6513 89
imp 6512 6514
spec 862 5 1793
mp 6512 1793 1793
intro 6517
intro 6518
mp 6515 6516 6519
intro 6520
dne 6521
mp 5964 6522 1793
spec 6510 1 6523
mp 408 6524 1793
subst 386 1 0 6525 3156
subst 4284 1 51 6509 6526
mp 6497 6506 6527
mp 89 1793 6528
intro 6529
gen 6530
mp 6495 6496 6531
intro 6532
dne 6533
intro 6534
intro 6535
mp 868 6493 6536
intro 6537
gen 6538
mp 872 6434 6539
intro 6540
+ 17 873
+ 0 396
= 6542 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 375 206
all 6551
imp 250 6552
imp 4629 6553
spec 854 1 1793
spec 853 0 6555
spec 6554 384 6556
imp 422 6550
spec 624 384 1793
spec 6558 1 6559
mp 422 6560 2915
mp 6550 6557 6561
= 1964 384
spec 389 51 1793
mp 6563 6564 2890
intro 6565
mp 391 6562 6566
intro 6567
mp 858 1793 6568
mp 424 1793 1793
intro 6570
intro 6571
mp 426 2908 6572
intro 6573
dne 6574
imp 6550 422
spec 470 384 1793
spec 6576 1 6577
+ 127 873
= 6579 6543
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
+ 142 873
+ 17 396
= 6587 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
spec 6510 1 1793
mp 408 6596 1793
+ 127 396
= 6542 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
= 6579 6588
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 6605
all 6613
spec 494 384 1793
spec 6614 1 6615
spec 6613 5 6616
+ 142 396
= 6542 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 5807 6625
imp 848 4701
all 6627
spec 578 5 1793
spec 6628 384 6629
spec 6626 1 6630
mp 408 6631 1793
mp 6605 6617 6632
subst 6595 1 0 6597 6633
mp 6586 1793 6634
intro 6635
gen 6636
mp 6495 6496 6637
intro 6638
dne 6639
mp 6550 6578 6640
mp 422 6575 6641
intro 6642
mp 859 6569 6643
intro 6644
gen 6645
mp 863 6541 6646
intro 6647
imp 305 119
imp 1320 6649
imp 681 6650
all 6651
spec 671 5 1793
spec 6652 1 6653
spec 669 17 6654
= 4656 568
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
+ 758 474
= 473 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
+ 758 472
= 6671 475
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 482
imp 6670 6679
+ 127 759
= 6681 4710
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
= 4503 4710
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6688 6695
imp 4948 6696
all 6697
all 6698
spec 693 5 1793
spec 6699 1 6700
spec 691 127 6701
spec 6680 17 6702
imp 295 4583
= 341 501
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 280 6709
imp 6710 89
imp 301 6711
imp 6712 89
imp 6704 6713
imp 6714 89
= 483 6663
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6715 6722
imp 296 5897
= 364 758
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 363 6729
imp 6730 89
imp 328 6731
imp 6732 89
imp 6724 6733
imp 6734 89
+ 1062 340
= 456 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6735 6743
all 6744
spec 578 127 1793
spec 6745 5 6746
spec 6723 1 6747
mp 848 6748 1793
mp 4701 6703 6749
mp 6662 6750 1793
mp 575 6655 6751
mp 845 1793 1793
intro 6753
intro 6754
mp 847 1793 6755
intro 6756
dne 6757
= 246 258
imp 6759 89
all 6760
imp 6761 89
= 246 499
imp 6763 89
all 6764
imp 6765 89
imp 2599 250
imp 6766 6767
imp 123 250
imp 328 6769
all 6770
spec 140 51 1793
spec 6771 183 6772
spec 6768 5 6773
imp 112 256
spec 190 0 1793
spec 6775 17 6776
mp 4283 6777 4290
mp 6762 6774 6778
mp 4261 6779 1793
mp 328 6758 6780
mp 363 1793 1793
intro 6782
intro 6783
mp 843 6781 6784
intro 6785
dne 6786
mp 363 6752 6787
mp 4261 6788 1793
intro 6789
gen 6790
intro 6791
intro 6792
gen 6793
gen 6794
gen 6795
mp 855 6648 6796
intro 6797
= 4647 457
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
+ 0 474
= 483 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 445
spec 470 5 1793
spec 6814 17 6815
= 1918 605
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 681 6823
all 6824
spec 494 5 1793
spec 6825 1 6826
spec 492 17 6827
+ 501 474
= 483 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 352 6836
spec 4605 5 4606
spec 6837 1 6838
mp 375 6839 1793
mp 575 6828 6840
subst 4687 1 0 1793 6841
mp 6805 6816 6842
intro 6843
mp 819 1793 6844
imp 295 206
= 341 0
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 280 6851
imp 6852 89
imp 301 6853
imp 6854 89
imp 6846 6855
imp 6856 89
imp 6857 89
all 6858
imp 811 89
all 6860
imp 6861 89
spec 379 0 1793
spec 6862 5 6863
imp 1310 206
+ 474 5
= 6866 0
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 305 6871
imp 6872 89
imp 1316 6873
imp 6874 89
imp 6865 6875
imp 6876 89
imp 6877 206
spec 813 17 1793
spec 6878 1 6879
mp 6857 6880 1793
= 4673 6806
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 119
imp 119 6888
imp 6890 89
imp 6889 6891
= 17 142
imp 1310 6893
= 522 142
imp 6895 89
all 6896
imp 6897 89
+ 474 127
= 6899 501
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 1316 6906
imp 6907 89
imp 6894 6908
imp 6909 89
+ 758 592
+ 0 595
= 6911 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 543
imp 543 6919
imp 6921 89
imp 6920 6922
imp 6923 89
imp 6877 6924
imp 6910 6925
= 5 501
imp 722 6927
= 733 758
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 732 6933
imp 6934 89
imp 728 6935
imp 6936 89
imp 6928 6937
imp 6938 89
imp 722 206
= 746 0
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 536 6945
imp 6946 89
imp 728 6947
imp 6948 89
imp 6940 6949
imp 6950 89
+ 1062 759
+ 0 761
= 6952 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 119
imp 119 6960
imp 6962 89
imp 6961 6963
imp 6964 89
imp 6951 6965
imp 6939 6966
all 6967
= 5 758
imp 3818 6969
= 4352 1062
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 995 6975
imp 6976 89
imp 4351 6977
imp 6978 89
imp 6970 6979
imp 6980 89
imp 3818 358
= 7 758
imp 6983 89
all 6984
imp 6985 89
+ 761 5
= 6987 127
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
imp 4351 6994
imp 6995 89
imp 6982 6996
imp 6997 89
+ 1061 4514
= 6999 4949
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 119
imp 119 7006
imp 7008 89
imp 7007 7009
imp 7010 89
imp 6998 7011
imp 6981 7012
all 7013
all 7014
imp 4384 723
= 4395 142
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 4393 7021
imp 7022 89
imp 4389 7023
imp 7024 89
imp 7016 7025
imp 7026 89
imp 4384 358
= 7 1062
imp 7029 89
all 7030
imp 7031 89
+ 4394 5
= 7033 127
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7032 7038
imp 7039 89
imp 4389 7040
imp 7041 89
imp 7028 7042
imp 7043 89
+ 501 4535
+ 142 4537
= 7045 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 119
imp 119 7053
imp 7055 89
imp 7054 7056
imp 7057 89
imp 7044 7058
imp 7027 7059
all 7060
all 7061
all 7062
spec 780 17 1793
spec 7063 127 7064
spec 7015 0 7065
spec 6968 5 7066
spec 6926 1 7067
mp 794 7068 1793
mp 6857 7069 1793
mp 6889 1793 1793
intro 7071
intro 7072
mp 6892 7070 7073
intro 7074
dne 7075
= 1918 6912
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 3699 7083
spec 624 17 1793
spec 7084 127 7085
mp 1382 7086 1793
mp 6888 7076 7087
subst 543 1 0 6881 7088
mp 296 1793 7089
intro 7090
gen 7091
mp 6859 6864 7092
intro 7093
dne 7094
intro 7095
mp 820 6845 7096
intro 7097
intro 7098
gen 7099
gen 7100
gen 7101
mp 827 6798 7102
intro 7103
= 0 0
imp 296 7105
+ 70 0
= 7107 0
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 328 7112
imp 7113 89
imp 328 7114
imp 7115 89
imp 7106 7116
imp 7117 89
= 783 0
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 666 7123
imp 7124 89
imp 301 7125
imp 7126 89
imp 297 7127
imp 7128 89
imp 6857 119
imp 7129 7130
imp 1310 296
= 1321 0
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 1320 7137
imp 7138 89
imp 1316 7139
imp 7140 89
imp 7132 7141
imp 7142 89
imp 6877 119
imp 7143 7144
all 7145
all 7131
all 7147
spec 799 0 1793
spec 7148 5 7149
spec 7146 1 7150
spec 7131 0 7151
mp 811 7152 1793
intro 4293
mp 7106 1793 7154
mp 328 1793 1793
* 5 0
+ 7157 0
= 7158 0
spec 7109 0 1793
* 17 0
+ 7161 0
= 7162 1
= 7162 2891
mul0 5
law 7165
refl 7158
law 7167
subst 7164 7157 0 7166 7168
subst 7163 2629 0 2631 7169
mp 7159 7160 7170
intro 7171
mp 7111 7156 7172
intro 7173
intro 7174
mp 7115 7155 7175
intro 7176
mp 7118 7153 7177
intro 7178
gen 7179
gen 7180
mp 814 7104 7181
intro 7182
imp 6898 785
imp 7184 89
= 1321 501
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 1320 7190
imp 7191 89
= 127 17
imp 526 7187
imp 7194 89
imp 7193 89
imp 119 7196
= 500 501
imp 7198 89
all 7199
imp 7200 89
+ 472 127
= 7202 501
imp 7203 89
imp 7201 7204
imp 7205 89
= 2516 758
imp 7207 89
all 7208
imp 7209 89
+ 3762 142
= 7211 758
imp 7212 89
imp 7210 7213
imp 7214 89
+ 592 1
= 7216 758
imp 7217 89
imp 6986 7218
imp 7219 89
imp 2625 89
imp 37 7221
imp 7222 89
imp 7220 7223
imp 7215 7224
+ 2557 1
= 7226 1062
imp 7227 89
all 7228
imp 7229 89
* 758 127
+ 7231 501
= 7232 1062
imp 7233 89
imp 7230 7234
imp 7235 89
+ 759 1
= 7237 1062
imp 7238 89
imp 7032 7239
imp 7240 89
= 501 1
imp 7242 89
imp 542 7243
imp 7244 89
imp 7241 7245
imp 7236 7246
all 7247
= 522 1061
imp 7249 89
all 7250
imp 7251 89
* 1062 142
+ 7253 17
= 7254 1061
imp 7255 89
imp 7252 7256
imp 7257 89
= 7 1061
imp 7259 89
all 7260
imp 7261 89
+ 4514 1
= 7263 1061
imp 7264 89
imp 7262 7265
imp 7266 89
= 142 5
imp 7268 544
imp 7269 89
imp 7267 7270
imp 7258 7271
all 7272
all 7273
= 522 1011
imp 7275 89
all 7276
imp 7277 89
* 1061 127
+ 7279 17
= 7280 1011
imp 7281 89
imp 7278 7282
imp 7283 89
= 7 1011
imp 7285 89
all 7286
imp 7287 89
+ 4535 1
= 7289 1011
imp 7290 89
imp 7288 7291
imp 7292 89
imp 7293 546
imp 7284 7294
all 7295
all 7296
all 7297
= 528 1659
imp 7299 89
imp 526 7300
imp 7301 89
= 537 1659
imp 7303 89
imp 536 7304
imp 7305 89
imp 7306 546
imp 7302 7307
all 7308
all 7309
all 7310
all 7311
spec 553 501 1793
spec 7312 142 7313
spec 7298 5 7314
spec 7274 127 7315
spec 7248 1 7316
spec 7225 17 7317
mp 7206 7318 1793
mp 7195 7319 1793
mp 7193 1793 1793
intro 7321
intro 7322
mp 7197 7320 7323
intro 7324
dne 7325
intro 7326
mp 526 1793 1793
mp 7186 7328 1793
intro 7329
mp 7195 7327 7330
mp 7193 1793 7331
intro 7332
gen 7333
mp 7188 1793 7334
intro 7335
dne 7336
intro 7337
mp 7189 1793 1793
intro 7339
intro 7340
mp 7191 1793 7341
intro 7342
dne 7343
mp 7189 7338 7344
intro 7345
mp 1320 1793 1793
intro 7347
intro 7348
mp 7191 1793 7349
intro 7350
dne 7351
mp 1320 7346 7352
intro 7353
imp 1310 4346
imp 1316 7192
imp 7356 89
imp 7355 7357
mp 7356 1793 1793
intro 7359
intro 7360
mp 7358 1793 7361
intro 7362
dne 7363
= 0 127
imp 7365 89
= 2 142
imp 7367 89
all 7368
imp 7369 89
spec 4287 127 4288
spec 112 127 1793
mp 7370 7371 7372
subst 206 0 127 1793 4293
mp 1310 1793 7374
intro 7375
mp 7366 7373 7376
mp 1316 7364 7377
mp 7192 7354 7378
intro 7379
mp 6898 1793 1793
mp 784 7381 1793
intro 7382
mp 7185 7380 7383
mp 37 1793 7384
intro 7385
gen 7386
mp 786 1793 7387
intro 7388
dne 7389
intro 7390
mp 787 1793 1793
intro 7392
intro 7393
mp 789 1793 7394
intro 7395
dne 7396
mp 787 7391 7397
intro 7398
mp 666 1793 1793
intro 7400
intro 7401
mp 789 1793 7402
intro 7403
dne 7404
mp 666 7399 7405
intro 7406
mp 791 1793 1793
intro 7408
intro 7409
mp 793 1793 7410
intro 7411
dne 7412
mp 301 7413 4297
mp 790 7407 7414
mp 119 1793 7415
intro 7416
mp 339 1793 1793
intro 7418
intro 7419
mp 351 1793 7420
intro 7421
dne 7422
mp 295 7423 1793
subst 386 1 127 7424 3156
mp 782 1793 1793
intro 7426
intro 7427
mp 793 1793 7428
intro 7429
dne 7430
mp 295 7431 1793
subst 543 127 1 7425 7432
mp 119 1793 7433
intro 7434
mp 1369 7417 7435
intro 7436
dne 7437
intro 7438
intro 7439
gen 7440
gen 7441
gen 7442
gen 7443
mp 800 7183 7444
intro 7445
+ 142 4514
= 7447 4725
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
= 522 758
imp 7455 89
all 7456
imp 7457 89
imp 6986 543
imp 7458 7459
imp 7454 7460
imp 7032 119
imp 4393 7462
imp 4878 7463
all 7464
spec 671 142 1793
spec 7465 5 7466
spec 7461 1 7467
= 6681 4504
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
= 7447 4895
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 4893 7454
imp 7482 7483
= 7045 4538
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
= 7045 4871
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 4878 7498
imp 7491 7499
all 7500
* 1011 5
+ 142 7502
* 1011 1
+ 127 7504
= 7503 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
+ 127 7502
+ 17 7504
= 7513 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
= 7503 7514
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7521 7528
imp 7512 7529
all 7530
all 7531
spec 693 142 1793
spec 7532 5 7533
spec 7501 127 7534
spec 7484 1 7535
imp 3818 4583
= 6987 501
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 6986 7542
imp 7543 89
imp 4351 7544
imp 7545 89
imp 7537 7546
imp 7547 89
imp 7548 4902
spec 6745 142 6746
spec 7549 5 7550
mp 744 7551 1793
mp 7475 7536 7552
+ 501 4394
= 4886 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 4863 4893
imp 7561 7562
+ 1062 4535
= 7564 4538
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
= 7564 4871
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 4878 7578
imp 7571 7579
all 7580
spec 7532 127 7533
spec 7581 17 7582
spec 7563 1 7583
mp 769 7584 1793
= 4574 762
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
= 4894 4516
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 4732 7599
spec 4913 1 4914
spec 7600 17 7601
imp 3818 338
= 6987 142
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 6986 7608
imp 7609 89
imp 4351 7610
imp 7611 89
imp 7603 7612
imp 7613 89
= 4894 7554
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7614 7621
spec 4605 142 4606
spec 7622 1 7623
mp 757 7624 1793
mp 7592 7602 7625
mp 6695 7585 7626
mp 4717 7553 7627
mp 6688 7468 7628
mp 741 1793 1793
intro 7630
intro 7631
mp 743 1793 7632
intro 7633
dne 7634
= 0 142
imp 7636 89
= 2 501
imp 7638 89
all 7639
imp 7640 89
spec 4287 142 4288
spec 112 142 1793
mp 7641 7642 7643
subst 206 0 142 1793 4293
mp 722 1793 7645
intro 7646
mp 7637 7644 7647
mp 728 7635 7648
mp 732 1793 1793
intro 7650
intro 7651
mp 739 7649 7652
intro 7653
dne 7654
mp 732 7629 7655
mp 754 1793 1793
intro 7657
intro 7658
mp 756 1793 7659
intro 7660
dne 7661
mp 728 7662 7648
mp 536 1793 1793
intro 7664
intro 7665
mp 752 7663 7666
intro 7667
dne 7668
mp 536 7656 7669
mp 119 1793 7670
intro 7671
mp 745 1793 1793
intro 7673
intro 7674
mp 756 1793 7675
intro 7676
dne 7677
mp 722 7678 1793
subst 386 1 17 7679 3156
+ 501 705
+ 142 48
= 7681 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 7193
imp 7193 7689
imp 7691 89
imp 7690 7692
+ 758 705
= 7694 707
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 2625
imp 2625 7701
imp 7703 89
imp 7702 7704
imp 7705 89
spec 720 127 1793
spec 7706 17 7707
mp 7690 1793 1793
intro 7709
intro 7710
mp 7693 7708 7711
intro 7712
dne 7713
+ 758 69
= 7715 4844
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
subst 7722 142 0 1793 1793
mp 7689 7714 7723
subst 2625 17 1 7680 7724
mp 724 1793 1793
intro 7726
intro 7727
mp 743 1793 7728
intro 7729
dne 7730
mp 722 7731 1793
subst 543 127 1 7725 7732
mp 119 1793 7733
intro 7734
mp 1721 7672 7735
intro 7736
dne 7737
intro 7738
mp 770 1793 7739
= 6681 762
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
= 760 4941
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
= 4886 4949
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7454 4893
imp 7761 7762
spec 7581 5 7582
spec 7763 17 7764
= 4894 4949
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7454 7772
spec 4913 5 4914
spec 7773 127 7774
mp 7475 7775 7552
mp 7754 7765 7776
subst 358 5 1 1793 2930
subst 7621 1 5 7778 7625
mp 7747 7777 7779
intro 7780
mp 771 7740 7781
intro 7782
intro 7783
intro 7784
gen 7785
gen 7786
gen 7787
gen 7788
gen 7789
mp 781 7446 7790
intro 7791
* 0 17
+ 142 7793
= 7794 1
= 706 1
add0 17
law 7797
= 706 128
refl 707
law 7800
subst 7799 48 0 3183 7801
subst 7796 6175 17 7798 7802
subst 7795 707 17 7803 1793
= 1 7794
+ 127 0
add0 127
law 7807
= 7794 143
spec 49 5 1793
refl 706
law 7811
subst 7809 705 0 7810 7812
subst 7795 7806 127 7808 7813
subst 7805 706 127 7814 7812
subst 2625 706 17 7804 7815
mp 7193 1793 7816
intro 7817
gen 7818
mp 710 1793 7819
intro 7820
dne 7821
mp 37 1793 7822
intro 7823
gen 7824
mp 713 1793 7825
intro 7826
dne 7827
intro 7828
mp 715 1793 7829
+ 142 705
= 7831 707
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
+ 17 705
= 7839 707
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
spec 703 0 1793
spec 7846 5 7847
subst 7838 5 1 1793 7848
intro 7849
mp 716 7830 7850
intro 7851
gen 7852
gen 7853
mp 721 7792 7854
intro 7855
+ 5 7161
+ 5 70
= 7857 7858
imp 7859 89
all 7860
imp 7861 89
spec 700 0 1793
+ 1 7157
= 7864 7864
spec 7860 0 1793
refl 7864
law 7867
mp 7865 7866 7868
intro 7869
mp 7862 7863 7870
intro 7871
gen 7872
gen 7873
mp 704 7856 7874
intro 7875
= 7564 4958
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
+ 1061 7502
+ 758 7504
= 7884 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
* 1061 148
+ 1062 7893
= 7894 4958
imp 7895 89
all 7896
imp 7897 89
spec 7890 150 1793
* 1062 150
+ 758 7900
* 1062 25
+ 142 7902
= 7901 7903
spec 7896 25 1793
= 7894 1
+ 758 4982
+ 7907 4514
* 1061 142
+ 1062 7909
* 1061 17
+ 7910 7911
= 7912 1
+ 501 5159
+ 7914 4514
+ 758 7279
+ 7916 7911
= 7917 1
+ 4515 5159
+ 758 7911
+ 7920 7279
= 7921 1
+ 4949 5159
+ 7045 7279
= 7924 1
+ 5138 142
+ 5013 7926
* 1061 150
+ 501 7928
= 1 7929
= 7929 1
+ 5013 5138
+ 142 7932
* 127 1061
+ 1077 7934
+ 501 7935
= 7936 1
+ 142 5138
+ 5013 7938
+ 501 7934
+ 1077 7940
+ 1077 1
= 7941 7942
spec 5128 5138 5129
refl 7939
law 7945
subst 7943 7938 7926 7944 7946
+ 501 7942
+ 1077 5126
= 7948 7949
+ 758 8
+ 758 1
+ 5 7952
= 7951 7953
all 7954
spec 34 142 1793
spec 7955 5013 7956
spec 7950 5138 7957
subst 7937 7939 7927 7947 7958
= 7929 5126
= 7928 1
* 1062 42
* 1061 653
= 7963 1
+ 4394 5159
+ 4535 7279
= 7966 1
+ 5013 5159
+ 1077 7279
= 7969 7942
* 1 1061
= 4537 7971
spec 66 1062 1793
spec 7972 17 7973
refl 7968
law 7975
subst 7970 5159 5138 7974 7976
+ 1 7279
= 7966 7978
spec 7972 1 7973
refl 7965
law 7981
subst 7979 4394 5013 7980 7982
subst 7967 7968 7932 7977 7983
* 1061 8
+ 4535 4537
= 7985 7986
* 1011 8
+ 7502 7504
= 7988 7989
all 7990
spec 74 1062 1793
spec 7991 1 7992
spec 7987 17 7993
subst 7964 7965 7932 7984 7994
= 7928 4537
+ 1 127
= 128 7997
spec 15 17 1793
spec 7998 1 7999
refl 7902
law 8001
subst 7996 25 42 8000 8002
subst 7961 7962 7932 7995 8003
refl 7903
law 8005
subst 7960 7902 7932 8004 8006
subst 7931 7933 7927 7959 8007
subst 7930 7903 7927 8008 8006
+ 5013 142
+ 8010 5138
+ 1077 501
+ 8012 7934
= 8013 1
+ 8012 1
= 8015 7949
* 17 1011
+ 8017 5
+ 8018 1
+ 8017 8
= 8019 8020
all 8021
spec 23 5013 1793
spec 8022 142 8023
spec 8016 5138 8024
subst 8014 7939 7927 7947 8025
+ 8010 5159
+ 8012 7279
= 8028 8015
refl 8027
law 8030
subst 8029 5159 5138 7974 8031
= 7924 7978
= 7045 1
+ 142 5013
spec 5128 5013 5129
= 7045 5126
refl 4949
law 8038
subst 8037 4394 5013 7980 8039
subst 8034 8035 8010 8036 8040
refl 7923
law 8042
subst 8033 4949 8010 8041 8043
subst 7925 8027 8011 8032 8044
subst 7925 8011 7927 8026 8045
subst 7925 7927 7903 8009 8046
= 7921 7978
refl 7919
law 8049
subst 8048 4515 4949 1793 8050
subst 7922 7923 7903 8047 8051
+ 5138 501
+ 5022 8053
= 1 7921
+ 5022 501
+ 8056 5138
* 17 1061
+ 8058 758
+ 8059 7934
= 8060 1
+ 501 5138
+ 5022 8062
+ 758 7934
+ 8058 8064
+ 8058 1
= 8065 8066
+ 1 758
= 7952 8068
spec 15 501 1793
spec 8069 5138 8070
refl 8063
law 8072
subst 8067 8062 8053 8071 8073
+ 8059 1
+ 8058 7952
= 8075 8076
* 127 1011
+ 8078 5
+ 8079 1
+ 8078 8
= 8080 8081
all 8082
spec 23 5022 1793
spec 8083 501 8084
spec 8077 5138 8085
subst 8061 8063 8054 8074 8086
+ 8056 5159
+ 8059 7279
= 8089 8075
refl 8088
law 8091
subst 8090 5159 5138 7974 8092
= 7920 1
+ 501 5022
spec 8069 5022 8070
= 7920 7952
spec 7972 5 7973
refl 4515
law 8099
subst 8097 4514 5022 8098 8100
subst 8094 8095 8056 8096 8101
subst 8048 4515 8056 8102 8050
subst 7922 8088 8057 8093 8103
subst 7922 8057 8054 8087 8104
subst 8055 7919 8054 8105 8050
+ 8053 5022
+ 7934 758
+ 8108 8058
= 8109 1
+ 5138 8056
+ 7934 8066
+ 7934 1
+ 8058 8113
= 8112 8114
* 142 1011
+ 8116 8
+ 8116 1
+ 5 8118
= 8117 8119
all 8120
spec 34 5138 1793
spec 8121 5022 8122
spec 8115 501 8123
+ 5138 8095
+ 758 8058
+ 7934 8126
= 8127 8113
refl 8125
law 8129
subst 8128 8095 8056 8096 8130
+ 8108 1
+ 7934 7952
= 8132 8133
+ 8116 5
+ 8135 1
= 8136 8117
all 8137
spec 23 5138 1793
spec 8138 501 8139
spec 8134 5022 8140
subst 8110 8125 8111 8131 8141
subst 8110 8111 8054 8124 8142
+ 8053 4514
+ 8108 7911
= 8145 8132
refl 8144
law 8147
subst 8146 4514 5022 8098 8148
+ 1 7911
= 7917 8150
= 7916 1
= 7916 7952
refl 7914
law 8154
subst 8153 5159 5138 7974 8155
subst 8152 8062 8053 8071 8156
refl 7915
law 8158
subst 8151 7914 8053 8157 8159
subst 7918 8144 8107 8149 8160
subst 7918 8107 8054 8143 8161
subst 7918 8054 7919 8106 8162
subst 7918 7919 7903 8052 8163
= 7912 8150
refl 7908
law 8166
subst 8165 7907 7914 1793 8167
subst 7913 7915 7903 8164 8168
+ 5063 758
+ 5022 8170
= 1 7912
+ 8170 5022
* 142 1061
+ 8174 1062
+ 8175 8058
= 8176 1
+ 5022 758
+ 5063 8178
+ 8174 8066
+ 8174 1
+ 8058 8181
= 8180 8182
* 501 1011
+ 8184 8
+ 8184 1
+ 5 8186
= 8185 8187
all 8188
spec 34 5063 1793
spec 8189 5022 8190
spec 8183 758 8191
+ 758 5022
+ 5063 8193
+ 1062 8058
+ 8174 8195
= 8196 8181
+ 1062 1
+ 1 1062
= 8198 8199
spec 15 758 1793
spec 8200 5022 8201
refl 8194
law 8203
subst 8197 8193 8178 8202 8204
+ 8175 1
+ 8174 8198
= 8206 8207
+ 8184 5
+ 8209 1
= 8210 8185
all 8211
spec 23 5063 1793
spec 8212 758 8213
spec 8208 5022 8214
subst 8177 8194 8179 8205 8215
subst 8177 8179 8171 8192 8216
+ 8170 4514
+ 8175 7911
= 8219 8206
refl 8218
law 8221
subst 8220 4514 5022 8098 8222
= 7910 1
+ 758 5063
spec 8200 5063 8201
= 7910 8198
spec 7972 127 7973
refl 7907
law 8229
subst 8227 4982 5063 8228 8230
subst 8224 8225 8170 8226 8231
subst 8165 7907 8170 8232 8167
subst 7913 8218 8173 8223 8233
subst 7913 8173 8171 8217 8234
subst 8172 7908 8171 8235 8167
+ 5022 5063
+ 758 8237
+ 8058 8174
+ 1062 8239
= 8240 1
+ 5022 8225
+ 1062 8174
+ 8058 8243
= 8244 8066
refl 8242
law 8246
subst 8245 8225 8170 8226 8247
+ 1062 8066
+ 8058 8198
= 8249 8250
+ 1061 8
+ 1061 1
+ 5 8253
= 8252 8254
all 8255
spec 34 758 1793
spec 8256 5022 8257
spec 8251 5063 8258
subst 8241 8242 8171 8248 8259
= 7894 8198
= 7893 1
* 1062 653
* 1061 591
= 8264 1
+ 4514 4982
+ 7911 7909
= 8267 1
+ 5022 4982
+ 8058 7909
= 8270 8066
refl 8269
law 8272
subst 8271 4982 5063 8228 8273
+ 1 7909
= 8267 8275
refl 8266
law 8277
subst 8276 4514 5022 8098 8278
subst 8268 8269 8237 8274 8279
* 1061 25
+ 7911 4537
= 8281 8282
spec 7991 5 7992
spec 8283 127 8284
subst 8265 8266 8237 8280 8285
= 7893 4537
spec 5002 5 5003
refl 7900
law 8289
subst 8287 150 653 8288 8290
subst 8262 8263 8237 8286 8291
refl 7901
law 8293
subst 8261 7900 8237 8292 8294
subst 7906 8238 8171 8260 8295
subst 7906 8171 7908 8236 8296
subst 7906 7908 7903 8169 8297
mp 7904 7905 8298
intro 8299
mp 7898 7899 8300
intro 8301
mp 7892 1793 8302
intro 8303
gen 8304
mp 4952 1793 8305
intro 8306
dne 8307
mp 7883 1793 8308
intro 8309
gen 8310
mp 4955 1793 8311
intro 8312
dne 8313
mp 7761 1793 8314
intro 8315
gen 8316
mp 608 1793 8317
intro 8318
dne 8319
mp 7754 1793 8320
intro 8321
gen 8322
mp 611 1793 8323
intro 8324
dne 8325
intro 8326
intro 8327
gen 8328
gen 8329
gen 8330
gen 8331
mp 694 7876 8332
intro 8333
+ 5 142
= 522 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 136
imp 688 8340
+ 5 501
= 184 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 123
imp 6688 8347
all 8348
spec 661 17 1793
spec 8349 5 8350
spec 8341 1 8351
mp 482 8352 1793
= 128 653
imp 8354 89
all 8355
imp 8356 89
imp 4255 4265
imp 6898 8358
= 500 17
imp 8360 89
all 8361
imp 8362 89
imp 123 2599
imp 8363 8364
all 8365
spec 140 6 1793
spec 8366 17 8367
spec 8359 42 8368
mp 666 8369 1793
spec 8355 1 1793
mp 6167 8371 8000
intro 8372
mp 8357 8370 8373
mp 657 8353 8374
mp 123 3129 8375
= 7 594
imp 8377 89
all 8378
imp 8379 89
= 184 8335
imp 8381 89
all 8382
imp 8383 89
imp 8384 123
imp 681 8385
spec 8349 1 8350
spec 8386 5 8387
imp 688 1926
= 4574 4941
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 6688 8396
all 8397
spec 494 17 1793
spec 8398 5 8399
spec 8389 1 8400
mp 482 8401 1793
mp 491 8388 8402
= 128 594
imp 8404 89
all 8405
imp 8406 89
+ 5 17
spec 4257 8408 4270
mp 280 8409 1793
= 18 8408
spec 8405 5 1793
spec 7998 5 7999
mp 8411 8412 8413
intro 8414
mp 8407 8410 8415
mp 8380 8403 8416
mp 219 8376 8417
intro 8418
intro 8419
intro 8420
gen 8421
gen 8422
gen 8423
mp 672 8334 8424
intro 8425
= 184 17
imp 8427 89
all 8428
imp 8429 89
spec 196 5 1793
+ 653 1
= 8432 17
imp 8433 89
all 8434
imp 8435 89
= 522 591
imp 8437 89
all 8438
imp 8439 89
+ 591 1
= 8441 5
imp 8442 89
all 8443
imp 8444 89
imp 8445 4265
imp 8440 8446
spec 8366 42 8367
spec 8447 5 8448
mp 657 8449 1793
imp 201 8445
imp 681 8451
+ 17 501
+ 8453 1
= 8454 5
imp 8455 89
all 8456
imp 8457 89
imp 201 8458
imp 6688 8459
all 8460
spec 651 17 1793
spec 8461 1 8462
spec 8452 5 8463
mp 491 8464 8402
imp 136 89
imp 8466 280
spec 497 5 1793
spec 8467 1 8468
mp 215 8469 1793
mp 363 8465 8470
mp 8436 8450 8471
mp 8430 8431 8472
intro 8473
dne 8474
intro 8475
intro 8476
gen 8477
gen 8478
gen 8479
mp 662 8426 8480
intro 8481
= 25 183
imp 8483 89
all 8484
imp 8485 89
= 128 258
imp 8487 89
all 8488
imp 8489 89
imp 4265 136
imp 8490 8491
= 143 17
imp 8493 89
all 8494
imp 8495 89
imp 123 4255
imp 8496 8497
all 8498
spec 140 5 1793
spec 8499 6 8500
spec 8492 1 8501
spec 117 5 1793
mp 8486 8502 8503
mp 201 8504 1793
+ 127 142
+ 8506 1
= 8507 17
imp 8508 89
all 8509
imp 8510 89
= 174 17
imp 8512 89
all 8513
imp 8514 89
= 8507 150
imp 8516 89
all 8517
imp 8518 89
+ 142 501
+ 8520 1
= 8521 148
imp 8522 89
all 8523
imp 8524 89
= 149 5
imp 8526 89
all 8527
imp 8528 89
= 8521 5
imp 8530 89
all 8531
imp 8532 89
imp 8529 8533
imp 8525 8534
+ 501 758
+ 8536 1
= 8537 17
imp 8538 89
all 8539
imp 8540 89
= 8537 5
imp 8542 89
all 8543
imp 8544 89
imp 123 8545
imp 8541 8546
all 8547
spec 140 594 1793
spec 8548 25 8549
spec 8535 5 8550
= 143 142
imp 8552 89
all 8553
imp 8554 89
= 5126 5
imp 8556 89
all 8557
imp 8558 89
+ 142 5
= 8521 8560
imp 8561 89
all 8562
imp 8563 89
imp 8559 8564
imp 8555 8565
= 5126 501
imp 8567 89
all 8568
imp 8569 89
+ 501 17
+ 8571 1
+ 501 5
= 8572 8573
imp 8574 89
all 8575
imp 8576 89
imp 123 8577
imp 8570 8578
all 8579
= 7952 127
imp 8581 89
all 8582
imp 8583 89
+ 758 17
+ 8585 1
= 8586 150
imp 8587 89
all 8588
imp 8589 89
imp 123 8590
imp 8584 8591
all 8592
all 8593
spec 159 17 1793
spec 8594 17 8595
spec 8580 127 8596
spec 8566 1 8597
spec 107 17 1793
mp 4126 8598 8599
imp 207 8559
imp 3705 8601
spec 589 127 1793
spec 8602 1 8603
+ 148 595
= 604 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 3699
imp 3699 8612
imp 8614 89
imp 8613 8615
+ 8571 761
= 760 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 3705
imp 3705 8624
imp 8626 89
imp 8625 8627
imp 8628 89
+ 626 4394
= 4724 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
= 761 5
imp 8638 89
all 8639
imp 8640 89
imp 8637 8641
imp 8641 8637
imp 8643 89
imp 8642 8644
imp 8645 89
all 8646
spec 641 127 1793
spec 8647 17 8648
spec 8629 1 8649
mp 8613 1793 1793
intro 8651
intro 8652
mp 8616 8650 8653
intro 8654
dne 8655
= 1 150
refl 25
law 8658
subst 8657 25 5 1793 8659
subst 4717 5 25 8660 1793
mp 8612 8656 8661
mp 3699 8604 8662
mp 207 8663 1793
mp 4255 8600 8664
mp 8519 8551 8665
= 150 1
imp 8667 8529
spec 125 25 1793
spec 8668 5 8669
mp 120 8670 1793
mp 8515 8666 8671
intro 8672
= 127 1
imp 8674 89
imp 2599 8675
spec 204 17 1793
spec 8676 5 8677
mp 4261 8678 1793
= 7806 1
= 7806 128
refl 6175
law 8682
subst 8681 0 1 3165 8683
subst 8680 25 5 1793 8684
= 1 7806
subst 8686 6175 17 7798 8683
subst 8674 6175 5 8685 8687
mp 37 8679 8688
intro 8689
mp 207 8673 8690
mp 8511 1793 8691
intro 8692
gen 8693
mp 122 8505 8694
intro 8695
dne 8696
intro 8697
intro 8698
gen 8699
gen 8700
gen 8701
mp 652 8482 8702
intro 8703
imp 7083 3699
spec 470 17 1793
spec 8705 1 8706
+ 626 472
+ 7806 474
= 8708 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
+ 594 592
+ 6175 595
= 8717 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
= 673 6912
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8725 8732
+ 591 759
+ 594 761
= 8734 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 4948
all 8743
+ 591 4514
+ 594 4394
= 8745 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
= 7447 4516
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8753 8760
all 8761
all 8762
spec 616 17 1793
spec 8763 1 8764
spec 8744 0 8765
spec 8733 5 8766
+ 142 127
+ 8768 592
= 8769 674
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
= 1 6175
refl 6173
law 8778
subst 8777 6173 5 6179 8779
refl 8
law 8781
spec 8389 8 8400
mp 634 8783 1793
subst 1926 8 8 8782 8784
subst 8776 5 6173 8780 8785
mp 8716 8767 8786
mp 6813 8707 8787
intro 8788
mp 635 1793 8789
= 8708 484
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
+ 8768 595
= 1918 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8776 8805
spec 8398 8 8399
spec 8806 5 8807
+ 142 0
+ 8809 595
= 1918 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8732 8725
imp 4948 8742
all 8819
imp 8760 8753
all 8821
all 8822
spec 621 17 1793
spec 8823 1 8824
spec 8820 0 8825
spec 8818 5 8826
spec 7084 1 7085
mp 445 8828 1793
mp 6813 8827 8829
subst 8817 8 8 8782 8830
subst 8776 6173 5 6179 8831
mp 8797 8808 8832
intro 8833
mp 636 8790 8834
intro 8835
gen 8836
gen 8837
gen 8838
mp 642 8704 8839
intro 8840
= 473 6806
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
* 127 0
+ 17 8849
= 8850 457
imp 8851 89
all 8852
imp 8853 89
spec 8846 0 1793
= 7857 4622
spec 8852 1 1793
= 8850 1
= 163 1
+ 0 163
= 1 8860
= 8860 1
+ 0 2147
spec 3 2147 1793
= 8860 2
refl 4622
law 8866
subst 8865 70 2147 3498 8867
subst 8862 8863 2147 8864 8868
subst 8861 4622 2147 8869 8867
subst 8859 2147 4622 8870 3498
subst 3497 70 5 1793 3500
subst 543 70 4622 8871 8872
= 8850 25
mul0 17
law 8875
refl 7857
law 8877
subst 8874 7161 0 8876 8878
subst 8858 6173 5 6179 8879
subst 8858 5 4622 8873 8880
mp 8856 8857 8881
intro 8882
mp 8854 8855 8883
intro 8884
mp 8848 1793 8885
intro 8886
gen 8887
mp 467 1793 8888
intro 8889
dne 8890
intro 8891
gen 8892
gen 8893
mp 625 8841 8894
intro 8895
+ 127 501
+ 8897 759
+ 8506 761
= 8898 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
+ 142 758
+ 8907 4514
+ 8520 4394
= 8908 8909
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
+ 8897 2525
= 8917 8899
imp 8918 89
all 8919
imp 8920 89
spec 8914 5 1793
spec 8919 1 1793
= 8917 1
+ 17 604
+ 127 4986
= 8926 1
+ 17 605
+ 127 4503
= 8929 1
+ 3926 594
+ 8506 759
= 1 8932
= 8932 1
+ 594 3926
+ 8506 5136
= 8936 1
+ 3926 127
+ 17 8938
+ 5136 1
+ 127 8940
+ 5136 128
= 8941 8942
+ 142 8
+ 5 143
= 8944 8945
all 8946
spec 34 17 1793
spec 8947 3926 8948
spec 8943 127 8949
+ 127 3926
+ 17 8951
+ 142 5136
+ 127 8953
= 8954 128
spec 5002 3926 5003
refl 8952
law 8957
subst 8955 8951 8938 8956 8958
+ 127 143
= 8507 8960
+ 8560 1
= 8962 8944
all 8963
spec 23 17 1793
spec 8964 127 8965
spec 8961 3926 8966
subst 8937 8952 8939 8959 8967
subst 8937 8939 8931 8950 8968
= 8932 8507
= 761 5020
spec 66 501 1793
spec 8971 1 8972
refl 596
law 8974
subst 8970 595 3926 8973 8975
subst 8934 8935 8931 8969 8976
subst 8933 596 8931 8977 8975
= 8929 128
= 4503 143
subst 8980 595 3926 8973 5112
subst 4988 8951 8938 8956 8981
refl 8928
law 8983
subst 8979 605 8938 8982 8984
subst 8930 8939 8931 8950 8985
subst 8930 8931 596 8978 8986
= 8926 128
refl 8925
law 8989
subst 8988 604 605 1793 8990
subst 8927 8928 596 8987 8991
* 5 501
+ 8993 591
= 1 8926
+ 8993 142
+ 17 8996
+ 4993 1
+ 127 8998
+ 4993 128
= 8999 9000
spec 8947 8993 8948
spec 9001 142 9002
+ 142 8993
spec 5128 8993 5129
= 4986 5126
spec 8971 5 8972
refl 604
law 9008
subst 9006 592 8993 9007 9009
subst 4987 9004 8996 9005 9010
subst 8988 604 8996 9011 8990
subst 8927 8997 8994 9003 9012
subst 8995 8925 8994 9013 8990
+ 591 8993
+ 8897 4993
= 9016 1
+ 17 9004
+ 501 4993
+ 127 9019
= 9020 128
refl 9018
law 9022
subst 9021 9004 8996 9005 9023
+ 8897 1
+ 127 5126
= 9025 9026
spec 8964 142 8965
spec 9027 8993 9028
subst 9017 9018 8997 9024 9029
subst 9017 8997 8994 9003 9030
= 8917 9025
refl 593
law 9033
subst 9032 592 8993 9007 9034
subst 8924 9015 8994 9031 9035
subst 8924 8994 8925 9014 9036
subst 8924 8925 596 8992 9037
mp 597 8923 9038
intro 9039
mp 8921 8922 9040
intro 9041
mp 8916 1793 9042
intro 9043
gen 9044
mp 608 1793 9045
intro 9046
dne 9047
mp 8906 1793 9048
intro 9049
gen 9050
mp 611 1793 9051
intro 9052
dne 9053
intro 9054
gen 9055
gen 9056
gen 9057
gen 9058
mp 622 8896 9059
intro 9060
= 4986 762
imp 9062 89
all 9063
imp 9064 89
spec 7559 5 1793
spec 9063 1 1793
= 8925 8928
+ 1 4986
+ 1 4503
= 9069 9070
= 4986 4503
imp 9071 9072
+ 1 7907
= 9074 13
= 7907 5
imp 9075 9076
all 9077
spec 46 604 1793
spec 9078 605 9079
spec 9073 17 9080
= 1 8929
subst 9082 8928 8931 8986 8984
subst 8934 8931 8928 9083 8977
subst 8924 596 8928 9084 1793
= 1 8917
subst 9086 593 8994 9036 9034
subst 8927 8994 593 9087 9013
subst 8927 593 8928 9085 9088
mp 9068 9081 9089
mp 606 9067 9090
intro 9091
mp 9065 9066 9092
intro 9093
mp 7561 1793 9094
intro 9095
gen 9096
mp 599 1793 9097
intro 9098
dne 9099
mp 769 1793 9100
intro 9101
gen 9102
mp 602 1793 9103
intro 9104
dne 9105
intro 9106
gen 9107
gen 9108
gen 9109
gen 9110
mp 617 9061 9111
intro 9112
+ 163 1
= 9114 17
imp 9115 89
all 9116
imp 9117 89
= 128 163
imp 9119 89
all 9120
imp 9121 89
= 143 161
imp 9123 89
all 9124
imp 9125 89
= 162 5
imp 9127 89
all 9128
imp 9129 89
imp 9130 4255
imp 9126 9131
= 5126 17
imp 9133 89
all 9134
imp 9135 89
imp 123 8559
imp 9136 9137
all 9138
spec 140 17 1793
spec 9139 70 9140
spec 9132 5 9141
= 143 472
imp 9143 89
all 9144
imp 9145 89
imp 250 9146
spec 585 17 1793
spec 9147 1 9148
mp 250 9149 5480
mp 9122 9142 9150
imp 8859 9130
spec 125 70 1793
spec 9152 5 9153
mp 465 9154 1793
mp 9118 9151 9155
intro 9156
= 163 340
subst 9158 1 0 1793 3500
subst 8859 7161 0 8876 9159
subst 543 70 0 9160 8872
mp 296 1793 9161
intro 9162
mp 207 9157 9163
mp 132 1793 9164
intro 9165
gen 9166
mp 467 1793 9167
intro 9168
dne 9169
intro 9170
intro 9171
gen 9172
gen 9173
mp 590 9113 9174
intro 9175
+ 3415 1
= 9177 69
imp 9178 89
all 9179
imp 9180 89
= 25 3415
imp 9182 89
all 9183
imp 9184 89
* 127 51
= 128 9186
imp 9187 89
all 9188
imp 9189 89
+ 9186 1
= 9191 5
imp 9192 89
all 9193
imp 9194 89
imp 9195 136
imp 9190 9196
spec 8499 2995 8500
spec 9197 59 9198
= 5 2995
imp 543 136
spec 125 5 1793
spec 9201 2995 9202
= 1 3415
spec 53 5 1793
refl 2995
law 9206
subst 9204 2995 5 9205 9207
mp 9200 9203 9208
mp 9185 9199 9209
= 9191 163
imp 9211 89
all 9212
imp 9213 89
imp 250 9214
imp 4126 9215
= 162 472
imp 9217 89
all 9218
imp 9219 89
imp 123 9220
imp 8555 9221
all 9222
= 5126 127
imp 9224 89
all 9225
imp 9226 89
+ 3762 1
= 9228 163
imp 9229 89
all 9230
imp 9231 89
imp 123 9232
imp 9227 9233
all 9234
all 9235
spec 172 5 1793
spec 9236 5 9237
spec 9223 51 9238
spec 9216 1 9239
mp 4122 9240 4148
mp 250 9241 1793
mp 9181 9210 9242
intro 9243
gen 9244
gen 9245
mp 586 9176 9246
intro 9247
= 9114 142
imp 9249 89
imp 305 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 301 9255
imp 9256 89
imp 6846 9257
imp 9258 89
imp 9259 89
all 9260
imp 5910 89
imp 280 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 328 9267
imp 9268 89
imp 324 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
spec 336 17 1793
spec 9274 5 9275
= 473 6829
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
spec 9281 1 1793
+ 127 7161
= 7858 9285
spec 570 0 1793
= 456 1
+ 163 17
= 9289 1
+ 142 8849
= 1 9291
= 9291 1
= 9291 143
refl 9285
law 9295
subst 9294 7161 0 8876 9296
subst 9293 7806 127 7808 9297
subst 9292 9285 127 9298 9296
= 162 501
imp 9300 89
imp 536 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 1316 9306
imp 9307 89
imp 7132 9308
imp 9309 89
imp 1310 4583
= 6866 501
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 305 9316
imp 9317 89
imp 1316 9318
imp 9319 89
imp 9311 9320
imp 9321 89
imp 9322 9249
imp 9310 9323
imp 722 296
= 9228 758
imp 9326 89
imp 6986 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 728 9332
imp 9333 89
imp 9325 9334
imp 9335 89
imp 722 5897
= 746 758
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 536 9342
imp 9343 89
imp 728 9344
imp 9345 89
imp 9337 9346
imp 9347 89
imp 9348 538
imp 9336 9349
all 9350
= 307 1062
imp 9352 89
imp 305 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 301 9358
imp 9359 89
imp 297 9360
imp 9361 89
= 1 758
imp 295 9363
= 341 1062
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 280 9369
imp 9370 89
imp 301 9371
imp 9372 89
imp 9364 9373
imp 9374 89
= 281 758
imp 9375 9376
imp 9362 9377
all 9378
all 9379
spec 566 127 1793
spec 9380 17 9381
spec 9351 1 9382
spec 9324 5 9383
mp 9259 9384 1793
mp 794 9385 1793
subst 9290 127 9285 9299 9386
+ 2147 5
= 1 9289
= 9289 42
refl 364
law 9391
subst 9390 70 2147 3498 9392
subst 9389 364 9388 9393 9392
+ 5 2147
spec 6167 2147 6168
= 456 25
refl 7858
law 9398
subst 9397 70 2147 3498 9399
subst 9288 9395 9388 9396 9400
subst 9288 9388 364 9394 9401
subst 9288 364 9285 9387 9402
mp 9286 9287 9403
intro 9404
mp 572 9284 9405
intro 9406
mp 9283 1793 9407
intro 9408
gen 9409
mp 9261 9276 9410
intro 9411
dne 9412
intro 9413
gen 9414
gen 9415
gen 9416
mp 579 9248 9417
intro 9418
imp 1310 295
+ 527 1
= 9421 501
imp 9422 89
imp 536 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 1316 9428
imp 9429 89
imp 9420 9430
imp 9431 89
imp 9322 311
imp 9432 9433
imp 1316 9434
imp 9348 541
imp 9336 9436
imp 728 9437
all 9438
imp 9376 89
imp 280 9440
imp 9441 89
imp 9375 9442
imp 9362 9443
imp 301 9444
all 9445
all 9446
spec 560 127 1793
spec 9447 17 9448
spec 9439 5 9449
spec 9435 1 9450
mp 301 9451 4297
mp 318 9452 1793
mp 352 9453 1793
mp 282 1793 1793
intro 9455
intro 9456
mp 284 9454 9457
intro 9458
dne 9459
mp 282 1793 9460
intro 9461
+ 306 5
= 9463 1
spec 3 1 1793
= 9463 13
= 306 1
= 306 2147
subst 9468 17 0 1793 3090
subst 9467 705 0 7810 9469
refl 281
law 9471
subst 9466 69 0 9470 9472
subst 9464 2 1 9465 9473
subst 9464 1 127 7424 9474
mp 282 1793 9475
intro 9476
mp 1369 9462 9477
intro 9478
dne 9479
intro 9480
intro 9481
gen 9482
gen 9483
gen 9484
gen 9485
mp 567 9419 9486
intro 9487
mp 315 1793 1793
intro 9489
intro 9490
mp 317 1793 9491
intro 9492
dne 9493
mp 301 9494 1793
= 9463 142
imp 9496 89
imp 1320 9497
imp 9498 89
+ 935 1
= 9500 758
imp 9501 89
imp 6986 9502
imp 9503 89
imp 1311 89
imp 8674 9505
= 3073 501
imp 9507 89
imp 732 9508
imp 9509 89
+ 935 17
= 9511 758
imp 9512 89
imp 7458 9513
imp 9514 89
imp 7220 7270
imp 9515 9516
= 500 1062
imp 9518 89
all 9519
imp 9520 89
+ 958 127
= 9522 1062
imp 9523 89
imp 9521 9524
imp 9525 89
= 501 5
imp 9527 8675
imp 9528 89
imp 7241 9529
imp 9526 9530
all 9531
* 1062 758
+ 9533 17
= 9534 1061
imp 9535 89
imp 7252 9536
imp 9537 89
= 758 5
imp 9539 544
imp 9540 89
imp 7267 9541
imp 9538 9542
all 9543
all 9544
spec 7298 127 7314
spec 9545 5 9546
spec 9532 1 9547
spec 9517 17 9548
mp 9510 9549 1793
mp 7195 9550 1793
mp 1311 1793 1793
intro 9552
intro 9553
mp 9506 9551 9554
intro 9555
dne 9556
subst 9504 5 17 9557 1793
intro 9558
mp 7195 9559 7330
mp 532 1793 9560
intro 9561
gen 9562
mp 7188 1793 9563
intro 9564
dne 9565
intro 9566
mp 7189 9567 7344
intro 9568
mp 1320 9569 7352
intro 9570
mp 1316 7364 1793
mp 7192 9571 9572
intro 9573
mp 308 1793 1793
intro 9575
intro 9576
mp 310 1793 9577
intro 9578
dne 9579
mp 308 9574 9580
intro 9581
mp 305 1793 1793
intro 9583
intro 9584
mp 310 1793 9585
intro 9586
dne 9587
mp 305 9582 9588
intro 9589
mp 311 9590 1793
mp 9499 1793 9591
intro 9592
gen 9593
mp 313 9495 9594
intro 9595
dne 9596
intro 9597
intro 9598
intro 9599
gen 9600
gen 9601
gen 9602
gen 9603
mp 561 9488 9604
intro 9605
= 501 208
imp 9607 89
all 9608
spec 251 142 1793
spec 6768 142 6773
mp 6762 9611 6778
intro 7328
intro 9613
mp 531 1793 9614
intro 9615
dne 9616
mp 526 9612 9617
mp 728 9610 9618
= 142 17
imp 542 89
imp 9620 9621
imp 9622 89
= 500 6
imp 9624 89
all 9625
imp 9626 89
* 208 142
+ 9628 127
= 9629 758
imp 9630 89
imp 9627 9631
imp 9632 89
* 208 17
+ 9634 5
= 9635 758
imp 9636 89
imp 188 9637
imp 9638 89
= 128 501
imp 9640 89
all 9641
imp 9642 89
= 7952 5
imp 9644 89
all 9645
imp 9646 89
= 8 758
imp 9648 89
all 9649
imp 9650 89
imp 9651 7242
imp 9647 9652
spec 229 142 1793
spec 9653 17 9654
= 522 183
imp 9656 89
all 9657
imp 9658 89
* 6 127
+ 9660 17
= 9661 1062
+ 58 142
= 9663 1062
imp 9664 4228
imp 9662 9665
imp 9659 9666
= 500 258
imp 9668 89
all 9669
imp 9670 89
* 183 5
+ 9672 127
= 9673 1061
* 183 1
+ 9675 501
= 9676 1061
imp 9677 219
imp 9674 9678
imp 9671 9679
all 9680
= 2516 499
imp 9682 89
all 9683
imp 9684 89
* 258 5
+ 9686 142
= 9687 1011
+ 263 17
= 9689 1011
imp 9690 219
imp 9688 9691
imp 9685 9692
all 9693
all 9694
= 508 1659
= 511 1659
imp 9697 219
imp 9696 9698
imp 506 9699
all 9700
all 9701
all 9702
= 508 1828
= 511 1828
imp 9705 219
imp 9704 9706
imp 506 9707
all 9708
all 9709
all 9710
all 9711
spec 520 758 1793
spec 9712 1 9713
spec 9703 5 9714
spec 9695 127 9715
spec 9681 17 9716
spec 9667 142 9717
mp 188 9718 1793
mp 9636 9719 1793
mp 9630 9720 1793
mp 9227 9655 9721
= 2516 183
imp 9723 89
all 9724
imp 9725 89
* 6 501
+ 9727 142
= 9728 1062
+ 58 17
= 9730 1062
imp 9731 9651
imp 9729 9732
imp 9726 9733
= 7226 258
imp 9735 89
all 9736
imp 9737 89
+ 9672 501
= 9739 1061
+ 9675 127
= 9741 1061
imp 9742 219
imp 9740 9743
imp 9738 9744
all 9745
+ 1181 1
= 9747 499
imp 9748 89
all 9749
imp 9750 89
+ 9686 758
= 9752 1011
imp 9753 9691
imp 9751 9754
all 9755
all 9756
spec 9703 127 9714
spec 9757 5 9758
spec 9746 142 9759
spec 9734 17 9760
mp 9627 9761 1793
mp 9630 9762 1793
mp 9636 9763 1793
mp 9643 9722 9764
mp 9620 1793 9765
+ 9628 5
= 9629 9767
= 5001 42
imp 9769 9620
= 5127 13
imp 9771 9527
all 9772
spec 46 127 1793
spec 9773 5 9774
spec 9770 9628 9775
= 9728 1
= 1062 1
= 9661 9730
refl 142
law 9780
subst 5897 142 17 9765 9781
refl 9635
law 9783
subst 9779 17 142 9782 9784
= 1 9661
subst 9786 9635 758 1793 9784
subst 9778 9635 9767 9785 9787
subst 9777 758 9767 9788 1793
mp 9768 9776 9789
mp 542 9766 9790
intro 9791
intro 9792
mp 9636 1793 1793
intro 9794
intro 9795
mp 9638 1793 9796
intro 9797
dne 9798
mp 9636 9793 9799
intro 9800
mp 188 1793 1793
intro 9802
intro 9803
mp 9638 1793 9804
intro 9805
dne 9806
mp 188 9801 9807
intro 9808
+ 3085 17
= 9810 1062
imp 9811 89
imp 4265 9812
imp 9813 89
subst 9814 501 208 1793 1793
mp 9639 9809 9815
intro 9816
mp 9630 1793 1793
intro 9818
intro 9819
mp 9632 1793 9820
intro 9821
dne 9822
mp 9630 9817 9823
intro 9824
mp 9627 1793 1793
intro 9826
intro 9827
mp 9632 1793 9828
intro 9829
dne 9830
mp 9627 9825 9831
intro 9832
+ 3926 142
= 9834 1062
imp 9835 89
imp 2595 9836
imp 9837 89
subst 9838 501 208 1793 1793
mp 9633 9833 9839
mp 9623 1793 9840
intro 9841
gen 9842
mp 9609 9619 9843
intro 9844
dne 9845
intro 9846
intro 9847
gen 9848
gen 9849
gen 9850
gen 9851
gen 9852
gen 9853
mp 554 9606 9854
intro 9855
* 502 17
+ 9857 142
s 9858
+ 9859 1
= 9860 9858
imp 9861 89
all 9862
imp 9863 89
spec 196 508 1793
* 502 5
+ 9866 127
+ 9867 1
= 9868 9858
imp 9869 89
all 9870
imp 9871 89
= 9860 9867
imp 9873 89
all 9874
imp 9875 89
* 2557 127
+ 9877 501
s 9878
+ 9879 1
* 2557 17
+ 9881 142
= 9880 9882
imp 9883 89
all 9884
imp 9885 89
+ 9882 1
= 9887 5
imp 9888 89
all 9889
imp 9890 89
= 9880 5
imp 9892 89
all 9893
imp 9894 89
imp 9891 9895
imp 9886 9896
* 1181 142
+ 9898 758
s 9899
+ 9900 1
= 9901 17
imp 9902 89
all 9903
imp 9904 89
= 9901 5
imp 9906 89
all 9907
imp 9908 89
imp 123 9909
imp 9905 9910
all 9911
s 508
spec 140 9913 1793
spec 9912 511 9914
spec 9897 508 9915
+ 9857 502
+ 9917 1
= 9918 9867
imp 9919 89
all 9920
imp 9921 89
= 9860 9917
imp 9923 89
all 9924
imp 9925 89
+ 9877 2557
= 9880 9927
imp 9928 89
all 9929
imp 9930 89
+ 9927 1
= 9932 5
imp 9933 89
all 9934
imp 9935 89
imp 9936 9895
imp 9931 9937
+ 507 499
spec 9912 9939 9914
spec 9938 511 9940
+ 9857 499
+ 9942 1
= 9943 9917
imp 9944 89
all 9945
imp 9946 89
= 9860 9942
imp 9948 89
all 9949
imp 9950 89
+ 9877 502
= 9880 9952
imp 9953 89
all 9954
imp 9955 89
+ 9952 1
= 9957 5
imp 9958 89
all 9959
imp 9960 89
imp 9961 9895
imp 9956 9962
+ 507 258
spec 9912 9964 9914
spec 9963 9939 9965
= 9913 9964
= 9859 1
imp 9968 9895
spec 125 9913 1793
spec 9969 9964 9970
= 1 9942
addS 507 127
law 9973
refl 9964
law 9975
subst 9972 9964 9913 9974 9976
mp 9967 9971 9977
mp 9951 9966 9978
+ 9857 1
= 9980 9857
imp 9981 89
all 9982
imp 9983 89
+ 9877 1
= 9985 9877
imp 9986 89
all 9987
imp 9988 89
+ 9877 5
= 9957 9990
imp 9991 89
all 9992
imp 9993 89
imp 2595 9994
imp 9989 9995
+ 9898 1
= 9997 9898
imp 9998 89
all 9999
imp 10000 89
+ 9898 17
+ 10002 1
+ 9898 5
= 10003 10004
imp 10005 89
all 10006
imp 10007 89
imp 123 10008
imp 10001 10009
all 10010
* 5650 501
+ 10012 1
= 10013 127
imp 10014 89
all 10015
imp 10016 89
+ 10012 17
+ 10018 1
= 10019 150
imp 10020 89
all 10021
imp 10022 89
imp 123 10023
imp 10017 10024
all 10025
all 10026
spec 159 507 1793
spec 10027 507 10028
spec 10011 258 10029
spec 9996 499 10030
spec 107 507 1793
mp 9984 10031 10032
mp 506 10033 1793
mp 9947 9979 10034
mp 9926 9941 10035
+ 9866 1
= 10037 9867
imp 10038 89
all 10039
imp 10040 89
= 9918 9866
imp 10042 89
all 10043
imp 10044 89
= 9932 9881
imp 10046 89
all 10047
imp 10048 89
+ 9881 1
= 10050 5
imp 10051 89
all 10052
imp 10053 89
imp 10054 9936
imp 10049 10055
+ 9898 1181
+ 10057 1
= 10058 17
imp 10059 89
all 10060
imp 10061 89
= 10058 5
imp 10063 89
all 10064
imp 10065 89
imp 123 10066
imp 10062 10067
all 10068
spec 140 9939 1793
spec 10069 510 10070
spec 10056 511 10071
* 502 183
+ 10073 1
= 10074 9866
imp 10075 89
all 10076
imp 10077 89
= 9918 10073
imp 10079 89
all 10080
imp 10081 89
* 2557 258
= 9932 10083
imp 10084 89
all 10085
imp 10086 89
+ 10083 1
= 10088 5
imp 10089 89
all 10090
imp 10091 89
imp 10092 9936
imp 10087 10093
* 499 6
spec 10069 10095 10070
spec 10094 510 10096
= 9939 10095
= 9917 1
imp 10099 9936
spec 125 9939 1793
spec 10100 10095 10101
= 1 10073
mulS 499 5
law 10104
refl 10095
law 10106
subst 10103 10095 9939 10105 10107
mp 10098 10102 10108
mp 10082 10097 10109
= 2516 502
imp 10111 89
all 10112
imp 10113 89
= 7226 2557
imp 10115 89
all 10116
imp 10117 89
* 2557 5
= 10088 10119
imp 10120 89
all 10121
imp 10122 89
imp 4265 10123
imp 10118 10124
= 9747 1181
imp 10126 89
all 10127
imp 10128 89
* 1181 17
+ 10130 1
* 1181 5
= 10131 10132
imp 10133 89
all 10134
imp 10135 89
imp 123 10136
imp 10129 10137
all 10138
+ 5650 1
= 10140 127
imp 10141 89
all 10142
imp 10143 89
* 5650 17
+ 10145 1
= 10146 163
imp 10147 89
all 10148
imp 10149 89
imp 123 10150
imp 10144 10151
all 10152
all 10153
spec 172 499 1793
spec 10154 499 10155
spec 10139 6 10156
spec 10125 1 10157
spec 107 499 1793
mp 10114 10158 10159
mp 201 10160 1793
mp 10078 10110 10161
mp 10045 10072 10162
= 511 511
spec 10039 17 1793
refl 511
law 10166
mp 10164 10165 10167
intro 10168
mp 10041 10163 10169
mp 9922 10036 10170
mp 9876 9916 10171
= 511 508
= 9867 1
imp 10174 9891
spec 125 511 1793
spec 10175 508 10176
= 1 9858
refl 508
law 10179
subst 10178 508 501 1793 10180
subst 10174 501 508 10181 1793
mp 10173 10177 10182
mp 9872 10172 10183
mp 9864 9865 10184
intro 10185
mp 201 10186 6308
intro 10187
dne 10188
intro 10189
intro 10190
intro 10191
gen 10192
gen 10193
gen 10194
gen 10195
gen 10196
gen 10197
mp 521 9856 10198
intro 10199
imp 386 89
spec 225 1 1793
spec 224 5 10202
imp 8466 3125
spec 221 5 1793
spec 10204 1 10205
mp 215 10206 1793
mp 219 10203 10207
spec 9201 1 9202
subst 386 1 5 1793 3156
mp 119 10209 10210
mp 123 1793 10211
intro 10212
mp 10201 10208 10213
intro 10214
gen 10215
gen 10216
mp 498 10200 10217
intro 10218
spec 4509 1 1793
= 475 473
spec 4497 5 1793
+ 142 3762
= 1 10223
refl 473
law 10225
subst 10224 473 475 1793 10226
mp 10221 10222 10227
intro 10228
mp 4499 10220 10229
intro 10230
mp 4511 1793 10231
intro 10232
gen 10233
mp 478 1793 10234
intro 10235
dne 10236
mp 4502 1793 10237
intro 10238
gen 10239
mp 481 1793 10240
intro 10241
dne 10242
intro 10243
gen 10244
gen 10245
gen 10246
mp 495 10219 10247
intro 10248
+ 127 161
= 474 10250
imp 10251 89
all 10252
imp 10253 89
= 474 161
imp 10255 89
all 10256
imp 10257 89
= 595 8560
imp 10259 89
all 10260
imp 10261 89
= 595 142
imp 10263 89
all 10264
imp 10265 89
imp 10262 10266
imp 3705 10267
= 761 18
imp 10269 89
all 10270
imp 10271 89
= 761 17
imp 10273 89
all 10274
imp 10275 89
imp 10272 10276
imp 8641 10277
all 10278
spec 454 127 1793
spec 10279 17 10280
spec 10268 163 10281
= 163 163
spec 10256 5 1793
refl 163
law 10285
mp 10283 10284 10286
intro 10287
mp 10258 10282 10288
= 340 456
spec 10252 1 1793
= 472 1
= 1 10250
refl 456
law 10294
subst 10293 456 457 1793 10295
+ 0 472
= 1 10297
= 10297 1
+ 0 3085
spec 3 3085 1793
= 10297 2
refl 457
law 10303
subst 10302 340 3085 4050 10304
subst 10299 10300 3085 10301 10305
subst 10298 457 3085 10306 10304
subst 10292 3085 457 10307 4050
subst 10292 457 456 10296 10308
mp 10290 10291 10309
intro 10310
mp 10254 10289 10311
mp 1276 1793 10312
intro 10313
gen 10314
mp 460 1793 10315
intro 10316
dne 10317
mp 437 1793 10318
intro 10319
gen 10320
mp 463 1793 10321
intro 10322
dne 10323
intro 10324
gen 10325
gen 10326
mp 471 10249 10327
intro 10328
= 340 8408
imp 10330 89
all 10331
imp 10332 89
= 474 18
imp 10334 89
all 10335
imp 10336 89
imp 10337 3699
imp 3249 10338
= 595 18
imp 10340 89
all 10341
imp 10342 89
imp 10343 3705
imp 3220 10344
all 10345
spec 449 17 1793
spec 10346 1 10347
spec 10339 5 10348
mp 445 10349 1793
spec 6167 1 6168
subst 3699 8 13 10351 1793
mp 10333 10350 10352
intro 10353
intro 10354
gen 10355
gen 10356
gen 10357
mp 455 10329 10358
intro 10359
= 474 626
imp 10361 89
all 10362
+ 8768 1
= 10364 142
imp 10365 89
all 10366
imp 10367 89
refl 17
law 10369
subst 338 17 0 1793 10370
spec 102 142 1793
subst 8641 0 17 10371 10372
intro 10373
= 128 0
imp 10375 89
all 10376
imp 10377 89
spec 432 17 1793
+ 0 142
= 8507 10380
imp 10381 89
all 10382
imp 10383 89
= 8962 2627
imp 10385 89
all 10386
imp 10387 89
= 143 0
imp 10389 89
all 10390
imp 10391 89
imp 10388 10392
+ 8573 1
= 10394 18
imp 10395 89
all 10396
imp 10397 89
imp 10398 9136
all 10399
spec 181 17 1793
spec 10400 0 10401
spec 10393 127 10402
= 10364 10380
imp 10404 89
all 10405
imp 10406 89
= 8507 8768
imp 10408 89
all 10409
imp 10410 89
+ 501 142
= 8521 10412
imp 10413 89
all 10414
imp 10415 89
+ 10412 1
= 10417 5
imp 10418 89
all 10419
imp 10420 89
imp 10421 8533
imp 10416 10422
+ 0 127
spec 8548 626 8549
spec 10423 10424 10425
= 594 626
= 8506 1
imp 10428 8533
spec 125 594 1793
spec 10429 626 10430
= 1 8768
spec 5002 17 5003
refl 626
law 10434
subst 10432 626 594 10433 10435
mp 10427 10431 10436
mp 10411 10426 10437
= 143 10380
imp 10439 89
all 10440
imp 10441 89
= 10417 501
imp 10443 89
all 10444
imp 10445 89
imp 8559 10421
imp 10446 10447
+ 758 501
+ 10449 1
= 10450 17
imp 10451 89
all 10452
imp 10453 89
= 10450 5
imp 10455 89
all 10456
imp 10457 89
imp 123 10458
imp 10454 10459
all 10460
spec 140 626 1793
spec 10461 127 10462
spec 10448 10424 10463
mp 10368 10464 1793
= 127 10424
imp 2625 8559
spec 125 127 1793
spec 10467 10424 10468
= 1 10380
spec 3 127 1793
refl 10424
law 10472
subst 10470 10424 127 10471 10473
mp 10466 10469 10474
mp 10442 10465 10475
mp 10407 10438 10476
mp 10384 10403 10477
mp 10378 10379 10478
mp 295 10374 10479
intro 10480
= 7216 142
imp 10482 89
all 10483
imp 10484 89
= 10364 592
imp 10486 89
all 10487
imp 10488 89
= 10417 2525
imp 10490 89
all 10491
imp 10492 89
+ 2525 1
= 10494 5
imp 10495 89
all 10496
imp 10497 89
imp 10498 10421
imp 10493 10499
spec 10461 474 10462
spec 10500 127 10501
= 626 474
= 8768 1
imp 10504 10421
spec 125 626 1793
spec 10505 474 10506
= 1 592
refl 474
law 10509
subst 10508 474 626 1793 10510
mp 10503 10507 10511
mp 10489 10502 10512
= 9228 142
imp 10514 89
all 10515
imp 10516 89
= 7216 3762
imp 10518 89
all 10519
imp 10520 89
= 10494 7231
imp 10522 89
all 10523
imp 10524 89
+ 7231 1
= 10526 5
imp 10527 89
all 10528
imp 10529 89
imp 10530 10498
imp 10525 10531
+ 4982 1
= 10533 17
imp 10534 89
all 10535
imp 10536 89
= 10533 5
imp 10538 89
all 10539
imp 10540 89
imp 123 10541
imp 10537 10542
all 10543
spec 140 474 1793
spec 10544 472 10545
spec 10532 127 10546
= 7952 758
imp 10548 89
all 10549
imp 10550 89
= 10494 759
imp 10552 89
all 10553
imp 10554 89
imp 123 10555
imp 10551 10556
= 8198 1062
imp 10558 89
all 10559
imp 10560 89
+ 5159 1
= 10562 4514
imp 10563 89
all 10564
imp 10565 89
imp 123 10566
imp 10561 10567
all 10568
= 8253 127
imp 10570 89
all 10571
imp 10572 89
+ 7911 1
= 10574 163
imp 10575 89
all 10576
imp 10577 89
imp 123 10578
imp 10573 10579
all 10580
all 10581
spec 172 142 1793
spec 10582 142 10583
spec 10569 1 10584
spec 10557 5 10585
spec 107 142 1793
mp 8570 10586 10587
mp 219 10588 10207
mp 10521 10547 10589
= 472 127
= 3762 1
imp 10592 10530
spec 125 472 1793
spec 10593 127 10594
mp 10591 10595 1793
mp 10517 10590 10596
mp 10485 10513 10597
mp 10368 10481 10598
mp 5339 1793 10599
intro 10600
= 761 142
imp 10602 89
all 10603
imp 10604 89
spec 10603 1 1793
= 1919 8768
+ 1 759
= 10608 5001
= 759 142
imp 10609 10610
+ 1 5159
= 10612 13
= 5159 5
imp 10613 10614
all 10615
spec 46 595 1793
spec 10616 127 10617
spec 10611 142 10618
= 760 1
+ 3762 595
+ 7231 759
= 10622 1
* 501 25
* 758 150
= 10625 1
= 10625 761
refl 10624
law 10628
subst 10627 25 5 1793 10629
subst 10626 592 8768 1793 10630
= 1 10625
* 758 128
+ 7231 761
= 10633 10634
* 1062 8
+ 4514 4394
= 10636 10637
all 10638
spec 74 501 1793
spec 10639 17 10640
spec 10635 1 10641
subst 10632 10624 10621 10642 10629
subst 10623 10624 8768 10631 10643
= 760 10608
= 1 7231
refl 3762
law 10647
subst 10646 3762 142 1793 10648
refl 1919
law 10650
subst 10645 142 3762 10649 10651
subst 10620 10621 8768 10644 10652
mp 10607 10619 10653
mp 5336 10606 10654
intro 10655
mp 10605 1793 10656
intro 10657
gen 10658
mp 122 1793 10659
intro 10660
dne 10661
mp 5339 1793 10662
intro 10663
mp 215 10601 10664
intro 10665
dne 10666
mp 5339 1793 10667
intro 10668
gen 10669
mp 10363 1793 10670
intro 10671
dne 10672
mp 3249 1793 10673
intro 10674
gen 10675
mp 436 1793 10676
intro 10677
dne 10678
intro 10679
intro 10680
gen 10681
gen 10682
gen 10683
mp 450 10360 10684
intro 10685
spec 229 1 1793
spec 228 0 10687
mp 431 10688 1793
mp 112 10689 5475
intro 10690
gen 10691
mp 433 10686 10692
intro 10693
spec 6440 1 1793
subst 358 5 414 1793 2930
subst 2962 414 5 10696 2983
mp 419 10695 10697
intro 10698
mp 6442 1793 10699
intro 10700
gen 10701
mp 417 1793 10702
intro 10703
dne 10704
intro 10705
mp 423 1793 10706
spec 5962 1 1793
subst 6387 396 5 1793 2981
subst 543 396 414 2983 10709
mp 415 10708 10710
intro 10711
mp 5964 1793 10712
intro 10713
gen 10714
mp 421 1793 10715
intro 10716
dne 10717
intro 10718
mp 424 10707 10719
intro 10720
gen 10721
mp 428 10694 10722
intro 10723
= 8 51
imp 10725 89
all 10726
imp 10727 89
spec 228 51 10687
spec 381 51 4246
mp 405 1793 1793
intro 10731
intro 10732
mp 407 1793 10733
intro 10734
dne 10735
spec 256 51 1793
mp 391 10736 10737
mp 395 1793 1793
intro 10739
intro 10740
mp 403 10738 10741
intro 10742
dne 10743
mp 395 10730 10744
mp 10728 10729 10745
mp 250 10746 5480
intro 10747
intro 10748
gen 10749
gen 10750
mp 413 10724 10751
intro 10752
+ 6170 1
= 10754 2945
imp 10755 89
all 10756
imp 10757 89
= 8962 18
imp 10759 89
all 10760
imp 10761 89
imp 10762 8496
all 10763
spec 181 5 1793
spec 10764 1 10765
spec 179 51 10766
= 184 2945
imp 10768 89
all 10769
imp 10770 89
= 10754 183
imp 10772 89
all 10773
imp 10774 89
+ 127 51
+ 10776 1
= 10777 258
imp 10778 89
all 10779
imp 10780 89
= 10777 5
imp 10782 89
all 10783
imp 10784 89
imp 4265 10785
imp 10781 10786
+ 142 51
+ 10788 1
= 10789 17
imp 10790 89
all 10791
imp 10792 89
= 10789 5
imp 10794 89
all 10795
imp 10796 89
imp 123 10797
imp 10793 10798
all 10799
spec 140 2945 1793
spec 10800 6 10801
spec 10787 2702 10802
= 2945 6
imp 6172 10785
spec 125 2945 1793
spec 10805 6 10806
= 1 183
refl 6
law 10809
subst 10808 6 2048 6189 10810
subst 6172 2048 6 10811 6169
mp 10804 10807 10812
mp 10775 10803 10813
= 7 2945
imp 10815 89
all 10816
imp 10817 89
imp 201 4265
imp 9659 10819
spec 8366 208 8367
spec 10820 2702 10821
mp 188 10822 1793
= 208 2702
= 6 1
imp 10825 201
spec 125 208 1793
spec 10826 2702 10827
= 1 2945
refl 2702
law 10830
subst 10829 2702 246 2949 10831
= 2945 1
s 2891
= 6174 208
add0 1
law 10836
refl 10834
law 10838
subst 10835 2891 1 10837 10839
addS 1 0
law 10841
subst 10833 10834 208 10840 10842
subst 10829 2702 208 10843 10831
subst 10825 2702 246 2949 10844
subst 10825 246 2702 10832 10845
mp 10824 10828 10846
mp 10818 10823 10847
mp 10771 10814 10848
mp 10758 10767 10849
intro 10850
gen 10851
gen 10852
mp 383 10753 10853
intro 10854
= 281 142
imp 10856 89
imp 280 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 250 10865
spec 293 5 1793
spec 10866 1 10867
mp 250 10868 5480
imp 352 89
all 10870
imp 10871 89
imp 9322 89
all 10873
imp 10874 89
spec 10873 1 1793
imp 311 9322
imp 541 9348
all 10878
imp 9442 9375
all 10880
all 10881
spec 356 127 1793
spec 10882 17 10883
spec 10879 5 10884
spec 10877 1 10885
mp 285 10886 1793
mp 352 10876 10887
intro 10888
mp 10875 1793 10889
intro 10890
gen 10891
mp 287 1793 10892
intro 10893
dne 10894
mp 10872 1793 10895
intro 10896
gen 10897
mp 290 10869 10898
intro 10899
dne 10900
mp 378 1793 10901
intro 10902
= 5 5
imp 206 10904
+ 59 17
= 10906 17
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 201 10911
imp 10912 89
imp 250 10913
imp 10914 89
imp 10905 10915
imp 10916 89
spec 376 5 1793
intro 2930
mp 10905 1793 10919
spec 6502 1 6503
mp 250 10921 1793
mp 4284 10922 3165
intro 10923
dne 10924
intro 10925
mp 10914 10920 10926
intro 10927
mp 10917 10918 10928
intro 10929
mp 378 1793 10930
intro 10931
mp 207 10903 10932
intro 10933
dne 10934
gen 10935
gen 10936
mp 380 10855 10937
intro 10938
spec 6502 17 6503
= 246 183
imp 10941 89
all 10942
imp 10943 89
imp 201 250
imp 10944 10945
spec 6771 208 6772
spec 10946 17 10947
spec 6775 1 6776
mp 112 10949 5475
mp 256 10948 10950
mp 284 1793 4301
intro 10952
dne 10953
mp 280 10951 10954
mp 301 10940 10955
mp 4278 10956 10371
intro 10957
dne 10958
intro 10959
mp 339 1793 10960
mp 280 1793 10954
spec 343 5 1793
mp 284 1793 9457
intro 10964
dne 10965
mp 282 10963 10966
intro 10967
mp 345 10962 10968
intro 10969
intro 10970
mp 349 10961 10971
intro 10972
intro 10973
gen 10974
gen 10975
gen 10976
gen 10977
mp 357 10939 10978
intro 10979
imp 9261 89
imp 541 89
all 10982
imp 10983 89
imp 1316 10984
imp 10985 89
imp 6865 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
spec 10989 5 1793
imp 311 9432
imp 541 9336
all 10994
imp 9442 9362
all 10996
all 10997
spec 322 127 1793
spec 10998 17 10999
spec 10995 5 11000
spec 10993 1 11001
mp 285 11002 1793
mp 318 10992 11003
intro 11004
mp 10991 1793 11005
intro 11006
gen 11007
mp 287 1793 11008
intro 11009
dne 11010
mp 10981 1793 11011
intro 11012
gen 11013
mp 290 10869 11014
intro 11015
dne 11016
mp 335 1793 11017
intro 11018
imp 206 7105
+ 7157 1
= 11021 17
imp 11022 89
imp 363 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 250 11028
imp 11029 89
imp 11020 11030
imp 11031 89
spec 333 0 1793
mp 11020 1793 7154
mp 11029 11034 10926
intro 11035
mp 11032 11033 11036
intro 11037
mp 335 1793 11038
intro 11039
mp 207 11019 11040
intro 11041
dne 11042
gen 11043
gen 11044
mp 337 10980 11045
intro 11046
mp 297 1793 10960
spec 312 1 1793
mp 285 11049 1793
intro 11050
intro 11051
mp 315 11048 11052
intro 11053
intro 11054
gen 11055
gen 11056
gen 11057
gen 11058
mp 323 11047 11059
intro 11060
spec 251 1 1793
mp 250 11062 1793
imp 9255 89
all 11064
imp 11065 89
imp 9267 89
all 11067
imp 11068 89
subst 358 5 208 1793 2930
= 7 183
imp 11071 89
all 11072
imp 11073 89
+ 9675 5
= 11075 142
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11074 11080
imp 11081 89
imp 11082 89
all 11083
spec 275 1 1793
spec 274 17 11085
+ 9686 1
= 11087 501
imp 11088 89
imp 4245 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
= 7 502
imp 11098 89
all 11099
imp 11100 89
+ 507 1
= 11102 758
imp 11103 89
imp 11101 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
spec 11110 1 1793
= 184 258
imp 11114 89
all 11115
imp 11116 89
imp 11117 11077
imp 11118 89
spec 11092 5 1793
mp 11117 1793 1793
mp 11076 11121 1793
intro 11122
mp 11119 11120 11123
intro 11124
mp 11094 11113 11125
intro 11126
mp 11112 1793 11127
intro 11128
gen 11129
mp 11078 1793 11130
intro 11131
dne 11132
intro 11133
mp 11079 1793 1793
intro 11135
intro 11136
mp 11081 1793 11137
intro 11138
dne 11139
mp 11079 11134 11140
intro 11141
mp 11074 1793 1793
intro 11143
intro 11144
mp 11081 1793 11145
intro 11146
dne 11147
mp 11074 11142 11148
intro 11149
mp 11082 11150 1793
mp 11097 1793 11151
intro 11152
gen 11153
mp 11084 11086 11154
intro 11155
dne 11156
subst 11069 208 5 11070 11157
mp 11066 1793 11158
intro 11159
gen 11160
mp 211 11063 11161
intro 11162
dne 11163
intro 11164
gen 11165
gen 11166
mp 294 11061 11167
intro 11168
= 264 183
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 262 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 274 11179
all 11180
= 11075 0
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 11074 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
ind 274
+ 58 0
= 11193 0
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 256 11198
imp 11199 89
spec 11189 0 1793
spec 256 1 1793
mp 256 1793 11202
* 208 0
+ 11204 0
= 11205 0
spec 11195 0 1793
* 6 0
+ 11208 0
= 11209 1
mul0 208
law 11211
add0 11204
law 11213
subst 11210 11204 0 11212 11214
mp 11206 11207 11215
intro 11216
mp 11197 11203 11217
intro 11218
mp 11200 11201 11219
intro 11220
mp 11191 11192 11221
+ 510 5
= 11223 258
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 4245 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
mp 268 1793 1793
intro 11234
intro 11235
mp 270 1793 11236
intro 11237
dne 11238
* 502 1
+ 11240 5
= 11241 499
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11101 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
= 6 258
imp 11252 89
+ 1015 1
= 11254 499
imp 11255 89
all 11256
imp 11257 89
+ 510 183
= 11259 258
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11258 11264
imp 11265 89
spec 11249 6 1793
= 184 499
imp 11268 89
all 11269
imp 11270 89
imp 6166 89
s 258
+ 11273 1
= 11274 5
imp 11275 89
all 11276
imp 11277 89
imp 11272 11278
imp 4265 11279
spec 225 6 1793
spec 11280 258 11281
mp 11271 11282 1793
mp 11253 11283 1793
mp 11258 1793 11284
+ 263 6
= 11286 183
spec 11261 1 1793
+ 507 183
= 11289 1
s 264
+ 507 17
s 11292
= 11293 208
refl 11291
law 11295
subst 11294 264 17 1793 11296
addS 263 5
law 11298
subst 11290 11291 183 11297 11299
mp 11287 11288 11300
intro 11301
mp 11263 11285 11302
intro 11303
mp 11266 11267 11304
intro 11305
mp 11251 1793 11306
intro 11307
+ 510 0
= 11309 258
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 6766 11314
imp 11315 89
spec 11249 0 1793
spec 256 127 1793
mp 6766 1793 11318
* 258 208
+ 11320 0
= 11321 183
spec 11311 208 1793
+ 10095 0
= 11324 1
+ 263 258
= 9939 1
+ 64 1
+ 64 183
= 11328 11329
= 1 499
subst 10808 6 258 1793 10810
refl 258
law 11333
subst 11331 258 6 11332 11334
+ 58 6
refl 11336
law 11337
subst 11330 6 258 11335 11338
subst 11327 11286 183 11300 11339
mulS 258 1
law 11341
add0 11320
law 11343
subst 11325 11320 11326 11342 11344
subst 11325 11326 183 11340 11345
mp 11322 11323 11346
intro 11347
mp 11313 11319 11348
intro 11349
mp 11316 11317 11350
intro 11351
mp 11251 1793 11352
intro 11353
mp 11253 11308 11354
intro 11355
dne 11356
mp 11251 1793 11357
intro 11358
gen 11359
mp 267 11239 11360
intro 11361
dne 11362
intro 11363
mp 262 1793 1793
intro 11365
intro 11366
mp 270 1793 11367
intro 11368
dne 11369
mp 262 11364 11370
mp 11233 1793 11371
intro 11372
gen 11373
mp 273 1793 11374
intro 11375
dne 11376
intro 11377
gen 11378
mp 11181 11222 11379
gen 11380
mp 276 11169 11381
intro 11382
gen 10950
mp 257 11383 11384
intro 11385
mp 207 1826 10924
intro 11387
gen 11388
mp 252 11386 11389
intro 11390
imp 132 89
= 236 235
= 128 142
imp 11394 89
all 11395
imp 11396 89
= 235 3906
imp 11398 4321
imp 11397 11399
= 3906 236
imp 11401 542
imp 8496 11402
all 11403
spec 241 5 1793
spec 11404 17 11405
spec 11400 1 11406
imp 4255 89
imp 11408 4228
spec 221 17 1793
spec 11409 5 11410
mp 11392 11411 1793
mp 1350 11407 11412
* 127 6
= 1 11414
refl 235
law 11416
subst 11415 235 236 1793 11417
mp 11393 11413 11418
subst 358 5 17 11419 2930
mp 37 1793 11420
intro 11421
= 3906 235
imp 11423 7193
imp 147 11424
* 142 208
= 11426 236
imp 11427 7268
imp 9136 11428
all 11429
spec 241 17 1793
spec 11430 5 11431
spec 11425 1 11432
mp 132 11433 1793
mp 237 11434 1793
mp 37 1793 11435
intro 11436
mp 11392 11422 11437
intro 11438
dne 11439
intro 11440
gen 11441
gen 11442
gen 11443
mp 245 11391 11444
intro 11445
* 1 6
= 11447 0
= 142 143
= 1 8809
refl 7806
law 11451
subst 11450 7806 127 7808 11452
subst 11449 0 1 3165 11453
subst 2625 128 17 1793 11454
intro 11455
= 11328 0
+ 3083 1
= 11458 0
imp 11459 206
spec 233 64 1793
spec 11460 1 11461
+ 3083 5
= 11463 1
* 5 183
= 1 11465
mulS 1 5
law 11467
refl 11447
law 11469
subst 11466 11447 11328 11468 11470
subst 11464 11447 0 1793 11471
mp 11457 11462 11472
mp 206 11456 11473
intro 11474
+ 11414 11447
+ 11414 0
= 11476 11477
+ 1 11465
= 11479 2891
= 11465 0
imp 11480 11481
* 17 258
+ 1 11483
= 11484 13
= 11483 5
imp 11485 11486
all 11487
spec 46 11447 1793
spec 11488 0 11489
spec 11482 11414 11490
* 142 183
+ 11492 11465
= 11493 1
* 128 6
* 8560 183
= 11496 1
* 17 6
* 127 183
= 11499 1
+ 11492 0
= 1 11501
add0 11414
law 11503
refl 11477
law 11505
subst 11502 11477 11414 11504 11506
= 1 11492
refl 11414
law 11509
subst 11508 11414 11498 1793 11510
subst 11500 11414 11477 11507 11511
= 11496 6193
refl 11495
law 11514
subst 11513 128 17 1793 11515
subst 11497 11498 11477 11512 11516
+ 3644 127
+ 64 11518
+ 1 11519
= 1 11496
* 7997 2048
* 8335 6098
= 11523 1
+ 1 64
+ 11525 11518
+ 5 3083
+ 11527 1
+ 5 11458
= 11528 11529
spec 22 64 2956
spec 11530 11518 11531
* 1 2048
* 127 2048
+ 11533 11534
* 5 6098
* 142 6098
+ 11536 11537
= 11538 1
+ 11525 11534
+ 11527 11537
= 11541 11528
= 11537 1
+ 127 3644
spec 5002 3644 5003
+ 9186 163
+ 3443 161
= 11547 1
+ 127 163
+ 142 161
= 11550 143
refl 11549
law 11552
subst 11551 163 3644 3955 11553
+ 1 161
= 11547 11555
spec 53 127 1793
refl 11546
law 11558
subst 11556 9186 127 11557 11559
subst 11548 11549 11544 11554 11560
* 142 246
+ 3443 474
= 11562 11563
* 501 8
+ 592 595
= 11565 11566
all 11567
spec 74 127 1793
spec 11568 51 11569
spec 11564 5 11570
subst 11543 11546 11544 11561 11571
subst 11543 11544 11518 11545 11572
refl 11540
law 11574
subst 11542 11534 11518 11573 11575
+ 1 11537
= 11538 11577
= 11536 1
+ 52 64
+ 2995 3083
+ 1 3083
= 11581 11582
refl 11580
law 11584
subst 11583 52 1 3001 11585
spec 3013 5 3015
subst 11579 11580 11525 11586 11587
refl 11535
law 11589
subst 11578 11533 11525 11588 11590
subst 11539 11540 11526 11576 11591
* 8335 1
+ 59 474
= 11593 11594
spec 80 1 1793
spec 79 127 11596
spec 11595 2048 11597
subst 11524 11535 11526 11592 11598
subst 11524 11526 11520 11532 11599
* 7997 6
* 8335 183
= 11602 11593
refl 11601
law 11604
subst 11603 6 2048 6189 11605
spec 5002 1 5003
subst 11513 128 7997 11607 11515
subst 11497 11601 11522 11606 11608
subst 11497 11522 11520 11600 11609
subst 11521 11495 11520 11610 11515
+ 11518 11525
+ 1401 142
+ 11613 11527
= 11614 1
+ 64 127
+ 1 11616
+ 3644 11617
+ 3083 142
+ 5 11619
+ 1401 11620
= 11621 1
+ 3644 11616
+ 1 11623
+ 1401 11619
+ 5 11625
= 11626 8
+ 1401 11458
+ 1401 1
+ 3083 11629
= 11628 11630
+ 3602 8
+ 3602 1
+ 5 11633
= 11632 11634
all 11635
spec 34 3644 1793
spec 11636 64 11637
spec 11631 127 11638
refl 11624
law 11640
subst 11627 11623 11519 11639 11641
+ 1401 8
+ 5 11629
= 11643 11644
spec 11636 1 11637
spec 11645 11616 11646
subst 11622 11624 11520 11642 11647
+ 127 11525
+ 3644 11649
+ 142 11527
+ 1401 11651
= 11652 11629
= 11651 1
+ 127 64
+ 1 11655
+ 142 3083
+ 5 11657
= 11658 8
spec 5002 64 5003
refl 11656
law 11661
subst 11659 11655 11616 11660 11662
+ 501 8
+ 5 5126
= 11664 11665
all 11666
spec 34 127 1793
spec 11667 1 11668
spec 8946 64 11669
subst 11654 11656 11617 11663 11670
refl 11650
law 11672
subst 11653 11649 11617 11671 11673
+ 11613 1
+ 1401 143
= 11675 11676
+ 3602 5
+ 11678 1
= 11679 11632
all 11680
spec 23 3644 1793
spec 11681 127 11682
spec 11677 11525 11683
subst 11615 11650 11618 11674 11684
subst 11615 11618 11520 11648 11685
+ 11518 11447
+ 11613 11465
= 11688 11675
= 11465 1
= 11465 59
subst 11691 6 2048 6189 11470
subst 11690 11533 11525 11588 11692
refl 11687
law 11694
subst 11689 11447 11525 11693 11695
= 11493 11479
= 11492 1
= 11492 474
subst 11699 6 2048 6189 11510
subst 11698 11534 11518 11573 11700
refl 11476
law 11702
subst 11697 11414 11518 11701 11703
subst 11494 11687 11612 11696 11704
subst 11494 11612 11520 11686 11705
subst 11494 11520 11495 11611 11706
subst 11494 11495 11477 11517 11707
mp 11478 11491 11708
mp 11448 11475 11709
mp 7193 1793 11710
intro 11711
gen 11712
mp 131 1793 11713
intro 11714
dne 11715
intro 11716
intro 11717
gen 11718
gen 11719
gen 11720
mp 242 11446 11721
intro 11722
+ 5 208
= 11724 0
= 208 0
imp 11725 11726
imp 232 11727
all 11728
= 2891 0
imp 11730 7105
ind 232
mp 11731 11732 7154
= 9 0
nz 8
law 11735
s 18
= 11737 1
+ 17 6
= 1 11739
addS 5 1
law 11741
refl 11724
law 11743
subst 11740 11724 9 11742 11744
subst 11738 11724 0 1793 11745
mp 11734 11736 11746
intro 11747
dne 11748
intro 11749
intro 11750
gen 11751
mp 11729 11733 11752
gen 11753
mp 234 11723 11754
intro 11755
spec 8366 1 8367
spec 4267 5 11757
imp 544 4265
imp 136 11759
spec 225 5 1793
spec 11760 1 11761
mp 123 11762 1793
mp 202 11763 1793
mp 201 11758 11764
mp 219 11765 1793
mp 8430 8431 11766
intro 11767
dne 11768
intro 11769
intro 11770
gen 11771
gen 11772
mp 230 11756 11773
intro 11774
= 500 127
imp 11776 89
all 11777
imp 11778 89
spec 11777 1 1793
+ 499 5
= 11781 1
= 1 148
refl 150
law 11784
subst 11783 150 17 1793 11785
subst 338 17 150 11786 10370
= 11781 143
+ 51 7997
+ 127 208
+ 142 6
= 1 11791
= 11791 1
+ 127 246
+ 142 2048
= 11795 1
+ 51 128
+ 51 8560
= 11798 246
refl 11797
law 11800
subst 11799 128 7997 11607 11801
+ 142 246
+ 51 143
= 11803 11804
spec 11667 51 11668
spec 11805 1 11806
subst 11796 11797 11789 11802 11807
= 11791 143
refl 11790
law 11810
subst 11809 208 246 10845 11811
subst 11793 11794 11789 11808 11812
subst 11792 11790 11789 11813 11811
+ 51 127
+ 11815 1
+ 51 142
+ 11817 5
= 11818 1
+ 11817 1
= 11820 11804
spec 2177 127 2178
spec 11821 1 11822
subst 11819 11797 11789 11802 11823
= 11781 13
= 499 1
spec 5002 51 5003
= 1 10788
= 10788 1
s 7806
s 8809
= 11831 208
refl 11830
law 11833
subst 11832 7806 127 7808 11834
addS 127 0
law 11836
subst 11829 11830 258 11835 11837
refl 10776
law 11839
subst 11828 10776 258 11838 11840
subst 11826 10776 11815 11827 11841
refl 522
law 11843
subst 11825 258 11815 11842 11844
subst 11782 11816 11789 11824 11845
subst 11782 11789 11790 11814 11846
subst 11788 208 5 11070 11847
subst 11782 150 17 11787 11848
mp 4258 11780 11849
intro 11850
mp 11779 1793 11851
intro 11852
gen 11853
mp 211 1827 11854
intro 11855
dne 11856
mp 4261 1793 11857
intro 11858
= 127 128
subst 11860 0 1 3165 8687
subst 8674 25 5 1793 11861
mp 37 1793 11862
intro 11863
dne 11864
mp 4261 1793 11865
intro 11866
mp 207 11859 11867
intro 11868
dne 11869
mp 4261 1793 11870
intro 11871
gen 11872
mp 122 1793 11873
intro 11874
dne 11875
intro 11876
intro 11877
gen 11878
gen 11879
mp 226 11775 11880
intro 11881
imp 201 89
= 8 183
imp 11884 89
all 11885
imp 11886 89
imp 11883 11887
all 11888
imp 221 11889
all 11890
imp 112 89
imp 11892 431
all 11893
ind 221
mp 112 1793 5475
intro 11896
dne 11897
intro 11898
gen 11899
mp 11894 11895 11900
= 8 499
imp 11902 89
all 11903
imp 11904 89
spec 190 1 1793
spec 189 17 11906
spec 11409 1 1793
imp 4255 9627
spec 190 17 1793
spec 11909 1 11910
mp 136 11911 1793
subst 2599 208 5 11070 11912
mp 4261 1793 11913
intro 11914
mp 8466 11908 11915
mp 3125 11907 11916
subst 11905 208 5 11070 11917
mp 4157 1793 11918
intro 11919
gen 11920
mp 211 1827 11921
intro 11922
dne 11923
mp 11887 1793 11924
intro 11925
= 8 258
imp 11927 89
all 11928
imp 11929 89
spec 112 6 1793
subst 11930 0 1 3165 11931
mp 11887 1793 11932
intro 11933
mp 207 11926 11934
intro 11935
dne 11936
intro 11937
gen 11938
intro 11939
gen 11940
mp 11891 11901 11941
mp 222 11882 11942
intro 11943
imp 11726 89
= 6 208
imp 11946 89
all 11947
imp 11948 89
imp 11945 11949
imp 213 11950
all 11951
imp 7105 89
= 0 208
imp 11954 89
all 11955
imp 11956 89
imp 11953 11957
ind 213
mp 7105 1793 4293
intro 11960
dne 11961
intro 11962
mp 11958 11959 11963
= 208 208
spec 11947 1 1793
refl 208
law 11967
mp 11965 11966 11968
intro 11969
intro 11970
intro 11971
gen 11972
mp 11952 11964 11973
mp 214 11944 11974
intro 11975
mp 201 11758 1793
spec 125 1 1793
spec 124 5 11978
mp 386 11979 7778
mp 219 11977 11980
mp 8430 8431 11981
intro 11982
intro 11983
gen 11984
gen 11985
mp 205 11976 11986
intro 11987
nz 1
law 11989
= 11724 6173
+ 1 6
= 11992 2891
= 6 0
imp 11993 11994
+ 1 183
= 11996 13
= 183 5
imp 11997 11998
all 11999
spec 46 208 1793
spec 12000 0 12001
spec 11995 5 12002
= 11739 1
+ 183 5
= 12005 1
subst 12006 5 6173 8780 1793
+ 51 13
= 1 12005
+ 6098 5
= 12010 1
+ 51 18
= 12012 246
refl 2175
law 12014
subst 12013 8 13 10351 12015
spec 6122 1 6123
subst 12011 2175 12008 12016 12017
= 12005 13
refl 7
law 12020
subst 12019 6 2048 6189 12021
subst 12006 2174 12008 12018 12022
subst 12009 7 12008 12023 12021
+ 17 2048
= 12025 1
spec 6111 1 6116
subst 12026 2175 12008 12016 12027
= 11739 25
subst 12029 208 246 10845 11744
subst 12004 2939 12008 12028 12030
subst 12004 12008 7 12024 12031
subst 12004 7 6173 12007 12032
mp 11991 12003 12033
mp 11726 11990 12034
mp 89 1793 12035
intro 12036
gen 12037
mp 194 1793 12038
intro 12039
dne 12040
intro 12041
gen 12042
mp 197 11988 12043
intro 12044
spec 9657 1 1793
+ 258 5
= 12047 208
subst 358 5 25 8660 2930
= 12047 1
+ 51 42
s 25
s 150
= 1 12053
= 12053 1
+ 42 51
+ 653 51
= 12057 1
+ 1 6098
spec 2940 17 2942
+ 1 6170
+ 5 10776
= 12062 8
spec 7998 51 7999
refl 12061
law 12065
subst 12063 6170 6098 12064 12066
= 8432 6112
spec 22 17 2956
spec 12068 51 12069
subst 12058 12061 12059 12067 12070
subst 12058 12059 12051 12060 12071
s 42
= 1 12057
+ 42 0
s 12075
+ 653 0
s 12077
= 12078 208
add0 42
law 12080
refl 12076
law 12082
subst 12079 12075 42 12081 12083
addS 42 0
law 12085
subst 12058 12076 12073 12084 12086
refl 12056
law 12088
subst 12074 12056 12073 12087 12089
= 12053 208
refl 12052
law 12092
subst 12091 25 42 8000 12093
subst 12055 12073 12056 12090 12094
subst 12055 12056 12051 12072 12095
subst 12054 12052 12051 12096 12093
+ 11815 5
= 12098 1
+ 51 150
= 12100 246
refl 6110
law 12102
subst 12101 25 42 8000 12103
= 11816 11797
spec 2177 17 2178
spec 12105 1 12106
subst 12099 6110 12051 12104 12107
= 12047 13
= 258 1
= 1 10776
= 10776 1
= 11830 208
refl 6176
law 12114
subst 12113 6175 17 7798 12115
addS 17 0
law 12117
subst 12112 6176 183 12116 12118
refl 6170
law 12120
subst 12111 6170 183 12119 12121
subst 12110 6170 6098 12064 12122
refl 184
law 12124
subst 12109 183 6098 12123 12125
subst 12050 6121 12051 12108 12126
subst 12050 12051 12052 12097 12127
subst 12048 25 5 12049 12128
mp 185 12046 12129
intro 12130
mp 9659 1793 12131
intro 12132
gen 12133
mp 122 1793 12134
intro 12135
dne 12136
intro 12137
gen 12138
gen 12139
mp 191 12045 12140
intro 12141
spec 145 1 1793
+ 128 5
= 12144 18
= 8962 128
= 8560 127
imp 12146 12147
= 8572 8
= 8571 5
imp 12149 12150
all 12151
spec 40 128 1793
spec 12152 17 12153
spec 12148 5 12154
+ 8560 17
= 12156 1
+ 1 653
+ 148 5
= 1 12159
= 12159 1
+ 591 5
= 12162 1
+ 5 7997
spec 6114 1 6115
spec 32 127 12165
+ 17 8560
= 12167 25
refl 6112
law 12169
subst 12168 128 7997 11607 12170
+ 17 143
= 8441 12172
spec 2392 127 2393
spec 12173 1 12174
subst 12163 6112 12164 12171 12175
subst 12163 12164 12158 12166 12176
= 12159 13
refl 174
law 12179
subst 12178 150 653 8288 12180
subst 12161 8432 12158 12177 12181
subst 12160 174 12158 12182 12180
+ 7997 5
+ 8335 17
= 12185 1
+ 1 150
+ 5 148
= 12188 8
refl 12187
law 12190
subst 12189 150 653 8288 12191
+ 8335 1
= 12193 8945
spec 22 127 2956
spec 12194 5 12195
subst 12186 12187 12158 12192 12196
= 12156 42
refl 12144
law 12199
subst 12198 128 7997 11607 12200
subst 12157 12184 12158 12197 12201
subst 12157 12158 174 12183 12202
subst 12157 174 18 1793 12203
mp 12145 12155 12204
mp 129 12143 12205
intro 12206
mp 147 1793 12207
intro 12208
gen 12209
mp 177 1793 12210
intro 12211
dne 12212
intro 12213
gen 12214
gen 12215
gen 12216
mp 182 12142 12217
intro 12218
+ 3910 1
= 12220 161
imp 12221 89
all 12222
imp 12223 89
+ 5533 1
= 12225 3910
imp 12226 89
all 12227
imp 12228 89
+ 3644 474
+ 3910 12230
= 12231 161
spec 12227 12230 1793
+ 1401 64
+ 5533 12234
= 12235 3085
= 1 8585
refl 8573
law 12238
subst 12237 8573 142 1793 12239
subst 5897 142 8573 12240 9781
* 8585 5
+ 1401 12242
+ 5533 12243
* 8585 1
= 12244 12245
= 1 8560
refl 128
law 12248
subst 12247 128 17 1793 12249
subst 338 17 128 12250 10370
= 12244 1
+ 3644 3602
+ 3926 12253
+ 64 12254
* 8573 128
* 8585 8560
= 1 12257
= 12257 1
* 8342 7997
+ 17 758
* 12261 8335
= 12262 1
+ 64 3644
+ 3926 3602
+ 12264 12265
+ 3083 1401
+ 5136 3612
+ 12267 12268
= 12269 1
+ 3644 12265
+ 64 12271
+ 1401 12268
+ 3083 12273
= 12274 11458
+ 1401 8940
+ 5136 11629
= 12276 12277
spec 11636 3926 11637
spec 12278 3602 12279
refl 12272
law 12281
subst 12275 12271 12254 12280 12282
+ 12267 1
= 12284 11630
+ 1406 5
+ 12286 1
+ 1406 8
= 12287 12288
all 12289
spec 23 64 1793
spec 12290 3644 12291
spec 12285 12265 12292
subst 12270 12272 12255 12283 12293
* 5 7997
* 501 7997
+ 12295 12296
* 17 8335
* 758 8335
+ 12298 12299
= 12300 1
+ 12264 12296
+ 12267 12299
= 12303 12284
= 12299 1
+ 595 3910
+ 759 5533
= 12307 1
+ 3926 3910
+ 5136 5533
= 12310 8940
spec 8971 127 8972
refl 12309
law 12313
subst 12311 3910 3602 12312 12314
+ 1 5533
= 12307 12316
refl 12306
law 12318
subst 12317 595 3926 8973 12319
subst 12308 12309 12265 12315 12320
* 758 8
+ 759 761
= 12322 12323
spec 10639 1 10640
spec 12324 127 12325
subst 12305 12306 12265 12321 12326
refl 12302
law 12328
subst 12304 12296 12265 12327 12329
+ 1 12299
= 12300 12331
= 12298 1
+ 59 3644
+ 69 1401
+ 1 1401
= 12335 12336
= 70 2147
spec 66 5 1793
spec 12338 1 12339
refl 12334
law 12341
subst 12337 59 64 12340 12342
* 127 8
+ 163 340
= 12344 12345
all 12346
spec 74 5 1793
spec 12347 1 12348
spec 72 127 12349
subst 12333 12334 12264 12343 12350
refl 12297
law 12352
subst 12332 12295 12264 12351 12353
subst 12301 12302 12266 12330 12354
* 12261 1
+ 70 761
= 12356 12357
* 150 1
+ 340 59
= 12359 12360
all 12361
spec 80 5 1793
spec 12362 501 12363
spec 12358 7997 12364
subst 12263 12297 12266 12355 12365
subst 12263 12266 12255 12294 12366
* 8342 128
* 12261 8560
= 12369 12356
refl 12368
law 12371
subst 12370 128 7997 11607 12372
* 1 8560
= 12257 12374
spec 8069 5 8070
refl 12256
law 12377
subst 12375 8573 8342 12376 12378
subst 12259 12368 12260 12373 12379
subst 12259 12260 12255 12367 12380
subst 12258 12256 12255 12381 12378
+ 3926 3644
+ 64 12383
+ 3602 12384
+ 5136 1401
+ 3083 12386
+ 3612 12387
= 12388 1
+ 3602 12383
+ 64 12390
+ 3612 12386
+ 3083 12392
= 12393 11458
= 12392 1
+ 3602 3644
+ 3926 12396
+ 3612 1401
+ 5136 12398
= 12399 8940
+ 3612 1
+ 1 3612
= 12401 12402
spec 15 3602 1793
spec 12403 3644 12404
refl 12397
law 12406
subst 12400 12396 12253 12405 12407
+ 3612 8940
+ 5136 12401
= 12409 12410
+ 3720 8
+ 3720 1
+ 5 12413
= 12412 12414
all 12415
spec 34 3602 1793
spec 12416 3926 12417
spec 12411 3644 12418
subst 12395 12397 12254 12408 12419
refl 12391
law 12421
subst 12394 12390 12254 12420 12422
+ 3612 11458
+ 3083 12401
= 12424 12425
spec 12416 64 12417
spec 12426 12383 12427
subst 12389 12391 12255 12423 12428
* 8573 1
+ 3644 12430
+ 3602 12431
+ 3612 12243
= 12433 12401
= 12243 1
+ 64 3926
+ 3644 12436
+ 3083 5136
+ 1401 12438
= 12439 1
+ 3644 3926
+ 64 12441
+ 1401 5136
+ 3083 12443
= 12444 11458
= 11629 12336
spec 15 3644 1793
spec 12446 3926 12447
refl 12442
law 12449
subst 12445 12441 12383 12448 12450
spec 11631 3926 11638
subst 12440 12442 12384 12451 12452
= 12243 11629
= 12242 1
* 8342 1
* 12261 5
= 12457 1
+ 59 595
+ 69 759
= 12460 1
+ 64 595
+ 3083 759
= 12463 11458
refl 12462
law 12465
subst 12464 595 3926 8973 12466
= 12460 10608
refl 12459
law 12469
subst 12468 59 64 12340 12470
subst 12461 12462 12436 12467 12471
spec 12358 1 12364
subst 12458 12459 12436 12472 12473
= 12242 64
refl 12430
law 12476
subst 12475 8573 8342 12376 12477
subst 12455 12456 12436 12474 12478
refl 12431
law 12480
subst 12454 12430 12436 12479 12481
subst 12435 12437 12384 12453 12482
refl 12432
law 12484
subst 12434 12431 12384 12483 12485
+ 1 12243
= 12244 12487
+ 3910 12431
refl 12489
law 12490
subst 12488 3910 3602 12312 12491
subst 12252 12432 12385 12486 12492
subst 12252 12385 12255 12429 12493
subst 12252 12255 12256 12382 12494
subst 12246 128 17 12251 12495
subst 12236 8573 142 12241 12496
mp 12232 12233 12497
intro 12498
mp 12229 1793 12499
intro 12500
gen 12501
mp 131 1793 12502
intro 12503
dne 12504
mp 12224 1793 12505
intro 12506
gen 12507
mp 146 1793 12508
intro 12509
dne 12510
intro 12511
intro 12512
gen 12513
gen 12514
gen 12515
gen 12516
mp 173 12219 12517
intro 12518
+ 501 127
+ 12520 1
= 12521 148
imp 12522 89
all 12523
imp 12524 89
+ 758 142
+ 12526 1
= 12527 12520
imp 12528 89
all 12529
imp 12530 89
+ 12520 8
= 12532 148
spec 12529 8 1793
+ 12526 18
= 12535 7997
= 12535 8586
= 12535 1
+ 5 8897
+ 1 12539
+ 8573 128
+ 8585 8560
= 1 12542
= 12542 1
+ 8342 7997
+ 12261 8335
= 12546 1
+ 1 8897
+ 5 12548
spec 32 8897 12165
+ 501 7997
+ 5 12551
+ 758 8335
+ 17 12553
= 12554 25
= 12553 1
+ 1 12520
+ 5 12526
= 12558 8
spec 8069 127 8070
refl 12557
law 12561
subst 12559 12520 8897 12560 12562
+ 1062 8
+ 5 8198
= 12564 12565
all 12566
spec 34 501 1793
spec 12567 1 12568
spec 7954 127 12569
subst 12556 12557 12548 12563 12570
refl 12552
law 12572
subst 12555 12551 12548 12571 12573
+ 12261 1
+ 17 7952
= 12575 12576
spec 2392 501 2393
spec 12577 7997 12578
subst 12547 12552 12549 12574 12579
subst 12547 12549 12540 12550 12580
+ 8342 128
+ 12261 8560
= 12583 12575
refl 12582
law 12585
subst 12584 128 7997 11607 12586
+ 1 8560
= 12542 12588
refl 12541
law 12590
subst 12589 8573 8342 12376 12591
subst 12544 12582 12545 12587 12592
subst 12544 12545 12540 12581 12593
subst 12543 12541 12540 12594 12591
+ 8897 13
+ 8907 8408
= 12597 1
+ 1 8342
+ 127 12599
+ 5 12261
+ 142 12601
= 12602 1
+ 127 8342
+ 1 12604
+ 142 12261
+ 5 12606
= 12607 8
+ 142 25
= 12609 12172
spec 11667 5 11668
spec 12610 501 12611
refl 12605
law 12613
subst 12608 12604 12539 12612 12614
spec 8946 8342 11669
subst 12603 12605 12540 12615 12616
+ 501 13
+ 127 12618
+ 758 8408
+ 142 12620
= 12621 143
= 12620 1
+ 1 8573
+ 5 8585
= 12625 8
refl 12624
law 12627
subst 12626 8573 8342 12376 12628
spec 7954 5 12569
subst 12623 12624 12599 12629 12630
refl 12619
law 12632
subst 12622 12618 12599 12631 12633
+ 8907 1
+ 142 7952
= 12635 12636
= 10394 11664
all 12638
spec 23 127 1793
spec 12639 501 12640
spec 12637 13 12641
subst 12598 12619 12600 12634 12642
subst 12598 12600 12540 12617 12643
+ 8897 8
+ 8907 18
= 12646 12635
refl 12645
law 12648
subst 12647 8 13 10351 12649
+ 1 18
= 12535 12651
refl 12532
law 12653
subst 12652 12520 8897 12560 12654
subst 12538 12645 12596 12650 12655
subst 12538 12596 12540 12644 12656
subst 12538 12540 12541 12595 12657
subst 12537 128 17 12251 12658
subst 12536 8573 142 12241 12659
mp 12533 12534 12660
intro 12661
mp 12531 1793 12662
intro 12663
gen 12664
mp 131 1793 12665
intro 12666
dne 12667
mp 12525 1793 12668
intro 12669
gen 12670
mp 146 1793 12671
intro 12672
dne 12673
intro 12674
intro 12675
gen 12676
gen 12677
gen 12678
gen 12679
mp 160 12519 12680
intro 12681
= 8944 17
spec 9225 8 1793
+ 501 18
= 12685 1
= 12685 13
= 1 8571
refl 8560
law 12689
subst 12688 8560 127 1793 12690
refl 127
law 12692
subst 4583 127 8560 12691 12693
+ 1 8335
+ 8571 5
= 1 12696
= 12696 1
+ 8453 5
= 12699 1
+ 5 5001
spec 32 142 12165
+ 17 8573
= 12703 25
spec 5128 1 5129
refl 8945
law 12706
subst 12704 143 5001 12705 12707
+ 17 5126
= 8454 12709
spec 2392 142 2393
spec 12710 1 12711
subst 12700 8945 12701 12708 12712
subst 12700 12701 12695 12702 12713
= 12696 13
spec 5128 5 5129
refl 8962
law 12717
subst 12715 8560 8335 12716 12718
subst 12698 12193 12695 12714 12719
subst 12697 8962 12695 12720 12718
+ 142 13
+ 501 8408
= 12723 1
+ 5 8571
= 12725 8
refl 12588
law 12727
subst 12726 8560 8335 12716 12728
spec 7955 1 7956
spec 11666 5 12730
subst 12724 12588 12695 12729 12731
= 12685 5126
refl 8944
law 12734
subst 12733 8 13 10351 12735
subst 12686 12722 12695 12732 12736
subst 12686 12695 8962 12721 12737
subst 12687 8560 127 12694 12738
subst 12686 128 17 12251 12739
mp 12683 12684 12740
intro 12741
mp 9227 1793 12742
intro 12743
gen 12744
mp 131 1793 12745
intro 12746
dne 12747
mp 8496 1793 12748
intro 12749
gen 12750
mp 131 1793 12751
intro 12752
dne 12753
intro 12754
intro 12755
gen 12756
gen 12757
gen 12758
mp 141 12682 12759
intro 12760
= 6173 1
spec 121 0 1793
= 6175 1
subst 12764 5 1 1793 6179
mp 12762 12763 12765
intro 12766
intro 12767
gen 12768
gen 12769
mp 126 12761 12770
intro 12771
= 2702 208
spec 115 51 1793
= 1 6
subst 12775 208 246 10845 11968
subst 10833 246 208 12776 2949
mp 12773 12774 12777
intro 12778
gen 12779
mp 118 12772 12780
intro 12781
spec 110 1 1793
mp 3 12783 9465
intro 12784
gen 12785
mp 113 12782 12786
intro 12787
= 2891 1
spec 105 0 1793
mp 12789 12790 10837
intro 12791
gen 12792
mp 108 12788 12793
intro 12794
= 5497 0
spec 100 0 1793
mul0 1
law 12798
mp 12796 12797 12799
intro 12800
gen 12801
mp 103 12795 12802
intro 12803
spec 95 1 1793
mp 56 12805 2967
intro 12806
gen 12807
mp 98 12804 12808
intro 12809
spec 90 51 1793
mp 53 12811 3001
intro 12812
gen 12813
mp 93 12810 12814
intro 12815
* 69 208
* 17 236
= 12817 12818
imp 84 12819
all 12820
* 59 0
* 5 5497
= 12822 12823
ind 84
* 69 0
= 12826 1
= 7161 70
= 1 7157
refl 5497
law 12830
subst 12829 5497 0 12799 12831
refl 7157
law 12833
subst 12828 0 5497 12832 12834
= 1 7161
subst 12836 7157 0 7166 12834
subst 4284 7157 12823 12835 12837
mul0 59
law 12839
subst 12827 0 12823 12838 12840
mp 12824 12825 12841
* 306 6
= 12843 1
+ 82 69
* 306 5
+ 12846 306
= 12847 1
+ 83 69
* 127 69
+ 12850 306
= 12851 1
+ 59 5
* 17 12853
+ 69 17
* 127 12855
= 12856 340
= 1 11498
mulS 5 1
law 12859
refl 236
law 12861
subst 12858 236 12853 12860 12862
refl 12854
law 12864
subst 12857 12853 236 12863 12865
= 1 12856
* 127 281
+ 12850 340
= 12868 12869
* 142 8
+ 472 474
= 12871 12872
all 12873
spec 74 17 1793
spec 12874 59 12875
spec 12870 5 12876
subst 12867 12854 12849 12877 12865
subst 12852 12854 12818 12866 12878
+ 1 306
= 12847 12880
refl 12845
law 12882
subst 12881 82 83 1793 12883
subst 12848 12849 12818 12879 12884
mulS 69 1
law 12886
subst 12844 12845 12818 12885 12887
intro 12888
gen 12889
mp 12821 12842 12890
gen 12891
gen 12892
mp 87 12816 12893
intro 12894
* 626 5
= 12896 1
* 1 18
* 5 626
= 12899 1
+ 2147 64
+ 3644 3083
= 12902 1
+ 70 64
+ 163 3083
= 12905 9114
spec 66 1 1793
spec 65 5 12907
refl 12904
law 12909
subst 12906 64 59 12908 12910
= 12902 11582
spec 65 17 12907
refl 12901
law 12914
subst 12912 2147 70 12913 12915
subst 12903 12904 77 12911 12916
* 5 128
+ 3644 59
= 12918 12919
spec 73 17 3014
spec 12920 5 12921
subst 12900 12901 77 12917 12922
* 626 1
* 1 626
= 12924 12925
spec 66 18 1793
spec 12926 1 12927
subst 12897 12898 77 12923 12928
gen 12929
gen 12930
gen 12931
mp 81 12895 12932
intro 12933
* 17 11724
+ 69 235
= 12935 12936
imp 72 12937
all 12938
* 5 2891
+ 59 7157
= 12940 12941
ind 72
* 17 6173
= 12944 1
= 69 1
+ 59 0
+ 69 0
= 12948 281
refl 12947
law 12950
subst 12949 0 7157 12837 12951
= 1 12948
add0 59
law 12954
subst 12953 12947 59 12955 12951
subst 12946 12947 12941 12952 12956
= 12944 70
refl 12940
law 12959
subst 12958 2891 1 10837 12960
subst 12945 59 12941 12957 12961
mp 12942 12943 12962
* 127 11739
= 12964 1
* 17 9
* 127 11737
= 12967 1
+ 68 17
* 127 18
+ 12970 127
= 12971 1
+ 71 17
+ 306 163
+ 12974 127
= 12975 1
+ 70 17
+ 69 12977
+ 163 127
+ 306 12979
= 12980 307
mulS 17 1
law 12982
subst 11415 235 12977 12983 11417
refl 12978
law 12985
subst 12981 12977 235 12984 12986
+ 12974 1
+ 306 9114
= 12988 12989
+ 3073 1
+ 527 8
= 12991 12992
all 12993
spec 23 69 1793
spec 12994 70 12995
spec 12990 17 12996
subst 12976 12978 12936 12987 12997
= 12971 7997
refl 12969
law 13000
subst 12999 68 71 1793 13001
subst 12972 12973 12936 12998 13002
mulS 17 8
law 13004
subst 12968 12969 12936 13003 13005
= 12964 340
refl 12935
law 13008
subst 13007 11724 9 11742 13009
subst 12965 12966 12936 13006 13010
intro 13011
gen 13012
mp 12939 12963 13013
gen 13014
gen 13015
mp 75 12934 13016
intro 13017
* 208 5
= 236 13019
imp 65 13020
all 13021
= 5497 48
ind 65
= 7157 1
subst 3184 48 0 3183 3186
subst 13025 0 48 13026 12799
mp 13023 13024 13027
= 11498 1
= 12855 1
+ 64 5
* 6 17
= 1 13032
spec 62 1 1793
spec 61 5 13034
refl 13019
law 13036
subst 13033 13019 13031 13035 13037
= 12855 42
refl 12853
law 13040
subst 13039 59 64 1793 13041
subst 13030 13031 13019 13038 13042
subst 13029 12853 13019 13043 12860
intro 13044
gen 13045
mp 13022 13028 13046
gen 13047
mp 67 13018 13048
intro 13049
* 6 208
+ 236 208
= 13051 13052
imp 61 13053
all 13054
+ 5497 0
= 11204 13056
ind 61
= 11208 1
= 1 7158
add0 5497
law 13061
refl 13056
law 13063
subst 13060 13056 5497 13062 13064
subst 4284 5497 13056 13065 12832
subst 13059 0 13056 13066 11212
mp 13057 13058 13067
* 183 6
= 13069 1
+ 9672 183
= 13071 1
+ 60 6
+ 69 5
+ 13074 183
= 13075 1
+ 60 5
s 13077
+ 13074 17
s 13079
= 13080 1
+ 12853 1
s 13082
+ 12855 5
s 13084
= 13085 1
+ 12853 208
+ 12855 6
= 13088 11992
refl 13087
law 13090
subst 13089 12853 236 12863 13091
= 1 13088
addS 12853 1
law 13094
subst 13093 13087 13083 13095 13091
subst 13086 13087 13052 13092 13096
= 13080 208
+ 13074 1
+ 281 5
= 13099 13100
+ 9463 1
+ 307 5
= 13102 13103
all 13104
spec 29 59 1793
spec 13105 1 13106
spec 13101 5 13107
refl 13078
law 13109
subst 13098 13077 13082 13108 13110
subst 13081 13083 13052 13097 13111
addS 60 5
law 13113
subst 13076 13078 13052 13112 13114
= 13071 11996
subst 13116 58 60 1793 11338
subst 13072 13073 13052 13115 13117
mulS 6 1
law 13119
subst 13070 11336 13052 13118 13120
intro 13121
gen 13122
mp 13055 13068 13123
gen 13124
mp 63 13050 13125
intro 13126
* 51 208
= 13128 208
imp 56 13129
all 13130
* 51 0
= 13132 0
ind 56
mul0 51
law 13135
mp 13133 13134 13136
* 51 6
= 13138 1
+ 55 51
+ 977 51
= 13141 1
+ 55 0
s 13143
+ 977 0
s 13145
= 13146 1
s 55
= 978 208
refl 13148
law 13150
subst 13149 55 1 1793 13151
= 13146 208
add0 55
law 13154
refl 13144
law 13156
subst 13153 13143 55 13155 13157
subst 13147 13148 208 13152 13158
addS 55 0
law 13160
subst 13142 13144 208 13159 13161
mulS 51 1
law 13163
subst 13139 13140 208 13162 13164
intro 13165
gen 13166
mp 13131 13137 13167
mp 57 13127 13168
intro 13169
= 2995 1
+ 5497 1
+ 7157 5
= 13173 1
= 13173 13
refl 13172
law 13176
subst 13175 5497 0 12799 13177
subst 13174 2 1 9465 13178
mulS 1 0
law 13180
subst 13171 13172 1 13179 13181
gen 13182
mp 54 13170 13183
intro 13184
* 0 208
= 13186 0
imp 49 13187
all 13188
* 0 0
= 13190 0
ind 49
mul0 0
law 13193
mp 13191 13192 13194
* 0 6
= 13196 1
+ 48 0
+ 705 0
= 13199 1
add0 48
law 13201
subst 13200 48 0 1793 13202
mulS 0 1
law 13204
subst 13197 13198 0 13203 13205
intro 13206
gen 13207
mp 13189 13195 13208
mp 50 13185 13209
intro 13210
= 128 25
imp 13212 7193
= 143 8
imp 13214 7268
all 13215
spec 40 17 1793
spec 13216 5 13217
spec 13213 1 13218
= 653 1
spec 14 5 2948
subst 13220 13 8 13221 1793
subst 8667 42 8 13222 8000
mp 36 13219 13223
intro 13224
gen 13225
gen 13226
gen 13227
mp 47 13211 13228
intro 13229
+ 17 208
= 13231 11724
imp 13232 37
imp 38 13233
all 13234
= 6173 2891
imp 13236 119
ind 38
subst 12764 2891 1 10837 1793
subst 543 6173 1 13239 8780
intro 13240
mp 13237 13238 13241
= 12052 9
inj 25 8
law 13244
+ 127 6
= 13246 1
subst 13247 11724 9 11742 1793
= 1 13246
addS 17 1
law 13250
refl 13231
law 13252
subst 13249 13231 12052 13251 13253
subst 12055 13231 9 13248 13254
mp 13243 13245 13255
mp 36 1793 13256
intro 13257
intro 13258
gen 13259
mp 13235 13242 13260
gen 13261
gen 13262
mp 41 13230 13263
intro 13264
+ 127 18
= 13266 1
+ 626 5
= 13268 1
+ 8408 1
+ 17 128
= 643 13271
spec 2392 17 2393
spec 13272 1 13273
= 13268 13
refl 19
law 13276
subst 13275 18 8408 8413 13277
subst 13269 13270 31 13274 13278
= 1 13268
+ 626 1
+ 127 25
= 13281 13282
spec 8964 5 8965
spec 13283 1 13284
subst 13280 19 20 13285 13277
subst 13267 19 31 13279 13286
gen 13287
gen 13288
gen 13289
mp 35 13265 13290
intro 13291
+ 17 13
+ 150 17
= 1 13294
spec 8964 1 8965
spec 2391 5 13296
refl 26
law 13298
subst 13295 26 13293 13297 13299
= 13266 128
refl 20
law 13302
subst 13301 8 13 10351 13303
subst 13267 13293 26 13300 13304
subst 13269 20 26 13305 13285
gen 13306
gen 13307
gen 13308
mp 30 13292 13309
intro 13310
+ 18 208
+ 17 11724
= 13312 13313
imp 21 13314
all 13315
+ 8 0
+ 5 2891
= 13317 13318
ind 21
+ 18 0
= 13321 1
= 18 25
= 1 6173
refl 2891
law 13325
subst 13324 2891 1 10837 13326
subst 13323 1 2891 13327 8782
add0 8
law 13329
subst 13322 8 13318 13328 13330
mp 13319 13320 13331
+ 626 6
= 13333 1
s 19
s 13268
= 13336 1
s 20
s 13266
= 13339 1
+ 17 9
+ 127 11737
= 13342 128
refl 13341
law 13344
subst 13343 9 11724 11745 13345
= 1 13342
addS 17 8
law 13348
subst 13347 13341 13338 13349 13345
subst 13340 13341 13313 13346 13350
= 13336 208
refl 13335
law 13353
subst 13352 19 20 1793 13354
subst 13337 13338 13313 13351 13355
addS 18 1
law 13357
subst 13334 13335 13313 13356 13358
intro 13359
gen 13360
mp 13316 13332 13361
gen 13362
gen 13363
mp 24 13311 13364
intro 13365
+ 208 5
= 11724 13367
imp 14 13368
all 13369
= 2891 2
ind 14
= 1 2627
subst 13373 2 1 9465 2634
subst 12762 1 2 13374 10837
mp 13371 13372 13375
s 13
+ 6 17
= 1 13378
spec 11 1 1793
spec 10 5 13380
refl 13367
law 13382
subst 13379 13367 13377 13381 13383
= 11737 208
refl 9
law 13386
subst 13385 8 13 1793 13387
subst 11738 13377 13367 13384 13388
subst 12004 9 13367 13389 11742
intro 13390
gen 13391
mp 13370 13376 13392
gen 13393
mp 16 13366 13394
intro 13395
+ 6 208
s 11724
= 13397 13398
imp 10 13399
all 13400
+ 208 0
= 13402 10834
ind 10
+ 6 0
= 13405 1
subst 11946 1 2891 13327 11968
add0 208
law 13408
subst 13406 208 10834 13407 13409
mp 13403 13404 13410
+ 183 6
= 13412 1
s 7
s 12005
= 13415 1
s 9
s 11737
= 13418 208
refl 13417
law 13420
subst 13419 9 11724 11745 13421
= 13415 208
refl 13414
law 13424
subst 13423 7 9 1793 13425
subst 13416 13417 13398 13422 13426
addS 6 1
law 13428
subst 13413 13414 13398 13427 13429
intro 13430
gen 13431
mp 13401 13411 13432
gen 13433
mp 12 13396 13434
intro 13435
+ 0 208
= 13437 208
imp 3 13438
all 13439
= 2629 0
ind 3
mp 13441 13442 2631
+ 0 6
= 13444 1
s 2
s 2627
= 13447 208
refl 13446
law 13449
subst 13448 2 1 1793 13450
addS 0 1
law 13452
subst 13445 13446 208 13451 13453
intro 13454
gen 13455
mp 13440 13443 13456
mp 4 13436 13457"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))) → False)) → False) → False)) → False) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))) → False)) → False) → False)) → False) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4))))))) → (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))))))) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) → (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5))))))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7))))))) → False))))))))))))) :=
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
