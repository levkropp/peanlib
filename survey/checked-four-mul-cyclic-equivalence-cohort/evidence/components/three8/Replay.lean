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
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
s 8
s 9
s 10
s 11
v n4
s 13
* 12 14
= 3 15
bot
imp 16 17
all 18
imp 19 17
* 13 13
v n5
s 22
* 12 23
v n1
* 24 25
+ 21 26
* 24 2
+ 5 28
= 27 29
imp 30 17
all 31
imp 32 17
imp 33 17
all 34
imp 35 17
imp 36 17
imp 20 37
imp 38 17
imp 39 17
imp 20 40
imp 41 17
+ 13 26
= 43 29
imp 44 17
all 45
imp 46 17
imp 47 17
all 48
imp 49 17
imp 50 17
imp 51 17
imp 42 52
imp 53 17
v n2
s 55
+ 56 2
= 57 15
imp 58 17
all 59
imp 60 17
* 0 0
+ 62 26
= 63 29
imp 64 17
all 65
imp 66 17
imp 67 17
all 68
imp 69 17
imp 70 17
imp 61 71
imp 72 17
imp 73 17
imp 61 74
imp 75 17
+ 0 26
= 77 29
imp 78 17
all 79
imp 80 17
imp 81 17
all 82
imp 83 17
imp 84 17
imp 85 17
imp 76 86
imp 87 17
s 25
+ 89 2
= 90 15
imp 91 17
all 92
imp 93 17
* 55 55
+ 95 26
= 96 29
imp 97 17
all 98
imp 99 17
imp 100 17
all 101
imp 102 17
imp 103 17
imp 94 104
imp 105 17
imp 106 17
imp 94 107
imp 108 17
+ 55 26
= 110 29
imp 111 17
all 112
imp 113 17
imp 114 17
all 115
imp 116 17
imp 117 17
imp 118 17
imp 109 119
imp 120 17
+ 0 28
= 43 122
imp 123 17
all 124
imp 125 17
imp 126 17
all 127
imp 128 17
imp 129 17
+ 55 28
= 43 131
imp 132 17
all 133
imp 134 17
imp 135 17
all 136
imp 137 17
imp 138 17
= 77 131
imp 140 17
all 141
imp 142 17
imp 143 17
all 144
imp 145 17
imp 146 17
imp 147 17
imp 139 148
imp 149 17
imp 150 17
imp 130 151
imp 152 17
imp 153 17
imp 121 154
imp 155 17
imp 156 17
imp 88 157
imp 158 17
imp 159 17
imp 54 160
imp 161 17
imp 162 17
all 163
imp 164 17
imp 165 17
all 166
imp 167 17
imp 168 17
all 169
imp 170 17
all 171"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
= 25 69
imp 220 83
all 221
imp 222 83
imp 219 223
all 224
all 225
= 70 5
imp 227 83
all 228
imp 229 83
imp 191 107
imp 230 231
all 232
all 233
= 8 0
imp 235 83
all 236
imp 237 83
imp 238 190
all 239
* 111 1
= 241 17
imp 242 83
all 243
imp 244 83
= 241 18
imp 246 83
all 247
imp 248 83
= 241 5
imp 250 83
all 251
imp 252 83
imp 249 253
imp 245 254
all 255
all 256
all 257
imp 249 245
imp 253 259
all 260
all 261
all 262
+ 17 147
+ 0 241
= 264 265
imp 266 83
all 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 272 230
all 273
all 274
+ 17 126
v n5
* 277 5
+ 276 278
+ 17 111
* 277 1
+ 280 281
= 279 282
imp 283 83
all 284
imp 285 83
imp 286 83
all 287
imp 288 83
+ 126 278
+ 111 281
= 290 291
imp 292 83
all 293
imp 294 83
imp 295 83
all 296
imp 297 83
imp 289 298
all 299
all 300
all 301
all 302
* 126 5
+ 111 304
* 126 1
+ 17 306
= 305 307
imp 308 83
all 309
imp 310 83
imp 311 83
all 312
imp 313 83
+ 17 304
+ 111 306
= 315 316
imp 317 83
all 318
imp 319 83
imp 320 83
all 321
imp 322 83
imp 314 323
all 324
all 325
all 326
imp 298 289
all 328
all 329
all 330
all 331
imp 230 272
all 333
all 334
+ 111 17
+ 336 306
= 305 337
imp 338 83
all 339
imp 340 83
imp 341 83
all 342
imp 343 83
imp 344 253
imp 253 344
imp 346 83
imp 345 347
imp 348 83
all 349
all 350
all 351
+ 280 1
= 353 5
imp 354 83
all 355
imp 356 83
imp 185 357
imp 314 358
all 359
all 360
all 361
= 7 17
imp 363 83
all 364
imp 365 83
imp 199 366
all 367
all 368
+ 5 111
= 168 370
imp 371 83
all 372
imp 373 83
imp 374 107
imp 314 375
all 376
all 377
all 378
= 168 111
imp 380 83
all 381
imp 382 83
= 7 111
imp 384 83
all 385
imp 386 83
imp 387 103
imp 383 388
imp 314 389
all 390
all 391
all 392
imp 219 196
all 394
* 17 17
* 167 5
+ 396 397
* 167 1
+ 51 399
= 398 400
imp 401 83
all 402
imp 403 83
imp 404 83
all 405
imp 406 83
imp 219 407
all 408
s 111
+ 410 1
s 51
s 412
s 413
s 414
s 415
s 416
s 417
s 126
* 418 419
= 411 420
imp 421 83
all 422
imp 423 83
* 126 126
s 277
* 418 426
* 427 5
+ 425 428
* 427 1
+ 51 430
= 429 431
imp 432 83
all 433
imp 434 83
imp 435 83
all 436
imp 437 83
imp 438 83
imp 424 439
imp 440 83
imp 441 83
imp 424 442
imp 443 83
+ 126 428
= 445 431
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
imp 452 83
imp 453 83
imp 444 454
imp 455 83
= 168 420
imp 457 83
all 458
imp 459 83
* 111 111
+ 461 428
= 462 431
imp 463 83
all 464
imp 465 83
imp 466 83
all 467
imp 468 83
imp 469 83
imp 460 470
imp 471 83
imp 472 83
imp 460 473
imp 474 83
+ 111 428
= 476 431
imp 477 83
all 478
imp 479 83
imp 480 83
all 481
imp 482 83
imp 483 83
imp 484 83
imp 475 485
imp 486 83
= 7 420
imp 488 83
all 489
imp 490 83
+ 396 428
= 492 431
imp 493 83
all 494
imp 495 83
imp 496 83
all 497
imp 498 83
imp 499 83
imp 491 500
imp 501 83
imp 502 83
imp 491 503
imp 504 83
+ 17 428
= 506 431
imp 507 83
all 508
imp 509 83
imp 510 83
all 511
imp 512 83
imp 513 83
imp 514 83
imp 505 515
imp 516 83
+ 111 430
= 445 518
imp 519 83
all 520
imp 521 83
imp 522 83
all 523
imp 524 83
imp 525 83
+ 17 430
= 445 527
imp 528 83
all 529
imp 530 83
imp 531 83
all 532
imp 533 83
imp 534 83
= 476 527
imp 536 83
all 537
imp 538 83
imp 539 83
all 540
imp 541 83
imp 542 83
imp 543 83
imp 535 544
imp 545 83
imp 546 83
imp 526 547
imp 548 83
imp 549 83
imp 517 550
imp 551 83
imp 552 83
imp 487 553
imp 554 83
imp 555 83
imp 456 556
imp 557 83
imp 558 83
all 559
imp 560 83
imp 561 83
all 562
imp 563 83
imp 564 83
all 565
imp 566 83
all 567
hyp
intro 569
* 414 111
+ 571 415
s 572
+ 573 1
* 418 410
= 574 575
imp 576 83
all 577
imp 578 83
* 414 126
+ 580 415
* 581 581
* 420 5
+ 582 583
* 420 1
+ 51 585
= 584 586
imp 587 83
all 588
imp 589 83
imp 590 83
all 591
imp 592 83
imp 593 83
imp 579 594
imp 595 83
imp 596 83
imp 579 597
imp 598 83
+ 581 583
= 600 586
imp 601 83
all 602
imp 603 83
imp 604 83
all 605
imp 606 83
imp 607 83
imp 608 83
imp 599 609
imp 610 83
= 168 575
imp 612 83
all 613
imp 614 83
+ 461 583
= 616 586
imp 617 83
all 618
imp 619 83
imp 620 83
all 621
imp 622 83
imp 623 83
imp 615 624
imp 625 83
imp 626 83
imp 615 627
imp 628 83
+ 111 583
= 630 586
imp 631 83
all 632
imp 633 83
imp 634 83
all 635
imp 636 83
imp 637 83
imp 638 83
imp 629 639
imp 640 83
= 7 575
imp 642 83
all 643
imp 644 83
+ 396 583
= 646 586
imp 647 83
all 648
imp 649 83
imp 650 83
all 651
imp 652 83
imp 653 83
imp 645 654
imp 655 83
imp 656 83
imp 645 657
imp 658 83
+ 17 583
= 660 586
imp 661 83
all 662
imp 663 83
imp 664 83
all 665
imp 666 83
imp 667 83
imp 668 83
imp 659 669
imp 670 83
+ 111 585
= 600 672
imp 673 83
all 674
imp 675 83
imp 676 83
all 677
imp 678 83
imp 679 83
+ 17 585
= 600 681
imp 682 83
all 683
imp 684 83
imp 685 83
all 686
imp 687 83
imp 688 83
= 630 681
imp 690 83
all 691
imp 692 83
imp 693 83
all 694
imp 695 83
imp 696 83
imp 697 83
imp 689 698
imp 699 83
imp 700 83
imp 680 701
imp 702 83
imp 703 83
imp 671 704
imp 705 83
imp 706 83
imp 641 707
imp 708 83
imp 709 83
imp 611 710
imp 711 83
imp 712 83
all 713
imp 714 83
imp 715 83
all 716
imp 717 83
* 414 1
+ 719 415
spec 565 720 569
* 414 17
+ 722 415
s 723
+ 724 1
* 418 167
= 725 726
imp 727 83
all 728
imp 729 83
* 572 572
* 575 5
+ 731 732
* 575 1
+ 51 734
= 733 735
imp 736 83
all 737
imp 738 83
imp 739 83
all 740
imp 741 83
imp 742 83
imp 730 743
imp 744 83
imp 745 83
imp 730 746
imp 747 83
+ 572 732
= 749 735
imp 750 83
all 751
imp 752 83
imp 753 83
all 754
imp 755 83
imp 756 83
imp 757 83
imp 748 758
imp 759 83
* 418 17
+ 761 417
s 762
+ 763 1
= 764 726
imp 765 83
all 766
imp 767 83
* 418 111
+ 769 417
* 770 770
+ 771 732
= 772 735
imp 773 83
all 774
imp 775 83
imp 776 83
all 777
imp 778 83
imp 779 83
imp 768 780
imp 781 83
imp 782 83
imp 768 783
imp 784 83
+ 770 732
= 786 735
imp 787 83
all 788
imp 789 83
imp 790 83
all 791
imp 792 83
imp 793 83
imp 794 83
imp 785 795
imp 796 83
= 7 726
imp 798 83
all 799
imp 800 83
+ 396 732
= 802 735
imp 803 83
all 804
imp 805 83
imp 806 83
all 807
imp 808 83
imp 809 83
imp 801 810
imp 811 83
imp 812 83
imp 801 813
imp 814 83
+ 17 732
= 816 735
imp 817 83
all 818
imp 819 83
imp 820 83
all 821
imp 822 83
imp 823 83
imp 824 83
imp 815 825
imp 826 83
+ 770 734
= 749 828
imp 829 83
all 830
imp 831 83
imp 832 83
all 833
imp 834 83
imp 835 83
+ 17 734
= 749 837
imp 838 83
all 839
imp 840 83
imp 841 83
all 842
imp 843 83
imp 844 83
= 786 837
imp 846 83
all 847
imp 848 83
imp 849 83
all 850
imp 851 83
imp 852 83
imp 853 83
imp 845 854
imp 855 83
imp 856 83
imp 836 857
imp 858 83
imp 859 83
imp 827 860
imp 861 83
imp 862 83
imp 797 863
imp 864 83
imp 865 83
imp 760 866
imp 867 83
imp 868 83
all 869
imp 870 83
* 418 1
+ 872 417
spec 716 873 569
* 414 5
+ 875 415
s 876
+ 877 1
* 418 6
= 878 879
imp 880 83
all 881
imp 882 83
* 723 723
* 726 5
+ 884 885
* 726 1
+ 51 887
= 886 888
imp 889 83
all 890
imp 891 83
imp 892 83
all 893
imp 894 83
imp 895 83
imp 883 896
imp 897 83
imp 898 83
imp 883 899
imp 900 83
+ 723 885
= 902 888
imp 903 83
all 904
imp 905 83
imp 906 83
all 907
imp 908 83
imp 909 83
imp 910 83
imp 901 911
imp 912 83
* 418 5
+ 914 417
s 915
+ 916 1
= 917 879
imp 918 83
all 919
imp 920 83
* 762 762
+ 922 885
= 923 888
imp 924 83
all 925
imp 926 83
imp 927 83
all 928
imp 929 83
imp 930 83
imp 921 931
imp 932 83
imp 933 83
imp 921 934
imp 935 83
+ 762 885
= 937 888
imp 938 83
all 939
imp 940 83
imp 941 83
all 942
imp 943 83
imp 944 83
imp 945 83
imp 936 946
imp 947 83
+ 875 413
s 949
+ 950 1
= 951 879
imp 952 83
all 953
imp 954 83
+ 722 413
* 956 956
+ 957 885
= 958 888
imp 959 83
all 960
imp 961 83
imp 962 83
all 963
imp 964 83
imp 965 83
imp 955 966
imp 967 83
imp 968 83
imp 955 969
imp 970 83
+ 956 885
= 972 888
imp 973 83
all 974
imp 975 83
imp 976 83
all 977
imp 978 83
imp 979 83
imp 980 83
imp 971 981
imp 982 83
+ 762 887
= 902 984
imp 985 83
all 986
imp 987 83
imp 988 83
all 989
imp 990 83
imp 991 83
+ 956 887
= 902 993
imp 994 83
all 995
imp 996 83
imp 997 83
all 998
imp 999 83
imp 1000 83
= 937 993
imp 1002 83
all 1003
imp 1004 83
imp 1005 83
all 1006
imp 1007 83
imp 1008 83
imp 1009 83
imp 1001 1010
imp 1011 83
imp 1012 83
imp 992 1013
imp 1014 83
imp 1015 83
imp 983 1016
imp 1017 83
imp 1018 83
imp 948 1019
imp 1020 83
imp 1021 83
imp 913 1022
imp 1023 83
+ 719 413
spec 869 1025 569
s 720
+ 719 412
+ 1027 1028
* 418 192
= 1029 1030
spec 881 1028 569
+ 875 412
+ 877 1033
= 1034 1
+ 1 1
+ 1 1036
+ 1 1037
+ 1 1038
+ 1 1039
+ 1 1040
+ 1 1041
+ 51 1042
+ 51 1043
+ 51 1044
+ 51 1045
+ 51 1046
+ 51 1047
+ 51 1048
+ 51 1049
= 1 879
= 879 1
+ 51 51
+ 51 1053
+ 51 1054
+ 51 1055
+ 51 1056
+ 51 1057
+ 51 1058
* 1059 215
+ 51 5
* 1059 1061
= 1062 1
+ 51 1041
+ 51 1064
+ 51 1065
+ 51 1066
+ 51 1067
+ 51 1068
+ 51 1069
+ 215 1070
+ 5 5
+ 5 1072
+ 5 1073
+ 5 1074
+ 5 1075
+ 5 1076
+ 51 1077
+ 51 1078
+ 51 1079
+ 51 1080
+ 51 1081
+ 51 1082
+ 51 1083
+ 1061 1084
= 1085 1
+ 1 1070
+ 51 1087
+ 5 1084
+ 51 1089
= 1090 215
= 1089 1
+ 1 1069
+ 51 1093
+ 5 1083
+ 51 1095
= 1096 215
= 1095 1
+ 1 1068
+ 51 1099
+ 5 1082
+ 51 1101
= 1102 215
= 1101 1
+ 1 1067
+ 51 1105
+ 5 1081
+ 51 1107
= 1108 215
= 1107 1
+ 1 1066
+ 51 1111
+ 5 1080
+ 51 1113
= 1114 215
= 1113 1
+ 1 1065
+ 51 1117
+ 5 1079
+ 51 1119
= 1120 215
= 1119 1
+ 1 1064
+ 51 1123
+ 5 1078
+ 51 1125
= 1126 215
+ 5 215
+ 51 8
= 1128 1129
spec 34 1 569
spec 33 51 1131
spec 1130 1041 1132
refl 1124
law 1134
subst 1127 1123 1043 1133 1135
spec 1130 1064 1132
subst 1122 1124 1044 1136 1137
refl 1118
law 1139
subst 1121 1117 1044 1138 1140
spec 1130 1065 1132
subst 1116 1118 1045 1141 1142
refl 1112
law 1144
subst 1115 1111 1045 1143 1145
spec 1130 1066 1132
subst 1110 1112 1046 1146 1147
refl 1106
law 1149
subst 1109 1105 1046 1148 1150
spec 1130 1067 1132
subst 1104 1106 1047 1151 1152
refl 1100
law 1154
subst 1103 1099 1047 1153 1155
spec 1130 1068 1132
subst 1098 1100 1048 1156 1157
refl 1094
law 1159
subst 1097 1093 1048 1158 1160
spec 1130 1069 1132
subst 1092 1094 1049 1161 1162
refl 1088
law 1164
subst 1091 1087 1049 1163 1165
+ 1061 1
= 1167 1129
all 1168
spec 23 51 569
spec 1169 1 1170
spec 1168 1070 1171
subst 1086 1088 1050 1166 1172
* 51 215
* 1058 215
+ 1174 1175
* 51 1061
* 1058 1061
+ 1177 1178
= 1179 1
+ 215 1175
+ 1061 1178
= 1182 1167
= 1178 1
+ 51 1040
+ 51 1185
+ 51 1186
+ 51 1187
+ 51 1188
+ 51 1189
+ 215 1190
+ 51 1076
+ 51 1192
+ 51 1193
+ 51 1194
+ 51 1195
+ 51 1196
+ 1061 1197
= 1198 1
+ 1 1190
+ 51 1200
+ 5 1197
+ 51 1202
= 1203 215
= 1202 1
+ 1 1189
+ 51 1206
+ 5 1196
+ 51 1208
= 1209 215
= 1208 1
+ 1 1188
+ 51 1212
+ 5 1195
+ 51 1214
= 1215 215
= 1214 1
+ 1 1187
+ 51 1218
+ 5 1194
+ 51 1220
= 1221 215
= 1220 1
+ 1 1186
+ 51 1224
+ 5 1193
+ 51 1226
= 1227 215
= 1226 1
+ 1 1185
+ 51 1230
+ 5 1192
+ 51 1232
= 1233 215
spec 1130 1040 1132
refl 1231
law 1236
subst 1234 1230 1064 1235 1237
spec 1130 1185 1132
subst 1229 1231 1065 1238 1239
refl 1225
law 1241
subst 1228 1224 1065 1240 1242
spec 1130 1186 1132
subst 1223 1225 1066 1243 1244
refl 1219
law 1246
subst 1222 1218 1066 1245 1247
spec 1130 1187 1132
subst 1217 1219 1067 1248 1249
refl 1213
law 1251
subst 1216 1212 1067 1250 1252
spec 1130 1188 1132
subst 1211 1213 1068 1253 1254
refl 1207
law 1256
subst 1210 1206 1068 1255 1257
spec 1130 1189 1132
subst 1205 1207 1069 1258 1259
refl 1201
law 1261
subst 1204 1200 1069 1260 1262
spec 1168 1190 1171
subst 1199 1201 1070 1263 1264
* 1057 215
+ 1174 1266
* 1057 1061
+ 1177 1268
= 1269 1
+ 215 1266
+ 1061 1268
= 1272 1167
= 1268 1
+ 51 1039
+ 51 1275
+ 51 1276
+ 51 1277
+ 51 1278
+ 215 1279
+ 51 1075
+ 51 1281
+ 51 1282
+ 51 1283
+ 51 1284
+ 1061 1285
= 1286 1
+ 1 1279
+ 51 1288
+ 5 1285
+ 51 1290
= 1291 215
= 1290 1
+ 1 1278
+ 51 1294
+ 5 1284
+ 51 1296
= 1297 215
= 1296 1
+ 1 1277
+ 51 1300
+ 5 1283
+ 51 1302
= 1303 215
= 1302 1
+ 1 1276
+ 51 1306
+ 5 1282
+ 51 1308
= 1309 215
= 1308 1
+ 1 1275
+ 51 1312
+ 5 1281
+ 51 1314
= 1315 215
spec 1130 1039 1132
refl 1313
law 1318
subst 1316 1312 1185 1317 1319
spec 1130 1275 1132
subst 1311 1313 1186 1320 1321
refl 1307
law 1323
subst 1310 1306 1186 1322 1324
spec 1130 1276 1132
subst 1305 1307 1187 1325 1326
refl 1301
law 1328
subst 1304 1300 1187 1327 1329
spec 1130 1277 1132
subst 1299 1301 1188 1330 1331
refl 1295
law 1333
subst 1298 1294 1188 1332 1334
spec 1130 1278 1132
subst 1293 1295 1189 1335 1336
refl 1289
law 1338
subst 1292 1288 1189 1337 1339
spec 1168 1279 1171
subst 1287 1289 1190 1340 1341
* 1056 215
+ 1174 1343
* 1056 1061
+ 1177 1345
= 1346 1
+ 215 1343
+ 1061 1345
= 1349 1167
= 1345 1
+ 51 1038
+ 51 1352
+ 51 1353
+ 51 1354
+ 215 1355
+ 51 1074
+ 51 1357
+ 51 1358
+ 51 1359
+ 1061 1360
= 1361 1
+ 1 1355
+ 51 1363
+ 5 1360
+ 51 1365
= 1366 215
= 1365 1
+ 1 1354
+ 51 1369
+ 5 1359
+ 51 1371
= 1372 215
= 1371 1
+ 1 1353
+ 51 1375
+ 5 1358
+ 51 1377
= 1378 215
= 1377 1
+ 1 1352
+ 51 1381
+ 5 1357
+ 51 1383
= 1384 215
spec 1130 1038 1132
refl 1382
law 1387
subst 1385 1381 1275 1386 1388
spec 1130 1352 1132
subst 1380 1382 1276 1389 1390
refl 1376
law 1392
subst 1379 1375 1276 1391 1393
spec 1130 1353 1132
subst 1374 1376 1277 1394 1395
refl 1370
law 1397
subst 1373 1369 1277 1396 1398
spec 1130 1354 1132
subst 1368 1370 1278 1399 1400
refl 1364
law 1402
subst 1367 1363 1278 1401 1403
spec 1168 1355 1171
subst 1362 1364 1279 1404 1405
* 1055 215
+ 1174 1407
* 1055 1061
+ 1177 1409
= 1410 1
+ 215 1407
+ 1061 1409
= 1413 1167
= 1409 1
+ 51 1037
+ 51 1416
+ 51 1417
+ 215 1418
+ 51 1073
+ 51 1420
+ 51 1421
+ 1061 1422
= 1423 1
+ 1 1418
+ 51 1425
+ 5 1422
+ 51 1427
= 1428 215
= 1427 1
+ 1 1417
+ 51 1431
+ 5 1421
+ 51 1433
= 1434 215
= 1433 1
+ 1 1416
+ 51 1437
+ 5 1420
+ 51 1439
= 1440 215
spec 1130 1037 1132
refl 1438
law 1443
subst 1441 1437 1352 1442 1444
spec 1130 1416 1132
subst 1436 1438 1353 1445 1446
refl 1432
law 1448
subst 1435 1431 1353 1447 1449
spec 1130 1417 1132
subst 1430 1432 1354 1450 1451
refl 1426
law 1453
subst 1429 1425 1354 1452 1454
spec 1168 1418 1171
subst 1424 1426 1355 1455 1456
* 1054 215
+ 1174 1458
* 1054 1061
+ 1177 1460
= 1461 1
+ 215 1458
+ 1061 1460
= 1464 1167
= 1460 1
+ 51 1036
+ 51 1467
+ 215 1468
+ 51 1072
+ 51 1470
+ 1061 1471
= 1472 1
+ 1 1468
+ 51 1474
+ 5 1471
+ 51 1476
= 1477 215
= 1476 1
+ 1 1467
+ 51 1480
+ 5 1470
+ 51 1482
= 1483 215
spec 1130 1036 1132
refl 1481
law 1486
subst 1484 1480 1416 1485 1487
spec 1130 1467 1132
subst 1479 1481 1417 1488 1489
refl 1475
law 1491
subst 1478 1474 1417 1490 1492
spec 1168 1468 1171
subst 1473 1475 1418 1493 1494
* 1053 215
+ 1174 1496
* 1053 1061
+ 1177 1498
= 1499 1
+ 215 1496
+ 1061 1498
= 1502 1167
= 1498 1
+ 215 215
+ 1061 1061
= 1506 1
+ 1 215
+ 51 1508
+ 5 1061
+ 51 1510
= 1511 215
spec 1130 1 1132
refl 1509
law 1514
subst 1512 1508 1467 1513 1515
spec 1168 215 1171
subst 1507 1509 1468 1516 1517
+ 1174 1174
+ 1177 1177
= 1520 1
+ 215 1174
+ 1061 1177
= 1523 1167
= 1177 1
* 51 51
+ 1526 55
* 51 5
+ 1526 1528
= 1529 1
+ 51 55
+ 51 1528
= 1532 215
spec 56 1 569
refl 1531
law 1535
subst 1533 55 1 1534 1536
+ 1 1528
= 1529 1538
spec 56 51 569
refl 1527
law 1541
subst 1539 1526 51 1540 1542
subst 1530 1531 215 1537 1543
= 1174 1527
* 51 8
+ 1528 55
= 1546 1547
all 1548
spec 74 51 569
spec 1549 51 1550
spec 1545 1 1551
subst 1525 1527 215 1544 1552
refl 1522
law 1554
subst 1524 1174 215 1553 1555
+ 1 1177
= 1520 1557
refl 1519
law 1559
subst 1558 1174 215 1553 1560
subst 1521 1522 1505 1556 1561
* 1053 1
+ 55 55
= 1563 1564
* 1061 1
+ 55 59
= 1566 1567
all 1568
spec 80 51 569
spec 1569 51 1570
spec 1565 215 1571
subst 1504 1519 1505 1562 1572
subst 1504 1505 1468 1518 1573
refl 1501
law 1575
subst 1503 1496 1468 1574 1576
+ 1 1498
= 1499 1578
refl 1497
law 1580
subst 1579 1174 215 1553 1581
subst 1500 1501 1469 1577 1582
* 1054 1
+ 55 1563
= 1584 1585
spec 1569 1053 1570
spec 1586 215 1587
subst 1466 1497 1469 1583 1588
subst 1466 1469 1418 1495 1589
refl 1463
law 1591
subst 1465 1458 1418 1590 1592
+ 1 1460
= 1461 1594
refl 1459
law 1596
subst 1595 1174 215 1553 1597
subst 1462 1463 1419 1593 1598
* 1055 1
+ 55 1584
= 1600 1601
spec 1569 1054 1570
spec 1602 215 1603
subst 1415 1459 1419 1599 1604
subst 1415 1419 1355 1457 1605
refl 1412
law 1607
subst 1414 1407 1355 1606 1608
+ 1 1409
= 1410 1610
refl 1408
law 1612
subst 1611 1174 215 1553 1613
subst 1411 1412 1356 1609 1614
* 1056 1
+ 55 1600
= 1616 1617
spec 1569 1055 1570
spec 1618 215 1619
subst 1351 1408 1356 1615 1620
subst 1351 1356 1279 1406 1621
refl 1348
law 1623
subst 1350 1343 1279 1622 1624
+ 1 1345
= 1346 1626
refl 1344
law 1628
subst 1627 1174 215 1553 1629
subst 1347 1348 1280 1625 1630
* 1057 1
+ 55 1616
= 1632 1633
spec 1569 1056 1570
spec 1634 215 1635
subst 1274 1344 1280 1631 1636
subst 1274 1280 1190 1342 1637
refl 1271
law 1639
subst 1273 1266 1190 1638 1640
+ 1 1268
= 1269 1642
refl 1267
law 1644
subst 1643 1174 215 1553 1645
subst 1270 1271 1191 1641 1646
* 1058 1
+ 55 1632
= 1648 1649
spec 1569 1057 1570
spec 1650 215 1651
subst 1184 1267 1191 1647 1652
subst 1184 1191 1070 1265 1653
refl 1181
law 1655
subst 1183 1175 1070 1654 1656
+ 1 1178
= 1179 1658
refl 1176
law 1660
subst 1659 1174 215 1553 1661
subst 1180 1181 1071 1657 1662
* 1059 1
+ 55 1648
= 1664 1665
spec 1569 1058 1570
spec 1666 215 1667
subst 1063 1176 1071 1663 1668
subst 1063 1071 1050 1173 1669
* 1059 192
* 1059 6
= 1672 1664
= 6 1
+ 1 51
spec 15 1 569
spec 14 51 1676
+ 5 51
= 1 1678
= 1678 1
+ 1 0
s 1681
+ 5 0
s 1683
= 1684 192
add0 1
law 1686
refl 1682
law 1688
subst 1685 1681 1 1687 1689
addS 1 0
law 1691
subst 1680 1682 192 1690 1692
refl 1675
law 1694
subst 1679 1675 192 1693 1695
subst 1674 1675 215 1677 1696
refl 1671
law 1698
subst 1673 192 215 1697 1699
* 1 6
= 879 1701
= 418 1
+ 1058 51
= 1704 1
+ 1057 51
+ 51 1706
= 1707 215
= 1706 1
+ 1056 51
+ 51 1710
= 1711 215
= 1710 1
+ 1055 51
+ 51 1714
= 1715 215
= 1714 1
+ 1054 51
+ 51 1718
= 1719 215
= 1718 1
+ 1053 51
+ 51 1722
= 1723 215
+ 1053 1
+ 51 215
= 1725 1726
spec 1169 51 1170
spec 1727 51 1728
refl 1723
law 1730
subst 1724 1722 1054 1729 1731
+ 1054 1
+ 51 1725
= 1733 1734
spec 1169 1053 1170
spec 1735 51 1736
subst 1721 1723 1055 1732 1737
refl 1719
law 1739
subst 1720 1718 1055 1738 1740
+ 1055 1
+ 51 1733
= 1742 1743
spec 1169 1054 1170
spec 1744 51 1745
subst 1717 1719 1056 1741 1746
refl 1715
law 1748
subst 1716 1714 1056 1747 1749
+ 1056 1
+ 51 1742
= 1751 1752
spec 1169 1055 1170
spec 1753 51 1754
subst 1713 1715 1057 1750 1755
refl 1711
law 1757
subst 1712 1710 1057 1756 1758
+ 1057 1
+ 51 1751
= 1760 1761
spec 1169 1056 1170
spec 1762 51 1763
subst 1709 1711 1058 1759 1764
refl 1707
law 1766
subst 1708 1706 1058 1765 1767
+ 1058 1
+ 51 1760
= 1769 1770
spec 1169 1057 1170
spec 1771 51 1772
subst 1705 1707 1059 1768 1773
s 1058
= 1 1704
+ 1058 0
s 1777
= 1778 192
add0 1058
law 1780
refl 1778
law 1782
subst 1779 1777 1058 1781 1783
addS 1058 0
law 1785
subst 1705 1778 1775 1784 1786
refl 1704
law 1788
subst 1776 1704 1775 1787 1789
= 418 192
= 417 1
s 1057
= 1 1706
+ 1057 0
s 1795
= 1796 192
add0 1057
law 1798
refl 1796
law 1800
subst 1797 1795 1057 1799 1801
addS 1057 0
law 1803
subst 1709 1796 1793 1802 1804
refl 1706
law 1806
subst 1794 1706 1793 1805 1807
= 417 192
= 416 1
s 1056
= 1 1710
+ 1056 0
s 1813
= 1814 192
add0 1056
law 1816
refl 1814
law 1818
subst 1815 1813 1056 1817 1819
addS 1056 0
law 1821
subst 1713 1814 1811 1820 1822
refl 1710
law 1824
subst 1812 1710 1811 1823 1825
= 416 192
= 415 1
s 1055
= 1 1714
+ 1055 0
s 1831
= 1832 192
add0 1055
law 1834
refl 1832
law 1836
subst 1833 1831 1055 1835 1837
addS 1055 0
law 1839
subst 1717 1832 1829 1838 1840
refl 1714
law 1842
subst 1830 1714 1829 1841 1843
= 415 192
= 414 1
s 1054
= 1 1718
+ 1054 0
s 1849
= 1850 192
add0 1054
law 1852
refl 1850
law 1854
subst 1851 1849 1054 1853 1855
addS 1054 0
law 1857
subst 1721 1850 1847 1856 1858
refl 1718
law 1860
subst 1848 1718 1847 1859 1861
= 414 192
= 413 1
s 1053
= 1 1722
= 1722 1
+ 1053 0
s 1868
= 1869 192
add0 1053
law 1871
refl 1869
law 1873
subst 1870 1868 1053 1872 1874
addS 1053 0
law 1876
subst 1867 1869 1865 1875 1877
refl 1722
law 1879
subst 1866 1722 1865 1878 1880
= 413 192
= 1 1053
= 1053 1
+ 51 0
s 1885
= 1886 192
add0 51
law 1888
refl 1886
law 1890
subst 1887 1885 51 1889 1891
addS 51 0
law 1893
subst 1884 1886 412 1892 1894
refl 1053
law 1896
subst 1883 1053 412 1895 1897
refl 413
law 1899
subst 1882 412 1053 1898 1900
subst 1864 1865 1722 1881 1901
subst 1864 1722 1054 1729 1902
refl 414
law 1904
subst 1863 413 1054 1903 1905
subst 1846 1847 1718 1862 1906
subst 1846 1718 1055 1738 1907
refl 415
law 1909
subst 1845 414 1055 1908 1910
subst 1828 1829 1714 1844 1911
subst 1828 1714 1056 1747 1912
refl 416
law 1914
subst 1827 415 1056 1913 1915
subst 1810 1811 1710 1826 1916
subst 1810 1710 1057 1756 1917
refl 417
law 1919
subst 1809 416 1057 1918 1920
subst 1792 1793 1706 1808 1921
subst 1792 1706 1058 1765 1922
refl 418
law 1924
subst 1791 417 1058 1923 1925
subst 1703 1775 1704 1790 1926
subst 1703 1704 1059 1774 1927
refl 1030
law 1929
subst 1702 418 1059 1928 1930
subst 1052 1671 1060 1700 1931
subst 1052 1060 1050 1670 1932
subst 1051 1030 1050 1933 1930
+ 51 1355
+ 51 1935
+ 1936 1353
+ 51 1360
+ 51 1938
+ 1939 1358
= 1940 1
+ 1935 1353
+ 51 1942
+ 1938 1358
+ 51 1944
= 1945 215
= 1944 1
+ 1355 1353
+ 51 1948
+ 1360 1358
+ 51 1950
= 1951 215
= 1950 1
+ 1354 1353
+ 51 1954
+ 1359 1358
+ 51 1956
= 1957 215
= 1956 1
+ 1353 1353
+ 51 1960
+ 1358 1358
+ 51 1962
= 1963 215
= 1962 1
+ 1352 1353
+ 51 1966
+ 1357 1358
+ 51 1968
= 1969 215
= 1968 1
+ 1038 1353
+ 51 1972
+ 1074 1358
+ 51 1974
= 1975 215
= 1974 1
+ 1037 1353
+ 1 1978
+ 1073 1358
+ 5 1980
= 1981 8
= 1980 1
+ 1036 1353
+ 1 1984
+ 1072 1358
+ 5 1986
= 1987 8
= 1986 1
+ 1 1375
+ 5 1377
= 1991 8
refl 1990
law 1993
subst 1992 1375 1276 1391 1994
+ 1072 1
+ 5 8
= 1996 1997
spec 23 1 569
spec 22 1 1999
spec 1998 1353 2000
subst 1989 1990 1306 1995 2001
subst 1989 1306 1186 1322 2002
refl 1985
law 2004
subst 1988 1984 1186 2003 2005
+ 1073 1
+ 5 1996
= 2007 2008
spec 22 1036 1999
spec 2009 1353 2010
subst 1983 1985 1224 2006 2011
subst 1983 1224 1065 1240 2012
refl 1979
law 2014
subst 1982 1978 1065 2013 2015
+ 1074 1
+ 5 2007
= 2017 2018
spec 22 1037 1999
spec 2019 1353 2020
subst 1977 1979 1117 2016 2021
subst 1977 1117 1044 1138 2022
refl 1973
law 2024
subst 1976 1972 1044 2023 2025
+ 1357 1
+ 51 2017
= 2027 2028
spec 1169 1038 1170
spec 2029 1353 2030
subst 1971 1973 1045 2026 2031
refl 1967
law 2033
subst 1970 1966 1045 2032 2034
+ 1358 1
+ 51 2027
= 2036 2037
spec 1169 1352 1170
spec 2038 1353 2039
subst 1965 1967 1046 2035 2040
refl 1961
law 2042
subst 1964 1960 1046 2041 2043
+ 1359 1
+ 51 2036
= 2045 2046
spec 1169 1353 1170
spec 2047 1353 2048
subst 1959 1961 1047 2044 2049
refl 1955
law 2051
subst 1958 1954 1047 2050 2052
+ 1360 1
+ 51 2045
= 2054 2055
spec 1169 1354 1170
spec 2056 1353 2057
subst 1953 1955 1048 2053 2058
refl 1949
law 2060
subst 1952 1948 1048 2059 2061
+ 1938 1
+ 51 2054
= 2063 2064
spec 1169 1355 1170
spec 2065 1353 2066
subst 1947 1949 1049 2062 2067
refl 1943
law 2069
subst 1946 1942 1049 2068 2070
+ 1939 1
+ 51 2063
= 2072 2073
spec 1169 1935 1170
spec 2074 1353 2075
subst 1941 1943 1050 2071 2076
+ 1936 1028
+ 1939 1033
= 2079 2072
= 1033 1
+ 1038 1053
+ 1074 1053
= 2083 1
+ 1037 1053
+ 1 2085
+ 1073 1053
+ 5 2087
= 2088 8
= 2087 1
+ 1036 1053
+ 1 2091
+ 1072 1053
+ 5 2093
= 2094 8
= 2093 1
+ 1 1726
+ 51 1061
+ 5 2098
= 2099 1
spec 1130 215 1132
subst 2100 1509 1468 1516 2101
+ 1 1053
+ 1 2103
+ 5 1053
+ 5 2105
= 2106 8
= 2105 1
+ 51 1675
+ 51 1678
= 2110 215
refl 2109
law 2112
subst 2111 1675 215 1677 2113
spec 1130 51 1132
subst 2108 2109 1726 2114 2115
refl 2104
law 2117
subst 2107 2103 1726 2116 2118
spec 1998 1053 2000
subst 2096 2104 2097 2119 2120
subst 2096 2097 1468 2102 2121
refl 2092
law 2123
subst 2095 2091 1468 2122 2124
spec 2009 1053 2010
subst 2090 2092 1474 2125 2126
subst 2090 1474 1417 1490 2127
refl 2086
law 2129
subst 2089 2085 1417 2128 2130
spec 2019 1053 2020
subst 2084 2086 1431 2131 2132
subst 2084 1431 1353 1447 2133
+ 1038 412
+ 1074 412
= 2136 2017
refl 2135
law 2138
subst 2137 412 1053 1898 2139
+ 1 412
= 1033 2141
= 875 1
* 1055 5
= 2144 1
* 1054 5
+ 1528 2146
= 2147 1
+ 1 1584
+ 5 2146
= 2150 8
= 2146 1
* 1053 5
+ 1528 2153
= 2154 1
+ 1 1563
+ 5 2153
= 2157 8
= 2153 1
+ 1528 1528
= 2160 1
+ 1 55
+ 5 1528
= 2163 8
refl 2162
law 2165
subst 2164 55 1 1534 2166
= 2160 1538
refl 1564
law 2169
subst 2168 55 1 1534 2170
subst 2161 2162 1036 2167 2171
spec 1565 1 1571
subst 2159 1564 1036 2172 2173
refl 2156
law 2175
subst 2158 1563 1036 2174 2176
+ 1 2153
= 2154 2178
refl 1585
law 2180
subst 2179 55 1 1534 2181
subst 2155 2156 1037 2177 2182
spec 1586 1 1587
subst 2152 1585 1037 2183 2184
refl 2149
law 2186
subst 2151 1584 1037 2185 2187
+ 1 2146
= 2147 2189
refl 1601
law 2191
subst 2190 55 1 1534 2192
subst 2148 2149 1038 2188 2193
spec 1602 1 1603
subst 2145 1601 1038 2194 2195
= 875 64
refl 719
law 2198
subst 2197 414 1055 1908 2199
subst 2143 1600 1038 2196 2200
refl 1028
law 2202
subst 2142 719 1038 2201 2203
subst 2081 2135 2082 2140 2204
subst 2081 2082 1353 2134 2205
refl 2078
law 2207
subst 2080 1028 1353 2206 2208
+ 1 1033
= 1034 2210
= 877 1
+ 1935 51
+ 1938 51
= 2214 1
+ 1355 51
+ 51 2216
+ 1360 51
+ 51 2218
= 2219 215
= 2218 1
+ 1354 51
+ 51 2222
+ 1359 51
+ 51 2224
= 2225 215
= 2224 1
+ 1353 51
+ 51 2228
+ 1358 51
+ 51 2230
= 2231 215
= 2230 1
+ 1352 51
+ 51 2234
+ 1357 51
+ 51 2236
= 2237 215
= 2236 1
+ 1038 51
+ 51 2240
+ 1074 51
+ 51 2242
= 2243 215
= 2242 1
+ 1037 51
+ 1 2246
+ 1073 51
+ 5 2248
= 2249 8
= 2248 1
+ 1036 51
+ 1 2252
+ 1072 51
+ 5 2254
= 2255 8
= 2254 1
+ 1 1675
+ 5 1678
= 2259 8
refl 2258
law 2261
subst 2260 1675 215 1677 2262
spec 1998 51 2000
subst 2257 2258 1508 2263 2264
subst 2257 1508 1467 1513 2265
refl 2253
law 2267
subst 2256 2252 1467 2266 2268
spec 2009 51 2010
subst 2251 2253 1480 2269 2270
subst 2251 1480 1416 1485 2271
refl 2247
law 2273
subst 2250 2246 1416 2272 2274
spec 2019 51 2020
subst 2245 2247 1437 2275 2276
subst 2245 1437 1352 1442 2277
refl 2241
law 2279
subst 2244 2240 1352 2278 2280
spec 2029 51 2030
subst 2239 2241 1353 2281 2282
refl 2235
law 2284
subst 2238 2234 1353 2283 2285
spec 2038 51 2039
subst 2233 2235 1354 2286 2287
refl 2229
law 2289
subst 2232 2228 1354 2288 2290
spec 2047 51 2048
subst 2227 2229 1355 2291 2292
refl 2223
law 2294
subst 2226 2222 1355 2293 2295
spec 2056 51 2057
subst 2221 2223 1935 2296 2297
refl 2217
law 2299
subst 2220 2216 1935 2298 2300
spec 2065 51 2066
subst 2215 2217 1936 2301 2302
s 1935
= 1 2214
+ 1935 0
s 2306
+ 1938 0
s 2308
= 2309 192
add0 1935
law 2311
refl 2307
law 2313
subst 2310 2306 1935 2312 2314
addS 1935 0
law 2316
subst 2215 2307 2304 2315 2317
refl 2213
law 2319
subst 2305 2213 2304 2318 2320
= 877 192
= 876 1
+ 1038 1056
+ 1074 1056
= 2325 1
+ 51 1418
+ 51 2327
+ 1 2328
+ 51 1422
+ 51 2330
+ 5 2331
= 2332 1
+ 1 2327
+ 51 2334
+ 5 2330
+ 51 2336
= 2337 215
= 2336 1
spec 1130 1418 1132
subst 2339 1426 1355 1455 2340
refl 2335
law 2342
subst 2338 2334 1355 2341 2343
spec 1130 2327 1132
subst 2333 2335 1935 2344 2345
+ 1037 1056
+ 1 2347
+ 1073 1056
+ 5 2349
= 2350 8
= 2349 1
+ 51 1468
+ 51 2353
+ 51 2354
+ 1 2355
+ 51 1471
+ 51 2357
+ 51 2358
+ 5 2359
= 2360 1
+ 1 2354
+ 51 2362
+ 5 2358
+ 51 2364
= 2365 215
= 2364 1
+ 1 2353
+ 51 2368
+ 5 2357
+ 51 2370
= 2371 215
= 2370 1
spec 1130 1468 1132
subst 2373 1475 1418 1493 2374
refl 2369
law 2376
subst 2372 2368 1418 2375 2377
spec 1130 2353 1132
subst 2367 2369 2327 2378 2379
refl 2363
law 2381
subst 2366 2362 2327 2380 2382
spec 1130 2354 1132
subst 2361 2363 2328 2383 2384
+ 1036 1056
+ 1 2386
+ 1072 1056
+ 5 2388
= 2389 8
= 2388 1
+ 51 1726
+ 51 2392
+ 51 2393
+ 1 2394
+ 51 2098
+ 51 2396
+ 51 2397
+ 5 2398
= 2399 1
+ 1 2393
+ 51 2401
+ 5 2397
+ 51 2403
= 2404 215
= 2403 1
+ 1 2392
+ 51 2407
+ 5 2396
+ 51 2409
= 2410 215
= 2409 1
+ 51 2097
+ 51 2099
= 2414 215
refl 2413
law 2416
subst 2415 2097 1468 2102 2417
spec 1130 1726 1132
subst 2412 2413 2353 2418 2419
refl 2408
law 2421
subst 2411 2407 2353 2420 2422
spec 1130 2392 1132
subst 2406 2408 2354 2423 2424
refl 2402
law 2426
subst 2405 2401 2354 2425 2427
spec 1130 2393 1132
subst 2400 2402 2355 2428 2429
+ 1 1056
+ 1 2431
+ 5 1056
+ 5 2433
= 2434 8
= 2433 1
+ 1 1055
+ 51 2437
+ 5 1055
+ 51 2439
= 2440 215
= 2439 1
+ 1 1054
+ 51 2443
+ 5 1054
+ 51 2445
= 2446 215
= 2445 1
+ 51 2103
+ 51 2105
= 2450 215
refl 2449
law 2452
subst 2451 2103 1726 2116 2453
spec 1130 1053 1132
subst 2448 2449 2392 2454 2455
refl 2444
law 2457
subst 2447 2443 2392 2456 2458
spec 1130 1054 1132
subst 2442 2444 2393 2459 2460
refl 2438
law 2462
subst 2441 2437 2393 2461 2463
spec 1130 1055 1132
subst 2436 2438 2394 2464 2465
refl 2432
law 2467
subst 2435 2431 2394 2466 2468
spec 1998 1056 2000
subst 2391 2432 2395 2469 2470
subst 2391 2395 2355 2430 2471
refl 2387
law 2473
subst 2390 2386 2355 2472 2474
spec 2009 1056 2010
subst 2352 2387 2356 2475 2476
subst 2352 2356 2328 2385 2477
refl 2348
law 2479
subst 2351 2347 2328 2478 2480
spec 2019 1056 2020
subst 2326 2348 2329 2481 2482
subst 2326 2329 1935 2346 2483
+ 1038 415
+ 1074 415
= 2486 2017
refl 2485
law 2488
subst 2487 415 1056 1913 2489
+ 1 415
= 876 2491
refl 720
law 2493
subst 2492 719 1038 2201 2494
subst 2323 2485 2324 2490 2495
subst 2323 2324 1935 2484 2496
refl 1027
law 2498
subst 2322 720 1935 2497 2499
subst 2212 2304 2213 2321 2500
subst 2212 2213 1936 2303 2501
refl 1029
law 2503
subst 2211 1027 1936 2502 2504
subst 1035 2078 1937 2209 2505
subst 1035 1937 1050 2077 2506
subst 1035 1050 1030 1934 2507
mp 1031 1032 2508
intro 2509
mp 883 569 2510
* 876 876
* 879 0
+ 2512 2513
* 879 1
+ 51 2515
= 2514 2516
imp 2517 83
all 2518
imp 2519 83
spec 893 0 569
* 720 720
* 1030 0
+ 2522 2523
* 412 1
+ 2525 413
* 1030 2526
+ 51 2527
= 2524 2528
spec 2518 2526 569
= 2514 1
* 1 1
+ 2532 2532
+ 2532 2533
+ 2532 2534
+ 2532 2535
+ 2532 2536
+ 2532 2537
+ 2532 2538
+ 2532 2539
+ 2532 2540
+ 2532 2541
+ 2532 2542
+ 2532 2543
+ 2532 2544
+ 2532 2545
+ 2532 2546
+ 1 2547
+ 1 2548
+ 1 2549
+ 1 2550
+ 1 2551
+ 1 2552
+ 1 2553
+ 1 2554
+ 1 2555
+ 1 2556
+ 1 2557
+ 1 2558
+ 1 2559
+ 1 2560
+ 1 2561
+ 1 2562
+ 1 2563
+ 1 2564
+ 1 2565
+ 1 2566
+ 1 2567
+ 1 2568
+ 1 2569
+ 1 2570
+ 1 2571
+ 1 2572
+ 1 2573
+ 1 2574
+ 1 2575
+ 1 2576
+ 1 2577
+ 1 2578
+ 1 2579
+ 1 2580
+ 1 2581
+ 1 2582
+ 1 2583
+ 1 2584
+ 1 2585
+ 1 2586
+ 51 2587
+ 51 2588
+ 51 2589
+ 51 2590
+ 51 2591
+ 51 2592
+ 51 2593
+ 51 2594
+ 51 2595
+ 51 2596
+ 51 2597
+ 51 2598
+ 51 2599
+ 51 2600
+ 51 2601
+ 51 2602
+ 51 2603
+ 51 2604
+ 51 2605
+ 51 2606
+ 51 2607
+ 51 2608
+ 51 2609
+ 51 2610
+ 51 2611
* 412 5
+ 2613 413
* 879 2614
+ 51 2615
= 1 2616
= 2616 215
= 2615 1
* 1050 2353
+ 5 1077
+ 51 2621
+ 51 2622
+ 51 2623
+ 51 2624
+ 51 2625
+ 51 2626
+ 51 2627
+ 51 2628
* 2629 2357
= 2630 1
+ 51 2585
+ 51 2632
+ 51 2633
+ 51 2634
+ 51 2635
+ 51 2636
+ 51 2637
+ 51 2638
+ 51 2639
+ 51 2640
+ 51 2641
+ 51 2642
+ 51 2643
+ 51 2644
+ 51 2645
+ 51 2646
+ 51 2647
+ 51 2648
+ 51 2649
+ 51 2650
+ 51 2651
+ 2353 2652
* 5 5
+ 2654 2654
+ 2654 2655
+ 2654 2656
+ 2654 2657
+ 2654 2658
+ 2654 2659
+ 2654 2660
+ 2654 2661
+ 2654 2662
+ 2654 2663
+ 2654 2664
+ 2654 2665
+ 2654 2666
+ 2654 2667
+ 2654 2668
+ 5 2669
+ 5 2670
+ 5 2671
+ 5 2672
+ 5 2673
+ 5 2674
+ 5 2675
+ 5 2676
+ 5 2677
+ 5 2678
+ 5 2679
+ 5 2680
+ 5 2681
+ 5 2682
+ 5 2683
+ 5 2684
+ 5 2685
+ 5 2686
+ 5 2687
+ 5 2688
+ 5 2689
+ 5 2690
+ 5 2691
+ 5 2692
+ 5 2693
+ 5 2694
+ 5 2695
+ 5 2696
+ 5 2697
+ 5 2698
+ 5 2699
+ 5 2700
+ 5 2701
+ 5 2702
+ 5 2703
+ 5 2704
+ 5 2705
+ 5 2706
+ 51 2707
+ 51 2708
+ 51 2709
+ 51 2710
+ 51 2711
+ 51 2712
+ 51 2713
+ 51 2714
+ 51 2715
+ 51 2716
+ 51 2717
+ 51 2718
+ 51 2719
+ 51 2720
+ 51 2721
+ 51 2722
+ 51 2723
+ 51 2724
+ 51 2725
+ 51 2726
+ 51 2727
+ 2357 2728
= 2729 1
+ 1468 2652
+ 51 2731
+ 1471 2728
+ 51 2733
= 2734 215
= 2733 1
+ 1467 2652
+ 51 2737
+ 1470 2728
+ 51 2739
= 2740 215
= 2739 1
+ 1036 2652
+ 51 2743
+ 1072 2728
+ 51 2745
= 2746 215
= 2745 1
+ 51 2586
+ 51 2749
+ 51 2750
+ 51 2751
+ 51 2752
+ 51 2753
+ 51 2754
+ 51 2755
+ 51 2756
+ 51 2757
+ 51 2758
+ 51 2759
+ 51 2760
+ 51 2761
+ 51 2762
+ 51 2763
+ 51 2764
+ 51 2765
+ 51 2766
+ 51 2767
+ 51 2768
+ 1 2769
+ 5 2707
+ 51 2771
+ 51 2772
+ 51 2773
+ 51 2774
+ 51 2775
+ 51 2776
+ 51 2777
+ 51 2778
+ 51 2779
+ 51 2780
+ 51 2781
+ 51 2782
+ 51 2783
+ 51 2784
+ 51 2785
+ 51 2786
+ 51 2787
+ 51 2788
+ 51 2789
+ 51 2790
+ 51 2791
+ 5 2792
= 2793 1
+ 1 2768
+ 51 2795
+ 5 2791
+ 51 2797
= 2798 215
= 2797 1
+ 1 2767
+ 51 2801
+ 5 2790
+ 51 2803
= 2804 215
= 2803 1
+ 1 2766
+ 51 2807
+ 5 2789
+ 51 2809
= 2810 215
= 2809 1
+ 1 2765
+ 51 2813
+ 5 2788
+ 51 2815
= 2816 215
= 2815 1
+ 1 2764
+ 51 2819
+ 5 2787
+ 51 2821
= 2822 215
= 2821 1
+ 1 2763
+ 51 2825
+ 5 2786
+ 51 2827
= 2828 215
= 2827 1
+ 1 2762
+ 51 2831
+ 5 2785
+ 51 2833
= 2834 215
= 2833 1
+ 1 2761
+ 51 2837
+ 5 2784
+ 51 2839
= 2840 215
= 2839 1
+ 1 2760
+ 51 2843
+ 5 2783
+ 51 2845
= 2846 215
= 2845 1
+ 1 2759
+ 51 2849
+ 5 2782
+ 51 2851
= 2852 215
= 2851 1
+ 1 2758
+ 51 2855
+ 5 2781
+ 51 2857
= 2858 215
= 2857 1
+ 1 2757
+ 51 2861
+ 5 2780
+ 51 2863
= 2864 215
= 2863 1
+ 1 2756
+ 51 2867
+ 5 2779
+ 51 2869
= 2870 215
= 2869 1
+ 1 2755
+ 51 2873
+ 5 2778
+ 51 2875
= 2876 215
= 2875 1
+ 1 2754
+ 51 2879
+ 5 2777
+ 51 2881
= 2882 215
= 2881 1
+ 1 2753
+ 51 2885
+ 5 2776
+ 51 2887
= 2888 215
= 2887 1
+ 1 2752
+ 51 2891
+ 5 2775
+ 51 2893
= 2894 215
= 2893 1
+ 1 2751
+ 51 2897
+ 5 2774
+ 51 2899
= 2900 215
= 2899 1
+ 1 2750
+ 51 2903
+ 5 2773
+ 51 2905
= 2906 215
= 2905 1
+ 1 2749
+ 51 2909
+ 5 2772
+ 51 2911
= 2912 215
spec 1130 2586 1132
refl 2910
law 2915
subst 2913 2909 2588 2914 2916
spec 1130 2749 1132
subst 2908 2910 2589 2917 2918
refl 2904
law 2920
subst 2907 2903 2589 2919 2921
spec 1130 2750 1132
subst 2902 2904 2590 2922 2923
refl 2898
law 2925
subst 2901 2897 2590 2924 2926
spec 1130 2751 1132
subst 2896 2898 2591 2927 2928
refl 2892
law 2930
subst 2895 2891 2591 2929 2931
spec 1130 2752 1132
subst 2890 2892 2592 2932 2933
refl 2886
law 2935
subst 2889 2885 2592 2934 2936
spec 1130 2753 1132
subst 2884 2886 2593 2937 2938
refl 2880
law 2940
subst 2883 2879 2593 2939 2941
spec 1130 2754 1132
subst 2878 2880 2594 2942 2943
refl 2874
law 2945
subst 2877 2873 2594 2944 2946
spec 1130 2755 1132
subst 2872 2874 2595 2947 2948
refl 2868
law 2950
subst 2871 2867 2595 2949 2951
spec 1130 2756 1132
subst 2866 2868 2596 2952 2953
refl 2862
law 2955
subst 2865 2861 2596 2954 2956
spec 1130 2757 1132
subst 2860 2862 2597 2957 2958
refl 2856
law 2960
subst 2859 2855 2597 2959 2961
spec 1130 2758 1132
subst 2854 2856 2598 2962 2963
refl 2850
law 2965
subst 2853 2849 2598 2964 2966
spec 1130 2759 1132
subst 2848 2850 2599 2967 2968
refl 2844
law 2970
subst 2847 2843 2599 2969 2971
spec 1130 2760 1132
subst 2842 2844 2600 2972 2973
refl 2838
law 2975
subst 2841 2837 2600 2974 2976
spec 1130 2761 1132
subst 2836 2838 2601 2977 2978
refl 2832
law 2980
subst 2835 2831 2601 2979 2981
spec 1130 2762 1132
subst 2830 2832 2602 2982 2983
refl 2826
law 2985
subst 2829 2825 2602 2984 2986
spec 1130 2763 1132
subst 2824 2826 2603 2987 2988
refl 2820
law 2990
subst 2823 2819 2603 2989 2991
spec 1130 2764 1132
subst 2818 2820 2604 2992 2993
refl 2814
law 2995
subst 2817 2813 2604 2994 2996
spec 1130 2765 1132
subst 2812 2814 2605 2997 2998
refl 2808
law 3000
subst 2811 2807 2605 2999 3001
spec 1130 2766 1132
subst 2806 2808 2606 3002 3003
refl 2802
law 3005
subst 2805 2801 2606 3004 3006
spec 1130 2767 1132
subst 2800 2802 2607 3007 3008
refl 2796
law 3010
subst 2799 2795 2607 3009 3011
spec 1130 2768 1132
subst 2794 2796 2608 3012 3013
+ 1 2652
+ 1 3015
+ 5 2728
+ 5 3017
= 3018 8
= 3017 1
+ 1 2651
+ 51 3021
+ 5 2727
+ 51 3023
= 3024 215
= 3023 1
+ 1 2650
+ 51 3027
+ 5 2726
+ 51 3029
= 3030 215
= 3029 1
+ 1 2649
+ 51 3033
+ 5 2725
+ 51 3035
= 3036 215
= 3035 1
+ 1 2648
+ 51 3039
+ 5 2724
+ 51 3041
= 3042 215
= 3041 1
+ 1 2647
+ 51 3045
+ 5 2723
+ 51 3047
= 3048 215
= 3047 1
+ 1 2646
+ 51 3051
+ 5 2722
+ 51 3053
= 3054 215
= 3053 1
+ 1 2645
+ 51 3057
+ 5 2721
+ 51 3059
= 3060 215
= 3059 1
+ 1 2644
+ 51 3063
+ 5 2720
+ 51 3065
= 3066 215
= 3065 1
+ 1 2643
+ 51 3069
+ 5 2719
+ 51 3071
= 3072 215
= 3071 1
+ 1 2642
+ 51 3075
+ 5 2718
+ 51 3077
= 3078 215
= 3077 1
+ 1 2641
+ 51 3081
+ 5 2717
+ 51 3083
= 3084 215
= 3083 1
+ 1 2640
+ 51 3087
+ 5 2716
+ 51 3089
= 3090 215
= 3089 1
+ 1 2639
+ 51 3093
+ 5 2715
+ 51 3095
= 3096 215
= 3095 1
+ 1 2638
+ 51 3099
+ 5 2714
+ 51 3101
= 3102 215
= 3101 1
+ 1 2637
+ 51 3105
+ 5 2713
+ 51 3107
= 3108 215
= 3107 1
+ 1 2636
+ 51 3111
+ 5 2712
+ 51 3113
= 3114 215
= 3113 1
+ 1 2635
+ 51 3117
+ 5 2711
+ 51 3119
= 3120 215
= 3119 1
+ 1 2634
+ 51 3123
+ 5 2710
+ 51 3125
= 3126 215
= 3125 1
+ 1 2633
+ 51 3129
+ 5 2709
+ 51 3131
= 3132 215
= 3131 1
+ 1 2632
+ 51 3135
+ 5 2708
+ 51 3137
= 3138 215
spec 1130 2585 1132
refl 3136
law 3141
subst 3139 3135 2749 3140 3142
spec 1130 2632 1132
subst 3134 3136 2750 3143 3144
refl 3130
law 3146
subst 3133 3129 2750 3145 3147
spec 1130 2633 1132
subst 3128 3130 2751 3148 3149
refl 3124
law 3151
subst 3127 3123 2751 3150 3152
spec 1130 2634 1132
subst 3122 3124 2752 3153 3154
refl 3118
law 3156
subst 3121 3117 2752 3155 3157
spec 1130 2635 1132
subst 3116 3118 2753 3158 3159
refl 3112
law 3161
subst 3115 3111 2753 3160 3162
spec 1130 2636 1132
subst 3110 3112 2754 3163 3164
refl 3106
law 3166
subst 3109 3105 2754 3165 3167
spec 1130 2637 1132
subst 3104 3106 2755 3168 3169
refl 3100
law 3171
subst 3103 3099 2755 3170 3172
spec 1130 2638 1132
subst 3098 3100 2756 3173 3174
refl 3094
law 3176
subst 3097 3093 2756 3175 3177
spec 1130 2639 1132
subst 3092 3094 2757 3178 3179
refl 3088
law 3181
subst 3091 3087 2757 3180 3182
spec 1130 2640 1132
subst 3086 3088 2758 3183 3184
refl 3082
law 3186
subst 3085 3081 2758 3185 3187
spec 1130 2641 1132
subst 3080 3082 2759 3188 3189
refl 3076
law 3191
subst 3079 3075 2759 3190 3192
spec 1130 2642 1132
subst 3074 3076 2760 3193 3194
refl 3070
law 3196
subst 3073 3069 2760 3195 3197
spec 1130 2643 1132
subst 3068 3070 2761 3198 3199
refl 3064
law 3201
subst 3067 3063 2761 3200 3202
spec 1130 2644 1132
subst 3062 3064 2762 3203 3204
refl 3058
law 3206
subst 3061 3057 2762 3205 3207
spec 1130 2645 1132
subst 3056 3058 2763 3208 3209
refl 3052
law 3211
subst 3055 3051 2763 3210 3212
spec 1130 2646 1132
subst 3050 3052 2764 3213 3214
refl 3046
law 3216
subst 3049 3045 2764 3215 3217
spec 1130 2647 1132
subst 3044 3046 2765 3218 3219
refl 3040
law 3221
subst 3043 3039 2765 3220 3222
spec 1130 2648 1132
subst 3038 3040 2766 3223 3224
refl 3034
law 3226
subst 3037 3033 2766 3225 3227
spec 1130 2649 1132
subst 3032 3034 2767 3228 3229
refl 3028
law 3231
subst 3031 3027 2767 3230 3232
spec 1130 2650 1132
subst 3026 3028 2768 3233 3234
refl 3022
law 3236
subst 3025 3021 2768 3235 3237
spec 1130 2651 1132
subst 3020 3022 2769 3238 3239
refl 3016
law 3241
subst 3019 3015 2769 3240 3242
spec 1998 2652 2000
subst 2748 3016 2770 3243 3244
subst 2748 2770 2608 3014 3245
refl 2744
law 3247
subst 2747 2743 2608 3246 3248
+ 1470 1
+ 51 1996
= 3250 3251
spec 1169 1036 1170
spec 3252 2652 3253
subst 2742 2744 2609 3249 3254
refl 2738
law 3256
subst 2741 2737 2609 3255 3257
+ 1471 1
+ 51 3250
= 3259 3260
spec 1169 1467 1170
spec 3261 2652 3262
subst 2736 2738 2610 3258 3263
refl 2732
law 3265
subst 2735 2731 2610 3264 3266
+ 2357 1
+ 51 3259
= 3268 3269
spec 1169 1468 1170
spec 3270 2652 3271
subst 2730 2732 2611 3267 3272
* 51 2353
* 1049 2353
+ 3274 3275
* 51 2357
* 2628 2357
+ 3277 3278
= 3279 1
+ 2353 3275
+ 2357 3278
= 3282 3268
= 3278 1
+ 51 2583
+ 51 3285
+ 51 3286
+ 51 3287
+ 51 3288
+ 51 3289
+ 51 3290
+ 51 3291
+ 51 3292
+ 51 3293
+ 51 3294
+ 51 3295
+ 51 3296
+ 51 3297
+ 51 3298
+ 51 3299
+ 51 3300
+ 51 3301
+ 2353 3302
+ 51 2705
+ 51 3304
+ 51 3305
+ 51 3306
+ 51 3307
+ 51 3308
+ 51 3309
+ 51 3310
+ 51 3311
+ 51 3312
+ 51 3313
+ 51 3314
+ 51 3315
+ 51 3316
+ 51 3317
+ 51 3318
+ 51 3319
+ 51 3320
+ 2357 3321
= 3322 1
+ 1468 3302
+ 51 3324
+ 1471 3321
+ 51 3326
= 3327 215
= 3326 1
+ 1467 3302
+ 51 3330
+ 1470 3321
+ 51 3332
= 3333 215
= 3332 1
+ 1036 3302
+ 51 3336
+ 1072 3321
+ 51 3338
= 3339 215
= 3338 1
+ 51 2584
+ 51 3342
+ 51 3343
+ 51 3344
+ 51 3345
+ 51 3346
+ 51 3347
+ 51 3348
+ 51 3349
+ 51 3350
+ 51 3351
+ 51 3352
+ 51 3353
+ 51 3354
+ 51 3355
+ 51 3356
+ 51 3357
+ 51 3358
+ 1 3359
+ 51 2706
+ 51 3361
+ 51 3362
+ 51 3363
+ 51 3364
+ 51 3365
+ 51 3366
+ 51 3367
+ 51 3368
+ 51 3369
+ 51 3370
+ 51 3371
+ 51 3372
+ 51 3373
+ 51 3374
+ 51 3375
+ 51 3376
+ 51 3377
+ 5 3378
= 3379 1
+ 1 3358
+ 51 3381
+ 5 3377
+ 51 3383
= 3384 215
= 3383 1
+ 1 3357
+ 51 3387
+ 5 3376
+ 51 3389
= 3390 215
= 3389 1
+ 1 3356
+ 51 3393
+ 5 3375
+ 51 3395
= 3396 215
= 3395 1
+ 1 3355
+ 51 3399
+ 5 3374
+ 51 3401
= 3402 215
= 3401 1
+ 1 3354
+ 51 3405
+ 5 3373
+ 51 3407
= 3408 215
= 3407 1
+ 1 3353
+ 51 3411
+ 5 3372
+ 51 3413
= 3414 215
= 3413 1
+ 1 3352
+ 51 3417
+ 5 3371
+ 51 3419
= 3420 215
= 3419 1
+ 1 3351
+ 51 3423
+ 5 3370
+ 51 3425
= 3426 215
= 3425 1
+ 1 3350
+ 51 3429
+ 5 3369
+ 51 3431
= 3432 215
= 3431 1
+ 1 3349
+ 51 3435
+ 5 3368
+ 51 3437
= 3438 215
= 3437 1
+ 1 3348
+ 51 3441
+ 5 3367
+ 51 3443
= 3444 215
= 3443 1
+ 1 3347
+ 51 3447
+ 5 3366
+ 51 3449
= 3450 215
= 3449 1
+ 1 3346
+ 51 3453
+ 5 3365
+ 51 3455
= 3456 215
= 3455 1
+ 1 3345
+ 51 3459
+ 5 3364
+ 51 3461
= 3462 215
= 3461 1
+ 1 3344
+ 51 3465
+ 5 3363
+ 51 3467
= 3468 215
= 3467 1
+ 1 3343
+ 51 3471
+ 5 3362
+ 51 3473
= 3474 215
= 3473 1
+ 1 3342
+ 51 3477
+ 5 3361
+ 51 3479
= 3480 215
spec 1130 2584 1132
refl 3478
law 3483
subst 3481 3477 2632 3482 3484
spec 1130 3342 1132
subst 3476 3478 2633 3485 3486
refl 3472
law 3488
subst 3475 3471 2633 3487 3489
spec 1130 3343 1132
subst 3470 3472 2634 3490 3491
refl 3466
law 3493
subst 3469 3465 2634 3492 3494
spec 1130 3344 1132
subst 3464 3466 2635 3495 3496
refl 3460
law 3498
subst 3463 3459 2635 3497 3499
spec 1130 3345 1132
subst 3458 3460 2636 3500 3501
refl 3454
law 3503
subst 3457 3453 2636 3502 3504
spec 1130 3346 1132
subst 3452 3454 2637 3505 3506
refl 3448
law 3508
subst 3451 3447 2637 3507 3509
spec 1130 3347 1132
subst 3446 3448 2638 3510 3511
refl 3442
law 3513
subst 3445 3441 2638 3512 3514
spec 1130 3348 1132
subst 3440 3442 2639 3515 3516
refl 3436
law 3518
subst 3439 3435 2639 3517 3519
spec 1130 3349 1132
subst 3434 3436 2640 3520 3521
refl 3430
law 3523
subst 3433 3429 2640 3522 3524
spec 1130 3350 1132
subst 3428 3430 2641 3525 3526
refl 3424
law 3528
subst 3427 3423 2641 3527 3529
spec 1130 3351 1132
subst 3422 3424 2642 3530 3531
refl 3418
law 3533
subst 3421 3417 2642 3532 3534
spec 1130 3352 1132
subst 3416 3418 2643 3535 3536
refl 3412
law 3538
subst 3415 3411 2643 3537 3539
spec 1130 3353 1132
subst 3410 3412 2644 3540 3541
refl 3406
law 3543
subst 3409 3405 2644 3542 3544
spec 1130 3354 1132
subst 3404 3406 2645 3545 3546
refl 3400
law 3548
subst 3403 3399 2645 3547 3549
spec 1130 3355 1132
subst 3398 3400 2646 3550 3551
refl 3394
law 3553
subst 3397 3393 2646 3552 3554
spec 1130 3356 1132
subst 3392 3394 2647 3555 3556
refl 3388
law 3558
subst 3391 3387 2647 3557 3559
spec 1130 3357 1132
subst 3386 3388 2648 3560 3561
refl 3382
law 3563
subst 3385 3381 2648 3562 3564
spec 1130 3358 1132
subst 3380 3382 2649 3565 3566
+ 1 3302
+ 1 3568
+ 5 3321
+ 5 3570
= 3571 8
= 3570 1
+ 1 3301
+ 51 3574
+ 5 3320
+ 51 3576
= 3577 215
= 3576 1
+ 1 3300
+ 51 3580
+ 5 3319
+ 51 3582
= 3583 215
= 3582 1
+ 1 3299
+ 51 3586
+ 5 3318
+ 51 3588
= 3589 215
= 3588 1
+ 1 3298
+ 51 3592
+ 5 3317
+ 51 3594
= 3595 215
= 3594 1
+ 1 3297
+ 51 3598
+ 5 3316
+ 51 3600
= 3601 215
= 3600 1
+ 1 3296
+ 51 3604
+ 5 3315
+ 51 3606
= 3607 215
= 3606 1
+ 1 3295
+ 51 3610
+ 5 3314
+ 51 3612
= 3613 215
= 3612 1
+ 1 3294
+ 51 3616
+ 5 3313
+ 51 3618
= 3619 215
= 3618 1
+ 1 3293
+ 51 3622
+ 5 3312
+ 51 3624
= 3625 215
= 3624 1
+ 1 3292
+ 51 3628
+ 5 3311
+ 51 3630
= 3631 215
= 3630 1
+ 1 3291
+ 51 3634
+ 5 3310
+ 51 3636
= 3637 215
= 3636 1
+ 1 3290
+ 51 3640
+ 5 3309
+ 51 3642
= 3643 215
= 3642 1
+ 1 3289
+ 51 3646
+ 5 3308
+ 51 3648
= 3649 215
= 3648 1
+ 1 3288
+ 51 3652
+ 5 3307
+ 51 3654
= 3655 215
= 3654 1
+ 1 3287
+ 51 3658
+ 5 3306
+ 51 3660
= 3661 215
= 3660 1
+ 1 3286
+ 51 3664
+ 5 3305
+ 51 3666
= 3667 215
= 3666 1
+ 1 3285
+ 51 3670
+ 5 3304
+ 51 3672
= 3673 215
spec 1130 2583 1132
refl 3671
law 3676
subst 3674 3670 3342 3675 3677
spec 1130 3285 1132
subst 3669 3671 3343 3678 3679
refl 3665
law 3681
subst 3668 3664 3343 3680 3682
spec 1130 3286 1132
subst 3663 3665 3344 3683 3684
refl 3659
law 3686
subst 3662 3658 3344 3685 3687
spec 1130 3287 1132
subst 3657 3659 3345 3688 3689
refl 3653
law 3691
subst 3656 3652 3345 3690 3692
spec 1130 3288 1132
subst 3651 3653 3346 3693 3694
refl 3647
law 3696
subst 3650 3646 3346 3695 3697
spec 1130 3289 1132
subst 3645 3647 3347 3698 3699
refl 3641
law 3701
subst 3644 3640 3347 3700 3702
spec 1130 3290 1132
subst 3639 3641 3348 3703 3704
refl 3635
law 3706
subst 3638 3634 3348 3705 3707
spec 1130 3291 1132
subst 3633 3635 3349 3708 3709
refl 3629
law 3711
subst 3632 3628 3349 3710 3712
spec 1130 3292 1132
subst 3627 3629 3350 3713 3714
refl 3623
law 3716
subst 3626 3622 3350 3715 3717
spec 1130 3293 1132
subst 3621 3623 3351 3718 3719
refl 3617
law 3721
subst 3620 3616 3351 3720 3722
spec 1130 3294 1132
subst 3615 3617 3352 3723 3724
refl 3611
law 3726
subst 3614 3610 3352 3725 3727
spec 1130 3295 1132
subst 3609 3611 3353 3728 3729
refl 3605
law 3731
subst 3608 3604 3353 3730 3732
spec 1130 3296 1132
subst 3603 3605 3354 3733 3734
refl 3599
law 3736
subst 3602 3598 3354 3735 3737
spec 1130 3297 1132
subst 3597 3599 3355 3738 3739
refl 3593
law 3741
subst 3596 3592 3355 3740 3742
spec 1130 3298 1132
subst 3591 3593 3356 3743 3744
refl 3587
law 3746
subst 3590 3586 3356 3745 3747
spec 1130 3299 1132
subst 3585 3587 3357 3748 3749
refl 3581
law 3751
subst 3584 3580 3357 3750 3752
spec 1130 3300 1132
subst 3579 3581 3358 3753 3754
refl 3575
law 3756
subst 3578 3574 3358 3755 3757
spec 1130 3301 1132
subst 3573 3575 3359 3758 3759
refl 3569
law 3761
subst 3572 3568 3359 3760 3762
spec 1998 3302 2000
subst 3341 3569 3360 3763 3764
subst 3341 3360 2649 3567 3765
refl 3337
law 3767
subst 3340 3336 2649 3766 3768
spec 3252 3302 3253
subst 3335 3337 2650 3769 3770
refl 3331
law 3772
subst 3334 3330 2650 3771 3773
spec 3261 3302 3262
subst 3329 3331 2651 3774 3775
refl 3325
law 3777
subst 3328 3324 2651 3776 3778
spec 3270 3302 3271
subst 3323 3325 2652 3779 3780
* 1048 2353
+ 3274 3782
* 2627 2357
+ 3277 3784
= 3785 1
+ 2353 3782
+ 2357 3784
= 3788 3268
= 3784 1
+ 51 2581
+ 51 3791
+ 51 3792
+ 51 3793
+ 51 3794
+ 51 3795
+ 51 3796
+ 51 3797
+ 51 3798
+ 51 3799
+ 51 3800
+ 51 3801
+ 51 3802
+ 51 3803
+ 51 3804
+ 2353 3805
+ 51 2703
+ 51 3807
+ 51 3808
+ 51 3809
+ 51 3810
+ 51 3811
+ 51 3812
+ 51 3813
+ 51 3814
+ 51 3815
+ 51 3816
+ 51 3817
+ 51 3818
+ 51 3819
+ 51 3820
+ 2357 3821
= 3822 1
+ 1468 3805
+ 51 3824
+ 1471 3821
+ 51 3826
= 3827 215
= 3826 1
+ 1467 3805
+ 51 3830
+ 1470 3821
+ 51 3832
= 3833 215
= 3832 1
+ 1036 3805
+ 51 3836
+ 1072 3821
+ 51 3838
= 3839 215
= 3838 1
+ 51 2582
+ 51 3842
+ 51 3843
+ 51 3844
+ 51 3845
+ 51 3846
+ 51 3847
+ 51 3848
+ 51 3849
+ 51 3850
+ 51 3851
+ 51 3852
+ 51 3853
+ 51 3854
+ 51 3855
+ 1 3856
+ 51 2704
+ 51 3858
+ 51 3859
+ 51 3860
+ 51 3861
+ 51 3862
+ 51 3863
+ 51 3864
+ 51 3865
+ 51 3866
+ 51 3867
+ 51 3868
+ 51 3869
+ 51 3870
+ 51 3871
+ 5 3872
= 3873 1
+ 1 3855
+ 51 3875
+ 5 3871
+ 51 3877
= 3878 215
= 3877 1
+ 1 3854
+ 51 3881
+ 5 3870
+ 51 3883
= 3884 215
= 3883 1
+ 1 3853
+ 51 3887
+ 5 3869
+ 51 3889
= 3890 215
= 3889 1
+ 1 3852
+ 51 3893
+ 5 3868
+ 51 3895
= 3896 215
= 3895 1
+ 1 3851
+ 51 3899
+ 5 3867
+ 51 3901
= 3902 215
= 3901 1
+ 1 3850
+ 51 3905
+ 5 3866
+ 51 3907
= 3908 215
= 3907 1
+ 1 3849
+ 51 3911
+ 5 3865
+ 51 3913
= 3914 215
= 3913 1
+ 1 3848
+ 51 3917
+ 5 3864
+ 51 3919
= 3920 215
= 3919 1
+ 1 3847
+ 51 3923
+ 5 3863
+ 51 3925
= 3926 215
= 3925 1
+ 1 3846
+ 51 3929
+ 5 3862
+ 51 3931
= 3932 215
= 3931 1
+ 1 3845
+ 51 3935
+ 5 3861
+ 51 3937
= 3938 215
= 3937 1
+ 1 3844
+ 51 3941
+ 5 3860
+ 51 3943
= 3944 215
= 3943 1
+ 1 3843
+ 51 3947
+ 5 3859
+ 51 3949
= 3950 215
= 3949 1
+ 1 3842
+ 51 3953
+ 5 3858
+ 51 3955
= 3956 215
spec 1130 2582 1132
refl 3954
law 3959
subst 3957 3953 3285 3958 3960
spec 1130 3842 1132
subst 3952 3954 3286 3961 3962
refl 3948
law 3964
subst 3951 3947 3286 3963 3965
spec 1130 3843 1132
subst 3946 3948 3287 3966 3967
refl 3942
law 3969
subst 3945 3941 3287 3968 3970
spec 1130 3844 1132
subst 3940 3942 3288 3971 3972
refl 3936
law 3974
subst 3939 3935 3288 3973 3975
spec 1130 3845 1132
subst 3934 3936 3289 3976 3977
refl 3930
law 3979
subst 3933 3929 3289 3978 3980
spec 1130 3846 1132
subst 3928 3930 3290 3981 3982
refl 3924
law 3984
subst 3927 3923 3290 3983 3985
spec 1130 3847 1132
subst 3922 3924 3291 3986 3987
refl 3918
law 3989
subst 3921 3917 3291 3988 3990
spec 1130 3848 1132
subst 3916 3918 3292 3991 3992
refl 3912
law 3994
subst 3915 3911 3292 3993 3995
spec 1130 3849 1132
subst 3910 3912 3293 3996 3997
refl 3906
law 3999
subst 3909 3905 3293 3998 4000
spec 1130 3850 1132
subst 3904 3906 3294 4001 4002
refl 3900
law 4004
subst 3903 3899 3294 4003 4005
spec 1130 3851 1132
subst 3898 3900 3295 4006 4007
refl 3894
law 4009
subst 3897 3893 3295 4008 4010
spec 1130 3852 1132
subst 3892 3894 3296 4011 4012
refl 3888
law 4014
subst 3891 3887 3296 4013 4015
spec 1130 3853 1132
subst 3886 3888 3297 4016 4017
refl 3882
law 4019
subst 3885 3881 3297 4018 4020
spec 1130 3854 1132
subst 3880 3882 3298 4021 4022
refl 3876
law 4024
subst 3879 3875 3298 4023 4025
spec 1130 3855 1132
subst 3874 3876 3299 4026 4027
+ 1 3805
+ 1 4029
+ 5 3821
+ 5 4031
= 4032 8
= 4031 1
+ 1 3804
+ 51 4035
+ 5 3820
+ 51 4037
= 4038 215
= 4037 1
+ 1 3803
+ 51 4041
+ 5 3819
+ 51 4043
= 4044 215
= 4043 1
+ 1 3802
+ 51 4047
+ 5 3818
+ 51 4049
= 4050 215
= 4049 1
+ 1 3801
+ 51 4053
+ 5 3817
+ 51 4055
= 4056 215
= 4055 1
+ 1 3800
+ 51 4059
+ 5 3816
+ 51 4061
= 4062 215
= 4061 1
+ 1 3799
+ 51 4065
+ 5 3815
+ 51 4067
= 4068 215
= 4067 1
+ 1 3798
+ 51 4071
+ 5 3814
+ 51 4073
= 4074 215
= 4073 1
+ 1 3797
+ 51 4077
+ 5 3813
+ 51 4079
= 4080 215
= 4079 1
+ 1 3796
+ 51 4083
+ 5 3812
+ 51 4085
= 4086 215
= 4085 1
+ 1 3795
+ 51 4089
+ 5 3811
+ 51 4091
= 4092 215
= 4091 1
+ 1 3794
+ 51 4095
+ 5 3810
+ 51 4097
= 4098 215
= 4097 1
+ 1 3793
+ 51 4101
+ 5 3809
+ 51 4103
= 4104 215
= 4103 1
+ 1 3792
+ 51 4107
+ 5 3808
+ 51 4109
= 4110 215
= 4109 1
+ 1 3791
+ 51 4113
+ 5 3807
+ 51 4115
= 4116 215
spec 1130 2581 1132
refl 4114
law 4119
subst 4117 4113 3842 4118 4120
spec 1130 3791 1132
subst 4112 4114 3843 4121 4122
refl 4108
law 4124
subst 4111 4107 3843 4123 4125
spec 1130 3792 1132
subst 4106 4108 3844 4126 4127
refl 4102
law 4129
subst 4105 4101 3844 4128 4130
spec 1130 3793 1132
subst 4100 4102 3845 4131 4132
refl 4096
law 4134
subst 4099 4095 3845 4133 4135
spec 1130 3794 1132
subst 4094 4096 3846 4136 4137
refl 4090
law 4139
subst 4093 4089 3846 4138 4140
spec 1130 3795 1132
subst 4088 4090 3847 4141 4142
refl 4084
law 4144
subst 4087 4083 3847 4143 4145
spec 1130 3796 1132
subst 4082 4084 3848 4146 4147
refl 4078
law 4149
subst 4081 4077 3848 4148 4150
spec 1130 3797 1132
subst 4076 4078 3849 4151 4152
refl 4072
law 4154
subst 4075 4071 3849 4153 4155
spec 1130 3798 1132
subst 4070 4072 3850 4156 4157
refl 4066
law 4159
subst 4069 4065 3850 4158 4160
spec 1130 3799 1132
subst 4064 4066 3851 4161 4162
refl 4060
law 4164
subst 4063 4059 3851 4163 4165
spec 1130 3800 1132
subst 4058 4060 3852 4166 4167
refl 4054
law 4169
subst 4057 4053 3852 4168 4170
spec 1130 3801 1132
subst 4052 4054 3853 4171 4172
refl 4048
law 4174
subst 4051 4047 3853 4173 4175
spec 1130 3802 1132
subst 4046 4048 3854 4176 4177
refl 4042
law 4179
subst 4045 4041 3854 4178 4180
spec 1130 3803 1132
subst 4040 4042 3855 4181 4182
refl 4036
law 4184
subst 4039 4035 3855 4183 4185
spec 1130 3804 1132
subst 4034 4036 3856 4186 4187
refl 4030
law 4189
subst 4033 4029 3856 4188 4190
spec 1998 3805 2000
subst 3841 4030 3857 4191 4192
subst 3841 3857 3299 4028 4193
refl 3837
law 4195
subst 3840 3836 3299 4194 4196
spec 3252 3805 3253
subst 3835 3837 3300 4197 4198
refl 3831
law 4200
subst 3834 3830 3300 4199 4201
spec 3261 3805 3262
subst 3829 3831 3301 4202 4203
refl 3825
law 4205
subst 3828 3824 3301 4204 4206
spec 3270 3805 3271
subst 3823 3825 3302 4207 4208
* 1047 2353
+ 3274 4210
* 2626 2357
+ 3277 4212
= 4213 1
+ 2353 4210
+ 2357 4212
= 4216 3268
= 4212 1
+ 51 2579
+ 51 4219
+ 51 4220
+ 51 4221
+ 51 4222
+ 51 4223
+ 51 4224
+ 51 4225
+ 51 4226
+ 51 4227
+ 51 4228
+ 51 4229
+ 2353 4230
+ 51 2701
+ 51 4232
+ 51 4233
+ 51 4234
+ 51 4235
+ 51 4236
+ 51 4237
+ 51 4238
+ 51 4239
+ 51 4240
+ 51 4241
+ 51 4242
+ 2357 4243
= 4244 1
+ 1468 4230
+ 51 4246
+ 1471 4243
+ 51 4248
= 4249 215
= 4248 1
+ 1467 4230
+ 51 4252
+ 1470 4243
+ 51 4254
= 4255 215
= 4254 1
+ 1036 4230
+ 51 4258
+ 1072 4243
+ 51 4260
= 4261 215
= 4260 1
+ 51 2580
+ 51 4264
+ 51 4265
+ 51 4266
+ 51 4267
+ 51 4268
+ 51 4269
+ 51 4270
+ 51 4271
+ 51 4272
+ 51 4273
+ 51 4274
+ 1 4275
+ 51 2702
+ 51 4277
+ 51 4278
+ 51 4279
+ 51 4280
+ 51 4281
+ 51 4282
+ 51 4283
+ 51 4284
+ 51 4285
+ 51 4286
+ 51 4287
+ 5 4288
= 4289 1
+ 1 4274
+ 51 4291
+ 5 4287
+ 51 4293
= 4294 215
= 4293 1
+ 1 4273
+ 51 4297
+ 5 4286
+ 51 4299
= 4300 215
= 4299 1
+ 1 4272
+ 51 4303
+ 5 4285
+ 51 4305
= 4306 215
= 4305 1
+ 1 4271
+ 51 4309
+ 5 4284
+ 51 4311
= 4312 215
= 4311 1
+ 1 4270
+ 51 4315
+ 5 4283
+ 51 4317
= 4318 215
= 4317 1
+ 1 4269
+ 51 4321
+ 5 4282
+ 51 4323
= 4324 215
= 4323 1
+ 1 4268
+ 51 4327
+ 5 4281
+ 51 4329
= 4330 215
= 4329 1
+ 1 4267
+ 51 4333
+ 5 4280
+ 51 4335
= 4336 215
= 4335 1
+ 1 4266
+ 51 4339
+ 5 4279
+ 51 4341
= 4342 215
= 4341 1
+ 1 4265
+ 51 4345
+ 5 4278
+ 51 4347
= 4348 215
= 4347 1
+ 1 4264
+ 51 4351
+ 5 4277
+ 51 4353
= 4354 215
spec 1130 2580 1132
refl 4352
law 4357
subst 4355 4351 3791 4356 4358
spec 1130 4264 1132
subst 4350 4352 3792 4359 4360
refl 4346
law 4362
subst 4349 4345 3792 4361 4363
spec 1130 4265 1132
subst 4344 4346 3793 4364 4365
refl 4340
law 4367
subst 4343 4339 3793 4366 4368
spec 1130 4266 1132
subst 4338 4340 3794 4369 4370
refl 4334
law 4372
subst 4337 4333 3794 4371 4373
spec 1130 4267 1132
subst 4332 4334 3795 4374 4375
refl 4328
law 4377
subst 4331 4327 3795 4376 4378
spec 1130 4268 1132
subst 4326 4328 3796 4379 4380
refl 4322
law 4382
subst 4325 4321 3796 4381 4383
spec 1130 4269 1132
subst 4320 4322 3797 4384 4385
refl 4316
law 4387
subst 4319 4315 3797 4386 4388
spec 1130 4270 1132
subst 4314 4316 3798 4389 4390
refl 4310
law 4392
subst 4313 4309 3798 4391 4393
spec 1130 4271 1132
subst 4308 4310 3799 4394 4395
refl 4304
law 4397
subst 4307 4303 3799 4396 4398
spec 1130 4272 1132
subst 4302 4304 3800 4399 4400
refl 4298
law 4402
subst 4301 4297 3800 4401 4403
spec 1130 4273 1132
subst 4296 4298 3801 4404 4405
refl 4292
law 4407
subst 4295 4291 3801 4406 4408
spec 1130 4274 1132
subst 4290 4292 3802 4409 4410
+ 1 4230
+ 1 4412
+ 5 4243
+ 5 4414
= 4415 8
= 4414 1
+ 1 4229
+ 51 4418
+ 5 4242
+ 51 4420
= 4421 215
= 4420 1
+ 1 4228
+ 51 4424
+ 5 4241
+ 51 4426
= 4427 215
= 4426 1
+ 1 4227
+ 51 4430
+ 5 4240
+ 51 4432
= 4433 215
= 4432 1
+ 1 4226
+ 51 4436
+ 5 4239
+ 51 4438
= 4439 215
= 4438 1
+ 1 4225
+ 51 4442
+ 5 4238
+ 51 4444
= 4445 215
= 4444 1
+ 1 4224
+ 51 4448
+ 5 4237
+ 51 4450
= 4451 215
= 4450 1
+ 1 4223
+ 51 4454
+ 5 4236
+ 51 4456
= 4457 215
= 4456 1
+ 1 4222
+ 51 4460
+ 5 4235
+ 51 4462
= 4463 215
= 4462 1
+ 1 4221
+ 51 4466
+ 5 4234
+ 51 4468
= 4469 215
= 4468 1
+ 1 4220
+ 51 4472
+ 5 4233
+ 51 4474
= 4475 215
= 4474 1
+ 1 4219
+ 51 4478
+ 5 4232
+ 51 4480
= 4481 215
spec 1130 2579 1132
refl 4479
law 4484
subst 4482 4478 4264 4483 4485
spec 1130 4219 1132
subst 4477 4479 4265 4486 4487
refl 4473
law 4489
subst 4476 4472 4265 4488 4490
spec 1130 4220 1132
subst 4471 4473 4266 4491 4492
refl 4467
law 4494
subst 4470 4466 4266 4493 4495
spec 1130 4221 1132
subst 4465 4467 4267 4496 4497
refl 4461
law 4499
subst 4464 4460 4267 4498 4500
spec 1130 4222 1132
subst 4459 4461 4268 4501 4502
refl 4455
law 4504
subst 4458 4454 4268 4503 4505
spec 1130 4223 1132
subst 4453 4455 4269 4506 4507
refl 4449
law 4509
subst 4452 4448 4269 4508 4510
spec 1130 4224 1132
subst 4447 4449 4270 4511 4512
refl 4443
law 4514
subst 4446 4442 4270 4513 4515
spec 1130 4225 1132
subst 4441 4443 4271 4516 4517
refl 4437
law 4519
subst 4440 4436 4271 4518 4520
spec 1130 4226 1132
subst 4435 4437 4272 4521 4522
refl 4431
law 4524
subst 4434 4430 4272 4523 4525
spec 1130 4227 1132
subst 4429 4431 4273 4526 4527
refl 4425
law 4529
subst 4428 4424 4273 4528 4530
spec 1130 4228 1132
subst 4423 4425 4274 4531 4532
refl 4419
law 4534
subst 4422 4418 4274 4533 4535
spec 1130 4229 1132
subst 4417 4419 4275 4536 4537
refl 4413
law 4539
subst 4416 4412 4275 4538 4540
spec 1998 4230 2000
subst 4263 4413 4276 4541 4542
subst 4263 4276 3802 4411 4543
refl 4259
law 4545
subst 4262 4258 3802 4544 4546
spec 3252 4230 3253
subst 4257 4259 3803 4547 4548
refl 4253
law 4550
subst 4256 4252 3803 4549 4551
spec 3261 4230 3262
subst 4251 4253 3804 4552 4553
refl 4247
law 4555
subst 4250 4246 3804 4554 4556
spec 3270 4230 3271
subst 4245 4247 3805 4557 4558
* 1046 2353
+ 3274 4560
* 2625 2357
+ 3277 4562
= 4563 1
+ 2353 4560
+ 2357 4562
= 4566 3268
= 4562 1
+ 51 2577
+ 51 4569
+ 51 4570
+ 51 4571
+ 51 4572
+ 51 4573
+ 51 4574
+ 51 4575
+ 51 4576
+ 2353 4577
+ 51 2699
+ 51 4579
+ 51 4580
+ 51 4581
+ 51 4582
+ 51 4583
+ 51 4584
+ 51 4585
+ 51 4586
+ 2357 4587
= 4588 1
+ 1468 4577
+ 51 4590
+ 1471 4587
+ 51 4592
= 4593 215
= 4592 1
+ 1467 4577
+ 51 4596
+ 1470 4587
+ 51 4598
= 4599 215
= 4598 1
+ 1036 4577
+ 51 4602
+ 1072 4587
+ 51 4604
= 4605 215
= 4604 1
+ 51 2578
+ 51 4608
+ 51 4609
+ 51 4610
+ 51 4611
+ 51 4612
+ 51 4613
+ 51 4614
+ 51 4615
+ 1 4616
+ 51 2700
+ 51 4618
+ 51 4619
+ 51 4620
+ 51 4621
+ 51 4622
+ 51 4623
+ 51 4624
+ 51 4625
+ 5 4626
= 4627 1
+ 1 4615
+ 51 4629
+ 5 4625
+ 51 4631
= 4632 215
= 4631 1
+ 1 4614
+ 51 4635
+ 5 4624
+ 51 4637
= 4638 215
= 4637 1
+ 1 4613
+ 51 4641
+ 5 4623
+ 51 4643
= 4644 215
= 4643 1
+ 1 4612
+ 51 4647
+ 5 4622
+ 51 4649
= 4650 215
= 4649 1
+ 1 4611
+ 51 4653
+ 5 4621
+ 51 4655
= 4656 215
= 4655 1
+ 1 4610
+ 51 4659
+ 5 4620
+ 51 4661
= 4662 215
= 4661 1
+ 1 4609
+ 51 4665
+ 5 4619
+ 51 4667
= 4668 215
= 4667 1
+ 1 4608
+ 51 4671
+ 5 4618
+ 51 4673
= 4674 215
spec 1130 2578 1132
refl 4672
law 4677
subst 4675 4671 4219 4676 4678
spec 1130 4608 1132
subst 4670 4672 4220 4679 4680
refl 4666
law 4682
subst 4669 4665 4220 4681 4683
spec 1130 4609 1132
subst 4664 4666 4221 4684 4685
refl 4660
law 4687
subst 4663 4659 4221 4686 4688
spec 1130 4610 1132
subst 4658 4660 4222 4689 4690
refl 4654
law 4692
subst 4657 4653 4222 4691 4693
spec 1130 4611 1132
subst 4652 4654 4223 4694 4695
refl 4648
law 4697
subst 4651 4647 4223 4696 4698
spec 1130 4612 1132
subst 4646 4648 4224 4699 4700
refl 4642
law 4702
subst 4645 4641 4224 4701 4703
spec 1130 4613 1132
subst 4640 4642 4225 4704 4705
refl 4636
law 4707
subst 4639 4635 4225 4706 4708
spec 1130 4614 1132
subst 4634 4636 4226 4709 4710
refl 4630
law 4712
subst 4633 4629 4226 4711 4713
spec 1130 4615 1132
subst 4628 4630 4227 4714 4715
+ 1 4577
+ 1 4717
+ 5 4587
+ 5 4719
= 4720 8
= 4719 1
+ 1 4576
+ 51 4723
+ 5 4586
+ 51 4725
= 4726 215
= 4725 1
+ 1 4575
+ 51 4729
+ 5 4585
+ 51 4731
= 4732 215
= 4731 1
+ 1 4574
+ 51 4735
+ 5 4584
+ 51 4737
= 4738 215
= 4737 1
+ 1 4573
+ 51 4741
+ 5 4583
+ 51 4743
= 4744 215
= 4743 1
+ 1 4572
+ 51 4747
+ 5 4582
+ 51 4749
= 4750 215
= 4749 1
+ 1 4571
+ 51 4753
+ 5 4581
+ 51 4755
= 4756 215
= 4755 1
+ 1 4570
+ 51 4759
+ 5 4580
+ 51 4761
= 4762 215
= 4761 1
+ 1 4569
+ 51 4765
+ 5 4579
+ 51 4767
= 4768 215
spec 1130 2577 1132
refl 4766
law 4771
subst 4769 4765 4608 4770 4772
spec 1130 4569 1132
subst 4764 4766 4609 4773 4774
refl 4760
law 4776
subst 4763 4759 4609 4775 4777
spec 1130 4570 1132
subst 4758 4760 4610 4778 4779
refl 4754
law 4781
subst 4757 4753 4610 4780 4782
spec 1130 4571 1132
subst 4752 4754 4611 4783 4784
refl 4748
law 4786
subst 4751 4747 4611 4785 4787
spec 1130 4572 1132
subst 4746 4748 4612 4788 4789
refl 4742
law 4791
subst 4745 4741 4612 4790 4792
spec 1130 4573 1132
subst 4740 4742 4613 4793 4794
refl 4736
law 4796
subst 4739 4735 4613 4795 4797
spec 1130 4574 1132
subst 4734 4736 4614 4798 4799
refl 4730
law 4801
subst 4733 4729 4614 4800 4802
spec 1130 4575 1132
subst 4728 4730 4615 4803 4804
refl 4724
law 4806
subst 4727 4723 4615 4805 4807
spec 1130 4576 1132
subst 4722 4724 4616 4808 4809
refl 4718
law 4811
subst 4721 4717 4616 4810 4812
spec 1998 4577 2000
subst 4607 4718 4617 4813 4814
subst 4607 4617 4227 4716 4815
refl 4603
law 4817
subst 4606 4602 4227 4816 4818
spec 3252 4577 3253
subst 4601 4603 4228 4819 4820
refl 4597
law 4822
subst 4600 4596 4228 4821 4823
spec 3261 4577 3262
subst 4595 4597 4229 4824 4825
refl 4591
law 4827
subst 4594 4590 4229 4826 4828
spec 3270 4577 3271
subst 4589 4591 4230 4829 4830
* 1045 2353
+ 3274 4832
* 2624 2357
+ 3277 4834
= 4835 1
+ 2353 4832
+ 2357 4834
= 4838 3268
= 4834 1
+ 51 2575
+ 51 4841
+ 51 4842
+ 51 4843
+ 51 4844
+ 51 4845
+ 2353 4846
+ 51 2697
+ 51 4848
+ 51 4849
+ 51 4850
+ 51 4851
+ 51 4852
+ 2357 4853
= 4854 1
+ 1468 4846
+ 51 4856
+ 1471 4853
+ 51 4858
= 4859 215
= 4858 1
+ 1467 4846
+ 51 4862
+ 1470 4853
+ 51 4864
= 4865 215
= 4864 1
+ 1036 4846
+ 51 4868
+ 1072 4853
+ 51 4870
= 4871 215
= 4870 1
+ 51 2576
+ 51 4874
+ 51 4875
+ 51 4876
+ 51 4877
+ 51 4878
+ 1 4879
+ 51 2698
+ 51 4881
+ 51 4882
+ 51 4883
+ 51 4884
+ 51 4885
+ 5 4886
= 4887 1
+ 1 4878
+ 51 4889
+ 5 4885
+ 51 4891
= 4892 215
= 4891 1
+ 1 4877
+ 51 4895
+ 5 4884
+ 51 4897
= 4898 215
= 4897 1
+ 1 4876
+ 51 4901
+ 5 4883
+ 51 4903
= 4904 215
= 4903 1
+ 1 4875
+ 51 4907
+ 5 4882
+ 51 4909
= 4910 215
= 4909 1
+ 1 4874
+ 51 4913
+ 5 4881
+ 51 4915
= 4916 215
spec 1130 2576 1132
refl 4914
law 4919
subst 4917 4913 4569 4918 4920
spec 1130 4874 1132
subst 4912 4914 4570 4921 4922
refl 4908
law 4924
subst 4911 4907 4570 4923 4925
spec 1130 4875 1132
subst 4906 4908 4571 4926 4927
refl 4902
law 4929
subst 4905 4901 4571 4928 4930
spec 1130 4876 1132
subst 4900 4902 4572 4931 4932
refl 4896
law 4934
subst 4899 4895 4572 4933 4935
spec 1130 4877 1132
subst 4894 4896 4573 4936 4937
refl 4890
law 4939
subst 4893 4889 4573 4938 4940
spec 1130 4878 1132
subst 4888 4890 4574 4941 4942
+ 1 4846
+ 1 4944
+ 5 4853
+ 5 4946
= 4947 8
= 4946 1
+ 1 4845
+ 51 4950
+ 5 4852
+ 51 4952
= 4953 215
= 4952 1
+ 1 4844
+ 51 4956
+ 5 4851
+ 51 4958
= 4959 215
= 4958 1
+ 1 4843
+ 51 4962
+ 5 4850
+ 51 4964
= 4965 215
= 4964 1
+ 1 4842
+ 51 4968
+ 5 4849
+ 51 4970
= 4971 215
= 4970 1
+ 1 4841
+ 51 4974
+ 5 4848
+ 51 4976
= 4977 215
spec 1130 2575 1132
refl 4975
law 4980
subst 4978 4974 4874 4979 4981
spec 1130 4841 1132
subst 4973 4975 4875 4982 4983
refl 4969
law 4985
subst 4972 4968 4875 4984 4986
spec 1130 4842 1132
subst 4967 4969 4876 4987 4988
refl 4963
law 4990
subst 4966 4962 4876 4989 4991
spec 1130 4843 1132
subst 4961 4963 4877 4992 4993
refl 4957
law 4995
subst 4960 4956 4877 4994 4996
spec 1130 4844 1132
subst 4955 4957 4878 4997 4998
refl 4951
law 5000
subst 4954 4950 4878 4999 5001
spec 1130 4845 1132
subst 4949 4951 4879 5002 5003
refl 4945
law 5005
subst 4948 4944 4879 5004 5006
spec 1998 4846 2000
subst 4873 4945 4880 5007 5008
subst 4873 4880 4574 4943 5009
refl 4869
law 5011
subst 4872 4868 4574 5010 5012
spec 3252 4846 3253
subst 4867 4869 4575 5013 5014
refl 4863
law 5016
subst 4866 4862 4575 5015 5017
spec 3261 4846 3262
subst 4861 4863 4576 5018 5019
refl 4857
law 5021
subst 4860 4856 4576 5020 5022
spec 3270 4846 3271
subst 4855 4857 4577 5023 5024
* 1044 2353
+ 3274 5026
* 2623 2357
+ 3277 5028
= 5029 1
+ 2353 5026
+ 2357 5028
= 5032 3268
= 5028 1
+ 51 2573
+ 51 5035
+ 51 5036
+ 2353 5037
+ 51 2695
+ 51 5039
+ 51 5040
+ 2357 5041
= 5042 1
+ 1468 5037
+ 51 5044
+ 1471 5041
+ 51 5046
= 5047 215
= 5046 1
+ 1467 5037
+ 51 5050
+ 1470 5041
+ 51 5052
= 5053 215
= 5052 1
+ 1036 5037
+ 51 5056
+ 1072 5041
+ 51 5058
= 5059 215
= 5058 1
+ 51 2574
+ 51 5062
+ 51 5063
+ 1 5064
+ 51 2696
+ 51 5066
+ 51 5067
+ 5 5068
= 5069 1
+ 1 5063
+ 51 5071
+ 5 5067
+ 51 5073
= 5074 215
= 5073 1
+ 1 5062
+ 51 5077
+ 5 5066
+ 51 5079
= 5080 215
spec 1130 2574 1132
refl 5078
law 5083
subst 5081 5077 4841 5082 5084
spec 1130 5062 1132
subst 5076 5078 4842 5085 5086
refl 5072
law 5088
subst 5075 5071 4842 5087 5089
spec 1130 5063 1132
subst 5070 5072 4843 5090 5091
+ 1 5037
+ 1 5093
+ 5 5041
+ 5 5095
= 5096 8
= 5095 1
+ 1 5036
+ 51 5099
+ 5 5040
+ 51 5101
= 5102 215
= 5101 1
+ 1 5035
+ 51 5105
+ 5 5039
+ 51 5107
= 5108 215
spec 1130 2573 1132
refl 5106
law 5111
subst 5109 5105 5062 5110 5112
spec 1130 5035 1132
subst 5104 5106 5063 5113 5114
refl 5100
law 5116
subst 5103 5099 5063 5115 5117
spec 1130 5036 1132
subst 5098 5100 5064 5118 5119
refl 5094
law 5121
subst 5097 5093 5064 5120 5122
spec 1998 5037 2000
subst 5061 5094 5065 5123 5124
subst 5061 5065 4843 5092 5125
refl 5057
law 5127
subst 5060 5056 4843 5126 5128
spec 3252 5037 3253
subst 5055 5057 4844 5129 5130
refl 5051
law 5132
subst 5054 5050 4844 5131 5133
spec 3261 5037 3262
subst 5049 5051 4845 5134 5135
refl 5045
law 5137
subst 5048 5044 4845 5136 5138
spec 3270 5037 3271
subst 5043 5045 4846 5139 5140
* 1043 2353
+ 3274 5142
* 2622 2357
+ 3277 5144
= 5145 1
+ 2353 5142
+ 2357 5144
= 5148 3268
= 5144 1
+ 2353 2571
+ 2357 2693
= 5152 1
+ 1468 2571
+ 51 5154
+ 1471 2693
+ 51 5156
= 5157 215
= 5156 1
+ 1467 2571
+ 51 5160
+ 1470 2693
+ 51 5162
= 5163 215
= 5162 1
+ 1036 2571
+ 51 5166
+ 1072 2693
+ 51 5168
= 5169 215
spec 1998 2571 2000
refl 5167
law 5172
subst 5170 5166 2573 5171 5173
spec 3252 2571 3253
subst 5165 5167 5035 5174 5175
refl 5161
law 5177
subst 5164 5160 5035 5176 5178
spec 3261 2571 3262
subst 5159 5161 5036 5179 5180
refl 5155
law 5182
subst 5158 5154 5036 5181 5183
spec 3270 2571 3271
subst 5153 5155 5037 5184 5185
* 1042 2353
+ 3274 5187
* 2621 2357
+ 3277 5189
= 5190 1
+ 2353 5187
+ 2357 5189
= 5193 3268
= 5189 1
+ 1 2533
+ 1 5196
+ 1 5197
+ 1 2545
+ 1 5199
+ 1 5200
+ 1 5201
+ 1 5202
+ 1 5203
+ 1 5204
+ 1 5205
+ 1 5206
+ 1 5207
+ 1 5208
+ 1 5209
+ 1 5210
+ 1 5211
+ 1 5212
+ 1 5213
+ 1 5214
+ 1 5215
+ 1 5216
+ 1 5217
+ 1 5218
+ 5198 5219
+ 5 2655
+ 5 5221
+ 5 5222
+ 5 2667
+ 5 5224
+ 5 5225
+ 5 5226
+ 5 5227
+ 5 5228
+ 5 5229
+ 5 5230
+ 5 5231
+ 5 5232
+ 5 5233
+ 5 5234
+ 5 5235
+ 5 5236
+ 5 5237
+ 5 5238
+ 5 5239
+ 5 5240
+ 5 5241
+ 5 5242
+ 5 5243
+ 5223 5244
= 5245 1
+ 5197 5219
+ 1 5247
+ 5222 5244
+ 5 5249
= 5250 8
= 5249 1
+ 5196 5219
+ 1 5253
+ 5221 5244
+ 5 5255
= 5256 8
= 5255 1
+ 2533 5219
+ 1 5259
+ 2655 5244
+ 5 5261
= 5262 8
= 5261 1
+ 1 2546
+ 1 5265
+ 1 5266
+ 1 5267
+ 1 5268
+ 1 5269
+ 1 5270
+ 1 5271
+ 1 5272
+ 1 5273
+ 1 5274
+ 1 5275
+ 1 5276
+ 1 5277
+ 1 5278
+ 1 5279
+ 1 5280
+ 1 5281
+ 1 5282
+ 1 5283
+ 1 5284
+ 2532 5285
+ 5 2668
+ 5 5287
+ 5 5288
+ 5 5289
+ 5 5290
+ 5 5291
+ 5 5292
+ 5 5293
+ 5 5294
+ 5 5295
+ 5 5296
+ 5 5297
+ 5 5298
+ 5 5299
+ 5 5300
+ 5 5301
+ 5 5302
+ 5 5303
+ 5 5304
+ 5 5305
+ 5 5306
+ 2654 5307
= 5308 1
+ 2532 5284
+ 1 5310
+ 2654 5306
+ 5 5312
= 5313 8
= 5312 1
+ 2532 5283
+ 1 5316
+ 2654 5305
+ 5 5318
= 5319 8
= 5318 1
+ 2532 5282
+ 1 5322
+ 2654 5304
+ 5 5324
= 5325 8
= 5324 1
+ 2532 5281
+ 1 5328
+ 2654 5303
+ 5 5330
= 5331 8
= 5330 1
+ 2532 5280
+ 1 5334
+ 2654 5302
+ 5 5336
= 5337 8
= 5336 1
+ 2532 5279
+ 1 5340
+ 2654 5301
+ 5 5342
= 5343 8
= 5342 1
+ 2532 5278
+ 1 5346
+ 2654 5300
+ 5 5348
= 5349 8
= 5348 1
+ 2532 5277
+ 1 5352
+ 2654 5299
+ 5 5354
= 5355 8
= 5354 1
+ 2532 5276
+ 1 5358
+ 2654 5298
+ 5 5360
= 5361 8
= 5360 1
+ 2532 5275
+ 1 5364
+ 2654 5297
+ 5 5366
= 5367 8
= 5366 1
+ 2532 5274
+ 1 5370
+ 2654 5296
+ 5 5372
= 5373 8
= 5372 1
+ 2532 5273
+ 1 5376
+ 2654 5295
+ 5 5378
= 5379 8
= 5378 1
+ 2532 5272
+ 1 5382
+ 2654 5294
+ 5 5384
= 5385 8
= 5384 1
+ 2532 5271
+ 1 5388
+ 2654 5293
+ 5 5390
= 5391 8
= 5390 1
+ 2532 5270
+ 1 5394
+ 2654 5292
+ 5 5396
= 5397 8
= 5396 1
+ 2532 5269
+ 1 5400
+ 2654 5291
+ 5 5402
= 5403 8
= 5402 1
+ 2532 5268
+ 1 5406
+ 2654 5290
+ 5 5408
= 5409 8
= 5408 1
+ 2532 5267
+ 1 5412
+ 2654 5289
+ 5 5414
= 5415 8
= 5414 1
+ 2532 5266
+ 1 5418
+ 2654 5288
+ 5 5420
= 5421 8
= 5420 1
+ 2532 5265
+ 1 5424
+ 2654 5287
+ 5 5426
= 5427 8
+ 2654 8
+ 2654 1
+ 5 5430
= 5429 5431
+ 396 8
+ 396 1
+ 5 5434
= 5433 5435
all 5436
spec 34 2532 569
spec 5437 1 5438
spec 5432 2546 5439
refl 5425
law 5441
subst 5428 5424 2548 5440 5442
spec 5432 5265 5439
subst 5423 5425 2549 5443 5444
refl 5419
law 5446
subst 5422 5418 2549 5445 5447
spec 5432 5266 5439
subst 5417 5419 2550 5448 5449
refl 5413
law 5451
subst 5416 5412 2550 5450 5452
spec 5432 5267 5439
subst 5411 5413 2551 5453 5454
refl 5407
law 5456
subst 5410 5406 2551 5455 5457
spec 5432 5268 5439
subst 5405 5407 2552 5458 5459
refl 5401
law 5461
subst 5404 5400 2552 5460 5462
spec 5432 5269 5439
subst 5399 5401 2553 5463 5464
refl 5395
law 5466
subst 5398 5394 2553 5465 5467
spec 5432 5270 5439
subst 5393 5395 2554 5468 5469
refl 5389
law 5471
subst 5392 5388 2554 5470 5472
spec 5432 5271 5439
subst 5387 5389 2555 5473 5474
refl 5383
law 5476
subst 5386 5382 2555 5475 5477
spec 5432 5272 5439
subst 5381 5383 2556 5478 5479
refl 5377
law 5481
subst 5380 5376 2556 5480 5482
spec 5432 5273 5439
subst 5375 5377 2557 5483 5484
refl 5371
law 5486
subst 5374 5370 2557 5485 5487
spec 5432 5274 5439
subst 5369 5371 2558 5488 5489
refl 5365
law 5491
subst 5368 5364 2558 5490 5492
spec 5432 5275 5439
subst 5363 5365 2559 5493 5494
refl 5359
law 5496
subst 5362 5358 2559 5495 5497
spec 5432 5276 5439
subst 5357 5359 2560 5498 5499
refl 5353
law 5501
subst 5356 5352 2560 5500 5502
spec 5432 5277 5439
subst 5351 5353 2561 5503 5504
refl 5347
law 5506
subst 5350 5346 2561 5505 5507
spec 5432 5278 5439
subst 5345 5347 2562 5508 5509
refl 5341
law 5511
subst 5344 5340 2562 5510 5512
spec 5432 5279 5439
subst 5339 5341 2563 5513 5514
refl 5335
law 5516
subst 5338 5334 2563 5515 5517
spec 5432 5280 5439
subst 5333 5335 2564 5518 5519
refl 5329
law 5521
subst 5332 5328 2564 5520 5522
spec 5432 5281 5439
subst 5327 5329 2565 5523 5524
refl 5323
law 5526
subst 5326 5322 2565 5525 5527
spec 5432 5282 5439
subst 5321 5323 2566 5528 5529
refl 5317
law 5531
subst 5320 5316 2566 5530 5532
spec 5432 5283 5439
subst 5315 5317 2567 5533 5534
refl 5311
law 5536
subst 5314 5310 2567 5535 5537
spec 5432 5284 5439
subst 5309 5311 2568 5538 5539
+ 2532 5219
+ 2532 5541
+ 2654 5244
+ 2654 5543
= 5544 5430
= 5543 1
+ 2532 5218
+ 1 5547
+ 2654 5243
+ 5 5549
= 5550 8
= 5549 1
+ 2532 5217
+ 1 5553
+ 2654 5242
+ 5 5555
= 5556 8
= 5555 1
+ 2532 5216
+ 1 5559
+ 2654 5241
+ 5 5561
= 5562 8
= 5561 1
+ 2532 5215
+ 1 5565
+ 2654 5240
+ 5 5567
= 5568 8
= 5567 1
+ 2532 5214
+ 1 5571
+ 2654 5239
+ 5 5573
= 5574 8
= 5573 1
+ 2532 5213
+ 1 5577
+ 2654 5238
+ 5 5579
= 5580 8
= 5579 1
+ 2532 5212
+ 1 5583
+ 2654 5237
+ 5 5585
= 5586 8
= 5585 1
+ 2532 5211
+ 1 5589
+ 2654 5236
+ 5 5591
= 5592 8
= 5591 1
+ 2532 5210
+ 1 5595
+ 2654 5235
+ 5 5597
= 5598 8
= 5597 1
+ 2532 5209
+ 1 5601
+ 2654 5234
+ 5 5603
= 5604 8
= 5603 1
+ 2532 5208
+ 1 5607
+ 2654 5233
+ 5 5609
= 5610 8
= 5609 1
+ 2532 5207
+ 1 5613
+ 2654 5232
+ 5 5615
= 5616 8
= 5615 1
+ 2532 5206
+ 1 5619
+ 2654 5231
+ 5 5621
= 5622 8
= 5621 1
+ 2532 5205
+ 1 5625
+ 2654 5230
+ 5 5627
= 5628 8
= 5627 1
+ 2532 5204
+ 1 5631
+ 2654 5229
+ 5 5633
= 5634 8
= 5633 1
+ 2532 5203
+ 1 5637
+ 2654 5228
+ 5 5639
= 5640 8
= 5639 1
+ 2532 5202
+ 1 5643
+ 2654 5227
+ 5 5645
= 5646 8
= 5645 1
+ 2532 5201
+ 1 5649
+ 2654 5226
+ 5 5651
= 5652 8
= 5651 1
+ 2532 5200
+ 1 5655
+ 2654 5225
+ 5 5657
= 5658 8
= 5657 1
+ 2532 5199
+ 1 5661
+ 2654 5224
+ 5 5663
= 5664 8
spec 5432 2545 5439
refl 5662
law 5667
subst 5665 5661 5265 5666 5668
spec 5432 5199 5439
subst 5660 5662 5266 5669 5670
refl 5656
law 5672
subst 5659 5655 5266 5671 5673
spec 5432 5200 5439
subst 5654 5656 5267 5674 5675
refl 5650
law 5677
subst 5653 5649 5267 5676 5678
spec 5432 5201 5439
subst 5648 5650 5268 5679 5680
refl 5644
law 5682
subst 5647 5643 5268 5681 5683
spec 5432 5202 5439
subst 5642 5644 5269 5684 5685
refl 5638
law 5687
subst 5641 5637 5269 5686 5688
spec 5432 5203 5439
subst 5636 5638 5270 5689 5690
refl 5632
law 5692
subst 5635 5631 5270 5691 5693
spec 5432 5204 5439
subst 5630 5632 5271 5694 5695
refl 5626
law 5697
subst 5629 5625 5271 5696 5698
spec 5432 5205 5439
subst 5624 5626 5272 5699 5700
refl 5620
law 5702
subst 5623 5619 5272 5701 5703
spec 5432 5206 5439
subst 5618 5620 5273 5704 5705
refl 5614
law 5707
subst 5617 5613 5273 5706 5708
spec 5432 5207 5439
subst 5612 5614 5274 5709 5710
refl 5608
law 5712
subst 5611 5607 5274 5711 5713
spec 5432 5208 5439
subst 5606 5608 5275 5714 5715
refl 5602
law 5717
subst 5605 5601 5275 5716 5718
spec 5432 5209 5439
subst 5600 5602 5276 5719 5720
refl 5596
law 5722
subst 5599 5595 5276 5721 5723
spec 5432 5210 5439
subst 5594 5596 5277 5724 5725
refl 5590
law 5727
subst 5593 5589 5277 5726 5728
spec 5432 5211 5439
subst 5588 5590 5278 5729 5730
refl 5584
law 5732
subst 5587 5583 5278 5731 5733
spec 5432 5212 5439
subst 5582 5584 5279 5734 5735
refl 5578
law 5737
subst 5581 5577 5279 5736 5738
spec 5432 5213 5439
subst 5576 5578 5280 5739 5740
refl 5572
law 5742
subst 5575 5571 5280 5741 5743
spec 5432 5214 5439
subst 5570 5572 5281 5744 5745
refl 5566
law 5747
subst 5569 5565 5281 5746 5748
spec 5432 5215 5439
subst 5564 5566 5282 5749 5750
refl 5560
law 5752
subst 5563 5559 5282 5751 5753
spec 5432 5216 5439
subst 5558 5560 5283 5754 5755
refl 5554
law 5757
subst 5557 5553 5283 5756 5758
spec 5432 5217 5439
subst 5552 5554 5284 5759 5760
refl 5548
law 5762
subst 5551 5547 5284 5761 5763
spec 5432 5218 5439
subst 5546 5548 5285 5764 5765
refl 5542
law 5767
subst 5545 5541 5285 5766 5768
+ 2655 1
+ 2654 5430
= 5770 5771
+ 396 5
+ 5773 1
= 5774 5433
all 5775
spec 23 2532 569
spec 5776 2532 5777
spec 5772 5219 5778
subst 5264 5542 5286 5769 5779
subst 5264 5286 2568 5540 5780
refl 5260
law 5782
subst 5263 5259 2568 5781 5783
+ 5221 1
+ 5 5770
= 5785 5786
spec 22 2533 1999
spec 5787 5219 5788
subst 5258 5260 2569 5784 5789
refl 5254
law 5791
subst 5257 5253 2569 5790 5792
+ 5222 1
+ 5 5785
= 5794 5795
spec 22 5196 1999
spec 5796 5219 5797
subst 5252 5254 2570 5793 5798
refl 5248
law 5800
subst 5251 5247 2570 5799 5801
+ 5223 1
+ 5 5794
= 5803 5804
spec 22 5197 1999
spec 5805 5219 5806
subst 5246 5248 2571 5802 5807
* 1 2353
* 1041 2353
+ 5809 5810
* 5 2357
* 1077 2357
+ 5812 5813
= 5814 1
+ 5198 5810
+ 5223 5813
= 5817 5803
= 5813 1
+ 1 2543
+ 1 5820
+ 1 5821
+ 1 5822
+ 1 5823
+ 1 5824
+ 1 5825
+ 1 5826
+ 1 5827
+ 1 5828
+ 1 5829
+ 1 5830
+ 1 5831
+ 1 5832
+ 1 5833
+ 1 5834
+ 1 5835
+ 1 5836
+ 5198 5837
+ 5 2665
+ 5 5839
+ 5 5840
+ 5 5841
+ 5 5842
+ 5 5843
+ 5 5844
+ 5 5845
+ 5 5846
+ 5 5847
+ 5 5848
+ 5 5849
+ 5 5850
+ 5 5851
+ 5 5852
+ 5 5853
+ 5 5854
+ 5 5855
+ 5223 5856
= 5857 1
+ 5197 5837
+ 1 5859
+ 5222 5856
+ 5 5861
= 5862 8
= 5861 1
+ 5196 5837
+ 1 5865
+ 5221 5856
+ 5 5867
= 5868 8
= 5867 1
+ 2533 5837
+ 1 5871
+ 2655 5856
+ 5 5873
= 5874 8
= 5873 1
+ 1 2544
+ 1 5877
+ 1 5878
+ 1 5879
+ 1 5880
+ 1 5881
+ 1 5882
+ 1 5883
+ 1 5884
+ 1 5885
+ 1 5886
+ 1 5887
+ 1 5888
+ 1 5889
+ 1 5890
+ 1 5891
+ 1 5892
+ 1 5893
+ 2532 5894
+ 5 2666
+ 5 5896
+ 5 5897
+ 5 5898
+ 5 5899
+ 5 5900
+ 5 5901
+ 5 5902
+ 5 5903
+ 5 5904
+ 5 5905
+ 5 5906
+ 5 5907
+ 5 5908
+ 5 5909
+ 5 5910
+ 5 5911
+ 5 5912
+ 2654 5913
= 5914 1
+ 2532 5893
+ 1 5916
+ 2654 5912
+ 5 5918
= 5919 8
= 5918 1
+ 2532 5892
+ 1 5922
+ 2654 5911
+ 5 5924
= 5925 8
= 5924 1
+ 2532 5891
+ 1 5928
+ 2654 5910
+ 5 5930
= 5931 8
= 5930 1
+ 2532 5890
+ 1 5934
+ 2654 5909
+ 5 5936
= 5937 8
= 5936 1
+ 2532 5889
+ 1 5940
+ 2654 5908
+ 5 5942
= 5943 8
= 5942 1
+ 2532 5888
+ 1 5946
+ 2654 5907
+ 5 5948
= 5949 8
= 5948 1
+ 2532 5887
+ 1 5952
+ 2654 5906
+ 5 5954
= 5955 8
= 5954 1
+ 2532 5886
+ 1 5958
+ 2654 5905
+ 5 5960
= 5961 8
= 5960 1
+ 2532 5885
+ 1 5964
+ 2654 5904
+ 5 5966
= 5967 8
= 5966 1
+ 2532 5884
+ 1 5970
+ 2654 5903
+ 5 5972
= 5973 8
= 5972 1
+ 2532 5883
+ 1 5976
+ 2654 5902
+ 5 5978
= 5979 8
= 5978 1
+ 2532 5882
+ 1 5982
+ 2654 5901
+ 5 5984
= 5985 8
= 5984 1
+ 2532 5881
+ 1 5988
+ 2654 5900
+ 5 5990
= 5991 8
= 5990 1
+ 2532 5880
+ 1 5994
+ 2654 5899
+ 5 5996
= 5997 8
= 5996 1
+ 2532 5879
+ 1 6000
+ 2654 5898
+ 5 6002
= 6003 8
= 6002 1
+ 2532 5878
+ 1 6006
+ 2654 5897
+ 5 6008
= 6009 8
= 6008 1
+ 2532 5877
+ 1 6012
+ 2654 5896
+ 5 6014
= 6015 8
spec 5432 2544 5439
refl 6013
law 6018
subst 6016 6012 5199 6017 6019
spec 5432 5877 5439
subst 6011 6013 5200 6020 6021
refl 6007
law 6023
subst 6010 6006 5200 6022 6024
spec 5432 5878 5439
subst 6005 6007 5201 6025 6026
refl 6001
law 6028
subst 6004 6000 5201 6027 6029
spec 5432 5879 5439
subst 5999 6001 5202 6030 6031
refl 5995
law 6033
subst 5998 5994 5202 6032 6034
spec 5432 5880 5439
subst 5993 5995 5203 6035 6036
refl 5989
law 6038
subst 5992 5988 5203 6037 6039
spec 5432 5881 5439
subst 5987 5989 5204 6040 6041
refl 5983
law 6043
subst 5986 5982 5204 6042 6044
spec 5432 5882 5439
subst 5981 5983 5205 6045 6046
refl 5977
law 6048
subst 5980 5976 5205 6047 6049
spec 5432 5883 5439
subst 5975 5977 5206 6050 6051
refl 5971
law 6053
subst 5974 5970 5206 6052 6054
spec 5432 5884 5439
subst 5969 5971 5207 6055 6056
refl 5965
law 6058
subst 5968 5964 5207 6057 6059
spec 5432 5885 5439
subst 5963 5965 5208 6060 6061
refl 5959
law 6063
subst 5962 5958 5208 6062 6064
spec 5432 5886 5439
subst 5957 5959 5209 6065 6066
refl 5953
law 6068
subst 5956 5952 5209 6067 6069
spec 5432 5887 5439
subst 5951 5953 5210 6070 6071
refl 5947
law 6073
subst 5950 5946 5210 6072 6074
spec 5432 5888 5439
subst 5945 5947 5211 6075 6076
refl 5941
law 6078
subst 5944 5940 5211 6077 6079
spec 5432 5889 5439
subst 5939 5941 5212 6080 6081
refl 5935
law 6083
subst 5938 5934 5212 6082 6084
spec 5432 5890 5439
subst 5933 5935 5213 6085 6086
refl 5929
law 6088
subst 5932 5928 5213 6087 6089
spec 5432 5891 5439
subst 5927 5929 5214 6090 6091
refl 5923
law 6093
subst 5926 5922 5214 6092 6094
spec 5432 5892 5439
subst 5921 5923 5215 6095 6096
refl 5917
law 6098
subst 5920 5916 5215 6097 6099
spec 5432 5893 5439
subst 5915 5917 5216 6100 6101
+ 2532 5837
+ 2532 6103
+ 2654 5856
+ 2654 6105
= 6106 5430
= 6105 1
+ 2532 5836
+ 1 6109
+ 2654 5855
+ 5 6111
= 6112 8
= 6111 1
+ 2532 5835
+ 1 6115
+ 2654 5854
+ 5 6117
= 6118 8
= 6117 1
+ 2532 5834
+ 1 6121
+ 2654 5853
+ 5 6123
= 6124 8
= 6123 1
+ 2532 5833
+ 1 6127
+ 2654 5852
+ 5 6129
= 6130 8
= 6129 1
+ 2532 5832
+ 1 6133
+ 2654 5851
+ 5 6135
= 6136 8
= 6135 1
+ 2532 5831
+ 1 6139
+ 2654 5850
+ 5 6141
= 6142 8
= 6141 1
+ 2532 5830
+ 1 6145
+ 2654 5849
+ 5 6147
= 6148 8
= 6147 1
+ 2532 5829
+ 1 6151
+ 2654 5848
+ 5 6153
= 6154 8
= 6153 1
+ 2532 5828
+ 1 6157
+ 2654 5847
+ 5 6159
= 6160 8
= 6159 1
+ 2532 5827
+ 1 6163
+ 2654 5846
+ 5 6165
= 6166 8
= 6165 1
+ 2532 5826
+ 1 6169
+ 2654 5845
+ 5 6171
= 6172 8
= 6171 1
+ 2532 5825
+ 1 6175
+ 2654 5844
+ 5 6177
= 6178 8
= 6177 1
+ 2532 5824
+ 1 6181
+ 2654 5843
+ 5 6183
= 6184 8
= 6183 1
+ 2532 5823
+ 1 6187
+ 2654 5842
+ 5 6189
= 6190 8
= 6189 1
+ 2532 5822
+ 1 6193
+ 2654 5841
+ 5 6195
= 6196 8
= 6195 1
+ 2532 5821
+ 1 6199
+ 2654 5840
+ 5 6201
= 6202 8
= 6201 1
+ 2532 5820
+ 1 6205
+ 2654 5839
+ 5 6207
= 6208 8
spec 5432 2543 5439
refl 6206
law 6211
subst 6209 6205 5877 6210 6212
spec 5432 5820 5439
subst 6204 6206 5878 6213 6214
refl 6200
law 6216
subst 6203 6199 5878 6215 6217
spec 5432 5821 5439
subst 6198 6200 5879 6218 6219
refl 6194
law 6221
subst 6197 6193 5879 6220 6222
spec 5432 5822 5439
subst 6192 6194 5880 6223 6224
refl 6188
law 6226
subst 6191 6187 5880 6225 6227
spec 5432 5823 5439
subst 6186 6188 5881 6228 6229
refl 6182
law 6231
subst 6185 6181 5881 6230 6232
spec 5432 5824 5439
subst 6180 6182 5882 6233 6234
refl 6176
law 6236
subst 6179 6175 5882 6235 6237
spec 5432 5825 5439
subst 6174 6176 5883 6238 6239
refl 6170
law 6241
subst 6173 6169 5883 6240 6242
spec 5432 5826 5439
subst 6168 6170 5884 6243 6244
refl 6164
law 6246
subst 6167 6163 5884 6245 6247
spec 5432 5827 5439
subst 6162 6164 5885 6248 6249
refl 6158
law 6251
subst 6161 6157 5885 6250 6252
spec 5432 5828 5439
subst 6156 6158 5886 6253 6254
refl 6152
law 6256
subst 6155 6151 5886 6255 6257
spec 5432 5829 5439
subst 6150 6152 5887 6258 6259
refl 6146
law 6261
subst 6149 6145 5887 6260 6262
spec 5432 5830 5439
subst 6144 6146 5888 6263 6264
refl 6140
law 6266
subst 6143 6139 5888 6265 6267
spec 5432 5831 5439
subst 6138 6140 5889 6268 6269
refl 6134
law 6271
subst 6137 6133 5889 6270 6272
spec 5432 5832 5439
subst 6132 6134 5890 6273 6274
refl 6128
law 6276
subst 6131 6127 5890 6275 6277
spec 5432 5833 5439
subst 6126 6128 5891 6278 6279
refl 6122
law 6281
subst 6125 6121 5891 6280 6282
spec 5432 5834 5439
subst 6120 6122 5892 6283 6284
refl 6116
law 6286
subst 6119 6115 5892 6285 6287
spec 5432 5835 5439
subst 6114 6116 5893 6288 6289
refl 6110
law 6291
subst 6113 6109 5893 6290 6292
spec 5432 5836 5439
subst 6108 6110 5894 6293 6294
refl 6104
law 6296
subst 6107 6103 5894 6295 6297
spec 5772 5837 5778
subst 5876 6104 5895 6298 6299
subst 5876 5895 5216 6102 6300
refl 5872
law 6302
subst 5875 5871 5216 6301 6303
spec 5787 5837 5788
subst 5870 5872 5217 6304 6305
refl 5866
law 6307
subst 5869 5865 5217 6306 6308
spec 5796 5837 5797
subst 5864 5866 5218 6309 6310
refl 5860
law 6312
subst 5863 5859 5218 6311 6313
spec 5805 5837 5806
subst 5858 5860 5219 6314 6315
* 1040 2353
+ 5809 6317
* 1076 2357
+ 5812 6319
= 6320 1
+ 5198 6317
+ 5223 6319
= 6323 5803
= 6319 1
+ 1 2541
+ 1 6326
+ 1 6327
+ 1 6328
+ 1 6329
+ 1 6330
+ 1 6331
+ 1 6332
+ 1 6333
+ 1 6334
+ 1 6335
+ 1 6336
+ 1 6337
+ 1 6338
+ 1 6339
+ 5198 6340
+ 5 2663
+ 5 6342
+ 5 6343
+ 5 6344
+ 5 6345
+ 5 6346
+ 5 6347
+ 5 6348
+ 5 6349
+ 5 6350
+ 5 6351
+ 5 6352
+ 5 6353
+ 5 6354
+ 5 6355
+ 5223 6356
= 6357 1
+ 5197 6340
+ 1 6359
+ 5222 6356
+ 5 6361
= 6362 8
= 6361 1
+ 5196 6340
+ 1 6365
+ 5221 6356
+ 5 6367
= 6368 8
= 6367 1
+ 2533 6340
+ 1 6371
+ 2655 6356
+ 5 6373
= 6374 8
= 6373 1
+ 1 2542
+ 1 6377
+ 1 6378
+ 1 6379
+ 1 6380
+ 1 6381
+ 1 6382
+ 1 6383
+ 1 6384
+ 1 6385
+ 1 6386
+ 1 6387
+ 1 6388
+ 1 6389
+ 1 6390
+ 2532 6391
+ 5 2664
+ 5 6393
+ 5 6394
+ 5 6395
+ 5 6396
+ 5 6397
+ 5 6398
+ 5 6399
+ 5 6400
+ 5 6401
+ 5 6402
+ 5 6403
+ 5 6404
+ 5 6405
+ 5 6406
+ 2654 6407
= 6408 1
+ 2532 6390
+ 1 6410
+ 2654 6406
+ 5 6412
= 6413 8
= 6412 1
+ 2532 6389
+ 1 6416
+ 2654 6405
+ 5 6418
= 6419 8
= 6418 1
+ 2532 6388
+ 1 6422
+ 2654 6404
+ 5 6424
= 6425 8
= 6424 1
+ 2532 6387
+ 1 6428
+ 2654 6403
+ 5 6430
= 6431 8
= 6430 1
+ 2532 6386
+ 1 6434
+ 2654 6402
+ 5 6436
= 6437 8
= 6436 1
+ 2532 6385
+ 1 6440
+ 2654 6401
+ 5 6442
= 6443 8
= 6442 1
+ 2532 6384
+ 1 6446
+ 2654 6400
+ 5 6448
= 6449 8
= 6448 1
+ 2532 6383
+ 1 6452
+ 2654 6399
+ 5 6454
= 6455 8
= 6454 1
+ 2532 6382
+ 1 6458
+ 2654 6398
+ 5 6460
= 6461 8
= 6460 1
+ 2532 6381
+ 1 6464
+ 2654 6397
+ 5 6466
= 6467 8
= 6466 1
+ 2532 6380
+ 1 6470
+ 2654 6396
+ 5 6472
= 6473 8
= 6472 1
+ 2532 6379
+ 1 6476
+ 2654 6395
+ 5 6478
= 6479 8
= 6478 1
+ 2532 6378
+ 1 6482
+ 2654 6394
+ 5 6484
= 6485 8
= 6484 1
+ 2532 6377
+ 1 6488
+ 2654 6393
+ 5 6490
= 6491 8
spec 5432 2542 5439
refl 6489
law 6494
subst 6492 6488 5820 6493 6495
spec 5432 6377 5439
subst 6487 6489 5821 6496 6497
refl 6483
law 6499
subst 6486 6482 5821 6498 6500
spec 5432 6378 5439
subst 6481 6483 5822 6501 6502
refl 6477
law 6504
subst 6480 6476 5822 6503 6505
spec 5432 6379 5439
subst 6475 6477 5823 6506 6507
refl 6471
law 6509
subst 6474 6470 5823 6508 6510
spec 5432 6380 5439
subst 6469 6471 5824 6511 6512
refl 6465
law 6514
subst 6468 6464 5824 6513 6515
spec 5432 6381 5439
subst 6463 6465 5825 6516 6517
refl 6459
law 6519
subst 6462 6458 5825 6518 6520
spec 5432 6382 5439
subst 6457 6459 5826 6521 6522
refl 6453
law 6524
subst 6456 6452 5826 6523 6525
spec 5432 6383 5439
subst 6451 6453 5827 6526 6527
refl 6447
law 6529
subst 6450 6446 5827 6528 6530
spec 5432 6384 5439
subst 6445 6447 5828 6531 6532
refl 6441
law 6534
subst 6444 6440 5828 6533 6535
spec 5432 6385 5439
subst 6439 6441 5829 6536 6537
refl 6435
law 6539
subst 6438 6434 5829 6538 6540
spec 5432 6386 5439
subst 6433 6435 5830 6541 6542
refl 6429
law 6544
subst 6432 6428 5830 6543 6545
spec 5432 6387 5439
subst 6427 6429 5831 6546 6547
refl 6423
law 6549
subst 6426 6422 5831 6548 6550
spec 5432 6388 5439
subst 6421 6423 5832 6551 6552
refl 6417
law 6554
subst 6420 6416 5832 6553 6555
spec 5432 6389 5439
subst 6415 6417 5833 6556 6557
refl 6411
law 6559
subst 6414 6410 5833 6558 6560
spec 5432 6390 5439
subst 6409 6411 5834 6561 6562
+ 2532 6340
+ 2532 6564
+ 2654 6356
+ 2654 6566
= 6567 5430
= 6566 1
+ 2532 6339
+ 1 6570
+ 2654 6355
+ 5 6572
= 6573 8
= 6572 1
+ 2532 6338
+ 1 6576
+ 2654 6354
+ 5 6578
= 6579 8
= 6578 1
+ 2532 6337
+ 1 6582
+ 2654 6353
+ 5 6584
= 6585 8
= 6584 1
+ 2532 6336
+ 1 6588
+ 2654 6352
+ 5 6590
= 6591 8
= 6590 1
+ 2532 6335
+ 1 6594
+ 2654 6351
+ 5 6596
= 6597 8
= 6596 1
+ 2532 6334
+ 1 6600
+ 2654 6350
+ 5 6602
= 6603 8
= 6602 1
+ 2532 6333
+ 1 6606
+ 2654 6349
+ 5 6608
= 6609 8
= 6608 1
+ 2532 6332
+ 1 6612
+ 2654 6348
+ 5 6614
= 6615 8
= 6614 1
+ 2532 6331
+ 1 6618
+ 2654 6347
+ 5 6620
= 6621 8
= 6620 1
+ 2532 6330
+ 1 6624
+ 2654 6346
+ 5 6626
= 6627 8
= 6626 1
+ 2532 6329
+ 1 6630
+ 2654 6345
+ 5 6632
= 6633 8
= 6632 1
+ 2532 6328
+ 1 6636
+ 2654 6344
+ 5 6638
= 6639 8
= 6638 1
+ 2532 6327
+ 1 6642
+ 2654 6343
+ 5 6644
= 6645 8
= 6644 1
+ 2532 6326
+ 1 6648
+ 2654 6342
+ 5 6650
= 6651 8
spec 5432 2541 5439
refl 6649
law 6654
subst 6652 6648 6377 6653 6655
spec 5432 6326 5439
subst 6647 6649 6378 6656 6657
refl 6643
law 6659
subst 6646 6642 6378 6658 6660
spec 5432 6327 5439
subst 6641 6643 6379 6661 6662
refl 6637
law 6664
subst 6640 6636 6379 6663 6665
spec 5432 6328 5439
subst 6635 6637 6380 6666 6667
refl 6631
law 6669
subst 6634 6630 6380 6668 6670
spec 5432 6329 5439
subst 6629 6631 6381 6671 6672
refl 6625
law 6674
subst 6628 6624 6381 6673 6675
spec 5432 6330 5439
subst 6623 6625 6382 6676 6677
refl 6619
law 6679
subst 6622 6618 6382 6678 6680
spec 5432 6331 5439
subst 6617 6619 6383 6681 6682
refl 6613
law 6684
subst 6616 6612 6383 6683 6685
spec 5432 6332 5439
subst 6611 6613 6384 6686 6687
refl 6607
law 6689
subst 6610 6606 6384 6688 6690
spec 5432 6333 5439
subst 6605 6607 6385 6691 6692
refl 6601
law 6694
subst 6604 6600 6385 6693 6695
spec 5432 6334 5439
subst 6599 6601 6386 6696 6697
refl 6595
law 6699
subst 6598 6594 6386 6698 6700
spec 5432 6335 5439
subst 6593 6595 6387 6701 6702
refl 6589
law 6704
subst 6592 6588 6387 6703 6705
spec 5432 6336 5439
subst 6587 6589 6388 6706 6707
refl 6583
law 6709
subst 6586 6582 6388 6708 6710
spec 5432 6337 5439
subst 6581 6583 6389 6711 6712
refl 6577
law 6714
subst 6580 6576 6389 6713 6715
spec 5432 6338 5439
subst 6575 6577 6390 6716 6717
refl 6571
law 6719
subst 6574 6570 6390 6718 6720
spec 5432 6339 5439
subst 6569 6571 6391 6721 6722
refl 6565
law 6724
subst 6568 6564 6391 6723 6725
spec 5772 6340 5778
subst 6376 6565 6392 6726 6727
subst 6376 6392 5834 6563 6728
refl 6372
law 6730
subst 6375 6371 5834 6729 6731
spec 5787 6340 5788
subst 6370 6372 5835 6732 6733
refl 6366
law 6735
subst 6369 6365 5835 6734 6736
spec 5796 6340 5797
subst 6364 6366 5836 6737 6738
refl 6360
law 6740
subst 6363 6359 5836 6739 6741
spec 5805 6340 5806
subst 6358 6360 5837 6742 6743
* 1039 2353
+ 5809 6745
* 1075 2357
+ 5812 6747
= 6748 1
+ 5198 6745
+ 5223 6747
= 6751 5803
= 6747 1
+ 1 2539
+ 1 6754
+ 1 6755
+ 1 6756
+ 1 6757
+ 1 6758
+ 1 6759
+ 1 6760
+ 1 6761
+ 1 6762
+ 1 6763
+ 1 6764
+ 5198 6765
+ 5 2661
+ 5 6767
+ 5 6768
+ 5 6769
+ 5 6770
+ 5 6771
+ 5 6772
+ 5 6773
+ 5 6774
+ 5 6775
+ 5 6776
+ 5 6777
+ 5223 6778
= 6779 1
+ 5197 6765
+ 1 6781
+ 5222 6778
+ 5 6783
= 6784 8
= 6783 1
+ 5196 6765
+ 1 6787
+ 5221 6778
+ 5 6789
= 6790 8
= 6789 1
+ 2533 6765
+ 1 6793
+ 2655 6778
+ 5 6795
= 6796 8
= 6795 1
+ 1 2540
+ 1 6799
+ 1 6800
+ 1 6801
+ 1 6802
+ 1 6803
+ 1 6804
+ 1 6805
+ 1 6806
+ 1 6807
+ 1 6808
+ 1 6809
+ 2532 6810
+ 5 2662
+ 5 6812
+ 5 6813
+ 5 6814
+ 5 6815
+ 5 6816
+ 5 6817
+ 5 6818
+ 5 6819
+ 5 6820
+ 5 6821
+ 5 6822
+ 2654 6823
= 6824 1
+ 2532 6809
+ 1 6826
+ 2654 6822
+ 5 6828
= 6829 8
= 6828 1
+ 2532 6808
+ 1 6832
+ 2654 6821
+ 5 6834
= 6835 8
= 6834 1
+ 2532 6807
+ 1 6838
+ 2654 6820
+ 5 6840
= 6841 8
= 6840 1
+ 2532 6806
+ 1 6844
+ 2654 6819
+ 5 6846
= 6847 8
= 6846 1
+ 2532 6805
+ 1 6850
+ 2654 6818
+ 5 6852
= 6853 8
= 6852 1
+ 2532 6804
+ 1 6856
+ 2654 6817
+ 5 6858
= 6859 8
= 6858 1
+ 2532 6803
+ 1 6862
+ 2654 6816
+ 5 6864
= 6865 8
= 6864 1
+ 2532 6802
+ 1 6868
+ 2654 6815
+ 5 6870
= 6871 8
= 6870 1
+ 2532 6801
+ 1 6874
+ 2654 6814
+ 5 6876
= 6877 8
= 6876 1
+ 2532 6800
+ 1 6880
+ 2654 6813
+ 5 6882
= 6883 8
= 6882 1
+ 2532 6799
+ 1 6886
+ 2654 6812
+ 5 6888
= 6889 8
spec 5432 2540 5439
refl 6887
law 6892
subst 6890 6886 6326 6891 6893
spec 5432 6799 5439
subst 6885 6887 6327 6894 6895
refl 6881
law 6897
subst 6884 6880 6327 6896 6898
spec 5432 6800 5439
subst 6879 6881 6328 6899 6900
refl 6875
law 6902
subst 6878 6874 6328 6901 6903
spec 5432 6801 5439
subst 6873 6875 6329 6904 6905
refl 6869
law 6907
subst 6872 6868 6329 6906 6908
spec 5432 6802 5439
subst 6867 6869 6330 6909 6910
refl 6863
law 6912
subst 6866 6862 6330 6911 6913
spec 5432 6803 5439
subst 6861 6863 6331 6914 6915
refl 6857
law 6917
subst 6860 6856 6331 6916 6918
spec 5432 6804 5439
subst 6855 6857 6332 6919 6920
refl 6851
law 6922
subst 6854 6850 6332 6921 6923
spec 5432 6805 5439
subst 6849 6851 6333 6924 6925
refl 6845
law 6927
subst 6848 6844 6333 6926 6928
spec 5432 6806 5439
subst 6843 6845 6334 6929 6930
refl 6839
law 6932
subst 6842 6838 6334 6931 6933
spec 5432 6807 5439
subst 6837 6839 6335 6934 6935
refl 6833
law 6937
subst 6836 6832 6335 6936 6938
spec 5432 6808 5439
subst 6831 6833 6336 6939 6940
refl 6827
law 6942
subst 6830 6826 6336 6941 6943
spec 5432 6809 5439
subst 6825 6827 6337 6944 6945
+ 2532 6765
+ 2532 6947
+ 2654 6778
+ 2654 6949
= 6950 5430
= 6949 1
+ 2532 6764
+ 1 6953
+ 2654 6777
+ 5 6955
= 6956 8
= 6955 1
+ 2532 6763
+ 1 6959
+ 2654 6776
+ 5 6961
= 6962 8
= 6961 1
+ 2532 6762
+ 1 6965
+ 2654 6775
+ 5 6967
= 6968 8
= 6967 1
+ 2532 6761
+ 1 6971
+ 2654 6774
+ 5 6973
= 6974 8
= 6973 1
+ 2532 6760
+ 1 6977
+ 2654 6773
+ 5 6979
= 6980 8
= 6979 1
+ 2532 6759
+ 1 6983
+ 2654 6772
+ 5 6985
= 6986 8
= 6985 1
+ 2532 6758
+ 1 6989
+ 2654 6771
+ 5 6991
= 6992 8
= 6991 1
+ 2532 6757
+ 1 6995
+ 2654 6770
+ 5 6997
= 6998 8
= 6997 1
+ 2532 6756
+ 1 7001
+ 2654 6769
+ 5 7003
= 7004 8
= 7003 1
+ 2532 6755
+ 1 7007
+ 2654 6768
+ 5 7009
= 7010 8
= 7009 1
+ 2532 6754
+ 1 7013
+ 2654 6767
+ 5 7015
= 7016 8
spec 5432 2539 5439
refl 7014
law 7019
subst 7017 7013 6799 7018 7020
spec 5432 6754 5439
subst 7012 7014 6800 7021 7022
refl 7008
law 7024
subst 7011 7007 6800 7023 7025
spec 5432 6755 5439
subst 7006 7008 6801 7026 7027
refl 7002
law 7029
subst 7005 7001 6801 7028 7030
spec 5432 6756 5439
subst 7000 7002 6802 7031 7032
refl 6996
law 7034
subst 6999 6995 6802 7033 7035
spec 5432 6757 5439
subst 6994 6996 6803 7036 7037
refl 6990
law 7039
subst 6993 6989 6803 7038 7040
spec 5432 6758 5439
subst 6988 6990 6804 7041 7042
refl 6984
law 7044
subst 6987 6983 6804 7043 7045
spec 5432 6759 5439
subst 6982 6984 6805 7046 7047
refl 6978
law 7049
subst 6981 6977 6805 7048 7050
spec 5432 6760 5439
subst 6976 6978 6806 7051 7052
refl 6972
law 7054
subst 6975 6971 6806 7053 7055
spec 5432 6761 5439
subst 6970 6972 6807 7056 7057
refl 6966
law 7059
subst 6969 6965 6807 7058 7060
spec 5432 6762 5439
subst 6964 6966 6808 7061 7062
refl 6960
law 7064
subst 6963 6959 6808 7063 7065
spec 5432 6763 5439
subst 6958 6960 6809 7066 7067
refl 6954
law 7069
subst 6957 6953 6809 7068 7070
spec 5432 6764 5439
subst 6952 6954 6810 7071 7072
refl 6948
law 7074
subst 6951 6947 6810 7073 7075
spec 5772 6765 5778
subst 6798 6948 6811 7076 7077
subst 6798 6811 6337 6946 7078
refl 6794
law 7080
subst 6797 6793 6337 7079 7081
spec 5787 6765 5788
subst 6792 6794 6338 7082 7083
refl 6788
law 7085
subst 6791 6787 6338 7084 7086
spec 5796 6765 5797
subst 6786 6788 6339 7087 7088
refl 6782
law 7090
subst 6785 6781 6339 7089 7091
spec 5805 6765 5806
subst 6780 6782 6340 7092 7093
* 1038 2353
+ 5809 7095
* 1074 2357
+ 5812 7097
= 7098 1
+ 5198 7095
+ 5223 7097
= 7101 5803
= 7097 1
+ 1 2537
+ 1 7104
+ 1 7105
+ 1 7106
+ 1 7107
+ 1 7108
+ 1 7109
+ 1 7110
+ 1 7111
+ 5198 7112
+ 5 2659
+ 5 7114
+ 5 7115
+ 5 7116
+ 5 7117
+ 5 7118
+ 5 7119
+ 5 7120
+ 5 7121
+ 5223 7122
= 7123 1
+ 5197 7112
+ 1 7125
+ 5222 7122
+ 5 7127
= 7128 8
= 7127 1
+ 5196 7112
+ 1 7131
+ 5221 7122
+ 5 7133
= 7134 8
= 7133 1
+ 2533 7112
+ 1 7137
+ 2655 7122
+ 5 7139
= 7140 8
= 7139 1
+ 1 2538
+ 1 7143
+ 1 7144
+ 1 7145
+ 1 7146
+ 1 7147
+ 1 7148
+ 1 7149
+ 1 7150
+ 2532 7151
+ 5 2660
+ 5 7153
+ 5 7154
+ 5 7155
+ 5 7156
+ 5 7157
+ 5 7158
+ 5 7159
+ 5 7160
+ 2654 7161
= 7162 1
+ 2532 7150
+ 1 7164
+ 2654 7160
+ 5 7166
= 7167 8
= 7166 1
+ 2532 7149
+ 1 7170
+ 2654 7159
+ 5 7172
= 7173 8
= 7172 1
+ 2532 7148
+ 1 7176
+ 2654 7158
+ 5 7178
= 7179 8
= 7178 1
+ 2532 7147
+ 1 7182
+ 2654 7157
+ 5 7184
= 7185 8
= 7184 1
+ 2532 7146
+ 1 7188
+ 2654 7156
+ 5 7190
= 7191 8
= 7190 1
+ 2532 7145
+ 1 7194
+ 2654 7155
+ 5 7196
= 7197 8
= 7196 1
+ 2532 7144
+ 1 7200
+ 2654 7154
+ 5 7202
= 7203 8
= 7202 1
+ 2532 7143
+ 1 7206
+ 2654 7153
+ 5 7208
= 7209 8
spec 5432 2538 5439
refl 7207
law 7212
subst 7210 7206 6754 7211 7213
spec 5432 7143 5439
subst 7205 7207 6755 7214 7215
refl 7201
law 7217
subst 7204 7200 6755 7216 7218
spec 5432 7144 5439
subst 7199 7201 6756 7219 7220
refl 7195
law 7222
subst 7198 7194 6756 7221 7223
spec 5432 7145 5439
subst 7193 7195 6757 7224 7225
refl 7189
law 7227
subst 7192 7188 6757 7226 7228
spec 5432 7146 5439
subst 7187 7189 6758 7229 7230
refl 7183
law 7232
subst 7186 7182 6758 7231 7233
spec 5432 7147 5439
subst 7181 7183 6759 7234 7235
refl 7177
law 7237
subst 7180 7176 6759 7236 7238
spec 5432 7148 5439
subst 7175 7177 6760 7239 7240
refl 7171
law 7242
subst 7174 7170 6760 7241 7243
spec 5432 7149 5439
subst 7169 7171 6761 7244 7245
refl 7165
law 7247
subst 7168 7164 6761 7246 7248
spec 5432 7150 5439
subst 7163 7165 6762 7249 7250
+ 2532 7112
+ 2532 7252
+ 2654 7122
+ 2654 7254
= 7255 5430
= 7254 1
+ 2532 7111
+ 1 7258
+ 2654 7121
+ 5 7260
= 7261 8
= 7260 1
+ 2532 7110
+ 1 7264
+ 2654 7120
+ 5 7266
= 7267 8
= 7266 1
+ 2532 7109
+ 1 7270
+ 2654 7119
+ 5 7272
= 7273 8
= 7272 1
+ 2532 7108
+ 1 7276
+ 2654 7118
+ 5 7278
= 7279 8
= 7278 1
+ 2532 7107
+ 1 7282
+ 2654 7117
+ 5 7284
= 7285 8
= 7284 1
+ 2532 7106
+ 1 7288
+ 2654 7116
+ 5 7290
= 7291 8
= 7290 1
+ 2532 7105
+ 1 7294
+ 2654 7115
+ 5 7296
= 7297 8
= 7296 1
+ 2532 7104
+ 1 7300
+ 2654 7114
+ 5 7302
= 7303 8
spec 5432 2537 5439
refl 7301
law 7306
subst 7304 7300 7143 7305 7307
spec 5432 7104 5439
subst 7299 7301 7144 7308 7309
refl 7295
law 7311
subst 7298 7294 7144 7310 7312
spec 5432 7105 5439
subst 7293 7295 7145 7313 7314
refl 7289
law 7316
subst 7292 7288 7145 7315 7317
spec 5432 7106 5439
subst 7287 7289 7146 7318 7319
refl 7283
law 7321
subst 7286 7282 7146 7320 7322
spec 5432 7107 5439
subst 7281 7283 7147 7323 7324
refl 7277
law 7326
subst 7280 7276 7147 7325 7327
spec 5432 7108 5439
subst 7275 7277 7148 7328 7329
refl 7271
law 7331
subst 7274 7270 7148 7330 7332
spec 5432 7109 5439
subst 7269 7271 7149 7333 7334
refl 7265
law 7336
subst 7268 7264 7149 7335 7337
spec 5432 7110 5439
subst 7263 7265 7150 7338 7339
refl 7259
law 7341
subst 7262 7258 7150 7340 7342
spec 5432 7111 5439
subst 7257 7259 7151 7343 7344
refl 7253
law 7346
subst 7256 7252 7151 7345 7347
spec 5772 7112 5778
subst 7142 7253 7152 7348 7349
subst 7142 7152 6762 7251 7350
refl 7138
law 7352
subst 7141 7137 6762 7351 7353
spec 5787 7112 5788
subst 7136 7138 6763 7354 7355
refl 7132
law 7357
subst 7135 7131 6763 7356 7358
spec 5796 7112 5797
subst 7130 7132 6764 7359 7360
refl 7126
law 7362
subst 7129 7125 6764 7361 7363
spec 5805 7112 5806
subst 7124 7126 6765 7364 7365
* 1037 2353
+ 5809 7367
* 1073 2357
+ 5812 7369
= 7370 1
+ 5198 7367
+ 5223 7369
= 7373 5803
= 7369 1
+ 1 2535
+ 1 7376
+ 1 7377
+ 1 7378
+ 1 7379
+ 1 7380
+ 5198 7381
+ 5 2657
+ 5 7383
+ 5 7384
+ 5 7385
+ 5 7386
+ 5 7387
+ 5223 7388
= 7389 1
+ 5197 7381
+ 1 7391
+ 5222 7388
+ 5 7393
= 7394 8
= 7393 1
+ 5196 7381
+ 1 7397
+ 5221 7388
+ 5 7399
= 7400 8
= 7399 1
+ 2533 7381
+ 1 7403
+ 2655 7388
+ 5 7405
= 7406 8
= 7405 1
+ 1 2536
+ 1 7409
+ 1 7410
+ 1 7411
+ 1 7412
+ 1 7413
+ 2532 7414
+ 5 2658
+ 5 7416
+ 5 7417
+ 5 7418
+ 5 7419
+ 5 7420
+ 2654 7421
= 7422 1
+ 2532 7413
+ 1 7424
+ 2654 7420
+ 5 7426
= 7427 8
= 7426 1
+ 2532 7412
+ 1 7430
+ 2654 7419
+ 5 7432
= 7433 8
= 7432 1
+ 2532 7411
+ 1 7436
+ 2654 7418
+ 5 7438
= 7439 8
= 7438 1
+ 2532 7410
+ 1 7442
+ 2654 7417
+ 5 7444
= 7445 8
= 7444 1
+ 2532 7409
+ 1 7448
+ 2654 7416
+ 5 7450
= 7451 8
spec 5432 2536 5439
refl 7449
law 7454
subst 7452 7448 7104 7453 7455
spec 5432 7409 5439
subst 7447 7449 7105 7456 7457
refl 7443
law 7459
subst 7446 7442 7105 7458 7460
spec 5432 7410 5439
subst 7441 7443 7106 7461 7462
refl 7437
law 7464
subst 7440 7436 7106 7463 7465
spec 5432 7411 5439
subst 7435 7437 7107 7466 7467
refl 7431
law 7469
subst 7434 7430 7107 7468 7470
spec 5432 7412 5439
subst 7429 7431 7108 7471 7472
refl 7425
law 7474
subst 7428 7424 7108 7473 7475
spec 5432 7413 5439
subst 7423 7425 7109 7476 7477
+ 2532 7381
+ 2532 7479
+ 2654 7388
+ 2654 7481
= 7482 5430
= 7481 1
+ 2532 7380
+ 1 7485
+ 2654 7387
+ 5 7487
= 7488 8
= 7487 1
+ 2532 7379
+ 1 7491
+ 2654 7386
+ 5 7493
= 7494 8
= 7493 1
+ 2532 7378
+ 1 7497
+ 2654 7385
+ 5 7499
= 7500 8
= 7499 1
+ 2532 7377
+ 1 7503
+ 2654 7384
+ 5 7505
= 7506 8
= 7505 1
+ 2532 7376
+ 1 7509
+ 2654 7383
+ 5 7511
= 7512 8
spec 5432 2535 5439
refl 7510
law 7515
subst 7513 7509 7409 7514 7516
spec 5432 7376 5439
subst 7508 7510 7410 7517 7518
refl 7504
law 7520
subst 7507 7503 7410 7519 7521
spec 5432 7377 5439
subst 7502 7504 7411 7522 7523
refl 7498
law 7525
subst 7501 7497 7411 7524 7526
spec 5432 7378 5439
subst 7496 7498 7412 7527 7528
refl 7492
law 7530
subst 7495 7491 7412 7529 7531
spec 5432 7379 5439
subst 7490 7492 7413 7532 7533
refl 7486
law 7535
subst 7489 7485 7413 7534 7536
spec 5432 7380 5439
subst 7484 7486 7414 7537 7538
refl 7480
law 7540
subst 7483 7479 7414 7539 7541
spec 5772 7381 5778
subst 7408 7480 7415 7542 7543
subst 7408 7415 7109 7478 7544
refl 7404
law 7546
subst 7407 7403 7109 7545 7547
spec 5787 7381 5788
subst 7402 7404 7110 7548 7549
refl 7398
law 7551
subst 7401 7397 7110 7550 7552
spec 5796 7381 5797
subst 7396 7398 7111 7553 7554
refl 7392
law 7556
subst 7395 7391 7111 7555 7557
spec 5805 7381 5806
subst 7390 7392 7112 7558 7559
* 1036 2353
+ 5809 7561
* 1072 2357
+ 5812 7563
= 7564 1
+ 5198 7561
+ 5223 7563
= 7567 5803
= 7563 1
+ 5198 5198
+ 5223 5223
= 7571 1
+ 5197 5198
+ 1 7573
+ 5222 5223
+ 5 7575
= 7576 8
= 7575 1
+ 5196 5198
+ 1 7579
+ 5221 5223
+ 5 7581
= 7582 8
= 7581 1
+ 2533 5198
+ 1 7585
+ 2655 5223
+ 5 7587
= 7588 8
= 7587 1
+ 1 2534
+ 1 7591
+ 1 7592
+ 2532 7593
+ 5 2656
+ 5 7595
+ 5 7596
+ 2654 7597
= 7598 1
+ 2532 7592
+ 1 7600
+ 2654 7596
+ 5 7602
= 7603 8
= 7602 1
+ 2532 7591
+ 1 7606
+ 2654 7595
+ 5 7608
= 7609 8
spec 5432 2534 5439
refl 7607
law 7612
subst 7610 7606 7376 7611 7613
spec 5432 7591 5439
subst 7605 7607 7377 7614 7615
refl 7601
law 7617
subst 7604 7600 7377 7616 7618
spec 5432 7592 5439
subst 7599 7601 7378 7619 7620
+ 2532 5198
+ 2532 7622
+ 2654 5223
+ 2654 7624
= 7625 5430
= 7624 1
+ 2532 5197
+ 1 7628
+ 2654 5222
+ 5 7630
= 7631 8
= 7630 1
+ 2532 5196
+ 1 7634
+ 2654 5221
+ 5 7636
= 7637 8
spec 5432 2533 5439
refl 7635
law 7640
subst 7638 7634 7591 7639 7641
spec 5432 5196 5439
subst 7633 7635 7592 7642 7643
refl 7629
law 7645
subst 7632 7628 7592 7644 7646
spec 5432 5197 5439
subst 7627 7629 7593 7647 7648
refl 7623
law 7650
subst 7626 7622 7593 7649 7651
spec 5772 5198 5778
subst 7590 7623 7594 7652 7653
subst 7590 7594 7378 7621 7654
refl 7586
law 7656
subst 7589 7585 7378 7655 7657
spec 5787 5198 5788
subst 7584 7586 7379 7658 7659
refl 7580
law 7661
subst 7583 7579 7379 7660 7662
spec 5796 5198 5797
subst 7578 7580 7380 7663 7664
refl 7574
law 7666
subst 7577 7573 7380 7665 7667
spec 5805 5198 5806
subst 7572 7574 7381 7668 7669
+ 5809 5809
+ 5812 5812
= 7672 1
+ 5198 5809
+ 5223 5812
= 7675 5803
= 5812 1
* 1 1468
+ 52 7678
* 5 51
* 5 1471
+ 7680 7681
= 7682 1
+ 1 7678
+ 5 7681
= 7685 8
= 7681 1
* 1 1467
+ 52 7688
* 5 1470
+ 7680 7690
= 7691 1
+ 1 7688
+ 5 7690
= 7694 8
= 7690 1
* 1 1036
+ 52 7697
* 5 1072
+ 7680 7699
= 7700 1
+ 1 7697
+ 5 7699
= 7703 8
* 5 8
+ 2654 59
= 7705 7706
spec 74 1 569
spec 73 1 7708
spec 7707 1 7709
refl 7702
law 7711
subst 7704 7697 2533 7710 7712
+ 1 7699
= 7700 7714
spec 53 1 569
refl 7698
law 7717
subst 7715 52 1 7716 7718
subst 7701 7702 5196 7713 7719
* 5 215
+ 7680 59
= 7721 7722
spec 73 51 7708
spec 7723 1036 7724
subst 7696 7698 5196 7720 7725
refl 7693
law 7727
subst 7695 7688 5196 7726 7728
+ 1 7690
= 7691 7730
refl 7689
law 7732
subst 7731 52 1 7716 7733
subst 7692 7693 5197 7729 7734
spec 7723 1467 7724
subst 7687 7689 5197 7735 7736
refl 7684
law 7738
subst 7686 7678 5197 7737 7739
+ 1 7681
= 7682 7741
refl 7679
law 7743
subst 7742 52 1 7716 7744
subst 7683 7684 5198 7740 7745
spec 7723 1468 7724
subst 7677 7679 5198 7746 7747
refl 7674
law 7749
subst 7676 5809 5198 7748 7750
+ 1 5812
= 7672 7752
refl 7671
law 7754
subst 7753 5809 5198 7748 7755
subst 7673 7674 7570 7751 7756
* 1072 1
+ 59 59
= 7758 7759
spec 80 1 569
spec 79 1 7761
spec 7760 2353 7762
subst 7569 7671 7570 7757 7763
subst 7569 7570 7381 7670 7764
refl 7566
law 7766
subst 7568 7561 7381 7765 7767
+ 1 7563
= 7564 7769
refl 7562
law 7771
subst 7770 5809 5198 7748 7772
subst 7565 7566 7382 7768 7773
* 1073 1
+ 59 7758
= 7775 7776
spec 79 1036 7761
spec 7777 2353 7778
subst 7375 7562 7382 7774 7779
subst 7375 7382 7112 7560 7780
refl 7372
law 7782
subst 7374 7367 7112 7781 7783
+ 1 7369
= 7370 7785
refl 7368
law 7787
subst 7786 5809 5198 7748 7788
subst 7371 7372 7113 7784 7789
* 1074 1
+ 59 7775
= 7791 7792
spec 79 1037 7761
spec 7793 2353 7794
subst 7103 7368 7113 7790 7795
subst 7103 7113 6765 7366 7796
refl 7100
law 7798
subst 7102 7095 6765 7797 7799
+ 1 7097
= 7098 7801
refl 7096
law 7803
subst 7802 5809 5198 7748 7804
subst 7099 7100 6766 7800 7805
* 1075 1
+ 59 7791
= 7807 7808
spec 79 1038 7761
spec 7809 2353 7810
subst 6753 7096 6766 7806 7811
subst 6753 6766 6340 7094 7812
refl 6750
law 7814
subst 6752 6745 6340 7813 7815
+ 1 6747
= 6748 7817
refl 6746
law 7819
subst 7818 5809 5198 7748 7820
subst 6749 6750 6341 7816 7821
* 1076 1
+ 59 7807
= 7823 7824
spec 79 1039 7761
spec 7825 2353 7826
subst 6325 6746 6341 7822 7827
subst 6325 6341 5837 6744 7828
refl 6322
law 7830
subst 6324 6317 5837 7829 7831
+ 1 6319
= 6320 7833
refl 6318
law 7835
subst 7834 5809 5198 7748 7836
subst 6321 6322 5838 7832 7837
* 1077 1
+ 59 7823
= 7839 7840
spec 79 1040 7761
spec 7841 2353 7842
subst 5819 6318 5838 7838 7843
subst 5819 5838 5219 6316 7844
refl 5816
law 7846
subst 5818 5810 5219 7845 7847
+ 1 5813
= 5814 7849
refl 5811
law 7851
subst 7850 5809 5198 7748 7852
subst 5815 5816 5220 7848 7853
* 2621 1
+ 59 7839
= 7855 7856
spec 79 1041 7761
spec 7857 2353 7858
subst 5195 5811 5220 7854 7859
subst 5195 5220 2571 5808 7860
refl 5192
law 7862
subst 5194 5187 2571 7861 7863
+ 1 5189
= 5190 7865
= 3277 1
* 51 1468
+ 1526 7868
* 51 1471
+ 1526 7870
= 7871 1
+ 51 7868
+ 51 7870
= 7874 215
= 7870 1
* 51 1467
+ 1526 7877
* 51 1470
+ 1526 7879
= 7880 1
+ 51 7877
+ 51 7879
= 7883 215
= 7879 1
* 51 1036
+ 1526 7886
* 51 1072
+ 1526 7888
= 7889 1
+ 51 7886
+ 51 7888
= 7892 215
= 7888 1
spec 1549 1 1550
spec 1548 1 7895
subst 7894 1564 1036 2172 7896
refl 7891
law 7898
subst 7893 7886 1036 7897 7899
+ 1 7888
= 7889 7901
refl 7887
law 7903
subst 7902 1526 51 1540 7904
subst 7890 7891 1467 7900 7905
spec 1545 1036 1551
subst 7885 7887 1467 7906 7907
refl 7882
law 7909
subst 7884 7877 1467 7908 7910
+ 1 7879
= 7880 7912
refl 7878
law 7914
subst 7913 1526 51 1540 7915
subst 7881 7882 1468 7911 7916
spec 1545 1467 1551
subst 7876 7878 1468 7917 7918
refl 7873
law 7920
subst 7875 7868 1468 7919 7921
+ 1 7870
= 7871 7923
refl 7869
law 7925
subst 7924 1526 51 1540 7926
subst 7872 7873 2353 7922 7927
spec 1545 1468 1551
subst 7867 7869 2353 7928 7929
refl 5188
law 7931
subst 7866 3274 2353 7930 7932
subst 5191 5192 5151 7864 7933
* 2622 1
+ 55 7855
= 7935 7936
spec 1569 1042 1570
spec 7937 2353 7938
subst 5150 5188 5151 7934 7939
subst 5150 5151 5037 5186 7940
refl 5147
law 7942
subst 5149 5142 5037 7941 7943
+ 1 5144
= 5145 7945
refl 5143
law 7947
subst 7946 3274 2353 7930 7948
subst 5146 5147 5038 7944 7949
* 2623 1
+ 55 7935
= 7951 7952
spec 1569 1043 1570
spec 7953 2353 7954
subst 5034 5143 5038 7950 7955
subst 5034 5038 4846 5141 7956
refl 5031
law 7958
subst 5033 5026 4846 7957 7959
+ 1 5028
= 5029 7961
refl 5027
law 7963
subst 7962 3274 2353 7930 7964
subst 5030 5031 4847 7960 7965
* 2624 1
+ 55 7951
= 7967 7968
spec 1569 1044 1570
spec 7969 2353 7970
subst 4840 5027 4847 7966 7971
subst 4840 4847 4577 5025 7972
refl 4837
law 7974
subst 4839 4832 4577 7973 7975
+ 1 4834
= 4835 7977
refl 4833
law 7979
subst 7978 3274 2353 7930 7980
subst 4836 4837 4578 7976 7981
* 2625 1
+ 55 7967
= 7983 7984
spec 1569 1045 1570
spec 7985 2353 7986
subst 4568 4833 4578 7982 7987
subst 4568 4578 4230 4831 7988
refl 4565
law 7990
subst 4567 4560 4230 7989 7991
+ 1 4562
= 4563 7993
refl 4561
law 7995
subst 7994 3274 2353 7930 7996
subst 4564 4565 4231 7992 7997
* 2626 1
+ 55 7983
= 7999 8000
spec 1569 1046 1570
spec 8001 2353 8002
subst 4218 4561 4231 7998 8003
subst 4218 4231 3805 4559 8004
refl 4215
law 8006
subst 4217 4210 3805 8005 8007
+ 1 4212
= 4213 8009
refl 4211
law 8011
subst 8010 3274 2353 7930 8012
subst 4214 4215 3806 8008 8013
* 2627 1
+ 55 7999
= 8015 8016
spec 1569 1047 1570
spec 8017 2353 8018
subst 3790 4211 3806 8014 8019
subst 3790 3806 3302 4209 8020
refl 3787
law 8022
subst 3789 3782 3302 8021 8023
+ 1 3784
= 3785 8025
refl 3783
law 8027
subst 8026 3274 2353 7930 8028
subst 3786 3787 3303 8024 8029
* 2628 1
+ 55 8015
= 8031 8032
spec 1569 1048 1570
spec 8033 2353 8034
subst 3284 3783 3303 8030 8035
subst 3284 3303 2652 3781 8036
refl 3281
law 8038
subst 3283 3275 2652 8037 8039
+ 1 3278
= 3279 8041
refl 3276
law 8043
subst 8042 3274 2353 7930 8044
subst 3280 3281 2653 8040 8045
* 2629 1
+ 55 8031
= 8047 8048
spec 1569 1049 1570
spec 8049 2353 8050
subst 2631 3276 2653 8046 8051
subst 2631 2653 2611 3273 8052
* 1050 2526
* 2629 2614
= 8055 8047
= 2614 1
+ 1036 1054
+ 1072 1054
= 8059 1
+ 1 2443
+ 5 2445
= 8062 8
refl 8061
law 8064
subst 8063 2443 2392 2456 8065
spec 1998 1054 2000
subst 8060 8061 2407 8066 8067
subst 8060 2407 2353 2420 8068
+ 1036 413
+ 1072 413
= 8071 1996
refl 8070
law 8073
subst 8072 413 1054 1903 8074
+ 1 413
= 2614 8076
= 2613 1
= 2613 64
refl 2525
law 8080
subst 8079 412 1053 1898 8081
subst 8078 1563 1036 2174 8082
refl 2526
law 8084
subst 8077 2525 1036 8083 8085
subst 8057 8070 8058 8075 8086
subst 8057 8058 2353 8069 8087
refl 8054
law 8089
subst 8056 2526 2353 8088 8090
* 1 2614
= 2615 8092
refl 2527
law 8094
subst 8093 1030 1050 1933 8095
subst 2619 8054 2620 8091 8096
subst 2619 2620 2611 8053 8097
refl 2528
law 8099
subst 2618 2527 2611 8098 8100
subst 2617 2528 2612 8101 8100
+ 2612 0
add0 2612
law 8104
+ 2612 2523
+ 5 2771
+ 51 8107
+ 51 8108
+ 51 8109
+ 51 8110
+ 51 8111
+ 51 8112
+ 51 8113
+ 51 8114
+ 51 8115
+ 51 8116
+ 51 8117
+ 51 8118
+ 51 8119
+ 51 8120
+ 51 8121
+ 51 8122
+ 51 8123
+ 51 8124
+ 51 8125
+ 51 8126
+ 51 8127
+ 51 8128
+ 51 8129
+ 51 8130
+ 51 8131
+ 8132 2513
+ 8132 1
= 8133 8134
= 2513 1
* 1050 0
mul0 1050
law 8138
* 1 0
= 2513 8140
refl 2523
law 8142
subst 8141 1030 1050 1933 8143
subst 8136 8137 0 8139 8144
refl 8106
law 8146
subst 8135 2523 0 8145 8147
+ 1 2513
= 2514 8149
= 2512 1
* 1935 1935
* 1938 1938
= 8153 1
+ 51 3302
+ 51 8155
+ 1935 8156
+ 51 3321
+ 51 8158
+ 1938 8159
= 8160 1
+ 1355 8156
+ 51 8162
+ 1360 8159
+ 51 8164
= 8165 215
= 8164 1
+ 1354 8156
+ 51 8168
+ 1359 8159
+ 51 8170
= 8171 215
= 8170 1
+ 1353 8156
+ 51 8174
+ 1358 8159
+ 51 8176
= 8177 215
= 8176 1
+ 1352 8156
+ 51 8180
+ 1357 8159
+ 51 8182
= 8183 215
= 8182 1
+ 1038 8156
+ 51 8186
+ 1074 8159
+ 51 8188
= 8189 215
= 8188 1
+ 1037 8156
+ 1 8192
+ 1073 8159
+ 5 8194
= 8195 8
= 8194 1
+ 1036 8156
+ 1 8198
+ 1072 8159
+ 5 8200
= 8201 8
= 8200 1
+ 51 3359
+ 51 8204
+ 1 8205
+ 51 3378
+ 51 8207
+ 5 8208
= 8209 1
+ 1 8204
+ 51 8211
+ 5 8207
+ 51 8213
= 8214 215
= 8213 1
+ 51 3360
+ 51 3379
= 8218 215
refl 8217
law 8220
subst 8219 3360 2649 3567 8221
spec 1130 3359 1132
subst 8216 8217 2650 8222 8223
refl 8212
law 8225
subst 8215 8211 2650 8224 8226
spec 1130 8204 1132
subst 8210 8212 2651 8227 8228
+ 1 8156
+ 1 8230
+ 5 8159
+ 5 8232
= 8233 8
= 8232 1
+ 1 8155
+ 51 8236
+ 5 8158
+ 51 8238
= 8239 215
= 8238 1
+ 51 3568
+ 51 3570
= 8243 215
refl 8242
law 8245
subst 8244 3568 3359 3760 8246
spec 1130 3302 1132
subst 8241 8242 8204 8247 8248
refl 8237
law 8250
subst 8240 8236 8204 8249 8251
spec 1130 8155 1132
subst 8235 8237 8205 8252 8253
refl 8231
law 8255
subst 8234 8230 8205 8254 8256
spec 1998 8156 2000
subst 8203 8231 8206 8257 8258
subst 8203 8206 2651 8229 8259
refl 8199
law 8261
subst 8202 8198 2651 8260 8262
spec 2009 8156 2010
subst 8197 8199 3021 8263 8264
subst 8197 3021 2768 3235 8265
refl 8193
law 8267
subst 8196 8192 2768 8266 8268
spec 2019 8156 2020
subst 8191 8193 2795 8269 8270
subst 8191 2795 2607 3009 8271
refl 8187
law 8273
subst 8190 8186 2607 8272 8274
spec 2029 8156 2030
subst 8185 8187 2608 8275 8276
refl 8181
law 8278
subst 8184 8180 2608 8277 8279
spec 2038 8156 2039
subst 8179 8181 2609 8280 8281
refl 8175
law 8283
subst 8178 8174 2609 8282 8284
spec 2047 8156 2048
subst 8173 8175 2610 8285 8286
refl 8169
law 8288
subst 8172 8168 2610 8287 8289
spec 2056 8156 2057
subst 8167 8169 2611 8290 8291
refl 8163
law 8293
subst 8166 8162 2611 8292 8294
spec 2065 8156 2066
subst 8161 8163 2612 8295 8296
* 51 1935
* 1355 1935
+ 8298 8299
* 51 1938
* 1360 1938
+ 8301 8302
= 8303 1
+ 1935 8299
+ 1938 8302
= 8306 2063
= 8302 1
+ 51 4230
+ 51 8309
+ 51 8310
+ 1935 8311
+ 51 4243
+ 51 8313
+ 51 8314
+ 1938 8315
= 8316 1
+ 1355 8311
+ 51 8318
+ 1360 8315
+ 51 8320
= 8321 215
= 8320 1
+ 1354 8311
+ 51 8324
+ 1359 8315
+ 51 8326
= 8327 215
= 8326 1
+ 1353 8311
+ 51 8330
+ 1358 8315
+ 51 8332
= 8333 215
= 8332 1
+ 1352 8311
+ 51 8336
+ 1357 8315
+ 51 8338
= 8339 215
= 8338 1
+ 1038 8311
+ 51 8342
+ 1074 8315
+ 51 8344
= 8345 215
= 8344 1
+ 1037 8311
+ 1 8348
+ 1073 8315
+ 5 8350
= 8351 8
= 8350 1
+ 1036 8311
+ 1 8354
+ 1072 8315
+ 5 8356
= 8357 8
= 8356 1
+ 51 4275
+ 51 8360
+ 51 8361
+ 1 8362
+ 51 4288
+ 51 8364
+ 51 8365
+ 5 8366
= 8367 1
+ 1 8361
+ 51 8369
+ 5 8365
+ 51 8371
= 8372 215
= 8371 1
+ 1 8360
+ 51 8375
+ 5 8364
+ 51 8377
= 8378 215
= 8377 1
+ 51 4276
+ 51 4289
= 8382 215
refl 8381
law 8384
subst 8383 4276 3802 4411 8385
spec 1130 4275 1132
subst 8380 8381 3803 8386 8387
refl 8376
law 8389
subst 8379 8375 3803 8388 8390
spec 1130 8360 1132
subst 8374 8376 3804 8391 8392
refl 8370
law 8394
subst 8373 8369 3804 8393 8395
spec 1130 8361 1132
subst 8368 8370 3805 8396 8397
+ 1 8311
+ 1 8399
+ 5 8315
+ 5 8401
= 8402 8
= 8401 1
+ 1 8310
+ 51 8405
+ 5 8314
+ 51 8407
= 8408 215
= 8407 1
+ 1 8309
+ 51 8411
+ 5 8313
+ 51 8413
= 8414 215
= 8413 1
+ 51 4412
+ 51 4414
= 8418 215
refl 8417
law 8420
subst 8419 4412 4275 4538 8421
spec 1130 4230 1132
subst 8416 8417 8360 8422 8423
refl 8412
law 8425
subst 8415 8411 8360 8424 8426
spec 1130 8309 1132
subst 8410 8412 8361 8427 8428
refl 8406
law 8430
subst 8409 8405 8361 8429 8431
spec 1130 8310 1132
subst 8404 8406 8362 8432 8433
refl 8400
law 8435
subst 8403 8399 8362 8434 8436
spec 1998 8311 2000
subst 8359 8400 8363 8437 8438
subst 8359 8363 3805 8398 8439
refl 8355
law 8441
subst 8358 8354 3805 8440 8442
spec 2009 8311 2010
subst 8353 8355 4029 8443 8444
subst 8353 4029 3856 4188 8445
refl 8349
law 8447
subst 8352 8348 3856 8446 8448
spec 2019 8311 2020
subst 8347 8349 3857 8449 8450
subst 8347 3857 3299 4028 8451
refl 8343
law 8453
subst 8346 8342 3299 8452 8454
spec 2029 8311 2030
subst 8341 8343 3300 8455 8456
refl 8337
law 8458
subst 8340 8336 3300 8457 8459
spec 2038 8311 2039
subst 8335 8337 3301 8460 8461
refl 8331
law 8463
subst 8334 8330 3301 8462 8464
spec 2047 8311 2048
subst 8329 8331 3302 8465 8466
refl 8325
law 8468
subst 8328 8324 3302 8467 8469
spec 2056 8311 2057
subst 8323 8325 8155 8470 8471
refl 8319
law 8473
subst 8322 8318 8155 8472 8474
spec 2065 8311 2066
subst 8317 8319 8156 8475 8476
* 1354 1935
+ 8298 8478
* 1359 1938
+ 8301 8480
= 8481 1
+ 1935 8478
+ 1938 8480
= 8484 2063
= 8480 1
+ 51 4846
+ 51 8487
+ 51 8488
+ 51 8489
+ 1935 8490
+ 51 4853
+ 51 8492
+ 51 8493
+ 51 8494
+ 1938 8495
= 8496 1
+ 1355 8490
+ 51 8498
+ 1360 8495
+ 51 8500
= 8501 215
= 8500 1
+ 1354 8490
+ 51 8504
+ 1359 8495
+ 51 8506
= 8507 215
= 8506 1
+ 1353 8490
+ 51 8510
+ 1358 8495
+ 51 8512
= 8513 215
= 8512 1
+ 1352 8490
+ 51 8516
+ 1357 8495
+ 51 8518
= 8519 215
= 8518 1
+ 1038 8490
+ 51 8522
+ 1074 8495
+ 51 8524
= 8525 215
= 8524 1
+ 51 4616
+ 1 8528
+ 51 4626
+ 5 8530
= 8531 1
+ 51 4617
+ 51 4627
= 8534 215
refl 8533
law 8536
subst 8535 4617 4227 4716 8537
spec 1130 4616 1132
subst 8532 8533 4228 8538 8539
+ 1037 8490
+ 1 8541
+ 1073 8495
+ 5 8543
= 8544 8
= 8543 1
+ 51 4577
+ 1 8547
+ 51 4587
+ 5 8549
= 8550 1
+ 51 4717
+ 51 4719
= 8553 215
refl 8552
law 8555
subst 8554 4717 4616 4810 8556
spec 1130 4577 1132
subst 8551 8552 8528 8557 8558
+ 1036 8490
+ 1 8560
+ 1072 8495
+ 5 8562
= 8563 8
= 8562 1
+ 51 4879
+ 51 8566
+ 51 8567
+ 51 8568
+ 1 8569
+ 51 4886
+ 51 8571
+ 51 8572
+ 51 8573
+ 5 8574
= 8575 1
+ 1 8568
+ 51 8577
+ 5 8573
+ 51 8579
= 8580 215
= 8579 1
+ 1 8567
+ 51 8583
+ 5 8572
+ 51 8585
= 8586 215
= 8585 1
+ 1 8566
+ 51 8589
+ 5 8571
+ 51 8591
= 8592 215
= 8591 1
+ 51 4880
+ 51 4887
= 8596 215
refl 8595
law 8598
subst 8597 4880 4574 4943 8599
spec 1130 4879 1132
subst 8594 8595 4575 8600 8601
refl 8590
law 8603
subst 8593 8589 4575 8602 8604
spec 1130 8566 1132
subst 8588 8590 4576 8605 8606
refl 8584
law 8608
subst 8587 8583 4576 8607 8609
spec 1130 8567 1132
subst 8582 8584 4577 8610 8611
refl 8578
law 8613
subst 8581 8577 4577 8612 8614
spec 1130 8568 1132
subst 8576 8578 8547 8615 8616
+ 1 8490
+ 1 8618
+ 5 8495
+ 5 8620
= 8621 8
= 8620 1
+ 1 8489
+ 51 8624
+ 5 8494
+ 51 8626
= 8627 215
= 8626 1
+ 1 8488
+ 51 8630
+ 5 8493
+ 51 8632
= 8633 215
= 8632 1
+ 1 8487
+ 51 8636
+ 5 8492
+ 51 8638
= 8639 215
= 8638 1
+ 51 4944
+ 51 4946
= 8643 215
refl 8642
law 8645
subst 8644 4944 4879 5004 8646
spec 1130 4846 1132
subst 8641 8642 8566 8647 8648
refl 8637
law 8650
subst 8640 8636 8566 8649 8651
spec 1130 8487 1132
subst 8635 8637 8567 8652 8653
refl 8631
law 8655
subst 8634 8630 8567 8654 8656
spec 1130 8488 1132
subst 8629 8631 8568 8657 8658
refl 8625
law 8660
subst 8628 8624 8568 8659 8661
spec 1130 8489 1132
subst 8623 8625 8569 8662 8663
refl 8619
law 8665
subst 8622 8618 8569 8664 8666
spec 1998 8490 2000
subst 8565 8619 8570 8667 8668
subst 8565 8570 8547 8617 8669
refl 8561
law 8671
subst 8564 8560 8547 8670 8672
spec 2009 8490 2010
subst 8546 8561 8548 8673 8674
subst 8546 8548 8528 8559 8675
refl 8542
law 8677
subst 8545 8541 8528 8676 8678
spec 2019 8490 2020
subst 8527 8542 8529 8679 8680
subst 8527 8529 4228 8540 8681
refl 8523
law 8683
subst 8526 8522 4228 8682 8684
spec 2029 8490 2030
subst 8521 8523 4229 8685 8686
refl 8517
law 8688
subst 8520 8516 4229 8687 8689
spec 2038 8490 2039
subst 8515 8517 4230 8690 8691
refl 8511
law 8693
subst 8514 8510 4230 8692 8694
spec 2047 8490 2048
subst 8509 8511 8309 8695 8696
refl 8505
law 8698
subst 8508 8504 8309 8697 8699
spec 2056 8490 2057
subst 8503 8505 8310 8700 8701
refl 8499
law 8703
subst 8502 8498 8310 8702 8704
spec 2065 8490 2066
subst 8497 8499 8311 8705 8706
* 1353 1935
+ 8298 8708
* 1358 1938
+ 8301 8710
= 8711 1
+ 1935 8708
+ 1938 8710
= 8714 2063
= 8710 1
+ 51 2571
+ 51 8717
+ 51 8718
+ 51 8719
+ 51 8720
+ 1935 8721
+ 51 2693
+ 51 8723
+ 51 8724
+ 51 8725
+ 51 8726
+ 1938 8727
= 8728 1
+ 1355 8721
+ 51 8730
+ 1360 8727
+ 51 8732
= 8733 215
= 8732 1
+ 1354 8721
+ 51 8736
+ 1359 8727
+ 51 8738
= 8739 215
= 8738 1
+ 1353 8721
+ 51 8742
+ 1358 8727
+ 51 8744
= 8745 215
= 8744 1
+ 1352 8721
+ 51 8748
+ 1357 8727
+ 51 8750
= 8751 215
= 8750 1
+ 1038 8721
+ 51 8754
+ 1074 8727
+ 51 8756
= 8757 215
= 8756 1
+ 51 5064
+ 51 8760
+ 1 8761
+ 51 5068
+ 51 8763
+ 5 8764
= 8765 1
+ 1 8760
+ 51 8767
+ 5 8763
+ 51 8769
= 8770 215
= 8769 1
+ 51 5065
+ 51 5069
= 8774 215
refl 8773
law 8776
subst 8775 5065 4843 5092 8777
spec 1130 5064 1132
subst 8772 8773 4844 8778 8779
refl 8768
law 8781
subst 8771 8767 4844 8780 8782
spec 1130 8760 1132
subst 8766 8768 4845 8783 8784
+ 1037 8721
+ 1 8786
+ 1073 8727
+ 5 8788
= 8789 8
= 8788 1
+ 51 5037
+ 51 8792
+ 1 8793
+ 51 5041
+ 51 8795
+ 5 8796
= 8797 1
+ 1 8792
+ 51 8799
+ 5 8795
+ 51 8801
= 8802 215
= 8801 1
+ 51 5093
+ 51 5095
= 8806 215
refl 8805
law 8808
subst 8807 5093 5064 5120 8809
spec 1130 5037 1132
subst 8804 8805 8760 8810 8811
refl 8800
law 8813
subst 8803 8799 8760 8812 8814
spec 1130 8792 1132
subst 8798 8800 8761 8815 8816
+ 1036 8721
+ 1 8818
+ 1072 8727
+ 5 8820
= 8821 8
= 8820 1
+ 51 2572
+ 51 8824
+ 51 8825
+ 51 8826
+ 51 8827
+ 1 8828
+ 51 2694
+ 51 8830
+ 51 8831
+ 51 8832
+ 51 8833
+ 5 8834
= 8835 1
+ 1 8827
+ 51 8837
+ 5 8833
+ 51 8839
= 8840 215
= 8839 1
+ 1 8826
+ 51 8843
+ 5 8832
+ 51 8845
= 8846 215
= 8845 1
+ 1 8825
+ 51 8849
+ 5 8831
+ 51 8851
= 8852 215
= 8851 1
+ 1 8824
+ 51 8855
+ 5 8830
+ 51 8857
= 8858 215
spec 1130 2572 1132
refl 8856
law 8861
subst 8859 8855 5035 8860 8862
spec 1130 8824 1132
subst 8854 8856 5036 8863 8864
refl 8850
law 8866
subst 8853 8849 5036 8865 8867
spec 1130 8825 1132
subst 8848 8850 5037 8868 8869
refl 8844
law 8871
subst 8847 8843 5037 8870 8872
spec 1130 8826 1132
subst 8842 8844 8792 8873 8874
refl 8838
law 8876
subst 8841 8837 8792 8875 8877
spec 1130 8827 1132
subst 8836 8838 8793 8878 8879
+ 1 8721
+ 1 8881
+ 5 8727
+ 5 8883
= 8884 8
= 8883 1
+ 1 8720
+ 51 8887
+ 5 8726
+ 51 8889
= 8890 215
= 8889 1
+ 1 8719
+ 51 8893
+ 5 8725
+ 51 8895
= 8896 215
= 8895 1
+ 1 8718
+ 51 8899
+ 5 8724
+ 51 8901
= 8902 215
= 8901 1
+ 1 8717
+ 51 8905
+ 5 8723
+ 51 8907
= 8908 215
spec 1130 2571 1132
refl 8906
law 8911
subst 8909 8905 8824 8910 8912
spec 1130 8717 1132
subst 8904 8906 8825 8913 8914
refl 8900
law 8916
subst 8903 8899 8825 8915 8917
spec 1130 8718 1132
subst 8898 8900 8826 8918 8919
refl 8894
law 8921
subst 8897 8893 8826 8920 8922
spec 1130 8719 1132
subst 8892 8894 8827 8923 8924
refl 8888
law 8926
subst 8891 8887 8827 8925 8927
spec 1130 8720 1132
subst 8886 8888 8828 8928 8929
refl 8882
law 8931
subst 8885 8881 8828 8930 8932
spec 1998 8721 2000
subst 8823 8882 8829 8933 8934
subst 8823 8829 8793 8880 8935
refl 8819
law 8937
subst 8822 8818 8793 8936 8938
spec 2009 8721 2010
subst 8791 8819 8794 8939 8940
subst 8791 8794 8761 8817 8941
refl 8787
law 8943
subst 8790 8786 8761 8942 8944
spec 2019 8721 2020
subst 8759 8787 8762 8945 8946
subst 8759 8762 4845 8785 8947
refl 8755
law 8949
subst 8758 8754 4845 8948 8950
spec 2029 8721 2030
subst 8753 8755 4846 8951 8952
refl 8749
law 8954
subst 8752 8748 4846 8953 8955
spec 2038 8721 2039
subst 8747 8749 8487 8956 8957
refl 8743
law 8959
subst 8746 8742 8487 8958 8960
spec 2047 8721 2048
subst 8741 8743 8488 8961 8962
refl 8737
law 8964
subst 8740 8736 8488 8963 8965
spec 2056 8721 2057
subst 8735 8737 8489 8966 8967
refl 8731
law 8969
subst 8734 8730 8489 8968 8970
spec 2065 8721 2066
subst 8729 8731 8490 8971 8972
* 1352 1935
+ 8298 8974
* 1357 1938
+ 8301 8976
= 8977 1
+ 1935 8974
+ 1938 8976
= 8980 2063
= 8976 1
+ 1935 2567
+ 1938 2689
= 8984 1
+ 1355 2567
+ 51 8986
+ 1360 2689
+ 51 8988
= 8989 215
= 8988 1
+ 1354 2567
+ 51 8992
+ 1359 2689
+ 51 8994
= 8995 215
= 8994 1
+ 1353 2567
+ 51 8998
+ 1358 2689
+ 51 9000
= 9001 215
= 9000 1
+ 1352 2567
+ 51 9004
+ 1357 2689
+ 51 9006
= 9007 215
= 9006 1
+ 1038 2567
+ 51 9010
+ 1074 2689
+ 51 9012
= 9013 215
= 9012 1
+ 1037 2567
+ 1 9016
+ 1073 2689
+ 5 9018
= 9019 8
= 9018 1
+ 1036 2567
+ 1 9022
+ 1072 2689
+ 5 9024
= 9025 8
spec 1998 2567 2000
refl 9023
law 9028
subst 9026 9022 2569 9027 9029
spec 2009 2567 2010
subst 9021 9023 2570 9030 9031
refl 9017
law 9033
subst 9020 9016 2570 9032 9034
spec 2019 2567 2020
subst 9015 9017 2571 9035 9036
refl 9011
law 9038
subst 9014 9010 2571 9037 9039
spec 2029 2567 2030
subst 9009 9011 8717 9040 9041
refl 9005
law 9043
subst 9008 9004 8717 9042 9044
spec 2038 2567 2039
subst 9003 9005 8718 9045 9046
refl 8999
law 9048
subst 9002 8998 8718 9047 9049
spec 2047 2567 2048
subst 8997 8999 8719 9050 9051
refl 8993
law 9053
subst 8996 8992 8719 9052 9054
spec 2056 2567 2057
subst 8991 8993 8720 9055 9056
refl 8987
law 9058
subst 8990 8986 8720 9057 9059
spec 2065 2567 2066
subst 8985 8987 8721 9060 9061
* 1038 1935
+ 8298 9063
* 1074 1938
+ 8301 9065
= 9066 1
+ 1935 9063
+ 1938 9065
= 9069 2063
= 9065 1
+ 7380 5834
+ 7387 5853
= 9073 1
+ 7379 5834
+ 1 9075
+ 7386 5853
+ 5 9077
= 9078 8
= 9077 1
+ 7378 5834
+ 1 9081
+ 7385 5853
+ 5 9083
= 9084 8
= 9083 1
+ 7377 5834
+ 1 9087
+ 7384 5853
+ 5 9089
= 9090 8
= 9089 1
+ 7376 5834
+ 1 9093
+ 7383 5853
+ 5 9095
= 9096 8
= 9095 1
+ 2535 5834
+ 1 9099
+ 2657 5853
+ 5 9101
= 9102 8
= 9101 1
+ 2534 5834
+ 2532 9105
+ 2656 5853
+ 2654 9107
= 9108 5430
= 9107 1
+ 2533 5834
+ 2532 9111
+ 2655 5853
+ 2654 9113
= 9114 5430
= 9113 1
+ 2532 6121
+ 2654 6123
= 9118 5430
refl 9117
law 9120
subst 9119 6121 5891 6280 9121
spec 5772 5834 5778
subst 9116 9117 5928 9122 9123
subst 9116 5928 5213 6087 9124
refl 9112
law 9126
subst 9115 9111 5213 9125 9127
+ 2656 1
+ 2654 5770
= 9129 9130
spec 5776 2533 5777
spec 9131 5834 9132
subst 9110 9112 5577 9128 9133
subst 9110 5577 5279 5736 9134
refl 9106
law 9136
subst 9109 9105 5279 9135 9137
+ 2657 1
+ 2654 9129
= 9139 9140
spec 5776 2534 5777
spec 9141 5834 9142
subst 9104 9106 5340 9138 9143
subst 9104 5340 2562 5510 9144
refl 9100
law 9146
subst 9103 9099 2562 9145 9147
+ 7383 1
+ 5 9139
= 9149 9150
spec 22 2535 1999
spec 9151 5834 9152
subst 9098 9100 2563 9148 9153
refl 9094
law 9155
subst 9097 9093 2563 9154 9156
+ 7384 1
+ 5 9149
= 9158 9159
spec 22 7376 1999
spec 9160 5834 9161
subst 9092 9094 2564 9157 9162
refl 9088
law 9164
subst 9091 9087 2564 9163 9165
+ 7385 1
+ 5 9158
= 9167 9168
spec 22 7377 1999
spec 9169 5834 9170
subst 9086 9088 2565 9166 9171
refl 9082
law 9173
subst 9085 9081 2565 9172 9174
+ 7386 1
+ 5 9167
= 9176 9177
spec 22 7378 1999
spec 9178 5834 9179
subst 9080 9082 2566 9175 9180
refl 9076
law 9182
subst 9079 9075 2566 9181 9183
+ 7387 1
+ 5 9176
= 9185 9186
spec 22 7379 1999
spec 9187 5834 9188
subst 9074 9076 2567 9184 9189
* 1 1935
* 1037 1935
+ 9191 9192
* 5 1938
* 1073 1938
+ 9194 9195
= 9196 1
+ 7380 9192
+ 7387 9195
= 9199 9185
= 9195 1
+ 7380 6763
+ 7387 6776
= 9203 1
+ 7379 6763
+ 1 9205
+ 7386 6776
+ 5 9207
= 9208 8
= 9207 1
+ 7378 6763
+ 1 9211
+ 7385 6776
+ 5 9213
= 9214 8
= 9213 1
+ 7377 6763
+ 1 9217
+ 7384 6776
+ 5 9219
= 9220 8
= 9219 1
+ 7376 6763
+ 1 9223
+ 7383 6776
+ 5 9225
= 9226 8
= 9225 1
+ 2535 6763
+ 1 9229
+ 2657 6776
+ 5 9231
= 9232 8
= 9231 1
+ 2534 6763
+ 2532 9235
+ 2656 6776
+ 2654 9237
= 9238 5430
= 9237 1
+ 2533 6763
+ 2532 9241
+ 2655 6776
+ 2654 9243
= 9244 5430
= 9243 1
+ 2532 6959
+ 2654 6961
= 9248 5430
refl 9247
law 9250
subst 9249 6959 6808 7063 9251
spec 5772 6763 5778
subst 9246 9247 6832 9252 9253
subst 9246 6832 6335 6936 9254
refl 9242
law 9256
subst 9245 9241 6335 9255 9257
spec 9131 6763 9132
subst 9240 9242 6594 9258 9259
subst 9240 6594 6386 6698 9260
refl 9236
law 9262
subst 9239 9235 6386 9261 9263
spec 9141 6763 9142
subst 9234 9236 6434 9264 9265
subst 9234 6434 5829 6538 9266
refl 9230
law 9268
subst 9233 9229 5829 9267 9269
spec 9151 6763 9152
subst 9228 9230 5830 9270 9271
refl 9224
law 9273
subst 9227 9223 5830 9272 9274
spec 9160 6763 9161
subst 9222 9224 5831 9275 9276
refl 9218
law 9278
subst 9221 9217 5831 9277 9279
spec 9169 6763 9170
subst 9216 9218 5832 9280 9281
refl 9212
law 9283
subst 9215 9211 5832 9282 9284
spec 9178 6763 9179
subst 9210 9212 5833 9285 9286
refl 9206
law 9288
subst 9209 9205 5833 9287 9289
spec 9187 6763 9188
subst 9204 9206 5834 9290 9291
* 1036 1935
+ 9191 9293
* 1072 1938
+ 9194 9295
= 9296 1
+ 7380 9293
+ 7387 9295
= 9299 9185
= 9295 1
+ 7380 7380
+ 7387 7387
= 9303 1
+ 7379 7380
+ 1 9305
+ 7386 7387
+ 5 9307
= 9308 8
= 9307 1
+ 7378 7380
+ 1 9311
+ 7385 7387
+ 5 9313
= 9314 8
= 9313 1
+ 7377 7380
+ 1 9317
+ 7384 7387
+ 5 9319
= 9320 8
= 9319 1
+ 7376 7380
+ 1 9323
+ 7383 7387
+ 5 9325
= 9326 8
= 9325 1
+ 2535 7380
+ 1 9329
+ 2657 7387
+ 5 9331
= 9332 8
= 9331 1
+ 2534 7380
+ 2532 9335
+ 2656 7387
+ 2654 9337
= 9338 5430
= 9337 1
+ 2533 7380
+ 2532 9341
+ 2655 7387
+ 2654 9343
= 9344 5430
= 9343 1
+ 2532 7485
+ 2654 7487
= 9348 5430
refl 9347
law 9350
subst 9349 7485 7413 7534 9351
spec 5772 7380 5778
subst 9346 9347 7424 9352 9353
subst 9346 7424 7108 7473 9354
refl 9342
law 9356
subst 9345 9341 7108 9355 9357
spec 9131 7380 9132
subst 9340 9342 7276 9358 9359
subst 9340 7276 7147 7325 9360
refl 9336
law 9362
subst 9339 9335 7147 9361 9363
spec 9141 7380 9142
subst 9334 9336 7182 9364 9365
subst 9334 7182 6758 7231 9366
refl 9330
law 9368
subst 9333 9329 6758 9367 9369
spec 9151 7380 9152
subst 9328 9330 6759 9370 9371
refl 9324
law 9373
subst 9327 9323 6759 9372 9374
spec 9160 7380 9161
subst 9322 9324 6760 9375 9376
refl 9318
law 9378
subst 9321 9317 6760 9377 9379
spec 9169 7380 9170
subst 9316 9318 6761 9380 9381
refl 9312
law 9383
subst 9315 9311 6761 9382 9384
spec 9178 7380 9179
subst 9310 9312 6762 9385 9386
refl 9306
law 9388
subst 9309 9305 6762 9387 9389
spec 9187 7380 9188
subst 9304 9306 6763 9390 9391
+ 9191 9191
+ 9194 9194
= 9394 1
+ 7380 9191
+ 7387 9194
= 9397 9185
= 9194 1
* 1 1355
+ 52 9400
* 5 1360
+ 7680 9402
= 9403 1
+ 1 9400
+ 5 9402
= 9406 8
= 9402 1
* 1 1354
+ 52 9409
* 5 1359
+ 7680 9411
= 9412 1
+ 1 9409
+ 5 9411
= 9415 8
= 9411 1
* 1 1353
+ 52 9418
* 5 1358
+ 7680 9420
= 9421 1
+ 1 9418
+ 5 9420
= 9424 8
= 9420 1
* 1 1352
+ 52 9427
* 5 1357
+ 7680 9429
= 9430 1
+ 1 9427
+ 5 9429
= 9433 8
= 9429 1
* 1 1038
+ 52 9436
* 5 1074
+ 7680 9438
= 9439 1
+ 1 9436
+ 5 9438
= 9442 8
= 9438 1
* 1 1037
+ 2532 9445
* 5 1073
+ 2654 9447
= 9448 5430
= 9447 1
+ 2532 7697
+ 2654 7699
= 9452 5430
refl 9451
law 9454
subst 9453 7697 2533 7710 9455
spec 7707 1036 7709
subst 9450 9451 2534 9456 9457
refl 9446
law 9459
subst 9449 9445 2534 9458 9460
spec 7707 1037 7709
subst 9444 9446 2535 9461 9462
refl 9441
law 9464
subst 9443 9436 2535 9463 9465
+ 1 9438
= 9439 9467
refl 9437
law 9469
subst 9468 52 1 7716 9470
subst 9440 9441 7376 9466 9471
spec 7723 1038 7724
subst 9435 9437 7376 9472 9473
refl 9432
law 9475
subst 9434 9427 7376 9474 9476
+ 1 9429
= 9430 9478
refl 9428
law 9480
subst 9479 52 1 7716 9481
subst 9431 9432 7377 9477 9482
spec 7723 1352 7724
subst 9426 9428 7377 9483 9484
refl 9423
law 9486
subst 9425 9418 7377 9485 9487
+ 1 9420
= 9421 9489
refl 9419
law 9491
subst 9490 52 1 7716 9492
subst 9422 9423 7378 9488 9493
spec 7723 1353 7724
subst 9417 9419 7378 9494 9495
refl 9414
law 9497
subst 9416 9409 7378 9496 9498
+ 1 9411
= 9412 9500
refl 9410
law 9502
subst 9501 52 1 7716 9503
subst 9413 9414 7379 9499 9504
spec 7723 1354 7724
subst 9408 9410 7379 9505 9506
refl 9405
law 9508
subst 9407 9400 7379 9507 9509
+ 1 9402
= 9403 9511
refl 9401
law 9513
subst 9512 52 1 7716 9514
subst 9404 9405 7380 9510 9515
spec 7723 1355 7724
subst 9399 9401 7380 9516 9517
refl 9396
law 9519
subst 9398 9191 7380 9518 9520
+ 1 9194
= 9394 9522
refl 9393
law 9524
subst 9523 9191 7380 9518 9525
subst 9395 9396 9302 9521 9526
spec 7760 1935 7762
subst 9301 9393 9302 9527 9528
subst 9301 9302 6763 9392 9529
refl 9298
law 9531
subst 9300 9293 6763 9530 9532
+ 1 9295
= 9296 9534
refl 9294
law 9536
subst 9535 9191 7380 9518 9537
subst 9297 9298 9202 9533 9538
spec 7777 1935 7778
subst 9201 9294 9202 9539 9540
subst 9201 9202 5834 9292 9541
refl 9198
law 9543
subst 9200 9192 5834 9542 9544
+ 1 9195
= 9196 9546
refl 9193
law 9548
subst 9547 9191 7380 9518 9549
subst 9197 9198 9072 9545 9550
spec 7793 1935 7794
subst 9071 9193 9072 9551 9552
subst 9071 9072 2567 9190 9553
refl 9068
law 9555
subst 9070 9063 2567 9554 9556
+ 1 9065
= 9066 9558
= 8301 1
* 51 1355
+ 1526 9561
* 51 1360
+ 1526 9563
= 9564 1
+ 51 9561
+ 51 9563
= 9567 215
= 9563 1
* 51 1354
+ 1526 9570
* 51 1359
+ 1526 9572
= 9573 1
+ 51 9570
+ 51 9572
= 9576 215
= 9572 1
* 51 1353
+ 1526 9579
* 51 1358
+ 1526 9581
= 9582 1
+ 51 9579
+ 51 9581
= 9585 215
= 9581 1
* 51 1352
+ 1526 9588
* 51 1357
+ 1526 9590
= 9591 1
+ 51 9588
+ 51 9590
= 9594 215
= 9590 1
* 51 1038
+ 1526 9597
* 51 1074
+ 1526 9599
= 9600 1
+ 51 9597
+ 51 9599
= 9603 215
= 9599 1
* 51 1037
+ 55 9606
* 51 1073
+ 1528 9608
= 9609 1
+ 1 9606
+ 5 9608
= 9612 8
= 9608 1
+ 55 7886
+ 1528 7888
= 9616 1
+ 1 7886
+ 5 7888
= 9619 8
refl 9618
law 9621
subst 9620 7886 1036 7897 9622
= 9616 7901
refl 9615
law 9625
subst 9624 55 1 1534 9626
subst 9617 9618 1037 9623 9627
spec 1548 1036 7895
subst 9614 9615 1037 9628 9629
refl 9611
law 9631
subst 9613 9606 1037 9630 9632
+ 1 9608
= 9609 9634
refl 9607
law 9636
subst 9635 55 1 1534 9637
subst 9610 9611 1038 9633 9638
spec 1548 1037 7895
subst 9605 9607 1038 9639 9640
refl 9602
law 9642
subst 9604 9597 1038 9641 9643
+ 1 9599
= 9600 9645
refl 9598
law 9647
subst 9646 1526 51 1540 9648
subst 9601 9602 1352 9644 9649
spec 1545 1038 1551
subst 9596 9598 1352 9650 9651
refl 9593
law 9653
subst 9595 9588 1352 9652 9654
+ 1 9590
= 9591 9656
refl 9589
law 9658
subst 9657 1526 51 1540 9659
subst 9592 9593 1353 9655 9660
spec 1545 1352 1551
subst 9587 9589 1353 9661 9662
refl 9584
law 9664
subst 9586 9579 1353 9663 9665
+ 1 9581
= 9582 9667
refl 9580
law 9669
subst 9668 1526 51 1540 9670
subst 9583 9584 1354 9666 9671
spec 1545 1353 1551
subst 9578 9580 1354 9672 9673
refl 9575
law 9675
subst 9577 9570 1354 9674 9676
+ 1 9572
= 9573 9678
refl 9571
law 9680
subst 9679 1526 51 1540 9681
subst 9574 9575 1355 9677 9682
spec 1545 1354 1551
subst 9569 9571 1355 9683 9684
refl 9566
law 9686
subst 9568 9561 1355 9685 9687
+ 1 9563
= 9564 9689
refl 9562
law 9691
subst 9690 1526 51 1540 9692
subst 9565 9566 1935 9688 9693
spec 1545 1355 1551
subst 9560 9562 1935 9694 9695
refl 9064
law 9697
subst 9559 8298 1935 9696 9698
subst 9067 9068 8983 9557 9699
* 1357 1
+ 55 7791
= 9701 9702
spec 1569 1038 1570
spec 9703 1935 9704
subst 8982 9064 8983 9700 9705
subst 8982 8983 8721 9062 9706
refl 8979
law 9708
subst 8981 8974 8721 9707 9709
+ 1 8976
= 8977 9711
refl 8975
law 9713
subst 9712 8298 1935 9696 9714
subst 8978 8979 8722 9710 9715
* 1358 1
+ 55 9701
= 9717 9718
spec 1569 1352 1570
spec 9719 1935 9720
subst 8716 8975 8722 9716 9721
subst 8716 8722 8490 8973 9722
refl 8713
law 9724
subst 8715 8708 8490 9723 9725
+ 1 8710
= 8711 9727
refl 8709
law 9729
subst 9728 8298 1935 9696 9730
subst 8712 8713 8491 9726 9731
* 1359 1
+ 55 9717
= 9733 9734
spec 1569 1353 1570
spec 9735 1935 9736
subst 8486 8709 8491 9732 9737
subst 8486 8491 8311 8707 9738
refl 8483
law 9740
subst 8485 8478 8311 9739 9741
+ 1 8480
= 8481 9743
refl 8479
law 9745
subst 9744 8298 1935 9696 9746
subst 8482 8483 8312 9742 9747
* 1360 1
+ 55 9733
= 9749 9750
spec 1569 1354 1570
spec 9751 1935 9752
subst 8308 8479 8312 9748 9753
subst 8308 8312 8156 8477 9754
refl 8305
law 9756
subst 8307 8299 8156 9755 9757
+ 1 8302
= 8303 9759
refl 8300
law 9761
subst 9760 8298 1935 9696 9762
subst 8304 8305 8157 9758 9763
* 1938 1
+ 55 9749
= 9765 9766
spec 1569 1355 1570
spec 9767 1935 9768
subst 8154 8300 8157 9764 9769
subst 8154 8157 2612 8297 9770
* 1935 720
* 1938 876
= 9773 9765
refl 9772
law 9775
subst 9774 720 1935 2497 9776
* 1 876
= 2512 9778
refl 2522
law 9780
subst 9779 720 1935 2497 9781
subst 8151 9772 8152 9777 9782
subst 8151 8152 2612 9771 9783
refl 2524
law 9785
subst 8150 2522 2612 9784 9786
subst 2531 8106 8103 8148 9787
subst 2531 8103 2612 8105 9788
subst 2531 2612 2528 8102 9789
mp 2529 2530 9790
intro 9791
mp 2520 2521 9792
intro 9793
mp 895 2511 9794
intro 9795
mp 898 2511 9796
intro 9797
mp 901 569 9798
= 720 51
= 51 720
+ 412 1
= 9802 876
imp 9803 83
all 9804
imp 9805 83
= 9802 5
imp 9807 83
all 9808
imp 9809 83
= 51 1
imp 9811 83
imp 9810 9812
spec 188 51 569
spec 9813 720 9814
+ 412 1025
= 9816 720
spec 9804 1025 569
+ 412 949
= 9819 1
= 1 876
subst 9821 720 1935 2497 2494
+ 1053 1354
spec 1727 1354 1728
+ 1053 1025
+ 1053 949
= 9826 1725
= 949 1
+ 1038 1054
+ 1074 1054
= 9830 1
+ 1037 1054
+ 1 9832
+ 1073 1054
+ 5 9834
= 9835 8
= 9834 1
+ 1 8058
+ 5 8059
= 9839 8
refl 9838
law 9841
subst 9840 8058 2353 8069 9842
spec 2009 1054 2010
subst 9837 9838 2368 9843 9844
subst 9837 2368 1418 2375 9845
refl 9833
law 9847
subst 9836 9832 1418 9846 9848
spec 2019 1054 2020
subst 9831 9833 1425 9849 9850
subst 9831 1425 1354 1452 9851
+ 1038 413
+ 1074 413
= 9854 2017
refl 9853
law 9856
subst 9855 413 1054 1903 9857
= 949 8076
refl 1025
law 9860
subst 9859 719 1038 2201 9861
subst 9828 9853 9829 9858 9862
subst 9828 9829 1354 9852 9863
refl 9825
law 9865
subst 9827 1025 1354 9864 9866
+ 1 949
= 9819 9868
refl 9816
law 9870
subst 9869 412 1053 1898 9871
subst 9820 9825 9823 9867 9872
subst 9820 9823 1935 9824 9873
subst 9820 1935 720 9822 9874
mp 9817 9818 9875
intro 9876
mp 9806 9815 9877
subst 9821 720 51 569 2494
mp 9801 9878 9879
intro 9880
= 9802 879
imp 9882 83
all 9883
imp 9884 83
imp 801 2323
imp 730 9886
imp 844 9887
imp 645 103
imp 615 9889
imp 696 9890
all 9891
spec 392 1030 569
spec 9892 720 9893
spec 9888 51 9894
mp 909 9895 569
mp 883 9896 2510
+ 872 416
+ 412 9898
= 9899 1030
spec 9883 9898 569
+ 914 416
+ 412 9902
= 9903 1
+ 1053 1048
spec 1727 1048 1728
+ 1053 9898
+ 1053 9902
= 9908 1725
= 9902 1
+ 1042 1057
+ 2621 1057
= 9912 1
+ 1041 1057
+ 1 9914
+ 1077 1057
+ 5 9916
= 9917 8
= 9916 1
+ 1040 1057
+ 1 9920
+ 1076 1057
+ 5 9922
= 9923 8
= 9922 1
+ 51 1279
+ 1 9926
+ 51 1285
+ 5 9928
= 9929 1
spec 1130 1279 1132
subst 9930 1289 1190 1340 9931
+ 1039 1057
+ 1 9933
+ 1075 1057
+ 5 9935
= 9936 8
= 9935 1
+ 1 1936
+ 5 1939
= 9940 1
+ 1 1935
+ 51 9942
+ 5 1938
+ 51 9944
= 9945 215
= 9944 1
spec 1130 1355 1132
subst 9947 1364 1279 1404 9948
refl 9943
law 9950
subst 9946 9942 1279 9949 9951
spec 1130 1935 1132
subst 9941 9943 9926 9952 9953
+ 1038 1057
+ 1 9955
+ 1074 1057
+ 5 9957
= 9958 8
= 9957 1
+ 51 2328
+ 1 9961
+ 51 2331
+ 5 9963
= 9964 1
+ 51 2329
+ 51 2332
= 9967 215
refl 9966
law 9969
subst 9968 2329 1935 2346 9970
spec 1130 2328 1132
subst 9965 9966 1936 9971 9972
+ 1037 1057
+ 1 9974
+ 1073 1057
+ 5 9976
= 9977 8
= 9976 1
+ 51 2355
+ 1 9980
+ 51 2359
+ 5 9982
= 9983 1
+ 51 2356
+ 51 2360
= 9986 215
refl 9985
law 9988
subst 9987 2356 2328 2385 9989
spec 1130 2355 1132
subst 9984 9985 9961 9990 9991
+ 1036 1057
+ 1 9993
+ 1072 1057
+ 5 9995
= 9996 8
= 9995 1
+ 51 2394
+ 1 9999
+ 51 2398
+ 5 10001
= 10002 1
+ 51 2395
+ 51 2399
= 10005 215
refl 10004
law 10007
subst 10006 2395 2355 2430 10008
spec 1130 2394 1132
subst 10003 10004 9980 10009 10010
+ 1 1057
+ 1 10012
+ 5 1057
+ 5 10014
= 10015 8
= 10014 1
+ 51 2431
+ 51 2433
= 10019 215
refl 10018
law 10021
subst 10020 2431 2394 2466 10022
spec 1130 1056 1132
subst 10017 10018 9999 10023 10024
refl 10013
law 10026
subst 10016 10012 9999 10025 10027
spec 1998 1057 2000
subst 9998 10013 10000 10028 10029
subst 9998 10000 9980 10011 10030
refl 9994
law 10032
subst 9997 9993 9980 10031 10033
spec 2009 1057 2010
subst 9979 9994 9981 10034 10035
subst 9979 9981 9961 9992 10036
refl 9975
law 10038
subst 9978 9974 9961 10037 10039
spec 2019 1057 2020
subst 9960 9975 9962 10040 10041
subst 9960 9962 1936 9973 10042
refl 9956
law 10044
subst 9959 9955 1936 10043 10045
+ 1075 1
+ 5 2017
= 10047 10048
spec 22 1038 1999
spec 10049 1057 10050
subst 9938 9956 9939 10046 10051
subst 9938 9939 9926 9954 10052
refl 9934
law 10054
subst 9937 9933 9926 10053 10055
+ 1076 1
+ 5 10047
= 10057 10058
spec 22 1039 1999
spec 10059 1057 10060
subst 9925 9934 9927 10056 10061
subst 9925 9927 1190 9932 10062
refl 9921
law 10064
subst 9924 9920 1190 10063 10065
+ 1077 1
+ 5 10057
= 10067 10068
spec 22 1040 1999
spec 10069 1057 10070
subst 9919 9921 1200 10066 10071
subst 9919 1200 1069 1260 10072
refl 9915
law 10074
subst 9918 9914 1069 10073 10075
+ 2621 1
+ 5 10067
= 10077 10078
spec 22 1041 1999
spec 10079 1057 10080
subst 9913 9915 1093 10076 10081
subst 9913 1093 1048 1158 10082
+ 1042 416
+ 2621 416
= 10085 10077
refl 10084
law 10087
subst 10086 416 1057 1918 10088
+ 1 416
= 9902 10090
= 914 1
* 1059 5
= 10093 1
* 1058 5
+ 1528 10095
= 10096 1
+ 1 1648
+ 5 10095
= 10099 8
= 10095 1
* 1057 5
+ 1528 10102
= 10103 1
+ 1 1632
+ 5 10102
= 10106 8
= 10102 1
* 1056 5
+ 1528 10109
= 10110 1
+ 1 1616
+ 5 10109
= 10113 8
= 10109 1
+ 1528 2144
= 10116 1
+ 1 1600
+ 5 2144
= 10119 8
refl 10118
law 10121
subst 10120 1600 1038 2196 10122
+ 1 2144
= 10116 10124
refl 1617
law 10126
subst 10125 55 1 1534 10127
subst 10117 10118 1039 10123 10128
spec 1618 1 1619
subst 10115 1617 1039 10129 10130
refl 10112
law 10132
subst 10114 1616 1039 10131 10133
+ 1 10109
= 10110 10135
refl 1633
law 10137
subst 10136 55 1 1534 10138
subst 10111 10112 1040 10134 10139
spec 1634 1 1635
subst 10108 1633 1040 10140 10141
refl 10105
law 10143
subst 10107 1632 1040 10142 10144
+ 1 10102
= 10103 10146
refl 1649
law 10148
subst 10147 55 1 1534 10149
subst 10104 10105 1041 10145 10150
spec 1650 1 1651
subst 10101 1649 1041 10151 10152
refl 10098
law 10154
subst 10100 1648 1041 10153 10155
+ 1 10095
= 10096 10157
refl 1665
law 10159
subst 10158 55 1 1534 10160
subst 10097 10098 1042 10156 10161
spec 1666 1 1667
subst 10094 1665 1042 10162 10163
= 914 64
refl 872
law 10166
subst 10165 418 1059 1928 10167
subst 10092 1664 1042 10164 10168
refl 9898
law 10170
subst 10091 872 1042 10169 10171
subst 9910 10084 9911 10089 10172
subst 9910 9911 1048 10083 10173
refl 9907
law 10175
subst 9909 9898 1048 10174 10176
+ 1 9902
= 9903 10178
refl 9899
law 10180
subst 10179 412 1053 1898 10181
subst 9904 9907 9905 10177 10182
subst 9904 9905 1050 9906 10183
subst 9904 1050 1030 1934 10184
mp 9900 9901 10185
intro 10186
mp 9885 9897 10187
mp 9800 9881 10188
intro 10189
mp 910 9799 10190
intro 10191
mp 913 569 10192
s 873
+ 10194 0
= 10195 1030
spec 919 0 569
+ 916 0
= 10198 1
+ 1050 0
add0 1050
law 10201
= 10198 1681
= 916 1
+ 1049 51
+ 2628 51
= 10206 1
+ 1048 51
+ 51 10208
+ 2627 51
+ 51 10210
= 10211 215
= 10210 1
+ 1047 51
+ 51 10214
+ 2626 51
+ 51 10216
= 10217 215
= 10216 1
+ 1046 51
+ 51 10220
+ 2625 51
+ 51 10222
= 10223 215
= 10222 1
+ 1045 51
+ 51 10226
+ 2624 51
+ 51 10228
= 10229 215
= 10228 1
+ 1044 51
+ 51 10232
+ 2623 51
+ 51 10234
= 10235 215
= 10234 1
+ 1043 51
+ 51 10238
+ 2622 51
+ 51 10240
= 10241 215
= 10240 1
+ 1042 51
+ 51 10244
+ 2621 51
+ 51 10246
= 10247 215
= 10246 1
+ 1041 51
+ 1 10250
+ 1077 51
+ 5 10252
= 10253 8
= 10252 1
+ 1040 51
+ 1 10256
+ 1076 51
+ 5 10258
= 10259 8
= 10258 1
+ 1039 51
+ 1 10262
+ 1075 51
+ 5 10264
= 10265 8
= 10264 1
+ 1 2240
+ 5 2242
= 10269 8
refl 10268
law 10271
subst 10270 2240 1352 2278 10272
spec 10049 51 10050
subst 10267 10268 1381 10273 10274
subst 10267 1381 1275 1386 10275
refl 10263
law 10277
subst 10266 10262 1275 10276 10278
spec 10059 51 10060
subst 10261 10263 1312 10279 10280
subst 10261 1312 1185 1317 10281
refl 10257
law 10283
subst 10260 10256 1185 10282 10284
spec 10069 51 10070
subst 10255 10257 1230 10285 10286
subst 10255 1230 1064 1235 10287
refl 10251
law 10289
subst 10254 10250 1064 10288 10290
spec 10079 51 10080
subst 10249 10251 1123 10291 10292
subst 10249 1123 1043 1133 10293
refl 10245
law 10295
subst 10248 10244 1043 10294 10296
+ 2622 1
+ 51 10077
= 10298 10299
spec 1169 1042 1170
spec 10300 51 10301
subst 10243 10245 1044 10297 10302
refl 10239
law 10304
subst 10242 10238 1044 10303 10305
+ 2623 1
+ 51 10298
= 10307 10308
spec 1169 1043 1170
spec 10309 51 10310
subst 10237 10239 1045 10306 10311
refl 10233
law 10313
subst 10236 10232 1045 10312 10314
+ 2624 1
+ 51 10307
= 10316 10317
spec 1169 1044 1170
spec 10318 51 10319
subst 10231 10233 1046 10315 10320
refl 10227
law 10322
subst 10230 10226 1046 10321 10323
+ 2625 1
+ 51 10316
= 10325 10326
spec 1169 1045 1170
spec 10327 51 10328
subst 10225 10227 1047 10324 10329
refl 10221
law 10331
subst 10224 10220 1047 10330 10332
+ 2626 1
+ 51 10325
= 10334 10335
spec 1169 1046 1170
spec 10336 51 10337
subst 10219 10221 1048 10333 10338
refl 10215
law 10340
subst 10218 10214 1048 10339 10341
+ 2627 1
+ 51 10334
= 10343 10344
spec 1169 1047 1170
spec 10345 51 10346
subst 10213 10215 1049 10342 10347
refl 10209
law 10349
subst 10212 10208 1049 10348 10350
+ 2628 1
+ 51 10343
= 10352 10353
spec 1169 1048 1170
spec 10354 51 10355
subst 10207 10209 1050 10351 10356
s 1049
= 1 10206
+ 1049 0
s 10360
+ 2628 0
s 10362
= 10363 192
add0 1049
law 10365
refl 10361
law 10367
subst 10364 10360 1049 10366 10368
addS 1049 0
law 10370
subst 10207 10361 10358 10369 10371
refl 10205
law 10373
subst 10359 10205 10358 10372 10374
= 916 192
= 915 1
+ 1042 1058
+ 2621 1058
= 10379 1
+ 1041 1058
+ 1 10381
+ 1077 1058
+ 5 10383
= 10384 8
= 10383 1
+ 51 1190
+ 1 10387
+ 51 1197
+ 5 10389
= 10390 1
spec 1130 1190 1132
subst 10391 1201 1070 1263 10392
+ 1040 1058
+ 1 10394
+ 1076 1058
+ 5 10396
= 10397 8
= 10396 1
+ 51 9926
+ 1 10400
+ 51 9928
+ 5 10402
= 10403 1
+ 51 9927
+ 51 9929
= 10406 215
refl 10405
law 10408
subst 10407 9927 1190 9932 10409
spec 1130 9926 1132
subst 10404 10405 10387 10410 10411
+ 1039 1058
+ 1 10413
+ 1075 1058
+ 5 10415
= 10416 8
= 10415 1
+ 51 1936
+ 1 10419
+ 51 1939
+ 5 10421
= 10422 1
+ 51 9939
+ 51 9940
= 10425 215
refl 10424
law 10427
subst 10426 9939 9926 9954 10428
spec 1130 1936 1132
subst 10423 10424 10400 10429 10430
+ 1038 1058
+ 1 10432
+ 1074 1058
+ 5 10434
= 10435 8
= 10434 1
+ 51 9961
+ 1 10438
+ 51 9963
+ 5 10440
= 10441 1
+ 51 9962
+ 51 9964
= 10444 215
refl 10443
law 10446
subst 10445 9962 1936 9973 10447
spec 1130 9961 1132
subst 10442 10443 10419 10448 10449
+ 1037 1058
+ 1 10451
+ 1073 1058
+ 5 10453
= 10454 8
= 10453 1
+ 51 9980
+ 1 10457
+ 51 9982
+ 5 10459
= 10460 1
+ 51 9981
+ 51 9983
= 10463 215
refl 10462
law 10465
subst 10464 9981 9961 9992 10466
spec 1130 9980 1132
subst 10461 10462 10438 10467 10468
+ 1036 1058
+ 1 10470
+ 1072 1058
+ 5 10472
= 10473 8
= 10472 1
+ 51 9999
+ 1 10476
+ 51 10001
+ 5 10478
= 10479 1
+ 51 10000
+ 51 10002
= 10482 215
refl 10481
law 10484
subst 10483 10000 9980 10011 10485
spec 1130 9999 1132
subst 10480 10481 10457 10486 10487
+ 1 1058
+ 1 10489
+ 5 1058
+ 5 10491
= 10492 8
= 10491 1
+ 51 10012
+ 51 10014
= 10496 215
refl 10495
law 10498
subst 10497 10012 9999 10025 10499
spec 1130 1057 1132
subst 10494 10495 10476 10500 10501
refl 10490
law 10503
subst 10493 10489 10476 10502 10504
spec 1998 1058 2000
subst 10475 10490 10477 10505 10506
subst 10475 10477 10457 10488 10507
refl 10471
law 10509
subst 10474 10470 10457 10508 10510
spec 2009 1058 2010
subst 10456 10471 10458 10511 10512
subst 10456 10458 10438 10469 10513
refl 10452
law 10515
subst 10455 10451 10438 10514 10516
spec 2019 1058 2020
subst 10437 10452 10439 10517 10518
subst 10437 10439 10419 10450 10519
refl 10433
law 10521
subst 10436 10432 10419 10520 10522
spec 10049 1058 10050
subst 10418 10433 10420 10523 10524
subst 10418 10420 10400 10431 10525
refl 10414
law 10527
subst 10417 10413 10400 10526 10528
spec 10059 1058 10060
subst 10399 10414 10401 10529 10530
subst 10399 10401 10387 10412 10531
refl 10395
law 10533
subst 10398 10394 10387 10532 10534
spec 10069 1058 10070
subst 10386 10395 10388 10535 10536
subst 10386 10388 1070 10393 10537
refl 10382
law 10539
subst 10385 10381 1070 10538 10540
spec 10079 1058 10080
subst 10380 10382 1087 10541 10542
subst 10380 1087 1049 1163 10543
+ 1042 417
+ 2621 417
= 10546 10077
refl 10545
law 10548
subst 10547 417 1058 1923 10549
+ 1 417
= 915 10551
refl 873
law 10553
subst 10552 872 1042 10169 10554
subst 10377 10545 10378 10550 10555
subst 10377 10378 1049 10544 10556
refl 10194
law 10558
subst 10376 873 1049 10557 10559
subst 10204 10358 10205 10375 10560
subst 10204 10205 1050 10357 10561
refl 10195
law 10563
subst 10203 10194 1050 10562 10564
subst 10199 10200 1050 10202 10565
subst 10199 1050 1030 1934 10566
mp 10196 10197 10567
intro 10568
mp 921 569 10569
+ 771 69
+ 51 70
= 10571 10572
imp 10573 83
all 10574
imp 10575 83
imp 10576 83
all 10577
imp 10578 83
subst 10204 1050 1030 1934 10562
= 215 915
imp 10581 83
all 10582
imp 10583 83
spec 408 873 569
+ 51 9898
= 10586 873
spec 10582 9898 569
+ 51 9902
= 10589 1
= 1 915
subst 10591 873 1049 10557 10554
= 10589 215
refl 10586
law 10594
subst 10593 9898 1048 10174 10595
subst 10590 1049 873 10592 10596
mp 10587 10588 10597
intro 10598
mp 10584 10585 10599
subst 10579 10194 1030 10580 10600
mp 930 10570 10601
intro 10602
mp 933 10570 10603
intro 10604
mp 936 569 10605
= 873 51
= 51 873
= 9802 915
imp 10609 83
all 10610
imp 10611 83
spec 9813 873 9814
+ 872 415
+ 412 10614
= 10615 873
spec 10610 10614 569
+ 914 415
+ 412 10618
= 10619 1
+ 1053 1047
spec 1727 1047 1728
+ 1053 10614
+ 1053 10618
= 10624 1725
= 10618 1
+ 1042 1056
+ 2621 1056
= 10628 1
+ 1041 1056
+ 1 10630
+ 1077 1056
+ 5 10632
= 10633 8
= 10632 1
+ 1040 1056
+ 1 10636
+ 1076 1056
+ 5 10638
= 10639 8
= 10638 1
+ 1039 1056
+ 1 10642
+ 1075 1056
+ 5 10644
= 10645 8
= 10644 1
+ 1 2324
+ 5 2325
= 10649 8
refl 10648
law 10651
subst 10650 2324 1935 2484 10652
spec 10049 1056 10050
subst 10647 10648 9942 10653 10654
subst 10647 9942 1279 9949 10655
refl 10643
law 10657
subst 10646 10642 1279 10656 10658
spec 10059 1056 10060
subst 10641 10643 1288 10659 10660
subst 10641 1288 1189 1337 10661
refl 10637
law 10663
subst 10640 10636 1189 10662 10664
spec 10069 1056 10070
subst 10635 10637 1206 10665 10666
subst 10635 1206 1068 1255 10667
refl 10631
law 10669
subst 10634 10630 1068 10668 10670
spec 10079 1056 10080
subst 10629 10631 1099 10671 10672
subst 10629 1099 1047 1153 10673
+ 1042 415
+ 2621 415
= 10676 10077
refl 10675
law 10678
subst 10677 415 1056 1913 10679
= 10618 2491
refl 10614
law 10682
subst 10681 872 1042 10169 10683
subst 10626 10675 10627 10680 10684
subst 10626 10627 1047 10674 10685
refl 10623
law 10687
subst 10625 10614 1047 10686 10688
+ 1 10618
= 10619 10690
refl 10615
law 10692
subst 10691 412 1053 1898 10693
subst 10620 10623 10621 10689 10694
subst 10620 10621 1049 10622 10695
subst 10620 1049 873 10592 10696
mp 10616 10617 10697
intro 10698
mp 10612 10613 10699
subst 10591 873 51 569 10554
mp 10608 10700 10701
intro 10702
imp 801 10377
imp 768 10704
imp 852 10705
spec 9892 873 9893
spec 10706 51 10707
mp 944 10708 569
mp 921 10709 10569
mp 9885 10710 10187
mp 10607 10703 10711
intro 10712
mp 945 10606 10713
intro 10714
mp 948 569 10715
s 1025
+ 719 414
+ 10717 10718
= 10719 1030
spec 953 10718 569
+ 875 414
+ 950 10722
= 10723 1
+ 1355 1355
+ 1360 1360
= 10726 1
+ 1354 1355
+ 51 10728
+ 1359 1360
+ 51 10730
= 10731 215
= 10730 1
+ 1353 1355
+ 51 10734
+ 1358 1360
+ 51 10736
= 10737 215
= 10736 1
+ 1352 1355
+ 51 10740
+ 1357 1360
+ 51 10742
= 10743 215
= 10742 1
+ 1038 1355
+ 51 10746
+ 1074 1360
+ 51 10748
= 10749 215
= 10748 1
+ 1037 1355
+ 1 10752
+ 1073 1360
+ 5 10754
= 10755 8
= 10754 1
+ 1036 1355
+ 1 10758
+ 1072 1360
+ 5 10760
= 10761 8
= 10760 1
+ 1 1363
+ 5 1365
= 10765 8
refl 10764
law 10767
subst 10766 1363 1278 1401 10768
spec 1998 1355 2000
subst 10763 10764 1294 10769 10770
subst 10763 1294 1188 1332 10771
refl 10759
law 10773
subst 10762 10758 1188 10772 10774
spec 2009 1355 2010
subst 10757 10759 1212 10775 10776
subst 10757 1212 1067 1250 10777
refl 10753
law 10779
subst 10756 10752 1067 10778 10780
spec 2019 1355 2020
subst 10751 10753 1105 10781 10782
subst 10751 1105 1046 1148 10783
refl 10747
law 10785
subst 10750 10746 1046 10784 10786
spec 2029 1355 2030
subst 10745 10747 1047 10787 10788
refl 10741
law 10790
subst 10744 10740 1047 10789 10791
spec 2038 1355 2039
subst 10739 10741 1048 10792 10793
refl 10735
law 10795
subst 10738 10734 1048 10794 10796
spec 2047 1355 2048
subst 10733 10735 1049 10797 10798
refl 10729
law 10800
subst 10732 10728 1049 10799 10801
spec 2056 1355 2057
subst 10727 10729 1050 10802 10803
+ 1355 10718
+ 1360 10722
= 10806 2054
= 10722 1
+ 1038 1055
+ 1074 1055
= 10810 1
+ 1037 1055
+ 1 10812
+ 1073 1055
+ 5 10814
= 10815 8
= 10814 1
+ 1036 1055
+ 1 10818
+ 1072 1055
+ 5 10820
= 10821 8
= 10820 1
+ 1 2437
+ 5 2439
= 10825 8
refl 10824
law 10827
subst 10826 2437 2393 2461 10828
spec 1998 1055 2000
subst 10823 10824 2401 10829 10830
subst 10823 2401 2354 2425 10831
refl 10819
law 10833
subst 10822 10818 2354 10832 10834
spec 2009 1055 2010
subst 10817 10819 2362 10835 10836
subst 10817 2362 2327 2380 10837
refl 10813
law 10839
subst 10816 10812 2327 10838 10840
spec 2019 1055 2020
subst 10811 10813 2334 10841 10842
subst 10811 2334 1355 2341 10843
+ 1038 414
+ 1074 414
= 10846 2017
refl 10845
law 10848
subst 10847 414 1055 1908 10849
+ 1 414
= 10722 10851
refl 10718
law 10853
subst 10852 719 1038 2201 10854
subst 10808 10845 10809 10850 10855
subst 10808 10809 1355 10844 10856
refl 10805
law 10858
subst 10807 10718 1355 10857 10859
+ 1 10722
= 10723 10861
= 950 1
s 1354
= 1 2224
+ 1354 0
s 10866
+ 1359 0
s 10868
= 10869 192
add0 1354
law 10871
refl 10867
law 10873
subst 10870 10866 1354 10872 10874
addS 1354 0
law 10876
subst 2227 10867 10864 10875 10877
refl 2222
law 10879
subst 10865 2222 10864 10878 10880
= 950 192
refl 10717
law 10883
subst 10882 1025 1354 9864 10884
subst 10863 10864 2222 10881 10885
subst 10863 2222 1355 2293 10886
refl 10719
law 10888
subst 10862 10717 1355 10887 10889
subst 10724 10805 10725 10860 10890
subst 10724 10725 1050 10804 10891
subst 10724 1050 1030 1934 10892
mp 10720 10721 10893
intro 10894
mp 955 569 10895
* 949 949
+ 10897 2513
= 10898 2516
imp 10899 83
all 10900
imp 10901 83
spec 963 0 569
* 1025 1025
+ 10904 2523
+ 2525 51
* 1030 10906
+ 51 10907
= 10905 10908
spec 10900 10906 569
= 10898 1
+ 51 8721
+ 51 10912
+ 51 10913
+ 51 10914
+ 2613 51
* 879 10916
+ 51 10917
= 1 10918
= 10918 215
= 10917 1
* 1050 1467
* 2629 1470
= 10923 1
+ 51 2569
+ 51 10925
+ 51 10926
+ 51 10927
+ 51 10928
+ 51 10929
+ 51 10930
+ 1467 10931
+ 51 2691
+ 51 10933
+ 51 10934
+ 51 10935
+ 51 10936
+ 51 10937
+ 51 10938
+ 1470 10939
= 10940 1
+ 1036 10931
+ 51 10942
+ 1072 10939
+ 51 10944
= 10945 215
= 10944 1
+ 51 2570
+ 51 10948
+ 51 10949
+ 51 10950
+ 51 10951
+ 51 10952
+ 51 10953
+ 1 10954
+ 51 2692
+ 51 10956
+ 51 10957
+ 51 10958
+ 51 10959
+ 51 10960
+ 51 10961
+ 5 10962
= 10963 1
+ 1 10953
+ 51 10965
+ 5 10961
+ 51 10967
= 10968 215
= 10967 1
+ 1 10952
+ 51 10971
+ 5 10960
+ 51 10973
= 10974 215
= 10973 1
+ 1 10951
+ 51 10977
+ 5 10959
+ 51 10979
= 10980 215
= 10979 1
+ 1 10950
+ 51 10983
+ 5 10958
+ 51 10985
= 10986 215
= 10985 1
+ 1 10949
+ 51 10989
+ 5 10957
+ 51 10991
= 10992 215
= 10991 1
+ 1 10948
+ 51 10995
+ 5 10956
+ 51 10997
= 10998 215
spec 1130 2570 1132
refl 10996
law 11001
subst 10999 10995 8717 11000 11002
spec 1130 10948 1132
subst 10994 10996 8718 11003 11004
refl 10990
law 11006
subst 10993 10989 8718 11005 11007
spec 1130 10949 1132
subst 10988 10990 8719 11008 11009
refl 10984
law 11011
subst 10987 10983 8719 11010 11012
spec 1130 10950 1132
subst 10982 10984 8720 11013 11014
refl 10978
law 11016
subst 10981 10977 8720 11015 11017
spec 1130 10951 1132
subst 10976 10978 8721 11018 11019
refl 10972
law 11021
subst 10975 10971 8721 11020 11022
spec 1130 10952 1132
subst 10970 10972 10912 11023 11024
refl 10966
law 11026
subst 10969 10965 10912 11025 11027
spec 1130 10953 1132
subst 10964 10966 10913 11028 11029
+ 1 10931
+ 1 11031
+ 5 10939
+ 5 11033
= 11034 8
= 11033 1
+ 1 10930
+ 51 11037
+ 5 10938
+ 51 11039
= 11040 215
= 11039 1
+ 1 10929
+ 51 11043
+ 5 10937
+ 51 11045
= 11046 215
= 11045 1
+ 1 10928
+ 51 11049
+ 5 10936
+ 51 11051
= 11052 215
= 11051 1
+ 1 10927
+ 51 11055
+ 5 10935
+ 51 11057
= 11058 215
= 11057 1
+ 1 10926
+ 51 11061
+ 5 10934
+ 51 11063
= 11064 215
= 11063 1
+ 1 10925
+ 51 11067
+ 5 10933
+ 51 11069
= 11070 215
spec 1130 2569 1132
refl 11068
law 11073
subst 11071 11067 10948 11072 11074
spec 1130 10925 1132
subst 11066 11068 10949 11075 11076
refl 11062
law 11078
subst 11065 11061 10949 11077 11079
spec 1130 10926 1132
subst 11060 11062 10950 11080 11081
refl 11056
law 11083
subst 11059 11055 10950 11082 11084
spec 1130 10927 1132
subst 11054 11056 10951 11085 11086
refl 11050
law 11088
subst 11053 11049 10951 11087 11089
spec 1130 10928 1132
subst 11048 11050 10952 11090 11091
refl 11044
law 11093
subst 11047 11043 10952 11092 11094
spec 1130 10929 1132
subst 11042 11044 10953 11095 11096
refl 11038
law 11098
subst 11041 11037 10953 11097 11099
spec 1130 10930 1132
subst 11036 11038 10954 11100 11101
refl 11032
law 11103
subst 11035 11031 10954 11102 11104
spec 1998 10931 2000
subst 10947 11032 10955 11105 11106
subst 10947 10955 10913 11030 11107
refl 10943
law 11109
subst 10946 10942 10913 11108 11110
spec 3252 10931 3253
subst 10941 10943 10914 11111 11112
* 1049 1467
+ 7877 11114
* 2628 1470
+ 7879 11116
= 11117 1
+ 1467 11114
+ 1470 11116
= 11120 3250
= 11116 1
+ 51 2567
+ 51 11123
+ 51 11124
+ 51 11125
+ 51 11126
+ 51 11127
+ 1467 11128
+ 51 2689
+ 51 11130
+ 51 11131
+ 51 11132
+ 51 11133
+ 51 11134
+ 1470 11135
= 11136 1
+ 1036 11128
+ 51 11138
+ 1072 11135
+ 51 11140
= 11141 215
= 11140 1
+ 51 2568
+ 51 11144
+ 51 11145
+ 51 11146
+ 51 11147
+ 51 11148
+ 1 11149
+ 51 2690
+ 51 11151
+ 51 11152
+ 51 11153
+ 51 11154
+ 51 11155
+ 5 11156
= 11157 1
+ 1 11148
+ 51 11159
+ 5 11155
+ 51 11161
= 11162 215
= 11161 1
+ 1 11147
+ 51 11165
+ 5 11154
+ 51 11167
= 11168 215
= 11167 1
+ 1 11146
+ 51 11171
+ 5 11153
+ 51 11173
= 11174 215
= 11173 1
+ 1 11145
+ 51 11177
+ 5 11152
+ 51 11179
= 11180 215
= 11179 1
+ 1 11144
+ 51 11183
+ 5 11151
+ 51 11185
= 11186 215
spec 1130 2568 1132
refl 11184
law 11189
subst 11187 11183 10925 11188 11190
spec 1130 11144 1132
subst 11182 11184 10926 11191 11192
refl 11178
law 11194
subst 11181 11177 10926 11193 11195
spec 1130 11145 1132
subst 11176 11178 10927 11196 11197
refl 11172
law 11199
subst 11175 11171 10927 11198 11200
spec 1130 11146 1132
subst 11170 11172 10928 11201 11202
refl 11166
law 11204
subst 11169 11165 10928 11203 11205
spec 1130 11147 1132
subst 11164 11166 10929 11206 11207
refl 11160
law 11209
subst 11163 11159 10929 11208 11210
spec 1130 11148 1132
subst 11158 11160 10930 11211 11212
+ 1 11128
+ 1 11214
+ 5 11135
+ 5 11216
= 11217 8
= 11216 1
+ 1 11127
+ 51 11220
+ 5 11134
+ 51 11222
= 11223 215
= 11222 1
+ 1 11126
+ 51 11226
+ 5 11133
+ 51 11228
= 11229 215
= 11228 1
+ 1 11125
+ 51 11232
+ 5 11132
+ 51 11234
= 11235 215
= 11234 1
+ 1 11124
+ 51 11238
+ 5 11131
+ 51 11240
= 11241 215
= 11240 1
+ 1 11123
+ 51 11244
+ 5 11130
+ 51 11246
= 11247 215
spec 1130 2567 1132
refl 11245
law 11250
subst 11248 11244 11144 11249 11251
spec 1130 11123 1132
subst 11243 11245 11145 11252 11253
refl 11239
law 11255
subst 11242 11238 11145 11254 11256
spec 1130 11124 1132
subst 11237 11239 11146 11257 11258
refl 11233
law 11260
subst 11236 11232 11146 11259 11261
spec 1130 11125 1132
subst 11231 11233 11147 11262 11263
refl 11227
law 11265
subst 11230 11226 11147 11264 11266
spec 1130 11126 1132
subst 11225 11227 11148 11267 11268
refl 11221
law 11270
subst 11224 11220 11148 11269 11271
spec 1130 11127 1132
subst 11219 11221 11149 11272 11273
refl 11215
law 11275
subst 11218 11214 11149 11274 11276
spec 1998 11128 2000
subst 11143 11215 11150 11277 11278
subst 11143 11150 10930 11213 11279
refl 11139
law 11281
subst 11142 11138 10930 11280 11282
spec 3252 11128 3253
subst 11137 11139 10931 11283 11284
* 1048 1467
+ 7877 11286
* 2627 1470
+ 7879 11288
= 11289 1
+ 1467 11286
+ 1470 11288
= 11292 3250
= 11288 1
+ 51 2565
+ 51 11295
+ 51 11296
+ 51 11297
+ 51 11298
+ 1467 11299
+ 51 2687
+ 51 11301
+ 51 11302
+ 51 11303
+ 51 11304
+ 1470 11305
= 11306 1
+ 1036 11299
+ 51 11308
+ 1072 11305
+ 51 11310
= 11311 215
= 11310 1
+ 51 2566
+ 51 11314
+ 51 11315
+ 51 11316
+ 51 11317
+ 1 11318
+ 51 2688
+ 51 11320
+ 51 11321
+ 51 11322
+ 51 11323
+ 5 11324
= 11325 1
+ 1 11317
+ 51 11327
+ 5 11323
+ 51 11329
= 11330 215
= 11329 1
+ 1 11316
+ 51 11333
+ 5 11322
+ 51 11335
= 11336 215
= 11335 1
+ 1 11315
+ 51 11339
+ 5 11321
+ 51 11341
= 11342 215
= 11341 1
+ 1 11314
+ 51 11345
+ 5 11320
+ 51 11347
= 11348 215
spec 1130 2566 1132
refl 11346
law 11351
subst 11349 11345 11123 11350 11352
spec 1130 11314 1132
subst 11344 11346 11124 11353 11354
refl 11340
law 11356
subst 11343 11339 11124 11355 11357
spec 1130 11315 1132
subst 11338 11340 11125 11358 11359
refl 11334
law 11361
subst 11337 11333 11125 11360 11362
spec 1130 11316 1132
subst 11332 11334 11126 11363 11364
refl 11328
law 11366
subst 11331 11327 11126 11365 11367
spec 1130 11317 1132
subst 11326 11328 11127 11368 11369
+ 1 11299
+ 1 11371
+ 5 11305
+ 5 11373
= 11374 8
= 11373 1
+ 1 11298
+ 51 11377
+ 5 11304
+ 51 11379
= 11380 215
= 11379 1
+ 1 11297
+ 51 11383
+ 5 11303
+ 51 11385
= 11386 215
= 11385 1
+ 1 11296
+ 51 11389
+ 5 11302
+ 51 11391
= 11392 215
= 11391 1
+ 1 11295
+ 51 11395
+ 5 11301
+ 51 11397
= 11398 215
spec 1130 2565 1132
refl 11396
law 11401
subst 11399 11395 11314 11400 11402
spec 1130 11295 1132
subst 11394 11396 11315 11403 11404
refl 11390
law 11406
subst 11393 11389 11315 11405 11407
spec 1130 11296 1132
subst 11388 11390 11316 11408 11409
refl 11384
law 11411
subst 11387 11383 11316 11410 11412
spec 1130 11297 1132
subst 11382 11384 11317 11413 11414
refl 11378
law 11416
subst 11381 11377 11317 11415 11417
spec 1130 11298 1132
subst 11376 11378 11318 11418 11419
refl 11372
law 11421
subst 11375 11371 11318 11420 11422
spec 1998 11299 2000
subst 11313 11372 11319 11423 11424
subst 11313 11319 11127 11370 11425
refl 11309
law 11427
subst 11312 11308 11127 11426 11428
spec 3252 11299 3253
subst 11307 11309 11128 11429 11430
* 1047 1467
+ 7877 11432
* 2626 1470
+ 7879 11434
= 11435 1
+ 1467 11432
+ 1470 11434
= 11438 3250
= 11434 1
+ 51 2563
+ 51 11441
+ 51 11442
+ 51 11443
+ 1467 11444
+ 51 2685
+ 51 11446
+ 51 11447
+ 51 11448
+ 1470 11449
= 11450 1
+ 1036 11444
+ 51 11452
+ 1072 11449
+ 51 11454
= 11455 215
= 11454 1
+ 51 2564
+ 51 11458
+ 51 11459
+ 51 11460
+ 1 11461
+ 51 2686
+ 51 11463
+ 51 11464
+ 51 11465
+ 5 11466
= 11467 1
+ 1 11460
+ 51 11469
+ 5 11465
+ 51 11471
= 11472 215
= 11471 1
+ 1 11459
+ 51 11475
+ 5 11464
+ 51 11477
= 11478 215
= 11477 1
+ 1 11458
+ 51 11481
+ 5 11463
+ 51 11483
= 11484 215
spec 1130 2564 1132
refl 11482
law 11487
subst 11485 11481 11295 11486 11488
spec 1130 11458 1132
subst 11480 11482 11296 11489 11490
refl 11476
law 11492
subst 11479 11475 11296 11491 11493
spec 1130 11459 1132
subst 11474 11476 11297 11494 11495
refl 11470
law 11497
subst 11473 11469 11297 11496 11498
spec 1130 11460 1132
subst 11468 11470 11298 11499 11500
+ 1 11444
+ 1 11502
+ 5 11449
+ 5 11504
= 11505 8
= 11504 1
+ 1 11443
+ 51 11508
+ 5 11448
+ 51 11510
= 11511 215
= 11510 1
+ 1 11442
+ 51 11514
+ 5 11447
+ 51 11516
= 11517 215
= 11516 1
+ 1 11441
+ 51 11520
+ 5 11446
+ 51 11522
= 11523 215
spec 1130 2563 1132
refl 11521
law 11526
subst 11524 11520 11458 11525 11527
spec 1130 11441 1132
subst 11519 11521 11459 11528 11529
refl 11515
law 11531
subst 11518 11514 11459 11530 11532
spec 1130 11442 1132
subst 11513 11515 11460 11533 11534
refl 11509
law 11536
subst 11512 11508 11460 11535 11537
spec 1130 11443 1132
subst 11507 11509 11461 11538 11539
refl 11503
law 11541
subst 11506 11502 11461 11540 11542
spec 1998 11444 2000
subst 11457 11503 11462 11543 11544
subst 11457 11462 11298 11501 11545
refl 11453
law 11547
subst 11456 11452 11298 11546 11548
spec 3252 11444 3253
subst 11451 11453 11299 11549 11550
* 1046 1467
+ 7877 11552
* 2625 1470
+ 7879 11554
= 11555 1
+ 1467 11552
+ 1470 11554
= 11558 3250
= 11554 1
+ 51 2561
+ 51 11561
+ 51 11562
+ 1467 11563
+ 51 2683
+ 51 11565
+ 51 11566
+ 1470 11567
= 11568 1
+ 1036 11563
+ 51 11570
+ 1072 11567
+ 51 11572
= 11573 215
= 11572 1
+ 51 2562
+ 51 11576
+ 51 11577
+ 1 11578
+ 51 2684
+ 51 11580
+ 51 11581
+ 5 11582
= 11583 1
+ 1 11577
+ 51 11585
+ 5 11581
+ 51 11587
= 11588 215
= 11587 1
+ 1 11576
+ 51 11591
+ 5 11580
+ 51 11593
= 11594 215
spec 1130 2562 1132
refl 11592
law 11597
subst 11595 11591 11441 11596 11598
spec 1130 11576 1132
subst 11590 11592 11442 11599 11600
refl 11586
law 11602
subst 11589 11585 11442 11601 11603
spec 1130 11577 1132
subst 11584 11586 11443 11604 11605
+ 1 11563
+ 1 11607
+ 5 11567
+ 5 11609
= 11610 8
= 11609 1
+ 1 11562
+ 51 11613
+ 5 11566
+ 51 11615
= 11616 215
= 11615 1
+ 1 11561
+ 51 11619
+ 5 11565
+ 51 11621
= 11622 215
spec 1130 2561 1132
refl 11620
law 11625
subst 11623 11619 11576 11624 11626
spec 1130 11561 1132
subst 11618 11620 11577 11627 11628
refl 11614
law 11630
subst 11617 11613 11577 11629 11631
spec 1130 11562 1132
subst 11612 11614 11578 11632 11633
refl 11608
law 11635
subst 11611 11607 11578 11634 11636
spec 1998 11563 2000
subst 11575 11608 11579 11637 11638
subst 11575 11579 11443 11606 11639
refl 11571
law 11641
subst 11574 11570 11443 11640 11642
spec 3252 11563 3253
subst 11569 11571 11444 11643 11644
* 1045 1467
+ 7877 11646
* 2624 1470
+ 7879 11648
= 11649 1
+ 1467 11646
+ 1470 11648
= 11652 3250
= 11648 1
+ 51 2559
+ 51 11655
+ 1467 11656
+ 51 2681
+ 51 11658
+ 1470 11659
= 11660 1
+ 1036 11656
+ 51 11662
+ 1072 11659
+ 51 11664
= 11665 215
= 11664 1
+ 51 2560
+ 51 11668
+ 1 11669
+ 51 2682
+ 51 11671
+ 5 11672
= 11673 1
+ 1 11668
+ 51 11675
+ 5 11671
+ 51 11677
= 11678 215
spec 1130 2560 1132
refl 11676
law 11681
subst 11679 11675 11561 11680 11682
spec 1130 11668 1132
subst 11674 11676 11562 11683 11684
+ 1 11656
+ 1 11686
+ 5 11659
+ 5 11688
= 11689 8
= 11688 1
+ 1 11655
+ 51 11692
+ 5 11658
+ 51 11694
= 11695 215
spec 1130 2559 1132
refl 11693
law 11698
subst 11696 11692 11668 11697 11699
spec 1130 11655 1132
subst 11691 11693 11669 11700 11701
refl 11687
law 11703
subst 11690 11686 11669 11702 11704
spec 1998 11656 2000
subst 11667 11687 11670 11705 11706
subst 11667 11670 11562 11685 11707
refl 11663
law 11709
subst 11666 11662 11562 11708 11710
spec 3252 11656 3253
subst 11661 11663 11563 11711 11712
* 1044 1467
+ 7877 11714
* 2623 1470
+ 7879 11716
= 11717 1
+ 1467 11714
+ 1470 11716
= 11720 3250
= 11716 1
+ 51 2557
+ 1467 11723
+ 51 2679
+ 1470 11725
= 11726 1
+ 1036 11723
+ 51 11728
+ 1072 11725
+ 51 11730
= 11731 215
= 11730 1
+ 51 2558
+ 1 11734
spec 1130 2558 1132
+ 1 11723
+ 1 11737
+ 5 11725
+ 5 11739
= 11740 8
spec 1130 2557 1132
refl 11738
law 11743
subst 11741 11737 11734 11742 11744
spec 1998 11723 2000
subst 11733 11738 11735 11745 11746
subst 11733 11735 11655 11736 11747
refl 11729
law 11749
subst 11732 11728 11655 11748 11750
spec 3252 11723 3253
subst 11727 11729 11656 11751 11752
* 1043 1467
+ 7877 11754
* 2622 1470
+ 7879 11756
= 11757 1
+ 1467 11754
+ 1470 11756
= 11760 3250
= 11756 1
+ 1467 2555
+ 1470 2677
= 11764 1
+ 1036 2555
+ 51 11766
+ 1072 2677
+ 51 11768
= 11769 215
spec 1998 2555 2000
refl 11767
law 11772
subst 11770 11766 2557 11771 11773
spec 3252 2555 3253
subst 11765 11767 11723 11774 11775
* 1042 1467
+ 7877 11777
* 2621 1470
+ 7879 11779
= 11780 1
+ 1467 11777
+ 1470 11779
= 11783 3250
= 11779 1
+ 5196 5205
+ 5221 5230
= 11787 1
+ 2533 5205
+ 1 11789
+ 2655 5230
+ 5 11791
= 11792 8
= 11791 1
+ 2532 5625
+ 2654 5627
= 11796 5430
refl 11795
law 11798
subst 11797 5625 5271 5696 11799
spec 5772 5205 5778
subst 11794 11795 5388 11800 11801
subst 11794 5388 2554 5470 11802
refl 11790
law 11804
subst 11793 11789 2554 11803 11805
spec 5787 5205 5788
subst 11788 11790 2555 11806 11807
* 1041 1467
+ 7688 11809
* 1077 1470
+ 7690 11811
= 11812 1
+ 5196 11809
+ 5221 11811
= 11815 5785
= 11811 1
+ 5196 5825
+ 5221 5844
= 11819 1
+ 2533 5825
+ 1 11821
+ 2655 5844
+ 5 11823
= 11824 8
= 11823 1
+ 2532 6175
+ 2654 6177
= 11828 5430
refl 11827
law 11830
subst 11829 6175 5882 6235 11831
spec 5772 5825 5778
subst 11826 11827 5982 11832 11833
subst 11826 5982 5204 6042 11834
refl 11822
law 11836
subst 11825 11821 5204 11835 11837
spec 5787 5825 5788
subst 11820 11822 5205 11838 11839
* 1040 1467
+ 7688 11841
* 1076 1470
+ 7690 11843
= 11844 1
+ 5196 11841
+ 5221 11843
= 11847 5785
= 11843 1
+ 5196 6330
+ 5221 6346
= 11851 1
+ 2533 6330
+ 1 11853
+ 2655 6346
+ 5 11855
= 11856 8
= 11855 1
+ 2532 6624
+ 2654 6626
= 11860 5430
refl 11859
law 11862
subst 11861 6624 6381 6673 11863
spec 5772 6330 5778
subst 11858 11859 6464 11864 11865
subst 11858 6464 5824 6513 11866
refl 11854
law 11868
subst 11857 11853 5824 11867 11869
spec 5787 6330 5788
subst 11852 11854 5825 11870 11871
* 1039 1467
+ 7688 11873
* 1075 1470
+ 7690 11875
= 11876 1
+ 5196 11873
+ 5221 11875
= 11879 5785
= 11875 1
+ 5196 6757
+ 5221 6770
= 11883 1
+ 2533 6757
+ 1 11885
+ 2655 6770
+ 5 11887
= 11888 8
= 11887 1
+ 2532 6995
+ 2654 6997
= 11892 5430
refl 11891
law 11894
subst 11893 6995 6802 7033 11895
spec 5772 6757 5778
subst 11890 11891 6868 11896 11897
subst 11890 6868 6329 6906 11898
refl 11886
law 11900
subst 11889 11885 6329 11899 11901
spec 5787 6757 5788
subst 11884 11886 6330 11902 11903
* 1038 1467
+ 7688 11905
* 1074 1470
+ 7690 11907
= 11908 1
+ 5196 11905
+ 5221 11907
= 11911 5785
= 11907 1
+ 5196 7106
+ 5221 7116
= 11915 1
+ 2533 7106
+ 1 11917
+ 2655 7116
+ 5 11919
= 11920 8
= 11919 1
+ 2532 7288
+ 2654 7290
= 11924 5430
refl 11923
law 11926
subst 11925 7288 7145 7315 11927
spec 5772 7106 5778
subst 11922 11923 7194 11928 11929
subst 11922 7194 6756 7221 11930
refl 11918
law 11932
subst 11921 11917 6756 11931 11933
spec 5787 7106 5788
subst 11916 11918 6757 11934 11935
* 1037 1467
+ 7688 11937
* 1073 1470
+ 7690 11939
= 11940 1
+ 5196 11937
+ 5221 11939
= 11943 5785
= 11939 1
+ 5196 7377
+ 5221 7384
= 11947 1
+ 2533 7377
+ 1 11949
+ 2655 7384
+ 5 11951
= 11952 8
= 11951 1
+ 2532 7503
+ 2654 7505
= 11956 5430
refl 11955
law 11958
subst 11957 7503 7410 7519 11959
spec 5772 7377 5778
subst 11954 11955 7442 11960 11961
subst 11954 7442 7105 7458 11962
refl 11950
law 11964
subst 11953 11949 7105 11963 11965
spec 5787 7377 5788
subst 11948 11950 7106 11966 11967
* 1036 1467
+ 7688 11969
* 1072 1470
+ 7690 11971
= 11972 1
+ 5196 11969
+ 5221 11971
= 11975 5785
= 11971 1
+ 5196 5196
+ 5221 5221
= 11979 1
+ 2533 5196
+ 1 11981
+ 2655 5221
+ 5 11983
= 11984 8
= 11983 1
+ 2532 7634
+ 2654 7636
= 11988 5430
refl 11987
law 11990
subst 11989 7634 7591 7639 11991
spec 5772 5196 5778
subst 11986 11987 7606 11992 11993
subst 11986 7606 7376 7611 11994
refl 11982
law 11996
subst 11985 11981 7376 11995 11997
spec 5787 5196 5788
subst 11980 11982 7377 11998 11999
+ 7688 7688
+ 7690 7690
= 12002 1
+ 5196 7688
+ 5221 7690
= 12005 5785
refl 12004
law 12007
subst 12006 7688 5196 7726 12008
= 12002 7730
refl 12001
law 12011
subst 12010 7688 5196 7726 12012
subst 12003 12004 11978 12009 12013
spec 7760 1467 7762
subst 11977 12001 11978 12014 12015
subst 11977 11978 7377 12000 12016
refl 11974
law 12018
subst 11976 11969 7377 12017 12019
+ 1 11971
= 11972 12021
refl 11970
law 12023
subst 12022 7688 5196 7726 12024
subst 11973 11974 11946 12020 12025
spec 7777 1467 7778
subst 11945 11970 11946 12026 12027
subst 11945 11946 7106 11968 12028
refl 11942
law 12030
subst 11944 11937 7106 12029 12031
+ 1 11939
= 11940 12033
refl 11938
law 12035
subst 12034 7688 5196 7726 12036
subst 11941 11942 11914 12032 12037
spec 7793 1467 7794
subst 11913 11938 11914 12038 12039
subst 11913 11914 6757 11936 12040
refl 11910
law 12042
subst 11912 11905 6757 12041 12043
+ 1 11907
= 11908 12045
refl 11906
law 12047
subst 12046 7688 5196 7726 12048
subst 11909 11910 11882 12044 12049
spec 7809 1467 7810
subst 11881 11906 11882 12050 12051
subst 11881 11882 6330 11904 12052
refl 11878
law 12054
subst 11880 11873 6330 12053 12055
+ 1 11875
= 11876 12057
refl 11874
law 12059
subst 12058 7688 5196 7726 12060
subst 11877 11878 11850 12056 12061
spec 7825 1467 7826
subst 11849 11874 11850 12062 12063
subst 11849 11850 5825 11872 12064
refl 11846
law 12066
subst 11848 11841 5825 12065 12067
+ 1 11843
= 11844 12069
refl 11842
law 12071
subst 12070 7688 5196 7726 12072
subst 11845 11846 11818 12068 12073
spec 7841 1467 7842
subst 11817 11842 11818 12074 12075
subst 11817 11818 5205 11840 12076
refl 11814
law 12078
subst 11816 11809 5205 12077 12079
+ 1 11811
= 11812 12081
refl 11810
law 12083
subst 12082 7688 5196 7726 12084
subst 11813 11814 11786 12080 12085
spec 7857 1467 7858
subst 11785 11810 11786 12086 12087
subst 11785 11786 2555 11808 12088
refl 11782
law 12090
subst 11784 11777 2555 12089 12091
+ 1 11779
= 11780 12093
refl 11778
law 12095
subst 12094 7877 1467 7908 12096
subst 11781 11782 11763 12092 12097
spec 7937 1467 7938
subst 11762 11778 11763 12098 12099
subst 11762 11763 11723 11776 12100
refl 11759
law 12102
subst 11761 11754 11723 12101 12103
+ 1 11756
= 11757 12105
refl 11755
law 12107
subst 12106 7877 1467 7908 12108
subst 11758 11759 11724 12104 12109
spec 7953 1467 7954
subst 11722 11755 11724 12110 12111
subst 11722 11724 11656 11753 12112
refl 11719
law 12114
subst 11721 11714 11656 12113 12115
+ 1 11716
= 11717 12117
refl 11715
law 12119
subst 12118 7877 1467 7908 12120
subst 11718 11719 11657 12116 12121
spec 7969 1467 7970
subst 11654 11715 11657 12122 12123
subst 11654 11657 11563 11713 12124
refl 11651
law 12126
subst 11653 11646 11563 12125 12127
+ 1 11648
= 11649 12129
refl 11647
law 12131
subst 12130 7877 1467 7908 12132
subst 11650 11651 11564 12128 12133
spec 7985 1467 7986
subst 11560 11647 11564 12134 12135
subst 11560 11564 11444 11645 12136
refl 11557
law 12138
subst 11559 11552 11444 12137 12139
+ 1 11554
= 11555 12141
refl 11553
law 12143
subst 12142 7877 1467 7908 12144
subst 11556 11557 11445 12140 12145
spec 8001 1467 8002
subst 11440 11553 11445 12146 12147
subst 11440 11445 11299 11551 12148
refl 11437
law 12150
subst 11439 11432 11299 12149 12151
+ 1 11434
= 11435 12153
refl 11433
law 12155
subst 12154 7877 1467 7908 12156
subst 11436 11437 11300 12152 12157
spec 8017 1467 8018
subst 11294 11433 11300 12158 12159
subst 11294 11300 11128 11431 12160
refl 11291
law 12162
subst 11293 11286 11128 12161 12163
+ 1 11288
= 11289 12165
refl 11287
law 12167
subst 12166 7877 1467 7908 12168
subst 11290 11291 11129 12164 12169
spec 8033 1467 8034
subst 11122 11287 11129 12170 12171
subst 11122 11129 10931 11285 12172
refl 11119
law 12174
subst 11121 11114 10931 12173 12175
+ 1 11116
= 11117 12177
refl 11115
law 12179
subst 12178 7877 1467 7908 12180
subst 11118 11119 10932 12176 12181
spec 8049 1467 8050
subst 10924 11115 10932 12182 12183
subst 10924 10932 10914 11113 12184
* 1050 10906
* 2629 10916
= 12187 8047
= 10916 1
= 10916 1675
refl 10906
law 12191
subst 12190 2525 1036 8083 12192
subst 12189 2252 1467 2266 12193
refl 12186
law 12195
subst 12188 10906 1467 12194 12196
* 1 10916
= 10917 12198
refl 10907
law 12200
subst 12199 1030 1050 1933 12201
subst 10921 12186 10922 12197 12202
subst 10921 10922 10914 12185 12203
refl 10908
law 12205
subst 10920 10907 10914 12204 12206
subst 10919 10908 10915 12207 12206
+ 10915 0
add0 10915
law 12210
+ 10915 2523
+ 51 8727
+ 51 12213
+ 51 12214
+ 51 12215
+ 12216 2513
+ 12216 1
= 12217 12218
refl 12212
law 12220
subst 12219 2523 0 8145 12221
= 10898 8149
= 10897 1
* 1354 1354
* 1359 1359
= 12226 1
+ 1354 11128
+ 1359 11135
= 12229 1
+ 1353 11128
+ 51 12231
+ 1358 11135
+ 51 12233
= 12234 215
= 12233 1
+ 1352 11128
+ 51 12237
+ 1357 11135
+ 51 12239
= 12240 215
= 12239 1
+ 1038 11128
+ 51 12243
+ 1074 11135
+ 51 12245
= 12246 215
= 12245 1
+ 1037 11128
+ 1 12249
+ 1073 11135
+ 5 12251
= 12252 8
= 12251 1
+ 1 11138
+ 5 11140
= 12256 8
refl 12255
law 12258
subst 12257 11138 10930 11280 12259
spec 2009 11128 2010
subst 12254 12255 11037 12260 12261
subst 12254 11037 10953 11097 12262
refl 12250
law 12264
subst 12253 12249 10953 12263 12265
spec 2019 11128 2020
subst 12248 12250 10965 12266 12267
subst 12248 10965 10912 11025 12268
refl 12244
law 12270
subst 12247 12243 10912 12269 12271
spec 2029 11128 2030
subst 12242 12244 10913 12272 12273
refl 12238
law 12275
subst 12241 12237 10913 12274 12276
spec 2038 11128 2039
subst 12236 12238 10914 12277 12278
refl 12232
law 12280
subst 12235 12231 10914 12279 12281
spec 2047 11128 2048
subst 12230 12232 10915 12282 12283
* 1353 1354
+ 9570 12285
* 1358 1359
+ 9572 12287
= 12288 1
+ 1354 12285
+ 1359 12287
= 12291 2045
= 12287 1
+ 1354 11443
+ 1359 11448
= 12295 1
+ 1353 11443
+ 51 12297
+ 1358 11448
+ 51 12299
= 12300 215
= 12299 1
+ 1352 11443
+ 51 12303
+ 1357 11448
+ 51 12305
= 12306 215
= 12305 1
+ 1038 11443
+ 51 12309
+ 1074 11448
+ 51 12311
= 12312 215
= 12311 1
+ 1037 11443
+ 1 12315
+ 1073 11448
+ 5 12317
= 12318 8
= 12317 1
+ 1036 11443
+ 1 12321
+ 1072 11448
+ 5 12323
= 12324 8
= 12323 1
+ 1 11508
+ 5 11510
= 12328 8
refl 12327
law 12330
subst 12329 11508 11460 11535 12331
spec 1998 11443 2000
subst 12326 12327 11469 12332 12333
subst 12326 11469 11297 11496 12334
refl 12322
law 12336
subst 12325 12321 11297 12335 12337
spec 2009 11443 2010
subst 12320 12322 11383 12338 12339
subst 12320 11383 11316 11410 12340
refl 12316
law 12342
subst 12319 12315 11316 12341 12343
spec 2019 11443 2020
subst 12314 12316 11333 12344 12345
subst 12314 11333 11125 11360 12346
refl 12310
law 12348
subst 12313 12309 11125 12347 12349
spec 2029 11443 2030
subst 12308 12310 11126 12350 12351
refl 12304
law 12353
subst 12307 12303 11126 12352 12354
spec 2038 11443 2039
subst 12302 12304 11127 12355 12356
refl 12298
law 12358
subst 12301 12297 11127 12357 12359
spec 2047 11443 2048
subst 12296 12298 11128 12360 12361
* 1352 1354
+ 9570 12363
* 1357 1359
+ 9572 12365
= 12366 1
+ 1354 12363
+ 1359 12365
= 12369 2045
= 12365 1
+ 1354 2559
+ 1359 2681
= 12373 1
+ 1353 2559
+ 51 12375
+ 1358 2681
+ 51 12377
= 12378 215
= 12377 1
+ 1352 2559
+ 51 12381
+ 1357 2681
+ 51 12383
= 12384 215
= 12383 1
+ 1038 2559
+ 51 12387
+ 1074 2681
+ 51 12389
= 12390 215
= 12389 1
+ 1037 2559
+ 1 12393
+ 1073 2681
+ 5 12395
= 12396 8
= 12395 1
+ 1036 2559
+ 1 12399
+ 1072 2681
+ 5 12401
= 12402 8
spec 1998 2559 2000
refl 12400
law 12405
subst 12403 12399 2561 12404 12406
spec 2009 2559 2010
subst 12398 12400 2562 12407 12408
refl 12394
law 12410
subst 12397 12393 2562 12409 12411
spec 2019 2559 2020
subst 12392 12394 2563 12412 12413
refl 12388
law 12415
subst 12391 12387 2563 12414 12416
spec 2029 2559 2030
subst 12386 12388 11441 12417 12418
refl 12382
law 12420
subst 12385 12381 11441 12419 12421
spec 2038 2559 2039
subst 12380 12382 11442 12422 12423
refl 12376
law 12425
subst 12379 12375 11442 12424 12426
spec 2047 2559 2048
subst 12374 12376 11443 12427 12428
* 1038 1354
+ 9570 12430
* 1074 1359
+ 9572 12432
= 12433 1
+ 1354 12430
+ 1359 12432
= 12436 2045
= 12432 1
+ 7378 5828
+ 7385 5847
= 12440 1
+ 7377 5828
+ 1 12442
+ 7384 5847
+ 5 12444
= 12445 8
= 12444 1
+ 7376 5828
+ 1 12448
+ 7383 5847
+ 5 12450
= 12451 8
= 12450 1
+ 2535 5828
+ 1 12454
+ 2657 5847
+ 5 12456
= 12457 8
= 12456 1
+ 2534 5828
+ 2532 12460
+ 2656 5847
+ 2654 12462
= 12463 5430
= 12462 1
+ 2533 5828
+ 2532 12466
+ 2655 5847
+ 2654 12468
= 12469 5430
= 12468 1
+ 2532 6157
+ 2654 6159
= 12473 5430
refl 12472
law 12475
subst 12474 6157 5885 6250 12476
spec 5772 5828 5778
subst 12471 12472 5964 12477 12478
subst 12471 5964 5207 6057 12479
refl 12467
law 12481
subst 12470 12466 5207 12480 12482
spec 9131 5828 9132
subst 12465 12467 5613 12483 12484
subst 12465 5613 5273 5706 12485
refl 12461
law 12487
subst 12464 12460 5273 12486 12488
spec 9141 5828 9142
subst 12459 12461 5376 12489 12490
subst 12459 5376 2556 5480 12491
refl 12455
law 12493
subst 12458 12454 2556 12492 12494
spec 9151 5828 9152
subst 12453 12455 2557 12495 12496
refl 12449
law 12498
subst 12452 12448 2557 12497 12499
spec 9160 5828 9161
subst 12447 12449 2558 12500 12501
refl 12443
law 12503
subst 12446 12442 2558 12502 12504
spec 9169 5828 9170
subst 12441 12443 2559 12505 12506
* 1037 1354
+ 9409 12508
* 1073 1359
+ 9411 12510
= 12511 1
+ 7378 12508
+ 7385 12510
= 12514 9167
= 12510 1
+ 7378 6759
+ 7385 6772
= 12518 1
+ 7377 6759
+ 1 12520
+ 7384 6772
+ 5 12522
= 12523 8
= 12522 1
+ 7376 6759
+ 1 12526
+ 7383 6772
+ 5 12528
= 12529 8
= 12528 1
+ 2535 6759
+ 1 12532
+ 2657 6772
+ 5 12534
= 12535 8
= 12534 1
+ 2534 6759
+ 2532 12538
+ 2656 6772
+ 2654 12540
= 12541 5430
= 12540 1
+ 2533 6759
+ 2532 12544
+ 2655 6772
+ 2654 12546
= 12547 5430
= 12546 1
+ 2532 6983
+ 2654 6985
= 12551 5430
refl 12550
law 12553
subst 12552 6983 6804 7043 12554
spec 5772 6759 5778
subst 12549 12550 6856 12555 12556
subst 12549 6856 6331 6916 12557
refl 12545
law 12559
subst 12548 12544 6331 12558 12560
spec 9131 6759 9132
subst 12543 12545 6618 12561 12562
subst 12543 6618 6382 6678 12563
refl 12539
law 12565
subst 12542 12538 6382 12564 12566
spec 9141 6759 9142
subst 12537 12539 6458 12567 12568
subst 12537 6458 5825 6518 12569
refl 12533
law 12571
subst 12536 12532 5825 12570 12572
spec 9151 6759 9152
subst 12531 12533 5826 12573 12574
refl 12527
law 12576
subst 12530 12526 5826 12575 12577
spec 9160 6759 9161
subst 12525 12527 5827 12578 12579
refl 12521
law 12581
subst 12524 12520 5827 12580 12582
spec 9169 6759 9170
subst 12519 12521 5828 12583 12584
* 1036 1354
+ 9409 12586
* 1072 1359
+ 9411 12588
= 12589 1
+ 7378 12586
+ 7385 12588
= 12592 9167
= 12588 1
+ 7378 7378
+ 7385 7385
= 12596 1
+ 7377 7378
+ 1 12598
+ 7384 7385
+ 5 12600
= 12601 8
= 12600 1
+ 7376 7378
+ 1 12604
+ 7383 7385
+ 5 12606
= 12607 8
= 12606 1
+ 2535 7378
+ 1 12610
+ 2657 7385
+ 5 12612
= 12613 8
= 12612 1
+ 2534 7378
+ 2532 12616
+ 2656 7385
+ 2654 12618
= 12619 5430
= 12618 1
+ 2533 7378
+ 2532 12622
+ 2655 7385
+ 2654 12624
= 12625 5430
= 12624 1
+ 2532 7497
+ 2654 7499
= 12629 5430
refl 12628
law 12631
subst 12630 7497 7411 7524 12632
spec 5772 7378 5778
subst 12627 12628 7436 12633 12634
subst 12627 7436 7106 7463 12635
refl 12623
law 12637
subst 12626 12622 7106 12636 12638
spec 9131 7378 9132
subst 12621 12623 7288 12639 12640
subst 12621 7288 7145 7315 12641
refl 12617
law 12643
subst 12620 12616 7145 12642 12644
spec 9141 7378 9142
subst 12615 12617 7194 12645 12646
subst 12615 7194 6756 7221 12647
refl 12611
law 12649
subst 12614 12610 6756 12648 12650
spec 9151 7378 9152
subst 12609 12611 6757 12651 12652
refl 12605
law 12654
subst 12608 12604 6757 12653 12655
spec 9160 7378 9161
subst 12603 12605 6758 12656 12657
refl 12599
law 12659
subst 12602 12598 6758 12658 12660
spec 9169 7378 9170
subst 12597 12599 6759 12661 12662
+ 9409 9409
+ 9411 9411
= 12665 1
+ 7378 9409
+ 7385 9411
= 12668 9167
refl 12667
law 12670
subst 12669 9409 7378 9496 12671
= 12665 9500
refl 12664
law 12674
subst 12673 9409 7378 9496 12675
subst 12666 12667 12595 12672 12676
spec 7760 1354 7762
subst 12594 12664 12595 12677 12678
subst 12594 12595 6759 12663 12679
refl 12591
law 12681
subst 12593 12586 6759 12680 12682
+ 1 12588
= 12589 12684
refl 12587
law 12686
subst 12685 9409 7378 9496 12687
subst 12590 12591 12517 12683 12688
spec 7777 1354 7778
subst 12516 12587 12517 12689 12690
subst 12516 12517 5828 12585 12691
refl 12513
law 12693
subst 12515 12508 5828 12692 12694
+ 1 12510
= 12511 12696
refl 12509
law 12698
subst 12697 9409 7378 9496 12699
subst 12512 12513 12439 12695 12700
spec 7793 1354 7794
subst 12438 12509 12439 12701 12702
subst 12438 12439 2559 12507 12703
refl 12435
law 12705
subst 12437 12430 2559 12704 12706
+ 1 12432
= 12433 12708
refl 12431
law 12710
subst 12709 9570 1354 9674 12711
subst 12434 12435 12372 12707 12712
spec 9703 1354 9704
subst 12371 12431 12372 12713 12714
subst 12371 12372 11443 12429 12715
refl 12368
law 12717
subst 12370 12363 11443 12716 12718
+ 1 12365
= 12366 12720
refl 12364
law 12722
subst 12721 9570 1354 9674 12723
subst 12367 12368 12294 12719 12724
spec 9719 1354 9720
subst 12293 12364 12294 12725 12726
subst 12293 12294 11128 12362 12727
refl 12290
law 12729
subst 12292 12285 11128 12728 12730
+ 1 12287
= 12288 12732
refl 12286
law 12734
subst 12733 9570 1354 9674 12735
subst 12289 12290 12228 12731 12736
spec 9735 1354 9736
subst 12227 12286 12228 12737 12738
subst 12227 12228 10915 12284 12739
* 1354 1025
* 1359 949
= 12742 9733
refl 12741
law 12744
subst 12743 1025 1354 9864 12745
* 1 949
= 10897 12747
refl 10904
law 12749
subst 12748 1025 1354 9864 12750
subst 12224 12741 12225 12746 12751
subst 12224 12225 10915 12740 12752
refl 10905
law 12754
subst 12223 10904 10915 12753 12755
subst 10911 12212 12209 12222 12756
subst 10911 12209 10915 12211 12757
subst 10911 10915 10908 12208 12758
mp 10909 10910 12759
intro 12760
mp 10902 10903 12761
intro 12762
mp 965 10896 12763
intro 12764
mp 968 10896 12765
intro 12766
mp 971 569 12767
= 1025 51
= 51 1025
= 9802 949
imp 12771 83
all 12772
imp 12773 83
spec 9813 1025 9814
+ 719 51
+ 412 12776
= 12777 1025
spec 12772 12776 569
+ 875 51
+ 412 12780
= 12781 1
= 1 949
subst 12783 1025 1354 9864 9861
+ 1053 1352
spec 1727 1352 1728
+ 1053 12776
+ 1053 12780
= 12788 1725
= 12780 1
= 12780 1675
refl 12776
law 12792
subst 12791 719 1038 2201 12793
subst 12790 2240 1352 2278 12794
refl 12787
law 12796
subst 12789 12776 1352 12795 12797
+ 1 12780
= 12781 12799
refl 12777
law 12801
subst 12800 412 1053 1898 12802
subst 12782 12787 12785 12798 12803
subst 12782 12785 1354 12786 12804
subst 12782 1354 1025 12784 12805
mp 12778 12779 12806
intro 12807
mp 12774 12775 12808
subst 12783 1025 51 569 9861
mp 12770 12809 12810
intro 12811
+ 571 413
+ 12813 732
= 12814 837
imp 12815 83
all 12816
imp 12817 83
imp 12818 83
all 12819
imp 12820 83
s 956
+ 12822 1
= 12823 726
imp 12824 83
all 12825
imp 12826 83
imp 801 9828
imp 12827 12828
imp 12821 12829
spec 9892 1025 9893
spec 12830 51 12831
mp 979 12832 569
mp 955 12833 10895
mp 9885 12834 10187
mp 12769 12812 12835
intro 12836
mp 980 12768 12837
intro 12838
mp 983 569 12839
= 720 873
= 878 915
imp 12842 83
all 12843
imp 12844 83
= 725 5
imp 12846 83
all 12847
imp 12848 83
imp 2323 83
imp 12849 12850
spec 188 720 569
spec 12851 873 12852
+ 1027 12776
= 12854 873
spec 12843 12776 569
+ 877 12780
= 12857 1
+ 1936 1352
+ 1939 1357
= 12860 1
+ 1935 1352
+ 51 12862
+ 1938 1357
+ 51 12864
= 12865 215
= 12864 1
+ 1355 1352
+ 51 12868
+ 1360 1357
+ 51 12870
= 12871 215
= 12870 1
+ 1354 1352
+ 51 12874
+ 1359 1357
+ 51 12876
= 12877 215
= 12876 1
+ 1353 1352
+ 51 12880
+ 1358 1357
+ 51 12882
= 12883 215
= 12882 1
+ 1352 1352
+ 51 12886
+ 1357 1357
+ 51 12888
= 12889 215
= 12888 1
+ 1038 1352
+ 51 12892
+ 1074 1357
+ 51 12894
= 12895 215
= 12894 1
+ 1037 1352
+ 1 12898
+ 1073 1357
+ 5 12900
= 12901 8
= 12900 1
+ 1036 1352
+ 1 12904
+ 1072 1357
+ 5 12906
= 12907 8
= 12906 1
+ 1 1381
+ 5 1383
= 12911 8
refl 12910
law 12913
subst 12912 1381 1275 1386 12914
spec 1998 1352 2000
subst 12909 12910 1312 12915 12916
subst 12909 1312 1185 1317 12917
refl 12905
law 12919
subst 12908 12904 1185 12918 12920
spec 2009 1352 2010
subst 12903 12905 1230 12921 12922
subst 12903 1230 1064 1235 12923
refl 12899
law 12925
subst 12902 12898 1064 12924 12926
spec 2019 1352 2020
subst 12897 12899 1123 12927 12928
subst 12897 1123 1043 1133 12929
refl 12893
law 12931
subst 12896 12892 1043 12930 12932
spec 2029 1352 2030
subst 12891 12893 1044 12933 12934
refl 12887
law 12936
subst 12890 12886 1044 12935 12937
spec 2038 1352 2039
subst 12885 12887 1045 12938 12939
refl 12881
law 12941
subst 12884 12880 1045 12940 12942
spec 2047 1352 2048
subst 12879 12881 1046 12943 12944
refl 12875
law 12946
subst 12878 12874 1046 12945 12947
spec 2056 1352 2057
subst 12873 12875 1047 12948 12949
refl 12869
law 12951
subst 12872 12868 1047 12950 12952
spec 2065 1352 2066
subst 12867 12869 1048 12953 12954
refl 12863
law 12956
subst 12866 12862 1048 12955 12957
spec 2074 1352 2075
subst 12861 12863 1049 12958 12959
+ 1936 12776
+ 1939 12780
= 12962 2072
refl 12961
law 12964
subst 12963 12776 1352 12795 12965
= 12857 12799
refl 12854
law 12968
subst 12967 1027 1936 2502 12969
subst 12858 12961 12859 12966 12970
subst 12858 12859 1049 12960 12971
subst 12858 1049 873 10592 12972
mp 12855 12856 12973
intro 12974
mp 12845 12853 12975
spec 9888 873 9894
mp 991 12977 569
mp 883 12978 2510
mp 921 12979 10569
mp 12841 12976 12980
intro 12981
mp 992 569 12982
= 720 1025
= 1025 720
= 951 876
imp 12986 83
all 12987
imp 12988 83
= 12823 5
imp 12990 83
all 12991
imp 12992 83
imp 9828 83
imp 12993 12994
spec 188 1025 569
spec 12995 720 12996
+ 10717 51
= 12998 720
spec 12987 51 569
+ 950 51
= 13001 1
= 13001 1675
refl 12998
law 13004
subst 13003 10717 1355 10887 13005
subst 13002 2216 1935 2298 13006
subst 13002 1935 720 9822 13007
mp 12999 13000 13008
intro 13009
mp 12989 12997 13010
subst 9821 720 1025 569 2494
mp 12985 13011 13012
intro 13013
spec 9888 1025 9894
mp 1000 13015 569
mp 883 13016 2510
mp 955 13017 10895
mp 12984 13014 13018
intro 13019
mp 1001 569 13020
= 873 1025
= 1025 873
= 951 915
imp 13024 83
all 13025
imp 13026 83
spec 12995 873 12996
+ 10717 1025
= 13029 873
spec 13025 1025 569
+ 950 949
= 13032 1
+ 1355 1354
+ 1360 1359
= 13035 1
+ 1354 1354
+ 51 13037
+ 1359 1359
+ 51 13039
= 13040 215
= 13039 1
+ 1353 1354
+ 51 13043
+ 1358 1359
+ 51 13045
= 13046 215
= 13045 1
+ 1352 1354
+ 51 13049
+ 1357 1359
+ 51 13051
= 13052 215
= 13051 1
+ 1038 1354
+ 51 13055
+ 1074 1359
+ 51 13057
= 13058 215
= 13057 1
+ 1037 1354
+ 1 13061
+ 1073 1359
+ 5 13063
= 13064 8
= 13063 1
+ 1036 1354
+ 1 13067
+ 1072 1359
+ 5 13069
= 13070 8
= 13069 1
+ 1 1369
+ 5 1371
= 13074 8
refl 13073
law 13076
subst 13075 1369 1277 1396 13077
spec 1998 1354 2000
subst 13072 13073 1300 13078 13079
subst 13072 1300 1187 1327 13080
refl 13068
law 13082
subst 13071 13067 1187 13081 13083
spec 2009 1354 2010
subst 13066 13068 1218 13084 13085
subst 13066 1218 1066 1245 13086
refl 13062
law 13088
subst 13065 13061 1066 13087 13089
spec 2019 1354 2020
subst 13060 13062 1111 13090 13091
subst 13060 1111 1045 1143 13092
refl 13056
law 13094
subst 13059 13055 1045 13093 13095
spec 2029 1354 2030
subst 13054 13056 1046 13096 13097
refl 13050
law 13099
subst 13053 13049 1046 13098 13100
spec 2038 1354 2039
subst 13048 13050 1047 13101 13102
refl 13044
law 13104
subst 13047 13043 1047 13103 13105
spec 2047 1354 2048
subst 13042 13044 1048 13106 13107
refl 13038
law 13109
subst 13041 13037 1048 13108 13110
spec 2056 1354 2057
subst 13036 13038 1049 13111 13112
+ 1355 1025
+ 1360 949
= 13115 2054
refl 13114
law 13117
subst 13116 1025 1354 9864 13118
= 13032 9868
refl 13029
law 13121
subst 13120 10717 1355 10887 13122
subst 13033 13114 13034 13119 13123
subst 13033 13034 1049 13113 13124
subst 13033 1049 873 10592 13125
mp 13030 13031 13126
intro 13127
mp 13027 13028 13128
subst 10591 873 1025 569 10554
mp 13023 13129 13130
intro 13131
spec 10706 1025 10707
mp 1008 13133 569
mp 921 13134 10569
mp 955 13135 10895
mp 13022 13132 13136
intro 13137
mp 1009 13021 13138
intro 13139
mp 1012 12983 13140
intro 13141
mp 1015 12840 13142
intro 13143
mp 1018 10716 13144
intro 13145
mp 1021 10193 13146
intro 13147
mp 1024 1026 13148
intro 13149
mp 871 874 13150
intro 13151
mp 718 721 13152
intro 13153
gen 13154
mp 568 570 13155
intro 13156
spec 394 1 569
mp 219 13158 569
* 410 5
+ 461 13160
* 410 1
+ 51 13162
= 13161 13163
imp 13164 83
all 13165
imp 13166 83
imp 13167 83
all 13168
imp 13169 83
* 167 0
+ 396 13171
= 13172 400
imp 13173 83
all 13174
imp 13175 83
spec 13168 0 569
* 6 0
+ 2654 13178
+ 51 58
= 13179 13180
spec 13174 1 569
= 13172 1
= 396 1
* 192 192
* 6 6
= 13186 1
s 192
* 13188 1
+ 51 13189
s 6
* 13191 5
+ 51 13192
* 192 5
+ 51 13194
= 13193 13195
= 1 17
refl 5
law 13198
subst 13197 5 192 569 13199
refl 13190
law 13201
subst 13196 192 5 13200 13202
+ 1 2532
+ 1 13204
+ 51 13205
= 1 13193
= 13193 215
= 13192 1
* 1726 1
* 2098 5
= 13211 1
* 215 1
+ 55 13213
* 1061 5
+ 1528 13215
= 13216 1
+ 1 13213
+ 5 13215
= 13219 8
= 13215 1
+ 55 2532
+ 1528 2654
+ 1 2654
= 13223 13224
refl 13222
law 13226
subst 13225 55 1 1534 13227
spec 1569 1 1570
spec 1568 1 13229
subst 13221 13222 13204 13228 13230
refl 13218
law 13232
subst 13220 13213 13204 13231 13233
+ 1 13215
= 13216 13235
refl 13214
law 13237
subst 13236 55 1 1534 13238
subst 13217 13218 13205 13234 13239
* 2098 1
+ 55 1566
= 13241 13242
spec 1569 215 1570
spec 13243 1 13244
subst 13212 13214 13205 13240 13245
= 13192 64
= 13191 1
+ 215 51
+ 1061 51
= 13250 1
spec 1168 51 1171
subst 13251 2109 1726 2114 13252
s 215
= 1 13250
+ 215 0
s 13256
+ 1061 0
s 13258
= 13259 192
add0 215
law 13261
refl 13257
law 13263
subst 13260 13256 215 13262 13264
addS 215 0
law 13266
subst 13251 13257 13254 13265 13267
refl 13249
law 13269
subst 13255 13249 13254 13268 13270
= 13191 192
refl 13188
law 13273
subst 13272 192 215 1697 13274
subst 13248 13254 13249 13271 13275
subst 13248 13249 1726 13253 13276
refl 13189
law 13278
subst 13247 13188 1726 13277 13279
subst 13209 13210 13205 13246 13280
subst 13208 13189 13205 13281 13202
subst 13207 13190 13206 13282 13202
* 215 215
* 1061 1061
= 13285 1
+ 215 13204
spec 1168 13204 1171
* 1 215
+ 1174 13289
* 5 1061
+ 1177 13291
= 13292 1
+ 215 13289
+ 1061 13291
= 13295 1167
= 13291 1
+ 52 2532
+ 7680 2654
= 13299 13224
refl 13298
law 13301
subst 13300 52 1 7716 13302
spec 7723 1 7724
subst 13297 13298 13204 13303 13304
refl 13294
law 13306
subst 13296 13289 13204 13305 13307
+ 1 13291
= 13292 13309
refl 13290
law 13311
subst 13310 1174 215 1553 13312
subst 13293 13294 13287 13308 13313
spec 1568 215 13229
subst 13286 13290 13287 13314 13315
subst 13286 13287 13206 13288 13316
* 215 192
* 1061 6
= 13319 1566
refl 13318
law 13321
subst 13320 192 215 1697 13322
= 13186 1701
refl 13185
law 13325
subst 13324 192 215 1697 13326
subst 13187 13318 13284 13323 13327
subst 13187 13284 13206 13317 13328
subst 13187 13206 13190 13283 13329
subst 13187 13190 13180 13203 13330
= 396 2532
refl 2654
law 13333
subst 13332 5 192 569 13334
subst 13184 13185 13180 13331 13335
+ 2654 0
add0 2654
law 13338
= 13172 5434
= 13171 1
* 1061 0
mul0 1061
law 13343
= 13171 8140
= 167 1
= 25 42
spec 15 5 569
spec 13347 51 13348
+ 17 51
= 1 13350
= 13350 1
+ 17 0
s 13353
= 13354 192
add0 5
law 13356
refl 1684
law 13358
subst 13355 1683 5 13357 13359
addS 5 0
law 13361
subst 13352 1684 6 13360 13362
refl 1678
law 13364
subst 13351 1678 6 13363 13365
subst 13346 1678 1061 13349 13366
refl 13178
law 13368
subst 13345 6 1061 13367 13369
subst 13341 13342 0 13344 13370
refl 13179
law 13372
subst 13340 13178 0 13371 13373
subst 13183 13337 2654 13339 13374
subst 13183 2654 13180 13336 13375
mp 13181 13182 13376
intro 13377
mp 13176 13177 13378
intro 13379
mp 13170 569 13380
intro 13381
gen 13382
mp 195 13159 13383
intro 13384
dne 13385
intro 13386
gen 13387
mp 409 13157 13388
intro 13389
spec 197 1 569
= 0 1
imp 13392 83
imp 219 13393
spec 188 0 569
spec 13394 1 13395
mp 219 13396 569
= 1 5
refl 1
law 13399
subst 13398 1 0 569 13400
mp 13392 13397 13401
intro 13402
mp 191 13391 13403
intro 13404
gen 13405
mp 395 13390 13406
intro 13407
= 8 111
imp 13409 83
all 13410
imp 13411 83
= 17 1
imp 13412 13413
imp 120 13414
spec 213 5 569
spec 13415 1 13416
+ 17 281
= 290 13418
imp 13419 83
all 13420
imp 13421 83
imp 13422 83
all 13423
imp 13424 83
+ 5 126
= 411 13426
imp 13427 83
all 13428
imp 13429 83
imp 13430 120
imp 13425 13431
v n6
* 13433 5
+ 111 13434
* 13433 1
+ 17 13436
= 13435 13437
imp 13438 83
all 13439
imp 13440 83
imp 13441 83
all 13442
imp 13443 83
+ 5 277
= 168 13445
imp 13446 83
all 13447
imp 13448 83
imp 13449 107
imp 13444 13450
all 13451
spec 378 17 569
spec 13452 5 13453
spec 13432 1 13454
mp 314 13455 569
= 112 370
imp 13457 83
all 13458
imp 13459 83
= 411 126
imp 13461 83
all 13462
imp 13463 83
= 127 5
imp 13465 83
all 13466
imp 13467 83
= 411 5
imp 13469 83
all 13470
imp 13471 83
imp 13468 13472
imp 13464 13473
+ 419 1
= 13475 17
imp 13476 83
all 13477
imp 13478 83
= 13475 5
imp 13480 83
all 13481
imp 13482 83
imp 107 13483
imp 13479 13484
all 13485
spec 124 6 569
spec 13486 17 13487
spec 13474 42 13488
mp 383 13489 569
spec 13458 1 569
+ 1 111
= 112 13492
spec 15 17 569
spec 13493 1 13494
mp 13347 13491 13495
intro 13496
mp 13460 13490 13497
mp 374 13456 13498
mp 107 13417 13499
= 7 280
imp 13501 83
all 13502
imp 13503 83
+ 111 278
= 13505 13418
imp 13506 83
all 13507
imp 13508 83
imp 13509 83
all 13510
imp 13511 83
= 168 13426
imp 13513 83
all 13514
imp 13515 83
imp 13516 107
imp 13512 13517
spec 13452 1 13453
spec 13518 5 13519
+ 17 278
+ 126 281
= 13521 13522
imp 13523 83
all 13524
imp 13525 83
imp 13526 83
all 13527
imp 13528 83
imp 13425 13529
+ 17 13434
+ 111 13436
= 13531 13532
imp 13533 83
all 13534
imp 13535 83
imp 13536 83
all 13537
imp 13538 83
imp 13444 13539
all 13540
spec 326 17 569
spec 13541 5 13542
spec 13530 1 13543
mp 314 13544 569
mp 323 13520 13545
= 112 280
imp 13547 83
all 13548
imp 13549 83
= 168 126
imp 13551 83
all 13552
imp 13553 83
imp 13468 185
imp 13554 13555
+ 5 17
= 411 17
imp 13558 83
all 13559
imp 13560 83
imp 107 13472
imp 13561 13562
all 13563
spec 124 192 569
spec 13564 17 13565
spec 13556 13557 13566
mp 387 13567 569
= 18 13557
spec 13548 5 569
spec 13493 5 13494
mp 13569 13570 13571
intro 13572
mp 13550 13568 13573
mp 13504 13546 13574
mp 203 13500 13575
intro 13576
intro 13577
intro 13578
gen 13579
gen 13580
gen 13581
mp 393 13408 13582
intro 13583
= 168 17
imp 13585 83
all 13586
imp 13587 83
spec 180 5 569
+ 370 1
= 13590 17
imp 13591 83
all 13592
imp 13593 83
= 411 276
imp 13595 83
all 13596
imp 13597 83
+ 276 1
= 13599 5
imp 13600 83
all 13601
imp 13602 83
imp 13603 13472
imp 13598 13604
spec 13486 42 13487
spec 13605 5 13606
mp 374 13607 569
imp 185 13603
imp 13512 13609
+ 17 277
+ 13611 1
= 13612 5
imp 13613 83
all 13614
imp 13615 83
imp 185 13616
imp 13444 13617
all 13618
spec 361 17 569
spec 13619 1 13620
spec 13610 5 13621
mp 323 13622 13545
imp 120 83
imp 13624 387
spec 368 5 569
spec 13625 1 13626
mp 199 13627 569
mp 366 13623 13628
mp 13594 13608 13629
mp 13588 13589 13630
intro 13631
dne 13632
intro 13633
intro 13634
gen 13635
gen 13636
gen 13637
mp 379 13584 13638
intro 13639
imp 13398 83
spec 209 1 569
spec 208 5 13642
imp 13624 13412
spec 205 5 569
spec 13644 1 13645
mp 199 13646 569
mp 203 13643 13647
imp 13413 120
spec 109 5 569
spec 13649 1 13650
subst 13398 1 5 569 13400
mp 103 13651 13652
mp 107 569 13653
intro 13654
mp 13641 13648 13655
intro 13656
gen 13657
gen 13658
mp 369 13640 13659
intro 13660
= 25 167
imp 13662 83
all 13663
imp 13664 83
= 112 410
imp 13666 83
all 13667
imp 13668 83
imp 13472 120
imp 13669 13670
= 127 17
imp 13672 83
all 13673
imp 13674 83
imp 107 13468
imp 13675 13676
all 13677
spec 124 5 569
spec 13678 6 13679
spec 13671 1 13680
spec 101 5 569
mp 13665 13681 13682
mp 185 13683 569
+ 111 126
+ 13685 1
= 13686 17
imp 13687 83
all 13688
imp 13689 83
= 158 17
imp 13691 83
all 13692
imp 13693 83
= 13686 134
imp 13695 83
all 13696
imp 13697 83
+ 126 277
+ 13699 1
= 13700 132
imp 13701 83
all 13702
imp 13703 83
= 133 5
imp 13705 83
all 13706
imp 13707 83
= 13700 5
imp 13709 83
all 13710
imp 13711 83
imp 13708 13712
imp 13704 13713
+ 277 13433
+ 13715 1
= 13716 17
imp 13717 83
all 13718
imp 13719 83
= 13716 5
imp 13721 83
all 13722
imp 13723 83
imp 107 13724
imp 13720 13725
all 13726
spec 124 280 569
spec 13727 25 13728
spec 13714 5 13729
= 112 111
imp 13731 83
all 13732
imp 13733 83
= 127 126
imp 13735 83
all 13736
imp 13737 83
+ 277 1
= 13739 5
imp 13740 83
all 13741
imp 13742 83
+ 126 5
= 13700 13744
imp 13745 83
all 13746
imp 13747 83
imp 13743 13748
imp 13738 13749
= 13739 277
imp 13751 83
all 13752
imp 13753 83
+ 277 17
+ 13755 1
+ 277 5
= 13756 13757
imp 13758 83
all 13759
imp 13760 83
imp 107 13761
imp 13754 13762
all 13763
+ 13433 1
= 13765 111
imp 13766 83
all 13767
imp 13768 83
+ 13433 17
+ 13770 1
= 13771 134
imp 13772 83
all 13773
imp 13774 83
imp 107 13775
imp 13769 13776
all 13777
all 13778
spec 143 17 569
spec 13779 17 13780
spec 13764 111 13781
spec 13750 1 13782
spec 91 17 569
mp 13734 13783 13784
= 306 5
imp 13786 83
all 13787
imp 13788 83
= 281 5
imp 13790 83
all 13791
imp 13792 83
imp 191 13743
imp 13793 13794
spec 233 111 569
spec 13795 1 13796
+ 132 281
= 290 13798
imp 13799 83
all 13800
imp 13801 83
imp 13802 83
all 13803
imp 13804 83
imp 13805 13789
imp 13789 13805
imp 13807 83
imp 13806 13808
+ 277 13434
+ 13755 13436
= 13810 13811
imp 13812 83
all 13813
imp 13814 83
imp 13815 83
all 13816
imp 13817 83
imp 13818 13793
imp 13793 13818
imp 13820 83
imp 13819 13821
imp 13822 83
v n7
* 13824 5
+ 111 13825
* 13824 1
+ 336 13827
= 13826 13828
imp 13829 83
all 13830
imp 13831 83
imp 13832 83
all 13833
imp 13834 83
= 13436 5
imp 13836 83
all 13837
imp 13838 83
imp 13835 13839
imp 13839 13835
imp 13841 83
imp 13840 13842
imp 13843 83
all 13844
spec 351 111 569
spec 13845 17 13846
spec 13823 1 13847
mp 13806 569 569
intro 13849
intro 13850
mp 13809 13848 13851
intro 13852
dne 13853
= 13810 13437
imp 13855 83
all 13856
imp 13857 83
imp 13858 83
all 13859
imp 13860 83
= 1 134
refl 25
law 13863
subst 13862 25 5 569 13864
subst 13861 5 25 13865 569
mp 13805 13854 13866
mp 13789 13797 13867
mp 191 13868 569
mp 13468 13785 13869
mp 13698 13730 13870
= 134 1
imp 13872 13708
spec 109 25 569
spec 13873 5 13874
mp 104 13875 569
mp 13694 13871 13876
intro 13877
= 111 1
imp 13879 83
imp 13483 13880
spec 188 17 569
spec 13881 5 13882
mp 13561 13883 569
+ 111 0
= 13885 1
= 13885 112
refl 13353
law 13888
subst 13887 0 1 13401 13889
subst 13886 25 5 569 13890
= 1 13885
add0 17
law 13893
subst 13892 13353 17 13894 13889
subst 13879 13353 5 13891 13895
mp 37 13884 13896
intro 13897
mp 191 13878 13898
mp 13690 569 13899
intro 13900
gen 13901
mp 106 13684 13902
intro 13903
dne 13904
intro 13905
intro 13906
gen 13907
gen 13908
gen 13909
mp 362 13661 13910
intro 13911
+ 0 306
= 315 13913
imp 13914 83
all 13915
imp 13916 83
imp 13917 83
all 13918
imp 13919 83
+ 0 281
= 13521 13921
imp 13922 83
all 13923
imp 13924 83
imp 13925 83
all 13926
imp 13927 83
imp 13928 13789
spec 274 17 569
spec 13929 1 13930
+ 336 304
+ 13885 306
= 13932 13933
imp 13934 83
all 13935
imp 13936 83
imp 13937 83
all 13938
imp 13939 83
+ 280 278
+ 13353 281
= 13941 13942
imp 13943 83
all 13944
imp 13945 83
imp 13946 83
all 13947
imp 13948 83
= 13505 13921
imp 13950 83
all 13951
imp 13952 83
imp 13953 83
all 13954
imp 13955 83
imp 13949 13956
+ 276 13434
+ 280 13436
= 13958 13959
imp 13960 83
all 13961
imp 13962 83
imp 13963 83
all 13964
imp 13965 83
+ 126 13434
= 13967 13532
imp 13968 83
all 13969
imp 13970 83
imp 13971 83
all 13972
imp 13973 83
imp 13966 13974
all 13975
+ 276 13825
+ 280 13827
= 13977 13978
imp 13979 83
all 13980
imp 13981 83
imp 13982 83
all 13983
imp 13984 83
+ 126 13825
+ 111 13827
= 13986 13987
imp 13988 83
all 13989
imp 13990 83
imp 13991 83
all 13992
imp 13993 83
imp 13985 13994
all 13995
all 13996
spec 302 17 569
spec 13997 1 13998
spec 13976 0 13999
spec 13957 5 14000
+ 126 111
+ 14002 278
= 14003 13418
imp 14004 83
all 14005
imp 14006 83
imp 14007 83
all 14008
imp 14009 83
= 1 13353
refl 1683
law 14012
subst 14011 1683 5 13357 14013
refl 8
law 14015
spec 13530 8 13543
mp 344 14017 569
subst 13529 8 8 14016 14018
subst 14010 5 1683 14014 14019
mp 13940 14001 14020
mp 13920 13931 14021
intro 14022
mp 345 569 14023
= 13932 316
imp 14025 83
all 14026
imp 14027 83
imp 14028 83
all 14029
imp 14030 83
+ 14002 281
= 13521 14032
imp 14033 83
all 14034
imp 14035 83
imp 14036 83
all 14037
imp 14038 83
imp 14010 14039
spec 13541 8 13542
spec 14040 5 14041
+ 126 0
+ 14043 281
= 13521 14044
imp 14045 83
all 14046
imp 14047 83
imp 14048 83
all 14049
imp 14050 83
imp 13956 13949
imp 13974 13966
all 14053
imp 13994 13985
all 14055
all 14056
spec 331 17 569
spec 14057 1 14058
spec 14054 0 14059
spec 14052 5 14060
imp 13789 13928
spec 334 17 569
spec 14062 1 14063
mp 253 14064 569
mp 13920 14061 14065
subst 14051 8 8 14016 14066
subst 14010 1683 5 13357 14067
mp 14031 14042 14068
intro 14069
mp 346 14024 14070
intro 14071
gen 14072
gen 14073
gen 14074
mp 352 13912 14075
intro 14076
= 305 13913
imp 14078 83
all 14079
imp 14080 83
imp 14081 83
all 14082
imp 14083 83
* 111 0
+ 17 14085
= 14086 265
imp 14087 83
all 14088
imp 14089 83
spec 14082 0 569
* 17 0
+ 5 14092
+ 0 70
= 14093 14094
spec 14088 1 569
= 14086 1
= 147 1
* 1 17
+ 0 147
= 1 14100
= 14100 1
+ 0 14099
spec 3 14099 569
= 14100 2
* 1 111
= 241 14106
spec 66 17 569
spec 14107 1 14108
refl 14094
law 14110
subst 14105 70 14099 14109 14111
subst 14102 14103 14099 14104 14112
subst 14101 14094 14099 14113 14111
subst 14098 14099 14094 14114 14109
= 1 147
refl 70
law 14117
subst 14116 70 5 569 14118
subst 13413 70 14094 14115 14119
= 14086 25
mul0 17
law 14122
refl 14093
law 14124
subst 14121 14092 0 14123 14125
subst 14097 1683 5 13357 14126
subst 14097 5 14094 14120 14127
mp 14095 14096 14128
intro 14129
mp 14090 14091 14130
intro 14131
mp 14084 569 14132
intro 14133
gen 14134
mp 229 569 14135
intro 14136
dne 14137
intro 14138
gen 14139
gen 14140
mp 335 14077 14141
intro 14142
+ 111 277
+ 14144 13434
+ 13685 13436
= 14145 14146
imp 14147 83
all 14148
imp 14149 83
imp 14150 83
all 14151
imp 14152 83
+ 126 13433
+ 14154 13825
+ 13699 13827
= 14155 14156
imp 14157 83
all 14158
imp 14159 83
imp 14160 83
all 14161
imp 14162 83
* 13433 17
+ 14144 14164
= 14165 14146
imp 14166 83
all 14167
imp 14168 83
spec 14161 5 569
spec 14167 1 569
= 14165 1
+ 17 290
+ 277 14164
+ 111 14174
= 14175 1
+ 17 291
+ 111 13967
= 14178 1
* 1 277
+ 14180 280
+ 13685 13434
= 1 14182
= 14182 1
+ 280 14180
* 5 13433
+ 13685 14186
= 14187 1
+ 14180 111
+ 17 14189
+ 14186 1
+ 111 14191
+ 14186 112
= 14192 14193
+ 126 8
+ 5 127
= 14195 14196
all 14197
spec 34 17 569
spec 14198 14180 14199
spec 14194 111 14200
+ 111 14180
+ 17 14202
+ 126 14186
+ 111 14204
= 14205 112
+ 1 126
= 127 14207
spec 15 111 569
spec 14208 14180 14209
refl 14203
law 14211
subst 14206 14202 14189 14210 14212
+ 111 127
= 13686 14214
+ 13744 1
= 14216 14195
all 14217
spec 23 17 569
spec 14218 111 14219
spec 14215 14180 14220
subst 14188 14203 14190 14213 14221
subst 14188 14190 14181 14201 14222
= 14182 13686
* 1 13433
= 13436 14225
spec 66 277 569
spec 14226 1 14227
refl 282
law 14229
subst 14224 281 14180 14228 14230
subst 14184 14185 14181 14223 14231
subst 14183 282 14181 14232 14230
= 14178 112
= 13967 1
= 13967 127
refl 291
law 14237
subst 14236 281 14180 14228 14238
subst 14235 14202 14189 14210 14239
refl 14177
law 14241
subst 14234 291 14189 14240 14242
subst 14179 14190 14181 14201 14243
subst 14179 14181 282 14233 14244
= 14175 112
refl 14173
law 14247
subst 14246 290 291 569 14248
subst 14176 14177 282 14245 14249
* 5 277
+ 14251 276
= 1 14175
+ 14251 126
+ 17 14254
* 17 13433
+ 14256 1
+ 111 14257
+ 14256 112
= 14258 14259
spec 14198 14251 14199
spec 14260 126 14261
= 14174 1
+ 126 14251
+ 1 277
= 13739 14265
spec 15 126 569
spec 14266 14251 14267
= 14174 13739
spec 14226 5 14227
refl 290
law 14271
subst 14269 278 14251 14270 14272
subst 14263 14264 14254 14268 14273
subst 14246 290 14254 14274 14248
subst 14176 14255 14252 14262 14275
subst 14253 14173 14252 14276 14248
+ 276 14251
+ 14144 14256
= 14279 1
+ 17 14264
+ 277 14256
+ 111 14282
= 14283 112
refl 14281
law 14285
subst 14284 14264 14254 14268 14286
+ 14144 1
+ 111 13739
= 14288 14289
spec 14218 126 14219
spec 14290 14251 14291
subst 14280 14281 14255 14287 14292
subst 14280 14255 14252 14262 14293
= 14165 14288
refl 279
law 14296
subst 14295 278 14251 14270 14297
subst 14172 14278 14252 14294 14298
subst 14172 14252 14173 14277 14299
subst 14172 14173 282 14250 14300
mp 283 14171 14301
intro 14302
mp 14169 14170 14303
intro 14304
mp 14163 569 14305
intro 14306
gen 14307
mp 294 569 14308
intro 14309
dne 14310
mp 14153 569 14311
intro 14312
gen 14313
mp 297 569 14314
intro 14315
dne 14316
intro 14317
gen 14318
gen 14319
gen 14320
gen 14321
mp 332 14143 14322
intro 14323
= 13505 13522
imp 14325 83
all 14326
imp 14327 83
imp 14328 83
all 14329
imp 14330 83
+ 277 13436
= 13967 14332
imp 14333 83
all 14334
imp 14335 83
imp 14336 83
all 14337
imp 14338 83
spec 14337 1 569
= 307 305
spec 14326 5 569
* 277 17
+ 126 14343
= 1 14344
refl 305
law 14346
subst 14345 305 307 569 14347
mp 14341 14342 14348
intro 14349
mp 14328 14340 14350
intro 14351
mp 14339 569 14352
intro 14353
gen 14354
mp 310 569 14355
intro 14356
dne 14357
mp 14331 569 14358
intro 14359
gen 14360
mp 313 569 14361
intro 14362
dne 14363
intro 14364
gen 14365
gen 14366
gen 14367
mp 327 14324 14368
intro 14369
+ 126 13436
= 13810 14371
imp 14372 83
all 14373
imp 14374 83
imp 14375 83
all 14376
imp 14377 83
+ 13433 13825
+ 277 13827
= 14379 14380
imp 14381 83
all 14382
imp 14383 83
imp 14384 83
all 14385
imp 14386 83
= 14174 14371
imp 14388 83
all 14389
imp 14390 83
spec 14385 5 569
spec 14389 1 569
= 14173 14177
+ 1 14174
+ 1 13967
= 14395 14396
= 14174 13967
imp 14397 14398
* 13824 111
+ 13433 14400
+ 1 14401
= 14402 13
= 14401 5
imp 14403 14404
all 14405
spec 46 290 569
spec 14406 291 14407
spec 14399 17 14408
= 1 14178
subst 14410 14177 14181 14244 14242
subst 14184 14181 14177 14411 14232
subst 14172 282 14177 14412 569
= 1 14165
subst 14414 279 14252 14299 14297
subst 14176 14252 279 14415 14276
subst 14176 279 14177 14413 14416
mp 14394 14409 14417
mp 292 14393 14418
intro 14419
mp 14391 14392 14420
intro 14421
mp 14387 569 14422
intro 14423
gen 14424
mp 285 569 14425
intro 14426
dne 14427
mp 14378 569 14428
intro 14429
gen 14430
mp 288 569 14431
intro 14432
dne 14433
intro 14434
gen 14435
gen 14436
gen 14437
gen 14438
mp 303 14370 14439
intro 14440
= 306 111
imp 14442 83
all 14443
imp 14444 83
+ 111 145
= 306 14446
imp 14447 83
all 14448
imp 14449 83
= 306 145
imp 14451 83
all 14452
imp 14453 83
= 281 13744
imp 14455 83
all 14456
imp 14457 83
= 281 126
imp 14459 83
all 14460
imp 14461 83
imp 14458 14462
imp 13793 14463
= 13436 18
imp 14465 83
all 14466
imp 14467 83
= 13436 17
imp 14469 83
all 14470
imp 14471 83
imp 14468 14472
imp 13839 14473
all 14474
spec 262 111 569
spec 14475 17 14476
spec 14464 147 14477
= 147 147
spec 14452 5 569
refl 147
law 14481
mp 14479 14480 14482
intro 14483
mp 14454 14478 14484
= 241 264
spec 14448 1 569
= 304 1
= 1 14446
refl 264
law 14490
subst 14489 264 265 569 14491
+ 0 304
= 1 14493
= 14493 1
+ 0 14106
spec 3 14106 569
= 14493 2
* 1 126
= 306 14499
spec 66 111 569
spec 14500 1 14501
refl 265
law 14503
subst 14498 241 14106 14502 14504
subst 14495 14496 14106 14497 14505
subst 14494 265 14106 14506 14504
subst 14488 14106 265 14507 14502
subst 14488 265 264 14492 14508
mp 14486 14487 14509
intro 14510
mp 14450 14485 14511
mp 14445 569 14512
intro 14513
gen 14514
mp 268 569 14515
intro 14516
dne 14517
mp 245 569 14518
intro 14519
gen 14520
mp 271 569 14521
intro 14522
dne 14523
intro 14524
gen 14525
gen 14526
mp 275 14441 14527
intro 14528
= 241 13557
imp 14530 83
all 14531
imp 14532 83
= 306 17
imp 14534 83
all 14535
imp 14536 83
= 306 18
imp 14538 83
all 14539
imp 14540 83
imp 14541 13789
imp 14537 14542
= 281 17
imp 14544 83
all 14545
imp 14546 83
= 281 18
imp 14548 83
all 14549
imp 14550 83
imp 14551 13793
imp 14547 14552
all 14553
spec 257 17 569
spec 14554 1 14555
spec 14543 5 14556
mp 253 14557 569
spec 13347 1 13348
subst 13789 8 13 14559 569
mp 14533 14558 14560
intro 14561
intro 14562
gen 14563
gen 14564
gen 14565
mp 263 14529 14566
intro 14567
= 306 336
imp 14569 83
all 14570
= 281 111
imp 14572 83
all 14573
imp 14574 83
+ 14002 1
= 14576 126
imp 14577 83
all 14578
imp 14579 83
= 17 0
= 1 111
refl 17
law 14583
subst 14582 17 0 569 14584
spec 86 126 569
subst 13839 0 17 14585 14586
intro 14587
= 112 0
imp 14589 83
all 14590
imp 14591 83
spec 239 17 569
+ 0 126
= 13686 14594
imp 14595 83
all 14596
imp 14597 83
+ 0 5
= 14216 14599
imp 14600 83
all 14601
imp 14602 83
= 127 0
imp 14604 83
all 14605
imp 14606 83
imp 14603 14607
+ 13757 1
= 14609 18
imp 14610 83
all 14611
imp 14612 83
= 13739 17
imp 14614 83
all 14615
imp 14616 83
imp 14613 14617
all 14618
spec 165 17 569
spec 14619 0 14620
spec 14608 111 14621
= 14576 14594
imp 14623 83
all 14624
imp 14625 83
= 13686 14002
imp 14627 83
all 14628
imp 14629 83
+ 277 126
= 13700 14631
imp 14632 83
all 14633
imp 14634 83
+ 14631 1
= 14636 5
imp 14637 83
all 14638
imp 14639 83
imp 14640 13712
imp 14635 14641
+ 0 111
spec 13727 336 13728
spec 14642 14643 14644
= 280 336
= 13685 1
imp 14647 13712
spec 109 280 569
spec 14648 336 14649
= 1 14002
spec 14208 17 14209
refl 336
law 14653
subst 14651 336 280 14652 14654
mp 14646 14650 14655
mp 14630 14645 14656
= 127 14594
imp 14658 83
all 14659
imp 14660 83
= 14636 277
imp 14662 83
all 14663
imp 14664 83
imp 13743 14640
imp 14665 14666
+ 13433 277
+ 14668 1
= 14669 17
imp 14670 83
all 14671
imp 14672 83
= 14669 5
imp 14674 83
all 14675
imp 14676 83
imp 107 14677
imp 14673 14678
all 14679
spec 124 336 569
spec 14680 111 14681
spec 14667 14643 14682
mp 14580 14683 569
= 111 14643
= 126 1
imp 14686 13743
spec 109 111 569
spec 14687 14643 14688
= 1 14594
spec 3 111 569
refl 14643
law 14692
subst 14690 14643 111 14691 14693
mp 14685 14689 14694
mp 14661 14684 14695
mp 14626 14657 14696
mp 14598 14622 14697
mp 14592 14593 14698
mp 14581 14588 14699
intro 14700
+ 278 1
= 14702 126
imp 14703 83
all 14704
imp 14705 83
= 14576 278
imp 14707 83
all 14708
imp 14709 83
= 14636 14164
imp 14711 83
all 14712
imp 14713 83
+ 14164 1
= 14715 5
imp 14716 83
all 14717
imp 14718 83
imp 14719 14640
imp 14714 14720
spec 14680 306 14681
spec 14721 111 14722
= 336 306
= 14002 1
imp 14725 14640
spec 109 336 569
spec 14726 306 14727
= 1 278
refl 306
law 14730
subst 14729 306 336 569 14731
mp 14724 14728 14732
mp 14710 14723 14733
+ 14343 1
= 14735 126
imp 14736 83
all 14737
imp 14738 83
= 14702 14343
imp 14740 83
all 14741
imp 14742 83
* 13433 111
= 14715 14744
imp 14745 83
all 14746
imp 14747 83
+ 14744 1
= 14749 5
imp 14750 83
all 14751
imp 14752 83
imp 14753 14719
imp 14748 14754
+ 14400 1
= 14756 17
imp 14757 83
all 14758
imp 14759 83
= 14756 5
imp 14761 83
all 14762
imp 14763 83
imp 107 14764
imp 14760 14765
all 14766
spec 124 306 569
spec 14767 304 14768
spec 14755 111 14769
= 13765 13433
imp 14771 83
all 14772
imp 14773 83
= 14715 13434
imp 14775 83
all 14776
imp 14777 83
imp 107 14778
imp 14774 14779
+ 13824 1
= 14781 13824
imp 14782 83
all 14783
imp 14784 83
* 13824 17
+ 14786 1
= 14787 13825
imp 14788 83
all 14789
imp 14790 83
imp 107 14791
imp 14785 14792
all 14793
v n8
+ 14795 1
= 14796 111
imp 14797 83
all 14798
imp 14799 83
* 14795 17
+ 14801 1
= 14802 147
imp 14803 83
all 14804
imp 14805 83
imp 107 14806
imp 14800 14807
all 14808
all 14809
spec 156 126 569
spec 14810 126 14811
spec 14794 1 14812
spec 14780 5 14813
spec 91 126 569
mp 13754 14814 14815
mp 203 14816 13647
mp 14743 14770 14817
= 304 111
= 14343 1
imp 14820 14753
spec 109 304 569
spec 14821 111 14822
mp 14819 14823 569
mp 14739 14818 14824
mp 14706 14734 14825
mp 14580 14701 14826
mp 14575 569 14827
intro 14828
= 13436 126
imp 14830 83
all 14831
imp 14832 83
spec 14831 1 569
= 13522 14002
+ 1 13434
= 14836 14207
= 13434 126
imp 14837 14838
+ 1 14786
= 14840 13
= 14786 5
imp 14841 14842
all 14843
spec 46 281 569
spec 14844 111 14845
spec 14839 126 14846
= 13810 1
+ 14343 281
+ 14744 13434
= 14850 1
* 277 25
* 13433 134
= 14853 1
= 14853 13436
refl 14852
law 14856
subst 14855 25 5 569 14857
subst 14854 278 14002 569 14858
= 1 14853
* 13433 112
+ 14744 13436
= 14861 14862
* 13824 8
+ 13825 13827
= 14864 14865
all 14866
spec 74 277 569
spec 14867 17 14868
spec 14863 1 14869
subst 14860 14852 14849 14870 14857
subst 14851 14852 14002 14859 14871
= 13810 14836
= 1 14744
refl 14343
law 14875
subst 14874 14343 126 569 14876
refl 13522
law 14878
subst 14873 126 14343 14877 14879
subst 14848 14849 14002 14872 14880
mp 14835 14847 14881
mp 14572 14834 14882
intro 14883
mp 14833 569 14884
intro 14885
gen 14886
mp 106 569 14887
intro 14888
dne 14889
mp 14575 569 14890
intro 14891
mp 199 14829 14892
intro 14893
dne 14894
mp 14575 569 14895
intro 14896
gen 14897
mp 14571 569 14898
intro 14899
dne 14900
mp 14537 569 14901
intro 14902
gen 14903
mp 244 569 14904
intro 14905
dne 14906
intro 14907
intro 14908
gen 14909
gen 14910
gen 14911
mp 258 14568 14912
intro 14913
spec 213 1 569
spec 212 0 14915
mp 238 14916 569
spec 96 1 569
mp 96 14917 14918
intro 14919
gen 14920
mp 240 14914 14921
intro 14922
+ 147 1
= 14924 17
imp 14925 83
all 14926
imp 14927 83
= 112 147
imp 14929 83
all 14930
imp 14931 83
= 127 145
imp 14933 83
all 14934
imp 14935 83
= 146 5
imp 14937 83
all 14938
imp 14939 83
imp 14940 13468
imp 14936 14941
imp 107 13743
imp 14617 14943
all 14944
spec 124 17 569
spec 14945 70 14946
spec 14942 5 14947
= 127 304
imp 14949 83
all 14950
imp 14951 83
imp 219 14952
spec 225 17 569
spec 14953 1 14954
imp 13393 219
imp 96 14956
spec 209 0 569
spec 14957 1 14958
mp 96 14959 14918
refl 0
law 14961
subst 190 0 1 569 14962
mp 190 569 14963
intro 14964
mp 13393 14960 14965
mp 219 14955 14966
mp 14932 14948 14967
imp 14098 14940
spec 109 70 569
spec 14969 5 14970
mp 227 14971 569
mp 14928 14968 14972
intro 14973
= 5 0
= 147 241
subst 14976 1 0 569 14118
subst 14098 14092 0 14123 14977
subst 13413 70 0 14978 14119
mp 14975 569 14979
intro 14980
mp 191 14974 14981
mp 116 569 14982
intro 14983
gen 14984
mp 229 569 14985
intro 14986
dne 14987
intro 14988
intro 14989
gen 14990
gen 14991
mp 234 14923 14992
intro 14993
* 17 51
+ 14995 1
= 14996 69
imp 14997 83
all 14998
imp 14999 83
= 25 14995
imp 15001 83
all 15002
imp 15003 83
* 111 51
= 112 15005
imp 15006 83
all 15007
imp 15008 83
+ 15005 1
= 15010 5
imp 15011 83
all 15012
imp 15013 83
imp 15014 120
imp 15009 15015
spec 13678 7680 13679
spec 15016 59 15017
= 5 7680
spec 13649 7680 13650
= 1 14995
spec 53 5 569
refl 7680
law 15023
subst 15021 7680 5 15022 15024
mp 15019 15020 15025
mp 15004 15018 15026
= 25 17
imp 15028 83
all 15029
imp 15030 83
= 15010 147
imp 15032 83
all 15033
imp 15034 83
imp 219 15035
imp 13734 15036
= 146 304
imp 15038 83
all 15039
imp 15040 83
imp 107 15041
imp 13738 15042
all 15043
= 13739 111
imp 15045 83
all 15046
imp 15047 83
= 14735 147
imp 15049 83
all 15050
imp 15051 83
imp 107 15052
imp 15048 15053
all 15054
all 15055
spec 156 5 569
spec 15056 5 15057
spec 15044 51 15058
spec 15037 1 15059
spec 91 5 569
mp 15031 15060 15061
mp 219 15062 569
mp 15000 15027 15063
intro 15064
gen 15065
gen 15066
mp 226 14994 15067
intro 15068
spec 13486 1 13487
spec 13563 5 15070
imp 13413 83
imp 15072 13472
imp 120 15073
spec 209 5 569
spec 15074 1 15075
mp 107 15076 569
mp 186 15077 569
mp 185 15071 15078
mp 203 15079 569
mp 13588 13589 15080
intro 15081
dne 15082
intro 15083
intro 15084
gen 15085
gen 15086
mp 214 15069 15087
intro 15088
mp 191 13391 569
= 13475 111
imp 15091 83
all 15092
imp 15093 83
spec 15092 1 569
+ 419 5
= 15096 1
= 1 132
refl 134
law 15099
subst 15098 134 17 569 15100
subst 14582 17 134 15101 14584
= 15096 127
+ 51 13492
+ 111 192
+ 126 6
= 1 15106
= 15106 1
+ 111 215
+ 126 1061
= 15110 1
+ 51 112
+ 51 13744
= 15113 215
spec 14208 1 14209
refl 15112
law 15116
subst 15114 112 13492 15115 15117
+ 126 215
+ 51 127
= 15119 15120
+ 277 8
+ 5 13739
= 15122 15123
all 15124
spec 34 111 569
spec 15125 51 15126
spec 15121 1 15127
subst 15111 15112 15104 15118 15128
= 15106 127
refl 15105
law 15131
subst 15130 192 215 1697 15132
subst 15108 15109 15104 15129 15133
subst 15107 15105 15104 15134 15132
+ 51 111
+ 15136 1
+ 51 126
+ 15138 5
= 15139 1
+ 15138 1
= 15141 15120
spec 1169 111 1170
spec 15142 1 15143
subst 15140 15112 15104 15118 15144
= 15096 13
= 419 1
+ 111 51
spec 14208 51 14209
+ 126 51
= 1 15150
= 15150 1
s 13885
s 14043
= 15154 192
add0 111
law 15156
refl 15153
law 15158
subst 15155 13885 111 15157 15159
addS 111 0
law 15161
subst 15152 15153 410 15160 15162
refl 15148
law 15164
subst 15151 15148 410 15163 15165
subst 15147 15148 15136 15149 15166
refl 411
law 15168
subst 15146 410 15136 15167 15169
subst 15097 15137 15104 15145 15170
subst 15097 15104 15105 15135 15171
subst 15103 192 5 13200 15172
subst 15097 134 17 15102 15173
mp 13558 15095 15174
intro 15175
mp 15094 569 15176
intro 15177
gen 15178
mp 195 15090 15179
intro 15180
dne 15181
mp 13561 569 15182
intro 15183
= 111 112
subst 15185 0 1 13401 13895
subst 13879 25 5 569 15186
mp 37 569 15187
intro 15188
dne 15189
mp 13561 569 15190
intro 15191
mp 191 15184 15192
intro 15193
dne 15194
mp 13561 569 15195
intro 15196
gen 15197
mp 106 569 15198
intro 15199
dne 15200
intro 15201
intro 15202
gen 15203
gen 15204
mp 210 15089 15205
intro 15206
imp 185 83
= 8 167
imp 15209 83
all 15210
imp 15211 83
imp 15208 15212
all 15213
imp 205 15214
all 15215
imp 96 83
imp 15217 238
all 15218
ind 205
mp 96 569 14918
intro 15221
dne 15222
intro 15223
gen 15224
mp 15219 15220 15225
= 25 410
imp 15227 83
all 15228
imp 15229 83
= 8 419
imp 15231 83
all 15232
imp 15233 83
spec 174 1 569
spec 173 17 15235
imp 13468 83
= 8 126
imp 15238 83
all 15239
imp 15240 83
imp 15237 15241
spec 15242 1 569
= 13475 6
imp 15244 83
all 15245
imp 15246 83
imp 13468 15247
spec 174 17 569
spec 15248 1 15249
mp 120 15250 569
subst 13483 192 5 13200 15251
mp 13561 569 15252
intro 15253
mp 13624 15243 15254
mp 13412 15236 15255
subst 15234 192 5 13200 15256
mp 15230 569 15257
intro 15258
gen 15259
mp 195 15090 15260
intro 15261
dne 15262
mp 15212 569 15263
intro 15264
= 8 410
imp 15266 83
all 15267
imp 15268 83
spec 96 6 569
subst 15269 0 1 13401 15270
mp 15212 569 15271
intro 15272
mp 191 15265 15273
intro 15274
dne 15275
intro 15276
gen 15277
intro 15278
gen 15279
mp 15216 15226 15280
mp 206 15207 15281
intro 15282
= 192 0
imp 15284 83
= 6 192
imp 15286 83
all 15287
imp 15288 83
imp 15285 15289
imp 197 15290
all 15291
= 0 0
imp 15293 83
= 0 192
imp 15295 83
all 15296
imp 15297 83
imp 15294 15298
ind 197
mp 15293 569 14962
intro 15301
dne 15302
intro 15303
mp 15299 15300 15304
= 192 192
spec 15287 1 569
refl 192
law 15308
mp 15306 15307 15309
intro 15310
intro 15311
intro 15312
gen 15313
mp 15292 15305 15314
mp 198 15283 15315
intro 15316
mp 185 15071 569
spec 109 1 569
spec 108 5 15319
subst 13197 5 1 569 13199
mp 13398 15320 15321
mp 203 15318 15322
mp 13588 13589 15323
intro 15324
intro 15325
gen 15326
gen 15327
mp 189 15317 15328
intro 15329
nz 1
law 15331
+ 5 192
= 15333 1683
+ 1 6
= 15335 1681
= 6 0
imp 15336 15337
+ 1 167
= 15339 13
= 167 5
imp 15340 15341
all 15342
spec 46 192 569
spec 15343 0 15344
spec 15338 5 15345
+ 17 6
= 15347 1
+ 167 5
= 15349 1
subst 15350 5 1683 14014 569
+ 51 13
= 1 15349
+ 51 17
+ 15354 5
= 15355 1
+ 51 18
= 15357 215
refl 1129
law 15359
subst 15358 8 13 14559 15360
+ 15354 1
+ 51 25
= 15362 15363
spec 1169 5 1170
spec 15364 1 15365
subst 15356 1129 15352 15361 15366
= 15349 13
refl 7
law 15369
subst 15368 6 1061 13367 15370
subst 15350 1167 15352 15367 15371
subst 15353 7 15352 15372 15370
+ 17 1061
= 15374 1
+ 17 215
= 15376 15363
+ 111 8
+ 5 112
= 15378 15379
all 15380
spec 34 5 569
spec 15381 51 15382
spec 15377 1 15383
subst 15375 1129 15352 15361 15384
= 15347 25
refl 15333
law 15387
subst 15386 192 215 1697 15388
subst 15348 1128 15352 15385 15389
subst 15348 15352 7 15373 15390
subst 15348 7 1683 15351 15391
mp 15334 15346 15392
mp 15284 15332 15393
mp 83 569 15394
intro 15395
gen 15396
mp 178 569 15397
intro 15398
dne 15399
intro 15400
gen 15401
mp 181 15330 15402
intro 15403
= 411 167
imp 15405 83
all 15406
imp 15407 83
spec 15406 1 569
+ 410 5
= 15410 192
subst 13197 5 25 13865 13199
= 15410 1
+ 51 42
s 25
s 134
= 1 15416
= 15416 1
+ 42 51
+ 370 51
= 15420 1
+ 1 15354
spec 1130 17 1132
+ 1 13350
+ 5 15148
= 15425 8
spec 13493 51 13494
refl 15424
law 15428
subst 15426 13350 15354 15427 15429
= 13590 15379
spec 22 17 1999
spec 15431 51 15432
subst 15421 15424 15422 15430 15433
subst 15421 15422 15414 15423 15434
s 42
= 1 15420
+ 42 0
s 15438
+ 370 0
s 15440
= 15441 192
add0 42
law 15443
refl 15439
law 15445
subst 15442 15438 42 15444 15446
addS 42 0
law 15448
subst 15421 15439 15436 15447 15449
refl 15419
law 15451
subst 15437 15419 15436 15450 15452
= 15416 192
refl 15415
law 15455
subst 15454 25 42 13495 15456
subst 15418 15436 15419 15453 15457
subst 15418 15419 15414 15435 15458
subst 15417 15415 15414 15459 15456
+ 15136 5
= 15461 1
+ 51 134
= 15463 215
refl 15363
law 15465
subst 15464 25 42 13495 15466
= 15137 15112
spec 1169 17 1170
spec 15468 1 15469
subst 15462 15363 15414 15467 15470
= 15410 13
= 410 1
= 1 15148
= 15148 1
= 15153 192
refl 13354
law 15477
subst 15476 13353 17 13894 15478
addS 17 0
law 15480
subst 15475 13354 167 15479 15481
refl 13350
law 15483
subst 15474 13350 167 15482 15484
subst 15473 13350 15354 15427 15485
refl 168
law 15487
subst 15472 167 15354 15486 15488
subst 15413 15362 15414 15471 15489
subst 15413 15414 15415 15460 15490
subst 15411 25 5 15412 15491
mp 169 15409 15492
intro 15493
mp 15408 569 15494
intro 15495
gen 15496
mp 106 569 15497
intro 15498
dne 15499
intro 15500
gen 15501
gen 15502
mp 175 15404 15503
intro 15504
spec 129 1 569
+ 112 5
= 15507 18
= 14216 112
= 13744 111
imp 15509 15510
= 13756 8
= 13755 5
imp 15512 15513
all 15514
spec 40 112 569
spec 15515 17 15516
spec 15511 5 15517
+ 13744 17
= 15519 1
+ 1 370
+ 132 5
= 1 15522
= 15522 1
+ 276 5
= 15525 1
+ 5 13492
spec 15381 1 15382
spec 32 111 15528
+ 17 13744
= 15530 25
refl 15379
law 15532
subst 15531 112 13492 15115 15533
+ 17 127
= 13599 15535
= 158 15378
all 15537
spec 23 5 569
spec 15538 111 15539
spec 15536 1 15540
subst 15526 15379 15527 15534 15541
subst 15526 15527 15521 15529 15542
= 15522 13
spec 14208 5 14209
refl 158
law 15546
subst 15544 134 370 15545 15547
subst 15524 13590 15521 15543 15548
subst 15523 158 15521 15549 15547
+ 13492 5
+ 13426 17
= 15552 1
+ 1 134
+ 5 132
= 15555 8
refl 15554
law 15557
subst 15556 134 370 15545 15558
+ 13426 1
= 15560 14196
spec 22 111 1999
spec 15561 5 15562
subst 15553 15554 15521 15559 15563
= 15519 42
refl 15507
law 15566
subst 15565 112 13492 15115 15567
subst 15520 15551 15521 15564 15568
subst 15520 15521 158 15550 15569
subst 15520 158 18 569 15570
mp 15508 15518 15571
mp 113 15506 15572
intro 15573
mp 131 569 15574
intro 15575
gen 15576
mp 161 569 15577
intro 15578
dne 15579
intro 15580
gen 15581
gen 15582
gen 15583
mp 166 15505 15584
intro 15585
* 277 111
+ 15587 1
= 15588 145
imp 15589 83
all 15590
imp 15591 83
* 13433 126
+ 15593 1
= 15594 15587
imp 15595 83
all 15596
imp 15597 83
* 5 111
+ 15599 306
+ 15587 15600
= 15601 145
spec 15596 15600 569
* 17 126
+ 15604 64
+ 15593 15605
= 15606 14106
= 1 277
= 1 13770
refl 13757
law 15610
subst 15609 13757 126 569 15611
refl 126
law 15613
subst 15608 126 13757 15612 15614
* 13770 5
+ 15604 15616
+ 15593 15617
* 13770 1
= 15618 15619
= 1 13744
refl 112
law 15622
subst 15621 112 17 569 15623
subst 14582 17 112 15624 14584
= 15618 1
* 111 277
+ 15599 15627
+ 14180 15628
+ 64 15629
* 13757 112
* 13770 13744
= 1 15632
= 15632 1
* 13445 13492
+ 17 13433
* 15636 13426
= 15637 1
+ 64 15599
+ 14180 15627
+ 15639 15640
* 5 17
+ 15642 15604
* 126 13433
+ 14186 15644
+ 15643 15645
= 15646 1
+ 15599 15640
+ 64 15648
+ 15604 15645
+ 15642 15650
+ 15642 1
= 15651 15652
+ 15604 14191
+ 15604 1
+ 14186 15655
= 15654 15656
+ 15627 8
+ 15627 1
+ 5 15659
= 15658 15660
all 15661
spec 34 15599 569
spec 15662 14180 15663
spec 15657 15627 15664
refl 15649
law 15666
subst 15653 15648 15629 15665 15667
+ 15643 1
+ 15642 15655
= 15669 15670
* 17 111
+ 15672 5
+ 15673 1
+ 15672 8
= 15674 15675
all 15676
spec 23 64 569
spec 15677 15599 15678
spec 15671 15640 15679
subst 15647 15649 15630 15668 15680
* 5 13492
* 277 13492
+ 15682 15683
* 17 13426
* 13433 13426
+ 15685 15686
= 15687 1
+ 15639 15683
+ 15643 15686
= 15690 15669
= 15686 1
+ 281 15587
+ 13434 15593
= 15694 1
+ 14180 15587
+ 14186 15593
= 15697 14191
spec 14226 111 14227
refl 15696
law 15700
subst 15698 15587 15627 15699 15701
+ 1 15593
= 15694 15703
refl 15693
law 15705
subst 15704 281 14180 14228 15706
subst 15695 15696 15640 15702 15707
* 13433 8
+ 13434 13436
= 15709 15710
spec 14867 1 14868
spec 15711 111 15712
subst 15692 15693 15640 15708 15713
refl 15689
law 15715
subst 15691 15683 15640 15714 15716
+ 1 15686
= 15687 15718
= 15685 1
+ 59 15599
+ 69 15604
+ 1 15604
= 15722 15723
= 70 14099
spec 66 5 569
spec 15725 1 15726
refl 15721
law 15728
subst 15724 59 64 15727 15729
* 111 8
+ 147 241
= 15731 15732
all 15733
spec 74 5 569
spec 15734 1 15735
spec 72 111 15736
subst 15720 15721 15639 15730 15737
refl 15684
law 15739
subst 15719 15682 15639 15738 15740
subst 15688 15689 15641 15717 15741
* 15636 1
+ 70 13436
= 15743 15744
* 134 1
+ 241 59
= 15746 15747
all 15748
spec 80 5 569
spec 15749 277 15750
spec 15745 13492 15751
subst 15638 15684 15641 15742 15752
subst 15638 15641 15630 15681 15753
* 13445 112
* 15636 13744
= 15756 15743
refl 15755
law 15758
subst 15757 112 13492 15115 15759
* 1 13744
= 15632 15761
+ 1 13433
= 13765 15763
spec 15 277 569
spec 15764 5 15765
refl 15631
law 15767
subst 15762 13757 13445 15766 15768
subst 15634 15755 15635 15760 15769
subst 15634 15635 15630 15754 15770
subst 15633 15631 15630 15771 15768
+ 14180 15599
+ 64 15773
+ 15627 15774
+ 14186 15604
+ 15642 15776
+ 15644 15777
= 15778 1
+ 15627 15773
+ 64 15780
+ 15644 15776
+ 15642 15782
= 15783 15652
= 15782 1
+ 15627 15599
+ 14180 15786
+ 15644 15604
+ 14186 15788
= 15789 14191
+ 15644 1
+ 1 15644
= 15791 15792
spec 15 15627 569
spec 15793 15599 15794
refl 15787
law 15796
subst 15790 15786 15628 15795 15797
+ 15644 14191
+ 14186 15791
= 15799 15800
* 277 13824
+ 15802 8
+ 15802 1
+ 5 15804
= 15803 15805
all 15806
spec 34 15627 569
spec 15807 14180 15808
spec 15801 15599 15809
subst 15785 15787 15629 15798 15810
refl 15781
law 15812
subst 15784 15780 15629 15811 15813
+ 15644 15652
+ 15642 15791
= 15815 15816
spec 15807 64 15808
spec 15817 15773 15818
subst 15779 15781 15630 15814 15819
* 13757 1
+ 15599 15821
+ 15627 15822
+ 15644 15617
= 15824 15791
= 15617 1
+ 64 14180
+ 15599 15827
+ 15642 14186
+ 15604 15829
= 15830 1
+ 15599 14180
+ 64 15832
+ 15604 14186
+ 15642 15834
= 15835 15652
= 15655 15723
spec 15 15599 569
spec 15837 14180 15838
refl 15833
law 15840
subst 15836 15832 15773 15839 15841
+ 15604 15652
= 15843 15670
spec 15662 64 15663
spec 15844 14180 15845
subst 15831 15833 15774 15842 15846
= 15617 15655
= 15616 1
* 13445 1
* 15636 5
= 15851 1
+ 59 281
+ 69 13434
= 15854 1
+ 64 281
+ 15642 13434
= 15857 15652
refl 15856
law 15859
subst 15858 281 14180 14228 15860
= 15854 14836
refl 15853
law 15863
subst 15862 59 64 15727 15864
subst 15855 15856 15827 15861 15865
spec 15745 1 15751
subst 15852 15853 15827 15866 15867
= 15616 64
refl 15821
law 15870
subst 15869 13757 13445 15766 15871
subst 15849 15850 15827 15868 15872
refl 15822
law 15874
subst 15848 15821 15827 15873 15875
subst 15826 15828 15774 15847 15876
refl 15823
law 15878
subst 15825 15822 15774 15877 15879
+ 1 15617
= 15618 15881
+ 15587 15822
refl 15883
law 15884
subst 15882 15587 15627 15699 15885
subst 15626 15823 15775 15880 15886
subst 15626 15775 15630 15820 15887
subst 15626 15630 15631 15772 15888
subst 15620 112 17 15625 15889
subst 15607 13757 126 15615 15890
mp 15602 15603 15891
intro 15892
mp 15598 569 15893
intro 15894
gen 15895
mp 115 569 15896
intro 15897
dne 15898
mp 15592 569 15899
intro 15900
gen 15901
mp 130 569 15902
intro 15903
dne 15904
intro 15905
intro 15906
gen 15907
gen 15908
gen 15909
gen 15910
mp 157 15586 15911
intro 15912
+ 277 111
+ 15914 1
= 15915 132
imp 15916 83
all 15917
imp 15918 83
+ 13433 126
+ 15920 1
= 15921 15914
imp 15922 83
all 15923
imp 15924 83
+ 15914 8
= 15926 132
spec 15923 8 569
+ 15920 18
= 15929 13492
= 15929 13771
= 15929 1
+ 5 14144
+ 1 15933
+ 13757 112
+ 13770 13744
= 1 15936
= 15936 1
+ 13445 13492
+ 15636 13426
= 15940 1
+ 1 14144
+ 5 15942
spec 32 14144 15528
+ 277 13492
+ 5 15945
+ 13433 13426
+ 17 15947
= 15948 25
= 15947 1
+ 1 15914
+ 5 15920
= 15952 8
spec 15764 111 15765
refl 15951
law 15955
subst 15953 15914 14144 15954 15956
+ 13433 8
+ 5 13765
= 15958 15959
+ 13824 8
+ 5 14781
= 15961 15962
all 15963
spec 34 277 569
spec 15964 1 15965
spec 15960 111 15966
subst 15950 15951 15942 15957 15967
refl 15946
law 15969
subst 15949 15945 15942 15968 15970
+ 15636 1
+ 17 13765
= 15972 15973
spec 15538 277 15539
spec 15974 13492 15975
subst 15941 15946 15943 15971 15976
subst 15941 15943 15934 15944 15977
+ 13445 112
+ 15636 13744
= 15980 15972
refl 15979
law 15982
subst 15981 112 13492 15115 15983
+ 1 13744
= 15936 15985
refl 15935
law 15987
subst 15986 13757 13445 15766 15988
subst 15938 15979 15939 15984 15989
subst 15938 15939 15934 15978 15990
subst 15937 15935 15934 15991 15988
+ 14144 13
+ 14154 13557
= 15994 1
+ 1 13445
+ 111 15996
+ 5 15636
+ 126 15998
= 15999 1
+ 111 13445
+ 1 16001
+ 126 15636
+ 5 16003
= 16004 8
+ 126 25
= 16006 15535
spec 15125 5 15126
spec 16007 277 16008
refl 16002
law 16010
subst 16005 16001 15933 16009 16011
spec 15125 1 15126
spec 14197 13445 16013
subst 16000 16002 15934 16012 16014
+ 277 13
+ 111 16016
+ 13433 13557
+ 126 16018
= 16019 127
= 16018 1
+ 1 13757
+ 5 13770
= 16023 8
refl 16022
law 16025
subst 16024 13757 13445 15766 16026
spec 15960 5 15966
subst 16021 16022 15996 16027 16028
refl 16017
law 16030
subst 16020 16016 15996 16029 16031
+ 14154 1
+ 126 13765
= 16033 16034
= 14609 15122
all 16036
spec 23 111 569
spec 16037 277 16038
spec 16035 13 16039
subst 15995 16017 15997 16032 16040
subst 15995 15997 15934 16015 16041
+ 14144 8
+ 14154 18
= 16044 16033
refl 16043
law 16046
subst 16045 8 13 14559 16047
+ 1 18
= 15929 16049
refl 15926
law 16051
subst 16050 15914 14144 15954 16052
subst 15932 16043 15993 16048 16053
subst 15932 15993 15934 16042 16054
subst 15932 15934 15935 15992 16055
subst 15931 112 17 15625 16056
subst 15930 13757 126 15615 16057
mp 15927 15928 16058
intro 16059
mp 15925 569 16060
intro 16061
gen 16062
mp 115 569 16063
intro 16064
dne 16065
mp 15919 569 16066
intro 16067
gen 16068
mp 130 569 16069
intro 16070
dne 16071
intro 16072
intro 16073
gen 16074
gen 16075
gen 16076
gen 16077
mp 144 15913 16078
intro 16079
= 14195 17
spec 15046 8 569
+ 277 18
= 16083 1
= 16083 13
= 1 126
= 1 13755
refl 13744
law 16088
subst 16087 13744 111 569 16089
refl 111
law 16091
subst 16086 111 13744 16090 16092
+ 1 13426
+ 13755 5
= 1 16095
= 16095 1
+ 13611 5
= 16098 1
+ 5 14207
spec 32 126 15528
+ 17 13757
= 16102 25
spec 14266 1 14267
refl 14196
law 16105
subst 16103 127 14207 16104 16106
+ 17 13739
= 13612 16108
spec 15538 126 15539
spec 16109 1 16110
subst 16099 14196 16100 16107 16111
subst 16099 16100 16094 16101 16112
= 16095 13
spec 14266 5 14267
refl 14216
law 16116
subst 16114 13744 13426 16115 16117
subst 16097 15560 16094 16113 16118
subst 16096 14216 16094 16119 16117
+ 126 13
+ 277 13557
= 16122 1
+ 5 13755
= 16124 8
refl 15985
law 16126
subst 16125 13744 13426 16115 16127
all 15960
spec 34 126 569
spec 16129 1 16130
spec 15124 5 16131
subst 16123 15985 16094 16128 16132
= 16083 13739
refl 14195
law 16135
subst 16134 8 13 14559 16136
subst 16084 16121 16094 16133 16137
subst 16084 16094 14216 16120 16138
subst 16085 13744 111 16093 16139
subst 16084 112 17 15625 16140
mp 16081 16082 16141
intro 16142
mp 15048 569 16143
intro 16144
gen 16145
mp 115 569 16146
intro 16147
dne 16148
mp 13675 569 16149
intro 16150
gen 16151
mp 115 569 16152
intro 16153
dne 16154
intro 16155
intro 16156
gen 16157
gen 16158
gen 16159
mp 125 16080 16160
intro 16161
= 1683 1
spec 105 0 569
= 13353 1
subst 16165 5 1 569 13357
mp 16163 16164 16166
intro 16167
intro 16168
gen 16169
gen 16170
mp 110 16162 16171
intro 16172
= 1675 192
spec 99 51 569
= 1 6
subst 16176 192 215 1697 15309
subst 1680 215 192 16177 1677
mp 16174 16175 16178
intro 16179
gen 16180
mp 102 16173 16181
intro 16182
spec 94 1 569
spec 3 1 569
mp 3 16184 16185
intro 16186
gen 16187
mp 97 16183 16188
intro 16189
= 1681 1
spec 89 0 569
mp 16191 16192 1687
intro 16193
gen 16194
mp 92 16190 16195
intro 16196
= 8140 0
spec 84 0 569
mul0 1
law 16200
mp 16198 16199 16201
intro 16202
gen 16203
mp 87 16197 16204
intro 16205
* 336 5
= 16207 1
* 1 18
* 5 336
= 16210 1
+ 14099 64
+ 15599 15642
= 16213 1
+ 70 64
+ 147 15642
= 16216 14924
spec 66 1 569
spec 65 5 16218
refl 16215
law 16220
subst 16217 64 59 16219 16221
+ 1 15642
= 16213 16223
spec 65 17 16218
refl 16212
law 16226
subst 16224 14099 70 16225 16227
subst 16214 16215 77 16222 16228
* 5 112
+ 15599 59
= 16230 16231
spec 73 17 7708
spec 16232 5 16233
subst 16211 16212 77 16229 16234
* 336 1
* 1 336
= 16236 16237
spec 66 18 569
spec 16238 1 16239
subst 16208 16209 77 16235 16240
gen 16241
gen 16242
gen 16243
mp 81 16206 16244
intro 16245
* 17 15333
* 17 192
+ 69 16248
= 16247 16249
imp 72 16250
all 16251
* 5 1681
* 5 0
+ 59 16254
= 16253 16255
ind 72
* 17 1683
= 16258 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 16262 16263
= 1 14092
mul0 5
law 16266
refl 16254
law 16268
subst 16265 16254 0 16267 16269
refl 16261
law 16271
subst 16264 0 16254 16270 16272
= 1 16262
add0 59
law 16275
subst 16274 16261 59 16276 16272
subst 16260 16261 16255 16273 16277
= 16258 70
refl 16253
law 16280
subst 16279 1681 1 1687 16281
subst 16259 59 16255 16278 16282
mp 16256 16257 16283
* 111 15347
= 16285 1
* 17 9
s 18
* 111 16288
= 16289 1
+ 68 17
* 111 18
+ 16292 111
= 16293 1
+ 71 17
* 111 17
+ 16296 147
+ 16297 111
= 16298 1
+ 70 17
+ 69 16300
+ 147 111
+ 16296 16302
+ 16296 1
= 16303 16304
* 111 6
= 1 16306
mulS 17 1
law 16308
refl 16248
law 16310
subst 16307 16248 16300 16309 16311
refl 16301
law 16313
subst 16305 16300 16248 16312 16314
+ 16297 1
+ 16296 14924
= 16316 16317
* 126 111
+ 16319 5
+ 16320 1
+ 16319 8
= 16321 16322
all 16323
spec 23 69 569
spec 16324 70 16325
spec 16318 17 16326
subst 16299 16301 16249 16315 16327
= 16293 13492
refl 16291
law 16330
subst 16329 68 71 569 16331
subst 16294 16295 16249 16328 16332
mulS 17 8
law 16334
subst 16290 16291 16249 16333 16335
= 16285 241
addS 5 1
law 16338
refl 16247
law 16340
subst 16337 15333 9 16339 16341
subst 16286 16287 16249 16336 16342
intro 16343
gen 16344
mp 16252 16284 16345
gen 16346
gen 16347
mp 75 16246 16348
intro 16349
* 5 192
= 16351 13194
imp 65 16352
all 16353
= 8140 48
ind 65
= 16254 1
* 0 5
= 1 16358
spec 49 1 569
refl 48
law 16361
subst 16359 48 0 16360 16362
subst 16357 0 48 16363 16201
mp 16355 16356 16364
* 17 6
= 16366 1
+ 59 5
+ 69 17
= 16369 1
+ 64 5
* 6 17
= 1 16372
spec 62 1 569
spec 61 5 16374
refl 13194
law 16376
subst 16373 13194 16371 16375 16377
= 16369 42
refl 16368
law 16380
subst 16379 59 64 569 16381
subst 16370 16371 13194 16378 16382
mulS 5 1
law 16384
subst 16367 16368 13194 16383 16385
intro 16386
gen 16387
mp 16354 16365 16388
gen 16389
mp 67 16350 16390
intro 16391
* 6 192
+ 16351 192
= 16393 16394
imp 61 16395
all 16396
* 192 0
+ 8140 0
= 16398 16399
ind 61
= 13178 1
+ 16254 0
= 1 16403
add0 8140
law 16405
refl 16399
law 16407
subst 16404 16399 8140 16406 16408
= 1 16254
refl 8140
law 16411
subst 16410 8140 0 16201 16412
subst 13392 8140 16399 16409 16413
mul0 192
law 16415
subst 16402 0 16399 16414 16416
mp 16400 16401 16417
* 167 6
= 16419 1
+ 58 6
+ 397 167
= 16422 1
+ 60 6
+ 69 5
+ 16425 167
= 16426 1
+ 60 5
s 16428
+ 16425 17
s 16430
= 16431 1
+ 16368 1
s 16433
+ 16369 5
s 16435
= 16436 1
+ 16368 192
+ 16369 6
= 16439 15335
= 1 16366
refl 16351
law 16442
subst 16441 16351 16368 16385 16443
refl 16438
law 16445
subst 16440 16368 16351 16444 16446
= 1 16439
addS 16368 1
law 16449
subst 16448 16438 16434 16450 16446
subst 16437 16438 16394 16447 16451
= 16431 192
+ 16425 1
+ 16263 5
= 16454 16455
+ 16296 5
+ 16457 1
+ 16304 5
= 16458 16459
all 16460
spec 29 59 569
spec 16461 1 16462
spec 16456 5 16463
refl 16429
law 16465
subst 16453 16428 16433 16464 16466
subst 16432 16434 16394 16452 16467
addS 60 5
law 16469
subst 16427 16429 16394 16468 16470
= 16422 15339
refl 16421
law 16473
subst 16472 58 60 569 16474
subst 16423 16424 16394 16471 16475
mulS 6 1
law 16477
subst 16420 16421 16394 16476 16478
intro 16479
gen 16480
mp 16397 16418 16481
gen 16482
mp 63 16392 16483
intro 16484
* 51 192
= 16486 192
imp 56 16487
all 16488
* 51 0
= 16490 0
ind 56
mul0 51
law 16493
mp 16491 16492 16494
* 51 6
= 16496 1
+ 55 51
+ 1528 51
= 16499 1
+ 55 0
s 16501
+ 1528 0
s 16503
= 16504 1
s 55
s 1528
= 16507 192
refl 16506
law 16509
subst 16508 55 1 569 16510
= 16504 192
add0 55
law 16513
refl 16502
law 16515
subst 16512 16501 55 16514 16516
subst 16505 16506 192 16511 16517
addS 55 0
law 16519
subst 16500 16502 192 16518 16520
mulS 51 1
law 16522
subst 16497 16498 192 16521 16523
intro 16524
gen 16525
mp 16489 16495 16526
mp 57 16485 16527
intro 16528
= 7680 1
+ 8140 1
+ 16254 5
= 16532 1
= 16532 13
refl 16531
law 16535
subst 16534 8140 0 16201 16536
subst 16533 2 1 16185 16537
mulS 1 0
law 16539
subst 16530 16531 1 16538 16540
gen 16541
mp 54 16529 16542
intro 16543
* 0 192
= 16545 0
imp 49 16546
all 16547
* 0 0
= 16549 0
ind 49
mul0 0
law 16552
mp 16550 16551 16553
* 0 6
= 16555 1
+ 48 0
+ 16358 0
= 16558 1
add0 48
law 16560
subst 16559 48 0 569 16561
mulS 0 1
law 16563
subst 16556 16557 0 16562 16564
intro 16565
gen 16566
mp 16548 16554 16567
mp 50 16544 16568
intro 16569
= 112 25
= 111 17
imp 16571 16572
= 127 8
= 126 5
imp 16574 16575
all 16576
spec 40 17 569
spec 16577 5 16578
spec 16573 1 16579
= 370 1
spec 14 5 1676
subst 16581 13 8 16582 569
subst 13872 42 8 16583 13495
mp 36 16580 16584
intro 16585
gen 16586
gen 16587
gen 16588
mp 47 16570 16589
intro 16590
+ 17 192
= 16592 15333
imp 16593 37
imp 38 16594
all 16595
= 1683 1681
imp 16597 103
ind 38
subst 16165 1681 1 1687 569
subst 13413 1683 1 16600 14014
intro 16601
mp 16598 16599 16602
= 15415 9
inj 25 8
law 16605
+ 111 6
= 16607 1
subst 16608 15333 9 16339 569
= 1 16607
addS 17 1
law 16611
refl 16592
law 16613
subst 16610 16592 15415 16612 16614
subst 15418 16592 9 16609 16615
mp 16604 16606 16616
mp 36 569 16617
intro 16618
intro 16619
gen 16620
mp 16596 16603 16621
gen 16622
gen 16623
mp 41 16591 16624
intro 16625
+ 111 18
= 16627 1
+ 336 5
= 16629 1
+ 13557 1
+ 17 112
= 353 16632
spec 15538 17 15539
spec 16633 1 16634
= 16629 13
refl 19
law 16637
subst 16636 18 13557 13571 16638
subst 16630 16631 31 16635 16639
= 1 16629
+ 336 1
+ 111 25
= 16642 16643
spec 14218 5 14219
spec 16644 1 16645
subst 16641 19 20 16646 16638
subst 16628 19 31 16640 16647
gen 16648
gen 16649
gen 16650
mp 35 16626 16651
intro 16652
+ 17 13
+ 134 17
= 1 16655
spec 14218 1 14219
spec 15537 5 16657
refl 26
law 16659
subst 16656 26 16654 16658 16660
= 16627 112
refl 20
law 16663
subst 16662 8 13 14559 16664
subst 16628 16654 26 16661 16665
subst 16630 20 26 16666 16646
gen 16667
gen 16668
gen 16669
mp 30 16653 16670
intro 16671
+ 18 192
+ 17 15333
= 16673 16674
imp 21 16675
all 16676
+ 8 0
+ 5 1681
= 16678 16679
ind 21
+ 18 0
= 16682 1
= 18 25
= 1 1683
refl 1681
law 16686
subst 16685 1681 1 1687 16687
subst 16684 1 1681 16688 14016
add0 8
law 16690
subst 16683 8 16679 16689 16691
mp 16680 16681 16692
+ 336 6
= 16694 1
s 19
s 16629
= 16697 1
s 20
s 16627
= 16700 1
+ 17 9
+ 111 16288
= 16703 112
= 1 15347
subst 16705 15333 9 16339 15388
refl 16702
law 16707
subst 16704 9 15333 16706 16708
= 1 16703
addS 17 8
law 16711
subst 16710 16702 16699 16712 16708
subst 16701 16702 16674 16709 16713
= 16697 192
refl 16696
law 16716
subst 16715 19 20 569 16717
subst 16698 16699 16674 16714 16718
addS 18 1
law 16720
subst 16695 16696 16674 16719 16721
intro 16722
gen 16723
mp 16677 16693 16724
gen 16725
gen 16726
mp 24 16672 16727
intro 16728
+ 192 5
= 15333 16730
imp 14 16731
all 16732
= 1681 2
ind 14
= 1 14599
refl 2
law 16737
subst 16736 2 1 16185 16738
subst 16163 1 2 16739 1687
mp 16734 16735 16740
= 16288 1
s 13
+ 6 17
= 1 16744
spec 11 1 569
spec 10 5 16746
refl 16730
law 16748
subst 16745 16730 16743 16747 16749
= 16288 192
refl 9
law 16752
subst 16751 8 13 569 16753
subst 16742 16743 16730 16750 16754
subst 15348 9 16730 16755 16339
intro 16756
gen 16757
mp 16733 16741 16758
gen 16759
mp 16 16729 16760
intro 16761
+ 6 192
s 15333
= 16763 16764
imp 10 16765
all 16766
+ 192 0
= 16768 1682
ind 10
+ 6 0
= 16771 1
subst 15286 1 1681 16688 15309
add0 192
law 16774
subst 16772 192 1682 16773 16775
mp 16769 16770 16776
+ 167 6
= 16778 1
s 7
s 15349
= 16781 1
s 9
s 16288
= 16784 192
refl 16783
law 16786
subst 16785 9 15333 16706 16787
= 16781 192
refl 16780
law 16790
subst 16789 7 9 569 16791
subst 16782 16783 16764 16788 16792
addS 6 1
law 16794
subst 16779 16780 16764 16793 16795
intro 16796
gen 16797
mp 16767 16777 16798
gen 16799
mp 12 16762 16800
intro 16801
+ 0 192
= 16803 192
imp 3 16804
all 16805
+ 0 0
= 16807 0
ind 3
add0 0
law 16810
mp 16808 16809 16811
+ 0 6
= 16813 1
s 2
s 14599
= 16816 192
refl 16815
law 16818
subst 16817 2 1 569 16819
addS 0 1
law 16821
subst 16814 16815 192 16820 16822
intro 16823
gen 16824
mp 16806 16812 16825
mp 4 16802 16826"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → ((((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → ((((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)) ∧ ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)) ∧ ((((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)))))))))) :=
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
