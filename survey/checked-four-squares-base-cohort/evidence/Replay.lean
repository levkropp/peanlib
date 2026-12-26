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
  peanis_table% "v n11
v n7
* 0 1
v n3
+ 2 3
v n10
v n6
* 5 6
v n9
v n5
* 8 9
+ 7 10
v n8
v n4
* 12 13
+ 11 14
= 4 15
bot
imp 16 17
+ 15 3
= 19 2
imp 18 20
* 0 6
* 5 1
+ 22 23
* 8 13
+ 24 25
v n2
+ 26 27
* 12 9
= 28 29
imp 30 17
+ 29 27
= 32 26
imp 31 33
* 0 9
* 8 1
+ 35 36
* 12 6
+ 37 38
v n1
+ 39 40
* 5 13
= 41 42
imp 43 17
+ 42 40
= 45 39
imp 44 46
* 0 13
* 5 9
+ 48 49
* 12 1
+ 50 51
v n0
+ 52 53
* 8 6
= 54 55
imp 56 17
+ 55 53
= 58 52
imp 57 59
* 3 3
* 27 27
+ 61 62
* 40 40
+ 63 64
* 53 53
+ 65 66
* 0 0
* 5 5
+ 68 69
* 8 8
+ 70 71
* 12 12
+ 72 73
* 1 1
* 6 6
+ 75 76
* 9 9
+ 77 78
* 13 13
+ 79 80
* 74 81
= 67 82
imp 60 83
imp 47 84
imp 34 85
imp 21 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
all 98
imp 83 17
all 100
imp 101 17
imp 102 17
all 103
imp 104 17
imp 105 17
all 106
imp 107 17
imp 108 17
all 109
imp 110 17
all 111
all 112
all 113
all 114
all 115
all 116
all 117
all 118
+ 78 80
+ 120 61
+ 121 62
* 40 53
= 122 123
z
s 125
s 126
* 127 6
s 128
+ 129 53
= 130 40
imp 131 17
all 132
imp 133 17
* 127 9
s 135
+ 136 53
= 137 40
imp 138 17
all 139
imp 140 17
* 127 13
s 142
+ 143 53
= 144 40
imp 145 17
all 146
imp 147 17
* 127 3
s 149
+ 150 53
= 151 40
imp 152 17
all 153
imp 154 17
s 27
+ 156 53
= 157 40
imp 158 17
all 159
imp 160 17
imp 155 161
imp 148 162
imp 141 163
imp 134 164
imp 124 165
all 166
all 167
all 168
all 169
all 170
all 171
imp 172 17
imp 119 173
imp 174 17
imp 175 17
imp 99 176
imp 177 17"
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
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 86
all 159
imp 160 86
imp 105 161
all 162
all 163
= 7 5
imp 165 86
all 166
imp 167 86
imp 168 86
all 169
= 1 0
imp 171 86
s 1
= 5 173
imp 174 86
all 175
imp 176 86
imp 172 177
all 178
imp 105 86
= 8 17
imp 181 86
all 182
imp 183 86
imp 180 184
all 185
all 186
imp 101 86
= 157 5
imp 189 86
all 190
imp 191 86
imp 188 192
imp 105 193
all 194
all 195
* 17 17
* 5 5
+ 197 198
* 1 1
s 51
* 201 66
+ 200 202
= 199 203
imp 102 204
all 205
all 206
all 207
imp 103 181
imp 209 204
all 210
all 211
all 212
v n11
v n7
* 214 215
+ 216 109
v n10
v n6
* 218 219
v n9
v n5
* 221 222
+ 220 223
v n8
* 225 124
+ 224 226
= 217 227
imp 228 86
+ 227 109
= 230 216
imp 229 231
* 214 219
* 218 215
+ 233 234
* 221 124
+ 235 236
+ 237 17
* 225 222
= 238 239
imp 240 86
+ 239 17
= 242 237
imp 241 243
* 214 222
* 221 215
+ 245 246
* 225 219
+ 247 248
+ 249 5
* 218 124
= 250 251
imp 252 86
+ 251 5
= 254 249
imp 253 255
* 214 124
* 218 222
+ 257 258
* 225 215
+ 259 260
+ 261 1
* 221 219
= 262 263
imp 264 86
+ 263 1
= 266 261
imp 265 267
* 109 109
+ 269 197
+ 270 198
+ 271 200
* 214 214
* 218 218
+ 273 274
* 221 221
+ 275 276
* 225 225
+ 277 278
* 215 215
* 219 219
+ 280 281
* 222 222
+ 282 283
* 124 124
+ 284 285
* 279 286
= 272 287
imp 268 288
imp 256 289
imp 244 290
imp 232 291
all 292
all 293
all 294
all 295
all 296
all 297
all 298
all 299
all 300
all 301
all 302
all 303
imp 209 86
all 305
imp 306 86
all 307
all 308
imp 288 86
all 310
imp 311 86
imp 312 86
all 313
imp 314 86
imp 315 86
all 316
imp 317 86
imp 318 86
all 319
imp 320 86
all 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
= 7 17
imp 330 86
all 331
imp 332 86
imp 180 333
all 334
all 335
s 145
+ 337 1
= 338 66
imp 339 86
all 340
imp 341 86
s 109
+ 343 1
= 344 17
imp 345 86
all 346
imp 347 86
imp 342 348
all 349
all 350
all 351
s 124
+ 353 1
= 354 109
imp 355 86
all 356
imp 357 86
s 130
+ 359 1
= 360 132
imp 361 86
all 362
imp 363 86
imp 105 364
imp 358 365
all 366
all 367
all 368
all 369
+ 51 1
= 371 17
imp 372 86
all 373
imp 374 86
s 143
+ 376 1
= 377 145
imp 378 86
all 379
imp 380 86
imp 105 381
imp 375 382
imp 358 383
all 384
all 385
all 386
all 387
* 201 5
s 389
+ 390 1
= 391 17
imp 392 86
all 393
imp 394 86
* 389 389
s 396
+ 397 1
= 398 197
imp 399 86
all 400
imp 401 86
imp 395 402
all 403
all 404
+ 283 285
+ 406 269
+ 407 197
= 408 56
* 201 219
s 410
+ 411 1
= 412 5
imp 413 86
all 414
imp 415 86
* 201 222
s 417
+ 418 1
= 419 5
imp 420 86
all 421
imp 422 86
* 201 124
s 424
+ 425 1
= 426 5
imp 427 86
all 428
imp 429 86
* 201 109
s 431
+ 432 1
= 433 5
imp 434 86
all 435
imp 436 86
imp 437 192
imp 430 438
imp 423 439
imp 416 440
imp 409 441
all 442
all 443
all 444
all 445
all 446
all 447
imp 448 86
imp 329 449
imp 450 86
hyp
mp 304 452 452
mp 329 452 452
mp 448 454 452
intro 455
mp 451 453 456
intro 457
intro 458
s 201
s 460
* 461 5
* 17 462
s 463
+ 464 1
* 5 462
= 465 466
imp 467 86
all 468
imp 469 86
* 461 1
* 124 5
s 472
+ 473 1
= 474 66
imp 475 86
all 476
imp 477 86
= 354 17
imp 479 86
all 480
imp 481 86
imp 478 482
all 483
spec 351 5 452
spec 484 1 485
spec 349 471 486
* 461 17
* 109 488
s 489
+ 490 1
= 491 5
imp 492 86
all 493
imp 494 86
+ 200 200
+ 496 200
+ 497 200
* 1 471
+ 198 198
+ 500 198
+ 501 198
= 502 1
+ 200 496
+ 200 504
= 1 466
= 466 1
+ 1 1
+ 1 508
+ 1 509
* 1 510
+ 5 5
+ 5 512
+ 5 513
* 5 514
= 515 1
* 1 509
+ 200 517
* 5 513
+ 198 519
+ 198 1
= 520 521
= 519 1
* 1 508
+ 200 524
* 5 512
+ 198 526
= 527 521
* 5 8
+ 198 56
= 529 530
spec 71 1 452
spec 70 1 532
spec 531 1 533
refl 525
law 535
subst 528 524 496 534 536
spec 531 508 533
subst 523 525 504 537 538
refl 518
law 540
subst 522 517 504 539 541
spec 531 509 533
subst 516 518 505 542 543
= 466 56
= 462 1
+ 51 51
+ 51 547
+ 51 548
* 549 1
* 549 5
= 551 1
* 548 1
+ 52 553
* 51 5
* 548 5
+ 555 556
= 557 1
+ 1 553
+ 5 556
= 560 8
= 556 1
* 547 1
+ 52 563
* 547 5
+ 555 565
= 566 1
+ 1 563
+ 5 565
= 569 8
= 565 1
+ 52 52
+ 555 555
= 573 1
+ 1 52
+ 5 555
= 576 8
spec 53 1 452
refl 575
law 579
subst 577 52 1 578 580
+ 1 555
= 573 582
refl 572
law 584
subst 583 52 1 578 585
subst 574 575 508 581 586
= 563 572
+ 51 5
* 589 1
+ 52 56
= 590 591
all 592
spec 77 51 452
spec 593 51 594
spec 588 1 595
subst 571 572 508 587 596
refl 568
law 598
subst 570 563 508 597 599
+ 1 565
= 566 601
refl 564
law 603
subst 602 52 1 578 604
subst 567 568 509 600 605
= 553 564
spec 593 547 594
spec 607 1 608
subst 562 564 509 606 609
refl 559
law 611
subst 561 553 509 610 612
+ 1 556
= 557 614
refl 554
law 616
subst 615 52 1 578 617
subst 558 559 510 613 618
= 550 554
spec 593 548 594
spec 620 1 621
subst 552 554 510 619 622
= 462 61
= 461 1
+ 548 51
= 626 1
+ 547 51
+ 51 628
= 629 371
+ 547 1
+ 51 371
= 631 632
+ 589 1
+ 51 8
= 634 635
all 636
spec 23 51 452
spec 637 51 638
spec 633 51 639
refl 629
law 641
subst 630 628 548 640 642
+ 548 1
+ 51 631
= 644 645
spec 637 547 638
spec 646 51 647
subst 627 629 549 643 648
s 548
= 1 626
+ 548 0
s 652
= 653 173
add0 548
law 655
refl 653
law 657
subst 654 652 548 656 658
addS 548 0
law 660
subst 627 653 650 659 661
refl 626
law 663
subst 651 626 650 662 664
= 461 173
= 460 1
s 547
= 1 628
= 628 1
+ 547 0
s 671
= 672 173
add0 547
law 674
refl 672
law 676
subst 673 671 547 675 677
addS 547 0
law 679
subst 670 672 668 678 680
refl 628
law 682
subst 669 628 668 681 683
= 460 173
= 1 547
= 547 1
+ 51 0
s 688
= 689 173
add0 51
law 691
refl 689
law 693
subst 690 688 51 692 694
addS 51 0
law 696
subst 687 689 201 695 697
refl 547
law 699
subst 686 547 201 698 700
refl 460
law 702
subst 685 201 547 701 703
subst 667 668 628 684 704
subst 667 628 548 640 705
refl 461
law 707
subst 666 460 548 706 708
subst 625 650 626 665 709
subst 625 626 549 649 710
refl 471
law 712
subst 624 461 549 711 713
subst 546 550 510 623 714
refl 499
law 716
subst 545 471 510 715 717
subst 507 511 505 544 718
subst 506 499 505 719 717
+ 504 200
+ 198 500
+ 722 198
= 723 1
+ 200 497
+ 198 501
= 726 521
+ 500 1
+ 198 521
= 728 729
+ 197 5
+ 731 1
+ 197 8
= 732 733
all 734
spec 23 200 452
spec 735 200 736
spec 730 200 737
refl 725
law 739
subst 727 497 504 738 740
+ 722 1
+ 198 728
= 742 743
spec 735 496 736
spec 744 200 745
subst 724 725 505 741 746
+ 1 198
= 502 748
refl 498
law 750
subst 749 497 504 738 751
subst 503 721 505 747 752
subst 503 505 499 720 753
+ 197 197
+ 755 197
+ 756 197
= 7 757
imp 758 86
all 759
imp 760 86
* 417 417
* 424 424
+ 762 763
* 431 431
+ 764 765
* 201 17
* 767 767
+ 766 768
* 5 471
* 410 410
+ 771 762
+ 772 763
+ 773 765
= 774 1
* 461 408
+ 281 283
+ 777 285
+ 778 269
* 461 779
= 780 1
* 461 56
* 461 66
= 783 1
+ 61 61
+ 61 785
+ 61 786
= 1 463
= 463 1
* 5 510
* 17 514
= 791 1
* 5 509
+ 56 793
* 17 513
+ 66 795
= 796 1
+ 61 793
* 5 17
+ 799 795
+ 799 1
= 800 801
= 795 1
* 5 508
+ 56 804
* 17 512
+ 66 806
= 807 1
+ 61 804
+ 799 806
= 810 801
= 806 1
+ 56 56
+ 66 66
= 814 1
+ 61 56
+ 799 66
= 817 801
* 1 17
= 67 819
spec 63 5 452
spec 820 1 821
refl 816
law 823
subst 818 56 61 822 824
+ 1 66
= 814 826
refl 813
law 828
subst 827 56 61 822 829
subst 815 816 785 825 830
* 109 8
* 109 1
+ 145 833
= 832 834
all 835
spec 71 5 452
spec 836 1 837
spec 69 1 838
subst 812 813 785 831 839
refl 809
law 841
subst 811 804 785 840 842
+ 1 806
= 807 844
refl 805
law 846
subst 845 56 61 822 847
subst 808 809 786 843 848
spec 69 508 838
subst 803 805 786 849 850
refl 798
law 852
subst 802 793 786 851 853
+ 1 795
= 796 855
refl 794
law 857
subst 856 56 61 822 858
subst 797 798 787 854 859
spec 69 509 838
subst 792 794 787 860 861
= 463 67
refl 770
law 864
subst 863 471 510 715 865
subst 789 790 787 862 866
subst 788 770 787 867 865
* 549 61
* 549 799
= 870 1
* 51 61
* 548 61
+ 872 873
* 51 799
* 548 799
+ 875 876
= 877 1
+ 61 873
+ 799 876
= 880 801
= 876 1
* 547 61
+ 872 883
* 547 799
+ 875 885
= 886 1
+ 61 883
+ 799 885
= 889 801
= 885 1
+ 872 872
+ 875 875
= 893 1
+ 61 872
+ 799 875
= 896 801
spec 53 61 452
refl 895
law 899
subst 897 872 61 898 900
+ 1 875
= 893 902
refl 892
law 904
subst 903 872 61 898 905
subst 894 895 785 901 906
spec 588 61 595
subst 891 892 785 907 908
refl 888
law 910
subst 890 883 785 909 911
+ 1 885
= 886 913
refl 884
law 915
subst 914 872 61 898 916
subst 887 888 786 912 917
spec 607 61 608
subst 882 884 786 918 919
refl 879
law 921
subst 881 873 786 920 922
+ 1 876
= 877 924
refl 874
law 926
subst 925 872 61 898 927
subst 878 879 787 923 928
spec 620 61 621
subst 871 874 787 929 930
* 549 56
* 549 66
= 933 550
refl 932
law 935
subst 934 56 61 822 936
* 1 66
= 783 938
refl 782
law 940
subst 939 461 549 711 941
subst 784 932 869 937 942
subst 784 869 787 931 943
subst 784 787 770 868 944
= 780 471
refl 776
law 947
subst 946 408 56 452 948
subst 781 782 770 945 949
+ 283 283
+ 283 951
+ 283 952
+ 285 953
+ 285 954
+ 285 955
+ 285 956
+ 269 957
+ 269 958
+ 269 959
+ 269 960
+ 197 961
+ 197 962
+ 197 963
+ 197 964
= 1 780
+ 285 283
+ 269 967
+ 197 968
* 549 969
+ 283 281
+ 285 971
+ 269 972
* 549 973
= 974 1
+ 285 952
+ 285 976
+ 285 977
+ 269 978
+ 269 979
+ 269 980
+ 197 981
+ 197 982
+ 197 983
+ 969 984
+ 281 281
+ 281 986
+ 283 987
+ 283 988
+ 283 989
+ 285 990
+ 285 991
+ 285 992
+ 269 993
+ 269 994
+ 269 995
+ 973 996
= 997 1
+ 968 984
+ 197 999
+ 972 996
+ 269 1001
+ 269 1
= 1002 1003
= 1001 1
+ 197 960
+ 197 1006
+ 197 1007
+ 269 1008
+ 281 987
+ 283 1010
+ 283 1011
+ 283 1012
+ 283 1013
+ 285 1014
+ 285 1015
+ 285 1016
+ 269 1017
+ 269 1018
+ 269 1019
+ 285 1020
= 1021 1
+ 269 1007
+ 197 1023
+ 285 1019
+ 269 1025
= 1026 1003
= 1025 1
+ 269 1006
+ 197 1029
+ 285 1018
+ 269 1031
= 1032 1003
+ 285 1003
+ 285 1
+ 269 1035
= 1034 1036
+ 283 8
+ 283 1
+ 5 1039
= 1038 1040
all 1041
spec 34 269 452
spec 1042 197 1043
spec 1037 960 1044
refl 1030
law 1046
subst 1033 1029 962 1045 1047
spec 1037 1006 1044
subst 1028 1030 963 1048 1049
refl 1024
law 1051
subst 1027 1023 963 1050 1052
spec 1037 1007 1044
subst 1022 1024 964 1053 1054
+ 967 984
+ 269 1056
+ 971 996
+ 285 1058
= 1059 1035
= 1058 1
+ 269 956
+ 269 1062
+ 269 1063
+ 197 1064
+ 197 1065
+ 197 1066
+ 285 1067
+ 285 1013
+ 285 1069
+ 285 1070
+ 269 1071
+ 269 1072
+ 269 1073
+ 283 1074
= 1075 1
+ 285 1066
+ 197 1077
+ 283 1073
+ 269 1079
= 1080 1003
= 1079 1
+ 285 1065
+ 197 1083
+ 283 1072
+ 269 1085
= 1086 1003
= 1085 1
+ 285 1064
+ 197 1089
+ 283 1071
+ 269 1091
= 1092 1003
= 1091 1
+ 285 1063
+ 269 1095
+ 283 1070
+ 285 1097
= 1098 1035
= 1097 1
+ 285 1062
+ 269 1101
+ 283 1069
+ 285 1103
= 1104 1035
+ 283 1035
+ 285 1039
= 1106 1107
+ 281 8
+ 281 1
+ 5 1110
= 1109 1111
all 1112
spec 34 285 452
spec 1113 269 1114
spec 1108 956 1115
refl 1102
law 1117
subst 1105 1101 958 1116 1118
spec 1108 1062 1115
subst 1100 1102 959 1119 1120
refl 1096
law 1122
subst 1099 1095 959 1121 1123
spec 1108 1063 1115
subst 1094 1096 960 1124 1125
refl 1090
law 1127
subst 1093 1089 960 1126 1128
+ 283 1003
+ 269 1039
= 1130 1131
spec 1113 197 1114
spec 1132 1064 1133
subst 1088 1090 1006 1129 1134
refl 1084
law 1136
subst 1087 1083 1006 1135 1137
spec 1132 1065 1133
subst 1082 1084 1007 1138 1139
refl 1078
law 1141
subst 1081 1077 1007 1140 1142
spec 1132 1066 1133
subst 1076 1078 1008 1143 1144
+ 283 984
+ 285 1146
+ 281 996
+ 283 1148
= 1149 1039
= 1148 1
+ 283 983
+ 197 1152
+ 281 995
+ 269 1154
= 1155 1003
= 1154 1
+ 283 982
+ 197 1158
+ 281 994
+ 269 1160
= 1161 1003
= 1160 1
+ 283 981
+ 197 1164
+ 281 993
+ 269 1166
= 1167 1003
= 1166 1
+ 283 980
+ 269 1170
+ 281 992
+ 285 1172
= 1173 1035
= 1172 1
+ 283 979
+ 269 1176
+ 281 991
+ 285 1178
= 1179 1035
= 1178 1
+ 283 978
+ 269 1182
+ 281 990
+ 285 1184
= 1185 1035
= 1184 1
+ 283 977
+ 285 1188
+ 281 989
+ 283 1190
= 1191 1039
= 1190 1
+ 283 976
+ 285 1194
+ 281 988
+ 283 1196
= 1197 1039
+ 281 1039
+ 283 1110
= 1199 1200
+ 280 8
+ 280 1
+ 5 1203
= 1202 1204
all 1205
spec 34 283 452
spec 1206 285 1207
spec 1201 952 1208
refl 1195
law 1210
subst 1198 1194 954 1209 1211
spec 1201 976 1208
subst 1193 1195 955 1212 1213
refl 1189
law 1215
subst 1192 1188 955 1214 1216
spec 1201 977 1208
subst 1187 1189 956 1217 1218
refl 1183
law 1220
subst 1186 1182 956 1219 1221
+ 281 1035
+ 285 1110
= 1223 1224
spec 1206 269 1207
spec 1225 978 1226
subst 1181 1183 1062 1222 1227
refl 1177
law 1229
subst 1180 1176 1062 1228 1230
spec 1225 979 1226
subst 1175 1177 1063 1231 1232
refl 1171
law 1234
subst 1174 1170 1063 1233 1235
spec 1225 980 1226
subst 1169 1171 1064 1236 1237
refl 1165
law 1239
subst 1168 1164 1064 1238 1240
+ 281 1003
+ 269 1110
= 1242 1243
spec 1206 197 1207
spec 1244 981 1245
subst 1163 1165 1065 1241 1246
refl 1159
law 1248
subst 1162 1158 1065 1247 1249
spec 1244 982 1245
subst 1157 1159 1066 1250 1251
refl 1153
law 1253
subst 1156 1152 1066 1252 1254
spec 1244 983 1245
subst 1151 1153 1067 1255 1256
refl 1147
law 1258
subst 1150 1146 1067 1257 1259
+ 971 1
= 1261 1200
+ 281 5
+ 1263 1
= 1264 1109
all 1265
spec 23 285 452
spec 1266 283 1267
spec 1262 984 1268
subst 1061 1147 1068 1260 1269
subst 1061 1068 1008 1145 1270
refl 1057
law 1272
subst 1060 1056 1008 1271 1273
+ 972 1
+ 285 1261
= 1275 1276
+ 283 5
+ 1278 1
= 1279 1038
all 1280
spec 23 269 452
spec 1281 967 1282
spec 1277 984 1283
subst 1005 1057 1009 1274 1284
subst 1005 1009 964 1055 1285
refl 1000
law 1287
subst 1004 999 964 1286 1288
+ 973 1
+ 269 1275
= 1290 1291
+ 285 5
+ 1293 1
+ 285 8
= 1294 1295
all 1296
spec 23 197 452
spec 1297 968 1298
spec 1292 984 1299
subst 998 1000 965 1289 1300
* 51 969
* 548 969
+ 1302 1303
* 51 973
* 548 973
+ 1305 1306
= 1307 1
+ 969 1303
+ 973 1306
= 1310 1290
= 1306 1
+ 285 951
+ 285 1313
+ 269 1314
+ 269 1315
+ 197 1316
+ 197 1317
+ 969 1318
+ 283 986
+ 283 1320
+ 285 1321
+ 285 1322
+ 269 1323
+ 269 1324
+ 973 1325
= 1326 1
+ 968 1318
+ 197 1328
+ 972 1325
+ 269 1330
= 1331 1003
= 1330 1
+ 197 980
+ 197 1334
+ 269 1335
+ 269 992
+ 269 1337
+ 285 1338
= 1339 1
+ 269 1334
+ 197 1341
+ 285 1337
+ 269 1343
= 1344 1003
spec 1037 980 1044
refl 1342
law 1347
subst 1345 1341 982 1346 1348
spec 1037 1334 1044
subst 1340 1342 983 1349 1350
+ 967 1318
+ 269 1352
+ 971 1325
+ 285 1354
= 1355 1035
= 1354 1
+ 269 977
+ 269 1358
+ 197 1359
+ 197 1360
+ 285 1361
+ 285 989
+ 285 1363
+ 269 1364
+ 269 1365
+ 283 1366
= 1367 1
+ 285 1360
+ 197 1369
+ 283 1365
+ 269 1371
= 1372 1003
= 1371 1
+ 285 1359
+ 197 1375
+ 283 1364
+ 269 1377
= 1378 1003
= 1377 1
+ 285 1358
+ 269 1381
+ 283 1363
+ 285 1383
= 1384 1035
spec 1108 977 1115
refl 1382
law 1387
subst 1385 1381 979 1386 1388
spec 1108 1358 1115
subst 1380 1382 980 1389 1390
refl 1376
law 1392
subst 1379 1375 980 1391 1393
spec 1132 1359 1133
subst 1374 1376 1334 1394 1395
refl 1370
law 1397
subst 1373 1369 1334 1396 1398
spec 1132 1360 1133
subst 1368 1370 1335 1399 1400
+ 283 1318
+ 285 1402
+ 281 1325
+ 283 1404
= 1405 1039
= 1404 1
+ 283 1317
+ 197 1408
+ 281 1324
+ 269 1410
= 1411 1003
= 1410 1
+ 283 1316
+ 197 1414
+ 281 1323
+ 269 1416
= 1417 1003
= 1416 1
+ 283 1315
+ 269 1420
+ 281 1322
+ 285 1422
= 1423 1035
= 1422 1
+ 283 1314
+ 269 1426
+ 281 1321
+ 285 1428
= 1429 1035
= 1428 1
+ 283 1313
+ 285 1432
+ 281 1320
+ 283 1434
= 1435 1039
spec 1201 951 1208
refl 1433
law 1438
subst 1436 1432 976 1437 1439
spec 1201 1313 1208
subst 1431 1433 977 1440 1441
refl 1427
law 1443
subst 1430 1426 977 1442 1444
spec 1225 1314 1226
subst 1425 1427 1358 1445 1446
refl 1421
law 1448
subst 1424 1420 1358 1447 1449
spec 1225 1315 1226
subst 1419 1421 1359 1450 1451
refl 1415
law 1453
subst 1418 1414 1359 1452 1454
spec 1244 1316 1245
subst 1413 1415 1360 1455 1456
refl 1409
law 1458
subst 1412 1408 1360 1457 1459
spec 1244 1317 1245
subst 1407 1409 1361 1460 1461
refl 1403
law 1463
subst 1406 1402 1361 1462 1464
spec 1262 1318 1268
subst 1357 1403 1362 1465 1466
subst 1357 1362 1335 1401 1467
refl 1353
law 1469
subst 1356 1352 1335 1468 1470
spec 1277 1318 1283
subst 1333 1353 1336 1471 1472
subst 1333 1336 983 1351 1473
refl 1329
law 1475
subst 1332 1328 983 1474 1476
spec 1292 1318 1299
subst 1327 1329 984 1477 1478
* 547 969
+ 1302 1480
* 547 973
+ 1305 1482
= 1483 1
+ 969 1480
+ 973 1482
= 1486 1290
= 1482 1
+ 969 969
+ 973 973
= 1490 1
+ 968 969
+ 197 1492
+ 972 973
+ 269 1494
= 1495 1003
= 1494 1
+ 197 1315
+ 269 1498
spec 1037 1315 1044
+ 967 969
+ 269 1501
+ 971 973
+ 285 1503
= 1504 1035
= 1503 1
+ 269 1313
+ 197 1507
+ 285 1508
+ 285 1320
+ 269 1510
+ 283 1511
= 1512 1
+ 285 1507
+ 197 1514
+ 283 1510
+ 269 1516
= 1517 1003
spec 1108 1313 1115
refl 1515
law 1520
subst 1518 1514 1315 1519 1521
spec 1132 1507 1133
subst 1513 1515 1498 1522 1523
+ 283 969
+ 285 1525
+ 281 973
+ 283 1527
= 1528 1039
= 1527 1
+ 283 968
+ 197 1531
+ 281 972
+ 269 1533
= 1534 1003
= 1533 1
+ 283 967
+ 269 1537
+ 281 971
+ 285 1539
= 1540 1035
spec 1201 283 1208
refl 1538
law 1543
subst 1541 1537 1313 1542 1544
spec 1225 967 1226
subst 1536 1538 1507 1545 1546
refl 1532
law 1548
subst 1535 1531 1507 1547 1549
spec 1244 968 1245
subst 1530 1532 1508 1550 1551
refl 1526
law 1553
subst 1529 1525 1508 1552 1554
spec 1262 969 1268
subst 1506 1526 1509 1555 1556
subst 1506 1509 1498 1524 1557
refl 1502
law 1559
subst 1505 1501 1498 1558 1560
spec 1277 969 1283
subst 1497 1502 1499 1561 1562
subst 1497 1499 1317 1500 1563
refl 1493
law 1565
subst 1496 1492 1317 1564 1566
spec 1292 969 1299
subst 1491 1493 1318 1567 1568
+ 1302 1302
+ 1305 1305
= 1571 1
+ 969 1302
+ 973 1305
= 1574 1290
= 1305 1
* 51 197
* 51 968
+ 1577 1578
* 51 269
* 51 972
+ 1580 1581
= 1582 1
+ 197 1578
+ 269 1581
= 1585 1003
= 1581 1
* 51 967
+ 1580 1588
* 51 285
* 51 971
+ 1590 1591
= 1592 1
+ 269 1588
+ 285 1591
= 1595 1035
= 1591 1
* 51 283
+ 1590 1598
* 51 281
+ 1598 1600
= 1601 1
+ 285 1598
+ 283 1600
= 1604 1039
spec 53 283 452
refl 1603
law 1607
subst 1605 1598 283 1606 1608
+ 1 1600
= 1601 1610
spec 53 285 452
refl 1599
law 1613
subst 1611 1590 285 1612 1614
subst 1602 1603 967 1609 1615
* 51 1039
+ 1598 52
= 1617 1618
* 51 8
+ 555 52
= 1620 1621
all 1622
spec 71 51 452
spec 1623 285 1624
spec 1619 283 1625
subst 1597 1599 967 1616 1626
refl 1594
law 1628
subst 1596 1588 967 1627 1629
+ 1 1591
= 1592 1631
spec 53 269 452
refl 1589
law 1634
subst 1632 1580 269 1633 1635
subst 1593 1594 968 1630 1636
* 51 1035
+ 1590 52
= 1638 1639
spec 1623 269 1624
spec 1640 967 1641
subst 1587 1589 968 1637 1642
refl 1584
law 1644
subst 1586 1578 968 1643 1645
+ 1 1581
= 1582 1647
spec 53 197 452
refl 1579
law 1650
subst 1648 1577 197 1649 1651
subst 1583 1584 969 1646 1652
* 51 1003
+ 1580 52
= 1654 1655
spec 1623 197 1624
spec 1656 968 1657
subst 1576 1579 969 1653 1658
refl 1573
law 1660
subst 1575 1302 969 1659 1661
+ 1 1305
= 1571 1663
refl 1570
law 1665
subst 1664 1302 969 1659 1666
subst 1572 1573 1489 1662 1667
spec 588 969 595
subst 1488 1570 1489 1668 1669
subst 1488 1489 1318 1569 1670
refl 1485
law 1672
subst 1487 1480 1318 1671 1673
+ 1 1482
= 1483 1675
refl 1481
law 1677
subst 1676 1302 969 1659 1678
subst 1484 1485 1319 1674 1679
spec 607 969 608
subst 1312 1481 1319 1680 1681
subst 1312 1319 984 1479 1682
refl 1309
law 1684
subst 1311 1303 984 1683 1685
+ 1 1306
= 1307 1687
refl 1304
law 1689
subst 1688 1302 969 1659 1690
subst 1308 1309 985 1686 1691
spec 620 969 621
subst 975 1304 985 1692 1693
subst 975 985 965 1301 1694
* 549 408
* 549 779
= 1697 550
= 779 1
+ 968 197
+ 972 269
= 1701 1
+ 197 967
+ 269 1703
spec 1037 967 1044
+ 967 197
+ 269 1706
+ 971 269
+ 285 1708
= 1709 1035
= 1708 1
+ 197 283
+ 285 1712
spec 1132 283 1133
+ 283 197
+ 285 1715
+ 281 269
+ 283 1717
= 1718 1039
+ 1 281
= 1110 1720
spec 15 283 452
spec 1721 197 1722
refl 1716
law 1724
subst 1719 1715 1712 1723 1725
spec 1262 197 1268
subst 1711 1716 1713 1726 1727
subst 1711 1713 1703 1714 1728
refl 1707
law 1730
subst 1710 1706 1703 1729 1731
spec 1277 197 1283
subst 1702 1707 1704 1732 1733
subst 1702 1704 969 1705 1734
+ 1 269
= 779 1736
= 778 1
+ 967 269
+ 971 285
= 1740 1
+ 269 283
+ 285 1742
spec 1108 283 1115
+ 283 269
+ 285 1745
+ 281 285
+ 283 1747
= 1748 1039
spec 1721 269 1722
refl 1746
law 1751
subst 1749 1745 1742 1750 1752
spec 1262 269 1268
subst 1741 1746 1743 1753 1754
subst 1741 1743 968 1744 1755
+ 1 285
= 778 1757
spec 1721 285 1722
refl 407
law 1760
subst 1758 406 967 1759 1761
subst 1738 1739 968 1756 1762
refl 408
law 1764
subst 1737 407 968 1763 1765
subst 1699 1700 969 1735 1766
refl 1696
law 1768
subst 1698 408 969 1767 1769
* 1 779
= 780 1771
subst 1772 461 549 711 948
subst 781 1696 970 1770 1773
subst 781 970 965 1695 1774
subst 966 776 965 1775 948
+ 197 755
+ 197 1777
+ 961 1778
+ 285 1017
+ 269 269
+ 269 1781
+ 269 1782
+ 1780 1783
= 1784 1
+ 197 1008
+ 269 1786
+ 269 1020
+ 285 1788
= 1789 1
+ 197 1009
+ 269 1021
= 1792 1003
refl 1791
law 1794
subst 1793 1009 964 1055 1795
spec 1037 1008 1044
subst 1790 1791 965 1796 1797
+ 960 1778
+ 269 1799
+ 1017 1783
+ 285 1801
= 1802 1035
= 1801 1
+ 197 959
+ 197 1805
+ 197 1806
+ 197 1807
+ 269 1808
+ 269 1016
+ 269 1810
+ 269 1811
+ 269 1812
+ 285 1813
= 1814 1
+ 269 1807
+ 197 1816
+ 285 1812
+ 269 1818
= 1819 1003
= 1818 1
+ 269 1806
+ 197 1822
+ 285 1811
+ 269 1824
= 1825 1003
= 1824 1
+ 269 1805
+ 197 1828
+ 285 1810
+ 269 1830
= 1831 1003
spec 1037 959 1044
refl 1829
law 1834
subst 1832 1828 1006 1833 1835
spec 1037 1805 1044
subst 1827 1829 1007 1836 1837
refl 1823
law 1839
subst 1826 1822 1007 1838 1840
spec 1037 1806 1044
subst 1821 1823 1008 1841 1842
refl 1817
law 1844
subst 1820 1816 1008 1843 1845
spec 1037 1807 1044
subst 1815 1817 1786 1846 1847
+ 959 1778
+ 269 1849
+ 1016 1783
+ 285 1851
= 1852 1035
= 1851 1
+ 197 958
+ 197 1855
+ 197 1856
+ 197 1857
+ 269 1858
+ 269 1015
+ 269 1860
+ 269 1861
+ 269 1862
+ 285 1863
= 1864 1
+ 269 1857
+ 197 1866
+ 285 1862
+ 269 1868
= 1869 1003
= 1868 1
+ 269 1856
+ 197 1872
+ 285 1861
+ 269 1874
= 1875 1003
= 1874 1
+ 269 1855
+ 197 1878
+ 285 1860
+ 269 1880
= 1881 1003
spec 1037 958 1044
refl 1879
law 1884
subst 1882 1878 1805 1883 1885
spec 1037 1855 1044
subst 1877 1879 1806 1886 1887
refl 1873
law 1889
subst 1876 1872 1806 1888 1890
spec 1037 1856 1044
subst 1871 1873 1807 1891 1892
refl 1867
law 1894
subst 1870 1866 1807 1893 1895
spec 1037 1857 1044
subst 1865 1867 1808 1896 1897
+ 958 1778
+ 269 1899
+ 1015 1783
+ 285 1901
= 1902 1035
= 1901 1
+ 197 957
+ 197 1905
+ 197 1906
+ 197 1907
+ 269 1908
+ 269 1014
+ 269 1910
+ 269 1911
+ 269 1912
+ 285 1913
= 1914 1
+ 269 1907
+ 197 1916
+ 285 1912
+ 269 1918
= 1919 1003
= 1918 1
+ 269 1906
+ 197 1922
+ 285 1911
+ 269 1924
= 1925 1003
= 1924 1
+ 269 1905
+ 197 1928
+ 285 1910
+ 269 1930
= 1931 1003
spec 1037 957 1044
refl 1929
law 1934
subst 1932 1928 1855 1933 1935
spec 1037 1905 1044
subst 1927 1929 1856 1936 1937
refl 1923
law 1939
subst 1926 1922 1856 1938 1940
spec 1037 1906 1044
subst 1921 1923 1857 1941 1942
refl 1917
law 1944
subst 1920 1916 1857 1943 1945
spec 1037 1907 1044
subst 1915 1917 1858 1946 1947
+ 957 1778
+ 269 1949
+ 1014 1783
+ 285 1951
= 1952 1035
= 1951 1
+ 197 956
+ 197 1955
+ 197 1956
+ 197 1957
+ 285 1958
+ 269 1013
+ 269 1960
+ 269 1961
+ 269 1962
+ 283 1963
= 1964 1
+ 285 1957
+ 197 1966
+ 283 1962
+ 269 1968
= 1969 1003
= 1968 1
+ 285 1956
+ 197 1972
+ 283 1961
+ 269 1974
= 1975 1003
= 1974 1
+ 285 1955
+ 197 1978
+ 283 1960
+ 269 1980
= 1981 1003
spec 1132 956 1133
refl 1979
law 1984
subst 1982 1978 1905 1983 1985
spec 1132 1955 1133
subst 1977 1979 1906 1986 1987
refl 1973
law 1989
subst 1976 1972 1906 1988 1990
spec 1132 1956 1133
subst 1971 1973 1907 1991 1992
refl 1967
law 1994
subst 1970 1966 1907 1993 1995
spec 1132 1957 1133
subst 1965 1967 1908 1996 1997
+ 956 1778
+ 285 1999
+ 1013 1783
+ 283 2001
= 2002 1039
= 2001 1
+ 197 955
+ 197 2005
+ 197 2006
+ 197 2007
+ 285 2008
+ 269 1012
+ 269 2010
+ 269 2011
+ 269 2012
+ 283 2013
= 2014 1
+ 285 2007
+ 197 2016
+ 283 2012
+ 269 2018
= 2019 1003
= 2018 1
+ 285 2006
+ 197 2022
+ 283 2011
+ 269 2024
= 2025 1003
= 2024 1
+ 285 2005
+ 197 2028
+ 283 2010
+ 269 2030
= 2031 1003
spec 1132 955 1133
refl 2029
law 2034
subst 2032 2028 1955 2033 2035
spec 1132 2005 1133
subst 2027 2029 1956 2036 2037
refl 2023
law 2039
subst 2026 2022 1956 2038 2040
spec 1132 2006 1133
subst 2021 2023 1957 2041 2042
refl 2017
law 2044
subst 2020 2016 1957 2043 2045
spec 1132 2007 1133
subst 2015 2017 1958 2046 2047
+ 955 1778
+ 285 2049
+ 1012 1783
+ 283 2051
= 2052 1039
= 2051 1
+ 197 954
+ 197 2055
+ 197 2056
+ 197 2057
+ 285 2058
+ 269 1011
+ 269 2060
+ 269 2061
+ 269 2062
+ 283 2063
= 2064 1
+ 285 2057
+ 197 2066
+ 283 2062
+ 269 2068
= 2069 1003
= 2068 1
+ 285 2056
+ 197 2072
+ 283 2061
+ 269 2074
= 2075 1003
= 2074 1
+ 285 2055
+ 197 2078
+ 283 2060
+ 269 2080
= 2081 1003
spec 1132 954 1133
refl 2079
law 2084
subst 2082 2078 2005 2083 2085
spec 1132 2055 1133
subst 2077 2079 2006 2086 2087
refl 2073
law 2089
subst 2076 2072 2006 2088 2090
spec 1132 2056 1133
subst 2071 2073 2007 2091 2092
refl 2067
law 2094
subst 2070 2066 2007 2093 2095
spec 1132 2057 1133
subst 2065 2067 2008 2096 2097
+ 954 1778
+ 285 2099
+ 1011 1783
+ 283 2101
= 2102 1039
= 2101 1
+ 197 953
+ 197 2105
+ 197 2106
+ 197 2107
+ 285 2108
+ 269 1010
+ 269 2110
+ 269 2111
+ 269 2112
+ 283 2113
= 2114 1
+ 285 2107
+ 197 2116
+ 283 2112
+ 269 2118
= 2119 1003
= 2118 1
+ 285 2106
+ 197 2122
+ 283 2111
+ 269 2124
= 2125 1003
= 2124 1
+ 285 2105
+ 197 2128
+ 283 2110
+ 269 2130
= 2131 1003
spec 1132 953 1133
refl 2129
law 2134
subst 2132 2128 2055 2133 2135
spec 1132 2105 1133
subst 2127 2129 2056 2136 2137
refl 2123
law 2139
subst 2126 2122 2056 2138 2140
spec 1132 2106 1133
subst 2121 2123 2057 2141 2142
refl 2117
law 2144
subst 2120 2116 2057 2143 2145
spec 1132 2107 1133
subst 2115 2117 2058 2146 2147
+ 953 1778
+ 285 2149
+ 1010 1783
+ 283 2151
= 2152 1039
= 2151 1
+ 197 952
+ 197 2155
+ 197 2156
+ 197 2157
+ 283 2158
+ 269 987
+ 269 2160
+ 269 2161
+ 269 2162
+ 281 2163
= 2164 1
+ 283 2157
+ 197 2166
+ 281 2162
+ 269 2168
= 2169 1003
= 2168 1
+ 283 2156
+ 197 2172
+ 281 2161
+ 269 2174
= 2175 1003
= 2174 1
+ 283 2155
+ 197 2178
+ 281 2160
+ 269 2180
= 2181 1003
spec 1244 952 1245
refl 2179
law 2184
subst 2182 2178 2105 2183 2185
spec 1244 2155 1245
subst 2177 2179 2106 2186 2187
refl 2173
law 2189
subst 2176 2172 2106 2188 2190
spec 1244 2156 1245
subst 2171 2173 2107 2191 2192
refl 2167
law 2194
subst 2170 2166 2107 2193 2195
spec 1244 2157 1245
subst 2165 2167 2108 2196 2197
+ 952 1778
+ 283 2199
+ 987 1783
+ 281 2201
= 2202 1110
= 2201 1
+ 197 951
+ 197 2205
+ 197 2206
+ 197 2207
+ 283 2208
+ 269 986
+ 269 2210
+ 269 2211
+ 269 2212
+ 281 2213
= 2214 1
+ 283 2207
+ 197 2216
+ 281 2212
+ 269 2218
= 2219 1003
= 2218 1
+ 283 2206
+ 197 2222
+ 281 2211
+ 269 2224
= 2225 1003
= 2224 1
+ 283 2205
+ 197 2228
+ 281 2210
+ 269 2230
= 2231 1003
spec 1244 951 1245
refl 2229
law 2234
subst 2232 2228 2155 2233 2235
spec 1244 2205 1245
subst 2227 2229 2156 2236 2237
refl 2223
law 2239
subst 2226 2222 2156 2238 2240
spec 1244 2206 1245
subst 2221 2223 2157 2241 2242
refl 2217
law 2244
subst 2220 2216 2157 2243 2245
spec 1244 2207 1245
subst 2215 2217 2158 2246 2247
+ 951 1778
+ 283 2249
+ 986 1783
+ 281 2251
= 2252 1110
= 2251 1
+ 197 1712
+ 197 2255
+ 197 2256
+ 283 2257
+ 269 281
+ 269 2259
+ 269 2260
+ 269 2261
+ 281 2262
= 2263 1
+ 283 2256
+ 197 2265
+ 281 2261
+ 269 2267
= 2268 1003
= 2267 1
+ 283 2255
+ 197 2271
+ 281 2260
+ 269 2273
= 2274 1003
= 2273 1
+ 283 1712
+ 197 2277
+ 281 2259
+ 269 2279
= 2280 1003
spec 1244 283 1245
refl 2278
law 2283
subst 2281 2277 2205 2282 2284
spec 1244 1712 1245
subst 2276 2278 2206 2285 2286
refl 2272
law 2288
subst 2275 2271 2206 2287 2289
spec 1244 2255 1245
subst 2270 2272 2207 2290 2291
refl 2266
law 2293
subst 2269 2265 2207 2292 2294
spec 1244 2256 1245
subst 2264 2266 2208 2295 2296
+ 283 1778
+ 283 2298
+ 281 1783
+ 281 2300
= 2301 1110
= 2300 1
+ 283 1777
+ 197 2304
+ 281 1782
+ 269 2306
= 2307 1003
= 2306 1
+ 283 755
+ 197 2310
+ 281 1781
+ 269 2312
= 2313 1003
= 2312 1
+ 197 1715
+ 269 1717
= 2317 1003
refl 2316
law 2319
subst 2318 1715 1712 1723 2320
spec 1244 197 1245
subst 2315 2316 2255 2321 2322
refl 2311
law 2324
subst 2314 2310 2255 2323 2325
spec 1244 755 1245
subst 2309 2311 2256 2326 2327
refl 2305
law 2329
subst 2308 2304 2256 2328 2330
spec 1244 1777 1245
subst 2303 2305 2257 2331 2332
refl 2299
law 2334
subst 2302 2298 2257 2333 2335
+ 986 1
+ 281 1110
= 2337 2338
+ 280 5
+ 2340 1
= 2341 1202
all 2342
spec 23 283 452
spec 2343 283 2344
spec 2339 1778 2345
subst 2254 2299 2258 2336 2346
subst 2254 2258 2208 2297 2347
refl 2250
law 2349
subst 2253 2249 2208 2348 2350
+ 987 1
+ 281 2337
= 2352 2353
spec 2343 951 2344
spec 2354 1778 2355
subst 2204 2250 2209 2351 2356
subst 2204 2209 2158 2248 2357
refl 2200
law 2359
subst 2203 2199 2158 2358 2360
+ 1010 1
+ 281 2352
= 2362 2363
spec 2343 952 2344
spec 2364 1778 2365
subst 2154 2200 2159 2361 2366
subst 2154 2159 2108 2198 2367
refl 2150
law 2369
subst 2153 2149 2108 2368 2370
+ 1011 1
+ 283 2362
= 2372 2373
spec 1266 953 1267
spec 2374 1778 2375
subst 2104 2150 2109 2371 2376
subst 2104 2109 2058 2148 2377
refl 2100
law 2379
subst 2103 2099 2058 2378 2380
+ 1012 1
+ 283 2372
= 2382 2383
spec 1266 954 1267
spec 2384 1778 2385
subst 2054 2100 2059 2381 2386
subst 2054 2059 2008 2098 2387
refl 2050
law 2389
subst 2053 2049 2008 2388 2390
+ 1013 1
+ 283 2382
= 2392 2393
spec 1266 955 1267
spec 2394 1778 2395
subst 2004 2050 2009 2391 2396
subst 2004 2009 1958 2048 2397
refl 2000
law 2399
subst 2003 1999 1958 2398 2400
+ 1014 1
+ 283 2392
= 2402 2403
spec 1266 956 1267
spec 2404 1778 2405
subst 1954 2000 1959 2401 2406
subst 1954 1959 1908 1998 2407
refl 1950
law 2409
subst 1953 1949 1908 2408 2410
+ 1015 1
+ 285 2402
= 2412 2413
spec 1281 957 1282
spec 2414 1778 2415
subst 1904 1950 1909 2411 2416
subst 1904 1909 1858 1948 2417
refl 1900
law 2419
subst 1903 1899 1858 2418 2420
+ 1016 1
+ 285 2412
= 2422 2423
spec 1281 958 1282
spec 2424 1778 2425
subst 1854 1900 1859 2421 2426
subst 1854 1859 1808 1898 2427
refl 1850
law 2429
subst 1853 1849 1808 2428 2430
+ 1017 1
+ 285 2422
= 2432 2433
spec 1281 959 1282
spec 2434 1778 2435
subst 1804 1850 1809 2431 2436
subst 1804 1809 1786 1848 2437
refl 1800
law 2439
subst 1803 1799 1786 2438 2440
+ 1780 1
+ 285 2432
= 2442 2443
spec 1281 960 1282
spec 2444 1778 2445
subst 1785 1800 1787 2441 2446
subst 1785 1787 965 1798 2447
+ 961 768
+ 1780 765
= 2450 2442
= 765 1
+ 17 17
* 2453 2453
+ 109 109
* 2455 2455
= 2456 1
+ 755 755
+ 1781 1
+ 269 1003
= 2459 2460
spec 1297 197 1298
spec 2461 755 2462
* 17 2453
+ 2464 2464
* 109 2455
+ 2466 2466
= 2467 1
+ 755 2464
+ 1781 2466
= 2470 2459
* 109 110
+ 269 833
= 2472 2473
* 124 8
* 124 1
+ 472 2476
= 2475 2477
all 2478
spec 71 17 452
spec 2479 17 2480
spec 2474 17 2481
refl 2469
law 2483
subst 2471 2464 755 2482 2484
+ 1 2466
= 2467 2486
refl 2465
law 2488
subst 2487 2464 755 2482 2489
subst 2468 2469 2458 2485 2490
* 2455 1
+ 833 833
= 2492 2493
+ 124 5
* 2495 1
+ 2476 56
= 2496 2497
all 2498
spec 77 17 452
spec 2499 17 2500
spec 2494 2453 2501
subst 2457 2465 2458 2491 2502
subst 2457 2458 1778 2463 2503
* 2453 767
* 2455 431
= 2506 2492
= 431 1
* 547 17
* 547 109
= 2510 1
* 51 17
+ 2512 2512
* 51 109
+ 2514 2514
= 2515 1
+ 17 2512
+ 109 2514
= 2518 110
spec 53 17 452
refl 2517
law 2521
subst 2519 2512 17 2520 2522
+ 1 2514
= 2515 2524
refl 2513
law 2526
subst 2525 2512 17 2520 2527
subst 2516 2517 2453 2523 2528
spec 588 17 595
subst 2511 2513 2453 2529 2530
* 1 109
= 431 2532
refl 767
law 2534
subst 2533 201 547 701 2535
subst 2508 2509 2453 2531 2536
refl 2505
law 2538
subst 2507 767 2453 2537 2539
* 1 431
= 765 2541
refl 768
law 2543
subst 2542 767 2453 2537 2544
subst 2452 2505 2454 2540 2545
subst 2452 2454 1778 2504 2546
refl 2449
law 2548
subst 2451 768 1778 2547 2549
+ 1 765
= 774 2551
= 773 1
+ 957 1783
+ 285 285
+ 285 2555
+ 285 2556
+ 1014 2557
= 2558 1
+ 269 1064
+ 285 2560
+ 285 1071
+ 283 2562
= 2563 1
+ 269 1089
+ 285 1091
= 2566 1035
refl 2565
law 2568
subst 2567 1089 960 1126 2569
spec 1108 1064 1115
subst 2564 2565 961 2570 2571
+ 956 1783
+ 285 2573
+ 1013 2557
+ 283 2575
= 2576 1039
= 2575 1
+ 269 955
+ 269 2579
+ 269 2580
+ 269 2581
+ 285 2582
+ 285 1012
+ 285 2584
+ 285 2585
+ 285 2586
+ 283 2587
= 2588 1
+ 285 2581
+ 269 2590
+ 283 2586
+ 285 2592
= 2593 1035
= 2592 1
+ 285 2580
+ 269 2596
+ 283 2585
+ 285 2598
= 2599 1035
= 2598 1
+ 285 2579
+ 269 2602
+ 283 2584
+ 285 2604
= 2605 1035
spec 1108 955 1115
refl 2603
law 2608
subst 2606 2602 1062 2607 2609
spec 1108 2579 1115
subst 2601 2603 1063 2610 2611
refl 2597
law 2613
subst 2600 2596 1063 2612 2614
spec 1108 2580 1115
subst 2595 2597 1064 2615 2616
refl 2591
law 2618
subst 2594 2590 1064 2617 2619
spec 1108 2581 1115
subst 2589 2591 2560 2620 2621
+ 955 1783
+ 285 2623
+ 1012 2557
+ 283 2625
= 2626 1039
= 2625 1
+ 269 954
+ 269 2629
+ 269 2630
+ 269 2631
+ 285 2632
+ 285 1011
+ 285 2634
+ 285 2635
+ 285 2636
+ 283 2637
= 2638 1
+ 285 2631
+ 269 2640
+ 283 2636
+ 285 2642
= 2643 1035
= 2642 1
+ 285 2630
+ 269 2646
+ 283 2635
+ 285 2648
= 2649 1035
= 2648 1
+ 285 2629
+ 269 2652
+ 283 2634
+ 285 2654
= 2655 1035
spec 1108 954 1115
refl 2653
law 2658
subst 2656 2652 2579 2657 2659
spec 1108 2629 1115
subst 2651 2653 2580 2660 2661
refl 2647
law 2663
subst 2650 2646 2580 2662 2664
spec 1108 2630 1115
subst 2645 2647 2581 2665 2666
refl 2641
law 2668
subst 2644 2640 2581 2667 2669
spec 1108 2631 1115
subst 2639 2641 2582 2670 2671
+ 954 1783
+ 285 2673
+ 1011 2557
+ 283 2675
= 2676 1039
= 2675 1
+ 269 953
+ 269 2679
+ 269 2680
+ 269 2681
+ 285 2682
+ 285 1010
+ 285 2684
+ 285 2685
+ 285 2686
+ 283 2687
= 2688 1
+ 285 2681
+ 269 2690
+ 283 2686
+ 285 2692
= 2693 1035
= 2692 1
+ 285 2680
+ 269 2696
+ 283 2685
+ 285 2698
= 2699 1035
= 2698 1
+ 285 2679
+ 269 2702
+ 283 2684
+ 285 2704
= 2705 1035
spec 1108 953 1115
refl 2703
law 2708
subst 2706 2702 2629 2707 2709
spec 1108 2679 1115
subst 2701 2703 2630 2710 2711
refl 2697
law 2713
subst 2700 2696 2630 2712 2714
spec 1108 2680 1115
subst 2695 2697 2631 2715 2716
refl 2691
law 2718
subst 2694 2690 2631 2717 2719
spec 1108 2681 1115
subst 2689 2691 2632 2720 2721
+ 953 1783
+ 285 2723
+ 1010 2557
+ 283 2725
= 2726 1039
= 2725 1
+ 269 952
+ 269 2729
+ 269 2730
+ 269 2731
+ 283 2732
+ 285 987
+ 285 2734
+ 285 2735
+ 285 2736
+ 281 2737
= 2738 1
+ 283 2731
+ 269 2740
+ 281 2736
+ 285 2742
= 2743 1035
= 2742 1
+ 283 2730
+ 269 2746
+ 281 2735
+ 285 2748
= 2749 1035
= 2748 1
+ 283 2729
+ 269 2752
+ 281 2734
+ 285 2754
= 2755 1035
spec 1225 952 1226
refl 2753
law 2758
subst 2756 2752 2679 2757 2759
spec 1225 2729 1226
subst 2751 2753 2680 2760 2761
refl 2747
law 2763
subst 2750 2746 2680 2762 2764
spec 1225 2730 1226
subst 2745 2747 2681 2765 2766
refl 2741
law 2768
subst 2744 2740 2681 2767 2769
spec 1225 2731 1226
subst 2739 2741 2682 2770 2771
+ 952 1783
+ 283 2773
+ 987 2557
+ 281 2775
= 2776 1110
= 2775 1
+ 269 951
+ 269 2779
+ 269 2780
+ 269 2781
+ 283 2782
+ 285 986
+ 285 2784
+ 285 2785
+ 285 2786
+ 281 2787
= 2788 1
+ 283 2781
+ 269 2790
+ 281 2786
+ 285 2792
= 2793 1035
= 2792 1
+ 283 2780
+ 269 2796
+ 281 2785
+ 285 2798
= 2799 1035
= 2798 1
+ 283 2779
+ 269 2802
+ 281 2784
+ 285 2804
= 2805 1035
spec 1225 951 1226
refl 2803
law 2808
subst 2806 2802 2729 2807 2809
spec 1225 2779 1226
subst 2801 2803 2730 2810 2811
refl 2797
law 2813
subst 2800 2796 2730 2812 2814
spec 1225 2780 1226
subst 2795 2797 2731 2815 2816
refl 2791
law 2818
subst 2794 2790 2731 2817 2819
spec 1225 2781 1226
subst 2789 2791 2732 2820 2821
+ 951 1783
+ 283 2823
+ 986 2557
+ 281 2825
= 2826 1110
= 2825 1
+ 269 1742
+ 269 2829
+ 269 2830
+ 283 2831
+ 285 281
+ 285 2833
+ 285 2834
+ 285 2835
+ 281 2836
= 2837 1
+ 283 2830
+ 269 2839
+ 281 2835
+ 285 2841
= 2842 1035
= 2841 1
+ 283 2829
+ 269 2845
+ 281 2834
+ 285 2847
= 2848 1035
= 2847 1
+ 283 1742
+ 269 2851
+ 281 2833
+ 285 2853
= 2854 1035
spec 1225 283 1226
refl 2852
law 2857
subst 2855 2851 2779 2856 2858
spec 1225 1742 1226
subst 2850 2852 2780 2859 2860
refl 2846
law 2862
subst 2849 2845 2780 2861 2863
spec 1225 2829 1226
subst 2844 2846 2781 2864 2865
refl 2840
law 2867
subst 2843 2839 2781 2866 2868
spec 1225 2830 1226
subst 2838 2840 2782 2869 2870
+ 283 1783
+ 283 2872
+ 281 2557
+ 281 2874
= 2875 1110
= 2874 1
+ 283 1782
+ 269 2878
+ 281 2556
+ 285 2880
= 2881 1035
= 2880 1
+ 283 1781
+ 269 2884
+ 281 2555
+ 285 2886
= 2887 1035
= 2886 1
+ 269 1745
+ 285 1747
= 2891 1035
refl 2890
law 2893
subst 2892 1745 1742 1750 2894
spec 1225 269 1226
subst 2889 2890 2829 2895 2896
refl 2885
law 2898
subst 2888 2884 2829 2897 2899
spec 1225 1781 1226
subst 2883 2885 2830 2900 2901
refl 2879
law 2903
subst 2882 2878 2830 2902 2904
spec 1225 1782 1226
subst 2877 2879 2831 2905 2906
refl 2873
law 2908
subst 2876 2872 2831 2907 2909
spec 2339 1783 2345
subst 2828 2873 2832 2910 2911
subst 2828 2832 2782 2871 2912
refl 2824
law 2914
subst 2827 2823 2782 2913 2915
spec 2354 1783 2355
subst 2778 2824 2783 2916 2917
subst 2778 2783 2732 2822 2918
refl 2774
law 2920
subst 2777 2773 2732 2919 2921
spec 2364 1783 2365
subst 2728 2774 2733 2922 2923
subst 2728 2733 2682 2772 2924
refl 2724
law 2926
subst 2727 2723 2682 2925 2927
spec 2374 1783 2375
subst 2678 2724 2683 2928 2929
subst 2678 2683 2632 2722 2930
refl 2674
law 2932
subst 2677 2673 2632 2931 2933
spec 2384 1783 2385
subst 2628 2674 2633 2934 2935
subst 2628 2633 2582 2672 2936
refl 2624
law 2938
subst 2627 2623 2582 2937 2939
spec 2394 1783 2395
subst 2578 2624 2583 2940 2941
subst 2578 2583 2560 2622 2942
refl 2574
law 2944
subst 2577 2573 2560 2943 2945
spec 2404 1783 2405
subst 2559 2574 2561 2946 2947
subst 2559 2561 961 2572 2948
+ 957 765
+ 1014 763
= 2951 2402
= 763 1
+ 124 124
* 2954 2954
= 2955 1
+ 1781 1781
+ 2555 1
+ 285 1035
= 2958 2959
spec 1281 269 1282
spec 2960 1781 2961
* 124 2954
+ 2963 2963
= 2964 1
+ 2555 2963
= 2966 2958
* 124 125
+ 285 2476
= 2968 2969
* 222 8
* 222 5
* 222 1
+ 2972 2973
= 2971 2974
all 2975
spec 71 109 452
spec 2976 109 2977
spec 2970 109 2978
refl 2470
law 2980
subst 2967 2466 1781 2979 2981
+ 1 2963
= 2964 2983
refl 2467
law 2985
subst 2984 2466 1781 2979 2986
subst 2965 2470 2957 2982 2987
* 2954 1
+ 2476 2476
= 2989 2990
+ 222 5
* 2992 1
+ 2973 56
= 2993 2994
all 2995
spec 77 109 452
spec 2996 109 2997
spec 2991 2455 2998
subst 2956 2467 2957 2988 2999
subst 2956 2957 1783 2962 3000
* 2954 424
= 3002 2989
= 424 1
* 547 124
= 3005 1
* 51 124
+ 3007 3007
= 3008 1
+ 124 3007
= 3010 125
spec 53 109 452
refl 2518
law 3013
subst 3011 2514 109 3012 3014
+ 1 3007
= 3008 3016
refl 2515
law 3018
subst 3017 2514 109 3012 3019
subst 3009 2518 2455 3015 3020
spec 588 109 595
subst 3006 2515 2455 3021 3022
* 1 124
= 424 3024
refl 431
law 3026
subst 3025 201 547 701 3027
subst 3004 2510 2455 3023 3028
refl 2506
law 3030
subst 3003 431 2455 3029 3031
* 1 424
= 763 3033
refl 765
law 3035
subst 3034 431 2455 3029 3036
subst 2953 2506 2456 3032 3037
subst 2953 2456 1783 3001 3038
refl 2950
law 3040
subst 2952 765 1783 3039 3041
+ 1 763
= 773 3043
= 772 1
+ 953 2557
+ 1010 953
= 3047 1
+ 285 978
+ 283 3049
+ 283 990
+ 281 3051
= 3052 1
+ 285 1182
+ 283 1184
= 3055 1039
refl 3054
law 3057
subst 3056 1182 956 1219 3058
spec 1201 978 1208
subst 3053 3054 957 3059 3060
+ 952 2557
+ 283 3062
+ 987 953
+ 281 3064
= 3065 1110
= 3064 1
+ 285 1314
+ 285 3068
+ 283 3069
+ 283 1321
+ 283 3071
+ 281 3072
= 3073 1
+ 283 3068
+ 285 3075
+ 281 3071
+ 283 3077
= 3078 1039
= 3077 1
+ 285 1426
+ 283 1428
= 3082 1039
refl 3081
law 3084
subst 3083 1426 977 1442 3085
spec 1201 1314 1208
subst 3080 3081 978 3086 3087
refl 3076
law 3089
subst 3079 3075 978 3088 3090
spec 1201 3068 1208
subst 3074 3076 3049 3091 3092
+ 951 2557
+ 283 3094
+ 986 953
+ 281 3096
= 3097 1110
= 3096 1
+ 285 967
+ 285 3100
+ 285 3101
+ 283 3102
+ 283 971
+ 283 3104
+ 283 3105
+ 281 3106
= 3107 1
+ 283 3101
+ 285 3109
+ 281 3105
+ 283 3111
= 3112 1039
= 3111 1
+ 283 3100
+ 285 3115
+ 281 3104
+ 283 3117
= 3118 1039
= 3117 1
+ 285 1537
+ 283 1539
= 3122 1039
refl 3121
law 3124
subst 3123 1537 1313 1542 3125
spec 1201 967 1208
subst 3120 3121 1314 3126 3127
refl 3116
law 3129
subst 3119 3115 1314 3128 3130
spec 1201 3100 1208
subst 3114 3116 3068 3131 3132
refl 3110
law 3134
subst 3113 3109 3068 3133 3135
spec 1201 3101 1208
subst 3108 3110 3069 3136 3137
+ 283 2557
+ 283 3139
+ 281 953
+ 281 3141
= 3142 1110
= 3141 1
+ 283 2556
+ 285 3145
+ 281 952
+ 283 3147
= 3148 1039
= 3147 1
+ 283 2555
+ 285 3151
+ 281 951
+ 283 3153
= 3154 1039
= 3153 1
+ 285 406
+ 283 777
= 3158 1039
refl 3157
law 3160
subst 3159 406 967 1759 3161
spec 1201 285 1208
subst 3156 3157 3100 3162 3163
refl 3152
law 3165
subst 3155 3151 3100 3164 3166
spec 1201 2555 1208
subst 3150 3152 3101 3167 3168
refl 3146
law 3170
subst 3149 3145 3101 3169 3171
spec 1201 2556 1208
subst 3144 3146 3102 3172 3173
refl 3140
law 3175
subst 3143 3139 3102 3174 3176
spec 2339 2557 2345
subst 3099 3140 3103 3177 3178
subst 3099 3103 3069 3138 3179
refl 3095
law 3181
subst 3098 3094 3069 3180 3182
spec 2354 2557 2355
subst 3067 3095 3070 3183 3184
subst 3067 3070 3049 3093 3185
refl 3063
law 3187
subst 3066 3062 3049 3186 3188
spec 2364 2557 2365
subst 3048 3063 3050 3189 3190
subst 3048 3050 957 3061 3191
+ 953 763
+ 1010 762
= 3194 2362
= 762 1
+ 222 222
* 3197 3197
= 3198 1
+ 2555 2555
+ 951 1
+ 283 1039
= 3201 3202
spec 1266 285 1267
spec 3203 2555 3204
* 222 3197
+ 3206 3206
= 3207 1
+ 951 3206
= 3209 3201
+ 222 1
* 222 3211
+ 283 2973
= 3212 3213
* 219 8
* 219 5
* 219 1
+ 3216 3217
= 3215 3218
all 3219
spec 71 124 452
spec 3220 124 3221
spec 3214 124 3222
refl 2966
law 3224
subst 3210 2963 2555 3223 3225
+ 1 3206
= 3207 3227
refl 2964
law 3229
subst 3228 2963 2555 3223 3230
subst 3208 2966 3200 3226 3231
* 3197 1
+ 2973 2973
= 3233 3234
+ 219 5
* 3236 1
+ 3217 56
= 3237 3238
all 3239
spec 77 124 452
spec 3240 124 3241
spec 3235 2954 3242
subst 3199 2964 3200 3232 3243
subst 3199 3200 2557 3205 3244
* 3197 417
= 3246 3233
= 417 1
* 547 222
= 3249 1
* 51 222
+ 3251 3251
= 3252 1
+ 222 3251
= 3254 3211
spec 53 124 452
refl 3010
law 3257
subst 3255 3007 124 3256 3258
+ 1 3251
= 3252 3260
refl 3008
law 3262
subst 3261 3007 124 3256 3263
subst 3253 3010 2954 3259 3264
spec 588 124 595
subst 3250 3008 2954 3265 3266
* 1 222
= 417 3268
refl 424
law 3270
subst 3269 201 547 701 3271
subst 3248 3005 2954 3267 3272
refl 3002
law 3274
subst 3247 424 2954 3273 3275
* 1 417
= 762 3277
refl 763
law 3279
subst 3278 424 2954 3273 3280
subst 3196 3002 2955 3276 3281
subst 3196 2955 2557 3245 3282
refl 3193
law 3284
subst 3195 763 2557 3283 3285
+ 1 762
= 772 3287
= 771 1
+ 219 219
* 3290 3290
= 3291 1
+ 951 951
spec 2339 951 2345
* 219 3290
+ 3295 3295
= 3296 1
+ 986 3295
= 3298 2337
+ 219 1
* 219 3300
+ 281 3217
= 3301 3302
* 215 8
* 215 5
* 215 1
+ 3305 3306
= 3304 3307
all 3308
spec 71 222 452
spec 3309 222 3310
spec 3303 222 3311
refl 3209
law 3313
subst 3299 3206 951 3312 3314
+ 1 3295
= 3296 3316
refl 3207
law 3318
subst 3317 3206 951 3312 3319
subst 3297 3209 3293 3315 3320
* 3290 1
+ 3217 3217
= 3322 3323
+ 215 5
* 3325 1
+ 3306 56
= 3326 3327
all 3328
spec 77 222 452
spec 3329 222 3330
spec 3324 3197 3331
subst 3292 3207 3293 3321 3332
subst 3292 3293 953 3294 3333
* 3290 410
= 3335 3322
= 410 1
* 547 219
= 3338 1
* 51 219
+ 3340 3340
= 3341 1
+ 219 3340
= 3343 3300
spec 53 222 452
refl 3254
law 3346
subst 3344 3251 222 3345 3347
+ 1 3340
= 3341 3349
refl 3252
law 3351
subst 3350 3251 222 3345 3352
subst 3342 3254 3197 3348 3353
spec 588 222 595
subst 3339 3252 3197 3354 3355
* 1 219
= 410 3357
refl 417
law 3359
subst 3358 201 547 701 3360
subst 3337 3249 3197 3356 3361
refl 3246
law 3363
subst 3336 417 3197 3362 3364
* 1 410
= 771 3366
refl 762
law 3368
subst 3367 417 3197 3362 3369
subst 3289 3246 3198 3365 3370
subst 3289 3198 953 3334 3371
refl 764
law 3373
subst 3288 762 953 3372 3374
subst 3045 3193 3046 3286 3375
subst 3045 3046 957 3192 3376
refl 766
law 3378
subst 3044 764 957 3377 3379
subst 2553 2950 2554 3042 3380
subst 2553 2554 961 2949 3381
refl 769
law 3383
subst 2552 766 961 3382 3384
subst 775 2449 1779 2550 3385
subst 775 1779 965 2448 3386
subst 775 965 776 1776 3387
subst 775 776 770 950 3388
+ 765 1
= 3390 198
imp 3391 86
all 3392
imp 3393 86
s 773
+ 3395 1
= 3396 501
imp 3397 86
all 3398
imp 3399 86
* 201 215
* 3401 3401
+ 3402 771
+ 3403 762
s 3404
+ 3405 1
= 3406 756
imp 3407 86
all 3408
imp 3409 86
+ 763 1
= 3411 5
imp 3412 86
all 3413
imp 3414 86
+ 3404 763
s 3416
+ 3417 1
+ 756 5
= 3418 3419
imp 3420 86
all 3421
imp 3422 86
imp 3415 3423
imp 3410 3424
* 201 225
* 3426 3426
+ 3427 3402
+ 3428 771
s 3429
+ 3430 1
+ 1781 269
= 3431 3432
imp 3433 86
all 3434
imp 3435 86
+ 3429 17
s 3437
+ 3438 1
+ 3432 5
= 3439 3440
imp 3441 86
all 3442
imp 3443 86
imp 105 3444
imp 3436 3445
all 3446
* 201 221
* 3448 3448
+ 3449 3427
+ 3450 3402
s 3451
+ 3452 1
= 3453 109
imp 3454 86
all 3455
imp 3456 86
+ 3451 17
s 3458
+ 3459 1
= 3460 132
imp 3461 86
all 3462
imp 3463 86
imp 105 3464
imp 3457 3465
all 3466
all 3467
spec 369 766 452
spec 3468 497 3469
spec 3447 768 3470
spec 3425 200 3471
= 3411 198
imp 3473 86
all 3474
imp 3475 86
s 772
+ 3477 1
= 3478 500
imp 3479 86
all 3480
imp 3481 86
s 3403
+ 3483 1
= 3484 755
imp 3485 86
all 3486
imp 3487 86
+ 762 1
= 3489 5
imp 3490 86
all 3491
imp 3492 86
+ 755 5
= 3406 3494
imp 3495 86
all 3496
imp 3497 86
imp 3493 3498
imp 3488 3499
s 3428
+ 3501 1
= 3502 1781
imp 3503 86
all 3504
imp 3505 86
+ 3428 17
s 3507
+ 3508 1
+ 1781 5
= 3509 3510
imp 3511 86
all 3512
imp 3513 86
imp 105 3514
imp 3506 3515
all 3516
s 3450
+ 3518 1
= 3519 109
imp 3520 86
all 3521
imp 3522 86
+ 3450 17
s 3524
+ 3525 1
= 3526 132
imp 3527 86
all 3528
imp 3529 86
imp 105 3530
imp 3523 3531
all 3532
all 3533
spec 369 764 452
spec 3534 496 3535
spec 3517 765 3536
spec 3500 200 3537
= 3489 198
imp 3539 86
all 3540
imp 3541 86
s 771
+ 3543 1
= 3544 198
imp 3545 86
all 3546
imp 3547 86
s 3402
+ 3549 1
= 3550 197
imp 3551 86
all 3552
imp 3553 86
+ 771 1
= 3555 5
imp 3556 86
all 3557
imp 3558 86
= 3484 731
imp 3560 86
all 3561
imp 3562 86
imp 3559 3563
imp 3554 3564
s 3427
+ 3566 1
= 3567 269
imp 3568 86
all 3569
imp 3570 86
+ 3427 17
s 3572
+ 3573 1
+ 269 5
= 3574 3575
imp 3576 86
all 3577
imp 3578 86
imp 105 3579
imp 3571 3580
all 3581
s 3449
+ 3583 1
= 3584 109
imp 3585 86
all 3586
imp 3587 86
+ 3449 17
s 3589
+ 3590 1
= 3591 132
imp 3592 86
all 3593
imp 3594 86
imp 105 3595
imp 3588 3596
all 3597
all 3598
spec 369 762 452
spec 3599 200 3600
spec 3582 763 3601
spec 3565 200 3602
spec 404 1 452
spec 403 222 3604
mp 416 3605 452
mp 3548 3603 3606
s 762
+ 3608 1
= 3609 198
imp 3610 86
all 3611
imp 3612 86
= 3489 3608
imp 3614 86
all 3615
imp 3616 86
= 3555 3543
imp 3618 86
all 3619
imp 3620 86
= 3544 5
imp 3622 86
all 3623
imp 3624 86
imp 3625 3559
imp 3621 3626
+ 3402 1
= 3628 17
imp 3629 86
all 3630
imp 3631 86
= 3628 5
imp 3633 86
all 3634
imp 3635 86
imp 105 3636
imp 3632 3637
all 3638
s 763
spec 122 763 452
spec 3639 3640 3641
spec 3627 200 3642
spec 99 763 452
mp 3617 3643 3644
spec 403 124 3604
mp 423 3646 452
mp 3613 3645 3647
mp 3542 3607 3648
mp 3482 3538 3649
+ 3640 1
= 3651 198
imp 3652 86
all 3653
imp 3654 86
= 3411 3640
imp 3656 86
all 3657
imp 3658 86
= 3609 5
imp 3660 86
all 3661
imp 3662 86
imp 3663 3493
imp 3617 3664
= 3555 17
imp 3666 86
all 3667
imp 3668 86
imp 105 3559
imp 3669 3670
all 3671
s 765
spec 122 765 452
spec 3672 3673 3674
spec 3665 200 3675
spec 99 765 452
mp 3659 3676 3677
spec 403 109 3604
mp 430 3679 452
mp 3655 3678 3680
mp 3476 3650 3681
mp 3400 3472 3682
+ 3673 1
= 3684 198
imp 3685 86
all 3686
imp 3687 86
= 3390 3673
imp 3689 86
all 3690
imp 3691 86
= 3651 5
imp 3693 86
all 3694
imp 3695 86
imp 3696 3415
imp 3659 3697
= 3489 17
imp 3699 86
all 3700
imp 3701 86
imp 105 3493
imp 3702 3703
all 3704
s 768
spec 122 768 452
spec 3705 3706 3707
spec 3698 200 3708
spec 99 768 452
mp 3692 3709 3710
spec 403 17 3604
mp 437 3712 452
mp 3688 3711 3713
mp 3394 3683 3714
subst 761 769 770 3389 3715
subst 495 498 499 754 3716
mp 470 487 3717
intro 3718
intro 3719
intro 3720
intro 3721
intro 3722
gen 3723
gen 3724
gen 3725
gen 3726
gen 3727
gen 3728
mp 448 459 3729
intro 3730
* 389 17
s 3732
+ 3733 1
= 3734 197
imp 3735 86
all 3736
imp 3737 86
= 398 3733
imp 3739 86
all 3740
imp 3741 86
+ 3706 1
* 767 109
s 3744
= 3743 3745
imp 3746 86
all 3747
imp 3748 86
+ 3745 1
= 3750 5
imp 3751 86
all 3752
imp 3753 86
= 3743 5
imp 3755 86
all 3756
imp 3757 86
imp 3754 3758
imp 3749 3759
= 3684 17
imp 3761 86
all 3762
imp 3763 86
= 3684 5
imp 3765 86
all 3766
imp 3767 86
imp 105 3768
imp 3764 3769
all 3770
* 201 1
* 3772 5
s 3773
* 3772 3772
s 3775
spec 122 3776 452
spec 3771 3774 3777
spec 3760 198 3778
+ 396 1
= 3780 3732
imp 3781 86
all 3782
imp 3783 86
+ 768 1
= 3785 5
imp 3786 86
all 3787
imp 3788 86
= 3743 6
imp 3790 86
all 3791
imp 3792 86
imp 3789 3793
spec 163 3775 452
spec 3794 3773 3795
+ 389 1
= 3797 17
imp 3798 86
all 3799
imp 3800 86
= 3797 389
imp 3802 86
all 3803
imp 3804 86
+ 767 1
= 3806 767
imp 3807 86
all 3808
imp 3809 86
= 3806 5
imp 3811 86
all 3812
imp 3813 86
* 767 5
= 3785 3815
imp 3816 86
all 3817
imp 3818 86
imp 3814 3819
imp 3810 3820
+ 431 1
= 3822 431
imp 3823 86
all 3824
imp 3825 86
* 431 17
+ 3827 1
* 431 5
= 3828 3829
imp 3830 86
all 3831
imp 3832 86
imp 105 3833
imp 3826 3834
all 3835
+ 424 1
= 3837 109
imp 3838 86
all 3839
imp 3840 86
* 424 17
+ 3842 1
= 3843 145
imp 3844 86
all 3845
imp 3846 86
imp 105 3847
imp 3841 3848
all 3849
all 3850
spec 154 3772 452
spec 3851 3772 3852
spec 3836 3772 3853
spec 3821 5 3854
spec 89 3772 452
mp 3805 3855 3856
= 3797 390
imp 3858 86
all 3859
imp 3860 86
s 767
= 3806 3862
imp 3863 86
all 3864
imp 3865 86
+ 3862 1
= 3867 5
imp 3868 86
all 3869
imp 3870 86
imp 3871 3814
imp 3866 3872
= 3822 17
imp 3874 86
all 3875
imp 3876 86
= 3822 5
imp 3878 86
all 3879
imp 3880 86
imp 105 3881
imp 3877 3882
all 3883
s 3772
spec 122 3772 452
spec 3884 3885 3886
spec 3873 5 3887
spec 99 3772 452
mp 3861 3888 3889
mp 395 3890 452
mp 3801 3857 3891
mp 3784 3796 3892
mp 3742 3779 3893
= 25 17
imp 3895 86
all 3896
imp 3897 86
= 3867 109
imp 3899 86
all 3900
imp 3901 86
= 371 109
imp 3903 86
all 3904
imp 3905 86
= 3750 145
imp 3907 86
all 3908
imp 3909 86
imp 118 3910
imp 3906 3911
imp 3902 3912
= 433 124
imp 3914 86
all 3915
imp 3916 86
s 3827
+ 3918 1
= 3919 472
imp 3920 86
all 3921
imp 3922 86
imp 105 3923
imp 375 3924
imp 3917 3925
all 3926
= 426 109
imp 3928 86
all 3929
imp 3930 86
s 3842
+ 3932 1
= 3933 145
imp 3934 86
all 3935
imp 3936 86
imp 105 3937
imp 375 3938
imp 3931 3939
all 3940
all 3941
spec 387 3772 452
spec 3942 5 3943
spec 3927 5 3944
spec 3913 5 3945
mp 395 3946 452
= 371 390
imp 3948 86
all 3949
imp 3950 86
= 371 3862
imp 3952 86
all 3953
imp 3954 86
= 371 5
imp 3956 86
all 3957
imp 3958 86
imp 3871 3959
imp 3955 3960
imp 105 3959
imp 375 3962
all 3963
spec 122 51 452
spec 3964 3885 3965
spec 3961 5 3966
= 2 389
imp 3968 86
all 3969
imp 3970 86
= 371 6
imp 3972 86
all 3973
imp 3974 86
imp 94 3975
spec 163 0 452
spec 3976 3772 3977
spec 94 3772 452
mp 3971 3978 3979
mp 3951 3967 3980
mp 395 3981 452
mp 375 3947 3982
spec 89 5 452
mp 3898 3983 3984
mp 3738 3894 3985
intro 3986
gen 3987
gen 3988
mp 405 3731 3989
intro 3990
* 353 17
+ 3992 1
= 3993 145
imp 3994 86
all 3995
imp 3996 86
= 377 3992
imp 3998 86
all 3999
imp 4000 86
* 222 109
s 4002
+ 4003 1
s 222
* 4005 109
= 4004 4006
imp 4007 86
all 4008
imp 4009 86
+ 4006 1
= 4011 5
imp 4012 86
all 4013
imp 4014 86
= 4004 5
imp 4016 86
all 4017
imp 4018 86
imp 4015 4019
imp 4010 4020
* 219 124
s 4022
+ 4023 1
= 4024 17
imp 4025 86
all 4026
imp 4027 86
= 4024 5
imp 4029 86
all 4030
imp 4031 86
imp 105 4032
imp 4028 4033
all 4034
* 343 5
spec 122 337 452
spec 4035 4036 4037
spec 4021 67 4038
+ 143 51
+ 4040 1
= 4041 3992
imp 4042 86
all 4043
imp 4044 86
= 377 4040
imp 4046 86
all 4047
imp 4048 86
+ 4002 51
= 4004 4050
imp 4051 86
all 4052
imp 4053 86
+ 4050 1
= 4055 5
imp 4056 86
all 4057
imp 4058 86
imp 4059 4019
imp 4054 4060
+ 145 51
spec 4035 4062 4037
spec 4061 4036 4063
= 337 4062
= 376 1
imp 4066 4019
spec 107 337 452
spec 4067 4062 4068
* 5 109
+ 51 4070
= 1 4040
= 4040 1
+ 4070 51
* 17 124
+ 4075 1
+ 1 4075
= 4076 4077
spec 15 4070 452
spec 4078 51 4079
+ 1 51
= 4040 4081
= 2476 3024
spec 63 109 452
spec 4083 5 4084
refl 4062
law 4086
subst 4082 145 4070 4085 4087
subst 4073 4074 4071 4080 4088
subst 4072 4062 4071 4089 4087
s 4070
+ 4075 51
= 1 4092
= 4092 1
+ 4070 0
s 4095
+ 4075 0
s 4097
= 4098 173
add0 4070
law 4100
refl 4096
law 4102
subst 4099 4095 4070 4101 4103
addS 4070 0
law 4105
subst 4094 4096 4091 4104 4106
refl 4074
law 4108
subst 4093 4074 4091 4107 4109
= 376 173
refl 337
law 4112
subst 4111 145 4070 4085 4113
subst 4066 4091 4074 4110 4114
subst 4066 4074 4071 4080 4115
subst 4066 4071 4062 4090 4116
mp 4065 4069 4117
mp 4049 4064 4118
+ 143 17
+ 4120 1
= 4121 3992
imp 4122 86
all 4123
imp 4124 86
= 4041 4120
imp 4126 86
all 4127
imp 4128 86
+ 4002 109
= 4055 4130
imp 4131 86
all 4132
imp 4133 86
+ 4130 1
= 4135 5
imp 4136 86
all 4137
imp 4138 86
imp 4139 4059
imp 4134 4140
+ 4022 51
+ 4142 1
= 4143 17
imp 4144 86
all 4145
imp 4146 86
= 4143 5
imp 4148 86
all 4149
imp 4150 86
imp 105 4151
imp 4147 4152
all 4153
+ 145 5
spec 122 4062 452
spec 4154 4155 4156
spec 4141 4036 4157
= 144 143
imp 4159 86
all 4160
imp 4161 86
+ 4002 1
= 4163 4002
imp 4164 86
all 4165
imp 4166 86
+ 4002 5
= 4055 4168
imp 4169 86
all 4170
imp 4171 86
imp 3959 4172
imp 4167 4173
+ 4022 1
= 4175 4022
imp 4176 86
all 4177
imp 4178 86
+ 4022 17
+ 4180 1
+ 4022 5
= 4181 4182
imp 4183 86
all 4184
imp 4185 86
imp 105 4186
imp 4179 4187
all 4188
* 215 222
+ 4190 1
= 4191 109
imp 4192 86
all 4193
imp 4194 86
+ 4190 17
+ 4196 1
= 4197 132
imp 4198 86
all 4199
imp 4200 86
imp 105 4201
imp 4195 4202
all 4203
all 4204
spec 141 145 452
spec 4205 145 4206
spec 4189 51 4207
spec 4174 5 4208
spec 89 145 452
mp 4162 4209 4210
mp 375 4211 452
mp 4129 4158 4212
= 4155 4036
= 4120 1
imp 4215 4139
spec 107 4155 452
spec 4216 4036 4217
+ 5 4070
= 1 3992
= 3992 1
+ 51 109
* 4222 5
+ 51 124
* 4224 17
= 4225 1
+ 555 145
+ 2512 143
= 4228 1
+ 5 145
+ 17 143
= 4231 25
refl 4230
law 4233
subst 4232 145 4070 4085 4234
+ 1 143
= 4228 4236
spec 53 5 452
refl 4227
law 4239
subst 4237 555 5 4238 4240
subst 4229 4230 4219 4235 4241
* 4224 1
+ 52 2476
= 4243 4244
spec 593 109 594
spec 4245 5 4246
subst 4226 4227 4219 4242 4247
= 3992 819
= 353 1
+ 109 51
+ 1 124
= 125 4252
spec 15 109 452
spec 4253 51 4254
+ 124 51
= 1 4256
= 4256 1
+ 109 0
s 4259
+ 124 0
s 4261
= 4262 173
add0 109
law 4264
refl 4260
law 4266
subst 4263 4259 109 4265 4267
addS 109 0
law 4269
subst 4258 4260 343 4268 4270
refl 4251
law 4272
subst 4257 4251 343 4271 4273
subst 4250 4251 4222 4255 4274
refl 4036
law 4276
subst 4249 343 4222 4275 4277
subst 4221 4223 4219 4248 4278
subst 4220 4036 4219 4279 4277
+ 4070 5
spec 4078 5 4079
= 4120 42
refl 4155
law 4284
subst 4283 145 4070 4085 4285
subst 4215 4281 4219 4282 4286
subst 4215 4219 4036 4280 4287
mp 4214 4218 4288
mp 4125 4213 4289
mp 4045 4119 4290
mp 4001 4039 4291
+ 4005 1
= 4293 124
imp 4294 86
all 4295
imp 4296 86
= 4011 472
imp 4298 86
all 4299
imp 4300 86
imp 118 4301
imp 4297 4302
s 219
+ 4304 1
= 4305 222
imp 4306 86
all 4307
imp 4308 86
* 4304 17
+ 4310 1
= 4311 2972
imp 4312 86
all 4313
imp 4314 86
imp 105 4315
imp 4309 4316
all 4317
s 215
+ 4319 1
= 4320 109
imp 4321 86
all 4322
imp 4323 86
* 4319 17
+ 4325 1
= 4326 145
imp 4327 86
all 4328
imp 4329 86
imp 105 4330
imp 4324 4331
all 4332
all 4333
spec 154 343 452
spec 4334 17 4335
spec 4318 5 4336
spec 4303 1 4337
mp 358 4338 452
mp 105 4339 452
mp 3997 4292 4340
intro 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
gen 4347
mp 388 3991 4348
intro 4349
+ 353 17
+ 4351 1
= 4352 132
imp 4353 86
all 4354
imp 4355 86
= 360 4351
imp 4357 86
all 4358
imp 4359 86
+ 222 109
s 4361
+ 4362 1
+ 4005 109
= 4363 4364
imp 4365 86
all 4366
imp 4367 86
+ 4364 1
= 4369 5
imp 4370 86
all 4371
imp 4372 86
= 4363 5
imp 4374 86
all 4375
imp 4376 86
imp 4373 4377
imp 4368 4378
+ 219 124
s 4380
+ 4381 1
= 4382 17
imp 4383 86
all 4384
imp 4385 86
= 4382 5
imp 4387 86
all 4388
imp 4389 86
imp 105 4390
imp 4386 4391
all 4392
+ 343 5
s 132
spec 122 4395 452
spec 4393 4394 4396
spec 4379 25 4397
= 4395 4394
= 359 1
imp 4400 4377
spec 107 4395 452
spec 4401 4394 4402
= 1 4351
s 125
= 354 4405
spec 11 109 452
spec 4406 5 4407
refl 4394
law 4409
subst 4404 4394 4395 4408 4410
mp 4399 4403 4411
mp 4360 4398 4412
= 4369 2495
imp 4414 86
all 4415
imp 4416 86
imp 118 4417
imp 4297 4418
+ 4304 17
+ 4420 1
= 4421 2992
imp 4422 86
all 4423
imp 4424 86
imp 105 4425
imp 4309 4426
all 4427
+ 4319 17
+ 4429 1
= 4430 132
imp 4431 86
all 4432
imp 4433 86
imp 105 4434
imp 4324 4435
all 4436
all 4437
spec 141 343 452
spec 4438 17 4439
spec 4428 5 4440
spec 4419 1 4441
mp 358 4442 452
mp 105 4443 452
mp 4356 4413 4444
intro 4445
intro 4446
gen 4447
gen 4448
gen 4449
gen 4450
mp 370 4350 4451
intro 4452
= 25 109
imp 4454 86
all 4455
imp 4456 86
imp 4457 86
imp 118 86
= 7 109
imp 4460 86
all 4461
imp 4462 86
imp 4459 4463
spec 335 5 452
spec 4464 17 4465
= 338 145
imp 4467 86
all 4468
imp 4469 86
spec 169 67 452
+ 66 1
= 4472 145
imp 4473 86
all 4474
imp 4475 86
* 109 17
= 377 4477
imp 4478 86
all 4479
imp 4480 86
+ 4477 1
= 4482 5
imp 4483 86
all 4484
imp 4485 86
= 377 5
imp 4487 86
all 4488
imp 4489 86
imp 4486 4490
imp 4481 4491
= 4004 17
imp 4493 86
all 4494
imp 4495 86
imp 105 4019
imp 4496 4497
all 4498
s 67
spec 122 4500 452
spec 4499 56 4501
spec 4492 67 4502
mp 342 4503 452
= 110 124
imp 4505 86
all 4506
imp 4507 86
= 4482 472
imp 4509 86
all 4510
imp 4511 86
imp 105 4512
imp 4508 4513
= 125 222
imp 4515 86
all 4516
imp 4517 86
= 144 2972
imp 4519 86
all 4520
imp 4521 86
imp 105 4522
imp 4518 4523
all 4524
= 3211 109
imp 4526 86
all 4527
imp 4528 86
* 222 17
+ 4530 1
= 4531 145
imp 4532 86
all 4533
imp 4534 86
imp 105 4535
imp 4529 4536
all 4537
all 4538
spec 154 5 452
spec 4539 17 4540
spec 4525 1 4541
spec 4514 1 4542
mp 4457 4543 452
spec 89 1 452
mp 89 4544 4545
mp 4476 4504 4546
mp 4470 4471 4547
intro 4548
mp 4458 4466 4549
intro 4550
gen 4551
gen 4552
gen 4553
mp 352 4453 4554
intro 4555
= 1 5
imp 4557 86
spec 195 1 452
spec 194 5 4559
= 8 109
imp 4561 86
all 4562
imp 4563 86
imp 4459 4564
spec 186 5 452
spec 4565 1 4566
mp 180 4567 452
mp 184 4560 4568
= 17 1
imp 4570 118
spec 107 5 452
spec 4571 1 4572
refl 1
law 4574
subst 4557 1 5 452 4575
mp 101 4573 4576
mp 105 452 4577
intro 4578
mp 4558 4569 4579
intro 4580
gen 4581
gen 4582
mp 336 4556 4583
intro 4584
+ 226 1
* 215 109
* 219 17
+ 4587 4588
+ 4589 2972
= 4586 4590
imp 4591 86
+ 4590 1
= 4593 226
imp 4592 4594
imp 4595 86
all 4596
+ 223 1
= 4598 5
imp 4599 86
= 8 223
imp 4600 4601
imp 4602 86
all 4603
imp 4604 86
+ 4588 2972
+ 4606 2476
spec 308 4587 452
spec 4605 4607 4608
v n12
* 4610 4610
+ 4611 273
+ 4612 274
+ 4613 276
+ 278 280
+ 4615 281
+ 4616 283
* 4614 4617
= 272 4618
imp 4619 86
all 4620
imp 4621 86
imp 4622 86
all 4623
imp 4624 86
imp 4625 86
all 4626
imp 4627 86
imp 4628 86
all 4629
imp 4630 86
+ 236 239
* 215 17
+ 4632 4633
+ 4634 1
* 219 109
= 4635 4636
imp 4637 86
+ 4636 1
= 4639 4634
imp 4638 4640
imp 4641 86
all 4642
+ 258 263
* 225 109
+ 4644 4645
+ 4646 1
= 4647 5
imp 4648 86
= 8 4646
imp 4649 4650
imp 4651 86
all 4652
imp 4653 86
* 215 124
+ 4645 4655
+ 4656 3216
spec 308 4657 452
spec 4654 4530 4658
v n13
* 4660 4660
+ 4661 4611
+ 4662 273
+ 4663 274
+ 276 278
+ 4665 280
+ 4666 281
* 4664 4667
= 272 4668
imp 4669 86
all 4670
imp 4671 86
imp 4672 86
all 4673
imp 4674 86
imp 4675 86
all 4676
imp 4677 86
imp 4678 86
all 4679
imp 4680 86
+ 251 248
+ 4682 4190
+ 4683 1
* 221 109
= 4684 4685
imp 4686 86
+ 4685 1
= 4688 4683
imp 4687 4689
imp 4690 86
all 4691
+ 249 1
= 4693 5
imp 4694 86
= 8 249
imp 4695 4696
imp 4697 86
all 4698
imp 4699 86
* 225 17
+ 4685 4190
+ 4702 4022
spec 308 4703 452
spec 4700 4701 4704
v n14
* 4706 4706
+ 4707 4661
+ 4708 4611
+ 4709 273
+ 274 276
+ 4711 278
+ 4712 280
* 4710 4713
= 272 4714
imp 4715 86
all 4716
imp 4717 86
imp 4718 86
all 4719
imp 4720 86
imp 4721 86
all 4722
imp 4723 86
imp 4724 86
all 4725
imp 4726 86
imp 268 86
all 4728
* 4610 222
+ 4730 233
* 221 225
+ 4731 4732
+ 4733 1
= 4734 5
imp 4735 86
= 8 4733
imp 4736 4737
imp 4738 86
all 4739
imp 4740 86
* 218 109
+ 4742 236
* 215 219
+ 4743 4744
spec 308 4745 452
spec 4741 239 4746
v n15
* 4748 4748
+ 4749 4707
+ 4750 4661
+ 4751 4611
* 4752 279
= 272 4753
imp 4754 86
all 4755
imp 4756 86
imp 4757 86
all 4758
imp 4759 86
imp 4760 86
all 4761
imp 4762 86
imp 4763 86
all 4764
imp 4765 86
+ 281 197
+ 4767 198
+ 4768 200
= 4769 4714
imp 4770 86
all 4771
imp 4772 86
imp 4773 86
all 4774
imp 4775 86
imp 4776 86
all 4777
imp 4778 86
spec 4764 109 452
+ 406 198
+ 4781 200
= 4782 4668
imp 4783 86
all 4784
imp 4785 86
imp 4786 86
all 4787
imp 4788 86
spec 4777 17 452
+ 285 269
+ 4791 197
+ 4792 200
= 4793 4618
imp 4794 86
all 4795
imp 4796 86
spec 4787 5 452
spec 4795 1 452
* 4610 225
+ 4800 124
+ 216 220
+ 4802 223
= 4801 4803
imp 4804 86
+ 4803 124
= 4806 4800
imp 4805 4807
* 4610 215
* 214 225
+ 4809 4810
+ 4811 258
+ 4812 109
= 4813 263
imp 4814 86
+ 263 109
= 4816 4812
imp 4815 4817
* 4610 219
* 218 225
+ 4819 4820
+ 4821 246
+ 4822 17
= 4823 245
imp 4824 86
+ 245 17
= 4826 4822
imp 4825 4827
= 4734 234
imp 4829 86
+ 234 1
= 4831 4733
imp 4830 4832
imp 4833 4794
imp 4828 4834
imp 4818 4835
imp 4808 4836
* 4660 221
+ 4838 222
+ 4800 216
+ 4840 220
= 4839 4841
imp 4842 86
+ 4841 222
= 4844 4838
imp 4843 4845
* 4660 225
* 4610 221
+ 4847 4848
+ 4849 233
+ 4850 124
= 4851 234
imp 4852 86
+ 234 124
= 4854 4850
imp 4853 4855
* 4660 215
* 214 221
+ 4857 4858
+ 4859 4820
+ 4860 5
= 4861 4819
imp 4862 86
+ 4819 5
= 4864 4860
imp 4863 4865
* 4660 219
+ 4867 4809
* 218 221
+ 4868 4869
+ 4870 1
= 4871 4810
imp 4872 86
+ 4810 1
= 4874 4870
imp 4873 4875
imp 4876 4783
imp 4866 4877
imp 4856 4878
imp 4846 4879
all 4880
* 4706 218
+ 4882 219
+ 4838 4800
+ 4884 216
= 4883 4885
imp 4886 86
+ 4885 219
= 4888 4882
imp 4887 4889
* 4706 221
* 4660 218
+ 4891 4892
+ 4893 4809
+ 4894 17
= 4895 4810
imp 4896 86
+ 4810 17
= 4898 4894
imp 4897 4899
* 4706 225
* 4610 218
+ 4901 4902
+ 4903 4858
+ 4904 5
= 4905 4857
imp 4906 86
+ 4857 5
= 4908 4904
imp 4907 4909
* 4706 215
+ 4911 4847
* 214 218
+ 4912 4913
+ 4914 1
= 4915 4848
imp 4916 86
+ 4848 1
= 4918 4914
imp 4917 4919
imp 4920 4770
imp 4910 4921
imp 4900 4922
imp 4890 4923
all 4924
all 4925
* 4748 214
+ 4927 109
+ 4882 4838
+ 4929 4800
= 4928 4930
imp 4931 86
+ 4930 109
= 4933 4927
imp 4932 4934
* 4748 218
* 4706 214
+ 4936 4937
+ 4938 4847
+ 4939 17
= 4940 4848
imp 4941 86
+ 4848 17
= 4943 4939
imp 4942 4944
* 4748 221
* 4660 214
+ 4946 4947
+ 4948 4902
+ 4949 5
= 4950 4901
imp 4951 86
+ 4901 5
= 4953 4949
imp 4952 4954
* 4748 225
+ 4956 4891
* 4610 214
+ 4957 4958
+ 4959 1
= 4960 4892
imp 4961 86
+ 4892 1
= 4963 4959
imp 4962 4964
imp 4965 4754
imp 4955 4966
imp 4945 4967
imp 4935 4968
all 4969
all 4970
all 4971
v n16
* 4973 4610
+ 4974 109
+ 4927 4882
* 4660 124
+ 4976 4977
= 4975 4978
imp 4979 86
+ 4978 109
= 4981 4974
imp 4980 4982
* 4973 214
* 4748 4610
+ 4984 4985
* 4706 124
+ 4986 4987
+ 4988 17
= 4989 4892
imp 4990 86
+ 4892 17
= 4992 4988
imp 4991 4993
* 4973 218
* 4706 4610
+ 4995 4996
+ 4997 4947
+ 4998 5
* 4748 124
= 4999 5000
imp 5001 86
+ 5000 5
= 5003 4998
imp 5002 5004
* 4973 124
+ 5006 4936
* 4660 4610
+ 5007 5008
+ 5009 1
= 5010 4937
imp 5011 86
+ 4937 1
= 5013 5009
imp 5012 5014
* 4973 4973
+ 5016 4749
+ 5017 4707
+ 5018 4661
+ 4613 285
* 5019 5020
= 272 5021
imp 5015 5022
imp 5005 5023
imp 4994 5024
imp 4983 5025
all 5026
all 5027
all 5028
all 5029
v n17
* 5031 4660
+ 5032 109
* 4748 222
+ 4974 5034
+ 5035 4987
= 5033 5036
imp 5037 86
+ 5036 109
= 5039 5032
imp 5038 5040
* 5031 4610
* 4973 4660
+ 5042 5043
+ 5044 5000
+ 5045 17
* 4706 222
= 5046 5047
imp 5048 86
+ 5047 17
= 5050 5045
imp 5049 5051
* 5031 222
* 4748 4660
+ 5053 5054
+ 5055 4996
+ 5056 5
= 5057 5006
imp 5058 86
+ 5006 5
= 5060 5056
imp 5059 5061
* 5031 124
* 4973 222
+ 5063 5064
* 4706 4660
+ 5065 5066
+ 5067 1
= 5068 4985
imp 5069 86
+ 4985 1
= 5071 5067
imp 5070 5072
* 5031 5031
+ 5074 5016
+ 5075 4749
+ 5076 4707
+ 4662 283
+ 5078 285
* 5077 5079
= 272 5080
imp 5073 5081
imp 5062 5082
imp 5052 5083
imp 5041 5084
all 5085
all 5086
all 5087
all 5088
all 5089
v n18
* 5091 4706
+ 5092 109
* 5031 219
+ 5094 5064
+ 5095 5000
= 5093 5096
imp 5097 86
+ 5096 109
= 5099 5092
imp 5098 5100
* 5091 219
* 5031 4706
+ 5102 5103
+ 5104 5006
+ 5105 17
= 5106 5034
imp 5107 86
+ 5034 17
= 5109 5105
imp 5108 5110
* 5091 222
* 4973 4706
+ 5112 5113
* 4748 219
+ 5114 5115
+ 5116 5
= 5117 5063
imp 5118 86
+ 5063 5
= 5120 5116
imp 5119 5121
* 5091 124
+ 5123 5053
* 4748 4706
+ 5124 5125
+ 5126 1
* 4973 219
= 5127 5128
imp 5129 86
+ 5128 1
= 5131 5126
imp 5130 5132
* 5091 5091
+ 5134 5074
+ 5135 5016
+ 5136 4749
+ 4707 281
+ 5138 283
+ 5139 285
* 5137 5140
= 272 5141
imp 5133 5142
imp 5122 5143
imp 5111 5144
imp 5101 5145
all 5146
all 5147
all 5148
all 5149
all 5150
all 5151
v n19
* 5153 215
+ 5154 109
+ 5102 5053
+ 5156 5006
= 5155 5157
imp 5158 86
+ 5157 109
= 5160 5154
imp 5159 5161
* 5153 219
* 5091 215
+ 5163 5164
+ 5165 5063
+ 5166 17
= 5167 5064
imp 5168 86
+ 5064 17
= 5170 5166
imp 5169 5171
* 5153 222
* 5031 215
+ 5173 5174
+ 5175 5128
+ 5176 5
= 5177 5123
imp 5178 86
+ 5123 5
= 5180 5176
imp 5179 5181
* 5153 124
+ 5183 5112
* 4973 215
+ 5184 5185
+ 5186 1
= 5187 5094
imp 5188 86
+ 5094 1
= 5190 5186
imp 5189 5191
* 5153 5153
+ 5193 5134
+ 5194 5074
+ 5195 5016
* 5196 286
= 272 5197
imp 5192 5198
imp 5182 5199
imp 5172 5200
imp 5162 5201
all 5202
all 5203
all 5204
all 5205
all 5206
all 5207
all 5208
v n20
* 5210 215
+ 5211 109
+ 5163 5112
+ 5213 226
= 5212 5214
imp 5215 86
+ 5214 109
= 5217 5211
imp 5216 5218
* 5210 219
+ 5220 5154
+ 5221 5123
+ 5222 17
= 5223 239
imp 5224 86
= 242 5222
imp 5225 5226
* 5210 222
+ 5228 5164
+ 5229 248
+ 5230 5
= 5231 5183
imp 5232 86
+ 5183 5
= 5234 5230
imp 5233 5235
* 5210 124
+ 5237 5173
+ 5238 260
+ 5239 1
= 5240 5102
imp 5241 86
+ 5102 1
= 5243 5239
imp 5242 5244
* 5210 5210
+ 5246 5193
+ 5247 5134
+ 5248 278
* 5249 286
= 272 5250
imp 5245 5251
imp 5236 5252
imp 5227 5253
imp 5219 5254
all 5255
all 5256
all 5257
all 5258
all 5259
all 5260
all 5261
all 5262
v n21
* 5264 215
+ 5265 109
+ 5220 223
+ 5267 226
= 5266 5268
imp 5269 86
+ 5268 109
= 5271 5265
imp 5270 5272
* 5264 219
+ 5274 5211
+ 5275 236
+ 5276 17
= 5277 239
imp 5278 86
= 242 5276
imp 5279 5280
* 5264 222
+ 5282 246
+ 5283 248
+ 5284 5
= 5285 5237
imp 5286 86
+ 5237 5
= 5288 5284
imp 5287 5289
* 5264 124
+ 5291 5228
+ 5292 260
+ 5293 1
= 5294 263
imp 5295 86
= 266 5293
imp 5296 5297
* 5264 5264
+ 5299 5246
+ 5300 276
+ 5301 278
* 5302 286
= 272 5303
imp 5298 5304
imp 5290 5305
imp 5281 5306
imp 5273 5307
all 5308
all 5309
all 5310
all 5311
all 5312
all 5313
all 5314
all 5315
all 5316
v n22
* 5318 215
+ 5319 109
= 5320 227
imp 5321 86
= 230 5319
imp 5322 5323
* 5318 219
+ 5325 234
+ 5326 236
+ 5327 17
= 5328 239
imp 5329 86
= 242 5327
imp 5330 5331
* 5318 222
+ 5333 246
+ 5334 248
+ 5335 5
= 5336 251
imp 5337 86
= 254 5335
imp 5338 5339
* 5318 124
+ 5341 258
+ 5342 260
+ 5343 1
= 5344 263
imp 5345 86
= 266 5343
imp 5346 5347
* 5318 5318
+ 5349 274
+ 5350 276
+ 5351 278
* 5352 286
= 272 5353
imp 5348 5354
imp 5340 5355
imp 5332 5356
imp 5324 5357
all 5358
all 5359
all 5360
all 5361
all 5362
all 5363
all 5364
all 5365
all 5366
all 5367
spec 303 214 452
spec 5368 218 5369
spec 5317 221 5370
spec 5263 225 5371
spec 5209 215 5372
spec 5152 219 5373
spec 5090 222 5374
spec 5030 124 5375
spec 4972 109 5376
spec 4926 17 5377
spec 4881 5 5378
spec 4837 1 5379
mp 232 5380 452
mp 244 5381 452
mp 256 5382 452
mp 268 5383 452
mp 288 4799 5384
intro 5385
mp 4797 4798 5386
intro 5387
mp 4789 4790 5388
intro 5389
mp 4779 4780 5390
intro 5391
mp 4766 452 5392
intro 5393
gen 5394
mp 4729 4747 5395
intro 5396
dne 5397
mp 4727 452 5398
intro 5399
gen 5400
mp 4692 4705 5401
intro 5402
dne 5403
mp 4681 452 5404
intro 5405
gen 5406
mp 4643 4659 5407
intro 5408
dne 5409
mp 4631 452 5410
intro 5411
gen 5412
mp 4597 4609 5413
intro 5414
dne 5415
gen 5416
gen 5417
gen 5418
gen 5419
gen 5420
gen 5421
gen 5422
gen 5423
mp 329 4585 5424
intro 5425
imp 112 4454
imp 5427 86
all 5428
imp 5429 86
spec 5428 1 452
intro 452
mp 209 5431 5432
intro 5433
mp 5430 452 5434
intro 5435
gen 5436
mp 183 4568 5437
intro 5438
dne 5439
mp 307 452 5440
intro 5441
mp 102 452 452
intro 5443
dne 5444
intro 5445
mp 209 5431 5446
intro 5447
mp 5430 452 5448
intro 5449
gen 5450
mp 104 452 5451
intro 5452
dne 5453
mp 307 452 5454
intro 5455
mp 180 5442 5456
intro 5457
dne 5458
gen 5459
gen 5460
mp 309 5426 5461
intro 5462
* 216 227
* 201 5464
* 237 239
* 201 5466
+ 5465 5467
* 249 251
* 201 5469
+ 5468 5470
* 261 263
* 201 5472
+ 5471 5473
+ 5474 272
+ 5474 287
= 5475 5476
+ 4792 198
+ 1 5478
+ 1 4618
= 5479 5480
= 5478 4618
imp 5481 5482
+ 1 408
= 5484 13
= 408 5
imp 5485 5486
all 5487
spec 46 272 452
spec 5488 287 5489
spec 5483 5474 5490
* 4800 4803
* 201 5492
* 4812 263
* 201 5494
+ 5493 5495
* 4822 245
* 201 5497
+ 5496 5498
* 4733 234
* 201 5500
+ 5499 5501
+ 5502 5478
= 5503 1
+ 269 5465
+ 197 5467
+ 5505 5506
+ 198 5470
+ 5507 5508
+ 200 5473
+ 5509 5510
+ 285 5493
+ 269 5495
+ 5512 5513
+ 197 5498
+ 5514 5515
+ 198 5501
+ 5516 5517
= 5518 1
* 216 216
* 227 227
+ 5520 5521
* 237 237
* 239 239
+ 5523 5524
+ 5522 5525
* 249 249
* 251 251
+ 5527 5528
+ 5526 5529
* 261 261
* 263 263
+ 5531 5532
+ 5530 5533
* 4800 4800
* 4803 4803
+ 5535 5536
* 4812 4812
+ 5538 5532
+ 5537 5539
* 4822 4822
* 245 245
+ 5541 5542
+ 5540 5543
* 4733 4733
* 234 234
+ 5545 5546
+ 5544 5547
= 5548 1
* 124 278
* 124 5550
* 124 276
* 124 5552
* 124 274
* 124 5554
* 124 273
* 124 5556
* 225 221
* 222 5558
* 124 5559
* 218 214
* 222 5561
* 124 5562
* 225 218
* 219 5564
* 124 5565
* 221 214
* 219 5567
* 124 5568
* 225 214
* 215 5570
* 124 5571
* 221 218
* 215 5573
* 124 5574
* 222 278
* 222 5576
* 222 276
* 222 5578
* 222 274
* 222 5580
* 222 273
* 222 5582
* 219 5570
* 222 5584
* 219 5573
* 222 5586
* 215 5564
* 222 5588
* 215 5567
* 222 5590
* 219 278
* 219 5592
* 219 276
* 219 5594
* 219 274
* 219 5596
* 219 273
* 219 5598
* 215 5558
* 219 5600
* 215 5561
* 219 5602
* 215 278
* 215 5604
* 215 276
* 215 5606
* 215 274
* 215 5608
* 215 273
* 215 5610
+ 5609 5611
+ 5607 5612
+ 5605 5613
+ 5603 5614
+ 5603 5615
+ 5601 5616
+ 5601 5617
+ 5599 5618
+ 5597 5619
+ 5595 5620
+ 5593 5621
+ 5591 5622
+ 5591 5623
+ 5589 5624
+ 5589 5625
+ 5587 5626
+ 5587 5627
+ 5585 5628
+ 5585 5629
+ 5583 5630
+ 5581 5631
+ 5579 5632
+ 5577 5633
+ 5575 5634
+ 5575 5635
+ 5572 5636
+ 5572 5637
+ 5569 5638
+ 5569 5639
+ 5566 5640
+ 5566 5641
+ 5563 5642
+ 5563 5643
+ 5560 5644
+ 5560 5645
+ 5557 5646
+ 5555 5647
+ 5553 5648
+ 5551 5649
+ 5502 4618
= 1 5651
= 5651 1
+ 5603 5603
+ 5601 5654
+ 5601 5655
+ 5591 5656
+ 5591 5657
+ 5589 5658
+ 5589 5659
+ 5587 5660
+ 5587 5661
+ 5585 5662
+ 5585 5663
+ 5575 5664
+ 5575 5665
+ 5572 5666
+ 5572 5667
+ 5569 5668
+ 5569 5669
+ 5566 5670
+ 5566 5671
+ 5563 5672
+ 5563 5673
+ 5560 5674
+ 5560 5675
+ 5599 5614
+ 5597 5677
+ 5595 5678
+ 5593 5679
+ 5583 5680
+ 5581 5681
+ 5579 5682
+ 5577 5683
+ 5557 5684
+ 5555 5685
+ 5553 5686
+ 5551 5687
+ 5676 5688
* 214 4610
* 219 5690
* 222 5691
* 218 4610
* 215 5693
* 222 5694
* 221 4610
* 225 5696
* 222 5697
* 225 5561
* 222 5699
* 215 5696
* 219 5701
* 225 5567
* 219 5703
* 225 5693
* 219 5705
* 225 5573
* 215 5707
* 225 5690
* 215 5709
+ 5710 5710
+ 5708 5711
+ 5708 5712
+ 5706 5713
+ 5706 5714
+ 5704 5715
+ 5704 5716
+ 5603 5717
+ 5603 5718
+ 5702 5719
+ 5702 5720
+ 5700 5721
+ 5700 5722
+ 5698 5723
+ 5698 5724
+ 5695 5725
+ 5695 5726
+ 5591 5727
+ 5591 5728
+ 5692 5729
+ 5692 5730
+ 5587 5731
+ 5587 5732
* 222 4611
* 222 5734
* 219 4611
* 219 5736
* 215 4611
* 215 5738
* 225 276
* 225 5740
* 225 274
* 225 5742
* 225 273
* 225 5744
* 225 4611
* 225 5746
+ 5745 5747
+ 5743 5748
+ 5741 5749
+ 5739 5750
+ 5611 5751
+ 5609 5752
+ 5607 5753
+ 5737 5754
+ 5599 5755
+ 5597 5756
+ 5595 5757
+ 5735 5758
+ 5583 5759
+ 5581 5760
+ 5579 5761
+ 5733 5762
= 5763 1
+ 5557 5645
+ 5555 5765
+ 5553 5766
+ 5551 5767
+ 5560 5768
+ 5710 5750
+ 5710 5770
+ 5708 5771
+ 5708 5772
+ 5739 5773
+ 5611 5774
+ 5609 5775
+ 5607 5776
+ 5706 5777
+ 5706 5778
+ 5704 5779
+ 5704 5780
+ 5603 5781
+ 5603 5782
+ 5702 5783
+ 5702 5784
+ 5737 5785
+ 5599 5786
+ 5597 5787
+ 5595 5788
+ 5700 5789
+ 5700 5790
+ 5698 5791
+ 5698 5792
+ 5695 5793
+ 5695 5794
+ 5591 5795
+ 5591 5796
+ 5692 5797
+ 5692 5798
+ 5587 5799
+ 5735 5800
+ 5583 5801
+ 5581 5802
+ 5579 5803
+ 5587 5804
= 5805 1
+ 5560 5767
+ 5551 5807
+ 5587 5803
+ 5579 5809
+ 5579 1
= 5810 5811
= 5809 1
+ 5560 5766
+ 5553 5814
+ 5587 5802
+ 5581 5816
+ 5581 1
= 5817 5818
= 5816 1
+ 5560 5765
+ 5555 5821
+ 5587 5801
+ 5583 5823
+ 5583 1
= 5824 5825
+ 5735 1
+ 5587 5827
+ 5587 1
+ 5735 5829
= 5828 5830
+ 5603 8
+ 5603 1
+ 5 5833
= 5832 5834
all 5835
spec 34 5560 452
spec 5836 5557 5837
spec 5831 5645 5838
refl 5822
law 5840
subst 5826 5821 5647 5839 5841
+ 5587 5825
+ 5583 5829
= 5843 5844
spec 5836 5555 5837
spec 5845 5765 5846
subst 5820 5822 5648 5842 5847
refl 5815
law 5849
subst 5819 5814 5648 5848 5850
+ 5587 5818
+ 5581 5829
= 5852 5853
spec 5836 5553 5837
spec 5854 5766 5855
subst 5813 5815 5649 5851 5856
refl 5808
law 5858
subst 5812 5807 5649 5857 5859
+ 5587 5811
+ 5579 5829
= 5861 5862
spec 5836 5551 5837
spec 5863 5767 5864
subst 5806 5808 5650 5860 5865
+ 5675 5688
+ 5560 5867
+ 5732 5762
+ 5587 5869
= 5870 5829
= 5869 1
+ 5557 5644
+ 5555 5873
+ 5553 5874
+ 5551 5875
+ 5560 5876
+ 5735 5799
+ 5583 5878
+ 5581 5879
+ 5579 5880
+ 5587 5881
= 5882 1
+ 5560 5875
+ 5551 5884
+ 5587 5880
+ 5579 5886
= 5887 5811
= 5886 1
+ 5560 5874
+ 5553 5890
+ 5587 5879
+ 5581 5892
= 5893 5818
= 5892 1
+ 5560 5873
+ 5555 5896
+ 5587 5878
+ 5583 5898
= 5899 5825
spec 5831 5644 5838
refl 5897
law 5902
subst 5900 5896 5765 5901 5903
spec 5845 5873 5846
subst 5895 5897 5766 5904 5905
refl 5891
law 5907
subst 5894 5890 5766 5906 5908
spec 5854 5874 5855
subst 5889 5891 5767 5909 5910
refl 5885
law 5912
subst 5888 5884 5767 5911 5913
spec 5863 5875 5864
subst 5883 5885 5768 5914 5915
+ 5674 5688
+ 5560 5917
+ 5731 5762
+ 5587 5919
= 5920 5829
= 5919 1
+ 5557 5643
+ 5555 5923
+ 5553 5924
+ 5551 5925
+ 5563 5926
+ 5735 5798
+ 5583 5928
+ 5581 5929
+ 5579 5930
+ 5692 5931
= 5932 1
+ 5563 5925
+ 5551 5934
+ 5692 5930
+ 5579 5936
= 5937 5811
= 5936 1
+ 5563 5924
+ 5553 5940
+ 5692 5929
+ 5581 5942
= 5943 5818
= 5942 1
+ 5563 5923
+ 5555 5946
+ 5692 5928
+ 5583 5948
= 5949 5825
+ 5692 5827
+ 5692 1
+ 5735 5952
= 5951 5953
* 4610 4660
* 215 5955
* 219 5956
+ 5957 8
+ 5957 1
+ 5 5959
= 5958 5960
all 5961
spec 34 5563 452
spec 5962 5557 5963
spec 5954 5643 5964
refl 5947
law 5966
subst 5950 5946 5873 5965 5967
+ 5692 5825
+ 5583 5952
= 5969 5970
spec 5962 5555 5963
spec 5971 5923 5972
subst 5945 5947 5874 5968 5973
refl 5941
law 5975
subst 5944 5940 5874 5974 5976
+ 5692 5818
+ 5581 5952
= 5978 5979
spec 5962 5553 5963
spec 5980 5924 5981
subst 5939 5941 5875 5977 5982
refl 5935
law 5984
subst 5938 5934 5875 5983 5985
+ 5692 5811
+ 5579 5952
= 5987 5988
spec 5962 5551 5963
spec 5989 5925 5990
subst 5933 5935 5876 5986 5991
+ 5673 5688
+ 5563 5993
+ 5730 5762
+ 5692 5995
= 5996 5952
= 5995 1
+ 5557 5642
+ 5555 5999
+ 5553 6000
+ 5551 6001
+ 5563 6002
+ 5735 5797
+ 5583 6004
+ 5581 6005
+ 5579 6006
+ 5692 6007
= 6008 1
+ 5563 6001
+ 5551 6010
+ 5692 6006
+ 5579 6012
= 6013 5811
= 6012 1
+ 5563 6000
+ 5553 6016
+ 5692 6005
+ 5581 6018
= 6019 5818
= 6018 1
+ 5563 5999
+ 5555 6022
+ 5692 6004
+ 5583 6024
= 6025 5825
spec 5954 5642 5964
refl 6023
law 6028
subst 6026 6022 5923 6027 6029
spec 5971 5999 5972
subst 6021 6023 5924 6030 6031
refl 6017
law 6033
subst 6020 6016 5924 6032 6034
spec 5980 6000 5981
subst 6015 6017 5925 6035 6036
refl 6011
law 6038
subst 6014 6010 5925 6037 6039
spec 5989 6001 5990
subst 6009 6011 5926 6040 6041
+ 5672 5688
+ 5563 6043
+ 5729 5762
+ 5692 6045
= 6046 5952
= 6045 1
+ 5557 5641
+ 5555 6049
+ 5553 6050
+ 5551 6051
+ 5566 6052
+ 5735 5796
+ 5583 6054
+ 5581 6055
+ 5579 6056
+ 5591 6057
= 6058 1
+ 5566 6051
+ 5551 6060
+ 5591 6056
+ 5579 6062
= 6063 5811
= 6062 1
+ 5566 6050
+ 5553 6066
+ 5591 6055
+ 5581 6068
= 6069 5818
= 6068 1
+ 5566 6049
+ 5555 6072
+ 5591 6054
+ 5583 6074
= 6075 5825
+ 5591 5827
+ 5591 1
+ 5735 6078
= 6077 6079
+ 5706 8
+ 5706 1
+ 5 6082
= 6081 6083
all 6084
spec 34 5566 452
spec 6085 5557 6086
spec 6080 5641 6087
refl 6073
law 6089
subst 6076 6072 5999 6088 6090
+ 5591 5825
+ 5583 6078
= 6092 6093
spec 6085 5555 6086
spec 6094 6049 6095
subst 6071 6073 6000 6091 6096
refl 6067
law 6098
subst 6070 6066 6000 6097 6099
+ 5591 5818
+ 5581 6078
= 6101 6102
spec 6085 5553 6086
spec 6103 6050 6104
subst 6065 6067 6001 6100 6105
refl 6061
law 6107
subst 6064 6060 6001 6106 6108
+ 5591 5811
+ 5579 6078
= 6110 6111
spec 6085 5551 6086
spec 6112 6051 6113
subst 6059 6061 6002 6109 6114
+ 5671 5688
+ 5566 6116
+ 5728 5762
+ 5591 6118
= 6119 6078
= 6118 1
+ 5557 5640
+ 5555 6122
+ 5553 6123
+ 5551 6124
+ 5566 6125
+ 5735 5795
+ 5583 6127
+ 5581 6128
+ 5579 6129
+ 5591 6130
= 6131 1
+ 5566 6124
+ 5551 6133
+ 5591 6129
+ 5579 6135
= 6136 5811
= 6135 1
+ 5566 6123
+ 5553 6139
+ 5591 6128
+ 5581 6141
= 6142 5818
= 6141 1
+ 5566 6122
+ 5555 6145
+ 5591 6127
+ 5583 6147
= 6148 5825
spec 6080 5640 6087
refl 6146
law 6151
subst 6149 6145 6049 6150 6152
spec 6094 6122 6095
subst 6144 6146 6050 6153 6154
refl 6140
law 6156
subst 6143 6139 6050 6155 6157
spec 6103 6123 6104
subst 6138 6140 6051 6158 6159
refl 6134
law 6161
subst 6137 6133 6051 6160 6162
spec 6112 6124 6113
subst 6132 6134 6052 6163 6164
+ 5670 5688
+ 5566 6166
+ 5727 5762
+ 5591 6168
= 6169 6078
= 6168 1
+ 5557 5639
+ 5555 6172
+ 5553 6173
+ 5551 6174
+ 5569 6175
+ 5735 5794
+ 5583 6177
+ 5581 6178
+ 5579 6179
+ 5695 6180
= 6181 1
+ 5569 6174
+ 5551 6183
+ 5695 6179
+ 5579 6185
= 6186 5811
= 6185 1
+ 5569 6173
+ 5553 6189
+ 5695 6178
+ 5581 6191
= 6192 5818
= 6191 1
+ 5569 6172
+ 5555 6195
+ 5695 6177
+ 5583 6197
= 6198 5825
+ 5695 5827
+ 5695 1
+ 5735 6201
= 6200 6202
* 214 4660
* 225 6204
* 219 6205
+ 6206 8
+ 6206 1
+ 5 6208
= 6207 6209
all 6210
spec 34 5569 452
spec 6211 5557 6212
spec 6203 5639 6213
refl 6196
law 6215
subst 6199 6195 6122 6214 6216
+ 5695 5825
+ 5583 6201
= 6218 6219
spec 6211 5555 6212
spec 6220 6172 6221
subst 6194 6196 6123 6217 6222
refl 6190
law 6224
subst 6193 6189 6123 6223 6225
+ 5695 5818
+ 5581 6201
= 6227 6228
spec 6211 5553 6212
spec 6229 6173 6230
subst 6188 6190 6124 6226 6231
refl 6184
law 6233
subst 6187 6183 6124 6232 6234
+ 5695 5811
+ 5579 6201
= 6236 6237
spec 6211 5551 6212
spec 6238 6174 6239
subst 6182 6184 6125 6235 6240
+ 5669 5688
+ 5569 6242
+ 5726 5762
+ 5695 6244
= 6245 6201
= 6244 1
+ 5557 5638
+ 5555 6248
+ 5553 6249
+ 5551 6250
+ 5569 6251
+ 5735 5793
+ 5583 6253
+ 5581 6254
+ 5579 6255
+ 5695 6256
= 6257 1
+ 5569 6250
+ 5551 6259
+ 5695 6255
+ 5579 6261
= 6262 5811
= 6261 1
+ 5569 6249
+ 5553 6265
+ 5695 6254
+ 5581 6267
= 6268 5818
= 6267 1
+ 5569 6248
+ 5555 6271
+ 5695 6253
+ 5583 6273
= 6274 5825
spec 6203 5638 6213
refl 6272
law 6277
subst 6275 6271 6172 6276 6278
spec 6220 6248 6221
subst 6270 6272 6173 6279 6280
refl 6266
law 6282
subst 6269 6265 6173 6281 6283
spec 6229 6249 6230
subst 6264 6266 6174 6284 6285
refl 6260
law 6287
subst 6263 6259 6174 6286 6288
spec 6238 6250 6239
subst 6258 6260 6175 6289 6290
+ 5668 5688
+ 5569 6292
+ 5725 5762
+ 5695 6294
= 6295 6201
= 6294 1
+ 5557 5637
+ 5555 6298
+ 5553 6299
+ 5551 6300
+ 5572 6301
+ 5735 5792
+ 5583 6303
+ 5581 6304
+ 5579 6305
+ 5698 6306
= 6307 1
+ 5572 6300
+ 5551 6309
+ 5698 6305
+ 5579 6311
= 6312 5811
= 6311 1
+ 5572 6299
+ 5553 6315
+ 5698 6304
+ 5581 6317
= 6318 5818
= 6317 1
+ 5572 6298
+ 5555 6321
+ 5698 6303
+ 5583 6323
= 6324 5825
+ 5698 5827
+ 5698 1
+ 5735 6327
= 6326 6328
* 218 4660
* 221 6330
* 219 6331
+ 6332 8
+ 6332 1
+ 5 6334
= 6333 6335
all 6336
spec 34 5572 452
spec 6337 5557 6338
spec 6329 5637 6339
refl 6322
law 6341
subst 6325 6321 6248 6340 6342
+ 5698 5825
+ 5583 6327
= 6344 6345
spec 6337 5555 6338
spec 6346 6298 6347
subst 6320 6322 6249 6343 6348
refl 6316
law 6350
subst 6319 6315 6249 6349 6351
+ 5698 5818
+ 5581 6327
= 6353 6354
spec 6337 5553 6338
spec 6355 6299 6356
subst 6314 6316 6250 6352 6357
refl 6310
law 6359
subst 6313 6309 6250 6358 6360
+ 5698 5811
+ 5579 6327
= 6362 6363
spec 6337 5551 6338
spec 6364 6300 6365
subst 6308 6310 6251 6361 6366
+ 5667 5688
+ 5572 6368
+ 5724 5762
+ 5698 6370
= 6371 6327
= 6370 1
+ 5557 5636
+ 5555 6374
+ 5553 6375
+ 5551 6376
+ 5572 6377
+ 5735 5791
+ 5583 6379
+ 5581 6380
+ 5579 6381
+ 5698 6382
= 6383 1
+ 5572 6376
+ 5551 6385
+ 5698 6381
+ 5579 6387
= 6388 5811
= 6387 1
+ 5572 6375
+ 5553 6391
+ 5698 6380
+ 5581 6393
= 6394 5818
= 6393 1
+ 5572 6374
+ 5555 6397
+ 5698 6379
+ 5583 6399
= 6400 5825
spec 6329 5636 6339
refl 6398
law 6403
subst 6401 6397 6298 6402 6404
spec 6346 6374 6347
subst 6396 6398 6299 6405 6406
refl 6392
law 6408
subst 6395 6391 6299 6407 6409
spec 6355 6375 6356
subst 6390 6392 6300 6410 6411
refl 6386
law 6413
subst 6389 6385 6300 6412 6414
spec 6364 6376 6365
subst 6384 6386 6301 6415 6416
+ 5666 5688
+ 5572 6418
+ 5723 5762
+ 5698 6420
= 6421 6327
= 6420 1
+ 5557 5635
+ 5555 6424
+ 5553 6425
+ 5551 6426
+ 5575 6427
+ 5735 5790
+ 5583 6429
+ 5581 6430
+ 5579 6431
+ 5700 6432
= 6433 1
+ 5575 6426
+ 5551 6435
+ 5700 6431
+ 5579 6437
= 6438 5811
= 6437 1
+ 5575 6425
+ 5553 6441
+ 5700 6430
+ 5581 6443
= 6444 5818
= 6443 1
+ 5575 6424
+ 5555 6447
+ 5700 6429
+ 5583 6449
= 6450 5825
+ 5700 5827
+ 5700 1
+ 5735 6453
= 6452 6454
* 221 5690
* 219 6456
+ 6457 8
+ 6457 1
+ 5 6459
= 6458 6460
all 6461
spec 34 5575 452
spec 6462 5557 6463
spec 6455 5635 6464
refl 6448
law 6466
subst 6451 6447 6374 6465 6467
+ 5700 5825
+ 5583 6453
= 6469 6470
spec 6462 5555 6463
spec 6471 6424 6472
subst 6446 6448 6375 6468 6473
refl 6442
law 6475
subst 6445 6441 6375 6474 6476
+ 5700 5818
+ 5581 6453
= 6478 6479
spec 6462 5553 6463
spec 6480 6425 6481
subst 6440 6442 6376 6477 6482
refl 6436
law 6484
subst 6439 6435 6376 6483 6485
+ 5700 5811
+ 5579 6453
= 6487 6488
spec 6462 5551 6463
spec 6489 6426 6490
subst 6434 6436 6377 6486 6491
+ 5665 5688
+ 5575 6493
+ 5722 5762
+ 5700 6495
= 6496 6453
= 6495 1
+ 5557 5634
+ 5555 6499
+ 5553 6500
+ 5551 6501
+ 5575 6502
+ 5735 5789
+ 5583 6504
+ 5581 6505
+ 5579 6506
+ 5700 6507
= 6508 1
+ 5575 6501
+ 5551 6510
+ 5700 6506
+ 5579 6512
= 6513 5811
= 6512 1
+ 5575 6500
+ 5553 6516
+ 5700 6505
+ 5581 6518
= 6519 5818
= 6518 1
+ 5575 6499
+ 5555 6522
+ 5700 6504
+ 5583 6524
= 6525 5825
spec 6455 5634 6464
refl 6523
law 6528
subst 6526 6522 6424 6527 6529
spec 6471 6499 6472
subst 6521 6523 6425 6530 6531
refl 6517
law 6533
subst 6520 6516 6425 6532 6534
spec 6480 6500 6481
subst 6515 6517 6426 6535 6536
refl 6511
law 6538
subst 6514 6510 6426 6537 6539
spec 6489 6501 6490
subst 6509 6511 6427 6540 6541
+ 5664 5688
+ 5575 6543
+ 5721 5762
+ 5700 6545
= 6546 6453
= 6545 1
+ 5583 5629
+ 5581 6549
+ 5579 6550
+ 5577 6551
+ 5557 6552
+ 5555 6553
+ 5553 6554
+ 5551 6555
+ 5585 6556
+ 5737 5784
+ 5599 6558
+ 5597 6559
+ 5595 6560
+ 5735 6561
+ 5583 6562
+ 5581 6563
+ 5579 6564
+ 5702 6565
= 6566 1
+ 5585 6555
+ 5551 6568
+ 5702 6564
+ 5579 6570
= 6571 5811
= 6570 1
+ 5585 6554
+ 5553 6574
+ 5702 6563
+ 5581 6576
= 6577 5818
= 6576 1
+ 5585 6553
+ 5555 6580
+ 5702 6562
+ 5583 6582
= 6583 5825
= 6582 1
+ 5585 6552
+ 5557 6586
+ 5702 6561
+ 5735 6588
= 6589 5827
= 6588 1
+ 5585 6551
+ 5577 6592
+ 5702 6560
+ 5595 6594
+ 5595 1
= 6595 6596
= 6594 1
+ 5585 6550
+ 5579 6599
+ 5702 6559
+ 5597 6601
+ 5597 1
= 6602 6603
= 6601 1
+ 5585 6549
+ 5581 6606
+ 5702 6558
+ 5599 6608
+ 5599 1
= 6609 6610
+ 5737 1
+ 5702 6612
+ 5702 1
+ 5737 6614
= 6613 6615
* 225 6330
* 215 6617
+ 6618 8
+ 6618 1
+ 5 6620
= 6619 6621
all 6622
spec 34 5585 452
spec 6623 5583 6624
spec 6616 5629 6625
refl 6607
law 6627
subst 6611 6606 5631 6626 6628
+ 5702 6610
+ 5599 6614
= 6630 6631
spec 6623 5581 6624
spec 6632 6549 6633
subst 6605 6607 5632 6629 6634
refl 6600
law 6636
subst 6604 6599 5632 6635 6637
+ 5702 6603
+ 5597 6614
= 6639 6640
spec 6623 5579 6624
spec 6641 6550 6642
subst 6598 6600 5633 6638 6643
refl 6593
law 6645
subst 6597 6592 5633 6644 6646
+ 5702 6596
+ 5595 6614
= 6648 6649
spec 6623 5577 6624
spec 6650 6551 6651
subst 6591 6593 5634 6647 6652
refl 6587
law 6654
subst 6590 6586 5634 6653 6655
+ 5702 5827
+ 5735 6614
= 6657 6658
spec 6623 5557 6624
spec 6659 6552 6660
subst 6585 6587 6499 6656 6661
refl 6581
law 6663
subst 6584 6580 6499 6662 6664
+ 5702 5825
+ 5583 6614
= 6666 6667
spec 6623 5555 6624
spec 6668 6553 6669
subst 6579 6581 6500 6665 6670
refl 6575
law 6672
subst 6578 6574 6500 6671 6673
+ 5702 5818
+ 5581 6614
= 6675 6676
spec 6623 5553 6624
spec 6677 6554 6678
subst 6573 6575 6501 6674 6679
refl 6569
law 6681
subst 6572 6568 6501 6680 6682
+ 5702 5811
+ 5579 6614
= 6684 6685
spec 6623 5551 6624
spec 6686 6555 6687
subst 6567 6569 6502 6683 6688
+ 5663 5688
+ 5585 6690
+ 5720 5762
+ 5702 6692
= 6693 6614
= 6692 1
+ 5583 5628
+ 5581 6696
+ 5579 6697
+ 5577 6698
+ 5557 6699
+ 5555 6700
+ 5553 6701
+ 5551 6702
+ 5585 6703
+ 5737 5783
+ 5599 6705
+ 5597 6706
+ 5595 6707
+ 5735 6708
+ 5583 6709
+ 5581 6710
+ 5579 6711
+ 5702 6712
= 6713 1
+ 5585 6702
+ 5551 6715
+ 5702 6711
+ 5579 6717
= 6718 5811
= 6717 1
+ 5585 6701
+ 5553 6721
+ 5702 6710
+ 5581 6723
= 6724 5818
= 6723 1
+ 5585 6700
+ 5555 6727
+ 5702 6709
+ 5583 6729
= 6730 5825
= 6729 1
+ 5585 6699
+ 5557 6733
+ 5702 6708
+ 5735 6735
= 6736 5827
= 6735 1
+ 5585 6698
+ 5577 6739
+ 5702 6707
+ 5595 6741
= 6742 6596
= 6741 1
+ 5585 6697
+ 5579 6745
+ 5702 6706
+ 5597 6747
= 6748 6603
= 6747 1
+ 5585 6696
+ 5581 6751
+ 5702 6705
+ 5599 6753
= 6754 6610
spec 6616 5628 6625
refl 6752
law 6757
subst 6755 6751 6549 6756 6758
spec 6632 6696 6633
subst 6750 6752 6550 6759 6760
refl 6746
law 6762
subst 6749 6745 6550 6761 6763
spec 6641 6697 6642
subst 6744 6746 6551 6764 6765
refl 6740
law 6767
subst 6743 6739 6551 6766 6768
spec 6650 6698 6651
subst 6738 6740 6552 6769 6770
refl 6734
law 6772
subst 6737 6733 6552 6771 6773
spec 6659 6699 6660
subst 6732 6734 6553 6774 6775
refl 6728
law 6777
subst 6731 6727 6553 6776 6778
spec 6668 6700 6669
subst 6726 6728 6554 6779 6780
refl 6722
law 6782
subst 6725 6721 6554 6781 6783
spec 6677 6701 6678
subst 6720 6722 6555 6784 6785
refl 6716
law 6787
subst 6719 6715 6555 6786 6788
spec 6686 6702 6687
subst 6714 6716 6556 6789 6790
+ 5662 5688
+ 5585 6792
+ 5719 5762
+ 5702 6794
= 6795 6614
= 6794 1
+ 5583 5627
+ 5581 6798
+ 5579 6799
+ 5577 6800
+ 5557 6801
+ 5555 6802
+ 5553 6803
+ 5551 6804
+ 5587 6805
+ 5737 5782
+ 5599 6807
+ 5597 6808
+ 5595 6809
+ 5735 6810
+ 5583 6811
+ 5581 6812
+ 5579 6813
+ 5603 6814
= 6815 1
+ 5587 6804
+ 5551 6817
+ 5603 6813
+ 5579 6819
= 6820 5811
= 6819 1
+ 5587 6803
+ 5553 6823
+ 5603 6812
+ 5581 6825
= 6826 5818
= 6825 1
+ 5587 6802
+ 5555 6829
+ 5603 6811
+ 5583 6831
= 6832 5825
= 6831 1
+ 5587 6801
+ 5557 6835
+ 5603 6810
+ 5735 6837
= 6838 5827
= 6837 1
+ 5587 6800
+ 5577 6841
+ 5603 6809
+ 5595 6843
= 6844 6596
= 6843 1
+ 5587 6799
+ 5579 6847
+ 5603 6808
+ 5597 6849
= 6850 6603
= 6849 1
+ 5587 6798
+ 5581 6853
+ 5603 6807
+ 5599 6855
= 6856 6610
+ 5603 6612
+ 5737 5833
= 6858 6859
+ 5710 8
+ 5710 1
+ 5 6862
= 6861 6863
all 6864
spec 34 5587 452
spec 6865 5583 6866
spec 6860 5627 6867
refl 6854
law 6869
subst 6857 6853 6696 6868 6870
+ 5603 6610
+ 5599 5833
= 6872 6873
spec 6865 5581 6866
spec 6874 6798 6875
subst 6852 6854 6697 6871 6876
refl 6848
law 6878
subst 6851 6847 6697 6877 6879
+ 5603 6603
+ 5597 5833
= 6881 6882
spec 6865 5579 6866
spec 6883 6799 6884
subst 6846 6848 6698 6880 6885
refl 6842
law 6887
subst 6845 6841 6698 6886 6888
+ 5603 6596
+ 5595 5833
= 6890 6891
spec 6865 5577 6866
spec 6892 6800 6893
subst 6840 6842 6699 6889 6894
refl 6836
law 6896
subst 6839 6835 6699 6895 6897
+ 5603 5827
+ 5735 5833
= 6899 6900
spec 6865 5557 6866
spec 6901 6801 6902
subst 6834 6836 6700 6898 6903
refl 6830
law 6905
subst 6833 6829 6700 6904 6906
+ 5603 5825
+ 5583 5833
= 6908 6909
spec 6865 5555 6866
spec 6910 6802 6911
subst 6828 6830 6701 6907 6912
refl 6824
law 6914
subst 6827 6823 6701 6913 6915
+ 5603 5818
+ 5581 5833
= 6917 6918
spec 6865 5553 6866
spec 6919 6803 6920
subst 6822 6824 6702 6916 6921
refl 6818
law 6923
subst 6821 6817 6702 6922 6924
+ 5603 5811
+ 5579 5833
= 6926 6927
spec 6865 5551 6866
spec 6928 6804 6929
subst 6816 6818 6703 6925 6930
+ 5661 5688
+ 5587 6932
+ 5718 5762
+ 5603 6934
= 6935 5833
= 6934 1
+ 5583 5626
+ 5581 6938
+ 5579 6939
+ 5577 6940
+ 5557 6941
+ 5555 6942
+ 5553 6943
+ 5551 6944
+ 5587 6945
+ 5737 5781
+ 5599 6947
+ 5597 6948
+ 5595 6949
+ 5735 6950
+ 5583 6951
+ 5581 6952
+ 5579 6953
+ 5603 6954
= 6955 1
+ 5587 6944
+ 5551 6957
+ 5603 6953
+ 5579 6959
= 6960 5811
= 6959 1
+ 5587 6943
+ 5553 6963
+ 5603 6952
+ 5581 6965
= 6966 5818
= 6965 1
+ 5587 6942
+ 5555 6969
+ 5603 6951
+ 5583 6971
= 6972 5825
= 6971 1
+ 5587 6941
+ 5557 6975
+ 5603 6950
+ 5735 6977
= 6978 5827
= 6977 1
+ 5587 6940
+ 5577 6981
+ 5603 6949
+ 5595 6983
= 6984 6596
= 6983 1
+ 5587 6939
+ 5579 6987
+ 5603 6948
+ 5597 6989
= 6990 6603
= 6989 1
+ 5587 6938
+ 5581 6993
+ 5603 6947
+ 5599 6995
= 6996 6610
spec 6860 5626 6867
refl 6994
law 6999
subst 6997 6993 6798 6998 7000
spec 6874 6938 6875
subst 6992 6994 6799 7001 7002
refl 6988
law 7004
subst 6991 6987 6799 7003 7005
spec 6883 6939 6884
subst 6986 6988 6800 7006 7007
refl 6982
law 7009
subst 6985 6981 6800 7008 7010
spec 6892 6940 6893
subst 6980 6982 6801 7011 7012
refl 6976
law 7014
subst 6979 6975 6801 7013 7015
spec 6901 6941 6902
subst 6974 6976 6802 7016 7017
refl 6970
law 7019
subst 6973 6969 6802 7018 7020
spec 6910 6942 6911
subst 6968 6970 6803 7021 7022
refl 6964
law 7024
subst 6967 6963 6803 7023 7025
spec 6919 6943 6920
subst 6962 6964 6804 7026 7027
refl 6958
law 7029
subst 6961 6957 6804 7028 7030
spec 6928 6944 6929
subst 6956 6958 6805 7031 7032
+ 5660 5688
+ 5587 7034
+ 5717 5762
+ 5603 7036
= 7037 5833
= 7036 1
+ 5583 5625
+ 5581 7040
+ 5579 7041
+ 5577 7042
+ 5557 7043
+ 5555 7044
+ 5553 7045
+ 5551 7046
+ 5589 7047
+ 5737 5780
+ 5599 7049
+ 5597 7050
+ 5595 7051
+ 5735 7052
+ 5583 7053
+ 5581 7054
+ 5579 7055
+ 5704 7056
= 7057 1
+ 5589 7046
+ 5551 7059
+ 5704 7055
+ 5579 7061
= 7062 5811
= 7061 1
+ 5589 7045
+ 5553 7065
+ 5704 7054
+ 5581 7067
= 7068 5818
= 7067 1
+ 5589 7044
+ 5555 7071
+ 5704 7053
+ 5583 7073
= 7074 5825
= 7073 1
+ 5589 7043
+ 5557 7077
+ 5704 7052
+ 5735 7079
= 7080 5827
= 7079 1
+ 5589 7042
+ 5577 7083
+ 5704 7051
+ 5595 7085
= 7086 6596
= 7085 1
+ 5589 7041
+ 5579 7089
+ 5704 7050
+ 5597 7091
= 7092 6603
= 7091 1
+ 5589 7040
+ 5581 7095
+ 5704 7049
+ 5599 7097
= 7098 6610
+ 5704 6612
+ 5704 1
+ 5737 7101
= 7100 7102
* 221 5693
* 215 7104
+ 7105 8
+ 7105 1
+ 5 7107
= 7106 7108
all 7109
spec 34 5589 452
spec 7110 5583 7111
spec 7103 5625 7112
refl 7096
law 7114
subst 7099 7095 6938 7113 7115
+ 5704 6610
+ 5599 7101
= 7117 7118
spec 7110 5581 7111
spec 7119 7040 7120
subst 7094 7096 6939 7116 7121
refl 7090
law 7123
subst 7093 7089 6939 7122 7124
+ 5704 6603
+ 5597 7101
= 7126 7127
spec 7110 5579 7111
spec 7128 7041 7129
subst 7088 7090 6940 7125 7130
refl 7084
law 7132
subst 7087 7083 6940 7131 7133
+ 5704 6596
+ 5595 7101
= 7135 7136
spec 7110 5577 7111
spec 7137 7042 7138
subst 7082 7084 6941 7134 7139
refl 7078
law 7141
subst 7081 7077 6941 7140 7142
+ 5704 5827
+ 5735 7101
= 7144 7145
spec 7110 5557 7111
spec 7146 7043 7147
subst 7076 7078 6942 7143 7148
refl 7072
law 7150
subst 7075 7071 6942 7149 7151
+ 5704 5825
+ 5583 7101
= 7153 7154
spec 7110 5555 7111
spec 7155 7044 7156
subst 7070 7072 6943 7152 7157
refl 7066
law 7159
subst 7069 7065 6943 7158 7160
+ 5704 5818
+ 5581 7101
= 7162 7163
spec 7110 5553 7111
spec 7164 7045 7165
subst 7064 7066 6944 7161 7166
refl 7060
law 7168
subst 7063 7059 6944 7167 7169
+ 5704 5811
+ 5579 7101
= 7171 7172
spec 7110 5551 7111
spec 7173 7046 7174
subst 7058 7060 6945 7170 7175
+ 5659 5688
+ 5589 7177
+ 5716 5762
+ 5704 7179
= 7180 7101
= 7179 1
+ 5583 5624
+ 5581 7183
+ 5579 7184
+ 5577 7185
+ 5557 7186
+ 5555 7187
+ 5553 7188
+ 5551 7189
+ 5589 7190
+ 5737 5779
+ 5599 7192
+ 5597 7193
+ 5595 7194
+ 5735 7195
+ 5583 7196
+ 5581 7197
+ 5579 7198
+ 5704 7199
= 7200 1
+ 5589 7189
+ 5551 7202
+ 5704 7198
+ 5579 7204
= 7205 5811
= 7204 1
+ 5589 7188
+ 5553 7208
+ 5704 7197
+ 5581 7210
= 7211 5818
= 7210 1
+ 5589 7187
+ 5555 7214
+ 5704 7196
+ 5583 7216
= 7217 5825
= 7216 1
+ 5589 7186
+ 5557 7220
+ 5704 7195
+ 5735 7222
= 7223 5827
= 7222 1
+ 5589 7185
+ 5577 7226
+ 5704 7194
+ 5595 7228
= 7229 6596
= 7228 1
+ 5589 7184
+ 5579 7232
+ 5704 7193
+ 5597 7234
= 7235 6603
= 7234 1
+ 5589 7183
+ 5581 7238
+ 5704 7192
+ 5599 7240
= 7241 6610
spec 7103 5624 7112
refl 7239
law 7244
subst 7242 7238 7040 7243 7245
spec 7119 7183 7120
subst 7237 7239 7041 7246 7247
refl 7233
law 7249
subst 7236 7232 7041 7248 7250
spec 7128 7184 7129
subst 7231 7233 7042 7251 7252
refl 7227
law 7254
subst 7230 7226 7042 7253 7255
spec 7137 7185 7138
subst 7225 7227 7043 7256 7257
refl 7221
law 7259
subst 7224 7220 7043 7258 7260
spec 7146 7186 7147
subst 7219 7221 7044 7261 7262
refl 7215
law 7264
subst 7218 7214 7044 7263 7265
spec 7155 7187 7156
subst 7213 7215 7045 7266 7267
refl 7209
law 7269
subst 7212 7208 7045 7268 7270
spec 7164 7188 7165
subst 7207 7209 7046 7271 7272
refl 7203
law 7274
subst 7206 7202 7046 7273 7275
spec 7173 7189 7174
subst 7201 7203 7047 7276 7277
+ 5658 5688
+ 5589 7279
+ 5715 5762
+ 5704 7281
= 7282 7101
= 7281 1
+ 5583 5623
+ 5581 7285
+ 5579 7286
+ 5577 7287
+ 5557 7288
+ 5555 7289
+ 5553 7290
+ 5551 7291
+ 5591 7292
+ 5737 5778
+ 5599 7294
+ 5597 7295
+ 5595 7296
+ 5735 7297
+ 5583 7298
+ 5581 7299
+ 5579 7300
+ 5706 7301
= 7302 1
+ 5591 7291
+ 5551 7304
+ 5706 7300
+ 5579 7306
= 7307 5811
= 7306 1
+ 5591 7290
+ 5553 7310
+ 5706 7299
+ 5581 7312
= 7313 5818
= 7312 1
+ 5591 7289
+ 5555 7316
+ 5706 7298
+ 5583 7318
= 7319 5825
= 7318 1
+ 5591 7288
+ 5557 7322
+ 5706 7297
+ 5735 7324
= 7325 5827
= 7324 1
+ 5591 7287
+ 5577 7328
+ 5706 7296
+ 5595 7330
= 7331 6596
= 7330 1
+ 5591 7286
+ 5579 7334
+ 5706 7295
+ 5597 7336
= 7337 6603
= 7336 1
+ 5591 7285
+ 5581 7340
+ 5706 7294
+ 5599 7342
= 7343 6610
+ 5706 6612
+ 5737 6082
= 7345 7346
* 221 6204
* 215 7348
+ 7349 8
+ 7349 1
+ 5 7351
= 7350 7352
all 7353
spec 34 5591 452
spec 7354 5583 7355
spec 7347 5623 7356
refl 7341
law 7358
subst 7344 7340 7183 7357 7359
+ 5706 6610
+ 5599 6082
= 7361 7362
spec 7354 5581 7355
spec 7363 7285 7364
subst 7339 7341 7184 7360 7365
refl 7335
law 7367
subst 7338 7334 7184 7366 7368
+ 5706 6603
+ 5597 6082
= 7370 7371
spec 7354 5579 7355
spec 7372 7286 7373
subst 7333 7335 7185 7369 7374
refl 7329
law 7376
subst 7332 7328 7185 7375 7377
+ 5706 6596
+ 5595 6082
= 7379 7380
spec 7354 5577 7355
spec 7381 7287 7382
subst 7327 7329 7186 7378 7383
refl 7323
law 7385
subst 7326 7322 7186 7384 7386
+ 5706 5827
+ 5735 6082
= 7388 7389
spec 7354 5557 7355
spec 7390 7288 7391
subst 7321 7323 7187 7387 7392
refl 7317
law 7394
subst 7320 7316 7187 7393 7395
+ 5706 5825
+ 5583 6082
= 7397 7398
spec 7354 5555 7355
spec 7399 7289 7400
subst 7315 7317 7188 7396 7401
refl 7311
law 7403
subst 7314 7310 7188 7402 7404
+ 5706 5818
+ 5581 6082
= 7406 7407
spec 7354 5553 7355
spec 7408 7290 7409
subst 7309 7311 7189 7405 7410
refl 7305
law 7412
subst 7308 7304 7189 7411 7413
+ 5706 5811
+ 5579 6082
= 7415 7416
spec 7354 5551 7355
spec 7417 7291 7418
subst 7303 7305 7190 7414 7419
+ 5657 5688
+ 5591 7421
+ 5714 5762
+ 5706 7423
= 7424 6082
= 7423 1
+ 5583 5622
+ 5581 7427
+ 5579 7428
+ 5577 7429
+ 5557 7430
+ 5555 7431
+ 5553 7432
+ 5551 7433
+ 5591 7434
+ 5737 5777
+ 5599 7436
+ 5597 7437
+ 5595 7438
+ 5735 7439
+ 5583 7440
+ 5581 7441
+ 5579 7442
+ 5706 7443
= 7444 1
+ 5591 7433
+ 5551 7446
+ 5706 7442
+ 5579 7448
= 7449 5811
= 7448 1
+ 5591 7432
+ 5553 7452
+ 5706 7441
+ 5581 7454
= 7455 5818
= 7454 1
+ 5591 7431
+ 5555 7458
+ 5706 7440
+ 5583 7460
= 7461 5825
= 7460 1
+ 5591 7430
+ 5557 7464
+ 5706 7439
+ 5735 7466
= 7467 5827
= 7466 1
+ 5591 7429
+ 5577 7470
+ 5706 7438
+ 5595 7472
= 7473 6596
= 7472 1
+ 5591 7428
+ 5579 7476
+ 5706 7437
+ 5597 7478
= 7479 6603
= 7478 1
+ 5591 7427
+ 5581 7482
+ 5706 7436
+ 5599 7484
= 7485 6610
spec 7347 5622 7356
refl 7483
law 7488
subst 7486 7482 7285 7487 7489
spec 7363 7427 7364
subst 7481 7483 7286 7490 7491
refl 7477
law 7493
subst 7480 7476 7286 7492 7494
spec 7372 7428 7373
subst 7475 7477 7287 7495 7496
refl 7471
law 7498
subst 7474 7470 7287 7497 7499
spec 7381 7429 7382
subst 7469 7471 7288 7500 7501
refl 7465
law 7503
subst 7468 7464 7288 7502 7504
spec 7390 7430 7391
subst 7463 7465 7289 7505 7506
refl 7459
law 7508
subst 7462 7458 7289 7507 7509
spec 7399 7431 7400
subst 7457 7459 7290 7510 7511
refl 7453
law 7513
subst 7456 7452 7290 7512 7514
spec 7408 7432 7409
subst 7451 7453 7291 7515 7516
refl 7447
law 7518
subst 7450 7446 7291 7517 7519
spec 7417 7433 7418
subst 7445 7447 7292 7520 7521
+ 5656 5688
+ 5591 7523
+ 5713 5762
+ 5706 7525
= 7526 6082
= 7525 1
+ 5599 5617
+ 5597 7529
+ 5595 7530
+ 5593 7531
+ 5583 7532
+ 5581 7533
+ 5579 7534
+ 5577 7535
+ 5557 7536
+ 5555 7537
+ 5553 7538
+ 5551 7539
+ 5601 7540
+ 5739 5772
+ 5611 7542
+ 5609 7543
+ 5607 7544
+ 5737 7545
+ 5599 7546
+ 5597 7547
+ 5595 7548
+ 5735 7549
+ 5583 7550
+ 5581 7551
+ 5579 7552
+ 5708 7553
= 7554 1
+ 5601 7539
+ 5551 7556
+ 5708 7552
+ 5579 7558
= 7559 5811
= 7558 1
+ 5601 7538
+ 5553 7562
+ 5708 7551
+ 5581 7564
= 7565 5818
= 7564 1
+ 5601 7537
+ 5555 7568
+ 5708 7550
+ 5583 7570
= 7571 5825
= 7570 1
+ 5601 7536
+ 5557 7574
+ 5708 7549
+ 5735 7576
= 7577 5827
= 7576 1
+ 5601 7535
+ 5577 7580
+ 5708 7548
+ 5595 7582
= 7583 6596
= 7582 1
+ 5601 7534
+ 5579 7586
+ 5708 7547
+ 5597 7588
= 7589 6603
= 7588 1
+ 5601 7533
+ 5581 7592
+ 5708 7546
+ 5599 7594
= 7595 6610
= 7594 1
+ 5601 7532
+ 5583 7598
+ 5708 7545
+ 5737 7600
= 7601 6612
= 7600 1
+ 5601 7531
+ 5593 7604
+ 5708 7544
+ 5607 7606
+ 5607 1
= 7607 7608
= 7606 1
+ 5601 7530
+ 5595 7611
+ 5708 7543
+ 5609 7613
+ 5609 1
= 7614 7615
= 7613 1
+ 5601 7529
+ 5597 7618
+ 5708 7542
+ 5611 7620
+ 5611 1
= 7621 7622
+ 5739 1
+ 5708 7624
+ 5708 1
+ 5739 7626
= 7625 7627
* 221 5561
* 225 7629
+ 7630 8
+ 7630 1
+ 5 7632
= 7631 7633
all 7634
spec 34 5601 452
spec 7635 5599 7636
spec 7628 5617 7637
refl 7619
law 7639
subst 7623 7618 5619 7638 7640
+ 5708 7622
+ 5611 7626
= 7642 7643
spec 7635 5597 7636
spec 7644 7529 7645
subst 7617 7619 5620 7641 7646
refl 7612
law 7648
subst 7616 7611 5620 7647 7649
+ 5708 7615
+ 5609 7626
= 7651 7652
spec 7635 5595 7636
spec 7653 7530 7654
subst 7610 7612 5621 7650 7655
refl 7605
law 7657
subst 7609 7604 5621 7656 7658
+ 5708 7608
+ 5607 7626
= 7660 7661
spec 7635 5593 7636
spec 7662 7531 7663
subst 7603 7605 5622 7659 7664
refl 7599
law 7666
subst 7602 7598 5622 7665 7667
+ 5708 6612
+ 5737 7626
= 7669 7670
spec 7635 5583 7636
spec 7671 7532 7672
subst 7597 7599 7427 7668 7673
refl 7593
law 7675
subst 7596 7592 7427 7674 7676
+ 5708 6610
+ 5599 7626
= 7678 7679
spec 7635 5581 7636
spec 7680 7533 7681
subst 7591 7593 7428 7677 7682
refl 7587
law 7684
subst 7590 7586 7428 7683 7685
+ 5708 6603
+ 5597 7626
= 7687 7688
spec 7635 5579 7636
spec 7689 7534 7690
subst 7585 7587 7429 7686 7691
refl 7581
law 7693
subst 7584 7580 7429 7692 7694
+ 5708 6596
+ 5595 7626
= 7696 7697
spec 7635 5577 7636
spec 7698 7535 7699
subst 7579 7581 7430 7695 7700
refl 7575
law 7702
subst 7578 7574 7430 7701 7703
+ 5708 5827
+ 5735 7626
= 7705 7706
spec 7635 5557 7636
spec 7707 7536 7708
subst 7573 7575 7431 7704 7709
refl 7569
law 7711
subst 7572 7568 7431 7710 7712
+ 5708 5825
+ 5583 7626
= 7714 7715
spec 7635 5555 7636
spec 7716 7537 7717
subst 7567 7569 7432 7713 7718
refl 7563
law 7720
subst 7566 7562 7432 7719 7721
+ 5708 5818
+ 5581 7626
= 7723 7724
spec 7635 5553 7636
spec 7725 7538 7726
subst 7561 7563 7433 7722 7727
refl 7557
law 7729
subst 7560 7556 7433 7728 7730
+ 5708 5811
+ 5579 7626
= 7732 7733
spec 7635 5551 7636
spec 7734 7539 7735
subst 7555 7557 7434 7731 7736
+ 5655 5688
+ 5601 7738
+ 5712 5762
+ 5708 7740
= 7741 7626
= 7740 1
+ 5599 5616
+ 5597 7744
+ 5595 7745
+ 5593 7746
+ 5583 7747
+ 5581 7748
+ 5579 7749
+ 5577 7750
+ 5557 7751
+ 5555 7752
+ 5553 7753
+ 5551 7754
+ 5601 7755
+ 5739 5771
+ 5611 7757
+ 5609 7758
+ 5607 7759
+ 5737 7760
+ 5599 7761
+ 5597 7762
+ 5595 7763
+ 5735 7764
+ 5583 7765
+ 5581 7766
+ 5579 7767
+ 5708 7768
= 7769 1
+ 5601 7754
+ 5551 7771
+ 5708 7767
+ 5579 7773
= 7774 5811
= 7773 1
+ 5601 7753
+ 5553 7777
+ 5708 7766
+ 5581 7779
= 7780 5818
= 7779 1
+ 5601 7752
+ 5555 7783
+ 5708 7765
+ 5583 7785
= 7786 5825
= 7785 1
+ 5601 7751
+ 5557 7789
+ 5708 7764
+ 5735 7791
= 7792 5827
= 7791 1
+ 5601 7750
+ 5577 7795
+ 5708 7763
+ 5595 7797
= 7798 6596
= 7797 1
+ 5601 7749
+ 5579 7801
+ 5708 7762
+ 5597 7803
= 7804 6603
= 7803 1
+ 5601 7748
+ 5581 7807
+ 5708 7761
+ 5599 7809
= 7810 6610
= 7809 1
+ 5601 7747
+ 5583 7813
+ 5708 7760
+ 5737 7815
= 7816 6612
= 7815 1
+ 5601 7746
+ 5593 7819
+ 5708 7759
+ 5607 7821
= 7822 7608
= 7821 1
+ 5601 7745
+ 5595 7825
+ 5708 7758
+ 5609 7827
= 7828 7615
= 7827 1
+ 5601 7744
+ 5597 7831
+ 5708 7757
+ 5611 7833
= 7834 7622
spec 7628 5616 7637
refl 7832
law 7837
subst 7835 7831 7529 7836 7838
spec 7644 7744 7645
subst 7830 7832 7530 7839 7840
refl 7826
law 7842
subst 7829 7825 7530 7841 7843
spec 7653 7745 7654
subst 7824 7826 7531 7844 7845
refl 7820
law 7847
subst 7823 7819 7531 7846 7848
spec 7662 7746 7663
subst 7818 7820 7532 7849 7850
refl 7814
law 7852
subst 7817 7813 7532 7851 7853
spec 7671 7747 7672
subst 7812 7814 7533 7854 7855
refl 7808
law 7857
subst 7811 7807 7533 7856 7858
spec 7680 7748 7681
subst 7806 7808 7534 7859 7860
refl 7802
law 7862
subst 7805 7801 7534 7861 7863
spec 7689 7749 7690
subst 7800 7802 7535 7864 7865
refl 7796
law 7867
subst 7799 7795 7535 7866 7868
spec 7698 7750 7699
subst 7794 7796 7536 7869 7870
refl 7790
law 7872
subst 7793 7789 7536 7871 7873
spec 7707 7751 7708
subst 7788 7790 7537 7874 7875
refl 7784
law 7877
subst 7787 7783 7537 7876 7878
spec 7716 7752 7717
subst 7782 7784 7538 7879 7880
refl 7778
law 7882
subst 7781 7777 7538 7881 7883
spec 7725 7753 7726
subst 7776 7778 7539 7884 7885
refl 7772
law 7887
subst 7775 7771 7539 7886 7888
spec 7734 7754 7735
subst 7770 7772 7540 7889 7890
+ 5654 5688
+ 5601 7892
+ 5711 5762
+ 5708 7894
= 7895 7626
= 7894 1
+ 5599 5615
+ 5597 7898
+ 5595 7899
+ 5593 7900
+ 5583 7901
+ 5581 7902
+ 5579 7903
+ 5577 7904
+ 5557 7905
+ 5555 7906
+ 5553 7907
+ 5551 7908
+ 5603 7909
+ 5739 5770
+ 5611 7911
+ 5609 7912
+ 5607 7913
+ 5737 7914
+ 5599 7915
+ 5597 7916
+ 5595 7917
+ 5735 7918
+ 5583 7919
+ 5581 7920
+ 5579 7921
+ 5710 7922
= 7923 1
+ 5603 7908
+ 5551 7925
+ 5710 7921
+ 5579 7927
= 7928 5811
= 7927 1
+ 5603 7907
+ 5553 7931
+ 5710 7920
+ 5581 7933
= 7934 5818
= 7933 1
+ 5603 7906
+ 5555 7937
+ 5710 7919
+ 5583 7939
= 7940 5825
= 7939 1
+ 5603 7905
+ 5557 7943
+ 5710 7918
+ 5735 7945
= 7946 5827
= 7945 1
+ 5603 7904
+ 5577 7949
+ 5710 7917
+ 5595 7951
= 7952 6596
= 7951 1
+ 5603 7903
+ 5579 7955
+ 5710 7916
+ 5597 7957
= 7958 6603
= 7957 1
+ 5603 7902
+ 5581 7961
+ 5710 7915
+ 5599 7963
= 7964 6610
= 7963 1
+ 5603 7901
+ 5583 7967
+ 5710 7914
+ 5737 7969
= 7970 6612
= 7969 1
+ 5603 7900
+ 5593 7973
+ 5710 7913
+ 5607 7975
= 7976 7608
= 7975 1
+ 5603 7899
+ 5595 7979
+ 5710 7912
+ 5609 7981
= 7982 7615
= 7981 1
+ 5603 7898
+ 5597 7985
+ 5710 7911
+ 5611 7987
= 7988 7622
+ 5710 7624
+ 5739 6862
= 7990 7991
* 221 5955
* 225 7993
+ 7994 8
+ 7994 1
+ 5 7996
= 7995 7997
all 7998
spec 34 5603 452
spec 7999 5599 8000
spec 7992 5615 8001
refl 7986
law 8003
subst 7989 7985 7744 8002 8004
+ 5710 7622
+ 5611 6862
= 8006 8007
spec 7999 5597 8000
spec 8008 7898 8009
subst 7984 7986 7745 8005 8010
refl 7980
law 8012
subst 7983 7979 7745 8011 8013
+ 5710 7615
+ 5609 6862
= 8015 8016
spec 7999 5595 8000
spec 8017 7899 8018
subst 7978 7980 7746 8014 8019
refl 7974
law 8021
subst 7977 7973 7746 8020 8022
+ 5710 7608
+ 5607 6862
= 8024 8025
spec 7999 5593 8000
spec 8026 7900 8027
subst 7972 7974 7747 8023 8028
refl 7968
law 8030
subst 7971 7967 7747 8029 8031
+ 5710 6612
+ 5737 6862
= 8033 8034
spec 7999 5583 8000
spec 8035 7901 8036
subst 7966 7968 7748 8032 8037
refl 7962
law 8039
subst 7965 7961 7748 8038 8040
+ 5710 6610
+ 5599 6862
= 8042 8043
spec 7999 5581 8000
spec 8044 7902 8045
subst 7960 7962 7749 8041 8046
refl 7956
law 8048
subst 7959 7955 7749 8047 8049
+ 5710 6603
+ 5597 6862
= 8051 8052
spec 7999 5579 8000
spec 8053 7903 8054
subst 7954 7956 7750 8050 8055
refl 7950
law 8057
subst 7953 7949 7750 8056 8058
+ 5710 6596
+ 5595 6862
= 8060 8061
spec 7999 5577 8000
spec 8062 7904 8063
subst 7948 7950 7751 8059 8064
refl 7944
law 8066
subst 7947 7943 7751 8065 8067
+ 5710 5827
+ 5735 6862
= 8069 8070
spec 7999 5557 8000
spec 8071 7905 8072
subst 7942 7944 7752 8068 8073
refl 7938
law 8075
subst 7941 7937 7752 8074 8076
+ 5710 5825
+ 5583 6862
= 8078 8079
spec 7999 5555 8000
spec 8080 7906 8081
subst 7936 7938 7753 8077 8082
refl 7932
law 8084
subst 7935 7931 7753 8083 8085
+ 5710 5818
+ 5581 6862
= 8087 8088
spec 7999 5553 8000
spec 8089 7907 8090
subst 7930 7932 7754 8086 8091
refl 7926
law 8093
subst 7929 7925 7754 8092 8094
+ 5710 5811
+ 5579 6862
= 8096 8097
spec 7999 5551 8000
spec 8098 7908 8099
subst 7924 7926 7755 8095 8100
+ 5603 5688
+ 5603 8102
+ 5710 5762
+ 5710 8104
= 8105 6862
= 8104 1
+ 5603 5687
+ 5551 8108
+ 5710 5761
+ 5579 8110
= 8111 5811
= 8110 1
+ 5603 5686
+ 5553 8114
+ 5710 5760
+ 5581 8116
= 8117 5818
= 8116 1
+ 5603 5685
+ 5555 8120
+ 5710 5759
+ 5583 8122
= 8123 5825
= 8122 1
+ 5603 5684
+ 5557 8126
+ 5710 5758
+ 5735 8128
= 8129 5827
= 8128 1
+ 5603 5683
+ 5577 8132
+ 5710 5757
+ 5595 8134
= 8135 6596
= 8134 1
+ 5603 5682
+ 5579 8138
+ 5710 5756
+ 5597 8140
= 8141 6603
= 8140 1
+ 5603 5681
+ 5581 8144
+ 5710 5755
+ 5599 8146
= 8147 6610
= 8146 1
+ 5603 5680
+ 5583 8150
+ 5710 5754
+ 5737 8152
= 8153 6612
= 8152 1
+ 5603 5679
+ 5593 8156
+ 5710 5753
+ 5607 8158
= 8159 7608
= 8158 1
+ 5603 5678
+ 5595 8162
+ 5710 5752
+ 5609 8164
= 8165 7615
= 8164 1
+ 5603 5677
+ 5597 8168
+ 5710 5751
+ 5611 8170
= 8171 7622
spec 7992 5614 8001
refl 8169
law 8174
subst 8172 8168 7898 8173 8175
spec 8008 5677 8009
subst 8167 8169 7899 8176 8177
refl 8163
law 8179
subst 8166 8162 7899 8178 8180
spec 8017 5678 8018
subst 8161 8163 7900 8181 8182
refl 8157
law 8184
subst 8160 8156 7900 8183 8185
spec 8026 5679 8027
subst 8155 8157 7901 8186 8187
refl 8151
law 8189
subst 8154 8150 7901 8188 8190
spec 8035 5680 8036
subst 8149 8151 7902 8191 8192
refl 8145
law 8194
subst 8148 8144 7902 8193 8195
spec 8044 5681 8045
subst 8143 8145 7903 8196 8197
refl 8139
law 8199
subst 8142 8138 7903 8198 8200
spec 8053 5682 8054
subst 8137 8139 7904 8201 8202
refl 8133
law 8204
subst 8136 8132 7904 8203 8205
spec 8062 5683 8063
subst 8131 8133 7905 8206 8207
refl 8127
law 8209
subst 8130 8126 7905 8208 8210
spec 8071 5684 8072
subst 8125 8127 7906 8211 8212
refl 8121
law 8214
subst 8124 8120 7906 8213 8215
spec 8080 5685 8081
subst 8119 8121 7907 8216 8217
refl 8115
law 8219
subst 8118 8114 7907 8218 8220
spec 8089 5686 8090
subst 8113 8115 7908 8221 8222
refl 8109
law 8224
subst 8112 8108 7908 8223 8225
spec 8098 5687 8099
subst 8107 8109 7909 8226 8227
refl 8103
law 8229
subst 8106 8102 7909 8228 8230
+ 5711 1
+ 5710 6862
= 8232 8233
+ 7994 5
+ 8235 1
= 8236 7995
all 8237
spec 23 5603 452
spec 8238 5603 8239
spec 8234 5688 8240
subst 7897 8103 7910 8231 8241
subst 7897 7910 7755 8101 8242
refl 7893
law 8244
subst 7896 7892 7755 8243 8245
+ 5712 1
+ 5708 8232
= 8247 8248
+ 7630 5
+ 8250 1
= 8251 7631
all 8252
spec 23 5601 452
spec 8253 5654 8254
spec 8249 5688 8255
subst 7743 7893 7756 8246 8256
subst 7743 7756 7540 7891 8257
refl 7739
law 8259
subst 7742 7738 7540 8258 8260
+ 5713 1
+ 5708 8247
= 8262 8263
spec 8253 5655 8254
spec 8264 5688 8265
subst 7528 7739 7541 8261 8266
subst 7528 7541 7434 7737 8267
refl 7524
law 8269
subst 7527 7523 7434 8268 8270
+ 5714 1
+ 5706 8262
= 8272 8273
+ 7349 5
+ 8275 1
= 8276 7350
all 8277
spec 23 5591 452
spec 8278 5656 8279
spec 8274 5688 8280
subst 7426 7524 7435 8271 8281
subst 7426 7435 7292 7522 8282
refl 7422
law 8284
subst 7425 7421 7292 8283 8285
+ 5715 1
+ 5706 8272
= 8287 8288
spec 8278 5657 8279
spec 8289 5688 8290
subst 7284 7422 7293 8286 8291
subst 7284 7293 7190 7420 8292
refl 7280
law 8294
subst 7283 7279 7190 8293 8295
+ 5716 1
+ 5704 8287
= 8297 8298
+ 7105 5
+ 8300 1
= 8301 7106
all 8302
spec 23 5589 452
spec 8303 5658 8304
spec 8299 5688 8305
subst 7182 7280 7191 8296 8306
subst 7182 7191 7047 7278 8307
refl 7178
law 8309
subst 7181 7177 7047 8308 8310
+ 5717 1
+ 5704 8297
= 8312 8313
spec 8303 5659 8304
spec 8314 5688 8315
subst 7039 7178 7048 8311 8316
subst 7039 7048 6945 7176 8317
refl 7035
law 8319
subst 7038 7034 6945 8318 8320
+ 5718 1
+ 5603 8312
= 8322 8323
+ 5710 5
+ 8325 1
= 8326 6861
all 8327
spec 23 5587 452
spec 8328 5660 8329
spec 8324 5688 8330
subst 6937 7035 6946 8321 8331
subst 6937 6946 6805 7033 8332
refl 6933
law 8334
subst 6936 6932 6805 8333 8335
+ 5719 1
+ 5603 8322
= 8337 8338
spec 8328 5661 8329
spec 8339 5688 8340
subst 6797 6933 6806 8336 8341
subst 6797 6806 6703 6931 8342
refl 6793
law 8344
subst 6796 6792 6703 8343 8345
+ 5720 1
+ 5702 8337
= 8347 8348
+ 6618 5
+ 8350 1
= 8351 6619
all 8352
spec 23 5585 452
spec 8353 5662 8354
spec 8349 5688 8355
subst 6695 6793 6704 8346 8356
subst 6695 6704 6556 6791 8357
refl 6691
law 8359
subst 6694 6690 6556 8358 8360
+ 5721 1
+ 5702 8347
= 8362 8363
spec 8353 5663 8354
spec 8364 5688 8365
subst 6548 6691 6557 8361 8366
subst 6548 6557 6502 6689 8367
refl 6544
law 8369
subst 6547 6543 6502 8368 8370
+ 5722 1
+ 5700 8362
= 8372 8373
+ 6457 5
+ 8375 1
= 8376 6458
all 8377
spec 23 5575 452
spec 8378 5664 8379
spec 8374 5688 8380
subst 6498 6544 6503 8371 8381
subst 6498 6503 6427 6542 8382
refl 6494
law 8384
subst 6497 6493 6427 8383 8385
+ 5723 1
+ 5700 8372
= 8387 8388
spec 8378 5665 8379
spec 8389 5688 8390
subst 6423 6494 6428 8386 8391
subst 6423 6428 6377 6492 8392
refl 6419
law 8394
subst 6422 6418 6377 8393 8395
+ 5724 1
+ 5698 8387
= 8397 8398
+ 6332 5
+ 8400 1
= 8401 6333
all 8402
spec 23 5572 452
spec 8403 5666 8404
spec 8399 5688 8405
subst 6373 6419 6378 8396 8406
subst 6373 6378 6301 6417 8407
refl 6369
law 8409
subst 6372 6368 6301 8408 8410
+ 5725 1
+ 5698 8397
= 8412 8413
spec 8403 5667 8404
spec 8414 5688 8415
subst 6297 6369 6302 8411 8416
subst 6297 6302 6251 6367 8417
refl 6293
law 8419
subst 6296 6292 6251 8418 8420
+ 5726 1
+ 5695 8412
= 8422 8423
+ 6206 5
+ 8425 1
= 8426 6207
all 8427
spec 23 5569 452
spec 8428 5668 8429
spec 8424 5688 8430
subst 6247 6293 6252 8421 8431
subst 6247 6252 6175 6291 8432
refl 6243
law 8434
subst 6246 6242 6175 8433 8435
+ 5727 1
+ 5695 8422
= 8437 8438
spec 8428 5669 8429
spec 8439 5688 8440
subst 6171 6243 6176 8436 8441
subst 6171 6176 6125 6241 8442
refl 6167
law 8444
subst 6170 6166 6125 8443 8445
+ 5728 1
+ 5591 8437
= 8447 8448
+ 5706 5
+ 8450 1
= 8451 6081
all 8452
spec 23 5566 452
spec 8453 5670 8454
spec 8449 5688 8455
subst 6121 6167 6126 8446 8456
subst 6121 6126 6052 6165 8457
refl 6117
law 8459
subst 6120 6116 6052 8458 8460
+ 5729 1
+ 5591 8447
= 8462 8463
spec 8453 5671 8454
spec 8464 5688 8465
subst 6048 6117 6053 8461 8466
subst 6048 6053 6002 6115 8467
refl 6044
law 8469
subst 6047 6043 6002 8468 8470
+ 5730 1
+ 5692 8462
= 8472 8473
+ 5957 5
+ 8475 1
= 8476 5958
all 8477
spec 23 5563 452
spec 8478 5672 8479
spec 8474 5688 8480
subst 5998 6044 6003 8471 8481
subst 5998 6003 5926 6042 8482
refl 5994
law 8484
subst 5997 5993 5926 8483 8485
+ 5731 1
+ 5692 8472
= 8487 8488
spec 8478 5673 8479
spec 8489 5688 8490
subst 5922 5994 5927 8486 8491
subst 5922 5927 5876 5992 8492
refl 5918
law 8494
subst 5921 5917 5876 8493 8495
+ 5732 1
+ 5587 8487
= 8497 8498
+ 5603 5
+ 8500 1
= 8501 5832
all 8502
spec 23 5560 452
spec 8503 5674 8504
spec 8499 5688 8505
subst 5872 5918 5877 8496 8506
subst 5872 5877 5768 5916 8507
refl 5868
law 8509
subst 5871 5867 5768 8508 8510
+ 5733 1
+ 5587 8497
= 8512 8513
spec 8503 5675 8504
spec 8514 5688 8515
subst 5764 5868 5769 8511 8516
subst 5764 5769 5650 5866 8517
+ 5676 287
+ 5733 4618
= 8520 8512
= 4618 1
+ 274 273
+ 276 8523
+ 278 8524
+ 281 280
+ 283 8526
+ 285 8527
* 8525 8528
+ 273 4611
+ 274 8530
+ 276 8531
+ 280 278
+ 281 8533
+ 283 8534
* 8532 8535
= 8536 1
+ 5593 5605
+ 5577 8538
+ 5551 8539
+ 5599 5613
+ 5597 8541
+ 5595 8542
+ 5583 8543
+ 5581 8544
+ 5579 8545
+ 5557 8546
+ 5555 8547
+ 5553 8548
+ 8540 8549
+ 5607 5741
+ 5595 8551
+ 5579 8552
+ 5739 5749
+ 5611 8554
+ 5609 8555
+ 5737 8556
+ 5599 8557
+ 5597 8558
+ 5735 8559
+ 5583 8560
+ 5581 8561
+ 8553 8562
= 8563 1
+ 8539 8549
+ 5551 8565
+ 8552 8562
+ 5579 8567
= 8568 5811
= 8567 1
+ 5557 5683
+ 5555 8571
+ 5553 8572
+ 5577 8573
+ 5735 5757
+ 5583 8575
+ 5581 8576
+ 5595 8577
= 8578 1
+ 5577 8572
+ 5553 8580
+ 5595 8576
+ 5581 8582
= 8583 5818
= 8582 1
+ 5577 8571
+ 5555 8586
+ 5595 8575
+ 5583 8588
= 8589 5825
+ 5595 5827
+ 5735 6596
= 8591 8592
+ 5609 8
+ 5 7615
= 8594 8595
all 8596
spec 34 5577 452
spec 8597 5557 8598
spec 8593 5683 8599
refl 8587
law 8601
subst 8590 8586 5685 8600 8602
+ 5595 5825
+ 5583 6596
= 8604 8605
spec 8597 5555 8598
spec 8606 8571 8607
subst 8585 8587 5686 8603 8608
refl 8581
law 8610
subst 8584 8580 5686 8609 8611
+ 5595 5818
+ 5581 6596
= 8613 8614
spec 8597 5553 8598
spec 8615 8572 8616
subst 8579 8581 5687 8612 8617
+ 8538 8549
+ 5577 8619
+ 8551 8562
+ 5595 8621
= 8622 6596
= 8621 1
+ 5583 5679
+ 5581 8625
+ 5579 8626
+ 5557 8627
+ 5555 8628
+ 5553 8629
+ 5593 8630
+ 5737 5753
+ 5599 8632
+ 5597 8633
+ 5735 8634
+ 5583 8635
+ 5581 8636
+ 5607 8637
= 8638 1
+ 5593 8629
+ 5553 8640
+ 5607 8636
+ 5581 8642
= 8643 5818
= 8642 1
+ 5593 8628
+ 5555 8646
+ 5607 8635
+ 5583 8648
= 8649 5825
= 8648 1
+ 5593 8627
+ 5557 8652
+ 5607 8634
+ 5735 8654
= 8655 5827
= 8654 1
+ 5593 8626
+ 5579 8658
+ 5607 8633
+ 5597 8660
= 8661 6603
= 8660 1
+ 5593 8625
+ 5581 8664
+ 5607 8632
+ 5599 8666
= 8667 6610
+ 5607 6612
+ 5737 7608
= 8669 8670
+ 5743 8
+ 5743 1
+ 5 8673
= 8672 8674
all 8675
spec 34 5593 452
spec 8676 5583 8677
spec 8671 5679 8678
refl 8665
law 8680
subst 8668 8664 5681 8679 8681
+ 5607 6610
+ 5599 7608
= 8683 8684
spec 8676 5581 8677
spec 8685 8625 8686
subst 8663 8665 5682 8682 8687
refl 8659
law 8689
subst 8662 8658 5682 8688 8690
+ 5607 6603
+ 5597 7608
= 8692 8693
spec 8676 5579 8677
spec 8694 8626 8695
subst 8657 8659 5683 8691 8696
refl 8653
law 8698
subst 8656 8652 5683 8697 8699
+ 5607 5827
+ 5735 7608
= 8701 8702
spec 8676 5557 8677
spec 8703 8627 8704
subst 8651 8653 8571 8700 8705
refl 8647
law 8707
subst 8650 8646 8571 8706 8708
+ 5607 5825
+ 5583 7608
= 8710 8711
spec 8676 5555 8677
spec 8712 8628 8713
subst 8645 8647 8572 8709 8714
refl 8641
law 8716
subst 8644 8640 8572 8715 8717
+ 5607 5818
+ 5581 7608
= 8719 8720
spec 8676 5553 8677
spec 8721 8629 8722
subst 8639 8641 8573 8718 8723
+ 5605 8549
+ 5593 8725
+ 5741 8562
+ 5607 8727
= 8728 7608
= 8727 1
+ 5605 8548
+ 5553 8731
+ 5741 8561
+ 5581 8733
= 8734 5818
= 8733 1
+ 5605 8547
+ 5555 8737
+ 5741 8560
+ 5583 8739
= 8740 5825
= 8739 1
+ 5605 8546
+ 5557 8743
+ 5741 8559
+ 5735 8745
= 8746 5827
= 8745 1
+ 5605 8545
+ 5579 8749
+ 5741 8558
+ 5597 8751
= 8752 6603
= 8751 1
+ 5605 8544
+ 5581 8755
+ 5741 8557
+ 5599 8757
= 8758 6610
= 8757 1
+ 5605 8543
+ 5583 8761
+ 5741 8556
+ 5737 8763
= 8764 6612
= 8763 1
+ 5605 8542
+ 5595 8767
+ 5741 8555
+ 5609 8769
= 8770 7615
= 8769 1
+ 5605 8541
+ 5597 8773
+ 5741 8554
+ 5611 8775
= 8776 7622
+ 5741 7624
+ 5741 1
+ 5739 8779
= 8778 8780
* 221 274
* 221 8782
+ 8783 8
+ 8783 1
+ 5 8785
= 8784 8786
all 8787
spec 34 5605 452
spec 8788 5599 8789
spec 8781 5613 8790
refl 8774
law 8792
subst 8777 8773 5677 8791 8793
+ 5741 7622
+ 5611 8779
= 8795 8796
spec 8788 5597 8789
spec 8797 8541 8798
subst 8772 8774 5678 8794 8799
refl 8768
law 8801
subst 8771 8767 5678 8800 8802
+ 5741 7615
+ 5609 8779
= 8804 8805
spec 8788 5595 8789
spec 8806 8542 8807
subst 8766 8768 5679 8803 8808
refl 8762
law 8810
subst 8765 8761 5679 8809 8811
+ 5741 6612
+ 5737 8779
= 8813 8814
spec 8788 5583 8789
spec 8815 8543 8816
subst 8760 8762 8625 8812 8817
refl 8756
law 8819
subst 8759 8755 8625 8818 8820
+ 5741 6610
+ 5599 8779
= 8822 8823
spec 8788 5581 8789
spec 8824 8544 8825
subst 8754 8756 8626 8821 8826
refl 8750
law 8828
subst 8753 8749 8626 8827 8829
+ 5741 6603
+ 5597 8779
= 8831 8832
spec 8788 5579 8789
spec 8833 8545 8834
subst 8748 8750 8627 8830 8835
refl 8744
law 8837
subst 8747 8743 8627 8836 8838
+ 5741 5827
+ 5735 8779
= 8840 8841
spec 8788 5557 8789
spec 8842 8546 8843
subst 8742 8744 8628 8839 8844
refl 8738
law 8846
subst 8741 8737 8628 8845 8847
+ 5741 5825
+ 5583 8779
= 8849 8850
spec 8788 5555 8789
spec 8851 8547 8852
subst 8736 8738 8629 8848 8853
refl 8732
law 8855
subst 8735 8731 8629 8854 8856
+ 5741 5818
+ 5581 8779
= 8858 8859
spec 8788 5553 8789
spec 8860 8548 8861
subst 8730 8732 8630 8857 8862
refl 8726
law 8864
subst 8729 8725 8630 8863 8865
+ 8551 1
+ 5607 8779
= 8867 8868
+ 5743 5
+ 8870 1
= 8871 8672
all 8872
spec 23 5593 452
spec 8873 5605 8874
spec 8869 8549 8875
subst 8624 8726 8631 8866 8876
subst 8624 8631 8573 8724 8877
refl 8620
law 8879
subst 8623 8619 8573 8878 8880
+ 8552 1
+ 5595 8867
= 8882 8883
+ 5609 5
+ 8885 1
= 8886 8594
all 8887
spec 23 5577 452
spec 8888 8538 8889
spec 8884 8549 8890
subst 8570 8620 8574 8881 8891
subst 8570 8574 5687 8618 8892
refl 8566
law 8894
subst 8569 8565 5687 8893 8895
+ 8553 1
+ 5579 8882
= 8897 8898
+ 5597 5
+ 8900 1
+ 5597 8
= 8901 8902
all 8903
spec 23 5551 452
spec 8904 8539 8905
spec 8899 8549 8906
subst 8564 8566 5688 8896 8907
* 278 8528
* 8524 8528
+ 8909 8910
* 276 8535
* 8531 8535
+ 8912 8913
= 8914 1
+ 8540 8910
+ 8553 8913
= 8917 8897
= 8913 1
+ 5595 5607
+ 5579 8920
+ 5553 8921
+ 5599 5612
+ 5597 8923
+ 5583 8924
+ 5581 8925
+ 5557 8926
+ 5555 8927
+ 8922 8928
+ 5609 5743
+ 5597 8930
+ 5581 8931
+ 5739 5748
+ 5611 8933
+ 5737 8934
+ 5599 8935
+ 5735 8936
+ 5583 8937
+ 8932 8938
= 8939 1
+ 8921 8928
+ 5553 8941
+ 8931 8938
+ 5581 8943
= 8944 5818
= 8943 1
+ 5557 8545
+ 5555 8947
+ 5579 8948
+ 5735 8558
+ 5583 8950
+ 5597 8951
= 8952 1
+ 5579 8947
+ 5555 8954
+ 5597 8950
+ 5583 8956
= 8957 5825
+ 5597 5827
+ 5735 6603
= 8959 8960
+ 5611 8
+ 5 7622
= 8962 8963
all 8964
spec 34 5579 452
spec 8965 5557 8966
spec 8961 8545 8967
refl 8955
law 8969
subst 8958 8954 8547 8968 8970
+ 5597 5825
+ 5583 6603
= 8972 8973
spec 8965 5555 8966
spec 8974 8947 8975
subst 8953 8955 8548 8971 8976
+ 8920 8928
+ 5579 8978
+ 8930 8938
+ 5597 8980
= 8981 6603
= 8980 1
+ 5583 8542
+ 5581 8984
+ 5557 8985
+ 5555 8986
+ 5595 8987
+ 5737 8555
+ 5599 8989
+ 5735 8990
+ 5583 8991
+ 5609 8992
= 8993 1
+ 5595 8986
+ 5555 8995
+ 5609 8991
+ 5583 8997
= 8998 5825
= 8997 1
+ 5595 8985
+ 5557 9001
+ 5609 8990
+ 5735 9003
= 9004 5827
= 9003 1
+ 5595 8984
+ 5581 9007
+ 5609 8989
+ 5599 9009
= 9010 6610
+ 5609 6612
+ 5737 7615
= 9012 9013
+ 5745 8
+ 5745 1
+ 5 9016
= 9015 9017
all 9018
spec 34 5595 452
spec 9019 5583 9020
spec 9014 8542 9021
refl 9008
law 9023
subst 9011 9007 8544 9022 9024
+ 5609 6610
+ 5599 7615
= 9026 9027
spec 9019 5581 9020
spec 9028 8984 9029
subst 9006 9008 8545 9025 9030
refl 9002
law 9032
subst 9005 9001 8545 9031 9033
+ 5609 5827
+ 5735 7615
= 9035 9036
spec 9019 5557 9020
spec 9037 8985 9038
subst 9000 9002 8947 9034 9039
refl 8996
law 9041
subst 8999 8995 8947 9040 9042
+ 5609 5825
+ 5583 7615
= 9044 9045
spec 9019 5555 9020
spec 9046 8986 9047
subst 8994 8996 8948 9043 9048
+ 5607 8928
+ 5595 9050
+ 5743 8938
+ 5609 9052
= 9053 7615
= 9052 1
+ 5607 8927
+ 5555 9056
+ 5743 8937
+ 5583 9058
= 9059 5825
= 9058 1
+ 5607 8926
+ 5557 9062
+ 5743 8936
+ 5735 9064
= 9065 5827
= 9064 1
+ 5607 8925
+ 5581 9068
+ 5743 8935
+ 5599 9070
= 9071 6610
= 9070 1
+ 5607 8924
+ 5583 9074
+ 5743 8934
+ 5737 9076
= 9077 6612
= 9076 1
+ 5607 8923
+ 5597 9080
+ 5743 8933
+ 5611 9082
= 9083 7622
+ 5743 7624
+ 5739 8673
= 9085 9086
* 221 273
* 221 9088
+ 9089 8
+ 9089 1
+ 5 9091
= 9090 9092
all 9093
spec 34 5607 452
spec 9094 5599 9095
spec 9087 5612 9096
refl 9081
law 9098
subst 9084 9080 8541 9097 9099
+ 5743 7622
+ 5611 8673
= 9101 9102
spec 9094 5597 9095
spec 9103 8923 9104
subst 9079 9081 8542 9100 9105
refl 9075
law 9107
subst 9078 9074 8542 9106 9108
+ 5743 6612
+ 5737 8673
= 9110 9111
spec 9094 5583 9095
spec 9112 8924 9113
subst 9073 9075 8984 9109 9114
refl 9069
law 9116
subst 9072 9068 8984 9115 9117
+ 5743 6610
+ 5599 8673
= 9119 9120
spec 9094 5581 9095
spec 9121 8925 9122
subst 9067 9069 8985 9118 9123
refl 9063
law 9125
subst 9066 9062 8985 9124 9126
+ 5743 5827
+ 5735 8673
= 9128 9129
spec 9094 5557 9095
spec 9130 8926 9131
subst 9061 9063 8986 9127 9132
refl 9057
law 9134
subst 9060 9056 8986 9133 9135
+ 5743 5825
+ 5583 8673
= 9137 9138
spec 9094 5555 9095
spec 9139 8927 9140
subst 9055 9057 8987 9136 9141
refl 9051
law 9143
subst 9054 9050 8987 9142 9144
+ 8930 1
+ 5609 8673
= 9146 9147
+ 5745 5
+ 9149 1
= 9150 9015
all 9151
spec 23 5595 452
spec 9152 5607 9153
spec 9148 8928 9154
subst 8983 9051 8988 9145 9155
subst 8983 8988 8948 9049 9156
refl 8979
law 9158
subst 8982 8978 8948 9157 9159
+ 8931 1
+ 5597 9146
= 9161 9162
+ 5611 5
+ 9164 1
= 9165 8962
all 9166
spec 23 5579 452
spec 9167 8920 9168
spec 9163 8928 9169
subst 8946 8979 8949 9160 9170
subst 8946 8949 8548 8977 9171
refl 8942
law 9173
subst 8945 8941 8548 9172 9174
+ 8932 1
+ 5581 9161
= 9176 9177
+ 5599 5
+ 9179 1
+ 5599 8
= 9180 9181
all 9182
spec 23 5553 452
spec 9183 8921 9184
spec 9178 8928 9185
subst 8940 8942 8549 9175 9186
* 276 8528
* 8523 8528
+ 9188 9189
* 274 8535
* 8530 8535
+ 9191 9192
= 9193 1
+ 8922 9189
+ 8932 9192
= 9196 9176
= 9192 1
+ 5597 5609
+ 5581 9199
+ 5555 9200
+ 5599 5611
+ 5583 9202
+ 5557 9203
+ 9201 9204
+ 5611 5745
+ 5599 9206
+ 5583 9207
+ 5739 5747
+ 5737 9209
+ 5735 9210
+ 9208 9211
= 9212 1
+ 9200 9204
+ 5555 9214
+ 9207 9211
+ 5583 9216
= 9217 5825
= 9216 1
+ 5557 8925
+ 5581 9220
+ 5599 5827
+ 5735 6610
= 9222 9223
+ 5739 8
+ 5 7624
= 9225 9226
all 9227
spec 34 5581 452
spec 9228 5557 9229
spec 9224 8925 9230
+ 9199 9204
+ 5581 9232
+ 9206 9211
+ 5599 9234
= 9235 6610
= 9234 1
+ 5583 8923
+ 5557 9238
+ 5597 9239
+ 5737 8933
+ 5735 9241
+ 5611 9242
= 9243 1
+ 5597 9238
+ 5557 9245
+ 5611 9241
+ 5735 9247
= 9248 5827
+ 5611 6612
+ 5737 7622
= 9250 9251
+ 5747 8
+ 5747 1
+ 5 9254
= 9253 9255
all 9256
spec 34 5597 452
spec 9257 5583 9258
spec 9252 8923 9259
refl 9246
law 9261
subst 9249 9245 8925 9260 9262
+ 5611 5827
+ 5735 7622
= 9264 9265
spec 9257 5557 9258
spec 9266 9238 9267
subst 9244 9246 9220 9263 9268
+ 5609 9204
+ 5597 9270
+ 5745 9211
+ 5611 9272
= 9273 7622
= 9272 1
+ 5609 9203
+ 5557 9276
+ 5745 9210
+ 5735 9278
= 9279 5827
= 9278 1
+ 5609 9202
+ 5583 9282
+ 5745 9209
+ 5737 9284
= 9285 6612
+ 5745 7624
+ 5739 9016
= 9287 9288
* 221 4611
* 221 9290
+ 9291 8
+ 9291 1
+ 5 9293
= 9292 9294
all 9295
spec 34 5609 452
spec 9296 5599 9297
spec 9289 5611 9298
refl 9283
law 9300
subst 9286 9282 8923 9299 9301
+ 5745 6612
+ 5737 9016
= 9303 9304
spec 9296 5583 9297
spec 9305 9202 9306
subst 9281 9283 9238 9302 9307
refl 9277
law 9309
subst 9280 9276 9238 9308 9310
+ 5745 5827
+ 5735 9016
= 9312 9313
spec 9296 5557 9297
spec 9314 9203 9315
subst 9275 9277 9239 9311 9316
refl 9271
law 9318
subst 9274 9270 9239 9317 9319
+ 9206 1
+ 5611 9016
= 9321 9322
+ 5747 5
+ 9324 1
= 9325 9253
all 9326
spec 23 5597 452
spec 9327 5609 9328
spec 9323 9204 9329
subst 9237 9271 9240 9320 9330
subst 9237 9240 9220 9269 9331
refl 9233
law 9333
subst 9236 9232 9220 9332 9334
+ 9207 1
+ 5599 9321
= 9336 9337
+ 5739 5
+ 9339 1
= 9340 9225
all 9341
spec 23 5581 452
spec 9342 9199 9343
spec 9338 9204 9344
subst 9219 9233 9221 9335 9345
subst 9219 9221 8927 9231 9346
refl 9215
law 9348
subst 9218 9214 8927 9347 9349
+ 9208 1
+ 5583 9336
= 9351 9352
+ 5737 5
+ 9354 1
+ 5737 8
= 9355 9356
all 9357
spec 23 5555 452
spec 9358 9200 9359
spec 9353 9204 9360
subst 9213 9215 8928 9350 9361
* 274 8528
* 273 8528
+ 9363 9364
* 273 8535
* 4611 8535
+ 9366 9367
= 9368 1
+ 9201 9364
+ 9208 9367
= 9371 9351
= 9367 1
* 273 285
* 273 8527
+ 9374 9375
* 4611 283
* 4611 8534
+ 9377 9378
= 9379 1
+ 5557 9375
+ 5735 9378
= 9382 5827
= 9378 1
* 273 283
* 273 8526
+ 9385 9386
* 4611 281
* 4611 8533
+ 9388 9389
= 9390 1
+ 5583 9386
+ 5737 9389
= 9393 6612
= 9389 1
* 273 281
* 273 280
+ 9396 9397
* 4611 280
* 4611 278
+ 9399 9400
= 9401 1
+ 5599 9397
+ 5739 9400
= 9404 7624
= 9400 1
* 215 214
* 215 9407
* 214 9408
* 225 4610
* 225 9410
* 4610 9411
= 9412 1
* 214 9407
* 215 9414
* 4610 9410
* 225 9416
* 225 1
= 9417 9418
= 9416 1
* 9407 214
* 9410 1
* 4610 1
* 225 9423
= 9422 9424
* 221 5
* 9426 1
* 221 56
= 9427 9428
all 9429
spec 83 215 452
spec 9430 214 9431
spec 9425 214 9432
* 216 214
* 4800 4610
* 1 4610
= 9435 9436
= 9423 9436
spec 63 214 452
spec 9438 215 9439
refl 9434
law 9441
subst 9437 216 9407 9440 9442
= 1 9435
* 4800 1
* 4610 9418
= 9445 9446
* 4660 5
* 9448 1
* 4660 56
= 9449 9450
all 9451
spec 83 214 452
spec 9452 215 9453
spec 9447 214 9454
subst 9444 9434 9414 9455 9442
subst 9420 9434 9421 9443 9456
subst 9420 9421 5610 9433 9457
refl 9415
law 9459
subst 9419 9414 5610 9458 9460
* 9407 9407
spec 9425 9407 9432
* 216 9407
* 4800 9410
* 1 9410
= 9465 9466
refl 9464
law 9468
subst 9467 216 9407 9440 9469
= 1 9465
spec 9447 9407 9454
subst 9471 9464 9409 9472 9469
subst 9413 9464 9462 9470 9473
subst 9413 9462 9415 9463 9474
subst 9413 9415 5611 9461 9475
* 214 280
* 214 9477
* 4610 278
* 4610 9479
= 9480 9423
= 9479 1
* 215 216
* 225 4800
= 9484 9418
refl 9483
law 9486
subst 9485 216 9407 9440 9487
* 9407 215
spec 9425 215 9432
* 216 215
* 4800 225
* 1 225
= 9492 9493
refl 9491
law 9495
subst 9494 216 9407 9440 9496
= 1 9492
spec 9447 215 9454
subst 9498 9491 9477 9499 9496
subst 9482 9491 9489 9497 9500
subst 9482 9489 9483 9490 9501
subst 9482 9483 9408 9488 9502
refl 9478
law 9504
subst 9481 9477 9408 9503 9505
* 4611 1
* 4610 9423
= 9507 9508
spec 9452 214 9453
spec 9509 280 9510
subst 9406 9478 9409 9506 9511
subst 9406 9409 5611 9476 9512
refl 9403
law 9514
subst 9405 9397 5611 9513 9515
+ 1 9400
= 9401 9517
= 9399 1
* 219 214
* 219 9520
* 214 9521
* 215 4610
* 215 9523
* 4610 9524
= 9525 1
* 214 9520
* 219 9527
* 4610 9523
* 215 9529
= 9530 3306
= 9529 1
* 9520 214
* 9523 1
* 215 9423
= 9534 9535
* 225 5
* 9537 1
* 225 56
= 9538 9539
all 9540
spec 83 219 452
spec 9541 214 9542
spec 9536 214 9543
* 233 214
* 4809 4610
= 9546 9436
spec 9438 219 9439
refl 9545
law 9549
subst 9547 233 9520 9548 9550
= 1 9546
* 4809 1
* 4610 3306
= 9553 9554
spec 9452 219 9453
spec 9555 214 9556
subst 9552 9545 9527 9557 9550
subst 9532 9545 9533 9551 9558
subst 9532 9533 5598 9544 9559
refl 9528
law 9561
subst 9531 9527 5598 9560 9562
* 9520 9520
spec 9536 9520 9543
* 233 9520
* 4809 9523
* 1 9523
= 9567 9568
refl 9566
law 9570
subst 9569 233 9520 9548 9571
= 1 9567
spec 9555 9520 9556
subst 9573 9566 9522 9574 9571
subst 9526 9566 9564 9572 9575
subst 9526 9564 9528 9565 9576
subst 9526 9528 5599 9563 9577
* 214 281
* 214 9579
* 4610 280
* 4610 9581
= 9582 9423
= 9581 1
* 219 233
* 215 4809
= 9586 3306
refl 9585
law 9588
subst 9587 233 9520 9548 9589
* 9520 219
spec 9536 219 9543
* 233 219
* 4809 215
* 1 215
= 9594 9595
refl 9593
law 9597
subst 9596 233 9520 9548 9598
= 1 9594
spec 9555 219 9556
subst 9600 9593 9579 9601 9598
subst 9584 9593 9591 9599 9602
subst 9584 9591 9585 9592 9603
subst 9584 9585 9521 9590 9604
refl 9580
law 9606
subst 9583 9579 9521 9605 9607
spec 9509 281 9510
subst 9519 9580 9522 9608 9609
subst 9519 9522 5599 9578 9610
refl 9398
law 9612
subst 9518 9396 5599 9611 9613
subst 9402 9403 9202 9516 9614
* 4611 1203
+ 9399 9507
= 9616 9617
* 4661 8
* 4661 5
* 4661 1
+ 9620 9621
= 9619 9622
all 9623
spec 71 273 452
spec 9624 281 9625
spec 9618 280 9626
subst 9395 9398 9202 9615 9627
refl 9392
law 9629
subst 9394 9386 9202 9628 9630
+ 1 9389
= 9390 9632
= 9388 1
* 222 214
* 222 9635
* 214 9636
* 219 4610
* 219 9638
* 4610 9639
= 9640 1
* 214 9635
* 222 9642
* 4610 9638
* 219 9644
= 9645 3217
= 9644 1
* 9635 214
* 9638 1
* 219 9423
= 9649 9650
* 3305 1
* 215 56
= 9652 9653
all 9654
spec 83 222 452
spec 9655 214 9656
spec 9651 214 9657
* 245 214
* 4819 4610
= 9660 9436
spec 9438 222 9439
refl 9659
law 9663
subst 9661 245 9635 9662 9664
= 1 9660
* 4819 1
* 4610 3217
= 9667 9668
spec 9452 222 9453
spec 9669 214 9670
subst 9666 9659 9642 9671 9664
subst 9647 9659 9648 9665 9672
subst 9647 9648 5582 9658 9673
refl 9643
law 9675
subst 9646 9642 5582 9674 9676
* 9635 9635
spec 9651 9635 9657
* 245 9635
* 4819 9638
* 1 9638
= 9681 9682
refl 9680
law 9684
subst 9683 245 9635 9662 9685
= 1 9681
spec 9669 9635 9670
subst 9687 9680 9637 9688 9685
subst 9641 9680 9678 9686 9689
subst 9641 9678 9643 9679 9690
subst 9641 9643 5583 9677 9691
* 214 283
* 214 9693
* 4610 281
* 4610 9695
= 9696 9423
= 9695 1
* 222 245
* 219 4819
= 9700 3217
refl 9699
law 9702
subst 9701 245 9635 9662 9703
* 9635 222
spec 9651 222 9657
* 245 222
* 4819 219
= 9708 3357
refl 9707
law 9710
subst 9709 245 9635 9662 9711
= 1 9708
spec 9669 222 9670
subst 9713 9707 9693 9714 9711
subst 9698 9707 9705 9712 9715
subst 9698 9705 9699 9706 9716
subst 9698 9699 9636 9704 9717
refl 9694
law 9719
subst 9697 9693 9636 9718 9720
spec 9509 283 9510
subst 9634 9694 9637 9721 9722
subst 9634 9637 5583 9692 9723
refl 9387
law 9725
subst 9633 9385 5583 9724 9726
subst 9391 9392 9203 9631 9727
* 4611 1110
+ 9388 9507
= 9729 9730
spec 9624 283 9625
spec 9731 8526 9732
subst 9384 9387 9203 9728 9733
refl 9381
law 9735
subst 9383 9375 9203 9734 9736
+ 1 9378
= 9379 9738
= 9377 1
* 124 214
* 124 9741
* 214 9742
* 222 4610
* 222 9744
* 4610 9745
= 9746 1
* 214 9741
* 124 9748
* 4610 9744
* 222 9750
= 9751 2973
= 9750 1
* 9741 214
* 9744 1
* 222 9423
= 9755 9756
* 3216 1
* 219 56
= 9758 9759
all 9760
spec 83 124 452
spec 9761 214 9762
spec 9757 214 9763
* 257 214
* 4730 4610
= 9766 9436
spec 9438 124 9439
refl 9765
law 9769
subst 9767 257 9741 9768 9770
= 1 9766
* 4730 1
* 4610 2973
= 9773 9774
spec 9452 124 9453
spec 9775 214 9776
subst 9772 9765 9748 9777 9770
subst 9753 9765 9754 9771 9778
subst 9753 9754 5556 9764 9779
refl 9749
law 9781
subst 9752 9748 5556 9780 9782
* 9741 9741
spec 9757 9741 9763
* 257 9741
* 4730 9744
* 1 9744
= 9787 9788
refl 9786
law 9790
subst 9789 257 9741 9768 9791
= 1 9787
spec 9775 9741 9776
subst 9793 9786 9743 9794 9791
subst 9747 9786 9784 9792 9795
subst 9747 9784 9749 9785 9796
subst 9747 9749 5557 9783 9797
* 214 285
* 214 9799
* 4610 283
* 4610 9801
= 9802 9423
= 9801 1
* 124 257
* 222 4730
= 9806 2973
refl 9805
law 9808
subst 9807 257 9741 9768 9809
* 9741 124
spec 9757 124 9763
* 257 124
* 4730 222
= 9814 3268
refl 9813
law 9816
subst 9815 257 9741 9768 9817
= 1 9814
spec 9775 124 9776
subst 9819 9813 9799 9820 9817
subst 9804 9813 9811 9818 9821
subst 9804 9811 9805 9812 9822
subst 9804 9805 9742 9810 9823
refl 9800
law 9825
subst 9803 9799 9742 9824 9826
spec 9509 285 9510
subst 9740 9800 9743 9827 9828
subst 9740 9743 5557 9798 9829
refl 9376
law 9831
subst 9739 9374 5557 9830 9832
subst 9380 9381 9204 9737 9833
* 4611 1039
+ 9377 9507
= 9835 9836
spec 9624 285 9625
spec 9837 8527 9838
subst 9373 9376 9204 9834 9839
refl 9370
law 9841
subst 9372 9364 9204 9840 9842
+ 1 9367
= 9368 9844
= 9366 1
* 274 285
* 274 8527
+ 9847 9848
* 273 8534
+ 9385 9850
= 9851 1
+ 5555 9848
+ 5583 9850
= 9854 5825
= 9850 1
* 274 283
* 274 8526
+ 9857 9858
* 273 8533
+ 9396 9860
= 9861 1
+ 5581 9858
+ 5599 9860
= 9864 6610
= 9860 1
* 274 281
* 274 280
+ 9867 9868
* 273 278
+ 9397 9870
= 9871 1
+ 5597 9868
+ 5611 9870
= 9874 7622
= 9870 1
* 215 218
* 215 9877
* 218 9878
* 225 5570
* 214 9880
= 9881 1
* 218 9877
* 215 9883
* 214 5570
* 225 9885
= 9886 9418
= 9885 1
* 9877 218
* 5570 1
* 214 1
* 225 9891
= 9890 9892
spec 9430 218 9431
spec 9893 218 9894
* 234 218
* 4810 214
* 1 214
= 9897 9898
= 9891 9898
spec 63 218 452
spec 9900 215 9901
refl 9896
law 9903
subst 9899 234 9877 9902 9904
= 1 9897
* 4810 1
* 214 9418
= 9907 9908
* 4610 5
* 9910 1
* 4610 56
= 9911 9912
all 9913
spec 83 218 452
spec 9914 215 9915
spec 9909 218 9916
subst 9906 9896 9883 9917 9904
subst 9888 9896 9889 9905 9918
subst 9888 9889 5608 9895 9919
refl 9884
law 9921
subst 9887 9883 5608 9920 9922
* 9877 9877
spec 9893 9877 9894
* 234 9877
* 4810 5570
* 1 5570
= 9927 9928
refl 9926
law 9930
subst 9929 234 9877 9902 9931
= 1 9927
spec 9909 9877 9916
subst 9933 9926 9879 9934 9931
subst 9882 9926 9924 9932 9935
subst 9882 9924 9884 9925 9936
subst 9882 9884 5609 9923 9937
* 218 280
* 218 9939
* 214 278
* 214 9941
= 9942 9891
= 9941 1
* 215 234
* 225 4810
= 9946 9418
refl 9945
law 9948
subst 9947 234 9877 9902 9949
* 9877 215
spec 9893 215 9894
* 234 215
* 4810 225
= 9954 9493
refl 9953
law 9956
subst 9955 234 9877 9902 9957
= 1 9954
spec 9909 215 9916
subst 9959 9953 9939 9960 9957
subst 9944 9953 9951 9958 9961
subst 9944 9951 9945 9952 9962
subst 9944 9945 9878 9950 9963
refl 9940
law 9965
subst 9943 9939 9878 9964 9966
* 273 1
* 214 9891
= 9968 9969
spec 9914 218 9915
spec 9970 280 9971
subst 9876 9940 9879 9967 9972
subst 9876 9879 5609 9938 9973
refl 9873
law 9975
subst 9875 9868 5609 9974 9976
+ 1 9870
= 9871 9978
= 9397 1
* 219 218
* 219 9981
* 218 9982
= 9409 1
* 218 9981
* 219 9985
= 9415 3306
= 9414 1
* 9981 218
* 9407 1
* 215 9891
= 9990 9991
spec 9541 218 9542
spec 9992 218 9993
* 220 218
= 9434 9898
spec 9900 219 9901
refl 9995
law 9998
subst 9996 220 9981 9997 9999
= 1 9434
* 216 1
* 214 3306
= 10002 10003
spec 9914 219 9915
spec 10004 218 10005
subst 10001 9995 9985 10006 9999
subst 9988 9995 9989 10000 10007
subst 9988 9989 5596 9994 10008
refl 9986
law 10010
subst 9987 9985 5596 10009 10011
* 9981 9981
spec 9992 9981 9993
* 220 9981
* 1 9407
= 9464 10016
refl 10015
law 10018
subst 10017 220 9981 9997 10019
= 1 9464
spec 10004 9981 10005
subst 10021 10015 9983 10022 10019
subst 9984 10015 10013 10020 10023
subst 9984 10013 9986 10014 10024
subst 9984 9986 5597 10012 10025
* 218 281
* 218 10027
= 9478 9891
= 9477 1
* 219 220
= 9483 3306
refl 10031
law 10033
subst 10032 220 9981 9997 10034
* 9981 219
spec 9992 219 9993
* 220 219
= 9491 9595
refl 10038
law 10040
subst 10039 220 9981 9997 10041
= 1 9491
spec 10004 219 10005
subst 10043 10038 10027 10044 10041
subst 10030 10038 10036 10042 10045
subst 10030 10036 10031 10037 10046
subst 10030 10031 9982 10035 10047
refl 10028
law 10049
subst 10029 10027 9982 10048 10050
spec 9970 281 9971
subst 9980 10028 9983 10051 10052
subst 9980 9983 5597 10026 10053
refl 9869
law 10055
subst 9979 9867 5597 10054 10056
subst 9872 9873 9199 9977 10057
* 273 1203
+ 9397 9968
= 10059 10060
* 4611 8
* 4611 5
+ 10063 9507
= 10062 10064
all 10065
spec 71 274 452
spec 10066 281 10067
spec 10061 280 10068
subst 9866 9869 9199 10058 10069
refl 9863
law 10071
subst 9865 9858 9199 10070 10072
+ 1 9860
= 9861 10074
= 9396 1
* 222 218
* 222 10077
* 218 10078
= 9522 1
* 218 10077
* 222 10081
= 9528 3217
= 9527 1
* 10077 218
* 9520 1
* 219 9891
= 10086 10087
spec 9655 218 9656
spec 10088 218 10089
* 258 218
= 9545 9898
spec 9900 222 9901
refl 10091
law 10094
subst 10092 258 10077 10093 10095
= 1 9545
* 233 1
* 214 3217
= 10098 10099
spec 9914 222 9915
spec 10100 218 10101
subst 10097 10091 10081 10102 10095
subst 10084 10091 10085 10096 10103
subst 10084 10085 5580 10090 10104
refl 10082
law 10106
subst 10083 10081 5580 10105 10107
* 10077 10077
spec 10088 10077 10089
* 258 10077
* 1 9520
= 9566 10112
refl 10111
law 10114
subst 10113 258 10077 10093 10115
= 1 9566
spec 10100 10077 10101
subst 10117 10111 10079 10118 10115
subst 10080 10111 10109 10116 10119
subst 10080 10109 10082 10110 10120
subst 10080 10082 5581 10108 10121
* 218 283
* 218 10123
= 9580 9891
= 9579 1
* 222 258
= 9585 3217
refl 10127
law 10129
subst 10128 258 10077 10093 10130
* 10077 222
spec 10088 222 10089
* 258 222
= 9593 3357
refl 10134
law 10136
subst 10135 258 10077 10093 10137
= 1 9593
spec 10100 222 10101
subst 10139 10134 10123 10140 10137
subst 10126 10134 10132 10138 10141
subst 10126 10132 10127 10133 10142
subst 10126 10127 10078 10131 10143
refl 10124
law 10145
subst 10125 10123 10078 10144 10146
spec 9970 283 9971
subst 10076 10124 10079 10147 10148
subst 10076 10079 5581 10122 10149
refl 9859
law 10151
subst 10075 9857 5581 10150 10152
subst 9862 9863 9200 10073 10153
* 273 1110
+ 9396 9968
= 10155 10156
spec 10066 283 10067
spec 10157 8526 10158
subst 9856 9859 9200 10154 10159
refl 9853
law 10161
subst 9855 9848 9200 10160 10162
+ 1 9850
= 9851 10164
= 9385 1
* 124 218
* 124 10167
* 218 10168
= 9637 1
* 218 10167
* 124 10171
= 9643 2973
= 9642 1
* 10167 218
* 9635 1
* 222 9891
= 10176 10177
spec 9761 218 9762
spec 10178 218 10179
* 251 218
= 9659 9898
spec 9900 124 9901
refl 10181
law 10184
subst 10182 251 10167 10183 10185
= 1 9659
* 245 1
* 214 2973
= 10188 10189
spec 9914 124 9915
spec 10190 218 10191
subst 10187 10181 10171 10192 10185
subst 10174 10181 10175 10186 10193
subst 10174 10175 5554 10180 10194
refl 10172
law 10196
subst 10173 10171 5554 10195 10197
* 10167 10167
spec 10178 10167 10179
* 251 10167
* 1 9635
= 9680 10202
refl 10201
law 10204
subst 10203 251 10167 10183 10205
= 1 9680
spec 10190 10167 10191
subst 10207 10201 10169 10208 10205
subst 10170 10201 10199 10206 10209
subst 10170 10199 10172 10200 10210
subst 10170 10172 5555 10198 10211
* 218 285
* 218 10213
= 9694 9891
= 9693 1
* 124 251
= 9699 2973
refl 10217
law 10219
subst 10218 251 10167 10183 10220
* 10167 124
spec 10178 124 10179
* 251 124
= 9707 3268
refl 10224
law 10226
subst 10225 251 10167 10183 10227
= 1 9707
spec 10190 124 10191
subst 10229 10224 10213 10230 10227
subst 10216 10224 10222 10228 10231
subst 10216 10222 10217 10223 10232
subst 10216 10217 10168 10221 10233
refl 10214
law 10235
subst 10215 10213 10168 10234 10236
spec 9970 285 9971
subst 10166 10214 10169 10237 10238
subst 10166 10169 5555 10212 10239
refl 9849
law 10241
subst 10165 9847 5555 10240 10242
subst 9852 9853 9201 10163 10243
* 273 1039
+ 9385 9968
= 10245 10246
spec 10066 285 10067
spec 10247 8527 10248
subst 9846 9849 9201 10244 10249
refl 9365
law 10251
subst 9845 9363 9201 10250 10252
subst 9369 9370 9205 9843 10253
* 8530 1
+ 9968 9507
= 10255 10256
+ 4611 5
* 10258 1
+ 9507 56
= 10259 10260
all 10261
spec 77 274 452
spec 10262 273 10263
spec 10257 8528 10264
subst 9198 9365 9205 10254 10265
subst 9198 9205 8928 9362 10266
refl 9195
law 10268
subst 9197 9189 8928 10267 10269
+ 1 9192
= 9193 10271
= 9191 1
* 276 285
* 276 8527
+ 10274 10275
* 274 8534
+ 9857 10277
= 10278 1
+ 5553 10275
+ 5581 10277
= 10281 5818
= 10277 1
* 276 283
* 276 8526
+ 10284 10285
* 274 8533
+ 9867 10287
= 10288 1
+ 5579 10285
+ 5597 10287
= 10291 6603
= 10287 1
* 276 281
* 276 280
+ 10294 10295
* 274 278
+ 9868 10297
= 10298 1
+ 5595 10295
+ 5609 10297
= 10301 7615
= 10297 1
* 215 221
* 215 10304
* 221 10305
* 225 5564
* 218 10307
= 10308 1
* 221 10304
* 215 10310
* 218 5564
* 225 10312
= 10313 9418
= 10312 1
* 10304 221
* 5564 1
* 218 1
* 225 10318
= 10317 10319
spec 9430 221 9431
spec 10320 221 10321
* 246 221
* 4820 218
* 1 218
= 10324 10325
= 10318 10325
spec 63 221 452
spec 10327 215 10328
refl 10323
law 10330
subst 10326 246 10304 10329 10331
= 1 10324
* 4820 1
* 218 9418
= 10334 10335
* 214 5
* 10337 1
* 214 56
= 10338 10339
all 10340
spec 83 221 452
spec 10341 215 10342
spec 10336 221 10343
subst 10333 10323 10310 10344 10331
subst 10315 10323 10316 10332 10345
subst 10315 10316 5606 10322 10346
refl 10311
law 10348
subst 10314 10310 5606 10347 10349
* 10304 10304
spec 10320 10304 10321
* 246 10304
* 4820 5564
* 1 5564
= 10354 10355
refl 10353
law 10357
subst 10356 246 10304 10329 10358
= 1 10354
spec 10336 10304 10343
subst 10360 10353 10306 10361 10358
subst 10309 10353 10351 10359 10362
subst 10309 10351 10311 10352 10363
subst 10309 10311 5607 10350 10364
* 221 280
* 221 10366
* 218 278
* 218 10368
= 10369 10318
= 10368 1
* 215 246
* 225 4820
= 10373 9418
refl 10372
law 10375
subst 10374 246 10304 10329 10376
* 10304 215
spec 10320 215 10321
* 246 215
* 4820 225
= 10381 9493
refl 10380
law 10383
subst 10382 246 10304 10329 10384
= 1 10381
spec 10336 215 10343
subst 10386 10380 10366 10387 10384
subst 10371 10380 10378 10385 10388
subst 10371 10378 10372 10379 10389
subst 10371 10372 10305 10377 10390
refl 10367
law 10392
subst 10370 10366 10305 10391 10393
* 274 1
* 218 10318
= 10395 10396
spec 10341 221 10342
spec 10397 280 10398
subst 10303 10367 10306 10394 10399
subst 10303 10306 5607 10365 10400
refl 10300
law 10402
subst 10302 10295 5607 10401 10403
+ 1 10297
= 10298 10405
= 9868 1
* 219 221
* 219 10408
* 221 10409
= 9879 1
* 221 10408
* 219 10412
= 9884 3306
= 9883 1
* 10408 221
* 9877 1
* 215 10318
= 10417 10418
spec 9541 221 9542
spec 10419 221 10420
* 263 221
= 9896 10325
spec 10327 219 10328
refl 10422
law 10425
subst 10423 263 10408 10424 10426
= 1 9896
* 234 1
* 218 3306
= 10429 10430
spec 10341 219 10342
spec 10431 221 10432
subst 10428 10422 10412 10433 10426
subst 10415 10422 10416 10427 10434
subst 10415 10416 5594 10421 10435
refl 10413
law 10437
subst 10414 10412 5594 10436 10438
* 10408 10408
spec 10419 10408 10420
* 263 10408
* 1 9877
= 9926 10443
refl 10442
law 10445
subst 10444 263 10408 10424 10446
= 1 9926
spec 10431 10408 10432
subst 10448 10442 10410 10449 10446
subst 10411 10442 10440 10447 10450
subst 10411 10440 10413 10441 10451
subst 10411 10413 5595 10439 10452
* 221 281
* 221 10454
= 9940 10318
= 9939 1
* 219 263
= 9945 3306
refl 10458
law 10460
subst 10459 263 10408 10424 10461
* 10408 219
spec 10419 219 10420
* 263 219
= 9953 9595
refl 10465
law 10467
subst 10466 263 10408 10424 10468
= 1 9953
spec 10431 219 10432
subst 10470 10465 10454 10471 10468
subst 10457 10465 10463 10469 10472
subst 10457 10463 10458 10464 10473
subst 10457 10458 10409 10462 10474
refl 10455
law 10476
subst 10456 10454 10409 10475 10477
spec 10397 281 10398
subst 10407 10455 10410 10478 10479
subst 10407 10410 5595 10453 10480
refl 10296
law 10482
subst 10406 10294 5595 10481 10483
subst 10299 10300 8920 10404 10484
* 274 1203
+ 9868 10395
= 10486 10487
* 273 8
* 273 5
+ 10490 9968
= 10489 10491
all 10492
spec 71 276 452
spec 10493 281 10494
spec 10488 280 10495
subst 10293 10296 8920 10485 10496
refl 10290
law 10498
subst 10292 10285 8920 10497 10499
+ 1 10287
= 10288 10501
= 9867 1
* 222 221
* 222 10504
* 221 10505
= 9983 1
* 221 10504
* 222 10508
= 9986 3217
= 9985 1
* 10504 221
* 9981 1
* 219 10318
= 10513 10514
spec 9655 221 9656
spec 10515 221 10516
* 223 221
= 9995 10325
spec 10327 222 10328
refl 10518
law 10521
subst 10519 223 10504 10520 10522
= 1 9995
* 220 1
* 218 3217
= 10525 10526
spec 10341 222 10342
spec 10527 221 10528
subst 10524 10518 10508 10529 10522
subst 10511 10518 10512 10523 10530
subst 10511 10512 5578 10517 10531
refl 10509
law 10533
subst 10510 10508 5578 10532 10534
* 10504 10504
spec 10515 10504 10516
* 223 10504
* 1 9981
= 10015 10539
refl 10538
law 10541
subst 10540 223 10504 10520 10542
= 1 10015
spec 10527 10504 10528
subst 10544 10538 10506 10545 10542
subst 10507 10538 10536 10543 10546
subst 10507 10536 10509 10537 10547
subst 10507 10509 5579 10535 10548
* 221 283
* 221 10550
= 10028 10318
= 10027 1
* 222 223
= 10031 3217
refl 10554
law 10556
subst 10555 223 10504 10520 10557
* 10504 222
spec 10515 222 10516
* 223 222
= 10038 3357
refl 10561
law 10563
subst 10562 223 10504 10520 10564
= 1 10038
spec 10527 222 10528
subst 10566 10561 10550 10567 10564
subst 10553 10561 10559 10565 10568
subst 10553 10559 10554 10560 10569
subst 10553 10554 10505 10558 10570
refl 10551
law 10572
subst 10552 10550 10505 10571 10573
spec 10397 283 10398
subst 10503 10551 10506 10574 10575
subst 10503 10506 5579 10549 10576
refl 10286
law 10578
subst 10502 10284 5579 10577 10579
subst 10289 10290 8921 10500 10580
* 274 1110
+ 9867 10395
= 10582 10583
spec 10493 283 10494
spec 10584 8526 10585
subst 10283 10286 8921 10581 10586
refl 10280
law 10588
subst 10282 10275 8921 10587 10589
+ 1 10277
= 10278 10591
= 9857 1
* 124 221
* 124 10594
* 221 10595
= 10079 1
* 221 10594
* 124 10598
= 10082 2973
= 10081 1
* 10594 221
* 10077 1
* 222 10318
= 10603 10604
spec 9761 221 9762
spec 10605 221 10606
* 236 221
= 10091 10325
spec 10327 124 10328
refl 10608
law 10611
subst 10609 236 10594 10610 10612
= 1 10091
* 258 1
* 218 2973
= 10615 10616
spec 10341 124 10342
spec 10617 221 10618
subst 10614 10608 10598 10619 10612
subst 10601 10608 10602 10613 10620
subst 10601 10602 5552 10607 10621
refl 10599
law 10623
subst 10600 10598 5552 10622 10624
* 10594 10594
spec 10605 10594 10606
* 236 10594
* 1 10077
= 10111 10629
refl 10628
law 10631
subst 10630 236 10594 10610 10632
= 1 10111
spec 10617 10594 10618
subst 10634 10628 10596 10635 10632
subst 10597 10628 10626 10633 10636
subst 10597 10626 10599 10627 10637
subst 10597 10599 5553 10625 10638
* 221 285
* 221 10640
= 10124 10318
= 10123 1
* 124 236
= 10127 2973
refl 10644
law 10646
subst 10645 236 10594 10610 10647
* 10594 124
spec 10605 124 10606
* 236 124
= 10134 3268
refl 10651
law 10653
subst 10652 236 10594 10610 10654
= 1 10134
spec 10617 124 10618
subst 10656 10651 10640 10657 10654
subst 10643 10651 10649 10655 10658
subst 10643 10649 10644 10650 10659
subst 10643 10644 10595 10648 10660
refl 10641
law 10662
subst 10642 10640 10595 10661 10663
spec 10397 285 10398
subst 10593 10641 10596 10664 10665
subst 10593 10596 5553 10639 10666
refl 10276
law 10668
subst 10592 10274 5553 10667 10669
subst 10279 10280 8922 10590 10670
* 274 1039
+ 9857 10395
= 10672 10673
spec 10493 285 10494
spec 10674 8527 10675
subst 10273 10276 8922 10671 10676
refl 9190
law 10678
subst 10272 9188 8922 10677 10679
subst 9194 9195 8929 10270 10680
* 8531 1
+ 10395 10255
= 10682 10683
+ 273 5
* 10685 1
+ 9968 56
= 10686 10687
all 10688
spec 77 276 452
spec 10689 8523 10690
spec 10684 8528 10691
subst 8919 9190 8929 10681 10692
subst 8919 8929 8549 9187 10693
refl 8916
law 10695
subst 8918 8910 8549 10694 10696
+ 1 8913
= 8914 10698
= 8912 1
* 278 285
* 278 8527
+ 10701 10702
* 276 8534
+ 10284 10704
= 10705 1
+ 5551 10702
+ 5579 10704
= 10708 5811
= 10704 1
* 278 283
* 278 8526
+ 10711 10712
* 276 8533
+ 10294 10714
= 10715 1
+ 5577 10712
+ 5595 10714
= 10718 6596
= 10714 1
* 278 281
* 278 280
+ 10721 10722
* 276 278
+ 10295 10724
= 10725 1
+ 5593 10722
+ 5607 10724
= 10728 7608
= 10724 1
* 215 225
* 215 10731
* 225 10732
* 225 5558
* 221 10734
= 10735 1
* 225 10731
* 215 10737
* 221 5558
* 225 10739
= 10740 9418
= 10739 1
* 10731 225
* 5558 1
* 221 1
* 225 10745
= 10744 10746
spec 9430 225 9431
spec 10747 225 10748
* 260 225
* 4732 221
* 1 221
= 10751 10752
= 10745 10752
spec 63 225 452
spec 10754 215 10755
refl 10750
law 10757
subst 10753 260 10731 10756 10758
= 1 10751
* 4732 1
* 221 9418
= 10761 10762
* 218 5
* 10764 1
* 218 56
= 10765 10766
all 10767
spec 83 225 452
spec 10768 215 10769
spec 10763 225 10770
subst 10760 10750 10737 10771 10758
subst 10742 10750 10743 10759 10772
subst 10742 10743 5604 10749 10773
refl 10738
law 10775
subst 10741 10737 5604 10774 10776
* 10731 10731
spec 10747 10731 10748
* 260 10731
* 4732 5558
* 1 5558
= 10781 10782
refl 10780
law 10784
subst 10783 260 10731 10756 10785
= 1 10781
spec 10763 10731 10770
subst 10787 10780 10733 10788 10785
subst 10736 10780 10778 10786 10789
subst 10736 10778 10738 10779 10790
subst 10736 10738 5605 10777 10791
* 225 280
* 225 10793
* 221 278
* 221 10795
= 10796 10745
= 10795 1
* 215 260
* 225 4732
= 10800 9418
refl 10799
law 10802
subst 10801 260 10731 10756 10803
* 10731 215
spec 10747 215 10748
* 260 215
* 4732 225
= 10808 9493
refl 10807
law 10810
subst 10809 260 10731 10756 10811
= 1 10808
spec 10763 215 10770
subst 10813 10807 10793 10814 10811
subst 10798 10807 10805 10812 10815
subst 10798 10805 10799 10806 10816
subst 10798 10799 10732 10804 10817
refl 10794
law 10819
subst 10797 10793 10732 10818 10820
* 276 1
* 221 10745
= 10822 10823
spec 10768 225 10769
spec 10824 280 10825
subst 10730 10794 10733 10821 10826
subst 10730 10733 5605 10792 10827
refl 10727
law 10829
subst 10729 10722 5605 10828 10830
+ 1 10724
= 10725 10832
= 10295 1
* 219 225
* 219 10835
* 225 10836
= 10306 1
* 225 10835
* 219 10839
= 10311 3306
= 10310 1
* 10835 225
* 10304 1
* 215 10745
= 10844 10845
spec 9541 225 9542
spec 10846 225 10847
* 248 225
= 10323 10752
spec 10754 219 10755
refl 10849
law 10852
subst 10850 248 10835 10851 10853
= 1 10323
* 246 1
* 221 3306
= 10856 10857
spec 10768 219 10769
spec 10858 225 10859
subst 10855 10849 10839 10860 10853
subst 10842 10849 10843 10854 10861
subst 10842 10843 5592 10848 10862
refl 10840
law 10864
subst 10841 10839 5592 10863 10865
* 10835 10835
spec 10846 10835 10847
* 248 10835
* 1 10304
= 10353 10870
refl 10869
law 10872
subst 10871 248 10835 10851 10873
= 1 10353
spec 10858 10835 10859
subst 10875 10869 10837 10876 10873
subst 10838 10869 10867 10874 10877
subst 10838 10867 10840 10868 10878
subst 10838 10840 5593 10866 10879
* 225 281
* 225 10881
= 10367 10745
= 10366 1
* 219 248
= 10372 3306
refl 10885
law 10887
subst 10886 248 10835 10851 10888
* 10835 219
spec 10846 219 10847
* 248 219
= 10380 9595
refl 10892
law 10894
subst 10893 248 10835 10851 10895
= 1 10380
spec 10858 219 10859
subst 10897 10892 10881 10898 10895
subst 10884 10892 10890 10896 10899
subst 10884 10890 10885 10891 10900
subst 10884 10885 10836 10889 10901
refl 10882
law 10903
subst 10883 10881 10836 10902 10904
spec 10824 281 10825
subst 10834 10882 10837 10905 10906
subst 10834 10837 5593 10880 10907
refl 10723
law 10909
subst 10833 10721 5593 10908 10910
subst 10726 10727 8538 10831 10911
* 276 1203
+ 10295 10822
= 10913 10914
* 274 8
* 274 5
+ 10917 10395
= 10916 10918
all 10919
spec 71 278 452
spec 10920 281 10921
spec 10915 280 10922
subst 10720 10723 8538 10912 10923
refl 10717
law 10925
subst 10719 10712 8538 10924 10926
+ 1 10714
= 10715 10928
= 10294 1
* 222 225
* 222 10931
* 225 10932
= 10410 1
* 225 10931
* 222 10935
= 10413 3217
= 10412 1
* 10931 225
* 10408 1
* 219 10745
= 10940 10941
spec 9655 225 9656
spec 10942 225 10943
* 239 225
= 10422 10752
spec 10754 222 10755
refl 10945
law 10948
subst 10946 239 10931 10947 10949
= 1 10422
* 263 1
* 221 3217
= 10952 10953
spec 10768 222 10769
spec 10954 225 10955
subst 10951 10945 10935 10956 10949
subst 10938 10945 10939 10950 10957
subst 10938 10939 5576 10944 10958
refl 10936
law 10960
subst 10937 10935 5576 10959 10961
* 10931 10931
spec 10942 10931 10943
* 239 10931
* 1 10408
= 10442 10966
refl 10965
law 10968
subst 10967 239 10931 10947 10969
= 1 10442
spec 10954 10931 10955
subst 10971 10965 10933 10972 10969
subst 10934 10965 10963 10970 10973
subst 10934 10963 10936 10964 10974
subst 10934 10936 5577 10962 10975
* 225 283
* 225 10977
= 10455 10745
= 10454 1
* 222 239
= 10458 3217
refl 10981
law 10983
subst 10982 239 10931 10947 10984
* 10931 222
spec 10942 222 10943
* 239 222
= 10465 3357
refl 10988
law 10990
subst 10989 239 10931 10947 10991
= 1 10465
spec 10954 222 10955
subst 10993 10988 10977 10994 10991
subst 10980 10988 10986 10992 10995
subst 10980 10986 10981 10987 10996
subst 10980 10981 10932 10985 10997
refl 10978
law 10999
subst 10979 10977 10932 10998 11000
spec 10824 283 10825
subst 10930 10978 10933 11001 11002
subst 10930 10933 5577 10976 11003
refl 10713
law 11005
subst 10929 10711 5577 11004 11006
subst 10716 10717 8539 10927 11007
* 276 1110
+ 10294 10822
= 11009 11010
spec 10920 283 10921
spec 11011 8526 11012
subst 10710 10713 8539 11008 11013
refl 10707
law 11015
subst 10709 10702 8539 11014 11016
+ 1 10704
= 10705 11018
= 10284 1
* 124 225
* 124 11021
* 225 11022
= 10506 1
* 225 11021
* 124 11025
= 10509 2973
= 10508 1
* 11021 225
* 10504 1
* 222 10745
= 11030 11031
spec 9761 225 9762
spec 11032 225 11033
* 226 225
= 10518 10752
spec 10754 124 10755
refl 11035
law 11038
subst 11036 226 11021 11037 11039
= 1 10518
* 223 1
* 221 2973
= 11042 11043
spec 10768 124 10769
spec 11044 225 11045
subst 11041 11035 11025 11046 11039
subst 11028 11035 11029 11040 11047
subst 11028 11029 5550 11034 11048
refl 11026
law 11050
subst 11027 11025 5550 11049 11051
* 11021 11021
spec 11032 11021 11033
* 226 11021
* 1 10504
= 10538 11056
refl 11055
law 11058
subst 11057 226 11021 11037 11059
= 1 10538
spec 11044 11021 11045
subst 11061 11055 11023 11062 11059
subst 11024 11055 11053 11060 11063
subst 11024 11053 11026 11054 11064
subst 11024 11026 5551 11052 11065
* 225 285
* 225 11067
= 10551 10745
= 10550 1
* 124 226
= 10554 2973
refl 11071
law 11073
subst 11072 226 11021 11037 11074
* 11021 124
spec 11032 124 11033
* 226 124
= 10561 3268
refl 11078
law 11080
subst 11079 226 11021 11037 11081
= 1 10561
spec 11044 124 11045
subst 11083 11078 11067 11084 11081
subst 11070 11078 11076 11082 11085
subst 11070 11076 11071 11077 11086
subst 11070 11071 11022 11075 11087
refl 11068
law 11089
subst 11069 11067 11022 11088 11090
spec 10824 285 10825
subst 11020 11068 11023 11091 11092
subst 11020 11023 5551 11066 11093
refl 10703
law 11095
subst 11019 10701 5551 11094 11096
subst 10706 10707 8540 11017 11097
* 276 1039
+ 10284 10822
= 11099 11100
spec 10920 285 10921
spec 11101 8527 11102
subst 10700 10703 8540 11098 11103
refl 8911
law 11105
subst 10699 8909 8540 11104 11106
subst 8915 8916 8550 10697 11107
* 8532 1
+ 10822 10682
= 11109 11110
+ 274 5
* 11112 1
+ 10395 56
= 11113 11114
all 11115
spec 77 278 452
spec 11116 8524 11117
spec 11111 8528 11118
subst 8537 8911 8550 11108 11119
subst 8537 8550 5688 8908 11120
* 8525 286
* 8532 4617
= 11123 11109
= 4617 1
+ 8527 285
+ 8534 283
= 11127 1
+ 285 8526
+ 283 11129
spec 1201 8526 1208
+ 8526 285
+ 283 11132
+ 8533 283
+ 281 11134
= 11135 1110
= 11134 1
+ 285 280
+ 281 11138
+ 280 1039
+ 283 1203
= 11140 11141
+ 278 8
+ 278 1
+ 5 11144
= 11143 11145
all 11146
spec 34 281 452
spec 11147 285 11148
spec 11142 280 11149
+ 280 285
+ 281 11151
+ 278 283
+ 280 11153
= 11154 1203
+ 1 278
= 11144 11156
spec 15 280 452
spec 11157 285 11158
refl 11152
law 11160
subst 11155 11151 11138 11159 11161
+ 8533 1
+ 280 11144
= 11163 11164
+ 278 5
+ 11166 1
= 11167 11143
all 11168
spec 23 281 452
spec 11169 280 11170
spec 11165 285 11171
subst 11137 11152 11139 11162 11172
subst 11137 11139 11129 11150 11173
refl 11133
law 11175
subst 11136 11132 11129 11174 11176
+ 8534 1
+ 281 11163
= 11178 11179
spec 2343 8526 2344
spec 11180 285 11181
subst 11128 11133 11130 11177 11182
subst 11128 11130 8528 11131 11183
+ 1 283
= 4617 11185
= 4616 1
+ 8526 283
+ 8533 281
= 11189 1
+ 283 280
+ 281 11191
+ 280 1110
+ 281 1203
= 11193 11194
spec 11147 283 11148
spec 11195 280 11196
+ 280 283
+ 281 11198
+ 278 281
+ 280 11200
= 11201 1203
spec 11157 283 11158
refl 11199
law 11204
subst 11202 11198 11191 11203 11205
spec 11165 283 11171
subst 11190 11199 11192 11206 11207
subst 11190 11192 8527 11197 11208
= 4616 1720
spec 11157 281 11158
refl 284
law 11212
subst 11210 282 8526 11211 11213
subst 11187 11188 8527 11209 11214
refl 286
law 11216
subst 11186 284 8527 11215 11217
subst 11125 11126 8528 11184 11218
refl 11122
law 11220
subst 11124 286 8528 11219 11221
* 1 4617
= 4618 11223
= 4614 1
+ 8524 278
+ 8531 276
= 11227 1
+ 278 8523
+ 276 11229
+ 276 1
+ 274 11231
+ 274 1
+ 276 11233
= 11232 11234
+ 273 8
+ 273 1
+ 5 11237
= 11236 11238
all 11239
spec 34 276 452
spec 11240 278 11241
spec 11235 8523 11242
+ 8523 278
+ 276 11244
+ 8530 276
+ 274 11246
= 11247 11233
= 11246 1
+ 278 273
+ 274 11250
+ 273 11231
+ 276 11237
= 11252 11253
+ 4611 8
+ 4611 1
+ 5 11256
= 11255 11257
all 11258
spec 34 274 452
spec 11259 278 11260
spec 11254 273 11261
+ 273 278
+ 274 11263
+ 4611 276
+ 273 11265
= 11266 11237
+ 1 4611
= 11256 11268
spec 15 273 452
spec 11269 278 11270
refl 11264
law 11272
subst 11267 11263 11250 11271 11273
+ 8530 1
+ 273 11256
= 11275 11276
+ 10258 1
= 11278 11255
all 11279
spec 23 274 452
spec 11280 273 11281
spec 11277 278 11282
subst 11249 11264 11251 11274 11283
subst 11249 11251 11229 11262 11284
refl 11245
law 11286
subst 11248 11244 11229 11285 11287
+ 8531 1
+ 274 11275
= 11289 11290
+ 10685 1
= 11292 11236
all 11293
spec 23 276 452
spec 11294 8523 11295
spec 11291 278 11296
subst 11228 11245 11230 11288 11297
subst 11228 11230 8525 11243 11298
+ 1 276
= 4614 11300
= 4613 1
+ 8523 276
+ 8530 274
= 11304 1
+ 276 273
+ 274 11306
+ 273 11233
+ 274 11237
= 11308 11309
spec 11259 276 11260
spec 11310 273 11311
+ 273 276
+ 274 11313
+ 4611 274
+ 273 11315
= 11316 11237
spec 11269 276 11270
refl 11314
law 11319
subst 11317 11313 11306 11318 11320
spec 11277 276 11282
subst 11305 11314 11307 11321 11322
subst 11305 11307 8524 11312 11323
+ 1 274
= 4613 11325
spec 11269 274 11270
refl 277
law 11328
subst 11326 275 8523 11327 11329
subst 11302 11303 8524 11324 11330
refl 279
law 11332
subst 11301 277 8524 11331 11333
subst 11225 11226 8525 11299 11334
refl 287
law 11336
subst 11224 279 8525 11335 11337
subst 8522 11122 8529 11222 11338
subst 8522 8529 5688 11121 11339
refl 8519
law 11341
subst 8521 287 5688 11340 11342
= 5651 5480
= 5502 1
+ 5591 5654
+ 5591 11346
+ 5589 11347
+ 5589 11348
+ 5585 11349
+ 5585 11350
+ 5575 11351
+ 5575 11352
+ 5572 11353
+ 5572 11354
+ 5566 11355
+ 5566 11356
+ 5563 11357
+ 5563 11358
+ 5560 11359
+ 5560 11360
+ 5601 5601
+ 5587 11362
+ 5587 11363
+ 5569 11364
+ 5569 11365
+ 11361 11366
+ 5706 5711
+ 5706 11368
+ 5704 11369
+ 5704 11370
+ 5702 11371
+ 5702 11372
+ 5700 11373
+ 5700 11374
+ 5698 11375
+ 5698 11376
+ 5591 11377
+ 5591 11378
+ 5692 11379
+ 5692 11380
+ 5587 11381
+ 5587 11382
+ 5708 5708
+ 5603 11384
+ 5603 11385
+ 5695 11386
+ 5695 11387
+ 11383 11388
= 11389 1
+ 11360 11366
+ 5560 11391
+ 11382 11388
+ 5587 11393
= 11394 5829
= 11393 1
+ 11359 11366
+ 5560 11397
+ 11381 11388
+ 5587 11399
= 11400 5829
= 11399 1
+ 11358 11366
+ 5563 11403
+ 11380 11388
+ 5692 11405
= 11406 5952
= 11405 1
+ 11357 11366
+ 5563 11409
+ 11379 11388
+ 5692 11411
= 11412 5952
= 11411 1
+ 11356 11366
+ 5566 11415
+ 11378 11388
+ 5591 11417
= 11418 6078
= 11417 1
+ 11355 11366
+ 5566 11421
+ 11377 11388
+ 5591 11423
= 11424 6078
= 11423 1
+ 5569 5667
+ 5569 11427
+ 5572 11428
+ 5695 5724
+ 5695 11430
+ 5698 11431
= 11432 1
+ 5572 11427
+ 5569 11434
+ 5698 11430
+ 5695 11436
= 11437 6201
+ 5698 6201
+ 5695 6327
= 11439 11440
spec 6337 5569 6338
spec 11441 5667 11442
refl 11435
law 11444
subst 11438 11434 5669 11443 11445
spec 11441 11427 11442
subst 11433 11435 5670 11446 11447
+ 11354 11366
+ 5572 11449
+ 11376 11388
+ 5698 11451
= 11452 6327
= 11451 1
+ 5569 5666
+ 5569 11455
+ 5572 11456
+ 5695 5723
+ 5695 11458
+ 5698 11459
= 11460 1
+ 5572 11455
+ 5569 11462
+ 5698 11458
+ 5695 11464
= 11465 6201
spec 11441 5666 11442
refl 11463
law 11468
subst 11466 11462 11427 11467 11469
spec 11441 11455 11442
subst 11461 11463 11428 11470 11471
+ 11353 11366
+ 5572 11473
+ 11375 11388
+ 5698 11475
= 11476 6327
= 11475 1
+ 5569 5665
+ 5569 11479
+ 5575 11480
+ 5695 5722
+ 5695 11482
+ 5700 11483
= 11484 1
+ 5575 11479
+ 5569 11486
+ 5700 11482
+ 5695 11488
= 11489 6201
+ 5700 6201
+ 5695 6453
= 11491 11492
spec 6462 5569 6463
spec 11493 5665 11494
refl 11487
law 11496
subst 11490 11486 11455 11495 11497
spec 11493 11479 11494
subst 11485 11487 11456 11498 11499
+ 11352 11366
+ 5575 11501
+ 11374 11388
+ 5700 11503
= 11504 6453
= 11503 1
+ 5569 5664
+ 5569 11507
+ 5575 11508
+ 5695 5721
+ 5695 11510
+ 5700 11511
= 11512 1
+ 5575 11507
+ 5569 11514
+ 5700 11510
+ 5695 11516
= 11517 6201
spec 11493 5664 11494
refl 11515
law 11520
subst 11518 11514 11479 11519 11521
spec 11493 11507 11494
subst 11513 11515 11480 11522 11523
+ 11351 11366
+ 5575 11525
+ 11373 11388
+ 5700 11527
= 11528 6453
= 11527 1
+ 5569 5663
+ 5569 11531
+ 5585 11532
+ 5695 5720
+ 5695 11534
+ 5702 11535
= 11536 1
+ 5585 11531
+ 5569 11538
+ 5702 11534
+ 5695 11540
= 11541 6201
+ 5702 6201
+ 5695 6614
= 11543 11544
spec 6623 5569 6624
spec 11545 5663 11546
refl 11539
law 11548
subst 11542 11538 11507 11547 11549
spec 11545 11531 11546
subst 11537 11539 11508 11550 11551
+ 11350 11366
+ 5585 11553
+ 11372 11388
+ 5702 11555
= 11556 6614
= 11555 1
+ 5569 5662
+ 5569 11559
+ 5585 11560
+ 5695 5719
+ 5695 11562
+ 5702 11563
= 11564 1
+ 5585 11559
+ 5569 11566
+ 5702 11562
+ 5695 11568
= 11569 6201
spec 11545 5662 11546
refl 11567
law 11572
subst 11570 11566 11531 11571 11573
spec 11545 11559 11546
subst 11565 11567 11532 11574 11575
+ 11349 11366
+ 5585 11577
+ 11371 11388
+ 5702 11579
= 11580 6614
= 11579 1
+ 5587 5659
+ 5587 11583
+ 5569 11584
+ 5569 11585
+ 5589 11586
+ 5603 5716
+ 5603 11588
+ 5695 11589
+ 5695 11590
+ 5704 11591
= 11592 1
+ 5589 11585
+ 5569 11594
+ 5704 11590
+ 5695 11596
= 11597 6201
= 11596 1
+ 5589 11584
+ 5569 11600
+ 5704 11589
+ 5695 11602
= 11603 6201
= 11602 1
+ 5589 11583
+ 5587 11606
+ 5704 11588
+ 5603 11608
= 11609 5833
+ 5704 5833
+ 5603 7101
= 11611 11612
spec 7110 5587 7111
spec 11613 5659 11614
refl 11607
law 11616
subst 11610 11606 5661 11615 11617
spec 11613 11583 11614
subst 11605 11607 5662 11618 11619
refl 11601
law 11621
subst 11604 11600 5662 11620 11622
+ 5704 6201
+ 5695 7101
= 11624 11625
spec 7110 5569 7111
spec 11626 11584 11627
subst 11599 11601 11559 11623 11628
refl 11595
law 11630
subst 11598 11594 11559 11629 11631
spec 11626 11585 11627
subst 11593 11595 11560 11632 11633
+ 11348 11366
+ 5589 11635
+ 11370 11388
+ 5704 11637
= 11638 7101
= 11637 1
+ 5587 5658
+ 5587 11641
+ 5569 11642
+ 5569 11643
+ 5589 11644
+ 5603 5715
+ 5603 11646
+ 5695 11647
+ 5695 11648
+ 5704 11649
= 11650 1
+ 5589 11643
+ 5569 11652
+ 5704 11648
+ 5695 11654
= 11655 6201
= 11654 1
+ 5589 11642
+ 5569 11658
+ 5704 11647
+ 5695 11660
= 11661 6201
= 11660 1
+ 5589 11641
+ 5587 11664
+ 5704 11646
+ 5603 11666
= 11667 5833
spec 11613 5658 11614
refl 11665
law 11670
subst 11668 11664 11583 11669 11671
spec 11613 11641 11614
subst 11663 11665 11584 11672 11673
refl 11659
law 11675
subst 11662 11658 11584 11674 11676
spec 11626 11642 11627
subst 11657 11659 11585 11677 11678
refl 11653
law 11680
subst 11656 11652 11585 11679 11681
spec 11626 11643 11627
subst 11651 11653 11586 11682 11683
+ 11347 11366
+ 5589 11685
+ 11369 11388
+ 5704 11687
= 11688 7101
= 11687 1
+ 5587 5657
+ 5587 11691
+ 5569 11692
+ 5569 11693
+ 5591 11694
+ 5603 5714
+ 5603 11696
+ 5695 11697
+ 5695 11698
+ 5706 11699
= 11700 1
+ 5591 11693
+ 5569 11702
+ 5706 11698
+ 5695 11704
= 11705 6201
= 11704 1
+ 5591 11692
+ 5569 11708
+ 5706 11697
+ 5695 11710
= 11711 6201
= 11710 1
+ 5591 11691
+ 5587 11714
+ 5706 11696
+ 5603 11716
= 11717 5833
+ 5706 5833
+ 5603 6082
= 11719 11720
spec 7354 5587 7355
spec 11721 5657 11722
refl 11715
law 11724
subst 11718 11714 11641 11723 11725
spec 11721 11691 11722
subst 11713 11715 11642 11726 11727
refl 11709
law 11729
subst 11712 11708 11642 11728 11730
+ 5706 6201
+ 5695 6082
= 11732 11733
spec 7354 5569 7355
spec 11734 11692 11735
subst 11707 11709 11643 11731 11736
refl 11703
law 11738
subst 11706 11702 11643 11737 11739
spec 11734 11693 11735
subst 11701 11703 11644 11740 11741
+ 11346 11366
+ 5591 11743
+ 11368 11388
+ 5706 11745
= 11746 6082
= 11745 1
+ 5587 5656
+ 5587 11749
+ 5569 11750
+ 5569 11751
+ 5591 11752
+ 5603 5713
+ 5603 11754
+ 5695 11755
+ 5695 11756
+ 5706 11757
= 11758 1
+ 5591 11751
+ 5569 11760
+ 5706 11756
+ 5695 11762
= 11763 6201
= 11762 1
+ 5591 11750
+ 5569 11766
+ 5706 11755
+ 5695 11768
= 11769 6201
= 11768 1
+ 5591 11749
+ 5587 11772
+ 5706 11754
+ 5603 11774
= 11775 5833
spec 11721 5656 11722
refl 11773
law 11778
subst 11776 11772 11691 11777 11779
spec 11721 11749 11722
subst 11771 11773 11692 11780 11781
refl 11767
law 11783
subst 11770 11766 11692 11782 11784
spec 11734 11750 11735
subst 11765 11767 11693 11785 11786
refl 11761
law 11788
subst 11764 11760 11693 11787 11789
spec 11734 11751 11735
subst 11759 11761 11694 11790 11791
+ 5654 11366
+ 5591 11793
+ 5711 11388
+ 5706 11795
= 11796 6082
= 11795 1
+ 5601 5603
+ 5601 11799
+ 5587 11800
+ 5587 11801
+ 5569 11802
+ 5569 11803
+ 5603 11804
+ 5708 5710
+ 5708 11806
+ 5603 11807
+ 5603 11808
+ 5695 11809
+ 5695 11810
+ 5710 11811
= 11812 1
+ 5603 11803
+ 5569 11814
+ 5710 11810
+ 5695 11816
= 11817 6201
= 11816 1
+ 5603 11802
+ 5569 11820
+ 5710 11809
+ 5695 11822
= 11823 6201
= 11822 1
+ 5603 11801
+ 5587 11826
+ 5710 11808
+ 5603 11828
= 11829 5833
= 11828 1
+ 5603 11800
+ 5587 11832
+ 5710 11807
+ 5603 11834
= 11835 5833
= 11834 1
+ 5603 11799
+ 5601 11838
+ 5710 11806
+ 5708 11840
= 11841 7626
+ 5710 7626
+ 5708 6862
= 11843 11844
spec 7999 5601 8000
spec 11845 5603 11846
refl 11839
law 11848
subst 11842 11838 5655 11847 11849
spec 11845 11799 11846
subst 11837 11839 5656 11850 11851
refl 11833
law 11853
subst 11836 11832 5656 11852 11854
+ 5710 5833
+ 5603 6862
= 11856 11857
spec 7999 5587 8000
spec 11858 11800 11859
subst 11831 11833 11749 11855 11860
refl 11827
law 11862
subst 11830 11826 11749 11861 11863
spec 11858 11801 11859
subst 11825 11827 11750 11864 11865
refl 11821
law 11867
subst 11824 11820 11750 11866 11868
+ 5710 6201
+ 5695 6862
= 11870 11871
spec 7999 5569 8000
spec 11872 11802 11873
subst 11819 11821 11751 11869 11874
refl 11815
law 11876
subst 11818 11814 11751 11875 11877
spec 11872 11803 11873
subst 11813 11815 11752 11878 11879
+ 5603 11366
+ 5603 11881
+ 5710 11388
+ 5710 11883
= 11884 6862
= 11883 1
+ 5603 11365
+ 5569 11887
+ 5710 11387
+ 5695 11889
= 11890 6201
= 11889 1
+ 5603 11364
+ 5569 11893
+ 5710 11386
+ 5695 11895
= 11896 6201
= 11895 1
+ 5603 11363
+ 5587 11899
+ 5710 11385
+ 5603 11901
= 11902 5833
= 11901 1
+ 5603 11362
+ 5587 11905
+ 5710 11384
+ 5603 11907
= 11908 5833
= 11907 1
+ 5603 5601
+ 5601 11911
+ 5710 5708
+ 5708 11913
= 11914 7626
+ 1 5710
= 6862 11916
spec 15 5603 452
spec 11917 5601 11918
refl 11912
law 11920
subst 11915 11911 11799 11919 11921
spec 11845 5601 11846
subst 11910 11912 11800 11922 11923
refl 11906
law 11925
subst 11909 11905 11800 11924 11926
spec 11858 11362 11859
subst 11904 11906 11801 11927 11928
refl 11900
law 11930
subst 11903 11899 11801 11929 11931
spec 11858 11363 11859
subst 11898 11900 11802 11932 11933
refl 11894
law 11935
subst 11897 11893 11802 11934 11936
spec 11872 11364 11873
subst 11892 11894 11803 11937 11938
refl 11888
law 11940
subst 11891 11887 11803 11939 11941
spec 11872 11365 11873
subst 11886 11888 11804 11942 11943
refl 11882
law 11945
subst 11885 11881 11804 11944 11946
spec 8234 11366 8240
subst 11798 11882 11805 11947 11948
subst 11798 11805 11752 11880 11949
refl 11794
law 11951
subst 11797 11793 11752 11950 11952
+ 11368 1
+ 5706 8232
= 11954 11955
spec 8278 5654 8279
spec 11956 11366 11957
subst 11748 11794 11753 11953 11958
subst 11748 11753 11694 11792 11959
refl 11744
law 11961
subst 11747 11743 11694 11960 11962
+ 11369 1
+ 5706 11954
= 11964 11965
spec 8278 11346 8279
spec 11966 11366 11967
subst 11690 11744 11695 11963 11968
subst 11690 11695 11644 11742 11969
refl 11686
law 11971
subst 11689 11685 11644 11970 11972
+ 11370 1
+ 5704 11964
= 11974 11975
spec 8303 11347 8304
spec 11976 11366 11977
subst 11640 11686 11645 11973 11978
subst 11640 11645 11586 11684 11979
refl 11636
law 11981
subst 11639 11635 11586 11980 11982
+ 11371 1
+ 5704 11974
= 11984 11985
spec 8303 11348 8304
spec 11986 11366 11987
subst 11582 11636 11587 11983 11988
subst 11582 11587 11560 11634 11989
refl 11578
law 11991
subst 11581 11577 11560 11990 11992
+ 11372 1
+ 5702 11984
= 11994 11995
spec 8353 11349 8354
spec 11996 11366 11997
subst 11558 11578 11561 11993 11998
subst 11558 11561 11532 11576 11999
refl 11554
law 12001
subst 11557 11553 11532 12000 12002
+ 11373 1
+ 5702 11994
= 12004 12005
spec 8353 11350 8354
spec 12006 11366 12007
subst 11530 11554 11533 12003 12008
subst 11530 11533 11508 11552 12009
refl 11526
law 12011
subst 11529 11525 11508 12010 12012
+ 11374 1
+ 5700 12004
= 12014 12015
spec 8378 11351 8379
spec 12016 11366 12017
subst 11506 11526 11509 12013 12018
subst 11506 11509 11480 11524 12019
refl 11502
law 12021
subst 11505 11501 11480 12020 12022
+ 11375 1
+ 5700 12014
= 12024 12025
spec 8378 11352 8379
spec 12026 11366 12027
subst 11478 11502 11481 12023 12028
subst 11478 11481 11456 11500 12029
refl 11474
law 12031
subst 11477 11473 11456 12030 12032
+ 11376 1
+ 5698 12024
= 12034 12035
spec 8403 11353 8404
spec 12036 11366 12037
subst 11454 11474 11457 12033 12038
subst 11454 11457 11428 11472 12039
refl 11450
law 12041
subst 11453 11449 11428 12040 12042
+ 11377 1
+ 5698 12034
= 12044 12045
spec 8403 11354 8404
spec 12046 11366 12047
subst 11426 11450 11429 12043 12048
subst 11426 11429 5670 11448 12049
refl 11422
law 12051
subst 11425 11421 5670 12050 12052
+ 11378 1
+ 5591 12044
= 12054 12055
spec 8453 11355 8454
spec 12056 11366 12057
subst 11420 11422 5671 12053 12058
refl 11416
law 12060
subst 11419 11415 5671 12059 12061
+ 11379 1
+ 5591 12054
= 12063 12064
spec 8453 11356 8454
spec 12065 11366 12066
subst 11414 11416 5672 12062 12067
refl 11410
law 12069
subst 11413 11409 5672 12068 12070
+ 11380 1
+ 5692 12063
= 12072 12073
spec 8478 11357 8479
spec 12074 11366 12075
subst 11408 11410 5673 12071 12076
refl 11404
law 12078
subst 11407 11403 5673 12077 12079
+ 11381 1
+ 5692 12072
= 12081 12082
spec 8478 11358 8479
spec 12083 11366 12084
subst 11402 11404 5674 12080 12085
refl 11398
law 12087
subst 11401 11397 5674 12086 12088
+ 11382 1
+ 5587 12081
= 12090 12091
spec 8503 11359 8504
spec 12092 11366 12093
subst 11396 11398 5675 12089 12094
refl 11392
law 12096
subst 11395 11391 5675 12095 12097
+ 11383 1
+ 5587 12090
= 12099 12100
spec 8503 11360 8504
spec 12101 11366 12102
subst 11390 11392 5676 12098 12103
+ 11361 5473
+ 11383 5501
= 12106 12099
= 5501 1
+ 5587 5601
+ 5569 12109
* 547 12110
+ 5603 5708
+ 5695 12112
* 547 12113
= 12114 1
+ 12110 12110
+ 12113 12113
= 12117 1
+ 12109 12110
+ 5569 12119
+ 12112 12113
+ 5695 12121
= 12122 6201
= 12121 1
+ 5569 11363
+ 5587 12125
+ 5603 6201
+ 5695 5833
= 12127 12128
spec 6865 5569 6866
spec 12129 11363 12130
+ 5601 12110
+ 5587 12132
+ 5708 12113
+ 5603 12134
= 12135 5833
= 12134 1
+ 5601 12109
+ 5569 12138
+ 5708 12112
+ 5695 12140
= 12141 6201
+ 5708 5833
+ 5603 7626
= 12143 12144
spec 7635 5587 7636
spec 12145 5601 12146
refl 12139
law 12148
subst 12142 12138 11363 12147 12149
+ 5708 6201
+ 5695 7626
= 12151 12152
spec 7635 5569 7636
spec 12153 12109 12154
subst 12137 12139 12125 12150 12155
refl 12133
law 12157
subst 12136 12132 12125 12156 12158
+ 12112 1
= 12160 12144
spec 8328 5601 8329
spec 12161 12110 12162
subst 12124 12133 12126 12159 12163
subst 12124 12126 11365 12131 12164
refl 12120
law 12166
subst 12123 12119 11365 12165 12167
+ 12113 1
+ 5695 12160
= 12169 12170
spec 8428 12109 8429
spec 12171 12110 12172
subst 12118 12120 11366 12168 12173
* 51 12110
+ 12175 12175
* 51 12113
+ 12177 12177
= 12178 1
+ 12110 12175
+ 12113 12177
= 12181 12169
= 12177 1
* 51 5569
* 51 12109
+ 12184 12185
* 51 5695
* 51 12112
+ 12187 12188
= 12189 1
+ 5569 12185
+ 5695 12188
= 12192 6201
= 12188 1
* 51 5587
* 51 5601
+ 12195 12196
* 51 5603
* 51 5708
+ 12198 12199
= 12200 1
+ 5587 12196
+ 5603 12199
= 12203 5833
spec 53 5601 452
refl 12202
law 12206
subst 12204 12196 5601 12205 12207
+ 1 12199
= 12200 12209
spec 53 5587 452
refl 12197
law 12212
subst 12210 12195 5587 12211 12213
subst 12201 12202 12109 12208 12214
* 51 5833
+ 12198 52
= 12216 12217
spec 1623 5587 1624
spec 12218 5601 12219
subst 12194 12197 12109 12215 12220
refl 12191
law 12222
subst 12193 12185 12109 12221 12223
+ 1 12188
= 12189 12225
spec 53 5569 452
refl 12186
law 12228
subst 12226 12184 5569 12227 12229
subst 12190 12191 12110 12224 12230
* 51 6201
+ 12187 52
= 12232 12233
spec 1623 5569 1624
spec 12234 12109 12235
subst 12183 12186 12110 12231 12236
refl 12180
law 12238
subst 12182 12175 12110 12237 12239
+ 1 12177
= 12178 12241
refl 12176
law 12243
subst 12242 12175 12110 12237 12244
subst 12179 12180 12116 12240 12245
spec 588 12110 595
subst 12115 12176 12116 12246 12247
subst 12115 12116 11366 12174 12248
* 547 5472
* 547 5500
= 12251 563
= 5500 1
+ 10077 10731
+ 9741 12254
* 12255 10408
+ 9520 5558
+ 9744 12257
* 12258 9877
= 12259 1
* 9741 10408
* 12254 10408
+ 12261 12262
* 9744 9877
* 12257 9877
+ 12264 12265
= 12266 1
+ 5569 12262
+ 5695 12265
= 12269 6201
= 12265 1
* 10077 10408
* 10731 10408
+ 12272 12273
* 9520 9877
* 5558 9877
+ 12275 12276
= 12277 1
+ 5587 12273
+ 5603 12276
= 12280 5833
= 12276 1
* 219 5558
* 215 12283
* 225 5574
= 12285 1
* 219 215
* 12287 5558
* 10731 1
* 215 9418
= 12289 12290
spec 9541 215 9542
spec 12291 5558 12292
* 4744 5558
* 260 5573
* 1 5573
= 12295 12296
= 9418 9493
spec 63 215 452
spec 12298 219 12299
refl 12294
law 12301
subst 12297 4744 12287 12300 12302
= 1 12295
* 260 1
* 225 3306
= 12305 12306
spec 9430 219 9431
spec 12307 5558 12308
subst 12304 12294 12284 12309 12302
subst 12286 12294 12288 12303 12310
subst 12286 12288 5601 12293 12311
* 225 10408
* 215 12313
* 221 9877
* 225 12315
= 12316 9418
= 12315 1
* 10835 221
spec 10846 221 10847
* 248 221
* 246 218
= 12322 10325
refl 12321
law 12324
subst 12323 248 10835 10851 12325
= 1 12322
spec 10858 221 10859
subst 12327 12321 12313 12328 12325
subst 12318 12321 12319 12326 12329
subst 12318 12319 12283 12320 12330
refl 12314
law 12332
subst 12317 12313 12283 12331 12333
spec 10747 10408 10748
subst 12282 12314 12284 12334 12335
subst 12282 12284 5601 12312 12336
refl 12279
law 12338
subst 12281 12273 5601 12337 12339
+ 1 12276
= 12277 12341
= 12275 1
* 218 10408
* 222 12344
* 214 9877
* 219 12346
= 12347 3217
= 12346 1
* 219 4869
* 215 4913
= 12351 3306
spec 9900 221 9901
refl 12350
law 12354
subst 12352 4869 5573 12353 12355
* 9981 221
spec 9992 221 9993
* 220 221
* 216 218
= 12360 10325
refl 12359
law 12362
subst 12361 220 9981 9997 12363
= 1 12360
spec 10004 221 10005
subst 12365 12359 12344 12366 12363
subst 12349 12359 12357 12364 12367
subst 12349 12357 12350 12358 12368
subst 12349 12350 5586 12356 12369
refl 12345
law 12371
subst 12348 12344 5586 12370 12372
spec 10088 10408 10089
subst 12343 12345 5587 12373 12374
refl 12274
law 12376
subst 12342 12272 5587 12375 12377
subst 12278 12279 12109 12340 12378
* 12257 1
+ 10086 10744
= 12380 12381
+ 9523 5
* 12383 1
+ 9534 56
= 12384 12385
all 12386
spec 77 10077 452
spec 12387 10731 12388
spec 12382 10408 12389
subst 12271 12274 12109 12379 12390
refl 12268
law 12392
subst 12270 12262 12109 12391 12393
+ 1 12265
= 12266 12395
= 12264 1
* 214 10408
* 124 12398
* 4610 9877
* 222 12400
= 12401 2973
= 12400 1
* 219 4858
* 215 4902
= 12405 3306
spec 9438 221 9439
refl 12404
law 12408
subst 12406 4858 5567 12407 12409
* 9520 221
spec 9536 221 9543
* 233 221
* 4809 218
= 12414 10325
refl 12413
law 12416
subst 12415 233 9520 9548 12417
= 1 12414
spec 9555 221 9556
subst 12419 12413 12398 12420 12417
subst 12403 12413 12411 12418 12421
subst 12403 12411 12404 12412 12422
subst 12403 12404 5568 12410 12423
refl 12399
law 12425
subst 12402 12398 5568 12424 12426
spec 9757 10408 9763
subst 12397 12399 5569 12427 12428
refl 12263
law 12430
subst 12396 12261 5569 12429 12431
subst 12267 12268 12110 12394 12432
* 12258 1
+ 9755 12380
= 12434 12435
* 219 4660
+ 12437 5
* 12438 1
* 12437 1
+ 12440 56
= 12439 12441
all 12442
spec 77 9741 452
spec 12443 12254 12444
spec 12436 10408 12445
subst 12260 12263 12110 12433 12446
* 12255 263
* 12258 234
= 12449 12434
refl 12448
law 12451
subst 12450 263 10408 10424 12452
* 1 234
= 5500 12454
= 4733 1
+ 9741 10077
+ 12457 10731
+ 9744 9520
+ 12459 1
+ 9520 1
+ 9744 12461
= 12460 12462
+ 12438 1
+ 12437 8
= 12464 12465
all 12466
spec 23 9741 452
spec 12467 10077 12468
spec 12463 10731 12469
+ 12457 260
+ 12459 4732
= 12472 12460
refl 12471
law 12474
subst 12473 260 10731 10756 12475
+ 1 4732
= 4733 12477
= 4731 1
+ 9741 258
+ 9744 233
+ 9744 1
= 12481 12482
refl 12480
law 12484
subst 12483 258 10077 10093 12485
+ 1 233
= 4731 12487
refl 259
law 12489
subst 12488 257 9741 9768 12490
subst 12479 12480 12457 12486 12491
refl 261
law 12493
subst 12478 259 12457 12492 12494
subst 12456 12471 12458 12476 12495
subst 12456 12458 12255 12470 12496
refl 5472
law 12498
subst 12455 261 12255 12497 12499
subst 12253 12448 12256 12453 12500
subst 12253 12256 12110 12447 12501
refl 12250
law 12503
subst 12252 5472 12110 12502 12504
* 1 5500
= 5501 12506
refl 5473
law 12508
subst 12507 201 547 701 12509
subst 12108 12250 12111 12505 12510
subst 12108 12111 11366 12249 12511
refl 12105
law 12513
subst 12107 5473 11366 12512 12514
+ 1 5501
= 5502 12516
= 5499 1
+ 5572 11351
+ 5572 12519
+ 5560 12520
+ 5560 12521
+ 5575 5575
+ 5566 12523
+ 5566 12524
+ 5563 12525
+ 5563 12526
+ 12522 12527
+ 5698 11373
+ 5698 12529
+ 5587 12530
+ 5587 12531
+ 5700 5700
+ 5591 12533
+ 5591 12534
+ 5692 12535
+ 5692 12536
+ 12532 12537
= 12538 1
+ 12521 12527
+ 5560 12540
+ 12531 12537
+ 5587 12542
= 12543 5829
= 12542 1
+ 12520 12527
+ 5560 12546
+ 12530 12537
+ 5587 12548
= 12549 5829
= 12548 1
+ 5566 11354
+ 5566 12552
+ 5563 12553
+ 5563 12554
+ 5572 12555
+ 5591 11376
+ 5591 12557
+ 5692 12558
+ 5692 12559
+ 5698 12560
= 12561 1
+ 5572 12554
+ 5563 12563
+ 5698 12559
+ 5692 12565
= 12566 5952
= 12565 1
+ 5572 12553
+ 5563 12569
+ 5698 12558
+ 5692 12571
= 12572 5952
= 12571 1
+ 5572 12552
+ 5566 12575
+ 5698 12557
+ 5591 12577
= 12578 6078
+ 5698 6078
+ 5591 6327
= 12580 12581
spec 6337 5566 6338
spec 12582 11354 12583
refl 12576
law 12585
subst 12579 12575 11356 12584 12586
spec 12582 12552 12583
subst 12574 12576 11357 12587 12588
refl 12570
law 12590
subst 12573 12569 11357 12589 12591
+ 5698 5952
+ 5692 6327
= 12593 12594
spec 6337 5563 6338
spec 12595 12553 12596
subst 12568 12570 11358 12592 12597
refl 12564
law 12599
subst 12567 12563 11358 12598 12600
spec 12595 12554 12596
subst 12562 12564 11359 12601 12602
+ 12519 12527
+ 5572 12604
+ 12529 12537
+ 5698 12606
= 12607 6327
= 12606 1
+ 5566 11353
+ 5566 12610
+ 5563 12611
+ 5563 12612
+ 5572 12613
+ 5591 11375
+ 5591 12615
+ 5692 12616
+ 5692 12617
+ 5698 12618
= 12619 1
+ 5572 12612
+ 5563 12621
+ 5698 12617
+ 5692 12623
= 12624 5952
= 12623 1
+ 5572 12611
+ 5563 12627
+ 5698 12616
+ 5692 12629
= 12630 5952
= 12629 1
+ 5572 12610
+ 5566 12633
+ 5698 12615
+ 5591 12635
= 12636 6078
spec 12582 11353 12583
refl 12634
law 12639
subst 12637 12633 12552 12638 12640
spec 12582 12610 12583
subst 12632 12634 12553 12641 12642
refl 12628
law 12644
subst 12631 12627 12553 12643 12645
spec 12595 12611 12596
subst 12626 12628 12554 12646 12647
refl 12622
law 12649
subst 12625 12621 12554 12648 12650
spec 12595 12612 12596
subst 12620 12622 12555 12651 12652
+ 11351 12527
+ 5572 12654
+ 11373 12537
+ 5698 12656
= 12657 6327
= 12656 1
+ 5575 11350
+ 5575 12660
+ 5566 12661
+ 5566 12662
+ 5563 12663
+ 5563 12664
+ 5585 12665
+ 5700 11372
+ 5700 12667
+ 5591 12668
+ 5591 12669
+ 5692 12670
+ 5692 12671
+ 5702 12672
= 12673 1
+ 5585 12664
+ 5563 12675
+ 5702 12671
+ 5692 12677
= 12678 5952
= 12677 1
+ 5585 12663
+ 5563 12681
+ 5702 12670
+ 5692 12683
= 12684 5952
= 12683 1
+ 5585 12662
+ 5566 12687
+ 5702 12669
+ 5591 12689
= 12690 6078
= 12689 1
+ 5585 12661
+ 5566 12693
+ 5702 12668
+ 5591 12695
= 12696 6078
= 12695 1
+ 5585 12660
+ 5575 12699
+ 5702 12667
+ 5700 12701
= 12702 6453
+ 5702 6453
+ 5700 6614
= 12704 12705
spec 6623 5575 6624
spec 12706 11350 12707
refl 12700
law 12709
subst 12703 12699 11352 12708 12710
spec 12706 12660 12707
subst 12698 12700 11353 12711 12712
refl 12694
law 12714
subst 12697 12693 11353 12713 12715
+ 5702 6078
+ 5591 6614
= 12717 12718
spec 6623 5566 6624
spec 12719 12661 12720
subst 12692 12694 12610 12716 12721
refl 12688
law 12723
subst 12691 12687 12610 12722 12724
spec 12719 12662 12720
subst 12686 12688 12611 12725 12726
refl 12682
law 12728
subst 12685 12681 12611 12727 12729
+ 5702 5952
+ 5692 6614
= 12731 12732
spec 6623 5563 6624
spec 12733 12663 12734
subst 12680 12682 12612 12730 12735
refl 12676
law 12737
subst 12679 12675 12612 12736 12738
spec 12733 12664 12734
subst 12674 12676 12613 12739 12740
+ 11350 12527
+ 5585 12742
+ 11372 12537
+ 5702 12744
= 12745 6614
= 12744 1
+ 5575 11349
+ 5575 12748
+ 5566 12749
+ 5566 12750
+ 5563 12751
+ 5563 12752
+ 5585 12753
+ 5700 11371
+ 5700 12755
+ 5591 12756
+ 5591 12757
+ 5692 12758
+ 5692 12759
+ 5702 12760
= 12761 1
+ 5585 12752
+ 5563 12763
+ 5702 12759
+ 5692 12765
= 12766 5952
= 12765 1
+ 5585 12751
+ 5563 12769
+ 5702 12758
+ 5692 12771
= 12772 5952
= 12771 1
+ 5585 12750
+ 5566 12775
+ 5702 12757
+ 5591 12777
= 12778 6078
= 12777 1
+ 5585 12749
+ 5566 12781
+ 5702 12756
+ 5591 12783
= 12784 6078
= 12783 1
+ 5585 12748
+ 5575 12787
+ 5702 12755
+ 5700 12789
= 12790 6453
spec 12706 11349 12707
refl 12788
law 12793
subst 12791 12787 12660 12792 12794
spec 12706 12748 12707
subst 12786 12788 12661 12795 12796
refl 12782
law 12798
subst 12785 12781 12661 12797 12799
spec 12719 12749 12720
subst 12780 12782 12662 12800 12801
refl 12776
law 12803
subst 12779 12775 12662 12802 12804
spec 12719 12750 12720
subst 12774 12776 12663 12805 12806
refl 12770
law 12808
subst 12773 12769 12663 12807 12809
spec 12733 12751 12734
subst 12768 12770 12664 12810 12811
refl 12764
law 12813
subst 12767 12763 12664 12812 12814
spec 12733 12752 12734
subst 12762 12764 12665 12815 12816
+ 11349 12527
+ 5585 12818
+ 11371 12537
+ 5702 12820
= 12821 6614
= 12820 1
+ 5575 11348
+ 5575 12824
+ 5566 12825
+ 5566 12826
+ 5563 12827
+ 5563 12828
+ 5589 12829
+ 5700 11370
+ 5700 12831
+ 5591 12832
+ 5591 12833
+ 5692 12834
+ 5692 12835
+ 5704 12836
= 12837 1
+ 5589 12828
+ 5563 12839
+ 5704 12835
+ 5692 12841
= 12842 5952
= 12841 1
+ 5589 12827
+ 5563 12845
+ 5704 12834
+ 5692 12847
= 12848 5952
= 12847 1
+ 5589 12826
+ 5566 12851
+ 5704 12833
+ 5591 12853
= 12854 6078
= 12853 1
+ 5589 12825
+ 5566 12857
+ 5704 12832
+ 5591 12859
= 12860 6078
= 12859 1
+ 5589 12824
+ 5575 12863
+ 5704 12831
+ 5700 12865
= 12866 6453
+ 5704 6453
+ 5700 7101
= 12868 12869
spec 7110 5575 7111
spec 12870 11348 12871
refl 12864
law 12873
subst 12867 12863 12748 12872 12874
spec 12870 12824 12871
subst 12862 12864 12749 12875 12876
refl 12858
law 12878
subst 12861 12857 12749 12877 12879
+ 5704 6078
+ 5591 7101
= 12881 12882
spec 7110 5566 7111
spec 12883 12825 12884
subst 12856 12858 12750 12880 12885
refl 12852
law 12887
subst 12855 12851 12750 12886 12888
spec 12883 12826 12884
subst 12850 12852 12751 12889 12890
refl 12846
law 12892
subst 12849 12845 12751 12891 12893
+ 5704 5952
+ 5692 7101
= 12895 12896
spec 7110 5563 7111
spec 12897 12827 12898
subst 12844 12846 12752 12894 12899
refl 12840
law 12901
subst 12843 12839 12752 12900 12902
spec 12897 12828 12898
subst 12838 12840 12753 12903 12904
+ 11348 12527
+ 5589 12906
+ 11370 12537
+ 5704 12908
= 12909 7101
= 12908 1
+ 5575 11347
+ 5575 12912
+ 5566 12913
+ 5566 12914
+ 5563 12915
+ 5563 12916
+ 5589 12917
+ 5700 11369
+ 5700 12919
+ 5591 12920
+ 5591 12921
+ 5692 12922
+ 5692 12923
+ 5704 12924
= 12925 1
+ 5589 12916
+ 5563 12927
+ 5704 12923
+ 5692 12929
= 12930 5952
= 12929 1
+ 5589 12915
+ 5563 12933
+ 5704 12922
+ 5692 12935
= 12936 5952
= 12935 1
+ 5589 12914
+ 5566 12939
+ 5704 12921
+ 5591 12941
= 12942 6078
= 12941 1
+ 5589 12913
+ 5566 12945
+ 5704 12920
+ 5591 12947
= 12948 6078
= 12947 1
+ 5589 12912
+ 5575 12951
+ 5704 12919
+ 5700 12953
= 12954 6453
spec 12870 11347 12871
refl 12952
law 12957
subst 12955 12951 12824 12956 12958
spec 12870 12912 12871
subst 12950 12952 12825 12959 12960
refl 12946
law 12962
subst 12949 12945 12825 12961 12963
spec 12883 12913 12884
subst 12944 12946 12826 12964 12965
refl 12940
law 12967
subst 12943 12939 12826 12966 12968
spec 12883 12914 12884
subst 12938 12940 12827 12969 12970
refl 12934
law 12972
subst 12937 12933 12827 12971 12973
spec 12897 12915 12898
subst 12932 12934 12828 12974 12975
refl 12928
law 12977
subst 12931 12927 12828 12976 12978
spec 12897 12916 12898
subst 12926 12928 12829 12979 12980
+ 11347 12527
+ 5589 12982
+ 11369 12537
+ 5704 12984
= 12985 7101
= 12984 1
+ 5575 11346
+ 5575 12988
+ 5566 12989
+ 5566 12990
+ 5563 12991
+ 5563 12992
+ 5591 12993
+ 5700 11368
+ 5700 12995
+ 5591 12996
+ 5591 12997
+ 5692 12998
+ 5692 12999
+ 5706 13000
= 13001 1
+ 5591 12992
+ 5563 13003
+ 5706 12999
+ 5692 13005
= 13006 5952
= 13005 1
+ 5591 12991
+ 5563 13009
+ 5706 12998
+ 5692 13011
= 13012 5952
= 13011 1
+ 5591 12990
+ 5566 13015
+ 5706 12997
+ 5591 13017
= 13018 6078
= 13017 1
+ 5591 12989
+ 5566 13021
+ 5706 12996
+ 5591 13023
= 13024 6078
= 13023 1
+ 5591 12988
+ 5575 13027
+ 5706 12995
+ 5700 13029
= 13030 6453
+ 5706 6453
+ 5700 6082
= 13032 13033
spec 7354 5575 7355
spec 13034 11346 13035
refl 13028
law 13037
subst 13031 13027 12912 13036 13038
spec 13034 12988 13035
subst 13026 13028 12913 13039 13040
refl 13022
law 13042
subst 13025 13021 12913 13041 13043
+ 5706 6078
+ 5591 6082
= 13045 13046
spec 7354 5566 7355
spec 13047 12989 13048
subst 13020 13022 12914 13044 13049
refl 13016
law 13051
subst 13019 13015 12914 13050 13052
spec 13047 12990 13048
subst 13014 13016 12915 13053 13054
refl 13010
law 13056
subst 13013 13009 12915 13055 13057
+ 5706 5952
+ 5692 6082
= 13059 13060
spec 7354 5563 7355
spec 13061 12991 13062
subst 13008 13010 12916 13058 13063
refl 13004
law 13065
subst 13007 13003 12916 13064 13066
spec 13061 12992 13062
subst 13002 13004 12917 13067 13068
+ 11346 12527
+ 5591 13070
+ 11368 12537
+ 5706 13072
= 13073 6082
= 13072 1
+ 5575 5654
+ 5575 13076
+ 5566 13077
+ 5566 13078
+ 5563 13079
+ 5563 13080
+ 5591 13081
+ 5700 5711
+ 5700 13083
+ 5591 13084
+ 5591 13085
+ 5692 13086
+ 5692 13087
+ 5706 13088
= 13089 1
+ 5591 13080
+ 5563 13091
+ 5706 13087
+ 5692 13093
= 13094 5952
= 13093 1
+ 5591 13079
+ 5563 13097
+ 5706 13086
+ 5692 13099
= 13100 5952
= 13099 1
+ 5591 13078
+ 5566 13103
+ 5706 13085
+ 5591 13105
= 13106 6078
= 13105 1
+ 5591 13077
+ 5566 13109
+ 5706 13084
+ 5591 13111
= 13112 6078
= 13111 1
+ 5591 13076
+ 5575 13115
+ 5706 13083
+ 5700 13117
= 13118 6453
spec 13034 5654 13035
refl 13116
law 13121
subst 13119 13115 12988 13120 13122
spec 13034 13076 13035
subst 13114 13116 12989 13123 13124
refl 13110
law 13126
subst 13113 13109 12989 13125 13127
spec 13047 13077 13048
subst 13108 13110 12990 13128 13129
refl 13104
law 13131
subst 13107 13103 12990 13130 13132
spec 13047 13078 13048
subst 13102 13104 12991 13133 13134
refl 13098
law 13136
subst 13101 13097 12991 13135 13137
spec 13061 13079 13062
subst 13096 13098 12992 13138 13139
refl 13092
law 13141
subst 13095 13091 12992 13140 13142
spec 13061 13080 13062
subst 13090 13092 12993 13143 13144
+ 5654 12527
+ 5591 13146
+ 5711 12537
+ 5706 13148
= 13149 6082
= 13148 1
+ 5575 5603
+ 5575 13152
+ 5566 13153
+ 5566 13154
+ 5563 13155
+ 5563 13156
+ 5603 13157
+ 5700 5710
+ 5700 13159
+ 5591 13160
+ 5591 13161
+ 5692 13162
+ 5692 13163
+ 5710 13164
= 13165 1
+ 5603 13156
+ 5563 13167
+ 5710 13163
+ 5692 13169
= 13170 5952
= 13169 1
+ 5603 13155
+ 5563 13173
+ 5710 13162
+ 5692 13175
= 13176 5952
= 13175 1
+ 5603 13154
+ 5566 13179
+ 5710 13161
+ 5591 13181
= 13182 6078
= 13181 1
+ 5603 13153
+ 5566 13185
+ 5710 13160
+ 5591 13187
= 13188 6078
= 13187 1
+ 5603 13152
+ 5575 13191
+ 5710 13159
+ 5700 13193
= 13194 6453
+ 5710 6453
+ 5700 6862
= 13196 13197
spec 7999 5575 8000
spec 13198 5603 13199
refl 13192
law 13201
subst 13195 13191 13076 13200 13202
spec 13198 13152 13199
subst 13190 13192 13077 13203 13204
refl 13186
law 13206
subst 13189 13185 13077 13205 13207
+ 5710 6078
+ 5591 6862
= 13209 13210
spec 7999 5566 8000
spec 13211 13153 13212
subst 13184 13186 13078 13208 13213
refl 13180
law 13215
subst 13183 13179 13078 13214 13216
spec 13211 13154 13212
subst 13178 13180 13079 13217 13218
refl 13174
law 13220
subst 13177 13173 13079 13219 13221
+ 5710 5952
+ 5692 6862
= 13223 13224
spec 7999 5563 8000
spec 13225 13155 13226
subst 13172 13174 13080 13222 13227
refl 13168
law 13229
subst 13171 13167 13080 13228 13230
spec 13225 13156 13226
subst 13166 13168 13081 13231 13232
+ 5603 12527
+ 5603 13234
+ 5710 12537
+ 5710 13236
= 13237 6862
= 13236 1
+ 5603 12526
+ 5563 13240
+ 5710 12536
+ 5692 13242
= 13243 5952
= 13242 1
+ 5603 12525
+ 5563 13246
+ 5710 12535
+ 5692 13248
= 13249 5952
= 13248 1
+ 5603 12524
+ 5566 13252
+ 5710 12534
+ 5591 13254
= 13255 6078
= 13254 1
+ 5603 12523
+ 5566 13258
+ 5710 12533
+ 5591 13260
= 13261 6078
= 13260 1
+ 5603 5575
+ 5575 13264
+ 5710 5700
+ 5700 13266
= 13267 6453
spec 11917 5575 11918
refl 13265
law 13270
subst 13268 13264 13152 13269 13271
spec 13198 5575 13199
subst 13263 13265 13153 13272 13273
refl 13259
law 13275
subst 13262 13258 13153 13274 13276
spec 13211 12523 13212
subst 13257 13259 13154 13277 13278
refl 13253
law 13280
subst 13256 13252 13154 13279 13281
spec 13211 12524 13212
subst 13251 13253 13155 13282 13283
refl 13247
law 13285
subst 13250 13246 13155 13284 13286
spec 13225 12525 13226
subst 13245 13247 13156 13287 13288
refl 13241
law 13290
subst 13244 13240 13156 13289 13291
spec 13225 12526 13226
subst 13239 13241 13157 13292 13293
refl 13235
law 13295
subst 13238 13234 13157 13294 13296
spec 8234 12527 8240
subst 13151 13235 13158 13297 13298
subst 13151 13158 13081 13233 13299
refl 13147
law 13301
subst 13150 13146 13081 13300 13302
spec 11956 12527 11957
subst 13075 13147 13082 13303 13304
subst 13075 13082 12993 13145 13305
refl 13071
law 13307
subst 13074 13070 12993 13306 13308
spec 11966 12527 11967
subst 12987 13071 12994 13309 13310
subst 12987 12994 12917 13069 13311
refl 12983
law 13313
subst 12986 12982 12917 13312 13314
spec 11976 12527 11977
subst 12911 12983 12918 13315 13316
subst 12911 12918 12829 12981 13317
refl 12907
law 13319
subst 12910 12906 12829 13318 13320
spec 11986 12527 11987
subst 12823 12907 12830 13321 13322
subst 12823 12830 12753 12905 13323
refl 12819
law 13325
subst 12822 12818 12753 13324 13326
spec 11996 12527 11997
subst 12747 12819 12754 13327 13328
subst 12747 12754 12665 12817 13329
refl 12743
law 13331
subst 12746 12742 12665 13330 13332
spec 12006 12527 12007
subst 12659 12743 12666 13333 13334
subst 12659 12666 12613 12741 13335
refl 12655
law 13337
subst 12658 12654 12613 13336 13338
+ 12529 1
+ 5698 12004
= 13340 13341
spec 8403 11351 8404
spec 13342 12527 13343
subst 12609 12655 12614 13339 13344
subst 12609 12614 12555 12653 13345
refl 12605
law 13347
subst 12608 12604 12555 13346 13348
+ 12530 1
+ 5698 13340
= 13350 13351
spec 8403 12519 8404
spec 13352 12527 13353
subst 12551 12605 12556 13349 13354
subst 12551 12556 11359 12603 13355
refl 12547
law 13357
subst 12550 12546 11359 13356 13358
+ 12531 1
+ 5587 13350
= 13360 13361
spec 8503 12520 8504
spec 13362 12527 13363
subst 12545 12547 11360 13359 13364
refl 12541
law 13366
subst 12544 12540 11360 13365 13367
+ 12532 1
+ 5587 13360
= 13369 13370
spec 8503 12521 8504
spec 13371 12527 13372
subst 12539 12541 11361 13368 13373
+ 12522 5470
+ 12532 5498
= 13376 13369
= 5498 1
+ 5566 5575
+ 5563 13379
* 547 13380
+ 5591 5700
+ 5692 13382
* 547 13383
= 13384 1
+ 13380 13380
+ 13383 13383
= 13387 1
+ 13379 13380
+ 5563 13389
+ 13382 13383
+ 5692 13391
= 13392 5952
= 13391 1
+ 5563 12524
+ 5566 13395
+ 5591 5952
+ 5692 6078
= 13397 13398
spec 6085 5563 6086
spec 13399 12524 13400
+ 5575 13380
+ 5566 13402
+ 5700 13383
+ 5591 13404
= 13405 6078
= 13404 1
+ 5575 13379
+ 5563 13408
+ 5700 13382
+ 5692 13410
= 13411 5952
+ 5700 6078
+ 5591 6453
= 13413 13414
spec 6462 5566 6463
spec 13415 5575 13416
refl 13409
law 13418
subst 13412 13408 12524 13417 13419
+ 5700 5952
+ 5692 6453
= 13421 13422
spec 6462 5563 6463
spec 13423 13379 13424
subst 13407 13409 13395 13420 13425
refl 13403
law 13427
subst 13406 13402 13395 13426 13428
+ 13382 1
= 13430 13414
spec 8453 5575 8454
spec 13431 13380 13432
subst 13394 13403 13396 13429 13433
subst 13394 13396 12526 13401 13434
refl 13390
law 13436
subst 13393 13389 12526 13435 13437
+ 13383 1
+ 5692 13430
= 13439 13440
spec 8478 13379 8479
spec 13441 13380 13442
subst 13388 13390 12527 13438 13443
* 51 13380
+ 13445 13445
* 51 13383
+ 13447 13447
= 13448 1
+ 13380 13445
+ 13383 13447
= 13451 13439
= 13447 1
* 51 5563
* 51 13379
+ 13454 13455
* 51 5692
* 51 13382
+ 13457 13458
= 13459 1
+ 5563 13455
+ 5692 13458
= 13462 5952
= 13458 1
* 51 5566
* 51 5575
+ 13465 13466
* 51 5591
* 51 5700
+ 13468 13469
= 13470 1
+ 5566 13466
+ 5591 13469
= 13473 6078
spec 53 5575 452
refl 13472
law 13476
subst 13474 13466 5575 13475 13477
+ 1 13469
= 13470 13479
spec 53 5566 452
refl 13467
law 13482
subst 13480 13465 5566 13481 13483
subst 13471 13472 13379 13478 13484
* 51 6078
+ 13468 52
= 13486 13487
spec 1623 5566 1624
spec 13488 5575 13489
subst 13464 13467 13379 13485 13490
refl 13461
law 13492
subst 13463 13455 13379 13491 13493
+ 1 13458
= 13459 13495
spec 53 5563 452
refl 13456
law 13498
subst 13496 13454 5563 13497 13499
subst 13460 13461 13380 13494 13500
* 51 5952
+ 13457 52
= 13502 13503
spec 1623 5563 1624
spec 13504 13379 13505
subst 13453 13456 13380 13501 13506
refl 13450
law 13508
subst 13452 13445 13380 13507 13509
+ 1 13447
= 13448 13511
refl 13446
law 13513
subst 13512 13445 13380 13507 13514
subst 13449 13450 13386 13510 13515
spec 588 13380 595
subst 13385 13446 13386 13516 13517
subst 13385 13386 12527 13444 13518
* 547 5469
* 547 5497
= 13521 563
= 5497 1
+ 10835 10304
+ 9635 13524
* 13525 10167
+ 10304 5564
+ 9638 13527
* 13528 9635
= 13529 1
* 9635 10167
* 13524 10167
+ 13531 13532
* 9638 9635
* 13527 9635
+ 13534 13535
= 13536 1
+ 5563 13532
+ 5692 13535
= 13539 5952
= 13535 1
* 10835 10167
* 10304 10167
+ 13542 13543
* 10304 9635
* 5564 9635
+ 13545 13546
= 13547 1
+ 5566 13543
+ 5591 13546
= 13550 6078
= 13546 1
* 124 5573
* 215 13553
* 225 5562
= 13555 1
* 124 215
* 13557 5573
* 10931 1
* 222 9418
= 13559 13560
spec 9761 215 9762
spec 13561 5573 13562
* 4655 5573
* 239 5561
* 1 5561
= 13565 13566
spec 12298 124 12299
refl 13564
law 13569
subst 13567 4655 13557 13568 13570
= 1 13565
* 239 1
* 225 2973
= 13573 13574
spec 9430 124 9431
spec 13575 5573 13576
subst 13572 13564 13554 13577 13570
subst 13556 13564 13558 13571 13578
subst 13556 13558 5575 13563 13579
* 221 10167
* 215 13581
* 218 9635
* 225 13583
= 13584 9418
= 13583 1
* 10594 218
spec 10605 218 10606
* 236 218
* 258 214
= 13590 9898
refl 13589
law 13592
subst 13591 236 10594 10610 13593
= 1 13590
spec 10617 218 10618
subst 13595 13589 13581 13596 13593
subst 13586 13589 13587 13594 13597
subst 13586 13587 13553 13588 13598
refl 13582
law 13600
subst 13585 13581 13553 13599 13601
spec 10320 10167 10321
subst 13552 13582 13554 13602 13603
subst 13552 13554 5575 13580 13604
refl 13549
law 13606
subst 13551 13543 5575 13605 13607
+ 1 13546
= 13547 13609
= 13545 1
* 124 5564
* 219 13612
* 222 5567
* 215 13614
= 13615 1
* 124 219
* 13617 5564
* 222 215
* 13619 1
* 222 3306
= 13620 13621
spec 9761 219 9762
spec 13622 5564 13623
* 4022 5564
* 4190 5567
* 1 5567
= 13626 13627
= 3306 9595
spec 63 219 452
spec 13629 124 13630
refl 13625
law 13632
subst 13628 4022 13617 13631 13633
= 1 13626
* 4190 1
* 215 2973
= 13636 13637
spec 9541 124 9542
spec 13638 5564 13639
subst 13635 13625 13613 13640 13633
subst 13616 13625 13618 13634 13641
subst 13616 13618 5566 13624 13642
* 225 10167
* 219 13644
* 221 9635
* 215 13646
= 13647 3306
= 13646 1
* 11021 218
spec 11032 218 11033
* 226 218
* 223 214
= 13653 9898
refl 13652
law 13655
subst 13654 226 11021 11037 13656
= 1 13653
spec 11044 218 11045
subst 13658 13652 13644 13659 13656
subst 13649 13652 13650 13657 13660
subst 13649 13650 13612 13651 13661
refl 13645
law 13663
subst 13648 13644 13612 13662 13664
spec 10846 10167 10847
subst 13611 13645 13613 13665 13666
subst 13611 13613 5566 13643 13667
refl 13544
law 13669
subst 13610 13542 5566 13668 13670
subst 13548 13549 13379 13608 13671
* 13527 1
+ 10844 10317
= 13673 13674
+ 5564 5
* 13676 1
+ 10317 56
= 13677 13678
all 13679
spec 77 10835 452
spec 13680 10304 13681
spec 13675 10167 13682
subst 13541 13544 13379 13672 13683
refl 13538
law 13685
subst 13540 13532 13379 13684 13686
+ 1 13535
= 13536 13688
= 13534 1
* 124 5561
* 222 13691
* 222 5690
* 219 13693
= 13694 1
* 124 222
* 13696 5561
* 222 219
* 13698 1
* 222 3217
= 13699 13700
spec 9761 222 9762
spec 13701 5561 13702
* 222 124
* 13704 5561
* 219 222
* 13706 5690
* 1 5690
= 13707 13708
= 3217 3357
spec 63 222 452
spec 13710 124 13711
refl 13705
law 13713
subst 13709 13704 13696 13712 13714
= 1 13707
* 13706 1
* 219 2973
= 13717 13718
spec 9655 124 9656
spec 13719 5561 13720
subst 13716 13705 13692 13721 13714
subst 13695 13705 13697 13715 13722
subst 13695 13697 5563 13703 13723
* 214 10167
* 222 13725
* 4610 9635
* 219 13727
= 13728 3217
= 13727 1
* 124 4913
* 222 4958
= 13732 2973
spec 9438 218 9439
refl 13731
law 13735
subst 13733 4913 5561 13734 13736
* 9741 218
spec 9757 218 9763
* 257 218
* 4730 214
= 13741 9898
refl 13740
law 13743
subst 13742 257 9741 9768 13744
= 1 13741
spec 9775 218 9776
subst 13746 13740 13725 13747 13744
subst 13730 13740 13738 13745 13748
subst 13730 13738 13731 13739 13749
subst 13730 13731 13691 13737 13750
refl 13726
law 13752
subst 13729 13725 13691 13751 13753
spec 9651 10167 9657
subst 13690 13726 13692 13754 13755
subst 13690 13692 5563 13724 13756
refl 13533
law 13758
subst 13689 13531 5563 13757 13759
subst 13537 13538 13380 13687 13760
* 13528 1
+ 9649 13673
= 13762 13763
* 215 4660
+ 13765 5
* 13766 1
* 13765 1
+ 13768 56
= 13767 13769
all 13770
spec 77 9635 452
spec 13771 13524 13772
spec 13764 10167 13773
subst 13530 13533 13380 13761 13774
* 13525 251
* 13528 245
= 13777 13762
refl 13776
law 13779
subst 13778 251 10167 10183 13780
* 1 245
= 5497 13782
= 4822 1
+ 9635 10304
+ 13785 10835
+ 9638 5564
+ 13787 10304
= 13788 1
+ 10304 10835
+ 9635 13790
+ 5564 10304
+ 9638 13792
+ 9638 1
= 13793 13794
+ 5564 1
+ 1 5564
= 13796 13797
spec 15 10304 452
spec 13798 10835 13799
refl 13791
law 13801
subst 13795 13790 13524 13800 13802
+ 13787 1
+ 9638 13796
= 13804 13805
+ 13766 1
+ 13765 8
= 13807 13808
all 13809
spec 23 9635 452
spec 13810 10304 13811
spec 13806 10835 13812
subst 13789 13791 13525 13803 13813
+ 13785 248
+ 13787 246
= 13816 13804
refl 13815
law 13818
subst 13817 248 10835 10851 13819
+ 1 246
= 4822 13821
= 4821 1
+ 9635 246
+ 9638 4820
= 13825 13794
refl 13824
law 13827
subst 13826 246 10304 10329 13828
+ 1 4820
= 4821 13830
refl 247
law 13832
subst 13831 245 9635 9662 13833
subst 13823 13824 13785 13829 13834
refl 249
law 13836
subst 13822 247 13785 13835 13837
subst 13784 13815 13786 13820 13838
subst 13784 13786 13525 13814 13839
refl 5469
law 13841
subst 13783 249 13525 13840 13842
subst 13523 13776 13526 13781 13843
subst 13523 13526 13380 13775 13844
refl 13520
law 13846
subst 13522 5469 13380 13845 13847
* 1 5497
= 5498 13849
refl 5470
law 13851
subst 13850 201 547 701 13852
subst 13378 13520 13381 13848 13853
subst 13378 13381 12527 13519 13854
refl 13375
law 13856
subst 13377 5470 12527 13855 13857
+ 1 5498
= 5499 13859
= 5496 1
+ 5572 11347
+ 5572 13862
+ 5589 5589
+ 5585 13864
+ 5585 13865
+ 5560 13866
+ 5560 13867
+ 13863 13868
+ 5698 11369
+ 5698 13870
+ 5704 5704
+ 5702 13872
+ 5702 13873
+ 5587 13874
+ 5587 13875
+ 13871 13876
= 13877 1
+ 5560 12519
+ 5560 13879
+ 5572 13880
+ 5587 12529
+ 5587 13882
+ 5698 13883
= 13884 1
+ 5572 13879
+ 5560 13886
+ 5698 13882
+ 5587 13888
= 13889 5829
+ 5698 5829
+ 5587 6327
= 13891 13892
spec 6337 5560 6338
spec 13893 12519 13894
refl 13887
law 13896
subst 13890 13886 12521 13895 13897
spec 13893 13879 13894
subst 13885 13887 12522 13898 13899
+ 13862 13868
+ 5572 13901
+ 13870 13876
+ 5698 13903
= 13904 6327
= 13903 1
+ 5560 11351
+ 5560 13907
+ 5572 13908
+ 5587 11373
+ 5587 13910
+ 5698 13911
= 13912 1
+ 5572 13907
+ 5560 13914
+ 5698 13910
+ 5587 13916
= 13917 5829
spec 13893 11351 13894
refl 13915
law 13920
subst 13918 13914 13879 13919 13921
spec 13893 13907 13894
subst 13913 13915 13880 13922 13923
+ 11347 13868
+ 5572 13925
+ 11369 13876
+ 5698 13927
= 13928 6327
= 13927 1
+ 5589 11346
+ 5589 13931
+ 5585 13932
+ 5585 13933
+ 5560 13934
+ 5560 13935
+ 5591 13936
+ 5704 11368
+ 5704 13938
+ 5702 13939
+ 5702 13940
+ 5587 13941
+ 5587 13942
+ 5706 13943
= 13944 1
+ 5591 13935
+ 5560 13946
+ 5706 13942
+ 5587 13948
= 13949 5829
= 13948 1
+ 5591 13934
+ 5560 13952
+ 5706 13941
+ 5587 13954
= 13955 5829
= 13954 1
+ 5591 13933
+ 5585 13958
+ 5706 13940
+ 5702 13960
= 13961 6614
= 13960 1
+ 5591 13932
+ 5585 13964
+ 5706 13939
+ 5702 13966
= 13967 6614
= 13966 1
+ 5591 13931
+ 5589 13970
+ 5706 13938
+ 5704 13972
= 13973 7101
+ 5706 7101
+ 5704 6082
= 13975 13976
spec 7354 5589 7355
spec 13977 11346 13978
refl 13971
law 13980
subst 13974 13970 11348 13979 13981
spec 13977 13931 13978
subst 13969 13971 11349 13982 13983
refl 13965
law 13985
subst 13968 13964 11349 13984 13986
+ 5706 6614
+ 5702 6082
= 13988 13989
spec 7354 5585 7355
spec 13990 13932 13991
subst 13963 13965 11350 13987 13992
refl 13959
law 13994
subst 13962 13958 11350 13993 13995
spec 13990 13933 13991
subst 13957 13959 11351 13996 13997
refl 13953
law 13999
subst 13956 13952 11351 13998 14000
+ 5706 5829
+ 5587 6082
= 14002 14003
spec 7354 5560 7355
spec 14004 13934 14005
subst 13951 13953 13907 14001 14006
refl 13947
law 14008
subst 13950 13946 13907 14007 14009
spec 14004 13935 14005
subst 13945 13947 13908 14010 14011
+ 11346 13868
+ 5591 14013
+ 11368 13876
+ 5706 14015
= 14016 6082
= 14015 1
+ 5589 5654
+ 5589 14019
+ 5585 14020
+ 5585 14021
+ 5560 14022
+ 5560 14023
+ 5591 14024
+ 5704 5711
+ 5704 14026
+ 5702 14027
+ 5702 14028
+ 5587 14029
+ 5587 14030
+ 5706 14031
= 14032 1
+ 5591 14023
+ 5560 14034
+ 5706 14030
+ 5587 14036
= 14037 5829
= 14036 1
+ 5591 14022
+ 5560 14040
+ 5706 14029
+ 5587 14042
= 14043 5829
= 14042 1
+ 5591 14021
+ 5585 14046
+ 5706 14028
+ 5702 14048
= 14049 6614
= 14048 1
+ 5591 14020
+ 5585 14052
+ 5706 14027
+ 5702 14054
= 14055 6614
= 14054 1
+ 5591 14019
+ 5589 14058
+ 5706 14026
+ 5704 14060
= 14061 7101
spec 13977 5654 13978
refl 14059
law 14064
subst 14062 14058 13931 14063 14065
spec 13977 14019 13978
subst 14057 14059 13932 14066 14067
refl 14053
law 14069
subst 14056 14052 13932 14068 14070
spec 13990 14020 13991
subst 14051 14053 13933 14071 14072
refl 14047
law 14074
subst 14050 14046 13933 14073 14075
spec 13990 14021 13991
subst 14045 14047 13934 14076 14077
refl 14041
law 14079
subst 14044 14040 13934 14078 14080
spec 14004 14022 14005
subst 14039 14041 13935 14081 14082
refl 14035
law 14084
subst 14038 14034 13935 14083 14085
spec 14004 14023 14005
subst 14033 14035 13936 14086 14087
+ 5654 13868
+ 5591 14089
+ 5711 13876
+ 5706 14091
= 14092 6082
= 14091 1
+ 5589 5603
+ 5589 14095
+ 5585 14096
+ 5585 14097
+ 5560 14098
+ 5560 14099
+ 5603 14100
+ 5704 5710
+ 5704 14102
+ 5702 14103
+ 5702 14104
+ 5587 14105
+ 5587 14106
+ 5710 14107
= 14108 1
+ 5603 14099
+ 5560 14110
+ 5710 14106
+ 5587 14112
= 14113 5829
= 14112 1
+ 5603 14098
+ 5560 14116
+ 5710 14105
+ 5587 14118
= 14119 5829
= 14118 1
+ 5603 14097
+ 5585 14122
+ 5710 14104
+ 5702 14124
= 14125 6614
= 14124 1
+ 5603 14096
+ 5585 14128
+ 5710 14103
+ 5702 14130
= 14131 6614
= 14130 1
+ 5603 14095
+ 5589 14134
+ 5710 14102
+ 5704 14136
= 14137 7101
+ 5710 7101
+ 5704 6862
= 14139 14140
spec 7999 5589 8000
spec 14141 5603 14142
refl 14135
law 14144
subst 14138 14134 14019 14143 14145
spec 14141 14095 14142
subst 14133 14135 14020 14146 14147
refl 14129
law 14149
subst 14132 14128 14020 14148 14150
+ 5710 6614
+ 5702 6862
= 14152 14153
spec 7999 5585 8000
spec 14154 14096 14155
subst 14127 14129 14021 14151 14156
refl 14123
law 14158
subst 14126 14122 14021 14157 14159
spec 14154 14097 14155
subst 14121 14123 14022 14160 14161
refl 14117
law 14163
subst 14120 14116 14022 14162 14164
+ 5710 5829
+ 5587 6862
= 14166 14167
spec 7999 5560 8000
spec 14168 14098 14169
subst 14115 14117 14023 14165 14170
refl 14111
law 14172
subst 14114 14110 14023 14171 14173
spec 14168 14099 14169
subst 14109 14111 14024 14174 14175
+ 5603 13868
+ 5603 14177
+ 5710 13876
+ 5710 14179
= 14180 6862
= 14179 1
+ 5603 13867
+ 5560 14183
+ 5710 13875
+ 5587 14185
= 14186 5829
= 14185 1
+ 5603 13866
+ 5560 14189
+ 5710 13874
+ 5587 14191
= 14192 5829
= 14191 1
+ 5603 13865
+ 5585 14195
+ 5710 13873
+ 5702 14197
= 14198 6614
= 14197 1
+ 5603 13864
+ 5585 14201
+ 5710 13872
+ 5702 14203
= 14204 6614
= 14203 1
+ 5603 5589
+ 5589 14207
+ 5710 5704
+ 5704 14209
= 14210 7101
spec 11917 5589 11918
refl 14208
law 14213
subst 14211 14207 14095 14212 14214
spec 14141 5589 14142
subst 14206 14208 14096 14215 14216
refl 14202
law 14218
subst 14205 14201 14096 14217 14219
spec 14154 13864 14155
subst 14200 14202 14097 14220 14221
refl 14196
law 14223
subst 14199 14195 14097 14222 14224
spec 14154 13865 14155
subst 14194 14196 14098 14225 14226
refl 14190
law 14228
subst 14193 14189 14098 14227 14229
spec 14168 13866 14169
subst 14188 14190 14099 14230 14231
refl 14184
law 14233
subst 14187 14183 14099 14232 14234
spec 14168 13867 14169
subst 14182 14184 14100 14235 14236
refl 14178
law 14238
subst 14181 14177 14100 14237 14239
spec 8234 13868 8240
subst 14094 14178 14101 14240 14241
subst 14094 14101 14024 14176 14242
refl 14090
law 14244
subst 14093 14089 14024 14243 14245
spec 11956 13868 11957
subst 14018 14090 14025 14246 14247
subst 14018 14025 13936 14088 14248
refl 14014
law 14250
subst 14017 14013 13936 14249 14251
spec 11966 13868 11967
subst 13930 14014 13937 14252 14253
subst 13930 13937 13908 14012 14254
refl 13926
law 14256
subst 13929 13925 13908 14255 14257
+ 13870 1
+ 5698 11964
= 14259 14260
spec 8403 11347 8404
spec 14261 13868 14262
subst 13906 13926 13909 14258 14263
subst 13906 13909 13880 13924 14264
refl 13902
law 14266
subst 13905 13901 13880 14265 14267
+ 13871 1
+ 5698 14259
= 14269 14270
spec 8403 13862 8404
spec 14271 13868 14272
subst 13878 13902 13881 14268 14273
subst 13878 13881 12522 13900 14274
+ 13863 5467
+ 13871 5495
= 14277 14269
= 5495 1
+ 5585 5589
+ 5560 14280
* 547 14281
+ 5702 5704
+ 5587 14283
* 547 14284
= 14285 1
+ 14281 14281
+ 14284 14284
= 14288 1
+ 14280 14281
+ 5560 14290
+ 14283 14284
+ 5587 14292
= 14293 5829
= 14292 1
+ 5560 13865
+ 5585 14296
+ 5702 5829
+ 5587 6614
= 14298 14299
spec 6623 5560 6624
spec 14300 13865 14301
+ 5589 14281
+ 5585 14303
+ 5704 14284
+ 5702 14305
= 14306 6614
= 14305 1
+ 5589 14280
+ 5560 14309
+ 5704 14283
+ 5587 14311
= 14312 5829
+ 5704 6614
+ 5702 7101
= 14314 14315
spec 7110 5585 7111
spec 14316 5589 14317
refl 14310
law 14319
subst 14313 14309 13865 14318 14320
+ 5704 5829
+ 5587 7101
= 14322 14323
spec 7110 5560 7111
spec 14324 14280 14325
subst 14308 14310 14296 14321 14326
refl 14304
law 14328
subst 14307 14303 14296 14327 14329
+ 14283 1
= 14331 14315
spec 8353 5589 8354
spec 14332 14281 14333
subst 14295 14304 14297 14330 14334
subst 14295 14297 13867 14302 14335
refl 14291
law 14337
subst 14294 14290 13867 14336 14338
+ 14284 1
+ 5587 14331
= 14340 14341
spec 8503 14280 8504
spec 14342 14281 14343
subst 14289 14291 13868 14339 14344
* 51 14281
+ 14346 14346
* 51 14284
+ 14348 14348
= 14349 1
+ 14281 14346
+ 14284 14348
= 14352 14340
= 14348 1
* 51 5560
* 51 14280
+ 14355 14356
* 51 14283
+ 12195 14358
= 14359 1
+ 5560 14356
+ 5587 14358
= 14362 5829
= 14358 1
* 51 5585
* 51 5589
+ 14365 14366
* 51 5702
* 51 5704
+ 14368 14369
= 14370 1
+ 5585 14366
+ 5702 14369
= 14373 6614
spec 53 5589 452
refl 14372
law 14376
subst 14374 14366 5589 14375 14377
+ 1 14369
= 14370 14379
spec 53 5585 452
refl 14367
law 14382
subst 14380 14365 5585 14381 14383
subst 14371 14372 14280 14378 14384
* 51 6614
+ 14368 52
= 14386 14387
spec 1623 5585 1624
spec 14388 5589 14389
subst 14364 14367 14280 14385 14390
refl 14361
law 14392
subst 14363 14356 14280 14391 14393
+ 1 14358
= 14359 14395
spec 53 5560 452
refl 14357
law 14398
subst 14396 14355 5560 14397 14399
subst 14360 14361 14281 14394 14400
* 51 5829
+ 12195 52
= 14402 14403
spec 1623 5560 1624
spec 14404 14280 14405
subst 14354 14357 14281 14401 14406
refl 14351
law 14408
subst 14353 14346 14281 14407 14409
+ 1 14348
= 14349 14411
refl 14347
law 14413
subst 14412 14346 14281 14407 14414
subst 14350 14351 14287 14410 14415
spec 588 14281 595
subst 14286 14347 14287 14416 14417
subst 14286 14287 13868 14345 14418
* 547 5466
* 547 5494
= 14421 563
= 5494 1
+ 9520 9877
+ 10594 14424
* 14425 10931
+ 9523 5570
+ 10077 14427
* 14428 10408
= 14429 1
* 10594 10931
* 14424 10931
+ 14431 14432
* 14427 10408
+ 12272 14434
= 14435 1
+ 5560 14432
+ 5587 14434
= 14438 5829
= 14434 1
* 9520 10931
* 9877 10931
+ 14441 14442
* 9523 10408
* 5570 10408
+ 14444 14445
= 14446 1
+ 5585 14442
+ 5702 14445
= 14449 6614
= 14445 1
* 222 5564
* 215 14452
* 225 5568
= 14454 1
* 13619 5564
* 10835 1
* 219 9418
= 14457 14458
spec 9655 215 9656
spec 14459 5564 14460
* 4190 5564
* 248 5567
= 14463 13627
spec 12298 222 12299
refl 14462
law 14466
subst 14464 4190 13619 14465 14467
= 1 14463
* 248 1
* 225 3217
= 14470 14471
spec 9430 222 9431
spec 14472 5564 14473
subst 14469 14462 14453 14474 14467
subst 14455 14462 14456 14468 14475
subst 14455 14456 5589 14461 14476
* 218 10931
* 215 14478
* 225 12398
= 14480 9418
= 12398 1
* 222 4820
= 12404 3217
spec 9900 225 9901
refl 14483
law 14486
subst 14484 4820 5564 14485 14487
* 10077 225
spec 10088 225 10089
* 258 225
= 12413 10752
refl 14491
law 14493
subst 14492 258 10077 10093 14494
= 1 12413
spec 10100 225 10101
subst 14496 14491 14478 14497 14494
subst 14482 14491 14489 14495 14498
subst 14482 14489 14483 14490 14499
subst 14482 14483 14452 14488 14500
refl 14479
law 14502
subst 14481 14478 14452 14501 14503
spec 9893 10931 9894
subst 14451 14479 14453 14504 14505
subst 14451 14453 5589 14477 14506
refl 14448
law 14508
subst 14450 14442 5589 14507 14509
+ 1 14445
= 14446 14511
= 14444 1
* 222 5570
* 219 14514
* 219 5696
* 215 14516
= 14517 1
* 13698 5570
* 12287 1
* 219 3306
= 14520 14521
spec 9655 219 9656
spec 14522 5570 14523
* 13706 5570
* 4744 5696
* 1 5696
= 14526 14527
spec 13629 222 13630
refl 14525
law 14530
subst 14528 13706 13698 14529 14531
= 1 14526
* 4744 1
* 215 3217
= 14534 14535
spec 9541 222 9542
spec 14536 5570 14537
subst 14533 14525 14515 14538 14531
subst 14518 14525 14519 14532 14539
subst 14518 14519 5585 14524 14540
* 214 10931
* 219 14542
* 4610 10408
* 215 14544
= 14545 3306
= 14544 1
* 222 4810
* 219 4848
= 14549 3217
spec 9438 225 9439
refl 14548
law 14552
subst 14550 4810 5570 14551 14553
* 9635 225
spec 9651 225 9657
* 245 225
* 4819 221
= 14558 10752
refl 14557
law 14560
subst 14559 245 9635 9662 14561
= 1 14558
spec 9669 225 9670
subst 14563 14557 14542 14564 14561
subst 14547 14557 14555 14562 14565
subst 14547 14555 14548 14556 14566
subst 14547 14548 14514 14554 14567
refl 14543
law 14569
subst 14546 14542 14514 14568 14570
spec 9536 10931 9543
subst 14513 14543 14515 14571 14572
subst 14513 14515 5585 14541 14573
refl 14443
law 14575
subst 14512 14441 5585 14574 14576
subst 14447 14448 14280 14510 14577
* 14427 1
+ 9534 9890
= 14579 14580
* 225 4660
+ 14582 5
* 14583 1
* 14582 1
+ 14585 56
= 14584 14586
all 14587
spec 77 9520 452
spec 14588 9877 14589
spec 14581 10931 14590
subst 14440 14443 14280 14578 14591
refl 14437
law 14593
subst 14439 14432 14280 14592 14594
+ 1 14434
= 14435 14596
= 12272 1
* 221 10931
* 124 14599
= 12345 2973
= 12344 1
* 222 4732
= 12350 3217
spec 10327 225 10328
refl 14603
law 14606
subst 14604 4732 5558 14605 14607
* 10504 225
spec 10515 225 10516
* 223 225
= 12359 10752
refl 14611
law 14613
subst 14612 223 10504 10520 14614
= 1 12359
spec 10527 225 10528
subst 14616 14611 14599 14617 14614
subst 14602 14611 14609 14615 14618
subst 14602 14609 14603 14610 14619
subst 14602 14603 5559 14608 14620
refl 14600
law 14622
subst 14601 14599 5559 14621 14623
spec 10605 10931 10606
subst 14598 14600 5560 14624 14625
refl 14433
law 14627
subst 14597 14431 5560 14626 14628
subst 14436 14437 14281 14595 14629
* 14428 1
+ 10603 14579
= 14631 14632
+ 9520 5
* 14634 1
+ 10086 56
= 14635 14636
all 14637
spec 77 10594 452
spec 14638 14424 14639
spec 14633 10931 14640
subst 14430 14433 14281 14630 14641
* 14425 239
* 14428 263
= 14644 14631
refl 14643
law 14646
subst 14645 239 10931 10947 14647
* 1 263
= 5494 14649
= 4812 1
+ 14424 10594
+ 14427 10077
= 14653 1
+ 10594 9877
+ 9520 14655
+ 10077 1
+ 9523 14657
+ 9523 1
+ 10077 14659
= 14658 14660
+ 14582 8
+ 14582 1
+ 5 14663
= 14662 14664
all 14665
spec 34 9520 452
spec 14666 10594 14667
spec 14661 9877 14668
+ 9877 10594
+ 9520 14670
+ 5570 10077
+ 9523 14672
= 14673 14659
+ 5570 1
+ 1 5570
= 14675 14676
spec 15 9877 452
spec 14677 10594 14678
refl 14671
law 14680
subst 14674 14670 14655 14679 14681
+ 14427 1
+ 9523 14675
= 14683 14684
+ 14583 1
= 14686 14662
all 14687
spec 23 9520 452
spec 14688 9877 14689
spec 14685 10594 14690
subst 14654 14671 14656 14682 14691
subst 14654 14656 14425 14669 14692
+ 14424 236
+ 14427 258
= 14695 14683
refl 14694
law 14697
subst 14696 236 10594 10610 14698
+ 1 258
= 4812 14700
= 4811 1
+ 9520 234
+ 9523 4810
= 14704 14659
refl 14703
law 14706
subst 14705 234 9877 9902 14707
+ 1 4810
= 4811 14709
refl 235
law 14711
subst 14710 233 9520 9548 14712
subst 14702 14703 14424 14708 14713
refl 237
law 14715
subst 14701 235 14424 14714 14716
subst 14651 14694 14652 14699 14717
subst 14651 14652 14425 14693 14718
refl 5466
law 14720
subst 14650 237 14425 14719 14721
subst 14423 14643 14426 14648 14722
subst 14423 14426 14281 14642 14723
refl 14420
law 14725
subst 14422 5466 14281 14724 14726
* 1 5494
= 5495 14728
refl 5467
law 14730
subst 14729 201 547 701 14731
subst 14279 14420 14282 14727 14732
subst 14279 14282 13868 14419 14733
refl 14276
law 14735
subst 14278 5467 13868 14734 14736
+ 1 5495
= 5496 14738
= 5493 1
+ 5591 5603
+ 5572 14741
* 547 14742
+ 5706 5710
+ 5698 14744
* 547 14745
= 14746 1
+ 14742 14742
+ 14745 14745
= 14749 1
+ 14741 14742
+ 5572 14751
+ 14744 14745
+ 5698 14753
= 14754 6327
= 14753 1
+ 5572 11346
+ 5591 14757
+ 5706 6327
+ 5698 6082
= 14759 14760
spec 7354 5572 7355
spec 14761 11346 14762
+ 5603 14742
+ 5591 14764
+ 5710 14745
+ 5706 14766
= 14767 6082
= 14766 1
+ 5603 14741
+ 5572 14770
+ 5710 14744
+ 5698 14772
= 14773 6327
+ 5710 6082
+ 5706 6862
= 14775 14776
spec 7999 5591 8000
spec 14777 5603 14778
refl 14771
law 14780
subst 14774 14770 11346 14779 14781
+ 5710 6327
+ 5698 6862
= 14783 14784
spec 7999 5572 8000
spec 14785 14741 14786
subst 14769 14771 14757 14782 14787
refl 14765
law 14789
subst 14768 14764 14757 14788 14790
+ 14744 1
= 14792 14776
spec 8278 5603 8279
spec 14793 14742 14794
subst 14756 14765 14758 14791 14795
subst 14756 14758 13862 14763 14796
refl 14752
law 14798
subst 14755 14751 13862 14797 14799
+ 14745 1
+ 5698 14792
= 14801 14802
spec 8403 14741 8404
spec 14803 14742 14804
subst 14750 14752 13863 14800 14805
* 51 14742
+ 14807 14807
* 51 14745
+ 14809 14809
= 14810 1
+ 14742 14807
+ 14745 14809
= 14813 14801
= 14809 1
* 51 5572
* 51 14741
+ 14816 14817
* 51 5698
* 51 14744
+ 14819 14820
= 14821 1
+ 5572 14817
+ 5698 14820
= 14824 6327
= 14820 1
+ 13468 12198
* 51 5706
* 51 5710
+ 14828 14829
= 14830 1
+ 5591 12198
+ 5706 14829
= 14833 6082
spec 53 5603 452
refl 14832
law 14836
subst 14834 12198 5603 14835 14837
+ 1 14829
= 14830 14839
spec 53 5591 452
refl 14827
law 14842
subst 14840 13468 5591 14841 14843
subst 14831 14832 14741 14838 14844
* 51 6082
+ 14828 52
= 14846 14847
spec 1623 5591 1624
spec 14848 5603 14849
subst 14826 14827 14741 14845 14850
refl 14823
law 14852
subst 14825 14817 14741 14851 14853
+ 1 14820
= 14821 14855
spec 53 5572 452
refl 14818
law 14858
subst 14856 14816 5572 14857 14859
subst 14822 14823 14742 14854 14860
* 51 6327
+ 14819 52
= 14862 14863
spec 1623 5572 1624
spec 14864 14741 14865
subst 14815 14818 14742 14861 14866
refl 14812
law 14868
subst 14814 14807 14742 14867 14869
+ 1 14809
= 14810 14871
refl 14808
law 14873
subst 14872 14807 14742 14867 14874
subst 14811 14812 14748 14870 14875
spec 588 14742 595
subst 14747 14808 14748 14876 14877
subst 14747 14748 13863 14806 14878
* 547 5464
* 547 5492
= 14881 563
= 5492 1
+ 10504 9981
+ 11021 14884
* 9407 14885
+ 9981 9407
+ 10504 14887
* 9410 14888
= 14889 1
* 9407 11021
* 9407 14884
+ 14891 14892
* 9410 10504
* 9410 14887
+ 14894 14895
= 14896 1
+ 5572 14892
+ 5698 14895
= 14899 6327
= 14895 1
* 9407 10504
* 9407 9981
+ 14902 14903
* 9410 9981
* 9410 9407
+ 14905 14906
= 14907 1
+ 5591 14903
+ 5706 14906
= 14910 6082
= 14906 1
* 219 5561
* 215 14913
* 215 5690
* 225 14915
= 14916 1
* 12287 5561
spec 12291 5561 12292
* 4744 5561
* 260 5690
= 14921 13708
refl 14920
law 14923
subst 14922 4744 12287 12300 14924
= 1 14921
spec 12307 5561 12308
subst 14926 14920 14914 14927 14924
subst 14917 14920 14918 14925 14928
subst 14917 14918 5603 14919 14929
* 214 9981
* 215 14931
* 4610 9407
* 225 14933
= 14934 9418
= 14933 1
* 219 4913
* 215 4958
= 14938 3306
refl 14937
law 14940
subst 14939 4913 5561 13734 14941
* 9520 218
spec 9536 218 9543
* 233 218
* 4809 214
= 14946 9898
refl 14945
law 14948
subst 14947 233 9520 9548 14949
= 1 14946
spec 9555 218 9556
subst 14951 14945 14931 14952 14949
subst 14936 14945 14943 14950 14953
subst 14936 14943 14937 14944 14954
subst 14936 14937 14913 14942 14955
refl 14932
law 14957
subst 14935 14931 14913 14956 14958
spec 9425 9981 9432
subst 14912 14932 14914 14959 14960
subst 14912 14914 5603 14930 14961
refl 14909
law 14963
subst 14911 14903 5603 14962 14964
+ 1 14906
= 14907 14966
= 14905 1
* 219 5693
* 225 14969
= 14970 1
* 13619 5567
spec 14459 5567 14460
* 248 5693
* 1 5693
= 14974 14975
refl 13626
law 14977
subst 14976 4190 13619 14465 14978
= 1 14974
spec 14472 5567 14473
subst 14980 13626 13615 14981 14978
subst 14971 13626 14972 14979 14982
subst 14971 14972 5591 14973 14983
* 214 10504
* 215 14985
* 4610 9981
* 225 14987
= 14988 9418
= 14987 1
* 222 4858
* 219 4902
= 14992 3217
refl 14991
law 14994
subst 14993 4858 5567 12407 14995
* 9635 221
spec 9651 221 9657
* 245 221
* 4819 218
= 15000 10325
refl 14999
law 15002
subst 15001 245 9635 9662 15003
= 1 15000
spec 9669 221 9670
subst 15005 14999 14985 15006 15003
subst 14990 14999 14997 15004 15007
subst 14990 14997 14991 14998 15008
subst 14990 14991 13614 14996 15009
refl 14986
law 15011
subst 14989 14985 13614 15010 15012
spec 9425 10504 9432
subst 14968 14986 13615 15013 15014
subst 14968 13615 5591 14984 15015
refl 14904
law 15017
subst 14967 14902 5591 15016 15018
subst 14908 14909 14741 14965 15019
+ 9981 1
* 9410 15021
+ 14905 9422
= 15022 15023
* 221 4660
* 15025 8
* 15025 5
* 15025 1
+ 15027 15028
= 15026 15029
all 15030
spec 71 9407 452
spec 15031 10504 15032
spec 15024 9981 15033
subst 14901 14904 14741 15020 15034
refl 14898
law 15036
subst 14900 14892 14741 15035 15037
+ 1 14895
= 14896 15039
= 14894 1
* 124 5570
* 215 15042
* 222 5696
* 225 15044
= 15045 1
* 13557 5570
spec 13561 5570 13562
* 4655 5570
* 239 5696
= 15050 14527
refl 15049
law 15052
subst 15051 4655 13557 13568 15053
= 1 15050
spec 13575 5570 13576
subst 15055 15049 15043 15056 15053
subst 15046 15049 15047 15054 15057
subst 15046 15047 5572 15048 15058
* 214 11021
* 215 15060
* 4610 10504
* 225 15062
= 15063 9418
= 15062 1
* 124 4810
* 222 4848
= 15067 2973
refl 15066
law 15069
subst 15068 4810 5570 14551 15070
* 9741 225
spec 9757 225 9763
* 257 225
* 4730 221
= 15075 10752
refl 15074
law 15077
subst 15076 257 9741 9768 15078
= 1 15075
spec 9775 225 9776
subst 15080 15074 15060 15081 15078
subst 15065 15074 15072 15079 15082
subst 15065 15072 15066 15073 15083
subst 15065 15066 15042 15071 15084
refl 15061
law 15086
subst 15064 15060 15042 15085 15087
spec 9425 11021 9432
subst 15041 15061 15043 15088 15089
subst 15041 15043 5572 15059 15090
refl 14893
law 15092
subst 15040 14891 5572 15091 15093
subst 14897 14898 14742 15038 15094
+ 10504 1
* 9410 15096
+ 14894 9422
= 15097 15098
spec 15031 11021 15032
spec 15099 14884 15100
subst 14890 14893 14742 15095 15101
* 9407 227
* 9410 4803
= 15104 9422
= 4803 1
+ 14884 11021
+ 14887 10504
= 15108 1
+ 11021 9981
+ 10504 15110
+ 9981 15096
+ 10504 15021
= 15112 15113
+ 9407 8
+ 9407 1
+ 5 15116
= 15115 15117
all 15118
spec 34 10504 452
spec 15119 11021 15120
spec 15114 9981 15121
+ 9981 11021
+ 10504 15123
+ 9407 10504
+ 9981 15125
= 15126 15021
+ 1 9407
= 15116 15128
spec 15 9981 452
spec 15129 11021 15130
refl 15124
law 15132
subst 15127 15123 15110 15131 15133
+ 14887 1
+ 9981 15116
= 15135 15136
+ 9407 5
+ 15138 1
= 15139 15115
all 15140
spec 23 10504 452
spec 15141 9981 15142
spec 15137 11021 15143
subst 15109 15124 15111 15134 15144
subst 15109 15111 14885 15122 15145
+ 14884 226
+ 14887 223
= 15148 15135
refl 15147
law 15150
subst 15149 226 11021 11037 15151
+ 1 223
= 4803 15153
= 4802 1
+ 9981 10504
spec 15129 10504 15130
+ 9981 223
+ 9407 220
= 15159 15116
refl 15158
law 15161
subst 15160 223 10504 10520 15162
+ 1 220
= 4802 15164
refl 224
law 15166
subst 15165 220 9981 9997 15167
subst 15155 15158 15156 15163 15168
subst 15155 15156 14884 15157 15169
refl 227
law 15171
subst 15154 224 14884 15170 15172
subst 15106 15147 15107 15152 15173
subst 15106 15107 14885 15146 15174
refl 15103
law 15176
subst 15105 227 14885 15175 15177
* 1 4803
= 5492 15179
refl 5464
law 15181
subst 15180 216 9407 9440 15182
subst 14883 15103 14886 15178 15183
subst 14883 14886 14742 15102 15184
refl 14880
law 15186
subst 14882 5464 14742 15185 15187
* 1 5492
= 5493 15189
refl 5465
law 15191
subst 15190 201 547 701 15192
subst 14740 14880 14743 15188 15193
subst 14740 14743 13863 14879 15194
refl 5468
law 15196
subst 14739 5465 13863 15195 15197
subst 13861 14276 13869 14737 15198
subst 13861 13869 12522 14275 15199
refl 5471
law 15201
subst 13860 5468 12522 15200 15202
subst 12518 13375 12528 13858 15203
subst 12518 12528 11361 13374 15204
refl 5474
law 15206
subst 12517 5471 11361 15205 15207
subst 11345 12105 11367 12515 15208
subst 11345 11367 5676 12104 15209
refl 5476
law 15211
subst 11344 5474 5676 15210 15212
subst 5653 8519 5689 11343 15213
subst 5653 5689 5650 8518 15214
subst 5652 5476 5650 15215 15212
+ 5603 5613
+ 5603 15217
+ 5601 15218
+ 5601 15219
+ 5599 15220
+ 5597 15221
+ 5593 15222
+ 5591 15223
+ 5591 15224
+ 5587 15225
+ 5587 15226
+ 5585 15227
+ 5585 15228
+ 5583 15229
+ 5579 15230
+ 5577 15231
+ 5575 15232
+ 5575 15233
+ 5569 15234
+ 5569 15235
+ 5566 15236
+ 5566 15237
+ 5560 15238
+ 5560 15239
+ 5555 15240
+ 5553 15241
+ 5551 15242
+ 5595 5605
+ 5589 15244
+ 5589 15245
+ 5581 15246
+ 5572 15247
+ 5572 15248
+ 5563 15249
+ 5563 15250
+ 5557 15251
+ 15243 15252
+ 5710 5749
+ 5710 15254
+ 5708 15255
+ 5708 15256
+ 5739 15257
+ 5611 15258
+ 5607 15259
+ 5706 15260
+ 5706 15261
+ 5603 15262
+ 5603 15263
+ 5702 15264
+ 5702 15265
+ 5737 15266
+ 5597 15267
+ 5595 15268
+ 5700 15269
+ 5700 15270
+ 5695 15271
+ 5695 15272
+ 5591 15273
+ 5591 15274
+ 5587 15275
+ 5587 15276
+ 5583 15277
+ 5581 15278
+ 5579 15279
+ 5609 5741
+ 5704 15281
+ 5704 15282
+ 5599 15283
+ 5698 15284
+ 5698 15285
+ 5692 15286
+ 5692 15287
+ 5735 15288
+ 15280 15289
= 15290 1
+ 15242 15252
+ 5551 15292
+ 15279 15289
+ 5579 15294
= 15295 5811
= 15294 1
+ 15241 15252
+ 5553 15298
+ 15278 15289
+ 5581 15300
= 15301 5818
= 15300 1
+ 15240 15252
+ 5555 15304
+ 15277 15289
+ 5583 15306
= 15307 5825
= 15306 1
+ 15239 15252
+ 5560 15310
+ 15276 15289
+ 5587 15312
= 15313 5829
= 15312 1
+ 15238 15252
+ 5560 15316
+ 15275 15289
+ 5587 15318
= 15319 5829
= 15318 1
+ 5563 5641
+ 5563 15322
+ 5557 15323
+ 5566 15324
+ 5692 5796
+ 5692 15326
+ 5735 15327
+ 5591 15328
= 15329 1
+ 5566 15323
+ 5557 15331
+ 5591 15327
+ 5735 15333
= 15334 5827
= 15333 1
+ 5566 15322
+ 5563 15337
+ 5591 15326
+ 5692 15339
= 15340 5952
spec 13399 5641 13400
refl 15338
law 15343
subst 15341 15337 5643 15342 15344
spec 13399 15322 13400
subst 15336 15338 5644 15345 15346
refl 15332
law 15348
subst 15335 15331 5644 15347 15349
spec 6080 15323 6087
subst 15330 15332 5873 15350 15351
+ 15237 15252
+ 5566 15353
+ 15274 15289
+ 5591 15355
= 15356 6078
= 15355 1
+ 5563 5640
+ 5563 15359
+ 5557 15360
+ 5566 15361
+ 5692 5795
+ 5692 15363
+ 5735 15364
+ 5591 15365
= 15366 1
+ 5566 15360
+ 5557 15368
+ 5591 15364
+ 5735 15370
= 15371 5827
= 15370 1
+ 5566 15359
+ 5563 15374
+ 5591 15363
+ 5692 15376
= 15377 5952
spec 13399 5640 13400
refl 15375
law 15380
subst 15378 15374 15322 15379 15381
spec 13399 15359 13400
subst 15373 15375 15323 15382 15383
refl 15369
law 15385
subst 15372 15368 15323 15384 15386
spec 6080 15360 6087
subst 15367 15369 15324 15387 15388
+ 15236 15252
+ 5566 15390
+ 15273 15289
+ 5591 15392
= 15393 6078
= 15392 1
+ 5563 5639
+ 5563 15396
+ 5557 15397
+ 5569 15398
+ 5692 5794
+ 5692 15400
+ 5735 15401
+ 5695 15402
= 15403 1
+ 5569 15397
+ 5557 15405
+ 5695 15401
+ 5735 15407
= 15408 5827
= 15407 1
+ 5569 15396
+ 5563 15411
+ 5695 15400
+ 5692 15413
= 15414 5952
+ 5695 5952
+ 5692 6201
= 15416 15417
spec 6211 5563 6212
spec 15418 5639 15419
refl 15412
law 15421
subst 15415 15411 15359 15420 15422
spec 15418 15396 15419
subst 15410 15412 15360 15423 15424
refl 15406
law 15426
subst 15409 15405 15360 15425 15427
spec 6203 15397 6213
subst 15404 15406 15361 15428 15429
+ 15235 15252
+ 5569 15431
+ 15272 15289
+ 5695 15433
= 15434 6201
= 15433 1
+ 5563 5638
+ 5563 15437
+ 5557 15438
+ 5569 15439
+ 5692 5793
+ 5692 15441
+ 5735 15442
+ 5695 15443
= 15444 1
+ 5569 15438
+ 5557 15446
+ 5695 15442
+ 5735 15448
= 15449 5827
= 15448 1
+ 5569 15437
+ 5563 15452
+ 5695 15441
+ 5692 15454
= 15455 5952
spec 15418 5638 15419
refl 15453
law 15458
subst 15456 15452 15396 15457 15459
spec 15418 15437 15419
subst 15451 15453 15397 15460 15461
refl 15447
law 15463
subst 15450 15446 15397 15462 15464
spec 6203 15438 6213
subst 15445 15447 15398 15465 15466
+ 15234 15252
+ 5569 15468
+ 15271 15289
+ 5695 15470
= 15471 6201
= 15470 1
+ 5572 5635
+ 5572 15474
+ 5563 15475
+ 5563 15476
+ 5557 15477
+ 5575 15478
+ 5698 5790
+ 5698 15480
+ 5692 15481
+ 5692 15482
+ 5735 15483
+ 5700 15484
= 15485 1
+ 5575 15477
+ 5557 15487
+ 5700 15483
+ 5735 15489
= 15490 5827
= 15489 1
+ 5575 15476
+ 5563 15493
+ 5700 15482
+ 5692 15495
= 15496 5952
= 15495 1
+ 5575 15475
+ 5563 15499
+ 5700 15481
+ 5692 15501
= 15502 5952
= 15501 1
+ 5575 15474
+ 5572 15505
+ 5700 15480
+ 5698 15507
= 15508 6327
+ 5700 6327
+ 5698 6453
= 15510 15511
spec 6462 5572 6463
spec 15512 5635 15513
refl 15506
law 15515
subst 15509 15505 5637 15514 15516
spec 15512 15474 15513
subst 15504 15506 5638 15517 15518
refl 15500
law 15520
subst 15503 15499 5638 15519 15521
spec 13423 15475 13424
subst 15498 15500 15437 15522 15523
refl 15494
law 15525
subst 15497 15493 15437 15524 15526
spec 13423 15476 13424
subst 15492 15494 15438 15527 15528
refl 15488
law 15530
subst 15491 15487 15438 15529 15531
spec 6455 15477 6464
subst 15486 15488 15439 15532 15533
+ 15233 15252
+ 5575 15535
+ 15270 15289
+ 5700 15537
= 15538 6453
= 15537 1
+ 5572 5634
+ 5572 15541
+ 5563 15542
+ 5563 15543
+ 5557 15544
+ 5575 15545
+ 5698 5789
+ 5698 15547
+ 5692 15548
+ 5692 15549
+ 5735 15550
+ 5700 15551
= 15552 1
+ 5575 15544
+ 5557 15554
+ 5700 15550
+ 5735 15556
= 15557 5827
= 15556 1
+ 5575 15543
+ 5563 15560
+ 5700 15549
+ 5692 15562
= 15563 5952
= 15562 1
+ 5575 15542
+ 5563 15566
+ 5700 15548
+ 5692 15568
= 15569 5952
= 15568 1
+ 5575 15541
+ 5572 15572
+ 5700 15547
+ 5698 15574
= 15575 6327
spec 15512 5634 15513
refl 15573
law 15578
subst 15576 15572 15474 15577 15579
spec 15512 15541 15513
subst 15571 15573 15475 15580 15581
refl 15567
law 15583
subst 15570 15566 15475 15582 15584
spec 13423 15542 13424
subst 15565 15567 15476 15585 15586
refl 15561
law 15588
subst 15564 15560 15476 15587 15589
spec 13423 15543 13424
subst 15559 15561 15477 15590 15591
refl 15555
law 15593
subst 15558 15554 15477 15592 15594
spec 6455 15544 6464
subst 15553 15555 15478 15595 15596
+ 15232 15252
+ 5575 15598
+ 15269 15289
+ 5700 15600
= 15601 6453
= 15600 1
+ 5572 5633
+ 5572 15604
+ 5563 15605
+ 5563 15606
+ 5557 15607
+ 5577 15608
+ 5698 5788
+ 5698 15610
+ 5692 15611
+ 5692 15612
+ 5735 15613
+ 5595 15614
= 15615 1
+ 5577 15607
+ 5557 15617
+ 5595 15613
+ 5735 15619
= 15620 5827
= 15619 1
+ 5577 15606
+ 5563 15623
+ 5595 15612
+ 5692 15625
= 15626 5952
= 15625 1
+ 5577 15605
+ 5563 15629
+ 5595 15611
+ 5692 15631
= 15632 5952
= 15631 1
+ 5577 15604
+ 5572 15635
+ 5595 15610
+ 5698 15637
= 15638 6327
+ 5595 6327
+ 5698 6596
= 15640 15641
spec 8597 5572 8598
spec 15642 5633 15643
refl 15636
law 15645
subst 15639 15635 15541 15644 15646
spec 15642 15604 15643
subst 15634 15636 15542 15647 15648
refl 15630
law 15650
subst 15633 15629 15542 15649 15651
+ 5595 5952
+ 5692 6596
= 15653 15654
spec 8597 5563 8598
spec 15655 15605 15656
subst 15628 15630 15543 15652 15657
refl 15624
law 15659
subst 15627 15623 15543 15658 15660
spec 15655 15606 15656
subst 15622 15624 15544 15661 15662
refl 15618
law 15664
subst 15621 15617 15544 15663 15665
spec 8593 15607 8599
subst 15616 15618 15545 15666 15667
+ 15231 15252
+ 5577 15669
+ 15268 15289
+ 5595 15671
= 15672 6596
= 15671 1
+ 5572 5632
+ 5572 15675
+ 5563 15676
+ 5563 15677
+ 5557 15678
+ 5579 15679
+ 5698 5787
+ 5698 15681
+ 5692 15682
+ 5692 15683
+ 5735 15684
+ 5597 15685
= 15686 1
+ 5579 15678
+ 5557 15688
+ 5597 15684
+ 5735 15690
= 15691 5827
= 15690 1
+ 5579 15677
+ 5563 15694
+ 5597 15683
+ 5692 15696
= 15697 5952
= 15696 1
+ 5579 15676
+ 5563 15700
+ 5597 15682
+ 5692 15702
= 15703 5952
= 15702 1
+ 5579 15675
+ 5572 15706
+ 5597 15681
+ 5698 15708
= 15709 6327
+ 5597 6327
+ 5698 6603
= 15711 15712
spec 8965 5572 8966
spec 15713 5632 15714
refl 15707
law 15716
subst 15710 15706 15604 15715 15717
spec 15713 15675 15714
subst 15705 15707 15605 15718 15719
refl 15701
law 15721
subst 15704 15700 15605 15720 15722
+ 5597 5952
+ 5692 6603
= 15724 15725
spec 8965 5563 8966
spec 15726 15676 15727
subst 15699 15701 15606 15723 15728
refl 15695
law 15730
subst 15698 15694 15606 15729 15731
spec 15726 15677 15727
subst 15693 15695 15607 15732 15733
refl 15689
law 15735
subst 15692 15688 15607 15734 15736
spec 8961 15678 8967
subst 15687 15689 15608 15737 15738
+ 15230 15252
+ 5579 15740
+ 15267 15289
+ 5597 15742
= 15743 6603
= 15742 1
+ 5581 5630
+ 5572 15746
+ 5572 15747
+ 5563 15748
+ 5563 15749
+ 5557 15750
+ 5583 15751
+ 5599 5785
+ 5698 15753
+ 5698 15754
+ 5692 15755
+ 5692 15756
+ 5735 15757
+ 5737 15758
= 15759 1
+ 5583 15750
+ 5557 15761
+ 5737 15757
+ 5735 15763
= 15764 5827
= 15763 1
+ 5583 15749
+ 5563 15767
+ 5737 15756
+ 5692 15769
= 15770 5952
= 15769 1
+ 5583 15748
+ 5563 15773
+ 5737 15755
+ 5692 15775
= 15776 5952
= 15775 1
+ 5583 15747
+ 5572 15779
+ 5737 15754
+ 5698 15781
= 15782 6327
= 15781 1
+ 5583 15746
+ 5572 15785
+ 5737 15753
+ 5698 15787
= 15788 6327
+ 5737 6610
+ 5599 6612
= 15790 15791
* 215 4661
* 215 15793
+ 15794 8
+ 15794 1
+ 5 15796
= 15795 15797
all 15798
spec 34 5583 452
spec 15799 5581 15800
spec 15792 5630 15801
refl 15786
law 15803
subst 15789 15785 5632 15802 15804
+ 5737 6327
+ 5698 6612
= 15806 15807
spec 15799 5572 15800
spec 15808 15746 15809
subst 15784 15786 15675 15805 15810
refl 15780
law 15812
subst 15783 15779 15675 15811 15813
spec 15808 15747 15809
subst 15778 15780 15676 15814 15815
refl 15774
law 15817
subst 15777 15773 15676 15816 15818
+ 5737 5952
+ 5692 6612
= 15820 15821
spec 15799 5563 15800
spec 15822 15748 15823
subst 15772 15774 15677 15819 15824
refl 15768
law 15826
subst 15771 15767 15677 15825 15827
spec 15822 15749 15823
subst 15766 15768 15678 15828 15829
refl 15762
law 15831
subst 15765 15761 15678 15830 15832
+ 5737 5827
+ 5735 6612
= 15834 15835
spec 15799 5557 15800
spec 15836 15750 15837
subst 15760 15762 15679 15833 15838
+ 15229 15252
+ 5583 15840
+ 15266 15289
+ 5737 15842
= 15843 6612
= 15842 1
+ 5581 5629
+ 5572 15846
+ 5572 15847
+ 5563 15848
+ 5563 15849
+ 5557 15850
+ 5585 15851
+ 5599 5784
+ 5698 15853
+ 5698 15854
+ 5692 15855
+ 5692 15856
+ 5735 15857
+ 5702 15858
= 15859 1
+ 5585 15850
+ 5557 15861
+ 5702 15857
+ 5735 15863
= 15864 5827
= 15863 1
+ 5585 15849
+ 5563 15867
+ 5702 15856
+ 5692 15869
= 15870 5952
= 15869 1
+ 5585 15848
+ 5563 15873
+ 5702 15855
+ 5692 15875
= 15876 5952
= 15875 1
+ 5585 15847
+ 5572 15879
+ 5702 15854
+ 5698 15881
= 15882 6327
= 15881 1
+ 5585 15846
+ 5572 15885
+ 5702 15853
+ 5698 15887
= 15888 6327
spec 6632 5629 6633
refl 15886
law 15891
subst 15889 15885 15746 15890 15892
+ 5702 6327
+ 5698 6614
= 15894 15895
spec 6623 5572 6624
spec 15896 15846 15897
subst 15884 15886 15747 15893 15898
refl 15880
law 15900
subst 15883 15879 15747 15899 15901
spec 15896 15847 15897
subst 15878 15880 15748 15902 15903
refl 15874
law 15905
subst 15877 15873 15748 15904 15906
spec 12733 15848 12734
subst 15872 15874 15749 15907 15908
refl 15868
law 15910
subst 15871 15867 15749 15909 15911
spec 12733 15849 12734
subst 15866 15868 15750 15912 15913
refl 15862
law 15915
subst 15865 15861 15750 15914 15916
spec 6659 15850 6660
subst 15860 15862 15751 15917 15918
+ 15228 15252
+ 5585 15920
+ 15265 15289
+ 5702 15922
= 15923 6614
= 15922 1
+ 5581 5628
+ 5572 15926
+ 5572 15927
+ 5563 15928
+ 5563 15929
+ 5557 15930
+ 5585 15931
+ 5599 5783
+ 5698 15933
+ 5698 15934
+ 5692 15935
+ 5692 15936
+ 5735 15937
+ 5702 15938
= 15939 1
+ 5585 15930
+ 5557 15941
+ 5702 15937
+ 5735 15943
= 15944 5827
= 15943 1
+ 5585 15929
+ 5563 15947
+ 5702 15936
+ 5692 15949
= 15950 5952
= 15949 1
+ 5585 15928
+ 5563 15953
+ 5702 15935
+ 5692 15955
= 15956 5952
= 15955 1
+ 5585 15927
+ 5572 15959
+ 5702 15934
+ 5698 15961
= 15962 6327
= 15961 1
+ 5585 15926
+ 5572 15965
+ 5702 15933
+ 5698 15967
= 15968 6327
spec 6632 5628 6633
refl 15966
law 15971
subst 15969 15965 15846 15970 15972
spec 15896 15926 15897
subst 15964 15966 15847 15973 15974
refl 15960
law 15976
subst 15963 15959 15847 15975 15977
spec 15896 15927 15897
subst 15958 15960 15848 15978 15979
refl 15954
law 15981
subst 15957 15953 15848 15980 15982
spec 12733 15928 12734
subst 15952 15954 15849 15983 15984
refl 15948
law 15986
subst 15951 15947 15849 15985 15987
spec 12733 15929 12734
subst 15946 15948 15850 15988 15989
refl 15942
law 15991
subst 15945 15941 15850 15990 15992
spec 6659 15930 6660
subst 15940 15942 15851 15993 15994
+ 15227 15252
+ 5585 15996
+ 15264 15289
+ 5702 15998
= 15999 6614
= 15998 1
+ 5581 5627
+ 5572 16002
+ 5572 16003
+ 5563 16004
+ 5563 16005
+ 5557 16006
+ 5587 16007
+ 5599 5782
+ 5698 16009
+ 5698 16010
+ 5692 16011
+ 5692 16012
+ 5735 16013
+ 5603 16014
= 16015 1
+ 5587 16006
+ 5557 16017
+ 5603 16013
+ 5735 16019
= 16020 5827
= 16019 1
+ 5587 16005
+ 5563 16023
+ 5603 16012
+ 5692 16025
= 16026 5952
= 16025 1
+ 5587 16004
+ 5563 16029
+ 5603 16011
+ 5692 16031
= 16032 5952
= 16031 1
+ 5587 16003
+ 5572 16035
+ 5603 16010
+ 5698 16037
= 16038 6327
= 16037 1
+ 5587 16002
+ 5572 16041
+ 5603 16009
+ 5698 16043
= 16044 6327
spec 6874 5627 6875
refl 16042
law 16047
subst 16045 16041 15926 16046 16048
+ 5603 6327
+ 5698 5833
= 16050 16051
spec 6865 5572 6866
spec 16052 16002 16053
subst 16040 16042 15927 16049 16054
refl 16036
law 16056
subst 16039 16035 15927 16055 16057
spec 16052 16003 16053
subst 16034 16036 15928 16058 16059
refl 16030
law 16061
subst 16033 16029 15928 16060 16062
+ 5603 5952
+ 5692 5833
= 16064 16065
spec 6865 5563 6866
spec 16066 16004 16067
subst 16028 16030 15929 16063 16068
refl 16024
law 16070
subst 16027 16023 15929 16069 16071
spec 16066 16005 16067
subst 16022 16024 15930 16072 16073
refl 16018
law 16075
subst 16021 16017 15930 16074 16076
spec 6901 16006 6902
subst 16016 16018 15931 16077 16078
+ 15226 15252
+ 5587 16080
+ 15263 15289
+ 5603 16082
= 16083 5833
= 16082 1
+ 5581 5626
+ 5572 16086
+ 5572 16087
+ 5563 16088
+ 5563 16089
+ 5557 16090
+ 5587 16091
+ 5599 5781
+ 5698 16093
+ 5698 16094
+ 5692 16095
+ 5692 16096
+ 5735 16097
+ 5603 16098
= 16099 1
+ 5587 16090
+ 5557 16101
+ 5603 16097
+ 5735 16103
= 16104 5827
= 16103 1
+ 5587 16089
+ 5563 16107
+ 5603 16096
+ 5692 16109
= 16110 5952
= 16109 1
+ 5587 16088
+ 5563 16113
+ 5603 16095
+ 5692 16115
= 16116 5952
= 16115 1
+ 5587 16087
+ 5572 16119
+ 5603 16094
+ 5698 16121
= 16122 6327
= 16121 1
+ 5587 16086
+ 5572 16125
+ 5603 16093
+ 5698 16127
= 16128 6327
spec 6874 5626 6875
refl 16126
law 16131
subst 16129 16125 16002 16130 16132
spec 16052 16086 16053
subst 16124 16126 16003 16133 16134
refl 16120
law 16136
subst 16123 16119 16003 16135 16137
spec 16052 16087 16053
subst 16118 16120 16004 16138 16139
refl 16114
law 16141
subst 16117 16113 16004 16140 16142
spec 16066 16088 16067
subst 16112 16114 16005 16143 16144
refl 16108
law 16146
subst 16111 16107 16005 16145 16147
spec 16066 16089 16067
subst 16106 16108 16006 16148 16149
refl 16102
law 16151
subst 16105 16101 16006 16150 16152
spec 6901 16090 6902
subst 16100 16102 16007 16153 16154
+ 15225 15252
+ 5587 16156
+ 15262 15289
+ 5603 16158
= 16159 5833
= 16158 1
+ 5589 5623
+ 5589 16162
+ 5581 16163
+ 5572 16164
+ 5572 16165
+ 5563 16166
+ 5563 16167
+ 5557 16168
+ 5591 16169
+ 5704 5778
+ 5704 16171
+ 5599 16172
+ 5698 16173
+ 5698 16174
+ 5692 16175
+ 5692 16176
+ 5735 16177
+ 5706 16178
= 16179 1
+ 5591 16168
+ 5557 16181
+ 5706 16177
+ 5735 16183
= 16184 5827
= 16183 1
+ 5591 16167
+ 5563 16187
+ 5706 16176
+ 5692 16189
= 16190 5952
= 16189 1
+ 5591 16166
+ 5563 16193
+ 5706 16175
+ 5692 16195
= 16196 5952
= 16195 1
+ 5591 16165
+ 5572 16199
+ 5706 16174
+ 5698 16201
= 16202 6327
= 16201 1
+ 5591 16164
+ 5572 16205
+ 5706 16173
+ 5698 16207
= 16208 6327
= 16207 1
+ 5591 16163
+ 5581 16211
+ 5706 16172
+ 5599 16213
= 16214 6610
= 16213 1
+ 5591 16162
+ 5589 16217
+ 5706 16171
+ 5704 16219
= 16220 7101
spec 13977 5623 13978
refl 16218
law 16223
subst 16221 16217 5625 16222 16224
spec 13977 16162 13978
subst 16216 16218 5626 16225 16226
refl 16212
law 16228
subst 16215 16211 5626 16227 16229
spec 7363 16163 7364
subst 16210 16212 16086 16230 16231
refl 16206
law 16233
subst 16209 16205 16086 16232 16234
spec 14761 16164 14762
subst 16204 16206 16087 16235 16236
refl 16200
law 16238
subst 16203 16199 16087 16237 16239
spec 14761 16165 14762
subst 16198 16200 16088 16240 16241
refl 16194
law 16243
subst 16197 16193 16088 16242 16244
spec 13061 16166 13062
subst 16192 16194 16089 16245 16246
refl 16188
law 16248
subst 16191 16187 16089 16247 16249
spec 13061 16167 13062
subst 16186 16188 16090 16250 16251
refl 16182
law 16253
subst 16185 16181 16090 16252 16254
spec 7390 16168 7391
subst 16180 16182 16091 16255 16256
+ 15224 15252
+ 5591 16258
+ 15261 15289
+ 5706 16260
= 16261 6082
= 16260 1
+ 5589 5622
+ 5589 16264
+ 5581 16265
+ 5572 16266
+ 5572 16267
+ 5563 16268
+ 5563 16269
+ 5557 16270
+ 5591 16271
+ 5704 5777
+ 5704 16273
+ 5599 16274
+ 5698 16275
+ 5698 16276
+ 5692 16277
+ 5692 16278
+ 5735 16279
+ 5706 16280
= 16281 1
+ 5591 16270
+ 5557 16283
+ 5706 16279
+ 5735 16285
= 16286 5827
= 16285 1
+ 5591 16269
+ 5563 16289
+ 5706 16278
+ 5692 16291
= 16292 5952
= 16291 1
+ 5591 16268
+ 5563 16295
+ 5706 16277
+ 5692 16297
= 16298 5952
= 16297 1
+ 5591 16267
+ 5572 16301
+ 5706 16276
+ 5698 16303
= 16304 6327
= 16303 1
+ 5591 16266
+ 5572 16307
+ 5706 16275
+ 5698 16309
= 16310 6327
= 16309 1
+ 5591 16265
+ 5581 16313
+ 5706 16274
+ 5599 16315
= 16316 6610
= 16315 1
+ 5591 16264
+ 5589 16319
+ 5706 16273
+ 5704 16321
= 16322 7101
spec 13977 5622 13978
refl 16320
law 16325
subst 16323 16319 16162 16324 16326
spec 13977 16264 13978
subst 16318 16320 16163 16327 16328
refl 16314
law 16330
subst 16317 16313 16163 16329 16331
spec 7363 16265 7364
subst 16312 16314 16164 16332 16333
refl 16308
law 16335
subst 16311 16307 16164 16334 16336
spec 14761 16266 14762
subst 16306 16308 16165 16337 16338
refl 16302
law 16340
subst 16305 16301 16165 16339 16341
spec 14761 16267 14762
subst 16300 16302 16166 16342 16343
refl 16296
law 16345
subst 16299 16295 16166 16344 16346
spec 13061 16268 13062
subst 16294 16296 16167 16347 16348
refl 16290
law 16350
subst 16293 16289 16167 16349 16351
spec 13061 16269 13062
subst 16288 16290 16168 16352 16353
refl 16284
law 16355
subst 16287 16283 16168 16354 16356
spec 7390 16270 7391
subst 16282 16284 16169 16357 16358
+ 15223 15252
+ 5591 16360
+ 15260 15289
+ 5706 16362
= 16363 6082
= 16362 1
+ 5589 5621
+ 5589 16366
+ 5581 16367
+ 5572 16368
+ 5572 16369
+ 5563 16370
+ 5563 16371
+ 5557 16372
+ 5593 16373
+ 5704 5776
+ 5704 16375
+ 5599 16376
+ 5698 16377
+ 5698 16378
+ 5692 16379
+ 5692 16380
+ 5735 16381
+ 5607 16382
= 16383 1
+ 5593 16372
+ 5557 16385
+ 5607 16381
+ 5735 16387
= 16388 5827
= 16387 1
+ 5593 16371
+ 5563 16391
+ 5607 16380
+ 5692 16393
= 16394 5952
= 16393 1
+ 5593 16370
+ 5563 16397
+ 5607 16379
+ 5692 16399
= 16400 5952
= 16399 1
+ 5593 16369
+ 5572 16403
+ 5607 16378
+ 5698 16405
= 16406 6327
= 16405 1
+ 5593 16368
+ 5572 16409
+ 5607 16377
+ 5698 16411
= 16412 6327
= 16411 1
+ 5593 16367
+ 5581 16415
+ 5607 16376
+ 5599 16417
= 16418 6610
= 16417 1
+ 5593 16366
+ 5589 16421
+ 5607 16375
+ 5704 16423
= 16424 7101
+ 5607 7101
+ 5704 7608
= 16426 16427
spec 8676 5589 8677
spec 16428 5621 16429
refl 16422
law 16431
subst 16425 16421 16264 16430 16432
spec 16428 16366 16429
subst 16420 16422 16265 16433 16434
refl 16416
law 16436
subst 16419 16415 16265 16435 16437
spec 8685 16367 8686
subst 16414 16416 16266 16438 16439
refl 16410
law 16441
subst 16413 16409 16266 16440 16442
+ 5607 6327
+ 5698 7608
= 16444 16445
spec 8676 5572 8677
spec 16446 16368 16447
subst 16408 16410 16267 16443 16448
refl 16404
law 16450
subst 16407 16403 16267 16449 16451
spec 16446 16369 16447
subst 16402 16404 16268 16452 16453
refl 16398
law 16455
subst 16401 16397 16268 16454 16456
+ 5607 5952
+ 5692 7608
= 16458 16459
spec 8676 5563 8677
spec 16460 16370 16461
subst 16396 16398 16269 16457 16462
refl 16392
law 16464
subst 16395 16391 16269 16463 16465
spec 16460 16371 16461
subst 16390 16392 16270 16466 16467
refl 16386
law 16469
subst 16389 16385 16270 16468 16470
spec 8703 16372 8704
subst 16384 16386 16271 16471 16472
+ 15222 15252
+ 5593 16474
+ 15259 15289
+ 5607 16476
= 16477 7608
= 16476 1
+ 5595 5619
+ 5589 16480
+ 5589 16481
+ 5581 16482
+ 5572 16483
+ 5572 16484
+ 5563 16485
+ 5563 16486
+ 5557 16487
+ 5597 16488
+ 5609 5774
+ 5704 16490
+ 5704 16491
+ 5599 16492
+ 5698 16493
+ 5698 16494
+ 5692 16495
+ 5692 16496
+ 5735 16497
+ 5611 16498
= 16499 1
+ 5597 16487
+ 5557 16501
+ 5611 16497
+ 5735 16503
= 16504 5827
= 16503 1
+ 5597 16486
+ 5563 16507
+ 5611 16496
+ 5692 16509
= 16510 5952
= 16509 1
+ 5597 16485
+ 5563 16513
+ 5611 16495
+ 5692 16515
= 16516 5952
= 16515 1
+ 5597 16484
+ 5572 16519
+ 5611 16494
+ 5698 16521
= 16522 6327
= 16521 1
+ 5597 16483
+ 5572 16525
+ 5611 16493
+ 5698 16527
= 16528 6327
= 16527 1
+ 5597 16482
+ 5581 16531
+ 5611 16492
+ 5599 16533
= 16534 6610
= 16533 1
+ 5597 16481
+ 5589 16537
+ 5611 16491
+ 5704 16539
= 16540 7101
= 16539 1
+ 5597 16480
+ 5589 16543
+ 5611 16490
+ 5704 16545
= 16546 7101
+ 5611 7615
+ 5609 7622
= 16548 16549
spec 9257 5595 9258
spec 16550 5619 16551
refl 16544
law 16553
subst 16547 16543 5621 16552 16554
+ 5611 7101
+ 5704 7622
= 16556 16557
spec 9257 5589 9258
spec 16558 16480 16559
subst 16542 16544 16366 16555 16560
refl 16538
law 16562
subst 16541 16537 16366 16561 16563
spec 16558 16481 16559
subst 16536 16538 16367 16564 16565
refl 16532
law 16567
subst 16535 16531 16367 16566 16568
+ 5611 6610
+ 5599 7622
= 16570 16571
spec 9257 5581 9258
spec 16572 16482 16573
subst 16530 16532 16368 16569 16574
refl 16526
law 16576
subst 16529 16525 16368 16575 16577
+ 5611 6327
+ 5698 7622
= 16579 16580
spec 9257 5572 9258
spec 16581 16483 16582
subst 16524 16526 16369 16578 16583
refl 16520
law 16585
subst 16523 16519 16369 16584 16586
spec 16581 16484 16582
subst 16518 16520 16370 16587 16588
refl 16514
law 16590
subst 16517 16513 16370 16589 16591
+ 5611 5952
+ 5692 7622
= 16593 16594
spec 9257 5563 9258
spec 16595 16485 16596
subst 16512 16514 16371 16592 16597
refl 16508
law 16599
subst 16511 16507 16371 16598 16600
spec 16595 16486 16596
subst 16506 16508 16372 16601 16602
refl 16502
law 16604
subst 16505 16501 16372 16603 16605
spec 9266 16487 9267
subst 16500 16502 16373 16606 16607
+ 15221 15252
+ 5597 16609
+ 15258 15289
+ 5611 16611
= 16612 7622
= 16611 1
+ 5595 5618
+ 5589 16615
+ 5589 16616
+ 5581 16617
+ 5572 16618
+ 5572 16619
+ 5563 16620
+ 5563 16621
+ 5557 16622
+ 5599 16623
+ 5609 5773
+ 5704 16625
+ 5704 16626
+ 5599 16627
+ 5698 16628
+ 5698 16629
+ 5692 16630
+ 5692 16631
+ 5735 16632
+ 5739 16633
= 16634 1
+ 5599 16622
+ 5557 16636
+ 5739 16632
+ 5735 16638
= 16639 5827
= 16638 1
+ 5599 16621
+ 5563 16642
+ 5739 16631
+ 5692 16644
= 16645 5952
= 16644 1
+ 5599 16620
+ 5563 16648
+ 5739 16630
+ 5692 16650
= 16651 5952
= 16650 1
+ 5599 16619
+ 5572 16654
+ 5739 16629
+ 5698 16656
= 16657 6327
= 16656 1
+ 5599 16618
+ 5572 16660
+ 5739 16628
+ 5698 16662
= 16663 6327
= 16662 1
+ 5599 16617
+ 5581 16666
+ 5739 16627
+ 5599 16668
= 16669 6610
= 16668 1
+ 5599 16616
+ 5589 16672
+ 5739 16626
+ 5704 16674
= 16675 7101
= 16674 1
+ 5599 16615
+ 5589 16678
+ 5739 16625
+ 5704 16680
= 16681 7101
+ 5739 7615
+ 5609 7624
= 16683 16684
* 225 4661
* 225 16686
+ 16687 8
+ 16687 1
+ 5 16689
= 16688 16690
all 16691
spec 34 5599 452
spec 16692 5595 16693
spec 16685 5618 16694
refl 16679
law 16696
subst 16682 16678 16480 16695 16697
+ 5739 7101
+ 5704 7624
= 16699 16700
spec 16692 5589 16693
spec 16701 16615 16702
subst 16677 16679 16481 16698 16703
refl 16673
law 16705
subst 16676 16672 16481 16704 16706
spec 16701 16616 16702
subst 16671 16673 16482 16707 16708
refl 16667
law 16710
subst 16670 16666 16482 16709 16711
+ 5739 6610
+ 5599 7624
= 16713 16714
spec 16692 5581 16693
spec 16715 16617 16716
subst 16665 16667 16483 16712 16717
refl 16661
law 16719
subst 16664 16660 16483 16718 16720
+ 5739 6327
+ 5698 7624
= 16722 16723
spec 16692 5572 16693
spec 16724 16618 16725
subst 16659 16661 16484 16721 16726
refl 16655
law 16728
subst 16658 16654 16484 16727 16729
spec 16724 16619 16725
subst 16653 16655 16485 16730 16731
refl 16649
law 16733
subst 16652 16648 16485 16732 16734
+ 5739 5952
+ 5692 7624
= 16736 16737
spec 16692 5563 16693
spec 16738 16620 16739
subst 16647 16649 16486 16735 16740
refl 16643
law 16742
subst 16646 16642 16486 16741 16743
spec 16738 16621 16739
subst 16641 16643 16487 16744 16745
refl 16637
law 16747
subst 16640 16636 16487 16746 16748
+ 5739 5827
+ 5735 7624
= 16750 16751
spec 16692 5557 16693
spec 16752 16622 16753
subst 16635 16637 16488 16749 16754
+ 15220 15252
+ 5599 16756
+ 15257 15289
+ 5739 16758
= 16759 7624
= 16758 1
+ 5595 5617
+ 5589 16762
+ 5589 16763
+ 5581 16764
+ 5572 16765
+ 5572 16766
+ 5563 16767
+ 5563 16768
+ 5557 16769
+ 5601 16770
+ 5609 5772
+ 5704 16772
+ 5704 16773
+ 5599 16774
+ 5698 16775
+ 5698 16776
+ 5692 16777
+ 5692 16778
+ 5735 16779
+ 5708 16780
= 16781 1
+ 5601 16769
+ 5557 16783
+ 5708 16779
+ 5735 16785
= 16786 5827
= 16785 1
+ 5601 16768
+ 5563 16789
+ 5708 16778
+ 5692 16791
= 16792 5952
= 16791 1
+ 5601 16767
+ 5563 16795
+ 5708 16777
+ 5692 16797
= 16798 5952
= 16797 1
+ 5601 16766
+ 5572 16801
+ 5708 16776
+ 5698 16803
= 16804 6327
= 16803 1
+ 5601 16765
+ 5572 16807
+ 5708 16775
+ 5698 16809
= 16810 6327
= 16809 1
+ 5601 16764
+ 5581 16813
+ 5708 16774
+ 5599 16815
= 16816 6610
= 16815 1
+ 5601 16763
+ 5589 16819
+ 5708 16773
+ 5704 16821
= 16822 7101
= 16821 1
+ 5601 16762
+ 5589 16825
+ 5708 16772
+ 5704 16827
= 16828 7101
spec 7653 5617 7654
refl 16826
law 16831
subst 16829 16825 16615 16830 16832
+ 5708 7101
+ 5704 7626
= 16834 16835
spec 7635 5589 7636
spec 16836 16762 16837
subst 16824 16826 16616 16833 16838
refl 16820
law 16840
subst 16823 16819 16616 16839 16841
spec 16836 16763 16837
subst 16818 16820 16617 16842 16843
refl 16814
law 16845
subst 16817 16813 16617 16844 16846
spec 7680 16764 7681
subst 16812 16814 16618 16847 16848
refl 16808
law 16850
subst 16811 16807 16618 16849 16851
+ 5708 6327
+ 5698 7626
= 16853 16854
spec 7635 5572 7636
spec 16855 16765 16856
subst 16806 16808 16619 16852 16857
refl 16802
law 16859
subst 16805 16801 16619 16858 16860
spec 16855 16766 16856
subst 16800 16802 16620 16861 16862
refl 16796
law 16864
subst 16799 16795 16620 16863 16865
+ 5708 5952
+ 5692 7626
= 16867 16868
spec 7635 5563 7636
spec 16869 16767 16870
subst 16794 16796 16621 16866 16871
refl 16790
law 16873
subst 16793 16789 16621 16872 16874
spec 16869 16768 16870
subst 16788 16790 16622 16875 16876
refl 16784
law 16878
subst 16787 16783 16622 16877 16879
spec 7707 16769 7708
subst 16782 16784 16623 16880 16881
+ 15219 15252
+ 5601 16883
+ 15256 15289
+ 5708 16885
= 16886 7626
= 16885 1
+ 5595 5616
+ 5589 16889
+ 5589 16890
+ 5581 16891
+ 5572 16892
+ 5572 16893
+ 5563 16894
+ 5563 16895
+ 5557 16896
+ 5601 16897
+ 5609 5771
+ 5704 16899
+ 5704 16900
+ 5599 16901
+ 5698 16902
+ 5698 16903
+ 5692 16904
+ 5692 16905
+ 5735 16906
+ 5708 16907
= 16908 1
+ 5601 16896
+ 5557 16910
+ 5708 16906
+ 5735 16912
= 16913 5827
= 16912 1
+ 5601 16895
+ 5563 16916
+ 5708 16905
+ 5692 16918
= 16919 5952
= 16918 1
+ 5601 16894
+ 5563 16922
+ 5708 16904
+ 5692 16924
= 16925 5952
= 16924 1
+ 5601 16893
+ 5572 16928
+ 5708 16903
+ 5698 16930
= 16931 6327
= 16930 1
+ 5601 16892
+ 5572 16934
+ 5708 16902
+ 5698 16936
= 16937 6327
= 16936 1
+ 5601 16891
+ 5581 16940
+ 5708 16901
+ 5599 16942
= 16943 6610
= 16942 1
+ 5601 16890
+ 5589 16946
+ 5708 16900
+ 5704 16948
= 16949 7101
= 16948 1
+ 5601 16889
+ 5589 16952
+ 5708 16899
+ 5704 16954
= 16955 7101
spec 7653 5616 7654
refl 16953
law 16958
subst 16956 16952 16762 16957 16959
spec 16836 16889 16837
subst 16951 16953 16763 16960 16961
refl 16947
law 16963
subst 16950 16946 16763 16962 16964
spec 16836 16890 16837
subst 16945 16947 16764 16965 16966
refl 16941
law 16968
subst 16944 16940 16764 16967 16969
spec 7680 16891 7681
subst 16939 16941 16765 16970 16971
refl 16935
law 16973
subst 16938 16934 16765 16972 16974
spec 16855 16892 16856
subst 16933 16935 16766 16975 16976
refl 16929
law 16978
subst 16932 16928 16766 16977 16979
spec 16855 16893 16856
subst 16927 16929 16767 16980 16981
refl 16923
law 16983
subst 16926 16922 16767 16982 16984
spec 16869 16894 16870
subst 16921 16923 16768 16985 16986
refl 16917
law 16988
subst 16920 16916 16768 16987 16989
spec 16869 16895 16870
subst 16915 16917 16769 16990 16991
refl 16911
law 16993
subst 16914 16910 16769 16992 16994
spec 7707 16896 7708
subst 16909 16911 16770 16995 16996
+ 15218 15252
+ 5601 16998
+ 15255 15289
+ 5708 17000
= 17001 7626
= 17000 1
+ 5595 5615
+ 5589 17004
+ 5589 17005
+ 5581 17006
+ 5572 17007
+ 5572 17008
+ 5563 17009
+ 5563 17010
+ 5557 17011
+ 5603 17012
+ 5609 5770
+ 5704 17014
+ 5704 17015
+ 5599 17016
+ 5698 17017
+ 5698 17018
+ 5692 17019
+ 5692 17020
+ 5735 17021
+ 5710 17022
= 17023 1
+ 5603 17011
+ 5557 17025
+ 5710 17021
+ 5735 17027
= 17028 5827
= 17027 1
+ 5603 17010
+ 5563 17031
+ 5710 17020
+ 5692 17033
= 17034 5952
= 17033 1
+ 5603 17009
+ 5563 17037
+ 5710 17019
+ 5692 17039
= 17040 5952
= 17039 1
+ 5603 17008
+ 5572 17043
+ 5710 17018
+ 5698 17045
= 17046 6327
= 17045 1
+ 5603 17007
+ 5572 17049
+ 5710 17017
+ 5698 17051
= 17052 6327
= 17051 1
+ 5603 17006
+ 5581 17055
+ 5710 17016
+ 5599 17057
= 17058 6610
= 17057 1
+ 5603 17005
+ 5589 17061
+ 5710 17015
+ 5704 17063
= 17064 7101
= 17063 1
+ 5603 17004
+ 5589 17067
+ 5710 17014
+ 5704 17069
= 17070 7101
spec 8017 5615 8018
refl 17068
law 17073
subst 17071 17067 16889 17072 17074
spec 14141 17004 14142
subst 17066 17068 16890 17075 17076
refl 17062
law 17078
subst 17065 17061 16890 17077 17079
spec 14141 17005 14142
subst 17060 17062 16891 17080 17081
refl 17056
law 17083
subst 17059 17055 16891 17082 17084
spec 8044 17006 8045
subst 17054 17056 16892 17085 17086
refl 17050
law 17088
subst 17053 17049 16892 17087 17089
spec 14785 17007 14786
subst 17048 17050 16893 17090 17091
refl 17044
law 17093
subst 17047 17043 16893 17092 17094
spec 14785 17008 14786
subst 17042 17044 16894 17095 17096
refl 17038
law 17098
subst 17041 17037 16894 17097 17099
spec 13225 17009 13226
subst 17036 17038 16895 17100 17101
refl 17032
law 17103
subst 17035 17031 16895 17102 17104
spec 13225 17010 13226
subst 17030 17032 16896 17105 17106
refl 17026
law 17108
subst 17029 17025 16896 17107 17109
spec 8071 17011 8072
subst 17024 17026 16897 17110 17111
+ 15217 15252
+ 5603 17113
+ 15254 15289
+ 5710 17115
= 17116 6862
= 17115 1
+ 5595 5614
+ 5589 17119
+ 5589 17120
+ 5581 17121
+ 5572 17122
+ 5572 17123
+ 5563 17124
+ 5563 17125
+ 5557 17126
+ 5603 17127
+ 5609 5750
+ 5704 17129
+ 5704 17130
+ 5599 17131
+ 5698 17132
+ 5698 17133
+ 5692 17134
+ 5692 17135
+ 5735 17136
+ 5710 17137
= 17138 1
+ 5603 17126
+ 5557 17140
+ 5710 17136
+ 5735 17142
= 17143 5827
= 17142 1
+ 5603 17125
+ 5563 17146
+ 5710 17135
+ 5692 17148
= 17149 5952
= 17148 1
+ 5603 17124
+ 5563 17152
+ 5710 17134
+ 5692 17154
= 17155 5952
= 17154 1
+ 5603 17123
+ 5572 17158
+ 5710 17133
+ 5698 17160
= 17161 6327
= 17160 1
+ 5603 17122
+ 5572 17164
+ 5710 17132
+ 5698 17166
= 17167 6327
= 17166 1
+ 5603 17121
+ 5581 17170
+ 5710 17131
+ 5599 17172
= 17173 6610
= 17172 1
+ 5603 17120
+ 5589 17176
+ 5710 17130
+ 5704 17178
= 17179 7101
= 17178 1
+ 5603 17119
+ 5589 17182
+ 5710 17129
+ 5704 17184
= 17185 7101
spec 8017 5614 8018
refl 17183
law 17188
subst 17186 17182 17004 17187 17189
spec 14141 17119 14142
subst 17181 17183 17005 17190 17191
refl 17177
law 17193
subst 17180 17176 17005 17192 17194
spec 14141 17120 14142
subst 17175 17177 17006 17195 17196
refl 17171
law 17198
subst 17174 17170 17006 17197 17199
spec 8044 17121 8045
subst 17169 17171 17007 17200 17201
refl 17165
law 17203
subst 17168 17164 17007 17202 17204
spec 14785 17122 14786
subst 17163 17165 17008 17205 17206
refl 17159
law 17208
subst 17162 17158 17008 17207 17209
spec 14785 17123 14786
subst 17157 17159 17009 17210 17211
refl 17153
law 17213
subst 17156 17152 17009 17212 17214
spec 13225 17124 13226
subst 17151 17153 17010 17215 17216
refl 17147
law 17218
subst 17150 17146 17010 17217 17219
spec 13225 17125 13226
subst 17145 17147 17011 17220 17221
refl 17141
law 17223
subst 17144 17140 17011 17222 17224
spec 8071 17126 8072
subst 17139 17141 17012 17225 17226
+ 5613 15252
+ 5603 17228
+ 5749 15289
+ 5710 17230
= 17231 6862
= 17230 1
+ 5605 5612
+ 5595 17234
+ 5589 17235
+ 5589 17236
+ 5581 17237
+ 5572 17238
+ 5572 17239
+ 5563 17240
+ 5563 17241
+ 5557 17242
+ 5607 17243
+ 5741 5748
+ 5609 17245
+ 5704 17246
+ 5704 17247
+ 5599 17248
+ 5698 17249
+ 5698 17250
+ 5692 17251
+ 5692 17252
+ 5735 17253
+ 5743 17254
= 17255 1
+ 5607 17242
+ 5557 17257
+ 5743 17253
+ 5735 17259
= 17260 5827
= 17259 1
+ 5607 17241
+ 5563 17263
+ 5743 17252
+ 5692 17265
= 17266 5952
= 17265 1
+ 5607 17240
+ 5563 17269
+ 5743 17251
+ 5692 17271
= 17272 5952
= 17271 1
+ 5607 17239
+ 5572 17275
+ 5743 17250
+ 5698 17277
= 17278 6327
= 17277 1
+ 5607 17238
+ 5572 17281
+ 5743 17249
+ 5698 17283
= 17284 6327
= 17283 1
+ 5607 17237
+ 5581 17287
+ 5743 17248
+ 5599 17289
= 17290 6610
= 17289 1
+ 5607 17236
+ 5589 17293
+ 5743 17247
+ 5704 17295
= 17296 7101
= 17295 1
+ 5607 17235
+ 5589 17299
+ 5743 17246
+ 5704 17301
= 17302 7101
= 17301 1
+ 5607 17234
+ 5595 17305
+ 5743 17245
+ 5609 17307
= 17308 7615
+ 5743 8779
+ 5741 8673
= 17310 17311
spec 9094 5605 9095
spec 17312 5612 17313
refl 17306
law 17315
subst 17309 17305 5614 17314 17316
+ 5743 7615
= 17318 9147
spec 9094 5595 9095
spec 17319 17234 17320
subst 17304 17306 17119 17317 17321
refl 17300
law 17323
subst 17303 17299 17119 17322 17324
+ 5743 7101
+ 5704 8673
= 17326 17327
spec 9094 5589 9095
spec 17328 17235 17329
subst 17298 17300 17120 17325 17330
refl 17294
law 17332
subst 17297 17293 17120 17331 17333
spec 17328 17236 17329
subst 17292 17294 17121 17334 17335
refl 17288
law 17337
subst 17291 17287 17121 17336 17338
spec 9121 17237 9122
subst 17286 17288 17122 17339 17340
refl 17282
law 17342
subst 17285 17281 17122 17341 17343
+ 5743 6327
+ 5698 8673
= 17345 17346
spec 9094 5572 9095
spec 17347 17238 17348
subst 17280 17282 17123 17344 17349
refl 17276
law 17351
subst 17279 17275 17123 17350 17352
spec 17347 17239 17348
subst 17274 17276 17124 17353 17354
refl 17270
law 17356
subst 17273 17269 17124 17355 17357
+ 5743 5952
+ 5692 8673
= 17359 17360
spec 9094 5563 9095
spec 17361 17240 17362
subst 17268 17270 17125 17358 17363
refl 17264
law 17365
subst 17267 17263 17125 17364 17366
spec 17361 17241 17362
subst 17262 17264 17126 17367 17368
refl 17258
law 17370
subst 17261 17257 17126 17369 17371
spec 9130 17242 9131
subst 17256 17258 17127 17372 17373
+ 5612 15252
+ 5607 17375
+ 5748 15289
+ 5743 17377
= 17378 8673
= 17377 1
+ 5605 5611
+ 5595 17381
+ 5589 17382
+ 5589 17383
+ 5581 17384
+ 5572 17385
+ 5572 17386
+ 5563 17387
+ 5563 17388
+ 5557 17389
+ 5609 17390
+ 5741 5747
+ 5609 17392
+ 5704 17393
+ 5704 17394
+ 5599 17395
+ 5698 17396
+ 5698 17397
+ 5692 17398
+ 5692 17399
+ 5735 17400
+ 5745 17401
= 17402 1
+ 5609 17389
+ 5557 17404
+ 5745 17400
+ 5735 17406
= 17407 5827
= 17406 1
+ 5609 17388
+ 5563 17410
+ 5745 17399
+ 5692 17412
= 17413 5952
= 17412 1
+ 5609 17387
+ 5563 17416
+ 5745 17398
+ 5692 17418
= 17419 5952
= 17418 1
+ 5609 17386
+ 5572 17422
+ 5745 17397
+ 5698 17424
= 17425 6327
= 17424 1
+ 5609 17385
+ 5572 17428
+ 5745 17396
+ 5698 17430
= 17431 6327
= 17430 1
+ 5609 17384
+ 5581 17434
+ 5745 17395
+ 5599 17436
= 17437 6610
= 17436 1
+ 5609 17383
+ 5589 17440
+ 5745 17394
+ 5704 17442
= 17443 7101
= 17442 1
+ 5609 17382
+ 5589 17446
+ 5745 17393
+ 5704 17448
= 17449 7101
= 17448 1
+ 5609 17381
+ 5595 17452
+ 5745 17392
+ 5609 17454
= 17455 7615
+ 5745 8779
+ 5741 9016
= 17457 17458
spec 9296 5605 9297
spec 17459 5611 17460
refl 17453
law 17462
subst 17456 17452 17234 17461 17463
+ 5745 7615
+ 5609 9016
= 17465 17466
spec 9296 5595 9297
spec 17467 17381 17468
subst 17451 17453 17235 17464 17469
refl 17447
law 17471
subst 17450 17446 17235 17470 17472
+ 5745 7101
+ 5704 9016
= 17474 17475
spec 9296 5589 9297
spec 17476 17382 17477
subst 17445 17447 17236 17473 17478
refl 17441
law 17480
subst 17444 17440 17236 17479 17481
spec 17476 17383 17477
subst 17439 17441 17237 17482 17483
refl 17435
law 17485
subst 17438 17434 17237 17484 17486
+ 5745 6610
+ 5599 9016
= 17488 17489
spec 9296 5581 9297
spec 17490 17384 17491
subst 17433 17435 17238 17487 17492
refl 17429
law 17494
subst 17432 17428 17238 17493 17495
+ 5745 6327
+ 5698 9016
= 17497 17498
spec 9296 5572 9297
spec 17499 17385 17500
subst 17427 17429 17239 17496 17501
refl 17423
law 17503
subst 17426 17422 17239 17502 17504
spec 17499 17386 17500
subst 17421 17423 17240 17505 17506
refl 17417
law 17508
subst 17420 17416 17240 17507 17509
+ 5745 5952
+ 5692 9016
= 17511 17512
spec 9296 5563 9297
spec 17513 17387 17514
subst 17415 17417 17241 17510 17515
refl 17411
law 17517
subst 17414 17410 17241 17516 17518
spec 17513 17388 17514
subst 17409 17411 17242 17519 17520
refl 17405
law 17522
subst 17408 17404 17242 17521 17523
spec 9314 17389 9315
subst 17403 17405 17243 17524 17525
+ 5611 15252
+ 5609 17527
+ 5747 15289
+ 5745 17529
= 17530 9016
= 17529 1
+ 5611 15251
+ 5557 17533
+ 5747 15288
+ 5735 17535
= 17536 5827
= 17535 1
+ 5611 15250
+ 5563 17539
+ 5747 15287
+ 5692 17541
= 17542 5952
= 17541 1
+ 5611 15249
+ 5563 17545
+ 5747 15286
+ 5692 17547
= 17548 5952
= 17547 1
+ 5611 15248
+ 5572 17551
+ 5747 15285
+ 5698 17553
= 17554 6327
= 17553 1
+ 5611 15247
+ 5572 17557
+ 5747 15284
+ 5698 17559
= 17560 6327
= 17559 1
+ 5611 15246
+ 5581 17563
+ 5747 15283
+ 5599 17565
= 17566 6610
= 17565 1
+ 5611 15245
+ 5589 17569
+ 5747 15282
+ 5704 17571
= 17572 7101
= 17571 1
+ 5611 15244
+ 5589 17575
+ 5747 15281
+ 5704 17577
= 17578 7101
= 17577 1
+ 5611 5605
+ 5595 17581
+ 5747 5741
+ 5609 17583
= 17584 7615
+ 1 5747
= 9254 17586
spec 15 5611 452
spec 17587 5605 17588
refl 17582
law 17590
subst 17585 17581 17381 17589 17591
+ 5747 7615
+ 5609 9254
= 17593 17594
* 221 4661
* 221 17596
+ 17597 8
+ 17597 1
+ 5 17599
= 17598 17600
all 17601
spec 34 5611 452
spec 17602 5595 17603
spec 17595 5605 17604
subst 17580 17582 17382 17592 17605
refl 17576
law 17607
subst 17579 17575 17382 17606 17608
+ 5747 7101
+ 5704 9254
= 17610 17611
spec 17602 5589 17603
spec 17612 15244 17613
subst 17574 17576 17383 17609 17614
refl 17570
law 17616
subst 17573 17569 17383 17615 17617
spec 17612 15245 17613
subst 17568 17570 17384 17618 17619
refl 17564
law 17621
subst 17567 17563 17384 17620 17622
+ 5747 6610
+ 5599 9254
= 17624 17625
spec 17602 5581 17603
spec 17626 15246 17627
subst 17562 17564 17385 17623 17628
refl 17558
law 17630
subst 17561 17557 17385 17629 17631
+ 5747 6327
+ 5698 9254
= 17633 17634
spec 17602 5572 17603
spec 17635 15247 17636
subst 17556 17558 17386 17632 17637
refl 17552
law 17639
subst 17555 17551 17386 17638 17640
spec 17635 15248 17636
subst 17550 17552 17387 17641 17642
refl 17546
law 17644
subst 17549 17545 17387 17643 17645
+ 5747 5952
+ 5692 9254
= 17647 17648
spec 17602 5563 17603
spec 17649 15249 17650
subst 17544 17546 17388 17646 17651
refl 17540
law 17653
subst 17543 17539 17388 17652 17654
spec 17649 15250 17650
subst 17538 17540 17389 17655 17656
refl 17534
law 17658
subst 17537 17533 17389 17657 17659
+ 5747 5827
+ 5735 9254
= 17661 17662
spec 17602 5557 17603
spec 17663 15251 17664
subst 17532 17534 17390 17660 17665
refl 17528
law 17667
subst 17531 17527 17390 17666 17668
+ 5748 1
+ 5745 9254
= 17670 17671
+ 9291 5
+ 17673 1
= 17674 9292
all 17675
spec 23 5609 452
spec 17676 5611 17677
spec 17672 15252 17678
subst 17380 17528 17391 17669 17679
subst 17380 17391 17243 17526 17680
refl 17376
law 17682
subst 17379 17375 17243 17681 17683
+ 5749 1
+ 5743 17670
= 17685 17686
+ 9089 5
+ 17688 1
= 17689 9090
all 17690
spec 23 5607 452
spec 17691 5612 17692
spec 17687 15252 17693
subst 17233 17376 17244 17684 17694
subst 17233 17244 17127 17374 17695
refl 17229
law 17697
subst 17232 17228 17127 17696 17698
+ 15254 1
+ 5710 17685
= 17700 17701
spec 8238 5613 8239
spec 17702 15252 17703
subst 17118 17229 17128 17699 17704
subst 17118 17128 17012 17227 17705
refl 17114
law 17707
subst 17117 17113 17012 17706 17708
+ 15255 1
+ 5710 17700
= 17710 17711
spec 8238 15217 8239
spec 17712 15252 17713
subst 17003 17114 17013 17709 17714
subst 17003 17013 16897 17112 17715
refl 16999
law 17717
subst 17002 16998 16897 17716 17718
+ 15256 1
+ 5708 17710
= 17720 17721
spec 8253 15218 8254
spec 17722 15252 17723
subst 16888 16999 16898 17719 17724
subst 16888 16898 16770 16997 17725
refl 16884
law 17727
subst 16887 16883 16770 17726 17728
+ 15257 1
+ 5708 17720
= 17730 17731
spec 8253 15219 8254
spec 17732 15252 17733
subst 16761 16884 16771 17729 17734
subst 16761 16771 16623 16882 17735
refl 16757
law 17737
subst 16760 16756 16623 17736 17738
+ 15258 1
+ 5739 17730
= 17740 17741
+ 16687 5
+ 17743 1
= 17744 16688
all 17745
spec 23 5599 452
spec 17746 15220 17747
spec 17742 15252 17748
subst 16614 16757 16624 17739 17749
subst 16614 16624 16488 16755 17750
refl 16610
law 17752
subst 16613 16609 16488 17751 17753
+ 15259 1
+ 5611 17740
= 17755 17756
spec 9327 15221 9328
spec 17757 15252 17758
subst 16479 16610 16489 17754 17759
subst 16479 16489 16373 16608 17760
refl 16475
law 17762
subst 16478 16474 16373 17761 17763
+ 15260 1
+ 5607 17755
= 17765 17766
spec 8873 15222 8874
spec 17767 15252 17768
subst 16365 16475 16374 17764 17769
subst 16365 16374 16271 16473 17770
refl 16361
law 17772
subst 16364 16360 16271 17771 17773
+ 15261 1
+ 5706 17765
= 17775 17776
spec 8278 15223 8279
spec 17777 15252 17778
subst 16263 16361 16272 17774 17779
subst 16263 16272 16169 16359 17780
refl 16259
law 17782
subst 16262 16258 16169 17781 17783
+ 15262 1
+ 5706 17775
= 17785 17786
spec 8278 15224 8279
spec 17787 15252 17788
subst 16161 16259 16170 17784 17789
subst 16161 16170 16091 16257 17790
refl 16157
law 17792
subst 16160 16156 16091 17791 17793
+ 15263 1
+ 5603 17785
= 17795 17796
spec 8328 15225 8329
spec 17797 15252 17798
subst 16085 16157 16092 17794 17799
subst 16085 16092 16007 16155 17800
refl 16081
law 17802
subst 16084 16080 16007 17801 17803
+ 15264 1
+ 5603 17795
= 17805 17806
spec 8328 15226 8329
spec 17807 15252 17808
subst 16001 16081 16008 17804 17809
subst 16001 16008 15931 16079 17810
refl 15997
law 17812
subst 16000 15996 15931 17811 17813
+ 15265 1
+ 5702 17805
= 17815 17816
spec 8353 15227 8354
spec 17817 15252 17818
subst 15925 15997 15932 17814 17819
subst 15925 15932 15851 15995 17820
refl 15921
law 17822
subst 15924 15920 15851 17821 17823
+ 15266 1
+ 5702 17815
= 17825 17826
spec 8353 15228 8354
spec 17827 15252 17828
subst 15845 15921 15852 17824 17829
subst 15845 15852 15751 15919 17830
refl 15841
law 17832
subst 15844 15840 15751 17831 17833
+ 15267 1
+ 5737 17825
= 17835 17836
+ 15794 5
+ 17838 1
= 17839 15795
all 17840
spec 23 5583 452
spec 17841 15229 17842
spec 17837 15252 17843
subst 15745 15841 15752 17834 17844
subst 15745 15752 15679 15839 17845
refl 15741
law 17847
subst 15744 15740 15679 17846 17848
+ 15268 1
+ 5597 17835
= 17850 17851
spec 9167 15230 9168
spec 17852 15252 17853
subst 15674 15741 15680 17849 17854
subst 15674 15680 15608 15739 17855
refl 15670
law 17857
subst 15673 15669 15608 17856 17858
+ 15269 1
+ 5595 17850
= 17860 17861
spec 8888 15231 8889
spec 17862 15252 17863
subst 15603 15670 15609 17859 17864
subst 15603 15609 15545 15668 17865
refl 15599
law 17867
subst 15602 15598 15545 17866 17868
+ 15270 1
+ 5700 17860
= 17870 17871
spec 8378 15232 8379
spec 17872 15252 17873
subst 15540 15599 15546 17869 17874
subst 15540 15546 15478 15597 17875
refl 15536
law 17877
subst 15539 15535 15478 17876 17878
+ 15271 1
+ 5700 17870
= 17880 17881
spec 8378 15233 8379
spec 17882 15252 17883
subst 15473 15536 15479 17879 17884
subst 15473 15479 15439 15534 17885
refl 15469
law 17887
subst 15472 15468 15439 17886 17888
+ 15272 1
+ 5695 17880
= 17890 17891
spec 8428 15234 8429
spec 17892 15252 17893
subst 15436 15469 15440 17889 17894
subst 15436 15440 15398 15467 17895
refl 15432
law 17897
subst 15435 15431 15398 17896 17898
+ 15273 1
+ 5695 17890
= 17900 17901
spec 8428 15235 8429
spec 17902 15252 17903
subst 15395 15432 15399 17899 17904
subst 15395 15399 15361 15430 17905
refl 15391
law 17907
subst 15394 15390 15361 17906 17908
+ 15274 1
+ 5591 17900
= 17910 17911
spec 8453 15236 8454
spec 17912 15252 17913
subst 15358 15391 15362 17909 17914
subst 15358 15362 15324 15389 17915
refl 15354
law 17917
subst 15357 15353 15324 17916 17918
+ 15275 1
+ 5591 17910
= 17920 17921
spec 8453 15237 8454
spec 17922 15252 17923
subst 15321 15354 15325 17919 17924
subst 15321 15325 5873 15352 17925
refl 15317
law 17927
subst 15320 15316 5873 17926 17928
+ 15276 1
+ 5587 17920
= 17930 17931
spec 8503 15238 8504
spec 17932 15252 17933
subst 15315 15317 5896 17929 17934
subst 15315 5896 5765 5901 17935
refl 15311
law 17937
subst 15314 15310 5765 17936 17938
+ 15277 1
+ 5587 17930
= 17940 17941
spec 8503 15239 8504
spec 17942 15252 17943
subst 15309 15311 5821 17939 17944
subst 15309 5821 5647 5839 17945
refl 15305
law 17947
subst 15308 15304 5647 17946 17948
+ 15278 1
+ 5583 17940
= 17950 17951
spec 9358 15240 9359
spec 17952 15252 17953
subst 15303 15305 5648 17949 17954
refl 15299
law 17956
subst 15302 15298 5648 17955 17957
+ 15279 1
+ 5581 17950
= 17959 17960
spec 9183 15241 9184
spec 17961 15252 17962
subst 15297 15299 5649 17958 17963
refl 15293
law 17965
subst 15296 15292 5649 17964 17966
+ 15280 1
+ 5579 17959
= 17968 17969
spec 8904 15242 8905
spec 17970 15252 17971
subst 15291 15293 5650 17967 17972
+ 15243 5533
+ 15280 5547
= 17975 17968
= 5547 1
+ 5589 5605
+ 5589 17978
+ 5581 17979
+ 5572 17980
+ 5572 17981
+ 5563 17982
+ 5563 17983
+ 5557 17984
+ 17985 5595
+ 5704 5741
+ 5704 17987
+ 5599 17988
+ 5698 17989
+ 5698 17990
+ 5692 17991
+ 5692 17992
+ 5735 17993
+ 17994 5609
= 17995 1
+ 17984 5595
+ 5557 17997
+ 17993 5609
+ 5735 17999
= 18000 5827
= 17999 1
+ 17983 5595
+ 5563 18003
+ 17992 5609
+ 5692 18005
= 18006 5952
= 18005 1
+ 17982 5595
+ 5563 18009
+ 17991 5609
+ 5692 18011
= 18012 5952
= 18011 1
+ 17981 5595
+ 5572 18015
+ 17990 5609
+ 5698 18017
= 18018 6327
= 18017 1
+ 17980 5595
+ 5572 18021
+ 17989 5609
+ 5698 18023
= 18024 6327
= 18023 1
+ 17979 5595
+ 5581 18027
+ 17988 5609
+ 5599 18029
= 18030 6610
= 18029 1
+ 17978 5595
+ 5589 18033
+ 17987 5609
+ 5704 18035
= 18036 7101
= 18035 1
+ 5605 5595
+ 5589 18039
+ 5741 5609
+ 5704 18041
= 18042 7101
+ 1 5741
= 8779 18044
spec 15 5605 452
spec 18045 5595 18046
refl 18040
law 18048
subst 18043 18039 15244 18047 18049
+ 17987 1
+ 5704 8779
= 18051 18052
spec 8303 5605 8304
spec 18053 5595 18054
subst 18038 18040 15245 18050 18055
refl 18034
law 18057
subst 18037 18033 15245 18056 18058
+ 17988 1
+ 5704 18051
= 18060 18061
spec 8303 17978 8304
spec 18062 5595 18063
subst 18032 18034 15246 18059 18064
refl 18028
law 18066
subst 18031 18027 15246 18065 18067
+ 17989 1
+ 5599 18060
= 18069 18070
spec 9342 17979 9343
spec 18071 5595 18072
subst 18026 18028 15247 18068 18073
refl 18022
law 18075
subst 18025 18021 15247 18074 18076
+ 17990 1
+ 5698 18069
= 18078 18079
spec 8403 17980 8404
spec 18080 5595 18081
subst 18020 18022 15248 18077 18082
refl 18016
law 18084
subst 18019 18015 15248 18083 18085
+ 17991 1
+ 5698 18078
= 18087 18088
spec 8403 17981 8404
spec 18089 5595 18090
subst 18014 18016 15249 18086 18091
refl 18010
law 18093
subst 18013 18009 15249 18092 18094
+ 17992 1
+ 5692 18087
= 18096 18097
spec 8478 17982 8479
spec 18098 5595 18099
subst 18008 18010 15250 18095 18100
refl 18004
law 18102
subst 18007 18003 15250 18101 18103
+ 17993 1
+ 5692 18096
= 18105 18106
spec 8478 17983 8479
spec 18107 5595 18108
subst 18002 18004 15251 18104 18109
refl 17998
law 18111
subst 18001 17997 15251 18110 18112
+ 17994 1
+ 5735 18105
= 18114 18115
* 219 4661
* 219 18117
+ 18118 5
+ 18119 1
+ 18118 8
= 18120 18121
all 18122
spec 23 5557 452
spec 18123 17984 18124
spec 18116 5595 18125
subst 17996 17998 15252 18113 18126
+ 17985 5532
+ 17994 5546
= 18129 18114
= 5546 1
= 9924 1
subst 18132 10413 5595 10439 10441
* 10408 263
* 9877 234
= 18135 10417
refl 18134
law 18137
subst 18136 263 10408 10424 18138
= 5546 12454
refl 5532
law 18141
subst 18140 263 10408 10424 18142
subst 18131 18134 10440 18139 18143
subst 18131 10440 5595 18133 18144
refl 18128
law 18146
subst 18130 5532 5595 18145 18147
+ 1 5546
= 5547 18149
= 5545 1
* 12255 12255
* 12258 12258
= 18153 1
+ 5563 5572
+ 5557 18155
+ 5563 17981
+ 18156 18157
+ 5692 5698
+ 5735 18159
+ 5692 17990
+ 18160 18161
= 18162 1
+ 18155 18157
+ 5557 18164
+ 18159 18161
+ 5735 18166
= 18167 5827
= 18166 1
+ 5572 18157
+ 5563 18170
+ 5698 18161
+ 5692 18172
= 18173 5952
spec 12595 17981 12596
refl 18171
law 18176
subst 18174 18170 17983 18175 18177
+ 18159 1
= 18179 12594
spec 8478 5572 8479
spec 18180 18157 18181
subst 18169 18171 17984 18178 18182
refl 18165
law 18184
subst 18168 18164 17984 18183 18185
+ 18160 1
+ 5735 18179
= 18187 18188
spec 18123 18155 18124
spec 18189 18157 18190
subst 18163 18165 17985 18186 18191
* 9741 12255
* 12254 12255
+ 18193 18194
* 9744 12258
* 12257 12258
+ 18196 18197
= 18198 1
+ 18156 18194
+ 18160 18197
= 18201 18187
= 18197 1
+ 5581 5589
+ 5563 18204
+ 5572 17978
+ 18205 18206
+ 5599 5704
+ 5692 18208
+ 5698 17987
+ 18209 18210
= 18211 1
+ 18204 18206
+ 5563 18213
+ 18208 18210
+ 5692 18215
= 18216 5952
= 18215 1
+ 5572 17979
+ 5581 18219
+ 5599 6327
+ 5698 6610
= 18221 18222
spec 9228 5572 9229
spec 18223 17979 18224
+ 5589 18206
+ 5581 18226
+ 5704 18210
+ 5599 18228
= 18229 6610
+ 5704 6327
+ 5698 7101
= 18231 18232
spec 7110 5572 7111
spec 18233 17978 18234
refl 18227
law 18236
subst 18230 18226 18219 18235 18237
+ 18208 1
= 18239 7118
spec 9342 5589 9343
spec 18240 18206 18241
subst 18218 18227 18220 18238 18242
subst 18218 18220 17981 18225 18243
refl 18214
law 18245
subst 18217 18213 17981 18244 18246
+ 18209 1
+ 5692 18239
= 18248 18249
spec 8478 18204 8479
spec 18250 18206 18251
subst 18212 18214 18157 18247 18252
* 10077 12255
* 10731 12255
+ 18254 18255
* 9520 12258
* 5558 12258
+ 18257 18258
= 18259 1
+ 18205 18255
+ 18209 18258
= 18262 18248
= 18258 1
* 10731 9741
* 10731 12254
+ 18265 18266
* 5558 9744
* 5558 12257
+ 18268 18269
= 18270 1
+ 5572 18266
+ 5698 18269
= 18273 6327
= 18269 1
* 10731 10077
+ 18276 10778
* 5558 9520
* 5558 5558
+ 18278 18279
= 18280 1
+ 5589 10778
+ 5704 18279
= 18283 7101
= 18279 1
subst 18285 10738 5605 10777 10779
refl 18282
law 18287
subst 18284 10778 5605 18286 18288
+ 1 18279
= 18280 18290
= 18278 1
* 225 10077
* 215 18293
* 221 9520
* 225 18295
= 18296 9418
= 18295 1
* 10931 218
spec 10942 218 10943
* 239 218
* 263 214
= 18302 9898
refl 18301
law 18304
subst 18303 239 10931 10947 18305
= 1 18302
spec 10954 218 10955
subst 18307 18301 18293 18308 18305
subst 18298 18301 18299 18306 18309
subst 18298 18299 14452 18300 18310
refl 18294
law 18312
subst 18297 18293 14452 18311 18313
spec 10747 10077 10748
subst 18292 18294 14453 18314 18315
subst 18292 14453 5589 14477 18316
refl 18277
law 18318
subst 18291 18276 5589 18317 18319
subst 18281 18282 17978 18289 18320
* 5558 12461
+ 18278 10744
= 18322 18323
* 5573 8
* 5573 5
* 5573 1
+ 18326 18327
= 18325 18328
all 18329
spec 71 10731 452
spec 18330 10077 18331
spec 18324 10731 18332
subst 18275 18277 17978 18321 18333
refl 18272
law 18335
subst 18274 18266 17978 18334 18336
+ 1 18269
= 18270 18338
= 18268 1
* 225 9741
* 215 18341
* 221 9744
* 225 18343
= 18344 9418
= 18343 1
* 11021 214
spec 11032 214 11033
* 226 214
* 223 4610
= 18350 9436
refl 18349
law 18352
subst 18351 226 11021 11037 18353
= 1 18350
spec 11044 214 11045
subst 18355 18349 18341 18356 18353
subst 18346 18349 18347 18354 18357
subst 18346 18347 15042 18348 18358
refl 18342
law 18360
subst 18345 18341 15042 18359 18361
spec 10747 9741 10748
subst 18340 18342 15043 18362 18363
subst 18340 15043 5572 15059 18364
refl 18267
law 18366
subst 18339 18265 5572 18365 18367
subst 18271 18272 18206 18337 18368
* 5558 12482
+ 18268 10744
= 18370 18371
spec 18330 9741 18331
spec 18372 12254 18373
subst 18264 18267 18206 18369 18374
refl 18261
law 18376
subst 18263 18255 18206 18375 18377
+ 1 18258
= 18259 18379
= 18257 1
* 10077 9741
* 10077 12254
+ 18382 18383
* 9520 9744
* 9520 12257
+ 18385 18386
= 18387 1
+ 5563 18383
+ 5692 18386
= 18390 5952
= 18386 1
* 10077 10731
+ 10109 18393
* 9520 5558
+ 9564 18395
= 18396 1
+ 5581 18393
+ 5599 18395
= 18399 6610
= 18395 1
* 218 10731
* 222 18402
* 214 5558
* 219 18404
= 18405 3217
= 18404 1
* 215 4820
* 225 4858
= 18409 9418
refl 18408
law 18411
subst 18410 4820 5564 14485 18412
* 9877 225
spec 9893 225 9894
* 234 225
* 4810 221
= 18417 10752
refl 18416
law 18419
subst 18418 234 9877 9902 18420
= 1 18417
spec 9909 225 9916
subst 18422 18416 18402 18423 18420
subst 18407 18416 18414 18421 18424
subst 18407 18414 18408 18415 18425
subst 18407 18408 5588 18413 18426
refl 18403
law 18428
subst 18406 18402 5588 18427 18429
spec 10088 10731 10089
subst 18401 18403 5589 18430 18431
refl 18398
law 18433
subst 18400 18393 5589 18432 18434
+ 1 18395
= 18396 18436
= 9564 1
subst 18438 10082 5581 10108 10110
refl 18394
law 18440
subst 18437 10109 5581 18439 18441
subst 18397 18398 18204 18435 18442
* 9520 12461
+ 9564 10086
= 18444 18445
* 9523 8
* 9523 5
+ 18448 9534
= 18447 18449
all 18450
spec 71 10077 452
spec 18451 10077 18452
spec 18446 10731 18453
subst 18392 18394 18204 18443 18454
refl 18389
law 18456
subst 18391 18383 18204 18455 18457
+ 1 18386
= 18387 18459
= 18385 1
* 218 9741
* 222 18462
* 214 9744
* 219 18464
= 18465 3217
= 18464 1
* 10167 214
spec 10178 214 10179
* 251 214
* 245 4610
= 18471 9436
refl 18470
law 18473
subst 18472 251 10167 10183 18474
= 1 18471
spec 10190 214 10191
subst 18476 18470 18462 18477 18474
subst 18467 18470 18468 18475 18478
subst 18467 18468 13691 18469 18479
refl 18463
law 18481
subst 18466 18462 13691 18480 18482
spec 10088 9741 10089
subst 18461 18463 13692 18483 18484
subst 18461 13692 5563 13724 18485
refl 18384
law 18487
subst 18460 18382 5563 18486 18488
subst 18388 18389 18205 18458 18489
* 9520 12482
+ 18385 10086
= 18491 18492
spec 18451 9741 18452
spec 18493 12254 18494
subst 18381 18384 18205 18490 18495
refl 18256
law 18497
subst 18380 18254 18205 18496 18498
subst 18260 18261 18207 18378 18499
spec 12382 12255 12389
subst 18203 18256 18207 18500 18501
subst 18203 18207 18157 18253 18502
refl 18200
law 18504
subst 18202 18194 18157 18503 18505
+ 1 18197
= 18198 18507
= 18196 1
* 9741 12254
+ 9784 18510
* 9744 9744
* 9744 12257
+ 18512 18513
= 18514 1
+ 5557 18510
+ 5735 18513
= 18517 5827
= 18513 1
* 9741 10077
* 9741 10731
+ 18520 18521
* 9744 9520
* 9744 5558
+ 18523 18524
= 18525 1
+ 5563 18521
+ 5692 18524
= 18528 5952
= 18524 1
* 214 10731
* 124 18531
* 4610 5558
* 222 18533
= 18534 2973
= 18533 1
* 215 4810
* 225 4848
= 18538 9418
refl 18537
law 18540
subst 18539 4810 5570 14551 18541
* 9407 225
spec 9425 225 9432
* 216 225
* 4800 221
= 18546 10752
refl 18545
law 18548
subst 18547 216 9407 9440 18549
= 1 18546
spec 9447 225 9454
subst 18551 18545 18531 18552 18549
subst 18536 18545 18543 18550 18553
subst 18536 18543 18537 18544 18554
subst 18536 18537 5571 18542 18555
refl 18532
law 18557
subst 18535 18531 5571 18556 18558
spec 9757 10731 9763
subst 18530 18532 5572 18559 18560
refl 18527
law 18562
subst 18529 18521 5572 18561 18563
+ 1 18524
= 18525 18565
= 18523 1
* 214 10077
* 124 18568
* 4610 9520
* 222 18570
= 18571 2973
= 18570 1
* 222 4913
* 219 4958
= 18575 3217
refl 18574
law 18577
subst 18576 4913 5561 13734 18578
* 9635 218
spec 9651 218 9657
* 245 218
* 4819 214
= 18583 9898
refl 18582
law 18585
subst 18584 245 9635 9662 18586
= 1 18583
spec 9669 218 9670
subst 18588 18582 18568 18589 18586
subst 18573 18582 18580 18587 18590
subst 18573 18580 18574 18581 18591
subst 18573 18574 5562 18579 18592
refl 18569
law 18594
subst 18572 18568 5562 18593 18595
spec 9757 10077 9763
subst 18567 18569 5563 18596 18597
refl 18522
law 18599
subst 18566 18520 5563 18598 18600
subst 18526 18527 18155 18564 18601
* 9744 12461
+ 18523 9755
= 18603 18604
* 12437 8
* 12437 5
+ 18607 12440
= 18606 18608
all 18609
spec 71 9741 452
spec 18610 10077 18611
spec 18605 10731 18612
subst 18519 18522 18155 18602 18613
refl 18516
law 18615
subst 18518 18510 18155 18614 18616
+ 1 18513
= 18514 18618
= 18512 1
subst 18620 9749 5557 9783 9785
refl 18511
law 18622
subst 18619 9784 5557 18621 18623
subst 18515 18516 18156 18617 18624
* 9744 12482
+ 18512 9755
= 18626 18627
spec 18610 9741 18611
spec 18628 12254 18629
subst 18509 18511 18156 18625 18630
refl 18195
law 18632
subst 18508 18193 18156 18631 18633
subst 18199 18200 18158 18506 18634
spec 12436 12255 12445
subst 18154 18195 18158 18635 18636
subst 18154 18158 17985 18192 18637
* 12255 261
* 12258 4733
= 18640 12434
refl 18639
law 18642
subst 18641 261 12255 12497 18643
* 1 4733
= 5545 18645
refl 5531
law 18647
subst 18646 261 12255 12497 18648
subst 18151 18639 18152 18644 18649
subst 18151 18152 17985 18638 18650
refl 5533
law 18652
subst 18150 5531 17985 18651 18653
subst 17977 18128 17986 18148 18654
subst 17977 17986 15252 18127 18655
refl 17974
law 18657
subst 17976 5533 15252 18656 18658
+ 1 5547
= 5548 18660
= 5544 1
+ 5603 5612
+ 5603 18663
+ 5599 18664
+ 5597 18665
+ 5587 18666
+ 5587 18667
+ 5579 18668
+ 5577 18669
+ 5575 18670
+ 5575 18671
+ 5569 18672
+ 5569 18673
+ 5566 18674
+ 5566 18675
+ 5560 18676
+ 5560 18677
+ 5553 18678
+ 5551 18679
+ 5601 5607
+ 5601 18681
+ 5593 18682
+ 5591 18683
+ 5591 18684
+ 5585 18685
+ 5585 18686
+ 5583 18687
+ 5555 18688
+ 18680 18689
+ 5710 5748
+ 5710 18691
+ 5739 18692
+ 5611 18693
+ 5603 18694
+ 5603 18695
+ 5597 18696
+ 5595 18697
+ 5700 18698
+ 5700 18699
+ 5695 18700
+ 5695 18701
+ 5591 18702
+ 5591 18703
+ 5587 18704
+ 5587 18705
+ 5581 18706
+ 5579 18707
+ 5708 5743
+ 5708 18709
+ 5607 18710
+ 5706 18711
+ 5706 18712
+ 5702 18713
+ 5702 18714
+ 5737 18715
+ 5583 18716
+ 18708 18717
= 18718 1
+ 18679 18689
+ 5551 18720
+ 18707 18717
+ 5579 18722
= 18723 5811
= 18722 1
+ 18678 18689
+ 5553 18726
+ 18706 18717
+ 5581 18728
= 18729 5818
= 18728 1
+ 5555 15239
+ 5560 18732
spec 5845 15239 5846
+ 18677 18689
+ 5560 18735
+ 18705 18717
+ 5587 18737
= 18738 5829
= 18737 1
+ 5555 15238
+ 5560 18741
spec 5845 15238 5846
+ 18676 18689
+ 5560 18744
+ 18704 18717
+ 5587 18746
= 18747 5829
= 18746 1
+ 5555 15237
+ 5566 18750
spec 6094 15237 6095
+ 18675 18689
+ 5566 18753
+ 18703 18717
+ 5591 18755
= 18756 6078
= 18755 1
+ 5555 15236
+ 5566 18759
spec 6094 15236 6095
+ 18674 18689
+ 5566 18762
+ 18702 18717
+ 5591 18764
= 18765 6078
= 18764 1
+ 5555 15235
+ 5569 18768
spec 6220 15235 6221
+ 18673 18689
+ 5569 18771
+ 18701 18717
+ 5695 18773
= 18774 6201
= 18773 1
+ 5555 15234
+ 5569 18777
spec 6220 15234 6221
+ 18672 18689
+ 5569 18780
+ 18700 18717
+ 5695 18782
= 18783 6201
= 18782 1
+ 5555 15233
+ 5575 18786
spec 6471 15233 6472
+ 18671 18689
+ 5575 18789
+ 18699 18717
+ 5700 18791
= 18792 6453
= 18791 1
+ 5555 15232
+ 5575 18795
spec 6471 15232 6472
+ 18670 18689
+ 5575 18798
+ 18698 18717
+ 5700 18800
= 18801 6453
= 18800 1
+ 5555 15231
+ 5577 18804
spec 8606 15231 8607
+ 18669 18689
+ 5577 18807
+ 18697 18717
+ 5595 18809
= 18810 6596
= 18809 1
+ 5555 15230
+ 5579 18813
spec 8974 15230 8975
+ 18668 18689
+ 5579 18816
+ 18696 18717
+ 5597 18818
= 18819 6603
= 18818 1
+ 5585 15226
+ 5585 18822
+ 5583 18823
+ 5555 18824
+ 5587 18825
+ 5702 15263
+ 5702 18827
+ 5737 18828
+ 5583 18829
+ 5603 18830
= 18831 1
+ 5587 18824
+ 5555 18833
+ 5603 18829
+ 5583 18835
= 18836 5825
= 18835 1
+ 5587 18823
+ 5583 18839
+ 5603 18828
+ 5737 18841
= 18842 6612
= 18841 1
+ 5587 18822
+ 5585 18845
+ 5603 18827
+ 5702 18847
= 18848 6614
+ 5603 6614
+ 5702 5833
= 18850 18851
spec 6865 5585 6866
spec 18852 15226 18853
refl 18846
law 18855
subst 18849 18845 15228 18854 18856
spec 18852 18822 18853
subst 18844 18846 15229 18857 18858
refl 18840
law 18860
subst 18843 18839 15229 18859 18861
spec 6860 18823 6867
subst 18838 18840 15230 18862 18863
refl 18834
law 18865
subst 18837 18833 15230 18864 18866
spec 6910 18824 6911
subst 18832 18834 18813 18867 18868
+ 18667 18689
+ 5587 18870
+ 18695 18717
+ 5603 18872
= 18873 5833
= 18872 1
+ 5585 15225
+ 5585 18876
+ 5583 18877
+ 5555 18878
+ 5587 18879
+ 5702 15262
+ 5702 18881
+ 5737 18882
+ 5583 18883
+ 5603 18884
= 18885 1
+ 5587 18878
+ 5555 18887
+ 5603 18883
+ 5583 18889
= 18890 5825
= 18889 1
+ 5587 18877
+ 5583 18893
+ 5603 18882
+ 5737 18895
= 18896 6612
= 18895 1
+ 5587 18876
+ 5585 18899
+ 5603 18881
+ 5702 18901
= 18902 6614
spec 18852 15225 18853
refl 18900
law 18905
subst 18903 18899 18822 18904 18906
spec 18852 18876 18853
subst 18898 18900 18823 18907 18908
refl 18894
law 18910
subst 18897 18893 18823 18909 18911
spec 6860 18877 6867
subst 18892 18894 18824 18912 18913
refl 18888
law 18915
subst 18891 18887 18824 18914 18916
spec 6910 18878 6911
subst 18886 18888 18825 18917 18918
+ 18666 18689
+ 5587 18920
+ 18694 18717
+ 5603 18922
= 18923 5833
= 18922 1
+ 5593 15221
+ 5591 18926
+ 5591 18927
+ 5585 18928
+ 5585 18929
+ 5583 18930
+ 5555 18931
+ 5597 18932
+ 5607 15258
+ 5706 18934
+ 5706 18935
+ 5702 18936
+ 5702 18937
+ 5737 18938
+ 5583 18939
+ 5611 18940
= 18941 1
+ 5597 18931
+ 5555 18943
+ 5611 18939
+ 5583 18945
= 18946 5825
= 18945 1
+ 5597 18930
+ 5583 18949
+ 5611 18938
+ 5737 18951
= 18952 6612
= 18951 1
+ 5597 18929
+ 5585 18955
+ 5611 18937
+ 5702 18957
= 18958 6614
= 18957 1
+ 5597 18928
+ 5585 18961
+ 5611 18936
+ 5702 18963
= 18964 6614
= 18963 1
+ 5597 18927
+ 5591 18967
+ 5611 18935
+ 5706 18969
= 18970 6082
= 18969 1
+ 5597 18926
+ 5591 18973
+ 5611 18934
+ 5706 18975
= 18976 6082
+ 5611 7608
+ 5607 7622
= 18978 18979
spec 9257 5593 9258
spec 18980 15221 18981
refl 18974
law 18983
subst 18977 18973 15223 18982 18984
+ 5611 6082
+ 5706 7622
= 18986 18987
spec 9257 5591 9258
spec 18988 18926 18989
subst 18972 18974 15224 18985 18990
refl 18968
law 18992
subst 18971 18967 15224 18991 18993
spec 18988 18927 18989
subst 18966 18968 15225 18994 18995
refl 18962
law 18997
subst 18965 18961 15225 18996 18998
+ 5611 6614
+ 5702 7622
= 19000 19001
spec 9257 5585 9258
spec 19002 18928 19003
subst 18960 18962 18876 18999 19004
refl 18956
law 19006
subst 18959 18955 18876 19005 19007
spec 19002 18929 19003
subst 18954 18956 18877 19008 19009
refl 18950
law 19011
subst 18953 18949 18877 19010 19012
spec 9252 18930 9259
subst 18948 18950 18878 19013 19014
refl 18944
law 19016
subst 18947 18943 18878 19015 19017
+ 5611 5825
+ 5583 7622
= 19019 19020
spec 9257 5555 9258
spec 19021 18931 19022
subst 18942 18944 18879 19018 19023
+ 18665 18689
+ 5597 19025
+ 18693 18717
+ 5611 19027
= 19028 7622
= 19027 1
+ 5593 15220
+ 5591 19031
+ 5591 19032
+ 5585 19033
+ 5585 19034
+ 5583 19035
+ 5555 19036
+ 5599 19037
+ 5607 15257
+ 5706 19039
+ 5706 19040
+ 5702 19041
+ 5702 19042
+ 5737 19043
+ 5583 19044
+ 5739 19045
= 19046 1
+ 5599 19036
+ 5555 19048
+ 5739 19044
+ 5583 19050
= 19051 5825
= 19050 1
+ 5599 19035
+ 5583 19054
+ 5739 19043
+ 5737 19056
= 19057 6612
= 19056 1
+ 5599 19034
+ 5585 19060
+ 5739 19042
+ 5702 19062
= 19063 6614
= 19062 1
+ 5599 19033
+ 5585 19066
+ 5739 19041
+ 5702 19068
= 19069 6614
= 19068 1
+ 5599 19032
+ 5591 19072
+ 5739 19040
+ 5706 19074
= 19075 6082
= 19074 1
+ 5599 19031
+ 5591 19078
+ 5739 19039
+ 5706 19080
= 19081 6082
+ 5739 7608
+ 5607 7624
= 19083 19084
spec 16692 5593 16693
spec 19085 15220 19086
refl 19079
law 19088
subst 19082 19078 18926 19087 19089
+ 5739 6082
+ 5706 7624
= 19091 19092
spec 16692 5591 16693
spec 19093 19031 19094
subst 19077 19079 18927 19090 19095
refl 19073
law 19097
subst 19076 19072 18927 19096 19098
spec 19093 19032 19094
subst 19071 19073 18928 19099 19100
refl 19067
law 19102
subst 19070 19066 18928 19101 19103
+ 5739 6614
+ 5702 7624
= 19105 19106
spec 16692 5585 16693
spec 19107 19033 19108
subst 19065 19067 18929 19104 19109
refl 19061
law 19111
subst 19064 19060 18929 19110 19112
spec 19107 19034 19108
subst 19059 19061 18930 19113 19114
refl 19055
law 19116
subst 19058 19054 18930 19115 19117
+ 5739 6612
+ 5737 7624
= 19119 19120
spec 16692 5583 16693
spec 19121 19035 19122
subst 19053 19055 18931 19118 19123
refl 19049
law 19125
subst 19052 19048 18931 19124 19126
+ 5739 5825
+ 5583 7624
= 19128 19129
spec 16692 5555 16693
spec 19130 19036 19131
subst 19047 19049 18932 19127 19132
+ 18664 18689
+ 5599 19134
+ 18692 18717
+ 5739 19136
= 19137 7624
= 19136 1
+ 5601 15217
+ 5601 19140
+ 5593 19141
+ 5591 19142
+ 5591 19143
+ 5585 19144
+ 5585 19145
+ 5583 19146
+ 5555 19147
+ 5603 19148
+ 5708 15254
+ 5708 19150
+ 5607 19151
+ 5706 19152
+ 5706 19153
+ 5702 19154
+ 5702 19155
+ 5737 19156
+ 5583 19157
+ 5710 19158
= 19159 1
+ 5603 19147
+ 5555 19161
+ 5710 19157
+ 5583 19163
= 19164 5825
= 19163 1
+ 5603 19146
+ 5583 19167
+ 5710 19156
+ 5737 19169
= 19170 6612
= 19169 1
+ 5603 19145
+ 5585 19173
+ 5710 19155
+ 5702 19175
= 19176 6614
= 19175 1
+ 5603 19144
+ 5585 19179
+ 5710 19154
+ 5702 19181
= 19182 6614
= 19181 1
+ 5603 19143
+ 5591 19185
+ 5710 19153
+ 5706 19187
= 19188 6082
= 19187 1
+ 5603 19142
+ 5591 19191
+ 5710 19152
+ 5706 19193
= 19194 6082
= 19193 1
+ 5603 19141
+ 5593 19197
+ 5710 19151
+ 5607 19199
= 19200 7608
= 19199 1
+ 5603 19140
+ 5601 19203
+ 5710 19150
+ 5708 19205
= 19206 7626
spec 11845 15217 11846
refl 19204
law 19209
subst 19207 19203 15219 19208 19210
spec 11845 19140 11846
subst 19202 19204 15220 19211 19212
refl 19198
law 19214
subst 19201 19197 15220 19213 19215
spec 8026 19141 8027
subst 19196 19198 19031 19216 19217
refl 19192
law 19219
subst 19195 19191 19031 19218 19220
spec 14777 19142 14778
subst 19190 19192 19032 19221 19222
refl 19186
law 19224
subst 19189 19185 19032 19223 19225
spec 14777 19143 14778
subst 19184 19186 19033 19226 19227
refl 19180
law 19229
subst 19183 19179 19033 19228 19230
spec 14154 19144 14155
subst 19178 19180 19034 19231 19232
refl 19174
law 19234
subst 19177 19173 19034 19233 19235
spec 14154 19145 14155
subst 19172 19174 19035 19236 19237
refl 19168
law 19239
subst 19171 19167 19035 19238 19240
spec 8035 19146 8036
subst 19166 19168 19036 19241 19242
refl 19162
law 19244
subst 19165 19161 19036 19243 19245
spec 8080 19147 8081
subst 19160 19162 19037 19246 19247
+ 18663 18689
+ 5603 19249
+ 18691 18717
+ 5710 19251
= 19252 6862
= 19251 1
+ 5601 5613
+ 5601 19255
+ 5593 19256
+ 5591 19257
+ 5591 19258
+ 5585 19259
+ 5585 19260
+ 5583 19261
+ 5555 19262
+ 5603 19263
+ 5708 5749
+ 5708 19265
+ 5607 19266
+ 5706 19267
+ 5706 19268
+ 5702 19269
+ 5702 19270
+ 5737 19271
+ 5583 19272
+ 5710 19273
= 19274 1
+ 5603 19262
+ 5555 19276
+ 5710 19272
+ 5583 19278
= 19279 5825
= 19278 1
+ 5603 19261
+ 5583 19282
+ 5710 19271
+ 5737 19284
= 19285 6612
= 19284 1
+ 5603 19260
+ 5585 19288
+ 5710 19270
+ 5702 19290
= 19291 6614
= 19290 1
+ 5603 19259
+ 5585 19294
+ 5710 19269
+ 5702 19296
= 19297 6614
= 19296 1
+ 5603 19258
+ 5591 19300
+ 5710 19268
+ 5706 19302
= 19303 6082
= 19302 1
+ 5603 19257
+ 5591 19306
+ 5710 19267
+ 5706 19308
= 19309 6082
= 19308 1
+ 5603 19256
+ 5593 19312
+ 5710 19266
+ 5607 19314
= 19315 7608
= 19314 1
+ 5603 19255
+ 5601 19318
+ 5710 19265
+ 5708 19320
= 19321 7626
spec 11845 5613 11846
refl 19319
law 19324
subst 19322 19318 19140 19323 19325
spec 11845 19255 11846
subst 19317 19319 19141 19326 19327
refl 19313
law 19329
subst 19316 19312 19141 19328 19330
spec 8026 19256 8027
subst 19311 19313 19142 19331 19332
refl 19307
law 19334
subst 19310 19306 19142 19333 19335
spec 14777 19257 14778
subst 19305 19307 19143 19336 19337
refl 19301
law 19339
subst 19304 19300 19143 19338 19340
spec 14777 19258 14778
subst 19299 19301 19144 19341 19342
refl 19295
law 19344
subst 19298 19294 19144 19343 19345
spec 14154 19259 14155
subst 19293 19295 19145 19346 19347
refl 19289
law 19349
subst 19292 19288 19145 19348 19350
spec 14154 19260 14155
subst 19287 19289 19146 19351 19352
refl 19283
law 19354
subst 19286 19282 19146 19353 19355
spec 8035 19261 8036
subst 19281 19283 19147 19356 19357
refl 19277
law 19359
subst 19280 19276 19147 19358 19360
spec 8080 19262 8081
subst 19275 19277 19148 19361 19362
+ 5612 18689
+ 5603 19364
+ 5748 18717
+ 5710 19366
= 19367 6862
= 19366 1
+ 5607 5611
+ 5601 19370
+ 5601 19371
+ 5593 19372
+ 5591 19373
+ 5591 19374
+ 5585 19375
+ 5585 19376
+ 5583 19377
+ 5555 19378
+ 5609 19379
+ 5743 5747
+ 5708 19381
+ 5708 19382
+ 5607 19383
+ 5706 19384
+ 5706 19385
+ 5702 19386
+ 5702 19387
+ 5737 19388
+ 5583 19389
+ 5745 19390
= 19391 1
+ 5609 19378
+ 5555 19393
+ 5745 19389
+ 5583 19395
= 19396 5825
= 19395 1
+ 5609 19377
+ 5583 19399
+ 5745 19388
+ 5737 19401
= 19402 6612
= 19401 1
+ 5609 19376
+ 5585 19405
+ 5745 19387
+ 5702 19407
= 19408 6614
= 19407 1
+ 5609 19375
+ 5585 19411
+ 5745 19386
+ 5702 19413
= 19414 6614
= 19413 1
+ 5609 19374
+ 5591 19417
+ 5745 19385
+ 5706 19419
= 19420 6082
= 19419 1
+ 5609 19373
+ 5591 19423
+ 5745 19384
+ 5706 19425
= 19426 6082
= 19425 1
+ 5609 19372
+ 5593 19429
+ 5745 19383
+ 5607 19431
= 19432 7608
= 19431 1
+ 5609 19371
+ 5601 19435
+ 5745 19382
+ 5708 19437
= 19438 7626
= 19437 1
+ 5609 19370
+ 5601 19441
+ 5745 19381
+ 5708 19443
= 19444 7626
+ 5745 8673
+ 5743 9016
= 19446 19447
spec 9296 5607 9297
spec 19448 5611 19449
refl 19442
law 19451
subst 19445 19441 5613 19450 19452
+ 5745 7626
+ 5708 9016
= 19454 19455
spec 9296 5601 9297
spec 19456 19370 19457
subst 19440 19442 19255 19453 19458
refl 19436
law 19460
subst 19439 19435 19255 19459 19461
spec 19456 19371 19457
subst 19434 19436 19256 19462 19463
refl 19430
law 19465
subst 19433 19429 19256 19464 19466
+ 5745 7608
+ 5607 9016
= 19468 19469
spec 9296 5593 9297
spec 19470 19372 19471
subst 19428 19430 19257 19467 19472
refl 19424
law 19474
subst 19427 19423 19257 19473 19475
+ 5745 6082
+ 5706 9016
= 19477 19478
spec 9296 5591 9297
spec 19479 19373 19480
subst 19422 19424 19258 19476 19481
refl 19418
law 19483
subst 19421 19417 19258 19482 19484
spec 19479 19374 19480
subst 19416 19418 19259 19485 19486
refl 19412
law 19488
subst 19415 19411 19259 19487 19489
+ 5745 6614
+ 5702 9016
= 19491 19492
spec 9296 5585 9297
spec 19493 19375 19494
subst 19410 19412 19260 19490 19495
refl 19406
law 19497
subst 19409 19405 19260 19496 19498
spec 19493 19376 19494
subst 19404 19406 19261 19499 19500
refl 19400
law 19502
subst 19403 19399 19261 19501 19503
spec 9305 19377 9306
subst 19398 19400 19262 19504 19505
refl 19394
law 19507
subst 19397 19393 19262 19506 19508
+ 5745 5825
+ 5583 9016
= 19510 19511
spec 9296 5555 9297
spec 19512 19378 19513
subst 19392 19394 19263 19509 19514
+ 5611 18689
+ 5609 19516
+ 5747 18717
+ 5745 19518
= 19519 9016
= 19518 1
+ 5611 18688
+ 5555 19522
+ 5747 18716
+ 5583 19524
= 19525 5825
= 19524 1
+ 5611 18687
+ 5583 19528
+ 5747 18715
+ 5737 19530
= 19531 6612
= 19530 1
+ 5611 18686
+ 5585 19534
+ 5747 18714
+ 5702 19536
= 19537 6614
= 19536 1
+ 5611 18685
+ 5585 19540
+ 5747 18713
+ 5702 19542
= 19543 6614
= 19542 1
+ 5611 18684
+ 5591 19546
+ 5747 18712
+ 5706 19548
= 19549 6082
= 19548 1
+ 5611 18683
+ 5591 19552
+ 5747 18711
+ 5706 19554
= 19555 6082
= 19554 1
+ 5611 18682
+ 5593 19558
+ 5747 18710
+ 5607 19560
= 19561 7608
= 19560 1
+ 5611 18681
+ 5601 19564
+ 5747 18709
+ 5708 19566
= 19567 7626
= 19566 1
+ 5611 5607
+ 5601 19570
+ 5747 5743
+ 5708 19572
= 19573 7626
spec 17587 5607 17588
refl 19571
law 19576
subst 19574 19570 19370 19575 19577
+ 5747 7626
+ 5708 9254
= 19579 19580
spec 17602 5601 17603
spec 19581 5607 19582
subst 19569 19571 19371 19578 19583
refl 19565
law 19585
subst 19568 19564 19371 19584 19586
spec 19581 18681 19582
subst 19563 19565 19372 19587 19588
refl 19559
law 19590
subst 19562 19558 19372 19589 19591
+ 5747 7608
+ 5607 9254
= 19593 19594
spec 17602 5593 17603
spec 19595 18682 19596
subst 19557 19559 19373 19592 19597
refl 19553
law 19599
subst 19556 19552 19373 19598 19600
+ 5747 6082
+ 5706 9254
= 19602 19603
spec 17602 5591 17603
spec 19604 18683 19605
subst 19551 19553 19374 19601 19606
refl 19547
law 19608
subst 19550 19546 19374 19607 19609
spec 19604 18684 19605
subst 19545 19547 19375 19610 19611
refl 19541
law 19613
subst 19544 19540 19375 19612 19614
+ 5747 6614
+ 5702 9254
= 19616 19617
spec 17602 5585 17603
spec 19618 18685 19619
subst 19539 19541 19376 19615 19620
refl 19535
law 19622
subst 19538 19534 19376 19621 19623
spec 19618 18686 19619
subst 19533 19535 19377 19624 19625
refl 19529
law 19627
subst 19532 19528 19377 19626 19628
+ 5747 6612
+ 5737 9254
= 19630 19631
spec 17602 5583 17603
spec 19632 18687 19633
subst 19527 19529 19378 19629 19634
refl 19523
law 19636
subst 19526 19522 19378 19635 19637
+ 5747 5825
+ 5583 9254
= 19639 19640
spec 17602 5555 17603
spec 19641 18688 19642
subst 19521 19523 19379 19638 19643
refl 19517
law 19645
subst 19520 19516 19379 19644 19646
spec 17672 18689 17678
subst 19369 19517 19380 19647 19648
subst 19369 19380 19263 19515 19649
refl 19365
law 19651
subst 19368 19364 19263 19650 19652
+ 18691 1
+ 5710 17670
= 19654 19655
spec 8238 5612 8239
spec 19656 18689 19657
subst 19254 19365 19264 19653 19658
subst 19254 19264 19148 19363 19659
refl 19250
law 19661
subst 19253 19249 19148 19660 19662
+ 18692 1
+ 5710 19654
= 19664 19665
spec 8238 18663 8239
spec 19666 18689 19667
subst 19139 19250 19149 19663 19668
subst 19139 19149 19037 19248 19669
refl 19135
law 19671
subst 19138 19134 19037 19670 19672
+ 18693 1
+ 5739 19664
= 19674 19675
spec 17746 18664 17747
spec 19676 18689 19677
subst 19030 19135 19038 19673 19678
subst 19030 19038 18932 19133 19679
refl 19026
law 19681
subst 19029 19025 18932 19680 19682
+ 18694 1
+ 5611 19674
= 19684 19685
spec 9327 18665 9328
spec 19686 18689 19687
subst 18925 19026 18933 19683 19688
subst 18925 18933 18879 19024 19689
refl 18921
law 19691
subst 18924 18920 18879 19690 19692
+ 18695 1
+ 5603 19684
= 19694 19695
spec 8328 18666 8329
spec 19696 18689 19697
subst 18875 18921 18880 19693 19698
subst 18875 18880 18825 18919 19699
refl 18871
law 19701
subst 18874 18870 18825 19700 19702
+ 18696 1
+ 5603 19694
= 19704 19705
spec 8328 18667 8329
spec 19706 18689 19707
subst 18821 18871 18826 19703 19708
subst 18821 18826 18813 18869 19709
refl 18817
law 19711
subst 18820 18816 18813 19710 19712
+ 18697 1
+ 5597 19704
= 19714 19715
spec 9167 18668 9168
spec 19716 18689 19717
subst 18812 18817 18814 19713 19718
subst 18812 18814 18804 18815 19719
refl 18808
law 19721
subst 18811 18807 18804 19720 19722
+ 18698 1
+ 5595 19714
= 19724 19725
spec 8888 18669 8889
spec 19726 18689 19727
subst 18803 18808 18805 19723 19728
subst 18803 18805 18795 18806 19729
refl 18799
law 19731
subst 18802 18798 18795 19730 19732
+ 18699 1
+ 5700 19724
= 19734 19735
spec 8378 18670 8379
spec 19736 18689 19737
subst 18794 18799 18796 19733 19738
subst 18794 18796 18786 18797 19739
refl 18790
law 19741
subst 18793 18789 18786 19740 19742
+ 18700 1
+ 5700 19734
= 19744 19745
spec 8378 18671 8379
spec 19746 18689 19747
subst 18785 18790 18787 19743 19748
subst 18785 18787 18777 18788 19749
refl 18781
law 19751
subst 18784 18780 18777 19750 19752
+ 18701 1
+ 5695 19744
= 19754 19755
spec 8428 18672 8429
spec 19756 18689 19757
subst 18776 18781 18778 19753 19758
subst 18776 18778 18768 18779 19759
refl 18772
law 19761
subst 18775 18771 18768 19760 19762
+ 18702 1
+ 5695 19754
= 19764 19765
spec 8428 18673 8429
spec 19766 18689 19767
subst 18767 18772 18769 19763 19768
subst 18767 18769 18759 18770 19769
refl 18763
law 19771
subst 18766 18762 18759 19770 19772
+ 18703 1
+ 5591 19764
= 19774 19775
spec 8453 18674 8454
spec 19776 18689 19777
subst 18758 18763 18760 19773 19778
subst 18758 18760 18750 18761 19779
refl 18754
law 19781
subst 18757 18753 18750 19780 19782
+ 18704 1
+ 5591 19774
= 19784 19785
spec 8453 18675 8454
spec 19786 18689 19787
subst 18749 18754 18751 19783 19788
subst 18749 18751 18741 18752 19789
refl 18745
law 19791
subst 18748 18744 18741 19790 19792
+ 18705 1
+ 5587 19784
= 19794 19795
spec 8503 18676 8504
spec 19796 18689 19797
subst 18740 18745 18742 19793 19798
subst 18740 18742 18732 18743 19799
refl 18736
law 19801
subst 18739 18735 18732 19800 19802
+ 18706 1
+ 5587 19794
= 19804 19805
spec 8503 18677 8504
spec 19806 18689 19807
subst 18731 18736 18733 19803 19808
subst 18731 18733 15241 18734 19809
refl 18727
law 19811
subst 18730 18726 15241 19810 19812
+ 18707 1
+ 5581 19804
= 19814 19815
spec 9183 18678 9184
spec 19816 18689 19817
subst 18725 18727 15242 19813 19818
refl 18721
law 19820
subst 18724 18720 15242 19819 19821
+ 18708 1
+ 5579 19814
= 19823 19824
spec 8904 18679 8905
spec 19825 18689 19826
subst 18719 18721 15243 19822 19827
+ 18680 5529
+ 18708 5543
= 19830 19823
= 5543 1
+ 18688 5555
+ 18716 5583
= 19834 1
+ 5555 18687
+ 5583 19836
+ 5737 5825
+ 5583 6612
= 19838 19839
spec 15799 5555 15800
spec 19840 18687 19841
+ 18687 5555
+ 5583 19843
+ 18715 5583
+ 5737 19845
= 19846 6612
= 19845 1
+ 5555 18686
+ 5585 19849
spec 6668 18686 6669
+ 18686 5555
+ 5585 19852
+ 18714 5583
+ 5702 19854
= 19855 6614
= 19854 1
+ 5555 18685
+ 5585 19858
spec 6668 18685 6669
+ 18685 5555
+ 5585 19861
+ 18713 5583
+ 5702 19863
= 19864 6614
= 19863 1
+ 5555 18684
+ 5591 19867
spec 7399 18684 7400
+ 18684 5555
+ 5591 19870
+ 18712 5583
+ 5706 19872
= 19873 6082
= 19872 1
+ 5555 18683
+ 5591 19876
spec 7399 18683 7400
+ 18683 5555
+ 5591 19879
+ 18711 5583
+ 5706 19881
= 19882 6082
= 19881 1
+ 5555 18682
+ 5593 19885
spec 8712 18682 8713
+ 18682 5555
+ 5593 19888
+ 18710 5583
+ 5607 19890
= 19891 7608
= 19890 1
+ 5555 18681
+ 5601 19894
spec 7716 18681 7717
+ 18681 5555
+ 5601 19897
+ 18709 5583
+ 5708 19899
= 19900 7626
= 19899 1
+ 5555 5607
+ 5601 19903
spec 7716 5607 7717
+ 5607 5555
+ 5601 19906
+ 5743 5583
+ 5708 19908
= 19909 7626
+ 1 5743
= 8673 19911
spec 15 5607 452
spec 19912 5555 19913
refl 19907
law 19915
subst 19910 19906 19903 19914 19916
+ 18709 1
+ 5708 8673
= 19918 19919
spec 8253 5607 8254
spec 19920 5555 19921
subst 19902 19907 19904 19917 19922
subst 19902 19904 19894 19905 19923
refl 19898
law 19925
subst 19901 19897 19894 19924 19926
+ 18710 1
+ 5708 19918
= 19928 19929
spec 8253 18681 8254
spec 19930 5555 19931
subst 19893 19898 19895 19927 19932
subst 19893 19895 19885 19896 19933
refl 19889
law 19935
subst 19892 19888 19885 19934 19936
+ 18711 1
+ 5607 19928
= 19938 19939
spec 8873 18682 8874
spec 19940 5555 19941
subst 19884 19889 19886 19937 19942
subst 19884 19886 19876 19887 19943
refl 19880
law 19945
subst 19883 19879 19876 19944 19946
+ 18712 1
+ 5706 19938
= 19948 19949
spec 8278 18683 8279
spec 19950 5555 19951
subst 19875 19880 19877 19947 19952
subst 19875 19877 19867 19878 19953
refl 19871
law 19955
subst 19874 19870 19867 19954 19956
+ 18713 1
+ 5706 19948
= 19958 19959
spec 8278 18684 8279
spec 19960 5555 19961
subst 19866 19871 19868 19957 19962
subst 19866 19868 19858 19869 19963
refl 19862
law 19965
subst 19865 19861 19858 19964 19966
+ 18714 1
+ 5702 19958
= 19968 19969
spec 8353 18685 8354
spec 19970 5555 19971
subst 19857 19862 19859 19967 19972
subst 19857 19859 19849 19860 19973
refl 19853
law 19975
subst 19856 19852 19849 19974 19976
+ 18715 1
+ 5702 19968
= 19978 19979
spec 8353 18686 8354
spec 19980 5555 19981
subst 19848 19853 19850 19977 19982
subst 19848 19850 19836 19851 19983
refl 19844
law 19985
subst 19847 19843 19836 19984 19986
+ 18716 1
+ 5737 19978
= 19988 19989
spec 17841 18687 17842
spec 19990 5555 19991
subst 19835 19844 19837 19987 19992
subst 19835 19837 18689 19842 19993
+ 18688 5528
+ 18716 5542
= 19996 19988
= 5542 1
= 9678 1
subst 19999 10172 5555 10198 10200
* 10167 251
* 9635 245
= 20002 10176
refl 20001
law 20004
subst 20003 251 10167 10183 20005
= 5542 13782
refl 5528
law 20008
subst 20007 251 10167 10183 20009
subst 19998 20001 10199 20006 20010
subst 19998 10199 5555 20000 20011
refl 19995
law 20013
subst 19997 5528 5555 20012 20014
+ 1 5542
= 5543 20016
= 5541 1
* 13525 13525
* 13528 13528
= 20020 1
+ 5585 5591
+ 5583 20022
+ 5585 18684
+ 20023 20024
+ 5702 5706
+ 5737 20026
+ 5702 18712
+ 20027 20028
= 20029 1
+ 20022 20024
+ 5583 20031
+ 20026 20028
+ 5737 20033
= 20034 6612
= 20033 1
+ 5591 20024
+ 5585 20037
+ 5706 20028
+ 5702 20039
= 20040 6614
spec 13990 18684 13991
refl 20038
law 20043
subst 20041 20037 18686 20042 20044
+ 20026 1
= 20046 13989
spec 8353 5591 8354
spec 20047 20024 20048
subst 20036 20038 18687 20045 20049
refl 20032
law 20051
subst 20035 20031 18687 20050 20052
+ 20027 1
+ 5737 20046
= 20054 20055
spec 17841 20022 17842
spec 20056 20024 20057
subst 20030 20032 18688 20053 20058
* 9635 13525
* 13524 13525
+ 20060 20061
* 9638 13528
* 13527 13528
+ 20063 20064
= 20065 1
+ 20023 20061
+ 20027 20064
= 20068 20054
= 20064 1
+ 5593 5601
+ 5585 20071
+ 5591 18681
+ 20072 20073
+ 5607 5708
+ 5702 20075
+ 5706 18709
+ 20076 20077
= 20078 1
+ 20071 20073
+ 5585 20080
+ 20075 20077
+ 5702 20082
= 20083 6614
= 20082 1
+ 5591 18682
+ 5593 20086
+ 5607 6082
+ 5706 7608
= 20088 20089
spec 8676 5591 8677
spec 20090 18682 20091
+ 5601 20073
+ 5593 20093
+ 5708 20077
+ 5607 20095
= 20096 7608
+ 5708 6082
+ 5706 7626
= 20098 20099
spec 7635 5591 7636
spec 20100 18681 20101
refl 20094
law 20103
subst 20097 20093 20086 20102 20104
+ 20075 1
= 20106 7661
spec 8873 5601 8874
spec 20107 20073 20108
subst 20085 20094 20087 20105 20109
subst 20085 20087 18684 20092 20110
refl 20081
law 20112
subst 20084 20080 18684 20111 20113
+ 20076 1
+ 5702 20106
= 20115 20116
spec 8353 20071 8354
spec 20117 20073 20118
subst 20079 20081 20024 20114 20119
* 10835 13525
* 10304 13525
+ 20121 20122
* 10304 13528
* 5564 13528
+ 20124 20125
= 20126 1
+ 20072 20122
+ 20076 20125
= 20129 20115
= 20125 1
* 10304 13524
+ 13545 20132
* 5564 9638
* 5564 13527
+ 20134 20135
= 20136 1
+ 5591 20132
+ 5706 20135
= 20139 6082
= 20135 1
* 10304 10835
+ 20142 10351
* 5564 10304
* 5564 5564
+ 20144 20145
= 20146 1
+ 5601 10351
+ 5708 20145
= 20149 7626
= 20145 1
subst 20151 10311 5607 10350 10352
refl 20148
law 20153
subst 20150 10351 5607 20152 20154
+ 1 20145
= 20146 20156
= 20144 1
* 221 10835
* 215 20159
* 218 10304
* 225 20161
= 20162 9418
= 20161 1
* 219 4732
* 215 4869
= 20166 3306
refl 20165
law 20168
subst 20167 4732 5558 14605 20169
* 10408 225
spec 10419 225 10420
* 263 225
* 234 221
= 20174 10752
refl 20173
law 20176
subst 20175 263 10408 10424 20177
= 1 20174
spec 10431 225 10432
subst 20179 20173 20159 20180 20177
subst 20164 20173 20171 20178 20181
subst 20164 20171 20165 20172 20182
subst 20164 20165 12283 20170 20183
refl 20160
law 20185
subst 20163 20159 12283 20184 20186
spec 10320 10835 10321
subst 20158 20160 12284 20187 20188
subst 20158 12284 5601 12312 20189
refl 20143
law 20191
subst 20157 20142 5601 20190 20192
subst 20147 20148 18681 20155 20193
+ 10304 1
* 5564 20195
+ 20144 10317
= 20196 20197
* 5567 8
* 5567 5
* 5567 1
+ 20200 20201
= 20199 20202
all 20203
spec 71 10304 452
spec 20204 10835 20205
spec 20198 10304 20206
subst 20141 20143 18681 20194 20207
refl 20138
law 20209
subst 20140 20132 18681 20208 20210
+ 1 20135
= 20136 20212
= 20134 1
* 218 9638
* 225 20215
= 20216 9418
= 20215 1
* 10504 214
spec 10515 214 10516
* 220 4610
= 20221 9436
refl 13653
law 20223
subst 20222 223 10504 10520 20224
= 1 20221
spec 10527 214 10528
subst 20226 13653 13646 20227 20224
subst 20218 13653 20219 20225 20228
subst 20218 20219 13614 20220 20229
refl 13647
law 20231
subst 20217 13646 13614 20230 20232
spec 10320 9635 10321
subst 20214 13647 13615 20233 20234
subst 20214 13615 5591 14984 20235
refl 20133
law 20237
subst 20213 13545 5591 20236 20238
subst 20137 20138 20073 20211 20239
* 5564 13794
+ 20134 10317
= 20241 20242
spec 20204 9635 20205
spec 20243 13524 20244
subst 20131 20133 20073 20240 20245
refl 20128
law 20247
subst 20130 20122 20073 20246 20248
+ 1 20125
= 20126 20250
= 20124 1
* 10835 9635
* 10835 13524
+ 20253 20254
* 10304 9638
* 10304 13527
+ 20256 20257
= 20258 1
+ 5585 20254
+ 5702 20257
= 20261 6614
= 20257 1
* 10835 10304
+ 10867 20264
* 10304 5564
+ 10351 20266
= 20267 1
+ 5593 20264
+ 5607 20266
= 20270 7608
= 20266 1
* 225 10304
* 219 20273
* 221 5564
* 215 20275
= 20276 3306
= 20275 1
* 10731 221
spec 10747 221 10748
* 260 221
* 4732 218
= 20282 10325
refl 20281
law 20284
subst 20283 260 10731 10756 20285
= 1 20282
spec 10763 221 10770
subst 20287 20281 20273 20288 20285
subst 20278 20281 20279 20286 20289
subst 20278 20279 5600 20280 20290
refl 20274
law 20292
subst 20277 20273 5600 20291 20293
spec 10846 10304 10847
subst 20272 20274 5601 20294 20295
refl 20269
law 20297
subst 20271 20264 5601 20296 20298
+ 1 20266
= 20267 20300
= 10351 1
subst 20302 10840 5593 10866 10868
refl 20265
law 20304
subst 20301 10867 5593 20303 20305
subst 20268 20269 20071 20299 20306
* 10304 20195
+ 10351 10844
= 20308 20309
* 5564 8
* 5564 5
+ 20312 10317
= 20311 20313
all 20314
spec 71 10835 452
spec 20315 10835 20316
spec 20310 10304 20317
subst 20263 20265 20071 20307 20318
refl 20260
law 20320
subst 20262 20254 20071 20319 20321
+ 1 20257
= 20258 20323
= 20256 1
* 225 9635
* 219 20326
* 221 9638
* 215 20328
= 20329 3306
= 20328 1
* 10931 214
spec 10942 214 10943
* 239 214
* 263 4610
= 20335 9436
refl 20334
law 20337
subst 20336 239 10931 10947 20338
= 1 20335
spec 10954 214 10955
subst 20340 20334 20326 20341 20338
subst 20331 20334 20332 20339 20342
subst 20331 20332 14514 20333 20343
refl 20327
law 20345
subst 20330 20326 14514 20344 20346
spec 10846 9635 10847
subst 20325 20327 14515 20347 20348
subst 20325 14515 5585 14541 20349
refl 20255
law 20351
subst 20324 20253 5585 20350 20352
subst 20259 20260 20072 20322 20353
* 10304 13794
+ 20256 10844
= 20355 20356
spec 20315 9635 20316
spec 20357 13524 20358
subst 20252 20255 20072 20354 20359
refl 20123
law 20361
subst 20251 20121 20072 20360 20362
subst 20127 20128 20074 20249 20363
spec 13675 13525 13682
subst 20070 20123 20074 20364 20365
subst 20070 20074 20024 20120 20366
refl 20067
law 20368
subst 20069 20061 20024 20367 20369
+ 1 20064
= 20065 20371
= 20063 1
* 9635 13524
+ 9678 20374
* 9638 9638
* 9638 13527
+ 20376 20377
= 20378 1
+ 5583 20374
+ 5737 20377
= 20381 6612
= 20377 1
* 9635 10835
* 9635 10304
+ 20384 20385
* 9638 10304
* 9638 5564
+ 20387 20388
= 20389 1
+ 5585 20385
+ 5702 20388
= 20392 6614
= 20388 1
* 214 10304
* 222 20395
* 4610 5564
* 219 20397
= 20398 3217
= 20397 1
* 215 4858
* 225 4902
= 20402 9418
refl 20401
law 20404
subst 20403 4858 5567 12407 20405
* 9407 221
spec 9425 221 9432
* 216 221
* 4800 218
= 20410 10325
refl 20409
law 20412
subst 20411 216 9407 9440 20413
= 1 20410
spec 9447 221 9454
subst 20415 20409 20395 20416 20413
subst 20400 20409 20407 20414 20417
subst 20400 20407 20401 20408 20418
subst 20400 20401 5590 20406 20419
refl 20396
law 20421
subst 20399 20395 5590 20420 20422
spec 9651 10304 9657
subst 20394 20396 5591 20423 20424
refl 20391
law 20426
subst 20393 20385 5591 20425 20427
+ 1 20388
= 20389 20429
= 20387 1
* 214 10835
* 222 20432
* 4610 10304
* 219 20434
= 20435 3217
= 20434 1
* 219 4810
* 215 4848
= 20439 3306
refl 20438
law 20441
subst 20440 4810 5570 14551 20442
* 9520 225
spec 9536 225 9543
* 233 225
* 4809 221
= 20447 10752
refl 20446
law 20449
subst 20448 233 9520 9548 20450
= 1 20447
spec 9555 225 9556
subst 20452 20446 20432 20453 20450
subst 20437 20446 20444 20451 20454
subst 20437 20444 20438 20445 20455
subst 20437 20438 5584 20443 20456
refl 20433
law 20458
subst 20436 20432 5584 20457 20459
spec 9651 10835 9657
subst 20431 20433 5585 20460 20461
refl 20386
law 20463
subst 20430 20384 5585 20462 20464
subst 20390 20391 20022 20428 20465
* 9638 20195
+ 20387 9649
= 20467 20468
* 13765 8
* 13765 5
+ 20471 13768
= 20470 20472
all 20473
spec 71 9635 452
spec 20474 10835 20475
spec 20469 10304 20476
subst 20383 20386 20022 20466 20477
refl 20380
law 20479
subst 20382 20374 20022 20478 20480
+ 1 20377
= 20378 20482
= 20376 1
subst 20484 9643 5583 9677 9679
refl 20375
law 20486
subst 20483 9678 5583 20485 20487
subst 20379 20380 20023 20481 20488
* 9638 13794
+ 20376 9649
= 20490 20491
spec 20474 9635 20475
spec 20492 13524 20493
subst 20373 20375 20023 20489 20494
refl 20062
law 20496
subst 20372 20060 20023 20495 20497
subst 20066 20067 20025 20370 20498
spec 13764 13525 13773
subst 20021 20062 20025 20499 20500
subst 20021 20025 18688 20059 20501
* 13525 249
* 13528 4822
= 20504 13762
refl 20503
law 20506
subst 20505 249 13525 13840 20507
* 1 4822
= 5541 20509
refl 5527
law 20511
subst 20510 249 13525 13840 20512
subst 20018 20503 20019 20508 20513
subst 20018 20019 18688 20502 20514
refl 5529
law 20516
subst 20017 5527 18688 20515 20517
subst 19832 19995 19833 20015 20518
subst 19832 19833 18689 19994 20519
refl 19829
law 20521
subst 19831 5529 18689 20520 20522
+ 1 5543
= 5544 20524
= 5540 1
+ 5597 5611
+ 5587 20527
+ 5587 20528
+ 5579 20529
+ 5566 20530
+ 5566 20531
+ 5560 20532
+ 5560 20533
+ 5551 20534
+ 5603 5609
+ 5603 20536
+ 5599 20537
+ 5577 20538
+ 5575 20539
+ 5575 20540
+ 5569 20541
+ 5569 20542
+ 5553 20543
+ 20535 20544
+ 5611 5747
+ 5603 20546
+ 5603 20547
+ 5597 20548
+ 5591 20549
+ 5591 20550
+ 5587 20551
+ 5587 20552
+ 5579 20553
+ 5710 5745
+ 5710 20555
+ 5739 20556
+ 5595 20557
+ 5700 20558
+ 5700 20559
+ 5695 20560
+ 5695 20561
+ 5581 20562
+ 20554 20563
= 20564 1
+ 20534 20544
+ 5551 20566
+ 20553 20563
+ 5579 20568
= 20569 5811
= 20568 1
+ 5553 18677
+ 5560 20572
spec 5854 18677 5855
+ 20533 20544
+ 5560 20575
+ 20552 20563
+ 5587 20577
= 20578 5829
= 20577 1
+ 5553 18676
+ 5560 20581
spec 5854 18676 5855
+ 20532 20544
+ 5560 20584
+ 20551 20563
+ 5587 20586
= 20587 5829
= 20586 1
+ 5553 18675
+ 5566 20590
spec 6103 18675 6104
+ 20531 20544
+ 5566 20593
+ 20550 20563
+ 5591 20595
= 20596 6078
= 20595 1
+ 5553 18674
+ 5566 20599
spec 6103 18674 6104
+ 20530 20544
+ 5566 20602
+ 20549 20563
+ 5591 20604
= 20605 6078
= 20604 1
+ 5577 18668
+ 5575 20608
+ 5575 20609
+ 5569 20610
+ 5569 20611
+ 5553 20612
+ 5579 20613
+ 5595 18696
+ 5700 20615
+ 5700 20616
+ 5695 20617
+ 5695 20618
+ 5581 20619
+ 5597 20620
= 20621 1
+ 5579 20612
+ 5553 20623
+ 5597 20619
+ 5581 20625
= 20626 5818
= 20625 1
+ 5579 20611
+ 5569 20629
+ 5597 20618
+ 5695 20631
= 20632 6201
= 20631 1
+ 5579 20610
+ 5569 20635
+ 5597 20617
+ 5695 20637
= 20638 6201
= 20637 1
+ 5579 20609
+ 5575 20641
+ 5597 20616
+ 5700 20643
= 20644 6453
= 20643 1
+ 5579 20608
+ 5575 20647
+ 5597 20615
+ 5700 20649
= 20650 6453
+ 5597 6596
+ 5595 6603
= 20652 20653
spec 8965 5577 8966
spec 20654 18668 20655
refl 20648
law 20657
subst 20651 20647 18670 20656 20658
+ 5597 6453
+ 5700 6603
= 20660 20661
spec 8965 5575 8966
spec 20662 20608 20663
subst 20646 20648 18671 20659 20664
refl 20642
law 20666
subst 20645 20641 18671 20665 20667
spec 20662 20609 20663
subst 20640 20642 18672 20668 20669
refl 20636
law 20671
subst 20639 20635 18672 20670 20672
+ 5597 6201
+ 5695 6603
= 20674 20675
spec 8965 5569 8966
spec 20676 20610 20677
subst 20634 20636 18673 20673 20678
refl 20630
law 20680
subst 20633 20629 18673 20679 20681
spec 20676 20611 20677
subst 20628 20630 18674 20682 20683
refl 20624
law 20685
subst 20627 20623 18674 20684 20686
+ 5597 5818
+ 5581 6603
= 20688 20689
spec 8965 5553 8966
spec 20690 20612 20691
subst 20622 20624 20599 20687 20692
+ 20529 20544
+ 5579 20694
+ 20548 20563
+ 5597 20696
= 20697 6603
= 20696 1
+ 5577 18667
+ 5575 20700
+ 5575 20701
+ 5569 20702
+ 5569 20703
+ 5553 20704
+ 5587 20705
+ 5595 18695
+ 5700 20707
+ 5700 20708
+ 5695 20709
+ 5695 20710
+ 5581 20711
+ 5603 20712
= 20713 1
+ 5587 20704
+ 5553 20715
+ 5603 20711
+ 5581 20717
= 20718 5818
= 20717 1
+ 5587 20703
+ 5569 20721
+ 5603 20710
+ 5695 20723
= 20724 6201
= 20723 1
+ 5587 20702
+ 5569 20727
+ 5603 20709
+ 5695 20729
= 20730 6201
= 20729 1
+ 5587 20701
+ 5575 20733
+ 5603 20708
+ 5700 20735
= 20736 6453
= 20735 1
+ 5587 20700
+ 5575 20739
+ 5603 20707
+ 5700 20741
= 20742 6453
spec 6892 18667 6893
refl 20740
law 20745
subst 20743 20739 20608 20744 20746
+ 5603 6453
+ 5700 5833
= 20748 20749
spec 6865 5575 6866
spec 20750 20700 20751
subst 20738 20740 20609 20747 20752
refl 20734
law 20754
subst 20737 20733 20609 20753 20755
spec 20750 20701 20751
subst 20732 20734 20610 20756 20757
refl 20728
law 20759
subst 20731 20727 20610 20758 20760
spec 12129 20702 12130
subst 20726 20728 20611 20761 20762
refl 20722
law 20764
subst 20725 20721 20611 20763 20765
spec 12129 20703 12130
subst 20720 20722 20612 20766 20767
refl 20716
law 20769
subst 20719 20715 20612 20768 20770
spec 6919 20704 6920
subst 20714 20716 20613 20771 20772
+ 20528 20544
+ 5587 20774
+ 20547 20563
+ 5603 20776
= 20777 5833
= 20776 1
+ 5577 18666
+ 5575 20780
+ 5575 20781
+ 5569 20782
+ 5569 20783
+ 5553 20784
+ 5587 20785
+ 5595 18694
+ 5700 20787
+ 5700 20788
+ 5695 20789
+ 5695 20790
+ 5581 20791
+ 5603 20792
= 20793 1
+ 5587 20784
+ 5553 20795
+ 5603 20791
+ 5581 20797
= 20798 5818
= 20797 1
+ 5587 20783
+ 5569 20801
+ 5603 20790
+ 5695 20803
= 20804 6201
= 20803 1
+ 5587 20782
+ 5569 20807
+ 5603 20789
+ 5695 20809
= 20810 6201
= 20809 1
+ 5587 20781
+ 5575 20813
+ 5603 20788
+ 5700 20815
= 20816 6453
= 20815 1
+ 5587 20780
+ 5575 20819
+ 5603 20787
+ 5700 20821
= 20822 6453
spec 6892 18666 6893
refl 20820
law 20825
subst 20823 20819 20700 20824 20826
spec 20750 20780 20751
subst 20818 20820 20701 20827 20828
refl 20814
law 20830
subst 20817 20813 20701 20829 20831
spec 20750 20781 20751
subst 20812 20814 20702 20832 20833
refl 20808
law 20835
subst 20811 20807 20702 20834 20836
spec 12129 20782 12130
subst 20806 20808 20703 20837 20838
refl 20802
law 20840
subst 20805 20801 20703 20839 20841
spec 12129 20783 12130
subst 20800 20802 20704 20842 20843
refl 20796
law 20845
subst 20799 20795 20704 20844 20846
spec 6919 20784 6920
subst 20794 20796 20705 20847 20848
+ 20527 20544
+ 5587 20850
+ 20546 20563
+ 5603 20852
= 20853 5833
= 20852 1
+ 5577 18665
+ 5575 20856
+ 5575 20857
+ 5569 20858
+ 5569 20859
+ 5553 20860
+ 5597 20861
+ 5595 18693
+ 5700 20863
+ 5700 20864
+ 5695 20865
+ 5695 20866
+ 5581 20867
+ 5611 20868
= 20869 1
+ 5597 20860
+ 5553 20871
+ 5611 20867
+ 5581 20873
= 20874 5818
= 20873 1
+ 5597 20859
+ 5569 20877
+ 5611 20866
+ 5695 20879
= 20880 6201
= 20879 1
+ 5597 20858
+ 5569 20883
+ 5611 20865
+ 5695 20885
= 20886 6201
= 20885 1
+ 5597 20857
+ 5575 20889
+ 5611 20864
+ 5700 20891
= 20892 6453
= 20891 1
+ 5597 20856
+ 5575 20895
+ 5611 20863
+ 5700 20897
= 20898 6453
+ 5611 6596
+ 5595 7622
= 20900 20901
spec 9257 5577 9258
spec 20902 18665 20903
refl 20896
law 20905
subst 20899 20895 20780 20904 20906
+ 5611 6453
+ 5700 7622
= 20908 20909
spec 9257 5575 9258
spec 20910 20856 20911
subst 20894 20896 20781 20907 20912
refl 20890
law 20914
subst 20893 20889 20781 20913 20915
spec 20910 20857 20911
subst 20888 20890 20782 20916 20917
refl 20884
law 20919
subst 20887 20883 20782 20918 20920
+ 5611 6201
+ 5695 7622
= 20922 20923
spec 9257 5569 9258
spec 20924 20858 20925
subst 20882 20884 20783 20921 20926
refl 20878
law 20928
subst 20881 20877 20783 20927 20929
spec 20924 20859 20925
subst 20876 20878 20784 20930 20931
refl 20872
law 20933
subst 20875 20871 20784 20932 20934
+ 5611 5818
+ 5581 7622
= 20936 20937
spec 9257 5553 9258
spec 20938 20860 20939
subst 20870 20872 20785 20935 20940
+ 5611 20544
+ 5597 20942
+ 5747 20563
+ 5611 20944
= 20945 7622
= 20944 1
+ 5611 20543
+ 5553 20948
+ 5747 20562
+ 5581 20950
= 20951 5818
= 20950 1
+ 5611 20542
+ 5569 20954
+ 5747 20561
+ 5695 20956
= 20957 6201
= 20956 1
+ 5611 20541
+ 5569 20960
+ 5747 20560
+ 5695 20962
= 20963 6201
= 20962 1
+ 5611 20540
+ 5575 20966
+ 5747 20559
+ 5700 20968
= 20969 6453
= 20968 1
+ 5611 20539
+ 5575 20972
+ 5747 20558
+ 5700 20974
= 20975 6453
= 20974 1
+ 5611 20538
+ 5577 20978
+ 5747 20557
+ 5595 20980
= 20981 6596
= 20980 1
+ 5611 20537
+ 5599 20984
+ 5747 20556
+ 5739 20986
= 20987 7624
= 20986 1
+ 5611 20536
+ 5603 20990
+ 5747 20555
+ 5710 20992
= 20993 6862
= 20992 1
+ 5611 5609
+ 5603 20996
+ 5747 5745
+ 5710 20998
= 20999 6862
spec 17587 5609 17588
refl 20997
law 21002
subst 21000 20996 5612 21001 21003
+ 5747 6862
+ 5710 9254
= 21005 21006
spec 17602 5603 17603
spec 21007 5609 21008
subst 20995 20997 18663 21004 21009
refl 20991
law 21011
subst 20994 20990 18663 21010 21012
spec 21007 20536 21008
subst 20989 20991 18664 21013 21014
refl 20985
law 21016
subst 20988 20984 18664 21015 21017
+ 5747 7624
+ 5739 9254
= 21019 21020
spec 17602 5599 17603
spec 21021 20537 21022
subst 20983 20985 18665 21018 21023
refl 20979
law 21025
subst 20982 20978 18665 21024 21026
+ 5747 6596
+ 5595 9254
= 21028 21029
spec 17602 5577 17603
spec 21030 20538 21031
subst 20977 20979 20856 21027 21032
refl 20973
law 21034
subst 20976 20972 20856 21033 21035
+ 5747 6453
+ 5700 9254
= 21037 21038
spec 17602 5575 17603
spec 21039 20539 21040
subst 20971 20973 20857 21036 21041
refl 20967
law 21043
subst 20970 20966 20857 21042 21044
spec 21039 20540 21040
subst 20965 20967 20858 21045 21046
refl 20961
law 21048
subst 20964 20960 20858 21047 21049
+ 5747 6201
+ 5695 9254
= 21051 21052
spec 17602 5569 17603
spec 21053 20541 21054
subst 20959 20961 20859 21050 21055
refl 20955
law 21057
subst 20958 20954 20859 21056 21058
spec 21053 20542 21054
subst 20953 20955 20860 21059 21060
refl 20949
law 21062
subst 20952 20948 20860 21061 21063
+ 5747 5818
+ 5581 9254
= 21065 21066
spec 17602 5553 17603
spec 21067 20543 21068
subst 20947 20949 20861 21064 21069
refl 20943
law 21071
subst 20946 20942 20861 21070 21072
+ 20546 1
+ 5611 9254
= 21074 21075
spec 9327 5611 9328
spec 21076 20544 21077
subst 20855 20943 20862 21073 21078
subst 20855 20862 20785 20941 21079
refl 20851
law 21081
subst 20854 20850 20785 21080 21082
+ 20547 1
+ 5603 21074
= 21084 21085
spec 8328 20527 8329
spec 21086 20544 21087
subst 20779 20851 20786 21083 21088
subst 20779 20786 20705 20849 21089
refl 20775
law 21091
subst 20778 20774 20705 21090 21092
+ 20548 1
+ 5603 21084
= 21094 21095
spec 8328 20528 8329
spec 21096 20544 21097
subst 20699 20775 20706 21093 21098
subst 20699 20706 20613 20773 21099
refl 20695
law 21101
subst 20698 20694 20613 21100 21102
+ 20549 1
+ 5597 21094
= 21104 21105
spec 9167 20529 9168
spec 21106 20544 21107
subst 20607 20695 20614 21103 21108
subst 20607 20614 20599 20693 21109
refl 20603
law 21111
subst 20606 20602 20599 21110 21112
+ 20550 1
+ 5591 21104
= 21114 21115
spec 8453 20530 8454
spec 21116 20544 21117
subst 20598 20603 20600 21113 21118
subst 20598 20600 20590 20601 21119
refl 20594
law 21121
subst 20597 20593 20590 21120 21122
+ 20551 1
+ 5591 21114
= 21124 21125
spec 8453 20531 8454
spec 21126 20544 21127
subst 20589 20594 20591 21123 21128
subst 20589 20591 20581 20592 21129
refl 20585
law 21131
subst 20588 20584 20581 21130 21132
+ 20552 1
+ 5587 21124
= 21134 21135
spec 8503 20532 8504
spec 21136 20544 21137
subst 20580 20585 20582 21133 21138
subst 20580 20582 20572 20583 21139
refl 20576
law 21141
subst 20579 20575 20572 21140 21142
+ 20553 1
+ 5587 21134
= 21144 21145
spec 8503 20533 8504
spec 21146 20544 21147
subst 20571 20576 20573 21143 21148
subst 20571 20573 18679 20574 21149
refl 20567
law 21151
subst 20570 20566 18679 21150 21152
+ 20554 1
+ 5579 21144
= 21154 21155
spec 8904 20534 8905
spec 21156 20544 21157
subst 20565 20567 18680 21153 21158
+ 20535 5525
+ 20554 5539
= 21161 21154
= 5539 1
+ 5575 20538
+ 5575 21164
+ 5569 21165
+ 5569 21166
+ 5553 21167
+ 21168 5577
+ 5700 20557
+ 5700 21170
+ 5695 21171
+ 5695 21172
+ 5581 21173
+ 21174 5595
= 21175 1
+ 21167 5577
+ 5553 21177
+ 21173 5595
+ 5581 21179
= 21180 5818
= 21179 1
+ 21166 5577
+ 5569 21183
+ 21172 5595
+ 5695 21185
= 21186 6201
= 21185 1
+ 21165 5577
+ 5569 21189
+ 21171 5595
+ 5695 21191
= 21192 6201
= 21191 1
+ 21164 5577
+ 5575 21195
+ 21170 5595
+ 5700 21197
= 21198 6453
= 21197 1
+ 20538 5577
+ 5575 21201
+ 20557 5595
+ 5700 21203
= 21204 6453
= 21203 1
+ 5577 20537
+ 5599 21207
+ 5739 6596
+ 5595 7624
= 21209 21210
spec 16692 5577 16693
spec 21211 20537 21212
+ 20537 5577
+ 5599 21214
+ 20556 5595
+ 5739 21216
= 21217 7624
= 21216 1
+ 5577 20536
+ 5603 21220
spec 8062 20536 8063
+ 20536 5577
+ 5603 21223
+ 20555 5595
+ 5710 21225
= 21226 6862
= 21225 1
+ 5577 5609
+ 5603 21229
spec 8062 5609 8063
+ 5609 5577
+ 5603 21232
+ 5745 5595
+ 5710 21234
= 21235 6862
+ 1 5745
= 9016 21237
spec 15 5609 452
spec 21238 5577 21239
refl 21233
law 21241
subst 21236 21232 21229 21240 21242
+ 20555 1
+ 5710 9016
= 21244 21245
spec 8238 5609 8239
spec 21246 5577 21247
subst 21228 21233 21230 21243 21248
subst 21228 21230 21220 21231 21249
refl 21224
law 21251
subst 21227 21223 21220 21250 21252
+ 20556 1
+ 5710 21244
= 21254 21255
spec 8238 20536 8239
spec 21256 5577 21257
subst 21219 21224 21221 21253 21258
subst 21219 21221 21207 21222 21259
refl 21215
law 21261
subst 21218 21214 21207 21260 21262
+ 20557 1
+ 5739 21254
= 21264 21265
spec 17746 20537 17747
spec 21266 5577 21267
subst 21206 21215 21208 21263 21268
subst 21206 21208 20539 21213 21269
refl 21202
law 21271
subst 21205 21201 20539 21270 21272
+ 21170 1
+ 5700 21264
= 21274 21275
spec 8378 20538 8379
spec 21276 5577 21277
subst 21200 21202 20540 21273 21278
refl 21196
law 21280
subst 21199 21195 20540 21279 21281
+ 21171 1
+ 5700 21274
= 21283 21284
spec 8378 21164 8379
spec 21285 5577 21286
subst 21194 21196 20541 21282 21287
refl 21190
law 21289
subst 21193 21189 20541 21288 21290
+ 21172 1
+ 5695 21283
= 21292 21293
spec 8428 21165 8429
spec 21294 5577 21295
subst 21188 21190 20542 21291 21296
refl 21184
law 21298
subst 21187 21183 20542 21297 21299
+ 21173 1
+ 5695 21292
= 21301 21302
spec 8428 21166 8429
spec 21303 5577 21304
subst 21182 21184 20543 21300 21305
refl 21178
law 21307
subst 21181 21177 20543 21306 21308
+ 21174 1
+ 5581 21301
= 21310 21311
spec 9183 21167 9184
spec 21312 5577 21313
subst 21176 21178 20544 21309 21314
+ 21168 5524
+ 21174 5532
= 21317 21310
= 5532 1
= 10440 1
subst 21320 10936 5577 10962 10964
* 10931 239
= 18134 10940
refl 21322
law 21324
subst 21323 239 10931 10947 21325
= 5532 14649
refl 5524
law 21328
subst 21327 239 10931 10947 21329
subst 21319 21322 10963 21326 21330
subst 21319 10963 5577 21321 21331
refl 21316
law 21333
subst 21318 5524 5577 21332 21334
+ 1 5532
= 5539 21336
= 5538 1
* 14425 14425
* 14428 14428
= 21340 1
+ 5569 5575
+ 5553 21342
+ 5569 21164
+ 21343 21344
+ 5695 5700
+ 5581 21346
+ 5695 21170
+ 21347 21348
= 21349 1
+ 21342 21344
+ 5553 21351
+ 21346 21348
+ 5581 21353
= 21354 5818
= 21353 1
+ 5575 21344
+ 5569 21357
+ 5700 21348
+ 5695 21359
= 21360 6201
spec 11493 21164 11494
refl 21358
law 21363
subst 21361 21357 21166 21362 21364
+ 21346 1
= 21366 11492
spec 8428 5575 8429
spec 21367 21344 21368
subst 21356 21358 21167 21365 21369
refl 21352
law 21371
subst 21355 21351 21167 21370 21372
+ 21347 1
+ 5581 21366
= 21374 21375
spec 9183 21342 9184
spec 21376 21344 21377
subst 21350 21352 21168 21373 21378
* 10594 14425
* 14424 14425
+ 21380 21381
* 10077 14428
* 14427 14428
+ 21383 21384
= 21385 1
+ 21343 21381
+ 21347 21384
= 21388 21374
= 21384 1
+ 5599 5603
+ 5569 21391
+ 5575 20536
+ 21392 21393
+ 5739 5710
+ 5695 21395
+ 5700 20555
+ 21396 21397
= 21398 1
+ 21391 21393
+ 5569 21400
+ 21395 21397
+ 5695 21402
= 21403 6201
= 21402 1
+ 5575 20537
+ 5599 21406
+ 5739 6453
+ 5700 7624
= 21408 21409
spec 16692 5575 16693
spec 21410 20537 21411
+ 5603 21393
+ 5599 21413
+ 5710 21397
+ 5739 21415
= 21416 7624
spec 13198 20536 13199
refl 21414
law 21419
subst 21417 21413 21406 21418 21420
+ 21395 1
= 21422 7991
spec 17746 5603 17747
spec 21423 21393 21424
subst 21405 21414 21407 21421 21425
subst 21405 21407 21164 21412 21426
refl 21401
law 21428
subst 21404 21400 21164 21427 21429
+ 21396 1
+ 5695 21422
= 21431 21432
spec 8428 21391 8429
spec 21433 21393 21434
subst 21399 21401 21344 21430 21435
* 9520 14425
* 9877 14425
+ 21437 21438
* 9523 14428
* 5570 14428
+ 21440 21441
= 21442 1
+ 21392 21438
+ 21396 21441
= 21445 21431
= 21441 1
* 9877 10594
* 9877 14424
+ 21448 21449
* 5570 10077
* 5570 14427
+ 21451 21452
= 21453 1
+ 5575 21449
+ 5700 21452
= 21456 6453
= 21452 1
* 9877 9520
+ 21459 9924
* 5570 9523
* 5570 5570
+ 21461 21462
= 21463 1
+ 5603 9924
+ 5710 21462
= 21466 6862
= 21462 1
subst 21468 9884 5609 9923 9925
refl 21465
law 21470
subst 21467 9924 5609 21469 21471
+ 1 21462
= 21463 21473
= 21461 1
* 218 9520
* 215 21476
* 214 9523
* 225 21478
= 21479 9418
= 21478 1
* 9981 214
spec 9992 214 9993
* 220 214
* 216 4610
= 21485 9436
refl 21484
law 21487
subst 21486 220 9981 9997 21488
= 1 21485
spec 10004 214 10005
subst 21490 21484 21476 21491 21488
subst 21481 21484 21482 21489 21492
subst 21481 21482 14913 21483 21493
refl 21477
law 21495
subst 21480 21476 14913 21494 21496
spec 9893 9520 9894
subst 21475 21477 14914 21497 21498
subst 21475 14914 5603 14930 21499
refl 21460
law 21501
subst 21474 21459 5603 21500 21502
subst 21464 21465 20536 21472 21503
* 5570 14659
+ 21461 9890
= 21505 21506
* 5696 8
* 5696 5
* 5696 1
+ 21509 21510
= 21508 21511
all 21512
spec 71 9877 452
spec 21513 9520 21514
spec 21507 9877 21515
subst 21458 21460 20536 21504 21516
refl 21455
law 21518
subst 21457 21449 20536 21517 21519
+ 1 21452
= 21453 21521
= 21451 1
* 218 10594
* 215 21524
* 225 18568
= 21526 9418
= 18568 1
* 124 4869
= 18574 2973
refl 21529
law 21531
subst 21530 4869 5573 12353 21532
* 10167 221
spec 10178 221 10179
* 251 221
= 18582 10325
refl 21536
law 21538
subst 21537 251 10167 10183 21539
= 1 18582
spec 10190 221 10191
subst 21541 21536 21524 21542 21539
subst 21528 21536 21534 21540 21543
subst 21528 21534 21529 21535 21544
subst 21528 21529 13553 21533 21545
refl 21525
law 21547
subst 21527 21524 13553 21546 21548
spec 9893 10594 9894
subst 21523 21525 13554 21549 21550
subst 21523 13554 5575 13580 21551
refl 21450
law 21553
subst 21522 21448 5575 21552 21554
subst 21454 21455 21393 21520 21555
* 5570 14657
+ 21451 9890
= 21557 21558
spec 21513 10594 21514
spec 21559 14424 21560
subst 21447 21450 21393 21556 21561
refl 21444
law 21563
subst 21446 21438 21393 21562 21564
+ 1 21441
= 21442 21566
= 21440 1
* 9520 10594
* 9520 14424
+ 21569 21570
* 9523 10077
* 9523 14427
+ 21572 21573
= 21574 1
+ 5569 21570
+ 5695 21573
= 21577 6201
= 21573 1
+ 9564 12275
* 9523 9523
* 9523 5570
+ 21581 21582
= 21583 1
+ 5599 12275
+ 5739 21582
= 21586 7624
= 21582 1
* 4610 5570
* 215 21589
= 21590 3306
= 21589 1
* 225 4958
= 21593 9418
refl 12351
law 21595
subst 21594 4913 5561 13734 21596
* 9407 218
spec 9425 218 9432
* 4800 214
= 21600 9898
refl 12360
law 21602
subst 21601 216 9407 9440 21603
= 1 21600
spec 9447 218 9454
subst 21605 12360 12346 21606 21603
subst 21592 12360 21598 21604 21607
subst 21592 21598 12351 21599 21608
subst 21592 12351 5602 21597 21609
refl 12347
law 21611
subst 21591 12346 5602 21610 21612
spec 9536 9877 9543
subst 21588 12347 5603 21613 21614
refl 21585
law 21616
subst 21587 12275 5603 21615 21617
+ 1 21582
= 21583 21619
= 21581 1
subst 21621 9528 5599 9563 9565
refl 21580
law 21623
subst 21620 9564 5599 21622 21624
subst 21584 21585 21391 21618 21625
* 9523 14659
+ 21581 9534
= 21627 21628
* 14582 8
* 14582 5
+ 21631 14585
= 21630 21632
all 21633
spec 71 9520 452
spec 21634 9520 21635
spec 21629 9877 21636
subst 21579 21580 21391 21626 21637
refl 21576
law 21639
subst 21578 21570 21391 21638 21640
+ 1 21573
= 21574 21642
= 21572 1
* 124 5567
* 219 21645
* 222 5693
* 215 21647
= 21648 1
* 13617 5567
spec 13622 5567 13623
* 4022 5567
* 4190 5693
= 21653 14975
refl 21652
law 21655
subst 21654 4022 13617 13631 21656
= 1 21653
spec 13638 5567 13639
subst 21658 21652 21646 21659 21656
subst 21649 21652 21650 21657 21660
subst 21649 21650 5569 21651 21661
* 214 10594
* 219 21663
* 4610 10077
* 215 21665
= 21666 3306
= 21665 1
* 124 4858
* 222 4902
= 21670 2973
refl 21669
law 21672
subst 21671 4858 5567 12407 21673
* 9741 221
spec 9757 221 9763
* 257 221
* 4730 218
= 21678 10325
refl 21677
law 21680
subst 21679 257 9741 9768 21681
= 1 21678
spec 9775 221 9776
subst 21683 21677 21663 21684 21681
subst 21668 21677 21675 21682 21685
subst 21668 21675 21669 21676 21686
subst 21668 21669 21645 21674 21687
refl 21664
law 21689
subst 21667 21663 21645 21688 21690
spec 9536 10594 9543
subst 21644 21664 21646 21691 21692
subst 21644 21646 5569 21662 21693
refl 21571
law 21695
subst 21643 21569 5569 21694 21696
subst 21575 21576 21392 21641 21697
* 9523 14657
+ 21572 9534
= 21699 21700
spec 21634 10594 21635
spec 21701 14424 21702
subst 21568 21571 21392 21698 21703
refl 21439
law 21705
subst 21567 21437 21392 21704 21706
subst 21443 21444 21394 21565 21707
spec 14581 14425 14590
subst 21390 21439 21394 21708 21709
subst 21390 21394 21344 21436 21710
refl 21387
law 21712
subst 21389 21381 21344 21711 21713
+ 1 21384
= 21385 21715
= 21383 1
* 10594 14424
+ 10626 21718
* 10077 14427
+ 10109 21720
= 21721 1
+ 5553 21718
+ 5581 21720
= 21724 5818
= 21720 1
* 10594 9520
* 10594 9877
+ 21727 21728
* 10077 9523
* 10077 5570
+ 21730 21731
= 21732 1
+ 5569 21728
+ 5695 21731
= 21735 6201
= 21731 1
* 124 12315
* 218 5570
* 222 21739
= 21740 2973
= 21739 1
* 10304 218
spec 10320 218 10321
* 4820 214
= 21745 9898
refl 12322
law 21747
subst 21746 246 10304 10329 21748
= 1 21745
spec 10336 218 10343
subst 21750 12322 12315 21751 21748
subst 21742 12322 21743 21749 21752
subst 21742 21743 5574 21744 21753
refl 21738
law 21755
subst 21741 12315 5574 21754 21756
spec 10605 9877 10606
subst 21737 21738 5575 21757 21758
refl 21734
law 21760
subst 21736 21728 5575 21759 21761
+ 1 21731
= 21732 21763
= 21730 1
* 124 18295
* 218 9523
* 222 21767
= 21768 2973
= 21767 1
* 10408 214
spec 10419 214 10420
* 234 4610
= 21773 9436
refl 18302
law 21775
subst 21774 263 10408 10424 21776
= 1 21773
spec 10431 214 10432
subst 21778 18302 18295 21779 21776
subst 21770 18302 21771 21777 21780
subst 21770 21771 5568 21772 21781
refl 21766
law 21783
subst 21769 18295 5568 21782 21784
spec 10605 9520 10606
subst 21765 21766 5569 21785 21786
refl 21729
law 21788
subst 21764 21727 5569 21787 21789
subst 21733 21734 21342 21762 21790
* 10077 14659
+ 21730 10603
= 21792 21793
* 9520 8
* 9520 5
+ 21796 10086
= 21795 21797
all 21798
spec 71 10594 452
spec 21799 9520 21800
spec 21794 9877 21801
subst 21726 21729 21342 21791 21802
refl 21723
law 21804
subst 21725 21718 21342 21803 21805
+ 1 21720
= 21721 21807
= 10109 1
subst 21809 10599 5553 10625 10627
refl 21719
law 21811
subst 21808 10626 5553 21810 21812
subst 21722 21723 21343 21806 21813
* 10077 14657
+ 10109 10603
= 21815 21816
spec 21799 10594 21800
spec 21817 14424 21818
subst 21717 21719 21343 21814 21819
refl 21382
law 21821
subst 21716 21380 21343 21820 21822
subst 21386 21387 21345 21714 21823
spec 14633 14425 14640
subst 21341 21382 21345 21824 21825
subst 21341 21345 21168 21379 21826
* 14425 237
* 14428 4812
= 21829 14631
refl 21828
law 21831
subst 21830 237 14425 14719 21832
* 1 4812
= 5538 21834
refl 5523
law 21836
subst 21835 237 14425 14719 21837
subst 21338 21828 21339 21833 21838
subst 21338 21339 21168 21827 21839
refl 5525
law 21841
subst 21337 5523 21168 21840 21842
subst 21163 21316 21169 21335 21843
subst 21163 21169 20544 21315 21844
refl 21160
law 21846
subst 21162 5525 20544 21845 21847
+ 1 5539
= 5540 21849
= 5537 1
+ 5587 5597
+ 5587 21852
+ 5579 21853
+ 5566 21854
+ 5566 21855
+ 5560 21856
+ 5560 21857
+ 5551 21858
+ 5611 21859
+ 5603 5611
+ 5603 21861
+ 5597 21862
+ 5591 21863
+ 5591 21864
+ 5587 21865
+ 5587 21866
+ 5579 21867
+ 5747 21868
= 21869 1
+ 5611 21858
+ 5551 21871
+ 5747 21867
+ 5579 21873
= 21874 5811
= 21873 1
+ 5611 21857
+ 5560 21877
+ 5747 21866
+ 5587 21879
= 21880 5829
= 21879 1
+ 5611 21856
+ 5560 21883
+ 5747 21865
+ 5587 21885
= 21886 5829
= 21885 1
+ 5611 21855
+ 5566 21889
+ 5747 21864
+ 5591 21891
= 21892 6078
= 21891 1
+ 5611 21854
+ 5566 21895
+ 5747 21863
+ 5591 21897
= 21898 6078
= 21897 1
+ 5611 21853
+ 5579 21901
+ 5747 21862
+ 5597 21903
= 21904 6603
= 21903 1
+ 5611 21852
+ 5587 21907
+ 5747 21861
+ 5603 21909
= 21910 5833
= 21909 1
+ 5611 5597
+ 5587 21913
+ 5747 5611
+ 5603 21915
= 21916 5833
spec 17587 5597 17588
refl 21914
law 21919
subst 21917 21913 20527 21918 21920
+ 5747 5833
+ 5603 9254
= 21922 21923
spec 17602 5587 17603
spec 21924 5597 21925
subst 21912 21914 20528 21921 21926
refl 21908
law 21928
subst 21911 21907 20528 21927 21929
spec 21924 21852 21925
subst 21906 21908 20529 21930 21931
refl 21902
law 21933
subst 21905 21901 20529 21932 21934
+ 5747 6603
+ 5597 9254
= 21936 21937
spec 17602 5579 17603
spec 21938 21853 21939
subst 21900 21902 20530 21935 21940
refl 21896
law 21942
subst 21899 21895 20530 21941 21943
+ 5747 6078
+ 5591 9254
= 21945 21946
spec 17602 5566 17603
spec 21947 21854 21948
subst 21894 21896 20531 21944 21949
refl 21890
law 21951
subst 21893 21889 20531 21950 21952
spec 21947 21855 21948
subst 21888 21890 20532 21953 21954
refl 21884
law 21956
subst 21887 21883 20532 21955 21957
+ 5747 5829
+ 5587 9254
= 21959 21960
spec 17602 5560 17603
spec 21961 21856 21962
subst 21882 21884 20533 21958 21963
refl 21878
law 21965
subst 21881 21877 20533 21964 21966
spec 21961 21857 21962
subst 21876 21878 20534 21967 21968
refl 21872
law 21970
subst 21875 21871 20534 21969 21971
+ 5747 5811
+ 5579 9254
= 21973 21974
spec 17602 5551 17603
spec 21975 21858 21976
subst 21870 21872 20535 21972 21977
+ 5611 5521
+ 5747 5536
= 21980 9254
= 5536 1
* 14885 14885
* 14888 14888
= 21984 1
+ 5560 5566
+ 5551 21986
+ 5560 21855
+ 21987 21988
+ 5587 5591
+ 5579 21990
+ 5587 21864
+ 21991 21992
= 21993 1
+ 21986 21988
+ 5551 21995
+ 21990 21992
+ 5579 21997
= 21998 5811
= 21997 1
+ 5566 21988
+ 5560 22001
+ 5591 21992
+ 5587 22003
= 22004 5829
+ 5591 5829
+ 5587 6078
= 22006 22007
spec 6085 5560 6086
spec 22008 21855 22009
refl 22002
law 22011
subst 22005 22001 21857 22010 22012
+ 21990 1
= 22014 22007
spec 8503 5566 8504
spec 22015 21988 22016
subst 22000 22002 21858 22013 22017
refl 21996
law 22019
subst 21999 21995 21858 22018 22020
+ 21991 1
+ 5579 22014
= 22022 22023
spec 8904 21986 8905
spec 22024 21988 22025
subst 21994 21996 21859 22021 22026
* 11021 14885
* 14884 14885
+ 22028 22029
* 10504 14888
* 14887 14888
+ 22031 22032
= 22033 1
+ 21987 22029
+ 21991 22032
= 22036 22022
= 22032 1
+ 5579 5587
+ 5560 22039
+ 5566 21852
+ 22040 22041
+ 5597 5603
+ 5587 22043
+ 5591 21861
+ 22044 22045
= 22046 1
+ 22039 22041
+ 5560 22048
+ 22043 22045
+ 5587 22050
= 22051 5829
= 22050 1
+ 5566 21853
+ 5579 22054
+ 5597 6078
+ 5591 6603
= 22056 22057
spec 8965 5566 8966
spec 22058 21853 22059
+ 5587 22041
+ 5579 22061
+ 5603 22045
+ 5597 22063
= 22064 6603
+ 5603 6078
+ 5591 5833
= 22066 22067
spec 6865 5566 6866
spec 22068 21852 22069
refl 22062
law 22071
subst 22065 22061 22054 22070 22072
+ 22043 1
= 22074 6882
spec 9167 5587 9168
spec 22075 22041 22076
subst 22053 22062 22055 22073 22077
subst 22053 22055 21855 22060 22078
refl 22049
law 22080
subst 22052 22048 21855 22079 22081
+ 22044 1
+ 5587 22074
= 22083 22084
spec 8503 22039 8504
spec 22085 22041 22086
subst 22047 22049 21988 22082 22087
* 10504 14885
* 9981 14885
+ 22089 22090
* 9981 14888
* 9407 14888
+ 22092 22093
= 22094 1
+ 22040 22090
+ 22044 22093
= 22097 22083
= 22093 1
* 9981 11021
* 9981 14884
+ 22100 22101
* 9407 14887
+ 14902 22103
= 22104 1
+ 5566 22101
+ 5591 22103
= 22107 6078
= 22103 1
* 9981 10504
+ 22110 10013
+ 14903 9462
= 22112 1
+ 5587 10013
+ 5603 9462
= 22115 5833
= 9462 1
subst 22117 9986 5597 10012 10014
refl 22114
law 22119
subst 22116 10013 5597 22118 22120
+ 1 9462
= 22112 22122
= 14903 1
* 222 5573
* 219 22125
= 14914 1
* 13698 5573
spec 14522 5573 14523
* 13706 5573
= 14920 13566
refl 22130
law 22132
subst 22131 13706 13698 14529 22133
= 1 14920
spec 14536 5573 14537
subst 22135 22130 22126 22136 22133
subst 22127 22130 22128 22134 22137
subst 22127 22128 5587 22129 22138
* 218 10504
* 219 22140
= 14932 3306
= 14931 1
* 222 4869
= 14937 3217
refl 22144
law 22146
subst 22145 4869 5573 12353 22147
* 10077 221
spec 10088 221 10089
* 258 221
= 14945 10325
refl 22151
law 22153
subst 22152 258 10077 10093 22154
= 1 14945
spec 10100 221 10101
subst 22156 22151 22140 22157 22154
subst 22143 22151 22149 22155 22158
subst 22143 22149 22144 22150 22159
subst 22143 22144 22125 22148 22160
refl 22141
law 22162
subst 22142 22140 22125 22161 22163
spec 9992 10504 9993
subst 22124 22141 22126 22164 22165
subst 22124 22126 5587 22139 22166
refl 22111
law 22168
subst 22123 22110 5587 22167 22169
subst 22113 22114 21852 22121 22170
* 9407 15021
+ 14903 9990
= 22172 22173
* 9410 8
* 9410 5
+ 22176 9422
= 22175 22177
all 22178
spec 71 9981 452
spec 22179 10504 22180
spec 22174 9981 22181
subst 22109 22111 21852 22171 22182
refl 22106
law 22184
subst 22108 22101 21852 22183 22185
+ 1 22103
= 22104 22187
= 14902 1
* 218 11021
* 219 22190
= 14986 3306
= 14985 1
* 124 4820
= 14991 2973
refl 22194
law 22196
subst 22195 4820 5564 14485 22197
* 10167 225
spec 10178 225 10179
* 251 225
= 14999 10752
refl 22201
law 22203
subst 22202 251 10167 10183 22204
= 1 14999
spec 10190 225 10191
subst 22206 22201 22190 22207 22204
subst 22193 22201 22199 22205 22208
subst 22193 22199 22194 22200 22209
subst 22193 22194 13612 22198 22210
refl 22191
law 22212
subst 22192 22190 13612 22211 22213
spec 9992 11021 9993
subst 22189 22191 13613 22214 22215
subst 22189 13613 5566 13643 22216
refl 22102
law 22218
subst 22188 22100 5566 22217 22219
subst 22105 22106 22041 22186 22220
* 9407 15096
+ 14902 9990
= 22222 22223
spec 22179 11021 22180
spec 22224 14884 22225
subst 22099 22102 22041 22221 22226
refl 22096
law 22228
subst 22098 22090 22041 22227 22229
+ 1 22093
= 22094 22231
= 22092 1
* 10504 11021
* 10504 14884
+ 22234 22235
* 9981 14887
+ 22110 22237
= 22238 1
+ 5560 22235
+ 5587 22237
= 22241 5829
= 22237 1
* 10504 9981
+ 10536 22244
* 9981 9407
+ 10013 22246
= 22247 1
+ 5579 22244
+ 5597 22246
= 22250 6603
= 22246 1
* 221 9981
* 222 22253
* 218 9407
* 219 22255
= 22256 3217
= 22255 1
* 10408 218
spec 10419 218 10420
* 263 218
* 234 214
= 22262 9898
refl 22261
law 22264
subst 22263 263 10408 10424 22265
= 1 22262
spec 10431 218 10432
subst 22267 22261 22253 22268 22265
subst 22258 22261 22259 22266 22269
subst 22258 22259 5586 22260 22270
refl 22254
law 22272
subst 22257 22253 5586 22271 22273
spec 10515 9981 10516
subst 22252 22254 5587 22274 22275
refl 22249
law 22277
subst 22251 22244 5587 22276 22278
+ 1 22246
= 22247 22280
= 10013 1
subst 22282 10509 5579 10535 10537
refl 22245
law 22284
subst 22281 10536 5579 22283 22285
subst 22248 22249 22039 22279 22286
* 9981 15021
+ 10013 10513
= 22288 22289
* 9407 8
* 9407 5
+ 22292 9990
= 22291 22293
all 22294
spec 71 10504 452
spec 22295 10504 22296
spec 22290 9981 22297
subst 22243 22245 22039 22287 22298
refl 22240
law 22300
subst 22242 22235 22039 22299 22301
+ 1 22237
= 22238 22303
= 22110 1
* 124 5558
* 222 22306
= 22126 1
* 13696 5558
spec 13701 5558 13702
* 13704 5558
= 22130 12296
refl 22311
law 22313
subst 22312 13704 13696 13712 22314
= 1 22130
spec 13719 5558 13720
subst 22316 22311 22307 22317 22314
subst 22308 22311 22309 22315 22318
subst 22308 22309 5560 22310 22319
* 221 11021
* 222 22321
= 22141 3217
= 22140 1
* 124 4732
= 22144 2973
refl 22325
law 22327
subst 22326 4732 5558 14605 22328
* 10594 225
spec 10605 225 10606
* 236 225
= 22151 10752
refl 22332
law 22334
subst 22333 236 10594 10610 22335
= 1 22151
spec 10617 225 10618
subst 22337 22332 22321 22338 22335
subst 22324 22332 22330 22336 22339
subst 22324 22330 22325 22331 22340
subst 22324 22325 22306 22329 22341
refl 22322
law 22343
subst 22323 22321 22306 22342 22344
spec 10515 11021 10516
subst 22305 22322 22307 22345 22346
subst 22305 22307 5560 22320 22347
refl 22236
law 22349
subst 22304 22234 5560 22348 22350
subst 22239 22240 22040 22302 22351
* 9981 15096
+ 22110 10513
= 22353 22354
spec 22295 11021 22296
spec 22355 14884 22356
subst 22233 22236 22040 22352 22357
refl 22091
law 22359
subst 22232 22089 22040 22358 22360
subst 22095 22096 22042 22230 22361
* 14887 1
+ 10513 9990
= 22363 22364
* 15138 1
+ 9990 56
= 22366 22367
all 22368
spec 77 10504 452
spec 22369 9981 22370
spec 22365 14885 22371
subst 22038 22091 22042 22362 22372
subst 22038 22042 21988 22088 22373
refl 22035
law 22375
subst 22037 22029 21988 22374 22376
+ 1 22032
= 22033 22378
= 22031 1
* 11021 14884
+ 11053 22381
* 10504 14887
+ 10536 22383
= 22384 1
+ 5551 22381
+ 5579 22383
= 22387 5811
= 22383 1
* 11021 10504
* 11021 9981
+ 22390 22391
* 10504 9407
+ 22244 22393
= 22394 1
+ 5560 22391
+ 5587 22393
= 22397 5829
= 22393 1
* 225 9981
* 124 22400
* 221 9407
* 222 22402
= 22403 2973
= 22402 1
* 10835 218
spec 10846 218 10847
* 248 218
* 246 214
= 22409 9898
refl 22408
law 22411
subst 22410 248 10835 10851 22412
= 1 22409
spec 10858 218 10859
subst 22414 22408 22400 22415 22412
subst 22405 22408 22406 22413 22416
subst 22405 22406 5565 22407 22417
refl 22401
law 22419
subst 22404 22400 5565 22418 22420
spec 11032 9981 11033
subst 22399 22401 5566 22421 22422
refl 22396
law 22424
subst 22398 22391 5566 22423 22425
+ 1 22393
= 22394 22427
= 22244 1
* 225 10504
* 124 22430
= 22254 2973
= 22253 1
* 10931 221
spec 10942 221 10943
* 239 221
= 22261 10325
refl 22436
law 22438
subst 22437 239 10931 10947 22439
= 1 22261
spec 10954 221 10955
subst 22441 22436 22430 22442 22439
subst 22433 22436 22434 22440 22443
subst 22433 22434 5559 22435 22444
refl 22431
law 22446
subst 22432 22430 5559 22445 22447
spec 11032 10504 11033
subst 22429 22431 5560 22448 22449
refl 22392
law 22451
subst 22428 22390 5560 22450 22452
subst 22395 22396 21986 22426 22453
* 10504 15021
+ 22244 11030
= 22455 22456
* 9981 8
* 9981 5
+ 22459 10513
= 22458 22460
all 22461
spec 71 11021 452
spec 22462 10504 22463
spec 22457 9981 22464
subst 22389 22392 21986 22454 22465
refl 22386
law 22467
subst 22388 22381 21986 22466 22468
+ 1 22383
= 22384 22470
= 10536 1
subst 22472 11026 5551 11052 11054
refl 22382
law 22474
subst 22471 11053 5551 22473 22475
subst 22385 22386 21987 22469 22476
* 10504 15096
+ 10536 11030
= 22478 22479
spec 22462 11021 22463
spec 22480 14884 22481
subst 22380 22382 21987 22477 22482
refl 22030
law 22484
subst 22379 22028 21987 22483 22485
subst 22034 22035 21989 22377 22486
* 14888 1
+ 11030 22363
= 22488 22489
+ 9981 5
* 22491 1
+ 10513 56
= 22492 22493
all 22494
spec 77 11021 452
spec 22495 14884 22496
spec 22490 14885 22497
subst 21985 22030 21989 22487 22498
subst 21985 21989 21859 22027 22499
* 14885 227
* 14888 4803
= 22502 22488
refl 22501
law 22504
subst 22503 227 14885 15175 22505
= 5536 15179
refl 5521
law 22508
subst 22507 227 14885 15175 22509
subst 21982 22501 21983 22506 22510
subst 21982 21983 21859 22500 22511
refl 21979
law 22513
subst 21981 5521 21859 22512 22514
+ 1 5536
= 5537 22516
= 5535 1
* 9410 9410
= 22519 1
subst 22520 9415 5611 9461 9463
* 9407 216
* 9410 4800
= 22523 9422
refl 22522
law 22525
subst 22524 216 9407 9440 22526
* 1 4800
= 5535 22528
refl 5520
law 22530
subst 22529 216 9407 9440 22531
subst 22518 22522 9462 22527 22532
subst 22518 9462 5611 22521 22533
refl 5522
law 22535
subst 22517 5520 5611 22534 22536
subst 21851 21979 21860 22515 22537
subst 21851 21860 20535 21978 22538
refl 5526
law 22540
subst 21850 5522 20535 22539 22541
subst 20526 21160 20545 21848 22542
subst 20526 20545 18680 21159 22543
refl 5530
law 22545
subst 20525 5526 18680 22544 22546
subst 18662 19829 18690 20523 22547
subst 18662 18690 15243 19828 22548
refl 5534
law 22550
subst 18661 5530 15243 22549 22551
subst 5549 17974 15253 18659 22552
subst 5549 15253 5650 17973 22553
subst 5549 5650 5476 15216 22554
+ 1 5513
+ 22556 5515
+ 22557 5517
= 22558 5548
= 1 5512
= 1 5537
+ 4800 1
= 22562 4803
imp 22563 86
+ 4803 1
= 22565 4800
imp 22564 22566
+ 200 5493
= 5537 22568
imp 22567 22569
+ 4838 1
= 22571 5
imp 22572 86
= 8 4838
imp 22573 22574
* 4838 4838
+ 22576 198
* 4838 5
* 201 22578
+ 200 22579
= 22577 22580
imp 22575 22581
all 22582
spec 212 216 452
spec 22583 227 22584
spec 22570 109 22585
mp 232 22586 452
subst 22561 5522 5505 22587 22536
refl 5505
law 22589
subst 22560 5505 5522 22588 22590
+ 5537 1
+ 22592 5515
+ 22593 5517
= 22594 5548
= 1 5513
= 1 5539
+ 4812 1
= 22598 263
imp 22599 86
= 266 4812
imp 22600 22601
+ 200 5495
= 5539 22603
imp 22602 22604
+ 4850 1
= 22606 5
imp 22607 86
= 8 4850
imp 22608 22609
* 4850 4850
+ 22611 198
* 4850 5
* 201 22613
+ 200 22614
= 22612 22615
imp 22610 22616
all 22617
spec 212 237 452
spec 22618 239 22619
spec 22605 17 22620
mp 244 22621 452
subst 22597 5525 5506 22622 21842
refl 5506
law 22624
subst 22596 5506 5525 22623 22625
+ 5540 1
+ 22627 5517
= 22628 5548
= 1 5515
= 1 5543
+ 4822 1
= 22632 245
imp 22633 86
+ 245 1
= 22635 4822
imp 22634 22636
+ 200 5498
= 5543 22638
imp 22637 22639
+ 4860 1
= 22641 5
imp 22642 86
= 8 4860
imp 22643 22644
* 4860 4860
+ 22646 198
* 4860 5
* 201 22648
+ 200 22649
= 22647 22650
imp 22645 22651
all 22652
spec 212 249 452
spec 22653 251 22654
spec 22640 5 22655
mp 256 22656 452
subst 22631 5529 5508 22657 20517
refl 5508
law 22659
subst 22630 5508 5529 22658 22660
+ 5544 1
= 22662 5548
= 1 5517
= 1 5547
+ 200 5501
= 5547 22666
imp 4833 22667
= 4871 5
imp 22669 86
= 8 4870
imp 22670 22671
* 4870 4870
+ 22673 198
* 4870 5
* 201 22675
+ 200 22676
= 22674 22677
imp 22672 22678
all 22679
spec 212 261 452
spec 22680 263 22681
spec 22668 1 22682
mp 268 22683 452
subst 22665 5533 5510 22684 18653
refl 5510
law 22686
subst 22664 5510 5533 22685 22687
subst 22663 5533 5510 22688 22551
subst 22629 5529 5508 22661 22689
subst 22595 5525 5506 22626 22690
subst 22559 5522 5505 22591 22691
subst 5519 5534 5476 22555 22692
+ 269 5676
+ 197 22694
+ 198 22695
+ 200 22696
= 1 5518
+ 269 11361
+ 197 22699
+ 198 22700
+ 200 11366
+ 22701 22702
+ 285 11383
+ 269 22704
+ 197 22705
+ 198 11388
+ 22706 22707
= 22708 1
+ 200 22695
+ 198 22710
+ 197 521
+ 197 1
+ 198 22713
= 22712 22714
+ 269 8
+ 5 1003
= 22716 22717
all 22718
spec 34 198 452
spec 22719 200 22720
spec 22715 22695 22721
+ 22700 22702
+ 198 22723
+ 22705 22707
+ 197 22725
= 22726 22713
= 22725 1
+ 200 22694
+ 197 22729
+ 269 521
+ 198 1003
= 22731 22732
+ 5 1035
= 1295 22734
all 22735
spec 34 197 452
spec 22736 200 22737
spec 22733 22694 22738
+ 22699 22702
+ 197 22740
+ 22704 22707
+ 269 22742
= 22743 1003
= 22742 1
+ 200 5676
+ 269 22746
+ 285 521
+ 198 1035
= 22748 22749
spec 1042 200 1043
spec 22750 5676 22751
+ 11361 22702
+ 269 22753
+ 11383 22707
+ 285 22755
= 22756 1035
= 22755 1
+ 200 5675
+ 5560 22759
+ 5587 521
+ 198 5829
= 22761 22762
spec 5836 200 5837
spec 22763 5675 22764
+ 11360 22702
+ 5560 22766
+ 11382 22707
+ 5587 22768
= 22769 5829
= 22768 1
+ 200 5674
+ 5560 22772
spec 22763 5674 22764
+ 11359 22702
+ 5560 22775
+ 11381 22707
+ 5587 22777
= 22778 5829
= 22777 1
+ 200 5673
+ 5563 22781
+ 5692 521
+ 198 5952
= 22783 22784
spec 5962 200 5963
spec 22785 5673 22786
+ 11358 22702
+ 5563 22788
+ 11380 22707
+ 5692 22790
= 22791 5952
= 22790 1
+ 200 5672
+ 5563 22794
spec 22785 5672 22786
+ 11357 22702
+ 5563 22797
+ 11379 22707
+ 5692 22799
= 22800 5952
= 22799 1
+ 200 5671
+ 5566 22803
+ 5591 521
+ 198 6078
= 22805 22806
spec 6085 200 6086
spec 22807 5671 22808
+ 11356 22702
+ 5566 22810
+ 11378 22707
+ 5591 22812
= 22813 6078
= 22812 1
+ 200 5670
+ 5566 22816
spec 22807 5670 22808
+ 11355 22702
+ 5566 22819
+ 11377 22707
+ 5591 22821
= 22822 6078
= 22821 1
+ 200 11428
+ 5572 22825
+ 198 11431
+ 5698 22827
= 22828 1
+ 200 11429
+ 198 11432
= 22831 521
refl 22830
law 22833
subst 22832 11429 5670 11448 22834
+ 5698 521
+ 198 6327
= 22836 22837
spec 6337 200 6338
spec 22838 11428 22839
subst 22829 22830 22816 22835 22840
+ 11354 22702
+ 5572 22842
+ 11376 22707
+ 5698 22844
= 22845 6327
= 22844 1
+ 200 11456
+ 5572 22848
+ 198 11459
+ 5698 22850
= 22851 1
+ 200 11457
+ 198 11460
= 22854 521
refl 22853
law 22856
subst 22855 11457 11428 11472 22857
spec 22838 11456 22839
subst 22852 22853 22825 22858 22859
+ 11353 22702
+ 5572 22861
+ 11375 22707
+ 5698 22863
= 22864 6327
= 22863 1
+ 200 11480
+ 5575 22867
+ 198 11483
+ 5700 22869
= 22870 1
+ 200 11481
+ 198 11484
= 22873 521
refl 22872
law 22875
subst 22874 11481 11456 11500 22876
+ 5700 521
+ 198 6453
= 22878 22879
spec 6462 200 6463
spec 22880 11480 22881
subst 22871 22872 22848 22877 22882
+ 11352 22702
+ 5575 22884
+ 11374 22707
+ 5700 22886
= 22887 6453
= 22886 1
+ 200 11508
+ 5575 22890
+ 198 11511
+ 5700 22892
= 22893 1
+ 200 11509
+ 198 11512
= 22896 521
refl 22895
law 22898
subst 22897 11509 11480 11524 22899
spec 22880 11508 22881
subst 22894 22895 22867 22900 22901
+ 11351 22702
+ 5575 22903
+ 11373 22707
+ 5700 22905
= 22906 6453
= 22905 1
+ 200 11532
+ 5585 22909
+ 198 11535
+ 5702 22911
= 22912 1
+ 200 11533
+ 198 11536
= 22915 521
refl 22914
law 22917
subst 22916 11533 11508 11552 22918
+ 5702 521
+ 198 6614
= 22920 22921
spec 6623 200 6624
spec 22922 11532 22923
subst 22913 22914 22890 22919 22924
+ 11350 22702
+ 5585 22926
+ 11372 22707
+ 5702 22928
= 22929 6614
= 22928 1
+ 200 11560
+ 5585 22932
+ 198 11563
+ 5702 22934
= 22935 1
+ 200 11561
+ 198 11564
= 22938 521
refl 22937
law 22940
subst 22939 11561 11532 11576 22941
spec 22922 11560 22923
subst 22936 22937 22909 22942 22943
+ 11349 22702
+ 5585 22945
+ 11371 22707
+ 5702 22947
= 22948 6614
= 22947 1
+ 200 11586
+ 5589 22951
+ 198 11591
+ 5704 22953
= 22954 1
+ 200 11587
+ 198 11592
= 22957 521
refl 22956
law 22959
subst 22958 11587 11560 11634 22960
+ 5704 521
+ 198 7101
= 22962 22963
spec 7110 200 7111
spec 22964 11586 22965
subst 22955 22956 22932 22961 22966
+ 11348 22702
+ 5589 22968
+ 11370 22707
+ 5704 22970
= 22971 7101
= 22970 1
+ 200 11644
+ 5589 22974
+ 198 11649
+ 5704 22976
= 22977 1
+ 200 11645
+ 198 11650
= 22980 521
refl 22979
law 22982
subst 22981 11645 11586 11684 22983
spec 22964 11644 22965
subst 22978 22979 22951 22984 22985
+ 11347 22702
+ 5589 22987
+ 11369 22707
+ 5704 22989
= 22990 7101
= 22989 1
+ 200 11694
+ 5591 22993
+ 198 11699
+ 5706 22995
= 22996 1
+ 200 11695
+ 198 11700
= 22999 521
refl 22998
law 23001
subst 23000 11695 11644 11742 23002
+ 5706 521
+ 198 6082
= 23004 23005
spec 7354 200 7355
spec 23006 11694 23007
subst 22997 22998 22974 23003 23008
+ 11346 22702
+ 5591 23010
+ 11368 22707
+ 5706 23012
= 23013 6082
= 23012 1
+ 200 11752
+ 5591 23016
+ 198 11757
+ 5706 23018
= 23019 1
+ 200 11753
+ 198 11758
= 23022 521
refl 23021
law 23024
subst 23023 11753 11694 11792 23025
spec 23006 11752 23007
subst 23020 23021 22993 23026 23027
+ 5654 22702
+ 5591 23029
+ 5711 22707
+ 5706 23031
= 23032 6082
= 23031 1
+ 200 11804
+ 5603 23035
+ 198 11811
+ 5710 23037
= 23038 1
+ 200 11805
+ 198 11812
= 23041 521
refl 23040
law 23043
subst 23042 11805 11752 11880 23044
+ 5710 521
+ 198 6862
= 23046 23047
spec 7999 200 8000
spec 23048 11804 23049
subst 23039 23040 23016 23045 23050
+ 5603 22702
+ 5603 23052
+ 5710 22707
+ 5710 23054
= 23055 6862
= 23054 1
+ 200 11881
+ 198 11883
= 23059 521
refl 23058
law 23061
subst 23060 11881 11804 11944 23062
spec 23048 11366 23049
subst 23057 23058 23035 23063 23064
refl 23053
law 23066
subst 23056 23052 23035 23065 23067
spec 8234 22702 8240
subst 23034 23053 23036 23068 23069
subst 23034 23036 23016 23051 23070
refl 23030
law 23072
subst 23033 23029 23016 23071 23073
spec 11956 22702 11957
subst 23015 23030 23017 23074 23075
subst 23015 23017 22993 23028 23076
refl 23011
law 23078
subst 23014 23010 22993 23077 23079
spec 11966 22702 11967
subst 22992 23011 22994 23080 23081
subst 22992 22994 22974 23009 23082
refl 22988
law 23084
subst 22991 22987 22974 23083 23085
spec 11976 22702 11977
subst 22973 22988 22975 23086 23087
subst 22973 22975 22951 22986 23088
refl 22969
law 23090
subst 22972 22968 22951 23089 23091
spec 11986 22702 11987
subst 22950 22969 22952 23092 23093
subst 22950 22952 22932 22967 23094
refl 22946
law 23096
subst 22949 22945 22932 23095 23097
spec 11996 22702 11997
subst 22931 22946 22933 23098 23099
subst 22931 22933 22909 22944 23100
refl 22927
law 23102
subst 22930 22926 22909 23101 23103
spec 12006 22702 12007
subst 22908 22927 22910 23104 23105
subst 22908 22910 22890 22925 23106
refl 22904
law 23108
subst 22907 22903 22890 23107 23109
spec 12016 22702 12017
subst 22889 22904 22891 23110 23111
subst 22889 22891 22867 22902 23112
refl 22885
law 23114
subst 22888 22884 22867 23113 23115
spec 12026 22702 12027
subst 22866 22885 22868 23116 23117
subst 22866 22868 22848 22883 23118
refl 22862
law 23120
subst 22865 22861 22848 23119 23121
spec 12036 22702 12037
subst 22847 22862 22849 23122 23123
subst 22847 22849 22825 22860 23124
refl 22843
law 23126
subst 22846 22842 22825 23125 23127
spec 12046 22702 12047
subst 22824 22843 22826 23128 23129
subst 22824 22826 22816 22841 23130
refl 22820
law 23132
subst 22823 22819 22816 23131 23133
spec 12056 22702 12057
subst 22815 22820 22817 23134 23135
subst 22815 22817 22803 22818 23136
refl 22811
law 23138
subst 22814 22810 22803 23137 23139
spec 12065 22702 12066
subst 22802 22811 22804 23140 23141
subst 22802 22804 22794 22809 23142
refl 22798
law 23144
subst 22801 22797 22794 23143 23145
spec 12074 22702 12075
subst 22793 22798 22795 23146 23147
subst 22793 22795 22781 22796 23148
refl 22789
law 23150
subst 22792 22788 22781 23149 23151
spec 12083 22702 12084
subst 22780 22789 22782 23152 23153
subst 22780 22782 22772 22787 23154
refl 22776
law 23156
subst 22779 22775 22772 23155 23157
spec 12092 22702 12093
subst 22771 22776 22773 23158 23159
subst 22771 22773 22759 22774 23160
refl 22767
law 23162
subst 22770 22766 22759 23161 23163
spec 12101 22702 12102
subst 22758 22767 22760 23164 23165
subst 22758 22760 22746 22765 23166
refl 22754
law 23168
subst 22757 22753 22746 23167 23169
+ 22704 1
+ 285 12099
= 23171 23172
spec 1281 11361 1282
spec 23173 22702 23174
subst 22745 22754 22747 23170 23175
subst 22745 22747 22729 22752 23176
refl 22741
law 23178
subst 22744 22740 22729 23177 23179
+ 22705 1
+ 269 23171
= 23181 23182
spec 1297 22699 1298
spec 23183 22702 23184
subst 22728 22741 22730 23180 23185
subst 22728 22730 22710 22739 23186
refl 22724
law 23188
subst 22727 22723 22710 23187 23189
+ 22706 1
+ 197 23181
= 23191 23192
+ 3575 1
= 23194 22716
all 23195
spec 23 198 452
spec 23196 22700 23197
spec 23193 22702 23198
subst 22709 22724 22711 23190 23199
subst 22709 22711 22697 22722 23200
+ 22701 5510
+ 22706 5517
= 23203 23191
= 5517 521
subst 23205 5473 11366 12512 22687
refl 23202
law 23207
subst 23204 5510 22702 23206 23208
+ 1 5517
= 5518 23210
= 5516 1
+ 269 12522
+ 197 23213
+ 198 12527
+ 23214 23215
+ 285 12532
+ 269 23217
+ 197 12537
+ 23218 23219
= 23220 1
+ 198 22699
+ 197 23222
+ 269 22713
+ 197 1003
= 23224 23225
spec 22736 198 22737
spec 23226 22699 23227
+ 23213 23215
+ 197 23229
+ 23217 23219
+ 269 23231
= 23232 1003
= 23231 1
+ 198 11361
+ 269 23235
+ 285 22713
+ 197 1035
= 23237 23238
spec 1042 198 1043
spec 23239 11361 23240
+ 12522 23215
+ 269 23242
+ 12532 23219
+ 285 23244
= 23245 1035
= 23244 1
+ 198 11360
+ 5560 23248
+ 5587 22713
+ 197 5829
= 23250 23251
spec 5836 198 5837
spec 23252 11360 23253
+ 12521 23215
+ 5560 23255
+ 12531 23219
+ 5587 23257
= 23258 5829
= 23257 1
+ 198 11359
+ 5560 23261
spec 23252 11359 23253
+ 12520 23215
+ 5560 23264
+ 12530 23219
+ 5587 23266
= 23267 5829
= 23266 1
+ 198 12555
+ 5572 23270
+ 197 12560
+ 5698 23272
= 23273 1
+ 198 12556
+ 197 12561
= 23276 22713
refl 23275
law 23278
subst 23277 12556 11359 12603 23279
+ 5698 22713
+ 197 6327
= 23281 23282
spec 6337 198 6338
spec 23283 12555 23284
subst 23274 23275 23261 23280 23285
+ 12519 23215
+ 5572 23287
+ 12529 23219
+ 5698 23289
= 23290 6327
= 23289 1
+ 198 12613
+ 5572 23293
+ 197 12618
+ 5698 23295
= 23296 1
+ 198 12614
+ 197 12619
= 23299 22713
refl 23298
law 23301
subst 23300 12614 12555 12653 23302
spec 23283 12613 23284
subst 23297 23298 23270 23303 23304
+ 11351 23215
+ 5572 23306
+ 11373 23219
+ 5698 23308
= 23309 6327
= 23308 1
+ 198 12665
+ 5585 23312
+ 197 12672
+ 5702 23314
= 23315 1
+ 198 12666
+ 197 12673
= 23318 22713
refl 23317
law 23320
subst 23319 12666 12613 12741 23321
+ 5702 22713
+ 197 6614
= 23323 23324
spec 6623 198 6624
spec 23325 12665 23326
subst 23316 23317 23293 23322 23327
+ 11350 23215
+ 5585 23329
+ 11372 23219
+ 5702 23331
= 23332 6614
= 23331 1
+ 198 12753
+ 5585 23335
+ 197 12760
+ 5702 23337
= 23338 1
+ 198 12754
+ 197 12761
= 23341 22713
refl 23340
law 23343
subst 23342 12754 12665 12817 23344
spec 23325 12753 23326
subst 23339 23340 23312 23345 23346
+ 11349 23215
+ 5585 23348
+ 11371 23219
+ 5702 23350
= 23351 6614
= 23350 1
+ 198 12829
+ 5589 23354
+ 197 12836
+ 5704 23356
= 23357 1
+ 198 12830
+ 197 12837
= 23360 22713
refl 23359
law 23362
subst 23361 12830 12753 12905 23363
+ 5704 22713
+ 197 7101
= 23365 23366
spec 7110 198 7111
spec 23367 12829 23368
subst 23358 23359 23335 23364 23369
+ 11348 23215
+ 5589 23371
+ 11370 23219
+ 5704 23373
= 23374 7101
= 23373 1
+ 198 12917
+ 5589 23377
+ 197 12924
+ 5704 23379
= 23380 1
+ 198 12918
+ 197 12925
= 23383 22713
refl 23382
law 23385
subst 23384 12918 12829 12981 23386
spec 23367 12917 23368
subst 23381 23382 23354 23387 23388
+ 11347 23215
+ 5589 23390
+ 11369 23219
+ 5704 23392
= 23393 7101
= 23392 1
+ 198 12993
+ 5591 23396
+ 197 13000
+ 5706 23398
= 23399 1
+ 198 12994
+ 197 13001
= 23402 22713
refl 23401
law 23404
subst 23403 12994 12917 13069 23405
+ 5706 22713
+ 197 6082
= 23407 23408
spec 7354 198 7355
spec 23409 12993 23410
subst 23400 23401 23377 23406 23411
+ 11346 23215
+ 5591 23413
+ 11368 23219
+ 5706 23415
= 23416 6082
= 23415 1
+ 198 13081
+ 5591 23419
+ 197 13088
+ 5706 23421
= 23422 1
+ 198 13082
+ 197 13089
= 23425 22713
refl 23424
law 23427
subst 23426 13082 12993 13145 23428
spec 23409 13081 23410
subst 23423 23424 23396 23429 23430
+ 5654 23215
+ 5591 23432
+ 5711 23219
+ 5706 23434
= 23435 6082
= 23434 1
+ 198 13157
+ 5603 23438
+ 197 13164
+ 5710 23440
= 23441 1
+ 198 13158
+ 197 13165
= 23444 22713
refl 23443
law 23446
subst 23445 13158 13081 13233 23447
+ 5710 22713
+ 197 6862
= 23449 23450
spec 7999 198 8000
spec 23451 13157 23452
subst 23442 23443 23419 23448 23453
+ 5603 23215
+ 5603 23455
+ 5710 23219
+ 5710 23457
= 23458 6862
= 23457 1
+ 198 13234
+ 197 13236
= 23462 22713
refl 23461
law 23464
subst 23463 13234 13157 13294 23465
spec 23451 12527 23452
subst 23460 23461 23438 23466 23467
refl 23456
law 23469
subst 23459 23455 23438 23468 23470
spec 8234 23215 8240
subst 23437 23456 23439 23471 23472
subst 23437 23439 23419 23454 23473
refl 23433
law 23475
subst 23436 23432 23419 23474 23476
spec 11956 23215 11957
subst 23418 23433 23420 23477 23478
subst 23418 23420 23396 23431 23479
refl 23414
law 23481
subst 23417 23413 23396 23480 23482
spec 11966 23215 11967
subst 23395 23414 23397 23483 23484
subst 23395 23397 23377 23412 23485
refl 23391
law 23487
subst 23394 23390 23377 23486 23488
spec 11976 23215 11977
subst 23376 23391 23378 23489 23490
subst 23376 23378 23354 23389 23491
refl 23372
law 23493
subst 23375 23371 23354 23492 23494
spec 11986 23215 11987
subst 23353 23372 23355 23495 23496
subst 23353 23355 23335 23370 23497
refl 23349
law 23499
subst 23352 23348 23335 23498 23500
spec 11996 23215 11997
subst 23334 23349 23336 23501 23502
subst 23334 23336 23312 23347 23503
refl 23330
law 23505
subst 23333 23329 23312 23504 23506
spec 12006 23215 12007
subst 23311 23330 23313 23507 23508
subst 23311 23313 23293 23328 23509
refl 23307
law 23511
subst 23310 23306 23293 23510 23512
spec 13342 23215 13343
subst 23292 23307 23294 23513 23514
subst 23292 23294 23270 23305 23515
refl 23288
law 23517
subst 23291 23287 23270 23516 23518
spec 13352 23215 13353
subst 23269 23288 23271 23519 23520
subst 23269 23271 23261 23286 23521
refl 23265
law 23523
subst 23268 23264 23261 23522 23524
spec 13362 23215 13363
subst 23260 23265 23262 23525 23526
subst 23260 23262 23248 23263 23527
refl 23256
law 23529
subst 23259 23255 23248 23528 23530
spec 13371 23215 13372
subst 23247 23256 23249 23531 23532
subst 23247 23249 23235 23254 23533
refl 23243
law 23535
subst 23246 23242 23235 23534 23536
+ 23217 1
+ 285 13369
= 23538 23539
spec 1281 12522 1282
spec 23540 23215 23541
subst 23234 23243 23236 23537 23542
subst 23234 23236 23222 23241 23543
refl 23230
law 23545
subst 23233 23229 23222 23544 23546
+ 23218 1
+ 269 23538
= 23548 23549
spec 1297 23213 1298
spec 23550 23215 23551
subst 23221 23230 23223 23547 23552
subst 23221 23223 22701 23228 23553
+ 23214 5508
+ 23218 5515
= 23556 23548
= 5515 22713
subst 23558 5470 12527 13855 22660
refl 23555
law 23560
subst 23557 5508 23215 23559 23561
+ 1 5515
= 5516 23563
= 5514 1
+ 269 13863
+ 197 13868
+ 23566 23567
+ 285 13871
+ 269 13876
+ 23569 23570
= 23571 1
+ 197 12522
+ 269 23573
spec 1037 12522 1044
+ 13863 23567
+ 269 23576
+ 13871 23570
+ 285 23578
= 23579 1035
= 23578 1
+ 197 13880
+ 5572 23582
+ 269 13883
+ 5698 23584
= 23585 1
+ 197 13881
+ 269 13884
= 23588 1003
refl 23587
law 23590
subst 23589 13881 12522 13900 23591
+ 5698 1003
+ 269 6327
= 23593 23594
spec 6337 197 6338
spec 23595 13880 23596
subst 23586 23587 23573 23592 23597
+ 13862 23567
+ 5572 23599
+ 13870 23570
+ 5698 23601
= 23602 6327
= 23601 1
+ 197 13908
+ 5572 23605
+ 269 13911
+ 5698 23607
= 23608 1
+ 197 13909
+ 269 13912
= 23611 1003
refl 23610
law 23613
subst 23612 13909 13880 13924 23614
spec 23595 13908 23596
subst 23609 23610 23582 23615 23616
+ 11347 23567
+ 5572 23618
+ 11369 23570
+ 5698 23620
= 23621 6327
= 23620 1
+ 197 13936
+ 5591 23624
+ 269 13943
+ 5706 23626
= 23627 1
+ 197 13937
+ 269 13944
= 23630 1003
refl 23629
law 23632
subst 23631 13937 13908 14012 23633
+ 5706 1003
+ 269 6082
= 23635 23636
spec 7354 197 7355
spec 23637 13936 23638
subst 23628 23629 23605 23634 23639
+ 11346 23567
+ 5591 23641
+ 11368 23570
+ 5706 23643
= 23644 6082
= 23643 1
+ 197 14024
+ 5591 23647
+ 269 14031
+ 5706 23649
= 23650 1
+ 197 14025
+ 269 14032
= 23653 1003
refl 23652
law 23655
subst 23654 14025 13936 14088 23656
spec 23637 14024 23638
subst 23651 23652 23624 23657 23658
+ 5654 23567
+ 5591 23660
+ 5711 23570
+ 5706 23662
= 23663 6082
= 23662 1
+ 197 14100
+ 5603 23666
+ 269 14107
+ 5710 23668
= 23669 1
+ 197 14101
+ 269 14108
= 23672 1003
refl 23671
law 23674
subst 23673 14101 14024 14176 23675
+ 5710 1003
+ 269 6862
= 23677 23678
spec 7999 197 8000
spec 23679 14100 23680
subst 23670 23671 23647 23676 23681
+ 5603 23567
+ 5603 23683
+ 5710 23570
+ 5710 23685
= 23686 6862
= 23685 1
+ 197 14177
+ 269 14179
= 23690 1003
refl 23689
law 23692
subst 23691 14177 14100 14237 23693
spec 23679 13868 23680
subst 23688 23689 23666 23694 23695
refl 23684
law 23697
subst 23687 23683 23666 23696 23698
spec 8234 23567 8240
subst 23665 23684 23667 23699 23700
subst 23665 23667 23647 23682 23701
refl 23661
law 23703
subst 23664 23660 23647 23702 23704
spec 11956 23567 11957
subst 23646 23661 23648 23705 23706
subst 23646 23648 23624 23659 23707
refl 23642
law 23709
subst 23645 23641 23624 23708 23710
spec 11966 23567 11967
subst 23623 23642 23625 23711 23712
subst 23623 23625 23605 23640 23713
refl 23619
law 23715
subst 23622 23618 23605 23714 23716
spec 14261 23567 14262
subst 23604 23619 23606 23717 23718
subst 23604 23606 23582 23617 23719
refl 23600
law 23721
subst 23603 23599 23582 23720 23722
spec 14271 23567 14272
subst 23581 23600 23583 23723 23724
subst 23581 23583 23573 23598 23725
refl 23577
law 23727
subst 23580 23576 23573 23726 23728
+ 23569 1
+ 285 14269
= 23730 23731
spec 1281 13863 1282
spec 23732 23567 23733
subst 23572 23577 23574 23729 23734
subst 23572 23574 23214 23575 23735
+ 23566 5506
+ 23569 5513
= 23738 23730
= 5513 1003
subst 23740 5467 13868 14734 22625
refl 23737
law 23742
subst 23739 5506 23567 23741 23743
= 5514 22556
= 5512 1035
subst 23746 5465 13863 15195 22590
refl 5507
law 23748
subst 23745 5505 23566 23747 23749
subst 23565 23737 23568 23744 23750
subst 23565 23568 23214 23736 23751
refl 5509
law 23753
subst 23564 5507 23214 23752 23754
subst 23212 23555 23216 23562 23755
subst 23212 23216 22701 23554 23756
refl 5511
law 23758
subst 23211 5509 22701 23757 23759
subst 5519 23202 22703 23209 23760
subst 5519 22703 22697 23201 23761
subst 22698 5511 22697 23762 23759
+ 197 269
+ 198 23764
+ 200 23765
+ 5676 23766
+ 269 285
+ 197 23768
+ 198 23769
+ 5733 23770
= 23771 1
+ 269 5675
+ 197 23773
+ 198 23774
+ 200 23775
+ 5560 23776
+ 285 5732
+ 269 23778
+ 197 23779
+ 198 23780
+ 5587 23781
= 23782 1
+ 5560 23775
+ 200 23784
+ 5587 23780
+ 198 23786
= 23787 521
= 23786 1
+ 5560 23774
+ 198 23790
+ 5587 23779
+ 197 23792
= 23793 22713
= 23792 1
+ 5560 23773
+ 197 23796
+ 5587 23778
+ 269 23798
= 23799 1003
+ 5587 1035
+ 285 5829
= 23801 23802
spec 5836 269 5837
spec 23803 5675 23804
refl 23797
law 23806
subst 23800 23796 22694 23805 23807
+ 5587 1003
+ 269 5829
= 23809 23810
spec 5836 197 5837
spec 23811 23773 23812
subst 23795 23797 22695 23808 23813
refl 23791
law 23815
subst 23794 23790 22695 23814 23816
spec 23252 23774 23253
subst 23789 23791 22696 23817 23818
refl 23785
law 23820
subst 23788 23784 22696 23819 23821
spec 22763 23775 22764
subst 23783 23785 22697 23822 23823
+ 5675 23766
+ 5560 23825
+ 5732 23770
+ 5587 23827
= 23828 5829
= 23827 1
+ 269 5674
+ 197 23831
+ 198 23832
+ 200 23833
+ 5560 23834
+ 285 5731
+ 269 23836
+ 197 23837
+ 198 23838
+ 5587 23839
= 23840 1
+ 5560 23833
+ 200 23842
+ 5587 23838
+ 198 23844
= 23845 521
= 23844 1
+ 5560 23832
+ 198 23848
+ 5587 23837
+ 197 23850
= 23851 22713
= 23850 1
+ 5560 23831
+ 197 23854
+ 5587 23836
+ 269 23856
= 23857 1003
spec 23803 5674 23804
refl 23855
law 23860
subst 23858 23854 23773 23859 23861
spec 23811 23831 23812
subst 23853 23855 23774 23862 23863
refl 23849
law 23865
subst 23852 23848 23774 23864 23866
spec 23252 23832 23253
subst 23847 23849 23775 23867 23868
refl 23843
law 23870
subst 23846 23842 23775 23869 23871
spec 22763 23833 22764
subst 23841 23843 23776 23872 23873
+ 5674 23766
+ 5560 23875
+ 5731 23770
+ 5587 23877
= 23878 5829
= 23877 1
+ 269 5673
+ 197 23881
+ 198 23882
+ 200 23883
+ 5563 23884
+ 285 5730
+ 269 23886
+ 197 23887
+ 198 23888
+ 5692 23889
= 23890 1
+ 5563 23883
+ 200 23892
+ 5692 23888
+ 198 23894
= 23895 521
= 23894 1
+ 5563 23882
+ 198 23898
+ 5692 23887
+ 197 23900
= 23901 22713
= 23900 1
+ 5563 23881
+ 197 23904
+ 5692 23886
+ 269 23906
= 23907 1003
+ 5692 1035
+ 285 5952
= 23909 23910
spec 5962 269 5963
spec 23911 5673 23912
refl 23905
law 23914
subst 23908 23904 23831 23913 23915
+ 5692 1003
+ 269 5952
= 23917 23918
spec 5962 197 5963
spec 23919 23881 23920
subst 23903 23905 23832 23916 23921
refl 23899
law 23923
subst 23902 23898 23832 23922 23924
+ 5692 22713
+ 197 5952
= 23926 23927
spec 5962 198 5963
spec 23928 23882 23929
subst 23897 23899 23833 23925 23930
refl 23893
law 23932
subst 23896 23892 23833 23931 23933
spec 22785 23883 22786
subst 23891 23893 23834 23934 23935
+ 5673 23766
+ 5563 23937
+ 5730 23770
+ 5692 23939
= 23940 5952
= 23939 1
+ 269 5672
+ 197 23943
+ 198 23944
+ 200 23945
+ 5563 23946
+ 285 5729
+ 269 23948
+ 197 23949
+ 198 23950
+ 5692 23951
= 23952 1
+ 5563 23945
+ 200 23954
+ 5692 23950
+ 198 23956
= 23957 521
= 23956 1
+ 5563 23944
+ 198 23960
+ 5692 23949
+ 197 23962
= 23963 22713
= 23962 1
+ 5563 23943
+ 197 23966
+ 5692 23948
+ 269 23968
= 23969 1003
spec 23911 5672 23912
refl 23967
law 23972
subst 23970 23966 23881 23971 23973
spec 23919 23943 23920
subst 23965 23967 23882 23974 23975
refl 23961
law 23977
subst 23964 23960 23882 23976 23978
spec 23928 23944 23929
subst 23959 23961 23883 23979 23980
refl 23955
law 23982
subst 23958 23954 23883 23981 23983
spec 22785 23945 22786
subst 23953 23955 23884 23984 23985
+ 5672 23766
+ 5563 23987
+ 5729 23770
+ 5692 23989
= 23990 5952
= 23989 1
+ 269 5671
+ 197 23993
+ 198 23994
+ 200 23995
+ 5566 23996
+ 285 5728
+ 269 23998
+ 197 23999
+ 198 24000
+ 5591 24001
= 24002 1
+ 5566 23995
+ 200 24004
+ 5591 24000
+ 198 24006
= 24007 521
= 24006 1
+ 5566 23994
+ 198 24010
+ 5591 23999
+ 197 24012
= 24013 22713
= 24012 1
+ 5566 23993
+ 197 24016
+ 5591 23998
+ 269 24018
= 24019 1003
+ 5591 1035
+ 285 6078
= 24021 24022
spec 6085 269 6086
spec 24023 5671 24024
refl 24017
law 24026
subst 24020 24016 23943 24025 24027
+ 5591 1003
+ 269 6078
= 24029 24030
spec 6085 197 6086
spec 24031 23993 24032
subst 24015 24017 23944 24028 24033
refl 24011
law 24035
subst 24014 24010 23944 24034 24036
+ 5591 22713
+ 197 6078
= 24038 24039
spec 6085 198 6086
spec 24040 23994 24041
subst 24009 24011 23945 24037 24042
refl 24005
law 24044
subst 24008 24004 23945 24043 24045
spec 22807 23995 22808
subst 24003 24005 23946 24046 24047
+ 5671 23766
+ 5566 24049
+ 5728 23770
+ 5591 24051
= 24052 6078
= 24051 1
+ 269 5670
+ 197 24055
+ 198 24056
+ 200 24057
+ 5566 24058
+ 285 5727
+ 269 24060
+ 197 24061
+ 198 24062
+ 5591 24063
= 24064 1
+ 5566 24057
+ 200 24066
+ 5591 24062
+ 198 24068
= 24069 521
= 24068 1
+ 5566 24056
+ 198 24072
+ 5591 24061
+ 197 24074
= 24075 22713
= 24074 1
+ 5566 24055
+ 197 24078
+ 5591 24060
+ 269 24080
= 24081 1003
spec 24023 5670 24024
refl 24079
law 24084
subst 24082 24078 23993 24083 24085
spec 24031 24055 24032
subst 24077 24079 23994 24086 24087
refl 24073
law 24089
subst 24076 24072 23994 24088 24090
spec 24040 24056 24041
subst 24071 24073 23995 24091 24092
refl 24067
law 24094
subst 24070 24066 23995 24093 24095
spec 22807 24057 22808
subst 24065 24067 23996 24096 24097
+ 5670 23766
+ 5566 24099
+ 5727 23770
+ 5591 24101
= 24102 6078
= 24101 1
+ 269 5669
+ 197 24105
+ 198 24106
+ 200 24107
+ 5569 24108
+ 285 5726
+ 269 24110
+ 197 24111
+ 198 24112
+ 5695 24113
= 24114 1
+ 5569 24107
+ 200 24116
+ 5695 24112
+ 198 24118
= 24119 521
= 24118 1
+ 5569 24106
+ 198 24122
+ 5695 24111
+ 197 24124
= 24125 22713
= 24124 1
+ 5569 24105
+ 197 24128
+ 5695 24110
+ 269 24130
= 24131 1003
+ 5695 1035
+ 285 6201
= 24133 24134
spec 6211 269 6212
spec 24135 5669 24136
refl 24129
law 24138
subst 24132 24128 24055 24137 24139
+ 5695 1003
+ 269 6201
= 24141 24142
spec 6211 197 6212
spec 24143 24105 24144
subst 24127 24129 24056 24140 24145
refl 24123
law 24147
subst 24126 24122 24056 24146 24148
+ 5695 22713
+ 197 6201
= 24150 24151
spec 6211 198 6212
spec 24152 24106 24153
subst 24121 24123 24057 24149 24154
refl 24117
law 24156
subst 24120 24116 24057 24155 24157
+ 5695 521
+ 198 6201
= 24159 24160
spec 6211 200 6212
spec 24161 24107 24162
subst 24115 24117 24058 24158 24163
+ 5669 23766
+ 5569 24165
+ 5726 23770
+ 5695 24167
= 24168 6201
= 24167 1
+ 269 5668
+ 197 24171
+ 198 24172
+ 200 24173
+ 5569 24174
+ 285 5725
+ 269 24176
+ 197 24177
+ 198 24178
+ 5695 24179
= 24180 1
+ 5569 24173
+ 200 24182
+ 5695 24178
+ 198 24184
= 24185 521
= 24184 1
+ 5569 24172
+ 198 24188
+ 5695 24177
+ 197 24190
= 24191 22713
= 24190 1
+ 5569 24171
+ 197 24194
+ 5695 24176
+ 269 24196
= 24197 1003
spec 24135 5668 24136
refl 24195
law 24200
subst 24198 24194 24105 24199 24201
spec 24143 24171 24144
subst 24193 24195 24106 24202 24203
refl 24189
law 24205
subst 24192 24188 24106 24204 24206
spec 24152 24172 24153
subst 24187 24189 24107 24207 24208
refl 24183
law 24210
subst 24186 24182 24107 24209 24211
spec 24161 24173 24162
subst 24181 24183 24108 24212 24213
+ 5668 23766
+ 5569 24215
+ 5725 23770
+ 5695 24217
= 24218 6201
= 24217 1
+ 269 5667
+ 197 24221
+ 198 24222
+ 200 24223
+ 5572 24224
+ 285 5724
+ 269 24226
+ 197 24227
+ 198 24228
+ 5698 24229
= 24230 1
+ 5572 24223
+ 200 24232
+ 5698 24228
+ 198 24234
= 24235 521
= 24234 1
+ 5572 24222
+ 198 24238
+ 5698 24227
+ 197 24240
= 24241 22713
= 24240 1
+ 5572 24221
+ 197 24244
+ 5698 24226
+ 269 24246
= 24247 1003
+ 5698 1035
+ 285 6327
= 24249 24250
spec 6337 269 6338
spec 24251 5667 24252
refl 24245
law 24254
subst 24248 24244 24171 24253 24255
spec 23595 24221 23596
subst 24243 24245 24172 24256 24257
refl 24239
law 24259
subst 24242 24238 24172 24258 24260
spec 23283 24222 23284
subst 24237 24239 24173 24261 24262
refl 24233
law 24264
subst 24236 24232 24173 24263 24265
spec 22838 24223 22839
subst 24231 24233 24174 24266 24267
+ 5667 23766
+ 5572 24269
+ 5724 23770
+ 5698 24271
= 24272 6327
= 24271 1
+ 269 5666
+ 197 24275
+ 198 24276
+ 200 24277
+ 5572 24278
+ 285 5723
+ 269 24280
+ 197 24281
+ 198 24282
+ 5698 24283
= 24284 1
+ 5572 24277
+ 200 24286
+ 5698 24282
+ 198 24288
= 24289 521
= 24288 1
+ 5572 24276
+ 198 24292
+ 5698 24281
+ 197 24294
= 24295 22713
= 24294 1
+ 5572 24275
+ 197 24298
+ 5698 24280
+ 269 24300
= 24301 1003
spec 24251 5666 24252
refl 24299
law 24304
subst 24302 24298 24221 24303 24305
spec 23595 24275 23596
subst 24297 24299 24222 24306 24307
refl 24293
law 24309
subst 24296 24292 24222 24308 24310
spec 23283 24276 23284
subst 24291 24293 24223 24311 24312
refl 24287
law 24314
subst 24290 24286 24223 24313 24315
spec 22838 24277 22839
subst 24285 24287 24224 24316 24317
+ 5666 23766
+ 5572 24319
+ 5723 23770
+ 5698 24321
= 24322 6327
= 24321 1
+ 269 5665
+ 197 24325
+ 198 24326
+ 200 24327
+ 5575 24328
+ 285 5722
+ 269 24330
+ 197 24331
+ 198 24332
+ 5700 24333
= 24334 1
+ 5575 24327
+ 200 24336
+ 5700 24332
+ 198 24338
= 24339 521
= 24338 1
+ 5575 24326
+ 198 24342
+ 5700 24331
+ 197 24344
= 24345 22713
= 24344 1
+ 5575 24325
+ 197 24348
+ 5700 24330
+ 269 24350
= 24351 1003
+ 5700 1035
+ 285 6453
= 24353 24354
spec 6462 269 6463
spec 24355 5665 24356
refl 24349
law 24358
subst 24352 24348 24275 24357 24359
+ 5700 1003
+ 269 6453
= 24361 24362
spec 6462 197 6463
spec 24363 24325 24364
subst 24347 24349 24276 24360 24365
refl 24343
law 24367
subst 24346 24342 24276 24366 24368
+ 5700 22713
+ 197 6453
= 24370 24371
spec 6462 198 6463
spec 24372 24326 24373
subst 24341 24343 24277 24369 24374
refl 24337
law 24376
subst 24340 24336 24277 24375 24377
spec 22880 24327 22881
subst 24335 24337 24278 24378 24379
+ 5665 23766
+ 5575 24381
+ 5722 23770
+ 5700 24383
= 24384 6453
= 24383 1
+ 269 5664
+ 197 24387
+ 198 24388
+ 200 24389
+ 5575 24390
+ 285 5721
+ 269 24392
+ 197 24393
+ 198 24394
+ 5700 24395
= 24396 1
+ 5575 24389
+ 200 24398
+ 5700 24394
+ 198 24400
= 24401 521
= 24400 1
+ 5575 24388
+ 198 24404
+ 5700 24393
+ 197 24406
= 24407 22713
= 24406 1
+ 5575 24387
+ 197 24410
+ 5700 24392
+ 269 24412
= 24413 1003
spec 24355 5664 24356
refl 24411
law 24416
subst 24414 24410 24325 24415 24417
spec 24363 24387 24364
subst 24409 24411 24326 24418 24419
refl 24405
law 24421
subst 24408 24404 24326 24420 24422
spec 24372 24388 24373
subst 24403 24405 24327 24423 24424
refl 24399
law 24426
subst 24402 24398 24327 24425 24427
spec 22880 24389 22881
subst 24397 24399 24328 24428 24429
+ 5664 23766
+ 5575 24431
+ 5721 23770
+ 5700 24433
= 24434 6453
= 24433 1
+ 269 5663
+ 197 24437
+ 198 24438
+ 200 24439
+ 5585 24440
+ 285 5720
+ 269 24442
+ 197 24443
+ 198 24444
+ 5702 24445
= 24446 1
+ 5585 24439
+ 200 24448
+ 5702 24444
+ 198 24450
= 24451 521
= 24450 1
+ 5585 24438
+ 198 24454
+ 5702 24443
+ 197 24456
= 24457 22713
= 24456 1
+ 5585 24437
+ 197 24460
+ 5702 24442
+ 269 24462
= 24463 1003
+ 5702 1035
+ 285 6614
= 24465 24466
spec 6623 269 6624
spec 24467 5663 24468
refl 24461
law 24470
subst 24464 24460 24387 24469 24471
+ 5702 1003
+ 269 6614
= 24473 24474
spec 6623 197 6624
spec 24475 24437 24476
subst 24459 24461 24388 24472 24477
refl 24455
law 24479
subst 24458 24454 24388 24478 24480
spec 23325 24438 23326
subst 24453 24455 24389 24481 24482
refl 24449
law 24484
subst 24452 24448 24389 24483 24485
spec 22922 24439 22923
subst 24447 24449 24390 24486 24487
+ 5663 23766
+ 5585 24489
+ 5720 23770
+ 5702 24491
= 24492 6614
= 24491 1
+ 269 5662
+ 197 24495
+ 198 24496
+ 200 24497
+ 5585 24498
+ 285 5719
+ 269 24500
+ 197 24501
+ 198 24502
+ 5702 24503
= 24504 1
+ 5585 24497
+ 200 24506
+ 5702 24502
+ 198 24508
= 24509 521
= 24508 1
+ 5585 24496
+ 198 24512
+ 5702 24501
+ 197 24514
= 24515 22713
= 24514 1
+ 5585 24495
+ 197 24518
+ 5702 24500
+ 269 24520
= 24521 1003
spec 24467 5662 24468
refl 24519
law 24524
subst 24522 24518 24437 24523 24525
spec 24475 24495 24476
subst 24517 24519 24438 24526 24527
refl 24513
law 24529
subst 24516 24512 24438 24528 24530
spec 23325 24496 23326
subst 24511 24513 24439 24531 24532
refl 24507
law 24534
subst 24510 24506 24439 24533 24535
spec 22922 24497 22923
subst 24505 24507 24440 24536 24537
+ 5662 23766
+ 5585 24539
+ 5719 23770
+ 5702 24541
= 24542 6614
= 24541 1
+ 269 5661
+ 197 24545
+ 198 24546
+ 200 24547
+ 5587 24548
+ 285 5718
+ 269 24550
+ 197 24551
+ 198 24552
+ 5603 24553
= 24554 1
+ 5587 24547
+ 200 24556
+ 5603 24552
+ 198 24558
= 24559 521
= 24558 1
+ 5587 24546
+ 198 24562
+ 5603 24551
+ 197 24564
= 24565 22713
= 24564 1
+ 5587 24545
+ 197 24568
+ 5603 24550
+ 269 24570
= 24571 1003
+ 5603 1035
+ 285 5833
= 24573 24574
spec 6865 269 6866
spec 24575 5661 24576
refl 24569
law 24578
subst 24572 24568 24495 24577 24579
+ 5603 1003
+ 269 5833
= 24581 24582
spec 6865 197 6866
spec 24583 24545 24584
subst 24567 24569 24496 24580 24585
refl 24563
law 24587
subst 24566 24562 24496 24586 24588
+ 5603 22713
+ 197 5833
= 24590 24591
spec 6865 198 6866
spec 24592 24546 24593
subst 24561 24563 24497 24589 24594
refl 24557
law 24596
subst 24560 24556 24497 24595 24597
+ 5603 521
+ 198 5833
= 24599 24600
spec 6865 200 6866
spec 24601 24547 24602
subst 24555 24557 24498 24598 24603
+ 5661 23766
+ 5587 24605
+ 5718 23770
+ 5603 24607
= 24608 5833
= 24607 1
+ 269 5660
+ 197 24611
+ 198 24612
+ 200 24613
+ 5587 24614
+ 285 5717
+ 269 24616
+ 197 24617
+ 198 24618
+ 5603 24619
= 24620 1
+ 5587 24613
+ 200 24622
+ 5603 24618
+ 198 24624
= 24625 521
= 24624 1
+ 5587 24612
+ 198 24628
+ 5603 24617
+ 197 24630
= 24631 22713
= 24630 1
+ 5587 24611
+ 197 24634
+ 5603 24616
+ 269 24636
= 24637 1003
spec 24575 5660 24576
refl 24635
law 24640
subst 24638 24634 24545 24639 24641
spec 24583 24611 24584
subst 24633 24635 24546 24642 24643
refl 24629
law 24645
subst 24632 24628 24546 24644 24646
spec 24592 24612 24593
subst 24627 24629 24547 24647 24648
refl 24623
law 24650
subst 24626 24622 24547 24649 24651
spec 24601 24613 24602
subst 24621 24623 24548 24652 24653
+ 5660 23766
+ 5587 24655
+ 5717 23770
+ 5603 24657
= 24658 5833
= 24657 1
+ 269 5659
+ 197 24661
+ 198 24662
+ 200 24663
+ 5589 24664
+ 285 5716
+ 269 24666
+ 197 24667
+ 198 24668
+ 5704 24669
= 24670 1
+ 5589 24663
+ 200 24672
+ 5704 24668
+ 198 24674
= 24675 521
= 24674 1
+ 5589 24662
+ 198 24678
+ 5704 24667
+ 197 24680
= 24681 22713
= 24680 1
+ 5589 24661
+ 197 24684
+ 5704 24666
+ 269 24686
= 24687 1003
+ 5704 1035
+ 285 7101
= 24689 24690
spec 7110 269 7111
spec 24691 5659 24692
refl 24685
law 24694
subst 24688 24684 24611 24693 24695
+ 5704 1003
+ 269 7101
= 24697 24698
spec 7110 197 7111
spec 24699 24661 24700
subst 24683 24685 24612 24696 24701
refl 24679
law 24703
subst 24682 24678 24612 24702 24704
spec 23367 24662 23368
subst 24677 24679 24613 24705 24706
refl 24673
law 24708
subst 24676 24672 24613 24707 24709
spec 22964 24663 22965
subst 24671 24673 24614 24710 24711
+ 5659 23766
+ 5589 24713
+ 5716 23770
+ 5704 24715
= 24716 7101
= 24715 1
+ 269 5658
+ 197 24719
+ 198 24720
+ 200 24721
+ 5589 24722
+ 285 5715
+ 269 24724
+ 197 24725
+ 198 24726
+ 5704 24727
= 24728 1
+ 5589 24721
+ 200 24730
+ 5704 24726
+ 198 24732
= 24733 521
= 24732 1
+ 5589 24720
+ 198 24736
+ 5704 24725
+ 197 24738
= 24739 22713
= 24738 1
+ 5589 24719
+ 197 24742
+ 5704 24724
+ 269 24744
= 24745 1003
spec 24691 5658 24692
refl 24743
law 24748
subst 24746 24742 24661 24747 24749
spec 24699 24719 24700
subst 24741 24743 24662 24750 24751
refl 24737
law 24753
subst 24740 24736 24662 24752 24754
spec 23367 24720 23368
subst 24735 24737 24663 24755 24756
refl 24731
law 24758
subst 24734 24730 24663 24757 24759
spec 22964 24721 22965
subst 24729 24731 24664 24760 24761
+ 5658 23766
+ 5589 24763
+ 5715 23770
+ 5704 24765
= 24766 7101
= 24765 1
+ 269 5657
+ 197 24769
+ 198 24770
+ 200 24771
+ 5591 24772
+ 285 5714
+ 269 24774
+ 197 24775
+ 198 24776
+ 5706 24777
= 24778 1
+ 5591 24771
+ 200 24780
+ 5706 24776
+ 198 24782
= 24783 521
= 24782 1
+ 5591 24770
+ 198 24786
+ 5706 24775
+ 197 24788
= 24789 22713
= 24788 1
+ 5591 24769
+ 197 24792
+ 5706 24774
+ 269 24794
= 24795 1003
+ 5706 1035
+ 285 6082
= 24797 24798
spec 7354 269 7355
spec 24799 5657 24800
refl 24793
law 24802
subst 24796 24792 24719 24801 24803
spec 23637 24769 23638
subst 24791 24793 24720 24804 24805
refl 24787
law 24807
subst 24790 24786 24720 24806 24808
spec 23409 24770 23410
subst 24785 24787 24721 24809 24810
refl 24781
law 24812
subst 24784 24780 24721 24811 24813
spec 23006 24771 23007
subst 24779 24781 24722 24814 24815
+ 5657 23766
+ 5591 24817
+ 5714 23770
+ 5706 24819
= 24820 6082
= 24819 1
+ 269 5656
+ 197 24823
+ 198 24824
+ 200 24825
+ 5591 24826
+ 285 5713
+ 269 24828
+ 197 24829
+ 198 24830
+ 5706 24831
= 24832 1
+ 5591 24825
+ 200 24834
+ 5706 24830
+ 198 24836
= 24837 521
= 24836 1
+ 5591 24824
+ 198 24840
+ 5706 24829
+ 197 24842
= 24843 22713
= 24842 1
+ 5591 24823
+ 197 24846
+ 5706 24828
+ 269 24848
= 24849 1003
spec 24799 5656 24800
refl 24847
law 24852
subst 24850 24846 24769 24851 24853
spec 23637 24823 23638
subst 24845 24847 24770 24854 24855
refl 24841
law 24857
subst 24844 24840 24770 24856 24858
spec 23409 24824 23410
subst 24839 24841 24771 24859 24860
refl 24835
law 24862
subst 24838 24834 24771 24861 24863
spec 23006 24825 23007
subst 24833 24835 24772 24864 24865
+ 5656 23766
+ 5591 24867
+ 5713 23770
+ 5706 24869
= 24870 6082
= 24869 1
+ 269 5655
+ 197 24873
+ 198 24874
+ 200 24875
+ 5601 24876
+ 285 5712
+ 269 24878
+ 197 24879
+ 198 24880
+ 5708 24881
= 24882 1
+ 5601 24875
+ 200 24884
+ 5708 24880
+ 198 24886
= 24887 521
= 24886 1
+ 5601 24874
+ 198 24890
+ 5708 24879
+ 197 24892
= 24893 22713
= 24892 1
+ 5601 24873
+ 197 24896
+ 5708 24878
+ 269 24898
= 24899 1003
+ 5708 1035
+ 285 7626
= 24901 24902
spec 7635 269 7636
spec 24903 5655 24904
refl 24897
law 24906
subst 24900 24896 24823 24905 24907
+ 5708 1003
+ 269 7626
= 24909 24910
spec 7635 197 7636
spec 24911 24873 24912
subst 24895 24897 24824 24908 24913
refl 24891
law 24915
subst 24894 24890 24824 24914 24916
+ 5708 22713
+ 197 7626
= 24918 24919
spec 7635 198 7636
spec 24920 24874 24921
subst 24889 24891 24825 24917 24922
refl 24885
law 24924
subst 24888 24884 24825 24923 24925
+ 5708 521
+ 198 7626
= 24927 24928
spec 7635 200 7636
spec 24929 24875 24930
subst 24883 24885 24826 24926 24931
+ 5655 23766
+ 5601 24933
+ 5712 23770
+ 5708 24935
= 24936 7626
= 24935 1
+ 269 5654
+ 197 24939
+ 198 24940
+ 200 24941
+ 5601 24942
+ 285 5711
+ 269 24944
+ 197 24945
+ 198 24946
+ 5708 24947
= 24948 1
+ 5601 24941
+ 200 24950
+ 5708 24946
+ 198 24952
= 24953 521
= 24952 1
+ 5601 24940
+ 198 24956
+ 5708 24945
+ 197 24958
= 24959 22713
= 24958 1
+ 5601 24939
+ 197 24962
+ 5708 24944
+ 269 24964
= 24965 1003
spec 24903 5654 24904
refl 24963
law 24968
subst 24966 24962 24873 24967 24969
spec 24911 24939 24912
subst 24961 24963 24874 24970 24971
refl 24957
law 24973
subst 24960 24956 24874 24972 24974
spec 24920 24940 24921
subst 24955 24957 24875 24975 24976
refl 24951
law 24978
subst 24954 24950 24875 24977 24979
spec 24929 24941 24930
subst 24949 24951 24876 24980 24981
+ 5654 23766
+ 5601 24983
+ 5711 23770
+ 5708 24985
= 24986 7626
= 24985 1
+ 269 5603
+ 197 24989
+ 198 24990
+ 200 24991
+ 5603 24992
+ 285 5710
+ 269 24994
+ 197 24995
+ 198 24996
+ 5710 24997
= 24998 1
+ 5603 24991
+ 200 25000
+ 5710 24996
+ 198 25002
= 25003 521
= 25002 1
+ 5603 24990
+ 198 25006
+ 5710 24995
+ 197 25008
= 25009 22713
= 25008 1
+ 5603 24989
+ 197 25012
+ 5710 24994
+ 269 25014
= 25015 1003
+ 5710 1035
+ 285 6862
= 25017 25018
spec 7999 269 8000
spec 25019 5603 25020
refl 25013
law 25022
subst 25016 25012 24939 25021 25023
spec 23679 24989 23680
subst 25011 25013 24940 25024 25025
refl 25007
law 25027
subst 25010 25006 24940 25026 25028
spec 23451 24990 23452
subst 25005 25007 24941 25029 25030
refl 25001
law 25032
subst 25004 25000 24941 25031 25033
spec 23048 24991 23049
subst 24999 25001 24942 25034 25035
+ 5603 23766
+ 5603 25037
+ 5710 23770
+ 5710 25039
= 25040 6862
= 25039 1
+ 5603 23765
+ 200 25043
+ 5710 23769
+ 198 25045
= 25046 521
= 25045 1
+ 5603 23764
+ 198 25049
+ 5710 23768
+ 197 25051
= 25052 22713
= 25051 1
+ 5603 269
+ 197 25055
+ 5710 285
+ 269 25057
= 25058 1003
spec 11917 269 11918
refl 25056
law 25061
subst 25059 25055 24989 25060 25062
spec 23679 269 23680
subst 25054 25056 24990 25063 25064
refl 25050
law 25066
subst 25053 25049 24990 25065 25067
spec 23451 23764 23452
subst 25048 25050 24991 25068 25069
refl 25044
law 25071
subst 25047 25043 24991 25070 25072
spec 23048 23765 23049
subst 25042 25044 24992 25073 25074
refl 25038
law 25076
subst 25041 25037 24992 25075 25077
spec 8234 23766 8240
subst 24988 25038 24993 25078 25079
subst 24988 24993 24942 25036 25080
refl 24984
law 25082
subst 24987 24983 24942 25081 25083
spec 8249 23766 8255
subst 24938 24984 24943 25084 25085
subst 24938 24943 24876 24982 25086
refl 24934
law 25088
subst 24937 24933 24876 25087 25089
spec 8264 23766 8265
subst 24872 24934 24877 25090 25091
subst 24872 24877 24826 24932 25092
refl 24868
law 25094
subst 24871 24867 24826 25093 25095
spec 8274 23766 8280
subst 24822 24868 24827 25096 25097
subst 24822 24827 24772 24866 25098
refl 24818
law 25100
subst 24821 24817 24772 25099 25101
spec 8289 23766 8290
subst 24768 24818 24773 25102 25103
subst 24768 24773 24722 24816 25104
refl 24764
law 25106
subst 24767 24763 24722 25105 25107
spec 8299 23766 8305
subst 24718 24764 24723 25108 25109
subst 24718 24723 24664 24762 25110
refl 24714
law 25112
subst 24717 24713 24664 25111 25113
spec 8314 23766 8315
subst 24660 24714 24665 25114 25115
subst 24660 24665 24614 24712 25116
refl 24656
law 25118
subst 24659 24655 24614 25117 25119
spec 8324 23766 8330
subst 24610 24656 24615 25120 25121
subst 24610 24615 24548 24654 25122
refl 24606
law 25124
subst 24609 24605 24548 25123 25125
spec 8339 23766 8340
subst 24544 24606 24549 25126 25127
subst 24544 24549 24498 24604 25128
refl 24540
law 25130
subst 24543 24539 24498 25129 25131
spec 8349 23766 8355
subst 24494 24540 24499 25132 25133
subst 24494 24499 24440 24538 25134
refl 24490
law 25136
subst 24493 24489 24440 25135 25137
spec 8364 23766 8365
subst 24436 24490 24441 25138 25139
subst 24436 24441 24390 24488 25140
refl 24432
law 25142
subst 24435 24431 24390 25141 25143
spec 8374 23766 8380
subst 24386 24432 24391 25144 25145
subst 24386 24391 24328 24430 25146
refl 24382
law 25148
subst 24385 24381 24328 25147 25149
spec 8389 23766 8390
subst 24324 24382 24329 25150 25151
subst 24324 24329 24278 24380 25152
refl 24320
law 25154
subst 24323 24319 24278 25153 25155
spec 8399 23766 8405
subst 24274 24320 24279 25156 25157
subst 24274 24279 24224 24318 25158
refl 24270
law 25160
subst 24273 24269 24224 25159 25161
spec 8414 23766 8415
subst 24220 24270 24225 25162 25163
subst 24220 24225 24174 24268 25164
refl 24216
law 25166
subst 24219 24215 24174 25165 25167
spec 8424 23766 8430
subst 24170 24216 24175 25168 25169
subst 24170 24175 24108 24214 25170
refl 24166
law 25172
subst 24169 24165 24108 25171 25173
spec 8439 23766 8440
subst 24104 24166 24109 25174 25175
subst 24104 24109 24058 24164 25176
refl 24100
law 25178
subst 24103 24099 24058 25177 25179
spec 8449 23766 8455
subst 24054 24100 24059 25180 25181
subst 24054 24059 23996 24098 25182
refl 24050
law 25184
subst 24053 24049 23996 25183 25185
spec 8464 23766 8465
subst 23992 24050 23997 25186 25187
subst 23992 23997 23946 24048 25188
refl 23988
law 25190
subst 23991 23987 23946 25189 25191
spec 8474 23766 8480
subst 23942 23988 23947 25192 25193
subst 23942 23947 23884 23986 25194
refl 23938
law 25196
subst 23941 23937 23884 25195 25197
spec 8489 23766 8490
subst 23880 23938 23885 25198 25199
subst 23880 23885 23834 23936 25200
refl 23876
law 25202
subst 23879 23875 23834 25201 25203
spec 8499 23766 8505
subst 23830 23876 23835 25204 25205
subst 23830 23835 23776 23874 25206
refl 23826
law 25208
subst 23829 23825 23776 25207 25209
spec 8514 23766 8515
subst 23772 23826 23777 25210 25211
subst 23772 23777 22697 23824 25212
+ 5676 272
+ 5733 5478
= 25215 8512
= 5478 1
+ 23765 200
+ 23769 198
= 25219 1
+ 200 23764
+ 198 25221
spec 22715 23764 22721
+ 23764 200
+ 198 25224
+ 23768 198
+ 197 25226
= 25227 22713
= 25226 1
+ 200 269
+ 197 25230
spec 22733 269 22738
+ 269 200
+ 197 25233
+ 285 198
+ 269 25235
= 25236 1003
= 1035 1757
spec 15 269 452
spec 25238 200 25239
refl 25234
law 25241
subst 25237 25233 25230 25240 25242
+ 23768 1
= 25244 1036
spec 1297 269 1298
spec 25245 200 25246
subst 25229 25234 25231 25243 25247
subst 25229 25231 25221 25232 25248
refl 25225
law 25250
subst 25228 25224 25221 25249 25251
+ 23769 1
+ 197 25244
= 25253 25254
spec 23196 23764 23197
spec 25255 200 25256
subst 25220 25225 25222 25252 25257
subst 25220 25222 23766 25223 25258
= 5478 748
= 4792 1
+ 23764 198
+ 23768 197
= 25263 1
+ 198 269
+ 197 25265
spec 23226 269 23227
+ 269 198
+ 197 25268
+ 285 197
+ 269 25270
= 25271 1003
spec 25238 198 25239
refl 25269
law 25274
subst 25272 25268 25265 25273 25275
spec 25245 198 25246
subst 25264 25269 25266 25276 25277
subst 25264 25266 23765 25267 25278
+ 1 197
= 4792 25280
spec 25238 197 25239
refl 271
law 25283
subst 25281 270 23764 25282 25284
subst 25261 25262 23765 25279 25285
refl 272
law 25287
subst 25260 271 23765 25286 25288
subst 25217 25218 23766 25259 25289
refl 25214
law 25291
subst 25216 272 23766 25290 25292
= 5503 5479
refl 5475
law 25295
subst 25294 5474 5676 15210 25296
subst 5504 25214 23767 25293 25297
subst 5504 23767 22697 25213 25298
subst 5504 22697 5511 23763 25299
subst 5504 5511 5476 22693 25300
mp 5477 5491 25301
intro 25302
intro 25303
intro 25304
intro 25305
gen 25306
gen 25307
gen 25308
gen 25309
gen 25310
gen 25311
gen 25312
gen 25313
gen 25314
gen 25315
gen 25316
gen 25317
mp 304 5463 25318
intro 25319
= 270 1
+ 198 197
= 23764 1
* 201 799
+ 200 25324
* 17 109
* 201 25326
+ 198 25327
= 25328 1
+ 799 799
+ 200 25330
* 201 4477
+ 198 25332
= 1 25333
= 25333 521
= 25332 1
* 547 25326
= 25337 1
* 51 25326
+ 25339 25339
= 25340 1
+ 25326 25339
+ 25326 1
= 25342 25343
spec 53 799 452
refl 896
law 25346
subst 25344 875 799 25345 25347
+ 1 25339
= 25340 25349
refl 893
law 25351
subst 25350 875 799 25345 25352
subst 25341 896 25330 25348 25353
spec 588 799 595
subst 25338 893 25330 25354 25355
* 547 66
* 547 4477
= 25358 563
= 833 2532
spec 63 17 452
spec 25360 5 25361
refl 25357
law 25363
subst 25359 66 799 25362 25364
* 1 4477
= 25332 25366
refl 202
law 25368
subst 25367 201 547 701 25369
subst 25336 25357 885 25365 25370
subst 25336 885 25330 25356 25371
refl 203
law 25373
subst 25335 202 25330 25372 25374
subst 25334 203 25331 25375 25374
= 25328 521
= 25327 1
* 1 25326
= 25327 25379
refl 25324
law 25381
subst 25380 201 547 701 25382
subst 25378 885 25330 25356 25383
refl 25325
law 25385
subst 25377 25324 25330 25384 25386
subst 25329 25331 203 25376 25387
+ 200 25327
= 23764 25389
imp 4454 25390
* 201 145
+ 200 25392
= 25268 25393
imp 115 25394
all 25395
spec 207 5 452
spec 25396 17 25397
spec 25391 1 25398
mp 103 452 452
mp 181 25399 25400
subst 25323 25325 203 25388 25401
= 1003 1736
spec 15 197 452
spec 25403 198 25404
subst 25321 25322 203 25402 25405
mp 204 452 25406
intro 25407
+ 200 25332
= 270 25409
imp 111 25410
= 125 5
* 201 472
+ 200 25413
= 25235 25414
imp 25412 25415
all 25416
spec 207 17 452
spec 25417 5 25418
spec 25411 1 25419
mp 102 25420 452
mp 204 452 25421
intro 25422
mp 103 25408 25423
intro 25424
dne 25425
intro 25426
gen 25427
gen 25428
gen 25429
mp 213 25320 25430
intro 25431
* 25 25
+ 197 25433
* 132 132
+ 269 25435
= 25436 1
* 17 25
* 201 25438
+ 200 25439
* 201 833
+ 198 25441
= 25442 25333
= 1 132
refl 25
law 25445
subst 25444 25 5 452 25446
subst 25443 5 25 25447 25374
+ 819 755
+ 819 25449
+ 200 25450
* 109 132
* 201 25452
+ 198 25453
= 1 25454
= 25454 521
= 25453 1
+ 819 197
* 547 25458
+ 4070 269
* 547 25460
= 25461 1
+ 25458 25458
+ 25460 25460
= 25464 1
+ 197 25458
+ 819 25466
+ 269 25460
+ 4070 25468
+ 4070 1
= 25469 25470
+ 269 25470
+ 4070 1003
= 25472 25473
spec 22736 819 22737
spec 25474 197 25475
refl 25467
law 25477
subst 25471 25466 25449 25476 25478
+ 25460 1
= 25480 25473
+ 4075 5
+ 25482 1
+ 4075 8
= 25483 25484
all 25485
spec 23 819 452
spec 25486 197 25487
spec 25481 25458 25488
subst 25465 25467 25450 25479 25489
* 51 25458
+ 25491 25491
* 51 25460
+ 25493 25493
= 25494 1
+ 25458 25491
+ 25460 25493
= 25497 25480
= 25493 1
* 51 819
+ 25500 1577
* 51 4070
+ 25502 1580
= 25503 1
+ 819 1577
+ 4070 1580
= 25506 25470
refl 25505
law 25508
subst 25507 1577 197 1649 25509
+ 1 1580
= 25503 25511
spec 53 819 452
refl 25501
law 25514
subst 25512 25500 819 25513 25515
subst 25504 25505 25458 25510 25516
* 51 25470
+ 25502 52
= 25518 25519
spec 1623 819 1624
spec 25520 197 25521
subst 25499 25501 25458 25517 25522
refl 25496
law 25524
subst 25498 25491 25458 25523 25525
+ 1 25493
= 25494 25527
refl 25492
law 25529
subst 25528 25491 25458 25523 25530
subst 25495 25496 25463 25526 25531
spec 588 25458 595
subst 25462 25492 25463 25532 25533
subst 25462 25463 25450 25490 25534
* 547 25438
* 547 25452
= 25537 563
= 25452 1
* 17 42
+ 5 109
* 109 25541
= 25542 1
+ 67 197
+ 145 269
= 25545 1736
spec 25360 1 25361
refl 25544
law 25548
subst 25546 67 819 25547 25549
spec 2479 1 2480
spec 835 17 25551
subst 25543 25544 25458 25550 25552
= 25452 833
+ 1 109
= 110 25555
spec 15 17 452
spec 25556 1 25557
refl 25438
law 25559
subst 25554 25 42 25558 25560
subst 25539 25540 25458 25553 25561
refl 25536
law 25563
subst 25538 25438 25458 25562 25564
* 1 25452
= 25453 25566
refl 25439
law 25568
subst 25567 201 547 701 25569
subst 25457 25536 25459 25565 25570
subst 25457 25459 25450 25535 25571
refl 25440
law 25573
subst 25456 25439 25450 25572 25574
subst 25455 25440 25451 25575 25574
+ 819 25458
+ 200 25577
+ 197 25578
+ 4070 25460
+ 198 25580
+ 269 25581
= 25582 1
+ 197 25577
+ 200 25584
+ 269 25580
+ 198 25586
= 25587 521
= 25586 1
spec 25474 25458 25475
subst 25589 25467 25450 25479 25590
refl 25585
law 25592
subst 25588 25584 25450 25591 25593
spec 22733 25577 22738
subst 25583 25585 25451 25594 25595
= 25436 1003
= 25435 1
* 42 42
* 25541 25541
= 25600 1
+ 200 819
+ 25602 25458
+ 198 4070
+ 25604 1
+ 198 25470
= 25605 25606
spec 735 819 736
spec 25607 25458 25608
* 1 42
+ 25610 25540
* 5 25541
+ 25612 25542
= 25613 1
+ 25602 25540
+ 25604 25542
= 25616 25605
refl 25615
law 25618
subst 25617 25540 25458 25553 25619
+ 1 25542
= 25613 25621
spec 531 17 533
refl 25611
law 25624
subst 25622 25610 25602 25623 25625
subst 25614 25615 25603 25620 25626
* 25541 1
+ 56 833
= 25628 25629
spec 77 1 452
spec 76 17 25631
spec 25630 42 25632
subst 25601 25611 25603 25627 25633
subst 25601 25603 25578 25609 25634
* 42 25
* 25541 132
= 25637 25628
refl 25636
law 25639
subst 25638 25 42 25558 25640
* 1 132
= 25435 25642
refl 25433
law 25644
subst 25643 25 42 25558 25645
subst 25598 25636 25599 25641 25646
subst 25598 25599 25578 25635 25647
refl 25434
law 25649
subst 25597 25433 25578 25648 25650
subst 25437 25579 25451 25596 25651
subst 25437 25451 25440 25576 25652
subst 25437 25440 203 25448 25653
= 25233 25436
= 1 17
refl 5
law 25657
subst 25656 5 25 25447 25658
subst 25655 25 5 25659 25650
subst 25321 25434 203 25654 25660
intro 25661
gen 25662
gen 25663
gen 25664
mp 208 25432 25665
intro 25666
spec 178 1 452
mp 172 25668 452
spec 356 1 452
+ 353 5
= 25671 1
= 1 109
= 1 130
refl 132
law 25675
subst 25674 132 17 452 25676
refl 17
law 25678
subst 25673 17 132 25677 25679
= 25671 125
subst 25656 5 173 452 25658
+ 51 25555
+ 109 173
+ 124 6
= 1 25685
= 25685 1
+ 109 371
+ 124 589
= 25689 1
+ 51 110
+ 51 2495
= 25692 371
spec 4253 1 4254
refl 25691
law 25695
subst 25693 110 25555 25694 25696
+ 124 371
+ 51 125
= 25698 25699
+ 222 8
+ 5 3211
= 25701 25702
all 25703
spec 34 109 452
spec 25704 51 25705
spec 25700 1 25706
subst 25690 25691 25683 25697 25707
= 25685 125
= 6 1
spec 15 1 452
spec 14 51 25711
+ 5 51
= 1 25713
= 25713 1
+ 1 0
s 25716
+ 5 0
s 25718
= 25719 173
add0 1
law 25721
refl 25717
law 25723
subst 25720 25716 1 25722 25724
addS 1 0
law 25726
subst 25715 25717 173 25725 25727
refl 4081
law 25729
subst 25714 4081 173 25728 25730
subst 25710 4081 371 25712 25731
refl 25684
law 25733
subst 25709 173 371 25732 25734
subst 25687 25688 25683 25708 25735
subst 25686 25684 25683 25736 25734
+ 4222 1
+ 4224 5
= 25739 1
+ 4224 1
= 25741 25699
spec 637 109 638
spec 25742 1 25743
subst 25740 25691 25683 25697 25744
= 25671 13
refl 344
law 25747
subst 25746 343 4222 4275 25748
subst 25672 25738 25683 25745 25749
subst 25672 25683 25684 25737 25750
subst 25681 173 5 25682 25751
subst 25672 132 17 25680 25752
mp 345 25670 25753
intro 25754
mp 358 452 25755
intro 25756
gen 25757
mp 176 25669 25758
intro 25759
dne 25760
mp 348 452 25761
intro 25762
= 109 1
= 109 110
subst 4557 1 0 452 4575
= 1 4259
+ 17 0
add0 17
law 25769
refl 25768
law 25771
subst 25767 25768 17 25770 25772
subst 25765 0 1 25766 25773
subst 25764 25 5 452 25774
mp 37 452 25775
intro 25776
dne 25777
mp 348 452 25778
intro 25779
mp 172 25763 25780
intro 25781
dne 25782
mp 348 452 25783
intro 25784
gen 25785
mp 104 452 25786
intro 25787
dne 25788
intro 25789
intro 25790
gen 25791
gen 25792
mp 196 25667 25793
intro 25794
imp 192 86
= 8 156
imp 25797 86
all 25798
imp 25799 86
imp 25796 25800
all 25801
imp 186 25802
all 25803
imp 94 86
= 8 0
imp 25806 86
all 25807
imp 25808 86
imp 25805 25809
all 25810
ind 186
spec 94 1 452
mp 94 452 25813
intro 25814
dne 25815
intro 25816
gen 25817
mp 25811 25812 25818
= 25 343
imp 25820 86
all 25821
imp 25822 86
= 8 353
imp 25824 86
all 25825
imp 25826 86
spec 163 1 452
spec 162 17 25828
imp 25412 86
all 25830
imp 25831 86
imp 25832 86
= 8 124
imp 25834 86
all 25835
imp 25836 86
imp 25833 25837
spec 25838 1 452
= 354 5
imp 25840 86
all 25841
imp 25842 86
= 354 6
imp 25844 86
all 25845
imp 25846 86
imp 25832 25847
spec 163 17 452
spec 25848 1 25849
mp 118 25850 452
subst 25843 173 5 25682 25851
mp 348 452 25852
intro 25853
mp 4459 25839 25854
mp 4564 25829 25855
subst 25827 173 5 25682 25856
mp 25823 452 25857
intro 25858
gen 25859
mp 176 25669 25860
intro 25861
dne 25862
mp 25800 452 25863
intro 25864
= 8 343
imp 25866 86
all 25867
imp 25868 86
spec 94 6 452
subst 25869 0 1 25766 25870
mp 25800 452 25871
intro 25872
mp 172 25865 25873
intro 25874
dne 25875
intro 25876
gen 25877
intro 25878
gen 25879
mp 25804 25819 25880
mp 187 25795 25881
intro 25882
= 173 0
imp 25884 86
= 6 173
imp 25886 86
all 25887
imp 25888 86
imp 25885 25889
imp 178 25890
all 25891
= 0 0
imp 25893 86
= 0 173
imp 25895 86
all 25896
imp 25897 86
imp 25894 25898
ind 178
refl 0
law 25901
mp 25893 452 25902
intro 25903
dne 25904
intro 25905
mp 25899 25900 25906
= 173 173
spec 25887 1 452
refl 173
law 25910
mp 25908 25909 25911
intro 25912
intro 25913
intro 25914
gen 25915
mp 25892 25907 25916
mp 179 25883 25917
intro 25918
nz 1
law 25920
+ 5 173
= 25922 25718
+ 1 6
= 25924 25716
= 6 0
imp 25925 25926
+ 1 156
= 25928 13
= 156 5
imp 25929 25930
all 25931
spec 46 173 452
spec 25932 0 25933
spec 25927 5 25934
+ 17 6
= 25936 1
+ 156 5
= 25938 1
= 1 25768
add0 5
law 25941
refl 25718
law 25943
subst 25940 25718 5 25942 25944
subst 25939 5 25718 25945 452
+ 51 13
= 1 25938
+ 51 17
+ 25949 5
= 25950 1
+ 51 18
= 25952 371
= 25 42
spec 15 5 452
spec 25954 1 25955
refl 635
law 25957
subst 25953 8 13 25956 25958
+ 25949 1
+ 51 25
= 25960 25961
spec 637 5 638
spec 25962 1 25963
subst 25951 635 25947 25959 25964
= 25938 13
= 156 1
spec 25954 51 25955
+ 17 51
= 1 25969
= 25969 1
s 25768
= 25972 173
refl 25719
law 25974
subst 25973 25718 5 25942 25975
addS 5 0
law 25977
subst 25971 25719 6 25976 25978
refl 25713
law 25980
subst 25970 25713 6 25979 25981
subst 25967 25713 589 25968 25982
refl 7
law 25984
subst 25966 6 589 25983 25985
subst 25939 634 25947 25965 25986
subst 25948 7 25947 25987 25985
+ 5 371
+ 17 589
= 25990 1
+ 17 371
= 25992 25961
+ 109 8
+ 5 110
= 25994 25995
all 25996
spec 34 5 452
spec 25997 51 25998
spec 25993 1 25999
subst 25991 635 25947 25959 26000
= 25936 25
refl 25922
law 26003
subst 26002 173 371 25732 26004
subst 25937 25989 25947 26001 26005
subst 25937 25947 7 25988 26006
subst 25937 7 25718 25946 26007
mp 25923 25935 26008
mp 25884 25921 26009
mp 86 452 26010
intro 26011
gen 26012
mp 167 452 26013
intro 26014
dne 26015
intro 26016
gen 26017
mp 170 25919 26018
intro 26019
= 344 156
imp 26021 86
all 26022
imp 26023 86
spec 26022 1 452
= 4394 173
= 4394 1
+ 51 42
s 25
= 1 4395
= 4395 1
+ 42 51
+ 25541 51
= 26033 1
+ 1 25949
= 25989 635
spec 34 1 452
spec 33 51 26037
spec 26036 17 26038
+ 1 25969
+ 5 4251
= 26041 8
spec 25556 51 25557
refl 26040
law 26044
subst 26042 25969 25949 26043 26045
+ 25541 1
= 26047 25995
spec 23 1 452
spec 22 17 26049
spec 26048 51 26050
subst 26034 26040 26035 26046 26051
subst 26034 26035 26028 26039 26052
s 42
= 1 26033
+ 42 0
s 26056
+ 25541 0
s 26058
= 26059 173
add0 42
law 26061
refl 26057
law 26063
subst 26060 26056 42 26062 26064
addS 42 0
law 26066
subst 26034 26057 26054 26065 26067
refl 26032
law 26069
subst 26055 26032 26054 26068 26070
= 4395 173
refl 26029
law 26073
subst 26072 25 42 25558 26074
subst 26031 26054 26032 26071 26075
subst 26031 26032 26028 26053 26076
subst 26030 26029 26028 26077 26074
+ 4222 5
= 26079 1
+ 51 132
= 26081 371
refl 25961
law 26083
subst 26082 25 42 25558 26084
= 25738 25691
spec 637 17 638
spec 26086 1 26087
subst 26080 25961 26028 26085 26088
= 4394 13
= 343 1
= 1 4251
= 4251 1
= 4260 173
refl 25972
law 26095
subst 26094 25768 17 25770 26096
addS 17 0
law 26098
subst 26093 25972 156 26097 26099
refl 25969
law 26101
subst 26092 25969 156 26100 26102
subst 26091 25969 25949 26043 26103
refl 157
law 26105
subst 26090 156 25949 26104 26106
subst 26027 25960 26028 26089 26107
subst 26027 26028 26029 26078 26108
subst 26026 25 5 25659 26109
mp 158 26025 26110
intro 26111
mp 26024 452 26112
intro 26113
gen 26114
mp 104 452 26115
intro 26116
dne 26117
intro 26118
gen 26119
gen 26120
mp 164 26020 26121
intro 26122
= 4163 143
imp 26124 86
all 26125
imp 26126 86
= 4175 4002
imp 26128 86
all 26129
imp 26130 86
+ 4070 2476
+ 4002 26132
= 26133 143
spec 26129 26132 452
+ 4075 61
+ 4022 26136
= 26137 2532
= 1 222
+ 219 17
= 1 26140
refl 2992
law 26142
subst 26141 2992 124 452 26143
refl 124
law 26145
subst 26139 124 2992 26144 26146
* 26140 5
+ 4075 26148
+ 4022 26149
* 26140 1
= 26150 26151
= 1 2495
refl 110
law 26154
subst 26153 110 17 452 26155
subst 25673 17 110 26156 25679
= 26150 1
* 109 222
+ 4070 26159
+ 3268 26160
+ 61 26161
* 2992 110
* 26140 2495
= 1 26164
= 26164 1
+ 5 222
* 26167 25555
+ 17 219
+ 5 124
* 26169 26170
= 26171 1
+ 61 4070
+ 3268 26159
+ 26173 26174
+ 799 4075
* 5 219
+ 26177 13617
+ 26176 26178
= 26179 1
+ 4070 26174
+ 61 26181
+ 4075 26178
+ 799 26183
= 26184 801
+ 26177 1
+ 4075 26186
+ 26177 4076
= 26187 26188
+ 26159 8
+ 26159 1
+ 5 26191
= 26190 26192
all 26193
spec 34 4070 452
spec 26194 3268 26195
spec 26189 26159 26196
refl 26182
law 26198
subst 26185 26181 26161 26197 26199
+ 26176 1
+ 799 4076
= 26201 26202
+ 25326 5
+ 26204 1
+ 25326 8
= 26205 26206
all 26207
spec 23 61 452
spec 26208 4070 26209
spec 26203 26174 26210
subst 26180 26182 26162 26200 26211
* 5 25555
* 222 25555
+ 26213 26214
* 17 26170
* 219 26170
+ 26216 26217
= 26218 1
+ 26173 26214
+ 26176 26217
= 26221 26201
= 26217 1
+ 2973 4002
+ 3216 4022
= 26225 1
+ 3268 4002
+ 26177 4022
= 26228 26186
spec 13710 109 13711
refl 26227
law 26231
subst 26229 4002 26159 26230 26232
+ 1 4022
= 26225 26234
spec 13710 1 13711
refl 26224
law 26237
subst 26235 2973 3268 26236 26238
subst 26226 26227 26174 26233 26239
spec 3309 1 3310
spec 3219 109 26241
subst 26223 26224 26174 26240 26242
refl 26220
law 26244
subst 26222 26214 26174 26243 26245
+ 1 26217
= 26218 26247
= 26216 1
+ 56 4070
+ 66 4075
= 26251 4077
refl 26250
law 26253
subst 26252 56 61 822 26254
spec 69 109 838
subst 26249 26250 26173 26255 26256
refl 26215
law 26258
subst 26248 26213 26173 26257 26259
subst 26219 26220 26175 26246 26260
* 26169 1
+ 67 3217
= 26262 26263
* 132 1
+ 833 56
= 26265 26266
all 26267
spec 77 5 452
spec 26268 222 26269
spec 26264 25555 26270
subst 26172 26215 26175 26261 26271
subst 26172 26175 26162 26212 26272
* 26167 110
* 26169 2495
= 26275 26262
refl 26274
law 26277
subst 26276 110 25555 25694 26278
* 1 2495
= 26164 26280
+ 1 219
= 3300 26282
spec 15 222 452
spec 26283 5 26284
refl 26163
law 26286
subst 26281 2992 26167 26285 26287
subst 26166 26274 26168 26279 26288
subst 26166 26168 26162 26273 26289
subst 26165 26163 26162 26290 26287
+ 3268 4070
+ 61 26292
+ 26159 26293
+ 26177 4075
+ 799 26295
+ 13617 26296
= 26297 1
+ 26159 26292
+ 61 26299
+ 13617 26295
+ 799 26301
= 26302 801
= 26301 1
+ 26159 4070
+ 3268 26305
+ 13617 4075
+ 26177 26307
= 26308 26186
+ 13617 1
+ 1 13617
= 26310 26311
spec 15 26159 452
spec 26312 4070 26313
refl 26306
law 26315
subst 26309 26305 26160 26314 26316
+ 13617 26186
+ 26177 26310
= 26318 26319
+ 13619 8
+ 13619 1
+ 5 26322
= 26321 26323
all 26324
spec 34 26159 452
spec 26325 3268 26326
spec 26320 4070 26327
subst 26304 26306 26161 26317 26328
refl 26300
law 26330
subst 26303 26299 26161 26329 26331
+ 13617 801
+ 799 26310
= 26333 26334
spec 26325 61 26326
spec 26335 26292 26336
subst 26298 26300 26162 26332 26337
+ 4070 2993
+ 26159 26339
+ 13617 26149
= 26341 26310
= 26149 1
+ 61 3268
+ 4070 26344
+ 799 26177
+ 4075 26346
= 26347 1
+ 4070 3268
+ 61 26349
+ 4075 26177
+ 799 26351
= 26352 801
spec 4078 3268 4079
refl 26350
law 26355
subst 26353 26349 26292 26354 26356
+ 4075 801
= 26358 26202
spec 26194 61 26195
spec 26359 3268 26360
subst 26348 26350 26293 26357 26361
= 26149 4076
= 26148 1
* 26167 1
* 26169 5
= 26366 1
+ 56 2973
+ 66 3216
= 26369 1
+ 61 2973
+ 799 3216
= 26372 801
refl 26371
law 26374
subst 26373 2973 3268 26236 26375
+ 1 3216
= 26369 26377
refl 26368
law 26379
subst 26378 56 61 822 26380
subst 26370 26371 26344 26376 26381
spec 26264 1 26270
subst 26367 26368 26344 26382 26383
= 26148 61
refl 2993
law 26386
subst 26385 2992 26167 26285 26387
subst 26364 26365 26344 26384 26388
refl 26339
law 26390
subst 26363 2993 26344 26389 26391
subst 26343 26345 26293 26362 26392
refl 26340
law 26394
subst 26342 26339 26293 26393 26395
+ 1 26149
= 26150 26397
+ 4002 26339
refl 26399
law 26400
subst 26398 4002 26159 26230 26401
subst 26158 26340 26294 26396 26402
subst 26158 26294 26162 26338 26403
subst 26158 26162 26163 26291 26404
subst 26152 110 17 26157 26405
subst 26138 2992 124 26147 26406
mp 26134 26135 26407
intro 26408
mp 26131 452 26409
intro 26410
gen 26411
mp 113 452 26412
intro 26413
dne 26414
mp 26127 452 26415
intro 26416
gen 26417
mp 128 452 26418
intro 26419
dne 26420
intro 26421
intro 26422
gen 26423
gen 26424
gen 26425
gen 26426
mp 155 26123 26427
intro 26428
+ 4361 1
= 26430 130
imp 26431 86
all 26432
imp 26433 86
+ 4380 1
= 26435 4361
imp 26436 86
all 26437
imp 26438 86
+ 4361 8
= 26440 130
spec 26437 8 452
+ 4380 18
= 26443 25555
+ 26140 1
= 26443 26445
= 26443 1
+ 109 222
+ 5 26448
+ 1 26449
+ 2992 110
+ 26140 2495
= 1 26452
= 26452 1
+ 26167 25555
+ 26169 26170
= 26456 1
+ 1 26448
+ 5 26458
spec 25997 1 25998
spec 32 26448 26460
+ 222 25555
+ 5 26462
+ 219 26170
+ 17 26464
= 26465 25
= 26464 1
+ 1 4361
+ 5 4380
= 26469 8
spec 26283 109 26284
refl 26468
law 26472
subst 26470 4361 26448 26471 26473
+ 219 8
+ 5 3300
= 26475 26476
+ 215 8
+ 215 1
+ 5 26479
= 26478 26480
all 26481
spec 34 222 452
spec 26482 1 26483
spec 26477 109 26484
subst 26467 26468 26458 26474 26485
refl 26463
law 26487
subst 26466 26462 26458 26486 26488
+ 26169 1
+ 17 3300
= 26490 26491
+ 132 1
= 26493 25994
all 26494
spec 23 5 452
spec 26495 222 26496
spec 26492 25555 26497
subst 26457 26463 26459 26489 26498
subst 26457 26459 26450 26461 26499
+ 26167 110
+ 26169 2495
= 26502 26490
refl 26501
law 26504
subst 26503 110 25555 25694 26505
+ 1 2495
= 26452 26507
refl 26451
law 26509
subst 26508 2992 26167 26285 26510
subst 26454 26501 26455 26506 26511
subst 26454 26455 26450 26500 26512
subst 26453 26451 26450 26513 26510
+ 26448 13
+ 124 219
+ 5 17
+ 26516 26517
= 26518 1
+ 1 26167
+ 109 26520
+ 5 26169
+ 124 26522
= 26523 1
+ 109 26167
+ 1 26525
+ 124 26169
+ 5 26527
= 26528 8
+ 124 25
+ 17 125
= 26530 26531
spec 25704 5 25705
spec 26532 222 26533
refl 26526
law 26535
subst 26529 26525 26449 26534 26536
+ 124 8
+ 5 125
= 26538 26539
spec 25704 1 25705
spec 26540 26167 26541
subst 26524 26526 26450 26537 26542
+ 222 13
+ 109 26544
+ 219 26517
+ 124 26546
= 26547 125
= 26546 1
+ 1 2992
+ 5 26140
= 26551 8
refl 26550
law 26553
subst 26552 2992 26167 26285 26554
spec 26477 5 26484
subst 26549 26550 26520 26555 26556
refl 26545
law 26558
subst 26548 26544 26520 26557 26559
+ 26516 1
+ 124 3300
= 26561 26562
+ 2992 1
= 26564 25701
all 26565
spec 23 109 452
spec 26566 222 26567
spec 26563 13 26568
subst 26519 26545 26521 26560 26569
subst 26519 26521 26450 26543 26570
+ 26448 8
+ 26516 18
= 26573 26561
refl 26572
law 26575
subst 26574 8 13 25956 26576
+ 1 18
= 26443 26578
refl 26440
law 26580
subst 26579 4361 26448 26471 26581
subst 26447 26572 26515 26577 26582
subst 26447 26515 26450 26571 26583
subst 26447 26450 26451 26514 26584
subst 26446 110 17 26157 26585
subst 26444 2992 124 26147 26586
mp 26441 26442 26587
intro 26588
mp 26439 452 26589
intro 26590
gen 26591
mp 113 452 26592
intro 26593
dne 26594
mp 26434 452 26595
intro 26596
gen 26597
mp 128 452 26598
intro 26599
dne 26600
intro 26601
intro 26602
gen 26603
gen 26604
gen 26605
gen 26606
mp 142 26429 26607
intro 26608
= 125 17
imp 26610 86
all 26611
imp 26612 86
= 26538 17
spec 4527 8 452
+ 222 18
= 26616 1
= 26616 13
= 1 124
+ 222 17
= 1 26620
refl 2495
law 26622
subst 26621 2495 109 452 26623
refl 109
law 26625
subst 26619 109 2495 26624 26626
+ 1 26170
+ 2495 1
+ 26620 5
= 1 26630
= 26630 1
+ 26170 1
+ 17 222
+ 26634 5
= 26635 1
+ 5 4252
spec 32 124 26460
+ 17 2992
= 26639 25
+ 1 222
= 3211 26641
spec 15 124 452
spec 26642 1 26643
refl 26539
law 26645
subst 26640 125 4252 26644 26646
+ 26634 1
+ 17 3211
= 26648 26649
spec 26495 124 26496
spec 26650 1 26651
subst 26636 26539 26637 26647 26652
subst 26636 26637 26628 26638 26653
= 26630 13
spec 26642 5 26643
refl 26629
law 26657
subst 26655 2495 26170 26656 26658
subst 26632 26633 26628 26654 26659
subst 26631 26629 26628 26660 26658
+ 124 13
+ 222 26517
= 26663 1
+ 5 26620
= 26665 8
refl 26507
law 26667
subst 26666 2495 26170 26656 26668
all 26477
spec 34 124 452
spec 26670 1 26671
spec 25703 5 26672
subst 26664 26507 26628 26669 26673
= 26616 3211
refl 26538
law 26676
subst 26675 8 13 25956 26677
subst 26617 26662 26628 26674 26678
subst 26617 26628 26629 26661 26679
subst 26618 2495 109 26627 26680
subst 26617 110 17 26157 26681
mp 26614 26615 26682
intro 26683
mp 4529 452 26684
intro 26685
gen 26686
mp 113 452 26687
intro 26688
dne 26689
mp 26613 452 26690
intro 26691
gen 26692
mp 113 452 26693
intro 26694
dne 26695
intro 26696
intro 26697
gen 26698
gen 26699
gen 26700
mp 123 26609 26701
intro 26702
= 25718 1
spec 103 0 452
= 25768 1
subst 26706 5 1 452 25942
mp 26704 26705 26707
intro 26708
intro 26709
gen 26710
gen 26711
mp 108 26703 26712
intro 26713
= 4081 173
spec 97 51 452
= 1 6
subst 26717 173 371 25732 25911
subst 25715 371 173 26718 25712
mp 26715 26716 26719
intro 26720
gen 26721
mp 100 26714 26722
intro 26723
spec 92 1 452
spec 3 1 452
mp 3 26725 26726
intro 26727
gen 26728
mp 95 26724 26729
intro 26730
= 25716 1
spec 87 0 452
mp 26732 26733 25722
intro 26734
gen 26735
mp 90 26731 26736
intro 26737
* 66 173
* 5 173
* 17 26740
= 26739 26741
imp 81 26742
all 26743
* 56 0
* 1 0
* 5 26746
= 26745 26747
ind 81
* 66 0
= 26750 1
= 0 1
* 5 0
* 17 0
= 26754 67
= 1 26753
mul0 1
law 26757
refl 26746
law 26759
subst 26756 26746 0 26758 26760
refl 26753
law 26762
subst 26755 0 26746 26761 26763
= 1 26754
mul0 5
law 26766
subst 26765 26753 0 26767 26763
subst 26752 26753 26747 26764 26768
mul0 56
law 26770
subst 26751 0 26747 26769 26771
mp 26748 26749 26772
* 4477 6
= 26774 1
+ 79 66
* 4477 5
+ 26777 4477
= 26778 1
+ 80 66
* 109 66
+ 26781 4477
= 26782 1
+ 56 5
* 17 26784
+ 66 17
* 109 26786
= 26787 833
* 17 6
= 1 26789
mulS 5 1
law 26791
refl 26740
law 26793
subst 26790 26740 26784 26792 26794
refl 26785
law 26796
subst 26788 26784 26740 26795 26797
= 1 26787
* 109 4472
+ 26781 833
= 26800 26801
spec 2479 56 2480
spec 26802 5 26803
subst 26799 26785 26780 26804 26797
subst 26783 26785 26741 26798 26805
+ 1 4477
= 26778 26807
refl 26776
law 26809
subst 26808 79 80 452 26810
subst 26779 26780 26741 26806 26811
mulS 66 1
law 26813
subst 26775 26776 26741 26812 26814
intro 26815
gen 26816
mp 26744 26773 26817
gen 26818
gen 26819
mp 84 26738 26820
intro 26821
+ 109 17
* 26823 5
= 26824 1
* 1 18
* 5 26823
= 26827 1
+ 819 61
+ 4070 799
= 26830 1
+ 67 61
+ 145 799
+ 145 1
= 26833 26834
spec 63 1 452
spec 62 5 26836
refl 26832
law 26838
subst 26835 61 56 26837 26839
+ 1 799
= 26830 26841
spec 62 17 26836
refl 26829
law 26844
subst 26842 819 67 26843 26845
subst 26831 26832 74 26840 26846
* 5 110
+ 4070 56
= 26848 26849
spec 70 17 532
spec 26850 5 26851
subst 26828 26829 74 26847 26852
* 26823 1
* 1 26823
= 26854 26855
spec 63 18 452
spec 26856 1 26857
subst 26825 26826 74 26853 26858
gen 26859
gen 26860
gen 26861
mp 78 26822 26862
intro 26863
* 17 25922
* 17 173
+ 66 26866
= 26865 26867
imp 69 26868
all 26869
* 5 25716
+ 56 26753
= 26871 26872
ind 69
* 17 25718
= 26875 1
= 66 1
+ 56 0
+ 66 0
= 26879 4472
refl 26878
law 26881
subst 26880 0 26753 26768 26882
= 1 26879
add0 56
law 26885
subst 26884 26878 56 26886 26882
subst 26877 26878 26872 26883 26887
= 26875 67
refl 26871
law 26890
subst 26889 25716 1 25722 26891
subst 26876 56 26872 26888 26892
mp 26873 26874 26893
* 109 25936
= 26895 1
* 17 9
s 18
* 109 26898
= 26899 1
+ 65 17
* 109 18
+ 26902 109
= 26903 1
+ 68 17
+ 4477 145
+ 26906 109
= 26907 1
+ 67 17
+ 66 26909
+ 145 109
+ 4477 26911
= 26912 4482
* 109 6
= 1 26914
mulS 17 1
law 26916
refl 26866
law 26918
subst 26915 26866 26909 26917 26919
refl 26910
law 26921
subst 26913 26909 26866 26920 26922
+ 26906 1
+ 4477 26834
= 26924 26925
* 124 109
+ 26927 5
+ 26928 1
+ 26927 8
= 26929 26930
all 26931
spec 23 66 452
spec 26932 67 26933
spec 26926 17 26934
subst 26908 26910 26867 26923 26935
= 26903 25555
refl 26901
law 26938
subst 26937 65 68 452 26939
subst 26904 26905 26867 26936 26940
mulS 17 8
law 26942
subst 26900 26901 26867 26941 26943
= 26895 833
addS 5 1
law 26946
refl 26865
law 26948
subst 26945 25922 9 26947 26949
subst 26896 26897 26867 26944 26950
intro 26951
gen 26952
mp 26870 26894 26953
gen 26954
gen 26955
mp 72 26864 26956
intro 26957
* 173 5
= 26740 26959
imp 62 26960
all 26961
= 26746 48
ind 62
= 26753 1
* 0 5
= 1 26966
spec 49 1 452
refl 48
law 26969
subst 26967 48 0 26968 26970
subst 26965 0 48 26971 26758
mp 26963 26964 26972
= 26789 1
= 26786 1
+ 61 5
* 6 17
= 1 26977
spec 59 1 452
spec 58 5 26979
refl 26959
law 26981
subst 26978 26959 26976 26980 26982
= 26786 42
refl 26784
law 26985
subst 26984 56 61 452 26986
subst 26975 26976 26959 26983 26987
subst 26974 26784 26959 26988 26792
intro 26989
gen 26990
mp 26962 26973 26991
gen 26992
mp 64 26958 26993
intro 26994
* 6 173
+ 26740 173
= 26996 26997
imp 58 26998
all 26999
* 173 0
+ 26746 0
= 27001 27002
ind 58
* 6 0
= 27005 1
+ 26753 0
= 1 27007
add0 26746
law 27009
refl 27002
law 27011
subst 27008 27002 26746 27010 27012
subst 26752 26746 27002 27013 26761
mul0 173
law 27015
subst 27006 0 27002 27014 27016
mp 27003 27004 27017
* 156 6
= 27019 1
+ 55 6
* 156 5
+ 27022 156
= 27023 1
+ 57 6
+ 66 5
+ 27026 156
= 27027 1
+ 57 5
s 27029
+ 27026 17
s 27031
= 27032 1
+ 26784 1
s 27034
+ 26786 5
s 27036
= 27037 1
+ 26784 173
+ 26786 6
= 27040 25924
refl 27039
law 27042
subst 27041 26784 26740 26795 27043
= 1 27040
addS 26784 1
law 27046
subst 27045 27039 27035 27047 27043
subst 27038 27039 26997 27044 27048
= 27032 173
+ 27026 1
+ 4472 5
= 27051 27052
+ 4477 5
+ 27054 1
+ 4482 5
= 27055 27056
all 27057
spec 29 56 452
spec 27058 1 27059
spec 27053 5 27060
refl 27030
law 27062
subst 27050 27029 27034 27061 27063
subst 27033 27035 26997 27049 27064
addS 57 5
law 27066
subst 27028 27030 26997 27065 27067
= 27023 25928
refl 27021
law 27070
subst 27069 55 57 452 27071
subst 27024 27025 26997 27068 27072
mulS 6 1
law 27074
subst 27020 27021 26997 27073 27075
intro 27076
gen 27077
mp 27000 27018 27078
gen 27079
mp 60 26995 27080
intro 27081
* 51 173
= 27083 173
imp 53 27084
all 27085
* 51 0
= 27087 0
ind 53
mul0 51
law 27090
mp 27088 27089 27091
* 51 6
= 27093 1
+ 52 51
+ 555 51
= 27096 1
+ 52 0
s 27098
+ 555 0
s 27100
= 27101 1
s 52
s 555
= 27104 173
refl 27103
law 27106
subst 27105 52 1 452 27107
= 27101 173
add0 52
law 27110
refl 27099
law 27112
subst 27109 27098 52 27111 27113
subst 27102 27103 173 27108 27114
addS 52 0
law 27116
subst 27097 27099 173 27115 27117
mulS 51 1
law 27119
subst 27094 27095 173 27118 27120
intro 27121
gen 27122
mp 27086 27092 27123
mp 54 27082 27124
intro 27125
* 0 173
= 27127 0
imp 49 27128
all 27129
* 0 0
= 27131 0
ind 49
mul0 0
law 27134
mp 27132 27133 27135
* 0 6
= 27137 1
+ 48 0
+ 26966 0
= 27140 1
add0 48
law 27142
subst 27141 48 0 452 27143
mulS 0 1
law 27145
subst 27138 27139 0 27144 27146
intro 27147
gen 27148
mp 27130 27136 27149
mp 50 27126 27150
intro 27151
= 110 25
= 109 17
imp 27153 27154
= 125 8
= 124 5
imp 27156 27157
all 27158
spec 40 17 452
spec 27159 5 27160
spec 27155 1 27161
= 132 1
= 25541 1
spec 14 5 25711
subst 27164 13 8 27165 452
subst 27163 42 8 27166 25558
mp 36 27162 27167
intro 27168
gen 27169
gen 27170
gen 27171
mp 47 27152 27172
intro 27173
+ 17 173
= 27175 25922
imp 27176 37
imp 38 27177
all 27178
= 25718 25716
imp 27180 101
ind 38
subst 26706 25716 1 25722 452
subst 4570 25718 1 27183 25945
intro 27184
mp 27181 27182 27185
= 26029 9
inj 25 8
law 27188
+ 109 6
= 27190 1
subst 27191 25922 9 26947 452
= 1 27190
addS 17 1
law 27194
refl 27175
law 27196
subst 27193 27175 26029 27195 27197
subst 26031 27175 9 27192 27198
mp 27187 27189 27199
mp 36 452 27200
intro 27201
intro 27202
gen 27203
mp 27179 27186 27204
gen 27205
gen 27206
mp 41 27174 27207
intro 27208
+ 109 18
= 27210 1
+ 26823 5
= 27212 1
+ 26517 1
+ 17 109
+ 27215 1
+ 17 110
= 27216 27217
spec 26495 17 26496
spec 27218 1 27219
= 27212 13
spec 25556 5 25557
refl 19
law 27223
subst 27221 18 26517 27222 27224
subst 27213 27214 31 27220 27225
= 1 27212
+ 26823 1
+ 109 25
= 27228 27229
= 26629 26538
all 27231
spec 23 17 452
spec 27232 5 27233
spec 27230 1 27234
subst 27227 19 20 27235 27224
subst 27211 19 31 27226 27236
gen 27237
gen 27238
gen 27239
mp 35 27209 27240
intro 27241
+ 17 13
+ 132 17
= 1 27244
spec 27232 1 27233
spec 26494 5 27246
refl 26
law 27248
subst 27245 26 27243 27247 27249
= 27210 110
refl 20
law 27252
subst 27251 8 13 25956 27253
subst 27211 27243 26 27250 27254
subst 27213 20 26 27255 27235
gen 27256
gen 27257
gen 27258
mp 30 27242 27259
intro 27260
+ 18 173
+ 17 25922
= 27262 27263
imp 21 27264
all 27265
+ 8 0
+ 5 25716
= 27267 27268
ind 21
+ 18 0
= 27271 1
= 18 25
= 1 25718
refl 25716
law 27275
subst 27274 25716 1 25722 27276
refl 8
law 27278
subst 27273 1 25716 27277 27279
add0 8
law 27281
subst 27272 8 27268 27280 27282
mp 27269 27270 27283
+ 26823 6
= 27285 1
s 19
s 27212
= 27288 1
s 20
s 27210
= 27291 1
+ 17 9
+ 109 26898
= 27294 110
= 1 25936
subst 27296 25922 9 26947 26004
refl 27293
law 27298
subst 27295 9 25922 27297 27299
= 1 27294
addS 17 8
law 27302
subst 27301 27293 27290 27303 27299
subst 27292 27293 27263 27300 27304
= 27288 173
refl 27287
law 27307
subst 27306 19 20 452 27308
subst 27289 27290 27263 27305 27309
addS 18 1
law 27311
subst 27286 27287 27263 27310 27312
intro 27313
gen 27314
mp 27266 27284 27315
gen 27316
gen 27317
mp 24 27261 27318
intro 27319
+ 173 5
= 25922 27321
imp 14 27322
all 27323
= 25716 2
ind 14
+ 0 5
= 1 27327
refl 2
law 27329
subst 27328 2 1 26726 27330
subst 26704 1 2 27331 25722
mp 27325 27326 27332
= 26898 1
s 13
+ 6 17
= 1 27336
spec 11 1 452
spec 10 5 27338
refl 27321
law 27340
subst 27337 27321 27335 27339 27341
= 26898 173
refl 9
law 27344
subst 27343 8 13 452 27345
subst 27334 27335 27321 27342 27346
subst 25937 9 27321 27347 26947
intro 27348
gen 27349
mp 27324 27333 27350
gen 27351
mp 16 27320 27352
intro 27353
+ 6 173
s 25922
= 27355 27356
imp 10 27357
all 27358
+ 173 0
= 27360 25717
ind 10
+ 6 0
= 27363 1
subst 25886 1 25716 27277 25911
add0 173
law 27366
subst 27364 173 25717 27365 27367
mp 27361 27362 27368
+ 156 6
= 27370 1
s 7
s 25938
= 27373 1
s 9
s 26898
= 27376 173
refl 27375
law 27378
subst 27377 9 25922 27297 27379
= 27373 173
refl 27372
law 27382
subst 27381 7 9 452 27383
subst 27374 27375 27356 27380 27384
addS 6 1
law 27386
subst 27371 27372 27356 27385 27387
intro 27388
gen 27389
mp 27359 27369 27390
gen 27391
mp 12 27354 27392
intro 27393
+ 0 173
= 27395 173
imp 3 27396
all 27397
+ 0 0
= 27399 0
ind 3
add0 0
law 27402
mp 27400 27401 27403
+ 0 6
= 27405 1
s 2
s 27327
= 27408 173
refl 27407
law 27410
subst 27409 2 1 452 27411
addS 0 1
law 27413
subst 27406 27407 173 27412 27414
intro 27415
gen 27416
mp 27398 27404 27417
mp 4 27394 27418"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * n4) + n8) = (((n1 * n5) + (n2 * n6)) + (n3 * n7))) → False) → (((((n1 * n5) + (n2 * n6)) + (n3 * n7)) + n8) = (n0 * n4))) → ((((((((n0 * n5) + (n1 * n4)) + (n2 * n7)) + n9) = (n3 * n6)) → False) → (((n3 * n6) + n9) = (((n0 * n5) + (n1 * n4)) + (n2 * n7)))) → ((((((((n0 * n6) + (n2 * n4)) + (n3 * n5)) + n10) = (n1 * n7)) → False) → (((n1 * n7) + n10) = (((n0 * n6) + (n2 * n4)) + (n3 * n5)))) → ((((((((n0 * n7) + (n1 * n6)) + (n3 * n4)) + n11) = (n2 * n5)) → False) → (((n2 * n5) + n11) = (((n0 * n7) + (n1 * n6)) + (n3 * n4)))) → (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = (n4 * n5)) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n3)) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n5) → False)) → False)))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * n4) + n8) = (((n1 * n5) + (n2 * n6)) + (n3 * n7))) → False) → (((((n1 * n5) + (n2 * n6)) + (n3 * n7)) + n8) = (n0 * n4))) → ((((((((n0 * n5) + (n1 * n4)) + (n2 * n7)) + n9) = (n3 * n6)) → False) → (((n3 * n6) + n9) = (((n0 * n5) + (n1 * n4)) + (n2 * n7)))) → ((((((((n0 * n6) + (n2 * n4)) + (n3 * n5)) + n10) = (n1 * n7)) → False) → (((n1 * n7) + n10) = (((n0 * n6) + (n2 * n4)) + (n3 * n5)))) → ((((((((n0 * n7) + (n1 * n6)) + (n3 * n4)) + n11) = (n2 * n5)) → False) → (((n2 * n5) + n11) = (((n0 * n7) + (n1 * n6)) + (n3 * n4)))) → (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = (n4 * n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n3)) + n6) = n5)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n5))))))))))))))) :=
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
