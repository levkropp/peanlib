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
v n1
* 3 4
+ 5 2
= 0 6
v n0
* 4 8
= 9 1
+ 0 4
* 3 11
s 12
+ 13 8
v n5
= 14 15
bot
imp 16 17
all 18
imp 19 17
v n4
+ 21 0
v n6
* 23 4
+ 22 24
v n3
* 23 8
+ 26 27
= 25 28
imp 29 17
all 30
imp 31 17
imp 32 17
all 33
imp 34 17
imp 35 17
imp 20 36
imp 37 17
imp 38 17
imp 10 39
imp 40 17
imp 41 17
all 42
imp 43 17
imp 44 17
all 45
imp 46 17
imp 7 47
all 48
all 49
all 50
* 15 4
+ 22 52
* 15 8
+ 26 54
= 53 55
imp 56 17
all 57
imp 58 17
imp 59 17
all 60
imp 61 17
* 21 21
+ 63 52
+ 26 0
* 65 65
+ 66 54
= 64 67
imp 68 17
all 69
imp 70 17
imp 71 17
all 72
imp 73 17
imp 62 74
imp 10 75
all 76
all 77
all 78
all 79
+ 4 8
= 81 1
* 21 8
= 83 26
imp 84 17
all 85
imp 86 17
imp 62 87
imp 82 88
all 89
all 90
all 91
all 92
v n14
= 94 1
imp 95 17
v n11
* 97 97
v n10
* 99 99
+ 98 100
v n9
* 102 102
+ 101 103
v n8
* 105 105
+ 104 106
v n13
* 94 108
= 107 109
v n7
+ 111 23
* 112 112
+ 15 21
* 114 114
+ 113 115
+ 116 66
* 81 81
+ 117 118
v n12
* 94 120
= 119 121
* 111 23
= 123 1
* 15 21
= 125 1
* 26 0
= 127 1
+ 108 105
v n16
* 130 4
+ 129 131
* 130 8
+ 102 133
= 132 134
imp 135 17
all 136
imp 137 17
imp 138 17
all 139
imp 140 17
+ 120 23
+ 142 131
+ 111 133
= 143 144
imp 145 17
all 146
imp 147 17
imp 148 17
all 149
imp 150 17
+ 97 21
+ 152 131
+ 15 133
= 153 154
imp 155 17
all 156
imp 157 17
imp 158 17
all 159
imp 160 17
+ 99 0
+ 162 131
+ 26 133
= 163 164
imp 165 17
all 166
imp 167 17
imp 168 17
all 169
imp 170 17
* 26 26
* 0 0
+ 172 173
* 4 4
+ 174 175
* 8 8
+ 176 177
v n17
* 130 179
= 178 180
imp 181 17
all 182
imp 183 17
imp 184 17
all 185
imp 186 17
imp 187 17
all 188
imp 189 17
imp 190 17
all 191
imp 192 17
imp 171 193
imp 161 194
imp 151 195
imp 141 196
imp 10 197
imp 128 198
imp 126 199
imp 124 200
imp 122 201
imp 110 202
imp 96 203
all 204
all 205
all 206
all 207
all 208
all 209
all 210
all 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
imp 219 17
imp 93 220
imp 221 17
imp 222 17
imp 80 223
imp 224 17
imp 225 17
imp 51 226
imp 227 17
* 97 111
+ 229 26
* 99 23
* 102 15
+ 231 232
* 105 21
+ 233 234
= 230 235
imp 236 17
+ 235 26
= 238 229
imp 237 239
* 97 23
* 99 111
+ 241 242
* 102 21
+ 243 244
+ 245 0
* 105 15
= 246 247
imp 248 17
+ 247 0
= 250 245
imp 249 251
* 97 15
* 102 111
+ 253 254
* 105 23
+ 255 256
+ 257 4
* 99 21
= 258 259
imp 260 17
+ 259 4
= 262 257
imp 261 263
* 97 21
* 99 15
+ 265 266
* 105 111
+ 267 268
+ 269 8
* 102 23
= 270 271
imp 272 17
+ 271 8
= 274 269
imp 273 275
* 111 111
* 23 23
+ 277 278
* 15 15
+ 279 280
+ 281 63
* 107 282
= 178 283
imp 276 284
imp 264 285
imp 252 286
imp 240 287
all 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
all 297
all 298
all 299
imp 284 17
all 301
imp 302 17
imp 303 17
all 304
imp 305 17
imp 306 17
all 307
imp 308 17
imp 309 17
all 310
imp 311 17
all 312
all 313
all 314
all 315
all 316
all 317
all 318
all 319
+ 280 63
+ 321 172
+ 322 173
= 323 9
* 3 23
s 325
+ 326 8
= 327 4
imp 328 17
all 329
imp 330 17
* 3 15
s 332
+ 333 8
= 334 4
imp 335 17
all 336
imp 337 17
* 3 21
s 339
+ 340 8
= 341 4
imp 342 17
all 343
imp 344 17
* 3 26
s 346
+ 347 8
= 348 4
imp 349 17
all 350
imp 351 17
s 0
+ 353 8
= 354 4
imp 355 17
all 356
imp 357 17
imp 352 358
imp 345 359
imp 338 360
imp 331 361
imp 324 362
all 363
all 364
all 365
all 366
all 367
all 368
imp 369 17
imp 320 370
imp 371 17
imp 372 17
imp 300 373
imp 374 17
+ 3 8
= 376 23
imp 377 17
all 378
imp 379 17
= 9 111
imp 381 17
all 382
imp 383 17
= 8 2
imp 385 17
= 8 23
imp 386 387
imp 384 388
all 389
imp 390 17
imp 380 391
imp 392 17
= 376 15
imp 394 17
all 395
imp 396 17
s 15
+ 398 8
= 399 23
imp 400 17
all 401
imp 402 17
* 3 8
+ 404 2
= 15 405
imp 406 17
all 407
imp 408 17
* 21 15
= 178 410
+ 2 8
= 412 4
imp 413 17
all 414
imp 415 17
s 4
+ 417 8
= 418 23
imp 419 17
all 420
imp 421 17
* 21 99
= 178 423
imp 424 17
all 425
imp 426 17
imp 427 17
all 428
imp 429 17
imp 430 17
all 431
imp 432 17
imp 433 17
all 434
imp 435 17
imp 436 17
imp 422 437
imp 438 17
imp 439 17
imp 416 440
imp 441 17
imp 442 17
all 443
imp 444 17
imp 411 445
imp 409 446
imp 403 447
imp 397 448
imp 393 449
all 450
all 451
all 452
all 453
all 454
all 455
imp 375 456
imp 228 457"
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
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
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
* 124 17
+ 130 1
* 109 5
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
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 154 5
imp 168 86
all 169
imp 170 86
imp 101 86
imp 171 172
all 173
all 174
= 1 0
imp 176 86
s 1
= 5 178
imp 179 86
all 180
imp 181 86
imp 177 182
all 183
imp 105 86
= 8 17
imp 186 86
all 187
imp 188 86
imp 185 189
all 190
all 191
imp 172 171
imp 105 193
all 194
all 195
imp 189 101
imp 105 197
all 198
all 199
= 8 0
imp 201 176
all 202
all 203
* 17 178
* 5 178
= 205 206
imp 207 37
imp 114 208
all 209
all 210
all 211
all 208
all 213
all 214
imp 201 86
all 216
imp 217 86
imp 218 176
all 219
* 109 1
= 221 17
imp 222 86
all 223
imp 224 86
= 221 18
imp 226 86
all 227
imp 228 86
= 221 5
imp 230 86
all 231
imp 232 86
imp 229 233
imp 225 234
all 235
all 236
all 237
imp 229 225
imp 233 239
all 240
all 241
all 242
+ 17 132
+ 0 221
= 244 245
imp 246 86
all 247
imp 248 86
imp 249 86
all 250
imp 251 86
= 67 5
imp 253 86
all 254
imp 255 86
imp 252 256
all 257
all 258
v n5
* 260 5
+ 124 261
* 260 1
+ 109 263
= 262 264
imp 265 86
all 266
imp 267 86
imp 268 86
all 269
imp 270 86
+ 109 261
+ 17 263
= 272 273
imp 274 86
all 275
imp 276 86
imp 277 86
all 278
imp 279 86
= 262 273
imp 281 86
all 282
imp 283 86
imp 284 86
all 285
imp 286 86
imp 280 287
imp 271 288
all 289
all 290
all 291
all 292
* 124 5
+ 109 294
* 124 1
+ 17 296
= 295 297
imp 298 86
all 299
imp 300 86
imp 301 86
all 302
imp 303 86
+ 17 294
+ 109 296
= 305 306
imp 307 86
all 308
imp 309 86
imp 310 86
all 311
imp 312 86
imp 304 313
all 314
all 315
all 316
+ 124 17
+ 318 261
+ 109 17
+ 320 263
= 319 321
imp 322 86
all 323
imp 324 86
imp 325 86
all 326
imp 327 86
imp 271 328
all 329
all 330
all 331
all 332
+ 17 124
+ 334 261
+ 17 109
+ 336 263
= 335 337
imp 338 86
all 339
imp 340 86
imp 341 86
all 342
imp 343 86
imp 271 344
all 345
all 346
all 347
all 348
v n6
* 350 5
+ 260 351
* 350 1
+ 124 353
= 352 354
imp 355 86
all 356
imp 357 86
imp 358 86
all 359
imp 360 86
+ 109 351
+ 17 353
= 362 363
imp 364 86
all 365
imp 366 86
imp 367 86
all 368
imp 369 86
+ 260 109
+ 371 351
+ 318 353
= 372 373
imp 374 86
all 375
imp 376 86
imp 377 86
all 378
imp 379 86
imp 370 380
imp 361 381
all 382
all 383
all 384
all 385
all 386
imp 256 252
all 388
all 389
* 5 5
= 8 391
imp 392 86
all 393
imp 394 86
all 395
* 109 109
* 17 17
+ 397 398
+ 399 391
* 1 1
+ 400 401
= 402 0
= 109 0
= 17 0
= 5 0
imp 406 177
imp 407 86
imp 408 86
imp 405 409
imp 410 86
imp 411 86
imp 404 412
imp 413 86
imp 403 414
all 415
all 416
all 417
all 418
s 51
+ 420 1
= 421 260
imp 422 86
all 423
imp 424 86
= 56 350
imp 426 86
all 427
imp 428 86
= 1 51
imp 430 86
= 1 260
imp 431 432
imp 429 433
all 434
imp 435 86
imp 425 436
imp 437 86
= 421 350
imp 439 86
all 440
imp 441 86
s 350
+ 443 1
= 444 260
imp 445 86
all 446
imp 447 86
* 260 124
= 402 449
= 353 124
imp 451 86
all 452
imp 453 86
= 353 109
imp 455 86
all 456
imp 457 86
= 353 17
imp 459 86
all 460
imp 461 86
= 353 5
imp 463 86
all 464
imp 465 86
imp 466 86
imp 462 467
imp 458 468
imp 454 469
imp 450 470
imp 448 471
imp 442 472
imp 438 473
all 474
all 475
all 476
all 477
all 478
all 479
* 420 1
+ 481 51
= 260 482
imp 483 86
all 484
hyp
+ 51 1
= 487 5
imp 488 86
all 489
imp 490 86
v n7
= 7 492
imp 493 86
all 494
imp 495 86
v n11
* 124 497
= 402 498
imp 499 86
all 500
imp 501 86
imp 502 86
all 503
imp 504 86
imp 505 86
all 506
imp 507 86
imp 508 86
all 509
imp 510 86
imp 511 86
imp 496 512
imp 513 86
imp 514 86
imp 491 515
imp 516 86
imp 517 86
all 518
imp 519 86
= 260 0
imp 521 86
* 420 18
s 523
+ 524 1
v n8
= 525 526
imp 527 86
all 528
imp 529 86
+ 526 17
v n9
* 532 5
+ 531 533
* 532 1
+ 109 535
= 534 536
imp 537 86
all 538
imp 539 86
imp 540 86
all 541
imp 542 86
imp 543 86
imp 530 544
imp 545 86
imp 546 86
imp 85 547
imp 548 86
imp 549 86
all 550
imp 551 86
imp 552 86
all 553
* 420 5
+ 555 51
= 350 556
= 525 532
imp 558 86
all 559
imp 560 86
v n10
* 562 5
+ 318 563
* 562 1
+ 109 565
= 564 566
imp 567 86
all 568
imp 569 86
imp 570 86
all 571
imp 572 86
imp 573 86
imp 561 574
imp 575 86
imp 576 86
imp 85 577
imp 578 86
imp 579 86
all 580
imp 581 86
imp 582 86
all 583
imp 584 86
imp 557 585
= 492 556
= 525 562
imp 588 86
all 589
imp 590 86
* 497 5
+ 318 592
* 497 1
+ 109 594
= 593 595
imp 596 86
all 597
imp 598 86
imp 599 86
all 600
imp 601 86
imp 602 86
imp 591 603
imp 604 86
imp 605 86
imp 85 606
imp 607 86
imp 608 86
all 609
imp 610 86
imp 611 86
all 612
imp 613 86
imp 587 614
all 615
= 17 556
= 525 260
imp 618 86
all 619
imp 620 86
+ 318 351
+ 109 353
= 622 623
imp 624 86
all 625
imp 626 86
imp 627 86
all 628
imp 629 86
imp 630 86
imp 621 631
imp 632 86
imp 633 86
imp 85 634
imp 635 86
imp 636 86
all 637
imp 638 86
imp 639 86
all 640
imp 641 86
imp 617 642
all 643
all 644
all 645
= 319 264
imp 647 86
all 648
imp 649 86
imp 650 86
all 651
imp 652 86
* 124 124
+ 654 261
* 320 320
+ 656 263
= 655 657
imp 658 86
all 659
imp 660 86
imp 661 86
all 662
imp 663 86
imp 653 664
imp 85 665
all 666
all 667
all 668
all 669
= 296 109
imp 671 86
all 672
imp 673 86
imp 653 674
imp 201 675
all 676
all 677
all 678
all 679
v n14
= 681 0
imp 682 86
* 497 497
* 562 562
+ 684 685
* 532 532
+ 686 687
* 526 526
+ 688 689
v n13
* 681 691
= 690 692
+ 492 350
* 694 694
+ 260 124
* 696 696
+ 695 697
+ 698 656
* 8 8
+ 699 700
v n12
* 681 702
= 701 703
* 492 350
= 705 0
= 449 0
* 109 17
= 708 0
+ 691 526
v n16
* 711 5
+ 710 712
* 711 1
+ 532 714
= 713 715
imp 716 86
all 717
imp 718 86
imp 719 86
all 720
imp 721 86
+ 702 350
+ 723 712
+ 492 714
= 724 725
imp 726 86
all 727
imp 728 86
imp 729 86
all 730
imp 731 86
+ 497 124
+ 733 712
+ 260 714
= 734 735
imp 736 86
all 737
imp 738 86
imp 739 86
all 740
imp 741 86
+ 562 17
+ 743 712
+ 109 714
= 744 745
imp 746 86
all 747
imp 748 86
imp 749 86
all 750
imp 751 86
v n17
* 711 753
= 402 754
imp 755 86
all 756
imp 757 86
imp 758 86
all 759
imp 760 86
imp 761 86
all 762
imp 763 86
imp 764 86
all 765
imp 766 86
imp 752 767
imp 742 768
imp 732 769
imp 722 770
imp 85 771
imp 709 772
imp 707 773
imp 706 774
imp 704 775
imp 693 776
imp 683 777
all 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
all 788
all 789
all 790
all 791
all 792
imp 793 86
imp 680 794
imp 795 86
imp 796 86
imp 670 797
imp 798 86
imp 799 86
imp 646 800
mp 646 486 486
intro 802
intro 803
mp 801 486 804
intro 805
dne 806
spec 645 260 807
spec 616 1 808
spec 586 124 809
mp 483 810 486
= 7 526
imp 812 86
all 813
imp 814 86
* 124 702
= 402 816
imp 817 86
all 818
imp 819 86
imp 820 86
all 821
imp 822 86
imp 823 86
all 824
imp 825 86
imp 826 86
all 827
imp 828 86
imp 829 86
imp 815 830
imp 831 86
imp 832 86
imp 491 833
imp 834 86
imp 835 86
all 836
imp 837 86
= 7 532
imp 839 86
all 840
imp 841 86
* 124 691
= 402 843
imp 844 86
all 845
imp 846 86
imp 847 86
all 848
imp 849 86
imp 850 86
all 851
imp 852 86
imp 853 86
all 854
imp 855 86
imp 856 86
imp 842 857
imp 858 86
imp 859 86
imp 491 860
imp 861 86
imp 862 86
all 863
imp 864 86
+ 532 17
+ 866 592
= 867 595
imp 868 86
all 869
imp 870 86
imp 871 86
all 872
imp 873 86
imp 874 86
imp 591 875
imp 876 86
imp 877 86
imp 85 878
imp 879 86
imp 880 86
all 881
imp 882 86
imp 883 86
all 884
* 420 17
+ 886 51
= 492 887
* 420 109
+ 889 51
= 526 890
= 525 497
imp 892 86
all 893
imp 894 86
* 702 5
+ 318 896
* 702 1
+ 109 898
= 897 899
imp 900 86
all 901
imp 902 86
imp 903 86
all 904
imp 905 86
imp 906 86
imp 895 907
imp 908 86
imp 909 86
imp 85 910
imp 911 86
imp 912 86
all 913
imp 914 86
imp 915 86
all 916
imp 917 86
imp 891 918
= 532 556
= 525 702
imp 921 86
all 922
imp 923 86
* 691 5
+ 318 925
* 691 1
+ 109 927
= 926 928
imp 929 86
all 930
imp 931 86
imp 932 86
all 933
imp 934 86
imp 935 86
imp 924 936
imp 937 86
imp 938 86
imp 85 939
imp 940 86
imp 941 86
all 942
imp 943 86
imp 944 86
all 945
imp 946 86
imp 920 947
all 948
spec 645 492 807
spec 949 17 950
spec 919 260 951
mp 888 952 486
= 7 562
imp 954 86
all 955
imp 956 86
* 124 681
= 402 958
imp 959 86
all 960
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
imp 957 972
imp 973 86
imp 974 86
imp 491 975
imp 976 86
imp 977 86
all 978
imp 979 86
= 7 497
imp 981 86
all 982
imp 983 86
v n15
* 124 985
= 402 986
imp 987 86
all 988
imp 989 86
imp 990 86
all 991
imp 992 86
imp 993 86
all 994
imp 995 86
imp 996 86
all 997
imp 998 86
imp 999 86
imp 984 1000
imp 1001 86
imp 1002 86
imp 491 1003
imp 1004 86
imp 1005 86
all 1006
imp 1007 86
+ 743 925
= 1009 928
imp 1010 86
all 1011
imp 1012 86
imp 1013 86
all 1014
imp 1015 86
imp 1016 86
imp 924 1017
imp 1018 86
imp 1019 86
imp 85 1020
imp 1021 86
imp 1022 86
all 1023
imp 1024 86
imp 1025 86
all 1026
* 420 124
+ 1028 51
= 532 1029
* 420 260
+ 1031 51
= 562 1032
= 525 691
imp 1034 86
all 1035
imp 1036 86
* 681 5
+ 318 1038
* 681 1
+ 109 1040
= 1039 1041
imp 1042 86
all 1043
imp 1044 86
imp 1045 86
all 1046
imp 1047 86
imp 1048 86
imp 1037 1049
imp 1050 86
imp 1051 86
imp 85 1052
imp 1053 86
imp 1054 86
all 1055
imp 1056 86
imp 1057 86
all 1058
imp 1059 86
imp 1033 1060
= 497 556
= 525 681
imp 1063 86
all 1064
imp 1065 86
* 985 5
+ 318 1067
* 985 1
+ 109 1069
= 1068 1070
imp 1071 86
all 1072
imp 1073 86
imp 1074 86
all 1075
imp 1076 86
imp 1077 86
imp 1066 1078
imp 1079 86
imp 1080 86
imp 85 1081
imp 1082 86
imp 1083 86
all 1084
imp 1085 86
imp 1086 86
all 1087
imp 1088 86
imp 1062 1089
all 1090
spec 645 532 807
spec 1091 124 1092
spec 1061 350 1093
mp 1030 1094 486
= 7 702
imp 1096 86
all 1097
imp 1098 86
* 124 711
= 402 1100
imp 1101 86
all 1102
imp 1103 86
imp 1104 86
all 1105
imp 1106 86
imp 1107 86
all 1108
imp 1109 86
imp 1110 86
all 1111
imp 1112 86
imp 1113 86
imp 1099 1114
imp 1115 86
imp 1116 86
imp 491 1117
imp 1118 86
imp 1119 86
all 1120
imp 1121 86
= 7 691
imp 1123 86
all 1124
imp 1125 86
* 124 753
= 402 1127
imp 1128 86
all 1129
imp 1130 86
imp 1131 86
all 1132
imp 1133 86
imp 1134 86
all 1135
imp 1136 86
imp 1137 86
all 1138
imp 1139 86
imp 1140 86
imp 1126 1141
imp 1142 86
imp 1143 86
imp 491 1144
imp 1145 86
imp 1146 86
all 1147
imp 1148 86
+ 497 17
+ 1150 1067
= 1151 1070
imp 1152 86
all 1153
imp 1154 86
imp 1155 86
all 1156
imp 1157 86
imp 1158 86
imp 1066 1159
imp 1160 86
imp 1161 86
imp 85 1162
imp 1163 86
imp 1164 86
all 1165
imp 1166 86
imp 1167 86
all 1168
* 420 350
+ 1170 51
= 497 1171
* 420 492
+ 1173 51
= 702 1174
= 525 985
imp 1176 86
all 1177
imp 1178 86
+ 318 712
= 1180 745
imp 1181 86
all 1182
imp 1183 86
imp 1184 86
all 1185
imp 1186 86
imp 1187 86
imp 1179 1188
imp 1189 86
imp 1190 86
imp 85 1191
imp 1192 86
imp 1193 86
all 1194
imp 1195 86
imp 1196 86
all 1197
imp 1198 86
imp 1175 1199
= 691 556
= 525 711
imp 1202 86
all 1203
imp 1204 86
* 753 5
+ 318 1206
* 753 1
+ 109 1208
= 1207 1209
imp 1210 86
all 1211
imp 1212 86
imp 1213 86
all 1214
imp 1215 86
imp 1216 86
imp 1205 1217
imp 1218 86
imp 1219 86
imp 85 1220
imp 1221 86
imp 1222 86
all 1223
imp 1224 86
imp 1225 86
all 1226
imp 1227 86
imp 1201 1228
all 1229
spec 645 497 807
spec 1230 350 1231
spec 1200 492 1232
mp 1172 1233 486
= 7 681
imp 1235 86
all 1236
imp 1237 86
v n18
* 124 1239
= 402 1240
imp 1241 86
all 1242
imp 1243 86
imp 1244 86
all 1245
imp 1246 86
imp 1247 86
all 1248
imp 1249 86
imp 1250 86
all 1251
imp 1252 86
imp 1253 86
imp 1238 1254
imp 1255 86
imp 1256 86
imp 491 1257
imp 1258 86
imp 1259 86
all 1260
imp 1261 86
= 7 985
imp 1263 86
all 1264
imp 1265 86
v n19
* 124 1267
= 402 1268
imp 1269 86
all 1270
imp 1271 86
imp 1272 86
all 1273
imp 1274 86
imp 1275 86
all 1276
imp 1277 86
imp 1278 86
all 1279
imp 1280 86
imp 1281 86
imp 1266 1282
imp 1283 86
imp 1284 86
imp 491 1285
imp 1286 86
imp 1287 86
all 1288
imp 1289 86
+ 526 492
* 1291 1291
+ 350 260
* 1293 1293
+ 1292 1294
+ 124 109
* 1296 1296
+ 1295 1297
* 18 18
+ 1298 1299
= 1040 1300
imp 1301 86
all 1302
+ 532 526
* 1304 1304
+ 1305 695
+ 1306 697
+ 1307 656
+ 1308 1067
+ 0 1069
= 1309 1310
imp 1311 86
all 1312
imp 1313 86
imp 1314 86
all 1315
imp 1316 86
+ 17 712
+ 0 714
= 1318 1319
imp 1320 86
all 1321
imp 1322 86
imp 1323 86
all 1324
imp 1325 86
= 1069 5
imp 1327 86
all 1328
imp 1329 86
imp 1326 1330
spec 258 691 486
spec 1331 701 1332
* 681 681
* 691 691
+ 1334 1335
* 702 702
+ 1336 1337
+ 1338 684
+ 1339 1067
= 1340 1310
imp 1341 86
all 1342
imp 1343 86
imp 1344 86
all 1345
imp 1346 86
+ 1339 1069
= 1309 1348
imp 1349 86
all 1350
imp 1351 86
imp 1352 86
all 1353
imp 1354 86
+ 562 532
* 1356 1356
+ 1357 1292
+ 1358 1294
+ 1359 1297
+ 1360 712
* 985 985
+ 1362 1334
+ 1363 1335
+ 1364 1337
+ 1365 714
= 1361 1366
imp 1367 86
all 1368
imp 1369 86
imp 1370 86
all 1371
imp 1372 86
+ 1365 712
+ 17 714
= 1374 1375
imp 1376 86
all 1377
imp 1378 86
imp 1379 86
all 1380
imp 1381 86
= 1361 1375
imp 1383 86
all 1384
imp 1385 86
imp 1386 86
all 1387
imp 1388 86
imp 1382 1389
imp 1373 1390
+ 497 562
* 1392 1392
+ 1393 1305
+ 1394 695
+ 1395 697
+ 1396 1206
= 1397 1209
imp 1398 86
all 1399
imp 1400 86
imp 1401 86
all 1402
imp 1403 86
+ 109 1206
+ 17 1208
= 1405 1406
imp 1407 86
all 1408
imp 1409 86
imp 1410 86
all 1411
imp 1412 86
= 1397 1406
imp 1414 86
all 1415
imp 1416 86
imp 1417 86
all 1418
imp 1419 86
imp 1413 1420
imp 1404 1421
all 1422
+ 1337 684
+ 1424 685
+ 1425 687
* 1239 5
+ 124 1427
* 1239 1
+ 109 1429
= 1428 1430
imp 1431 86
all 1432
imp 1433 86
imp 1434 86
all 1435
imp 1436 86
+ 109 1427
+ 17 1429
= 1438 1439
imp 1440 86
all 1441
imp 1442 86
imp 1443 86
all 1444
imp 1445 86
= 1428 1439
imp 1447 86
all 1448
imp 1449 86
imp 1450 86
all 1451
imp 1452 86
imp 1446 1453
imp 1437 1454
all 1455
all 1456
spec 292 691 486
spec 1457 701 1458
spec 1423 1426 1459
spec 1391 0 1460
+ 1308 1069
= 1340 1462
imp 1463 86
all 1464
imp 1465 86
imp 1466 86
all 1467
imp 1468 86
= 1318 1366
imp 1470 86
all 1471
imp 1472 86
imp 1473 86
all 1474
imp 1475 86
imp 1382 1476
+ 17 1206
= 1478 1209
imp 1479 86
all 1480
imp 1481 86
imp 1482 86
all 1483
imp 1484 86
imp 1413 1485
all 1486
spec 316 691 486
spec 1487 1426 1488
spec 1477 701 1489
+ 684 1067
+ 656 1069
= 1491 1492
imp 1493 86
all 1494
imp 1495 86
imp 1496 86
all 1497
imp 1498 86
+ 1338 1067
+ 1307 1069
= 1500 1501
imp 1502 86
all 1503
imp 1504 86
imp 1505 86
all 1506
imp 1507 86
+ 1364 712
+ 1359 714
= 1509 1510
imp 1511 86
all 1512
imp 1513 86
imp 1514 86
all 1515
imp 1516 86
+ 1337 712
= 1518 1375
imp 1519 86
all 1520
imp 1521 86
imp 1522 86
all 1523
imp 1524 86
+ 1359 17
+ 1526 714
= 1374 1527
imp 1528 86
all 1529
imp 1530 86
imp 1531 86
all 1532
imp 1533 86
imp 1525 1534
imp 1517 1535
* 711 711
+ 1537 1362
+ 1538 1334
+ 1539 1206
+ 1395 1208
= 1540 1541
imp 1542 86
all 1543
imp 1544 86
imp 1545 86
all 1546
imp 1547 86
+ 1539 109
+ 1549 1206
+ 1395 17
+ 1551 1208
= 1550 1552
imp 1553 86
all 1554
imp 1555 86
imp 1556 86
all 1557
imp 1558 86
imp 1413 1559
imp 1548 1560
all 1561
* 753 753
+ 1563 1537
+ 1564 1362
+ 1565 1427
+ 124 1429
= 1566 1567
imp 1568 86
all 1569
imp 1570 86
imp 1571 86
all 1572
imp 1573 86
+ 1565 109
+ 1575 1427
+ 318 1429
= 1576 1577
imp 1578 86
all 1579
imp 1580 86
imp 1581 86
all 1582
imp 1583 86
imp 1446 1584
imp 1574 1585
all 1586
all 1587
* 1267 5
+ 260 1589
* 1267 1
+ 124 1591
= 1590 1592
imp 1593 86
all 1594
imp 1595 86
imp 1596 86
all 1597
imp 1598 86
+ 109 1589
+ 17 1591
= 1600 1601
imp 1602 86
all 1603
imp 1604 86
imp 1605 86
all 1606
imp 1607 86
+ 371 1589
+ 318 1591
= 1609 1610
imp 1611 86
all 1612
imp 1613 86
imp 1614 86
all 1615
imp 1616 86
imp 1608 1617
imp 1599 1618
all 1619
all 1620
all 1621
spec 386 691 486
spec 1622 1425 1623
spec 1588 699 1624
spec 1562 687 1625
spec 1536 700 1626
+ 1337 1067
+ 697 1069
= 1628 1629
imp 1630 86
all 1631
imp 1632 86
imp 1633 86
all 1634
imp 1635 86
+ 1336 1067
+ 1306 1069
= 1637 1638
imp 1639 86
all 1640
imp 1641 86
imp 1642 86
all 1643
imp 1644 86
+ 1363 712
+ 1358 714
= 1646 1647
imp 1648 86
all 1649
imp 1650 86
imp 1651 86
all 1652
imp 1653 86
+ 1335 712
= 1655 1375
imp 1656 86
all 1657
imp 1658 86
imp 1659 86
all 1660
imp 1661 86
+ 1358 17
+ 1663 714
= 1509 1664
imp 1665 86
all 1666
imp 1667 86
imp 1668 86
all 1669
imp 1670 86
imp 1662 1671
imp 1654 1672
+ 1538 1206
+ 1394 1208
= 1674 1675
imp 1676 86
all 1677
imp 1678 86
imp 1679 86
all 1680
imp 1681 86
+ 1538 109
+ 1683 1206
+ 1394 17
+ 1685 1208
= 1684 1686
imp 1687 86
all 1688
imp 1689 86
imp 1690 86
all 1691
imp 1692 86
imp 1413 1693
imp 1682 1694
all 1695
+ 1564 1427
= 1697 1567
imp 1698 86
all 1699
imp 1700 86
imp 1701 86
all 1702
imp 1703 86
+ 1564 109
+ 1705 1427
= 1706 1577
imp 1707 86
all 1708
imp 1709 86
imp 1710 86
all 1711
imp 1712 86
imp 1446 1713
imp 1704 1714
all 1715
all 1716
spec 1622 1424 1623
spec 1717 698 1718
spec 1696 685 1719
spec 1673 656 1720
+ 1335 1067
+ 695 1069
= 1722 1723
imp 1724 86
all 1725
imp 1726 86
imp 1727 86
all 1728
imp 1729 86
+ 1334 1067
+ 1305 1069
= 1731 1732
imp 1733 86
all 1734
imp 1735 86
imp 1736 86
all 1737
imp 1738 86
+ 1362 712
+ 1357 714
= 1740 1741
imp 1742 86
all 1743
imp 1744 86
imp 1745 86
all 1746
imp 1747 86
+ 1334 712
= 1749 1375
imp 1750 86
all 1751
imp 1752 86
imp 1753 86
all 1754
imp 1755 86
+ 1357 17
+ 1757 714
= 1646 1758
imp 1759 86
all 1760
imp 1761 86
imp 1762 86
all 1763
imp 1764 86
imp 1756 1765
imp 1748 1766
+ 1537 1206
+ 1393 1208
= 1768 1769
imp 1770 86
all 1771
imp 1772 86
imp 1773 86
all 1774
imp 1775 86
+ 1537 109
+ 1777 1206
+ 1393 17
+ 1779 1208
= 1778 1780
imp 1781 86
all 1782
imp 1783 86
imp 1784 86
all 1785
imp 1786 86
imp 1413 1787
imp 1776 1788
all 1789
+ 1563 1427
= 1791 1567
imp 1792 86
all 1793
imp 1794 86
imp 1795 86
all 1796
imp 1797 86
+ 1563 109
+ 1799 1427
= 1800 1577
imp 1801 86
all 1802
imp 1803 86
imp 1804 86
all 1805
imp 1806 86
imp 1446 1807
imp 1798 1808
all 1809
all 1810
spec 1622 1337 1623
spec 1811 695 1812
spec 1790 684 1813
spec 1767 697 1814
+ 681 526
+ 1816 1067
+ 532 1069
= 1817 1818
imp 1819 86
all 1820
imp 1821 86
imp 1822 86
all 1823
imp 1824 86
* 526 1
= 1826 0
+ 985 17
+ 1828 712
+ 562 714
= 1829 1830
imp 1831 86
all 1832
imp 1833 86
imp 1834 86
all 1835
imp 1836 86
* 743 743
+ 1838 714
= 1740 1839
imp 1840 86
all 1841
imp 1842 86
imp 1843 86
all 1844
imp 1845 86
imp 1837 1846
imp 1827 1847
+ 711 17
+ 1849 1206
= 1850 1209
imp 1851 86
all 1852
imp 1853 86
imp 1854 86
all 1855
imp 1856 86
+ 656 1208
= 1768 1858
imp 1859 86
all 1860
imp 1861 86
imp 1862 86
all 1863
imp 1864 86
imp 1857 1865
imp 85 1866
all 1867
+ 318 1427
= 1869 1430
imp 1870 86
all 1871
imp 1872 86
imp 1873 86
all 1874
imp 1875 86
+ 654 1427
+ 656 1429
= 1877 1878
imp 1879 86
all 1880
imp 1881 86
imp 1882 86
all 1883
imp 1884 86
imp 1876 1885
imp 85 1886
all 1887
all 1888
mp 799 486 486
intro 1890
intro 1891
mp 801 486 1892
intro 1893
dne 1894
mp 670 486 486
intro 1896
intro 1897
mp 798 1895 1898
intro 1899
dne 1900
spec 669 691 1901
spec 1889 702 1902
spec 1868 492 1903
spec 1848 350 1904
mp 706 1905 486
mp 1825 1906 486
mp 1739 1815 1907
+ 691 350
+ 1909 1067
+ 492 1069
= 1910 1911
imp 1912 86
all 1913
imp 1914 86
imp 1915 86
all 1916
imp 1917 86
= 353 0
+ 681 17
+ 1920 712
+ 526 714
= 1921 1922
imp 1923 86
all 1924
imp 1925 86
imp 1926 86
all 1927
imp 1928 86
* 531 531
+ 1930 714
= 1749 1931
imp 1932 86
all 1933
imp 1934 86
imp 1935 86
all 1936
imp 1937 86
imp 1929 1938
imp 1919 1939
+ 1828 1206
= 1941 1209
imp 1942 86
all 1943
imp 1944 86
imp 1945 86
all 1946
imp 1947 86
+ 1362 1206
= 1949 1858
imp 1950 86
all 1951
imp 1952 86
imp 1953 86
all 1954
imp 1955 86
imp 1948 1956
imp 85 1957
all 1958
spec 1889 497 1902
spec 1959 260 1960
spec 1940 124 1961
mp 707 1962 486
mp 1918 1963 486
mp 1730 1908 1964
mp 1645 1721 1965
+ 702 124
+ 1967 1067
+ 260 1069
= 1968 1969
imp 1970 86
all 1971
imp 1972 86
imp 1973 86
all 1974
imp 1975 86
= 296 0
+ 691 17
+ 1978 712
+ 350 714
= 1979 1980
imp 1981 86
all 1982
imp 1983 86
imp 1984 86
all 1985
imp 1986 86
+ 350 17
* 1988 1988
+ 1989 714
= 1655 1990
imp 1991 86
all 1992
imp 1993 86
imp 1994 86
all 1995
imp 1996 86
imp 1987 1997
imp 1977 1998
+ 1920 1206
= 2000 1209
imp 2001 86
all 2002
imp 2003 86
imp 2004 86
all 2005
imp 2006 86
+ 1334 1206
= 2008 1858
imp 2009 86
all 2010
imp 2011 86
imp 2012 86
all 2013
imp 2014 86
imp 2007 2015
imp 85 2016
all 2017
spec 1889 562 1902
spec 2018 109 2019
spec 1999 17 2020
mp 709 2021 486
mp 1976 2022 486
mp 1636 1966 2023
mp 1508 1627 2024
= 67 0
+ 702 17
+ 2027 712
+ 124 714
= 2028 2029
imp 2030 86
all 2031
imp 2032 86
imp 2033 86
all 2034
imp 2035 86
* 318 318
+ 2037 714
= 1518 2038
imp 2039 86
all 2040
imp 2041 86
imp 2042 86
all 2043
imp 2044 86
imp 2036 2045
imp 2026 2046
+ 1978 1206
= 2048 1209
imp 2049 86
all 2050
imp 2051 86
imp 2052 86
all 2053
imp 2054 86
+ 1335 1206
= 2056 1858
imp 2057 86
all 2058
imp 2059 86
imp 2060 86
all 2061
imp 2062 86
imp 2055 2063
imp 85 2064
all 2065
spec 1889 532 1902
spec 2066 5 2067
spec 2047 1 2068
mp 85 2069 486
mp 1158 2070 486
mp 1499 2025 2071
mp 1469 1490 2072
mp 1355 1461 2073
+ 1335 1337
+ 2075 684
+ 2076 685
= 1040 2077
imp 2078 86
all 2079
imp 2080 86
imp 1330 1326
spec 389 691 486
spec 2082 1426 2083
* 691 681
= 2085 1426
spec 2079 681 486
= 1 2077
refl 1426
law 2089
subst 2088 1426 2085 486 2090
mp 2086 2087 2091
intro 2092
mp 2081 2084 2093
mp 1347 2074 2094
mp 1317 1333 2095
= 7 711
imp 2097 86
all 2098
imp 2099 86
v n20
* 124 2101
= 402 2102
imp 2103 86
all 2104
imp 2105 86
imp 2106 86
all 2107
imp 2108 86
imp 2109 86
all 2110
imp 2111 86
imp 2112 86
all 2113
imp 2114 86
imp 2115 86
imp 2100 2116
imp 2117 86
imp 2118 86
imp 491 2119
imp 2120 86
imp 2121 86
all 2122
imp 2123 86
= 1300 1040
spec 2122 1 486
= 0 1
imp 2127 86
imp 2128 491
imp 99 2129
spec 195 0 486
spec 2130 1 2131
spec 99 1 486
mp 99 2132 2133
= 1300 0
= 1291 0
= 1293 0
= 1296 0
= 18 0
imp 2139 86
imp 2138 2140
imp 2141 86
imp 2142 86
imp 2137 2143
imp 2144 86
imp 2145 86
imp 2136 2146
imp 2147 86
= 1069 497
imp 2149 86
all 2150
imp 2151 86
= 1069 702
imp 2153 86
all 2154
imp 2155 86
= 1069 691
imp 2157 86
all 2158
imp 2159 86
= 1069 681
imp 2161 86
all 2162
imp 2163 86
* 681 985
= 2077 2165
s 985
+ 2167 1
= 2168 711
imp 2169 86
all 2170
imp 2171 86
= 421 985
imp 2173 86
all 2174
imp 2175 86
= 421 711
imp 2177 86
all 2178
imp 2179 86
= 56 753
imp 2181 86
all 2182
imp 2183 86
= 1 711
imp 431 2185
imp 2184 2186
all 2187
imp 2188 86
imp 2180 2189
imp 2190 86
= 421 753
imp 2192 86
all 2193
imp 2194 86
= 56 1239
imp 2196 86
all 2197
imp 2198 86
= 1 753
imp 431 2200
imp 2199 2201
all 2202
imp 2203 86
imp 2195 2204
imp 2205 86
s 711
+ 2207 1
= 2208 753
imp 2209 86
all 2210
imp 2211 86
+ 1338 401
* 985 711
= 2213 2214
= 714 985
imp 2216 86
all 2217
imp 2218 86
= 714 681
imp 2220 86
all 2221
imp 2222 86
= 714 691
imp 2224 86
all 2225
imp 2226 86
= 714 5
imp 2228 86
all 2229
imp 2230 86
imp 2231 86
imp 2227 2232
imp 2223 2233
imp 2219 2234
imp 2215 2235
imp 2212 2236
imp 2180 2237
imp 2206 2238
= 421 1239
imp 2240 86
all 2241
imp 2242 86
= 56 1267
imp 2244 86
all 2245
imp 2246 86
= 1 1239
imp 431 2248
imp 2247 2249
all 2250
imp 2251 86
imp 2243 2252
imp 2253 86
s 753
+ 2255 1
= 2256 1239
imp 2257 86
all 2258
imp 2259 86
+ 1363 391
+ 2261 401
= 2262 754
= 1208 711
imp 2264 86
all 2265
imp 2266 86
= 1208 985
imp 2268 86
all 2269
imp 2270 86
= 1208 17
imp 2272 86
all 2273
imp 2274 86
= 1208 5
imp 2276 86
all 2277
imp 2278 86
imp 2279 86
imp 2275 2280
imp 2271 2281
imp 2267 2282
imp 2263 2283
imp 2260 2284
imp 2195 2285
imp 2254 2286
all 2287
= 421 1267
imp 2289 86
all 2290
imp 2291 86
= 56 2101
imp 2293 86
all 2294
imp 2295 86
= 1 1267
imp 431 2297
imp 2296 2298
all 2299
imp 2300 86
imp 2292 2301
imp 2302 86
s 1239
+ 2304 1
= 2305 1267
imp 2306 86
all 2307
imp 2308 86
+ 1537 398
+ 2310 391
+ 2311 401
* 753 1239
= 2312 2313
= 1429 753
imp 2315 86
all 2316
imp 2317 86
= 1429 109
imp 2319 86
all 2320
imp 2321 86
= 1429 17
imp 2323 86
all 2324
imp 2325 86
= 1429 5
imp 2327 86
all 2328
imp 2329 86
imp 2330 86
imp 2326 2331
imp 2322 2332
imp 2318 2333
imp 2314 2334
imp 2309 2335
imp 2243 2336
imp 2303 2337
all 2338
all 2339
= 421 2101
imp 2341 86
all 2342
imp 2343 86
v n21
= 56 2345
imp 2346 86
all 2347
imp 2348 86
= 1 2101
imp 431 2350
imp 2349 2351
all 2352
imp 2353 86
imp 2344 2354
imp 2355 86
s 1267
+ 2357 1
= 2358 2101
imp 2359 86
all 2360
imp 2361 86
* 1239 1267
= 402 2363
= 1591 124
imp 2365 86
all 2366
imp 2367 86
= 1591 109
imp 2369 86
all 2370
imp 2371 86
= 1591 17
imp 2373 86
all 2374
imp 2375 86
= 1591 5
imp 2377 86
all 2378
imp 2379 86
imp 2380 86
imp 2376 2381
imp 2372 2382
imp 2368 2383
imp 2364 2384
imp 2362 2385
imp 2292 2386
imp 2356 2387
all 2388
all 2389
all 2390
s 2101
+ 2392 1
= 2393 260
imp 2394 86
all 2395
imp 2396 86
* 1267 124
= 402 2398
* 2101 1
= 2400 124
imp 2401 86
all 2402
imp 2403 86
= 2400 109
imp 2405 86
all 2406
imp 2407 86
= 2400 17
imp 2409 86
all 2410
imp 2411 86
= 2400 5
imp 2413 86
all 2414
imp 2415 86
imp 2416 86
imp 2412 2417
imp 2408 2418
imp 2404 2419
imp 2399 2420
imp 2397 2421
imp 2344 2422
imp 438 2423
all 2424
all 2425
all 2426
all 2427
spec 479 681 486
spec 2428 985 2429
spec 2391 691 2430
spec 2340 702 2431
spec 2288 497 2432
spec 2239 562 2433
mp 2191 2434 486
mp 2176 2435 486
mp 2172 2436 486
mp 2166 2437 486
+ 985 532
+ 2439 712
= 2440 1830
imp 2441 86
all 2442
imp 2443 86
imp 2444 86
all 2445
imp 2446 86
+ 532 1
= 2448 0
+ 497 1208
= 1850 2450
imp 2451 86
all 2452
imp 2453 86
imp 2454 86
all 2455
imp 2456 86
imp 2457 2219
imp 2449 2458
+ 753 17
+ 2460 1427
= 2461 1430
imp 2462 86
all 2463
imp 2464 86
imp 2465 86
all 2466
imp 2467 86
imp 2468 2267
imp 201 2469
all 2470
+ 318 1589
+ 109 1591
= 2472 2473
imp 2474 86
all 2475
imp 2476 86
imp 2477 86
all 2478
imp 2479 86
imp 2480 2322
imp 201 2481
all 2482
all 2483
mp 796 486 486
intro 2485
intro 2486
mp 798 1895 2487
intro 2488
dne 2489
mp 680 486 486
intro 2491
intro 2492
mp 795 2490 2493
intro 2494
dne 2495
spec 679 681 2496
spec 2484 691 2497
spec 2471 526 2498
spec 2459 492 2499
mp 2136 2500 486
mp 2447 2501 486
mp 2164 2438 2502
+ 681 492
+ 2504 712
= 2505 1922
imp 2506 86
all 2507
imp 2508 86
imp 2509 86
all 2510
imp 2511 86
+ 492 1
= 2513 0
+ 532 1208
= 1941 2515
imp 2516 86
all 2517
imp 2518 86
imp 2519 86
all 2520
imp 2521 86
imp 2522 2223
imp 2514 2523
+ 1849 1427
= 2525 1430
imp 2526 86
all 2527
imp 2528 86
imp 2529 86
all 2530
imp 2531 86
imp 2532 2271
imp 201 2533
all 2534
spec 2484 702 2497
spec 2535 350 2536
spec 2524 260 2537
mp 2137 2538 486
mp 2512 2539 486
mp 2160 2503 2540
+ 691 260
+ 2542 712
= 2543 1980
imp 2544 86
all 2545
imp 2546 86
imp 2547 86
all 2548
imp 2549 86
+ 260 1
= 2551 0
+ 492 1208
= 2000 2553
imp 2554 86
all 2555
imp 2556 86
imp 2557 86
all 2558
imp 2559 86
imp 2560 2227
imp 2552 2561
+ 1828 1427
= 2563 1430
imp 2564 86
all 2565
imp 2566 86
imp 2567 86
all 2568
imp 2569 86
= 1208 681
imp 2571 86
all 2572
imp 2573 86
imp 2570 2574
imp 201 2575
all 2576
spec 2484 497 2497
spec 2577 124 2578
spec 2562 109 2579
mp 2138 2580 486
mp 2550 2581 486
mp 2156 2541 2582
+ 702 109
+ 2584 712
= 2585 2029
imp 2586 86
all 2587
imp 2588 86
imp 2589 86
all 2590
imp 2591 86
= 110 0
+ 260 1208
= 2048 2594
imp 2595 86
all 2596
imp 2597 86
imp 2598 86
all 2599
imp 2600 86
= 714 702
imp 2602 86
all 2603
imp 2604 86
imp 2601 2605
imp 2593 2606
+ 1920 1427
= 2608 1430
imp 2609 86
all 2610
imp 2611 86
imp 2612 86
all 2613
imp 2614 86
= 1208 691
imp 2616 86
all 2617
imp 2618 86
imp 2615 2619
imp 201 2620
all 2621
spec 2484 562 2497
spec 2622 17 2623
spec 2607 5 2624
mp 2139 2625 486
mp 2592 2626 486
mp 2152 2583 2627
intro 2628
mp 2139 486 486
intro 2630
intro 2631
mp 2141 486 2632
intro 2633
dne 2634
mp 2139 2629 2635
intro 2636
mp 2138 486 486
intro 2638
intro 2639
mp 2141 486 2640
intro 2641
dne 2642
mp 2138 2637 2643
intro 2644
mp 2142 486 486
intro 2646
intro 2647
mp 2144 486 2648
intro 2649
dne 2650
mp 2142 2645 2651
intro 2652
mp 2137 486 486
intro 2654
intro 2655
mp 2144 486 2656
intro 2657
dne 2658
mp 2137 2653 2659
intro 2660
mp 2145 486 486
intro 2662
intro 2663
mp 2147 486 2664
intro 2665
dne 2666
mp 2145 2661 2667
intro 2668
mp 2136 486 486
intro 2670
intro 2671
mp 2147 486 2672
intro 2673
dne 2674
mp 2136 2669 2675
intro 2676
+ 1307 401
= 2678 0
= 1304 0
= 694 0
= 696 0
imp 2682 177
imp 2683 86
imp 2684 86
imp 2681 2685
imp 2686 86
imp 2687 86
imp 2680 2688
imp 2689 86
imp 2679 2690
+ 1358 391
+ 2692 401
= 2693 0
= 1356 0
imp 2136 409
imp 2696 86
imp 2697 86
imp 2695 2698
imp 2699 86
imp 2694 2700
all 2701
+ 1393 398
+ 2703 391
+ 2704 401
= 2705 0
= 1392 0
imp 2707 412
imp 2708 86
imp 2706 2709
all 2710
all 2711
spec 418 1291 486
spec 2712 1293 2713
spec 2702 1296 2714
spec 2691 18 2715
mp 2135 2716 486
mp 2148 2677 2717
intro 2718
= 1308 1
= 1069 0
= 1 5
refl 1
law 2723
subst 2722 1 0 486 2724
mul0 681
law 2726
subst 2721 0 1 2725 2727
subst 2720 1040 0 2728 486
mp 2135 2719 2729
intro 2730
refl 0
law 2732
subst 176 0 1 486 2733
mp 176 2731 2734
intro 2735
mp 2128 2134 2736
mp 491 486 2737
* 420 320
s 2739
+ 2740 1
= 2741 985
imp 2742 86
all 2743
imp 2744 86
* 420 696
s 2746
+ 2747 1
= 2748 985
imp 2749 86
all 2750
imp 2751 86
* 420 694
s 2753
+ 2754 1
= 2755 985
imp 2756 86
all 2757
imp 2758 86
* 420 1304
s 2760
+ 2761 1
= 2762 985
imp 2763 86
all 2764
imp 2765 86
* 1 681
= 1300 2767
= 1308 56
* 420 1356
s 2770
+ 2771 1
= 2772 5
imp 2773 86
all 2774
imp 2775 86
* 420 1291
s 2777
+ 2778 1
= 2779 5
imp 2780 86
all 2781
imp 2782 86
* 420 1293
s 2784
+ 2785 1
= 2786 5
imp 2787 86
all 2788
imp 2789 86
* 420 1296
s 2791
+ 2792 1
= 2793 5
imp 2794 86
all 2795
imp 2796 86
imp 2797 171
imp 2790 2798
imp 2783 2799
imp 2776 2800
imp 2769 2801
= 1360 56
* 420 1392
s 2804
+ 2805 1
= 2806 5
imp 2807 86
all 2808
imp 2809 86
= 2762 5
imp 2811 86
all 2812
imp 2813 86
= 2755 5
imp 2815 86
all 2816
imp 2817 86
= 2748 5
imp 2819 86
all 2820
imp 2821 86
imp 2822 171
imp 2818 2823
imp 2814 2824
imp 2810 2825
imp 2803 2826
all 2827
+ 1395 398
= 2829 56
+ 702 497
* 420 2831
s 2832
+ 2833 1
= 2834 5
imp 2835 86
all 2836
imp 2837 86
s 889
+ 2839 1
= 2840 5
imp 2841 86
all 2842
imp 2843 86
imp 2844 171
imp 2783 2845
imp 2776 2846
imp 2838 2847
imp 2830 2848
all 2849
all 2850
* 2831 2831
+ 2852 1357
+ 2853 397
+ 2854 398
= 2855 56
+ 691 702
* 420 2857
s 2858
+ 2859 1
= 2860 5
imp 2861 86
all 2862
imp 2863 86
s 1028
+ 2865 1
= 2866 5
imp 2867 86
all 2868
imp 2869 86
imp 2870 2845
imp 2810 2871
imp 2864 2872
imp 2856 2873
all 2874
all 2875
all 2876
* 2857 2857
+ 2878 654
+ 2879 397
+ 2880 398
= 2881 56
+ 681 691
* 420 2883
s 2884
+ 2885 1
= 2886 5
imp 2887 86
all 2888
imp 2889 86
s 1031
+ 2891 1
= 2892 5
imp 2893 86
all 2894
imp 2895 86
imp 2896 2871
imp 2890 2897
imp 2882 2898
all 2899
all 2900
all 2901
all 2902
* 260 260
+ 2904 654
+ 2905 397
+ 2906 398
= 2907 56
s 1170
+ 2909 1
= 2910 5
imp 2911 86
all 2912
imp 2913 86
imp 2914 2897
imp 2908 2915
all 2916
all 2917
all 2918
all 2919
all 2920
* 492 492
* 350 350
+ 2922 2923
+ 2924 2904
+ 2925 654
* 690 2926
= 402 2927
imp 2928 86
all 2929
imp 2930 86
imp 2931 86
all 2932
imp 2933 86
imp 2934 86
all 2935
imp 2936 86
imp 2937 86
all 2938
imp 2939 86
all 2940
all 2941
all 2942
all 2943
all 2944
all 2945
all 2946
all 2947
all 2921
imp 2949 86
imp 2948 2950
* 497 492
+ 2952 109
* 562 350
* 532 260
+ 2954 2955
* 526 124
+ 2956 2957
= 2953 2958
imp 2959 86
+ 2958 109
= 2961 2952
imp 2960 2962
* 497 350
* 562 492
+ 2964 2965
* 532 124
+ 2966 2967
+ 2968 17
* 526 260
= 2969 2970
imp 2971 86
+ 2970 17
= 2973 2968
imp 2972 2974
* 497 260
* 532 492
+ 2976 2977
* 526 350
+ 2978 2979
+ 2980 5
* 562 124
= 2981 2982
imp 2983 86
+ 2982 5
= 2985 2980
imp 2984 2986
* 497 124
* 562 260
+ 2988 2989
* 526 492
+ 2990 2991
+ 2992 1
* 532 350
= 2993 2994
imp 2995 86
+ 2994 1
= 2997 2992
imp 2996 2998
imp 2999 2928
imp 2987 3000
imp 2975 3001
imp 2963 3002
all 3003
all 3004
all 3005
all 3006
all 3007
all 3008
all 3009
all 3010
all 3011
all 3012
all 3013
all 3014
imp 2951 86
imp 3016 86
imp 3015 3017
mp 3016 486 486
intro 3019
intro 3020
mp 3018 486 3021
intro 3022
dne 3023
mp 2949 486 486
intro 3025
intro 3026
mp 2951 3024 3027
intro 3028
dne 3029
spec 2921 1291 3030
spec 2903 1293 3031
spec 2877 1296 3032
spec 2851 18 3033
spec 2828 1 3034
spec 2802 681 3035
* 1 985
= 1069 3037
spec 63 681 486
spec 3038 1 3039
subst 2720 1040 2767 3040 486
mp 2768 3036 3041
mp 2766 3042 486
mp 2759 3043 486
mp 2752 3044 486
mp 2745 3045 486
mp 1266 486 3046
= 66 0
* 124 109
= 3049 0
* 350 260
= 3051 0
= 2991 0
= 985 0
imp 3054 86
= 1339 2214
* 110 110
+ 1307 3057
= 3058 1067
* 532 526
= 3060 0
= 221 0
+ 711 562
+ 3063 1206
= 3064 2450
imp 3065 86
all 3066
imp 3067 86
imp 3068 86
all 3069
imp 3070 86
+ 985 526
+ 3072 1206
= 3073 2515
imp 3074 86
all 3075
imp 3076 86
imp 3077 86
all 3078
imp 3079 86
+ 681 350
+ 3081 1206
= 3082 2553
imp 3083 86
all 3084
imp 3085 86
imp 3086 86
all 3087
imp 3088 86
* 260 2101
= 402 3090
imp 3091 86
all 3092
imp 3093 86
imp 3094 86
all 3095
imp 3096 86
imp 3097 86
all 3098
imp 3099 86
imp 3100 86
all 3101
imp 3102 86
imp 2601 3103
imp 3089 3104
imp 3080 3105
imp 3071 3106
imp 3062 3107
imp 707 3108
imp 706 3109
imp 3061 3110
imp 3059 3111
imp 3056 3112
imp 3055 3113
= 711 0
imp 3115 86
= 1365 754
+ 1359 700
* 711 17
= 3118 3119
* 562 532
= 3121 0
+ 753 497
+ 3123 1427
+ 702 1429
= 3124 3125
imp 3126 86
all 3127
imp 3128 86
imp 3129 86
all 3130
imp 3131 86
+ 711 532
+ 3133 1427
+ 562 1429
= 3134 3135
imp 3136 86
all 3137
imp 3138 86
imp 3139 86
all 3140
imp 3141 86
+ 985 492
+ 3143 1427
+ 526 1429
= 3144 3145
imp 3146 86
all 3147
imp 3148 86
imp 3149 86
all 3150
imp 3151 86
* 350 2345
= 402 3153
imp 3154 86
all 3155
imp 3156 86
imp 3157 86
all 3158
imp 3159 86
imp 3160 86
all 3161
imp 3162 86
imp 3163 86
all 3164
imp 3165 86
imp 2615 3166
imp 3152 3167
imp 3142 3168
imp 3132 3169
imp 85 3170
imp 3052 3171
imp 3053 3172
imp 3122 3173
imp 3120 3174
imp 3117 3175
imp 3116 3176
all 3177
= 753 0
imp 3179 86
+ 1539 1335
= 3181 2313
+ 492 17
* 3183 3183
+ 1394 3184
+ 3185 700
* 753 109
= 3186 3187
* 497 562
= 3189 0
* 492 17
= 3191 0
+ 1239 702
+ 3193 1589
+ 691 1591
= 3194 3195
imp 3196 86
all 3197
imp 3198 86
imp 3199 86
all 3200
imp 3201 86
+ 753 562
+ 3203 1589
+ 497 1591
= 3204 3205
imp 3206 86
all 3207
imp 3208 86
imp 3209 86
all 3210
imp 3211 86
+ 711 124
+ 3213 1589
+ 532 1591
= 3214 3215
imp 3216 86
all 3217
imp 3218 86
imp 3219 86
all 3220
imp 3221 86
+ 1828 1589
= 3223 2473
imp 3224 86
all 3225
imp 3226 86
imp 3227 86
all 3228
imp 3229 86
v n22
* 492 3231
= 402 3232
imp 3233 86
all 3234
imp 3235 86
imp 3236 86
all 3237
imp 3238 86
imp 3239 86
all 3240
imp 3241 86
imp 3242 86
all 3243
imp 3244 86
imp 3230 3245
imp 3222 3246
imp 3212 3247
imp 3202 3248
imp 85 3249
imp 3192 3250
imp 3061 3251
imp 3190 3252
imp 3188 3253
imp 3182 3254
imp 3180 3255
all 3256
all 3257
= 1239 0
imp 3259 86
+ 1565 1334
= 3261 2363
+ 2853 656
+ 3263 700
* 1239 124
= 3264 3265
* 702 497
= 3267 0
+ 1267 691
* 2101 5
+ 3269 3270
+ 681 2400
= 3271 3272
imp 3273 86
all 3274
imp 3275 86
imp 3276 86
all 3277
imp 3278 86
+ 1239 497
+ 3280 3270
+ 702 2400
= 3281 3282
imp 3283 86
all 3284
imp 3285 86
imp 3286 86
all 3287
imp 3288 86
+ 753 124
+ 3290 3270
+ 260 2400
= 3291 3292
imp 3293 86
all 3294
imp 3295 86
imp 3296 86
all 3297
imp 3298 86
+ 1849 3270
+ 109 2400
= 3300 3301
imp 3302 86
all 3303
imp 3304 86
imp 3305 86
all 3306
imp 3307 86
v n23
* 526 3309
= 402 3310
imp 3311 86
all 3312
imp 3313 86
imp 3314 86
all 3315
imp 3316 86
imp 3317 86
all 3318
imp 3319 86
imp 3320 86
all 3321
imp 3322 86
imp 3308 3323
imp 3299 3324
imp 3289 3325
imp 3279 3326
imp 85 3327
imp 709 3328
imp 3122 3329
imp 3268 3330
imp 3266 3331
imp 3262 3332
imp 3260 3333
all 3334
all 3335
all 3336
= 1267 0
imp 3338 86
* 1239 1239
+ 3340 1563
+ 3341 1537
+ 3342 1362
* 1267 2101
= 3343 3344
* 733 733
+ 2878 3346
+ 3347 656
+ 3348 700
* 1267 260
= 3349 3350
* 691 702
= 3352 0
= 2988 0
+ 2101 681
* 2345 5
+ 3355 3356
* 2345 1
+ 985 3358
= 3357 3359
imp 3360 86
all 3361
imp 3362 86
imp 3363 86
all 3364
imp 3365 86
+ 1267 350
+ 3367 3356
+ 691 3358
= 3368 3369
imp 3370 86
all 3371
imp 3372 86
imp 3373 86
all 3374
imp 3375 86
+ 1239 124
+ 3377 3356
+ 260 3358
= 3378 3379
imp 3380 86
all 3381
imp 3382 86
imp 3383 86
all 3384
imp 3385 86
+ 2460 3356
+ 109 3358
= 3387 3388
imp 3389 86
all 3390
imp 3391 86
imp 3392 86
all 3393
imp 3394 86
v n24
* 532 3396
= 402 3397
imp 3398 86
all 3399
imp 3400 86
imp 3401 86
all 3402
imp 3403 86
imp 3404 86
all 3405
imp 3406 86
imp 3407 86
all 3408
imp 3409 86
imp 3395 3410
imp 3386 3411
imp 3376 3412
imp 3366 3413
imp 85 3414
imp 709 3415
imp 3354 3416
imp 3353 3417
imp 3351 3418
imp 3345 3419
imp 3339 3420
all 3421
all 3422
all 3423
all 3424
= 2101 0
imp 3426 86
* 1267 1267
+ 3428 3340
+ 3429 1563
+ 3430 1537
* 2101 2345
= 3431 3432
* 2883 2883
+ 3434 697
+ 3435 656
+ 3436 700
* 2101 350
= 3437 3438
= 692 0
+ 2345 985
* 3231 5
+ 3441 3442
* 3231 1
+ 711 3444
= 3443 3445
imp 3446 86
all 3447
imp 3448 86
imp 3449 86
all 3450
imp 3451 86
+ 2101 350
+ 3453 3442
+ 492 3444
= 3454 3455
imp 3456 86
all 3457
imp 3458 86
imp 3459 86
all 3460
imp 3461 86
+ 1267 124
+ 3463 3442
+ 260 3444
= 3464 3465
imp 3466 86
all 3467
imp 3468 86
imp 3469 86
all 3470
imp 3471 86
+ 1239 17
+ 3473 3442
+ 109 3444
= 3474 3475
imp 3476 86
all 3477
imp 3478 86
imp 3479 86
all 3480
imp 3481 86
v n25
* 562 3483
= 402 3484
imp 3485 86
all 3486
imp 3487 86
imp 3488 86
all 3489
imp 3490 86
imp 3491 86
all 3492
imp 3493 86
imp 3494 86
all 3495
imp 3496 86
imp 3482 3497
imp 3472 3498
imp 3462 3499
imp 3452 3500
imp 85 3501
imp 709 3502
imp 707 3503
imp 3440 3504
imp 3439 3505
imp 3433 3506
imp 3427 3507
all 3508
all 3509
all 3510
all 3511
all 3512
= 2345 0
imp 3514 86
* 2101 2101
+ 3516 3428
+ 3517 3340
+ 3518 1563
* 2345 3231
= 3519 3520
+ 985 350
* 3522 3522
+ 3523 697
+ 3524 656
+ 3525 700
* 2345 492
= 3526 3527
* 985 350
= 3529 0
+ 3231 526
* 3309 5
+ 3531 3532
* 3309 1
+ 753 3534
= 3533 3535
imp 3536 86
all 3537
imp 3538 86
imp 3539 86
all 3540
imp 3541 86
+ 2345 350
+ 3543 3532
+ 492 3534
= 3544 3545
imp 3546 86
all 3547
imp 3548 86
imp 3549 86
all 3550
imp 3551 86
+ 2101 124
+ 3553 3532
+ 260 3534
= 3554 3555
imp 3556 86
all 3557
imp 3558 86
imp 3559 86
all 3560
imp 3561 86
+ 1267 17
+ 3563 3532
+ 109 3534
= 3564 3565
imp 3566 86
all 3567
imp 3568 86
imp 3569 86
all 3570
imp 3571 86
v n26
* 497 3573
= 402 3574
imp 3575 86
all 3576
imp 3577 86
imp 3578 86
all 3579
imp 3580 86
imp 3581 86
all 3582
imp 3583 86
imp 3584 86
all 3585
imp 3586 86
imp 3572 3587
imp 3562 3588
imp 3552 3589
imp 3542 3590
imp 85 3591
imp 709 3592
imp 707 3593
imp 3530 3594
imp 3528 3595
imp 3521 3596
imp 3515 3597
all 3598
all 3599
all 3600
all 3601
all 3602
all 3603
= 3231 0
imp 3605 86
* 2345 2345
+ 3607 3516
+ 3608 3428
+ 3609 3340
* 3231 3309
= 3610 3611
* 3231 526
= 701 3613
+ 3309 526
* 3396 5
+ 3615 3616
* 3396 1
+ 532 3618
= 3617 3619
imp 3620 86
all 3621
imp 3622 86
imp 3623 86
all 3624
imp 3625 86
+ 3231 350
+ 3627 3616
+ 492 3618
= 3628 3629
imp 3630 86
all 3631
imp 3632 86
imp 3633 86
all 3634
imp 3635 86
+ 2345 124
+ 3637 3616
+ 260 3618
= 3638 3639
imp 3640 86
all 3641
imp 3642 86
imp 3643 86
all 3644
imp 3645 86
+ 2101 17
+ 3647 3616
+ 109 3618
= 3648 3649
imp 3650 86
all 3651
imp 3652 86
imp 3653 86
all 3654
imp 3655 86
v n27
* 702 3657
= 402 3658
imp 3659 86
all 3660
imp 3661 86
imp 3662 86
all 3663
imp 3664 86
imp 3665 86
all 3666
imp 3667 86
imp 3668 86
all 3669
imp 3670 86
imp 3656 3671
imp 3646 3672
imp 3636 3673
imp 3626 3674
imp 85 3675
imp 709 3676
imp 707 3677
imp 706 3678
imp 3614 3679
imp 3612 3680
imp 3606 3681
all 3682
all 3683
all 3684
all 3685
all 3686
all 3687
all 3688
= 3309 0
imp 3690 86
* 3231 3231
+ 3692 3607
+ 3693 3516
+ 3694 689
* 3309 3396
= 3695 3696
* 3309 532
= 701 3698
+ 3396 526
* 3483 5
+ 3700 3701
* 3483 1
+ 532 3703
= 3702 3704
imp 3705 86
all 3706
imp 3707 86
imp 3708 86
all 3709
imp 3710 86
+ 3309 350
+ 3712 3701
+ 492 3703
= 3713 3714
imp 3715 86
all 3716
imp 3717 86
imp 3718 86
all 3719
imp 3720 86
+ 3231 124
+ 3722 3701
+ 260 3703
= 3723 3724
imp 3725 86
all 3726
imp 3727 86
imp 3728 86
all 3729
imp 3730 86
+ 743 3701
+ 109 3703
= 3732 3733
imp 3734 86
all 3735
imp 3736 86
imp 3737 86
all 3738
imp 3739 86
v n28
* 691 3741
= 402 3742
imp 3743 86
all 3744
imp 3745 86
imp 3746 86
all 3747
imp 3748 86
imp 3749 86
all 3750
imp 3751 86
imp 3752 86
all 3753
imp 3754 86
imp 3740 3755
imp 3731 3756
imp 3721 3757
imp 3711 3758
imp 85 3759
imp 709 3760
imp 707 3761
imp 706 3762
imp 3699 3763
imp 3697 3764
imp 3691 3765
all 3766
all 3767
all 3768
all 3769
all 3770
all 3771
all 3772
all 3773
= 3396 0
imp 3775 86
* 3309 3309
+ 3777 3692
+ 3778 687
+ 3779 689
* 3396 3483
= 3780 3781
* 3396 562
= 701 3783
+ 3483 526
* 3573 5
+ 3785 3786
* 3573 1
+ 532 3788
= 3787 3789
imp 3790 86
all 3791
imp 3792 86
imp 3793 86
all 3794
imp 3795 86
+ 3396 350
+ 3797 3786
+ 492 3788
= 3798 3799
imp 3800 86
all 3801
imp 3802 86
imp 3803 86
all 3804
imp 3805 86
+ 733 3786
+ 260 3788
= 3807 3808
imp 3809 86
all 3810
imp 3811 86
imp 3812 86
all 3813
imp 3814 86
+ 743 3786
+ 109 3788
= 3816 3817
imp 3818 86
all 3819
imp 3820 86
imp 3821 86
all 3822
imp 3823 86
v n29
* 681 3825
= 402 3826
imp 3827 86
all 3828
imp 3829 86
imp 3830 86
all 3831
imp 3832 86
imp 3833 86
all 3834
imp 3835 86
imp 3836 86
all 3837
imp 3838 86
imp 3824 3839
imp 3815 3840
imp 3806 3841
imp 3796 3842
imp 85 3843
imp 709 3844
imp 707 3845
imp 706 3846
imp 3784 3847
imp 3782 3848
imp 3776 3849
all 3850
all 3851
all 3852
all 3853
all 3854
all 3855
all 3856
all 3857
all 3858
= 3483 0
imp 3860 86
* 3396 3396
+ 3862 685
+ 3863 687
+ 3864 689
* 3483 3573
= 3865 3866
* 3483 497
= 701 3868
+ 3573 526
* 3657 5
+ 3870 3871
* 3657 1
+ 532 3873
= 3872 3874
imp 3875 86
all 3876
imp 3877 86
imp 3878 86
all 3879
imp 3880 86
+ 723 3871
+ 492 3873
= 3882 3883
imp 3884 86
all 3885
imp 3886 86
imp 3887 86
all 3888
imp 3889 86
+ 733 3871
+ 260 3873
= 3891 3892
imp 3893 86
all 3894
imp 3895 86
imp 3896 86
all 3897
imp 3898 86
+ 743 3871
+ 109 3873
= 3900 3901
imp 3902 86
all 3903
imp 3904 86
imp 3905 86
all 3906
imp 3907 86
v n30
* 985 3909
= 402 3910
imp 3911 86
all 3912
imp 3913 86
imp 3914 86
all 3915
imp 3916 86
imp 3917 86
all 3918
imp 3919 86
imp 3920 86
all 3921
imp 3922 86
imp 3908 3923
imp 3899 3924
imp 3890 3925
imp 3881 3926
imp 85 3927
imp 709 3928
imp 707 3929
imp 706 3930
imp 3869 3931
imp 3867 3932
imp 3861 3933
all 3934
all 3935
all 3936
all 3937
all 3938
all 3939
all 3940
all 3941
all 3942
all 3943
= 3573 0
imp 3945 86
* 3573 3657
= 690 3947
* 3573 702
= 701 3949
* 3741 5
+ 710 3951
* 3741 1
+ 532 3953
= 3952 3954
imp 3955 86
all 3956
imp 3957 86
imp 3958 86
all 3959
imp 3960 86
+ 723 3951
+ 492 3953
= 3962 3963
imp 3964 86
all 3965
imp 3966 86
imp 3967 86
all 3968
imp 3969 86
+ 733 3951
+ 260 3953
= 3971 3972
imp 3973 86
all 3974
imp 3975 86
imp 3976 86
all 3977
imp 3978 86
+ 743 3951
+ 109 3953
= 3980 3981
imp 3982 86
all 3983
imp 3984 86
imp 3985 86
all 3986
imp 3987 86
v n31
* 711 3989
= 402 3990
imp 3991 86
all 3992
imp 3993 86
imp 3994 86
all 3995
imp 3996 86
imp 3997 86
all 3998
imp 3999 86
imp 4000 86
all 4001
imp 4002 86
imp 3988 4003
imp 3979 4004
imp 3970 4005
imp 3961 4006
imp 85 4007
imp 709 4008
imp 707 4009
imp 706 4010
imp 3950 4011
imp 3948 4012
imp 3946 4013
all 4014
all 4015
all 4016
all 4017
all 4018
all 4019
all 4020
all 4021
all 4022
all 4023
all 4024
= 3657 0
imp 4026 86
* 3657 3741
= 690 4028
* 3657 702
= 701 4030
* 3825 5
+ 710 4032
* 3825 1
+ 532 4034
= 4033 4035
imp 4036 86
all 4037
imp 4038 86
imp 4039 86
all 4040
imp 4041 86
+ 723 4032
+ 492 4034
= 4043 4044
imp 4045 86
all 4046
imp 4047 86
imp 4048 86
all 4049
imp 4050 86
+ 733 4032
+ 260 4034
= 4052 4053
imp 4054 86
all 4055
imp 4056 86
imp 4057 86
all 4058
imp 4059 86
+ 743 4032
+ 109 4034
= 4061 4062
imp 4063 86
all 4064
imp 4065 86
imp 4066 86
all 4067
imp 4068 86
v n32
* 711 4070
= 402 4071
imp 4072 86
all 4073
imp 4074 86
imp 4075 86
all 4076
imp 4077 86
imp 4078 86
all 4079
imp 4080 86
imp 4081 86
all 4082
imp 4083 86
imp 4069 4084
imp 4060 4085
imp 4051 4086
imp 4042 4087
imp 85 4088
imp 709 4089
imp 707 4090
imp 706 4091
imp 4031 4092
imp 4029 4093
imp 4027 4094
all 4095
all 4096
all 4097
all 4098
all 4099
all 4100
all 4101
all 4102
all 4103
all 4104
all 4105
all 4106
= 3741 0
imp 4108 86
* 3741 691
= 690 4110
* 3741 702
= 701 4112
* 3909 5
+ 710 4114
* 3909 1
+ 532 4116
= 4115 4117
imp 4118 86
all 4119
imp 4120 86
imp 4121 86
all 4122
imp 4123 86
+ 723 4114
+ 492 4116
= 4125 4126
imp 4127 86
all 4128
imp 4129 86
imp 4130 86
all 4131
imp 4132 86
+ 733 4114
+ 260 4116
= 4134 4135
imp 4136 86
all 4137
imp 4138 86
imp 4139 86
all 4140
imp 4141 86
+ 743 4114
+ 109 4116
= 4143 4144
imp 4145 86
all 4146
imp 4147 86
imp 4148 86
all 4149
imp 4150 86
imp 4151 767
imp 4142 4152
imp 4133 4153
imp 4124 4154
imp 85 4155
imp 709 4156
imp 707 4157
imp 706 4158
imp 4113 4159
imp 4111 4160
imp 4109 4161
all 4162
all 4163
all 4164
all 4165
all 4166
all 4167
all 4168
all 4169
all 4170
all 4171
all 4172
all 4173
all 4174
mp 793 486 486
intro 4176
intro 4177
mp 795 2490 4178
intro 4179
dne 4180
spec 792 681 4181
spec 4175 985 4182
spec 4107 1 4183
spec 4025 691 4184
spec 3944 702 4185
spec 3859 497 4186
spec 3774 562 4187
spec 3689 526 4188
spec 3604 492 4189
spec 3513 350 4190
spec 3425 260 4191
spec 3337 124 4192
spec 3258 109 4193
spec 3178 17 4194
spec 3114 5 4195
mp 683 4196 486
mp 2166 4197 486
mp 2125 4198 486
mp 3053 4199 486
mp 3052 4200 486
mp 3050 4201 486
mp 3048 4202 486
mp 2447 4203 486
mp 2512 4204 486
mp 2550 4205 486
mp 2592 4206 486
mp 1281 3047 4207
intro 4208
mp 1284 2738 4209
intro 4210
mp 1287 2126 4211
intro 4212
intro 4213
= 1 1067
refl 1040
law 4216
subst 4215 1040 1300 486 4217
mp 2125 4214 4218
mp 2124 486 4219
intro 4220
gen 4221
mp 1303 2096 4222
intro 4223
dne 4224
intro 4225
mp 1158 486 486
intro 4227
intro 4228
mp 1160 486 4229
intro 4230
dne 4231
mp 1158 4226 4232
intro 4233
mp 1066 486 486
intro 4235
intro 4236
mp 1160 486 4237
intro 4238
dne 4239
mp 1066 4234 4240
intro 4241
mp 1161 486 486
intro 4243
intro 4244
mp 1163 486 4245
intro 4246
dne 4247
mp 1161 4242 4248
intro 4249
mp 85 486 486
intro 4251
intro 4252
mp 1163 486 4253
intro 4254
dne 4255
mp 85 4250 4256
intro 4257
mp 1164 4258 486
mp 1290 486 4259
intro 4260
gen 4261
mp 1166 486 4262
intro 4263
dne 4264
mp 1262 486 4265
intro 4266
gen 4267
mp 1169 1234 4268
intro 4269
dne 4270
intro 4271
mp 1016 486 486
intro 4273
intro 4274
mp 1018 486 4275
intro 4276
dne 4277
mp 1016 4272 4278
intro 4279
mp 924 486 486
intro 4281
intro 4282
mp 1018 486 4283
intro 4284
dne 4285
mp 924 4280 4286
intro 4287
mp 1019 486 486
intro 4289
intro 4290
mp 1021 486 4291
intro 4292
dne 4293
mp 1019 4288 4294
intro 4295
mp 1021 486 4253
intro 4297
dne 4298
mp 85 4296 4299
intro 4300
mp 1022 4301 486
mp 1149 486 4302
intro 4303
gen 4304
mp 1024 486 4305
intro 4306
dne 4307
mp 1122 486 4308
intro 4309
gen 4310
mp 1027 1095 4311
intro 4312
dne 4313
intro 4314
mp 874 486 486
intro 4316
intro 4317
mp 876 486 4318
intro 4319
dne 4320
mp 874 4315 4321
intro 4322
mp 591 486 486
intro 4324
intro 4325
mp 876 486 4326
intro 4327
dne 4328
mp 591 4323 4329
intro 4330
mp 877 486 486
intro 4332
intro 4333
mp 879 486 4334
intro 4335
dne 4336
mp 877 4331 4337
intro 4338
mp 879 486 4253
intro 4340
dne 4341
mp 85 4339 4342
intro 4343
mp 880 4344 486
mp 1008 486 4345
intro 4346
gen 4347
mp 882 486 4348
intro 4349
dne 4350
mp 980 486 4351
intro 4352
gen 4353
mp 885 953 4354
intro 4355
dne 4356
intro 4357
mp 543 486 486
intro 4359
intro 4360
mp 545 486 4361
intro 4362
dne 4363
mp 543 4358 4364
intro 4365
mp 530 486 486
intro 4367
intro 4368
mp 545 486 4369
intro 4370
dne 4371
mp 530 4366 4372
intro 4373
mp 546 486 486
intro 4375
intro 4376
mp 548 486 4377
intro 4378
dne 4379
mp 546 4374 4380
intro 4381
mp 548 486 4253
intro 4383
dne 4384
mp 85 4382 4385
intro 4386
mp 549 4387 486
mp 865 486 4388
intro 4389
gen 4390
mp 551 486 4391
intro 4392
dne 4393
mp 838 486 4394
intro 4395
gen 4396
mp 554 811 4397
intro 4398
dne 4399
intro 4400
= 0 260
= 487 350
imp 4403 86
all 4404
imp 4405 86
imp 491 2128
spec 174 0 486
spec 4407 260 4408
= 487 420
imp 4410 86
all 4411
imp 4412 86
= 421 5
imp 4414 86
all 4415
imp 4416 86
imp 4417 491
imp 4413 4418
= 487 17
imp 4420 86
all 4421
imp 4422 86
imp 105 491
imp 4423 4424
all 4425
spec 122 51 486
spec 4426 420 4427
spec 4419 260 4428
= 2 51
imp 4430 86
all 4431
imp 4432 86
= 487 6
imp 4434 86
all 4435
imp 4436 86
imp 99 4437
spec 160 0 486
spec 4438 51 4439
spec 99 51 486
mp 4433 4440 4441
mp 4413 4429 4442
mp 442 4443 486
mp 4406 4409 4444
= 1 350
refl 260
law 4447
subst 4446 260 0 486 4448
mp 4402 4445 4449
intro 4450
mp 522 4401 4451
mp 520 486 4452
intro 4453
gen 4454
mp 485 486 4455
intro 4456
dne 4457
intro 4458
intro 4459
intro 4460
intro 4461
intro 4462
gen 4463
gen 4464
gen 4465
gen 4466
gen 4467
gen 4468
intro 4469
intro 4470
intro 4471
* 492 1
= 4473 124
imp 4474 86
all 4475
= 1826 124
imp 4477 86
all 4478
= 535 124
imp 4480 86
all 4481
= 565 532
imp 4483 86
all 4484
imp 4485 86
= 532 526
s 562
+ 4488 1
= 4489 532
imp 4490 86
all 4491
imp 4492 86
s 497
+ 4494 1
= 4495 5
imp 4496 86
all 4497
imp 4498 86
= 562 1
imp 4500 86
imp 4499 4501
spec 174 532 486
spec 4502 526 4503
mp 4493 4504 486
= 532 51
imp 4506 86
= 56 562
imp 4508 86
all 4509
imp 4510 86
= 1 532
imp 431 4512
imp 4511 4513
= 421 532
imp 4515 86
all 4516
imp 4517 86
all 4514
imp 4519 86
imp 4518 4520
mp 4519 486 486
intro 4522
intro 4523
mp 4521 486 4524
intro 4525
dne 4526
spec 4514 532 4527
mp 4486 4528 486
= 51 532
= 421 562
imp 4531 86
all 4532
imp 4533 86
= 51 1
imp 4535 86
imp 4417 4536
spec 174 51 486
spec 4537 532 4538
mp 4534 4539 486
= 1 562
refl 532
law 4542
subst 4541 532 51 486 4543
mp 4530 4540 4544
intro 4545
mp 4507 4529 4546
mp 4487 4505 4547
intro 4548
* 532 402
= 4550 526
spec 4484 402 486
= 562 178
imp 4553 86
all 4554
= 532 0
imp 4556 86
spec 183 532 486
= 0 532
= 487 562
imp 4560 86
all 4561
imp 4562 86
spec 4407 532 4408
spec 4419 532 4428
mp 4413 4565 4442
mp 4534 4566 486
mp 4563 4564 4567
subst 4541 532 0 486 4543
mp 4559 4568 4569
intro 4570
mp 4557 4558 4571
+ 654 397
+ 4573 398
+ 4574 391
* 562 4575
= 4576 532
* 4576 178
* 532 178
= 4578 4579
* 497 2907
* 4581 178
* 562 178
= 4582 4583
= 4581 562
imp 4584 4585
+ 2923 2904
+ 4587 654
+ 4588 397
* 702 4589
* 4590 178
= 4591 206
= 4590 5
imp 4592 4593
all 4594
spec 214 4576 486
spec 4595 532 4596
spec 4586 1 4597
* 4581 1
= 4599 565
* 4581 497
= 4601 1
+ 689 2922
+ 4603 2923
+ 4604 2904
* 532 562
+ 687 689
+ 4607 2922
+ 4608 2923
= 4609 1
* 1 497
= 594 4611
spec 63 562 486
spec 4612 532 4613
subst 4610 3121 4606 4614 486
= 1 4609
* 4576 562
+ 401 689
+ 4618 2922
+ 4619 2923
= 4620 4601
= 1 2976
refl 2982
law 4623
subst 4622 2982 526 486 4624
refl 526
law 4626
subst 4512 526 2982 4625 4627
* 2976 2976
+ 4629 401
+ 4630 2922
+ 4631 2923
= 4632 4601
* 562 109
= 1 526
= 1 2988
refl 4634
law 4637
subst 4636 4634 492 486 4638
refl 492
law 4640
subst 4635 492 4634 4639 4641
* 2988 2988
+ 4629 4643
+ 4644 401
+ 4645 2923
= 4646 4601
* 562 17
= 1 492
* 497 109
= 1 4650
refl 4648
law 4652
subst 4651 4648 350 486 4653
refl 350
law 4655
subst 4649 350 4648 4654 4656
* 4650 4650
+ 4644 4658
+ 4659 401
= 4660 4601
* 497 17
= 1 4662
refl 563
law 4664
subst 4663 563 260 486 4665
subst 4446 260 563 4666 4448
* 4662 4662
+ 4659 4668
= 4669 1
* 5 685
* 5 4671
* 17 685
* 17 4673
* 109 685
* 109 4675
* 124 685
* 124 4677
+ 4676 4678
+ 4674 4679
+ 4672 4680
= 1 4601
* 5 562
* 5 4683
* 17 562
* 17 4685
* 109 562
* 109 4687
* 124 562
* 124 4689
+ 4688 4690
+ 4686 4691
+ 4684 4692
* 4693 562
* 17 497
* 17 4695
* 109 497
* 109 4697
* 124 498
* 260 497
* 260 4700
+ 4699 4701
+ 4698 4702
+ 4696 4703
* 4704 497
= 4705 1
* 4684 562
* 4692 562
+ 4707 4708
* 4696 497
* 4703 497
+ 4710 4711
= 4712 1
+ 4672 4708
* 17 684
* 17 4715
+ 4716 4711
+ 4716 1
= 4717 4718
= 4711 1
* 4686 562
* 4691 562
+ 4721 4722
* 4698 497
* 4702 497
+ 4724 4725
= 4726 1
+ 4674 4722
* 109 684
* 109 4729
+ 4730 4725
+ 4730 1
= 4731 4732
= 4725 1
* 4688 562
* 4690 562
+ 4735 4736
* 4699 497
* 4701 497
+ 4738 4739
= 4740 1
+ 4676 4736
* 124 684
* 124 4743
+ 4744 4739
+ 4744 1
= 4745 4746
= 4739 1
* 4689 562
* 124 4749
* 4700 497
* 260 4751
= 4752 263
* 4700 1
* 260 594
= 4754 4755
* 351 1
* 350 56
= 4757 4758
all 4759
spec 83 124 486
spec 4760 562 4761
spec 4756 562 4762
refl 4750
law 4764
subst 4753 4749 4677 4763 4765
* 4701 1
* 260 4754
= 4767 4768
spec 4760 4689 4761
spec 4769 562 4770
subst 4748 4750 4678 4766 4771
refl 4742
law 4773
subst 4747 4736 4678 4772 4774
+ 1 4739
= 4740 4776
= 4738 1
* 4687 562
* 109 4779
* 498 497
* 124 4781
= 4782 296
* 498 1
* 124 594
= 4784 4785
* 261 1
* 260 56
= 4787 4788
all 4789
spec 83 109 486
spec 4790 562 4791
spec 4786 562 4792
refl 4780
law 4794
subst 4783 4779 4675 4793 4795
* 4699 1
* 124 4784
= 4797 4798
spec 4790 4687 4791
spec 4799 562 4800
subst 4778 4780 4676 4796 4801
refl 4737
law 4803
subst 4777 4735 4676 4802 4804
subst 4741 4742 4679 4775 4805
* 4702 1
+ 4797 4767
= 4807 4808
* 260 702
* 260 4810
+ 4811 5
* 4812 1
* 4811 1
+ 4814 56
= 4813 4815
all 4816
spec 77 4688 486
spec 4817 4690 4818
spec 4809 562 4819
subst 4734 4737 4679 4806 4820
refl 4728
law 4822
subst 4733 4722 4679 4821 4823
+ 1 4725
= 4726 4825
= 4724 1
* 4685 562
* 17 4828
* 4697 497
* 109 4830
= 4831 221
* 4697 1
* 109 594
= 4833 4834
* 294 1
* 124 56
= 4836 4837
all 4838
spec 83 17 486
spec 4839 562 4840
spec 4835 562 4841
refl 4829
law 4843
subst 4832 4828 4673 4842 4844
* 4698 1
* 109 4833
= 4846 4847
spec 4839 4685 4840
spec 4848 562 4849
subst 4827 4829 4674 4845 4850
refl 4723
law 4852
subst 4826 4721 4674 4851 4853
subst 4727 4728 4680 4824 4854
* 4703 1
+ 4846 4807
= 4856 4857
* 124 816
+ 4859 5
* 4860 1
* 4859 1
+ 4862 56
= 4861 4863
all 4864
spec 77 4686 486
spec 4865 4691 4866
spec 4858 562 4867
subst 4720 4723 4680 4855 4868
refl 4714
law 4870
subst 4719 4708 4680 4869 4871
+ 1 4711
= 4712 4873
= 4710 1
* 4683 562
* 5 4876
* 4695 497
* 17 4878
= 4879 67
* 4695 1
* 17 594
= 4881 4882
* 132 1
* 109 56
= 4884 4885
all 4886
spec 83 5 486
spec 4887 562 4888
spec 4883 562 4889
refl 4877
law 4891
subst 4880 4876 4671 4890 4892
* 4696 1
* 17 4881
= 4894 4895
spec 4887 4683 4888
spec 4896 562 4897
subst 4875 4877 4672 4893 4898
refl 4709
law 4900
subst 4874 4707 4672 4899 4901
subst 4713 4714 4681 4872 4902
* 4704 1
+ 4894 4856
= 4904 4905
* 109 702
* 109 4907
+ 4908 5
* 4909 1
* 4908 1
+ 4911 56
= 4910 4912
all 4913
spec 77 4684 486
spec 4914 4692 4915
spec 4906 562 4916
subst 4706 4709 4681 4903 4917
= 4601 4611
= 4581 1
+ 397 654
+ 398 4921
+ 391 4922
* 562 4923
+ 654 2904
+ 397 4925
+ 398 4926
* 497 4927
= 4928 1
* 562 391
* 562 4922
+ 4930 4931
* 497 398
* 497 4926
+ 4933 4934
= 4935 1
+ 4684 4931
+ 4696 4934
+ 4696 1
= 4938 4939
= 4934 1
* 562 398
* 562 4921
+ 4942 4943
* 497 397
* 497 4925
+ 4945 4946
= 4947 1
+ 4686 4943
+ 4698 4946
+ 4698 1
= 4950 4951
= 4946 1
* 562 397
* 562 654
+ 4954 4955
* 497 654
* 497 2904
+ 4957 4958
= 4959 1
+ 4688 4955
+ 4699 4958
+ 4699 1
= 4962 4963
= 4958 1
* 124 2982
* 260 2976
= 4967 263
spec 4612 124 4613
refl 4966
law 4970
subst 4968 2982 4689 4969 4971
* 4689 124
spec 4756 124 4762
* 2982 124
* 2976 260
* 1 260
= 4976 4977
refl 4975
law 4979
subst 4978 2982 4689 4969 4980
= 1 4976
* 2976 1
* 497 263
= 4983 4984
* 896 1
* 702 56
= 4986 4987
all 4988
spec 83 562 486
spec 4989 124 4990
spec 4985 124 4991
subst 4982 4975 4955 4992 4980
subst 4965 4975 4973 4981 4993
subst 4965 4973 4966 4974 4994
subst 4965 4966 4690 4972 4995
refl 4961
law 4997
subst 4964 4955 4690 4996 4998
+ 1 4958
= 4959 5000
= 4957 1
* 109 4634
* 124 2988
= 5004 296
spec 4612 109 4613
refl 5003
law 5007
subst 5005 4634 4687 5006 5008
* 4687 109
spec 4786 109 4792
* 4634 109
* 2988 124
* 1 124
= 5013 5014
refl 5012
law 5016
subst 5015 4634 4687 5006 5017
= 1 5013
* 2988 1
* 497 296
= 5020 5021
spec 4989 109 4990
spec 5022 109 5023
subst 5019 5012 4954 5024 5017
subst 5002 5012 5010 5018 5025
subst 5002 5010 5003 5011 5026
subst 5002 5003 4688 5009 5027
refl 4956
law 5029
subst 5001 4954 4688 5028 5030
subst 4960 4961 4691 4999 5031
+ 654 1
* 497 5033
+ 4957 594
= 5034 5035
* 702 8
+ 896 898
= 5037 5038
all 5039
spec 71 562 486
spec 5040 397 5041
spec 5036 654 5042
subst 4953 4956 4691 5032 5043
refl 4949
law 5045
subst 4952 4943 4691 5044 5046
+ 1 4946
= 4947 5048
= 4945 1
* 17 4648
* 109 4650
= 5052 221
spec 4612 17 4613
refl 5051
law 5055
subst 5053 4648 4685 5054 5056
* 4685 17
spec 4835 17 4841
* 4648 17
* 4650 109
* 1 109
= 5061 5062
refl 5060
law 5064
subst 5063 4648 4685 5054 5065
= 1 5061
* 4650 1
* 497 221
= 5068 5069
spec 4989 17 4990
spec 5070 17 5071
subst 5067 5060 4942 5072 5065
subst 5050 5060 5058 5066 5073
subst 5050 5058 5051 5059 5074
subst 5050 5051 4686 5057 5075
refl 4944
law 5077
subst 5049 4942 4686 5076 5078
subst 4948 4949 4692 5047 5079
+ 397 1
* 497 5081
+ 4945 594
= 5082 5083
spec 5040 398 5041
spec 5084 4921 5085
subst 4941 4944 4692 5080 5086
refl 4937
law 5088
subst 4940 4931 4692 5087 5089
+ 1 4934
= 4935 5091
= 4933 1
* 5 563
* 17 4662
= 5095 67
spec 4612 5 4613
refl 5094
law 5098
subst 5096 563 4683 5097 5099
* 4683 5
spec 4883 5 4889
* 563 5
* 4662 17
* 1 17
= 5104 5105
refl 5103
law 5107
subst 5106 563 4683 5097 5108
= 1 5104
* 4662 1
* 497 67
= 5111 5112
spec 4989 5 4990
spec 5113 5 5114
subst 5110 5103 4930 5115 5108
subst 5093 5103 5101 5109 5116
subst 5093 5101 5094 5102 5117
subst 5093 5094 4684 5100 5118
refl 4932
law 5120
subst 5092 4930 4684 5119 5121
subst 4936 4937 4693 5090 5122
+ 398 1
* 497 5124
+ 4933 594
= 5125 5126
spec 5040 391 5041
spec 5127 4922 5128
subst 4929 4932 4693 5123 5129
= 4581 594
= 2907 1
+ 4922 391
+ 4926 398
= 5134 1
+ 391 4921
+ 398 5136
+ 397 5124
+ 398 5081
= 5138 5139
+ 654 8
+ 5 5033
= 5141 5142
all 5143
spec 34 398 486
spec 5144 391 5145
spec 5140 4921 5146
+ 4921 391
+ 398 5148
+ 4925 398
+ 397 5150
= 5151 5081
= 5150 1
+ 391 654
+ 397 5154
+ 654 5124
+ 398 5033
= 5156 5157
+ 2904 8
+ 2904 1
+ 5 5160
= 5159 5161
all 5162
spec 34 397 486
spec 5163 391 5164
spec 5158 654 5165
+ 654 391
+ 397 5167
+ 2904 398
+ 654 5169
= 5170 5033
+ 1 2904
= 5160 5172
spec 15 654 486
spec 5173 391 5174
refl 5168
law 5176
subst 5171 5167 5154 5175 5177
+ 4925 1
+ 654 5160
= 5179 5180
+ 2904 5
+ 5182 1
= 5183 5159
all 5184
spec 23 397 486
spec 5185 654 5186
spec 5181 391 5187
subst 5153 5168 5155 5178 5188
subst 5153 5155 5136 5166 5189
refl 5149
law 5191
subst 5152 5148 5136 5190 5192
+ 4926 1
+ 397 5179
= 5194 5195
+ 654 5
+ 5197 1
= 5198 5141
all 5199
spec 23 398 486
spec 5200 4921 5201
spec 5196 391 5202
subst 5135 5149 5137 5193 5203
subst 5135 5137 4923 5147 5204
+ 1 398
= 2907 5206
= 2906 1
+ 4921 398
+ 4925 397
= 5210 1
+ 398 654
+ 397 5212
+ 654 5081
+ 397 5033
= 5214 5215
spec 5163 398 5164
spec 5216 654 5217
+ 654 398
+ 397 5219
+ 2904 397
+ 654 5221
= 5222 5033
spec 5173 398 5174
refl 5220
law 5225
subst 5223 5219 5212 5224 5226
spec 5181 398 5187
subst 5211 5220 5213 5227 5228
subst 5211 5213 4922 5218 5229
+ 1 397
= 2906 5231
spec 5173 397 5174
refl 4574
law 5234
subst 5232 4573 4921 5233 5235
subst 5208 5209 4922 5230 5236
refl 4575
law 5238
subst 5207 4574 4922 5237 5239
subst 5132 5133 4923 5205 5240
refl 4576
law 5242
subst 5131 4575 4923 5241 5243
subst 4920 4924 4693 5130 5244
refl 4617
law 5246
subst 4919 4576 4693 5245 5247
subst 4602 4694 4681 4918 5248
subst 4682 4617 4681 5249 5247
+ 4680 4672
* 260 684
* 260 5252
+ 4744 5253
+ 4730 5254
+ 5255 4716
= 5256 1
+ 4672 4679
+ 4674 5258
+ 4730 4718
+ 4716 4732
= 5260 5261
* 124 1337
* 124 5263
+ 5264 8
+ 5264 1
+ 5 5266
= 5265 5267
all 5268
spec 34 4674 486
spec 5269 4672 5270
spec 5262 4679 5271
+ 4679 4672
+ 4674 5273
+ 5254 4716
+ 4730 5275
= 5276 4732
= 5275 1
+ 4672 4678
+ 4676 5279
+ 4744 4718
+ 4716 4746
= 5281 5282
* 260 1337
* 260 5284
+ 5285 8
+ 5285 1
+ 5 5287
= 5286 5288
all 5289
spec 34 4676 486
spec 5290 4672 5291
spec 5283 4678 5292
+ 4678 4672
+ 4676 5294
+ 5253 4716
+ 4744 5296
= 5297 4746
+ 5253 1
+ 1 5253
= 5299 5300
spec 15 4678 486
spec 5301 4672 5302
refl 5295
law 5304
subst 5298 5294 5279 5303 5305
+ 5254 1
+ 4744 5299
= 5307 5308
+ 5285 5
+ 5310 1
= 5311 5286
all 5312
spec 23 4676 486
spec 5313 4678 5314
spec 5309 4672 5315
subst 5278 5295 5280 5306 5316
subst 5278 5280 5258 5293 5317
refl 5274
law 5319
subst 5277 5273 5258 5318 5320
+ 5255 1
+ 4730 5307
= 5322 5323
+ 5264 5
+ 5325 1
= 5326 5265
all 5327
spec 23 4674 486
spec 5328 4679 5329
spec 5324 4672 5330
subst 5257 5274 5259 5321 5331
subst 5257 5259 4681 5272 5332
* 563 563
+ 4680 5334
+ 5255 4668
= 5336 5322
= 4668 1
* 4683 4683
* 4695 4695
= 5340 1
* 562 4683
* 5 5342
* 497 4695
* 17 5344
= 5345 67
= 5344 1
* 563 562
* 4662 497
= 5349 4611
refl 5348
law 5351
subst 5350 563 4683 5097 5352
= 1 5349
spec 5113 562 5114
subst 5354 5348 5342 5355 5352
subst 5347 5348 4876 5353 5356
subst 5347 4876 4671 4890 5357
refl 5343
law 5359
subst 5346 5342 4671 5358 5360
spec 4883 4683 4889
subst 5341 5343 4672 5361 5362
* 4683 563
* 4695 4662
= 5365 4881
refl 5364
law 5367
subst 5366 563 4683 5097 5368
* 1 4662
= 4668 5370
refl 5334
law 5372
subst 5371 563 4683 5097 5373
subst 5338 5364 5339 5369 5374
subst 5338 5339 4672 5363 5375
refl 5335
law 5377
subst 5337 5334 4672 5376 5378
+ 1 4668
= 4669 5380
* 2982 2982
* 4634 4634
+ 5382 5383
* 4648 4648
+ 5384 5385
= 4659 1
+ 4679 4674
+ 5254 4730
= 5389 1
+ 4674 4678
+ 4676 5391
+ 4744 4732
+ 4730 4746
= 5393 5394
spec 5290 4674 5291
spec 5395 4678 5396
+ 4678 4674
+ 4676 5398
+ 5253 4730
+ 4744 5400
= 5401 4746
spec 5301 4674 5302
refl 5399
law 5404
subst 5402 5398 5391 5403 5405
spec 5309 4674 5315
subst 5390 5399 5392 5406 5407
subst 5390 5392 4680 5397 5408
+ 4679 5385
+ 5254 4658
= 5411 5307
= 4658 1
* 4685 4685
* 4697 4697
= 5415 1
* 562 4685
* 17 5417
* 497 4697
* 109 5419
= 5420 221
= 5419 1
* 4648 562
* 4650 497
= 5424 4611
refl 5423
law 5426
subst 5425 4648 4685 5054 5427
= 1 5424
spec 5070 562 5071
subst 5429 5423 5417 5430 5427
subst 5422 5423 4828 5428 5431
subst 5422 4828 4673 4842 5432
refl 5418
law 5434
subst 5421 5417 4673 5433 5435
spec 4835 4685 4841
subst 5416 5418 4674 5436 5437
* 4685 4648
* 4697 4650
= 5440 4833
refl 5439
law 5442
subst 5441 4648 4685 5054 5443
* 1 4650
= 4658 5445
refl 5385
law 5447
subst 5446 4648 4685 5054 5448
subst 5413 5439 5414 5444 5449
subst 5413 5414 4674 5438 5450
refl 5410
law 5452
subst 5412 5385 4674 5451 5453
+ 1 4658
= 4659 5455
= 4644 1
+ 4678 4676
spec 5301 4676 5302
+ 4678 5383
+ 5253 4643
= 5461 5299
= 4643 1
* 4687 4687
* 498 498
= 5465 1
* 562 4687
* 109 5467
* 497 498
* 124 5469
= 5470 296
= 5469 1
* 4634 562
* 2988 497
= 5474 4611
refl 5473
law 5476
subst 5475 4634 4687 5006 5477
= 1 5474
spec 5022 562 5023
subst 5479 5473 5467 5480 5477
subst 5472 5473 4779 5478 5481
subst 5472 4779 4675 4793 5482
refl 5468
law 5484
subst 5471 5467 4675 5483 5485
spec 4786 4687 4792
subst 5466 5468 4676 5486 5487
* 4687 4634
* 498 2988
= 5490 4784
refl 5489
law 5492
subst 5491 4634 4687 5006 5493
* 1 2988
= 4643 5495
refl 5383
law 5497
subst 5496 4634 4687 5006 5498
subst 5463 5489 5464 5494 5499
subst 5463 5464 4676 5488 5500
refl 5460
law 5502
subst 5462 5383 4676 5501 5503
+ 1 4643
= 4644 5505
= 4629 1
* 4689 4689
* 4700 4700
= 5509 1
* 562 4689
* 124 5511
* 497 4700
* 260 5513
= 5514 263
= 5513 1
* 2982 562
* 2976 497
= 5518 4611
refl 5517
law 5520
subst 5519 2982 4689 4969 5521
= 1 5518
spec 4985 562 4991
subst 5523 5517 5511 5524 5521
subst 5516 5517 4749 5522 5525
subst 5516 4749 4677 4763 5526
refl 5512
law 5528
subst 5515 5511 4677 5527 5529
spec 4756 4689 4762
subst 5510 5512 4678 5530 5531
* 4689 2982
* 4700 2976
= 5534 4754
refl 5533
law 5536
subst 5535 2982 4689 4969 5537
* 1 2976
= 4629 5539
refl 5382
law 5541
subst 5540 2982 4689 4969 5542
subst 5507 5533 5508 5538 5543
subst 5507 5508 4678 5532 5544
refl 5384
law 5546
subst 5506 5382 4678 5545 5547
subst 5457 5460 5458 5504 5548
subst 5457 5458 4679 5459 5549
refl 5386
law 5551
subst 5456 5384 4679 5550 5552
subst 5387 5410 5388 5454 5553
subst 5387 5388 4680 5409 5554
+ 5386 5334
refl 5556
law 5557
subst 5381 5386 4680 5555 5558
subst 4670 5335 5251 5379 5559
subst 4670 5251 4681 5333 5560
subst 4670 4681 4617 5250 5561
subst 4661 563 260 4667 5562
subst 4647 4648 350 4657 5563
subst 4633 4634 492 4642 5564
subst 4621 2982 526 4628 5565
refl 4605
law 5567
subst 4616 4605 4617 5566 5568
subst 4602 4605 4606 4615 5569
subst 4600 562 178 486 5570
mp 4580 4598 5571
mp 4577 486 5572
intro 5573
gen 5574
mp 4555 4572 5575
intro 5576
dne 5577
mp 4551 4552 5578
intro 5579
mp 4486 4549 5580
mp 86 486 5581
intro 5582
gen 5583
mp 4482 486 5584
intro 5585
dne 5586
mp 86 486 5587
intro 5588
gen 5589
mp 4479 486 5590
intro 5591
dne 5592
mp 86 486 5593
intro 5594
gen 5595
mp 4476 486 5596
intro 5597
dne 5598
mp 86 486 5599
intro 5600
gen 5601
mp 453 486 5602
intro 5603
dne 5604
intro 5605
intro 5606
intro 5607
intro 5608
intro 5609
intro 5610
intro 5611
intro 5612
gen 5613
gen 5614
gen 5615
gen 5616
gen 5617
gen 5618
mp 480 4472 5619
intro 5620
= 2 124
imp 5622 86
all 5623
imp 5624 86
= 125 0
imp 5626 86
all 5627
imp 5628 86
= 2551 5
imp 5630 86
all 5631
imp 5632 86
= 8 260
imp 5634 86
all 5635
imp 5636 86
= 124 1
imp 5637 5638
imp 5633 5639
spec 199 109 486
spec 5640 0 5641
= 5033 0
imp 5643 86
all 5644
imp 5645 86
= 125 654
imp 5647 86
all 5648
imp 5649 86
= 2551 2904
imp 5651 86
all 5652
imp 5653 86
= 5160 5
imp 5655 86
all 5656
imp 5657 86
imp 5658 5633
imp 5654 5659
+ 350 1
= 5661 17
imp 5662 86
all 5663
imp 5664 86
= 5661 5
imp 5666 86
all 5667
imp 5668 86
imp 105 5669
imp 5665 5670
all 5671
spec 122 109 486
spec 5672 397 5673
spec 5660 0 5674
spec 395 109 486
mp 5650 5675 5676
+ 4575 1
= 5678 0
imp 5679 86
all 5680
imp 5681 86
= 5033 4575
imp 5683 86
all 5684
imp 5685 86
= 5160 2907
imp 5687 86
all 5688
imp 5689 86
+ 2907 1
= 5691 5
imp 5692 86
all 5693
imp 5694 86
imp 5695 5658
imp 5690 5696
+ 2923 1
= 5698 17
imp 5699 86
all 5700
imp 5701 86
= 5698 5
imp 5703 86
all 5704
imp 5705 86
imp 105 5706
imp 5702 5707
all 5708
spec 122 397 486
spec 5709 402 5710
spec 5697 0 5711
+ 398 391
+ 5713 401
+ 397 5714
= 5715 402
spec 5684 5714 486
+ 654 400
= 5718 1
+ 398 397
+ 391 5720
+ 401 5721
= 1 4575
= 4575 1
+ 5721 401
= 5133 1
+ 401 5720
+ 391 5727
+ 391 1
+ 398 5729
+ 391 5124
= 5730 5731
+ 397 8
+ 5 5081
= 5733 5734
all 5735
spec 34 391 486
spec 5736 401 5737
spec 5732 5720 5738
+ 5720 401
+ 391 5740
= 5149 5124
= 5148 1
+ 401 397
+ 398 5744
+ 397 5729
+ 391 5081
= 5746 5747
spec 5144 401 5145
spec 5748 397 5749
+ 397 401
+ 398 5751
= 5168 5081
+ 1 654
= 5033 5754
spec 15 397 486
spec 5755 401 5756
refl 5752
law 5758
subst 5753 5751 5744 5757 5759
+ 4921 1
= 5761 5215
spec 5200 397 5201
spec 5762 401 5763
subst 5743 5752 5745 5760 5764
subst 5743 5745 5727 5750 5765
refl 5741
law 5767
subst 5742 5740 5727 5766 5768
+ 4922 1
+ 398 5761
= 5770 5771
+ 397 5
+ 5773 1
= 5774 5733
all 5775
spec 23 391 486
spec 5776 5720 5777
spec 5772 401 5778
subst 5726 5741 5728 5769 5779
subst 5726 5728 5722 5739 5780
+ 1 391
= 4575 5782
= 4574 1
+ 5720 391
= 5209 1
+ 391 397
+ 398 5787
spec 5140 397 5146
+ 397 391
+ 398 5790
= 5220 5081
spec 5755 391 5756
refl 5791
law 5794
subst 5792 5790 5787 5793 5795
spec 5762 391 5763
subst 5786 5791 5788 5796 5797
subst 5786 5788 5721 5789 5798
= 4574 5206
spec 5755 398 5756
refl 400
law 5802
subst 5800 399 5720 5801 5803
subst 5784 5785 5721 5799 5804
refl 402
law 5806
subst 5783 400 5721 5805 5807
subst 5724 5725 5722 5781 5808
subst 5723 402 5722 5809 5807
+ 391 398
+ 401 5811
+ 397 5812
+ 654 5721
= 5814 1
+ 397 5811
+ 401 5816
+ 654 5720
+ 391 5818
= 5819 5729
= 5818 1
+ 391 399
+ 398 4573
= 5823 5124
refl 5822
law 5825
subst 5824 399 5720 5801 5826
spec 5158 398 5165
subst 5821 5822 5721 5827 5828
refl 5817
law 5830
subst 5820 5816 5721 5829 5831
+ 654 5729
+ 391 5033
= 5833 5834
spec 5163 401 5164
spec 5835 5811 5836
subst 5815 5817 5722 5832 5837
= 5718 5033
= 400 1
+ 5811 401
= 5785 1
+ 401 398
+ 391 5843
spec 5732 398 5738
+ 398 401
+ 391 5846
= 5791 5124
= 5081 5231
spec 15 398 486
spec 5849 401 5850
refl 5847
law 5852
subst 5848 5846 5843 5851 5853
+ 5720 1
= 5855 5139
spec 5776 398 5777
spec 5856 401 5857
subst 5842 5847 5844 5854 5858
subst 5842 5844 5812 5845 5859
= 400 5782
spec 5849 391 5850
refl 5714
law 5863
subst 5861 5713 5811 5862 5864
subst 5840 5841 5812 5860 5865
refl 5715
law 5867
subst 5839 5714 5812 5866 5868
subst 5719 5813 5722 5838 5869
subst 5719 5722 402 5810 5870
mp 5716 5717 5871
intro 5872
mp 5686 5712 5873
imp 5724 5695
spec 107 402 486
spec 5875 0 5876
mp 403 5877 486
mp 5682 5874 5878
mp 5646 5677 5879
mp 5629 5642 5880
spec 99 109 486
mp 5625 5881 5882
mp 404 486 5883
= 2 109
imp 5885 86
all 5886
imp 5887 86
imp 2593 86
all 5889
imp 5890 86
= 125 5
imp 5892 86
all 5893
imp 5894 86
= 8 124
imp 5896 86
all 5897
imp 5898 86
= 109 1
imp 5899 5900
imp 5895 5901
spec 199 17 486
spec 5902 0 5903
= 5081 0
imp 5905 86
all 5906
imp 5907 86
= 110 397
imp 5909 86
all 5910
imp 5911 86
= 5033 5
imp 5913 86
all 5914
imp 5915 86
imp 5916 5895
imp 5650 5917
= 2551 17
imp 5919 86
all 5920
imp 5921 86
imp 105 5633
imp 5922 5923
all 5924
spec 122 17 486
spec 5925 398 5926
spec 5918 0 5927
spec 395 17 486
mp 5912 5928 5929
= 5081 4575
imp 5931 86
all 5932
imp 5933 86
= 5033 2907
imp 5935 86
all 5936
imp 5937 86
imp 5695 5916
imp 5938 5939
= 5160 17
imp 5941 86
all 5942
imp 5943 86
imp 105 5658
imp 5944 5945
all 5946
spec 122 398 486
spec 5947 402 5948
spec 5940 0 5949
+ 5790 401
+ 398 5951
= 5952 402
spec 5932 5951 486
+ 5219 391
+ 397 5955
= 5956 1
+ 401 5787
+ 398 5958
+ 391 5212
+ 397 5960
= 5961 1
+ 401 5788
+ 391 5213
= 5964 5729
refl 5963
law 5966
subst 5965 5788 5721 5789 5967
spec 5748 5787 5749
subst 5962 5963 5722 5968 5969
= 5956 5081
= 5955 1
+ 5787 401
+ 5212 391
= 5974 1
+ 391 5744
spec 5732 397 5738
+ 391 5751
+ 398 5167
= 5979 5124
refl 5978
law 5981
subst 5980 5751 5744 5757 5982
+ 5212 1
= 5984 5157
spec 5776 397 5777
spec 5985 401 5986
subst 5975 5978 5976 5983 5987
subst 5975 5976 5958 5977 5988
= 5955 5782
refl 5951
law 5991
subst 5990 5790 5787 5793 5992
subst 5972 5973 5958 5989 5993
refl 5952
law 5995
subst 5971 5951 5958 5994 5996
subst 5957 5959 5722 5970 5997
subst 5957 5722 402 5810 5998
mp 5953 5954 5999
intro 6000
mp 5934 5950 6001
mp 5682 6002 5878
mp 5908 5930 6003
mp 5891 5904 6004
spec 99 17 486
mp 5888 6005 6006
mp 405 486 6007
= 2 17
imp 6009 86
all 6010
imp 6011 86
= 25 0
imp 6013 86
all 6014
imp 6015 86
= 8 109
imp 6017 86
all 6018
imp 6019 86
= 17 1
imp 6020 6021
imp 118 6022
spec 199 5 486
spec 6023 0 6024
= 5124 0
imp 6026 86
all 6027
imp 6028 86
= 25 398
imp 6030 86
all 6031
imp 6032 86
= 5081 5
imp 6034 86
all 6035
imp 6036 86
imp 6037 118
imp 5912 6038
= 125 17
imp 6040 86
all 6041
imp 6042 86
imp 105 5895
imp 6043 6044
all 6045
spec 122 5 486
spec 6046 391 6047
spec 6039 0 6048
spec 395 5 486
mp 6033 6049 6050
= 5124 4575
imp 6052 86
all 6053
imp 6054 86
= 5081 2907
imp 6056 86
all 6057
imp 6058 86
imp 5695 6037
imp 6059 6060
= 5033 17
imp 6062 86
all 6063
imp 6064 86
imp 105 5916
imp 6065 6066
all 6067
spec 122 391 486
spec 6068 402 6069
spec 6061 0 6070
+ 399 401
+ 391 6072
= 6073 402
spec 6053 6072 486
+ 4573 391
+ 398 6076
= 6077 1
= 6077 5124
= 6076 1
= 6076 5782
refl 6072
law 6082
subst 6081 399 5720 5801 6083
subst 6080 5740 5727 5766 6084
refl 6073
law 6086
subst 6079 6072 5727 6085 6087
subst 6078 5728 5722 5739 6088
subst 6078 5722 402 5810 6089
mp 6074 6075 6090
intro 6091
mp 6055 6071 6092
mp 5682 6093 5878
mp 6029 6051 6094
mp 6016 6025 6095
spec 99 5 486
mp 6012 6096 6097
mp 406 486 6098
spec 199 1 486
spec 198 0 6100
= 5729 0
imp 6102 86
all 6103
imp 6104 86
= 5124 5
imp 6106 86
all 6107
imp 6108 86
imp 6109 105
imp 6033 6110
spec 122 1 486
spec 121 401 6112
spec 6111 0 6113
spec 395 1 486
mp 395 6114 6115
= 5729 4575
imp 6117 86
all 6118
imp 6119 86
= 5124 2907
imp 6121 86
all 6122
imp 6123 86
imp 5695 6109
imp 6124 6125
= 5081 17
imp 6127 86
all 6128
imp 6129 86
imp 105 6037
imp 6130 6131
all 6132
spec 122 401 486
spec 6133 402 6134
spec 6126 0 6135
+ 401 400
= 6137 402
spec 6118 400 486
+ 391 4574
= 6140 1
= 6140 5729
refl 6137
law 6143
subst 6142 400 5721 5805 6144
subst 6141 5722 402 5810 6145
mp 6138 6139 6146
intro 6147
mp 6120 6136 6148
mp 5682 6149 5878
mp 6105 6116 6150
mp 218 6101 6151
mp 99 6152 2133
mp 176 6099 6153
intro 6154
mp 408 6008 6155
intro 6156
mp 411 5884 6157
intro 6158
intro 6159
gen 6160
gen 6161
gen 6162
gen 6163
mp 419 5621 6164
intro 6165
* 5 51
+ 6167 1
= 6168 391
imp 6169 86
all 6170
imp 6171 86
= 8 6167
imp 6173 86
all 6174
imp 6175 86
* 17 51
= 25 6177
imp 6178 86
all 6179
imp 6180 86
+ 6177 1
= 6182 5
imp 6183 86
all 6184
imp 6185 86
imp 6186 105
imp 6181 6187
spec 121 52 6112
spec 6188 401 6189
= 1 52
spec 107 1 486
spec 106 52 6192
= 1 6167
spec 53 1 486
refl 52
law 6196
subst 6194 52 1 6195 6197
mp 6191 6193 6198
mp 6176 6190 6199
= 5729 391
imp 6201 86
all 6202
imp 6203 86
= 6182 398
imp 6205 86
all 6206
imp 6207 86
imp 6109 6186
imp 6208 6209
* 109 51
+ 6211 1
= 6212 17
imp 6213 86
all 6214
imp 6215 86
= 6212 5
imp 6217 86
all 6218
imp 6219 86
imp 105 6220
imp 6216 6221
all 6222
spec 122 52 486
spec 6223 401 6224
spec 6210 401 6225
= 25 17
imp 6227 86
all 6228
imp 6229 86
= 6182 66
imp 6231 86
all 6232
imp 6233 86
imp 491 6234
imp 6230 6235
= 110 109
imp 6237 86
all 6238
imp 6239 86
+ 708 1
= 6241 132
imp 6242 86
all 6243
imp 6244 86
imp 105 6245
imp 6240 6246
all 6247
spec 141 1 486
spec 140 1 6249
spec 6248 51 6250
spec 6236 1 6251
spec 94 1 486
mp 94 6252 6253
mp 176 486 2734
intro 6255
mp 2128 2134 6256
mp 491 6254 6257
mp 6172 6226 6258
= 401 401
= 391 1
imp 6261 6109
spec 107 401 486
spec 6262 401 6263
refl 401
law 6265
mp 6260 6264 6266
mp 6204 6259 6267
mp 6172 6200 6268
mp 395 486 6269
intro 6270
= 1 401
spec 106 401 6192
* 0 0
= 1 6274
mul0 0
law 6276
refl 6274
law 6278
subst 6275 6274 0 6277 6279
subst 6272 0 1 2725 6280
mp 6272 6273 6281
mp 395 486 6282
intro 6283
mp 177 6271 6284
intro 6285
dne 6286
gen 6287
mp 396 6166 6288
intro 6289
+ 0 296
= 295 6291
imp 6292 86
all 6293
imp 6294 86
imp 6295 86
all 6296
imp 6297 86
* 109 0
+ 17 6299
= 6300 245
imp 6301 86
all 6302
imp 6303 86
spec 6296 0 486
* 17 0
+ 5 6306
+ 0 67
= 6307 6308
spec 6302 1 486
= 6300 1
= 132 1
+ 0 132
= 1 6313
= 6313 1
+ 0 5105
spec 3 5105 486
= 6313 2
= 221 5062
spec 63 17 486
spec 6319 1 6320
refl 6308
law 6322
subst 6318 67 5105 6321 6323
subst 6315 6316 5105 6317 6324
subst 6314 6308 5105 6325 6323
subst 6312 5105 6308 6326 6321
= 1 132
refl 67
law 6329
subst 6328 67 5 486 6330
subst 6021 67 6308 6327 6331
+ 5 0
add0 5
law 6334
= 6300 25
mul0 17
law 6337
refl 6307
law 6339
subst 6336 6306 0 6338 6340
subst 6311 6333 5 6335 6341
subst 6311 5 6308 6332 6342
mp 6309 6310 6343
intro 6344
mp 6304 6305 6345
intro 6346
mp 6298 486 6347
intro 6348
gen 6349
mp 255 486 6350
intro 6351
dne 6352
intro 6353
gen 6354
gen 6355
mp 390 6290 6356
intro 6357
+ 1296 351
= 6359 373
imp 6360 86
all 6361
imp 6362 86
imp 6363 86
all 6364
imp 6365 86
+ 1296 353
= 372 6367
imp 6368 86
all 6369
imp 6370 86
imp 6371 86
all 6372
imp 6373 86
+ 350 124
* 492 5
+ 6375 6376
+ 696 4473
= 6377 6378
imp 6379 86
all 6380
imp 6381 86
imp 6382 86
all 6383
imp 6384 86
+ 696 6376
+ 17 4473
= 6386 6387
imp 6388 86
all 6389
imp 6390 86
imp 6391 86
all 6392
imp 6393 86
= 6377 6387
imp 6395 86
all 6396
imp 6397 86
imp 6398 86
all 6399
imp 6400 86
imp 6394 6401
imp 6385 6402
+ 492 260
* 526 5
+ 6404 6405
+ 109 1826
= 6406 6407
imp 6408 86
all 6409
imp 6410 86
imp 6411 86
all 6412
imp 6413 86
+ 109 6405
+ 17 1826
= 6415 6416
imp 6417 86
all 6418
imp 6419 86
imp 6420 86
all 6421
imp 6422 86
= 6406 6416
imp 6424 86
all 6425
imp 6426 86
imp 6427 86
all 6428
imp 6429 86
imp 6423 6430
imp 6414 6431
all 6432
+ 124 533
= 6434 536
imp 6435 86
all 6436
imp 6437 86
imp 6438 86
all 6439
imp 6440 86
+ 109 533
+ 17 535
= 6442 6443
imp 6444 86
all 6445
imp 6446 86
imp 6447 86
all 6448
imp 6449 86
= 6434 6443
imp 6451 86
all 6452
imp 6453 86
imp 6454 86
all 6455
imp 6456 86
imp 6450 6457
imp 6441 6458
all 6459
all 6460
spec 292 124 486
spec 6461 143 6462
spec 6433 18 6463
spec 6403 25 6464
+ 350 6376
+ 260 4473
= 6466 6467
imp 6468 86
all 6469
imp 6470 86
imp 6471 86
all 6472
imp 6473 86
+ 1988 6376
+ 260 17
+ 6476 4473
= 6475 6477
imp 6478 86
all 6479
imp 6480 86
imp 6481 86
all 6482
imp 6483 86
imp 6474 6484
+ 492 6405
= 6486 6407
imp 6487 86
all 6488
imp 6489 86
imp 6490 86
all 6491
imp 6492 86
+ 3183 6405
+ 320 1826
= 6494 6495
imp 6496 86
all 6497
imp 6498 86
imp 6499 86
all 6500
imp 6501 86
imp 6493 6502
all 6503
+ 318 533
+ 320 535
= 6505 6506
imp 6507 86
all 6508
imp 6509 86
imp 6510 86
all 6511
imp 6512 86
imp 6441 6513
all 6514
all 6515
spec 332 124 486
spec 6516 109 6517
spec 6504 17 6518
spec 6485 5 6519
mp 361 6520 486
mp 6374 6465 6521
+ 124 6376
+ 109 4473
= 6523 6524
imp 6525 86
all 6526
imp 6527 86
imp 6528 86
all 6529
imp 6530 86
+ 334 6376
+ 336 4473
= 6532 6533
imp 6534 86
all 6535
imp 6536 86
imp 6537 86
all 6538
imp 6539 86
imp 6531 6540
+ 260 6405
= 6542 6407
imp 6543 86
all 6544
imp 6545 86
imp 6546 86
all 6547
imp 6548 86
+ 17 260
+ 6550 6405
+ 336 1826
= 6551 6552
imp 6553 86
all 6554
imp 6555 86
imp 6556 86
all 6557
imp 6558 86
imp 6549 6559
all 6560
+ 334 533
+ 336 535
= 6562 6563
imp 6564 86
all 6565
imp 6566 86
imp 6567 86
all 6568
imp 6569 86
imp 6441 6570
all 6571
all 6572
spec 348 124 486
spec 6573 5 6574
spec 6561 1 6575
spec 6541 17 6576
mp 370 6577 486
mp 6366 6522 6578
intro 6579
intro 6580
gen 6581
gen 6582
gen 6583
gen 6584
gen 6585
mp 387 6358 6586
intro 6587
+ 109 260
+ 6589 351
+ 109 124
+ 6591 353
= 6590 6592
imp 6593 86
all 6594
imp 6595 86
imp 6596 86
all 6597
imp 6598 86
+ 124 350
+ 6600 6376
+ 124 260
+ 6602 4473
= 6601 6603
imp 6604 86
all 6605
imp 6606 86
imp 6607 86
all 6608
imp 6609 86
* 350 17
+ 6589 6611
= 6612 6592
imp 6613 86
all 6614
imp 6615 86
spec 6608 5 486
spec 6614 1 486
= 6612 1
+ 17 262
+ 260 6611
+ 109 6621
= 6622 1
+ 17 264
+ 124 351
+ 109 6625
= 6626 1
+ 4977 336
+ 6591 351
= 1 6629
= 6629 1
+ 336 4977
* 5 350
+ 6591 6633
= 6634 1
+ 4977 109
+ 17 6636
+ 6633 1
+ 109 6638
+ 6633 110
= 6639 6640
+ 124 8
+ 5 125
= 6642 6643
all 6644
spec 34 17 486
spec 6645 4977 6646
spec 6641 109 6647
+ 109 4977
+ 17 6649
+ 124 6633
+ 109 6651
= 6652 110
+ 1 124
= 125 6654
spec 15 109 486
spec 6655 4977 6656
refl 6650
law 6658
subst 6653 6649 6636 6657 6659
+ 6591 1
+ 109 125
= 6661 6662
+ 124 5
+ 6664 1
= 6665 6642
all 6666
spec 23 17 486
spec 6667 109 6668
spec 6663 4977 6669
subst 6635 6650 6637 6660 6670
subst 6635 6637 6628 6648 6671
= 6629 6661
* 1 350
= 353 6674
spec 63 260 486
spec 6675 1 6676
refl 337
law 6678
subst 6673 263 4977 6677 6679
subst 6631 6632 6628 6672 6680
subst 6630 337 6628 6681 6679
= 6626 110
= 6625 1
= 6625 125
refl 264
law 6686
subst 6685 263 4977 6677 6687
subst 6684 6649 6636 6657 6688
refl 6624
law 6690
subst 6683 264 6636 6689 6691
subst 6627 6637 6628 6648 6692
subst 6627 6628 337 6682 6693
= 6622 110
refl 6620
law 6696
subst 6695 262 264 486 6697
subst 6623 6624 337 6694 6698
* 5 260
+ 6700 334
= 1 6622
+ 6700 124
+ 17 6703
* 17 350
+ 6705 1
+ 109 6706
+ 6705 110
= 6707 6708
spec 6645 6700 6646
spec 6709 124 6710
= 6621 1
+ 124 6700
+ 1 260
= 2551 6714
spec 15 124 486
spec 6715 6700 6716
= 6621 2551
spec 6675 5 6676
refl 262
law 6720
subst 6718 261 6700 6719 6721
subst 6712 6713 6703 6717 6722
subst 6695 262 6703 6723 6697
subst 6623 6704 6701 6711 6724
subst 6702 6620 6701 6725 6697
+ 334 6700
+ 6589 6705
= 6728 1
+ 17 6713
+ 260 6705
+ 109 6731
= 6732 110
refl 6730
law 6734
subst 6733 6713 6703 6717 6735
+ 6589 1
+ 109 2551
= 6737 6738
spec 6667 124 6668
spec 6739 6700 6740
subst 6729 6730 6704 6736 6741
subst 6729 6704 6701 6711 6742
= 6612 6737
refl 335
law 6745
subst 6744 261 6700 6719 6746
subst 6619 6727 6701 6743 6747
subst 6619 6701 6620 6726 6748
subst 6619 6620 337 6699 6749
mp 338 6618 6750
intro 6751
mp 6616 6617 6752
intro 6753
mp 6610 486 6754
intro 6755
gen 6756
mp 267 486 6757
intro 6758
dne 6759
mp 6599 486 6760
intro 6761
gen 6762
mp 270 486 6763
intro 6764
dne 6765
intro 6766
gen 6767
gen 6768
gen 6769
gen 6770
mp 349 6588 6771
intro 6772
+ 371 6611
= 6774 6367
imp 6775 86
all 6776
imp 6777 86
spec 6383 5 486
spec 6776 1 486
= 6774 1
+ 262 17
+ 6621 109
= 6783 1
+ 264 17
+ 6625 109
= 6786 1
= 1 6359
= 6359 1
+ 1 351
= 6359 6790
spec 6655 17 6656
refl 321
law 6793
subst 6791 320 336 6792 6794
subst 6789 337 6632 6680 6795
subst 6789 6632 6628 6672 6796
subst 6788 321 6628 6797 6794
+ 6636 17
+ 6633 124
+ 6800 109
= 6801 1
+ 4977 320
+ 6633 1296
= 6804 6638
refl 6803
law 6806
subst 6805 320 336 6792 6807
+ 6800 1
+ 6633 125
= 6809 6810
* 17 492
+ 6812 5
+ 6813 1
+ 6812 8
= 6814 6815
all 6816
spec 23 4977 486
spec 6817 109 6818
spec 6811 17 6819
subst 6802 6803 6628 6808 6820
+ 1 109
= 6786 6822
refl 6785
law 6824
subst 6823 264 6636 6689 6825
subst 6787 6799 6628 6821 6826
subst 6787 6628 321 6798 6827
= 6783 6822
refl 6782
law 6830
subst 6829 262 264 486 6831
subst 6784 6785 321 6828 6832
= 1 6783
+ 6703 17
+ 6705 260
+ 6836 109
= 6837 1
+ 6700 318
+ 6705 371
= 6840 6706
spec 6715 17 6716
refl 6839
law 6843
subst 6841 318 334 6842 6844
+ 6836 1
+ 6705 2551
= 6846 6847
* 109 492
+ 6849 5
+ 6850 1
+ 6849 8
= 6851 6852
all 6853
spec 23 6700 486
spec 6854 124 6855
spec 6848 17 6856
subst 6838 6839 6701 6845 6857
subst 6829 262 6703 6723 6831
subst 6784 6835 6701 6858 6859
subst 6834 6782 6701 6860 6831
+ 1 6611
= 6774 6862
refl 319
law 6864
subst 6863 318 334 6842 6865
subst 6781 335 6727 6747 6866
subst 6781 6727 6701 6743 6867
subst 6781 6701 6782 6861 6868
subst 6781 6782 321 6833 6869
mp 322 6780 6870
intro 6871
mp 6778 6779 6872
intro 6873
mp 6385 486 6874
intro 6875
gen 6876
mp 267 486 6877
intro 6878
dne 6879
mp 6374 486 6880
intro 6881
gen 6882
mp 270 486 6883
intro 6884
dne 6885
intro 6886
gen 6887
gen 6888
gen 6889
gen 6890
mp 333 6773 6891
intro 6892
+ 124 263
= 272 6894
imp 6895 86
all 6896
imp 6897 86
imp 6898 86
all 6899
imp 6900 86
+ 260 353
= 6625 6902
imp 6903 86
all 6904
imp 6905 86
imp 6906 86
all 6907
imp 6908 86
spec 6907 1 486
= 297 295
spec 6896 5 486
* 260 17
+ 124 6913
= 1 6914
refl 295
law 6916
subst 6915 295 297 486 6917
mp 6911 6912 6918
intro 6919
mp 6898 6910 6920
intro 6921
mp 6909 486 6922
intro 6923
gen 6924
mp 300 486 6925
intro 6926
dne 6927
mp 6901 486 6928
intro 6929
gen 6930
mp 303 486 6931
intro 6932
dne 6933
intro 6934
gen 6935
gen 6936
gen 6937
mp 317 6893 6938
intro 6939
= 352 623
imp 6941 86
all 6942
imp 6943 86
imp 6944 86
all 6945
imp 6946 86
+ 124 4473
= 6466 6948
imp 6949 86
all 6950
imp 6951 86
imp 6952 86
all 6953
imp 6954 86
+ 260 6376
= 6956 6948
imp 6957 86
all 6958
imp 6959 86
imp 6960 86
all 6961
+ 260 1826
= 6486 6963
imp 6964 86
all 6965
imp 6966 86
imp 6967 86
all 6968
imp 6969 86
+ 526 533
+ 350 535
= 6971 6972
imp 6973 86
all 6974
imp 6975 86
imp 6976 86
all 6977
imp 6978 86
* 526 318
+ 492 6980
= 6981 6963
imp 6982 86
all 6983
imp 6984 86
spec 6977 143 486
* 492 143
+ 350 6987
* 492 25
+ 124 6989
= 6988 6990
spec 6983 25 486
= 6981 1
* 492 109
+ 350 6994
+ 6995 6376
+ 492 2957
* 526 17
+ 6997 6998
= 6999 1
+ 260 3191
+ 7001 6376
* 526 109
+ 350 7003
+ 7004 6998
= 7005 1
+ 6956 3191
+ 350 6998
+ 7008 7003
= 7009 1
+ 6948 3191
+ 6542 7003
= 7012 1
* 1 492
+ 6812 124
+ 7014 7015
* 526 143
+ 260 7017
= 1 7018
= 7018 1
+ 7014 6812
+ 124 7021
* 5 526
* 109 526
+ 7023 7024
+ 260 7025
= 7026 1
+ 124 6812
+ 7014 7028
+ 260 7024
+ 7023 7030
+ 7023 1
= 7031 7032
spec 6715 6812 6716
refl 7029
law 7035
subst 7033 7028 7015 7034 7036
+ 260 7032
+ 7023 2551
= 7038 7039
+ 350 8
+ 5 5661
= 7041 7042
all 7043
spec 34 124 486
spec 7044 7014 7045
spec 7040 6812 7046
subst 7027 7029 7016 7037 7047
= 7018 2551
= 7017 1
* 492 42
+ 5 109
* 526 7052
= 7053 1
+ 4473 3191
+ 6405 7003
= 7056 1
+ 7014 3191
+ 7023 7003
= 7059 7032
* 1 526
= 1826 7061
spec 63 492 486
spec 7062 17 7063
refl 7058
law 7065
subst 7060 3191 6812 7064 7066
+ 1 7003
= 7056 7068
spec 7062 1 7063
refl 7055
law 7071
subst 7069 4473 7014 7070 7072
subst 7057 7058 7021 7067 7073
* 526 8
+ 6405 1826
= 7075 7076
* 532 8
+ 533 535
= 7078 7079
all 7080
spec 71 492 486
spec 7081 1 7082
spec 7077 17 7083
subst 7054 7055 7021 7074 7084
= 7017 1826
= 110 6822
spec 15 17 486
spec 7087 1 7088
refl 6989
law 7090
subst 7086 25 42 7089 7091
subst 7050 7051 7021 7085 7092
refl 6990
law 7094
subst 7049 6989 7021 7093 7095
subst 7020 7022 7016 7048 7096
subst 7019 6990 7016 7097 7095
+ 7014 124
+ 7099 6812
+ 7023 260
+ 7101 7024
= 7102 1
+ 7101 1
= 7104 7039
* 17 532
+ 7106 5
+ 7107 1
+ 7106 8
= 7108 7109
all 7110
spec 23 7014 486
spec 7111 124 7112
spec 7105 6812 7113
subst 7103 7029 7016 7037 7114
+ 7099 3191
+ 7101 7003
= 7117 7104
refl 7116
law 7119
subst 7118 3191 6812 7064 7120
= 7012 7068
= 6542 1
+ 124 7014
spec 6715 7014 6716
= 6542 2551
refl 6948
law 7127
subst 7126 4473 7014 7070 7128
subst 7123 7124 7099 7125 7129
refl 7011
law 7131
subst 7122 6948 7099 7130 7132
subst 7013 7116 7100 7121 7133
subst 7013 7100 7016 7115 7134
subst 7013 7016 6990 7098 7135
= 7009 7068
refl 7007
law 7138
subst 7137 6956 6948 486 7139
subst 7010 7011 6990 7136 7140
* 5 492
+ 6812 260
+ 7142 7143
= 1 7009
+ 7142 260
+ 7146 6812
* 17 526
+ 7148 350
+ 7149 7024
= 7150 1
+ 260 6812
+ 7142 7152
+ 350 7024
+ 7148 7154
+ 7148 1
= 7155 7156
+ 1 350
= 5661 7158
spec 15 260 486
spec 7159 6812 7160
refl 7153
law 7162
subst 7157 7152 7143 7161 7163
+ 7149 1
+ 7148 5661
= 7165 7166
* 109 532
+ 7168 5
+ 7169 1
+ 7168 8
= 7170 7171
all 7172
spec 23 7142 486
spec 7173 260 7174
spec 7167 6812 7175
subst 7151 7153 7144 7164 7176
+ 7146 3191
+ 7149 7003
= 7179 7165
refl 7178
law 7181
subst 7180 3191 6812 7064 7182
= 7008 1
+ 260 7142
spec 7159 7142 7160
= 7008 5661
spec 7062 5 7063
refl 6956
law 7189
subst 7187 6376 7142 7188 7190
subst 7184 7185 7146 7186 7191
subst 7137 6956 7146 7192 7139
subst 7010 7178 7147 7183 7193
subst 7010 7147 7144 7177 7194
subst 7145 7007 7144 7195 7139
+ 7143 7142
+ 7024 350
+ 7198 7148
= 7199 1
+ 6812 7146
+ 7024 7156
+ 7024 1
+ 7148 7203
= 7202 7204
* 124 532
+ 7206 8
+ 7206 1
+ 5 7208
= 7207 7209
all 7210
spec 34 6812 486
spec 7211 7142 7212
spec 7205 260 7213
+ 6812 7185
+ 350 7148
+ 7024 7216
= 7217 7203
refl 7215
law 7219
subst 7218 7185 7146 7186 7220
+ 7198 1
+ 7024 5661
= 7222 7223
+ 7206 5
+ 7225 1
= 7226 7207
all 7227
spec 23 6812 486
spec 7228 260 7229
spec 7224 7142 7230
subst 7200 7215 7201 7221 7231
subst 7200 7201 7144 7214 7232
+ 7143 6376
+ 7198 6998
= 7235 7222
refl 7234
law 7237
subst 7236 6376 7142 7188 7238
+ 1 6998
= 7005 7240
= 7004 1
= 7004 5661
refl 7001
law 7244
subst 7243 3191 6812 7064 7245
subst 7242 7152 7143 7161 7246
refl 7002
law 7248
subst 7241 7001 7143 7247 7249
subst 7006 7234 7197 7239 7250
subst 7006 7197 7144 7233 7251
subst 7006 7144 7007 7196 7252
subst 7006 7007 6990 7141 7253
= 6999 7240
refl 6996
law 7256
subst 7255 6995 7001 486 7257
subst 7000 7002 6990 7254 7258
+ 6849 350
+ 7142 7260
= 1 6999
+ 7260 7142
* 124 526
+ 7264 492
+ 7265 7148
= 7266 1
+ 7142 350
+ 6849 7268
+ 7264 7156
+ 7264 1
+ 7148 7271
= 7270 7272
* 260 532
+ 7274 8
+ 7274 1
+ 5 7276
= 7275 7277
all 7278
spec 34 6849 486
spec 7279 7142 7280
spec 7273 350 7281
+ 350 7142
+ 6849 7283
+ 492 7148
+ 7264 7285
= 7286 7271
+ 1 492
= 2513 7288
spec 15 350 486
spec 7289 7142 7290
refl 7284
law 7292
subst 7287 7283 7268 7291 7293
+ 7265 1
+ 7264 2513
= 7295 7296
+ 7274 5
+ 7298 1
= 7299 7275
all 7300
spec 23 6849 486
spec 7301 350 7302
spec 7297 7142 7303
subst 7267 7284 7269 7294 7304
subst 7267 7269 7261 7282 7305
+ 7260 6376
+ 7265 6998
= 7308 7295
refl 7307
law 7310
subst 7309 6376 7142 7188 7311
= 6997 1
+ 350 6849
spec 7289 6849 7290
= 6997 2513
spec 7062 109 7063
refl 6995
law 7318
subst 7316 6994 6849 7317 7319
subst 7313 7314 7260 7315 7320
subst 7255 6995 7260 7321 7257
subst 7000 7307 7263 7312 7322
subst 7000 7263 7261 7306 7323
subst 7262 6996 7261 7324 7257
+ 7142 6849
+ 350 7326
+ 7148 7264
+ 492 7328
= 7329 1
+ 7142 7314
+ 492 7264
+ 7148 7332
= 7333 7156
refl 7331
law 7335
subst 7334 7314 7260 7315 7336
+ 492 7156
+ 7148 2513
= 7338 7339
+ 526 8
+ 526 1
+ 5 7342
= 7341 7343
all 7344
spec 34 350 486
spec 7345 7142 7346
spec 7340 6849 7347
subst 7330 7331 7261 7337 7348
= 6981 2513
= 6980 1
* 492 7052
* 526 334
= 7353 1
+ 6376 6994
+ 6998 2957
= 7356 1
+ 7142 6994
+ 7148 2957
= 7359 7156
refl 7358
law 7361
subst 7360 6994 6849 7317 7362
+ 1 2957
= 7356 7364
refl 7355
law 7366
subst 7365 6376 7142 7188 7367
subst 7357 7358 7326 7363 7368
* 526 25
+ 6998 1826
= 7370 7371
spec 7081 5 7082
spec 7372 109 7373
subst 7354 7355 7326 7369 7374
= 6980 1826
spec 6655 5 6656
refl 6987
law 7378
subst 7376 143 7052 7377 7379
subst 7351 7352 7326 7375 7380
refl 6988
law 7382
subst 7350 6987 7326 7381 7383
subst 6993 7327 7261 7349 7384
subst 6993 7261 6996 7325 7385
subst 6993 6996 6990 7259 7386
mp 6991 6992 7387
intro 7388
mp 6985 6986 7389
intro 7390
mp 6979 486 7391
intro 7392
gen 7393
mp 6959 486 7394
intro 7395
dne 7396
mp 6970 486 7397
intro 7398
gen 7399
mp 6962 486 7400
intro 7401
dne 7402
mp 6955 486 7403
intro 7404
gen 7405
mp 267 486 7406
intro 7407
dne 7408
mp 6947 486 7409
intro 7410
gen 7411
mp 270 486 7412
intro 7413
dne 7414
intro 7415
intro 7416
gen 7417
gen 7418
gen 7419
gen 7420
mp 293 6940 7421
intro 7422
+ 109 130
= 296 7424
imp 7425 86
all 7426
imp 7427 86
= 296 130
imp 7429 86
all 7430
imp 7431 86
= 263 5
imp 7433 86
all 7434
imp 7435 86
= 263 6664
imp 7437 86
all 7438
imp 7439 86
= 263 124
imp 7441 86
all 7442
imp 7443 86
imp 7440 7444
imp 7436 7445
= 353 18
imp 7447 86
all 7448
imp 7449 86
imp 7450 462
imp 466 7451
all 7452
spec 242 109 486
spec 7453 17 7454
spec 7446 132 7455
= 132 132
spec 7430 5 486
refl 132
law 7459
mp 7457 7458 7460
intro 7461
mp 7432 7456 7462
= 221 244
spec 7426 1 486
= 294 1
= 1 7424
refl 244
law 7468
subst 7467 244 245 486 7469
+ 0 294
= 1 7471
= 7471 1
+ 0 5062
spec 3 5062 486
= 7471 2
= 296 5014
spec 63 109 486
spec 7477 1 7478
refl 245
law 7480
subst 7476 221 5062 7479 7481
subst 7473 7474 5062 7475 7482
subst 7472 245 5062 7483 7481
subst 7466 5062 245 7484 7479
subst 7466 245 244 7470 7485
mp 7464 7465 7486
intro 7487
mp 7428 7463 7488
mp 674 486 7489
intro 7490
gen 7491
mp 248 486 7492
intro 7493
dne 7494
mp 225 486 7495
intro 7496
gen 7497
mp 251 486 7498
intro 7499
dne 7500
intro 7501
gen 7502
gen 7503
mp 259 7423 7504
intro 7505
+ 5 17
= 221 7507
imp 7508 86
all 7509
imp 7510 86
= 296 17
imp 7512 86
all 7513
imp 7514 86
= 296 18
imp 7516 86
all 7517
imp 7518 86
= 296 5
imp 7520 86
all 7521
imp 7522 86
imp 7519 7523
imp 7515 7524
= 263 17
imp 7526 86
all 7527
imp 7528 86
= 263 18
imp 7530 86
all 7531
imp 7532 86
imp 7533 7436
imp 7529 7534
all 7535
spec 237 17 486
spec 7536 1 7537
spec 7525 5 7538
mp 233 7539 486
= 25 42
spec 15 5 486
spec 7541 1 7542
subst 7523 8 13 7543 486
mp 7511 7540 7544
intro 7545
intro 7546
gen 7547
gen 7548
gen 7549
mp 243 7506 7550
intro 7551
= 296 320
imp 7553 86
all 7554
= 263 109
imp 7556 86
all 7557
imp 7558 86
+ 1296 1
= 7560 124
imp 7561 86
all 7562
imp 7563 86
= 1 109
refl 17
law 7566
subst 7565 17 0 486 7567
spec 89 124 486
subst 466 0 17 7568 7569
intro 7570
spec 219 17 486
+ 0 124
= 6661 7573
imp 7574 86
all 7575
imp 7576 86
+ 0 5
= 6665 7578
imp 7579 86
all 7580
imp 7581 86
imp 7582 5629
+ 260 5
+ 7584 1
= 7585 18
imp 7586 86
all 7587
imp 7588 86
imp 7589 5922
all 7590
spec 151 17 486
spec 7591 0 7592
spec 7583 109 7593
= 7560 7573
imp 7595 86
all 7596
imp 7597 86
= 6661 1296
imp 7599 86
all 7600
imp 7601 86
+ 6602 1
= 7603 696
imp 7604 86
all 7605
imp 7606 86
+ 696 1
= 7608 5
imp 7609 86
all 7610
imp 7611 86
= 7603 5
imp 7613 86
all 7614
imp 7615 86
imp 7612 7616
imp 7607 7617
+ 0 109
+ 260 350
+ 7620 1
= 7621 17
imp 7622 86
all 7623
imp 7624 86
= 7621 5
imp 7626 86
all 7627
imp 7628 86
imp 105 7629
imp 7625 7630
all 7631
spec 122 336 486
spec 7632 320 7633
spec 7618 7619 7634
= 336 320
= 6591 1
imp 7637 7616
spec 107 336 486
spec 7638 320 7639
= 1 1296
refl 320
law 7642
subst 7641 320 336 6792 7643
mp 7636 7640 7644
mp 7602 7635 7645
= 125 7573
imp 7647 86
all 7648
imp 7649 86
= 7608 260
imp 7651 86
all 7652
imp 7653 86
imp 5633 7612
imp 7654 7655
+ 1293 1
= 7657 17
imp 7658 86
all 7659
imp 7660 86
= 7657 5
imp 7662 86
all 7663
imp 7664 86
imp 105 7665
imp 7661 7666
all 7667
spec 122 320 486
spec 7668 109 7669
spec 7656 7619 7670
mp 7564 7671 486
= 109 7619
imp 5638 5633
spec 107 109 486
spec 7674 7619 7675
= 1 7573
spec 3 109 486
refl 7619
law 7679
subst 7677 7619 109 7678 7680
mp 7673 7676 7681
mp 7650 7672 7682
mp 7598 7646 7683
mp 7577 7594 7684
mp 5891 7572 7685
mp 405 7571 7686
intro 7687
+ 261 1
= 7689 124
imp 7690 86
all 7691
imp 7692 86
= 7560 261
imp 7694 86
all 7695
imp 7696 86
= 7608 6611
imp 7698 86
all 7699
imp 7700 86
+ 6611 1
= 7702 5
imp 7703 86
all 7704
imp 7705 86
imp 7706 7612
imp 7701 7707
spec 7668 296 7669
spec 7708 109 7709
= 320 296
= 1296 1
imp 7712 7612
spec 107 320 486
spec 7713 296 7714
= 1 261
refl 296
law 7717
subst 7716 296 320 486 7718
mp 7711 7715 7719
mp 7697 7710 7720
+ 6913 1
= 7722 124
imp 7723 86
all 7724
imp 7725 86
= 7689 6913
imp 7727 86
all 7728
imp 7729 86
* 350 109
= 7702 7731
imp 7732 86
all 7733
imp 7734 86
+ 7731 1
= 7736 5
imp 7737 86
all 7738
imp 7739 86
imp 7740 7706
imp 7735 7741
+ 6994 1
= 7743 17
imp 7744 86
all 7745
imp 7746 86
= 7743 5
imp 7748 86
all 7749
imp 7750 86
imp 105 7751
imp 7747 7752
all 7753
spec 122 296 486
spec 7754 294 7755
spec 7742 109 7756
= 2551 260
imp 7758 86
all 7759
imp 7760 86
= 5661 350
imp 7762 86
all 7763
imp 7764 86
= 7702 351
imp 7766 86
all 7767
imp 7768 86
imp 105 7769
imp 7765 7770
= 2513 492
imp 7772 86
all 7773
imp 7774 86
+ 3191 1
= 7776 6376
imp 7777 86
all 7778
imp 7779 86
imp 105 7780
imp 7775 7781
all 7782
= 7342 109
imp 7784 86
all 7785
imp 7786 86
+ 6998 1
= 7788 132
imp 7789 86
all 7790
imp 7791 86
imp 105 7792
imp 7787 7793
all 7794
all 7795
spec 141 124 486
spec 7796 124 7797
spec 7783 1 7798
spec 7771 5 7799
spec 94 124 486
mp 7761 7800 7801
imp 118 86
imp 7803 6020
spec 191 5 486
spec 7804 1 7805
mp 185 7806 486
mp 189 7802 7807
mp 7730 7757 7808
= 294 109
= 6913 1
imp 7811 7740
spec 107 294 486
spec 7812 109 7813
mp 7810 7814 486
mp 7726 7809 7815
mp 7693 7721 7816
mp 7564 7688 7817
mp 7559 486 7818
intro 7819
spec 452 1 486
= 6894 1296
= 6790 6654
= 351 124
imp 7823 7824
+ 1 3191
= 7826 13
= 3191 5
imp 7827 7828
all 7829
spec 46 263 486
spec 7830 109 7831
spec 7825 124 7832
= 352 1
+ 6913 263
+ 7731 351
= 7836 1
* 260 25
* 350 143
= 7839 1
= 7839 353
refl 7838
law 7842
subst 7841 25 5 486 7843
subst 7840 261 1296 486 7844
= 1 7839
* 350 110
+ 7731 353
= 7847 7848
* 492 8
+ 6376 4473
= 7850 7851
all 7852
spec 71 260 486
spec 7853 17 7854
spec 7849 1 7855
subst 7846 7838 7835 7856 7843
subst 7837 7838 1296 7845 7857
= 352 6790
= 1 7731
refl 6913
law 7861
subst 7860 6913 124 486 7862
refl 6894
law 7864
subst 7859 124 6913 7863 7865
subst 7834 7835 1296 7858 7866
mp 7822 7833 7867
mp 7556 7821 7868
intro 7869
mp 454 486 7870
intro 7871
gen 7872
mp 104 486 7873
intro 7874
dne 7875
mp 7559 486 7876
intro 7877
mp 185 7820 7878
intro 7879
dne 7880
mp 7559 486 7881
intro 7882
gen 7883
mp 7555 486 7884
intro 7885
dne 7886
mp 7515 486 7887
intro 7888
gen 7889
mp 224 486 7890
intro 7891
dne 7892
intro 7893
intro 7894
gen 7895
gen 7896
gen 7897
mp 238 7552 7898
intro 7899
mp 218 6101 486
mp 99 7901 2133
intro 7902
gen 7903
mp 220 7900 7904
intro 7905
imp 114 86
= 1 17
= 206 205
= 25 109
imp 7910 86
all 7911
imp 7912 86
= 110 124
imp 7914 86
all 7915
imp 7916 86
* 109 178
= 205 7918
= 17 109
imp 7919 7920
imp 7917 7921
= 7918 206
= 109 5
imp 7923 7924
imp 6043 7925
all 7926
spec 211 5 486
spec 7927 17 7928
spec 7922 1 7929
imp 5895 86
imp 7931 5899
spec 191 17 486
spec 7932 5 7933
mp 7907 7934 486
mp 7913 7930 7935
* 109 6
= 1 7937
refl 205
law 7939
subst 7938 205 206 486 7940
mp 7909 7936 7941
refl 5
law 7943
subst 7908 5 17 7942 7944
mp 37 486 7945
intro 7946
= 7918 205
= 109 17
imp 7948 7949
imp 129 7950
* 124 178
= 7952 206
= 124 5
imp 7953 7954
imp 5922 7955
all 7956
spec 211 17 486
spec 7957 5 7958
spec 7951 1 7959
mp 114 7960 486
mp 207 7961 486
mp 37 486 7962
intro 7963
mp 7907 7947 7964
intro 7965
dne 7966
intro 7967
gen 7968
gen 7969
gen 7970
mp 215 7906 7971
intro 7972
* 1 6
= 7974 0
= 124 125
+ 124 0
= 1 7977
+ 109 0
add0 109
law 7980
refl 7979
law 7982
subst 7978 7979 109 7981 7983
subst 7976 0 1 2725 7984
subst 5638 110 17 486 7985
intro 7986
+ 61 1
= 7988 0
* 5 17
+ 7990 1
= 7991 0
imp 7992 176
spec 203 61 486
spec 7993 1 7994
+ 7990 5
= 7996 1
* 5 153
= 1 7998
mulS 1 5
law 8000
refl 7974
law 8002
subst 7999 7974 7988 8001 8003
subst 7997 7974 0 486 8004
mp 7989 7995 8005
mp 176 7987 8006
intro 8007
+ 7937 7974
+ 7937 0
= 8009 8010
+ 1 7998
+ 1 0
= 8012 8013
= 7998 0
imp 8014 8015
s 109
* 17 8017
+ 1 8018
= 8019 13
= 8018 5
imp 8020 8021
all 8022
spec 46 7974 486
spec 8023 0 8024
spec 8016 7937 8025
* 124 153
+ 8027 7998
= 8028 1
* 110 6
* 6664 153
= 8031 1
* 17 6
* 109 153
= 8034 1
+ 8027 0
= 1 8036
add0 7937
law 8038
refl 8010
law 8040
subst 8037 8010 7937 8039 8041
= 1 8027
refl 7937
law 8044
subst 8043 7937 8033 486 8045
subst 8035 7937 8010 8042 8046
* 1 153
= 8031 8048
refl 8030
law 8050
subst 8049 110 17 486 8051
subst 8032 8033 8010 8047 8052
* 5 109
+ 8054 109
+ 61 8055
+ 1 8056
= 1 8031
+ 51 5
* 6822 8059
+ 5 124
+ 51 17
* 8061 8062
= 8063 1
+ 1 61
+ 8065 8055
+ 5 7990
+ 8067 1
+ 5 7991
= 8068 8069
spec 23 1 486
spec 22 61 8071
spec 8070 8055 8072
* 1 8059
* 109 8059
+ 8074 8075
* 5 8062
* 124 8062
+ 8077 8078
= 8079 1
+ 8065 8075
+ 8067 8078
= 8082 8068
= 8078 1
+ 109 8054
spec 6655 8054 6656
+ 6211 132
* 124 51
+ 8088 130
= 8089 1
+ 109 132
+ 124 130
= 8092 125
spec 7477 5 7478
refl 8091
law 8095
subst 8093 132 8054 8094 8096
+ 1 130
= 8089 8098
spec 53 109 486
refl 8087
law 8101
subst 8099 6211 109 8100 8102
subst 8090 8091 8085 8097 8103
* 124 487
+ 8088 296
= 8105 8106
* 260 8
+ 261 263
= 8108 8109
all 8110
spec 71 109 486
spec 8111 51 8112
spec 8107 5 8113
subst 8084 8087 8085 8104 8114
subst 8084 8085 8055 8086 8115
refl 8081
law 8117
subst 8083 8075 8055 8116 8118
+ 1 8078
= 8079 8120
= 8077 1
+ 52 61
+ 6167 7990
+ 1 7990
= 8124 8125
refl 8123
law 8127
subst 8126 52 1 6195 8128
* 5 487
+ 6167 56
= 8130 8131
spec 71 1 486
spec 70 51 8133
spec 8132 5 8134
subst 8122 8123 8065 8129 8135
refl 8076
law 8137
subst 8121 8074 8065 8136 8138
subst 8080 8081 8066 8119 8139
* 8061 1
+ 56 296
= 8141 8142
spec 77 1 486
spec 76 109 8144
spec 8143 8059 8145
subst 8064 8076 8066 8140 8146
subst 8064 8066 8057 8073 8147
* 6822 6
* 8061 153
= 8150 8141
= 153 1
+ 5 51
spec 7541 51 7542
+ 17 51
= 1 8155
= 8155 1
s 6333
+ 17 0
s 8159
= 8160 178
refl 8158
law 8162
subst 8161 6333 5 6335 8163
addS 5 0
law 8165
subst 8157 8158 6 8164 8166
refl 8153
law 8168
subst 8156 8153 6 8167 8169
subst 8152 8153 8059 8154 8170
refl 8149
law 8172
subst 8151 6 8059 8171 8173
spec 6655 1 6656
subst 8049 110 6822 8175 8051
subst 8032 8149 8060 8174 8176
subst 8032 8060 8057 8148 8177
subst 8058 8030 8057 8178 8051
+ 8055 8065
* 17 124
+ 8181 124
+ 8182 8067
= 8183 1
+ 61 109
+ 1 8185
+ 8054 8186
+ 7990 124
+ 5 8188
+ 8181 8189
= 8190 1
+ 8054 8185
+ 1 8192
+ 8181 8188
+ 5 8194
= 8195 8
+ 8181 7991
+ 8181 1
+ 7990 8198
= 8197 8199
* 109 260
+ 8201 8
+ 8201 1
+ 5 8203
= 8202 8204
all 8205
spec 34 8054 486
spec 8206 61 8207
spec 8200 109 8208
refl 8193
law 8210
subst 8196 8192 8056 8209 8211
+ 8181 8
+ 5 8198
= 8213 8214
spec 8206 1 8207
spec 8215 8185 8216
subst 8191 8193 8057 8212 8217
+ 109 8065
+ 8054 8219
+ 124 8067
+ 8181 8221
= 8222 8198
= 8221 1
+ 109 61
+ 1 8225
+ 124 7990
+ 5 8227
= 8228 8
spec 6655 61 6656
refl 8226
law 8231
subst 8229 8225 8185 8230 8232
+ 260 8
+ 5 2551
= 8234 8235
all 8236
spec 34 109 486
spec 8237 1 8238
spec 6644 61 8239
subst 8224 8226 8186 8233 8240
refl 8220
law 8242
subst 8223 8219 8186 8241 8243
+ 8182 1
+ 8181 125
= 8245 8246
+ 8201 5
+ 8248 1
= 8249 8202
all 8250
spec 23 8054 486
spec 8251 109 8252
spec 8247 8065 8253
subst 8184 8220 8187 8244 8254
subst 8184 8187 8057 8218 8255
+ 8055 7974
+ 8182 7998
= 8258 8245
= 7998 1
= 7998 56
subst 8261 6 8059 8171 8003
subst 8260 8074 8065 8136 8262
refl 8257
law 8264
subst 8259 7974 8065 8263 8265
= 8028 8012
= 8027 1
= 8027 296
subst 8269 6 8059 8171 8045
subst 8268 8075 8055 8116 8270
refl 8009
law 8272
subst 8267 7937 8055 8271 8273
subst 8029 8257 8180 8266 8274
subst 8029 8180 8057 8256 8275
subst 8029 8057 8030 8179 8276
subst 8029 8030 8010 8053 8277
mp 8011 8026 8278
mp 7975 8008 8279
mp 7949 486 8280
intro 8281
gen 8282
mp 113 486 8283
intro 8284
dne 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
mp 212 7973 8291
intro 8292
+ 5 178
= 8294 0
= 178 0
imp 8295 8296
imp 202 8297
all 8298
= 8013 0
= 0 0
imp 8300 8301
ind 202
intro 2733
mp 8302 8303 8304
= 9 0
nz 8
law 8307
s 18
= 8309 1
+ 17 6
= 1 8311
addS 5 1
law 8313
refl 8294
law 8315
subst 8312 8294 9 8314 8316
subst 8310 8294 0 486 8317
mp 8306 8308 8318
intro 8319
dne 8320
intro 8321
intro 8322
gen 8323
mp 8299 8305 8324
gen 8325
mp 204 8293 8326
intro 8327
= 154 17
imp 8329 86
all 8330
imp 8331 86
spec 166 5 486
+ 8017 1
= 8334 17
imp 8335 86
all 8336
imp 8337 86
= 8334 5
imp 8339 86
all 8340
imp 8341 86
imp 105 8342
imp 8338 8343
s 124
+ 8345 1
= 8346 17
imp 8347 86
all 8348
imp 8349 86
= 8346 5
imp 8351 86
all 8352
imp 8353 86
imp 105 8354
imp 8350 8355
all 8356
spec 122 6 486
spec 8357 1 8358
spec 8344 5 8359
imp 6021 86
imp 8361 8342
imp 118 8362
spec 195 5 486
spec 8363 1 8364
mp 105 8365 486
mp 172 8366 486
mp 171 8360 8367
mp 189 8368 486
mp 8332 8333 8369
intro 8370
dne 8371
intro 8372
intro 8373
gen 8374
gen 8375
mp 200 8328 8376
intro 8377
spec 183 1 486
mp 177 8379 486
= 8346 109
imp 8381 86
all 8382
imp 8383 86
spec 8382 1 486
+ 8345 5
= 8386 1
= 1 318
refl 143
law 8389
subst 8388 143 17 486 8390
subst 7565 17 143 8391 7567
= 8386 125
subst 7908 5 178 486 7944
+ 51 6822
+ 109 178
+ 124 6
= 1 8397
= 8397 1
+ 109 487
+ 124 8059
= 8401 1
+ 51 110
+ 51 6664
= 8404 487
refl 8403
law 8406
subst 8405 110 6822 8175 8407
+ 124 487
+ 51 125
= 8409 8410
spec 8237 51 8238
spec 8411 1 8412
subst 8402 8403 8395 8408 8413
= 8397 125
= 6 1
+ 1 51
spec 15 1 486
spec 14 51 8418
= 1 8153
= 8153 1
s 8013
= 8158 178
add0 1
law 8424
refl 8422
law 8426
subst 8423 8013 1 8425 8427
addS 1 0
law 8429
subst 8421 8422 178 8428 8430
refl 8417
law 8432
subst 8420 8417 178 8431 8433
subst 8416 8417 487 8419 8434
refl 8396
law 8436
subst 8415 178 487 8435 8437
subst 8399 8400 8395 8414 8438
subst 8398 8396 8395 8439 8437
+ 51 109
+ 8441 1
+ 51 124
+ 8443 5
= 8444 1
+ 8443 1
= 8446 8410
+ 8059 1
+ 51 8
= 8448 8449
all 8450
spec 23 51 486
spec 8451 109 8452
spec 8447 1 8453
subst 8445 8403 8395 8408 8454
= 8386 13
= 8345 1
+ 109 51
spec 6655 51 6656
+ 124 51
= 1 8460
= 8460 1
s 7979
s 7977
= 8464 178
refl 8463
law 8466
subst 8465 7979 109 7981 8467
addS 109 0
law 8469
subst 8462 8463 8017 8468 8470
refl 8458
law 8472
subst 8461 8458 8017 8471 8473
subst 8457 8458 8441 8459 8474
refl 8334
law 8476
subst 8456 8017 8441 8475 8477
subst 8387 8442 8395 8455 8478
subst 8387 8395 8396 8440 8479
subst 8393 178 5 8394 8480
subst 8387 143 17 8392 8481
mp 8335 8385 8482
intro 8483
mp 8384 486 8484
intro 8485
gen 8486
mp 181 8380 8487
intro 8488
dne 8489
mp 8338 486 8490
intro 8491
= 109 110
= 1 7979
add0 17
law 8495
refl 8159
law 8497
subst 8494 8159 17 8496 8498
subst 8493 0 1 2725 8499
subst 5900 25 5 486 8500
mp 37 486 8501
intro 8502
dne 8503
mp 8338 486 8504
intro 8505
mp 177 8492 8506
intro 8507
dne 8508
mp 8338 486 8509
intro 8510
gen 8511
mp 104 486 8512
intro 8513
dne 8514
intro 8515
intro 8516
gen 8517
gen 8518
mp 196 8378 8519
intro 8520
imp 171 86
= 8 153
imp 8523 86
all 8524
imp 8525 86
imp 8522 8526
all 8527
imp 191 8528
all 8529
imp 99 86
imp 8531 218
all 8532
ind 191
mp 99 486 2133
intro 8535
dne 8536
intro 8537
gen 8538
mp 8533 8534 8539
= 25 8017
imp 8541 86
all 8542
imp 8543 86
= 8 8345
imp 8545 86
all 8546
imp 8547 86
spec 160 1 486
spec 159 17 8549
spec 7932 1 486
= 8346 6
imp 8552 86
all 8553
imp 8554 86
imp 5895 8555
spec 160 17 486
spec 8556 1 8557
mp 118 8558 486
subst 8354 178 5 8394 8559
mp 8338 486 8560
intro 8561
mp 7803 8551 8562
mp 6020 8550 8563
subst 8548 178 5 8394 8564
mp 8544 486 8565
intro 8566
gen 8567
mp 181 8380 8568
intro 8569
dne 8570
mp 8526 486 8571
intro 8572
= 8 8017
imp 8574 86
all 8575
imp 8576 86
spec 99 6 486
subst 8577 0 1 2725 8578
mp 8526 486 8579
intro 8580
mp 177 8573 8581
intro 8582
dne 8583
intro 8584
gen 8585
intro 8586
gen 8587
mp 8530 8540 8588
mp 192 8521 8589
intro 8590
imp 8296 86
= 6 178
imp 8593 86
all 8594
imp 8595 86
imp 8592 8596
imp 183 8597
all 8598
imp 8301 86
= 0 178
imp 8601 86
all 8602
imp 8603 86
imp 8600 8604
ind 183
mp 8301 486 2733
intro 8607
dne 8608
intro 8609
mp 8605 8606 8610
= 178 178
spec 8594 1 486
refl 178
law 8614
mp 8612 8613 8615
intro 8616
intro 8617
intro 8618
gen 8619
mp 8599 8611 8620
mp 184 8591 8621
intro 8622
mp 171 8360 486
spec 106 5 6192
subst 7908 5 1 486 7944
mp 2722 8625 8626
mp 189 8624 8627
mp 8332 8333 8628
intro 8629
intro 8630
gen 8631
gen 8632
mp 175 8623 8633
intro 8634
nz 1
law 8636
= 8294 6333
+ 1 6
= 8639 8013
= 6 0
imp 8640 8641
+ 1 153
= 8643 13
= 153 5
imp 8644 8645
all 8646
spec 46 178 486
spec 8647 0 8648
spec 8642 5 8649
= 8311 1
+ 153 5
= 8652 1
= 1 8159
refl 6333
law 8655
subst 8654 6333 5 6335 8656
subst 8653 5 6333 8657 486
+ 51 13
= 1 8652
+ 8062 5
= 8661 1
+ 51 18
= 8663 487
refl 8449
law 8665
subst 8664 8 13 7543 8666
+ 8062 1
+ 51 25
= 8668 8669
spec 8451 5 8452
spec 8670 1 8671
subst 8662 8449 8659 8667 8672
= 8652 13
refl 7
law 8675
subst 8674 6 8059 8171 8676
subst 8653 8448 8659 8673 8677
subst 8660 7 8659 8678 8676
+ 5 487
+ 17 8059
= 8681 1
+ 17 487
= 8683 8669
+ 109 8
+ 5 110
= 8685 8686
all 8687
spec 34 5 486
spec 8688 51 8689
spec 8684 1 8690
subst 8682 8449 8659 8667 8691
= 8311 25
subst 8693 178 487 8435 8316
subst 8651 8680 8659 8692 8694
subst 8651 8659 7 8679 8695
subst 8651 7 6333 8658 8696
mp 8638 8650 8697
mp 8296 8637 8698
mp 86 486 8699
intro 8700
gen 8701
mp 164 486 8702
intro 8703
dne 8704
intro 8705
gen 8706
mp 167 8635 8707
intro 8708
= 8334 153
imp 8710 86
all 8711
imp 8712 86
spec 8711 1 486
+ 8017 5
= 8715 178
= 1 143
refl 25
law 8718
subst 8717 25 5 486 8719
subst 7908 5 25 8720 7944
= 8715 1
+ 51 42
s 25
s 143
= 1 8725
= 8725 1
+ 42 51
+ 7052 51
= 8729 1
+ 1 8062
= 8680 8449
spec 34 1 486
spec 33 51 8733
spec 8732 17 8734
+ 1 8155
+ 5 8458
= 8737 8
spec 7087 51 7088
refl 8736
law 8740
subst 8738 8155 8062 8739 8741
+ 7052 1
= 8743 8686
spec 22 17 8071
spec 8744 51 8745
subst 8730 8736 8731 8742 8746
subst 8730 8731 8723 8735 8747
s 42
= 1 8729
+ 42 0
s 8751
+ 7052 0
s 8753
= 8754 178
add0 42
law 8756
refl 8752
law 8758
subst 8755 8751 42 8757 8759
addS 42 0
law 8761
subst 8730 8752 8749 8760 8762
refl 8728
law 8764
subst 8750 8728 8749 8763 8765
= 8725 178
refl 8724
law 8768
subst 8767 25 42 7089 8769
subst 8727 8749 8728 8766 8770
subst 8727 8728 8723 8748 8771
subst 8726 8724 8723 8772 8769
+ 8441 5
= 8774 1
+ 51 143
= 8776 487
refl 8669
law 8778
subst 8777 25 42 7089 8779
= 8442 8403
spec 8451 17 8452
spec 8781 1 8782
subst 8775 8669 8723 8780 8783
= 8715 13
= 8017 1
= 1 8458
= 8458 1
= 8463 178
refl 8160
law 8790
subst 8789 8159 17 8496 8791
addS 17 0
law 8793
subst 8788 8160 153 8792 8794
refl 8155
law 8796
subst 8787 8155 153 8795 8797
subst 8786 8155 8062 8739 8798
refl 154
law 8800
subst 8785 153 8062 8799 8801
subst 8722 8668 8723 8784 8802
subst 8722 8723 8724 8773 8803
subst 8716 25 5 8721 8804
mp 155 8714 8805
intro 8806
mp 8713 486 8807
intro 8808
gen 8809
mp 104 486 8810
intro 8811
dne 8812
intro 8813
gen 8814
gen 8815
mp 161 8709 8816
intro 8817
spec 127 1 486
+ 110 5
= 8820 18
= 6665 110
= 6664 109
imp 8822 8823
+ 6476 1
= 8825 8
= 6476 5
imp 8826 8827
all 8828
spec 40 110 486
spec 8829 17 8830
spec 8824 5 8831
+ 6664 17
= 8833 1
+ 1 7052
+ 318 5
= 1 8836
= 8836 1
+ 334 5
= 8839 1
+ 5 6822
spec 8688 1 8689
spec 32 109 8842
+ 17 6664
= 8844 25
refl 8686
law 8846
subst 8845 110 6822 8175 8847
+ 334 1
+ 17 125
= 8849 8850
= 144 8685
all 8852
spec 23 5 486
spec 8853 109 8854
spec 8851 1 8855
subst 8840 8686 8841 8848 8856
subst 8840 8841 8835 8843 8857
= 8836 13
refl 144
law 8860
subst 8859 143 7052 7377 8861
subst 8838 8743 8835 8858 8862
subst 8837 144 8835 8863 8861
+ 6822 5
+ 8061 17
= 8866 1
+ 1 143
+ 5 318
= 8869 8
refl 8868
law 8871
subst 8870 143 7052 7377 8872
+ 8061 1
= 8874 6643
spec 22 109 8071
spec 8875 5 8876
subst 8867 8868 8835 8873 8877
= 8833 42
refl 8820
law 8880
subst 8879 110 6822 8175 8881
subst 8834 8865 8835 8878 8882
subst 8834 8835 144 8864 8883
subst 8834 144 18 486 8884
mp 8821 8832 8885
mp 111 8819 8886
intro 8887
mp 129 486 8888
intro 8889
gen 8890
mp 147 486 8891
intro 8892
dne 8893
intro 8894
gen 8895
gen 8896
gen 8897
mp 152 8818 8898
intro 8899
* 260 109
+ 8901 1
= 8902 130
imp 8903 86
all 8904
imp 8905 86
* 350 124
+ 8907 1
= 8908 8901
imp 8909 86
all 8910
imp 8911 86
+ 8054 296
+ 8901 8913
= 8914 130
spec 8910 8913 486
+ 8181 61
+ 8907 8917
= 8918 5062
= 1 1988
refl 7584
law 8921
subst 8920 7584 124 486 8922
refl 124
law 8924
subst 432 124 7584 8923 8925
* 1988 5
+ 8181 8927
+ 8907 8928
* 1988 1
= 8929 8930
= 1 6664
refl 110
law 8933
subst 8932 110 17 486 8934
subst 7565 17 110 8935 7567
= 8929 1
+ 8054 8201
+ 4977 8938
+ 61 8939
* 7584 110
* 1988 6664
= 1 8942
= 8942 1
+ 5 260
* 8945 6822
+ 17 350
* 8947 8061
= 8948 1
+ 61 8054
+ 4977 8201
+ 8950 8951
+ 7990 8181
* 124 350
+ 6633 8954
+ 8953 8955
= 8956 1
+ 8054 8951
+ 61 8958
+ 8181 8955
+ 7990 8960
= 8961 7991
+ 8181 6638
+ 6633 8198
= 8963 8964
spec 8206 4977 8207
spec 8965 8201 8966
refl 8959
law 8968
subst 8962 8958 8939 8967 8969
+ 8953 1
= 8971 8199
* 17 109
+ 8973 5
+ 8974 1
+ 8973 8
= 8975 8976
all 8977
spec 23 61 486
spec 8978 8054 8979
spec 8972 8951 8980
subst 8957 8959 8940 8970 8981
* 5 6822
* 260 6822
+ 8983 8984
* 17 8061
* 350 8061
+ 8986 8987
= 8988 1
+ 8950 8984
+ 8953 8987
= 8991 8971
= 8987 1
+ 263 8901
+ 351 8907
= 8995 1
+ 4977 8901
+ 6633 8907
= 8998 6638
spec 6675 109 6676
refl 8997
law 9001
subst 8999 8901 8201 9000 9002
+ 1 8907
= 8995 9004
refl 8994
law 9006
subst 9005 263 4977 6677 9007
subst 8996 8997 8951 9003 9008
* 350 8
+ 351 353
= 9010 9011
spec 7853 1 7854
spec 9012 109 9013
subst 8993 8994 8951 9009 9014
refl 8990
law 9016
subst 8992 8984 8951 9015 9017
+ 1 8987
= 8988 9019
= 8986 1
+ 56 8054
+ 66 8181
+ 1 8181
= 9023 9024
= 67 5105
spec 63 5 486
spec 9026 1 9027
refl 9022
law 9029
subst 9025 56 61 9028 9030
* 109 8
+ 132 221
= 9032 9033
all 9034
spec 71 5 486
spec 9035 1 9036
spec 69 109 9037
subst 9021 9022 8950 9031 9038
refl 8985
law 9040
subst 9020 8983 8950 9039 9041
subst 8989 8990 8952 9018 9042
* 8947 1
+ 67 353
= 9044 9045
* 143 1
+ 221 56
= 9047 9048
all 9049
spec 77 5 486
spec 9050 260 9051
spec 9046 6822 9052
subst 8949 8985 8952 9043 9053
subst 8949 8952 8940 8982 9054
* 8945 110
* 8947 6664
= 9057 9044
refl 9056
law 9059
subst 9058 110 6822 8175 9060
* 1 6664
= 8942 9062
spec 7159 5 7160
refl 8941
law 9065
subst 9063 7584 8945 9064 9066
subst 8944 9056 8946 9061 9067
subst 8944 8946 8940 9055 9068
subst 8943 8941 8940 9069 9066
+ 4977 8054
+ 61 9071
+ 8201 9072
+ 6633 8181
+ 7990 9074
+ 8954 9075
= 9076 1
+ 8201 9071
+ 61 9078
+ 8954 9074
+ 7990 9080
= 9081 7991
= 9080 1
+ 8201 8054
+ 4977 9084
+ 8954 8181
+ 6633 9086
= 9087 6638
+ 8954 1
+ 1 8954
= 9089 9090
spec 15 8201 486
spec 9091 8054 9092
refl 9085
law 9094
subst 9088 9084 8938 9093 9095
+ 8954 6638
+ 6633 9089
= 9097 9098
* 260 492
+ 9100 8
+ 9100 1
+ 5 9102
= 9101 9103
all 9104
spec 34 8201 486
spec 9105 4977 9106
spec 9099 8054 9107
subst 9083 9085 8939 9096 9108
refl 9079
law 9110
subst 9082 9078 8939 9109 9111
+ 8954 7991
+ 7990 9089
= 9113 9114
spec 9105 61 9106
spec 9115 9071 9116
subst 9077 9079 8940 9112 9117
* 7584 1
+ 8054 9119
+ 8201 9120
+ 8954 8928
= 9122 9089
= 8928 1
+ 61 4977
+ 8054 9125
+ 7990 6633
+ 8181 9127
= 9128 1
+ 8054 4977
+ 61 9130
+ 8181 6633
+ 7990 9132
= 9133 7991
= 8198 9024
spec 15 8054 486
spec 9135 4977 9136
refl 9131
law 9138
subst 9134 9130 9071 9137 9139
spec 8200 4977 8208
subst 9129 9131 9072 9140 9141
= 8928 8198
= 8927 1
* 8945 1
* 8947 5
= 9146 1
+ 56 263
+ 66 351
= 9149 1
+ 61 263
+ 7990 351
= 9152 7991
refl 9151
law 9154
subst 9153 263 4977 6677 9155
= 9149 6790
refl 9148
law 9158
subst 9157 56 61 9028 9159
subst 9150 9151 9125 9156 9160
spec 9046 1 9052
subst 9147 9148 9125 9161 9162
= 8927 61
refl 9119
law 9165
subst 9164 7584 8945 9064 9166
subst 9144 9145 9125 9163 9167
refl 9120
law 9169
subst 9143 9119 9125 9168 9170
subst 9124 9126 9072 9142 9171
refl 9121
law 9173
subst 9123 9120 9072 9172 9174
+ 1 8928
= 8929 9176
+ 8901 9120
refl 9178
law 9179
subst 9177 8901 8201 9000 9180
subst 8937 9121 9073 9175 9181
subst 8937 9073 8940 9118 9182
subst 8937 8940 8941 9070 9183
subst 8931 110 17 8936 9184
subst 8919 7584 124 8926 9185
mp 8915 8916 9186
intro 9187
mp 8912 486 9188
intro 9189
gen 9190
mp 113 486 9191
intro 9192
dne 9193
mp 8906 486 9194
intro 9195
gen 9196
mp 128 486 9197
intro 9198
dne 9199
intro 9200
intro 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 142 8900 9206
intro 9207
= 2551 109
imp 9209 86
all 9210
imp 9211 86
= 6642 17
spec 9210 8 486
+ 260 18
= 9215 1
= 9215 13
= 1 124
= 1 6476
refl 6664
law 9220
subst 9219 6664 109 486 9221
refl 109
law 9223
subst 9218 109 6664 9222 9224
+ 1 8061
+ 6476 5
= 1 9227
= 9227 1
+ 6550 5
= 9230 1
+ 5 6654
spec 32 124 8842
+ 17 7584
= 9234 25
spec 6715 1 6716
refl 6643
law 9237
subst 9235 125 6654 9236 9238
+ 6550 1
+ 17 2551
= 9240 9241
spec 8853 124 8854
spec 9242 1 9243
subst 9231 6643 9232 9239 9244
subst 9231 9232 9226 9233 9245
= 9227 13
spec 6715 5 6716
refl 6665
law 9249
subst 9247 6664 8061 9248 9250
subst 9229 8874 9226 9246 9251
subst 9228 6665 9226 9252 9250
+ 124 13
+ 260 7507
= 9255 1
+ 1 6664
+ 5 6476
= 9258 8
refl 9257
law 9260
subst 9259 6664 8061 9248 9261
spec 7044 1 7045
spec 8236 5 9263
subst 9256 9257 9226 9262 9264
= 9215 2551
refl 6642
law 9267
subst 9266 8 13 7543 9268
subst 9216 9254 9226 9265 9269
subst 9216 9226 6665 9253 9270
subst 9217 6664 109 9225 9271
subst 9216 110 17 8936 9272
mp 9213 9214 9273
intro 9274
mp 9212 486 9275
intro 9276
gen 9277
mp 113 486 9278
intro 9279
dne 9280
mp 6043 486 9281
intro 9282
gen 9283
mp 113 486 9284
intro 9285
dne 9286
intro 9287
intro 9288
gen 9289
gen 9290
gen 9291
mp 123 9208 9292
intro 9293
= 6333 1
spec 103 0 486
= 8159 1
subst 9297 5 1 486 6335
mp 9295 9296 9298
intro 9299
intro 9300
gen 9301
gen 9302
mp 108 9294 9303
intro 9304
spec 97 1 486
spec 3 1 486
mp 3 9306 9307
intro 9308
gen 9309
mp 100 9305 9310
intro 9311
= 8013 1
spec 92 0 486
mp 9313 9314 8425
intro 9315
gen 9316
mp 95 9312 9317
intro 9318
* 1 0
= 9320 0
spec 87 0 486
mul0 1
law 9323
mp 9321 9322 9324
intro 9325
gen 9326
mp 90 9319 9327
intro 9328
* 66 178
* 17 206
= 9330 9331
imp 81 9332
all 9333
* 56 0
* 5 9320
= 9335 9336
ind 81
* 66 0
= 9339 1
* 5 0
= 6306 67
= 1 9341
refl 9320
law 9344
subst 9343 9320 0 9324 9345
refl 9341
law 9347
subst 9342 0 9320 9346 9348
= 1 6306
mul0 5
law 9351
subst 9350 9341 0 9352 9348
subst 2127 9341 9336 9349 9353
mul0 56
law 9355
subst 9340 0 9336 9354 9356
mp 9337 9338 9357
* 708 6
= 9359 1
+ 79 66
* 708 5
+ 9362 708
= 9363 1
+ 80 66
* 109 66
+ 9366 708
= 9367 1
+ 56 5
* 17 9369
+ 66 17
* 109 9371
= 9372 221
= 1 8033
mulS 5 1
law 9375
refl 206
law 9377
subst 9374 206 9369 9376 9378
refl 9370
law 9380
subst 9373 9369 206 9379 9381
= 1 9372
+ 66 1
* 109 9384
+ 9366 221
= 9385 9386
* 124 8
+ 294 296
= 9388 9389
all 9390
spec 71 17 486
spec 9391 56 9392
spec 9387 5 9393
subst 9383 9370 9365 9394 9381
subst 9368 9370 9331 9382 9395
+ 1 708
= 9363 9397
refl 9361
law 9399
subst 9398 79 80 486 9400
subst 9364 9365 9331 9396 9401
mulS 66 1
law 9403
subst 9360 9361 9331 9402 9404
intro 9405
gen 9406
mp 9334 9358 9407
gen 9408
gen 9409
mp 84 9329 9410
intro 9411
* 320 5
= 9413 1
* 1 18
* 5 320
= 9416 1
+ 5105 61
+ 8054 7990
= 9419 1
+ 67 61
+ 132 7990
+ 132 1
= 9422 9423
spec 63 1 486
spec 62 5 9425
refl 9421
law 9427
subst 9424 61 56 9426 9428
= 9419 8125
spec 62 17 9425
refl 9418
law 9432
subst 9430 5105 67 9431 9433
subst 9420 9421 74 9429 9434
* 5 110
+ 8054 56
= 9436 9437
spec 70 17 8133
spec 9438 5 9439
subst 9417 9418 74 9435 9440
* 320 1
* 1 320
= 9442 9443
spec 63 18 486
spec 9444 1 9445
subst 9414 9415 74 9441 9446
gen 9447
gen 9448
gen 9449
mp 78 9412 9450
intro 9451
* 17 8294
+ 66 205
= 9453 9454
imp 69 9455
all 9456
* 5 8013
+ 56 9341
= 9458 9459
ind 69
* 17 6333
= 9462 1
= 66 1
+ 56 0
+ 66 0
= 9466 9384
refl 9465
law 9468
subst 9467 0 9341 9353 9469
= 1 9466
add0 56
law 9472
subst 9471 9465 56 9473 9469
subst 9464 9465 9459 9470 9474
= 9462 67
refl 9458
law 9477
subst 9476 8013 1 8425 9478
subst 9463 56 9459 9475 9479
mp 9460 9461 9480
* 109 8311
= 9482 1
* 17 9
* 109 8309
= 9485 1
+ 65 17
* 109 18
+ 9488 109
= 9489 1
+ 68 17
+ 708 132
+ 9492 109
= 9493 1
+ 67 17
+ 66 9495
+ 132 109
+ 708 9497
= 9498 6241
mulS 17 1
law 9500
subst 7938 205 9495 9501 7940
refl 9496
law 9503
subst 9499 9495 205 9502 9504
+ 9492 1
+ 708 9423
= 9506 9507
+ 3049 5
+ 9509 1
+ 3049 8
= 9510 9511
all 9512
spec 23 66 486
spec 9513 67 9514
spec 9508 17 9515
subst 9494 9496 9454 9505 9516
= 9489 6822
refl 9487
law 9519
subst 9518 65 68 486 9520
subst 9490 9491 9454 9517 9521
mulS 17 8
law 9523
subst 9486 9487 9454 9522 9524
= 9482 221
refl 9453
law 9527
subst 9526 8294 9 8314 9528
subst 9483 9484 9454 9525 9529
intro 9530
gen 9531
mp 9457 9481 9532
gen 9533
gen 9534
mp 72 9452 9535
intro 9536
* 178 5
= 206 9538
imp 62 9539
all 9540
= 9320 48
ind 62
= 9341 1
* 0 5
= 1 9545
spec 49 1 486
refl 48
law 9548
subst 9546 48 0 9547 9549
subst 9544 0 48 9550 9324
mp 9542 9543 9551
= 8033 1
= 9371 1
+ 61 5
* 6 17
= 1 9556
spec 59 1 486
spec 58 5 9558
refl 9538
law 9560
subst 9557 9538 9555 9559 9561
= 9371 42
refl 9369
law 9564
subst 9563 56 61 486 9565
subst 9554 9555 9538 9562 9566
subst 9553 9369 9538 9567 9376
intro 9568
gen 9569
mp 9541 9552 9570
gen 9571
mp 64 9537 9572
intro 9573
* 6 178
+ 206 178
= 9575 9576
imp 58 9577
all 9578
* 178 0
+ 9320 0
= 9580 9581
ind 58
* 6 0
= 9584 1
+ 9341 0
= 1 9586
add0 9320
law 9588
refl 9581
law 9590
subst 9587 9581 9320 9589 9591
subst 2127 9320 9581 9592 9346
mul0 178
law 9594
subst 9585 0 9581 9593 9595
mp 9582 9583 9596
* 153 6
= 9598 1
+ 55 6
* 153 5
+ 9601 153
= 9602 1
+ 57 6
+ 66 5
+ 9605 153
= 9606 1
+ 57 5
s 9608
+ 9605 17
s 9610
= 9611 1
+ 9369 1
s 9613
+ 9371 5
s 9615
= 9616 1
+ 9369 178
+ 9371 6
= 9619 8639
refl 9618
law 9621
subst 9620 9369 206 9379 9622
= 1 9619
addS 9369 1
law 9625
subst 9624 9618 9614 9626 9622
subst 9617 9618 9576 9623 9627
= 9611 178
+ 9605 1
+ 9384 5
= 9630 9631
+ 708 5
+ 9633 1
+ 6241 5
= 9634 9635
all 9636
spec 29 56 486
spec 9637 1 9638
spec 9632 5 9639
refl 9609
law 9641
subst 9629 9608 9613 9640 9642
subst 9612 9614 9576 9628 9643
addS 57 5
law 9645
subst 9607 9609 9576 9644 9646
= 9602 8643
refl 9600
law 9649
subst 9648 55 57 486 9650
subst 9603 9604 9576 9647 9651
mulS 6 1
law 9653
subst 9599 9600 9576 9652 9654
intro 9655
gen 9656
mp 9579 9597 9657
gen 9658
mp 60 9574 9659
intro 9660
= 6167 1
+ 9320 1
+ 9341 5
= 9664 1
= 9664 13
refl 9663
law 9667
subst 9666 9320 0 9324 9668
subst 9665 2 1 9307 9669
mulS 1 0
law 9671
subst 9662 9663 1 9670 9672
gen 9673
mp 54 9661 9674
intro 9675
* 0 178
= 9677 0
imp 49 9678
all 9679
= 6274 0
ind 49
mp 9681 9682 6277
* 0 6
= 9684 1
+ 48 0
+ 9545 0
= 9687 1
add0 48
law 9689
subst 9688 48 0 486 9690
mulS 0 1
law 9692
subst 9685 9686 0 9691 9693
intro 9694
gen 9695
mp 9680 9683 9696
mp 50 9676 9697
intro 9698
= 110 25
imp 9700 7949
= 125 8
imp 9702 7954
all 9703
spec 40 17 486
spec 9704 5 9705
spec 9701 1 9706
= 143 1
= 7052 1
spec 14 5 8418
subst 9709 13 8 9710 486
subst 9708 42 8 9711 7089
mp 36 9707 9712
intro 9713
gen 9714
gen 9715
gen 9716
mp 47 9699 9717
intro 9718
+ 17 178
= 9720 8294
imp 9721 37
imp 38 9722
all 9723
= 6333 8013
imp 9725 101
ind 38
subst 9297 8013 1 8425 486
subst 6021 6333 1 9728 8657
intro 9729
mp 9726 9727 9730
= 8724 9
inj 25 8
law 9733
+ 109 6
= 9735 1
subst 9736 8294 9 8314 486
= 1 9735
addS 17 1
law 9739
refl 9720
law 9741
subst 9738 9720 8724 9740 9742
subst 8727 9720 9 9737 9743
mp 9732 9734 9744
mp 36 486 9745
intro 9746
intro 9747
gen 9748
mp 9724 9731 9749
gen 9750
gen 9751
mp 41 9719 9752
intro 9753
+ 109 18
= 9755 1
+ 320 5
= 9757 1
+ 7507 1
+ 336 1
+ 17 110
= 9760 9761
spec 8853 17 8854
spec 9762 1 9763
= 9757 13
spec 7087 5 7088
refl 19
law 9767
subst 9765 18 7507 9766 9768
subst 9758 9759 31 9764 9769
= 1 9757
+ 320 1
+ 109 25
= 9772 9773
spec 6667 5 6668
spec 9774 1 9775
subst 9771 19 20 9776 9768
subst 9756 19 31 9770 9777
gen 9778
gen 9779
gen 9780
mp 35 9754 9781
intro 9782
+ 17 13
+ 143 17
= 1 9785
spec 6667 1 6668
spec 8852 5 9787
refl 26
law 9789
subst 9786 26 9784 9788 9790
= 9755 110
refl 20
law 9793
subst 9792 8 13 7543 9794
subst 9756 9784 26 9791 9795
subst 9758 20 26 9796 9776
gen 9797
gen 9798
gen 9799
mp 30 9783 9800
intro 9801
+ 18 178
+ 17 8294
= 9803 9804
imp 21 9805
all 9806
+ 8 0
+ 5 8013
= 9808 9809
ind 21
+ 18 0
= 9812 1
= 18 25
= 1 6333
refl 8013
law 9816
subst 9815 8013 1 8425 9817
refl 8
law 9819
subst 9814 1 8013 9818 9820
add0 8
law 9822
subst 9813 8 9809 9821 9823
mp 9810 9811 9824
+ 320 6
= 9826 1
s 19
s 9757
= 9829 1
s 20
s 9755
= 9832 1
+ 17 9
+ 109 8309
= 9835 110
refl 9834
law 9837
subst 9836 9 8294 8317 9838
= 1 9835
addS 17 8
law 9841
subst 9840 9834 9831 9842 9838
subst 9833 9834 9804 9839 9843
= 9829 178
refl 9828
law 9846
subst 9845 19 20 486 9847
subst 9830 9831 9804 9844 9848
addS 18 1
law 9850
subst 9827 9828 9804 9849 9851
intro 9852
gen 9853
mp 9807 9825 9854
gen 9855
gen 9856
mp 24 9802 9857
intro 9858
+ 178 5
= 8294 9860
imp 14 9861
all 9862
= 8013 2
ind 14
= 1 7578
refl 2
law 9867
subst 9866 2 1 9307 9868
subst 9295 1 2 9869 8425
mp 9864 9865 9870
s 13
+ 6 17
= 1 9873
spec 11 1 486
spec 10 5 9875
refl 9860
law 9877
subst 9874 9860 9872 9876 9878
= 8309 178
refl 9
law 9881
subst 9880 8 13 486 9882
subst 8310 9872 9860 9879 9883
subst 8651 9 9860 9884 8314
intro 9885
gen 9886
mp 9863 9871 9887
gen 9888
mp 16 9859 9889
intro 9890
+ 6 178
s 8294
= 9892 9893
imp 10 9894
all 9895
+ 178 0
= 9897 8422
ind 10
+ 6 0
= 9900 1
subst 8593 1 8013 9818 8615
add0 178
law 9903
subst 9901 178 8422 9902 9904
mp 9898 9899 9905
+ 153 6
= 9907 1
s 7
s 8652
= 9910 1
s 9
s 8309
= 9913 178
refl 9912
law 9915
subst 9914 9 8294 8317 9916
= 9910 178
refl 9909
law 9919
subst 9918 7 9 486 9920
subst 9911 9912 9893 9917 9921
addS 6 1
law 9923
subst 9908 9909 9893 9922 9924
intro 9925
gen 9926
mp 9896 9906 9927
gen 9928
mp 12 9891 9929
intro 9930
+ 0 178
= 9932 178
imp 3 9933
all 9934
+ 0 0
= 9936 0
ind 3
add0 0
law 9939
mp 9937 9938 9940
+ 0 6
= 9942 1
s 2
s 7578
= 9945 178
refl 9944
law 9947
subst 9946 2 1 486 9948
addS 0 1
law 9950
subst 9943 9944 178 9949 9951
intro 9952
gen 9953
mp 9935 9941 9954
mp 4 9931 9955"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n3 * n4) = 0) → (((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * (n3 + n4))) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n2 + n4) + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 * n3) = 0) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n1) + (n0 * n4)) = (((n2 + n3) * (n2 + n3)) + (n0 * n5))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 + n3) = 0) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + n3) + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 = 0) → False) → ((((((n3 * n3) + (n4 * n4)) + (n5 * n5)) + (n6 * n6)) = (n0 * n1)) → (((((((n7 + n8) * (n7 + n8)) + ((n9 + n10) * (n9 + n10))) + ((n11 + n12) * (n11 + n12))) + ((n13 + n14) * (n13 + n14))) = (n0 * n2)) → (((n7 * n8) = 0) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → (((n13 * n14) = 0) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n3 + n8) + (n0 * n15)) = (n7 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n4 + n10) + (n0 * n15)) = (n9 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n5 + n12) + (n0 * n15)) = (n11 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n6 + n14) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((n15 * n15) + (n16 * n16)) + (n17 * n17)) + (n18 * n18)) = (n2 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * n4) + n8) = (((n1 * n5) + (n2 * n6)) + (n3 * n7))) → False) → (((((n1 * n5) + (n2 * n6)) + (n3 * n7)) + n8) = (n0 * n4))) → ((((((((n0 * n5) + (n1 * n4)) + (n2 * n7)) + n9) = (n3 * n6)) → False) → (((n3 * n6) + n9) = (((n0 * n5) + (n1 * n4)) + (n2 * n7)))) → ((((((((n0 * n6) + (n2 * n4)) + (n3 * n5)) + n10) = (n1 * n7)) → False) → (((n1 * n7) + n10) = (((n0 * n6) + (n2 * n4)) + (n3 * n5)))) → ((((((((n0 * n7) + (n1 * n6)) + (n3 * n4)) + n11) = (n2 * n5)) → False) → (((n2 * n5) + n11) = (((n0 * n7) + (n1 * n6)) + (n3 * n4)))) → (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = (n4 * n5)) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n3)) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n5) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → False)) → False) → ((((((n2 * n2) + (n3 * n3)) + (n4 * n4)) + (n5 * n5)) = (n1 * n0)) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n7 * n7) + (n8 * n8)) + (n9 * n9)) + (n10 * n10)) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → (∃ n3 : Nat, (∃ n4 : Nat, (((n3 * n4) = 0) ∧ ((∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * (n3 + n4))) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n2 + n4) + (n0 * n5)) = (n3 + (n0 * n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 * n3) = 0) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n1 + n3) + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n1) + (n0 * n4)) = (((n2 + n3) * (n2 + n3)) + (n0 * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 + n3) = 0) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n1 + n3) + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, ((n0 * n4) = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 = 0) → False) → ((((((n3 * n3) + (n4 * n4)) + (n5 * n5)) + (n6 * n6)) = (n0 * n1)) → (((((((n7 + n8) * (n7 + n8)) + ((n9 + n10) * (n9 + n10))) + ((n11 + n12) * (n11 + n12))) + ((n13 + n14) * (n13 + n14))) = (n0 * n2)) → (((n7 * n8) = 0) → (((n9 * n10) = 0) → (((n11 * n12) = 0) → (((n13 * n14) = 0) → ((∃ n15 : Nat, (∃ n16 : Nat, (((n3 + n8) + (n0 * n15)) = (n7 + (n0 * n16))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((n4 + n10) + (n0 * n15)) = (n9 + (n0 * n16))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((n5 + n12) + (n0 * n15)) = (n11 + (n0 * n16))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((n6 + n14) + (n0 * n15)) = (n13 + (n0 * n16))))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((((n15 * n15) + (n16 * n16)) + (n17 * n17)) + (n18 * n18)) = (n2 * n1))))))))))))))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * n4) + n8) = (((n1 * n5) + (n2 * n6)) + (n3 * n7))) → False) → (((((n1 * n5) + (n2 * n6)) + (n3 * n7)) + n8) = (n0 * n4))) → ((((((((n0 * n5) + (n1 * n4)) + (n2 * n7)) + n9) = (n3 * n6)) → False) → (((n3 * n6) + n9) = (((n0 * n5) + (n1 * n4)) + (n2 * n7)))) → ((((((((n0 * n6) + (n2 * n4)) + (n3 * n5)) + n10) = (n1 * n7)) → False) → (((n1 * n7) + n10) = (((n0 * n6) + (n2 * n4)) + (n3 * n5)))) → ((((((((n0 * n7) + (n1 * n6)) + (n3 * n4)) + n11) = (n2 * n5)) → False) → (((n2 * n5) + n11) = (((n0 * n7) + (n1 * n6)) + (n3 * n4)))) → (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = (n4 * n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n3)) + n6) = n5)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n5))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0)))) → ((((((n2 * n2) + (n3 * n3)) + (n4 * n4)) + (n5 * n5)) = (n1 * n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((((n7 * n7) + (n8 * n8)) + (n9 * n9)) + (n10 * n10)) = (n6 * n0)))))))))))))))))))))) :=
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
