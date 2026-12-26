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
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
+ 1 3
= 26 5
imp 27 7
all 28
imp 29 7
s 5
+ 31 3
v n4
= 32 33
imp 34 7
all 35
imp 36 7
* 12 12
* 5 5
+ 38 39
+ 40 1
v n3
* 3 42
= 41 43
imp 44 7
imp 37 45
imp 46 7
imp 47 7
imp 30 48
imp 49 7
imp 50 7
all 51
imp 52 7
imp 53 7
all 54
imp 55 7
imp 56 7
all 57
imp 58 7
imp 25 59
all 60
* 33 33
* 42 42
+ 62 63
+ 64 38
+ 65 39
* 2 3
= 66 67
+ 63 38
+ 69 39
* 3 3
+ 70 71
= 72 33
imp 73 7
all 74
imp 75 7
imp 76 7
all 77
imp 78 7
imp 79 7
all 80
imp 81 7
imp 82 7
all 83
imp 84 7
imp 68 85
all 86
all 87
all 88
all 89
all 90
v n6
= 4 92
imp 93 7
all 94
imp 95 7
v n7
= 11 97
imp 98 7
all 99
imp 100 7
= 3 92
imp 18 102
imp 101 103
all 104
imp 105 7
imp 96 106
imp 107 7
v n5
= 4 109
imp 110 7
all 111
imp 112 7
s 109
+ 114 3
= 115 92
imp 116 7
all 117
imp 118 7
+ 67 1
= 109 120
imp 121 7
all 122
imp 123 7
* 33 109
= 72 125
= 32 92
imp 127 7
all 128
imp 129 7
v n10
* 33 131
= 72 132
imp 133 7
all 134
imp 135 7
imp 136 7
all 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
imp 130 146
imp 147 7
imp 148 7
imp 30 149
imp 150 7
imp 151 7
all 152
imp 153 7
imp 126 154
imp 124 155
imp 119 156
imp 113 157
imp 108 158
all 159
all 160
all 161
all 162
all 163
all 164
v n11
* 166 97
+ 167 42
* 131 92
v n9
* 170 109
+ 169 171
v n8
* 173 33
+ 172 174
= 168 175
imp 176 7
+ 175 42
= 178 167
imp 177 179
* 166 92
* 131 97
+ 181 182
* 170 33
+ 183 184
+ 185 12
* 173 109
= 186 187
imp 188 7
+ 187 12
= 190 185
imp 189 191
* 166 109
* 170 97
+ 193 194
* 173 92
+ 195 196
+ 197 5
* 131 33
= 198 199
imp 200 7
+ 199 5
= 202 197
imp 201 203
* 166 33
* 131 109
+ 205 206
* 173 97
+ 207 208
+ 209 3
* 170 92
= 210 211
imp 212 7
+ 211 3
= 214 209
imp 213 215
* 166 166
* 131 131
+ 217 218
* 170 170
+ 219 220
* 173 173
+ 221 222
* 97 97
* 92 92
+ 224 225
* 109 109
+ 226 227
+ 228 62
* 223 229
= 72 230
imp 216 231
imp 204 232
imp 192 233
imp 180 234
all 235
all 236
all 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
imp 231 7
all 248
imp 249 7
imp 250 7
all 251
imp 252 7
imp 253 7
all 254
imp 255 7
imp 256 7
all 257
imp 258 7
all 259
all 260
all 261
all 262
all 263
all 264
all 265
all 266
+ 227 62
+ 268 63
+ 269 38
= 270 11
* 2 92
s 272
+ 273 3
= 274 5
imp 275 7
all 276
imp 277 7
* 2 109
s 279
+ 280 3
= 281 5
imp 282 7
all 283
imp 284 7
* 2 33
s 286
+ 287 3
= 288 5
imp 289 7
all 290
imp 291 7
* 2 42
s 293
+ 294 3
= 295 5
imp 296 7
all 297
imp 298 7
s 12
+ 300 3
= 301 5
imp 302 7
all 303
imp 304 7
imp 299 305
imp 292 306
imp 285 307
imp 278 308
imp 271 309
all 310
all 311
all 312
all 313
all 314
all 315
imp 316 7
imp 267 317
imp 318 7
imp 319 7
imp 247 320
imp 321 7
imp 25 85
all 323
all 85
imp 325 7
imp 324 326
imp 327 7
imp 322 328
imp 165 329
imp 91 330
imp 61 331"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
imp 183 118
all 226
all 227
+ 51 1
= 229 5
imp 230 89
all 231
imp 232 89
imp 233 207
all 234
= 229 6
imp 236 89
all 237
imp 238 89
all 239
s 122
= 7 241
imp 242 89
all 243
imp 244 89
* 241 1
+ 246 5
= 247 17
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
imp 254 89
all 255
imp 256 89
all 257
all 258
= 7 122
imp 260 89
all 261
imp 262 89
+ 69 1
= 264 122
imp 265 89
imp 263 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 271 89
all 272
imp 273 89
imp 233 274
all 275
all 276
= 17 0
= 5 0
imp 278 279
= 229 122
imp 281 89
all 282
imp 283 89
= 7 137
imp 285 89
all 286
imp 287 89
* 122 17
+ 289 1
= 290 137
imp 291 89
imp 288 292
imp 293 89
imp 294 89
all 295
imp 296 89
imp 284 297
imp 298 89
imp 280 299
imp 300 89
imp 268 301
all 302
all 303
all 304
all 305
imp 279 201
= 229 17
imp 308 89
all 309
imp 310 89
imp 311 271
imp 312 89
imp 307 313
imp 314 89
imp 315 89
all 316
imp 317 89
all 318
all 319
= 1 122
imp 278 321
* 122 1
+ 323 5
= 324 137
imp 325 89
all 326
imp 327 89
imp 328 89
imp 263 329
imp 330 89
imp 284 331
imp 332 89
imp 322 333
imp 334 89
imp 268 335
all 336
all 337
all 338
all 339
= 1 17
imp 279 341
= 7 17
imp 343 89
all 344
imp 345 89
+ 70 5
= 347 122
imp 348 89
all 349
imp 350 89
imp 351 89
imp 346 352
imp 353 89
imp 311 354
imp 355 89
imp 342 356
imp 357 89
imp 358 89
all 359
imp 360 89
all 361
all 362
s 51
= 364 0
= 1 5
imp 365 366
= 229 364
imp 368 89
all 369
imp 370 89
= 7 364
imp 372 89
all 373
imp 374 89
* 364 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 371 384
imp 385 89
imp 367 386
imp 387 89
= 1 51
imp 202 389
imp 388 390
all 391
all 392
+ 1 1
= 5 394
imp 395 89
all 396
imp 397 89
= 376 5
imp 399 89
all 400
imp 401 89
imp 398 402
imp 402 398
imp 404 89
imp 403 405
imp 406 89
all 407
= 8 0
imp 409 89
all 410
imp 411 89
imp 412 201
all 413
= 323 17
imp 415 89
all 416
imp 417 89
= 323 18
imp 419 89
all 420
imp 421 89
= 323 5
imp 423 89
all 424
imp 425 89
imp 422 426
imp 418 427
all 428
all 429
all 430
imp 422 418
imp 426 432
all 433
all 434
all 435
+ 17 158
+ 0 323
= 437 438
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
= 70 5
imp 446 89
all 447
imp 448 89
imp 445 449
all 450
all 451
* 137 5
+ 122 453
* 137 1
+ 17 455
= 454 456
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
+ 17 453
+ 122 455
= 464 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 463 472
all 473
all 474
all 475
imp 210 346
all 477
all 478
s 137
+ 480 1
v n5
s 482
= 481 483
imp 484 89
all 485
imp 486 89
* 480 5
+ 488 122
= 489 482
* 480 1
+ 491 17
= 492 482
imp 493 214
imp 490 494
imp 487 495
all 496
all 497
all 498
all 499
all 500
all 501
+ 241 1
= 503 482
imp 504 89
all 505
imp 506 89
* 137 122
+ 508 17
= 509 482
imp 510 89
imp 507 511
imp 512 89
= 7 482
imp 514 89
all 515
imp 516 89
+ 453 1
= 518 482
imp 519 89
imp 517 520
imp 521 89
= 122 5
= 17 1
imp 524 89
imp 523 525
imp 526 89
imp 522 527
imp 513 528
all 529
all 530
all 531
all 532
all 533
all 534
imp 335 268
imp 301 536
imp 284 537
all 538
all 539
all 540
all 541
imp 335 265
imp 301 543
all 544
all 545
all 546
all 547
+ 137 323
= 437 549
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 358 556
all 557
all 558
all 559
= 25 69
imp 561 89
all 562
imp 563 89
imp 233 564
all 565
all 566
imp 202 118
imp 449 568
all 569
all 570
+ 17 137
* 482 5
+ 572 573
+ 17 122
* 482 1
+ 575 576
= 574 577
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
+ 137 573
+ 122 576
= 585 586
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 584 593
all 594
all 595
all 596
all 597
imp 593 584
all 599
all 600
all 601
all 602
imp 449 445
all 604
all 605
+ 122 17
+ 607 455
= 454 608
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 426
imp 426 615
imp 617 89
imp 616 618
imp 619 89
all 620
all 621
all 622
+ 575 1
= 624 5
imp 625 89
all 626
imp 627 89
imp 196 628
imp 463 629
all 630
all 631
all 632
+ 5 122
= 179 634
imp 635 89
all 636
imp 637 89
imp 638 118
imp 463 639
all 640
all 641
all 642
= 179 122
imp 644 89
all 645
imp 646 89
imp 263 114
imp 647 648
imp 463 649
all 650
all 651
all 652
+ 122 573
+ 17 576
= 654 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
= 585 655
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 662 669
imp 593 670
all 671
all 672
all 673
all 674
+ 17 323
= 437 676
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
all 684
* 0 5
+ 122 686
+ 17 48
= 687 688
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 114
imp 114 695
imp 697 89
imp 696 698
imp 699 89
all 700
all 701
= 137 0
= 5 122
imp 703 704
= 229 482
imp 706 89
all 707
imp 708 89
= 179 482
imp 710 89
all 711
imp 712 89
+ 576 17
= 714 137
imp 715 89
all 716
imp 717 89
imp 718 89
imp 713 719
imp 720 89
imp 709 721
imp 722 89
imp 705 723
imp 724 89
imp 703 341
+ 576 5
= 727 122
imp 728 89
all 729
imp 730 89
imp 731 89
imp 517 732
imp 733 89
imp 709 734
imp 735 89
imp 726 736
imp 737 89
v n6
* 739 5
+ 482 740
* 739 1
+ 137 742
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 114
imp 114 750
imp 752 89
imp 751 753
imp 754 89
imp 738 755
imp 725 756
all 757
all 758
all 759
all 760
all 761
imp 278 704
+ 323 17
= 764 137
imp 765 89
all 766
imp 767 89
imp 768 89
imp 647 769
imp 770 89
imp 284 771
imp 772 89
imp 763 773
imp 774 89
imp 335 114
imp 775 776
all 777
all 778
all 779
all 780
= 347 0
imp 782 89
all 783
imp 784 89
imp 785 89
imp 346 786
imp 787 89
imp 311 788
imp 789 89
imp 307 790
imp 791 89
imp 792 201
all 793
all 794
= 70 122
imp 796 89
all 797
imp 798 89
imp 201 799
imp 799 201
imp 801 89
imp 800 802
imp 803 89
imp 358 804
all 805
all 806
all 807
+ 137 69
+ 122 70
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 279 321
= 347 137
imp 819 89
all 820
imp 821 89
imp 822 89
imp 346 823
imp 824 89
imp 311 825
imp 826 89
imp 818 827
imp 828 89
imp 829 341
all 830
imp 196 831
imp 817 832
all 833
all 834
all 835
imp 388 201
all 837
imp 398 838
imp 838 398
imp 840 89
imp 839 841
imp 842 89
all 843
imp 398 89
imp 388 389
all 846
imp 845 847
imp 847 845
imp 849 89
imp 848 850
imp 851 89
all 852
* 364 5
+ 854 51
= 376 855
imp 856 89
all 857
all 858
imp 858 89
imp 860 89
all 861
= 855 394
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
+ 376 51
= 5 869
imp 870 89
all 871
imp 872 89
imp 845 873
imp 873 845
imp 875 89
imp 874 876
imp 877 89
all 878
= 481 122
imp 880 89
all 881
imp 882 89
s 143
+ 884 1
= 885 145
imp 886 89
all 887
imp 888 89
imp 118 889
imp 883 890
all 891
all 892
all 893
all 894
+ 364 1
= 896 5
imp 897 89
all 898
imp 899 89
= 59 17
imp 901 89
all 902
imp 903 89
imp 389 89
imp 905 366
imp 904 906
all 907
imp 908 89
imp 900 909
imp 910 89
* 137 137
* 122 122
+ 912 913
* 17 17
+ 914 915
* 5 5
+ 916 917
= 918 376
+ 913 915
+ 920 917
* 1 1
+ 921 922
= 923 137
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 919 936
all 937
all 938
all 939
all 940
all 941
= 896 739
imp 943 89
all 944
imp 945 89
v n7
= 59 947
imp 948 89
all 949
imp 950 89
= 1 739
imp 905 952
imp 951 953
all 954
imp 955 89
imp 946 956
imp 957 89
= 896 482
imp 959 89
all 960
imp 961 89
+ 483 1
= 963 739
imp 964 89
all 965
imp 966 89
= 482 869
imp 968 89
all 969
imp 970 89
* 137 482
= 923 972
= 7 739
imp 974 89
all 975
imp 976 89
v n10
* 137 978
= 923 979
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
imp 977 993
imp 994 89
imp 995 89
imp 233 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 973 1001
imp 971 1002
imp 967 1003
imp 962 1004
imp 958 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 973 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
= 923 482
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1024 1037
imp 346 1038
imp 233 1039
all 1040
imp 1012 1041
imp 942 1042
imp 911 1043
all 1044
+ 915 917
+ 1046 51
* 1 122
= 1047 1048
imp 1049 89
imp 288 1050
imp 1051 89
imp 1052 89
imp 233 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 911 1064
all 1065
imp 1012 936
imp 942 1067
imp 1066 1068
imp 911 1069
all 1070
imp 911 89
imp 366 89
imp 1073 89
imp 905 1074
imp 1075 89
imp 1076 89
imp 904 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1072 1082
imp 900 1083
all 1084
= 48 5
imp 1086 89
all 1087
imp 1088 89
imp 1089 201
all 1090
imp 279 89
imp 202 1092
imp 449 1093
all 1094
all 1095
imp 346 89
imp 900 1097
imp 1098 89
imp 1099 89
imp 904 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1072 1105
imp 900 1106
all 1107
imp 449 426
imp 418 1109
all 1110
all 1111
all 1112
* 0 0
+ 1114 1
= 1115 0
imp 1116 89
all 1117
imp 1118 89
* 51 51
= 229 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1119 1125
imp 1126 89
imp 196 89
imp 1128 214
all 1129
all 1130
s 917
+ 1132 1
* 6 6
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
all 1138
+ 917 1
= 1140 917
imp 1141 89
all 1142
imp 1143 89
imp 1138 89
imp 1144 1145
imp 1146 89
all 1147
= 1140 17
imp 1149 89
all 1150
imp 1151 89
= 179 1134
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1152 1157
imp 1158 89
= 1140 241
imp 1160 89
all 1161
imp 1162 89
s 241
+ 1164 1
= 1165 1134
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1159 1175
all 1176
all 1177
imp 1159 89
all 1179
imp 1180 89
all 1181
= 5 51
imp 1183 89
imp 197 1072
imp 1184 1185
imp 449 1186
all 1187
all 1188
= 896 17
imp 1190 89
all 1191
imp 1192 89
imp 196 1072
imp 1193 1194
imp 449 1195
all 1196
all 1197
s 156
+ 1199 1
= 1200 158
imp 1201 89
all 1202
imp 1203 89
imp 118 1204
imp 311 1205
imp 883 1206
all 1207
all 1208
all 1209
all 1210
= 7 917
imp 1212 89
all 1213
imp 1214 89
imp 900 1215
all 1216
imp 1159 346
imp 1193 1218
all 1219
all 1220
all 1218
imp 900 1222
all 1223
+ 915 1
= 1225 122
imp 1226 89
all 1227
imp 1228 89
= 1140 122
imp 1230 89
all 1231
imp 1232 89
= 503 1134
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1233 1238
imp 1239 89
imp 1240 118
imp 1229 1241
all 1242
all 1243
all 1244
all 1241
imp 904 89
imp 1246 1247
imp 900 1248
all 1249
imp 1250 89
imp 900 1251
imp 1252 89
imp 911 1253
imp 1253 911
imp 1255 89
imp 1254 1256
imp 1257 89
all 1258
= 59 122
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 214 1264
imp 900 1265
all 1266
imp 905 341
imp 1263 1268
all 1269
imp 1270 89
imp 1193 1271
imp 1272 89
imp 1267 1273
imp 1156 1274
imp 1193 1275
all 1276
all 1277
= 896 364
imp 1279 89
all 1280
imp 1281 89
= 59 364
imp 1283 89
all 1284
imp 1285 89
= 1 364
imp 905 1287
imp 1286 1288
all 1289
imp 1290 89
imp 1282 1291
imp 1292 89
imp 911 1247
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 905 1298
all 1299
v n11
* 1301 947
+ 1302 122
* 978 739
v n9
* 1305 482
+ 1304 1306
v n8
* 1308 137
+ 1307 1309
= 1303 1310
imp 1311 89
+ 1310 122
= 1313 1302
imp 1312 1314
* 1301 739
* 978 947
+ 1316 1317
* 1305 137
+ 1318 1319
+ 1320 17
* 1308 482
= 1321 1322
imp 1323 89
+ 1322 17
= 1325 1320
imp 1324 1326
* 1301 482
* 1305 947
+ 1328 1329
* 1308 739
+ 1330 1331
+ 1332 5
* 978 137
= 1333 1334
imp 1335 89
+ 1334 5
= 1337 1332
imp 1336 1338
* 1301 137
* 978 482
+ 1340 1341
* 1308 947
+ 1342 1343
+ 1344 1
* 1305 739
= 1345 1346
imp 1347 89
+ 1346 1
= 1349 1344
imp 1348 1350
* 1301 1301
* 978 978
+ 1352 1353
* 1305 1305
+ 1354 1355
* 1308 1308
+ 1356 1357
* 947 947
* 739 739
+ 1359 1360
* 482 482
+ 1361 1362
+ 1363 912
* 1358 1364
= 923 1365
imp 1351 1366
imp 1339 1367
imp 1327 1368
imp 1315 1369
all 1370
all 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381
imp 1366 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 1362 912
+ 1403 913
+ 1404 915
= 1405 59
* 364 739
s 1407
+ 1408 1
= 1409 5
imp 1410 89
all 1411
imp 1412 89
* 364 482
s 1414
+ 1415 1
= 1416 5
imp 1417 89
all 1418
imp 1419 89
* 364 137
s 1421
+ 1422 1
= 1423 5
imp 1424 89
all 1425
imp 1426 89
* 364 122
s 1428
+ 1429 1
= 1430 5
imp 1431 89
all 1432
imp 1433 89
imp 1434 196
imp 1427 1435
imp 1420 1436
imp 1413 1437
imp 1406 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
imp 1445 89
imp 1402 1446
imp 1447 89
imp 1448 89
imp 1382 1449
imp 1450 89
all 936
imp 1451 1452
imp 1012 1453
imp 942 1454
imp 1066 1455
imp 911 936
all 1457
hyp
spec 1070 1 1459
mp 911 1460 1459
mp 1066 1461 1459
mp 942 1462 1459
mp 1012 1463 1459
intro 1464
gen 1465
mp 1458 1459 1466
mp 1066 1459 1459
mp 942 1468 1459
mp 1012 1469 1459
mp 1451 1470 1459
mp 1452 1467 1471
intro 1472
intro 1473
intro 1474
intro 1475
intro 1476
intro 1477
imp 346 936
all 1479
all 1480
= 7 6
imp 1482 89
all 1483
imp 1484 89
= 7 178
imp 1486 89
all 1487
imp 1488 89
imp 1489 936
spec 1480 203 1459
spec 1490 1 1491
spec 102 203 1459
mp 1485 1492 1493
gen 1494
intro 1495
all 1490
imp 1480 1497
all 1498
= 7 0
imp 1500 89
all 1501
imp 1502 89
imp 1503 936
all 1504
ind 1480
spec 191 1 1459
= 179 0
imp 1508 89
all 1509
imp 1510 89
imp 107 196
imp 1511 1512
= 503 17
imp 1514 89
all 1515
imp 1516 89
= 503 5
imp 1518 89
all 1519
imp 1520 89
imp 118 1521
imp 1517 1522
all 1523
spec 135 203 1459
spec 1524 0 1525
spec 1513 1 1526
mp 1503 1527 1459
spec 107 1 1459
mp 107 1528 1529
mp 190 1507 1530
intro 1531
dne 1532
intro 1533
gen 1534
mp 1505 1506 1535
spec 1299 1 1459
mp 905 1537 1459
= 923 739
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
spec 1070 5 1459
mp 1273 1552 1459
mp 1066 1553 1459
mp 942 1554 1459
mp 1012 1555 1459
= 923 947
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 923 1308
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
= 923 1305
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 923 978
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
= 963 947
imp 1609 89
all 1610
imp 1611 89
= 7 1308
imp 1613 89
all 1614
imp 1615 89
imp 1616 936
spec 1617 137 1459
* 51 137
spec 56 137 1459
* 51 739
s 1621
+ 1622 1
= 1623 5
imp 1624 89
all 1625
imp 1626 89
* 482 137
+ 482 1
= 1629 482
imp 1630 89
all 1631
imp 1632 89
= 896 947
imp 1634 89
all 1635
imp 1636 89
= 229 739
imp 1638 89
all 1639
imp 1640 89
+ 739 1
= 1642 5
imp 1643 89
all 1644
imp 1645 89
* 947 5
= 1623 1647
imp 1648 89
all 1649
imp 1650 89
imp 1646 1651
imp 1641 1652
imp 1637 1653
= 896 1308
imp 1655 89
all 1656
imp 1657 89
* 51 17
s 1659
+ 1660 1
* 1308 5
= 1661 1662
imp 1663 89
all 1664
imp 1665 89
imp 118 1666
imp 311 1667
imp 1658 1668
all 1669
= 896 122
imp 1671 89
all 1672
imp 1673 89
= 1661 158
imp 1675 89
all 1676
imp 1677 89
imp 118 1678
imp 311 1679
imp 1674 1680
all 1681
all 1682
spec 1210 51 1459
spec 1683 482 1684
spec 1670 137 1685
spec 1654 137 1686
mp 946 1459 1459
intro 1688
intro 1689
mp 957 1459 1690
intro 1691
dne 1692
mp 946 1687 1693
= 0 137
imp 1695 89
= 2 482
imp 1697 89
all 1698
imp 1699 89
= 0 1
imp 1701 89
imp 1702 233
imp 107 1703
spec 220 0 1459
spec 1704 137 1705
spec 107 137 1459
mp 1700 1706 1707
= 739 0
= 947 1
= 742 0
= 1 482
refl 137
law 1713
subst 1712 137 0 1459 1714
mul0 482
law 1716
subst 1711 0 137 1715 1717
* 739 482
= 1 1719
refl 1628
law 1721
subst 1720 1628 739 1459 1722
subst 1710 1628 0 1718 1723
mp 1709 1459 1724
intro 1725
refl 0
law 1727
subst 201 0 137 1459 1728
mp 703 1726 1729
intro 1730
mp 1696 1708 1731
mp 709 1694 1732
spec 102 137 1459
mp 1633 1733 1734
subst 1627 1628 739 1459 1735
subst 1616 1619 137 1620 1736
mp 1612 1618 1737
= 923 1301
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
v n12
= 923 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
v n13
= 923 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
v n14
= 923 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
* 1752 1752
+ 1794 1352
+ 1795 1353
+ 1796 1355
+ 1357 1359
+ 1798 1360
+ 1799 912
* 1797 1800
= 923 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
* 1766 1766
+ 1815 1794
+ 1816 1352
+ 1817 1353
+ 1355 1357
+ 1819 1362
+ 1820 912
* 1818 1821
= 923 1822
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
all 1835
* 1780 1780
+ 1837 1815
+ 1838 1794
+ 1839 1352
+ 1353 1360
+ 1841 1362
+ 1842 912
* 1840 1843
= 923 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
all 1857
all 1858
v n15
* 1860 1860
+ 1861 1837
+ 1862 1815
+ 1863 1794
* 1864 1364
= 923 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
all 1878
all 1879
all 1880
v n16
* 1882 1882
+ 1883 1861
+ 1884 1837
+ 1885 1357
* 1886 1364
= 923 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
all 1900
all 1901
all 1902
all 1903
v n17
* 1905 1905
+ 1906 1883
+ 1907 1355
+ 1908 1357
* 1909 1364
= 923 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
all 1923
all 1924
all 1925
all 1926
all 1927
v n18
* 1929 1929
+ 1930 1353
+ 1931 1355
+ 1932 1357
* 1933 1364
= 923 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
all 1947
all 1948
all 1949
all 1950
all 1951
all 1952
mp 1448 1459 1459
intro 1954
intro 1955
mp 1450 1459 1956
intro 1957
dne 1958
mp 1402 1459 1459
intro 1960
intro 1961
mp 1447 1959 1962
intro 1963
dne 1964
spec 1401 947 1965
spec 1953 739 1966
spec 1928 482 1967
spec 1904 137 1968
spec 1881 122 1969
spec 1859 17 1970
spec 1836 5 1971
spec 1814 1 1972
= 923 1860
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 923 1882
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 923 1905
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
= 923 1929
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
+ 1360 915
+ 2026 917
+ 2027 922
= 2028 1905
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
spec 2023 122 1459
+ 1403 917
+ 2040 922
= 2041 1882
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
spec 2036 17 1459
+ 916 922
= 2050 1860
imp 2051 89
all 2052
imp 2053 89
spec 2046 5 1459
spec 2052 1 1459
= 918 1
+ 1799 1362
* 1797 2058
= 2059 1
* 1766 1752
* 1 2058
* 1780 1766
= 2062 2063
= 1 1797
refl 1358
law 2066
subst 2065 1358 1766 1459 2067
* 1780 1
= 2069 2063
= 1 2058
refl 1364
law 2072
subst 2071 1364 1752 1459 2073
refl 2061
law 2075
subst 2070 1752 1364 2074 2076
subst 2064 1766 1358 2068 2077
subst 2060 2061 1780 1459 2078
subst 2057 1365 1780 2079 1459
mp 1781 2056 2080
intro 2081
mp 2054 2055 2082
intro 2083
mp 2048 2049 2084
intro 2085
mp 2038 2039 2086
intro 2087
mp 2025 1459 2088
intro 2089
gen 2090
mp 1384 1459 2091
intro 2092
dne 2093
mp 2012 1459 2094
intro 2095
gen 2096
mp 1387 1459 2097
intro 2098
dne 2099
mp 1999 1459 2100
intro 2101
gen 2102
mp 1390 1459 2103
intro 2104
dne 2105
mp 1986 1459 2106
intro 2107
gen 2108
mp 1393 1973 2109
intro 2110
dne 2111
mp 1793 1459 2112
intro 2113
gen 2114
mp 1572 1459 2115
intro 2116
dne 2117
mp 1779 1459 2118
intro 2119
gen 2120
mp 1575 1459 2121
intro 2122
dne 2123
mp 1765 1459 2124
intro 2125
gen 2126
mp 1578 1459 2127
intro 2128
dne 2129
mp 1751 1459 2130
intro 2131
gen 2132
mp 1581 1738 2133
intro 2134
dne 2135
mp 1608 1459 2136
intro 2137
gen 2138
mp 1027 1459 2139
intro 2140
dne 2141
mp 1595 1459 2142
intro 2143
gen 2144
mp 1030 1459 2145
intro 2146
dne 2147
mp 1582 1459 2148
intro 2149
gen 2150
mp 1033 1459 2151
intro 2152
dne 2153
mp 1569 1459 2154
intro 2155
gen 2156
mp 1036 1556 2157
intro 2158
dne 2159
mp 1551 1459 2160
intro 2161
gen 2162
mp 903 1459 2163
intro 2164
dne 2165
intro 2166
mp 904 1459 1459
intro 2168
intro 2169
mp 1294 1459 2170
intro 2171
dne 2172
mp 904 2167 2173
intro 2174
mp 911 1459 1459
intro 2176
intro 2177
mp 1294 1459 2178
intro 2179
dne 2180
mp 911 2175 2181
intro 2182
mp 1295 2183 1459
mp 1037 1459 2184
intro 2185
gen 2186
mp 1297 1538 2187
intro 2188
dne 2189
mp 936 1459 2190
intro 2191
+ 1120 915
+ 2193 917
+ 2194 922
= 2195 122
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
spec 934 51 1459
+ 1120 1114
+ 2207 917
+ 2208 922
= 2209 17
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
spec 2203 0 1459
+ 2207 1114
+ 2218 922
= 2219 5
imp 2220 89
all 2221
imp 2222 89
spec 2214 0 1459
+ 2218 1114
= 2225 1
spec 2221 0 1459
refl 1
law 2228
subst 366 1 51 1459 2229
+ 51 0
add0 51
law 2232
+ 51 1114
= 2234 229
mul0 0
law 2236
refl 2234
law 2238
subst 2235 1114 0 2237 2239
+ 1 1114
= 2225 2241
= 2218 1
= 2218 2241
= 2207 1
= 2207 2241
spec 56 51 1459
refl 2207
law 2248
subst 2246 1120 51 2247 2249
subst 2245 2234 2231 2240 2250
subst 2245 2231 51 2233 2251
refl 2218
law 2253
subst 2244 2207 51 2252 2254
subst 2243 2234 2231 2240 2255
subst 2243 2231 51 2233 2256
refl 2225
law 2258
subst 2242 2218 51 2257 2259
subst 2226 2234 2231 2240 2260
subst 2226 2231 51 2233 2261
subst 2226 51 1 2230 2262
mp 2226 2227 2263
intro 2264
mp 2223 2224 2265
intro 2266
mp 2216 2217 2267
intro 2268
mp 2205 2206 2269
intro 2270
mp 936 1459 2271
intro 2272
mp 905 2192 2273
intro 2274
dne 2275
mp 936 1459 2276
intro 2277
+ 1114 915
+ 2279 917
+ 2280 922
= 2281 122
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
spec 934 0 1459
+ 1114 1114
+ 2293 917
+ 2294 922
= 2295 17
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
spec 2289 0 1459
+ 2293 1114
+ 2304 922
= 2305 5
imp 2306 89
all 2307
imp 2308 89
spec 2300 0 1459
+ 2304 1114
= 2311 1
spec 2307 0 1459
subst 366 1 0 1459 2229
+ 0 0
add0 0
law 2316
+ 0 1114
= 2318 2
refl 2318
law 2320
subst 2319 1114 0 2237 2321
= 2311 2241
= 2304 1
= 2304 2241
= 2293 1
= 2293 2241
refl 2293
law 2328
subst 2327 1114 0 2237 2329
subst 2326 2318 2315 2322 2330
subst 2326 2315 0 2317 2331
refl 2304
law 2333
subst 2325 2293 0 2332 2334
subst 2324 2318 2315 2322 2335
subst 2324 2315 0 2317 2336
refl 2311
law 2338
subst 2323 2304 0 2337 2339
subst 2312 2318 2315 2322 2340
subst 2312 2315 0 2317 2341
subst 2312 0 1 2314 2342
mp 2312 2313 2343
intro 2344
mp 2309 2310 2345
intro 2346
mp 2302 2303 2347
intro 2348
mp 2291 2292 2349
intro 2350
mp 936 1459 2351
intro 2352
mp 202 2278 2353
intro 2354
dne 2355
intro 2356
imp 288 936
spec 2358 1 1459
= 25 122
imp 2360 89
all 2361
imp 2362 89
imp 131 196
imp 647 2364
spec 1524 5 1525
spec 2365 17 2366
mp 346 2367 1459
= 179 241
imp 2369 89
all 2370
imp 2371 89
= 503 6
imp 2373 89
all 2374
imp 2375 89
imp 2376 131
spec 227 5 1459
spec 2377 17 2378
mp 2372 2379 1459
mp 2363 2368 2380
mp 263 2359 2381
intro 2382
gen 2383
mp 1480 2357 2384
intro 2385
gen 2386
intro 2387
gen 2388
mp 1499 1536 2389
mp 1481 1496 2390
intro 2391
intro 2392
intro 2393
intro 2394
mp 1456 1478 2395
intro 2396
imp 346 1299
all 2398
all 2399
imp 1489 1299
spec 2399 203 1459
spec 2401 1 2402
mp 1485 2403 1493
gen 2404
intro 2405
all 2401
imp 2399 2407
all 2408
imp 1503 1299
all 2410
ind 2399
mp 2411 2412 1535
spec 1107 1 1459
= 51 1
imp 2415 89
imp 2416 900
imp 233 2417
spec 220 51 1459
spec 2418 1 2419
spec 1704 1 1705
mp 107 2421 1529
subst 201 0 1 1459 1728
mp 201 1459 2423
intro 2424
mp 1702 2422 2425
mp 233 2420 2426
refl 51
law 2428
subst 389 51 1 1459 2429
mp 389 1459 2430
intro 2431
mp 2416 2427 2432
mp 900 2414 2433
mp 1072 2434 1459
imp 911 1264
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 263 1299
spec 2441 1 1459
mp 346 2442 1459
imp 900 2416
spec 199 51 1459
spec 2444 1 2445
mp 900 2446 1459
mp 2415 2447 2230
intro 2448
mp 905 2443 2449
= 59 137
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 911 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
spec 2458 1 1459
imp 426 449
imp 799 2462
spec 1112 1 1459
spec 1111 5 2464
spec 2463 17 2465
mp 904 2466 1459
mp 799 2467 1459
mp 1263 2176 2468
intro 2469
mp 2437 2461 2470
intro 2471
intro 2472
mp 904 2473 2173
intro 2474
mp 911 2475 2181
intro 2476
mp 1295 2477 1459
mp 2460 1459 2478
intro 2479
gen 2480
mp 1297 2450 2481
intro 2482
dne 2483
intro 2484
mp 346 1459 1459
intro 2486
intro 2487
mp 1098 1459 2488
intro 2489
dne 2490
mp 346 2485 2491
intro 2492
mp 900 1459 1459
intro 2494
intro 2495
mp 1098 1459 2496
intro 2497
dne 2498
mp 900 2493 2499
intro 2500
mp 1099 1459 1459
intro 2502
intro 2503
mp 1101 1459 2504
intro 2505
dne 2506
mp 1099 2501 2507
intro 2508
mp 1101 1459 2170
intro 2510
dne 2511
mp 904 2509 2512
intro 2513
mp 1102 2514 1459
mp 2440 1459 2515
intro 2516
gen 2517
mp 1104 2435 2518
intro 2519
dne 2520
mp 1298 1459 2521
intro 2522
imp 92 89
imp 911 2524
imp 2525 89
spec 1296 1 1459
spec 92 1 1459
mp 92 2176 2528
intro 2529
mp 2526 2527 2530
intro 2531
mp 1298 1459 2532
intro 2533
mp 1072 2523 2534
intro 2535
dne 2536
mp 1298 1459 2537
intro 2538
imp 402 89
imp 1293 2540
imp 2541 89
spec 1296 364 1459
mp 1293 1459 1459
spec 97 364 1459
subst 402 0 1 2314 2545
mp 402 2544 2546
intro 2547
mp 2542 2543 2548
intro 2549
mp 1298 1459 2550
intro 2551
mp 202 2539 2552
intro 2553
dne 2554
intro 2555
intro 2556
imp 288 1299
spec 2558 1 1459
mp 263 2559 2381
intro 2560
gen 2561
mp 2399 2557 2562
intro 2563
gen 2564
intro 2565
gen 2566
mp 2409 2413 2567
mp 2400 2406 2568
mp 1300 2397 2569
intro 2570
= 8 51
imp 2572 89
all 2573
imp 2574 89
imp 1286 89
imp 2575 2576
imp 900 2577
all 2578
s 364
+ 2580 1
* 364 364
= 2581 2582
imp 2583 89
all 2584
imp 2585 89
= 2581 1134
imp 2587 89
all 2588
imp 2589 89
imp 214 2576
imp 900 2591
all 2592
imp 2593 1293
imp 2590 2594
imp 1282 2595
spec 1277 364 1459
spec 2596 51 2597
+ 364 0
= 2599 364
spec 1280 0 1459
= 2599 1
+ 51 51
= 1 2603
= 2603 1
s 2231
= 2606 203
refl 2606
law 2608
subst 2607 2231 51 2233 2609
addS 51 0
law 2611
subst 2605 2606 364 2610 2612
refl 2603
law 2614
subst 2604 2603 364 2613 2615
refl 364
law 2617
subst 1287 364 2603 2616 2618
+ 2603 0
add0 2603
law 2621
+ 1 0
= 2599 2623
refl 2599
law 2625
subst 2624 364 2603 2616 2626
subst 2602 2620 2603 2622 2627
subst 2602 2603 364 2619 2628
mp 2600 2601 2629
intro 2630
mp 1282 2598 2631
+ 2580 51
= 2633 2582
spec 2584 51 1459
= 2633 1
+ 51 2603
+ 51 2637
= 1 2582
= 2582 1
* 2603 2603
= 2641 1
+ 2603 2603
+ 2603 1
+ 51 229
= 2644 2645
+ 51 5
+ 2647 1
+ 51 8
= 2648 2649
all 2650
spec 23 51 1459
spec 2651 51 2652
spec 2646 2603 2653
* 51 2603
+ 2655 2655
= 2656 1
+ 2603 2655
= 2658 2644
= 2655 1
+ 1120 1120
= 2661 1
+ 51 1120
= 2663 229
refl 2663
law 2665
subst 2664 1120 51 2247 2666
+ 1 1120
= 2661 2668
refl 2661
law 2670
subst 2669 1120 51 2247 2671
subst 2662 2663 2603 2667 2672
* 51 229
+ 1120 55
= 2674 2675
* 51 8
* 51 5
+ 2678 55
= 2677 2679
all 2680
spec 74 51 1459
spec 2681 51 2682
spec 2676 51 2683
subst 2660 2661 2603 2673 2684
refl 2658
law 2686
subst 2659 2655 2603 2685 2687
+ 1 2655
= 2656 2689
refl 2656
law 2691
subst 2690 2655 2603 2685 2692
subst 2657 2658 2643 2688 2693
* 2603 1
+ 55 55
= 2695 2696
* 2647 1
+ 55 59
= 2698 2699
all 2700
spec 80 51 1459
spec 2701 51 2702
spec 2697 2603 2703
subst 2642 2656 2643 2694 2704
subst 2642 2643 2638 2654 2705
* 2603 364
= 2707 2695
refl 2707
law 2709
subst 2708 364 2603 2616 2710
* 1 364
= 2582 2712
refl 2582
law 2714
subst 2713 364 2603 2616 2715
subst 2640 2707 2641 2711 2716
subst 2640 2641 2638 2706 2717
subst 2639 2582 2638 2718 2715
+ 2637 51
= 2720 1
+ 2603 51
+ 51 2722
= 2723 229
spec 2646 51 2653
refl 2723
law 2726
subst 2724 2722 2637 2725 2727
+ 2637 1
+ 51 2644
= 2729 2730
spec 2651 2603 2652
spec 2731 51 2732
subst 2721 2723 2638 2728 2733
+ 1 51
= 2633 2735
= 2580 1
s 2603
= 1 2722
= 2722 1
s 2620
= 2741 203
refl 2741
law 2743
subst 2742 2620 2603 2622 2744
addS 2603 0
law 2746
subst 2740 2741 2738 2745 2747
refl 2722
law 2749
subst 2739 2722 2738 2748 2750
= 2580 203
refl 2580
law 2753
subst 2752 364 2603 2616 2754
subst 2737 2738 2722 2751 2755
subst 2737 2722 2637 2725 2756
refl 2633
law 2758
subst 2736 2580 2637 2757 2759
subst 2636 2720 2638 2734 2760
subst 2636 2638 2582 2719 2761
mp 2634 2635 2762
intro 2763
mp 2586 2632 2764
= 896 51
imp 2766 89
all 2767
imp 2768 89
spec 191 51 1459
imp 118 900
imp 1193 2771
all 2772
spec 135 364 1459
spec 2773 1 2774
spec 2772 51 2775
mp 900 2776 1459
mp 2575 2777 1459
mp 2769 2770 2778
intro 2779
intro 2780
intro 2781
gen 2782
mp 2579 2765 2783
mp 1293 2571 2784
intro 2785
= 1140 137
imp 2787 89
all 2788
imp 2789 89
= 481 1134
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2790 2795
imp 2796 89
imp 2797 118
all 2798
imp 2799 1264
imp 900 2800
all 2801
imp 2802 89
imp 1193 2803
imp 2804 89
imp 1273 2805
imp 2805 1273
imp 2807 89
imp 2806 2808
spec 1258 5 1459
mp 2807 1459 1459
intro 2811
intro 2812
mp 2809 2810 2813
intro 2814
dne 2815
mp 1193 1459 1459
= 8 122
imp 2818 89
all 2819
imp 2820 89
imp 2821 2455
imp 900 2822
spec 2823 1 1459
mp 900 2824 1459
imp 1521 89
imp 2826 2821
spec 1130 5 1459
spec 2827 1 2828
imp 2797 89
all 2830
spec 1181 17 1459
= 481 137
imp 2833 89
all 2834
imp 2835 89
spec 191 122 1459
* 241 241
+ 2838 1
= 2839 137
imp 2840 89
all 2841
imp 2842 89
= 481 2838
imp 2844 89
all 2845
imp 2846 89
* 480 480
= 963 2848
imp 2849 89
all 2850
imp 2851 89
+ 2848 1
= 2853 5
imp 2854 89
all 2855
imp 2856 89
= 963 5
imp 2858 89
all 2859
imp 2860 89
imp 2857 2861
imp 2852 2862
s 739
+ 2864 1
= 2865 17
imp 2866 89
all 2867
imp 2868 89
= 2865 5
imp 2870 89
all 2871
imp 2872 89
imp 118 2873
imp 2869 2874
all 2875
* 178 178
spec 135 241 1459
spec 2876 2877 2878
spec 2863 122 2879
mp 2847 2880 1459
= 2839 917
imp 2882 89
all 2883
imp 2884 89
= 2853 915
imp 2886 89
all 2887
imp 2888 89
= 1225 5
imp 2890 89
all 2891
imp 2892 89
imp 2893 2857
imp 2889 2894
* 483 483
+ 2896 1
= 2897 17
imp 2898 89
all 2899
imp 2900 89
= 2897 5
imp 2902 89
all 2903
imp 2904 89
imp 118 2905
imp 2901 2906
all 2907
spec 135 2877 1459
spec 2908 922 2909
spec 2895 122 2910
= 481 17
imp 2912 89
all 2913
imp 2914 89
= 481 5
imp 2916 89
all 2917
imp 2918 89
= 2853 69
imp 2920 89
all 2921
imp 2922 89
imp 2919 2923
imp 2915 2924
= 963 122
imp 2926 89
all 2927
imp 2928 89
* 483 17
+ 2930 1
= 2931 158
imp 2932 89
all 2933
imp 2934 89
imp 118 2935
imp 2929 2936
all 2937
= 2865 122
imp 2939 89
all 2940
imp 2941 89
* 2864 17
+ 2943 1
= 2944 158
imp 2945 89
all 2946
imp 2947 89
imp 118 2948
imp 2942 2949
all 2950
all 2951
spec 167 178 1459
spec 2952 1 2953
spec 2938 178 2954
spec 2925 1 2955
imp 131 2919
imp 883 2957
= 963 17
imp 2959 89
all 2960
imp 2961 89
imp 118 2861
imp 2962 2963
all 2964
spec 135 178 1459
spec 2965 5 2966
spec 2958 1 2967
mp 1517 2968 1459
= 1140 482
imp 2970 89
all 2971
imp 2972 89
= 963 1134
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2973 2978
imp 2979 89
imp 2980 131
spec 2981 1 1459
mp 2797 2982 1459
mp 118 2969 2983
mp 1521 2956 2984
mp 1521 2985 2984
mp 2885 2911 2986
mp 2790 1459 1459
intro 2988
intro 2989
mp 2796 1459 2990
intro 2991
dne 2992
mp 2790 2987 2993
mp 2843 2881 2994
mp 2836 2837 2995
mp 89 1459 2996
intro 2997
gen 2998
mp 2831 2832 2999
intro 3000
dne 3001
intro 3002
mp 1128 2829 3003
mp 214 2825 3004
mp 1263 3005 1459
intro 3006
intro 3007
intro 3008
gen 3009
mp 2802 2817 3010
intro 3011
mp 2805 2816 3012
intro 3013
intro 3014
intro 3015
gen 3016
gen 3017
mp 1278 2786 3018
intro 3019
mp 910 1459 2496
intro 3021
dne 3022
mp 900 1459 3023
imp 1240 89
all 3025
spec 1181 5 1459
imp 905 321
imp 2454 3028
all 3029
imp 3030 89
imp 1674 3031
imp 3032 89
imp 1521 1072
imp 1674 3034
imp 426 3035
spec 1197 5 1459
spec 3036 17 3037
mp 799 3038 1459
mp 1193 3039 1459
= 503 178
imp 3041 89
all 3042
imp 3043 89
imp 196 1521
imp 3044 3045
imp 118 2919
imp 2915 3047
all 3048
spec 135 6 1459
spec 3049 203 3050
spec 3046 17 3051
imp 131 2376
spec 185 5 1459
spec 3053 1 3054
imp 2797 131
spec 3056 1 1459
mp 1240 3057 1459
mp 118 3055 3058
mp 183 3052 3059
imp 2797 288
spec 1223 17 1459
mp 1674 1459 1459
intro 3063
intro 3064
mp 3032 1459 3065
intro 3066
dne 3067
mp 1674 3062 3068
spec 3061 1 3069
mp 1240 3070 1459
mp 263 3060 3071
mp 647 3040 3072
mp 3033 3073 1459
mp 89 1459 3074
intro 3075
gen 3076
mp 3026 3027 3077
intro 3078
dne 3079
intro 3080
intro 3081
intro 3082
gen 3083
mp 1250 3024 3084
intro 3085
intro 3086
mp 1254 1459 3087
mp 900 2414 1459
mp 1072 3089 1459
imp 2980 118
all 3091
imp 3092 2455
imp 900 3093
spec 3094 1 1459
imp 278 89
spec 1095 1 1459
spec 1094 17 3097
= 64 17
spec 1261 5 1459
* 5 17
= 3101 1
= 1 69
* 1 17
= 70 3104
spec 66 5 1459
spec 3105 1 3106
refl 59
law 3108
subst 3103 59 64 3107 3109
subst 3102 59 17 1459 3110
mp 3099 3100 3111
intro 3112
mp 1263 3098 3113
= 0 17
imp 233 1702
spec 199 0 1459
spec 3116 17 3117
imp 900 233
imp 371 3119
imp 118 233
imp 311 3121
all 3122
spec 135 51 1459
spec 3123 364 3124
spec 3120 17 3125
spec 112 51 1459
mp 371 3126 3127
mp 1674 3128 1459
mp 284 3118 3129
refl 17
law 3131
subst 321 17 0 1459 3132
mp 3115 3130 3133
intro 3134
mp 3096 3114 3135
mp 201 3136 2423
intro 3137
mp 1702 2422 3138
mp 233 2420 3139
= 5 17
imp 1521 525
spec 199 5 1459
spec 3142 17 3143
mp 647 3144 1459
= 70 17
spec 53 5 1459
subst 3146 51 1 2230 3147
subst 3103 59 5 3148 3109
subst 524 59 17 1459 3149
mp 3141 3145 3150
intro 3151
mp 389 3152 2430
intro 3153
mp 2416 3140 3154
mp 900 3095 3155
= 1225 137
imp 3157 89
all 3158
imp 3159 89
+ 913 1
= 3161 482
imp 3162 89
all 3163
imp 3164 89
imp 3165 2981
= 1225 739
imp 3167 89
all 3168
imp 3169 89
= 1140 739
imp 3171 89
all 3172
imp 3173 89
= 2865 1134
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3174 3179
imp 3180 89
imp 3181 118
imp 3170 3182
all 3183
spec 1244 122 1459
spec 3184 5 3185
spec 3166 1 3186
all 292
imp 3188 89
= 1225 289
imp 3190 89
all 3191
imp 3192 89
= 3161 508
imp 3194 89
all 3195
imp 3196 89
+ 508 1
= 3198 5
imp 3199 89
all 3200
imp 3201 89
= 3161 5
imp 3203 89
all 3204
imp 3205 89
imp 3202 3206
imp 3197 3207
+ 912 1
= 3209 17
imp 3210 89
all 3211
imp 3212 89
= 3209 5
imp 3214 89
all 3215
imp 3216 89
imp 118 3217
imp 3213 3218
all 3219
spec 135 917 1459
spec 3220 69 3221
spec 3208 122 3222
= 25 17
imp 3224 89
all 3225
imp 3226 89
= 123 137
imp 3228 89
all 3229
imp 3230 89
= 3161 453
imp 3232 89
all 3233
imp 3234 89
imp 131 3235
imp 3231 3236
= 138 482
imp 3238 89
all 3239
imp 3240 89
= 157 573
imp 3242 89
all 3243
imp 3244 89
imp 118 3245
imp 3241 3246
all 3247
= 1629 122
imp 3249 89
all 3250
imp 3251 89
* 482 17
+ 3253 1
= 3254 158
imp 3255 89
all 3256
imp 3257 89
imp 118 3258
imp 3252 3259
all 3260
all 3261
spec 167 5 1459
spec 3262 17 3263
spec 3248 5 3264
spec 3237 5 3265
imp 127 89
= 138 5
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
= 8 137
imp 3273 89
all 3274
imp 3275 89
imp 3272 3276
spec 216 17 1459
spec 3277 5 3278
mp 3267 3279 1459
mp 2363 3266 3280
spec 102 5 1459
mp 3227 3281 3282
mp 3193 3223 3283
= 69 122
= 289 1
imp 3286 3202
spec 120 69 1459
spec 3287 122 3288
mp 3285 3289 1459
mp 3189 3284 3290
mp 3160 3187 3291
mp 2797 3292 1459
intro 3293
gen 3294
mp 2799 3156 3295
mp 1263 3296 3113
mp 89 1459 3297
intro 3298
all 3056
spec 3094 5 1459
mp 1193 3301 1459
= 3161 137
imp 3303 89
all 3304
imp 3305 89
= 3209 482
imp 3307 89
all 3308
imp 3309 89
imp 2980 3271
imp 3310 3311
spec 3184 17 3185
spec 3312 1 3313
= 3161 289
imp 3315 89
all 3316
imp 3317 89
= 3209 508
imp 3319 89
all 3320
imp 3321 89
imp 3202 3217
imp 3322 3323
+ 1362 1
= 3325 17
imp 3326 89
all 3327
imp 3328 89
= 3325 5
imp 3330 89
all 3331
imp 3332 89
imp 118 3333
imp 3329 3334
all 3335
spec 135 915 1459
spec 3336 69 3337
spec 3324 122 3338
= 123 122
imp 3340 89
all 3341
imp 3342 89
= 138 137
imp 3344 89
all 3345
imp 3346 89
= 3209 453
imp 3348 89
all 3349
imp 3350 89
imp 3271 3351
imp 3347 3352
= 3254 573
imp 3354 89
all 3355
imp 3356 89
imp 118 3357
imp 1633 3358
all 3359
= 1642 122
imp 3361 89
all 3362
imp 3363 89
* 739 17
+ 3365 1
= 3366 158
imp 3367 89
all 3368
imp 3369 89
imp 118 3370
imp 3364 3371
all 3372
all 3373
spec 167 17 1459
spec 3374 17 3375
spec 3360 17 3376
spec 3353 5 3377
spec 102 17 1459
mp 3343 3378 3379
mp 127 3380 1459
mp 3318 3339 3381
mp 3189 3382 3290
mp 3306 3314 3383
mp 2797 3384 1459
intro 3385
gen 3386
mp 3300 3302 3387
mp 799 3388 1459
mp 89 1459 3389
intro 3390
mp 210 3299 3391
intro 3392
dne 3393
mp 89 1459 3394
intro 3395
gen 3396
mp 903 1459 3397
intro 3398
dne 3399
intro 3400
mp 346 3401 2491
intro 3402
mp 900 3403 2499
intro 3404
mp 1099 3405 2507
intro 3406
mp 904 3407 2512
intro 3408
mp 1102 3409 1459
mp 89 1459 3410
intro 3411
gen 3412
mp 1104 3090 3413
intro 3414
dne 3415
intro 3416
dne 3417
intro 3418
mp 1250 1459 1459
intro 3420
intro 3421
mp 1252 1459 3422
intro 3423
dne 3424
mp 1250 3419 3425
intro 3426
mp 1252 1459 2496
intro 3428
dne 3429
mp 900 3427 3430
intro 3431
mp 1253 3432 1459
intro 3433
mp 1255 3088 3434
intro 3435
gen 3436
mp 1259 3020 3437
intro 3438
spec 1130 1 1459
spec 1129 5 3440
= 503 122
imp 3442 89
all 3443
imp 3444 89
spec 191 17 1459
+ 1134 1
= 3447 122
imp 3448 89
all 3449
imp 3450 89
= 481 2877
imp 3452 89
all 3453
imp 3454 89
+ 2877 1
= 3456 5
imp 3457 89
all 3458
imp 3459 89
imp 3460 2919
imp 3455 3461
* 203 203
spec 2965 3463 2966
spec 3462 17 3464
mp 1237 1459 1459
intro 3466
intro 3467
mp 1239 1459 3468
intro 3469
dne 3470
mp 1237 3465 3471
= 3447 915
imp 3473 89
all 3474
imp 3475 89
= 3456 913
imp 3477 89
all 3478
imp 3479 89
imp 3206 3460
imp 3480 3481
= 2839 17
imp 3483 89
all 3484
imp 3485 89
= 2839 5
imp 3487 89
all 3488
imp 3489 89
imp 118 3490
imp 3486 3491
all 3492
spec 135 3463 1459
spec 3493 917 3494
spec 3482 17 3495
= 3456 158
imp 3497 89
all 3498
imp 3499 89
imp 196 3500
imp 647 3501
= 503 137
imp 3503 89
all 3504
imp 3505 89
* 241 17
+ 3507 1
= 3508 453
imp 3509 89
all 3510
imp 3511 89
imp 118 3512
imp 3506 3513
all 3514
* 480 17
+ 3516 1
= 3517 158
imp 3518 89
all 3519
imp 3520 89
imp 118 3521
imp 883 3522
all 3523
all 3524
spec 167 203 1459
spec 3525 5 3526
spec 3515 203 3527
spec 3502 5 3528
mp 346 3529 1459
mp 346 3530 1459
mp 3476 3496 3531
mp 1229 3532 1459
mp 3451 3472 3533
mp 3445 3446 3534
intro 3535
mp 1097 3441 3536
intro 3537
intro 3538
gen 3539
gen 3540
gen 3541
mp 1245 3439 3542
intro 3543
imp 1240 263
imp 1674 3545
spec 1220 5 1459
spec 3546 1 3547
mp 1193 3548 1459
mp 1159 3549 1459
intro 3550
gen 3551
intro 3552
gen 3553
mp 1224 3544 3554
intro 3555
imp 131 89
imp 3557 263
spec 478 5 1459
spec 3558 1 3559
= 179 17
imp 3561 89
all 3562
imp 3563 89
spec 191 5 1459
= 1225 17
imp 3566 89
all 3567
imp 3568 89
= 179 915
imp 3570 89
all 3571
imp 3572 89
= 503 913
imp 3574 89
all 3575
imp 3576 89
imp 3206 1521
imp 3577 3578
spec 3049 917 3050
spec 3579 5 3580
spec 1216 5 1459
mp 1193 3582 1459
mp 3573 3581 3583
= 1225 917
imp 3585 89
all 3586
imp 3587 89
= 3161 915
imp 3589 89
all 3590
imp 3591 89
imp 2893 3206
imp 3592 3593
spec 3220 922 3221
spec 3594 5 3595
= 3161 69
imp 3597 89
all 3598
imp 3599 89
imp 131 3600
imp 127 3601
spec 3262 1 3263
spec 165 5 3603
spec 3602 1 3604
mp 118 3605 1459
mp 118 3606 1459
mp 3588 3596 3607
mp 1152 1459 1459
intro 3609
intro 3610
mp 1158 1459 3611
intro 3612
dne 3613
mp 1152 3608 3614
mp 3569 3584 3615
mp 3564 3565 3616
intro 3617
mp 210 3560 3618
intro 3619
intro 3620
gen 3621
gen 3622
mp 1221 3556 3623
intro 3624
s 2678
+ 3626 1
= 3627 917
imp 3628 89
all 3629
imp 3630 89
= 7 3626
imp 3632 89
all 3633
imp 3634 89
= 179 1660
imp 3636 89
all 3637
imp 3638 89
= 1661 5
imp 3640 89
all 3641
imp 3642 89
imp 3643 196
imp 3639 3644
s 55
spec 1524 3646 1525
spec 3645 922 3647
= 203 3646
= 6 1
imp 3650 196
spec 120 203 1459
spec 3651 3646 3652
= 1 3626
= 3626 1
spec 15 1 1459
spec 14 51 3656
+ 5 51
= 1 3658
= 3658 1
s 2623
+ 5 0
s 3662
= 3663 203
add0 1
law 3665
refl 3661
law 3667
subst 3664 2623 1 3666 3668
addS 1 0
law 3670
subst 3660 3661 203 3669 3671
refl 2735
law 3673
subst 3659 2735 203 3672 3674
= 3626 203
spec 56 1 1459
refl 3646
law 3678
subst 3676 55 1 3677 3679
subst 3655 203 2735 3675 3680
subst 3655 2735 229 3657 3681
subst 3654 3646 229 3682 3679
subst 3650 2735 229 3657 3675
subst 3650 229 3646 3683 3684
mp 3649 3653 3685
mp 3635 3648 3686
= 1661 915
imp 3688 89
all 3689
imp 3690 89
imp 2893 3643
imp 3691 3692
* 51 122
s 3694
+ 3695 1
= 3696 17
imp 3697 89
all 3698
imp 3699 89
= 3696 5
imp 3701 89
all 3702
imp 3703 89
imp 118 3704
imp 3700 3705
all 3706
spec 135 3646 1459
spec 3707 922 3708
spec 3693 922 3709
= 1661 69
imp 3711 89
all 3712
imp 3713 89
imp 118 3714
imp 311 3715
imp 1193 3716
spec 1683 1 1684
spec 1682 1 3718
spec 3717 1 3719
mp 900 3720 1459
spec 3120 1 3125
mp 371 3722 3127
mp 900 3723 1459
mp 233 3721 3724
spec 102 1 1459
mp 102 3725 3726
mp 3631 3710 3727
= 922 922
= 917 1
imp 3730 2893
spec 120 922 1459
spec 3731 922 3732
refl 922
law 3734
mp 3729 3733 3735
mp 1144 3728 3736
mp 3631 3687 3737
intro 3738
gen 3739
mp 1217 3625 3740
intro 3741
= 1200 3516
imp 3743 89
all 3744
imp 3745 89
* 482 122
s 3747
+ 3748 1
* 483 122
= 3749 3750
imp 3751 89
all 3752
imp 3753 89
+ 3750 1
= 3755 5
imp 3756 89
all 3757
imp 3758 89
= 3749 5
imp 3760 89
all 3761
imp 3762 89
imp 3759 3763
imp 3754 3764
* 739 137
s 3766
+ 3767 1
= 3768 17
imp 3769 89
all 3770
imp 3771 89
= 3768 5
imp 3773 89
all 3774
imp 3775 89
imp 118 3776
imp 3772 3777
all 3778
* 241 5
s 158
spec 135 3781 1459
spec 3779 3780 3782
spec 3765 70 3783
+ 156 51
+ 3785 1
= 3786 3516
imp 3787 89
all 3788
imp 3789 89
= 1200 3785
imp 3791 89
all 3792
imp 3793 89
+ 3747 51
= 3749 3795
imp 3796 89
all 3797
imp 3798 89
+ 3795 1
= 3800 5
imp 3801 89
all 3802
imp 3803 89
imp 3804 3763
imp 3799 3805
+ 158 51
spec 3779 3807 3782
spec 3806 3780 3808
= 3781 3807
= 1199 1
imp 3811 3763
spec 120 3781 1459
spec 3812 3807 3813
* 5 122
+ 51 3815
= 1 3785
= 3785 1
+ 3815 51
* 17 137
+ 3820 1
+ 1 3820
= 3821 3822
spec 15 3815 1459
spec 3823 51 3824
= 3785 2735
* 1 137
= 455 3827
spec 66 122 1459
spec 3828 5 3829
refl 3807
law 3831
subst 3826 158 3815 3830 3832
subst 3818 3819 3816 3825 3833
subst 3817 3807 3816 3834 3832
s 3815
+ 3820 51
= 1 3837
= 3837 1
+ 3815 0
s 3840
+ 3820 0
s 3842
= 3843 203
add0 3815
law 3845
refl 3841
law 3847
subst 3844 3840 3815 3846 3848
addS 3815 0
law 3850
subst 3839 3841 3836 3849 3851
refl 3819
law 3853
subst 3838 3819 3836 3852 3854
= 1199 203
refl 3781
law 3857
subst 3856 158 3815 3830 3858
subst 3811 3836 3819 3855 3859
subst 3811 3819 3816 3825 3860
subst 3811 3816 3807 3835 3861
mp 3810 3814 3862
mp 3794 3809 3863
+ 156 17
+ 3865 1
= 3866 3516
imp 3867 89
all 3868
imp 3869 89
= 3786 3865
imp 3871 89
all 3872
imp 3873 89
+ 3747 122
= 3800 3875
imp 3876 89
all 3877
imp 3878 89
+ 3875 1
= 3880 5
imp 3881 89
all 3882
imp 3883 89
imp 3884 3804
imp 3879 3885
+ 3766 51
+ 3887 1
= 3888 17
imp 3889 89
all 3890
imp 3891 89
= 3888 5
imp 3893 89
all 3894
imp 3895 89
imp 118 3896
imp 3892 3897
all 3898
+ 158 5
spec 135 3807 1459
spec 3899 3900 3901
spec 3886 3780 3902
= 157 156
imp 3904 89
all 3905
imp 3906 89
+ 3747 1
= 3908 3747
imp 3909 89
all 3910
imp 3911 89
+ 3747 5
= 3800 3913
imp 3914 89
all 3915
imp 3916 89
imp 233 3917
imp 3912 3918
+ 3766 1
= 3920 3766
imp 3921 89
all 3922
imp 3923 89
+ 3766 17
+ 3925 1
+ 3766 5
= 3926 3927
imp 3928 89
all 3929
imp 3930 89
imp 118 3931
imp 3924 3932
all 3933
* 947 482
+ 3935 1
= 3936 122
imp 3937 89
all 3938
imp 3939 89
+ 3935 17
+ 3941 1
= 3942 145
imp 3943 89
all 3944
imp 3945 89
imp 118 3946
imp 3940 3947
all 3948
all 3949
spec 154 158 1459
spec 3950 158 3951
spec 3934 51 3952
spec 3919 5 3953
spec 102 158 1459
mp 3907 3954 3955
mp 311 3956 1459
mp 3874 3903 3957
= 3900 3780
= 3865 1
imp 3960 3884
spec 120 3900 1459
spec 3961 3780 3962
+ 5 3815
= 1 3516
= 3516 1
+ 51 122
* 3967 5
+ 51 137
* 3969 17
= 3970 1
+ 2678 158
+ 1659 156
= 3973 1
+ 5 158
+ 17 156
= 3976 25
refl 3975
law 3978
subst 3977 158 3815 3830 3979
+ 1 156
= 3973 3981
spec 56 5 1459
refl 3972
law 3984
subst 3982 2678 5 3983 3985
subst 3974 3975 3964 3980 3986
* 3969 1
+ 55 455
= 3988 3989
spec 2701 122 2702
spec 3990 5 3991
subst 3971 3972 3964 3987 3992
= 3516 3104
= 480 1
+ 122 51
+ 1 137
= 138 3997
spec 15 122 1459
spec 3998 51 3999
+ 137 51
= 1 4001
= 4001 1
+ 122 0
s 4004
+ 137 0
s 4006
= 4007 203
add0 122
law 4009
refl 4005
law 4011
subst 4008 4004 122 4010 4012
addS 122 0
law 4014
subst 4003 4005 241 4013 4015
refl 3996
law 4017
subst 4002 3996 241 4016 4018
subst 3995 3996 3967 4000 4019
refl 3780
law 4021
subst 3994 241 3967 4020 4022
subst 3966 3968 3964 3993 4023
subst 3965 3780 3964 4024 4022
+ 3815 5
spec 3823 5 3824
= 3865 42
refl 3900
law 4029
subst 4028 158 3815 3830 4030
subst 3960 4026 3964 4027 4031
subst 3960 3964 3780 4025 4032
mp 3959 3963 4033
mp 3870 3958 4034
mp 3790 3864 4035
mp 3746 3784 4036
= 963 137
imp 4038 89
all 4039
imp 4040 89
= 3755 453
imp 4042 89
all 4043
imp 4044 89
imp 131 4045
imp 4041 4046
= 2865 482
imp 4048 89
all 4049
imp 4050 89
= 2944 573
imp 4052 89
all 4053
imp 4054 89
imp 118 4055
imp 4051 4056
all 4057
s 947
+ 4059 1
= 4060 122
imp 4061 89
all 4062
imp 4063 89
* 4059 17
+ 4065 1
= 4066 158
imp 4067 89
all 4068
imp 4069 89
imp 118 4070
imp 4064 4071
all 4072
all 4073
spec 167 241 1459
spec 4074 17 4075
spec 4058 5 4076
spec 4047 1 4077
mp 883 4078 1459
mp 118 4079 1459
mp 3521 4037 4080
intro 4081
intro 4082
intro 4083
gen 4084
gen 4085
gen 4086
gen 4087
mp 1211 3742 4088
intro 4089
= 17 51
imp 4091 89
imp 525 1072
imp 4092 4093
imp 426 4094
spec 1188 5 1459
spec 4095 1 4096
mp 449 4097 1459
= 51 5
spec 2444 5 2445
mp 1193 4100 1459
refl 5
law 4102
subst 341 5 51 1459 4103
mp 4099 4101 4104
intro 4105
mp 1184 4098 4106
spec 3142 1 3143
mp 196 4108 1459
mp 197 4107 4109
intro 4110
intro 4111
intro 4112
gen 4113
gen 4114
mp 1198 4090 4115
intro 4116
mp 908 1459 1459
intro 4118
intro 4119
mp 910 1459 4120
intro 4121
dne 4122
spec 907 5 4123
mp 449 4124 1459
mp 1184 4125 1459
mp 114 1459 4126
intro 4127
intro 4128
intro 4129
intro 4130
gen 4131
gen 4132
mp 1189 4117 4133
intro 4134
= 1140 178
imp 4136 89
all 4137
imp 4138 89
s 178
+ 4140 1
= 4141 1134
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 1181 4151
all 4152
= 1140 0
imp 4154 89
all 4155
imp 4156 89
= 229 1134
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4157 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
ind 1181
spec 4165 0 1459
mp 1127 4169 1459
intro 4170
mp 4167 4168 4171
= 1140 480
imp 4173 89
all 4174
imp 4175 89
s 480
+ 4177 1
= 4178 1134
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 1240 4188
spec 1177 5 1459
spec 4189 1 4190
mp 1159 4191 1459
mp 1175 1459 4192
intro 4193
gen 4194
mp 1180 1459 4195
intro 4196
dne 4197
intro 4198
gen 4199
mp 4153 4172 4200
mp 1182 4135 4201
intro 4202
= 3447 178
imp 4204 89
all 4205
imp 4206 89
s 6
* 4208 4208
= 4141 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
spec 1173 203 1459
* 4140 4140
= 7 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 3460 4223
imp 4224 89
= 8 2877
imp 4226 89
all 4227
imp 4228 89
= 1134 1
imp 4229 4230
imp 3460 4231
spec 224 3463 1459
spec 4232 6 4233
= 1165 5
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
= 8 241
imp 4240 89
all 4241
imp 4242 89
imp 4239 4243
spec 1130 6 1459
spec 4244 3463 4245
mp 4146 4246 1459
mp 4207 4234 4247
mp 1156 1459 1459
intro 4249
intro 4250
mp 1158 1459 4251
intro 4252
dne 4253
mp 1156 4248 4254
spec 1147 203 1459
subst 4225 3463 6 4255 4256
mp 4216 4217 4257
intro 4258
mp 1175 1459 4259
intro 4260
spec 1173 1 1459
= 25 178
imp 4263 89
all 4264
imp 4265 89
imp 131 2893
imp 1229 4267
= 3161 17
imp 4269 89
all 4270
imp 4271 89
imp 118 3206
imp 4272 4273
all 4274
spec 135 922 1459
spec 4275 5 4276
spec 4268 6 4277
mp 1152 4278 3614
spec 112 5 1459
mp 4266 4279 4280
mp 4139 1459 4281
mp 4145 4282 1459
intro 4283
mp 4148 4262 4284
intro 4285
mp 1175 1459 4286
intro 4287
mp 4146 4261 4288
intro 4289
dne 4290
intro 4291
gen 4292
gen 4293
mp 1178 4203 4294
intro 4295
spec 102 922 1459
mp 1144 1459 4297
spec 1138 1 1459
mp 1138 4298 4299
intro 4300
gen 4301
mp 1148 4296 4302
intro 4303
s 922
+ 4305 394
= 4306 3463
spec 1136 394 1459
+ 5 5
+ 1132 4309
= 4310 1
+ 1 922
+ 1 4312
+ 51 4313
= 1 1134
* 229 229
* 2647 2647
= 4317 1
+ 229 4312
spec 2651 1 2652
spec 2650 4312 4320
* 1 229
+ 2674 4322
* 51 2647
* 5 2647
+ 4324 4325
= 4326 1
+ 229 4322
+ 2647 4325
= 4329 2648
= 4325 1
+ 52 922
* 5 51
+ 4333 917
+ 1 917
= 4334 4335
spec 53 1 1459
refl 4332
law 4338
subst 4336 52 1 4337 4339
* 5 229
+ 4333 59
= 4341 4342
spec 74 1 1459
spec 73 51 4344
spec 4343 1 4345
subst 4331 4332 4312 4340 4346
refl 4328
law 4348
subst 4330 4322 4312 4347 4349
+ 1 4325
= 4326 4351
= 4324 1
+ 1120 2678
= 4354 1
+ 51 55
+ 51 2678
= 4357 229
refl 4356
law 4359
subst 4358 55 1 3677 4360
+ 1 2678
= 4354 4362
refl 2675
law 4364
subst 4363 1120 51 2247 4365
subst 4355 4356 229 4361 4366
spec 2676 1 2683
subst 4353 2675 229 4367 4368
refl 4323
law 4370
subst 4352 2674 229 4369 4371
subst 4327 4328 4319 4350 4372
spec 2701 1 2702
spec 2700 229 4374
subst 4318 4323 4319 4373 4375
subst 4318 4319 4314 4321 4376
* 229 203
* 2647 6
= 4379 2698
refl 4378
law 4381
subst 4380 203 229 3684 4382
* 1 6
= 1134 4384
refl 3463
law 4386
subst 4385 203 229 3684 4387
subst 4230 4378 4316 4383 4388
subst 4230 4316 4314 4377 4389
subst 4315 3463 4314 4390 4387
+ 51 922
+ 4392 394
+ 51 917
+ 4394 4309
= 4395 1
+ 922 394
+ 51 4397
+ 917 4309
+ 51 4399
= 4400 229
= 4399 1
+ 922 1
+ 1 4403
+ 917 5
+ 5 4405
= 4406 8
= 1140 4335
spec 15 922 1459
spec 4408 1 4409
refl 4404
law 4411
subst 4407 4403 4312 4410 4412
+ 917 8
+ 5 1140
= 4414 4415
+ 915 8
+ 5 1225
= 4417 4418
all 4419
spec 34 922 1459
spec 4420 1 4421
spec 4416 1 4422
subst 4402 4404 4313 4413 4423
refl 4398
law 4425
subst 4401 4397 4313 4424 4426
+ 4394 1
+ 51 1140
= 4428 4429
spec 2651 922 2652
spec 4430 394 4431
subst 4396 4398 4314 4427 4432
+ 1 4309
= 4310 4434
= 1132 1
+ 922 51
spec 4408 51 4409
+ 917 51
= 1 4439
= 4439 1
+ 922 0
s 4442
+ 917 0
s 4444
= 4445 203
add0 922
law 4447
refl 4443
law 4449
subst 4446 4442 922 4448 4450
addS 922 0
law 4452
subst 4441 4443 4305 4451 4453
refl 4437
law 4455
subst 4440 4437 4305 4454 4456
subst 4436 4437 4392 4438 4457
refl 4306
law 4459
subst 4435 4305 4392 4458 4460
subst 4311 4393 4314 4433 4461
subst 4311 4314 3463 4391 4462
mp 4307 4308 4463
intro 4464
gen 4465
mp 1139 4304 4466
intro 4467
imp 214 89
spec 478 1 1459
spec 477 5 4470
mp 4469 4471 1459
mp 196 1459 4472
intro 4473
dne 4474
intro 4475
gen 4476
gen 4477
mp 1131 4468 4478
intro 4479
+ 1114 0
= 4481 0
spec 1117 0 1459
= 4481 1
= 4481 2623
refl 4481
law 4486
subst 4485 1114 0 2237 4487
subst 4484 2315 0 2317 4488
mp 4482 4483 4489
intro 4490
mp 1119 1459 4491
= 2231 1120
spec 1122 0 1459
= 2231 1
= 1 1120
refl 1120
law 4497
subst 4496 1120 51 2247 4498
subst 4495 51 1120 4499 2233
mp 4493 4494 4500
intro 4501
mp 1124 4492 4502
intro 4503
mp 1127 4480 4504
intro 4505
= 455 17
imp 4507 89
all 4508
imp 4509 89
= 576 122
imp 4511 89
all 4512
imp 4513 89
* 137 59
= 4515 17
spec 4512 59 1459
* 482 69
= 4518 1
* 453 1
* 3253 5
= 4521 1
= 4521 64
refl 4520
law 4524
subst 4523 453 122 1459 4525
subst 4522 323 17 1459 4526
= 1 4521
* 3253 1
* 482 70
= 4529 4530
* 740 1
* 739 59
= 4532 4533
all 4534
spec 86 137 1459
spec 4535 5 4536
spec 4531 1 4537
subst 4528 4520 4515 4538 4525
subst 4519 4520 17 4527 4539
mp 4516 4517 4540
intro 4541
mp 4514 1459 4542
intro 4543
gen 4544
mp 417 1459 4545
intro 4546
dne 4547
mp 4510 1459 4548
intro 4549
gen 4550
mp 417 1459 4551
intro 4552
dne 4553
intro 4554
intro 4555
gen 4556
gen 4557
gen 4558
mp 1113 4506 4559
intro 4560
spec 1084 1 1459
mp 900 4562 1459
mp 1072 4563 1459
imp 263 89
imp 900 4565
imp 4566 89
imp 4567 89
imp 1263 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
spec 4571 1 1459
spec 1094 5 3097
mp 904 4575 1459
= 0 5
spec 3116 5 3117
spec 3120 5 3125
mp 371 4579 3127
mp 1193 4580 1459
mp 311 4578 4581
subst 341 5 0 1459 4103
mp 4577 4582 4583
intro 4584
mp 1092 4576 4585
mp 201 4586 2423
intro 4587
mp 1702 2422 4588
mp 233 2420 4589
mp 2416 4590 2432
mp 900 1459 4591
spec 220 1 1459
spec 219 5 4593
spec 570 1 1459
spec 569 5 4595
mp 904 4596 1459
mp 1092 4597 4585
mp 214 4594 4598
mp 1073 4599 1459
mp 346 4592 4600
intro 4601
mp 1099 2168 4602
intro 4603
mp 1102 4574 4604
intro 4605
intro 4606
mp 1073 1459 1459
intro 4608
intro 4609
mp 1075 1459 4610
intro 4611
dne 4612
mp 1073 4607 4613
intro 4614
mp 905 1459 1459
intro 4616
intro 4617
mp 1075 1459 4618
intro 4619
dne 4620
mp 905 4615 4621
intro 4622
mp 1076 1459 1459
intro 4624
intro 4625
mp 1078 1459 4626
intro 4627
dne 4628
mp 1076 4623 4629
intro 4630
mp 1078 1459 2170
intro 4632
dne 4633
mp 904 4631 4634
intro 4635
mp 1079 4636 1459
mp 4573 1459 4637
intro 4638
gen 4639
mp 1081 4564 4640
intro 4641
dne 4642
intro 4643
intro 4644
gen 4645
mp 1108 4561 4646
intro 4647
spec 1090 1 1459
subst 904 5 0 1459 1459
mp 1089 4649 4650
mp 201 1459 4651
intro 4652
intro 4653
intro 4654
gen 4655
gen 4656
mp 1096 4648 4657
intro 4658
spec 49 1 1459
= 1 686
refl 48
law 4662
subst 4661 48 5 1459 4663
subst 524 48 0 4660 4664
mp 279 1459 4665
intro 4666
gen 4667
mp 1088 1459 4668
intro 4669
dne 4670
intro 4671
gen 4672
mp 1091 4659 4673
intro 4674
imp 341 89
imp 4676 89
imp 905 4677
imp 4678 89
imp 4679 89
imp 1263 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
spec 4683 1 1459
mp 1073 4616 1459
intro 4687
mp 1076 2168 4688
intro 4689
mp 1079 4686 4690
intro 4691
mp 4685 1459 4692
intro 4693
dne 4694
intro 4695
intro 4696
gen 4697
mp 908 2494 4698
intro 4699
mp 911 1459 4700
intro 4701
dne 4702
intro 4703
intro 4704
gen 4705
mp 1085 4675 4706
intro 4707
spec 1065 1 1459
mp 911 4709 1459
* 137 947
= 923 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
* 137 1308
= 923 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 1582
imp 517 4739
imp 233 4740
= 896 137
imp 4742 89
all 4743
imp 4744 89
= 59 482
imp 4746 89
all 4747
imp 4748 89
= 1 137
imp 905 4750
imp 4749 4751
all 4752
imp 4753 89
imp 4745 4754
imp 4755 89
spec 1044 122 1459
mp 4756 4757 1459
mp 942 4758 1459
mp 1012 4759 1459
spec 4741 1 4760
mp 233 4761 1459
mp 288 4762 1459
+ 1362 915
+ 4764 917
+ 4765 922
* 122 739
= 4766 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
spec 4722 17 1459
+ 914 917
+ 4779 922
* 17 482
= 4780 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
spec 4775 5 1459
+ 920 1120
+ 4790 922
* 5 137
= 4791 4792
imp 4793 89
all 4794
imp 4795 89
spec 4786 51 1459
+ 1046 1120
+ 4798 1114
= 4799 1048
spec 4794 0 1459
+ 4790 1114
= 4802 1
+ 917 915
+ 51 4804
+ 920 51
= 1 4806
= 4806 1
+ 4804 51
+ 915 913
+ 4810 51
= 4811 1
+ 51 915
+ 917 4813
+ 915 229
+ 51 1225
= 4815 4816
+ 913 8
+ 5 3161
= 4818 4819
all 4820
spec 34 917 1459
spec 4821 51 4822
spec 4817 915 4823
+ 915 51
+ 917 4825
+ 913 51
+ 915 4827
= 4828 1225
+ 1 913
= 3161 4830
spec 15 915 1459
spec 4831 51 4832
refl 4826
law 4834
subst 4829 4825 4813 4833 4835
+ 4810 1
+ 915 3161
= 4837 4838
+ 913 5
+ 4840 1
= 4841 4818
all 4842
spec 23 917 1459
spec 4843 915 4844
spec 4839 51 4845
subst 4812 4826 4814 4836 4846
subst 4812 4814 4805 4824 4847
= 4806 2735
spec 4831 917 4832
refl 1047
law 4851
subst 4849 1046 4804 4850 4852
subst 4808 4809 4805 4848 4853
subst 4807 1047 4805 4854 4852
+ 4805 0
add0 4805
law 4857
+ 4805 1114
+ 51 4810
+ 4860 1114
+ 4860 1
= 4861 4862
refl 4859
law 4864
subst 4863 1114 0 2237 4865
= 4802 2241
= 4790 1
+ 4804 1120
+ 4810 1120
= 4870 4837
refl 4869
law 4872
subst 4871 1120 51 2247 4873
= 4790 2668
refl 4798
law 4876
subst 4875 1046 4804 4850 4877
subst 4868 4869 4809 4874 4878
subst 4868 4809 4805 4848 4879
refl 4799
law 4881
subst 4867 4798 4805 4880 4882
subst 4803 4859 4856 4866 4883
subst 4803 4856 4805 4858 4884
subst 4803 4805 1047 4855 4885
subst 4803 1047 1048 1459 4886
mp 4800 4801 4887
intro 4888
mp 4796 4797 4889
intro 4890
mp 4788 4789 4891
intro 4892
mp 4777 4778 4893
intro 4894
mp 4724 4763 4895
intro 4896
mp 1049 1459 1459
intro 4898
intro 4899
mp 1051 1459 4900
intro 4901
dne 4902
mp 1049 4897 4903
intro 4904
mp 288 1459 1459
intro 4906
intro 4907
mp 1051 1459 4908
intro 4909
dne 4910
mp 288 4905 4911
intro 4912
mp 1052 1459 1459
intro 4914
intro 4915
mp 1054 1459 4916
intro 4917
dne 4918
mp 1052 4913 4919
intro 4920
mp 233 1459 1459
intro 4922
intro 4923
mp 1054 1459 4924
intro 4925
dne 4926
mp 233 4921 4927
intro 4928
mp 1055 4929 1459
mp 1569 1459 4930
intro 4931
gen 4932
mp 1057 1459 4933
intro 4934
dne 4935
mp 1551 1459 4936
intro 4937
gen 4938
mp 1060 1459 4939
intro 4940
dne 4941
mp 1037 1459 4942
intro 4943
gen 4944
mp 1063 4710 4945
intro 4946
dne 4947
intro 4948
intro 4949
intro 4950
intro 4951
gen 4952
mp 1071 4708 4953
intro 4954
* 137 739
= 923 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 1551
imp 263 4970
imp 233 4971
imp 346 4972
all 4973
all 4974
imp 1489 4972
imp 4724 1569
imp 288 4977
imp 233 4978
imp 346 4979
all 4980
spec 4981 203 1459
spec 4976 1 4982
mp 1485 4983 1493
gen 4984
intro 4985
all 4976
imp 4974 4987
all 4988
imp 1503 1040
all 4990
ind 4974
mp 4991 4992 1535
= 482 394
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
* 137 1301
= 923 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 977 5013
imp 5014 89
imp 5015 89
imp 233 5016
imp 5017 89
imp 5018 89
all 5019
= 59 1308
imp 5021 89
all 5022
imp 5023 89
= 1 947
imp 905 5025
imp 5024 5026
all 5027
imp 5028 89
imp 1637 5029
imp 5030 89
= 59 1305
imp 5032 89
all 5033
imp 5034 89
= 1 1308
imp 905 5036
imp 5035 5037
all 5038
imp 5039 89
imp 1658 5040
imp 5041 89
= 2865 1308
imp 5043 89
all 5044
imp 5045 89
= 739 869
imp 5047 89
all 5048
imp 5049 89
* 482 947
= 2050 5051
= 7 947
imp 5053 89
all 5054
imp 5055 89
* 137 1752
= 923 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5056 5071
imp 5072 89
imp 5073 89
imp 233 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5052 5079
imp 5050 5080
imp 5046 5081
imp 946 5082
imp 5042 5083
= 896 1305
imp 5085 89
all 5086
imp 5087 89
= 59 978
imp 5089 89
all 5090
imp 5091 89
= 1 1305
imp 905 5093
imp 5092 5094
all 5095
imp 5096 89
imp 5088 5097
imp 5098 89
= 4060 1305
imp 5100 89
all 5101
imp 5102 89
= 947 869
imp 5104 89
all 5105
imp 5106 89
* 739 1308
= 2041 5108
* 137 1766
= 923 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 1616 5124
imp 5125 89
imp 5126 89
imp 233 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5109 5132
imp 5107 5133
imp 5103 5134
imp 1637 5135
imp 5099 5136
all 5137
= 896 978
imp 5139 89
all 5140
imp 5141 89
= 59 1301
imp 5143 89
all 5144
imp 5145 89
= 1 978
imp 905 5147
imp 5146 5148
all 5149
imp 5150 89
imp 5142 5151
imp 5152 89
s 1308
+ 5154 1
= 5155 978
imp 5156 89
all 5157
imp 5158 89
= 1308 869
imp 5160 89
all 5161
imp 5162 89
* 947 1305
= 2028 5164
= 7 1305
imp 5166 89
all 5167
imp 5168 89
* 137 1780
= 923 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5169 5184
imp 5185 89
imp 5186 89
imp 233 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5165 5192
imp 5163 5193
imp 5159 5194
imp 1658 5195
imp 5153 5196
all 5197
all 5198
= 896 1301
imp 5200 89
all 5201
imp 5202 89
= 59 1752
imp 5204 89
all 5205
imp 5206 89
= 1 1301
imp 905 5208
imp 5207 5209
all 5210
imp 5211 89
imp 5203 5212
imp 5213 89
s 1305
+ 5215 1
= 5216 1301
imp 5217 89
all 5218
imp 5219 89
= 1305 869
imp 5221 89
all 5222
imp 5223 89
* 1308 978
= 923 5225
= 7 978
imp 5227 89
all 5228
imp 5229 89
* 137 1860
= 923 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5230 5245
imp 5246 89
imp 5247 89
imp 233 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5226 5253
imp 5224 5254
imp 5220 5255
imp 5088 5256
imp 5214 5257
all 5258
all 5259
all 5260
= 896 1752
imp 5262 89
all 5263
imp 5264 89
= 59 1766
imp 5266 89
all 5267
imp 5268 89
= 1 1752
imp 905 5270
imp 5269 5271
all 5272
imp 5273 89
imp 5265 5274
imp 5275 89
= 963 1752
imp 5277 89
all 5278
imp 5279 89
* 137 1882
= 923 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 977 5295
imp 5296 89
imp 5297 89
imp 233 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5000 5303
imp 971 5304
imp 5280 5305
imp 962 5306
imp 5276 5307
all 5308
all 5309
all 5310
all 5311
spec 1011 739 1459
spec 5312 137 5313
spec 5261 122 5314
spec 5199 17 5315
spec 5138 5 5316
spec 5084 1 5317
mp 5031 5318 1459
= 51 137
imp 5320 89
spec 2418 137 2419
mp 709 5322 1459
= 137 51
subst 389 51 137 1459 2429
mp 5324 1459 5325
intro 5326
mp 5321 5323 5327
mp 962 5319 5328
mp 1612 5329 1459
imp 4998 971
imp 971 4998
imp 5332 89
imp 5331 5333
spec 878 137 1459
mp 5331 1459 1459
intro 5336
intro 5337
mp 5334 5335 5338
intro 5339
dne 5340
mp 4998 5341 1459
mp 971 5330 5342
mp 4957 5343 1459
imp 5070 1765
imp 5169 5345
imp 233 5346
imp 5056 5347
spec 5348 1 1459
mp 977 5349 1459
mp 233 5350 1459
= 1642 1308
imp 5352 89
all 5353
imp 5354 89
= 179 947
imp 5356 89
all 5357
imp 5358 89
+ 947 1
= 5360 5
imp 5361 89
all 5362
imp 5363 89
imp 5364 196
imp 5359 5365
spec 1524 482 1525
spec 5366 947 5367
mp 977 5368 1459
= 1642 2864
imp 5370 89
all 5371
imp 5372 89
= 5360 4059
imp 5374 89
all 5375
imp 5376 89
= 4060 5
imp 5378 89
all 5379
imp 5380 89
imp 5381 5364
imp 5377 5382
+ 1308 1
= 5384 17
imp 5385 89
all 5386
imp 5387 89
= 5384 5
imp 5389 89
all 5390
imp 5391 89
imp 118 5392
imp 5388 5393
all 5394
spec 135 482 1459
spec 5395 483 5396
spec 5383 947 5397
spec 112 482 1459
mp 5373 5398 5399
mp 5046 5400 1459
mp 5355 5369 5401
mp 1616 5351 5402
mp 5012 5403 1459
intro 5404
mp 5012 1459 1459
intro 5406
intro 5407
mp 5014 1459 5408
intro 5409
dne 5410
mp 5012 5405 5411
intro 5412
mp 977 1459 1459
intro 5414
intro 5415
mp 5014 1459 5416
intro 5417
dne 5418
mp 977 5413 5419
intro 5420
mp 5015 1459 1459
intro 5422
intro 5423
mp 5017 1459 5424
intro 5425
dne 5426
mp 5015 5421 5427
intro 5428
mp 5017 1459 4924
intro 5430
dne 5431
mp 233 5429 5432
intro 5433
mp 5018 5434 1459
mp 1751 1459 5435
intro 5436
gen 5437
mp 5020 5344 5438
intro 5439
dne 5440
mp 1608 1459 5441
intro 5442
refl 482
law 5444
subst 952 482 394 1459 5445
+ 17 17
= 7 5447
imp 5448 89
all 5449
imp 5450 89
spec 3 1 1459
+ 0 17
s 5453
+ 5454 1
= 5455 18
imp 5456 89
all 5457
imp 5458 89
imp 118 5459
imp 311 5460
= 5455 145
imp 5462 89
all 5463
imp 5464 89
imp 118 5465
imp 284 5466
all 5467
all 5468
spec 894 0 1459
spec 5469 1 5470
spec 5468 1 5471
spec 5461 1 5472
= 0 482
spec 3116 482 3117
mp 1641 5475 1459
= 0 394
= 1 2315
refl 2315
law 5479
subst 5478 2315 0 2317 5480
subst 5477 0 1 2314 5481
subst 1701 394 482 5446 5482
mp 5474 5476 5483
intro 5484
mp 201 5485 2423
intro 5486
mp 1702 2422 5487
mp 233 5473 5488
mp 102 5489 3726
subst 5451 2 1 5452 5490
subst 196 394 482 5446 5491
mp 977 5349 5492
mp 233 5493 5488
mp 977 5368 5492
mp 5355 5495 5401
mp 1616 5494 5496
* 1 947
* 364 5498
= 918 5499
= 1405 376
imp 5501 936
+ 1360 1362
+ 5503 912
+ 5504 917
= 5505 376
imp 5506 936
all 5507
+ 1361 915
+ 5509 917
= 5510 376
imp 5511 936
all 5512
all 5513
+ 1357 913
+ 5515 915
+ 5516 917
= 5517 376
imp 5518 936
all 5519
all 5520
all 5521
spec 941 137 1459
spec 5522 122 5523
spec 5514 17 5524
spec 5508 5 5525
spec 5502 5498 5526
= 1405 1
= 5108 1
* 394 947
* 4309 1308
= 5531 1
+ 5498 5498
* 5 1308
* 364 5534
= 1 5535
= 5535 1
* 2603 5498
* 2603 5534
= 5539 1
* 51 5498
+ 5541 5541
* 51 5534
+ 5543 5543
= 5544 1
+ 5498 5541
+ 5534 5543
+ 5534 1
= 5547 5548
spec 56 5498 1459
refl 5546
law 5551
subst 5549 5541 5498 5550 5552
+ 1 5543
= 5544 5554
refl 5542
law 5556
subst 5555 5541 5498 5550 5557
subst 5545 5546 5533 5553 5558
spec 2697 5498 2703
subst 5540 5542 5533 5559 5560
* 1 5534
= 5535 5562
refl 5499
law 5564
subst 5563 364 2603 2616 5565
subst 5537 5538 5533 5561 5566
subst 5536 5499 5533 5567 5565
* 4309 1
+ 59 59
= 5569 5570
spec 80 1 1459
spec 79 1 5572
spec 5571 947 5573
subst 5532 5533 5499 5568 5574
* 1 1308
= 5576 5531
refl 5530
law 5578
subst 5577 394 482 5446 5579
subst 5529 5530 5499 5575 5580
subst 5528 5051 5499 5581 1459
mp 5500 5527 5582
mp 5012 5497 5583
mp 1751 1459 5584
intro 5585
gen 5586
mp 4996 1459 5587
intro 5588
dne 5589
mp 1608 1459 5590
intro 5591
mp 4998 5443 5592
intro 5593
dne 5594
mp 1608 1459 5595
intro 5596
gen 5597
mp 4959 1459 5598
intro 5599
dne 5600
mp 1595 1459 5601
intro 5602
gen 5603
mp 4962 1459 5604
intro 5605
dne 5606
mp 1582 1459 5607
intro 5608
gen 5609
mp 4965 1459 5610
intro 5611
dne 5612
mp 1569 1459 5613
intro 5614
gen 5615
mp 4968 1459 5616
intro 5617
dne 5618
mp 1551 1459 5619
intro 5620
= 1048 122
spec 56 17 1459
subst 5622 51 1 2230 5623
subst 936 3104 17 5624 1459
mp 1551 1459 5625
intro 5626
mp 905 5621 5627
intro 5628
dne 5629
intro 5630
intro 5631
intro 5632
intro 5633
imp 288 4741
spec 5635 1 1459
mp 263 5636 2381
intro 5637
gen 5638
mp 4981 5634 5639
intro 5640
gen 5641
intro 5642
gen 5643
mp 4989 4993 5644
mp 4975 4986 5645
intro 5646
intro 5647
intro 5648
gen 5649
mp 1045 4955 5650
intro 5651
+ 480 17
+ 5653 1
= 5654 145
imp 5655 89
all 5656
imp 5657 89
= 885 5653
imp 5659 89
all 5660
imp 5661 89
+ 482 122
s 5663
+ 5664 1
+ 483 122
= 5665 5666
imp 5667 89
all 5668
imp 5669 89
+ 5666 1
= 5671 5
imp 5672 89
all 5673
imp 5674 89
= 5665 5
imp 5676 89
all 5677
imp 5678 89
imp 5675 5679
imp 5670 5680
+ 739 137
s 5682
+ 5683 1
= 5684 17
imp 5685 89
all 5686
imp 5687 89
= 5684 5
imp 5689 89
all 5690
imp 5691 89
imp 118 5692
imp 5688 5693
all 5694
+ 241 5
s 145
spec 135 5697 1459
spec 5695 5696 5698
spec 5681 25 5699
= 5697 5696
= 884 1
imp 5702 5679
spec 120 5697 1459
spec 5703 5696 5704
= 1 5653
s 138
= 481 5707
spec 11 122 1459
spec 5708 5 5709
refl 5696
law 5711
subst 5706 5696 5697 5710 5712
mp 5701 5705 5713
mp 5662 5700 5714
+ 137 5
= 5671 5716
imp 5717 89
all 5718
imp 5719 89
imp 131 5720
imp 4041 5721
+ 2864 17
+ 5723 1
+ 482 5
= 5724 5725
imp 5726 89
all 5727
imp 5728 89
imp 118 5729
imp 4051 5730
all 5731
+ 4059 17
+ 5733 1
= 5734 145
imp 5735 89
all 5736
imp 5737 89
imp 118 5738
imp 4064 5739
all 5740
all 5741
spec 154 241 1459
spec 5742 17 5743
spec 5732 5 5744
spec 5722 1 5745
mp 883 5746 1459
mp 118 5747 1459
mp 5658 5715 5748
intro 5749
intro 5750
gen 5751
gen 5752
gen 5753
gen 5754
mp 895 5652 5755
intro 5756
imp 365 201
+ 854 1
= 5759 17
imp 5760 89
imp 375 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 371 5766
imp 5767 89
imp 5758 5768
imp 5769 89
imp 5770 89
all 5771
spec 319 1 1459
spec 318 364 5773
= 17 869
imp 5775 89
all 5776
imp 5777 89
imp 365 341
= 377 122
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 375 5784
imp 5785 89
imp 371 5786
imp 5787 89
imp 5779 5788
imp 5789 89
imp 5790 89
all 5791
imp 829 89
all 5793
imp 5794 89
spec 362 5 1459
spec 5795 364 5796
= 122 869
imp 5798 89
all 5799
imp 5800 89
= 17 855
spec 5799 5 1459
* 364 17
+ 5804 51
= 1 5805
= 5805 1
imp 365 279
+ 5804 1
= 5809 122
imp 5810 89
imp 375 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 371 5816
imp 5817 89
imp 5808 5818
imp 5819 89
imp 365 278
+ 1428 1
= 5822 137
imp 5823 89
imp 375 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 371 5829
imp 5830 89
imp 5821 5831
imp 5832 89
imp 365 321
= 377 137
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 375 5839
imp 5840 89
imp 371 5841
imp 5842 89
imp 5834 5843
imp 5844 89
imp 5845 5810
imp 5833 5846
= 5809 482
imp 5848 89
imp 375 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 371 5854
imp 5855 89
imp 5808 5856
imp 5857 89
imp 365 4750
= 377 482
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 375 5864
imp 5865 89
imp 371 5866
imp 5867 89
imp 5859 5868
imp 5869 89
= 5759 137
imp 5870 5871
imp 5858 5872
all 5873
= 290 739
imp 5875 89
imp 288 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 284 5881
imp 5882 89
imp 280 5883
imp 5884 89
imp 278 1712
= 324 739
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 263 5891
imp 5892 89
imp 284 5893
imp 5894 89
imp 5886 5895
imp 5896 89
= 264 482
imp 5897 5898
imp 5885 5899
all 5900
all 5901
spec 547 17 1459
spec 5902 364 5903
spec 5874 5 5904
spec 5847 1 5905
mp 5820 5906 1459
mp 5790 5907 1459
= 5805 5809
imp 5845 389
= 122 394
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5910
imp 5915 5916
imp 5916 5915
imp 5918 89
imp 5917 5919
spec 852 17 1459
mp 5917 1459 1459
intro 5922
intro 5923
mp 5920 5921 5924
intro 5925
dne 5926
mp 5915 5927 1459
spec 5910 1 5928
mp 5790 5929 1459
subst 366 1 51 5930 2229
refl 855
law 5932
subst 5909 51 1 5931 5933
subst 5807 5759 17 5908 5934
subst 5806 855 17 5935 5933
mp 5802 5803 5936
intro 5937
mp 5801 1459 5938
intro 5939
gen 5940
mp 5792 5797 5941
intro 5942
dne 5943
mp 5778 1459 5944
intro 5945
gen 5946
mp 5772 5774 5947
intro 5948
dne 5949
intro 5950
mp 874 1459 5951
= 17 394
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
subst 341 5 869 1459 4103
spec 867 1 1459
subst 845 869 5 5958 5959
mp 5957 1459 5960
intro 5961
gen 5962
mp 872 1459 5963
intro 5964
dne 5965
intro 5966
mp 875 5952 5967
intro 5968
gen 5969
mp 879 5757 5970
intro 5971
spec 861 1 1459
imp 866 860
imp 860 866
imp 5975 89
imp 5974 5976
spec 407 869 1459
mp 5974 1459 1459
intro 5979
intro 5980
mp 5977 5978 5981
intro 5982
dne 5983
mp 866 5984 1459
mp 860 5973 5985
intro 5986
gen 5987
mp 868 5972 5988
intro 5989
= 376 5805
imp 5991 89
spec 858 5 1459
spec 5992 1 5993
mp 856 5994 1459
mp 89 1459 5995
intro 5996
gen 5997
mp 858 1459 5998
intro 5999
dne 6000
intro 6001
gen 6002
mp 862 5990 6003
intro 6004
s 5805
+ 6006 1
= 6007 5805
imp 6008 89
all 6009
imp 6010 89
spec 191 855 1459
+ 5805 1
= 6013 5805
imp 6014 89
all 6015
imp 6016 89
+ 1428 51
s 6018
+ 6019 1
= 6020 6018
imp 6021 89
all 6022
imp 6023 89
+ 6018 1
= 6025 5
imp 6026 89
all 6027
imp 6028 89
= 6020 5
imp 6030 89
all 6031
imp 6032 89
imp 6029 6033
imp 6024 6034
+ 1421 51
s 6036
+ 6037 1
= 6038 17
imp 6039 89
all 6040
imp 6041 89
= 6038 5
imp 6043 89
all 6044
imp 6045 89
imp 118 6046
imp 6042 6047
all 6048
s 855
spec 135 6050 1459
spec 6049 855 6051
spec 6035 855 6052
* 364 178
+ 6054 1
= 6055 5805
imp 6056 89
all 6057
imp 6058 89
= 6007 6054
imp 6060 89
all 6061
imp 6062 89
* 364 241
= 6020 6064
imp 6065 89
all 6066
imp 6067 89
+ 6064 1
= 6069 5
imp 6070 89
all 6071
imp 6072 89
imp 6073 6033
imp 6068 6074
* 364 6
spec 6049 6076 6051
spec 6075 855 6077
= 6050 6076
= 6006 1
imp 6080 6033
spec 120 6050 1459
spec 6081 6076 6082
+ 51 4309
+ 51 6084
= 1 6054
= 6054 1
* 2603 2647
+ 51 17
* 2603 6089
= 6090 1
+ 2647 2647
+ 6089 6089
= 6093 1
+ 5 2647
+ 51 6095
+ 17 6089
+ 51 6097
= 6098 229
+ 17 229
+ 51 25
= 6100 6101
+ 122 8
+ 5 123
= 6103 6104
all 6105
spec 34 5 1459
spec 6106 51 6107
spec 6102 5 6108
refl 6096
law 6110
subst 6099 6095 6084 6109 6111
+ 6089 1
= 6113 6101
spec 2651 5 2652
spec 6114 2647 6115
subst 6094 6096 6085 6112 6116
+ 4324 4324
* 51 6089
+ 6119 6119
= 6120 1
+ 2647 4324
+ 6089 6119
= 6123 6113
= 6119 1
+ 1120 1659
= 6126 1
+ 51 1659
= 6128 229
refl 4357
law 6130
subst 6129 2678 5 3983 6131
+ 1 1659
= 6126 6133
refl 4354
law 6135
subst 6134 1120 51 2247 6136
subst 6127 4357 2647 6132 6137
spec 2676 5 2683
subst 6125 4354 2647 6138 6139
refl 6122
law 6141
subst 6124 4324 2647 6140 6142
+ 1 6119
= 6120 6144
refl 6118
law 6146
subst 6145 4324 2647 6140 6147
subst 6121 6122 6092 6143 6148
spec 2697 2647 2703
subst 6091 6118 6092 6149 6150
subst 6091 6092 6085 6117 6151
* 2603 6
* 2603 178
= 6154 2695
= 178 1
= 25 42
spec 15 5 1459
spec 6157 51 6158
+ 17 51
= 1 6160
= 6160 1
+ 17 0
s 6163
= 6164 203
add0 5
law 6166
refl 3663
law 6168
subst 6165 3662 5 6167 6169
addS 5 0
law 6171
subst 6162 3663 6 6170 6172
refl 3658
law 6174
subst 6161 3658 6 6173 6175
subst 6156 3658 2647 6159 6176
refl 6153
law 6178
subst 6155 6 2647 6177 6179
* 1 178
= 6054 6181
refl 6076
law 6183
subst 6182 364 2603 2616 6184
subst 6087 6153 6088 6180 6185
subst 6087 6088 6085 6152 6186
subst 6086 6076 6085 6187 6184
+ 6084 51
+ 51 5447
+ 6190 51
= 6191 1
+ 4309 51
+ 51 6193
+ 5447 51
+ 51 6195
= 6196 229
= 6195 1
+ 5 3658
+ 17 6160
= 6200 25
refl 6199
law 6202
subst 6201 3658 2647 6159 6203
+ 5447 1
+ 17 25
= 6205 6206
= 169 6103
all 6208
spec 23 5 1459
spec 6209 5 6210
spec 6207 51 6211
subst 6198 6199 6095 6204 6212
subst 6198 6095 6084 6109 6213
refl 6194
law 6215
subst 6197 6193 6084 6214 6216
+ 6190 1
+ 51 6205
= 6218 6219
spec 2651 4309 2652
spec 6220 51 6221
subst 6192 6194 6085 6217 6222
s 6084
= 1 6191
+ 6084 0
s 6226
+ 6190 0
s 6228
= 6229 203
add0 6084
law 6231
refl 6227
law 6233
subst 6230 6226 6084 6232 6234
addS 6084 0
law 6236
subst 6192 6227 6224 6235 6237
refl 6189
law 6239
subst 6225 6189 6224 6238 6240
= 6006 203
= 5805 2735
= 5804 1
* 2603 5
* 2603 17
= 6246 1
+ 2678 2678
+ 1659 1659
= 6249 1
+ 5 2678
+ 17 1659
= 6252 25
refl 6251
law 6254
subst 6253 2678 5 3983 6255
= 6249 6133
refl 6248
law 6258
subst 6257 2678 5 3983 6259
subst 6250 6251 4309 6256 6260
spec 2697 5 2703
subst 6247 6248 4309 6261 6262
= 5804 3104
refl 854
law 6265
subst 6264 364 2603 2616 6266
subst 6244 6245 4309 6263 6267
subst 6243 854 4309 6268 5933
subst 5807 6193 6084 6214 6269
refl 6050
law 6271
subst 6242 855 6084 6270 6272
subst 6080 6224 6189 6241 6273
subst 6080 6189 6085 6223 6274
subst 6080 6085 6076 6188 6275
mp 6079 6083 6276
mp 6063 6078 6277
= 5759 5805
imp 6279 89
all 6280
imp 6281 89
= 6055 854
imp 6283 89
all 6284
imp 6285 89
= 6069 5804
imp 6287 89
all 6288
imp 6289 89
= 5809 5
imp 6291 89
all 6292
imp 6293 89
imp 6294 6073
imp 6290 6295
* 364 480
+ 6297 1
= 6298 17
imp 6299 89
all 6300
imp 6301 89
= 6298 5
imp 6303 89
all 6304
imp 6305 89
imp 118 6306
imp 6302 6307
all 6308
spec 135 6076 1459
spec 6309 376 6310
spec 6296 855 6311
= 6069 854
imp 6313 89
all 6314
imp 6315 89
imp 1521 6316
imp 1282 6317
= 5809 854
imp 6319 89
all 6320
imp 6321 89
imp 118 6322
imp 1282 6323
all 6324
= 5809 158
imp 6326 89
all 6327
imp 6328 89
imp 118 6329
imp 1674 6330
all 6331
all 6332
spec 167 364 1459
spec 6333 364 6334
spec 6325 6 6335
spec 6318 1 6336
spec 102 364 1459
mp 1282 6337 6338
mp 196 6339 4472
mp 6286 6312 6340
= 854 1
imp 6342 6294
spec 120 376 1459
spec 6343 855 6344
mp 856 6345 1459
mp 6282 6341 6346
mp 6059 6278 6347
mp 6011 6053 6348
spec 102 855 1459
mp 6017 6349 6350
mp 6011 6012 6351
mp 89 1459 6352
intro 6353
s 5804
+ 6355 1
= 6356 5804
imp 6357 89
all 6358
imp 6359 89
spec 191 854 1459
= 5809 5804
imp 6362 89
all 6363
imp 6364 89
= 1430 1428
imp 6366 89
all 6367
imp 6368 89
= 5822 5
imp 6370 89
all 6371
imp 6372 89
imp 6373 1434
imp 6369 6374
= 1423 17
imp 6376 89
all 6377
imp 6378 89
imp 118 1427
imp 6379 6380
all 6381
s 854
spec 135 6383 1459
spec 6382 854 6384
spec 6375 854 6385
= 5759 5804
imp 6387 89
all 6388
imp 6389 89
= 6356 854
imp 6391 89
all 6392
imp 6393 89
= 1430 5804
imp 6395 89
all 6396
imp 6397 89
imp 6294 1434
imp 6398 6399
spec 6382 376 6384
spec 6400 854 6401
= 6383 376
= 6355 1
imp 6404 1434
spec 120 6383 1459
spec 6405 376 6406
= 1 854
refl 376
law 6409
subst 6408 376 855 1459 6410
subst 5806 855 6084 6270 5933
s 4309
= 1 6195
+ 4309 0
s 6415
+ 5447 0
s 6417
= 6418 203
add0 4309
law 6420
refl 6416
law 6422
subst 6419 6415 4309 6421 6423
addS 4309 0
law 6425
subst 6198 6416 6413 6424 6426
refl 6193
law 6428
subst 6414 6193 6413 6427 6429
= 6355 203
refl 6383
law 6432
subst 6431 854 4309 6268 6433
subst 6404 6413 6193 6430 6434
subst 6404 6193 6084 6214 6435
subst 6404 6084 855 6412 6436
subst 6404 855 376 6411 6437
mp 6403 6407 6438
mp 6394 6402 6439
spec 6325 1 6335
spec 6324 5 6441
mp 1282 6442 6338
mp 214 6443 1459
mp 6390 6440 6444
mp 6360 6386 6445
spec 102 854 1459
mp 6365 6446 6447
mp 6360 6361 6448
mp 89 1459 6449
intro 6450
mp 4469 6354 6451
intro 6452
dne 6453
intro 6454
gen 6455
gen 6456
mp 859 6005 6457
intro 6458
imp 5790 390
spec 392 5 1459
spec 6460 1 6461
mp 388 6462 1459
= 376 17
imp 6464 89
all 6465
imp 6466 89
imp 5956 6467
imp 6467 5956
imp 6469 89
imp 6468 6470
spec 407 5 1459
mp 6469 1459 1459
intro 6473
intro 6474
mp 6471 6472 6475
intro 6476
dne 6477
imp 201 6467
imp 6467 201
imp 6480 89
imp 6479 6481
= 376 122
imp 6483 89
all 6484
imp 6485 89
imp 201 6486
imp 6486 201
imp 6488 89
imp 6487 6489
imp 6490 89
imp 5790 6491
= 70 137
imp 6493 89
all 6494
imp 6495 89
imp 201 6496
imp 6496 201
imp 6498 89
imp 6497 6499
imp 6500 89
imp 829 6501
all 6502
spec 807 5 1459
spec 6503 364 6504
spec 6492 1 6505
mp 388 6506 1459
mp 6479 1459 1459
intro 6508
intro 6509
mp 6482 6507 6510
intro 6511
dne 6512
mp 201 6513 1459
mp 6467 6478 6514
mp 5956 1459 6515
intro 6516
mp 202 6463 6517
intro 6518
gen 6519
intro 6520
mp 848 1459 6521
imp 388 89
all 6523
spec 362 1 1459
spec 361 364 6525
= 0 51
= 229 51
imp 6528 89
all 6529
imp 6530 89
spec 3116 51 3117
spec 239 0 1459
mp 6531 6532 6533
imp 5790 389
spec 6535 1 1459
mp 388 6536 1459
imp 5790 201
all 6538
imp 5956 6539
imp 6539 5956
imp 6541 89
imp 6540 6542
spec 843 5 1459
mp 6540 1459 1459
intro 6545
intro 6546
mp 6543 6544 6547
intro 6548
dne 6549
mp 5956 6550 1459
spec 6538 1 6551
mp 388 6552 1459
subst 366 1 0 6553 2229
subst 1701 1 51 6537 6554
mp 6527 6534 6555
mp 89 1459 6556
intro 6557
gen 6558
mp 6524 6526 6559
intro 6560
dne 6561
intro 6562
intro 6563
mp 849 6522 6564
intro 6565
gen 6566
mp 853 6459 6567
intro 6568
+ 17 854
+ 0 376
= 6570 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
+ 122 69
+ 0 70
= 6579 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 358 201
all 6588
imp 233 6589
imp 6587 6590
spec 835 1 1459
spec 834 0 6592
spec 6591 364 6593
imp 402 6578
spec 605 364 1459
spec 6595 1 6596
spec 407 1 1459
mp 403 1459 1459
intro 6599
intro 6600
mp 406 6598 6601
intro 6602
dne 6603
mp 398 6604 1459
mp 402 6597 6605
mp 6578 6594 6606
= 2603 364
spec 369 51 1459
mp 6608 6609 2619
intro 6610
mp 371 6607 6611
intro 6612
mp 839 1459 6613
mp 404 1459 1459
intro 6615
intro 6616
mp 406 6598 6617
intro 6618
dne 6619
imp 6578 402
spec 451 364 1459
spec 6621 1 6622
+ 122 854
= 6624 6571
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
+ 137 854
+ 17 376
= 6632 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
spec 6538 1 1459
mp 388 6641 1459
+ 122 376
= 6570 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
= 6624 6633
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 6650
all 6658
spec 475 364 1459
spec 6659 1 6660
spec 6658 5 6661
+ 137 376
= 6570 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 5790 6670
+ 482 323
= 437 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 829 6679
all 6680
spec 559 5 1459
spec 6681 364 6682
spec 6671 1 6683
mp 388 6684 1459
mp 6650 6662 6685
subst 6640 1 0 6642 6686
mp 6631 1459 6687
intro 6688
gen 6689
mp 6524 6526 6690
intro 6691
dne 6692
mp 6578 6623 6693
mp 402 6620 6694
intro 6695
mp 840 6614 6696
intro 6697
gen 6698
mp 844 6569 6699
intro 6700
= 179 137
imp 6702 89
all 6703
imp 6704 89
imp 288 114
imp 6705 6706
imp 662 6707
all 6708
spec 652 5 1459
spec 6709 1 6710
spec 650 17 6711
+ 482 158
= 6713 549
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
+ 739 455
= 454 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
+ 739 453
= 6729 456
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 463
imp 6728 6737
+ 137 740
+ 122 742
= 6739 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
+ 122 740
+ 17 742
= 6748 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
= 6739 6749
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6756 6763
imp 6747 6764
all 6765
all 6766
spec 674 5 1459
spec 6767 1 6768
spec 672 122 6769
spec 6738 17 6770
imp 278 4750
= 324 482
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 263 6777
imp 6778 89
imp 284 6779
imp 6780 89
imp 6772 6781
imp 6782 89
= 464 6721
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6783 6790
imp 279 1712
= 347 739
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 346 6797
imp 6798 89
imp 311 6799
imp 6800 89
imp 6792 6801
imp 6802 89
+ 947 323
= 437 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6803 6811
all 6812
spec 559 122 1459
spec 6813 5 6814
spec 6791 1 6815
mp 829 6816 1459
mp 6679 6771 6817
mp 6720 6818 1459
mp 556 6712 6819
mp 826 1459 1459
intro 6821
intro 6822
mp 828 1459 6823
intro 6824
dne 6825
= 229 241
imp 6827 89
all 6828
imp 6829 89
= 229 480
imp 6831 89
all 6832
imp 6833 89
imp 2919 233
imp 6834 6835
spec 3123 178 3124
spec 6836 5 6837
= 2 122
imp 6839 89
all 6840
imp 6841 89
imp 107 239
spec 185 0 1459
spec 6843 17 6844
spec 107 17 1459
mp 6842 6845 6846
mp 6830 6838 6847
mp 1517 6848 1459
mp 311 6826 6849
mp 824 6850 2488
intro 6851
dne 6852
mp 346 6820 6853
mp 1517 6854 1459
intro 6855
gen 6856
intro 6857
intro 6858
gen 6859
gen 6860
gen 6861
mp 836 6701 6862
intro 6863
+ 137 158
= 6865 438
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
+ 0 455
= 464 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 426
spec 451 5 1459
spec 6881 17 6882
+ 482 453
= 6884 456
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
+ 17 573
= 6892 586
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 662 6899
all 6900
spec 475 5 1459
spec 6901 1 6902
spec 473 17 6903
+ 482 455
= 464 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 335 6912
imp 279 4750
= 347 482
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 346 6919
imp 6920 89
imp 311 6921
imp 6922 89
imp 6914 6923
imp 6924 89
+ 739 323
= 437 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6925 6933
all 6934
spec 559 17 1459
spec 6935 5 6936
spec 6913 1 6937
mp 358 6938 1459
mp 556 6904 6939
subst 6891 1 0 1459 6940
mp 6872 6883 6941
intro 6942
mp 800 1459 6943
imp 278 201
= 324 0
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 263 6950
imp 6951 89
imp 284 6952
imp 6953 89
imp 6945 6954
imp 6955 89
imp 6956 89
all 6957
imp 792 89
all 6959
imp 6960 89
spec 362 0 1459
spec 6961 5 6962
= 122 0
imp 6964 201
= 229 137
imp 6966 89
all 6967
imp 6968 89
+ 455 5
= 6970 0
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 288 6975
imp 6976 89
imp 6969 6977
imp 6978 89
imp 6965 6979
imp 6980 89
imp 6981 201
spec 794 17 1459
spec 6982 1 6983
mp 6956 6984 1459
= 6884 6873
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 114
imp 114 6992
imp 6994 89
imp 6993 6995
= 17 137
imp 6964 6997
+ 455 122
= 6999 482
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 3506 7004
imp 7005 89
imp 6969 7006
imp 7007 89
imp 6998 7008
imp 7009 89
+ 739 573
+ 0 576
= 7011 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 524
imp 524 7019
imp 7021 89
imp 7020 7022
imp 7023 89
imp 6981 7024
imp 7010 7025
= 5 482
imp 703 7027
= 714 739
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 713 7033
imp 7034 89
imp 709 7035
imp 7036 89
imp 7028 7037
imp 7038 89
imp 703 201
= 727 0
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 517 7045
imp 7046 89
imp 709 7047
imp 7048 89
imp 7040 7049
imp 7050 89
+ 947 740
+ 0 742
= 7052 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 114
imp 114 7060
imp 7062 89
imp 7061 7063
imp 7064 89
imp 7051 7065
imp 7039 7066
all 7067
= 482 0
= 5 739
imp 7069 7070
= 179 739
imp 7072 89
all 7073
imp 7074 89
+ 742 17
= 7076 947
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 1641 7083
imp 7084 89
imp 7071 7085
imp 7086 89
imp 7069 341
+ 742 5
= 7089 122
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 977 7094
imp 7095 89
imp 1641 7096
imp 7097 89
imp 7088 7098
imp 7099 89
+ 1308 1647
* 947 1
+ 137 7102
= 7101 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 114
imp 114 7110
imp 7112 89
imp 7111 7113
imp 7114 89
imp 7100 7115
imp 7087 7116
all 7117
all 7118
imp 1709 704
= 229 947
imp 7121 89
all 7122
imp 7123 89
+ 7102 17
= 7125 137
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 5359 7130
imp 7131 89
imp 7124 7132
imp 7133 89
imp 7120 7134
imp 7135 89
imp 1709 341
+ 7102 5
= 7138 122
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 5056 7143
imp 7144 89
imp 7124 7145
imp 7146 89
imp 7137 7147
imp 7148 89
+ 482 1662
* 1308 1
+ 137 7151
= 7150 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 114
imp 114 7159
imp 7161 89
imp 7160 7162
imp 7163 89
imp 7149 7164
imp 7136 7165
all 7166
all 7167
all 7168
spec 761 17 1459
spec 7169 122 7170
spec 7119 0 7171
spec 7068 5 7172
spec 7026 1 7173
mp 775 7174 1459
mp 6956 7175 1459
mp 6993 1459 1459
intro 7177
intro 7178
mp 6996 7176 7179
intro 7180
dne 7181
= 323 137
imp 7183 89
all 7184
imp 7185 89
= 455 5
imp 7187 89
all 7188
imp 7189 89
= 6892 7012
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7190 7197
spec 605 17 1459
spec 7198 122 7199
mp 7186 7200 1459
mp 6992 7182 7201
subst 524 1 0 6985 7202
mp 279 1459 7203
intro 7204
gen 7205
mp 6958 6963 7206
intro 7207
dne 7208
intro 7209
mp 801 6944 7210
intro 7211
intro 7212
gen 7213
gen 7214
gen 7215
mp 808 6864 7216
intro 7217
= 0 0
imp 279 7219
+ 70 0
= 7221 0
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 311 7226
imp 7227 89
imp 311 7228
imp 7229 89
imp 7220 7230
imp 7231 89
= 764 0
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 647 7237
imp 7238 89
imp 284 7239
imp 7240 89
imp 280 7241
imp 7242 89
imp 6956 114
imp 7243 7244
imp 6964 279
+ 455 17
= 7247 0
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 6705 7252
imp 7253 89
imp 6969 7254
imp 7255 89
imp 7246 7256
imp 7257 89
imp 6981 114
imp 7258 7259
all 7260
all 7245
all 7262
spec 780 0 1459
spec 7263 5 7264
spec 7261 1 7265
spec 7245 0 7266
mp 792 7267 1459
intro 1728
mp 7220 1459 7269
mp 311 1459 1459
* 5 0
+ 7272 0
= 7273 0
spec 7223 0 1459
* 17 0
+ 7276 0
= 7277 1
= 7277 2623
mul0 5
law 7280
refl 7273
law 7282
subst 7279 7272 0 7281 7283
subst 7278 2315 0 2317 7284
mp 7274 7275 7285
intro 7286
mp 7225 7271 7287
intro 7288
intro 7289
mp 7229 7270 7290
intro 7291
mp 7232 7268 7292
intro 7293
gen 7294
gen 7295
mp 795 7218 7296
intro 7297
imp 3506 766
imp 7299 89
= 7247 482
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 6705 7305
imp 7306 89
= 122 17
imp 507 7302
imp 7309 89
imp 7308 89
imp 114 7311
= 481 482
imp 7313 89
all 7314
imp 7315 89
+ 453 122
= 7317 482
imp 7318 89
imp 7316 7319
imp 7320 89
+ 3253 137
= 7322 739
imp 7323 89
imp 967 7324
imp 7325 89
+ 573 1
= 7327 739
imp 7328 89
imp 977 7329
imp 7330 89
= 137 1
imp 7332 89
imp 37 7333
imp 7334 89
imp 7331 7335
imp 7326 7336
= 2865 947
imp 7338 89
all 7339
imp 7340 89
* 739 122
+ 7342 482
= 7343 947
imp 7344 89
imp 7341 7345
imp 7346 89
+ 740 1
= 7348 947
imp 7349 89
imp 5056 7350
imp 7351 89
= 482 1
imp 7353 89
imp 523 7354
imp 7355 89
imp 7352 7356
imp 7347 7357
all 7358
= 503 1308
imp 7360 89
all 7361
imp 7362 89
* 947 137
+ 7364 17
= 7365 1308
imp 7366 89
imp 7363 7367
imp 7368 89
+ 1647 1
= 7370 1308
imp 7371 89
imp 1616 7372
imp 7373 89
= 137 5
imp 7375 525
imp 7376 89
imp 7374 7377
imp 7369 7378
all 7379
all 7380
= 503 1305
imp 7382 89
all 7383
imp 7384 89
* 1308 122
+ 7386 17
= 7387 1305
imp 7388 89
imp 7385 7389
imp 7390 89
+ 1662 1
= 7392 1305
imp 7393 89
imp 5169 7394
imp 7395 89
imp 7396 527
imp 7391 7397
all 7398
all 7399
all 7400
= 509 978
imp 7402 89
imp 507 7403
imp 7404 89
= 518 978
imp 7406 89
imp 517 7407
imp 7408 89
imp 7409 527
imp 7405 7410
all 7411
all 7412
all 7413
all 7414
spec 534 482 1459
spec 7415 137 7416
spec 7401 5 7417
spec 7381 122 7418
spec 7359 1 7419
spec 7337 17 7420
mp 7321 7421 1459
mp 7310 7422 1459
mp 7308 1459 1459
intro 7424
intro 7425
mp 7312 7423 7426
intro 7427
dne 7428
intro 7429
mp 507 1459 1459
mp 7301 7431 1459
intro 7432
mp 7310 7430 7433
mp 7308 1459 7434
intro 7435
gen 7436
mp 7303 1459 7437
intro 7438
dne 7439
intro 7440
mp 7304 1459 1459
intro 7442
intro 7443
mp 7306 1459 7444
intro 7445
dne 7446
mp 7304 7441 7447
intro 7448
mp 6705 1459 1459
intro 7450
intro 7451
mp 7306 1459 7452
intro 7453
dne 7454
mp 6705 7449 7455
intro 7456
= 5 137
imp 6964 7458
imp 6969 7307
imp 7460 89
imp 7459 7461
mp 7460 1459 1459
intro 7463
intro 7464
mp 7462 1459 7465
intro 7466
dne 7467
= 0 122
imp 7469 89
= 2 137
imp 7471 89
all 7472
imp 7473 89
spec 1704 122 1705
spec 107 122 1459
mp 7474 7475 7476
subst 201 0 122 1459 1728
mp 6964 1459 7478
intro 7479
mp 7470 7477 7480
mp 6969 7468 7481
mp 7307 7457 7482
intro 7483
mp 3506 1459 1459
mp 765 7485 1459
intro 7486
mp 7300 7484 7487
mp 37 1459 7488
intro 7489
gen 7490
mp 767 1459 7491
intro 7492
dne 7493
intro 7494
mp 768 1459 1459
intro 7496
intro 7497
mp 770 1459 7498
intro 7499
dne 7500
mp 768 7495 7501
intro 7502
mp 647 1459 1459
intro 7504
intro 7505
mp 770 1459 7506
intro 7507
dne 7508
mp 647 7503 7509
intro 7510
mp 772 1459 1459
intro 7512
intro 7513
mp 774 1459 7514
intro 7515
dne 7516
imp 3115 89
spec 1704 17 1705
mp 6842 7519 6846
subst 201 0 17 1459 1728
mp 278 1459 7521
intro 7522
mp 7518 7520 7523
mp 284 7517 7524
mp 771 7511 7525
mp 114 1459 7526
intro 7527
mp 322 1459 1459
intro 7529
intro 7530
mp 334 1459 7531
intro 7532
dne 7533
mp 278 7534 1459
subst 366 1 122 7535 2229
mp 763 1459 1459
intro 7537
intro 7538
mp 774 1459 7539
intro 7540
dne 7541
mp 278 7542 1459
subst 524 122 1 7536 7543
mp 114 1459 7544
intro 7545
mp 3096 7528 7546
intro 7547
dne 7548
intro 7549
intro 7550
gen 7551
gen 7552
gen 7553
gen 7554
mp 781 7298 7555
intro 7556
imp 703 89
+ 137 1647
+ 17 7102
= 7559 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
= 503 739
imp 7568 89
all 7569
imp 7570 89
imp 977 524
imp 7571 7572
imp 7567 7573
+ 122 1662
+ 17 7151
= 7575 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 5056 114
imp 5359 7584
imp 7583 7585
all 7586
spec 652 137 1459
spec 7587 5 7588
spec 7574 1 7589
= 741 6749
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
+ 482 742
= 6748 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
+ 739 7102
= 7559 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
+ 739 1647
= 7614 7560
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 7567
imp 7613 7622
+ 122 7151
= 7150 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
= 7150 7576
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7583 7638
imp 7631 7639
all 7640
* 1305 5
+ 137 7642
* 1305 1
+ 122 7644
= 7643 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
+ 122 7642
+ 17 7644
= 7653 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
= 7643 7654
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7661 7668
imp 7652 7669
all 7670
all 7671
spec 674 137 1459
spec 7672 5 7673
spec 7641 122 7674
spec 7623 1 7675
imp 7069 4750
= 7089 482
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 977 7682
imp 7683 89
imp 1641 7684
imp 7685 89
imp 7677 7686
imp 7687 89
+ 17 1647
= 7689 7606
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7688 7696
spec 6813 137 6814
spec 7697 5 7698
mp 725 7699 1459
mp 7605 7676 7700
+ 482 7102
= 7614 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
+ 482 1647
= 7710 7560
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 7621
imp 7709 7718
+ 947 1662
= 7720 7624
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
= 7720 7576
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7583 7734
imp 7727 7735
all 7736
spec 7672 122 7673
spec 7737 17 7738
spec 7719 1 7739
mp 750 7740 1459
+ 17 740
= 7742 743
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
+ 122 1647
= 7750 7560
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
+ 122 7102
= 7689 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7757 7765
+ 17 1662
= 7767 7624
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7583 7774
all 7775
spec 475 137 1459
spec 7776 1 7777
spec 7766 17 7778
imp 7069 321
= 7089 137
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 977 7785
imp 7786 89
imp 1641 7787
imp 7788 89
imp 7780 7789
imp 7790 89
= 7689 7702
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7791 7798
spec 6935 137 6936
spec 7799 1 7800
mp 738 7801 1459
mp 7749 7779 7802
mp 6763 7741 7803
mp 7597 7701 7804
mp 6756 7590 7805
mp 722 1459 1459
intro 7807
intro 7808
mp 724 1459 7809
intro 7810
dne 7811
mp 703 1459 1729
intro 7813
mp 1696 1708 7814
mp 709 7812 7815
mp 713 1459 1459
intro 7817
intro 7818
mp 720 7816 7819
intro 7820
dne 7821
mp 713 7806 7822
mp 735 1459 1459
intro 7824
intro 7825
mp 737 1459 7826
intro 7827
dne 7828
mp 709 7829 7815
mp 517 1459 1459
intro 7831
intro 7832
mp 733 7830 7833
intro 7834
dne 7835
mp 517 7823 7836
mp 114 1459 7837
intro 7838
mp 726 1459 1459
intro 7840
intro 7841
mp 737 1459 7842
intro 7843
dne 7844
mp 703 7845 1459
subst 366 1 17 7846 2229
+ 482 686
+ 137 48
= 7848 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 7308
imp 7308 7856
imp 7858 89
imp 7857 7859
+ 739 686
= 7861 688
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 7332
imp 7332 7868
imp 7870 89
imp 7869 7871
imp 7872 89
spec 701 122 1459
spec 7873 17 7874
mp 7857 1459 1459
intro 7876
intro 7877
mp 7860 7875 7878
intro 7879
dne 7880
+ 739 69
+ 482 70
= 7882 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
subst 7890 137 0 1459 1459
mp 7856 7881 7891
subst 7332 17 1 7847 7892
mp 705 1459 1459
intro 7894
intro 7895
mp 724 1459 7896
intro 7897
dne 7898
mp 703 7899 1459
subst 524 122 1 7893 7900
mp 114 1459 7901
intro 7902
mp 7558 7839 7903
intro 7904
dne 7905
intro 7906
mp 751 1459 7907
= 6748 743
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
= 741 6740
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
= 7614 7103
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7567 7621
imp 7929 7930
spec 7737 5 7738
spec 7931 17 7932
= 7689 7103
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7567 7940
spec 7776 5 7777
spec 7941 122 7942
mp 7605 7943 7700
mp 7922 7933 7944
subst 341 5 1 1459 4103
subst 7798 1 5 7946 7802
mp 7915 7945 7947
intro 7948
mp 752 7908 7949
intro 7950
intro 7951
intro 7952
gen 7953
gen 7954
gen 7955
gen 7956
gen 7957
mp 762 7557 7958
intro 7959
* 0 17
+ 137 7961
= 7962 1
= 687 1
add0 17
law 7965
= 687 123
refl 688
law 7968
subst 7967 48 0 4660 7969
subst 7964 6163 17 7966 7970
subst 7963 688 17 7971 1459
= 1 7962
= 7962 138
spec 49 5 1459
refl 687
law 7976
subst 7974 686 0 7975 7977
subst 7963 4004 122 4010 7978
subst 7973 687 122 7979 7977
subst 7332 687 17 7972 7980
mp 7308 1459 7981
intro 7982
gen 7983
mp 691 1459 7984
intro 7985
dne 7986
mp 37 1459 7987
intro 7988
gen 7989
mp 694 1459 7990
intro 7991
dne 7992
intro 7993
mp 696 1459 7994
+ 137 686
= 7996 688
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
+ 17 686
= 8004 688
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
spec 684 0 1459
spec 8011 5 8012
subst 8003 5 1 1459 8013
intro 8014
mp 697 7995 8015
intro 8016
gen 8017
gen 8018
mp 702 7960 8019
intro 8020
+ 5 7276
+ 5 70
= 8022 8023
imp 8024 89
all 8025
imp 8026 89
spec 681 0 1459
+ 1 7272
= 8029 8029
spec 8025 0 1459
refl 8029
law 8032
mp 8030 8031 8033
intro 8034
mp 8027 8028 8035
intro 8036
gen 8037
gen 8038
mp 685 8021 8039
intro 8040
= 7710 7103
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
+ 482 7151
= 7720 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
+ 1308 7642
+ 739 7644
= 8056 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
* 1308 143
+ 947 8065
= 8066 8048
imp 8067 89
all 8068
imp 8069 89
spec 8062 145 1459
* 947 145
+ 739 8072
* 947 25
+ 137 8074
= 8073 8075
spec 8068 25 1459
= 8066 1
* 947 122
+ 739 8079
+ 8080 1647
+ 947 1309
* 1308 17
+ 8082 8083
= 8084 1
* 947 17
+ 482 8086
+ 8087 1647
+ 739 7386
+ 8089 8083
= 8090 1
+ 7710 8086
+ 739 8083
+ 8093 7386
= 8094 1
+ 7103 8086
+ 7150 7386
= 8097 1
* 17 947
+ 8099 137
+ 5498 8100
* 1308 145
+ 482 8102
= 1 8103
= 8103 1
+ 5498 8099
+ 137 8106
* 122 1308
+ 5534 8108
+ 482 8109
= 8110 1
+ 137 8099
+ 5498 8112
+ 482 8108
+ 5534 8114
= 8115 5548
+ 1 482
= 1629 8117
spec 15 137 1459
spec 8118 8099 8119
refl 8113
law 8121
subst 8116 8112 8100 8120 8122
+ 482 5548
+ 5534 1629
= 8124 8125
+ 739 8
+ 5 1642
= 8127 8128
all 8129
spec 34 137 1459
spec 8130 5498 8131
spec 8126 8099 8132
subst 8111 8113 8101 8123 8133
= 8103 1629
= 8102 1
* 947 42
* 1308 634
= 8138 1
+ 7102 8086
+ 1662 7386
= 8141 1
+ 5498 8086
+ 5534 7386
= 8144 5548
= 7151 5576
spec 66 947 1459
spec 8146 17 8147
refl 8143
law 8149
subst 8145 8086 8099 8148 8150
+ 1 7386
= 8141 8152
spec 8146 1 8147
refl 8140
law 8155
subst 8153 7102 5498 8154 8156
subst 8142 8143 8106 8151 8157
* 1308 8
+ 1662 7151
= 8159 8160
* 1305 8
+ 7642 7644
= 8162 8163
all 8164
spec 74 947 1459
spec 8165 1 8166
spec 8161 17 8167
subst 8139 8140 8106 8158 8168
= 8102 7151
+ 1 122
= 123 8171
spec 15 17 1459
spec 8172 1 8173
refl 8074
law 8175
subst 8170 25 42 8174 8176
subst 8136 8137 8106 8169 8177
refl 8075
law 8179
subst 8135 8074 8106 8178 8180
subst 8105 8107 8101 8134 8181
subst 8104 8075 8101 8182 8180
+ 5498 137
+ 8184 8099
+ 5534 482
+ 8186 8108
= 8187 1
+ 8186 1
= 8189 8125
* 17 1305
+ 8191 5
+ 8192 1
+ 8191 8
= 8193 8194
all 8195
spec 23 5498 1459
spec 8196 137 8197
spec 8190 8099 8198
subst 8188 8113 8101 8123 8199
+ 8184 8086
+ 8186 7386
= 8202 8189
refl 8201
law 8204
subst 8203 8086 8099 8148 8205
= 8097 8152
= 7150 1
+ 137 5498
spec 8118 5498 8119
= 7150 1629
refl 7103
law 8212
subst 8211 7102 5498 8154 8213
subst 8208 8209 8184 8210 8214
refl 8096
law 8216
subst 8207 7103 8184 8215 8217
subst 8098 8201 8185 8206 8218
subst 8098 8185 8101 8200 8219
subst 8098 8101 8075 8183 8220
= 8094 8152
refl 8092
law 8223
subst 8222 7710 7103 1459 8224
subst 8095 8096 8075 8221 8225
* 5 947
+ 8099 482
+ 8227 8228
= 1 8094
+ 8227 482
+ 8231 8099
* 17 1308
+ 8233 739
+ 8234 8108
= 8235 1
+ 482 8099
+ 8227 8237
+ 739 8108
+ 8233 8239
+ 8233 1
= 8240 8241
+ 1 739
= 1642 8243
spec 15 482 1459
spec 8244 8099 8245
refl 8238
law 8247
subst 8242 8237 8228 8246 8248
+ 8234 1
+ 8233 1642
= 8250 8251
* 122 1305
+ 8253 5
+ 8254 1
+ 8253 8
= 8255 8256
all 8257
spec 23 8227 1459
spec 8258 482 8259
spec 8252 8099 8260
subst 8236 8238 8229 8249 8261
+ 8231 8086
+ 8234 7386
= 8264 8250
refl 8263
law 8266
subst 8265 8086 8099 8148 8267
= 8093 1
+ 482 8227
spec 8244 8227 8245
= 8093 1642
spec 8146 5 8147
refl 7710
law 8274
subst 8272 1647 8227 8273 8275
subst 8269 8270 8231 8271 8276
subst 8222 7710 8231 8277 8224
subst 8095 8263 8232 8268 8278
subst 8095 8232 8229 8262 8279
subst 8230 8092 8229 8280 8224
+ 8228 8227
+ 8108 739
+ 8283 8233
= 8284 1
+ 8099 8231
+ 8108 8241
+ 8108 1
+ 8233 8288
= 8287 8289
* 137 1305
+ 8291 8
+ 8291 1
+ 5 8293
= 8292 8294
all 8295
spec 34 8099 1459
spec 8296 8227 8297
spec 8290 482 8298
+ 8099 8270
+ 739 8233
+ 8108 8301
= 8302 8288
refl 8300
law 8304
subst 8303 8270 8231 8271 8305
+ 8283 1
+ 8108 1642
= 8307 8308
+ 8291 5
+ 8310 1
= 8311 8292
all 8312
spec 23 8099 1459
spec 8313 482 8314
spec 8309 8227 8315
subst 8285 8300 8286 8306 8316
subst 8285 8286 8229 8299 8317
+ 8228 1647
+ 8283 8083
= 8320 8307
refl 8319
law 8322
subst 8321 1647 8227 8273 8323
+ 1 8083
= 8090 8325
= 8089 1
= 8089 1642
refl 8087
law 8329
subst 8328 8086 8099 8148 8330
subst 8327 8237 8228 8246 8331
refl 8088
law 8333
subst 8326 8087 8228 8332 8334
subst 8091 8319 8282 8324 8335
subst 8091 8282 8229 8318 8336
subst 8091 8229 8092 8281 8337
subst 8091 8092 8075 8226 8338
= 8084 8325
refl 8081
law 8341
subst 8340 8080 8087 1459 8342
subst 8085 8088 8075 8339 8343
* 122 947
+ 8345 739
+ 8227 8346
= 1 8084
+ 8346 8227
+ 4725 947
+ 8350 8233
= 8351 1
+ 8227 739
+ 8345 8353
+ 4725 8241
+ 4725 1
+ 8233 8356
= 8355 8357
* 482 1305
+ 8359 8
+ 8359 1
+ 5 8361
= 8360 8362
all 8363
spec 34 8345 1459
spec 8364 8227 8365
spec 8358 739 8366
+ 739 8227
+ 8345 8368
+ 947 8233
+ 4725 8370
= 8371 8356
+ 1 947
= 5360 8373
spec 15 739 1459
spec 8374 8227 8375
refl 8369
law 8377
subst 8372 8368 8353 8376 8378
+ 8350 1
+ 4725 5360
= 8380 8381
+ 8359 5
+ 8383 1
= 8384 8360
all 8385
spec 23 8345 1459
spec 8386 739 8387
spec 8382 8227 8388
subst 8352 8369 8354 8379 8389
subst 8352 8354 8347 8367 8390
+ 8346 1647
+ 8350 8083
= 8393 8380
refl 8392
law 8395
subst 8394 1647 8227 8273 8396
= 8082 1
+ 739 8345
spec 8374 8345 8375
= 8082 5360
spec 8146 122 8147
refl 8080
law 8403
subst 8401 8079 8345 8402 8404
subst 8398 8399 8346 8400 8405
subst 8340 8080 8346 8406 8342
subst 8085 8392 8349 8397 8407
subst 8085 8349 8347 8391 8408
subst 8348 8081 8347 8409 8342
+ 8227 8345
+ 739 8411
+ 8233 4725
+ 947 8413
= 8414 1
+ 8227 8399
+ 947 4725
+ 8233 8417
= 8418 8241
refl 8416
law 8420
subst 8419 8399 8346 8400 8421
+ 947 8241
+ 8233 5360
= 8423 8424
+ 1308 8
+ 5 5384
= 8426 8427
all 8428
spec 34 739 1459
spec 8429 8227 8430
spec 8425 8345 8431
subst 8415 8416 8347 8422 8432
= 8066 5360
= 8065 1
* 947 634
* 1308 572
= 8437 1
+ 1647 8079
+ 8083 1309
= 8440 1
+ 8227 8079
+ 8233 1309
= 8443 8241
refl 8442
law 8445
subst 8444 8079 8345 8402 8446
+ 1 1309
= 8440 8448
refl 8439
law 8450
subst 8449 1647 8227 8273 8451
subst 8441 8442 8411 8447 8452
* 1308 25
+ 8083 7151
= 8454 8455
spec 8165 5 8166
spec 8456 122 8457
subst 8438 8439 8411 8453 8458
= 8065 7151
spec 3998 5 3999
refl 8072
law 8462
subst 8460 145 634 8461 8463
subst 8435 8436 8411 8459 8464
refl 8073
law 8466
subst 8434 8072 8411 8465 8467
subst 8078 8412 8347 8433 8468
subst 8078 8347 8081 8410 8469
subst 8078 8081 8075 8344 8470
mp 8076 8077 8471
intro 8472
mp 8070 8071 8473
intro 8474
mp 8064 1459 8475
intro 8476
gen 8477
mp 8044 1459 8478
intro 8479
dne 8480
mp 8055 1459 8481
intro 8482
gen 8483
mp 8047 1459 8484
intro 8485
dne 8486
mp 7929 1459 8487
intro 8488
gen 8489
mp 589 1459 8490
intro 8491
dne 8492
mp 7922 1459 8493
intro 8494
gen 8495
mp 592 1459 8496
intro 8497
dne 8498
intro 8499
intro 8500
gen 8501
gen 8502
gen 8503
gen 8504
mp 675 8041 8505
intro 8506
imp 2821 524
imp 131 8508
spec 224 5 1459
spec 8509 1 8510
+ 5 137
= 503 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 131
imp 669 8517
+ 5 482
= 179 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 118
imp 6756 8524
all 8525
spec 642 17 1459
spec 8526 5 8527
spec 8518 1 8528
mp 463 8529 1459
= 123 634
imp 8531 89
all 8532
imp 8533 89
imp 3271 1521
imp 3506 8535
spec 3049 17 3050
spec 8536 42 8537
mp 647 8538 1459
spec 8532 1 1459
mp 6157 8540 8174
intro 8541
mp 8534 8539 8542
mp 638 8530 8543
mp 118 8511 8544
= 7 575
imp 8546 89
all 8547
imp 8548 89
= 179 8512
imp 8550 89
all 8551
imp 8552 89
imp 8553 118
imp 662 8554
spec 8526 1 8527
spec 8555 5 8556
+ 137 576
= 6892 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 669 8565
= 7742 6740
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 6756 8573
all 8574
spec 475 17 1459
spec 8575 5 8576
spec 8566 1 8577
mp 463 8578 1459
mp 472 8557 8579
= 123 575
imp 8581 89
all 8582
imp 8583 89
imp 3271 196
imp 6705 8585
+ 5 17
spec 1524 17 1525
spec 8586 8587 8588
mp 263 8589 1459
= 18 8587
spec 8582 5 1459
spec 8172 5 8173
mp 8591 8592 8593
intro 8594
mp 8584 8590 8595
mp 8549 8580 8596
mp 214 8545 8597
intro 8598
intro 8599
intro 8600
gen 8601
gen 8602
gen 8603
mp 653 8507 8604
intro 8605
+ 634 1
= 8607 17
imp 8608 89
all 8609
imp 8610 89
= 503 572
imp 8612 89
all 8613
imp 8614 89
+ 572 1
= 8616 5
imp 8617 89
all 8618
imp 8619 89
imp 8620 1521
imp 8615 8621
spec 3049 42 3050
spec 8622 5 8623
mp 638 8624 1459
imp 196 8620
imp 662 8626
+ 17 482
+ 8628 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 196 8633
imp 6756 8634
all 8635
spec 632 17 1459
spec 8636 1 8637
spec 8627 5 8638
mp 472 8639 8579
mp 210 3560 1459
mp 346 8640 8641
mp 8611 8625 8642
mp 3564 3565 8643
intro 8644
dne 8645
intro 8646
intro 8647
gen 8648
gen 8649
gen 8650
mp 643 8606 8651
intro 8652
= 123 241
imp 8654 89
all 8655
imp 8656 89
imp 1521 131
imp 8657 8658
= 138 17
imp 8660 89
all 8661
imp 8662 89
imp 118 3271
imp 8663 8664
all 8665
spec 135 5 1459
spec 8666 6 8667
spec 8659 1 8668
mp 4266 8669 4280
mp 196 8670 1459
+ 122 137
+ 8672 1
= 8673 17
imp 8674 89
all 8675
imp 8676 89
= 169 17
imp 8678 89
all 8679
imp 8680 89
= 8673 145
imp 8682 89
all 8683
imp 8684 89
+ 137 482
+ 8686 1
= 8687 143
imp 8688 89
all 8689
imp 8690 89
= 144 5
imp 8692 89
all 8693
imp 8694 89
= 8687 5
imp 8696 89
all 8697
imp 8698 89
imp 8695 8699
imp 8691 8700
+ 482 739
+ 8702 1
= 8703 17
imp 8704 89
all 8705
imp 8706 89
= 8703 5
imp 8708 89
all 8709
imp 8710 89
imp 118 8711
imp 8707 8712
all 8713
spec 135 575 1459
spec 8714 25 8715
spec 8701 5 8716
= 1629 5
imp 8718 89
all 8719
imp 8720 89
= 8687 5716
imp 8722 89
all 8723
imp 8724 89
imp 8721 8725
imp 3347 8726
+ 482 17
+ 8728 1
= 8729 5725
imp 8730 89
all 8731
imp 8732 89
imp 118 8733
imp 1633 8734
all 8735
+ 739 17
+ 8737 1
= 8738 145
imp 8739 89
all 8740
imp 8741 89
imp 118 8742
imp 3364 8743
all 8744
all 8745
spec 154 17 1459
spec 8746 17 8747
spec 8736 122 8748
spec 8727 1 8749
mp 3343 8750 3379
= 576 5
imp 8752 89
all 8753
imp 8754 89
imp 202 8721
imp 8755 8756
spec 570 122 1459
spec 8757 1 8758
+ 143 576
= 585 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 7190
imp 7190 8767
imp 8769 89
imp 8768 8770
+ 8728 742
= 741 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 8755
imp 8755 8779
imp 8781 89
imp 8780 8782
imp 8783 89
+ 607 7102
= 7750 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
= 742 5
imp 8793 89
all 8794
imp 8795 89
imp 8792 8796
imp 8796 8792
imp 8798 89
imp 8797 8799
imp 8800 89
all 8801
spec 622 122 1459
spec 8802 17 8803
spec 8784 1 8804
mp 8768 1459 1459
intro 8806
intro 8807
mp 8771 8805 8808
intro 8809
dne 8810
= 1 145
refl 25
law 8813
subst 8812 25 5 1459 8814
subst 7597 5 25 8815 1459
mp 8767 8811 8816
mp 7190 8759 8817
mp 202 8818 1459
mp 3271 8751 8819
mp 8685 8717 8820
= 145 1
imp 8822 8695
spec 120 25 1459
spec 8823 5 8824
mp 115 8825 1459
mp 8681 8821 8826
intro 8827
= 122 1
imp 8829 89
imp 2919 8830
spec 199 17 1459
spec 8831 5 8832
mp 1517 8833 1459
= 4004 1
= 4004 123
refl 6163
law 8837
subst 8836 0 1 2314 8838
subst 8835 25 5 1459 8839
= 1 4004
subst 8841 6163 17 7966 8838
subst 8829 6163 5 8840 8842
mp 37 8834 8843
intro 8844
mp 202 8828 8845
mp 8677 1459 8846
intro 8847
gen 8848
mp 117 8671 8849
intro 8850
dne 8851
intro 8852
intro 8853
gen 8854
gen 8855
gen 8856
mp 633 8653 8857
intro 8858
imp 7197 7190
spec 451 17 1459
spec 8860 1 8861
+ 607 453
+ 4004 455
= 8863 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
+ 575 573
+ 6163 576
= 8872 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
= 654 7012
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8880 8887
+ 572 740
+ 575 742
= 8889 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 6747
all 8898
+ 572 1647
+ 575 7102
= 8900 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
= 7559 7758
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8908 8915
all 8916
all 8917
spec 597 17 1459
spec 8918 1 8919
spec 8899 0 8920
spec 8888 5 8921
+ 137 122
+ 8923 573
= 8924 655
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 1 6163
refl 3662
law 8933
subst 8932 3662 5 6167 8934
refl 8
law 8936
spec 8566 8 8577
mp 615 8938 1459
subst 8565 8 8 8937 8939
subst 8931 5 3662 8935 8940
mp 8871 8922 8941
mp 6880 8862 8942
intro 8943
mp 616 1459 8944
= 8863 465
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
+ 8923 576
= 6892 8953
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8931 8960
spec 8575 8 8576
spec 8961 5 8962
+ 4006 576
= 6892 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8887 8880
imp 6747 8897
all 8973
imp 8915 8908
all 8975
all 8976
spec 602 17 1459
spec 8977 1 8978
spec 8974 0 8979
spec 8972 5 8980
spec 7198 1 7199
mp 426 8982 1459
mp 6880 8981 8983
subst 8971 8 8 8937 8984
subst 8931 3662 5 6167 8985
mp 8952 8963 8986
intro 8987
mp 617 8945 8988
intro 8989
gen 8990
gen 8991
gen 8992
mp 623 8859 8993
intro 8994
= 454 6873
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
* 122 0
+ 17 9003
= 9004 438
imp 9005 89
all 9006
imp 9007 89
spec 9000 0 1459
= 8022 6580
spec 9006 1 1459
= 9004 1
= 158 1
+ 0 158
= 1 9014
= 9014 1
+ 0 3104
spec 3 3104 1459
= 9014 2
= 323 1048
spec 66 17 1459
spec 9020 1 9021
refl 6580
law 9023
subst 9019 70 3104 9022 9024
subst 9016 9017 3104 9018 9025
subst 9015 6580 3104 9026 9024
subst 9013 3104 6580 9027 9022
= 1 158
refl 70
law 9030
subst 9029 70 5 1459 9031
subst 524 70 6580 9028 9032
= 9004 25
mul0 17
law 9035
refl 8022
law 9037
subst 9034 7276 0 9036 9038
subst 9012 3662 5 6167 9039
subst 9012 5 6580 9033 9040
mp 9010 9011 9041
intro 9042
mp 9008 9009 9043
intro 9044
mp 9002 1459 9045
intro 9046
gen 9047
mp 448 1459 9048
intro 9049
dne 9050
intro 9051
gen 9052
gen 9053
mp 606 8995 9054
intro 9055
+ 122 482
+ 9057 740
+ 8672 742
= 9058 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
+ 137 739
+ 9067 1647
+ 8686 7102
= 9068 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
+ 9057 3365
= 9077 9059
imp 9078 89
all 9079
imp 9080 89
spec 9074 5 1459
spec 9079 1 1459
= 9077 1
+ 17 585
+ 482 3365
+ 122 9086
= 9087 1
+ 17 586
+ 122 6739
= 9090 1
* 1 482
+ 9092 575
+ 8672 740
= 1 9094
= 9094 1
+ 575 9092
* 5 739
+ 8672 9098
= 9099 1
+ 9092 122
+ 17 9101
+ 9098 1
+ 122 9103
+ 9098 123
= 9104 9105
+ 137 8
+ 5 138
= 9107 9108
all 9109
spec 34 17 1459
spec 9110 9092 9111
spec 9106 122 9112
+ 122 9092
+ 17 9114
+ 137 9098
+ 122 9116
= 9117 123
spec 3998 9092 3999
refl 9115
law 9120
subst 9118 9114 9101 9119 9121
+ 122 138
= 8673 9123
+ 5716 1
= 9125 9107
all 9126
spec 23 17 1459
spec 9127 122 9128
spec 9124 9092 9129
subst 9100 9115 9102 9122 9130
subst 9100 9102 9093 9113 9131
= 9094 8673
* 1 739
= 742 9134
spec 66 482 1459
spec 9135 1 9136
refl 577
law 9138
subst 9133 576 9092 9137 9139
subst 9096 9097 9093 9132 9140
subst 9095 577 9093 9141 9139
= 9090 123
= 6739 1
= 6739 138
refl 586
law 9146
subst 9145 576 9092 9137 9147
subst 9144 9114 9101 9119 9148
refl 9089
law 9150
subst 9143 586 9101 9149 9151
subst 9091 9102 9093 9113 9152
subst 9091 9093 577 9142 9153
= 9087 123
refl 9085
law 9156
subst 9155 585 586 1459 9157
subst 9088 9089 577 9154 9158
* 5 482
+ 9160 572
= 1 9087
+ 9160 137
+ 17 9163
* 17 739
+ 9165 1
+ 122 9166
+ 9165 123
= 9167 9168
spec 9110 9160 9111
spec 9169 137 9170
= 9086 1
+ 137 9160
spec 8118 9160 8119
= 9086 1629
spec 9135 5 9136
refl 585
law 9177
subst 9175 573 9160 9176 9178
subst 9172 9173 9163 9174 9179
subst 9155 585 9163 9180 9157
subst 9088 9164 9161 9171 9181
subst 9162 9085 9161 9182 9157
+ 572 9160
+ 9057 9165
= 9185 1
+ 17 9173
+ 482 9165
+ 122 9188
= 9189 123
refl 9187
law 9191
subst 9190 9173 9163 9174 9192
+ 9057 1
+ 122 1629
= 9194 9195
spec 9127 137 9128
spec 9196 9160 9197
subst 9186 9187 9164 9193 9198
subst 9186 9164 9161 9171 9199
= 9077 9194
refl 574
law 9202
subst 9201 573 9160 9176 9203
subst 9084 9184 9161 9200 9204
subst 9084 9161 9085 9183 9205
subst 9084 9085 577 9159 9206
mp 578 9083 9207
intro 9208
mp 9081 9082 9209
intro 9210
mp 9076 1459 9211
intro 9212
gen 9213
mp 589 1459 9214
intro 9215
dne 9216
mp 9066 1459 9217
intro 9218
gen 9219
mp 592 1459 9220
intro 9221
dne 9222
intro 9223
gen 9224
gen 9225
gen 9226
gen 9227
mp 603 9056 9228
intro 9229
= 9086 743
imp 9231 89
all 9232
imp 9233 89
spec 7707 5 1459
spec 9232 1 1459
= 9085 9089
+ 1 9086
+ 1 6739
= 9238 9239
= 9086 6739
imp 9240 9241
+ 1 8080
= 9243 13
= 8080 5
imp 9244 9245
all 9246
spec 46 585 1459
spec 9247 586 9248
spec 9242 17 9249
= 1 9090
subst 9251 9089 9093 9153 9151
subst 9096 9093 9089 9252 9141
subst 9084 577 9089 9253 1459
= 1 9077
subst 9255 574 9161 9205 9203
subst 9088 9161 574 9256 9182
subst 9088 574 9089 9254 9257
mp 9237 9250 9258
mp 587 9236 9259
intro 9260
mp 9234 9235 9261
intro 9262
mp 7709 1459 9263
intro 9264
gen 9265
mp 580 1459 9266
intro 9267
dne 9268
mp 750 1459 9269
intro 9270
gen 9271
mp 583 1459 9272
intro 9273
dne 9274
intro 9275
gen 9276
gen 9277
gen 9278
gen 9279
mp 598 9230 9280
intro 9281
+ 158 1
= 9283 17
imp 9284 89
all 9285
imp 9286 89
= 123 158
imp 9288 89
all 9289
imp 9290 89
= 138 156
imp 9292 89
all 9293
imp 9294 89
= 157 5
imp 9296 89
all 9297
imp 9298 89
imp 9299 3271
imp 9295 9300
= 1629 17
imp 9302 89
all 9303
imp 9304 89
imp 118 8721
imp 9305 9306
all 9307
spec 135 17 1459
spec 9308 70 9309
spec 9301 5 9310
= 138 453
imp 9312 89
all 9313
imp 9314 89
imp 233 9315
spec 566 17 1459
spec 9316 1 9317
mp 233 9318 2426
mp 9291 9311 9319
imp 9013 9299
spec 120 70 1459
spec 9321 5 9322
mp 446 9323 1459
mp 9287 9320 9324
intro 9325
= 158 323
subst 9327 1 0 1459 9031
subst 9013 7276 0 9036 9328
subst 524 70 0 9329 9032
mp 279 1459 9330
intro 9331
mp 202 9326 9332
mp 127 1459 9333
intro 9334
gen 9335
mp 448 1459 9336
intro 9337
dne 9338
intro 9339
intro 9340
gen 9341
gen 9342
mp 571 9282 9343
intro 9344
* 17 51
+ 9346 1
= 9347 69
imp 9348 89
all 9349
imp 9350 89
= 25 9346
imp 9352 89
all 9353
imp 9354 89
* 122 51
= 123 9356
imp 9357 89
all 9358
imp 9359 89
+ 9356 1
= 9361 5
imp 9362 89
all 9363
imp 9364 89
imp 9365 131
imp 9360 9366
spec 8666 4333 8667
spec 9367 59 9368
= 5 4333
imp 524 131
spec 120 5 1459
spec 9371 4333 9372
= 1 9346
refl 4333
law 9375
subst 9374 4333 5 3147 9376
mp 9370 9373 9377
mp 9355 9369 9378
= 9361 158
imp 9380 89
all 9381
imp 9382 89
imp 233 9383
imp 3343 9384
= 157 453
imp 9386 89
all 9387
imp 9388 89
imp 118 9389
imp 3347 9390
all 9391
spec 3262 5 3263
spec 9392 51 9393
spec 9385 1 9394
mp 3227 9395 3282
mp 233 9396 1459
mp 9351 9379 9397
intro 9398
gen 9399
gen 9400
mp 567 9345 9401
intro 9402
= 9283 137
imp 9404 89
imp 288 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 284 9410
imp 9411 89
imp 6945 9412
imp 9413 89
imp 9414 89
all 9415
imp 5898 89
imp 263 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 311 9422
imp 9423 89
imp 307 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
spec 319 17 1459
spec 9429 5 9430
= 454 6905
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
spec 9436 1 1459
+ 122 7276
= 8023 9440
spec 551 0 1459
= 437 1
+ 158 17
= 9444 1
+ 137 9003
= 1 9446
= 9446 1
= 9446 138
refl 9440
law 9450
subst 9449 7276 0 9036 9451
subst 9448 4004 122 4010 9452
subst 9447 9440 122 9453 9451
= 157 482
imp 9455 89
imp 517 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 6969 9461
imp 9462 89
imp 7246 9463
imp 9464 89
imp 6964 4750
= 6970 482
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 288 9471
imp 9472 89
imp 6969 9473
imp 9474 89
imp 9466 9475
imp 9476 89
imp 9477 9404
imp 9465 9478
imp 703 279
= 3254 739
imp 9481 89
imp 977 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 709 9487
imp 9488 89
imp 9480 9489
imp 9490 89
imp 703 1712
= 727 739
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 517 9497
imp 9498 89
imp 709 9499
imp 9500 89
imp 9492 9501
imp 9502 89
imp 9503 519
imp 9491 9504
all 9505
= 290 947
imp 9507 89
imp 288 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 284 9513
imp 9514 89
imp 280 9515
imp 9516 89
imp 278 952
= 324 947
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 263 9523
imp 9524 89
imp 284 9525
imp 9526 89
imp 9518 9527
imp 9528 89
= 264 739
imp 9529 9530
imp 9517 9531
all 9532
all 9533
spec 547 122 1459
spec 9534 17 9535
spec 9506 1 9536
spec 9479 5 9537
mp 9414 9538 1459
mp 775 9539 1459
subst 9445 122 9440 9454 9540
+ 3104 5
= 1 9444
= 9444 42
refl 347
law 9545
subst 9544 70 3104 9022 9546
subst 9543 347 9542 9547 9546
+ 5 3104
spec 6157 3104 6158
= 437 25
refl 8023
law 9552
subst 9551 70 3104 9022 9553
subst 9443 9549 9542 9550 9554
subst 9443 9542 347 9548 9555
subst 9443 347 9440 9541 9556
mp 9441 9442 9557
intro 9558
mp 553 9439 9559
intro 9560
mp 9438 1459 9561
intro 9562
gen 9563
mp 9416 9431 9564
intro 9565
dne 9566
intro 9567
gen 9568
gen 9569
gen 9570
mp 560 9403 9571
intro 9572
imp 6964 278
= 3198 482
imp 9575 89
imp 517 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 6969 9581
imp 9582 89
imp 9574 9583
imp 9584 89
imp 9477 294
imp 9585 9586
imp 6969 9587
imp 9503 522
imp 9491 9589
imp 709 9590
all 9591
imp 9530 89
imp 263 9593
imp 9594 89
imp 9529 9595
imp 9517 9596
imp 284 9597
all 9598
all 9599
spec 541 122 1459
spec 9600 17 9601
spec 9592 5 9602
spec 9588 1 9603
mp 284 9604 7524
mp 301 9605 1459
mp 335 9606 1459
mp 265 1459 1459
intro 9608
intro 9609
mp 267 9607 9610
intro 9611
dne 9612
mp 265 1459 9613
intro 9614
+ 289 5
= 9616 1
= 9616 13
= 289 3104
refl 69
law 9620
subst 9619 17 0 1459 9621
subst 3286 686 0 7975 9622
refl 264
law 9624
subst 9618 69 0 9623 9625
subst 9617 2 1 5452 9626
subst 9617 1 122 7535 9627
mp 265 1459 9628
intro 9629
mp 3096 9615 9630
intro 9631
dne 9632
intro 9633
intro 9634
gen 9635
gen 9636
gen 9637
gen 9638
mp 548 9573 9639
intro 9640
mp 298 1459 1459
intro 9642
intro 9643
mp 300 1459 9644
intro 9645
dne 9646
mp 284 9647 1459
= 9616 137
imp 9649 89
imp 6705 9650
imp 9651 89
+ 1628 1
= 9653 739
imp 9654 89
imp 977 9655
imp 9656 89
imp 3141 89
imp 8829 9658
+ 508 5
= 9660 482
imp 9661 89
imp 713 9662
imp 9663 89
+ 1628 17
= 9665 739
imp 9666 89
imp 7571 9667
imp 9668 89
imp 7331 7377
imp 9669 9670
= 481 947
imp 9672 89
all 9673
imp 9674 89
+ 1719 122
= 9676 947
imp 9677 89
imp 9675 9678
imp 9679 89
= 482 5
imp 9681 8830
imp 9682 89
imp 7352 9683
imp 9680 9684
all 9685
* 947 739
+ 9687 17
= 9688 1308
imp 9689 89
imp 7363 9690
imp 9691 89
= 739 5
imp 9693 525
imp 9694 89
imp 7374 9695
imp 9692 9696
all 9697
all 9698
spec 7401 122 7417
spec 9699 5 9700
spec 9686 1 9701
spec 9671 17 9702
mp 9664 9703 1459
mp 7310 9704 1459
mp 3141 1459 1459
intro 9706
intro 9707
mp 9659 9705 9708
intro 9709
dne 9710
subst 9657 5 17 9711 1459
intro 9712
mp 7310 9713 7433
mp 513 1459 9714
intro 9715
gen 9716
mp 7303 1459 9717
intro 9718
dne 9719
intro 9720
mp 7304 9721 7447
intro 9722
mp 6705 9723 7455
intro 9724
mp 6969 7468 1459
mp 7307 9725 9726
intro 9727
mp 291 1459 1459
intro 9729
intro 9730
mp 293 1459 9731
intro 9732
dne 9733
mp 291 9728 9734
intro 9735
mp 293 1459 4908
intro 9737
dne 9738
mp 288 9736 9739
intro 9740
mp 294 9741 1459
mp 9652 1459 9742
intro 9743
gen 9744
mp 296 9648 9745
intro 9746
dne 9747
intro 9748
intro 9749
intro 9750
gen 9751
gen 9752
gen 9753
gen 9754
mp 542 9641 9755
intro 9756
= 482 203
imp 9758 89
all 9759
spec 234 137 1459
spec 6836 137 6837
mp 6830 9762 6847
intro 7431
intro 9764
mp 512 1459 9765
intro 9766
dne 9767
mp 507 9763 9768
mp 709 9761 9769
= 137 17
imp 523 89
imp 9771 9772
imp 9773 89
= 481 6
imp 9775 89
all 9776
imp 9777 89
* 203 137
+ 9779 122
= 9780 739
imp 9781 89
imp 9778 9782
imp 9783 89
* 203 17
+ 9785 5
= 9786 739
imp 9787 89
imp 183 9788
imp 9789 89
= 123 482
imp 9791 89
all 9792
imp 9793 89
= 8 739
imp 9795 89
all 9796
imp 9797 89
imp 9798 7353
imp 1646 9799
spec 224 137 1459
spec 9800 17 9801
* 6 122
+ 9803 17
= 9804 947
+ 58 137
= 9806 947
imp 9807 3276
imp 9805 9808
imp 3044 9809
= 481 241
imp 9811 89
all 9812
imp 9813 89
* 178 5
+ 9815 122
= 9816 1308
* 178 1
+ 9818 482
= 9819 1308
imp 9820 214
imp 9817 9821
imp 9814 9822
all 9823
= 963 480
imp 9825 89
all 9826
imp 9827 89
+ 3780 137
= 9829 1305
+ 246 17
= 9831 1305
imp 9832 214
imp 9830 9833
imp 9828 9834
all 9835
all 9836
= 489 978
= 492 978
imp 9839 214
imp 9838 9840
imp 487 9841
all 9842
all 9843
all 9844
= 489 1301
= 492 1301
imp 9847 214
imp 9846 9848
imp 487 9849
all 9850
all 9851
all 9852
all 9853
spec 501 739 1459
spec 9854 1 9855
spec 9845 5 9856
spec 9837 122 9857
spec 9824 17 9858
spec 9810 137 9859
mp 183 9860 1459
mp 9787 9861 1459
mp 9781 9862 1459
mp 3252 9802 9863
= 963 178
imp 9865 89
all 9866
imp 9867 89
* 6 482
+ 9869 137
= 9870 947
+ 58 17
= 9872 947
imp 9873 9798
imp 9871 9874
imp 9868 9875
= 2865 241
imp 9877 89
all 9878
imp 9879 89
+ 9815 482
= 9881 1308
+ 9818 122
= 9883 1308
imp 9884 214
imp 9882 9885
imp 9880 9886
all 9887
= 4060 480
imp 9889 89
all 9890
imp 9891 89
+ 3780 739
= 9893 1305
imp 9894 9833
imp 9892 9895
all 9896
all 9897
spec 9845 122 9856
spec 9898 5 9899
spec 9888 137 9900
spec 9876 17 9901
mp 9778 9902 1459
mp 9781 9903 1459
mp 9787 9904 1459
mp 9794 9864 9905
mp 9771 1459 9906
+ 9779 5
= 9780 9908
= 3997 42
imp 9910 9771
= 8117 13
imp 9912 9681
all 9913
spec 46 122 1459
spec 9914 5 9915
spec 9911 9779 9916
= 9870 1
= 9804 9872
subst 1712 137 17 9906 1714
refl 9786
law 9921
subst 9919 17 137 9920 9922
= 1 9804
subst 9924 9786 739 1459 9922
subst 1710 9786 9908 9923 9925
subst 9918 739 9908 9926 1459
mp 9909 9917 9927
mp 523 9907 9928
intro 9929
intro 9930
mp 9787 1459 1459
intro 9932
intro 9933
mp 9789 1459 9934
intro 9935
dne 9936
mp 9787 9931 9937
intro 9938
mp 183 1459 1459
intro 9940
intro 9941
mp 9789 1459 9942
intro 9943
dne 9944
mp 183 9939 9945
intro 9946
+ 1048 17
= 9948 947
imp 9949 89
imp 1521 9950
imp 9951 89
subst 9952 482 203 1459 1459
mp 9790 9947 9953
intro 9954
mp 9781 1459 1459
intro 9956
intro 9957
mp 9783 1459 9958
intro 9959
dne 9960
mp 9781 9955 9961
intro 9962
mp 9778 1459 1459
intro 9964
intro 9965
mp 9783 1459 9966
intro 9967
dne 9968
mp 9778 9963 9969
intro 9970
+ 9092 137
= 9972 947
imp 9973 89
imp 2861 9974
imp 9975 89
subst 9976 482 203 1459 1459
mp 9784 9971 9977
mp 9774 1459 9978
intro 9979
gen 9980
mp 9760 9770 9981
intro 9982
dne 9983
intro 9984
intro 9985
gen 9986
gen 9987
gen 9988
gen 9989
gen 9990
gen 9991
mp 535 9757 9992
intro 9993
+ 2930 137
s 9995
+ 9996 1
= 9997 9995
imp 9998 89
all 9999
imp 10000 89
spec 191 489 1459
* 483 5
+ 10003 122
+ 10004 1
= 10005 9995
imp 10006 89
all 10007
imp 10008 89
= 9997 10004
imp 10010 89
all 10011
imp 10012 89
* 2864 122
+ 10014 482
s 10015
+ 10016 1
+ 2943 137
= 10017 10018
imp 10019 89
all 10020
imp 10021 89
+ 10018 1
= 10023 5
imp 10024 89
all 10025
imp 10026 89
= 10017 5
imp 10028 89
all 10029
imp 10030 89
imp 10027 10031
imp 10022 10032
* 4059 137
+ 10034 739
s 10035
+ 10036 1
= 10037 17
imp 10038 89
all 10039
imp 10040 89
= 10037 5
imp 10042 89
all 10043
imp 10044 89
imp 118 10045
imp 10041 10046
all 10047
s 489
spec 135 10049 1459
spec 10048 492 10050
spec 10033 489 10051
+ 2930 483
+ 10053 1
= 10054 10004
imp 10055 89
all 10056
imp 10057 89
= 9997 10053
imp 10059 89
all 10060
imp 10061 89
+ 10014 2864
= 10017 10063
imp 10064 89
all 10065
imp 10066 89
+ 10063 1
= 10068 5
imp 10069 89
all 10070
imp 10071 89
imp 10072 10031
imp 10067 10073
+ 488 480
spec 10048 10075 10050
spec 10074 492 10076
+ 2930 480
+ 10078 1
= 10079 10053
imp 10080 89
all 10081
imp 10082 89
= 9997 10078
imp 10084 89
all 10085
imp 10086 89
+ 10014 483
= 10017 10088
imp 10089 89
all 10090
imp 10091 89
+ 10088 1
= 10093 5
imp 10094 89
all 10095
imp 10096 89
imp 10097 10031
imp 10092 10098
+ 488 241
spec 10048 10100 10050
spec 10099 10075 10101
= 10049 10100
= 9996 1
imp 10104 10031
spec 120 10049 1459
spec 10105 10100 10106
= 1 10078
addS 488 122
law 10109
refl 10100
law 10111
subst 10108 10100 10049 10110 10112
mp 10103 10107 10113
mp 10087 10102 10114
= 2931 2930
imp 10116 89
all 10117
imp 10118 89
+ 10014 1
= 10120 10014
imp 10121 89
all 10122
imp 10123 89
+ 10014 5
= 10093 10125
imp 10126 89
all 10127
imp 10128 89
imp 2861 10129
imp 10124 10130
+ 10034 1
= 10132 10034
imp 10133 89
all 10134
imp 10135 89
+ 10034 17
+ 10137 1
+ 10034 5
= 10138 10139
imp 10140 89
all 10141
imp 10142 89
imp 118 10143
imp 10136 10144
all 10145
* 5154 482
+ 10147 1
= 10148 122
imp 10149 89
all 10150
imp 10151 89
+ 10147 17
+ 10153 1
= 10154 145
imp 10155 89
all 10156
imp 10157 89
imp 118 10158
imp 10152 10159
all 10160
all 10161
spec 154 488 1459
spec 10162 488 10163
spec 10146 241 10164
spec 10131 480 10165
spec 102 488 1459
mp 10119 10166 10167
mp 487 10168 1459
mp 10083 10115 10169
mp 10062 10077 10170
+ 10003 1
= 10172 10004
imp 10173 89
all 10174
imp 10175 89
= 10054 10003
imp 10177 89
all 10178
imp 10179 89
= 10068 2943
imp 10181 89
all 10182
imp 10183 89
= 2944 5
imp 10185 89
all 10186
imp 10187 89
imp 10188 10072
imp 10184 10189
+ 10034 4059
+ 10191 1
= 10192 17
imp 10193 89
all 10194
imp 10195 89
= 10192 5
imp 10197 89
all 10198
imp 10199 89
imp 118 10200
imp 10196 10201
all 10202
spec 135 10075 1459
spec 10203 491 10204
spec 10190 492 10205
* 483 178
+ 10207 1
= 10208 10003
imp 10209 89
all 10210
imp 10211 89
= 10054 10207
imp 10213 89
all 10214
imp 10215 89
* 2864 241
= 10068 10217
imp 10218 89
all 10219
imp 10220 89
+ 10217 1
= 10222 5
imp 10223 89
all 10224
imp 10225 89
imp 10226 10072
imp 10221 10227
* 480 6
spec 10203 10229 10204
spec 10228 491 10230
= 10075 10229
= 10053 1
imp 10233 10072
spec 120 10075 1459
spec 10234 10229 10235
= 1 10207
mulS 480 5
law 10238
refl 10229
law 10240
subst 10237 10229 10075 10239 10241
mp 10232 10236 10242
mp 10216 10231 10243
= 963 483
imp 10245 89
all 10246
imp 10247 89
= 2865 2864
imp 10249 89
all 10250
imp 10251 89
* 2864 5
= 10222 10253
imp 10254 89
all 10255
imp 10256 89
imp 1521 10257
imp 10252 10258
= 4060 4059
imp 10260 89
all 10261
imp 10262 89
* 4059 5
= 4066 10264
imp 10265 89
all 10266
imp 10267 89
imp 118 10268
imp 10263 10269
all 10270
= 5155 122
imp 10272 89
all 10273
imp 10274 89
* 5154 17
+ 10276 1
= 10277 158
imp 10278 89
all 10279
imp 10280 89
imp 118 10281
imp 10275 10282
all 10283
all 10284
spec 167 480 1459
spec 10285 480 10286
spec 10271 6 10287
spec 10259 1 10288
spec 102 480 1459
mp 10248 10289 10290
mp 196 10291 1459
mp 10212 10244 10292
mp 10180 10206 10293
= 492 492
spec 10174 17 1459
refl 492
law 10297
mp 10295 10296 10298
intro 10299
mp 10176 10294 10300
mp 10058 10171 10301
mp 10013 10052 10302
= 492 489
= 10004 1
imp 10305 10027
spec 120 492 1459
spec 10306 489 10307
= 1 9995
refl 489
law 10310
subst 10309 489 482 1459 10311
subst 10305 482 489 10312 1459
mp 10304 10308 10313
mp 10009 10303 10314
mp 10001 10002 10315
intro 10316
mp 196 10317 4472
intro 10318
dne 10319
intro 10320
intro 10321
intro 10322
gen 10323
gen 10324
gen 10325
gen 10326
gen 10327
gen 10328
mp 502 9994 10329
intro 10330
imp 3557 2821
spec 216 5 1459
spec 10332 1 10333
mp 210 10334 1459
mp 214 4594 10335
spec 9371 1 9372
subst 366 1 5 1459 2229
mp 114 10337 10338
mp 118 1459 10339
intro 10340
mp 1073 10336 10341
intro 10342
gen 10343
gen 10344
mp 479 10331 10345
intro 10346
= 654 8558
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
= 6739 7598
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
spec 10359 1 1459
= 456 454
spec 10349 5 1459
+ 137 3253
= 1 10365
refl 454
law 10367
subst 10366 454 456 1459 10368
mp 10363 10364 10369
intro 10370
mp 10351 10362 10371
intro 10372
mp 10361 1459 10373
intro 10374
gen 10375
mp 459 1459 10376
intro 10377
dne 10378
mp 10354 1459 10379
intro 10380
gen 10381
mp 462 1459 10382
intro 10383
dne 10384
intro 10385
gen 10386
gen 10387
gen 10388
mp 476 10347 10389
intro 10390
= 455 122
imp 10392 89
all 10393
imp 10394 89
+ 122 156
= 455 10396
imp 10397 89
all 10398
imp 10399 89
= 455 156
imp 10401 89
all 10402
imp 10403 89
= 576 5716
imp 10405 89
all 10406
imp 10407 89
= 576 137
imp 10409 89
all 10410
imp 10411 89
imp 10408 10412
imp 8755 10413
= 742 18
imp 10415 89
all 10416
imp 10417 89
= 742 17
imp 10419 89
all 10420
imp 10421 89
imp 10418 10422
imp 8796 10423
all 10424
spec 435 122 1459
spec 10425 17 10426
spec 10414 158 10427
= 158 158
spec 10402 5 1459
refl 158
law 10431
mp 10429 10430 10432
intro 10433
mp 10404 10428 10434
= 323 437
spec 10398 1 1459
= 453 1
= 1 10396
refl 437
law 10440
subst 10439 437 438 1459 10441
+ 0 453
= 1 10443
= 10443 1
+ 0 1048
spec 3 1048 1459
= 10443 2
spec 3828 1 3829
refl 438
law 10450
subst 10448 323 1048 10449 10451
subst 10445 10446 1048 10447 10452
subst 10444 438 1048 10453 10451
subst 10438 1048 438 10454 10449
subst 10438 438 437 10442 10455
mp 10436 10437 10456
intro 10457
mp 10400 10435 10458
mp 10395 1459 10459
intro 10460
gen 10461
mp 441 1459 10462
intro 10463
dne 10464
mp 418 1459 10465
intro 10466
gen 10467
mp 444 1459 10468
intro 10469
dne 10470
intro 10471
gen 10472
gen 10473
mp 452 10391 10474
intro 10475
= 323 8587
imp 10477 89
all 10478
imp 10479 89
= 455 18
imp 10481 89
all 10482
imp 10483 89
imp 10484 7190
imp 4510 10485
= 576 17
imp 10487 89
all 10488
imp 10489 89
= 576 18
imp 10491 89
all 10492
imp 10493 89
imp 10494 8755
imp 10490 10495
all 10496
spec 430 17 1459
spec 10497 1 10498
spec 10486 5 10499
mp 426 10500 1459
spec 6157 1 6158
subst 7190 8 13 10502 1459
mp 10480 10501 10503
intro 10504
intro 10505
gen 10506
gen 10507
gen 10508
mp 436 10476 10509
intro 10510
= 455 607
imp 10512 89
all 10513
+ 8923 1
= 10515 137
imp 10516 89
all 10517
imp 10518 89
spec 97 137 1459
subst 8796 0 17 3133 10520
intro 10521
= 123 0
imp 10523 89
all 10524
imp 10525 89
spec 413 17 1459
+ 0 137
= 8673 10528
imp 10529 89
all 10530
imp 10531 89
+ 0 5
= 9125 10533
imp 10534 89
all 10535
imp 10536 89
= 138 0
imp 10538 89
all 10539
imp 10540 89
imp 10537 10541
+ 5725 1
= 10543 18
imp 10544 89
all 10545
imp 10546 89
imp 10547 9305
all 10548
spec 176 17 1459
spec 10549 0 10550
spec 10542 122 10551
= 10515 10528
imp 10553 89
all 10554
imp 10555 89
= 8673 8923
imp 10557 89
all 10558
imp 10559 89
+ 482 137
= 8687 10561
imp 10562 89
all 10563
imp 10564 89
+ 10561 1
= 10566 5
imp 10567 89
all 10568
imp 10569 89
imp 10570 8699
imp 10565 10571
+ 0 122
spec 8714 607 8715
spec 10572 10573 10574
= 575 607
= 8672 1
imp 10577 8699
spec 120 575 1459
spec 10578 607 10579
= 1 8923
spec 3998 17 3999
refl 607
law 10583
subst 10581 607 575 10582 10584
mp 10576 10580 10585
mp 10560 10575 10586
= 138 10528
imp 10588 89
all 10589
imp 10590 89
= 10566 482
imp 10592 89
all 10593
imp 10594 89
imp 8721 10570
imp 10595 10596
+ 739 482
+ 10598 1
= 10599 17
imp 10600 89
all 10601
imp 10602 89
= 10599 5
imp 10604 89
all 10605
imp 10606 89
imp 118 10607
imp 10603 10608
all 10609
spec 135 607 1459
spec 10610 122 10611
spec 10597 10573 10612
mp 10519 10613 1459
= 122 10573
imp 7332 8721
spec 120 122 1459
spec 10616 10573 10617
= 1 10528
spec 3 122 1459
refl 10573
law 10621
subst 10619 10573 122 10620 10622
mp 10615 10618 10623
mp 10591 10614 10624
mp 10556 10587 10625
mp 10532 10552 10626
mp 10526 10527 10627
mp 278 10522 10628
intro 10629
= 7327 137
imp 10631 89
all 10632
imp 10633 89
= 10515 573
imp 10635 89
all 10636
imp 10637 89
= 10566 3365
imp 10639 89
all 10640
imp 10641 89
= 3366 5
imp 10643 89
all 10644
imp 10645 89
imp 10646 10570
imp 10642 10647
spec 10610 455 10611
spec 10648 122 10649
= 607 455
= 8923 1
imp 10652 10570
spec 120 607 1459
spec 10653 455 10654
= 1 573
refl 455
law 10657
subst 10656 455 607 1459 10658
mp 10651 10655 10659
mp 10638 10650 10660
= 3254 137
imp 10662 89
all 10663
imp 10664 89
= 7327 3253
imp 10666 89
all 10667
imp 10668 89
= 3366 7342
imp 10670 89
all 10671
imp 10672 89
+ 7342 1
= 10674 5
imp 10675 89
all 10676
imp 10677 89
imp 10678 10646
imp 10673 10679
+ 8079 1
= 10681 17
imp 10682 89
all 10683
imp 10684 89
= 10681 5
imp 10686 89
all 10687
imp 10688 89
imp 118 10689
imp 10685 10690
all 10691
spec 135 455 1459
spec 10692 453 10693
spec 10680 122 10694
= 1642 739
imp 10696 89
all 10697
imp 10698 89
= 3366 740
imp 10700 89
all 10701
imp 10702 89
imp 118 10703
imp 10699 10704
= 5360 947
imp 10706 89
all 10707
imp 10708 89
+ 8086 1
= 10710 1647
imp 10711 89
all 10712
imp 10713 89
imp 118 10714
imp 10709 10715
all 10716
= 5384 122
imp 10718 89
all 10719
imp 10720 89
+ 8083 1
= 10722 158
imp 10723 89
all 10724
imp 10725 89
imp 118 10726
imp 10721 10727
all 10728
all 10729
spec 167 137 1459
spec 10730 137 10731
spec 10717 1 10732
spec 10705 5 10733
mp 1633 10734 1734
mp 214 10735 10335
mp 10669 10695 10736
= 453 122
= 3253 1
imp 10739 10678
spec 120 453 1459
spec 10740 122 10741
mp 10738 10742 1459
mp 10665 10737 10743
mp 10634 10661 10744
mp 10519 10630 10745
mp 4514 1459 10746
intro 10747
= 742 137
imp 10749 89
all 10750
imp 10751 89
spec 10750 1 1459
= 8558 8923
+ 1 740
= 10755 3997
= 740 137
imp 10756 10757
+ 1 8086
= 10759 13
= 8086 5
imp 10760 10761
all 10762
spec 46 576 1459
spec 10763 122 10764
spec 10758 137 10765
= 741 1
+ 3253 576
+ 7342 740
= 10769 1
* 482 25
* 739 145
= 10772 1
= 10772 742
refl 10771
law 10775
subst 10774 25 5 1459 10776
subst 10773 573 8923 1459 10777
= 1 10772
* 739 123
+ 7342 742
= 10780 10781
* 947 8
+ 1647 7102
= 10783 10784
all 10785
spec 74 482 1459
spec 10786 17 10787
spec 10782 1 10788
subst 10779 10771 10768 10789 10776
subst 10770 10771 8923 10778 10790
= 741 10755
= 1 7342
refl 3253
law 10794
subst 10793 3253 137 1459 10795
refl 8558
law 10797
subst 10792 137 3253 10796 10798
subst 10767 10768 8923 10791 10799
mp 10754 10766 10800
mp 4511 10753 10801
intro 10802
mp 10752 1459 10803
intro 10804
gen 10805
mp 117 1459 10806
intro 10807
dne 10808
mp 4514 1459 10809
intro 10810
mp 210 10748 10811
intro 10812
dne 10813
mp 4514 1459 10814
intro 10815
gen 10816
mp 10514 1459 10817
intro 10818
dne 10819
mp 4510 1459 10820
intro 10821
gen 10822
mp 417 1459 10823
intro 10824
dne 10825
intro 10826
intro 10827
gen 10828
gen 10829
gen 10830
mp 431 10511 10831
intro 10832
spec 224 1 1459
spec 223 0 10834
mp 412 10835 1459
mp 107 10836 1529
intro 10837
gen 10838
mp 414 10833 10839
intro 10840
spec 6465 1 1459
subst 341 5 394 1459 4103
= 6245 1
= 6248 1
+ 1 55
= 6251 8
refl 10846
law 10848
subst 10847 55 1 3677 10849
= 6248 4362
refl 2696
law 10852
subst 10851 55 1 3677 10853
subst 10845 10846 394 10850 10854
spec 2697 1 2703
subst 10844 2696 394 10855 10856
= 854 64
subst 10858 364 2603 2616 6410
subst 6342 2695 394 10857 10859
subst 6342 394 5 10843 10860
mp 399 10842 10861
intro 10862
mp 6467 1459 10863
intro 10864
gen 10865
mp 397 1459 10866
intro 10867
dne 10868
intro 10869
mp 403 1459 10870
spec 5954 1 1459
subst 6408 376 5 1459 6410
subst 524 376 394 10860 10873
mp 395 10872 10874
intro 10875
mp 5956 1459 10876
intro 10877
gen 10878
mp 401 1459 10879
intro 10880
dne 10881
intro 10882
mp 404 10871 10883
intro 10884
gen 10885
mp 408 10841 10886
intro 10887
spec 223 51 10834
spec 227 1 1459
spec 226 51 10890
mp 385 1459 1459
intro 10892
intro 10893
mp 387 1459 10894
intro 10895
dne 10896
spec 239 51 1459
mp 371 10897 10898
mp 375 1459 1459
intro 10900
intro 10901
mp 383 10899 10902
intro 10903
dne 10904
mp 375 10891 10905
mp 2575 10889 10906
mp 233 10907 2426
intro 10908
intro 10909
gen 10910
gen 10911
mp 393 10888 10912
intro 10913
= 264 137
imp 10915 89
imp 263 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 233 10924
spec 276 5 1459
spec 10925 1 10926
mp 233 10927 2426
imp 335 89
all 10929
imp 10930 89
imp 9477 89
all 10932
imp 10933 89
spec 10932 1 1459
imp 294 9477
imp 522 9503
all 10937
imp 9595 9529
all 10939
all 10940
spec 339 122 1459
spec 10941 17 10942
spec 10938 5 10943
spec 10936 1 10944
mp 268 10945 1459
mp 335 10935 10946
intro 10947
mp 10934 1459 10948
intro 10949
gen 10950
mp 270 1459 10951
intro 10952
dne 10953
mp 10931 1459 10954
intro 10955
gen 10956
mp 273 10928 10957
intro 10958
dne 10959
mp 361 1459 10960
intro 10961
= 5 5
imp 201 10963
+ 59 17
= 10965 17
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 196 10970
imp 10971 89
imp 233 10972
imp 10973 89
imp 10964 10974
imp 10975 89
spec 359 5 1459
intro 4103
mp 10964 1459 10978
spec 3116 1 3117
mp 233 10980 1459
mp 1701 10981 2314
intro 10982
dne 10983
intro 10984
mp 10973 10979 10985
intro 10986
mp 10976 10977 10987
intro 10988
mp 361 1459 10989
intro 10990
mp 202 10962 10991
intro 10992
dne 10993
gen 10994
gen 10995
mp 363 10914 10996
intro 10997
= 229 178
imp 10999 89
all 11000
imp 11001 89
imp 196 233
imp 11002 11003
spec 3123 203 3124
spec 11004 17 11005
spec 6843 1 6844
mp 107 11007 1529
mp 239 11006 11008
mp 263 1459 1459
intro 11010
intro 11011
mp 267 1459 11012
intro 11013
dne 11014
mp 263 11009 11015
mp 284 3118 11016
mp 3115 11017 3133
intro 11018
dne 11019
intro 11020
mp 322 1459 11021
mp 263 1459 11015
spec 326 5 1459
mp 267 1459 9610
intro 11025
dne 11026
mp 265 11024 11027
intro 11028
mp 328 11023 11029
intro 11030
intro 11031
mp 332 11022 11032
intro 11033
intro 11034
gen 11035
gen 11036
gen 11037
gen 11038
mp 340 10998 11039
intro 11040
imp 9416 89
imp 522 89
all 11043
imp 11044 89
imp 6969 11045
imp 11046 89
imp 6965 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
spec 11050 5 1459
imp 294 9585
imp 522 9491
all 11055
imp 9595 9517
all 11057
all 11058
spec 305 122 1459
spec 11059 17 11060
spec 11056 5 11061
spec 11054 1 11062
mp 268 11063 1459
mp 301 11053 11064
intro 11065
mp 11052 1459 11066
intro 11067
gen 11068
mp 270 1459 11069
intro 11070
dne 11071
mp 11042 1459 11072
intro 11073
gen 11074
mp 273 10928 11075
intro 11076
dne 11077
mp 318 1459 11078
intro 11079
imp 201 7219
+ 7272 1
= 11082 17
imp 11083 89
imp 346 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 233 11089
imp 11090 89
imp 11081 11091
imp 11092 89
spec 316 0 1459
mp 11081 1459 7269
mp 11090 11095 10985
intro 11096
mp 11093 11094 11097
intro 11098
mp 318 1459 11099
intro 11100
mp 202 11080 11101
intro 11102
dne 11103
gen 11104
gen 11105
mp 320 11041 11106
intro 11107
mp 280 1459 11021
spec 295 1 1459
mp 268 11110 1459
intro 11111
intro 11112
mp 298 11109 11113
intro 11114
intro 11115
gen 11116
gen 11117
gen 11118
gen 11119
mp 306 11108 11120
intro 11121
spec 234 1 1459
mp 233 11123 1459
imp 9410 89
all 11125
imp 11126 89
imp 9422 89
all 11128
imp 11129 89
subst 341 5 203 1459 4103
+ 9818 5
= 11132 137
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 1489 11137
imp 11138 89
imp 11139 89
all 11140
spec 258 1 1459
spec 257 17 11142
= 7 480
imp 11144 89
all 11145
imp 11146 89
+ 3780 1
= 11148 482
imp 11149 89
imp 11147 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
= 7 483
imp 11159 89
all 11160
imp 11161 89
+ 488 1
= 11163 739
imp 11164 89
imp 11162 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
spec 11171 1 1459
imp 2372 11134
imp 11175 89
spec 11153 5 1459
mp 2372 1459 1459
mp 11133 11178 1459
intro 11179
mp 11176 11177 11180
intro 11181
mp 11155 11174 11182
intro 11183
mp 11173 1459 11184
intro 11185
gen 11186
mp 11135 1459 11187
intro 11188
dne 11189
intro 11190
mp 11136 1459 1459
intro 11192
intro 11193
mp 11138 1459 11194
intro 11195
dne 11196
mp 11136 11191 11197
intro 11198
mp 1489 1459 1459
intro 11200
intro 11201
mp 11138 1459 11202
intro 11203
dne 11204
mp 1489 11199 11205
intro 11206
mp 11139 11207 1459
mp 11158 1459 11208
intro 11209
gen 11210
mp 11141 11143 11211
intro 11212
dne 11213
subst 11130 203 5 11131 11214
mp 11127 1459 11215
intro 11216
gen 11217
mp 206 11124 11218
intro 11219
dne 11220
intro 11221
gen 11222
gen 11223
mp 277 11122 11224
intro 11225
= 247 178
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 245 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 257 11236
all 11237
= 11132 0
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 1489 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
ind 257
+ 58 0
= 11250 0
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 239 11255
imp 11256 89
spec 11246 0 1459
spec 239 1 1459
mp 239 1459 11259
* 203 0
+ 11261 0
= 11262 0
spec 11252 0 1459
* 6 0
+ 11265 0
= 11266 1
mul0 203
law 11268
add0 11261
law 11270
subst 11267 11261 0 11269 11271
mp 11263 11264 11272
intro 11273
mp 11254 11260 11274
intro 11275
mp 11257 11258 11276
intro 11277
mp 11248 11249 11278
+ 491 5
= 11280 241
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11147 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
mp 251 1459 1459
intro 11291
intro 11292
mp 253 1459 11293
intro 11294
dne 11295
* 483 1
+ 11297 5
= 11298 480
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11162 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
= 6 241
imp 11309 89
= 4141 480
imp 11311 89
all 11312
imp 11313 89
+ 491 178
= 11315 241
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 11314 11320
imp 11321 89
spec 11306 6 1459
= 179 480
imp 11324 89
all 11325
imp 11326 89
imp 6156 89
imp 11328 4238
imp 1521 11329
spec 220 6 1459
spec 11330 241 11331
mp 11327 11332 1459
mp 11310 11333 1459
mp 11314 1459 11334
+ 246 6
= 11336 178
spec 11317 1 1459
+ 488 178
= 11339 1
s 247
+ 488 17
s 11342
= 11343 203
refl 11341
law 11345
subst 11344 247 17 1459 11346
addS 246 5
law 11348
subst 11340 11341 178 11347 11349
mp 11337 11338 11350
intro 11351
mp 11319 11335 11352
intro 11353
mp 11322 11323 11354
intro 11355
mp 11308 1459 11356
intro 11357
+ 491 0
= 11359 241
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 6834 11364
imp 11365 89
spec 11306 0 1459
spec 239 122 1459
mp 6834 1459 11368
* 241 203
+ 11370 0
= 11371 178
spec 11361 203 1459
+ 10229 0
= 11374 1
+ 246 241
= 10075 1
+ 64 1
+ 64 178
= 11378 11379
= 1 480
= 1 178
refl 6
law 11383
subst 11382 6 241 1459 11384
refl 241
law 11386
subst 11381 241 6 11385 11387
+ 58 6
refl 11389
law 11390
subst 11380 6 241 11388 11391
subst 11377 11336 178 11350 11392
mulS 241 1
law 11394
add0 11370
law 11396
subst 11375 11370 11376 11395 11397
subst 11375 11376 178 11393 11398
mp 11372 11373 11399
intro 11400
mp 11363 11369 11401
intro 11402
mp 11366 11367 11403
intro 11404
mp 11308 1459 11405
intro 11406
mp 11310 11358 11407
intro 11408
dne 11409
mp 11308 1459 11410
intro 11411
gen 11412
mp 250 11296 11413
intro 11414
dne 11415
intro 11416
mp 245 1459 1459
intro 11418
intro 11419
mp 253 1459 11420
intro 11421
dne 11422
mp 245 11417 11423
mp 11290 1459 11424
intro 11425
gen 11426
mp 256 1459 11427
intro 11428
dne 11429
intro 11430
gen 11431
mp 11238 11279 11432
gen 11433
mp 259 11226 11434
intro 11435
gen 11008
mp 240 11436 11437
intro 11438
spec 208 1 1459
mp 202 11440 10983
intro 11441
gen 11442
mp 235 11439 11443
intro 11444
+ 6160 1
= 11446 3658
imp 11447 89
all 11448
imp 11449 89
= 9125 18
imp 11451 89
all 11452
imp 11453 89
imp 11454 8663
all 11455
spec 176 5 1459
spec 11456 1 11457
spec 174 51 11458
= 179 3658
imp 11460 89
all 11461
imp 11462 89
= 11446 178
imp 11464 89
all 11465
imp 11466 89
+ 3996 1
= 11468 241
imp 11469 89
all 11470
imp 11471 89
= 11468 5
imp 11473 89
all 11474
imp 11475 89
imp 1521 11476
imp 11472 11477
+ 4001 1
= 11479 17
imp 11480 89
all 11481
imp 11482 89
= 11479 5
imp 11484 89
all 11485
imp 11486 89
imp 118 11487
imp 11483 11488
all 11489
spec 135 3658 1459
spec 11490 6 11491
spec 11478 2735 11492
= 3658 6
imp 6162 11476
spec 120 3658 1459
spec 11495 6 11496
subst 11382 6 2647 6177 11384
subst 6162 2647 6 11498 6159
mp 11494 11497 11499
mp 11467 11493 11500
= 7 3658
imp 11502 89
all 11503
imp 11504 89
spec 3046 2735 3051
mp 183 11506 1459
= 203 2735
spec 3651 2735 3652
subst 3659 2735 229 3657 3674
subst 3650 229 2735 11510 3684
mp 11508 11509 11511
mp 11505 11507 11512
mp 11463 11501 11513
mp 11450 11459 11514
intro 11515
gen 11516
gen 11517
mp 228 11445 11518
intro 11519
spec 3049 1 3050
spec 1523 5 11521
imp 525 1521
imp 131 11523
spec 220 5 1459
spec 11524 1 11525
mp 118 11526 1459
mp 197 11527 1459
mp 196 11522 11528
mp 214 11529 1459
mp 3564 3565 11530
intro 11531
dne 11532
intro 11533
intro 11534
gen 11535
gen 11536
mp 225 11520 11537
intro 11538
mp 202 11440 1459
spec 881 1 1459
+ 480 5
= 11542 1
= 1 143
refl 145
law 11545
subst 11544 145 17 1459 11546
subst 321 17 145 11547 3132
= 11542 138
+ 51 8171
+ 122 203
+ 137 6
= 1 11552
= 11552 1
+ 122 229
+ 137 2647
= 11556 1
+ 51 123
+ 51 5716
= 11559 229
spec 3998 1 3999
refl 11558
law 11562
subst 11560 123 8171 11561 11563
+ 137 229
+ 51 138
= 11565 11566
+ 482 8
+ 5 1629
= 11568 11569
all 11570
spec 34 122 1459
spec 11571 51 11572
spec 11567 1 11573
subst 11557 11558 11550 11564 11574
= 11552 138
refl 11551
law 11577
subst 11576 203 229 3684 11578
subst 11554 11555 11550 11575 11579
subst 11553 11551 11550 11580 11578
+ 3967 1
+ 3969 5
= 11583 1
+ 3969 1
= 11585 11566
spec 2651 122 2652
spec 11586 1 11587
subst 11584 11558 11550 11564 11588
= 11542 13
refl 503
law 11591
subst 11590 241 3967 4020 11592
subst 11543 11582 11550 11589 11593
subst 11543 11550 11551 11581 11594
subst 11549 203 5 11131 11595
subst 11543 145 17 11548 11596
mp 1514 11541 11597
intro 11598
mp 883 1459 11599
intro 11600
gen 11601
mp 206 11540 11602
intro 11603
dne 11604
mp 1517 1459 11605
intro 11606
= 122 123
subst 11608 0 1 2314 8842
subst 8829 25 5 1459 11609
mp 37 1459 11610
intro 11611
dne 11612
mp 1517 1459 11613
intro 11614
mp 202 11607 11615
intro 11616
dne 11617
mp 1517 1459 11618
intro 11619
gen 11620
mp 117 1459 11621
intro 11622
dne 11623
intro 11624
intro 11625
gen 11626
gen 11627
mp 221 11539 11628
intro 11629
= 8 178
imp 11631 89
all 11632
imp 11633 89
imp 1128 11634
all 11635
imp 216 11636
all 11637
imp 107 89
imp 11639 412
all 11640
ind 216
mp 107 1459 1529
intro 11643
dne 11644
intro 11645
gen 11646
mp 11641 11642 11647
= 25 241
imp 11649 89
all 11650
imp 11651 89
= 8 480
imp 11653 89
all 11654
imp 11655 89
spec 185 1 1459
spec 184 17 11657
spec 3277 1 1459
imp 3271 9778
spec 185 17 1459
spec 11660 1 11661
mp 131 11662 1459
subst 2919 203 5 11131 11663
mp 1517 1459 11664
intro 11665
mp 3557 11659 11666
mp 2821 11658 11667
subst 11656 203 5 11131 11668
mp 11652 1459 11669
intro 11670
gen 11671
mp 206 11540 11672
intro 11673
dne 11674
mp 11634 1459 11675
intro 11676
spec 107 6 1459
subst 4243 0 1 2314 11678
mp 11634 1459 11679
intro 11680
mp 202 11677 11681
intro 11682
dne 11683
intro 11684
gen 11685
intro 11686
gen 11687
mp 11638 11648 11688
mp 217 11630 11689
intro 11690
= 203 0
imp 11692 89
= 6 203
imp 11694 89
all 11695
imp 11696 89
imp 11693 11697
imp 208 11698
all 11699
imp 7219 89
= 0 203
imp 11702 89
all 11703
imp 11704 89
imp 11701 11705
ind 208
mp 7219 1459 1728
intro 11708
dne 11709
intro 11710
mp 11706 11707 11711
= 203 203
spec 11695 1 1459
refl 203
law 11715
mp 11713 11714 11716
intro 11717
intro 11718
intro 11719
gen 11720
mp 11700 11712 11721
mp 209 11691 11722
intro 11723
mp 196 11522 1459
spec 120 1 1459
spec 119 5 11726
mp 366 11727 7946
mp 214 11725 11728
mp 3564 3565 11729
intro 11730
intro 11731
gen 11732
gen 11733
mp 200 11724 11734
intro 11735
nz 1
law 11737
+ 5 203
= 11739 3662
+ 1 6
= 11741 2623
= 6 0
imp 11742 11743
+ 1 178
= 11745 13
= 178 5
imp 11746 11747
all 11748
spec 46 203 1459
spec 11749 0 11750
spec 11744 5 11751
+ 17 6
= 11753 1
+ 178 5
= 11755 1
subst 11756 5 3662 8935 1459
+ 51 13
= 1 11755
+ 6089 5
= 11760 1
+ 51 18
= 11762 229
refl 2649
law 11764
subst 11763 8 13 10502 11765
spec 6114 1 6115
subst 11761 2649 11758 11766 11767
= 11755 13
refl 7
law 11770
subst 11769 6 2647 6177 11771
subst 11756 2648 11758 11768 11772
subst 11759 7 11758 11773 11771
+ 5 229
+ 17 2647
= 11776 1
spec 6102 1 6108
subst 11777 2649 11758 11766 11778
= 11753 25
refl 11739
law 11781
subst 11780 203 229 3684 11782
subst 11754 11775 11758 11779 11783
subst 11754 11758 7 11774 11784
subst 11754 7 3662 11757 11785
mp 11740 11752 11786
mp 11692 11738 11787
mp 89 1459 11788
intro 11789
gen 11790
mp 189 1459 11791
intro 11792
dne 11793
intro 11794
gen 11795
mp 192 11736 11796
intro 11797
spec 3042 1 1459
= 5696 203
subst 341 5 25 8815 4103
= 5696 1
+ 51 42
s 25
= 1 5697
= 5697 1
+ 42 51
+ 634 51
= 11808 1
+ 1 6089
= 11775 2649
spec 34 1 1459
spec 33 51 11812
spec 11811 17 11813
+ 1 6160
+ 5 3996
= 11816 8
spec 8172 51 8173
refl 11815
law 11819
subst 11817 6160 6089 11818 11820
= 8607 6104
spec 23 1 1459
spec 22 17 11823
spec 11822 51 11824
subst 11809 11815 11810 11821 11825
subst 11809 11810 11803 11814 11826
s 42
= 1 11808
+ 42 0
s 11830
+ 634 0
s 11832
= 11833 203
add0 42
law 11835
refl 11831
law 11837
subst 11834 11830 42 11836 11838
addS 42 0
law 11840
subst 11809 11831 11828 11839 11841
refl 11807
law 11843
subst 11829 11807 11828 11842 11844
= 5697 203
refl 11804
law 11847
subst 11846 25 42 8174 11848
subst 11806 11828 11807 11845 11849
subst 11806 11807 11803 11827 11850
subst 11805 11804 11803 11851 11848
+ 3967 5
= 11853 1
+ 51 145
= 11855 229
refl 6101
law 11857
subst 11856 25 42 8174 11858
= 11582 11558
spec 2651 17 2652
spec 11860 1 11861
subst 11854 6101 11803 11859 11862
= 5696 13
= 241 1
= 1 3996
= 3996 1
= 4005 203
refl 6164
law 11869
subst 11868 6163 17 7966 11870
addS 17 0
law 11872
subst 11867 6164 178 11871 11873
refl 6160
law 11875
subst 11866 6160 178 11874 11876
subst 11865 6160 6089 11818 11877
refl 179
law 11879
subst 11864 178 6089 11878 11880
subst 11802 6113 11803 11863 11881
subst 11802 11803 11804 11852 11882
subst 11800 25 5 11801 11883
mp 180 11799 11884
intro 11885
mp 3044 1459 11886
intro 11887
gen 11888
mp 117 1459 11889
intro 11890
dne 11891
intro 11892
gen 11893
gen 11894
mp 186 11798 11895
intro 11896
spec 140 1 1459
+ 123 5
= 11899 18
= 9125 123
= 5716 122
imp 11901 11902
= 8729 8
= 8728 5
imp 11904 11905
all 11906
spec 40 123 1459
spec 11907 17 11908
spec 11903 5 11909
+ 5716 17
= 11911 1
+ 1 634
+ 143 5
= 1 11914
= 11914 1
+ 572 5
= 11917 1
+ 5 8171
spec 6106 1 6107
spec 32 122 11920
+ 17 5716
= 11922 25
refl 6104
law 11924
subst 11923 123 8171 11561 11925
+ 17 138
= 8616 11927
spec 6209 122 6210
spec 11928 1 11929
subst 11918 6104 11919 11926 11930
subst 11918 11919 11913 11921 11931
= 11914 13
refl 169
law 11934
subst 11933 145 634 8461 11935
subst 11916 8607 11913 11932 11936
subst 11915 169 11913 11937 11935
+ 8171 5
+ 8512 17
= 11940 1
+ 1 145
+ 5 143
= 11943 8
refl 11942
law 11945
subst 11944 145 634 8461 11946
+ 8512 1
= 11948 9108
spec 22 122 11823
spec 11949 5 11950
subst 11941 11942 11913 11947 11951
= 11911 42
refl 11899
law 11954
subst 11953 123 8171 11561 11955
subst 11912 11939 11913 11952 11956
subst 11912 11913 169 11938 11957
subst 11912 169 18 1459 11958
mp 11900 11910 11959
mp 124 11898 11960
intro 11961
mp 142 1459 11962
intro 11963
gen 11964
mp 172 1459 11965
intro 11966
dne 11967
intro 11968
gen 11969
gen 11970
gen 11971
mp 177 11897 11972
intro 11973
= 3908 156
imp 11975 89
all 11976
imp 11977 89
= 3920 3747
imp 11979 89
all 11980
imp 11981 89
+ 3815 455
+ 3747 11983
= 11984 156
spec 11980 11983 1459
+ 3820 64
+ 3766 11987
= 11988 1048
= 1 8737
refl 5725
law 11991
subst 11990 5725 137 1459 11992
subst 1712 137 5725 11993 1714
* 8737 5
+ 3820 11995
+ 3766 11996
* 8737 1
= 11997 11998
= 1 5716
refl 123
law 12001
subst 12000 123 17 1459 12002
subst 321 17 123 12003 3132
= 11997 1
* 122 482
+ 3815 12006
+ 9092 12007
+ 64 12008
* 5725 123
* 8737 5716
= 1 12011
= 12011 1
* 8519 8171
+ 17 739
* 12015 8512
= 12016 1
+ 64 3815
+ 9092 12006
+ 12018 12019
+ 3101 3820
+ 9098 4956
+ 12021 12022
= 12023 1
+ 3815 12019
+ 64 12025
+ 3820 12022
+ 3101 12027
+ 3101 1
= 12028 12029
+ 3820 9103
+ 9098 3821
= 12031 12032
+ 12006 8
+ 12006 1
+ 5 12035
= 12034 12036
all 12037
spec 34 3815 1459
spec 12038 9092 12039
spec 12033 12006 12040
refl 12026
law 12042
subst 12030 12025 12008 12041 12043
+ 12021 1
+ 3101 3821
= 12045 12046
* 17 122
+ 12048 5
+ 12049 1
+ 12048 8
= 12050 12051
all 12052
spec 23 64 1459
spec 12053 3815 12054
spec 12047 12019 12055
subst 12024 12026 12009 12044 12056
* 5 8171
* 482 8171
+ 12058 12059
* 17 8512
* 739 8512
+ 12061 12062
= 12063 1
+ 12018 12059
+ 12021 12062
= 12066 12045
= 12062 1
+ 576 3747
+ 740 3766
= 12070 1
+ 9092 3747
+ 9098 3766
= 12073 9103
spec 9135 122 9136
refl 12072
law 12076
subst 12074 3747 12006 12075 12077
+ 1 3766
= 12070 12079
refl 12069
law 12081
subst 12080 576 9092 9137 12082
subst 12071 12072 12019 12078 12083
* 739 8
+ 740 742
= 12085 12086
spec 10786 1 10787
spec 12087 122 12088
subst 12068 12069 12019 12084 12089
refl 12065
law 12091
subst 12067 12059 12019 12090 12092
+ 1 12062
= 12063 12094
= 12061 1
+ 59 3815
+ 69 3820
= 12098 3822
refl 12097
law 12100
subst 12099 59 64 3107 12101
* 122 8
+ 158 323
= 12103 12104
all 12105
spec 74 5 1459
spec 12106 1 12107
spec 72 122 12108
subst 12096 12097 12018 12102 12109
refl 12060
law 12111
subst 12095 12058 12018 12110 12112
subst 12064 12065 12020 12093 12113
* 12015 1
+ 70 742
= 12115 12116
* 145 1
+ 323 59
= 12118 12119
all 12120
spec 80 5 1459
spec 12121 482 12122
spec 12117 8171 12123
subst 12017 12060 12020 12114 12124
subst 12017 12020 12009 12057 12125
* 8519 123
* 12015 5716
= 12128 12115
refl 12127
law 12130
subst 12129 123 8171 11561 12131
* 1 5716
= 12011 12133
spec 8244 5 8245
refl 12010
law 12136
subst 12134 5725 8519 12135 12137
subst 12013 12127 12014 12132 12138
subst 12013 12014 12009 12126 12139
subst 12012 12010 12009 12140 12137
+ 9092 3815
+ 64 12142
+ 12006 12143
+ 9098 3820
+ 3101 12145
+ 4956 12146
= 12147 1
+ 12006 12142
+ 64 12149
+ 4956 12145
+ 3101 12151
= 12152 12029
= 12151 1
+ 12006 3815
+ 9092 12155
+ 4956 3820
+ 9098 12157
= 12158 9103
+ 4956 1
+ 1 4956
= 12160 12161
spec 15 12006 1459
spec 12162 3815 12163
refl 12156
law 12165
subst 12159 12155 12007 12164 12166
+ 4956 9103
+ 9098 12160
= 12168 12169
+ 5051 8
+ 5051 1
+ 5 12172
= 12171 12173
all 12174
spec 34 12006 1459
spec 12175 9092 12176
spec 12170 3815 12177
subst 12154 12156 12008 12167 12178
refl 12150
law 12180
subst 12153 12149 12008 12179 12181
+ 4956 12029
+ 3101 12160
= 12183 12184
spec 12175 64 12176
spec 12185 12142 12186
subst 12148 12150 12009 12182 12187
* 5725 1
+ 3815 12189
+ 12006 12190
+ 4956 11996
= 12192 12160
= 11996 1
+ 64 9092
+ 3815 12195
+ 3101 9098
+ 3820 12197
= 12198 1
+ 3815 9092
+ 64 12200
+ 3820 9098
+ 3101 12202
= 12203 12029
spec 3823 9092 3824
refl 12201
law 12206
subst 12204 12200 12142 12205 12207
+ 3820 12029
= 12209 12046
spec 12038 64 12039
spec 12210 9092 12211
subst 12199 12201 12143 12208 12212
= 11996 3821
= 11995 1
* 8519 1
* 12015 5
= 12217 1
+ 59 576
+ 69 740
= 12220 1
+ 64 576
+ 3101 740
= 12223 12029
refl 12222
law 12225
subst 12224 576 9092 9137 12226
= 12220 10755
refl 12219
law 12229
subst 12228 59 64 3107 12230
subst 12221 12222 12195 12227 12231
spec 12117 1 12123
subst 12218 12219 12195 12232 12233
= 11995 64
refl 12189
law 12236
subst 12235 5725 8519 12135 12237
subst 12215 12216 12195 12234 12238
refl 12190
law 12240
subst 12214 12189 12195 12239 12241
subst 12194 12196 12143 12213 12242
refl 12191
law 12244
subst 12193 12190 12143 12243 12245
+ 1 11996
= 11997 12247
+ 3747 12190
refl 12249
law 12250
subst 12248 3747 12006 12075 12251
subst 12005 12191 12144 12246 12252
subst 12005 12144 12009 12188 12253
subst 12005 12009 12010 12141 12254
subst 11999 123 17 12004 12255
subst 11989 5725 137 11994 12256
mp 11985 11986 12257
intro 12258
mp 11982 1459 12259
intro 12260
gen 12261
mp 126 1459 12262
intro 12263
dne 12264
mp 11978 1459 12265
intro 12266
gen 12267
mp 141 1459 12268
intro 12269
dne 12270
intro 12271
intro 12272
gen 12273
gen 12274
gen 12275
gen 12276
mp 168 11974 12277
intro 12278
+ 5663 1
= 12280 143
imp 12281 89
all 12282
imp 12283 89
+ 5682 1
= 12285 5663
imp 12286 89
all 12287
imp 12288 89
+ 5663 8
= 12290 143
spec 12287 8 1459
+ 5682 18
= 12293 8171
= 12293 8738
= 12293 1
+ 5 9057
+ 1 12297
+ 5725 123
+ 8737 5716
= 1 12300
= 12300 1
+ 8519 8171
+ 12015 8512
= 12304 1
+ 1 9057
+ 5 12306
spec 32 9057 11920
+ 482 8171
+ 5 12309
+ 739 8512
+ 17 12311
= 12312 25
= 12311 1
+ 1 5663
+ 5 5682
= 12316 8
spec 8244 122 8245
refl 12315
law 12319
subst 12317 5663 9057 12318 12320
+ 947 8
+ 5 5360
= 12322 12323
all 12324
spec 34 482 1459
spec 12325 1 12326
spec 8129 122 12327
subst 12314 12315 12306 12321 12328
refl 12310
law 12330
subst 12313 12309 12306 12329 12331
+ 12015 1
+ 17 1642
= 12333 12334
spec 6209 482 6210
spec 12335 8171 12336
subst 12305 12310 12307 12332 12337
subst 12305 12307 12298 12308 12338
+ 8519 123
+ 12015 5716
= 12341 12333
refl 12340
law 12343
subst 12342 123 8171 11561 12344
+ 1 5716
= 12300 12346
refl 12299
law 12348
subst 12347 5725 8519 12135 12349
subst 12302 12340 12303 12345 12350
subst 12302 12303 12298 12339 12351
subst 12301 12299 12298 12352 12349
+ 9057 13
+ 9067 8587
= 12355 1
+ 1 8519
+ 122 12357
+ 5 12015
+ 137 12359
= 12360 1
+ 122 8519
+ 1 12362
+ 137 12015
+ 5 12364
= 12365 8
+ 137 25
= 12367 11927
spec 11571 5 11572
spec 12368 482 12369
refl 12363
law 12371
subst 12366 12362 12297 12370 12372
spec 11571 1 11572
spec 9109 8519 12374
subst 12361 12363 12298 12373 12375
+ 482 13
+ 122 12377
+ 739 8587
+ 137 12379
= 12380 138
= 12379 1
+ 1 5725
+ 5 8737
= 12384 8
refl 12383
law 12386
subst 12385 5725 8519 12135 12387
spec 8129 5 12327
subst 12382 12383 12357 12388 12389
refl 12378
law 12391
subst 12381 12377 12357 12390 12392
+ 9067 1
+ 137 1642
= 12394 12395
= 10543 11568
all 12397
spec 23 122 1459
spec 12398 482 12399
spec 12396 13 12400
subst 12356 12378 12358 12393 12401
subst 12356 12358 12298 12376 12402
+ 9057 8
+ 9067 18
= 12405 12394
refl 12404
law 12407
subst 12406 8 13 10502 12408
+ 1 18
= 12293 12410
refl 12290
law 12412
subst 12411 5663 9057 12318 12413
subst 12296 12404 12354 12409 12414
subst 12296 12354 12298 12403 12415
subst 12296 12298 12299 12353 12416
subst 12295 123 17 12004 12417
subst 12294 5725 137 11994 12418
mp 12291 12292 12419
intro 12420
mp 12289 1459 12421
intro 12422
gen 12423
mp 126 1459 12424
intro 12425
dne 12426
mp 12284 1459 12427
intro 12428
gen 12429
mp 141 1459 12430
intro 12431
dne 12432
intro 12433
intro 12434
gen 12435
gen 12436
gen 12437
gen 12438
mp 155 12279 12439
intro 12440
= 9107 17
spec 3250 8 1459
+ 482 18
= 12444 1
= 12444 13
= 1 8728
refl 5716
law 12448
subst 12447 5716 122 1459 12449
refl 122
law 12451
subst 4750 122 5716 12450 12452
+ 1 8512
+ 8728 5
= 1 12455
= 12455 1
+ 8628 5
= 12458 1
+ 5 3997
spec 32 137 11920
+ 17 5725
= 12462 25
spec 8118 1 8119
refl 9108
law 12465
subst 12463 138 3997 12464 12466
+ 17 1629
= 8629 12468
spec 6209 137 6210
spec 12469 1 12470
subst 12459 9108 12460 12467 12471
subst 12459 12460 12454 12461 12472
= 12455 13
spec 8118 5 8119
refl 9125
law 12476
subst 12474 5716 8512 12475 12477
subst 12457 11948 12454 12473 12478
subst 12456 9125 12454 12479 12477
+ 137 13
+ 482 8587
= 12482 1
+ 5 8728
= 12484 8
refl 12346
law 12486
subst 12485 5716 8512 12475 12487
spec 8130 1 8131
spec 11570 5 12489
subst 12483 12346 12454 12488 12490
= 12444 1629
refl 9107
law 12493
subst 12492 8 13 10502 12494
subst 12445 12481 12454 12491 12495
subst 12445 12454 9125 12480 12496
subst 12446 5716 122 12453 12497
subst 12445 123 17 12004 12498
mp 12442 12443 12499
intro 12500
mp 3252 1459 12501
intro 12502
gen 12503
mp 126 1459 12504
intro 12505
dne 12506
mp 8663 1459 12507
intro 12508
gen 12509
mp 126 1459 12510
intro 12511
dne 12512
intro 12513
intro 12514
gen 12515
gen 12516
gen 12517
mp 136 12441 12518
intro 12519
= 3662 1
spec 116 0 1459
= 6163 1
subst 12523 5 1 1459 6167
mp 12521 12522 12524
intro 12525
intro 12526
gen 12527
gen 12528
mp 121 12520 12529
intro 12530
= 2735 203
spec 110 51 1459
= 1 6
subst 12534 203 229 3684 11716
subst 3660 229 203 12535 3657
mp 12532 12533 12536
intro 12537
gen 12538
mp 113 12531 12539
intro 12540
spec 105 1 1459
mp 3 12542 5452
intro 12543
gen 12544
mp 108 12541 12545
intro 12546
= 2623 1
spec 100 0 1459
mp 12548 12549 3666
intro 12550
gen 12551
mp 103 12547 12552
intro 12553
* 1 0
= 12555 0
spec 95 0 1459
mul0 1
law 12558
mp 12556 12557 12559
intro 12560
gen 12561
mp 98 12554 12562
intro 12563
spec 90 51 1459
mp 53 12565 4337
intro 12566
gen 12567
mp 93 12564 12568
intro 12569
* 69 203
* 5 203
* 17 12572
= 12571 12573
imp 84 12574
all 12575
* 59 0
* 5 12555
= 12577 12578
ind 84
* 69 0
= 12581 1
= 7276 70
= 1 7272
refl 12555
law 12585
subst 12584 12555 0 12559 12586
refl 7272
law 12588
subst 12583 0 12555 12587 12589
= 1 7276
subst 12591 7272 0 7281 12589
subst 1701 7272 12578 12590 12592
mul0 59
law 12594
subst 12582 0 12578 12593 12595
mp 12579 12580 12596
* 289 6
= 12598 1
+ 82 69
* 289 5
+ 12601 289
= 12602 1
+ 83 69
* 122 69
+ 12605 289
= 12606 1
+ 59 5
* 17 12608
+ 69 17
* 122 12610
= 12611 323
* 17 6
= 1 12613
mulS 5 1
law 12615
refl 12572
law 12617
subst 12614 12572 12608 12616 12618
refl 12609
law 12620
subst 12612 12608 12572 12619 12621
= 1 12611
* 122 264
+ 12605 323
= 12624 12625
* 137 8
+ 453 455
= 12627 12628
all 12629
spec 74 17 1459
spec 12630 59 12631
spec 12626 5 12632
subst 12623 12609 12604 12633 12621
subst 12607 12609 12573 12622 12634
+ 1 289
= 12602 12636
refl 12600
law 12638
subst 12637 82 83 1459 12639
subst 12603 12604 12573 12635 12640
mulS 69 1
law 12642
subst 12599 12600 12573 12641 12643
intro 12644
gen 12645
mp 12576 12597 12646
gen 12647
gen 12648
mp 87 12570 12649
intro 12650
* 607 5
= 12652 1
* 1 18
* 5 607
= 12655 1
+ 3104 64
+ 3815 3101
= 12658 1
+ 70 64
+ 158 3101
= 12661 9283
spec 66 1 1459
spec 65 5 12663
refl 12660
law 12665
subst 12662 64 59 12664 12666
+ 1 3101
= 12658 12668
spec 65 17 12663
refl 12657
law 12671
subst 12669 3104 70 12670 12672
subst 12659 12660 77 12667 12673
* 5 123
+ 3815 59
= 12675 12676
spec 73 17 4344
spec 12677 5 12678
subst 12656 12657 77 12674 12679
* 607 1
* 1 607
= 12681 12682
spec 66 18 1459
spec 12683 1 12684
subst 12653 12654 77 12680 12685
gen 12686
gen 12687
gen 12688
mp 81 12651 12689
intro 12690
* 17 11739
* 17 203
+ 69 12693
= 12692 12694
imp 72 12695
all 12696
* 5 2623
+ 59 7272
= 12698 12699
ind 72
* 17 3662
= 12702 1
= 69 1
+ 59 0
+ 69 0
= 12706 264
refl 12705
law 12708
subst 12707 0 7272 12592 12709
= 1 12706
add0 59
law 12712
subst 12711 12705 59 12713 12709
subst 12704 12705 12699 12710 12714
= 12702 70
refl 12698
law 12717
subst 12716 2623 1 3666 12718
subst 12703 59 12699 12715 12719
mp 12700 12701 12720
* 122 11753
= 12722 1
* 17 9
s 18
* 122 12725
= 12726 1
+ 68 17
* 122 18
+ 12729 122
= 12730 1
+ 71 17
+ 289 158
+ 12733 122
= 12734 1
+ 70 17
+ 69 12736
+ 158 122
+ 289 12738
= 12739 290
* 122 6
= 1 12741
mulS 17 1
law 12743
refl 12693
law 12745
subst 12742 12693 12736 12744 12746
refl 12737
law 12748
subst 12740 12736 12693 12747 12749
+ 12733 1
+ 289 9283
= 12751 12752
+ 9660 1
+ 508 8
= 12754 12755
all 12756
spec 23 69 1459
spec 12757 70 12758
spec 12753 17 12759
subst 12735 12737 12694 12750 12760
= 12730 8171
refl 12728
law 12763
subst 12762 68 71 1459 12764
subst 12731 12732 12694 12761 12765
mulS 17 8
law 12767
subst 12727 12728 12694 12766 12768
= 12722 323
addS 5 1
law 12771
refl 12692
law 12773
subst 12770 11739 9 12772 12774
subst 12723 12724 12694 12769 12775
intro 12776
gen 12777
mp 12697 12721 12778
gen 12779
gen 12780
mp 75 12691 12781
intro 12782
* 203 5
= 12572 12784
imp 65 12785
all 12786
= 12555 48
ind 65
= 7272 1
subst 4661 48 0 4660 4663
subst 12790 0 48 12791 12559
mp 12788 12789 12792
= 12613 1
= 12610 1
+ 64 5
* 6 17
= 1 12797
spec 62 1 1459
spec 61 5 12799
refl 12784
law 12801
subst 12798 12784 12796 12800 12802
= 12610 42
refl 12608
law 12805
subst 12804 59 64 1459 12806
subst 12795 12796 12784 12803 12807
subst 12794 12608 12784 12808 12616
intro 12809
gen 12810
mp 12787 12793 12811
gen 12812
mp 67 12783 12813
intro 12814
* 6 203
+ 12572 203
= 12816 12817
imp 61 12818
all 12819
+ 12555 0
= 11261 12821
ind 61
= 11265 1
= 1 7273
add0 12555
law 12826
refl 12821
law 12828
subst 12825 12821 12555 12827 12829
subst 1701 12555 12821 12830 12587
subst 12824 0 12821 12831 11269
mp 12822 12823 12832
* 178 6
= 12834 1
+ 9815 178
= 12836 1
+ 60 6
+ 69 5
+ 12839 178
= 12840 1
+ 60 5
s 12842
+ 12839 17
s 12844
= 12845 1
+ 12608 1
s 12847
+ 12610 5
s 12849
= 12850 1
+ 12608 203
+ 12610 6
= 12853 11741
refl 12852
law 12855
subst 12854 12608 12572 12619 12856
= 1 12853
addS 12608 1
law 12859
subst 12858 12852 12848 12860 12856
subst 12851 12852 12817 12857 12861
= 12845 203
+ 12839 1
+ 264 5
= 12864 12865
+ 9616 1
+ 290 5
= 12867 12868
all 12869
spec 29 59 1459
spec 12870 1 12871
spec 12866 5 12872
refl 12843
law 12874
subst 12863 12842 12847 12873 12875
subst 12846 12848 12817 12862 12876
addS 60 5
law 12878
subst 12841 12843 12817 12877 12879
= 12836 11745
subst 12881 58 60 1459 11391
subst 12837 12838 12817 12880 12882
mulS 6 1
law 12884
subst 12835 11389 12817 12883 12885
intro 12886
gen 12887
mp 12820 12833 12888
gen 12889
mp 63 12815 12890
intro 12891
* 51 203
= 12893 203
imp 56 12894
all 12895
* 51 0
= 12897 0
ind 56
mul0 51
law 12900
mp 12898 12899 12901
* 51 6
= 12903 1
+ 55 51
+ 2678 51
= 12906 1
+ 55 0
s 12908
+ 2678 0
s 12910
= 12911 1
subst 3676 55 1 1459 3679
= 12911 203
add0 55
law 12915
refl 12909
law 12917
subst 12914 12908 55 12916 12918
subst 12912 3646 203 12913 12919
addS 55 0
law 12921
subst 12907 12909 203 12920 12922
mulS 51 1
law 12924
subst 12904 12905 203 12923 12925
intro 12926
gen 12927
mp 12896 12902 12928
mp 57 12892 12929
intro 12930
= 4333 1
+ 12555 1
+ 7272 5
= 12934 1
= 12934 13
refl 12933
law 12937
subst 12936 12555 0 12559 12938
subst 12935 2 1 5452 12939
mulS 1 0
law 12941
subst 12932 12933 1 12940 12942
gen 12943
mp 54 12931 12944
intro 12945
* 0 203
= 12947 0
imp 49 12948
all 12949
= 1114 0
ind 49
mp 12951 12952 2237
* 0 6
= 12954 1
+ 48 0
+ 686 0
= 12957 1
add0 48
law 12959
subst 12958 48 0 1459 12960
mulS 0 1
law 12962
subst 12955 12956 0 12961 12963
intro 12964
gen 12965
mp 12950 12953 12966
mp 50 12946 12967
intro 12968
= 123 25
imp 12970 7308
= 138 8
imp 12972 7375
all 12973
spec 40 17 1459
spec 12974 5 12975
spec 12971 1 12976
= 634 1
spec 14 5 3656
subst 12978 13 8 12979 1459
subst 8822 42 8 12980 8174
mp 36 12977 12981
intro 12982
gen 12983
gen 12984
gen 12985
mp 47 12969 12986
intro 12987
+ 17 203
= 12989 11739
imp 12990 37
imp 38 12991
all 12992
= 3662 2623
imp 12994 114
ind 38
subst 12523 2623 1 3666 1459
subst 524 3662 1 12997 8935
intro 12998
mp 12995 12996 12999
= 11804 9
inj 25 8
law 13002
+ 122 6
= 13004 1
subst 13005 11739 9 12772 1459
= 1 13004
addS 17 1
law 13008
refl 12989
law 13010
subst 13007 12989 11804 13009 13011
subst 11806 12989 9 13006 13012
mp 13001 13003 13013
mp 36 1459 13014
intro 13015
intro 13016
gen 13017
mp 12993 13000 13018
gen 13019
gen 13020
mp 41 12988 13021
intro 13022
+ 122 18
= 13024 1
+ 607 5
= 13026 1
+ 8587 1
+ 17 123
= 624 13029
spec 6209 17 6210
spec 13030 1 13031
= 13026 13
refl 19
law 13034
subst 13033 18 8587 8593 13035
subst 13027 13028 31 13032 13036
= 1 13026
+ 607 1
+ 122 25
= 13039 13040
spec 9127 5 9128
spec 13041 1 13042
subst 13038 19 20 13043 13035
subst 13025 19 31 13037 13044
gen 13045
gen 13046
gen 13047
mp 35 13023 13048
intro 13049
+ 17 13
+ 145 17
= 1 13052
spec 9127 1 9128
spec 6208 5 13054
refl 26
law 13056
subst 13053 26 13051 13055 13057
= 13024 123
refl 20
law 13060
subst 13059 8 13 10502 13061
subst 13025 13051 26 13058 13062
subst 13027 20 26 13063 13043
gen 13064
gen 13065
gen 13066
mp 30 13050 13067
intro 13068
+ 18 203
+ 17 11739
= 13070 13071
imp 21 13072
all 13073
+ 8 0
+ 5 2623
= 13075 13076
ind 21
+ 18 0
= 13079 1
= 18 25
= 1 3662
refl 2623
law 13083
subst 13082 2623 1 3666 13084
subst 13081 1 2623 13085 8937
add0 8
law 13087
subst 13080 8 13076 13086 13088
mp 13077 13078 13089
+ 607 6
= 13091 1
s 19
s 13026
= 13094 1
s 20
s 13024
= 13097 1
+ 17 9
+ 122 12725
= 13100 123
= 1 11753
subst 13102 11739 9 12772 11782
refl 13099
law 13104
subst 13101 9 11739 13103 13105
= 1 13100
addS 17 8
law 13108
subst 13107 13099 13096 13109 13105
subst 13098 13099 13071 13106 13110
= 13094 203
refl 13093
law 13113
subst 13112 19 20 1459 13114
subst 13095 13096 13071 13111 13115
addS 18 1
law 13117
subst 13092 13093 13071 13116 13118
intro 13119
gen 13120
mp 13074 13090 13121
gen 13122
gen 13123
mp 24 13069 13124
intro 13125
+ 203 5
= 11739 13127
imp 14 13128
all 13129
= 2623 2
ind 14
= 1 10533
refl 2
law 13134
subst 13133 2 1 5452 13135
subst 12521 1 2 13136 3666
mp 13131 13132 13137
= 12725 1
s 13
+ 6 17
= 1 13141
spec 11 1 1459
spec 10 5 13143
refl 13127
law 13145
subst 13142 13127 13140 13144 13146
= 12725 203
refl 9
law 13149
subst 13148 8 13 1459 13150
subst 13139 13140 13127 13147 13151
subst 11754 9 13127 13152 12772
intro 13153
gen 13154
mp 13130 13138 13155
gen 13156
mp 16 13126 13157
intro 13158
+ 6 203
s 11739
= 13160 13161
imp 10 13162
all 13163
+ 203 0
= 13165 3661
ind 10
+ 6 0
= 13168 1
subst 11694 1 2623 13085 11716
add0 203
law 13171
subst 13169 203 3661 13170 13172
mp 13166 13167 13173
+ 178 6
= 13175 1
s 7
s 11755
= 13178 1
s 9
s 12725
= 13181 203
refl 13180
law 13183
subst 13182 9 11739 13103 13184
= 13178 203
refl 13177
law 13187
subst 13186 7 9 1459 13188
subst 13179 13180 13161 13185 13189
addS 6 1
law 13191
subst 13176 13177 13161 13190 13192
intro 13193
gen 13194
mp 13164 13174 13195
gen 13196
mp 12 13159 13197
intro 13198
+ 0 203
= 13200 203
imp 3 13201
all 13202
= 2315 0
ind 3
mp 13204 13205 2317
+ 0 6
= 13207 1
s 2
s 10533
= 13210 203
refl 13209
law 13212
subst 13211 2 1 1459 13213
addS 0 1
law 13215
subst 13208 13209 203 13214 13216
intro 13217
gen 13218
mp 13203 13206 13219
mp 4 13199 13220"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((n1 * n1) + (n2 * n2)) + (Nat.succ 0)) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = ((Nat.succ (Nat.succ 0)) * n4)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((n5 * n5) + (n6 * n6)) + (n7 * n7)) + (n8 * n8)) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0))) → False)) → False) → ((((((n2 * n2) + (n3 * n3)) + (n4 * n4)) + (n5 * n5)) = (n1 * n0)) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n7 * n7) + (n8 * n8)) + (n9 * n9)) + (n10 * n10)) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * n4) + n8) = (((n1 * n5) + (n2 * n6)) + (n3 * n7))) → False) → (((((n1 * n5) + (n2 * n6)) + (n3 * n7)) + n8) = (n0 * n4))) → ((((((((n0 * n5) + (n1 * n4)) + (n2 * n7)) + n9) = (n3 * n6)) → False) → (((n3 * n6) + n9) = (((n0 * n5) + (n1 * n4)) + (n2 * n7)))) → ((((((((n0 * n6) + (n2 * n4)) + (n3 * n5)) + n10) = (n1 * n7)) → False) → (((n1 * n7) + n10) = (((n0 * n6) + (n2 * n4)) + (n3 * n5)))) → ((((((((n0 * n7) + (n1 * n6)) + (n3 * n4)) + n11) = (n2 * n5)) → False) → (((n2 * n5) + n11) = (((n0 * n7) + (n1 * n6)) + (n3 * n4)))) → (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = (n4 * n5)) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n3)) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n5) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((n1 * n1) + (n2 * n2)) + (n3 * n3)) + (n4 * n4)) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((n1 * n1) + (n2 * n2)) + (n3 * n3)) + (n4 * n4)) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ ((((n1 * n1) + (n2 * n2)) + (Nat.succ 0)) = (n3 * n0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = ((Nat.succ (Nat.succ 0)) * n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((((n5 * n5) + (n6 * n6)) + (n7 * n7)) + (n8 * n8)) = n4))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n6) + (Nat.succ 0)))) → ((((((n2 * n2) + (n3 * n3)) + (n4 * n4)) + (n5 * n5)) = (n1 * n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((((n7 * n7) + (n8 * n8)) + (n9 * n9)) + (n10 * n10)) = (n6 * n0)))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * n4) + n8) = (((n1 * n5) + (n2 * n6)) + (n3 * n7))) → False) → (((((n1 * n5) + (n2 * n6)) + (n3 * n7)) + n8) = (n0 * n4))) → ((((((((n0 * n5) + (n1 * n4)) + (n2 * n7)) + n9) = (n3 * n6)) → False) → (((n3 * n6) + n9) = (((n0 * n5) + (n1 * n4)) + (n2 * n7)))) → ((((((((n0 * n6) + (n2 * n4)) + (n3 * n5)) + n10) = (n1 * n7)) → False) → (((n1 * n7) + n10) = (((n0 * n6) + (n2 * n4)) + (n3 * n5)))) → ((((((((n0 * n7) + (n1 * n6)) + (n3 * n4)) + n11) = (n2 * n5)) → False) → (((n2 * n5) + n11) = (((n0 * n7) + (n1 * n6)) + (n3 * n4)))) → (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((((n8 * n8) + (n9 * n9)) + (n10 * n10)) + (n11 * n11)) = (((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) * ((((n4 * n4) + (n5 * n5)) + (n6 * n6)) + (n7 * n7)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = (n4 * n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n2)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n3)) + n6) = n5)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n5))))))))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((((n1 * n1) + (n2 * n2)) + (n3 * n3)) + (n4 * n4)) = n0))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((((n1 * n1) + (n2 * n2)) + (n3 * n3)) + (n4 * n4)) = n0))))))))))) :=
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
