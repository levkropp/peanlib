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
  peanis_table% "v n1
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n2
s 12
+ 13 4
v n3
= 14 15
imp 16 8
all 17
imp 18 8
s 0
+ 20 4
= 21 15
imp 22 8
all 23
imp 24 8
* 15 12
v n4
* 27 0
+ 26 28
* 27 4
+ 2 30
= 29 31
imp 32 8
all 33
imp 34 8
imp 35 8
all 36
imp 37 8
imp 38 8
imp 25 39
imp 40 8
imp 41 8
imp 19 42
imp 43 8
v n5
= 14 45
imp 46 8
all 47
imp 48 8
= 21 45
imp 50 8
all 51
imp 52 8
v n6
* 54 0
+ 26 55
* 54 4
+ 2 57
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
all 63
imp 64 8
imp 65 8
imp 53 66
imp 67 8
imp 68 8
imp 49 69
imp 70 8
+ 3 4
* 2 0
s 73
= 72 74
imp 75 8
all 76
imp 77 8
* 4 74
+ 79 2
= 12 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 78 85
imp 86 8
= 14 54
imp 88 8
all 89
imp 90 8
* 13 15
s 92
= 21 93
imp 94 8
all 95
imp 96 8
* 4 93
+ 98 0
= 27 99
imp 100 8
all 101
imp 102 8
imp 103 8
imp 97 104
imp 105 8
v n10
* 0 107
s 108
+ 109 4
s 13
* 111 15
s 112
= 110 113
imp 114 8
all 115
imp 116 8
* 4 113
+ 118 108
= 27 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 106 126
imp 91 127
all 128
all 129
s 15
+ 131 4
s 27
* 133 0
s 134
= 132 135
imp 136 8
all 137
imp 138 8
* 4 135
+ 140 15
= 12 141
imp 142 8
all 143
imp 144 8
imp 145 8
imp 139 146
imp 147 8
imp 148 8
imp 130 149
imp 150 8
imp 151 8
imp 87 152
imp 153 8
imp 154 8
all 155
imp 156 8
imp 157 8
all 158
imp 159 8
v n8
* 161 0
+ 12 162
* 161 4
+ 45 164
= 163 165
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
imp 172 8
imp 160 173
imp 174 8
imp 175 8
v n9
* 0 177
s 178
+ 179 4
= 180 113
imp 181 8
all 182
imp 183 8
+ 118 178
= 27 185
imp 186 8
all 187
imp 188 8
imp 189 8
imp 184 190
imp 191 8
imp 106 192
imp 91 193
all 194
all 195
imp 196 149
imp 197 8
imp 198 8
imp 87 199
imp 200 8
imp 201 8
all 202
imp 203 8
imp 204 8
all 205
imp 206 8
imp 207 173
imp 208 8
imp 176 209
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
imp 71 216
all 217
all 218
imp 219 8
imp 44 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 225 8
all 226
imp 227 8
= 72 12
imp 229 8
all 230
imp 231 8
* 0 4
= 233 15
imp 234 8
all 235
imp 236 8
= 4 2
imp 238 8
= 4 12
imp 239 240
imp 237 241
all 242
imp 243 8
imp 232 244
imp 245 8
= 12 6
imp 247 8
all 248
imp 249 8
* 0 54
s 251
+ 252 4
= 253 113
imp 254 8
all 255
imp 256 8
+ 118 251
= 27 258
imp 259 8
all 260
imp 261 8
imp 262 8
imp 257 263
imp 264 8
imp 106 265
imp 49 266
all 267
all 268
s 45
+ 270 4
* 131 0
s 272
= 271 273
imp 274 8
all 275
imp 276 8
* 4 273
+ 278 45
= 12 279
imp 280 8
all 281
imp 282 8
imp 283 8
imp 277 284
imp 285 8
imp 286 8
imp 269 287
imp 288 8
imp 289 8
imp 87 290
imp 291 8
imp 292 8
all 293
imp 294 8
imp 295 8
all 296
imp 297 8
imp 298 8
imp 250 299
imp 300 8
imp 301 8
imp 246 302
imp 303 8
imp 304 8
all 305
imp 306 8
imp 307 8
all 308
imp 309 8
imp 228 310
imp 310 228
imp 312 8
imp 311 313
imp 314 8
+ 12 4
= 316 15
imp 317 8
all 318
imp 319 8
+ 0 4
= 321 15
imp 322 8
all 323
imp 324 8
imp 325 305
imp 326 8
imp 327 8
imp 320 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 333 8
all 334
imp 335 8
imp 239 336
imp 228 337
imp 338 8
imp 315 339
imp 340 8
imp 11 341
all 342
s 3
s 344
* 345 4
= 346 1
= 26 1
= 233 1
* 15 0
* 12 4
+ 350 351
+ 352 1
* 12 0
* 15 4
+ 354 355
+ 356 2
= 353 357
= 21 3
imp 359 8
all 360
imp 361 8
= 4 1
+ 27 1
+ 15 2
= 364 365
imp 366 8
imp 363 367
imp 368 8
imp 369 8
+ 27 2
+ 15 1
= 371 372
imp 373 8
imp 238 374
imp 375 8
imp 370 376
imp 377 8
imp 362 378
imp 379 8
imp 380 8
all 381
imp 382 8
imp 358 383
imp 349 384
imp 348 385
all 386
all 387
all 388
all 389
imp 390 8
imp 347 391
imp 392 8
imp 393 8
imp 347 8
* 345 15
= 14 396
imp 397 8
all 398
imp 399 8
= 21 396
imp 401 8
all 402
imp 403 8
* 345 27
* 405 0
+ 26 406
* 405 4
+ 2 408
= 407 409
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
imp 404 417
imp 418 8
imp 419 8
imp 400 420
imp 421 8
* 345 45
= 14 423
imp 424 8
all 425
imp 426 8
= 21 423
imp 428 8
all 429
imp 430 8
* 345 54
* 432 0
+ 26 433
* 432 4
+ 2 435
= 434 436
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
imp 431 444
imp 445 8
imp 446 8
imp 427 447
imp 448 8
* 345 161
* 450 0
+ 12 451
* 450 4
+ 45 453
= 452 454
imp 455 8
all 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 461 8
imp 160 462
imp 463 8
imp 464 8
imp 207 462
imp 466 8
imp 465 467
imp 468 8
all 469
imp 470 8
imp 471 8
all 472
imp 473 8
imp 449 474
all 475
all 476
imp 477 8
imp 422 478
imp 479 8
imp 480 8
all 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
imp 395 487
imp 488 8
imp 394 489
imp 363 8
imp 491 238
imp 490 492
imp 492 490
imp 494 8
imp 493 495
imp 496 8
all 497
+ 133 4
* 3 45
= 499 500
imp 501 8
all 502
imp 503 8
= 132 500
imp 505 8
all 506
imp 507 8
* 45 27
* 3 54
* 510 0
+ 509 511
* 510 4
+ 2 513
= 512 514
imp 515 8
all 516
imp 517 8
imp 518 8
all 519
imp 520 8
imp 521 8
imp 508 522
imp 523 8
imp 524 8
imp 504 525
imp 526 8
= 14 500
imp 528 8
all 529
imp 530 8
= 21 500
imp 532 8
all 533
imp 534 8
+ 26 511
= 536 514
imp 537 8
all 538
imp 539 8
imp 540 8
all 541
imp 542 8
imp 543 8
imp 535 544
imp 545 8
imp 546 8
imp 531 547
imp 548 8
+ 45 55
+ 15 57
= 550 551
imp 552 8
all 553
imp 554 8
imp 555 8
all 556
imp 557 8
= 15 0
imp 558 559
imp 549 560
imp 527 561
all 562
all 563
all 564
all 565
+ 15 55
+ 45 57
= 567 568
imp 569 8
all 570
imp 571 8
imp 572 8
all 573
imp 574 8
+ 12 55
+ 27 57
= 576 577
imp 578 8
all 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
imp 575 585
imp 586 8
imp 587 8
imp 549 588
imp 589 8
imp 590 8
all 591
imp 592 8
imp 593 8
all 594
imp 595 8
imp 44 596
all 597
all 598
* 3 15
= 14 600
imp 601 8
all 602
imp 603 8
= 21 600
imp 605 8
all 606
imp 607 8
* 3 27
* 609 0
+ 26 610
* 609 4
+ 2 612
= 611 613
imp 614 8
all 615
imp 616 8
imp 617 8
all 618
imp 619 8
imp 620 8
imp 608 621
imp 622 8
imp 623 8
imp 604 624
imp 625 8
* 3 161
* 627 0
+ 12 628
* 627 4
+ 45 630
= 629 631
imp 632 8
all 633
imp 634 8
imp 635 8
all 636
imp 637 8
imp 638 8
imp 160 639
imp 640 8
imp 641 8
imp 207 639
imp 643 8
imp 642 644
imp 645 8
all 646
imp 647 8
imp 648 8
all 649
imp 650 8
imp 549 651
all 652
all 653
imp 654 8
imp 626 655
imp 656 8
imp 657 8
all 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 228
imp 228 663
imp 665 8
imp 664 666
imp 667 8
imp 668 8
imp 599 669
imp 670 8
imp 671 8
imp 566 672
imp 673 8
imp 11 674
all 675
imp 363 391
imp 677 8
imp 678 8
imp 228 8
imp 491 680
imp 681 8
imp 679 682
= 4 3
imp 684 8
= 4 345
imp 686 8
+ 15 4
= 688 27
imp 689 8
all 690
imp 691 8
= 316 27
imp 693 8
all 694
imp 695 8
= 72 15
imp 697 8
all 698
imp 699 8
= 233 27
imp 701 8
all 702
imp 703 8
= 4 15
imp 239 705
imp 704 706
all 707
imp 708 8
imp 700 709
imp 710 8
= 15 6
imp 712 8
all 713
imp 714 8
+ 2 4
= 716 12
imp 717 8
all 718
imp 719 8
v n7
* 0 721
s 722
+ 723 4
= 724 113
imp 725 8
all 726
imp 727 8
+ 118 722
= 27 729
imp 730 8
all 731
imp 732 8
imp 733 8
imp 728 734
imp 735 8
imp 106 736
imp 91 737
all 738
all 739
imp 740 149
imp 741 8
imp 742 8
imp 87 743
imp 744 8
imp 745 8
all 746
imp 747 8
imp 748 8
all 749
imp 750 8
= 15 4
imp 752 8
= 15 5
imp 753 754
imp 755 8
imp 751 756
imp 757 8
imp 758 8
imp 720 759
imp 760 8
imp 761 8
imp 715 762
imp 763 8
imp 764 8
imp 711 765
imp 766 8
imp 767 8
imp 696 768
imp 769 8
imp 770 8
imp 692 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 687 782
imp 685 783
imp 239 784
imp 491 785
imp 683 786
all 787
imp 676 788
imp 498 789
imp 343 790"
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
* 111 17
= 215 0
+ 147 70
+ 217 0
* 111 1
+ 69 219
+ 220 51
= 218 221
s 51
= 7 223
imp 224 83
all 225
imp 226 83
+ 126 0
+ 111 51
= 228 229
imp 230 83
imp 190 231
imp 232 83
imp 233 83
= 1 51
+ 126 51
+ 111 0
= 236 237
imp 238 83
imp 235 239
imp 240 83
imp 234 241
imp 242 83
imp 227 243
imp 244 83
imp 245 83
all 246
imp 247 83
imp 222 248
imp 82 249
imp 216 250
all 251
all 252
all 253
all 254
imp 255 83
imp 190 256
imp 257 83
imp 258 83
= 168 111
imp 260 83
all 261
imp 262 83
= 7 111
imp 264 83
all 265
imp 266 83
* 126 5
+ 215 268
* 126 1
+ 51 270
= 269 271
imp 272 83
all 273
imp 274 83
imp 275 83
all 276
imp 277 83
imp 278 83
imp 267 279
imp 280 83
imp 281 83
imp 263 282
imp 283 83
v n5
= 168 285
imp 286 83
all 287
imp 288 83
= 7 285
imp 290 83
all 291
imp 292 83
v n6
* 294 5
+ 215 295
* 294 1
+ 51 297
= 296 298
imp 299 83
all 300
imp 301 83
imp 302 83
all 303
imp 304 83
imp 305 83
imp 293 306
imp 307 83
imp 308 83
imp 289 309
imp 310 83
+ 223 1
* 51 5
s 313
= 312 314
imp 315 83
all 316
imp 317 83
* 1 314
+ 319 51
= 17 320
imp 321 83
all 322
imp 323 83
imp 324 83
imp 318 325
imp 326 83
= 168 294
imp 328 83
all 329
imp 330 83
* 167 111
s 332
= 7 333
imp 334 83
all 335
imp 336 83
* 1 333
+ 338 5
= 126 339
imp 340 83
all 341
imp 342 83
imp 343 83
imp 337 344
imp 345 83
v n10
* 5 347
s 348
+ 349 1
s 167
* 351 111
s 352
= 350 353
imp 354 83
all 355
imp 356 83
* 1 353
+ 358 348
= 126 359
imp 360 83
all 361
imp 362 83
imp 363 83
imp 357 364
imp 365 83
imp 346 366
imp 331 367
all 368
all 369
s 111
+ 371 1
s 126
* 373 5
s 374
= 372 375
imp 376 83
all 377
imp 378 83
* 1 375
+ 380 111
= 17 381
imp 382 83
all 383
imp 384 83
imp 385 83
imp 379 386
imp 387 83
imp 388 83
imp 370 389
imp 390 83
imp 391 83
imp 327 392
imp 393 83
imp 394 83
all 395
imp 396 83
imp 397 83
all 398
imp 399 83
v n8
* 401 5
+ 17 402
* 401 1
+ 285 404
= 403 405
imp 406 83
all 407
imp 408 83
imp 409 83
all 410
imp 411 83
imp 412 83
imp 400 413
imp 414 83
imp 415 83
v n9
* 5 417
s 418
+ 419 1
= 420 353
imp 421 83
all 422
imp 423 83
+ 358 418
= 126 425
imp 426 83
all 427
imp 428 83
imp 429 83
imp 424 430
imp 431 83
imp 346 432
imp 331 433
all 434
all 435
imp 436 389
imp 437 83
imp 438 83
imp 327 439
imp 440 83
imp 441 83
all 442
imp 443 83
imp 444 83
all 445
imp 446 83
imp 447 413
imp 448 83
imp 416 449
imp 450 83
all 451
imp 452 83
imp 453 83
all 454
imp 455 83
imp 311 456
all 457
all 458
imp 459 83
imp 284 460
imp 461 83
imp 462 83
all 463
imp 464 83
imp 465 83
all 466
imp 467 83
imp 468 83
imp 191 469
imp 470 83
imp 259 471
imp 472 468
imp 191 473
all 474
+ 51 1
= 476 5
imp 477 83
all 478
imp 479 83
imp 480 196
all 481
= 476 6
imp 483 83
all 484
imp 485 83
all 486
= 7 371
imp 488 83
all 489
imp 490 83
* 371 1
+ 492 5
= 493 17
imp 494 83
all 495
imp 496 83
imp 497 83
imp 491 498
imp 499 83
imp 500 83
all 501
imp 502 83
all 503
all 504
+ 69 1
= 506 111
imp 507 83
imp 267 508
imp 509 83
imp 510 83
all 511
imp 512 83
imp 513 83
all 514
imp 515 83
imp 480 516
all 517
all 518
= 17 0
= 5 0
imp 520 521
= 476 111
imp 523 83
all 524
imp 525 83
= 7 126
imp 527 83
all 528
imp 529 83
+ 215 1
= 531 126
imp 532 83
imp 530 533
imp 534 83
imp 535 83
all 536
imp 537 83
imp 526 538
imp 539 83
imp 522 540
imp 541 83
imp 510 542
all 543
all 544
all 545
all 546
imp 521 190
= 476 17
imp 549 83
all 550
imp 551 83
imp 552 513
imp 553 83
imp 548 554
imp 555 83
imp 556 83
all 557
imp 558 83
all 559
all 560
= 1 111
imp 520 562
+ 219 5
= 564 126
imp 565 83
all 566
imp 567 83
imp 568 83
imp 267 569
imp 570 83
imp 526 571
imp 572 83
imp 563 573
imp 574 83
imp 510 575
all 576
all 577
all 578
all 579
= 1 17
imp 521 581
= 7 17
imp 583 83
all 584
imp 585 83
+ 70 5
= 587 111
imp 588 83
all 589
imp 590 83
imp 591 83
imp 586 592
imp 593 83
imp 552 594
imp 595 83
imp 582 596
imp 597 83
imp 598 83
all 599
imp 600 83
all 601
all 602
imp 172 107
all 604
all 605
= 223 0
= 1 5
imp 607 608
= 476 223
imp 610 83
all 611
imp 612 83
* 223 1
+ 614 5
= 615 17
imp 616 83
all 617
imp 618 83
imp 619 83
imp 227 620
imp 621 83
imp 613 622
imp 623 83
imp 609 624
imp 625 83
imp 191 235
imp 626 627
all 628
all 629
+ 1 1
= 5 631
imp 632 83
all 633
imp 634 83
= 614 5
imp 636 83
all 637
imp 638 83
imp 635 639
imp 639 635
imp 641 83
imp 640 642
imp 643 83
all 644
= 8 0
imp 646 83
all 647
imp 648 83
imp 649 190
all 650
= 219 17
imp 652 83
all 653
imp 654 83
= 219 18
imp 656 83
all 657
imp 658 83
= 219 5
imp 660 83
all 661
imp 662 83
imp 659 663
imp 655 664
all 665
all 666
all 667
imp 659 655
imp 663 669
all 670
all 671
all 672
+ 17 147
+ 0 219
= 674 675
imp 676 83
all 677
imp 678 83
imp 679 83
all 680
imp 681 83
= 70 5
imp 683 83
all 684
imp 685 83
imp 682 686
all 687
all 688
+ 111 268
+ 17 270
= 690 691
imp 692 83
all 693
imp 694 83
imp 695 83
all 696
imp 697 83
+ 17 268
+ 111 270
= 699 700
imp 701 83
all 702
imp 703 83
imp 704 83
all 705
imp 706 83
imp 698 707
all 708
all 709
all 710
imp 199 586
all 712
all 713
+ 373 1
s 285
= 715 716
imp 717 83
all 718
imp 719 83
+ 374 111
= 721 285
* 373 1
+ 723 17
= 724 285
imp 725 203
imp 722 726
imp 720 727
all 728
all 729
all 730
all 731
all 732
all 733
= 372 285
imp 735 83
all 736
imp 737 83
* 126 111
+ 739 17
= 740 285
imp 741 83
imp 738 742
imp 743 83
+ 268 1
= 745 285
imp 746 83
imp 293 747
imp 748 83
= 111 5
= 17 1
imp 751 83
imp 750 752
imp 753 83
imp 749 754
imp 744 755
all 756
all 757
all 758
all 759
all 760
all 761
imp 575 510
imp 542 763
imp 526 764
all 765
all 766
all 767
all 768
imp 575 507
imp 542 770
all 771
all 772
all 773
all 774
+ 126 219
= 674 776
imp 777 83
all 778
imp 779 83
imp 780 83
all 781
imp 782 83
imp 598 783
all 784
all 785
all 786
= 25 69
imp 788 83
all 789
imp 790 83
imp 480 791
all 792
all 793
imp 191 107
imp 686 795
all 796
all 797
+ 17 126
* 285 5
+ 799 800
+ 17 111
* 285 1
+ 802 803
= 801 804
imp 805 83
all 806
imp 807 83
imp 808 83
all 809
imp 810 83
+ 126 800
+ 111 803
= 812 813
imp 814 83
all 815
imp 816 83
imp 817 83
all 818
imp 819 83
imp 811 820
all 821
all 822
all 823
all 824
imp 820 811
all 826
all 827
all 828
all 829
imp 686 682
all 831
all 832
+ 111 17
+ 834 270
= 690 835
imp 836 83
all 837
imp 838 83
imp 839 83
all 840
imp 841 83
imp 842 663
imp 663 842
imp 844 83
imp 843 845
imp 846 83
all 847
all 848
all 849
+ 802 1
= 851 5
imp 852 83
all 853
imp 854 83
imp 185 855
imp 698 856
all 857
all 858
all 859
+ 5 111
= 168 861
imp 862 83
all 863
imp 864 83
imp 865 107
imp 698 866
all 867
all 868
all 869
imp 267 103
imp 263 871
imp 698 872
all 873
all 874
all 875
+ 111 800
+ 17 803
= 877 878
imp 879 83
all 880
imp 881 83
imp 882 83
all 883
imp 884 83
= 812 878
imp 886 83
all 887
imp 888 83
imp 889 83
all 890
imp 891 83
imp 885 892
imp 820 893
all 894
all 895
all 896
all 897
+ 17 219
= 674 899
imp 900 83
all 901
imp 902 83
imp 903 83
all 904
imp 905 83
all 906
all 907
* 0 5
+ 111 909
+ 17 48
= 910 911
imp 912 83
all 913
imp 914 83
imp 915 83
all 916
imp 917 83
imp 918 103
imp 103 918
imp 920 83
imp 919 921
imp 922 83
all 923
all 924
= 126 0
= 5 111
imp 926 927
= 476 285
imp 929 83
all 930
imp 931 83
+ 803 17
= 933 126
imp 934 83
all 935
imp 936 83
imp 937 83
imp 289 938
imp 939 83
imp 932 940
imp 941 83
imp 928 942
imp 943 83
imp 926 581
+ 803 5
= 946 111
imp 947 83
all 948
imp 949 83
imp 950 83
imp 293 951
imp 952 83
imp 932 953
imp 954 83
imp 945 955
imp 956 83
+ 285 295
+ 126 297
= 958 959
imp 960 83
all 961
imp 962 83
imp 963 83
all 964
imp 965 83
imp 966 103
imp 103 966
imp 968 83
imp 967 969
imp 970 83
imp 957 971
imp 944 972
all 973
all 974
all 975
all 976
all 977
imp 520 927
+ 219 17
= 980 126
imp 981 83
all 982
imp 983 83
imp 984 83
imp 263 985
imp 986 83
imp 526 987
imp 988 83
imp 979 989
imp 990 83
imp 575 103
imp 991 992
all 993
all 994
all 995
all 996
= 587 0
imp 998 83
all 999
imp 1000 83
imp 1001 83
imp 586 1002
imp 1003 83
imp 552 1004
imp 1005 83
imp 548 1006
imp 1007 83
imp 1008 190
all 1009
all 1010
= 70 111
imp 1012 83
all 1013
imp 1014 83
imp 190 1015
imp 1015 190
imp 1017 83
imp 1016 1018
imp 1019 83
imp 598 1020
all 1021
all 1022
all 1023
+ 126 69
+ 111 70
= 1025 1026
imp 1027 83
all 1028
imp 1029 83
imp 1030 83
all 1031
imp 1032 83
imp 521 562
= 587 126
imp 1035 83
all 1036
imp 1037 83
imp 1038 83
imp 586 1039
imp 1040 83
imp 552 1041
imp 1042 83
imp 1034 1043
imp 1044 83
imp 1045 581
all 1046
imp 185 1047
imp 1033 1048
all 1049
all 1050
all 1051
imp 626 190
all 1053
imp 635 1054
imp 1054 635
imp 1056 83
imp 1055 1057
imp 1058 83
all 1059
imp 635 83
imp 626 235
all 1062
imp 1061 1063
imp 1063 1061
imp 1065 83
imp 1064 1066
imp 1067 83
all 1068
* 223 5
+ 1070 51
= 614 1071
imp 1072 83
all 1073
all 1074
imp 1074 83
imp 1076 83
all 1077
= 1071 631
imp 1079 83
all 1080
imp 1081 83
imp 1082 83
all 1083
+ 614 51
= 5 1085
imp 1086 83
all 1087
imp 1088 83
imp 1061 1089
imp 1089 1061
imp 1091 83
imp 1090 1092
imp 1093 83
all 1094
imp 1089 83
imp 1096 635
imp 635 1096
imp 1098 83
imp 1097 1099
imp 1100 83
all 1101
= 168 371
imp 1103 83
all 1104
imp 1105 83
+ 492 17
= 1107 126
imp 1108 83
all 1109
imp 1110 83
imp 1111 83
imp 1106 1112
imp 1113 83
= 493 126
imp 1115 83
all 1116
imp 1117 83
imp 1118 83
imp 491 1119
imp 1120 83
imp 1121 103
imp 1114 1122
all 1123
all 1124
all 1125
all 1126
* 333 1
+ 1128 5
= 1129 126
imp 1130 83
all 1131
imp 1132 83
imp 1133 83
imp 337 1134
imp 1135 83
imp 346 1136
all 1137
all 1138
all 1139
all 1140
* 371 126
s 1142
= 168 1143
imp 1144 83
all 1145
imp 1146 83
* 1 1143
+ 1148 17
= 285 1149
imp 1150 83
all 1151
imp 1152 83
imp 1153 83
imp 1147 1154
imp 1155 83
= 7 1143
imp 1157 83
all 1158
imp 1159 83
+ 1148 5
= 285 1161
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
imp 1160 1166
imp 1167 83
imp 1168 103
imp 1156 1169
all 1170
all 1171
all 1172
all 1173
all 1174
= 168 0
imp 1176 83
all 1177
imp 1178 83
* 5 294
s 1180
+ 1181 1
= 1182 353
imp 1183 83
all 1184
imp 1185 83
+ 358 1180
= 126 1187
imp 1188 83
all 1189
imp 1190 83
imp 1191 83
imp 1186 1192
imp 1193 83
imp 346 1194
imp 1179 1195
all 1196
all 1197
= 372 314
imp 1199 83
all 1200
imp 1201 83
+ 319 111
= 17 1203
imp 1204 83
all 1205
imp 1206 83
imp 1207 83
imp 1202 1208
imp 1209 83
imp 1210 83
imp 1198 1211
imp 1212 83
imp 1213 83
imp 327 1214
imp 1215 83
imp 1216 83
all 1217
imp 1218 83
imp 1219 83
all 1220
imp 1221 83
imp 1222 235
all 1223
all 1224
= 312 17
imp 1226 83
all 1227
imp 1228 83
= 59 111
imp 1230 83
all 1231
imp 1232 83
imp 235 83
imp 1234 581
imp 1233 1235
all 1236
imp 1237 83
imp 1229 1238
imp 1239 83
= 17 1085
imp 1241 83
all 1242
imp 1243 83
imp 289 1195
all 1245
all 1246
+ 716 1
* 371 5
s 1249
= 1248 1250
imp 1251 83
all 1252
imp 1253 83
* 1 1250
+ 1255 285
= 17 1256
imp 1257 83
all 1258
imp 1259 83
imp 1260 83
imp 1254 1261
imp 1262 83
imp 1263 83
imp 1247 1264
imp 1265 83
imp 1266 83
imp 327 1267
imp 1268 83
imp 1269 83
all 1270
imp 1271 83
imp 1272 83
all 1273
imp 1274 83
imp 1275 83
imp 1244 1276
imp 1277 83
imp 1278 83
imp 1240 1279
imp 1280 83
imp 1281 83
all 1282
imp 1283 83
imp 1284 83
all 1285
imp 1286 83
imp 468 1287
imp 1287 468
imp 1289 83
imp 1288 1290
imp 1291 83
= 25 111
imp 1293 83
all 1294
imp 1295 83
= 8 111
imp 1297 83
all 1298
imp 1299 83
imp 1300 1282
imp 1301 83
imp 1302 83
imp 1296 1303
imp 1304 83
imp 1305 83
all 1306
imp 1307 83
imp 1308 83
all 1309
imp 1310 83
imp 1234 1311
imp 468 1312
imp 1313 83
imp 1292 1314
imp 1315 83
imp 1089 1316
all 1317
s 223
s 1319
* 1320 1
= 1321 0
imp 1322 256
imp 1323 83
imp 1324 83
imp 1322 83
* 1320 111
= 168 1327
imp 1328 83
all 1329
imp 1330 83
= 7 1327
imp 1332 83
all 1333
imp 1334 83
* 1320 126
* 1336 5
+ 215 1337
* 1336 1
+ 51 1339
= 1338 1340
imp 1341 83
all 1342
imp 1343 83
imp 1344 83
all 1345
imp 1346 83
imp 1347 83
imp 1335 1348
imp 1349 83
imp 1350 83
imp 1331 1351
imp 1352 83
* 1320 285
= 168 1354
imp 1355 83
all 1356
imp 1357 83
= 7 1354
imp 1359 83
all 1360
imp 1361 83
* 1320 294
* 1363 5
+ 215 1364
* 1363 1
+ 51 1366
= 1365 1367
imp 1368 83
all 1369
imp 1370 83
imp 1371 83
all 1372
imp 1373 83
imp 1374 83
imp 1362 1375
imp 1376 83
imp 1377 83
imp 1358 1378
imp 1379 83
* 1320 401
* 1381 5
+ 17 1382
* 1381 1
+ 285 1384
= 1383 1385
imp 1386 83
all 1387
imp 1388 83
imp 1389 83
all 1390
imp 1391 83
imp 1392 83
imp 400 1393
imp 1394 83
imp 1395 83
imp 447 1393
imp 1397 83
imp 1396 1398
imp 1399 83
all 1400
imp 1401 83
imp 1402 83
all 1403
imp 1404 83
imp 1380 1405
all 1406
all 1407
imp 1408 83
imp 1353 1409
imp 1410 83
imp 1411 83
all 1412
imp 1413 83
imp 1414 83
all 1415
imp 1416 83
imp 1417 83
imp 1326 1418
imp 1419 83
imp 1325 1420
imp 1421 627
imp 627 1421
imp 1423 83
imp 1422 1424
imp 1425 83
all 1426
* 223 285
= 715 1428
imp 1429 83
all 1430
imp 1431 83
= 372 1428
imp 1433 83
all 1434
imp 1435 83
* 285 126
* 223 294
* 1438 5
+ 1437 1439
* 1438 1
+ 51 1441
= 1440 1442
imp 1443 83
all 1444
imp 1445 83
imp 1446 83
all 1447
imp 1448 83
imp 1449 83
imp 1436 1450
imp 1451 83
imp 1452 83
imp 1432 1453
imp 1454 83
= 168 1428
imp 1456 83
all 1457
imp 1458 83
= 7 1428
imp 1460 83
all 1461
imp 1462 83
+ 215 1439
= 1464 1442
imp 1465 83
all 1466
imp 1467 83
imp 1468 83
all 1469
imp 1470 83
imp 1471 83
imp 1463 1472
imp 1473 83
imp 1474 83
imp 1459 1475
imp 1476 83
+ 111 297
= 958 1478
imp 1479 83
all 1480
imp 1481 83
imp 1482 83
all 1483
imp 1484 83
imp 1485 750
imp 1477 1486
imp 1455 1487
all 1488
all 1489
all 1490
all 1491
+ 111 295
+ 285 297
= 1493 1494
imp 1495 83
all 1496
imp 1497 83
imp 1498 83
all 1499
imp 1500 83
+ 17 295
= 1502 959
imp 1503 83
all 1504
imp 1505 83
imp 1506 83
all 1507
imp 1508 83
imp 1509 83
imp 1501 1510
imp 1511 83
imp 1512 83
imp 1477 1513
imp 1514 83
imp 1515 83
all 1516
imp 1517 83
imp 1518 83
all 1519
imp 1520 83
imp 284 1521
all 1522
all 1523
* 223 111
= 168 1525
imp 1526 83
all 1527
imp 1528 83
= 7 1525
imp 1530 83
all 1531
imp 1532 83
* 223 126
* 1534 5
+ 215 1535
* 1534 1
+ 51 1537
= 1536 1538
imp 1539 83
all 1540
imp 1541 83
imp 1542 83
all 1543
imp 1544 83
imp 1545 83
imp 1533 1546
imp 1547 83
imp 1548 83
imp 1529 1549
imp 1550 83
* 223 401
* 1552 5
+ 17 1553
* 1552 1
+ 285 1555
= 1554 1556
imp 1557 83
all 1558
imp 1559 83
imp 1560 83
all 1561
imp 1562 83
imp 1563 83
imp 400 1564
imp 1565 83
imp 1566 83
imp 447 1564
imp 1568 83
imp 1567 1569
imp 1570 83
all 1571
imp 1572 83
imp 1573 83
all 1574
imp 1575 83
imp 1477 1576
all 1577
all 1578
imp 1579 83
imp 1551 1580
imp 1581 83
imp 1582 83
all 1583
imp 1584 83
imp 1585 83
all 1586
imp 1587 83
imp 1588 468
imp 468 1588
imp 1590 83
imp 1589 1591
imp 1592 83
imp 1593 83
imp 1524 1594
imp 1595 83
imp 1596 83
imp 1492 1597
imp 1598 83
imp 1089 1599
all 1600
= 1 223
imp 1602 83
= 1 1320
imp 1604 83
= 112 126
imp 1606 83
all 1607
imp 1608 83
= 25 126
imp 1610 83
all 1611
imp 1612 83
= 312 111
imp 1614 83
all 1615
imp 1616 83
= 59 126
imp 1618 83
all 1619
imp 1620 83
imp 1234 562
imp 1621 1622
all 1623
imp 1624 83
imp 1617 1625
imp 1626 83
= 111 1085
imp 1628 83
all 1629
imp 1630 83
v n7
* 5 1632
s 1633
+ 1634 1
= 1635 353
imp 1636 83
all 1637
imp 1638 83
+ 358 1633
= 126 1640
imp 1641 83
all 1642
imp 1643 83
imp 1644 83
imp 1639 1645
imp 1646 83
imp 346 1647
imp 331 1648
all 1649
all 1650
imp 1651 389
imp 1652 83
imp 1653 83
imp 327 1654
imp 1655 83
imp 1656 83
all 1657
imp 1658 83
imp 1659 83
all 1660
imp 1661 83
= 111 1
imp 1663 83
= 111 614
imp 1664 1665
imp 1666 83
imp 1662 1667
imp 1668 83
imp 1669 83
imp 552 1670
imp 1671 83
imp 1672 83
imp 1631 1673
imp 1674 83
imp 1675 83
imp 1627 1676
imp 1677 83
imp 1678 83
imp 1613 1679
imp 1680 83
imp 1681 83
imp 1609 1682
imp 1683 83
imp 1684 83
all 1685
imp 1686 83
imp 1687 83
all 1688
imp 1689 83
imp 1690 83
all 1691
imp 1692 83
imp 1605 1693
imp 1603 1694
imp 1234 1695
imp 191 1696
imp 472 1697
imp 1601 1698
imp 1427 1699
imp 1318 1700
all 1701
hyp
spec 1701 1 1703
mp 1318 1704 1703
mp 1427 1705 1703
mp 1601 1706 1703
mp 472 1707 1703
intro 1708
gen 1709
intro 1710
intro 1711
intro 1712
intro 1713
imp 521 83
= 5 51
imp 1716 83
= 5 223
imp 1718 83
= 5 1320
imp 1720 83
= 112 285
imp 1722 83
all 1723
imp 1724 83
= 25 285
imp 1726 83
all 1727
imp 1728 83
= 126 1
imp 1730 83
= 126 614
imp 1731 1732
imp 1733 83
imp 1662 1734
imp 1735 83
imp 1736 83
imp 552 1737
imp 1738 83
imp 1739 83
imp 1631 1740
imp 1741 83
imp 1742 83
imp 1627 1743
imp 1744 83
imp 1745 83
imp 1729 1746
imp 1747 83
imp 1748 83
imp 1725 1749
imp 1750 83
imp 1751 83
all 1752
imp 1753 83
imp 1754 83
all 1755
imp 1756 83
imp 1757 83
all 1758
imp 1759 83
imp 1721 1760
imp 1719 1761
imp 1717 1762
imp 1715 1763
imp 520 83
= 17 51
imp 1766 83
= 17 223
imp 1768 83
= 17 1320
imp 1770 83
= 112 294
imp 1772 83
all 1773
imp 1774 83
= 25 294
imp 1776 83
all 1777
imp 1778 83
= 285 1
imp 1780 83
= 285 614
imp 1781 1782
imp 1783 83
imp 1662 1784
imp 1785 83
imp 1786 83
imp 552 1787
imp 1788 83
imp 1789 83
imp 1631 1790
imp 1791 83
imp 1792 83
imp 1627 1793
imp 1794 83
imp 1795 83
imp 1779 1796
imp 1797 83
imp 1798 83
imp 1775 1799
imp 1800 83
imp 1801 83
all 1802
imp 1803 83
imp 1804 83
all 1805
imp 1806 83
imp 1807 83
all 1808
imp 1809 83
imp 1771 1810
imp 1769 1811
imp 1767 1812
imp 1765 1813
* 1320 5
= 1815 1
* 1320 51
= 1817 1
+ 51 51
+ 51 1819
+ 51 1820
= 1320 1
+ 1820 51
= 1823 1
+ 1819 51
+ 51 1825
= 1826 476
+ 1819 1
+ 51 476
= 1828 1829
+ 51 5
+ 1831 1
+ 51 8
= 1832 1833
all 1834
spec 23 51 1703
spec 1835 51 1836
spec 1830 51 1837
refl 1826
law 1839
subst 1827 1825 1820 1838 1840
+ 1820 1
+ 51 1828
= 1842 1843
spec 1835 1819 1836
spec 1844 51 1845
subst 1824 1826 1821 1841 1846
s 1820
= 1 1823
+ 1820 0
s 1850
= 1851 192
add0 1820
law 1853
refl 1851
law 1855
subst 1852 1850 1820 1854 1856
addS 1820 0
law 1858
subst 1824 1851 1848 1857 1859
refl 1823
law 1861
subst 1849 1823 1848 1860 1862
= 1320 192
= 1319 1
s 1819
= 1 1825
= 1825 1
+ 1819 0
s 1869
= 1870 192
add0 1819
law 1872
refl 1870
law 1874
subst 1871 1869 1819 1873 1875
addS 1819 0
law 1877
subst 1868 1870 1866 1876 1878
refl 1825
law 1880
subst 1867 1825 1866 1879 1881
= 1319 192
= 1 1819
= 1819 1
+ 51 0
s 1886
= 1887 192
add0 51
law 1889
refl 1887
law 1891
subst 1888 1886 51 1890 1892
addS 51 0
law 1894
subst 1885 1887 223 1893 1895
refl 1819
law 1897
subst 1884 1819 223 1896 1898
refl 1319
law 1900
subst 1883 223 1819 1899 1901
subst 1865 1866 1825 1882 1902
subst 1865 1825 1820 1838 1903
refl 1320
law 1905
subst 1864 1319 1820 1904 1906
subst 1822 1848 1823 1863 1907
subst 1822 1823 1821 1847 1908
subst 1604 1320 1821 1909 1906
* 1821 51
= 1911 1
* 51 51
* 1820 51
+ 1913 1914
= 1915 1
+ 51 1914
= 1917 476
= 1914 1
* 1819 51
+ 1913 1920
= 1921 1
+ 51 1920
= 1923 476
= 1920 1
+ 1913 1913
= 1926 1
+ 51 1913
= 1928 476
spec 56 51 1703
refl 1928
law 1931
subst 1929 1913 51 1930 1932
+ 1 1913
= 1926 1934
refl 1926
law 1936
subst 1935 1913 51 1930 1937
subst 1927 1928 1819 1933 1938
* 1819 1
+ 55 55
= 1940 1941
* 1831 1
+ 55 59
= 1943 1944
all 1945
spec 80 51 1703
spec 1946 51 1947
spec 1942 51 1948
subst 1925 1926 1819 1939 1949
refl 1923
law 1951
subst 1924 1920 1819 1950 1952
+ 1 1920
= 1921 1954
refl 1921
law 1956
subst 1955 1913 51 1930 1957
subst 1922 1923 1820 1953 1958
* 1820 1
+ 55 1940
= 1960 1961
spec 1946 1819 1947
spec 1962 51 1963
subst 1919 1921 1820 1959 1964
refl 1917
law 1966
subst 1918 1914 1820 1965 1967
+ 1 1914
= 1915 1969
refl 1915
law 1971
subst 1970 1913 51 1930 1972
subst 1916 1917 1821 1968 1973
* 1821 1
+ 55 1960
= 1975 1976
spec 1946 1820 1947
spec 1977 51 1978
subst 1912 1915 1821 1974 1979
= 1817 52
refl 1817
law 1982
subst 1981 1320 1821 1909 1983
subst 1818 1911 1821 1980 1984
subst 1818 1821 1320 1910 1985
= 1815 1321
refl 1321
law 1988
subst 1987 1 51 1703 1989
subst 1816 1817 1320 1986 1990
+ 5 5
+ 17 17
= 1993 1
+ 631 5
+ 1992 17
= 1996 1
+ 631 631
+ 1992 1992
= 1999 1
+ 1 631
+ 1 2001
= 1 1815
* 1821 5
= 2004 1
* 1820 5
+ 313 2006
= 2007 1
+ 1 1960
+ 5 2006
= 2010 8
= 2006 1
* 1819 5
+ 313 2013
= 2014 1
+ 1 1940
+ 5 2013
= 2017 8
= 2013 1
+ 313 313
= 2020 1
+ 1 55
+ 5 313
= 2023 8
spec 56 1 1703
refl 2022
law 2026
subst 2024 55 1 2025 2027
+ 1 313
= 2020 2029
refl 1941
law 2031
subst 2030 55 1 2025 2032
subst 2021 2022 631 2028 2033
spec 1942 1 1948
subst 2019 1941 631 2034 2035
refl 2016
law 2037
subst 2018 1940 631 2036 2038
+ 1 2013
= 2014 2040
refl 1961
law 2042
subst 2041 55 1 2025 2043
subst 2015 2016 2001 2039 2044
spec 1962 1 1963
subst 2012 1961 2001 2045 2046
refl 2009
law 2048
subst 2011 1960 2001 2047 2049
+ 1 2006
= 2007 2051
refl 1976
law 2053
subst 2052 55 1 2025 2054
subst 2008 2009 2002 2050 2055
spec 1977 1 1978
subst 2005 1976 2002 2056 2057
= 1815 64
subst 2059 1320 1821 1909 1989
subst 1816 1975 2002 2058 2060
subst 2003 1321 2002 2061 1989
+ 1992 1
+ 5 8
= 2063 2064
spec 23 1 1703
spec 22 1 2066
spec 2065 631 2067
subst 2000 2002 1321 2062 2068
= 1996 2063
refl 1995
law 2071
subst 2070 5 631 1703 2072
subst 1997 1998 1321 2069 2073
= 1993 42
refl 1992
law 2076
subst 2075 5 631 1703 2077
subst 1994 1995 1321 2074 2078
subst 1663 1992 1321 2079 1703
subst 1663 1321 1320 1991 2080
mp 1770 1703 2081
intro 2082
* 1320 0
= 2084 1
* 1821 0
mul0 1821
law 2087
* 1 0
= 2084 2089
refl 2084
law 2091
subst 2090 1320 1821 1909 2092
subst 2085 2086 0 2088 2093
subst 1987 1 0 1703 1989
subst 1816 2084 0 2094 2095
subst 1663 1321 0 2096 2080
mp 520 1703 2097
intro 2098
mp 191 1703 2099
mp 235 2083 2100
intro 2101
dne 2102
intro 2103
spec 1426 1 1703
mp 1422 1703 1703
intro 2106
intro 2107
mp 1425 2105 2108
intro 2109
dne 2110
subst 472 17 1321 2080 1703
mp 1421 2111 2112
mp 627 2104 2113
mp 1814 1703 2114
intro 2115
gen 2116
mp 634 1703 2117
intro 2118
dne 2119
intro 2120
spec 1101 1 1703
mp 1097 1703 1703
intro 2123
intro 2124
mp 1100 2122 2125
intro 2126
dne 2127
mp 1096 2128 1703
mp 635 2121 2129
mp 1764 1703 2130
intro 2131
spec 1317 1 1703
mp 1089 2133 1703
mp 1313 1703 1703
intro 2135
intro 2136
mp 1315 2134 2137
intro 2138
dne 2139
mp 468 2140 1703
mp 1234 2141 1703
= 111 0
imp 2143 83
= 111 51
imp 2145 83
= 111 223
imp 2147 83
= 111 1320
imp 2149 83
= 112 1632
imp 2151 83
all 2152
imp 2153 83
= 25 1632
imp 2155 83
all 2156
imp 2157 83
= 294 1
imp 2159 83
= 294 614
imp 2160 2161
imp 2162 83
imp 1662 2163
imp 2164 83
imp 2165 83
imp 552 2166
imp 2167 83
imp 2168 83
imp 1631 2169
imp 2170 83
imp 2171 83
imp 1627 2172
imp 2173 83
imp 2174 83
imp 2158 2175
imp 2176 83
imp 2177 83
imp 2154 2178
imp 2179 83
imp 2180 83
all 2181
imp 2182 83
imp 2183 83
all 2184
imp 2185 83
imp 2186 83
all 2187
imp 2188 83
imp 2150 2189
imp 2148 2190
imp 2146 2191
imp 2144 2192
= 127 294
imp 2194 83
all 2195
imp 2196 83
= 312 126
imp 2198 83
all 2199
imp 2200 83
= 59 285
imp 2202 83
all 2203
imp 2204 83
= 1 126
imp 1234 2206
imp 2205 2207
all 2208
imp 2209 83
imp 2201 2210
imp 2211 83
= 126 1085
imp 2213 83
all 2214
imp 2215 83
* 5 401
s 2217
+ 2218 1
= 2219 353
imp 2220 83
all 2221
imp 2222 83
+ 358 2217
= 126 2224
imp 2225 83
all 2226
imp 2227 83
imp 2228 83
imp 2223 2229
imp 2230 83
imp 346 2231
imp 331 2232
all 2233
all 2234
imp 2235 389
imp 2236 83
imp 2237 83
imp 327 2238
imp 2239 83
imp 2240 83
all 2241
imp 2242 83
imp 2243 83
all 2244
imp 2245 83
imp 2246 1784
imp 2247 83
imp 2248 83
imp 552 2249
imp 2250 83
imp 2251 83
imp 2216 2252
imp 2253 83
imp 2254 83
imp 2212 2255
imp 2256 83
imp 2257 83
imp 1779 2258
imp 2259 83
imp 2260 83
imp 2197 2261
imp 2262 83
imp 2263 83
all 2264
imp 2265 83
imp 2266 83
all 2267
imp 2268 83
spec 2187 5 1703
spec 2267 1 1703
= 8 126
imp 2272 83
all 2273
imp 2274 83
= 111 17
imp 2276 83
* 223 17
= 111 2278
imp 2277 2279
imp 2280 83
imp 1275 2281
imp 2282 83
imp 2283 83
imp 480 2284
imp 2285 83
imp 2286 83
imp 1244 2287
imp 2288 83
imp 2289 83
imp 1240 2290
imp 2291 83
imp 2292 83
imp 2275 2293
imp 2294 83
imp 2295 83
imp 1613 2296
imp 2297 83
spec 1752 17 1703
= 127 5
imp 2300 83
all 2301
imp 2302 83
imp 2303 120
imp 1609 2304
= 127 17
imp 2306 83
all 2307
imp 2308 83
imp 107 2303
imp 2309 2310
all 2311
spec 124 5 1703
spec 2312 17 2313
spec 2305 111 2314
mp 1296 2315 1703
= 8 285
imp 2317 83
all 2318
imp 2319 83
+ 17 0
add0 17
law 2322
+ 228 1
= 2324 5
imp 2325 83
all 2326
imp 2327 83
refl 111
law 2329
subst 2206 111 1993 1703 2330
= 2 111
imp 2332 83
all 2333
imp 2334 83
= 112 111
imp 2336 83
all 2337
imp 2338 83
= 127 126
imp 2340 83
all 2341
imp 2342 83
+ 126 5
= 2324 2344
imp 2345 83
all 2346
imp 2347 83
imp 96 2348
imp 2343 2349
+ 285 1
= 2351 285
imp 2352 83
all 2353
imp 2354 83
+ 285 17
+ 2356 1
+ 285 5
= 2357 2358
imp 2359 83
all 2360
imp 2361 83
imp 107 2362
imp 2355 2363
all 2364
+ 294 1
= 2366 111
imp 2367 83
all 2368
imp 2369 83
+ 294 17
+ 2371 1
= 2372 134
imp 2373 83
all 2374
imp 2375 83
imp 107 2376
imp 2370 2377
all 2378
all 2379
spec 143 17 1703
spec 2380 17 2381
spec 2365 0 2382
spec 2350 17 2383
spec 91 17 1703
mp 2339 2384 2385
spec 96 17 1703
mp 2335 2386 2387
subst 2328 1993 111 2331 2388
subst 2320 2321 17 2323 2389
mp 1609 2316 2390
mp 1613 1703 2391
imp 2303 107
imp 1613 2393
spec 124 1 1703
spec 123 17 2395
spec 2394 111 2396
mp 1300 2397 1703
mp 1609 2398 2390
mp 2275 1703 2399
mp 1240 1703 1703
mp 1244 1703 1703
= 0 1
imp 2403 83
imp 2404 480
imp 96 2405
spec 209 0 1703
spec 2406 1 2407
spec 96 1 1703
mp 96 2408 2409
= 1248 314
imp 2411 83
all 2412
imp 2413 83
+ 319 285
= 17 2415
imp 2416 83
all 2417
imp 2418 83
imp 2419 83
imp 2414 2420
imp 2421 83
imp 2422 83
imp 1198 2423
imp 2424 83
imp 2425 83
imp 327 2426
imp 2427 83
imp 2428 83
all 2429
imp 2430 83
imp 2431 83
all 2432
imp 2433 83
imp 1179 1648
all 2435
all 2436
imp 2437 1211
imp 2438 83
imp 2439 83
imp 327 2440
imp 2441 83
imp 2442 83
all 2443
imp 2444 83
imp 2445 83
all 2446
imp 2447 83
imp 2448 235
spec 1224 5 1703
spec 2449 17 2450
imp 289 1648
all 2452
all 2453
s 294
+ 2455 1
= 2456 1250
imp 2457 83
all 2458
imp 2459 83
+ 1255 294
= 17 2461
imp 2462 83
all 2463
imp 2464 83
imp 2465 83
imp 2460 2466
imp 2467 83
imp 2468 83
imp 2454 2469
imp 2470 83
imp 2471 83
imp 327 2472
imp 2473 83
imp 2474 83
all 2475
imp 2476 83
imp 2477 83
all 2478
imp 2479 83
subst 2480 1 0 1703 1703
mp 2434 2451 2481
mp 1766 1703 2482
intro 2483
refl 0
law 2485
subst 190 0 1 1703 2486
mp 190 2484 2487
intro 2488
mp 2404 2410 2489
mp 480 1703 2490
mp 1275 1703 1703
= 1 1525
= 1525 1
* 1819 17
* 1819 111
= 2496 1
* 51 17
+ 2498 2498
* 51 111
+ 2500 2500
= 2501 1
+ 17 2498
+ 111 2500
= 2504 112
spec 56 17 1703
refl 2503
law 2507
subst 2505 2498 17 2506 2508
+ 1 2500
= 2501 2510
refl 2499
law 2512
subst 2511 2498 17 2506 2513
subst 2502 2503 1993 2509 2514
spec 1942 17 1948
subst 2497 2499 1993 2515 2516
* 1 111
= 1525 2518
refl 2278
law 2520
subst 2519 223 1819 1899 2521
subst 2494 2495 1993 2517 2522
subst 2493 2278 1993 2523 2521
subst 1730 1993 2278 2524 1703
intro 2525
mp 2280 2492 2526
intro 2527
mp 2283 2491 2528
intro 2529
mp 2286 2402 2530
intro 2531
mp 2289 2401 2532
intro 2533
mp 2292 2400 2534
intro 2535
mp 2295 2392 2536
intro 2537
mp 2298 2299 2538
intro 2539
mp 1754 2271 2540
intro 2541
mp 2269 2270 2542
intro 2543
intro 2544
intro 2545
intro 2546
intro 2547
intro 2548
intro 2492
intro 2550
mp 1277 1703 2551
intro 2552
dne 2553
mp 1275 2549 2554
intro 2555
intro 2402
intro 2557
mp 1277 1703 2558
intro 2559
dne 2560
mp 1244 2556 2561
intro 2562
mp 1278 1703 1703
intro 2564
intro 2565
mp 1280 1703 2566
intro 2567
dne 2568
mp 1278 2563 2569
intro 2570
intro 2401
intro 2572
mp 1280 1703 2573
intro 2574
dne 2575
mp 1240 2571 2576
intro 2577
mp 1281 1703 1703
intro 2579
intro 2580
mp 1301 1703 2581
intro 2582
dne 2583
mp 1281 2578 2584
intro 2585
mp 1300 1703 1703
intro 2587
intro 2588
mp 1301 1703 2589
intro 2590
dne 2591
mp 1300 2586 2592
intro 2593
mp 1302 1703 1703
intro 2595
intro 2596
mp 1304 1703 2597
intro 2598
dne 2599
mp 1302 2594 2600
intro 2601
mp 1296 1703 1703
intro 2603
intro 2604
mp 1304 1703 2605
intro 2606
dne 2607
mp 1296 2602 2608
intro 2609
mp 1305 2610 1703
mp 2193 1703 2611
intro 2612
gen 2613
mp 1307 1703 2614
intro 2615
dne 2616
mp 1814 1703 2617
intro 2618
gen 2619
mp 1310 2142 2620
intro 2621
dne 2622
intro 2623
= 1992 1
= 1831 1
refl 223
law 2627
subst 1602 223 1819 1899 2628
= 1831 476
refl 476
law 2631
subst 2630 1 51 1703 2632
subst 2626 1819 223 2629 2633
= 1992 13
refl 631
law 2636
subst 2635 1 51 1703 2637
subst 2625 476 223 2634 2638
subst 751 631 223 2639 1703
mp 1718 1703 2640
intro 2641
mp 1234 2624 2642
intro 2643
spec 1600 1 1703
mp 1089 2645 1703
mp 1596 1703 1703
intro 2647
intro 2648
mp 1598 2646 2649
intro 2650
dne 2651
mp 1593 1703 1703
intro 2653
intro 2654
mp 1595 2652 2655
intro 2656
dne 2657
mp 1589 1703 1703
intro 2659
intro 2660
mp 1592 2658 2661
intro 2662
dne 2663
mp 1588 2664 1703
mp 468 2644 2665
intro 2666
= 1 1070
= 1070 1
= 1070 64
refl 614
law 2671
subst 2670 223 1819 1899 2672
subst 2669 1940 631 2036 2673
subst 2668 614 631 2674 2672
subst 751 631 614 2675 1703
subst 468 5 614 2676 1703
mp 1588 2667 2677
mp 1764 1703 2678
intro 2679
mp 1096 2132 2680
intro 2681
dne 2682
mp 1764 1703 2683
intro 2684
gen 2685
mp 634 1703 2686
intro 2687
dne 2688
intro 2689
mp 635 2690 2129
mp 1697 1703 2691
intro 2692
= 127 285
imp 2694 83
all 2695
imp 2696 83
imp 2246 1734
imp 2698 83
imp 2699 83
imp 552 2700
imp 2701 83
imp 2702 83
imp 2216 2703
imp 2704 83
imp 2705 83
imp 2212 2706
imp 2707 83
imp 2708 83
imp 1729 2709
imp 2710 83
imp 2711 83
imp 2697 2712
imp 2713 83
imp 2714 83
all 2715
imp 2716 83
imp 2717 83
all 2718
imp 2719 83
spec 1808 5 1703
spec 2718 1 1703
= 17 17
imp 2723 83
= 17 2278
imp 2724 2725
imp 2726 83
imp 1275 2727
imp 2728 83
imp 2729 83
imp 480 2730
imp 2731 83
imp 2732 83
imp 1244 2733
imp 2734 83
imp 2735 83
imp 1240 2736
imp 2737 83
imp 2738 83
imp 1300 2739
imp 2740 83
imp 2741 83
imp 1296 2742
imp 2743 83
spec 1685 17 1703
refl 17
law 2746
mp 2723 1703 2747
intro 2748
dne 2749
intro 2750
mp 2726 2492 2751
intro 2752
mp 2729 2491 2753
intro 2754
mp 2732 2402 2755
intro 2756
mp 2735 2401 2757
intro 2758
mp 2738 2587 2759
intro 2760
mp 2741 2603 2761
intro 2762
mp 2744 2745 2763
intro 2764
mp 1687 2722 2765
intro 2766
mp 2720 2721 2767
intro 2768
intro 2769
intro 2770
intro 2771
intro 2772
intro 2773
mp 1275 2774 2554
intro 2775
mp 1244 2776 2561
intro 2777
mp 1278 2778 2569
intro 2779
mp 1240 2780 2576
intro 2781
mp 1281 2782 2584
intro 2783
mp 1300 2784 2592
intro 2785
mp 1302 2786 2600
intro 2787
mp 1296 2788 2608
intro 2789
mp 1305 2790 1703
mp 1814 1703 2791
intro 2792
gen 2793
mp 1307 1703 2794
intro 2795
dne 2796
mp 1764 1703 2797
intro 2798
gen 2799
mp 1310 2142 2800
intro 2801
dne 2802
mp 1697 1703 2803
intro 2804
mp 1096 2693 2805
intro 2806
dne 2807
intro 2808
spec 474 1 1703
mp 191 2810 1703
mp 472 2811 1703
mp 468 2809 2812
mp 1697 1703 2813
intro 2814
mp 1604 1703 1703
intro 2816
dne 2817
intro 2818
intro 2819
intro 2820
intro 2821
mp 1697 1703 2822
intro 2823
mp 1605 2815 2824
intro 2825
dne 2826
mp 1697 1703 2827
intro 2828
mp 1602 1703 1703
intro 2830
dne 2831
intro 2832
intro 2833
intro 2834
mp 1697 1703 2835
intro 2836
mp 1603 2829 2837
intro 2838
dne 2839
mp 1697 1703 2840
intro 2841
mp 235 1703 1703
intro 2843
dne 2844
intro 2845
intro 2846
mp 1697 1703 2847
intro 2848
mp 1234 2842 2849
intro 2850
dne 2851
mp 1697 1703 2852
intro 2853
mp 190 1703 1703
intro 2855
dne 2856
intro 2857
mp 1697 1703 2858
intro 2859
mp 191 2854 2860
intro 2861
dne 2862
intro 2863
intro 2864
intro 2865
intro 2866
gen 2867
mp 1702 1714 2868
intro 2869
s 2498
= 715 2871
imp 2872 83
all 2873
imp 2874 83
* 1 2871
+ 2876 126
= 111 2877
imp 2878 83
all 2879
imp 2880 83
imp 2881 83
imp 2875 2882
imp 2883 83
= 7 2871
imp 2885 83
all 2886
imp 2887 83
+ 2876 5
= 111 2889
imp 2890 83
all 2891
imp 2892 83
imp 2893 83
imp 2888 2894
imp 2895 83
imp 2896 1663
imp 2884 2897
s 2500
= 168 2899
imp 2900 83
all 2901
imp 2902 83
* 1 2899
+ 2904 17
= 126 2905
imp 2906 83
all 2907
imp 2908 83
imp 2909 83
imp 2903 2910
imp 2911 83
= 7 2899
imp 2913 83
all 2914
imp 2915 83
+ 2904 5
= 126 2917
imp 2918 83
all 2919
imp 2920 83
imp 2921 83
imp 2916 2922
imp 2923 83
imp 2924 103
imp 2912 2925
all 2926
= 294 1149
imp 2928 83
all 2929
imp 2930 83
imp 2931 83
imp 1147 2932
imp 2933 83
= 294 1161
imp 2935 83
all 2936
imp 2937 83
imp 2938 83
imp 1160 2939
imp 2940 83
imp 2941 103
imp 2934 2942
all 2943
all 2944
all 2945
spec 1174 5 1703
spec 2946 1 2947
spec 1172 0 2948
spec 2927 17 2949
spec 2898 51 2950
mp 1210 2951 1703
mp 327 2952 1703
intro 2953
mp 1210 1703 1703
intro 2955
intro 2956
mp 1212 1703 2957
intro 2958
dne 2959
mp 1210 2954 2960
intro 2961
mp 1198 1703 1703
intro 2963
intro 2964
mp 1212 1703 2965
intro 2966
dne 2967
mp 1198 2962 2968
intro 2969
mp 1213 1703 1703
intro 2971
intro 2972
mp 1215 1703 2973
intro 2974
dne 2975
mp 1213 2970 2976
intro 2977
mp 327 1703 1703
intro 2979
intro 2980
mp 1215 1703 2981
intro 2982
dne 2983
mp 327 2978 2984
intro 2985
mp 1216 2986 1703
mp 1766 1703 2987
intro 2988
gen 2989
mp 1218 1703 2990
intro 2991
dne 2992
mp 1716 1703 2993
intro 2994
gen 2995
mp 1221 1703 2996
intro 2997
dne 2998
intro 2999
gen 3000
gen 3001
mp 1225 2870 3002
intro 3003
* 1143 1
+ 3005 5
= 3006 285
imp 3007 83
all 3008
imp 3009 83
imp 3010 83
imp 1160 3011
imp 3012 83
+ 3005 17
= 3014 285
imp 3015 83
all 3016
imp 3017 83
imp 3018 83
imp 1147 3019
imp 3020 83
* 373 285
s 3022
= 372 3023
imp 3024 83
all 3025
imp 3026 83
* 3023 1
+ 3028 111
= 3029 294
imp 3030 83
all 3031
imp 3032 83
imp 3033 83
imp 3027 3034
imp 3035 83
= 7 3023
imp 3037 83
all 3038
imp 3039 83
+ 3028 5
= 3041 294
imp 3042 83
all 3043
imp 3044 83
imp 3045 83
imp 3040 3046
imp 3047 83
imp 3048 751
imp 3036 3049
* 716 294
s 3051
= 168 3052
imp 3053 83
all 3054
imp 3055 83
* 3052 1
+ 3057 17
= 3058 1632
imp 3059 83
all 3060
imp 3061 83
imp 3062 83
imp 3056 3063
imp 3064 83
= 7 3052
imp 3066 83
all 3067
imp 3068 83
+ 3057 5
= 3070 1632
imp 3071 83
all 3072
imp 3073 83
imp 3074 83
imp 3069 3075
imp 3076 83
imp 3077 103
imp 3065 3078
all 3079
= 1107 401
imp 3081 83
all 3082
imp 3083 83
imp 3084 83
imp 1106 3085
imp 3086 83
= 493 401
imp 3088 83
all 3089
imp 3090 83
imp 3091 83
imp 491 3092
imp 3093 83
imp 3094 103
imp 3087 3095
all 3096
all 3097
spec 1126 126 1703
spec 3098 332 3099
spec 3080 5 3100
spec 3050 1 3101
* 1 3023
+ 3103 5
= 294 3104
imp 3105 83
all 3106
imp 3107 83
imp 3108 83
imp 3040 3109
imp 3110 83
imp 3111 3048
* 167 294
s 3113
= 7 3114
imp 3115 83
all 3116
imp 3117 83
* 1 3114
+ 3119 5
= 1632 3120
imp 3121 83
all 3122
imp 3123 83
imp 3124 83
imp 3118 3125
imp 3126 83
* 3114 1
+ 3128 5
= 3129 1632
imp 3130 83
all 3131
imp 3132 83
imp 3133 83
imp 3118 3134
imp 3135 83
imp 3127 3136
all 3137
= 401 339
imp 3139 83
all 3140
imp 3141 83
imp 3142 83
imp 337 3143
imp 3144 83
= 1129 401
imp 3146 83
all 3147
imp 3148 83
imp 3149 83
imp 337 3150
imp 3151 83
imp 3145 3152
all 3153
all 3154
spec 1140 126 1703
spec 3155 111 3156
spec 3138 17 3157
spec 3112 5 3158
mp 1156 3159 1703
mp 3021 3102 3160
spec 3112 1 3158
mp 1168 3162 1703
mp 3013 3161 3163
intro 3164
intro 3165
gen 3166
gen 3167
gen 3168
gen 3169
gen 3170
mp 1175 3004 3171
intro 3172
mp 337 1703 1703
intro 3174
intro 3175
mp 345 1703 3176
intro 3177
dne 3178
mp 337 1703 3179
mp 343 1703 1703
intro 3181
intro 3182
mp 345 1703 3183
intro 3184
dne 3185
spec 3016 1 1703
* 1143 5
+ 3188 17
= 3189 1
= 1 285
refl 126
law 3192
subst 3191 126 339 1703 3193
= 3189 42
= 3005 1148
spec 66 333 1703
spec 3196 1 3197
refl 1129
law 3199
subst 3195 1128 338 3198 3200
subst 3190 339 126 3194 3201
mp 1130 3187 3202
intro 3203
mp 3018 1703 3204
intro 3205
gen 3206
mp 342 3186 3207
intro 3208
dne 3209
mp 1133 3180 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 1141 3173 3217
intro 3218
imp 725 83
all 3220
+ 374 17
= 721 3222
+ 1 126
+ 1 111
= 3224 3225
= 126 111
imp 3226 3227
+ 1 285
= 3229 13
= 285 5
imp 3230 3231
all 3232
spec 46 111 1703
spec 3233 17 3234
spec 3228 374 3235
* 716 17
+ 3237 126
= 3238 1
* 716 1
+ 3240 111
+ 3237 111
= 3241 3242
imp 1300 751
imp 120 3244
spec 213 5 1703
spec 3245 1 3246
= 372 716
imp 3248 83
all 3249
imp 3250 83
= 715 2455
imp 3252 83
all 3253
imp 3254 83
* 716 5
+ 3256 111
= 3257 294
+ 3240 126
= 3259 294
imp 3260 203
imp 3258 3261
imp 3255 3262
s 1632
= 1248 3264
imp 3265 83
all 3266
imp 3267 83
* 2455 5
+ 3269 126
= 3270 1632
* 2455 1
+ 3272 285
= 3273 1632
imp 3274 203
imp 3271 3275
imp 3268 3276
all 3277
s 401
= 2456 3279
imp 3280 83
all 3281
imp 3282 83
* 3264 5
+ 3284 285
= 3285 401
* 3264 1
+ 3287 17
= 3288 401
imp 3289 203
imp 3286 3290
imp 3283 3291
all 3292
all 3293
s 417
= 715 3295
imp 3296 83
all 3297
imp 3298 83
* 3279 5
+ 3300 111
= 3301 417
* 3279 1
+ 3303 17
= 3304 417
imp 3305 203
imp 3302 3306
imp 3299 3307
all 3308
all 3309
all 3310
= 721 347
= 724 347
imp 3313 203
imp 3312 3314
imp 720 3315
all 3316
all 3317
all 3318
all 3319
spec 733 285 1703
spec 3320 126 3321
spec 3311 17 3322
spec 3294 111 3323
spec 3278 1 3324
spec 3263 5 3325
mp 3251 3326 1703
mp 725 3327 1703
mp 722 3328 1703
mp 107 3247 3329
= 1248 2455
imp 3331 83
all 3332
imp 3333 83
= 3238 294
= 3241 294
imp 3336 1300
imp 3335 3337
imp 3334 3338
= 2456 3264
imp 3340 83
all 3341
imp 3342 83
+ 3269 285
= 3344 1632
+ 3272 126
= 3346 1632
imp 3347 203
imp 3345 3348
imp 3343 3349
all 3350
+ 3264 1
= 3352 3279
imp 3353 83
all 3354
imp 3355 83
+ 3284 294
= 3357 401
imp 3358 3290
imp 3356 3359
all 3360
all 3361
spec 3311 111 3322
spec 3362 17 3363
spec 3351 5 3364
spec 3339 1 3365
mp 720 3366 1703
mp 722 3367 1703
mp 725 3368 1703
mp 203 3330 3369
refl 5
law 3371
subst 581 5 1 3370 3372
refl 1
law 3374
subst 608 1 5 3373 3375
refl 3222
law 3377
subst 3243 5 1 3376 3378
= 1 3257
refl 724
law 3381
subst 3380 724 285 1703 3382
subst 2159 724 3222 3379 3383
subst 3239 285 3222 3384 1703
mp 3223 3236 3385
mp 2276 1703 3386
intro 3387
gen 3388
mp 3221 1703 3389
intro 3390
dne 3391
mp 37 1703 3392
intro 3393
gen 3394
mp 1110 1703 3395
intro 3396
dne 3397
intro 3398
mp 1118 1703 1703
intro 3400
intro 3401
mp 1120 1703 3402
intro 3403
dne 3404
mp 1118 3399 3405
intro 3406
mp 491 1703 1703
intro 3408
intro 3409
mp 1120 1703 3410
intro 3411
dne 3412
mp 491 3407 3413
intro 3414
mp 1121 3415 1703
intro 3416
mp 1111 1703 1703
intro 3418
intro 3419
mp 1113 1703 3420
intro 3421
dne 3422
mp 1111 3417 3423
intro 3424
mp 1106 1703 1703
intro 3426
intro 3427
mp 1113 1703 3428
intro 3429
dne 3430
mp 1106 3425 3431
intro 3432
mp 1114 3433 1703
intro 3434
intro 3435
gen 3436
gen 3437
gen 3438
gen 3439
mp 1127 3219 3440
intro 3441
spec 1094 1 1703
mp 1090 1703 1703
intro 3444
intro 3445
mp 1093 3443 3446
intro 3447
dne 3448
mp 1061 3449 1703
mp 1089 1703 3450
intro 3451
dne 3452
intro 3453
mp 1097 1703 3454
mp 1091 1703 1703
intro 3456
intro 3457
mp 1093 3443 3458
intro 3459
dne 3460
mp 1089 3461 1703
mp 635 3462 1703
intro 3463
intro 3464
mp 1098 3455 3465
intro 3466
gen 3467
mp 1102 3442 3468
intro 3469
imp 607 190
+ 1070 1
= 3472 17
imp 3473 83
imp 227 3474
imp 3475 83
imp 3476 83
all 3477
imp 3478 83
imp 613 3479
imp 3480 83
imp 3471 3481
imp 3482 83
imp 3483 83
all 3484
spec 560 1 1703
spec 559 223 3486
imp 607 581
= 615 111
imp 3489 83
all 3490
imp 3491 83
imp 3492 83
imp 227 3493
imp 3494 83
imp 613 3495
imp 3496 83
imp 3488 3497
imp 3498 83
imp 3499 83
all 3500
imp 1045 83
all 3502
imp 3503 83
spec 602 5 1703
spec 3504 223 3505
= 17 1071
spec 1629 5 1703
+ 2278 51
= 1 3509
= 3509 1
imp 607 521
+ 2278 1
= 3513 111
imp 3514 83
imp 227 3515
imp 3516 83
imp 3517 83
all 3518
imp 3519 83
imp 613 3520
imp 3521 83
imp 3512 3522
imp 3523 83
imp 607 520
+ 1525 1
= 3526 126
imp 3527 83
imp 227 3528
imp 3529 83
imp 3530 83
all 3531
imp 3532 83
imp 613 3533
imp 3534 83
imp 3525 3535
imp 3536 83
imp 607 562
= 615 126
imp 3539 83
all 3540
imp 3541 83
imp 3542 83
imp 227 3543
imp 3544 83
imp 613 3545
imp 3546 83
imp 3538 3547
imp 3548 83
imp 3549 3514
imp 3537 3550
= 3513 285
imp 3552 83
imp 227 3553
imp 3554 83
imp 3555 83
all 3556
imp 3557 83
imp 613 3558
imp 3559 83
imp 3512 3560
imp 3561 83
imp 607 2206
= 615 285
imp 3564 83
all 3565
imp 3566 83
imp 3567 83
imp 227 3568
imp 3569 83
imp 613 3570
imp 3571 83
imp 3563 3572
imp 3573 83
= 3472 126
imp 3574 3575
imp 3562 3576
all 3577
= 531 294
imp 3579 83
imp 530 3580
imp 3581 83
imp 3582 83
all 3583
imp 3584 83
imp 526 3585
imp 3586 83
imp 522 3587
imp 3588 83
imp 520 3191
= 564 294
imp 3591 83
all 3592
imp 3593 83
imp 3594 83
imp 267 3595
imp 3596 83
imp 526 3597
imp 3598 83
imp 3590 3599
imp 3600 83
= 506 285
imp 3601 3602
imp 3589 3603
all 3604
all 3605
spec 774 17 1703
spec 3606 223 3607
spec 3578 5 3608
spec 3551 1 3609
mp 3524 3610 1703
mp 3499 3611 1703
= 3509 3513
imp 3549 235
= 111 631
imp 3615 83
all 3616
imp 3617 83
imp 3618 83
all 3614
imp 3619 3620
imp 3620 3619
imp 3622 83
imp 3621 3623
spec 1068 17 1703
mp 3621 1703 1703
intro 3626
intro 3627
mp 3624 3625 3628
intro 3629
dne 3630
mp 3619 3631 1703
spec 3614 1 3632
mp 3499 3633 1703
subst 608 1 51 3634 3375
refl 1071
law 3636
subst 3613 51 1 3635 3637
subst 3511 3472 17 3612 3638
subst 3510 1071 17 3639 3637
mp 3507 3508 3640
intro 3641
mp 1631 1703 3642
intro 3643
gen 3644
mp 3501 3506 3645
intro 3646
dne 3647
mp 1244 1703 3648
intro 3649
gen 3650
mp 3485 3487 3651
intro 3652
dne 3653
intro 3654
mp 1090 1703 3655
= 17 631
imp 3657 83
all 3658
imp 3659 83
imp 3660 83
subst 581 5 1085 1703 3372
spec 1083 1 1703
subst 1061 1085 5 3662 3663
mp 3661 1703 3664
intro 3665
gen 3666
mp 1088 1703 3667
intro 3668
dne 3669
intro 3670
mp 1091 3656 3671
intro 3672
gen 3673
mp 1095 3470 3674
intro 3675
spec 1077 1 1703
imp 1082 1076
imp 1076 1082
imp 3679 83
imp 3678 3680
spec 644 1085 1703
mp 3678 1703 1703
intro 3683
intro 3684
mp 3681 3682 3685
intro 3686
dne 3687
mp 1082 3688 1703
mp 1076 3677 3689
intro 3690
gen 3691
mp 1084 3676 3692
intro 3693
= 614 3509
imp 3695 83
spec 1074 5 1703
spec 3696 1 3697
mp 1072 3698 1703
mp 83 1703 3699
intro 3700
gen 3701
mp 1074 1703 3702
intro 3703
dne 3704
intro 3705
gen 3706
mp 1078 3694 3707
intro 3708
imp 203 83
s 3509
+ 3711 1
= 3712 3509
imp 3713 83
all 3714
imp 3715 83
spec 180 1071 1703
+ 3509 1
= 3718 3509
imp 3719 83
all 3720
imp 3721 83
+ 1525 51
s 3723
+ 3724 1
= 3725 3723
imp 3726 83
all 3727
imp 3728 83
+ 3723 1
= 3730 5
imp 3731 83
all 3732
imp 3733 83
= 3725 5
imp 3735 83
all 3736
imp 3737 83
imp 3734 3738
imp 3729 3739
+ 1534 51
s 3741
+ 3742 1
= 3743 17
imp 3744 83
all 3745
imp 3746 83
= 3743 5
imp 3748 83
all 3749
imp 3750 83
imp 107 3751
imp 3747 3752
all 3753
s 1071
spec 124 3755 1703
spec 3754 1071 3756
spec 3740 1071 3757
* 223 167
+ 3759 1
= 3760 3509
imp 3761 83
all 3762
imp 3763 83
= 3712 3759
imp 3765 83
all 3766
imp 3767 83
* 223 371
= 3725 3769
imp 3770 83
all 3771
imp 3772 83
+ 3769 1
= 3774 5
imp 3775 83
all 3776
imp 3777 83
imp 3778 3738
imp 3773 3779
* 223 6
spec 3754 3781 3756
spec 3780 1071 3782
= 3755 3781
= 3711 1
imp 3785 3738
spec 109 3755 1703
spec 3786 3781 3787
+ 51 1992
+ 51 3789
= 1 3759
= 3759 1
* 1819 1831
+ 51 17
* 1819 3794
= 3795 1
+ 1831 1831
+ 3794 3794
= 3798 1
+ 5 1831
+ 51 3800
+ 17 3794
+ 51 3802
= 3803 476
+ 17 476
+ 51 25
= 3805 3806
+ 111 8
+ 5 112
= 3808 3809
all 3810
spec 34 5 1703
spec 3811 51 3812
spec 3807 5 3813
refl 3801
law 3815
subst 3804 3800 3789 3814 3816
+ 3794 1
= 3818 3806
spec 1835 5 1836
spec 3819 1831 3820
subst 3799 3801 3790 3817 3821
* 51 1831
+ 3823 3823
* 51 3794
+ 3825 3825
= 3826 1
+ 1831 3823
+ 3794 3825
= 3829 3818
= 3825 1
+ 1913 313
+ 1913 2498
= 3833 1
+ 51 313
+ 51 2498
= 3836 476
spec 56 5 1703
refl 3835
law 3839
subst 3837 313 5 3838 3840
+ 1 2498
= 3833 3842
refl 3832
law 3844
subst 3843 1913 51 1930 3845
subst 3834 3835 1831 3841 3846
* 51 476
+ 1913 55
= 3848 3849
* 51 8
+ 313 55
= 3851 3852
all 3853
spec 74 51 1703
spec 3854 51 3855
spec 3850 5 3856
subst 3831 3832 1831 3847 3857
refl 3828
law 3859
subst 3830 3823 1831 3858 3860
+ 1 3825
= 3826 3862
refl 3824
law 3864
subst 3863 3823 1831 3858 3865
subst 3827 3828 3797 3861 3866
spec 1942 1831 1948
subst 3796 3824 3797 3867 3868
subst 3796 3797 3790 3822 3869
* 1819 6
* 1819 167
= 3872 1940
= 167 1
+ 5 51
= 25 42
spec 15 5 1703
spec 3876 51 3877
+ 17 51
= 1 3879
= 3879 1
+ 5 0
s 3882
s 2321
= 3884 192
add0 5
law 3886
refl 3883
law 3888
subst 3885 3882 5 3887 3889
addS 5 0
law 3891
subst 3881 3883 6 3890 3892
refl 3875
law 3894
subst 3880 3875 6 3893 3895
subst 3874 3875 1831 3878 3896
refl 3871
law 3898
subst 3873 6 1831 3897 3899
* 1 167
= 3759 3901
refl 3781
law 3903
subst 3902 223 1819 1899 3904
subst 3792 3871 3793 3900 3905
subst 3792 3793 3790 3870 3906
subst 3791 3781 3790 3907 3904
+ 3789 51
+ 51 1993
+ 3910 51
= 3911 1
+ 1992 51
+ 51 3913
+ 1993 51
+ 51 3915
= 3916 476
= 3915 1
+ 5 3875
+ 17 3879
= 3920 25
refl 3919
law 3922
subst 3921 3875 1831 3878 3923
+ 1993 1
+ 17 25
= 3925 3926
= 158 3808
all 3928
spec 23 5 1703
spec 3929 5 3930
spec 3927 51 3931
subst 3918 3919 3800 3924 3932
subst 3918 3800 3789 3814 3933
refl 3914
law 3935
subst 3917 3913 3789 3934 3936
+ 3910 1
+ 51 3925
= 3938 3939
spec 1835 1992 1836
spec 3940 51 3941
subst 3912 3914 3790 3937 3942
s 3789
= 1 3911
+ 3789 0
s 3946
+ 3910 0
s 3948
= 3949 192
add0 3789
law 3951
refl 3947
law 3953
subst 3950 3946 3789 3952 3954
addS 3789 0
law 3956
subst 3912 3947 3944 3955 3957
refl 3909
law 3959
subst 3945 3909 3944 3958 3960
= 3711 192
+ 1 51
= 3509 3963
= 2278 1
= 2495 1
= 2499 1
= 2503 25
refl 2023
law 3969
subst 3968 313 5 3838 3970
= 2499 3842
refl 2020
law 3973
subst 3972 313 5 3838 3974
subst 3967 2023 1992 3971 3975
spec 1942 5 1948
subst 3966 2020 1992 3976 3977
* 1 17
= 2278 3979
refl 1070
law 3981
subst 3980 223 1819 1899 3982
subst 3965 2013 1992 3978 3983
subst 3964 1070 1992 3984 3637
subst 3511 3913 3789 3934 3985
refl 3755
law 3987
subst 3962 1071 3789 3986 3988
subst 3785 3944 3909 3961 3989
subst 3785 3909 3790 3943 3990
subst 3785 3790 3781 3908 3991
mp 3784 3788 3992
mp 3768 3783 3993
= 3472 3509
imp 3995 83
all 3996
imp 3997 83
= 3760 1070
imp 3999 83
all 4000
imp 4001 83
= 3774 2278
imp 4003 83
all 4004
imp 4005 83
= 3513 5
imp 4007 83
all 4008
imp 4009 83
imp 4010 3778
imp 4006 4011
* 223 373
+ 4013 1
= 4014 17
imp 4015 83
all 4016
imp 4017 83
= 4014 5
imp 4019 83
all 4020
imp 4021 83
imp 107 4022
imp 4018 4023
all 4024
spec 124 3781 1703
spec 4025 614 4026
spec 4012 1071 4027
= 312 223
imp 4029 83
all 4030
imp 4031 83
= 372 5
imp 4033 83
all 4034
imp 4035 83
= 3774 1070
imp 4037 83
all 4038
imp 4039 83
imp 4036 4040
imp 4032 4041
= 3513 1070
imp 4043 83
all 4044
imp 4045 83
imp 107 4046
imp 4032 4047
all 4048
= 3513 147
imp 4050 83
all 4051
imp 4052 83
imp 107 4053
imp 1617 4054
all 4055
all 4056
spec 156 223 1703
spec 4057 223 4058
spec 4049 6 4059
spec 4042 1 4060
spec 91 223 1703
mp 4032 4061 4062
spec 713 1 1703
spec 712 5 4064
mp 3710 4065 1703
mp 185 4063 4066
mp 4002 4028 4067
imp 2669 4010
spec 109 614 1703
spec 4069 1071 4070
mp 1072 4071 1703
mp 3998 4068 4072
mp 3764 3994 4073
mp 3716 3758 4074
spec 91 1071 1703
mp 3722 4075 4076
mp 3716 3717 4077
mp 83 1703 4078
intro 4079
s 2278
+ 4081 1
= 4082 2278
imp 4083 83
all 4084
imp 4085 83
spec 180 1070 1703
= 3513 2278
imp 4088 83
all 4089
imp 4090 83
s 1525
+ 4092 1
= 4093 1525
imp 4094 83
all 4095
imp 4096 83
= 3526 5
imp 4098 83
all 4099
imp 4100 83
= 4093 5
imp 4102 83
all 4103
imp 4104 83
imp 4101 4105
imp 4097 4106
s 1534
+ 4108 1
= 4109 17
imp 4110 83
all 4111
imp 4112 83
= 4109 5
imp 4114 83
all 4115
imp 4116 83
imp 107 4117
imp 4113 4118
all 4119
s 1070
spec 124 4121 1703
spec 4120 1070 4122
spec 4107 1070 4123
= 3472 2278
imp 4125 83
all 4126
imp 4127 83
= 4082 1070
imp 4129 83
all 4130
imp 4131 83
= 4093 2278
imp 4133 83
all 4134
imp 4135 83
imp 4010 4105
imp 4136 4137
spec 4120 614 4122
spec 4138 1070 4139
= 4121 614
= 4081 1
imp 4142 4105
spec 109 4121 1703
spec 4143 614 4144
subst 2668 614 1071 1703 2672
subst 3510 1071 3789 3986 3637
s 1992
= 1 3915
+ 1992 0
s 4150
+ 1993 0
s 4152
= 4153 192
add0 1992
law 4155
refl 4151
law 4157
subst 4154 4150 1992 4156 4158
addS 1992 0
law 4160
subst 3918 4151 4148 4159 4161
refl 3913
law 4163
subst 4149 3913 4148 4162 4164
= 4081 192
refl 4121
law 4167
subst 4166 1070 1992 3984 4168
subst 4142 4148 3913 4165 4169
subst 4142 3913 3789 3934 4170
subst 4142 3789 1071 4147 4171
subst 4142 1071 614 4146 4172
mp 4141 4145 4173
mp 4132 4140 4174
spec 4049 1 4059
spec 4048 5 4176
mp 4032 4177 4062
mp 203 4178 1703
mp 4128 4175 4179
mp 4086 4124 4180
spec 91 1070 1703
mp 4091 4181 4182
mp 4086 4087 4183
mp 83 1703 4184
intro 4185
mp 3710 4080 4186
intro 4187
dne 4188
intro 4189
gen 4190
gen 4191
mp 1075 3709 4192
intro 4193
imp 3499 627
spec 629 5 1703
spec 4195 1 4196
mp 626 4197 1703
= 614 17
imp 4199 83
all 4200
imp 4201 83
imp 3660 4202
imp 4202 3660
imp 4204 83
imp 4203 4205
spec 644 5 1703
mp 4204 1703 1703
intro 4208
intro 4209
mp 4206 4207 4210
intro 4211
dne 4212
imp 190 4202
imp 4202 190
imp 4215 83
imp 4214 4216
= 614 111
imp 4218 83
all 4219
imp 4220 83
imp 190 4221
imp 4221 190
imp 4223 83
imp 4222 4224
imp 4225 83
imp 3499 4226
= 70 126
imp 4228 83
all 4229
imp 4230 83
imp 190 4231
imp 4231 190
imp 4233 83
imp 4232 4234
imp 4235 83
imp 1045 4236
all 4237
spec 1023 5 1703
spec 4238 223 4239
spec 4227 1 4240
mp 626 4241 1703
mp 4214 1703 1703
intro 4243
intro 4244
mp 4217 4242 4245
intro 4246
dne 4247
mp 190 4248 1703
mp 4202 4213 4249
mp 3660 1703 4250
intro 4251
mp 191 4198 4252
intro 4253
gen 4254
intro 4255
mp 1064 1703 4256
imp 626 83
all 4258
spec 602 1 1703
spec 601 223 4260
= 0 51
= 476 51
imp 4263 83
all 4264
imp 4265 83
imp 480 2404
spec 188 0 1703
spec 4267 51 4268
spec 486 0 1703
mp 4266 4269 4270
imp 3499 235
spec 4272 1 1703
mp 626 4273 1703
imp 3499 190
all 4275
imp 3660 4276
imp 4276 3660
imp 4278 83
imp 4277 4279
spec 1059 5 1703
mp 4277 1703 1703
intro 4282
intro 4283
mp 4280 4281 4284
intro 4285
dne 4286
mp 3660 4287 1703
spec 4275 1 4288
mp 626 4289 1703
subst 608 1 0 4290 3375
subst 2403 1 51 4274 4291
mp 4262 4271 4292
mp 83 1703 4293
intro 4294
gen 4295
mp 4259 4261 4296
intro 4297
dne 4298
intro 4299
intro 4300
mp 1065 4257 4301
intro 4302
gen 4303
mp 1069 4194 4304
intro 4305
+ 17 1070
+ 0 614
= 4307 4308
imp 4309 83
all 4310
imp 4311 83
imp 4312 83
all 4313
imp 4314 83
+ 111 69
+ 0 70
= 4316 4317
imp 4318 83
all 4319
imp 4320 83
imp 4321 83
all 4322
imp 4323 83
imp 598 190
all 4325
imp 480 4326
imp 4324 4327
spec 1051 1 1703
spec 1050 0 4329
spec 4328 223 4330
imp 639 4315
spec 832 223 1703
spec 4332 1 4333
spec 644 1 1703
mp 640 1703 1703
intro 4336
intro 4337
mp 643 4335 4338
intro 4339
dne 4340
mp 635 4341 1703
mp 639 4334 4342
mp 4315 4331 4343
= 1819 223
spec 611 51 1703
mp 4345 4346 2629
intro 4347
mp 613 4344 4348
intro 4349
mp 1055 1703 4350
mp 641 1703 1703
intro 4352
intro 4353
mp 643 4335 4354
intro 4355
dne 4356
imp 4315 639
spec 688 223 1703
spec 4358 1 4359
+ 111 1070
= 4361 4308
imp 4362 83
all 4363
imp 4364 83
imp 4365 83
all 4366
imp 4367 83
+ 126 1070
+ 17 614
= 4369 4370
imp 4371 83
all 4372
imp 4373 83
imp 4374 83
all 4375
imp 4376 83
spec 4275 1 1703
mp 626 4378 1703
+ 111 614
= 4307 4380
imp 4381 83
all 4382
imp 4383 83
imp 4384 83
all 4385
imp 4386 83
= 4361 4370
imp 4388 83
all 4389
imp 4390 83
imp 4391 83
all 4392
imp 4393 83
imp 4394 4387
all 4395
spec 710 223 1703
spec 4396 1 4397
spec 4395 5 4398
+ 126 614
= 4307 4400
imp 4401 83
all 4402
imp 4403 83
imp 4404 83
all 4405
imp 4406 83
imp 3499 4407
+ 285 219
= 674 4409
imp 4410 83
all 4411
imp 4412 83
imp 4413 83
all 4414
imp 4415 83
imp 1045 4416
all 4417
spec 786 5 1703
spec 4418 223 4419
spec 4408 1 4420
mp 626 4421 1703
mp 4387 4399 4422
subst 4377 1 0 4379 4423
mp 4368 1703 4424
intro 4425
gen 4426
mp 4259 4261 4427
intro 4428
dne 4429
mp 4315 4360 4430
mp 639 4357 4431
intro 4432
mp 1056 4351 4433
intro 4434
gen 4435
mp 1060 4306 4436
intro 4437
= 372 17
imp 4439 83
all 4440
imp 4441 83
= 168 126
imp 4443 83
all 4444
imp 4445 83
imp 530 103
imp 4446 4447
imp 885 4448
all 4449
spec 875 5 1703
spec 4450 1 4451
spec 873 17 4452
+ 285 147
= 4454 776
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
all 4459
imp 4460 83
+ 294 270
= 690 4462
imp 4463 83
all 4464
imp 4465 83
imp 4466 83
all 4467
imp 4468 83
+ 294 268
= 4470 691
imp 4471 83
all 4472
imp 4473 83
imp 4474 83
all 4475
imp 4476 83
imp 4477 698
imp 4469 4478
+ 126 295
= 4480 1478
imp 4481 83
all 4482
imp 4483 83
imp 4484 83
all 4485
imp 4486 83
+ 17 297
= 1493 4488
imp 4489 83
all 4490
imp 4491 83
imp 4492 83
all 4493
imp 4494 83
= 4480 4488
imp 4496 83
all 4497
imp 4498 83
imp 4499 83
all 4500
imp 4501 83
imp 4495 4502
imp 4487 4503
all 4504
all 4505
spec 897 5 1703
spec 4506 1 4507
spec 895 111 4508
spec 4479 17 4509
imp 520 2206
= 564 285
imp 4512 83
all 4513
imp 4514 83
imp 4515 83
imp 267 4516
imp 4517 83
imp 526 4518
imp 4519 83
imp 4511 4520
imp 4521 83
= 699 4462
imp 4523 83
all 4524
imp 4525 83
imp 4526 83
all 4527
imp 4528 83
imp 4522 4529
imp 521 3191
= 587 294
imp 4532 83
all 4533
imp 4534 83
imp 4535 83
imp 586 4536
imp 4537 83
imp 552 4538
imp 4539 83
imp 4531 4540
imp 4541 83
+ 1632 219
= 674 4543
imp 4544 83
all 4545
imp 4546 83
imp 4547 83
all 4548
imp 4549 83
imp 4542 4550
all 4551
spec 786 111 1703
spec 4552 5 4553
spec 4530 1 4554
mp 1045 4555 1703
mp 4416 4510 4556
mp 4461 4557 1703
mp 783 4453 4558
mp 1042 1703 1703
intro 4560
intro 4561
mp 1044 1703 4562
intro 4563
dne 4564
= 476 371
imp 4566 83
all 4567
imp 4568 83
= 476 373
imp 4570 83
all 4571
imp 4572 83
= 715 5
imp 4574 83
all 4575
imp 4576 83
imp 4577 480
imp 4573 4578
imp 107 480
imp 552 4580
all 4581
spec 124 51 1703
spec 4582 167 4583
spec 4579 5 4584
imp 96 486
spec 174 0 1703
spec 4586 17 4587
mp 2335 4588 2387
mp 4569 4585 4589
mp 4442 4590 1703
mp 552 4565 4591
mp 586 1703 1703
intro 4593
intro 4594
mp 1040 4592 4595
intro 4596
dne 4597
mp 586 4559 4598
mp 4442 4599 1703
intro 4600
gen 4601
intro 4602
intro 4603
gen 4604
gen 4605
gen 4606
mp 1052 4438 4607
intro 4608
+ 126 147
= 4610 675
imp 4611 83
all 4612
imp 4613 83
imp 4614 83
all 4615
imp 4616 83
+ 0 270
= 699 4618
imp 4619 83
all 4620
imp 4621 83
imp 4622 83
all 4623
imp 4624 83
imp 4625 663
spec 688 5 1703
spec 4626 17 4627
+ 285 268
= 4629 691
imp 4630 83
all 4631
imp 4632 83
imp 4633 83
all 4634
imp 4635 83
+ 17 800
= 4637 813
imp 4638 83
all 4639
imp 4640 83
imp 4641 83
all 4642
imp 4643 83
imp 885 4644
all 4645
spec 710 5 1703
spec 4646 1 4647
spec 708 17 4648
+ 285 270
= 699 4650
imp 4651 83
all 4652
imp 4653 83
imp 4654 83
all 4655
imp 4656 83
imp 575 4657
imp 521 2206
= 587 285
imp 4660 83
all 4661
imp 4662 83
imp 4663 83
imp 586 4664
imp 4665 83
imp 552 4666
imp 4667 83
imp 4659 4668
imp 4669 83
+ 294 219
= 674 4671
imp 4672 83
all 4673
imp 4674 83
imp 4675 83
all 4676
imp 4677 83
imp 4670 4678
all 4679
spec 786 17 1703
spec 4680 5 4681
spec 4658 1 4682
mp 598 4683 1703
mp 783 4649 4684
subst 4636 1 0 1703 4685
mp 4617 4628 4686
intro 4687
mp 1016 1703 4688
imp 520 190
= 564 0
imp 4691 83
all 4692
imp 4693 83
imp 4694 83
imp 267 4695
imp 4696 83
imp 526 4697
imp 4698 83
imp 4690 4699
imp 4700 83
imp 4701 83
all 4702
imp 1008 83
all 4704
imp 4705 83
spec 602 0 1703
spec 4706 5 4707
imp 2143 190
= 476 126
imp 4710 83
all 4711
imp 4712 83
+ 270 5
= 4714 0
imp 4715 83
all 4716
imp 4717 83
imp 4718 83
imp 530 4719
imp 4720 83
imp 4713 4721
imp 4722 83
imp 4709 4723
imp 4724 83
imp 4725 190
spec 1010 17 1703
spec 4726 1 4727
mp 4701 4728 1703
= 4629 4618
imp 4730 83
all 4731
imp 4732 83
imp 4733 83
all 4734
imp 4735 83
imp 4736 103
imp 103 4736
imp 4738 83
imp 4737 4739
= 17 126
imp 2143 4741
= 372 126
imp 4743 83
all 4744
imp 4745 83
+ 270 111
= 4747 285
imp 4748 83
all 4749
imp 4750 83
imp 4751 83
imp 4746 4752
imp 4753 83
imp 4713 4754
imp 4755 83
imp 4742 4756
imp 4757 83
+ 294 800
+ 0 803
= 4759 4760
imp 4761 83
all 4762
imp 4763 83
imp 4764 83
all 4765
imp 4766 83
imp 4767 751
imp 751 4767
imp 4769 83
imp 4768 4770
imp 4771 83
imp 4725 4772
imp 4758 4773
= 5 285
imp 926 4775
= 933 294
imp 4777 83
all 4778
imp 4779 83
imp 4780 83
imp 289 4781
imp 4782 83
imp 932 4783
imp 4784 83
imp 4776 4785
imp 4786 83
imp 926 190
= 946 0
imp 4789 83
all 4790
imp 4791 83
imp 4792 83
imp 293 4793
imp 4794 83
imp 932 4795
imp 4796 83
imp 4788 4797
imp 4798 83
+ 1632 295
+ 0 297
= 4800 4801
imp 4802 83
all 4803
imp 4804 83
imp 4805 83
all 4806
imp 4807 83
imp 4808 103
imp 103 4808
imp 4810 83
imp 4809 4811
imp 4812 83
imp 4799 4813
imp 4787 4814
all 4815
= 285 0
= 5 294
imp 4817 4818
= 476 294
imp 4820 83
all 4821
imp 4822 83
+ 297 17
= 4824 1632
imp 4825 83
all 4826
imp 4827 83
imp 4828 83
imp 331 4829
imp 4830 83
imp 4823 4831
imp 4832 83
imp 4819 4833
imp 4834 83
imp 4817 581
= 7 294
imp 4837 83
all 4838
imp 4839 83
+ 297 5
= 4841 111
imp 4842 83
all 4843
imp 4844 83
imp 4845 83
imp 4840 4846
imp 4847 83
imp 4823 4848
imp 4849 83
imp 4836 4850
imp 4851 83
* 1632 5
+ 401 4853
* 1632 1
+ 126 4855
= 4854 4856
imp 4857 83
all 4858
imp 4859 83
imp 4860 83
all 4861
imp 4862 83
imp 4863 103
imp 103 4863
imp 4865 83
imp 4864 4866
imp 4867 83
imp 4852 4868
imp 4835 4869
all 4870
all 4871
= 294 0
imp 4873 927
= 476 1632
imp 4875 83
all 4876
imp 4877 83
= 168 1632
imp 4879 83
all 4880
imp 4881 83
+ 4855 17
= 4883 126
imp 4884 83
all 4885
imp 4886 83
imp 4887 83
imp 4882 4888
imp 4889 83
imp 4878 4890
imp 4891 83
imp 4874 4892
imp 4893 83
imp 4873 581
= 7 1632
imp 4896 83
all 4897
imp 4898 83
+ 4855 5
= 4900 111
imp 4901 83
all 4902
imp 4903 83
imp 4904 83
imp 4899 4905
imp 4906 83
imp 4878 4907
imp 4908 83
imp 4895 4909
imp 4910 83
+ 285 402
+ 126 404
= 4912 4913
imp 4914 83
all 4915
imp 4916 83
imp 4917 83
all 4918
imp 4919 83
imp 4920 103
imp 103 4920
imp 4922 83
imp 4921 4923
imp 4924 83
imp 4911 4925
imp 4894 4926
all 4927
all 4928
all 4929
spec 977 17 1703
spec 4930 111 4931
spec 4872 0 4932
spec 4816 5 4933
spec 4774 1 4934
mp 991 4935 1703
mp 4701 4936 1703
mp 4737 1703 1703
intro 4938
intro 4939
mp 4740 4937 4940
intro 4941
dne 4942
= 219 126
imp 4944 83
all 4945
imp 4946 83
= 270 5
imp 4948 83
all 4949
imp 4950 83
= 4637 4760
imp 4952 83
all 4953
imp 4954 83
imp 4955 83
all 4956
imp 4957 83
imp 4951 4958
spec 832 17 1703
spec 4959 111 4960
mp 4947 4961 1703
mp 4736 4943 4962
subst 751 1 0 4729 4963
mp 521 1703 4964
intro 4965
gen 4966
mp 4703 4708 4967
intro 4968
dne 4969
intro 4970
mp 1017 4689 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
mp 1024 4609 4977
intro 4978
= 0 0
imp 521 4980
+ 70 0
= 4982 0
imp 4983 83
all 4984
imp 4985 83
imp 4986 83
imp 552 4987
imp 4988 83
imp 552 4989
imp 4990 83
imp 4981 4991
imp 4992 83
= 980 0
imp 4994 83
all 4995
imp 4996 83
imp 4997 83
imp 263 4998
imp 4999 83
imp 526 5000
imp 5001 83
imp 522 5002
imp 5003 83
imp 4701 103
imp 5004 5005
imp 2143 521
+ 270 17
= 5008 0
imp 5009 83
all 5010
imp 5011 83
imp 5012 83
imp 4446 5013
imp 5014 83
imp 4713 5015
imp 5016 83
imp 5007 5017
imp 5018 83
imp 4725 103
imp 5019 5020
all 5021
all 5006
all 5023
spec 996 0 1703
spec 5024 5 5025
spec 5022 1 5026
spec 5006 0 5027
mp 1008 5028 1703
intro 2486
mp 4981 1703 5030
mp 552 1703 1703
* 5 0
+ 5033 0
= 5034 0
spec 4984 0 1703
* 17 0
+ 5037 0
= 5038 1
+ 0 0
add0 0
law 5041
+ 1 0
= 5038 5043
mul0 5
law 5045
refl 5034
law 5047
subst 5044 5033 0 5046 5048
subst 5039 5040 0 5042 5049
mp 5035 5036 5050
intro 5051
mp 4986 5032 5052
intro 5053
intro 5054
mp 4990 5031 5055
intro 5056
mp 4993 5029 5057
intro 5058
gen 5059
gen 5060
mp 1011 4979 5061
intro 5062
imp 4746 982
imp 5064 83
= 5008 285
imp 5066 83
all 5067
imp 5068 83
imp 5069 83
imp 4446 5070
imp 5071 83
imp 738 5067
imp 5073 83
imp 103 2277
= 715 285
imp 5076 83
all 5077
imp 5078 83
+ 268 111
= 5080 285
imp 5081 83
imp 5079 5082
imp 5083 83
= 1248 294
imp 5085 83
all 5086
imp 5087 83
* 285 17
+ 5089 126
= 5090 294
imp 5091 83
imp 5088 5092
imp 5093 83
+ 800 1
= 5095 294
imp 5096 83
imp 4840 5097
imp 5098 83
imp 37 1731
imp 5100 83
imp 5099 5101
imp 5094 5102
= 2456 1632
imp 5104 83
all 5105
imp 5106 83
* 294 111
+ 5108 285
= 5109 1632
imp 5110 83
imp 5107 5111
imp 5112 83
+ 295 1
= 5114 1632
imp 5115 83
imp 4899 5116
imp 5117 83
imp 750 1781
imp 5119 83
imp 5118 5120
imp 5113 5121
all 5122
= 372 401
imp 5124 83
all 5125
imp 5126 83
* 1632 126
+ 5128 17
= 5129 401
imp 5130 83
imp 5127 5131
imp 5132 83
= 7 401
imp 5134 83
all 5135
imp 5136 83
+ 4853 1
= 5138 401
imp 5139 83
imp 5137 5140
imp 5141 83
= 126 5
imp 5143 752
imp 5144 83
imp 5142 5145
imp 5133 5146
all 5147
all 5148
= 372 417
imp 5150 83
all 5151
imp 5152 83
* 401 111
+ 5154 17
= 5155 417
imp 5156 83
imp 5153 5157
imp 5158 83
= 7 417
imp 5160 83
all 5161
imp 5162 83
+ 402 1
= 5164 417
imp 5165 83
imp 5163 5166
imp 5167 83
imp 5168 754
imp 5159 5169
all 5170
all 5171
all 5172
= 740 347
imp 5174 83
imp 738 5175
imp 5176 83
= 745 347
imp 5178 83
imp 293 5179
imp 5180 83
imp 5181 754
imp 5177 5182
all 5183
all 5184
all 5185
all 5186
spec 761 285 1703
spec 5187 126 5188
spec 5173 5 5189
spec 5149 111 5190
spec 5123 1 5191
spec 5103 17 5192
mp 5084 5193 1703
mp 5074 5194 1703
mp 2276 1703 1703
intro 5196
intro 5197
mp 5075 5195 5198
intro 5199
dne 5200
intro 5201
mp 738 1703 1703
mp 5066 5203 1703
intro 5204
mp 5074 5202 5205
mp 2276 1703 5206
intro 5207
gen 5208
mp 5068 1703 5209
intro 5210
dne 5211
intro 5212
mp 5069 1703 1703
intro 5214
intro 5215
mp 5071 1703 5216
intro 5217
dne 5218
mp 5069 5213 5219
intro 5220
mp 4446 1703 1703
intro 5222
intro 5223
mp 5071 1703 5224
intro 5225
dne 5226
mp 4446 5221 5227
intro 5228
= 5 126
imp 2143 5230
imp 4713 5072
imp 5232 83
imp 5231 5233
mp 5232 1703 1703
intro 5235
intro 5236
mp 5234 1703 5237
intro 5238
dne 5239
= 0 111
imp 5241 83
= 2 126
imp 5243 83
all 5244
imp 5245 83
spec 2406 111 2407
spec 96 111 1703
mp 5246 5247 5248
subst 190 0 111 1703 2486
mp 2143 1703 5250
intro 5251
mp 5242 5249 5252
mp 4713 5240 5253
mp 5072 5229 5254
intro 5255
mp 4746 1703 1703
mp 981 5257 1703
intro 5258
mp 5065 5256 5259
mp 37 1703 5260
intro 5261
gen 5262
mp 983 1703 5263
intro 5264
dne 5265
intro 5266
mp 984 1703 1703
intro 5268
intro 5269
mp 986 1703 5270
intro 5271
dne 5272
mp 984 5267 5273
intro 5274
mp 263 1703 1703
intro 5276
intro 5277
mp 986 1703 5278
intro 5279
dne 5280
mp 263 5275 5281
intro 5282
mp 988 1703 1703
intro 5284
intro 5285
mp 990 1703 5286
intro 5287
dne 5288
= 0 17
imp 5290 83
spec 2406 17 2407
mp 2335 5292 2387
subst 190 0 17 1703 2486
mp 520 1703 5294
intro 5295
mp 5291 5293 5296
mp 526 5289 5297
mp 987 5283 5298
mp 103 1703 5299
intro 5300
mp 563 1703 1703
intro 5302
intro 5303
mp 574 1703 5304
intro 5305
dne 5306
mp 520 5307 1703
subst 608 1 111 5308 3375
mp 979 1703 1703
intro 5310
intro 5311
mp 990 1703 5312
intro 5313
dne 5314
mp 520 5315 1703
subst 751 111 1 5309 5316
mp 103 1703 5317
intro 5318
mp 1765 5301 5319
intro 5320
dne 5321
intro 5322
intro 5323
gen 5324
gen 5325
gen 5326
gen 5327
mp 997 5063 5328
intro 5329
imp 926 83
+ 126 4853
+ 17 4855
= 5332 5333
imp 5334 83
all 5335
imp 5336 83
imp 5337 83
all 5338
imp 5339 83
= 372 294
imp 5341 83
all 5342
imp 5343 83
imp 4840 751
imp 5344 5345
imp 5340 5346
+ 111 402
+ 17 404
= 5348 5349
imp 5350 83
all 5351
imp 5352 83
imp 5353 83
all 5354
imp 5355 83
imp 4899 103
imp 4882 5357
imp 5356 5358
all 5359
spec 875 126 1703
spec 5360 5 5361
spec 5347 1 5362
= 958 4488
imp 5364 83
all 5365
imp 5366 83
imp 5367 83
all 5368
imp 5369 83
+ 294 4855
= 5332 5371
imp 5372 83
all 5373
imp 5374 83
imp 5375 83
all 5376
imp 5377 83
+ 294 4853
= 5379 5333
imp 5380 83
all 5381
imp 5382 83
imp 5383 83
all 5384
imp 5385 83
imp 5386 5340
imp 5378 5387
+ 111 404
= 4912 5389
imp 5390 83
all 5391
imp 5392 83
imp 5393 83
all 5394
imp 5395 83
= 4912 5349
imp 5397 83
all 5398
imp 5399 83
imp 5400 83
all 5401
imp 5402 83
imp 5356 5403
imp 5396 5404
all 5405
* 417 5
+ 126 5407
* 417 1
+ 111 5409
= 5408 5410
imp 5411 83
all 5412
imp 5413 83
imp 5414 83
all 5415
imp 5416 83
+ 111 5407
+ 17 5409
= 5418 5419
imp 5420 83
all 5421
imp 5422 83
imp 5423 83
all 5424
imp 5425 83
= 5408 5419
imp 5427 83
all 5428
imp 5429 83
imp 5430 83
all 5431
imp 5432 83
imp 5426 5433
imp 5417 5434
all 5435
all 5436
spec 897 126 1703
spec 5437 5 5438
spec 5406 111 5439
spec 5388 1 5440
imp 4817 2206
= 4841 285
imp 5443 83
all 5444
imp 5445 83
imp 5446 83
imp 4840 5447
imp 5448 83
imp 4823 5449
imp 5450 83
imp 5442 5451
imp 5452 83
+ 17 4853
= 5454 5371
imp 5455 83
all 5456
imp 5457 83
imp 5458 83
all 5459
imp 5460 83
imp 5453 5461
spec 4552 126 4553
spec 5462 5 5463
mp 944 5464 1703
mp 1501 5441 5465
+ 285 4855
= 5379 5467
imp 5468 83
all 5469
imp 5470 83
imp 5471 83
all 5472
imp 5473 83
+ 285 4853
= 5475 5333
imp 5476 83
all 5477
imp 5478 83
imp 5479 83
all 5480
imp 5481 83
imp 5482 5386
imp 5474 5483
+ 1632 402
= 5485 5389
imp 5486 83
all 5487
imp 5488 83
imp 5489 83
all 5490
imp 5491 83
= 5485 5349
imp 5493 83
all 5494
imp 5495 83
imp 5496 83
all 5497
imp 5498 83
imp 5356 5499
imp 5492 5500
all 5501
spec 5437 111 5438
spec 5502 17 5503
spec 5484 1 5504
mp 966 5505 1703
+ 111 4853
= 5507 5333
imp 5508 83
all 5509
imp 5510 83
imp 5511 83
all 5512
imp 5513 83
+ 111 4855
= 5454 5515
imp 5516 83
all 5517
imp 5518 83
imp 5519 83
all 5520
imp 5521 83
imp 5514 5522
= 403 5389
imp 5524 83
all 5525
imp 5526 83
imp 5527 83
all 5528
imp 5529 83
imp 5356 5530
all 5531
spec 710 126 1703
spec 5532 1 5533
spec 5523 17 5534
imp 4817 562
= 4841 126
imp 5537 83
all 5538
imp 5539 83
imp 5540 83
imp 4840 5541
imp 5542 83
imp 4823 5543
imp 5544 83
imp 5536 5545
imp 5546 83
= 5454 5467
imp 5548 83
all 5549
imp 5550 83
imp 5551 83
all 5552
imp 5553 83
imp 5547 5554
spec 4680 126 4681
spec 5555 1 5556
mp 957 5557 1703
mp 1509 5535 5558
mp 4502 5506 5559
mp 5370 5466 5560
mp 4495 5363 5561
mp 941 1703 1703
intro 5563
intro 5564
mp 943 1703 5565
intro 5566
dne 5567
= 0 126
imp 5569 83
= 2 285
imp 5571 83
all 5572
imp 5573 83
spec 2406 126 2407
spec 96 126 1703
mp 5574 5575 5576
subst 190 0 126 1703 2486
mp 926 1703 5578
intro 5579
mp 5570 5577 5580
mp 932 5568 5581
mp 289 1703 1703
intro 5583
intro 5584
mp 939 5582 5585
intro 5586
dne 5587
mp 289 5562 5588
mp 954 1703 1703
intro 5590
intro 5591
mp 956 1703 5592
intro 5593
dne 5594
mp 932 5595 5581
mp 293 1703 1703
intro 5597
intro 5598
mp 952 5596 5599
intro 5600
dne 5601
mp 293 5589 5602
mp 103 1703 5603
intro 5604
mp 945 1703 1703
intro 5606
intro 5607
mp 956 1703 5608
intro 5609
dne 5610
mp 926 5611 1703
subst 608 1 17 5612 3375
+ 285 909
+ 126 48
= 5614 5615
imp 5616 83
all 5617
imp 5618 83
imp 5619 83
all 5620
imp 5621 83
imp 5622 2276
imp 2276 5622
imp 5624 83
imp 5623 5625
+ 294 909
= 5627 911
imp 5628 83
all 5629
imp 5630 83
imp 5631 83
all 5632
imp 5633 83
imp 5634 1730
imp 1730 5634
imp 5636 83
imp 5635 5637
imp 5638 83
spec 924 111 1703
spec 5639 17 5640
mp 5623 1703 1703
intro 5642
intro 5643
mp 5626 5641 5644
intro 5645
dne 5646
+ 294 69
+ 285 70
= 5648 5649
imp 5650 83
all 5651
imp 5652 83
imp 5653 83
all 5654
imp 5655 83
subst 5656 126 0 1703 1703
mp 5622 5647 5657
subst 1730 17 1 5613 5658
mp 928 1703 1703
intro 5660
intro 5661
mp 943 1703 5662
intro 5663
dne 5664
mp 926 5665 1703
subst 751 111 1 5659 5666
mp 103 1703 5667
intro 5668
mp 5331 5605 5669
intro 5670
dne 5671
intro 5672
mp 967 1703 5673
= 1493 959
imp 5675 83
all 5676
imp 5677 83
imp 5678 83
all 5679
imp 5680 83
= 5379 4856
imp 5682 83
all 5683
imp 5684 83
imp 5685 83
all 5686
imp 5687 83
imp 5340 5386
imp 5688 5689
spec 5502 5 5503
spec 5690 17 5691
= 5454 4856
imp 5693 83
all 5694
imp 5695 83
imp 5696 83
all 5697
imp 5698 83
imp 5340 5699
spec 5532 5 5533
spec 5700 111 5701
mp 1501 5702 5465
mp 1485 5692 5703
subst 581 5 1 1703 3372
subst 5554 1 5 5705 5558
mp 5681 5704 5706
intro 5707
mp 968 5674 5708
intro 5709
intro 5710
intro 5711
gen 5712
gen 5713
gen 5714
gen 5715
gen 5716
mp 978 5330 5717
intro 5718
* 0 17
+ 126 5720
= 5721 1
= 910 1
= 910 112
spec 49 1 1703
refl 911
law 5726
subst 5724 48 0 5725 5727
subst 5723 2321 17 2323 5728
subst 5722 911 17 5729 1703
= 1 5721
add0 111
law 5732
= 5721 127
spec 49 5 1703
refl 910
law 5736
subst 5734 909 0 5735 5737
subst 5722 237 111 5733 5738
subst 5731 910 111 5739 5737
subst 1730 910 17 5730 5740
mp 2276 1703 5741
intro 5742
gen 5743
mp 914 1703 5744
intro 5745
dne 5746
mp 37 1703 5747
intro 5748
gen 5749
mp 917 1703 5750
intro 5751
dne 5752
intro 5753
mp 919 1703 5754
+ 126 909
= 5756 911
imp 5757 83
all 5758
imp 5759 83
imp 5760 83
all 5761
imp 5762 83
+ 17 909
= 5764 911
imp 5765 83
all 5766
imp 5767 83
imp 5768 83
all 5769
imp 5770 83
spec 907 0 1703
spec 5771 5 5772
subst 5763 5 1 1703 5773
intro 5774
mp 920 5755 5775
intro 5776
gen 5777
gen 5778
mp 925 5719 5779
intro 5780
+ 5 5037
+ 5 70
= 5782 5783
imp 5784 83
all 5785
imp 5786 83
spec 904 0 1703
+ 1 5033
= 5789 5789
spec 5785 0 1703
refl 5789
law 5792
mp 5790 5791 5793
intro 5794
mp 5787 5788 5795
intro 5796
gen 5797
gen 5798
mp 908 5781 5799
intro 5800
= 5475 4856
imp 5802 83
all 5803
imp 5804 83
imp 5805 83
all 5806
= 5485 405
imp 5808 83
all 5809
imp 5810 83
imp 5811 83
all 5812
imp 5813 83
+ 401 5407
+ 294 5409
= 5815 5816
imp 5817 83
all 5818
imp 5819 83
imp 5820 83
all 5821
imp 5822 83
* 401 132
+ 1632 5824
= 5825 405
imp 5826 83
all 5827
imp 5828 83
spec 5821 134 1703
* 1632 134
+ 294 5831
* 1632 25
+ 126 5833
= 5832 5834
spec 5827 25 1703
= 5825 1
* 1632 111
+ 294 5838
+ 5839 4853
* 401 126
+ 1632 5841
* 401 17
+ 5842 5843
= 5844 1
* 1632 17
+ 285 5846
+ 5847 4853
+ 294 5154
+ 5849 5843
= 5850 1
+ 5475 5846
+ 294 5843
+ 5853 5154
= 5854 1
+ 4856 5846
+ 4912 5154
= 5857 1
* 1 1632
* 17 1632
+ 5860 126
+ 5859 5861
* 401 134
+ 285 5863
= 1 5864
= 5864 1
+ 5859 5860
+ 126 5867
* 111 401
+ 2217 5869
+ 285 5870
= 5871 1
+ 126 5860
+ 5859 5873
+ 285 5869
+ 2217 5875
+ 2217 1
= 5876 5877
= 2351 3229
spec 15 126 1703
spec 5879 5860 5880
refl 5874
law 5882
subst 5878 5873 5861 5881 5883
+ 285 5877
+ 2217 2351
= 5885 5886
+ 294 8
+ 5 2366
= 5888 5889
all 5890
spec 34 126 1703
spec 5891 5859 5892
spec 5887 5860 5893
subst 5872 5874 5862 5884 5894
= 5864 2351
= 5863 1
* 1632 42
* 401 861
= 5899 1
+ 4855 5846
+ 402 5154
= 5902 1
+ 5859 5846
+ 2217 5154
= 5905 5877
* 1 401
= 404 5907
spec 66 1632 1703
spec 5908 17 5909
refl 5904
law 5911
subst 5906 5846 5860 5910 5912
+ 1 5154
= 5902 5914
spec 5908 1 5909
refl 5901
law 5917
subst 5915 4855 5859 5916 5918
subst 5903 5904 5867 5913 5919
* 401 8
+ 402 404
= 5921 5922
* 417 8
+ 5407 5409
= 5924 5925
all 5926
spec 74 1632 1703
spec 5927 1 5928
spec 5923 17 5929
subst 5900 5901 5867 5920 5930
= 5863 404
= 112 3225
spec 15 17 1703
spec 5933 1 5934
refl 5833
law 5936
subst 5932 25 42 5935 5937
subst 5897 5898 5867 5931 5938
refl 5834
law 5940
subst 5896 5833 5867 5939 5941
subst 5866 5868 5862 5895 5942
subst 5865 5834 5862 5943 5941
+ 5859 126
+ 5945 5860
+ 2217 285
+ 5947 5869
= 5948 1
+ 5947 1
= 5950 5886
* 17 417
+ 5952 5
+ 5953 1
+ 5952 8
= 5954 5955
all 5956
spec 23 5859 1703
spec 5957 126 5958
spec 5951 5860 5959
subst 5949 5874 5862 5884 5960
+ 5945 5846
+ 5947 5154
= 5963 5950
refl 5962
law 5965
subst 5964 5846 5860 5910 5966
= 5857 5914
= 4912 1
+ 126 5859
spec 5879 5859 5880
= 4912 2351
refl 4856
law 5973
subst 5972 4855 5859 5916 5974
subst 5969 5970 5945 5971 5975
refl 5856
law 5977
subst 5968 4856 5945 5976 5978
subst 5858 5962 5946 5967 5979
subst 5858 5946 5862 5961 5980
subst 5858 5862 5834 5944 5981
= 5854 5914
refl 5852
law 5984
subst 5983 5475 4856 1703 5985
subst 5855 5856 5834 5982 5986
+ 5860 285
+ 1633 5988
= 1 5854
+ 1633 285
+ 5991 5860
* 17 401
+ 5993 294
+ 5994 5869
= 5995 1
+ 285 5860
+ 1633 5997
+ 294 5869
+ 5993 5999
+ 5993 1
= 6000 6001
+ 1 294
= 2366 6003
spec 15 285 1703
spec 6004 5860 6005
refl 5998
law 6007
subst 6002 5997 5988 6006 6008
+ 5994 1
+ 5993 2366
= 6010 6011
* 111 417
+ 6013 5
+ 6014 1
+ 6013 8
= 6015 6016
all 6017
spec 23 1633 1703
spec 6018 285 6019
spec 6012 5860 6020
subst 5996 5998 5989 6009 6021
+ 5991 5846
+ 5994 5154
= 6024 6010
refl 6023
law 6026
subst 6025 5846 5860 5910 6027
= 5853 1
+ 285 1633
spec 6004 1633 6005
= 5853 2366
spec 5908 5 5909
refl 5475
law 6034
subst 6032 4853 1633 6033 6035
subst 6029 6030 5991 6031 6036
subst 5983 5475 5991 6037 5985
subst 5855 6023 5992 6028 6038
subst 5855 5992 5989 6022 6039
subst 5990 5852 5989 6040 5985
+ 5988 1633
+ 5869 294
+ 6043 5993
= 6044 1
+ 5860 5991
+ 5869 6001
+ 5869 1
+ 5993 6048
= 6047 6049
* 126 417
+ 6051 8
+ 6051 1
+ 5 6053
= 6052 6054
all 6055
spec 34 5860 1703
spec 6056 1633 6057
spec 6050 285 6058
+ 5860 6030
+ 294 5993
+ 5869 6061
= 6062 6048
refl 6060
law 6064
subst 6063 6030 5991 6031 6065
+ 6043 1
+ 5869 2366
= 6067 6068
+ 6051 5
+ 6070 1
= 6071 6052
all 6072
spec 23 5860 1703
spec 6073 285 6074
spec 6069 1633 6075
subst 6045 6060 6046 6066 6076
subst 6045 6046 5989 6059 6077
+ 5988 4853
+ 6043 5843
= 6080 6067
refl 6079
law 6082
subst 6081 4853 1633 6033 6083
+ 1 5843
= 5850 6085
= 5849 1
= 5849 2366
refl 5847
law 6089
subst 6088 5846 5860 5910 6090
subst 6087 5997 5988 6006 6091
refl 5848
law 6093
subst 6086 5847 5988 6092 6094
subst 5851 6079 6042 6084 6095
subst 5851 6042 5989 6078 6096
subst 5851 5989 5852 6041 6097
subst 5851 5852 5834 5987 6098
= 5844 6085
refl 5840
law 6101
subst 6100 5839 5847 1703 6102
subst 5845 5848 5834 6099 6103
* 111 1632
+ 6105 294
+ 1633 6106
= 1 5844
+ 6106 1633
* 126 401
+ 6110 1632
+ 6111 5993
= 6112 1
+ 1633 294
+ 6105 6114
+ 6110 6001
+ 6110 1
+ 5993 6117
= 6116 6118
* 285 417
+ 6120 8
+ 6120 1
+ 5 6122
= 6121 6123
all 6124
spec 34 6105 1703
spec 6125 1633 6126
spec 6119 294 6127
+ 294 1633
+ 6105 6129
+ 1632 5993
+ 6110 6131
= 6132 6117
+ 1632 1
+ 1 1632
= 6134 6135
spec 15 294 1703
spec 6136 1633 6137
refl 6130
law 6139
subst 6133 6129 6114 6138 6140
+ 6111 1
+ 6110 6134
= 6142 6143
+ 6120 5
+ 6145 1
= 6146 6121
all 6147
spec 23 6105 1703
spec 6148 294 6149
spec 6144 1633 6150
subst 6113 6130 6115 6141 6151
subst 6113 6115 6107 6128 6152
+ 6106 4853
+ 6111 5843
= 6155 6142
refl 6154
law 6157
subst 6156 4853 1633 6033 6158
= 5842 1
+ 294 6105
spec 6136 6105 6137
= 5842 6134
spec 5908 111 5909
refl 5839
law 6165
subst 6163 5838 6105 6164 6166
subst 6160 6161 6106 6162 6167
subst 6100 5839 6106 6168 6102
subst 5845 6154 6109 6159 6169
subst 5845 6109 6107 6153 6170
subst 6108 5840 6107 6171 6102
+ 1633 6105
+ 294 6173
+ 5993 6110
+ 1632 6175
= 6176 1
+ 1633 6161
+ 1632 6110
+ 5993 6179
= 6180 6001
refl 6178
law 6182
subst 6181 6161 6106 6162 6183
+ 1632 6001
+ 5993 6134
= 6185 6186
+ 401 8
+ 401 1
+ 5 6189
= 6188 6190
all 6191
spec 34 294 1703
spec 6192 1633 6193
spec 6187 6105 6194
subst 6177 6178 6107 6184 6195
= 5825 6134
= 5824 1
* 1632 861
* 401 799
= 6200 1
+ 4853 5838
+ 5843 5841
= 6203 1
+ 1633 5838
+ 5993 5841
= 6206 6001
refl 6205
law 6208
subst 6207 5838 6105 6164 6209
+ 1 5841
= 6203 6211
refl 6202
law 6213
subst 6212 4853 1633 6033 6214
subst 6204 6205 6173 6210 6215
* 401 25
+ 5843 404
= 6217 6218
spec 5927 5 5928
spec 6219 111 6220
subst 6201 6202 6173 6216 6221
= 5824 404
= 127 3224
spec 15 111 1703
spec 6224 5 6225
refl 5831
law 6227
subst 6223 134 861 6226 6228
subst 6198 6199 6173 6222 6229
refl 5832
law 6231
subst 6197 5831 6173 6230 6232
subst 5837 6174 6107 6196 6233
subst 5837 6107 5840 6172 6234
subst 5837 5840 5834 6104 6235
mp 5835 5836 6236
intro 6237
mp 5829 5830 6238
intro 6239
mp 5823 1703 6240
intro 6241
gen 6242
mp 5804 1703 6243
intro 6244
dne 6245
mp 5814 1703 6246
intro 6247
gen 6248
mp 5807 1703 6249
intro 6250
dne 6251
mp 5688 1703 6252
intro 6253
gen 6254
mp 816 1703 6255
intro 6256
dne 6257
mp 1485 1703 6258
intro 6259
gen 6260
mp 819 1703 6261
intro 6262
dne 6263
intro 6264
intro 6265
gen 6266
gen 6267
gen 6268
gen 6269
mp 898 5801 6270
intro 6271
+ 5 126
= 372 6273
imp 6274 83
all 6275
imp 6276 83
imp 6277 120
imp 892 6278
+ 5 285
= 168 6280
imp 6281 83
all 6282
imp 6283 83
imp 6284 107
imp 4495 6285
all 6286
spec 869 17 1703
spec 6287 5 6288
spec 6279 1 6289
mp 698 6290 1703
= 112 861
imp 6292 83
all 6293
imp 6294 83
imp 2303 4036
imp 4746 6296
= 715 17
imp 6298 83
all 6299
imp 6300 83
imp 107 4577
imp 6301 6302
all 6303
spec 124 6 1703
spec 6304 17 6305
spec 6297 42 6306
mp 263 6307 1703
spec 6293 1 1703
mp 3876 6309 5935
intro 6310
mp 6295 6308 6311
mp 865 6291 6312
mp 107 3247 6313
= 7 802
imp 6315 83
all 6316
imp 6317 83
= 168 6273
imp 6319 83
all 6320
imp 6321 83
imp 6322 107
imp 885 6323
spec 6287 1 6288
spec 6324 5 6325
+ 126 803
= 4637 6327
imp 6328 83
all 6329
imp 6330 83
imp 6331 83
all 6332
imp 6333 83
imp 892 6334
= 1502 1478
imp 6336 83
all 6337
imp 6338 83
imp 6339 83
all 6340
imp 6341 83
imp 4495 6342
all 6343
spec 710 17 1703
spec 6344 5 6345
spec 6335 1 6346
mp 698 6347 1703
mp 707 6326 6348
= 112 802
imp 6350 83
all 6351
imp 6352 83
imp 2303 185
imp 4446 6354
+ 5 17
imp 107 4036
imp 4442 6357
all 6358
spec 124 192 1703
spec 6359 17 6360
spec 6355 6356 6361
mp 267 6362 1703
= 18 6356
spec 6351 5 1703
spec 5933 5 5934
mp 6364 6365 6366
intro 6367
mp 6353 6363 6368
mp 6318 6349 6369
mp 203 6314 6370
intro 6371
intro 6372
intro 6373
gen 6374
gen 6375
gen 6376
mp 876 6272 6377
intro 6378
= 168 17
imp 6380 83
all 6381
imp 6382 83
spec 180 5 1703
+ 861 1
= 6385 17
imp 6386 83
all 6387
imp 6388 83
= 372 799
imp 6390 83
all 6391
imp 6392 83
+ 799 1
= 6394 5
imp 6395 83
all 6396
imp 6397 83
imp 6398 4036
imp 6393 6399
spec 6304 42 6305
spec 6400 5 6401
mp 865 6402 1703
imp 185 6398
imp 885 6404
+ 17 285
+ 6406 1
= 6407 5
imp 6408 83
all 6409
imp 6410 83
imp 185 6411
imp 4495 6412
all 6413
spec 859 17 1703
spec 6414 1 6415
spec 6405 5 6416
mp 707 6417 6348
imp 120 83
imp 6419 267
spec 713 5 1703
spec 6420 1 6421
mp 199 6422 1703
mp 586 6418 6423
mp 6389 6403 6424
mp 6383 6384 6425
intro 6426
dne 6427
intro 6428
intro 6429
gen 6430
gen 6431
gen 6432
mp 870 6379 6433
intro 6434
= 25 167
imp 6436 83
all 6437
imp 6438 83
= 112 371
imp 6440 83
all 6441
imp 6442 83
imp 4036 120
imp 6443 6444
spec 2312 6 2313
spec 6445 1 6446
spec 101 5 1703
mp 6439 6447 6448
mp 185 6449 1703
+ 111 126
+ 6451 1
= 6452 17
imp 6453 83
all 6454
imp 6455 83
= 158 17
imp 6457 83
all 6458
imp 6459 83
= 6452 134
imp 6461 83
all 6462
imp 6463 83
+ 126 285
+ 6465 1
= 6466 132
imp 6467 83
all 6468
imp 6469 83
= 133 5
imp 6471 83
all 6472
imp 6473 83
= 6466 5
imp 6475 83
all 6476
imp 6477 83
imp 6474 6478
imp 6470 6479
+ 285 294
+ 6481 1
= 6482 17
imp 6483 83
all 6484
imp 6485 83
= 6482 5
imp 6487 83
all 6488
imp 6489 83
imp 107 6490
imp 6486 6491
all 6492
spec 124 802 1703
spec 6493 25 6494
spec 6480 5 6495
= 2351 5
imp 6497 83
all 6498
imp 6499 83
= 6466 2344
imp 6501 83
all 6502
imp 6503 83
imp 6500 6504
imp 2343 6505
spec 2365 111 2382
spec 6506 1 6507
mp 2339 6508 2385
= 803 5
imp 6510 83
all 6511
imp 6512 83
imp 191 6500
imp 6513 6514
spec 797 111 1703
spec 6515 1 6516
+ 132 803
= 812 6518
imp 6519 83
all 6520
imp 6521 83
imp 6522 83
all 6523
imp 6524 83
imp 6525 4951
imp 4951 6525
imp 6527 83
imp 6526 6528
+ 2356 297
= 958 6530
imp 6531 83
all 6532
imp 6533 83
imp 6534 83
all 6535
imp 6536 83
imp 6537 6513
imp 6513 6537
imp 6539 83
imp 6538 6540
imp 6541 83
+ 834 4855
= 5507 6543
imp 6544 83
all 6545
imp 6546 83
imp 6547 83
all 6548
imp 6549 83
= 297 5
imp 6551 83
all 6552
imp 6553 83
imp 6550 6554
imp 6554 6550
imp 6556 83
imp 6555 6557
imp 6558 83
all 6559
spec 849 111 1703
spec 6560 17 6561
spec 6542 1 6562
mp 6526 1703 1703
intro 6564
intro 6565
mp 6529 6563 6566
intro 6567
dne 6568
= 1 134
refl 25
law 6571
subst 6570 25 5 1703 6572
subst 5370 5 25 6573 1703
mp 6525 6569 6574
mp 4951 6517 6575
mp 191 6576 1703
mp 2303 6509 6577
mp 6464 6496 6578
= 134 1
imp 6580 6474
spec 109 25 1703
spec 6581 5 6582
mp 104 6583 1703
mp 6460 6579 6584
intro 6585
imp 4577 1664
spec 188 17 1703
spec 6587 5 6588
mp 4442 6589 1703
= 237 1
= 237 112
subst 608 1 0 1703 3375
refl 2321
law 6594
subst 6592 0 1 6593 6595
subst 6591 25 5 1703 6596
= 1 237
subst 6598 2321 17 2323 6595
subst 1663 2321 5 6597 6599
mp 37 6590 6600
intro 6601
mp 191 6586 6602
mp 6456 1703 6603
intro 6604
gen 6605
mp 106 6450 6606
intro 6607
dne 6608
intro 6609
intro 6610
gen 6611
gen 6612
gen 6613
mp 860 6435 6614
intro 6615
imp 4958 4951
spec 688 17 1703
spec 6617 1 6618
+ 834 268
+ 237 270
= 6620 6621
imp 6622 83
all 6623
imp 6624 83
imp 6625 83
all 6626
imp 6627 83
+ 802 800
+ 2321 803
= 6629 6630
imp 6631 83
all 6632
imp 6633 83
imp 6634 83
all 6635
imp 6636 83
= 877 4760
imp 6638 83
all 6639
imp 6640 83
imp 6641 83
all 6642
imp 6643 83
imp 6637 6644
+ 799 295
+ 802 297
= 6646 6647
imp 6648 83
all 6649
imp 6650 83
imp 6651 83
all 6652
imp 6653 83
imp 6654 4487
all 6655
+ 799 4853
+ 802 4855
= 6657 6658
imp 6659 83
all 6660
imp 6661 83
imp 6662 83
all 6663
imp 6664 83
= 5332 5515
imp 6666 83
all 6667
imp 6668 83
imp 6669 83
all 6670
imp 6671 83
imp 6665 6672
all 6673
all 6674
spec 824 17 1703
spec 6675 1 6676
spec 6656 0 6677
spec 6645 5 6678
+ 126 111
+ 6680 800
= 6681 878
imp 6682 83
all 6683
imp 6684 83
imp 6685 83
all 6686
imp 6687 83
= 1 2321
refl 3882
law 6690
subst 6689 3882 5 3887 6691
refl 8
law 6693
spec 6335 8 6346
mp 842 6695 1703
subst 6334 8 8 6694 6696
subst 6688 5 3882 6692 6697
mp 6628 6679 6698
mp 4625 6619 6699
intro 6700
mp 843 1703 6701
= 6620 700
imp 6703 83
all 6704
imp 6705 83
imp 6706 83
all 6707
imp 6708 83
+ 6680 803
= 4637 6710
imp 6711 83
all 6712
imp 6713 83
imp 6714 83
all 6715
imp 6716 83
imp 6688 6717
spec 6344 8 6345
spec 6718 5 6719
+ 228 803
= 4637 6721
imp 6722 83
all 6723
imp 6724 83
imp 6725 83
all 6726
imp 6727 83
imp 6644 6637
imp 4487 6654
all 6730
imp 6672 6665
all 6732
all 6733
spec 829 17 1703
spec 6734 1 6735
spec 6731 0 6736
spec 6729 5 6737
spec 4959 1 4960
mp 663 6739 1703
mp 4625 6738 6740
subst 6728 8 8 6694 6741
subst 6688 3882 5 3887 6742
mp 6709 6720 6743
intro 6744
mp 844 6702 6745
intro 6746
gen 6747
gen 6748
gen 6749
mp 850 6616 6750
intro 6751
= 690 4618
imp 6753 83
all 6754
imp 6755 83
imp 6756 83
all 6757
imp 6758 83
* 111 0
+ 17 6760
= 6761 675
imp 6762 83
all 6763
imp 6764 83
spec 6757 0 1703
= 5782 4317
spec 6763 1 1703
= 6761 1
= 147 1
+ 0 147
= 1 6771
= 6771 1
+ 0 3979
spec 3 3979 1703
= 6771 2
= 219 2518
spec 66 17 1703
spec 6777 1 6778
refl 4317
law 6780
subst 6776 70 3979 6779 6781
subst 6773 6774 3979 6775 6782
subst 6772 4317 3979 6783 6781
subst 6770 3979 4317 6784 6779
= 1 147
refl 70
law 6787
subst 6786 70 5 1703 6788
subst 751 70 4317 6785 6789
= 6761 25
mul0 17
law 6792
refl 5782
law 6794
subst 6791 5037 0 6793 6795
subst 6769 3882 5 3887 6796
subst 6769 5 4317 6790 6797
mp 6767 6768 6798
intro 6799
mp 6765 6766 6800
intro 6801
mp 6759 1703 6802
intro 6803
gen 6804
mp 685 1703 6805
intro 6806
dne 6807
intro 6808
gen 6809
gen 6810
mp 833 6752 6811
intro 6812
+ 111 285
+ 6814 295
+ 6451 297
= 6815 6816
imp 6817 83
all 6818
imp 6819 83
imp 6820 83
all 6821
imp 6822 83
+ 126 294
+ 6824 4853
+ 6465 4855
= 6825 6826
imp 6827 83
all 6828
imp 6829 83
imp 6830 83
all 6831
imp 6832 83
* 294 17
+ 6814 6834
= 6835 6816
imp 6836 83
all 6837
imp 6838 83
spec 6831 5 1703
spec 6837 1 1703
= 6835 1
+ 17 812
+ 285 6834
+ 111 6844
= 6845 1
+ 17 813
+ 111 4480
= 6848 1
* 1 285
+ 6850 802
+ 6451 295
= 1 6852
= 6852 1
+ 802 6850
+ 6451 1180
= 6856 1
+ 6850 111
+ 17 6858
+ 1180 1
+ 111 6860
+ 1180 112
= 6861 6862
+ 126 8
+ 5 127
= 6864 6865
all 6866
spec 34 17 1703
spec 6867 6850 6868
spec 6863 111 6869
+ 111 6850
+ 17 6871
+ 126 1180
+ 111 6873
= 6874 112
spec 6224 6850 6225
refl 6872
law 6877
subst 6875 6871 6858 6876 6878
+ 111 127
= 6452 6880
+ 2344 1
= 6882 6864
all 6883
spec 23 17 1703
spec 6884 111 6885
spec 6881 6850 6886
subst 6857 6872 6859 6879 6887
subst 6857 6859 6851 6870 6888
= 6852 6452
* 1 294
= 297 6891
spec 66 285 1703
spec 6892 1 6893
refl 804
law 6895
subst 6890 803 6850 6894 6896
subst 6854 6855 6851 6889 6897
subst 6853 804 6851 6898 6896
= 6848 112
= 4480 1
= 4480 127
refl 813
law 6903
subst 6902 803 6850 6894 6904
subst 6901 6871 6858 6876 6905
refl 6847
law 6907
subst 6900 813 6858 6906 6908
subst 6849 6859 6851 6870 6909
subst 6849 6851 804 6899 6910
= 6845 112
refl 6843
law 6913
subst 6912 812 813 1703 6914
subst 6846 6847 804 6911 6915
* 5 285
+ 6917 799
= 1 6845
+ 6917 126
+ 17 6920
* 17 294
+ 6922 1
+ 111 6923
+ 6922 112
= 6924 6925
spec 6867 6917 6868
spec 6926 126 6927
= 6844 1
+ 126 6917
spec 5879 6917 5880
= 6844 2351
spec 6892 5 6893
refl 812
law 6934
subst 6932 800 6917 6933 6935
subst 6929 6930 6920 6931 6936
subst 6912 812 6920 6937 6914
subst 6846 6921 6918 6928 6938
subst 6919 6843 6918 6939 6914
+ 799 6917
+ 6814 6922
= 6942 1
+ 17 6930
+ 285 6922
+ 111 6945
= 6946 112
refl 6944
law 6948
subst 6947 6930 6920 6931 6949
+ 6814 1
+ 111 2351
= 6951 6952
spec 6884 126 6885
spec 6953 6917 6954
subst 6943 6944 6921 6950 6955
subst 6943 6921 6918 6928 6956
= 6835 6951
refl 801
law 6959
subst 6958 800 6917 6933 6960
subst 6842 6941 6918 6957 6961
subst 6842 6918 6843 6940 6962
subst 6842 6843 804 6916 6963
mp 805 6841 6964
intro 6965
mp 6839 6840 6966
intro 6967
mp 6833 1703 6968
intro 6969
gen 6970
mp 816 1703 6971
intro 6972
dne 6973
mp 6823 1703 6974
intro 6975
gen 6976
mp 819 1703 6977
intro 6978
dne 6979
intro 6980
gen 6981
gen 6982
gen 6983
gen 6984
mp 830 6813 6985
intro 6986
= 6844 959
imp 6988 83
all 6989
imp 6990 83
spec 5472 5 1703
spec 6989 1 1703
= 6843 6847
+ 1 6844
+ 1 4480
= 6995 6996
= 6844 4480
imp 6997 6998
+ 1 5839
= 7000 13
= 5839 5
imp 7001 7002
all 7003
spec 46 812 1703
spec 7004 813 7005
spec 6999 17 7006
= 1 6848
subst 7008 6847 6851 6910 6908
subst 6854 6851 6847 7009 6898
subst 6842 804 6847 7010 1703
= 1 6835
subst 7012 801 6918 6962 6960
subst 6846 6918 801 7013 6939
subst 6846 801 6847 7011 7014
mp 6994 7007 7015
mp 814 6993 7016
intro 7017
mp 6991 6992 7018
intro 7019
mp 5474 1703 7020
intro 7021
gen 7022
mp 807 1703 7023
intro 7024
dne 7025
mp 966 1703 7026
intro 7027
gen 7028
mp 810 1703 7029
intro 7030
dne 7031
intro 7032
gen 7033
gen 7034
gen 7035
gen 7036
mp 825 6987 7037
intro 7038
+ 147 1
= 7040 17
imp 7041 83
all 7042
imp 7043 83
= 112 147
imp 7045 83
all 7046
imp 7047 83
= 127 145
imp 7049 83
all 7050
imp 7051 83
= 146 5
imp 7053 83
all 7054
imp 7055 83
imp 7056 2303
imp 7052 7057
= 2351 17
imp 7059 83
all 7060
imp 7061 83
imp 107 6500
imp 7062 7063
all 7064
spec 124 17 1703
spec 7065 70 7066
spec 7058 5 7067
= 127 268
imp 7069 83
all 7070
imp 7071 83
imp 480 7072
spec 793 17 1703
spec 7073 1 7074
mp 190 1703 2487
intro 7076
mp 2404 2410 7077
mp 480 7075 7078
mp 7048 7068 7079
imp 6770 7056
spec 109 70 1703
spec 7081 5 7082
mp 683 7083 1703
mp 7044 7080 7084
intro 7085
= 147 219
subst 7087 1 0 1703 6788
subst 6770 5037 0 6793 7088
subst 751 70 0 7089 6789
mp 521 1703 7090
intro 7091
mp 191 7086 7092
mp 116 1703 7093
intro 7094
gen 7095
mp 685 1703 7096
intro 7097
dne 7098
intro 7099
intro 7100
gen 7101
gen 7102
mp 798 7039 7103
intro 7104
* 17 51
+ 7106 1
= 7107 69
imp 7108 83
all 7109
imp 7110 83
= 25 7106
imp 7112 83
all 7113
imp 7114 83
* 111 51
= 112 7116
imp 7117 83
all 7118
imp 7119 83
+ 7116 1
= 7121 5
imp 7122 83
all 7123
imp 7124 83
imp 7125 120
imp 7120 7126
* 5 51
spec 2312 7128 2313
spec 7127 59 7129
= 5 7128
imp 751 120
spec 109 5 1703
spec 7132 7128 7133
= 1 7106
spec 53 5 1703
refl 7128
law 7137
subst 7135 7128 5 7136 7138
mp 7131 7134 7139
mp 7115 7130 7140
= 25 17
imp 7142 83
all 7143
imp 7144 83
= 7121 147
imp 7146 83
all 7147
imp 7148 83
imp 480 7149
imp 2339 7150
= 146 268
imp 7152 83
all 7153
imp 7154 83
imp 107 7155
imp 2343 7156
all 7157
= 2351 111
imp 7159 83
all 7160
imp 7161 83
+ 5089 1
= 7163 147
imp 7164 83
all 7165
imp 7166 83
imp 107 7167
imp 7162 7168
all 7169
all 7170
spec 156 5 1703
spec 7171 5 7172
spec 7158 51 7173
spec 7151 1 7174
spec 91 5 1703
mp 7145 7175 7176
mp 480 7177 1703
mp 7111 7141 7178
intro 7179
gen 7180
gen 7181
mp 794 7105 7182
intro 7183
= 7040 126
imp 7185 83
imp 530 7186
imp 7187 83
imp 7188 83
all 7189
imp 7190 83
imp 526 7191
imp 7192 83
imp 4690 7193
imp 7194 83
imp 7195 83
all 7196
imp 3602 83
imp 267 7198
imp 7199 83
imp 7200 83
all 7201
imp 7202 83
imp 552 7203
imp 7204 83
imp 548 7205
imp 7206 83
imp 7207 83
all 7208
imp 7209 83
spec 560 17 1703
spec 7210 5 7211
= 690 4650
imp 7213 83
all 7214
imp 7215 83
imp 7216 83
all 7217
imp 7218 83
spec 7217 1 1703
+ 111 5037
= 5783 7221
spec 778 0 1703
= 674 1
+ 147 17
= 7225 1
+ 126 6760
= 1 7227
= 7227 1
= 7227 127
refl 7221
law 7231
subst 7230 5037 0 6793 7232
subst 7229 237 111 5733 7233
subst 7228 7221 111 7234 7232
= 146 285
imp 7236 83
imp 293 7237
imp 7238 83
imp 7239 83
all 7240
imp 7241 83
imp 4713 7242
imp 7243 83
imp 5007 7244
imp 7245 83
imp 2143 2206
= 4714 285
imp 7248 83
all 7249
imp 7250 83
imp 7251 83
imp 530 7252
imp 7253 83
imp 4713 7254
imp 7255 83
imp 7247 7256
imp 7257 83
imp 7258 7185
imp 7246 7259
imp 926 521
= 7163 294
imp 7262 83
imp 4840 7263
imp 7264 83
imp 7265 83
all 7266
imp 7267 83
imp 932 7268
imp 7269 83
imp 7261 7270
imp 7271 83
imp 926 3191
= 946 294
imp 7274 83
all 7275
imp 7276 83
imp 7277 83
imp 293 7278
imp 7279 83
imp 932 7280
imp 7281 83
imp 7273 7282
imp 7283 83
imp 7284 746
imp 7272 7285
all 7286
= 531 1632
imp 7288 83
imp 530 7289
imp 7290 83
imp 7291 83
all 7292
imp 7293 83
imp 526 7294
imp 7295 83
imp 522 7296
imp 7297 83
= 1 294
imp 520 7299
= 564 1632
imp 7301 83
all 7302
imp 7303 83
imp 7304 83
imp 267 7305
imp 7306 83
imp 526 7307
imp 7308 83
imp 7300 7309
imp 7310 83
= 506 294
imp 7311 7312
imp 7298 7313
all 7314
all 7315
spec 774 111 1703
spec 7316 17 7317
spec 7287 1 7318
spec 7260 5 7319
mp 7195 7320 1703
mp 991 7321 1703
subst 7226 111 7221 7235 7322
+ 3979 5
= 1 7225
= 7225 42
refl 587
law 7327
subst 7326 70 3979 6779 7328
subst 7325 587 7324 7329 7328
+ 5 3979
spec 3876 3979 3877
= 674 25
refl 5783
law 7334
subst 7333 70 3979 6779 7335
subst 7224 7331 7324 7332 7336
subst 7224 7324 587 7330 7337
subst 7224 587 7221 7323 7338
mp 7222 7223 7339
intro 7340
mp 780 7220 7341
intro 7342
mp 7219 1703 7343
intro 7344
gen 7345
mp 7197 7212 7346
intro 7347
dne 7348
intro 7349
gen 7350
gen 7351
gen 7352
mp 787 7184 7353
intro 7354
imp 2143 520
+ 739 1
= 7357 285
imp 7358 83
imp 293 7359
imp 7360 83
imp 7361 83
all 7362
imp 7363 83
imp 4713 7364
imp 7365 83
imp 7356 7366
imp 7367 83
imp 7258 535
imp 7368 7369
imp 4713 7370
imp 7284 749
imp 7272 7372
imp 932 7373
all 7374
imp 7312 83
imp 267 7376
imp 7377 83
imp 7311 7378
imp 7298 7379
imp 526 7380
all 7381
all 7382
spec 768 111 1703
spec 7383 17 7384
spec 7375 5 7385
spec 7371 1 7386
mp 526 7387 5297
mp 542 7388 1703
mp 575 7389 1703
mp 507 1703 1703
intro 7391
intro 7392
mp 509 7390 7393
intro 7394
dne 7395
mp 507 1703 7396
intro 7397
+ 215 5
= 7399 1
spec 3 1 1703
= 7399 13
= 215 1
= 215 3979
refl 69
law 7405
subst 7404 17 0 1703 7406
subst 7403 909 0 5735 7407
refl 506
law 7409
subst 7402 69 0 7408 7410
subst 7400 2 1 7401 7411
subst 7400 1 111 5308 7412
mp 507 1703 7413
intro 7414
mp 1765 7398 7415
intro 7416
dne 7417
intro 7418
intro 7419
gen 7420
gen 7421
gen 7422
gen 7423
mp 775 7355 7424
intro 7425
mp 539 1703 1703
intro 7427
intro 7428
mp 541 1703 7429
intro 7430
dne 7431
mp 526 7432 1703
= 7399 126
imp 7434 83
imp 4446 7435
imp 7436 83
+ 1437 1
= 7438 294
imp 7439 83
imp 4840 7440
imp 7441 83
= 5 17
imp 7443 83
imp 1663 7444
+ 739 5
= 7446 285
imp 7447 83
imp 289 7448
imp 7449 83
+ 1437 17
= 7451 294
imp 7452 83
imp 5344 7453
imp 7454 83
imp 5099 5145
imp 7455 7456
= 715 1632
imp 7458 83
all 7459
imp 7460 83
* 294 285
+ 7462 111
= 7463 1632
imp 7464 83
imp 7461 7465
imp 7466 83
imp 3231 1664
imp 7468 83
imp 5118 7469
imp 7467 7470
all 7471
* 1632 294
+ 7473 17
= 7474 401
imp 7475 83
imp 5127 7476
imp 7477 83
= 294 5
imp 7479 752
imp 7480 83
imp 5142 7481
imp 7478 7482
all 7483
all 7484
spec 5173 111 5189
spec 7485 5 7486
spec 7472 1 7487
spec 7457 17 7488
mp 7450 7489 1703
mp 5074 7490 1703
mp 7443 1703 1703
intro 7492
intro 7493
mp 7445 7491 7494
intro 7495
dne 7496
subst 7442 5 17 7497 1703
intro 7498
mp 5074 7499 5205
mp 744 1703 7500
intro 7501
gen 7502
mp 5068 1703 7503
intro 7504
dne 7505
intro 7506
mp 5069 7507 5219
intro 7508
mp 4446 7509 5227
intro 7510
mp 4713 5240 1703
mp 5072 7511 7512
intro 7513
mp 532 1703 1703
intro 7515
intro 7516
mp 534 1703 7517
intro 7518
dne 7519
mp 532 7514 7520
intro 7521
mp 530 1703 1703
intro 7523
intro 7524
mp 534 1703 7525
intro 7526
dne 7527
mp 530 7522 7528
intro 7529
mp 535 7530 1703
mp 7437 1703 7531
intro 7532
gen 7533
mp 537 7433 7534
intro 7535
dne 7536
intro 7537
intro 7538
intro 7539
gen 7540
gen 7541
gen 7542
gen 7543
mp 769 7426 7544
intro 7545
= 285 192
imp 7547 83
all 7548
spec 481 126 1703
spec 4579 126 4584
mp 4569 7551 4589
intro 5203
intro 7553
mp 743 1703 7554
intro 7555
dne 7556
mp 738 7552 7557
mp 932 7550 7558
= 126 17
imp 750 83
imp 7560 7561
imp 7562 83
= 715 6
imp 7564 83
all 7565
imp 7566 83
* 192 126
+ 7568 111
= 7569 294
imp 7570 83
imp 7567 7571
imp 7572 83
* 192 17
+ 7574 5
= 7575 294
imp 7576 83
imp 172 7577
imp 7578 83
= 2366 5
imp 7580 83
all 7581
imp 7582 83
= 8 294
imp 7584 83
all 7585
imp 7586 83
imp 7587 1780
imp 7583 7588
spec 213 126 1703
spec 7589 17 7590
= 372 167
imp 7592 83
all 7593
imp 7594 83
* 6 111
+ 7596 17
= 7597 1632
+ 58 126
= 7599 1632
imp 7600 2275
imp 7598 7601
imp 7595 7602
= 715 371
imp 7604 83
all 7605
imp 7606 83
* 167 5
+ 7608 111
= 7609 401
* 167 1
+ 7611 285
= 7612 401
imp 7613 203
imp 7610 7614
imp 7607 7615
all 7616
= 1248 373
imp 7618 83
all 7619
imp 7620 83
+ 1249 126
= 7622 417
= 1107 417
imp 7624 203
imp 7623 7625
imp 7621 7626
all 7627
all 7628
v n11
= 721 7630
= 724 7630
imp 7632 203
imp 7631 7633
imp 720 7634
all 7635
all 7636
all 7637
all 7638
spec 733 294 1703
spec 7639 1 7640
spec 3319 5 7641
spec 7629 111 7642
spec 7617 17 7643
spec 7603 126 7644
mp 172 7645 1703
mp 7576 7646 1703
mp 7570 7647 1703
mp 7162 7591 7648
= 1248 167
imp 7650 83
all 7651
imp 7652 83
* 6 285
+ 7654 126
= 7655 1632
+ 58 17
= 7657 1632
imp 7658 7587
imp 7656 7659
imp 7653 7660
= 2456 371
imp 7662 83
all 7663
imp 7664 83
+ 7608 285
= 7666 401
+ 7611 111
= 7668 401
imp 7669 203
imp 7667 7670
imp 7665 7671
all 7672
= 3352 373
imp 7674 83
all 7675
imp 7676 83
+ 1249 294
= 7678 417
imp 7679 7625
imp 7677 7680
all 7681
all 7682
spec 3319 111 7641
spec 7683 5 7684
spec 7673 126 7685
spec 7661 17 7686
mp 7567 7687 1703
mp 7570 7688 1703
mp 7576 7689 1703
mp 1725 7649 7690
mp 7560 1703 7691
+ 7568 5
= 7569 7693
= 3224 42
imp 7695 7560
spec 3233 5 3234
spec 7696 7568 7697
= 7655 1
= 1632 1
= 7597 7657
subst 3191 126 17 7691 3193
refl 7575
law 7703
subst 7701 17 126 7702 7704
= 1 7597
subst 7706 7575 294 1703 7704
subst 7700 7575 7693 7705 7707
subst 7699 294 7693 7708 1703
mp 7694 7698 7709
mp 750 7692 7710
intro 7711
intro 7712
mp 7576 1703 1703
intro 7714
intro 7715
mp 7578 1703 7716
intro 7717
dne 7718
mp 7576 7713 7719
intro 7720
mp 172 1703 1703
intro 7722
intro 7723
mp 7578 1703 7724
intro 7725
dne 7726
mp 172 7721 7727
intro 7728
+ 2518 17
= 7730 1632
imp 7731 83
imp 4036 7732
imp 7733 83
subst 7734 285 192 1703 1703
mp 7579 7729 7735
intro 7736
mp 7570 1703 1703
intro 7738
intro 7739
mp 7572 1703 7740
intro 7741
dne 7742
mp 7570 7737 7743
intro 7744
mp 7567 1703 1703
intro 7746
intro 7747
mp 7572 1703 7748
intro 7749
dne 7750
mp 7567 7745 7751
intro 7752
= 1248 5
imp 7754 83
all 7755
imp 7756 83
+ 6850 126
= 7758 1632
imp 7759 83
imp 7757 7760
imp 7761 83
subst 7762 285 192 1703 1703
mp 7573 7753 7763
mp 7563 1703 7764
intro 7765
gen 7766
mp 7549 7559 7767
intro 7768
dne 7769
intro 7770
intro 7771
gen 7772
gen 7773
gen 7774
gen 7775
gen 7776
gen 7777
mp 762 7546 7778
intro 7779
s 3238
+ 7781 1
= 7782 3238
imp 7783 83
all 7784
imp 7785 83
spec 180 721 1703
+ 3257 1
= 7788 3238
imp 7789 83
all 7790
imp 7791 83
= 7782 3257
imp 7793 83
all 7794
imp 7795 83
* 2455 111
+ 7797 285
s 7798
+ 7799 1
* 2455 17
+ 7801 126
= 7800 7802
imp 7803 83
all 7804
imp 7805 83
+ 7802 1
= 7807 5
imp 7808 83
all 7809
imp 7810 83
= 7800 5
imp 7812 83
all 7813
imp 7814 83
imp 7811 7815
imp 7806 7816
* 3264 126
+ 7818 294
s 7819
+ 7820 1
= 7821 17
imp 7822 83
all 7823
imp 7824 83
= 7821 5
imp 7826 83
all 7827
imp 7828 83
imp 107 7829
imp 7825 7830
all 7831
s 721
spec 124 7833 1703
spec 7832 724 7834
spec 7817 721 7835
+ 3237 716
+ 7837 1
= 7838 3257
imp 7839 83
all 7840
imp 7841 83
= 7782 7837
imp 7843 83
all 7844
imp 7845 83
+ 7797 2455
= 7800 7847
imp 7848 83
all 7849
imp 7850 83
+ 7847 1
= 7852 5
imp 7853 83
all 7854
imp 7855 83
imp 7856 7815
imp 7851 7857
+ 374 373
spec 7832 7859 7834
spec 7858 724 7860
+ 3237 373
+ 7862 1
= 7863 7837
imp 7864 83
all 7865
imp 7866 83
= 7782 7862
imp 7868 83
all 7869
imp 7870 83
+ 7797 716
= 7800 7872
imp 7873 83
all 7874
imp 7875 83
+ 7872 1
= 7877 5
imp 7878 83
all 7879
imp 7880 83
imp 7881 7815
imp 7876 7882
+ 374 371
spec 7832 7884 7834
spec 7883 7859 7885
= 7833 7884
= 7781 1
imp 7888 7815
spec 109 7833 1703
spec 7889 7884 7890
= 1 7862
addS 374 111
law 7893
refl 7884
law 7895
subst 7892 7884 7833 7894 7896
mp 7887 7891 7897
mp 7871 7886 7898
+ 3237 1
= 7900 3237
imp 7901 83
all 7902
imp 7903 83
+ 7797 1
= 7905 7797
imp 7906 83
all 7907
imp 7908 83
+ 7797 5
= 7877 7910
imp 7911 83
all 7912
imp 7913 83
imp 7757 7914
imp 7909 7915
+ 7818 1
= 7917 7818
imp 7918 83
all 7919
imp 7920 83
+ 7818 17
+ 7922 1
+ 7818 5
= 7923 7924
imp 7925 83
all 7926
imp 7927 83
imp 107 7928
imp 7921 7929
all 7930
* 3279 285
+ 7932 1
= 7933 111
imp 7934 83
all 7935
imp 7936 83
+ 7932 17
+ 7938 1
= 7939 134
imp 7940 83
all 7941
imp 7942 83
imp 107 7943
imp 7937 7944
all 7945
all 7946
spec 143 374 1703
spec 7947 374 7948
spec 7931 371 7949
spec 7916 373 7950
spec 91 374 1703
mp 7904 7951 7952
mp 720 7953 1703
mp 7867 7899 7954
mp 7846 7861 7955
+ 3256 1
= 7957 3257
imp 7958 83
all 7959
imp 7960 83
= 7838 3256
imp 7962 83
all 7963
imp 7964 83
= 7852 7801
imp 7966 83
all 7967
imp 7968 83
+ 7801 1
= 7970 5
imp 7971 83
all 7972
imp 7973 83
imp 7974 7856
imp 7969 7975
+ 7818 3264
+ 7977 1
= 7978 17
imp 7979 83
all 7980
imp 7981 83
= 7978 5
imp 7983 83
all 7984
imp 7985 83
imp 107 7986
imp 7982 7987
all 7988
spec 124 7859 1703
spec 7989 723 7990
spec 7976 724 7991
* 716 167
+ 7993 1
= 7994 3256
imp 7995 83
all 7996
imp 7997 83
= 7838 7993
imp 7999 83
all 8000
imp 8001 83
* 2455 371
= 7852 8003
imp 8004 83
all 8005
imp 8006 83
+ 8003 1
= 8008 5
imp 8009 83
all 8010
imp 8011 83
imp 8012 7856
imp 8007 8013
* 373 6
spec 7989 8015 7990
spec 8014 723 8016
= 7859 8015
= 7837 1
imp 8019 7856
spec 109 7859 1703
spec 8020 8015 8021
= 1 7993
mulS 373 5
law 8024
refl 8015
law 8026
subst 8023 8015 7859 8025 8027
mp 8018 8022 8028
mp 8002 8017 8029
= 1248 716
imp 8031 83
all 8032
imp 8033 83
= 2456 2455
imp 8035 83
all 8036
imp 8037 83
= 8008 3269
imp 8039 83
all 8040
imp 8041 83
imp 4036 8042
imp 8038 8043
= 3352 3264
imp 8045 83
all 8046
imp 8047 83
* 3264 17
+ 8049 1
= 8050 3284
imp 8051 83
all 8052
imp 8053 83
imp 107 8054
imp 8048 8055
all 8056
+ 3279 1
= 8058 111
imp 8059 83
all 8060
imp 8061 83
* 3279 17
+ 8063 1
= 8064 147
imp 8065 83
all 8066
imp 8067 83
imp 107 8068
imp 8062 8069
all 8070
all 8071
spec 156 373 1703
spec 8072 373 8073
spec 8057 6 8074
spec 8044 1 8075
spec 91 373 1703
mp 8034 8076 8077
mp 185 8078 1703
mp 7998 8030 8079
mp 7965 7992 8080
= 724 724
spec 7959 17 1703
mp 8082 8083 3382
intro 8084
mp 7961 8081 8085
mp 7842 7956 8086
mp 7796 7836 8087
= 724 721
= 3257 1
imp 8090 7811
spec 109 724 1703
spec 8091 721 8092
= 1 3238
refl 721
law 8095
subst 8094 721 285 1703 8096
subst 8090 285 721 8097 1703
mp 8089 8093 8098
mp 7792 8088 8099
mp 7786 7787 8100
intro 8101
mp 185 8102 4066
intro 8103
dne 8104
intro 8105
intro 8106
intro 8107
gen 8108
gen 8109
gen 8110
gen 8111
gen 8112
gen 8113
mp 734 7780 8114
intro 8115
imp 608 83
spec 209 1 1703
spec 208 5 8118
imp 6419 1300
spec 205 5 1703
spec 8120 1 8121
mp 199 8122 1703
mp 203 8119 8123
spec 7132 1 7133
subst 608 1 5 1703 3375
mp 103 8125 8126
mp 107 1703 8127
intro 8128
mp 8117 8124 8129
intro 8130
gen 8131
gen 8132
mp 714 8116 8133
intro 8134
= 877 6327
imp 8136 83
all 8137
imp 8138 83
imp 8139 83
all 8140
imp 8141 83
= 4480 1494
imp 8143 83
all 8144
imp 8145 83
imp 8146 83
all 8147
imp 8148 83
spec 8147 1 1703
= 691 690
spec 8137 5 1703
+ 126 5089
= 1 8153
refl 690
law 8155
subst 8154 690 691 1703 8156
mp 8151 8152 8157
intro 8158
mp 8139 8150 8159
intro 8160
mp 8149 1703 8161
intro 8162
gen 8163
mp 694 1703 8164
intro 8165
dne 8166
mp 8142 1703 8167
intro 8168
gen 8169
mp 697 1703 8170
intro 8171
dne 8172
intro 8173
gen 8174
gen 8175
gen 8176
mp 711 8135 8177
intro 8178
= 270 111
imp 8180 83
all 8181
imp 8182 83
+ 111 145
= 270 8184
imp 8185 83
all 8186
imp 8187 83
= 270 145
imp 8189 83
all 8190
imp 8191 83
= 803 2344
imp 8193 83
all 8194
imp 8195 83
= 803 126
imp 8197 83
all 8198
imp 8199 83
imp 8196 8200
imp 6513 8201
= 297 18
imp 8203 83
all 8204
imp 8205 83
= 297 17
imp 8207 83
all 8208
imp 8209 83
imp 8206 8210
imp 6554 8211
all 8212
spec 672 111 1703
spec 8213 17 8214
spec 8202 147 8215
= 147 147
spec 8190 5 1703
refl 147
law 8219
mp 8217 8218 8220
intro 8221
mp 8192 8216 8222
= 219 674
spec 8186 1 1703
= 268 1
= 1 8184
refl 674
law 8228
subst 8227 674 675 1703 8229
+ 0 268
= 1 8231
= 8231 1
+ 0 2518
spec 3 2518 1703
= 8231 2
* 1 126
= 270 8237
spec 66 111 1703
spec 8238 1 8239
refl 675
law 8241
subst 8236 219 2518 8240 8242
subst 8233 8234 2518 8235 8243
subst 8232 675 2518 8244 8242
subst 8226 2518 675 8245 8240
subst 8226 675 674 8230 8246
mp 8224 8225 8247
intro 8248
mp 8188 8223 8249
mp 8183 1703 8250
intro 8251
gen 8252
mp 678 1703 8253
intro 8254
dne 8255
mp 655 1703 8256
intro 8257
gen 8258
mp 681 1703 8259
intro 8260
dne 8261
intro 8262
gen 8263
gen 8264
mp 689 8179 8265
intro 8266
= 219 6356
imp 8268 83
all 8269
imp 8270 83
= 270 17
imp 8272 83
all 8273
imp 8274 83
= 270 18
imp 8276 83
all 8277
imp 8278 83
imp 8279 4951
imp 8275 8280
= 803 17
imp 8282 83
all 8283
imp 8284 83
= 803 18
imp 8286 83
all 8287
imp 8288 83
imp 8289 6513
imp 8285 8290
all 8291
spec 667 17 1703
spec 8292 1 8293
spec 8281 5 8294
mp 663 8295 1703
spec 3876 1 3877
subst 4951 8 13 8297 1703
mp 8271 8296 8298
intro 8299
intro 8300
gen 8301
gen 8302
gen 8303
mp 673 8267 8304
intro 8305
= 270 834
imp 8307 83
all 8308
= 803 111
imp 8310 83
all 8311
imp 8312 83
+ 6680 1
= 8314 126
imp 8315 83
all 8316
imp 8317 83
subst 562 17 0 1703 2747
spec 86 126 1703
subst 6554 0 17 8319 8320
intro 8321
= 112 0
imp 8323 83
all 8324
imp 8325 83
spec 650 17 1703
+ 0 126
= 6452 8328
imp 8329 83
all 8330
imp 8331 83
+ 0 5
= 6882 8333
imp 8334 83
all 8335
imp 8336 83
= 127 0
imp 8338 83
all 8339
imp 8340 83
imp 8337 8341
+ 2358 1
= 8343 18
imp 8344 83
all 8345
imp 8346 83
imp 8347 7062
all 8348
spec 165 17 1703
spec 8349 0 8350
spec 8342 111 8351
= 8314 8328
imp 8353 83
all 8354
imp 8355 83
= 6452 6680
imp 8357 83
all 8358
imp 8359 83
+ 285 126
= 6466 8361
imp 8362 83
all 8363
imp 8364 83
+ 8361 1
= 8366 5
imp 8367 83
all 8368
imp 8369 83
imp 8370 6478
imp 8365 8371
+ 0 111
spec 6493 834 6494
spec 8372 8373 8374
= 802 834
= 6451 1
imp 8377 6478
spec 109 802 1703
spec 8378 834 8379
= 1 6680
spec 6224 17 6225
refl 834
law 8383
subst 8381 834 802 8382 8384
mp 8376 8380 8385
mp 8360 8375 8386
= 127 8328
imp 8388 83
all 8389
imp 8390 83
= 8366 285
imp 8392 83
all 8393
imp 8394 83
imp 6500 8370
imp 8395 8396
+ 294 285
+ 8398 1
= 8399 17
imp 8400 83
all 8401
imp 8402 83
= 8399 5
imp 8404 83
all 8405
imp 8406 83
imp 107 8407
imp 8403 8408
all 8409
spec 124 834 1703
spec 8410 111 8411
spec 8397 8373 8412
mp 8318 8413 1703
= 111 8373
imp 1730 6500
spec 109 111 1703
spec 8416 8373 8417
= 1 8328
spec 3 111 1703
refl 8373
law 8421
subst 8419 8373 111 8420 8422
mp 8415 8418 8423
mp 8391 8414 8424
mp 8356 8387 8425
mp 8332 8352 8426
mp 8326 8327 8427
mp 520 8322 8428
intro 8429
= 5095 126
imp 8431 83
all 8432
imp 8433 83
= 8314 800
imp 8435 83
all 8436
imp 8437 83
= 8366 6834
imp 8439 83
all 8440
imp 8441 83
+ 6834 1
= 8443 5
imp 8444 83
all 8445
imp 8446 83
imp 8447 8370
imp 8442 8448
spec 8410 270 8411
spec 8449 111 8450
= 834 270
= 6680 1
imp 8453 8370
spec 109 834 1703
spec 8454 270 8455
= 1 800
refl 270
law 8458
subst 8457 270 834 1703 8459
mp 8452 8456 8460
mp 8438 8451 8461
= 7163 126
imp 8463 83
all 8464
imp 8465 83
= 5095 5089
imp 8467 83
all 8468
imp 8469 83
= 8443 5108
imp 8471 83
all 8472
imp 8473 83
+ 5108 1
= 8475 5
imp 8476 83
all 8477
imp 8478 83
imp 8479 8447
imp 8474 8480
+ 5838 1
= 8482 17
imp 8483 83
all 8484
imp 8485 83
= 8482 5
imp 8487 83
all 8488
imp 8489 83
imp 107 8490
imp 8486 8491
all 8492
spec 124 270 1703
spec 8493 268 8494
spec 8481 111 8495
= 2366 294
imp 8497 83
all 8498
imp 8499 83
= 8443 295
imp 8501 83
all 8502
imp 8503 83
imp 107 8504
imp 8500 8505
= 6134 1632
imp 8507 83
all 8508
imp 8509 83
+ 5846 1
= 8511 4853
imp 8512 83
all 8513
imp 8514 83
imp 107 8515
imp 8510 8516
all 8517
= 6189 111
imp 8519 83
all 8520
imp 8521 83
+ 5843 1
= 8523 147
imp 8524 83
all 8525
imp 8526 83
imp 107 8527
imp 8522 8528
all 8529
all 8530
spec 156 126 1703
spec 8531 126 8532
spec 8518 1 8533
spec 8506 5 8534
spec 91 126 1703
mp 2355 8535 8536
mp 203 8537 8123
mp 8470 8496 8538
= 268 111
= 5089 1
imp 8541 8479
spec 109 268 1703
spec 8542 111 8543
mp 8540 8544 1703
mp 8466 8539 8545
mp 8434 8462 8546
mp 8318 8430 8547
mp 8313 1703 8548
intro 8549
= 297 126
imp 8551 83
all 8552
imp 8553 83
spec 8552 1 1703
= 6327 6680
+ 1 295
= 8557 3224
= 295 126
imp 8558 8559
+ 1 5846
= 8561 13
= 5846 5
imp 8562 8563
all 8564
spec 46 803 1703
spec 8565 111 8566
spec 8560 126 8567
= 958 1
+ 5089 803
+ 5108 295
= 8571 1
* 285 25
* 294 134
= 8574 1
= 8574 297
refl 8573
law 8577
subst 8576 25 5 1703 8578
subst 8575 800 6680 1703 8579
= 1 8574
* 294 112
+ 5108 297
= 8582 8583
* 1632 8
+ 4853 4855
= 8585 8586
all 8587
spec 74 285 1703
spec 8588 17 8589
spec 8584 1 8590
subst 8581 8573 8570 8591 8578
subst 8572 8573 6680 8580 8592
= 958 8557
= 1 5108
refl 5089
law 8596
subst 8595 5089 126 1703 8597
refl 6327
law 8599
subst 8594 126 5089 8598 8600
subst 8569 8570 6680 8593 8601
mp 8556 8568 8602
mp 8310 8555 8603
intro 8604
mp 8554 1703 8605
intro 8606
gen 8607
mp 106 1703 8608
intro 8609
dne 8610
mp 8313 1703 8611
intro 8612
mp 199 8550 8613
intro 8614
dne 8615
mp 8313 1703 8616
intro 8617
gen 8618
mp 8309 1703 8619
intro 8620
dne 8621
mp 8275 1703 8622
intro 8623
gen 8624
mp 654 1703 8625
intro 8626
dne 8627
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
mp 668 8306 8633
intro 8634
spec 213 1 1703
spec 212 0 8636
mp 649 8637 1703
mp 96 8638 2409
intro 8639
gen 8640
mp 651 8635 8641
intro 8642
spec 4200 1 1703
subst 581 5 631 1703 3372
subst 2669 631 5 8645 2674
mp 636 8644 8646
intro 8647
mp 4202 1703 8648
intro 8649
gen 8650
mp 634 1703 8651
intro 8652
dne 8653
intro 8654
mp 640 1703 8655
spec 3658 1 1703
subst 2668 614 5 1703 2672
subst 751 614 631 2674 8658
mp 632 8657 8659
intro 8660
mp 3660 1703 8661
intro 8662
gen 8663
mp 638 1703 8664
intro 8665
dne 8666
intro 8667
mp 641 8656 8668
intro 8669
gen 8670
mp 645 8643 8671
intro 8672
= 8 51
imp 8674 83
all 8675
imp 8676 83
spec 212 51 8636
spec 605 1 1703
spec 604 51 8679
mp 623 1703 1703
intro 8681
intro 8682
mp 625 1703 8683
intro 8684
dne 8685
spec 486 51 1703
mp 613 8686 8687
mp 227 1703 1703
intro 8689
intro 8690
mp 621 8688 8691
intro 8692
dne 8693
mp 227 8680 8694
mp 8677 8678 8695
mp 480 8696 7078
intro 8697
intro 8698
gen 8699
gen 8700
mp 630 8673 8701
intro 8702
+ 3879 1
= 8704 3875
imp 8705 83
all 8706
imp 8707 83
= 6882 18
imp 8709 83
all 8710
imp 8711 83
imp 8712 2309
all 8713
spec 165 5 1703
spec 8714 1 8715
spec 163 51 8716
= 168 3875
imp 8718 83
all 8719
imp 8720 83
= 8704 167
imp 8722 83
all 8723
imp 8724 83
+ 229 1
= 8726 371
imp 8727 83
all 8728
imp 8729 83
= 8726 5
imp 8731 83
all 8732
imp 8733 83
imp 4036 8734
imp 8730 8735
+ 236 1
= 8737 17
imp 8738 83
all 8739
imp 8740 83
= 8737 5
imp 8742 83
all 8743
imp 8744 83
imp 107 8745
imp 8741 8746
all 8747
spec 124 3875 1703
spec 8748 6 8749
spec 8736 3963 8750
= 3875 6
imp 3881 8734
spec 109 3875 1703
spec 8753 6 8754
= 1 167
refl 6
law 8757
subst 8756 6 1831 3897 8758
subst 3881 1831 6 8759 3878
mp 8752 8755 8760
mp 8725 8751 8761
= 7 3875
imp 8763 83
all 8764
imp 8765 83
imp 185 4036
imp 7595 8767
spec 6304 192 6305
spec 8768 3963 8769
mp 172 8770 1703
= 192 3963
= 6 1
imp 8773 185
spec 109 192 1703
spec 8774 3963 8775
= 1 3875
spec 15 1 1703
spec 14 51 8778
refl 3963
law 8780
subst 8777 3963 476 8779 8781
= 3875 1
s 5043
= 3883 192
add0 1
law 8786
refl 8784
law 8788
subst 8785 5043 1 8787 8789
addS 1 0
law 8791
subst 8783 8784 192 8790 8792
subst 8777 3963 192 8793 8781
subst 8773 3963 476 8779 8794
subst 8773 476 3963 8782 8795
mp 8772 8776 8796
mp 8766 8771 8797
mp 8721 8762 8798
mp 8708 8717 8799
intro 8800
gen 8801
gen 8802
mp 606 8703 8803
intro 8804
= 506 126
imp 8806 83
imp 267 8807
imp 8808 83
imp 8809 83
all 8810
imp 8811 83
imp 8812 83
all 8813
imp 8814 83
imp 480 8815
spec 518 5 1703
spec 8816 1 8817
mp 480 8818 7078
imp 575 83
all 8820
imp 8821 83
imp 7258 83
all 8823
imp 8824 83
spec 8823 1 1703
imp 535 7258
imp 749 7284
all 8828
imp 7378 7311
all 8830
all 8831
spec 579 111 1703
spec 8832 17 8833
spec 8829 5 8834
spec 8827 1 8835
mp 510 8836 1703
mp 575 8826 8837
intro 8838
mp 8825 1703 8839
intro 8840
gen 8841
mp 512 1703 8842
intro 8843
dne 8844
mp 8822 1703 8845
intro 8846
gen 8847
mp 515 8819 8848
intro 8849
dne 8850
mp 601 1703 8851
intro 8852
= 5 5
imp 190 8854
+ 59 17
= 8856 17
imp 8857 83
all 8858
imp 8859 83
imp 8860 83
imp 185 8861
imp 8862 83
imp 480 8863
imp 8864 83
imp 8855 8865
imp 8866 83
spec 599 5 1703
intro 3372
mp 8855 1703 8869
spec 4267 1 4268
mp 480 8871 1703
mp 2403 8872 6593
intro 8873
dne 8874
intro 8875
mp 8864 8870 8876
intro 8877
mp 8867 8868 8878
intro 8879
mp 601 1703 8880
intro 8881
mp 191 8853 8882
intro 8883
dne 8884
gen 8885
gen 8886
mp 603 8805 8887
intro 8888
spec 4267 17 4268
= 476 167
imp 8891 83
all 8892
imp 8893 83
imp 185 480
imp 8894 8895
spec 4582 192 4583
spec 8896 17 8897
spec 4586 1 4587
mp 96 8899 2409
mp 486 8898 8900
mp 267 1703 1703
intro 8902
intro 8903
mp 509 1703 8904
intro 8905
dne 8906
mp 267 8901 8907
mp 526 8890 8908
mp 5290 8909 8319
intro 8910
dne 8911
intro 8912
mp 563 1703 8913
mp 267 1703 8907
spec 566 5 1703
mp 509 1703 7393
intro 8917
dne 8918
mp 507 8916 8919
intro 8920
mp 568 8915 8921
intro 8922
intro 8923
mp 572 8914 8924
intro 8925
intro 8926
gen 8927
gen 8928
gen 8929
gen 8930
mp 580 8889 8931
intro 8932
imp 7197 83
imp 749 83
all 8935
imp 8936 83
imp 4713 8937
imp 8938 83
imp 4709 8939
imp 8940 83
imp 8941 83
all 8942
imp 8943 83
spec 8942 5 1703
imp 535 7368
imp 749 7272
all 8947
imp 7378 7298
all 8949
all 8950
spec 546 111 1703
spec 8951 17 8952
spec 8948 5 8953
spec 8946 1 8954
mp 510 8955 1703
mp 542 8945 8956
intro 8957
mp 8944 1703 8958
intro 8959
gen 8960
mp 512 1703 8961
intro 8962
dne 8963
mp 8934 1703 8964
intro 8965
gen 8966
mp 515 8819 8967
intro 8968
dne 8969
mp 559 1703 8970
intro 8971
imp 190 4980
+ 5033 1
= 8974 17
imp 8975 83
imp 586 8976
imp 8977 83
imp 8978 83
all 8979
imp 8980 83
imp 480 8981
imp 8982 83
imp 8973 8983
imp 8984 83
spec 557 0 1703
mp 8973 1703 5030
mp 8982 8987 8876
intro 8988
mp 8985 8986 8989
intro 8990
mp 559 1703 8991
intro 8992
mp 191 8972 8993
intro 8994
dne 8995
gen 8996
gen 8997
mp 561 8933 8998
intro 8999
mp 522 1703 8913
spec 536 1 1703
mp 510 9002 1703
intro 9003
intro 9004
mp 539 9001 9005
intro 9006
intro 9007
gen 9008
gen 9009
gen 9010
gen 9011
mp 547 9000 9012
intro 9013
spec 481 1 1703
mp 480 9015 1703
imp 7191 83
all 9017
imp 9018 83
imp 7203 83
all 9020
imp 9021 83
subst 581 5 192 1703 3372
= 7 167
imp 9024 83
all 9025
imp 9026 83
+ 7611 5
= 9028 126
imp 9029 83
all 9030
imp 9031 83
imp 9032 83
imp 9027 9033
imp 9034 83
imp 9035 83
all 9036
spec 504 1 1703
spec 503 17 9038
= 7 373
imp 9040 83
all 9041
imp 9042 83
+ 1249 1
= 9044 285
imp 9045 83
imp 9043 9046
imp 9047 83
imp 9048 83
all 9049
imp 9050 83
imp 9051 83
all 9052
imp 9053 83
= 7 716
imp 9055 83
all 9056
imp 9057 83
+ 374 1
= 9059 294
imp 9060 83
imp 9058 9061
imp 9062 83
imp 9063 83
all 9064
imp 9065 83
imp 9066 83
all 9067
imp 9068 83
spec 9067 1 1703
imp 1106 9030
imp 9071 83
spec 9049 5 1703
mp 9029 3426 1703
intro 9074
mp 9072 9073 9075
intro 9076
mp 9051 9070 9077
intro 9078
mp 9069 1703 9079
intro 9080
gen 9081
mp 9031 1703 9082
intro 9083
dne 9084
intro 9085
mp 9032 1703 1703
intro 9087
intro 9088
mp 9034 1703 9089
intro 9090
dne 9091
mp 9032 9086 9092
intro 9093
mp 9027 1703 1703
intro 9095
intro 9096
mp 9034 1703 9097
intro 9098
dne 9099
mp 9027 9094 9100
intro 9101
mp 9035 9102 1703
mp 9054 1703 9103
intro 9104
gen 9105
mp 9037 9039 9106
intro 9107
dne 9108
subst 9022 192 5 9023 9109
mp 9019 1703 9110
intro 9111
gen 9112
mp 195 9016 9113
intro 9114
dne 9115
intro 9116
gen 9117
gen 9118
mp 519 9014 9119
intro 9120
= 493 167
imp 9122 83
all 9123
imp 9124 83
imp 9125 83
imp 491 9126
imp 9127 83
imp 9128 83
all 9129
imp 9130 83
imp 503 9131
all 9132
= 9028 0
imp 9134 83
all 9135
imp 9136 83
imp 9137 83
imp 9027 9138
imp 9139 83
imp 9140 83
all 9141
imp 9142 83
ind 503
+ 58 0
= 9145 0
imp 9146 83
all 9147
imp 9148 83
imp 9149 83
imp 486 9150
imp 9151 83
spec 9141 0 1703
spec 486 1 1703
mp 486 1703 9154
* 192 0
+ 9156 0
= 9157 0
spec 9147 0 1703
* 6 0
+ 9160 0
= 9161 1
mul0 192
law 9163
add0 9156
law 9165
subst 9162 9156 0 9164 9166
mp 9158 9159 9167
intro 9168
mp 9149 9155 9169
intro 9170
mp 9152 9153 9171
intro 9172
mp 9143 9144 9173
+ 723 5
= 9175 371
imp 9176 83
all 9177
imp 9178 83
imp 9179 83
imp 9043 9180
imp 9181 83
imp 9182 83
all 9183
imp 9184 83
mp 497 1703 1703
intro 9186
intro 9187
mp 499 1703 9188
intro 9189
dne 9190
+ 3240 5
= 9192 373
imp 9193 83
all 9194
imp 9195 83
imp 9196 83
imp 9058 9197
imp 9198 83
imp 9199 83
all 9200
imp 9201 83
= 6 371
imp 9203 83
+ 351 1
= 9205 373
imp 9206 83
all 9207
imp 9208 83
+ 723 167
= 9210 371
imp 9211 83
all 9212
imp 9213 83
imp 9214 83
imp 9209 9215
imp 9216 83
spec 9200 6 1703
= 168 373
imp 9219 83
all 9220
imp 9221 83
imp 3874 83
s 371
+ 9224 1
= 9225 5
imp 9226 83
all 9227
imp 9228 83
imp 9223 9229
imp 4036 9230
spec 209 6 1703
spec 9231 371 9232
mp 9222 9233 1703
mp 9204 9234 1703
mp 9209 1703 9235
+ 492 6
= 9237 167
spec 9212 1 1703
+ 374 167
= 9240 1
s 493
s 3222
= 9243 192
refl 9242
law 9245
subst 9244 493 17 1703 9246
addS 492 5
law 9248
subst 9241 9242 167 9247 9249
mp 9238 9239 9250
intro 9251
mp 9214 9236 9252
intro 9253
mp 9217 9218 9254
intro 9255
mp 9202 1703 9256
intro 9257
+ 723 0
= 9259 371
imp 9260 83
all 9261
imp 9262 83
imp 9263 83
imp 4573 9264
imp 9265 83
spec 9200 0 1703
spec 486 111 1703
mp 4573 1703 9268
* 371 192
+ 9270 0
= 9271 167
spec 9261 192 1703
+ 8015 0
= 9274 1
+ 492 371
= 7859 1
+ 64 1
+ 64 167
= 9278 9279
= 1 373
subst 8756 6 371 1703 8758
refl 371
law 9283
subst 9281 371 6 9282 9284
+ 58 6
refl 9286
law 9287
subst 9280 6 371 9285 9288
subst 9277 9237 167 9250 9289
mulS 371 1
law 9291
add0 9270
law 9293
subst 9275 9270 9276 9292 9294
subst 9275 9276 167 9290 9295
mp 9272 9273 9296
intro 9297
mp 9263 9269 9298
intro 9299
mp 9266 9267 9300
intro 9301
mp 9202 1703 9302
intro 9303
mp 9204 9258 9304
intro 9305
dne 9306
mp 9202 1703 9307
intro 9308
gen 9309
mp 496 9191 9310
intro 9311
dne 9312
intro 9313
mp 499 1703 3410
intro 9315
dne 9316
mp 491 9314 9317
mp 9185 1703 9318
intro 9319
gen 9320
mp 502 1703 9321
intro 9322
dne 9323
intro 9324
gen 9325
mp 9133 9174 9326
gen 9327
mp 505 9121 9328
intro 9329
gen 8900
mp 487 9330 9331
intro 9332
spec 197 1 1703
mp 191 9334 8874
intro 9335
gen 9336
mp 482 9333 9337
intro 9338
intro 2856
mp 257 1703 9340
intro 9341
dne 9342
mp 190 1703 9343
intro 9344
mp 259 1703 9345
mp 468 1703 1703
intro 9347
intro 9348
mp 470 9346 9349
intro 9350
dne 9351
intro 9352
intro 9353
gen 9354
mp 475 9339 9355
intro 9356
spec 6304 1 6305
spec 6358 5 9358
imp 752 4036
imp 120 9360
spec 209 5 1703
spec 9361 1 9362
mp 107 9363 1703
mp 186 9364 1703
mp 185 9359 9365
mp 203 9366 1703
mp 6383 6384 9367
intro 9368
dne 9369
intro 9370
intro 9371
gen 9372
gen 9373
mp 214 9357 9374
intro 9375
mp 191 9334 1703
= 715 111
imp 9378 83
all 9379
imp 9380 83
spec 9379 1 1703
+ 373 5
= 9383 1
= 1 132
refl 134
law 9386
subst 9385 134 17 1703 9387
subst 562 17 134 9388 2747
= 9383 127
+ 51 3225
+ 111 192
+ 126 6
= 1 9393
= 9393 1
+ 111 476
+ 126 1831
= 9397 1
+ 51 112
+ 51 2344
= 9400 476
spec 6224 1 6225
refl 9399
law 9403
subst 9401 112 3225 9402 9404
+ 126 476
+ 51 127
= 9406 9407
+ 285 8
+ 5 2351
= 9409 9410
all 9411
spec 34 111 1703
spec 9412 51 9413
spec 9408 1 9414
subst 9398 9399 9391 9405 9415
= 9393 127
refl 9392
law 9418
subst 9417 192 476 8795 9419
subst 9395 9396 9391 9416 9420
subst 9394 9392 9391 9421 9419
+ 51 111
+ 9423 1
+ 51 126
+ 9425 5
= 9426 1
+ 9425 1
= 9428 9407
spec 1835 111 1836
spec 9429 1 9430
subst 9427 9399 9391 9405 9431
= 9383 13
= 373 1
spec 6224 51 6225
= 1 236
= 236 1
s 237
s 228
= 9439 192
refl 9438
law 9441
subst 9440 237 111 5733 9442
addS 111 0
law 9444
subst 9437 9438 371 9443 9445
refl 229
law 9447
subst 9436 229 371 9446 9448
subst 9434 229 9423 9435 9449
refl 372
law 9451
subst 9433 371 9423 9450 9452
subst 9384 9424 9391 9432 9453
subst 9384 9391 9392 9422 9454
subst 9390 192 5 9023 9455
subst 9384 134 17 9389 9456
mp 4439 9382 9457
intro 9458
mp 9381 1703 9459
intro 9460
gen 9461
mp 195 9377 9462
intro 9463
dne 9464
mp 4442 1703 9465
intro 9466
= 111 112
subst 9468 0 1 6593 6599
subst 1663 25 5 1703 9469
mp 37 1703 9470
intro 9471
dne 9472
mp 4442 1703 9473
intro 9474
mp 191 9467 9475
intro 9476
dne 9477
mp 4442 1703 9478
intro 9479
gen 9480
mp 106 1703 9481
intro 9482
dne 9483
intro 9484
intro 9485
gen 9486
gen 9487
mp 210 9376 9488
intro 9489
imp 185 83
= 8 167
imp 9492 83
all 9493
imp 9494 83
imp 9491 9495
all 9496
imp 205 9497
all 9498
imp 96 83
imp 9500 649
all 9501
ind 205
mp 96 1703 2409
intro 9504
dne 9505
intro 9506
gen 9507
mp 9502 9503 9508
= 25 371
imp 9510 83
all 9511
imp 9512 83
= 8 373
imp 9514 83
all 9515
imp 9516 83
spec 174 1 1703
spec 173 17 9518
imp 2303 83
imp 9520 2275
spec 9521 1 1703
imp 2303 7567
spec 174 17 1703
spec 9523 1 9524
mp 120 9525 1703
subst 4577 192 5 9023 9526
mp 4442 1703 9527
intro 9528
mp 6419 9522 9529
mp 1300 9519 9530
subst 9517 192 5 9023 9531
mp 9513 1703 9532
intro 9533
gen 9534
mp 195 9377 9535
intro 9536
dne 9537
mp 9495 1703 9538
intro 9539
= 8 371
imp 9541 83
all 9542
imp 9543 83
spec 96 6 1703
subst 9544 0 1 6593 9545
mp 9495 1703 9546
intro 9547
mp 191 9540 9548
intro 9549
dne 9550
intro 9551
gen 9552
intro 9553
gen 9554
mp 9499 9509 9555
mp 206 9490 9556
intro 9557
= 192 0
imp 9559 83
= 6 192
imp 9561 83
all 9562
imp 9563 83
imp 9560 9564
imp 197 9565
all 9566
imp 4980 83
= 0 192
imp 9569 83
all 9570
imp 9571 83
imp 9568 9572
ind 197
mp 4980 1703 2486
intro 9575
dne 9576
intro 9577
mp 9573 9574 9578
= 192 192
spec 9562 1 1703
refl 192
law 9582
mp 9580 9581 9583
intro 9584
intro 9585
intro 9586
gen 9587
mp 9567 9579 9588
mp 198 9558 9589
intro 9590
mp 185 9359 1703
spec 109 1 1703
spec 108 5 9593
mp 608 9594 5705
mp 203 9592 9595
mp 6383 6384 9596
intro 9597
intro 9598
gen 9599
gen 9600
mp 189 9591 9601
intro 9602
nz 1
law 9604
+ 5 192
= 9606 3882
+ 1 6
= 9608 5043
= 6 0
imp 9609 9610
+ 1 167
= 9612 13
= 167 5
imp 9613 9614
all 9615
spec 46 192 1703
spec 9616 0 9617
spec 9611 5 9618
+ 17 6
= 9620 1
+ 167 5
= 9622 1
subst 9623 5 3882 6692 1703
+ 51 13
= 1 9622
+ 3794 5
= 9627 1
+ 51 18
= 9629 476
refl 1833
law 9631
subst 9630 8 13 8297 9632
spec 3819 1 3820
subst 9628 1833 9625 9633 9634
= 9622 13
refl 7
law 9637
subst 9636 6 1831 3897 9638
subst 9623 1832 9625 9635 9639
subst 9626 7 9625 9640 9638
+ 5 476
+ 17 1831
= 9643 1
spec 3807 1 3813
subst 9644 1833 9625 9633 9645
= 9620 25
refl 9606
law 9648
subst 9647 192 476 8795 9649
subst 9621 9642 9625 9646 9650
subst 9621 9625 7 9641 9651
subst 9621 7 3882 9624 9652
mp 9607 9619 9653
mp 9559 9605 9654
mp 83 1703 9655
intro 9656
gen 9657
mp 178 1703 9658
intro 9659
dne 9660
intro 9661
gen 9662
mp 181 9603 9663
intro 9664
spec 7593 1 1703
+ 371 5
= 9667 192
subst 581 5 25 6573 3372
= 9667 1
+ 51 42
s 25
s 134
= 1 9673
= 9673 1
+ 42 51
+ 861 51
= 9677 1
+ 1 3794
= 9642 1833
spec 34 1 1703
spec 33 51 9681
spec 9680 17 9682
+ 1 3879
+ 5 229
= 9685 8
spec 5933 51 5934
refl 9684
law 9688
subst 9686 3879 3794 9687 9689
= 6385 3809
spec 22 17 2066
spec 9691 51 9692
subst 9678 9684 9679 9690 9693
subst 9678 9679 9671 9683 9694
s 42
= 1 9677
+ 42 0
s 9698
+ 861 0
s 9700
= 9701 192
add0 42
law 9703
refl 9699
law 9705
subst 9702 9698 42 9704 9706
addS 42 0
law 9708
subst 9678 9699 9696 9707 9709
refl 9676
law 9711
subst 9697 9676 9696 9710 9712
= 9673 192
refl 9672
law 9715
subst 9714 25 42 5935 9716
subst 9675 9696 9676 9713 9717
subst 9675 9676 9671 9695 9718
subst 9674 9672 9671 9719 9716
+ 9423 5
= 9721 1
+ 51 134
= 9723 476
refl 3806
law 9725
subst 9724 25 42 5935 9726
= 9424 9399
spec 1835 17 1836
spec 9728 1 9729
subst 9722 3806 9671 9727 9730
= 9667 13
= 371 1
= 1 229
= 229 1
= 9438 192
refl 3884
law 9737
subst 9736 2321 17 2323 9738
addS 17 0
law 9740
subst 9735 3884 167 9739 9741
refl 3879
law 9743
subst 9734 3879 167 9742 9744
subst 9733 3879 3794 9687 9745
refl 168
law 9747
subst 9732 167 3794 9746 9748
subst 9670 3818 9671 9731 9749
subst 9670 9671 9672 9720 9750
subst 9668 25 5 9669 9751
mp 169 9666 9752
intro 9753
mp 7595 1703 9754
intro 9755
gen 9756
mp 106 1703 9757
intro 9758
dne 9759
intro 9760
gen 9761
gen 9762
mp 175 9665 9763
intro 9764
spec 129 1 1703
+ 112 5
= 9767 18
= 6882 112
= 2344 111
imp 9769 9770
= 2357 8
= 2356 5
imp 9772 9773
all 9774
spec 40 112 1703
spec 9775 17 9776
spec 9771 5 9777
+ 2344 17
= 9779 1
+ 1 861
+ 132 5
= 1 9782
= 9782 1
+ 799 5
= 9785 1
+ 5 3225
spec 3811 1 3812
spec 32 111 9788
+ 17 2344
= 9790 25
refl 3809
law 9792
subst 9791 112 3225 9402 9793
+ 17 127
= 6394 9795
spec 3929 111 3930
spec 9796 1 9797
subst 9786 3809 9787 9794 9798
subst 9786 9787 9781 9789 9799
= 9782 13
refl 158
law 9802
subst 9801 134 861 6226 9803
subst 9784 6385 9781 9800 9804
subst 9783 158 9781 9805 9803
+ 3225 5
+ 6273 17
= 9808 1
+ 1 134
+ 5 132
= 9811 8
refl 9810
law 9813
subst 9812 134 861 6226 9814
+ 6273 1
= 9816 6865
spec 22 111 2066
spec 9817 5 9818
subst 9809 9810 9781 9815 9819
= 9779 42
refl 9767
law 9822
subst 9821 112 3225 9402 9823
subst 9780 9807 9781 9820 9824
subst 9780 9781 158 9806 9825
subst 9780 158 18 1703 9826
mp 9768 9778 9827
mp 113 9766 9828
intro 9829
mp 131 1703 9830
intro 9831
gen 9832
mp 161 1703 9833
intro 9834
dne 9835
intro 9836
gen 9837
gen 9838
gen 9839
mp 166 9765 9840
intro 9841
* 285 111
+ 9843 1
= 9844 145
imp 9845 83
all 9846
imp 9847 83
* 294 126
+ 9849 1
= 9850 9843
imp 9851 83
all 9852
imp 9853 83
* 5 111
+ 9855 270
+ 9843 9856
= 9857 145
spec 9852 9856 1703
* 17 126
+ 9860 64
+ 9849 9861
= 9862 2518
= 1 2371
refl 2358
law 9865
subst 9864 2358 126 1703 9866
subst 3191 126 2358 9867 3193
* 2371 5
+ 9860 9869
+ 9849 9870
* 2371 1
= 9871 9872
= 1 2344
refl 112
law 9875
subst 9874 112 17 1703 9876
subst 562 17 112 9877 2747
= 9871 1
* 111 285
+ 9855 9880
+ 6850 9881
+ 64 9882
* 2358 112
* 2371 2344
= 1 9885
= 9885 1
* 6280 3225
+ 17 294
* 9889 6273
= 9890 1
+ 64 9855
+ 6850 9880
+ 9892 9893
* 5 17
+ 9895 9860
* 126 294
+ 1180 9897
+ 9896 9898
= 9899 1
+ 9855 9893
+ 64 9901
+ 9860 9898
+ 9895 9903
+ 9895 1
= 9904 9905
+ 9860 6860
+ 9860 1
+ 1180 9908
= 9907 9909
+ 9880 8
+ 9880 1
+ 5 9912
= 9911 9913
all 9914
spec 34 9855 1703
spec 9915 6850 9916
spec 9910 9880 9917
refl 9902
law 9919
subst 9906 9901 9882 9918 9920
+ 9896 1
+ 9895 9908
= 9922 9923
* 17 111
+ 9925 5
+ 9926 1
+ 9925 8
= 9927 9928
all 9929
spec 23 64 1703
spec 9930 9855 9931
spec 9924 9893 9932
subst 9900 9902 9883 9921 9933
* 5 3225
* 285 3225
+ 9935 9936
* 17 6273
* 294 6273
+ 9938 9939
= 9940 1
+ 9892 9936
+ 9896 9939
= 9943 9922
= 9939 1
+ 803 9843
+ 295 9849
= 9947 1
+ 6850 9843
+ 1180 9849
= 9950 6860
spec 6892 111 6893
refl 9949
law 9953
subst 9951 9843 9880 9952 9954
+ 1 9849
= 9947 9956
refl 9946
law 9958
subst 9957 803 6850 6894 9959
subst 9948 9949 9893 9955 9960
* 294 8
+ 295 297
= 9962 9963
spec 8588 1 8589
spec 9964 111 9965
subst 9945 9946 9893 9961 9966
refl 9942
law 9968
subst 9944 9936 9893 9967 9969
+ 1 9939
= 9940 9971
= 9938 1
+ 59 9855
+ 69 9860
+ 1 9860
= 9975 9976
= 70 3979
spec 66 5 1703
spec 9978 1 9979
refl 9974
law 9981
subst 9977 59 64 9980 9982
* 111 8
+ 147 219
= 9984 9985
all 9986
spec 74 5 1703
spec 9987 1 9988
spec 72 111 9989
subst 9973 9974 9892 9983 9990
refl 9937
law 9992
subst 9972 9935 9892 9991 9993
subst 9941 9942 9894 9970 9994
* 9889 1
+ 70 297
= 9996 9997
* 134 1
+ 219 59
= 9999 10000
all 10001
spec 80 5 1703
spec 10002 285 10003
spec 9998 3225 10004
subst 9891 9937 9894 9995 10005
subst 9891 9894 9883 9934 10006
* 6280 112
* 9889 2344
= 10009 9996
refl 10008
law 10011
subst 10010 112 3225 9402 10012
* 1 2344
= 9885 10014
spec 6004 5 6005
refl 9884
law 10017
subst 10015 2358 6280 10016 10018
subst 9887 10008 9888 10013 10019
subst 9887 9888 9883 10007 10020
subst 9886 9884 9883 10021 10018
+ 6850 9855
+ 64 10023
+ 9880 10024
+ 1180 9860
+ 9895 10026
+ 9897 10027
= 10028 1
+ 9880 10023
+ 64 10030
+ 9897 10026
+ 9895 10032
= 10033 9905
= 10032 1
+ 9880 9855
+ 6850 10036
+ 9897 9860
+ 1180 10038
= 10039 6860
+ 9897 1
+ 1 9897
= 10041 10042
spec 15 9880 1703
spec 10043 9855 10044
refl 10037
law 10046
subst 10040 10036 9881 10045 10047
+ 9897 6860
+ 1180 10041
= 10049 10050
* 285 1632
+ 10052 8
+ 10052 1
+ 5 10054
= 10053 10055
all 10056
spec 34 9880 1703
spec 10057 6850 10058
spec 10051 9855 10059
subst 10035 10037 9882 10048 10060
refl 10031
law 10062
subst 10034 10030 9882 10061 10063
+ 9897 9905
+ 9895 10041
= 10065 10066
spec 10057 64 10058
spec 10067 10023 10068
subst 10029 10031 9883 10064 10069
* 2358 1
+ 9855 10071
+ 9880 10072
+ 9897 9870
= 10074 10041
= 9870 1
+ 64 6850
+ 9855 10077
+ 9895 1180
+ 9860 10079
= 10080 1
+ 9855 6850
+ 64 10082
+ 9860 1180
+ 9895 10084
= 10085 9905
= 9908 9976
spec 15 9855 1703
spec 10087 6850 10088
refl 10083
law 10090
subst 10086 10082 10023 10089 10091
+ 9860 9905
= 10093 9923
spec 9915 64 9916
spec 10094 6850 10095
subst 10081 10083 10024 10092 10096
= 9870 9908
= 9869 1
* 6280 1
* 9889 5
= 10101 1
+ 59 803
+ 69 295
= 10104 1
+ 64 803
+ 9895 295
= 10107 9905
refl 10106
law 10109
subst 10108 803 6850 6894 10110
= 10104 8557
refl 10103
law 10113
subst 10112 59 64 9980 10114
subst 10105 10106 10077 10111 10115
spec 9998 1 10004
subst 10102 10103 10077 10116 10117
= 9869 64
refl 10071
law 10120
subst 10119 2358 6280 10016 10121
subst 10099 10100 10077 10118 10122
refl 10072
law 10124
subst 10098 10071 10077 10123 10125
subst 10076 10078 10024 10097 10126
refl 10073
law 10128
subst 10075 10072 10024 10127 10129
+ 1 9870
= 9871 10131
+ 9843 10072
refl 10133
law 10134
subst 10132 9843 9880 9952 10135
subst 9879 10073 10025 10130 10136
subst 9879 10025 9883 10070 10137
subst 9879 9883 9884 10022 10138
subst 9873 112 17 9878 10139
subst 9863 2358 126 9868 10140
mp 9858 9859 10141
intro 10142
mp 9854 1703 10143
intro 10144
gen 10145
mp 115 1703 10146
intro 10147
dne 10148
mp 9848 1703 10149
intro 10150
gen 10151
mp 130 1703 10152
intro 10153
dne 10154
intro 10155
intro 10156
gen 10157
gen 10158
gen 10159
gen 10160
mp 157 9842 10161
intro 10162
+ 285 111
+ 10164 1
= 10165 132
imp 10166 83
all 10167
imp 10168 83
+ 294 126
+ 10170 1
= 10171 10164
imp 10172 83
all 10173
imp 10174 83
+ 10164 8
= 10176 132
spec 10173 8 1703
+ 10170 18
= 10179 3225
= 10179 2372
= 10179 1
+ 5 6814
+ 1 10183
+ 2358 112
+ 2371 2344
= 1 10186
= 10186 1
+ 6280 3225
+ 9889 6273
= 10190 1
+ 1 6814
+ 5 10192
spec 32 6814 9788
+ 285 3225
+ 5 10195
+ 294 6273
+ 17 10197
= 10198 25
= 10197 1
+ 1 10164
+ 5 10170
= 10202 8
spec 6004 111 6005
refl 10201
law 10205
subst 10203 10164 6814 10204 10206
+ 1632 8
+ 5 6134
= 10208 10209
all 10210
spec 34 285 1703
spec 10211 1 10212
spec 5890 111 10213
subst 10200 10201 10192 10207 10214
refl 10196
law 10216
subst 10199 10195 10192 10215 10217
+ 9889 1
+ 17 2366
= 10219 10220
spec 3929 285 3930
spec 10221 3225 10222
subst 10191 10196 10193 10218 10223
subst 10191 10193 10184 10194 10224
+ 6280 112
+ 9889 2344
= 10227 10219
refl 10226
law 10229
subst 10228 112 3225 9402 10230
+ 1 2344
= 10186 10232
refl 10185
law 10234
subst 10233 2358 6280 10016 10235
subst 10188 10226 10189 10231 10236
subst 10188 10189 10184 10225 10237
subst 10187 10185 10184 10238 10235
+ 6814 13
+ 6824 6356
= 10241 1
+ 1 6280
+ 111 10243
+ 5 9889
+ 126 10245
= 10246 1
+ 111 6280
+ 1 10248
+ 126 9889
+ 5 10250
= 10251 8
+ 126 25
= 10253 9795
spec 9412 5 9413
spec 10254 285 10255
refl 10249
law 10257
subst 10252 10248 10183 10256 10258
spec 9412 1 9413
spec 6866 6280 10260
subst 10247 10249 10184 10259 10261
+ 285 13
+ 111 10263
+ 294 6356
+ 126 10265
= 10266 127
= 10265 1
+ 1 2358
+ 5 2371
= 10270 8
refl 10269
law 10272
subst 10271 2358 6280 10016 10273
spec 5890 5 10213
subst 10268 10269 10243 10274 10275
refl 10264
law 10277
subst 10267 10263 10243 10276 10278
+ 6824 1
+ 126 2366
= 10280 10281
= 8343 9409
all 10283
spec 23 111 1703
spec 10284 285 10285
spec 10282 13 10286
subst 10242 10264 10244 10279 10287
subst 10242 10244 10184 10262 10288
+ 6814 8
+ 6824 18
= 10291 10280
refl 10290
law 10293
subst 10292 8 13 8297 10294
+ 1 18
= 10179 10296
refl 10176
law 10298
subst 10297 10164 6814 10204 10299
subst 10182 10290 10240 10295 10300
subst 10182 10240 10184 10289 10301
subst 10182 10184 10185 10239 10302
subst 10181 112 17 9878 10303
subst 10180 2358 126 9868 10304
mp 10177 10178 10305
intro 10306
mp 10175 1703 10307
intro 10308
gen 10309
mp 115 1703 10310
intro 10311
dne 10312
mp 10169 1703 10313
intro 10314
gen 10315
mp 130 1703 10316
intro 10317
dne 10318
intro 10319
intro 10320
gen 10321
gen 10322
gen 10323
gen 10324
mp 144 10163 10325
intro 10326
= 6864 17
spec 7160 8 1703
+ 285 18
= 10330 1
= 10330 13
= 1 2356
refl 2344
law 10334
subst 10333 2344 111 1703 10335
subst 2206 111 2344 10336 2330
+ 1 6273
+ 2356 5
= 1 10339
= 10339 1
+ 6406 5
= 10342 1
+ 5 3224
spec 32 126 9788
+ 17 2358
= 10346 25
spec 5879 1 5880
refl 6865
law 10349
subst 10347 127 3224 10348 10350
+ 17 2351
= 6407 10352
spec 3929 126 3930
spec 10353 1 10354
subst 10343 6865 10344 10351 10355
subst 10343 10344 10338 10345 10356
= 10339 13
spec 5879 5 5880
refl 6882
law 10360
subst 10358 2344 6273 10359 10361
subst 10341 9816 10338 10357 10362
subst 10340 6882 10338 10363 10361
+ 126 13
+ 285 6356
= 10366 1
+ 5 2356
= 10368 8
refl 10232
law 10370
subst 10369 2344 6273 10359 10371
spec 5891 1 5892
spec 9411 5 10373
subst 10367 10232 10338 10372 10374
= 10330 2351
refl 6864
law 10377
subst 10376 8 13 8297 10378
subst 10331 10365 10338 10375 10379
subst 10331 10338 6882 10364 10380
subst 10332 2344 111 10337 10381
subst 10331 112 17 9878 10382
mp 10328 10329 10383
intro 10384
mp 7162 1703 10385
intro 10386
gen 10387
mp 115 1703 10388
intro 10389
dne 10390
mp 2309 1703 10391
intro 10392
gen 10393
mp 115 1703 10394
intro 10395
dne 10396
intro 10397
intro 10398
gen 10399
gen 10400
gen 10401
mp 125 10327 10402
intro 10403
= 3882 1
spec 105 0 1703
= 2321 1
subst 10407 5 1 1703 3887
mp 10405 10406 10408
intro 10409
intro 10410
gen 10411
gen 10412
mp 110 10404 10413
intro 10414
= 3963 192
spec 99 51 1703
= 1 6
subst 10418 192 476 8795 9583
subst 8783 476 192 10419 8779
mp 10416 10417 10420
intro 10421
gen 10422
mp 102 10415 10423
intro 10424
spec 94 1 1703
mp 3 10426 7401
intro 10427
gen 10428
mp 97 10425 10429
intro 10430
= 5043 1
spec 89 0 1703
mp 10432 10433 8787
intro 10434
gen 10435
mp 92 10431 10436
intro 10437
= 2089 0
spec 84 0 1703
mul0 1
law 10441
mp 10439 10440 10442
intro 10443
gen 10444
mp 87 10438 10445
intro 10446
* 834 5
= 10448 1
* 1 18
* 5 834
= 10451 1
+ 3979 64
+ 9855 9895
= 10454 1
+ 70 64
+ 147 9895
= 10457 7040
spec 66 1 1703
spec 65 5 10459
refl 10456
law 10461
subst 10458 64 59 10460 10462
+ 1 9895
= 10454 10464
spec 65 17 10459
refl 10453
law 10467
subst 10465 3979 70 10466 10468
subst 10455 10456 77 10463 10469
* 5 112
+ 9855 59
= 10471 10472
spec 74 1 1703
spec 73 17 10474
spec 10473 5 10475
subst 10452 10453 77 10470 10476
* 834 1
* 1 834
= 10478 10479
spec 66 18 1703
spec 10480 1 10481
subst 10449 10450 77 10477 10482
gen 10483
gen 10484
gen 10485
mp 81 10447 10486
intro 10487
* 17 9606
* 17 192
+ 69 10490
= 10489 10491
imp 72 10492
all 10493
* 5 5043
+ 59 5033
= 10495 10496
ind 72
* 17 3882
= 10499 1
= 69 1
+ 59 0
+ 69 0
= 10503 506
= 1 5037
refl 5033
law 10506
subst 10505 5033 0 5046 10507
refl 10502
law 10509
subst 10504 0 5033 10508 10510
= 1 10503
add0 59
law 10513
subst 10512 10502 59 10514 10510
subst 10501 10502 10496 10511 10515
= 10499 70
refl 10495
law 10518
subst 10517 5043 1 8787 10519
subst 10500 59 10496 10516 10520
mp 10497 10498 10521
* 111 9620
= 10523 1
* 17 9
s 18
* 111 10526
= 10527 1
+ 68 17
* 111 18
+ 10530 111
= 10531 1
+ 71 17
+ 215 147
+ 10534 111
= 10535 1
+ 70 17
+ 69 10537
+ 147 111
+ 215 10539
= 10540 531
* 111 6
= 1 10542
mulS 17 1
law 10544
refl 10490
law 10546
subst 10543 10490 10537 10545 10547
refl 10538
law 10549
subst 10541 10537 10490 10548 10550
+ 10534 1
+ 215 7040
= 10552 10553
+ 7446 1
+ 739 8
= 10555 10556
all 10557
spec 23 69 1703
spec 10558 70 10559
spec 10554 17 10560
subst 10536 10538 10491 10551 10561
= 10531 3225
refl 10529
law 10564
subst 10563 68 71 1703 10565
subst 10532 10533 10491 10562 10566
mulS 17 8
law 10568
subst 10528 10529 10491 10567 10569
= 10523 219
addS 5 1
law 10572
refl 10489
law 10574
subst 10571 9606 9 10573 10575
subst 10524 10525 10491 10570 10576
intro 10577
gen 10578
mp 10494 10522 10579
gen 10580
gen 10581
mp 75 10488 10582
intro 10583
* 5 192
* 192 5
= 10585 10586
imp 65 10587
all 10588
= 2089 48
ind 65
= 5033 1
= 1 909
refl 48
law 10594
subst 10593 48 0 5725 10595
subst 10592 0 48 10596 10442
mp 10590 10591 10597
* 17 6
= 10599 1
+ 59 5
+ 69 17
= 10602 1
+ 64 5
* 6 17
= 1 10605
spec 62 1 1703
spec 61 5 10607
refl 10586
law 10609
subst 10606 10586 10604 10608 10610
= 10602 42
refl 10601
law 10613
subst 10612 59 64 1703 10614
subst 10603 10604 10586 10611 10615
mulS 5 1
law 10617
subst 10600 10601 10586 10616 10618
intro 10619
gen 10620
mp 10589 10598 10621
gen 10622
mp 67 10584 10623
intro 10624
* 6 192
+ 10585 192
= 10626 10627
imp 61 10628
all 10629
+ 2089 0
= 9156 10631
ind 61
= 9160 1
= 1 5034
add0 2089
law 10636
refl 10631
law 10638
subst 10635 10631 2089 10637 10639
= 1 5033
refl 2089
law 10642
subst 10641 2089 0 10442 10643
subst 2403 2089 10631 10640 10644
subst 10634 0 10631 10645 9164
mp 10632 10633 10646
* 167 6
= 10648 1
+ 7608 167
= 10650 1
+ 60 6
+ 69 5
+ 10653 167
= 10654 1
+ 60 5
s 10656
+ 10653 17
s 10658
= 10659 1
+ 10601 1
s 10661
+ 10602 5
s 10663
= 10664 1
+ 10601 192
+ 10602 6
= 10667 9608
= 1 10599
refl 10585
law 10670
subst 10669 10585 10601 10618 10671
refl 10666
law 10673
subst 10668 10601 10585 10672 10674
= 1 10667
addS 10601 1
law 10677
subst 10676 10666 10662 10678 10674
subst 10665 10666 10627 10675 10679
= 10659 192
+ 10653 1
+ 506 5
= 10682 10683
+ 7399 1
+ 531 5
= 10685 10686
all 10687
spec 29 59 1703
spec 10688 1 10689
spec 10684 5 10690
refl 10657
law 10692
subst 10681 10656 10661 10691 10693
subst 10660 10662 10627 10680 10694
addS 60 5
law 10696
subst 10655 10657 10627 10695 10697
= 10650 9612
subst 10699 58 60 1703 9288
subst 10651 10652 10627 10698 10700
mulS 6 1
law 10702
subst 10649 9286 10627 10701 10703
intro 10704
gen 10705
mp 10630 10647 10706
gen 10707
mp 63 10625 10708
intro 10709
* 51 192
= 10711 192
imp 56 10712
all 10713
* 51 0
= 10715 0
ind 56
mul0 51
law 10718
mp 10716 10717 10719
* 51 6
= 10721 1
+ 55 51
+ 313 51
= 10724 1
+ 55 0
s 10726
+ 313 0
s 10728
= 10729 1
s 55
= 314 192
refl 10731
law 10733
subst 10732 55 1 1703 10734
= 10729 192
add0 55
law 10737
refl 10727
law 10739
subst 10736 10726 55 10738 10740
subst 10730 10731 192 10735 10741
addS 55 0
law 10743
subst 10725 10727 192 10742 10744
mulS 51 1
law 10746
subst 10722 10723 192 10745 10747
intro 10748
gen 10749
mp 10714 10720 10750
mp 57 10710 10751
intro 10752
= 7128 1
+ 2089 1
+ 5033 5
= 10756 1
= 10756 13
refl 10755
law 10759
subst 10758 2089 0 10442 10760
subst 10757 2 1 7401 10761
mulS 1 0
law 10763
subst 10754 10755 1 10762 10764
gen 10765
mp 54 10753 10766
intro 10767
* 0 192
= 10769 0
imp 49 10770
all 10771
* 0 0
= 10773 0
ind 49
mul0 0
law 10776
mp 10774 10775 10777
* 0 6
= 10779 1
+ 48 0
+ 909 0
= 10782 1
add0 48
law 10784
subst 10783 48 0 1703 10785
mulS 0 1
law 10787
subst 10780 10781 0 10786 10788
intro 10789
gen 10790
mp 10772 10778 10791
mp 50 10768 10792
intro 10793
= 112 25
imp 10795 2276
= 127 8
imp 10797 5143
all 10798
spec 40 17 1703
spec 10799 5 10800
spec 10796 1 10801
= 861 1
spec 14 5 8778
subst 10803 13 8 10804 1703
subst 6580 42 8 10805 5935
mp 36 10802 10806
intro 10807
gen 10808
gen 10809
gen 10810
mp 47 10794 10811
intro 10812
+ 17 192
= 10814 9606
imp 10815 37
imp 38 10816
all 10817
= 3882 5043
imp 10819 103
ind 38
subst 10407 5043 1 8787 1703
subst 751 3882 1 10822 6692
intro 10823
mp 10820 10821 10824
= 9672 9
inj 25 8
law 10827
+ 111 6
= 10829 1
subst 10830 9606 9 10573 1703
= 1 10829
addS 17 1
law 10833
refl 10814
law 10835
subst 10832 10814 9672 10834 10836
subst 9675 10814 9 10831 10837
mp 10826 10828 10838
mp 36 1703 10839
intro 10840
intro 10841
gen 10842
mp 10818 10825 10843
gen 10844
gen 10845
mp 41 10813 10846
intro 10847
+ 111 18
= 10849 1
+ 834 5
= 10851 1
+ 6356 1
+ 17 112
= 851 10854
spec 3929 17 3930
spec 10855 1 10856
= 10851 13
refl 19
law 10859
subst 10858 18 6356 6366 10860
subst 10852 10853 31 10857 10861
= 1 10851
+ 834 1
+ 111 25
= 10864 10865
spec 6884 5 6885
spec 10866 1 10867
subst 10863 19 20 10868 10860
subst 10850 19 31 10862 10869
gen 10870
gen 10871
gen 10872
mp 35 10848 10873
intro 10874
+ 17 13
+ 134 17
= 1 10877
spec 6884 1 6885
spec 3928 5 10879
refl 26
law 10881
subst 10878 26 10876 10880 10882
= 10849 112
refl 20
law 10885
subst 10884 8 13 8297 10886
subst 10850 10876 26 10883 10887
subst 10852 20 26 10888 10868
gen 10889
gen 10890
gen 10891
mp 30 10875 10892
intro 10893
+ 18 192
+ 17 9606
= 10895 10896
imp 21 10897
all 10898
+ 8 0
+ 5 5043
= 10900 10901
ind 21
+ 18 0
= 10904 1
= 18 25
= 1 3882
refl 5043
law 10908
subst 10907 5043 1 8787 10909
subst 10906 1 5043 10910 6694
add0 8
law 10912
subst 10905 8 10901 10911 10913
mp 10902 10903 10914
+ 834 6
= 10916 1
s 19
s 10851
= 10919 1
s 20
s 10849
= 10922 1
+ 17 9
+ 111 10526
= 10925 112
= 1 9620
subst 10927 9606 9 10573 9649
refl 10924
law 10929
subst 10926 9 9606 10928 10930
= 1 10925
addS 17 8
law 10933
subst 10932 10924 10921 10934 10930
subst 10923 10924 10896 10931 10935
= 10919 192
refl 10918
law 10938
subst 10937 19 20 1703 10939
subst 10920 10921 10896 10936 10940
addS 18 1
law 10942
subst 10917 10918 10896 10941 10943
intro 10944
gen 10945
mp 10899 10915 10946
gen 10947
gen 10948
mp 24 10894 10949
intro 10950
+ 192 5
= 9606 10952
imp 14 10953
all 10954
= 5043 2
ind 14
= 1 8333
refl 2
law 10959
subst 10958 2 1 7401 10960
subst 10405 1 2 10961 8787
mp 10956 10957 10962
= 10526 1
s 13
+ 6 17
= 1 10966
spec 11 1 1703
spec 10 5 10968
refl 10952
law 10970
subst 10967 10952 10965 10969 10971
= 10526 192
refl 9
law 10974
subst 10973 8 13 1703 10975
subst 10964 10965 10952 10972 10976
subst 9621 9 10952 10977 10573
intro 10978
gen 10979
mp 10955 10963 10980
gen 10981
mp 16 10951 10982
intro 10983
+ 6 192
s 9606
= 10985 10986
imp 10 10987
all 10988
+ 192 0
= 10990 8784
ind 10
+ 6 0
= 10993 1
subst 9561 1 5043 10910 9583
add0 192
law 10996
subst 10994 192 8784 10995 10997
mp 10991 10992 10998
+ 167 6
= 11000 1
s 7
s 9622
= 11003 1
s 9
s 10526
= 11006 192
refl 11005
law 11008
subst 11007 9 9606 10928 11009
= 11003 192
refl 11002
law 11012
subst 11011 7 9 1703 11013
subst 11004 11005 10986 11010 11014
addS 6 1
law 11016
subst 11001 11002 10986 11015 11017
intro 11018
gen 11019
mp 10989 10999 11020
gen 11021
mp 12 10984 11022
intro 11023
+ 0 192
= 11025 192
imp 3 11026
all 11027
= 5040 0
ind 3
mp 11029 11030 5042
+ 0 6
= 11032 1
s 2
s 8333
= 11035 192
refl 11034
law 11037
subst 11036 2 1 1703 11038
addS 0 1
law 11040
subst 11033 11034 192 11039 11041
intro 11042
gen 11043
mp 11028 11031 11044
mp 4 11024 11045"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False))) → ((∀ n0 : Nat, ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False)) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (n1 = n3)))))))) → ((((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False))) → (∀ n0 : Nat, ((((((n0 = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))))) → ((∀ n0 : Nat, ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))))))))))))))))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) ∧ ((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))))))))))))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n1) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n3 + (n0 * n6))))) → (n1 = n3)))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n1 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = (n2 + (n0 * n6)))))))))))) ∧ (((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))))))))))))))))))))) → (∀ n0 : Nat, (((((n0 = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((n0 = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) ∧ ((∃ n4 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3))))))))))))))))))))) :=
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
