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
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n5
v n4
* 13 14
= 15 3
v n3
v n2
* 17 18
= 19 3
v n1
v n0
* 21 22
= 23 3
* 0 9
* 1 10
+ 25 26
* 6 13
* 5 14
+ 28 29
+ 27 30
+ 31 18
* 1 9
* 0 10
+ 33 34
* 5 13
* 6 14
+ 36 37
+ 35 38
+ 39 17
= 32 40
* 0 13
* 1 14
+ 42 43
* 5 9
* 6 10
+ 45 46
+ 44 47
+ 48 22
* 1 13
* 0 14
+ 50 51
* 6 9
* 5 10
+ 53 54
+ 52 55
+ 56 21
= 49 57
+ 17 18
* 59 59
+ 21 22
* 61 61
+ 60 62
+ 0 1
* 64 64
+ 5 6
* 66 66
+ 65 67
+ 9 10
* 69 69
+ 13 14
* 71 71
+ 70 72
* 68 73
= 63 74
s 3
+ 76 22
+ 6 9
* 78 78
+ 10 13
* 80 80
+ 79 81
= 77 82
bot
imp 83 84
all 85
imp 86 84
v n12
+ 88 0
* 89 89
+ 1 5
* 91 91
+ 90 92
+ 93 22
+ 14 17
* 95 95
+ 18 21
* 97 97
+ 96 98
= 94 99
imp 100 84
all 101
imp 102 84
imp 87 103
imp 104 84
imp 75 105
imp 106 84
imp 58 107
imp 41 108
imp 24 109
imp 20 110
imp 16 111
imp 12 112
imp 8 113
imp 4 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126
s 76
+ 128 22
= 129 21
imp 130 84
all 131
imp 132 84
= 23 18
imp 134 84
all 135
imp 136 84
= 22 76
imp 138 84
= 22 21
imp 139 140
imp 137 141
all 142
imp 143 84
imp 133 144
imp 145 84
* 22 22
= 147 76
imp 148 84
* 9 17
* 10 18
+ 150 151
* 14 21
* 13 22
+ 153 154
+ 152 155
+ 156 3
* 10 17
* 9 18
+ 158 159
* 13 21
* 14 22
+ 161 162
+ 160 163
+ 164 6
= 157 165
* 9 21
* 10 22
+ 167 168
* 13 17
* 14 18
+ 170 171
+ 169 172
+ 173 3
* 10 21
* 9 22
+ 175 176
* 14 17
* 13 18
+ 178 179
+ 177 180
+ 181 3
= 174 182
= 73 76
imp 184 84
= 63 76
imp 185 186
imp 183 187
imp 166 188
imp 24 189
imp 20 190
imp 16 191
imp 12 192
all 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
imp 201 84
imp 149 202
imp 203 84
imp 204 84
* 21 21
+ 206 147
= 207 18
imp 208 84
all 209
imp 210 84
imp 211 84
all 212
imp 213 84
imp 205 214
imp 146 215
all 216
imp 127 217"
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
s 51
+ 246 1
= 247 5
imp 248 89
all 249
imp 250 89
= 59 17
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 5
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
imp 264 251
all 265
imp 231 89
all 267
imp 268 89
imp 269 206
all 270
imp 255 255
imp 102 272
all 273
imp 274 89
imp 92 275
imp 276 89
imp 277 89
imp 102 278
imp 279 89
all 280
+ 51 1
= 282 5
imp 283 89
all 284
imp 285 89
imp 286 212
all 287
= 282 6
imp 289 89
all 290
imp 291 89
all 292
s 127
= 7 294
imp 295 89
all 296
imp 297 89
* 294 1
+ 299 5
= 300 17
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 7 127
imp 313 89
all 314
imp 315 89
+ 69 1
= 317 127
imp 318 89
imp 316 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 286 327
all 328
all 329
= 17 0
= 1 127
imp 331 332
= 282 127
imp 334 89
all 335
imp 336 89
* 127 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 316 344
imp 345 89
imp 337 346
imp 347 89
imp 333 348
imp 349 89
imp 321 350
all 351
all 352
all 353
all 354
= 5 0
= 1 17
imp 356 357
= 282 17
imp 359 89
all 360
imp 361 89
= 7 17
imp 363 89
all 364
imp 365 89
+ 70 5
= 367 127
imp 368 89
all 369
imp 370 89
imp 371 89
imp 366 372
imp 373 89
imp 362 374
imp 375 89
imp 358 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
imp 188 123
all 384
all 385
= 59 127
imp 387 89
all 388
imp 389 89
= 59 142
imp 391 89
all 392
imp 393 89
imp 390 255
imp 394 395
all 396
imp 397 89
imp 255 398
imp 399 89
imp 400 89
imp 390 401
imp 402 89
imp 394 255
imp 390 404
all 405
imp 406 89
imp 390 407
imp 408 89
imp 409 89
imp 255 410
imp 411 89
imp 403 412
all 413
all 414
all 415
= 338 17
imp 417 89
all 418
imp 419 89
= 338 18
imp 421 89
all 422
imp 423 89
= 338 5
imp 425 89
all 426
imp 427 89
imp 424 428
imp 420 429
all 430
all 431
all 432
imp 424 420
imp 428 434
all 435
all 436
all 437
+ 17 163
+ 0 338
= 439 440
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 70 5
imp 448 89
all 449
imp 450 89
imp 447 451
all 452
all 453
v n5
* 455 5
+ 142 456
* 455 1
+ 127 458
= 457 459
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
+ 127 456
+ 17 458
= 467 468
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
= 457 468
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 475 482
imp 466 483
all 484
all 485
all 486
all 487
* 142 5
+ 127 489
* 142 1
+ 17 491
= 490 492
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
+ 17 489
+ 127 491
= 500 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 499 508
all 509
all 510
all 511
= 491 127
imp 513 89
all 514
imp 515 89
imp 499 475
imp 516 517
all 518
all 519
all 520
all 521
imp 451 447
all 523
all 524
= 59 455
imp 526 89
all 527
imp 528 89
imp 529 255
imp 394 530
all 531
imp 532 89
imp 394 533
imp 534 89
imp 535 89
imp 390 536
imp 537 89
imp 390 530
all 539
imp 540 89
imp 394 541
imp 542 89
imp 543 89
imp 255 544
imp 545 89
imp 538 546
imp 466 547
all 548
all 549
all 550
all 551
imp 331 356
= 7 142
imp 554 89
all 555
imp 556 89
* 127 17
+ 558 1
= 559 142
imp 560 89
imp 557 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 337 566
imp 567 89
imp 553 568
imp 569 89
imp 321 570
all 571
all 572
all 573
all 574
imp 356 206
imp 362 324
imp 577 89
imp 576 578
imp 579 89
imp 580 89
all 581
imp 582 89
all 583
all 584
imp 215 366
all 586
all 587
s 142
+ 589 1
s 455
= 590 591
imp 592 89
all 593
imp 594 89
* 589 5
+ 596 127
= 597 455
* 589 1
+ 599 17
= 600 455
imp 601 219
imp 598 602
imp 595 603
all 604
all 605
all 606
all 607
all 608
all 609
+ 294 1
= 611 455
imp 612 89
all 613
imp 614 89
* 142 127
+ 616 17
= 617 455
imp 618 89
imp 615 619
imp 620 89
= 7 455
imp 622 89
all 623
imp 624 89
+ 489 1
= 626 455
imp 627 89
imp 625 628
imp 629 89
= 127 5
= 17 1
imp 632 89
imp 631 633
imp 634 89
imp 630 635
imp 621 636
all 637
all 638
all 639
all 640
all 641
all 642
imp 350 321
imp 570 644
imp 337 645
all 646
all 647
all 648
all 649
imp 350 318
imp 570 651
all 652
all 653
all 654
all 655
+ 142 338
= 439 657
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 378 664
all 665
all 666
all 667
= 127 0
= 5 17
imp 669 670
= 282 142
imp 672 89
all 673
imp 674 89
= 184 142
imp 676 89
all 677
imp 678 89
+ 491 17
= 680 127
imp 681 89
all 682
imp 683 89
imp 684 89
imp 679 685
imp 686 89
imp 675 687
imp 688 89
imp 671 689
imp 690 89
imp 529 404
all 692
imp 693 89
imp 390 694
imp 695 89
imp 696 89
imp 394 697
imp 698 89
imp 546 699
imp 691 700
all 701
all 702
all 703
all 704
= 25 127
imp 706 89
all 707
imp 708 89
imp 403 89
all 710
imp 711 89
imp 709 712
all 713
all 714
all 715
all 712
all 717
imp 451 428
imp 420 719
all 720
all 721
all 722
* 558 1
= 724 163
imp 725 89
all 726
imp 727 89
imp 451 728
all 729
all 730
all 731
imp 331 89
imp 728 451
imp 733 734
all 735
all 736
all 737
= 338 455
imp 739 89
all 740
imp 741 89
= 338 142
imp 743 89
all 744
imp 745 89
v n6
= 59 747
imp 748 89
all 749
imp 750 89
imp 529 394
imp 751 752
all 753
imp 754 89
imp 746 755
imp 756 89
imp 757 89
imp 742 758
imp 759 89
* 17 455
= 59 761
imp 762 89
all 763
imp 764 89
* 17 142
= 59 766
imp 767 89
all 768
imp 769 89
* 17 127
= 59 771
imp 772 89
all 773
imp 774 89
imp 770 775
imp 765 776
imp 760 777
all 778
all 779
all 780
all 781
all 782
imp 119 451
all 784
all 785
imp 255 256
imp 390 787
all 788
= 55 17
imp 790 89
all 791
imp 792 89
= 59 51
imp 794 89
all 795
imp 796 89
imp 255 797
imp 390 798
all 799
imp 800 89
imp 97 801
imp 802 89
imp 803 89
imp 793 804
imp 805 89
imp 789 806
all 807
all 808
= 338 69
imp 810 89
all 811
imp 812 89
imp 420 813
all 814
all 815
all 816
imp 390 256
imp 255 818
all 819
= 59 558
imp 821 89
all 822
imp 823 89
imp 824 390
imp 390 824
imp 826 89
imp 825 827
imp 828 89
imp 820 829
all 830
all 831
all 832
imp 394 256
imp 255 834
all 835
imp 824 255
imp 255 824
imp 838 89
imp 837 839
imp 840 89
imp 836 841
all 842
all 843
all 844
= 247 127
imp 846 89
all 847
imp 848 89
imp 257 332
imp 394 850
all 851
imp 852 89
imp 849 853
imp 854 89
imp 420 89
imp 856 428
imp 813 857
imp 857 813
imp 859 89
imp 858 860
imp 861 89
imp 855 862
all 863
all 864
all 865
* 17 17
= 59 867
imp 670 89
imp 420 256
imp 869 870
imp 868 871
imp 855 872
all 873
all 874
all 875
imp 357 89
= 5 51
imp 878 89
imp 879 256
imp 877 880
imp 869 881
imp 868 882
imp 855 883
all 884
all 885
all 886
* 1 1
= 888 51
imp 889 89
v n7
* 891 747
= 892 0
* 455 142
= 894 0
= 558 0
* 891 127
* 747 17
+ 897 898
+ 489 458
+ 899 900
+ 901 0
* 747 127
* 891 17
+ 903 904
+ 456 491
+ 905 906
v n8
+ 907 908
= 902 909
* 891 5
* 747 1
+ 911 912
* 455 127
+ 914 161
+ 913 915
+ 916 0
* 747 5
* 891 1
+ 918 919
* 455 17
+ 616 921
+ 920 922
+ 923 0
= 917 924
+ 891 747
* 926 926
+ 455 142
* 928 928
+ 927 929
= 930 51
imp 931 89
+ 127 17
* 933 933
* 8 8
+ 934 935
= 936 51
imp 932 937
imp 925 938
imp 910 939
imp 99 940
imp 896 941
imp 895 942
imp 893 943
all 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
imp 952 89
imp 890 953
imp 954 89
hyp
= 51 888
* 5 5
= 247 958
imp 959 89
all 960
imp 961 89
= 51 1
imp 963 89
imp 251 964
spec 204 51 956
spec 965 888 966
= 8 958
imp 968 89
all 969
imp 970 89
= 247 17
imp 972 89
all 973
imp 974 89
imp 123 251
imp 975 976
all 977
spec 140 246 956
spec 978 1 979
spec 977 888 980
spec 265 1 956
mp 264 982 956
mp 251 981 983
* 5 51
+ 985 1
= 986 958
imp 987 89
all 988
imp 989 89
= 8 985
imp 991 89
all 992
imp 993 89
* 17 51
= 25 995
imp 996 89
all 997
imp 998 89
+ 995 1
= 1000 5
imp 1001 89
all 1002
imp 1003 89
imp 1004 123
imp 999 1005
spec 140 1 956
spec 139 52 1007
spec 1006 888 1008
= 1 52
spec 125 1 956
spec 124 52 1011
= 1 985
spec 53 1 956
refl 52
law 1015
subst 1013 52 1 1014 1016
mp 1010 1012 1017
mp 994 1009 1018
+ 958 1
= 1020 958
imp 1021 89
all 1022
imp 1023 89
= 1000 867
imp 1025 89
all 1026
imp 1027 89
+ 867 1
= 1029 5
imp 1030 89
all 1031
imp 1032 89
imp 1033 1004
imp 1028 1034
* 127 51
+ 1036 1
= 1037 17
imp 1038 89
all 1039
imp 1040 89
= 1037 5
imp 1042 89
all 1043
imp 1044 89
imp 123 1045
imp 1041 1046
all 1047
spec 140 52 956
spec 1048 888 1049
spec 1035 888 1050
= 25 17
imp 1052 89
all 1053
imp 1054 89
= 1000 69
imp 1056 89
all 1057
imp 1058 89
imp 286 1059
imp 1055 1060
= 128 127
imp 1062 89
all 1063
imp 1064 89
= 559 163
imp 1066 89
all 1067
imp 1068 89
imp 123 1069
imp 1065 1070
all 1071
spec 172 1 956
spec 171 1 1073
spec 1072 51 1074
spec 1061 1 1075
spec 107 1 956
mp 107 1076 1077
= 282 246
imp 1079 89
all 1080
imp 1081 89
imp 251 286
imp 1082 1083
imp 123 286
imp 362 1085
all 1086
spec 140 51 956
spec 1087 246 1088
spec 1084 1 1089
spec 117 51 956
mp 1082 1090 1091
mp 251 1092 983
mp 286 1078 1093
mp 990 1051 1094
= 888 888
= 958 1
imp 1097 1033
spec 125 888 956
spec 1098 888 1099
refl 888
law 1101
mp 1096 1100 1102
mp 1024 1095 1103
mp 990 1019 1104
mp 971 984 1105
mp 962 967 1106
= 1 958
subst 1108 888 51 956 1102
mp 957 1107 1109
intro 1110
mp 890 956 1111
= 936 908
imp 1113 89
= 930 908
imp 1115 89
* 930 936
* 908 908
= 1117 1118
v n9
= 247 1120
imp 1121 89
all 1122
imp 1123 89
v n10
= 59 1125
imp 1126 89
all 1127
imp 1128 89
= 1 1120
imp 257 1130
imp 1129 1131
all 1132
imp 1133 89
imp 1124 1134
imp 1135 89
= 247 1125
imp 1137 89
all 1138
imp 1139 89
v n11
= 59 1141
imp 1142 89
all 1143
imp 1144 89
= 1 1125
imp 257 1146
imp 1145 1147
all 1148
imp 1149 89
imp 1140 1150
imp 1151 89
+ 908 891
* 1153 1153
+ 747 455
* 1155 1155
+ 1154 1156
* 1157 1
* 1120 1120
= 1158 1159
= 1157 1120
imp 1161 89
imp 1130 89
= 1157 51
imp 1164 89
imp 1165 256
imp 1163 1166
imp 1162 1167
imp 1160 1168
imp 1152 1169
= 247 1141
imp 1171 89
all 1172
imp 1173 89
v n12
= 59 1175
imp 1176 89
all 1177
imp 1178 89
= 1 1141
imp 257 1180
imp 1179 1181
all 1182
imp 1183 89
imp 1174 1184
imp 1185 89
* 1125 1125
= 59 1187
= 5 1125
imp 1189 89
imp 1146 89
imp 1191 880
imp 1190 1192
imp 1188 1193
imp 1186 1194
all 1195
spec 886 908 956
spec 1196 930 1197
spec 1170 936 1198
mp 1136 1199 956
+ 142 127
* 1201 1201
* 18 18
+ 1202 1203
* 1157 1204
= 1205 1
+ 908 0
* 1207 1207
+ 0 0
* 1209 1209
+ 1208 1210
+ 1120 0
* 1212 1212
+ 1213 1210
= 1214 1
+ 1118 0
add0 1118
law 1217
+ 1118 1210
+ 1159 1210
+ 1159 1
= 1220 1221
= 1210 1
* 0 0
mul0 0
law 1225
* 0 1209
= 1227 48
add0 0
law 1229
refl 1227
law 1231
subst 1228 1209 0 1230 1232
* 1 1209
= 1210 1234
refl 1210
law 1236
subst 1235 1209 0 1230 1237
subst 1223 1227 1224 1233 1238
subst 1223 1224 0 1226 1239
refl 1219
law 1241
subst 1222 1210 0 1240 1242
+ 1 1210
= 1214 1244
= 1213 1
* 908 1207
* 1120 1212
* 1120 1
= 1248 1249
add0 908
law 1251
refl 1247
law 1253
subst 1250 1207 908 1252 1254
* 1 1212
= 1213 1256
refl 1208
law 1258
subst 1257 1207 908 1252 1259
subst 1246 1247 1118 1255 1260
refl 1211
law 1262
subst 1245 1208 1118 1261 1263
subst 1215 1219 1216 1243 1264
subst 1215 1216 1118 1218 1265
= 1 1214
= 1211 1117
= 282 1204
imp 1269 89
all 1270
imp 1271 89
+ 1157 1
= 1273 1214
imp 1274 89
all 1275
imp 1276 89
imp 1272 1277
imp 1278 89
imp 1268 1279
= 1224 0
* 908 0
= 1282 0
* 908 891
= 1284 0
* 747 455
= 1286 0
= 616 0
= 69 0
* 1120 0
= 1290 0
* 908 142
+ 1292 897
+ 921 918
+ 1293 1294
+ 1295 0
* 891 142
* 908 127
+ 1297 1298
+ 898 456
+ 1299 1300
+ 1301 1120
= 1296 1302
* 908 17
+ 1304 911
* 747 142
+ 1306 914
+ 1305 1307
+ 1308 1
* 908 5
+ 904 1310
+ 894 903
+ 1311 1312
+ 1313 0
= 1309 1314
* 2 2
+ 1213 1316
= 1317 1205
+ 929 934
= 282 1319
imp 1320 89
all 1321
imp 1322 89
+ 1120 908
* 1324 1324
+ 1325 927
+ 1326 1
+ 1125 0
* 1328 1328
+ 0 5
* 1330 1330
+ 1329 1331
= 1327 1332
imp 1333 89
all 1334
imp 1335 89
imp 1323 1336
imp 1337 89
imp 1318 1338
imp 1339 89
imp 1315 1340
imp 1303 1341
imp 49 1342
imp 1291 1343
imp 1289 1344
imp 1288 1345
imp 1287 1346
imp 1285 1347
* 1120 908
= 1349 0
* 1125 0
= 1351 0
* 1120 455
+ 1353 1292
+ 1354 905
+ 1355 0
* 908 455
* 1120 142
+ 1357 1358
+ 1359 899
+ 1360 1125
= 1356 1361
* 1120 127
+ 1363 1304
* 891 455
+ 1365 1306
+ 1364 1366
+ 1367 1
* 1120 17
+ 1298 1369
+ 1286 1297
+ 1370 1371
+ 1372 5
= 1368 1373
+ 1329 935
* 1326 1319
= 1375 1376
+ 1156 1202
= 282 1378
imp 1379 89
all 1380
imp 1381 89
+ 1125 1120
* 1383 1383
+ 1384 1154
+ 1385 1
+ 1141 0
* 1387 1387
+ 1388 1203
= 1386 1389
imp 1390 89
all 1391
imp 1392 89
imp 1382 1393
imp 1394 89
imp 1377 1395
imp 1396 89
imp 1374 1397
imp 1362 1398
imp 99 1399
imp 1352 1400
imp 896 1401
imp 895 1402
imp 893 1403
imp 1350 1404
all 1405
* 1125 1120
= 1407 0
* 1141 17
= 1409 0
* 1125 747
+ 1411 1353
+ 1412 1299
+ 1413 17
* 1120 747
* 1125 455
+ 1415 1416
+ 1417 1293
+ 1418 1141
= 1414 1419
* 1125 142
+ 1421 1363
* 908 747
+ 1423 1365
+ 1422 1424
+ 1425 1
* 1125 127
+ 1358 1427
+ 892 1357
+ 1428 1429
+ 1430 5
= 1426 1431
+ 1141 17
* 1433 1433
+ 1434 935
* 1385 1378
= 1435 1436
= 282 930
imp 1438 89
all 1439
imp 1440 89
+ 1141 1125
* 1442 1442
+ 1443 1325
+ 1444 1
+ 1175 127
* 1446 1446
+ 1447 1203
= 1445 1448
imp 1449 89
all 1450
imp 1451 89
imp 1441 1452
imp 1453 89
imp 1437 1454
imp 1455 89
imp 1432 1456
imp 1420 1457
imp 99 1458
imp 1410 1459
imp 1288 1460
imp 1287 1461
imp 1285 1462
imp 1408 1463
all 1464
all 1465
* 1141 1125
= 1467 0
* 1141 891
+ 1469 1411
+ 1470 1359
+ 1471 17
* 1125 891
* 1141 747
+ 1473 1474
+ 1475 1354
+ 1476 127
= 1472 1477
* 1141 455
+ 1479 1421
* 1120 891
+ 1481 1423
+ 1480 1482
+ 1483 1
* 1141 142
+ 1416 1485
+ 1284 1415
+ 1486 1487
+ 1488 5
= 1484 1489
* 1444 930
= 936 1491
= 282 1157
imp 1493 89
all 1494
imp 1495 89
+ 1175 1141
* 1497 1497
+ 1498 1384
+ 1499 1
= 1500 1204
imp 1501 89
all 1502
imp 1503 89
imp 1496 1504
imp 1505 89
imp 1492 1506
imp 1507 89
imp 1490 1508
imp 1478 1509
imp 99 1510
imp 896 1511
imp 895 1512
imp 893 1513
imp 1350 1514
imp 1468 1515
all 1516
all 1517
all 1518
* 1175 1141
= 1520 0
= 1306 0
* 1175 908
+ 1523 1469
+ 1415 1421
+ 1524 1525
+ 1526 17
* 1141 908
* 1175 891
+ 1528 1529
+ 1411 1358
+ 1530 1531
+ 1532 127
= 1527 1533
* 1175 747
+ 1535 1485
* 1125 908
+ 1537 1481
+ 1536 1538
+ 1539 1
* 1175 142
+ 1474 1541
+ 1349 1473
+ 1542 1543
+ 1544 5
= 1540 1545
+ 747 142
* 1547 1547
+ 1154 1548
* 1499 1549
= 936 1550
+ 891 455
* 1552 1552
+ 1325 1553
= 282 1554
imp 1555 89
all 1556
imp 1557 89
v n13
+ 1559 1175
* 1560 1560
+ 1561 1443
+ 1562 1
= 1563 1204
imp 1564 89
all 1565
imp 1566 89
imp 1558 1567
imp 1568 89
imp 1551 1569
imp 1570 89
imp 1546 1571
imp 1534 1572
imp 99 1573
imp 896 1574
imp 1522 1575
imp 1285 1576
imp 1408 1577
imp 1521 1578
all 1579
all 1580
all 1581
all 1582
* 1559 1175
= 1584 0
* 1559 1120
+ 1586 1523
+ 1587 1486
+ 1588 17
* 1175 1120
* 1559 908
+ 1590 1591
+ 1592 1480
+ 1593 127
= 1589 1594
* 1559 455
+ 1596 1541
* 1141 1120
+ 1598 1537
+ 1597 1599
+ 1600 1
* 1175 455
* 1559 142
+ 1602 1603
+ 1407 1528
+ 1604 1605
+ 1606 5
= 1601 1607
+ 1325 929
* 1562 1609
= 936 1610
+ 1384 1156
= 282 1612
imp 1613 89
all 1614
imp 1615 89
v n14
+ 1617 1559
* 1618 1618
+ 1619 1498
+ 1620 1
= 1621 1204
imp 1622 89
all 1623
imp 1624 89
imp 1616 1625
imp 1626 89
imp 1611 1627
imp 1628 89
imp 1608 1629
imp 1595 1630
imp 99 1631
imp 896 1632
imp 895 1633
imp 1350 1634
imp 1468 1635
imp 1585 1636
all 1637
all 1638
all 1639
all 1640
all 1641
* 1617 1559
= 1643 0
= 1411 0
* 1617 1125
* 1559 747
+ 1646 1647
+ 1479 1541
+ 1648 1649
+ 1650 17
* 1559 1125
* 1617 747
+ 1652 1653
+ 1602 1485
+ 1654 1655
+ 1656 127
= 1651 1657
* 1617 455
+ 1659 1603
* 1175 1125
+ 1661 1474
+ 1660 1662
+ 1663 1
* 1617 142
+ 1596 1665
+ 1467 1535
+ 1666 1667
+ 1668 5
= 1664 1669
+ 1125 747
* 1671 1671
+ 1672 929
* 1620 1673
= 936 1674
+ 1141 891
* 1676 1676
+ 1677 1156
= 282 1678
imp 1679 89
all 1680
imp 1681 89
v n15
+ 1683 1617
* 1684 1684
+ 1685 1561
+ 1686 1
= 1687 1204
imp 1688 89
all 1689
imp 1690 89
imp 1682 1691
imp 1692 89
imp 1675 1693
imp 1694 89
imp 1670 1695
imp 1658 1696
imp 99 1697
imp 896 1698
imp 895 1699
imp 1645 1700
imp 1521 1701
imp 1644 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
* 1683 1617
= 1710 0
* 1683 891
+ 1712 1653
+ 1713 1604
+ 1714 17
* 1617 891
* 1683 747
+ 1716 1717
+ 1718 1597
+ 1719 127
= 1715 1720
* 1683 455
+ 1722 1665
* 1559 891
+ 1724 1535
+ 1723 1725
+ 1726 1
* 1683 142
+ 1659 1728
+ 1529 1647
+ 1729 1730
+ 1731 5
= 1727 1732
* 1686 930
= 936 1734
v n16
+ 1736 1683
* 1737 1737
+ 1738 1619
+ 1739 1
= 1740 1204
imp 1741 89
all 1742
imp 1743 89
imp 1496 1744
imp 1745 89
imp 1735 1746
imp 1747 89
imp 1733 1748
imp 1721 1749
imp 99 1750
imp 896 1751
imp 895 1752
imp 893 1753
imp 1585 1754
imp 1711 1755
all 1756
all 1757
all 1758
all 1759
all 1760
all 1761
all 1762
* 1736 1683
= 1764 0
* 1617 908
= 1766 0
* 1736 891
+ 1768 1717
+ 1357 1665
+ 1769 1770
+ 1771 17
* 1736 747
+ 1712 1773
+ 1659 1292
+ 1774 1775
+ 1776 127
= 1772 1777
* 1736 455
+ 1779 1728
+ 1716 1423
+ 1780 1781
+ 1782 1
* 1736 142
+ 1722 1784
+ 1284 1653
+ 1785 1786
+ 1787 5
= 1783 1788
+ 1617 908
* 1790 1790
+ 1738 1791
* 1792 930
= 936 1793
v n17
+ 1795 1736
* 1796 1796
+ 1683 1120
* 1798 1798
+ 1797 1799
+ 1800 1
= 1801 1204
imp 1802 89
all 1803
imp 1804 89
imp 1496 1805
imp 1806 89
imp 1794 1807
imp 1808 89
imp 1789 1809
imp 1778 1810
imp 99 1811
imp 896 1812
imp 895 1813
imp 893 1814
imp 1767 1815
imp 1765 1816
all 1817
all 1818
all 1819
all 1820
all 1821
all 1822
all 1823
all 1824
* 1795 1736
= 1826 0
* 1795 891
+ 1828 1773
+ 1829 1359
+ 1830 17
* 1795 747
+ 1768 1832
+ 1833 1354
+ 1834 127
= 1831 1835
* 1795 455
+ 1837 1784
+ 1838 1482
+ 1839 1
* 1795 142
+ 1779 1841
+ 1842 1487
+ 1843 5
= 1840 1844
+ 1797 1325
* 1846 930
= 936 1847
v n18
+ 1849 1795
* 1850 1850
+ 1851 1384
+ 1852 1
= 1853 1204
imp 1854 89
all 1855
imp 1856 89
imp 1496 1857
imp 1858 89
imp 1848 1859
imp 1860 89
imp 1845 1861
imp 1836 1862
imp 99 1863
imp 896 1864
imp 895 1865
imp 893 1866
imp 1350 1867
imp 1827 1868
all 1869
all 1870
all 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
* 1849 1125
= 1879 0
* 1849 891
+ 1881 1411
+ 1882 1359
+ 1883 17
* 1849 747
+ 1473 1885
+ 1886 1354
+ 1887 127
= 1884 1888
* 1849 455
+ 1890 1421
+ 1891 1482
+ 1892 1
* 1849 142
+ 1416 1894
+ 1895 1487
+ 1896 5
= 1893 1897
+ 1849 1125
* 1899 1899
+ 1900 1325
* 1901 930
= 936 1902
v n19
+ 1904 1141
* 1905 1905
+ 1906 1384
+ 1907 1
= 1908 1204
imp 1909 89
all 1910
imp 1911 89
imp 1496 1912
imp 1913 89
imp 1903 1914
imp 1915 89
imp 1898 1916
imp 1889 1917
imp 99 1918
imp 896 1919
imp 895 1920
imp 893 1921
imp 1350 1922
imp 1880 1923
all 1924
all 1925
all 1926
all 1927
all 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1519
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
spec 1942 891 956
spec 1934 747 1943
spec 1878 455 1944
spec 1825 142 1945
spec 1763 127 1946
spec 1709 17 1947
spec 1642 5 1948
spec 1583 1 1949
spec 1519 908 1950
spec 1466 0 1951
spec 1406 0 1952
spec 1348 0 1953
mp 893 1954 956
mp 895 1955 956
mp 896 1956 956
mp 99 1957 956
mul0 908
law 1959
mp 1283 1958 1960
mp 1281 1961 1226
mp 910 1962 956
mp 925 1963 956
mp 1268 956 956
intro 1965
intro 1966
mp 1280 1964 1967
intro 1968
dne 1969
subst 1267 1211 1117 1970 1263
subst 1206 1211 1118 1266 1971
mp 1119 1200 1972
+ 958 888
= 1974 1125
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
+ 1154 888
= 1982 1120
imp 1983 89
all 1984
imp 1985 89
spec 1979 926 956
spec 1984 928 956
mp 1115 1988 956
intro 1989
mp 1986 1987 1990
intro 1991
mp 1981 956 1992
intro 1993
mp 1116 1973 1994
+ 1202 888
= 1996 1120
imp 1997 89
all 1998
imp 1999 89
spec 1979 933 956
spec 1998 8 956
mp 1113 2002 956
intro 2003
mp 2000 2001 2004
intro 2005
mp 1981 956 2006
intro 2007
mp 1114 1995 2008
intro 2009
intro 2010
intro 2011
intro 2012
intro 2013
intro 2014
gen 2015
gen 2016
gen 2017
gen 2018
gen 2019
gen 2020
gen 2021
gen 2022
mp 952 1112 2023
intro 2024
mp 955 956 2025
intro 2026
dne 2027
intro 2028
intro 2029
gen 2030
intro 2031
intro 2032
= 64 867
= 247 142
imp 2035 89
all 2036
imp 2037 89
= 1 142
imp 257 2039
imp 529 2040
all 2041
imp 2042 89
imp 2038 2043
imp 2044 89
* 127 127
= 59 2046
= 5 127
imp 2048 89
= 491 17
imp 2050 89
all 2051
imp 2052 89
imp 2053 256
imp 2049 2054
imp 2047 2055
imp 2045 2056
= 247 455
imp 2058 89
all 2059
imp 2060 89
= 1 455
imp 257 2062
imp 751 2063
all 2064
imp 2065 89
imp 2061 2066
imp 2067 89
* 142 142
= 59 2069
= 5 142
imp 2071 89
= 458 17
imp 2073 89
all 2074
imp 2075 89
imp 2076 256
imp 2072 2077
imp 2070 2078
imp 2068 2079
all 2080
spec 875 17 956
spec 2081 1 2082
spec 2057 5 2083
mp 855 2084 956
* 5 17
= 2086 1
= 1 69
* 1 17
= 70 2089
spec 66 5 956
spec 2090 1 2091
refl 59
law 2093
subst 2088 59 64 2092 2094
subst 2087 59 867 956 2095
mp 2034 2085 2096
mp 877 2097 956
mp 428 2098 956
intro 2099
mp 856 956 956
mp 428 2100 2101
mp 878 956 2102
intro 2103
dne 2104
mp 256 956 2105
intro 2106
= 70 2046
= 17 127
imp 2109 89
imp 516 256
imp 2110 2111
imp 2108 2112
imp 2045 2113
spec 2081 5 2082
spec 2114 1 2115
mp 855 2116 956
mp 868 2117 956
mp 869 2118 956
mp 420 2119 956
mp 256 956 2120
intro 2121
mp 856 2107 2122
intro 2123
dne 2124
intro 2125
= 491 163
imp 2127 89
all 2128
imp 2129 89
imp 516 89
= 491 5
imp 2132 89
all 2133
imp 2134 89
imp 2131 2135
imp 2130 2136
imp 2136 2130
imp 2138 89
imp 2137 2139
imp 2140 89
imp 2045 2141
= 458 69
imp 2143 89
all 2144
imp 2145 89
imp 2076 89
= 458 5
imp 2148 89
all 2149
imp 2150 89
imp 2147 2151
imp 2146 2152
imp 2152 2146
imp 2154 89
imp 2153 2155
imp 2156 89
imp 2068 2157
all 2158
spec 865 17 956
spec 2159 5 2160
spec 2142 1 2161
mp 855 2162 956
mp 858 956 956
intro 2164
intro 2165
mp 861 2163 2166
intro 2167
dne 2168
subst 2088 59 867 956 2094
= 867 867
= 338 2046
imp 2172 89
spec 2173 17 956
refl 867
law 2175
mp 2171 2174 2176
intro 2177
subst 2135 867 59 2170 2178
mp 813 2169 2179
mp 857 2126 2180
intro 2181
intro 2182
intro 2183
intro 2184
intro 2185
gen 2186
gen 2187
gen 2188
mp 887 2033 2189
intro 2190
= 64 127
= 142 208
imp 2193 89
all 2194
imp 669 89
spec 213 127 956
= 0 127
= 0 1
imp 2199 89
imp 286 2200
spec 204 0 956
spec 2201 127 2202
spec 1084 127 1089
mp 1082 2204 1091
mp 2038 956 956
intro 2206
intro 2207
mp 2044 956 2208
intro 2209
dne 2210
mp 2038 2205 2211
mp 675 2203 2212
refl 127
law 2214
subst 2039 127 0 956 2215
mp 2198 2213 2216
intro 2217
mp 2196 2197 2218
= 17 51
* 51 208
= 235 2221
* 127 208
= 2223 2221
= 127 51
imp 2224 2225
* 142 208
= 2227 236
= 142 5
imp 2228 2229
all 2230
spec 244 17 956
spec 2231 51 2232
spec 2226 1 2233
= 338 55
* 127 455
= 2236 1
* 51 142
= 771 1
* 51 455
= 1 2240
spec 56 142 956
refl 2238
law 2243
subst 2241 2238 142 2242 2244
subst 2239 142 2238 2245 956
* 1 127
= 2236 2247
refl 5
law 2249
subst 357 5 142 956 2250
= 1 914
* 1 455
= 458 2253
spec 66 142 956
spec 2254 17 2255
refl 161
law 2257
subst 2252 161 766 2256 2258
subst 2248 142 5 2251 2259
subst 2237 2086 2238 2246 2260
subst 2235 142 208 956 2261
mp 2222 2234 2262
mp 2220 956 2263
intro 2264
gen 2265
mp 2195 2219 2266
intro 2267
dne 2268
intro 2269
mp 2042 956 956
intro 2271
intro 2272
mp 2044 956 2273
intro 2274
dne 2275
spec 2041 1 2276
spec 392 5 956
mp 2192 2278 956
intro 2279
mp 394 2277 2280
mp 257 2281 956
mp 332 2270 2282
mp 878 956 2283
intro 2284
= 127 1
= 491 142
refl 1
law 2288
subst 258 1 51 956 2289
spec 53 127 956
subst 2287 51 1 2290 2291
= 1 489
refl 338
law 2294
subst 2293 338 17 956 2295
subst 2286 338 127 2292 2296
mp 2109 956 2297
intro 2298
dne 2299
mp 878 956 2300
intro 2301
mp 257 2285 2302
intro 2303
dne 2304
intro 2305
= 2086 142
* 2086 208
= 2308 2227
* 771 208
* 455 208
= 2310 2311
= 771 455
imp 2312 2313
* 127 142
* 2315 208
= 2316 236
= 2315 5
imp 2317 2318
all 2319
spec 244 2086 956
spec 2320 142 2321
spec 2314 1 2322
* 771 1
= 2324 458
* 771 455
= 2326 1
* 489 17
* 921 127
= 2329 1
= 2247 616
= 1 921
refl 489
law 2333
subst 2332 489 127 956 2334
refl 558
law 2336
subst 2331 127 489 2335 2337
subst 2330 558 2069 956 2338
* 5 766
= 1 2329
* 5 142
* 2342 17
* 761 127
= 2344 1
* 5 161
* 17 914
= 2347 70
refl 2346
law 2349
subst 2348 161 766 2256 2350
* 761 1
* 17 458
= 2352 2353
* 163 1
* 127 59
= 2355 2356
all 2357
spec 86 5 956
spec 2358 142 2359
spec 2354 17 2360
subst 2345 2346 2340 2351 2361
= 2329 2247
spec 2254 5 2255
refl 2328
law 2365
subst 2363 489 2342 2364 2366
subst 2330 2343 2340 2362 2367
subst 2341 2328 2340 2368 2366
* 17 338
= 2324 2370
spec 2358 17 2359
spec 2371 142 2372
subst 2327 2340 2328 2369 2373
subst 2327 2328 2069 2339 2374
subst 2325 142 208 956 2375
mp 2309 2323 2376
mp 2307 956 2377
intro 2378
gen 2379
mp 2195 2219 2380
intro 2381
dne 2382
mp 2192 2306 2383
mp 878 956 2384
intro 2385
gen 2386
mp 419 956 2387
intro 2388
dne 2389
intro 2390
intro 2391
intro 2392
intro 2393
gen 2394
gen 2395
gen 2396
mp 876 2191 2397
intro 2398
imp 813 428
imp 428 813
imp 2401 89
imp 2400 2402
imp 394 818
all 2404
imp 529 256
imp 255 2406
all 2407
= 59 161
imp 2409 89
all 2410
imp 2411 89
imp 2412 255
imp 255 2412
imp 2414 89
imp 2413 2415
imp 2416 89
imp 2408 2417
all 2418
spec 844 5 956
spec 2419 1 2420
spec 842 17 2421
mp 394 2277 956
mp 257 2423 956
subst 394 1 127 2424 956
mp 516 956 2425
intro 2426
dne 2427
intro 2428
intro 2429
gen 2430
mp 2405 2422 2431
mp 2400 956 956
intro 2433
intro 2434
mp 2403 2432 2435
intro 2436
dne 2437
mp 813 2438 956
intro 2439
intro 2440
mp 858 956 2441
= 491 69
imp 2443 89
all 2444
imp 2445 89
imp 2053 2446
imp 2076 2146
all 2448
spec 816 17 956
spec 2449 1 2450
spec 2447 5 2451
mp 428 2452 2101
subst 2135 64 59 2095 2453
mp 813 956 2454
intro 2455
imp 516 2130
spec 2449 5 2450
spec 2457 1 2458
mp 420 2459 956
mp 813 956 2460
intro 2461
mp 856 2456 2462
intro 2463
dne 2464
intro 2465
mp 859 2442 2466
intro 2467
intro 2468
gen 2469
gen 2470
gen 2471
mp 866 2399 2472
intro 2473
imp 775 255
imp 255 775
imp 2476 89
imp 2475 2477
= 59 2315
imp 2479 89
all 2480
imp 2481 89
imp 2482 390
imp 390 2482
imp 2484 89
imp 2483 2485
imp 2486 89
imp 2408 2487
imp 2412 394
imp 394 2412
imp 2490 89
imp 2489 2491
imp 2492 89
imp 820 2493
all 2494
spec 832 5 956
spec 2495 17 2496
spec 2488 1 2497
mp 836 2498 956
mp 2475 956 956
intro 2500
intro 2501
mp 2478 2499 2502
intro 2503
dne 2504
= 338 2247
spec 66 17 956
spec 2506 5 2507
subst 451 69 2086 2508 956
mp 775 2505 2509
intro 2510
mp 837 956 2511
= 1 558
refl 69
law 2514
subst 2513 69 2086 2508 2515
= 70 127
imp 2517 89
all 2518
imp 2519 89
= 70 163
imp 2521 89
all 2522
imp 2523 89
imp 2520 2524
spec 816 1 956
spec 815 5 2526
spec 2525 17 2527
mp 255 2528 956
subst 451 2086 69 2516 2529
intro 2530
mp 838 2512 2531
intro 2532
intro 2533
gen 2534
gen 2535
gen 2536
mp 845 2474 2537
intro 2538
spec 53 17 956
= 59 163
imp 2541 89
all 2542
imp 2543 89
imp 390 797
imp 255 2545
all 2546
imp 2547 89
imp 793 2548
imp 2549 89
imp 2550 89
imp 97 2551
imp 2552 89
= 55 127
imp 2554 89
all 2555
imp 2556 89
imp 394 797
imp 390 2558
all 2559
imp 2560 89
imp 2557 2561
imp 2562 89
imp 2563 89
imp 793 2564
imp 2565 89
= 59 616
imp 2567 89
all 2568
imp 2569 89
* 142 51
= 59 2571
imp 2572 89
all 2573
imp 2574 89
imp 2570 2575
imp 2412 2576
imp 2566 2577
= 55 142
imp 2579 89
all 2580
imp 2581 89
imp 529 797
imp 394 2583
all 2584
imp 2585 89
imp 2582 2586
imp 2587 89
imp 2588 89
imp 2557 2589
imp 2590 89
= 59 995
imp 2592 89
all 2593
imp 2594 89
imp 770 2595
imp 775 2596
imp 2591 2597
all 2598
imp 751 394
imp 529 2600
all 2601
imp 2602 89
imp 742 2603
imp 2604 89
imp 2605 89
imp 746 2606
imp 2607 89
imp 765 775
imp 770 2609
imp 2608 2610
all 2611
all 2612
spec 782 1 956
spec 781 5 2614
spec 2613 51 2615
spec 2599 17 2616
spec 2578 1 2617
spec 808 1 956
spec 807 5 2619
mp 820 2620 956
mp 2553 2618 2621
= 2089 70
spec 2542 17 956
= 1 163
spec 2506 1 2507
refl 70
law 2627
subst 2625 70 2089 2626 2628
mp 2623 2624 2629
intro 2630
mp 2544 2622 2631
mp 824 2632 956
subst 451 995 17 2540 2633
intro 2634
mp 825 956 2635
= 70 142
imp 2637 89
all 2638
imp 2639 89
= 70 489
imp 2641 89
all 2642
imp 2643 89
imp 2640 2644
spec 815 17 2526
spec 2645 5 2646
mp 390 2647 956
intro 2648
mp 826 2636 2649
intro 2650
intro 2651
gen 2652
gen 2653
gen 2654
mp 833 2539 2655
intro 2656
= 491 558
imp 2658 89
all 2659
imp 2660 89
* 127 64
= 2662 69
spec 2659 64 956
* 142 2086
= 2665 1
* 338 5
= 2328 2089
refl 2667
law 2669
subst 2668 338 17 956 2670
= 1 2328
* 489 1
* 142 59
= 2673 2674
* 456 1
* 455 59
= 2676 2677
all 2678
spec 86 127 956
spec 2679 1 2680
spec 2675 5 2681
subst 2672 2667 2662 2682 2670
subst 2666 2667 69 2671 2683
mp 2663 2664 2684
intro 2685
mp 2661 956 2686
intro 2687
gen 2688
mp 419 956 2689
intro 2690
dne 2691
intro 2692
gen 2693
gen 2694
gen 2695
mp 817 2657 2696
intro 2697
spec 97 5 956
mp 793 956 2699
spec 97 1 956
mp 97 956 2701
spec 785 1 956
spec 784 51 2703
spec 2404 1 956
mp 390 2705 956
mp 255 2706 956
mp 256 2704 2707
intro 2708
intro 2709
gen 2710
mp 800 2702 2711
intro 2712
mp 803 2700 2713
intro 2714
intro 2715
gen 2716
gen 2717
mp 809 2698 2718
intro 2719
spec 92 5 956
subst 428 5 1 956 2721
intro 2722
gen 2723
gen 2724
mp 786 2720 2725
intro 2726
imp 356 89
* 127 747
= 59 2729
imp 2730 89
all 2731
imp 2732 89
= 59 2236
imp 2734 89
all 2735
imp 2736 89
* 142 891
= 59 2738
imp 2739 89
all 2740
imp 2741 89
* 142 747
= 59 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 255
imp 2742 2748
all 2749
imp 2750 89
imp 2737 2751
imp 2752 89
imp 2753 89
imp 2733 2754
imp 2755 89
imp 2756 89
all 2757
* 455 908
= 59 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 395
all 2764
imp 2765 89
imp 255 2766
imp 2767 89
imp 2768 89
imp 2742 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
* 5 127
spec 717 2342 956
spec 2774 2775 2776
= 70 2315
imp 2778 89
all 2779
imp 2780 89
= 338 2236
imp 2782 89
all 2783
imp 2784 89
= 338 2729
imp 2786 89
all 2787
imp 2788 89
mp 2753 956 956
intro 2790
intro 2791
mp 2755 956 2792
intro 2793
dne 2794
mp 2750 956 956
intro 2796
intro 2797
mp 2752 2795 2798
intro 2799
dne 2800
spec 2749 17 2801
= 761 761
spec 2787 455 956
refl 761
law 2805
mp 2803 2804 2806
intro 2807
mp 2789 2802 2808
= 766 766
spec 2783 142 956
refl 766
law 2812
mp 2810 2811 2813
intro 2814
mp 2785 2809 2815
* 142 455
= 338 2817
imp 2818 89
all 2819
imp 2820 89
= 70 2817
imp 2822 89
all 2823
imp 2824 89
imp 428 2135
imp 516 2826
imp 451 2151
imp 2076 2828
all 2829
spec 722 17 956
spec 2830 5 2831
spec 2827 2315 2832
= 338 2743
imp 2834 89
all 2835
imp 2836 89
= 338 2738
imp 2838 89
all 2839
imp 2840 89
* 455 891
= 59 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 390
imp 2763 2847
= 70 2743
imp 2849 89
all 2850
imp 2851 89
all 2848
imp 2853 89
imp 2852 2854
= 70 2738
imp 2856 89
all 2857
imp 2858 89
imp 2855 89
imp 2860 89
imp 2859 2861
mp 2860 956 956
intro 2863
intro 2864
mp 2862 956 2865
intro 2866
dne 2867
mp 2853 956 956
intro 2869
intro 2870
mp 2855 2868 2871
intro 2872
dne 2873
spec 2848 17 2874
mp 2841 2875 956
mp 2837 2876 956
mp 420 2833 2877
* 455 747
= 59 2879
imp 2880 89
all 2881
imp 2882 89
* 921 1
= 2884 456
imp 2885 89
all 2886
imp 2887 89
imp 451 2888
* 898 1
= 2890 918
imp 2891 89
all 2892
imp 2893 89
imp 451 2894
all 2895
spec 731 127 956
spec 2896 1 2897
spec 2889 142 2898
= 59 891
imp 2900 89
all 2901
imp 2902 89
= 59 908
imp 2904 89
all 2905
imp 2906 89
imp 2903 751
imp 2907 2908
= 458 747
imp 2910 89
all 2911
imp 2912 89
all 2909
imp 2914 89
imp 2913 2915
= 458 891
imp 2917 89
all 2918
imp 2919 89
imp 2916 89
imp 2921 89
imp 2920 2922
mp 2921 956 956
intro 2924
intro 2925
mp 2923 956 2926
intro 2927
dne 2928
mp 2914 956 956
intro 2930
intro 2931
mp 2916 2929 2932
intro 2933
dne 2934
spec 2909 1 2935
= 2673 2738
imp 2937 89
all 2938
imp 2939 89
= 142 0
imp 2941 89
imp 2888 451
imp 2942 2943
= 455 0
imp 2945 89
imp 2894 451
imp 2946 2947
all 2948
spec 737 127 956
spec 2949 1 2950
spec 2944 747 2951
mp 2196 2952 956
subst 2293 338 5 956 2295
mp 2859 956 956
intro 2955
intro 2956
mp 2862 956 2957
intro 2958
dne 2959
subst 2763 5 338 2954 2960
mp 2940 2953 2961
mp 2903 2936 2962
= 2673 2743
imp 2964 89
all 2965
imp 2966 89
spec 2944 455 2951
mp 2196 2968 956
mp 2852 956 956
intro 2970
intro 2971
mp 2855 2868 2972
intro 2973
dne 2974
subst 2846 5 338 2954 2975
mp 2967 2969 2976
mp 751 2963 2977
mp 529 2899 2978
subst 2883 338 5 956 2979
mp 2825 2878 2980
mp 2821 956 2981
intro 2982
gen 2983
mp 427 2816 2984
intro 2985
dne 2986
mp 2781 956 2987
intro 2988
gen 2989
mp 2758 2777 2990
intro 2991
dne 2992
mp 775 956 2993
intro 2994
= 1 771
= 2247 0
subst 357 5 0 956 2250
spec 49 17 956
subst 2997 0 5 2998 2999
refl 2086
law 3001
subst 2996 2086 0 3000 3002
spec 102 1 956
subst 451 0 2086 3003 3004
mp 775 956 3005
intro 3006
mp 2728 2995 3007
intro 3008
dne 3009
intro 3010
intro 3011
intro 3012
gen 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 783 2727 3018
intro 3019
spec 418 1 956
mp 2196 2197 956
= 163 17
* 163 208
= 3024 235
* 161 208
= 3026 2223
= 161 127
imp 3027 3028
* 914 208
= 3030 236
= 914 5
imp 3031 3032
all 3033
spec 244 163 956
spec 3034 17 3035
spec 3029 1 3036
* 161 1
= 3038 338
* 161 455
= 3040 1
* 616 5
* 894 17
= 3043 1
subst 3044 161 766 2256 956
* 5 2315
= 1 3043
* 2315 5
* 2817 17
= 3049 1
* 127 2342
* 142 761
= 3052 1
* 2775 142
* 766 1
* 17 491
= 3055 3056
spec 2358 127 2359
spec 3057 142 3058
* 163 142
= 3040 2253
* 1 142
= 491 3062
spec 66 127 956
spec 3063 5 3064
refl 3060
law 3066
subst 3061 163 2775 3065 3067
= 1 3040
* 142 70
= 3038 3070
spec 2679 5 2680
spec 3071 142 3072
subst 3069 3060 3051 3073 3067
subst 3053 3060 3054 3068 3074
subst 3053 3054 3046 3059 3075
* 127 489
* 142 921
= 3078 491
refl 3077
law 3080
subst 3079 489 2342 2364 3081
* 2817 1
* 142 458
= 3083 3084
spec 2679 142 2680
spec 3085 5 3086
subst 3050 3077 3051 3082 3087
subst 3050 3051 3046 3076 3088
= 3043 2089
spec 2254 127 2255
refl 3042
law 3092
subst 3090 616 2315 3091 3093
subst 3044 3048 3046 3089 3094
subst 3047 3042 3046 3095 3093
subst 3041 3054 3046 3059 3068
subst 3041 3046 3042 3096 3097
subst 3041 3042 766 3045 3098
subst 3039 142 208 956 3099
mp 3025 3037 3100
mp 3023 956 3101
intro 3102
gen 3103
mp 2195 3022 3104
intro 3105
dne 3106
mp 448 3021 3107
intro 3108
mp 420 956 3109
intro 3110
gen 3111
mp 727 956 3112
intro 3113
dne 3114
intro 3115
intro 3116
gen 3117
gen 3118
gen 3119
mp 738 3020 3120
intro 3121
* 616 1
= 3123 161
imp 3124 89
all 3125
imp 3126 89
spec 3125 1 956
= 3042 1
* 127 70
* 142 163
= 3131 491
refl 3130
law 3133
subst 3132 70 5 956 3134
* 1 771
= 1 3131
= 3131 1
* 127 2089
* 142 2775
= 3140 1
* 1 558
* 5 616
= 3143 59
spec 3063 17 3064
refl 3142
law 3146
subst 3144 558 771 3145 3147
* 2247 17
* 2342 1
* 5 491
= 3150 3151
spec 86 1 956
spec 85 127 3153
spec 3152 17 3154
* 338 17
* 489 127
= 3157 2247
spec 3063 1 3064
refl 3156
law 3160
subst 3158 338 2247 3159 3161
= 1 3157
spec 2675 17 2681
subst 3163 3156 3139 3164 3161
subst 3141 3156 3149 3162 3165
subst 3141 3149 3142 3155 3166
subst 3141 3142 3136 3148 3167
subst 3132 70 2089 2626 3134
subst 3138 3139 3136 3168 3169
subst 3137 3130 3136 3170 3134
= 3048 1
* 17 2247
= 3051 1
* 2089 127
* 2775 1
* 5 338
= 3176 3177
spec 85 17 3153
spec 3178 127 3179
* 70 127
= 3060 3062
refl 3181
law 3183
subst 3182 70 2089 2626 3184
= 1 3060
all 2675
spec 86 17 956
spec 3187 1 3188
spec 2357 127 3189
subst 3186 3181 3173 3190 3184
subst 3174 3181 3175 3185 3191
subst 3174 3175 3136 3180 3192
= 3077 338
refl 2370
law 3195
subst 3194 338 2247 3159 3196
* 2315 1
* 127 491
= 3198 3199
spec 3187 127 3188
spec 3200 1 3201
subst 3172 2370 3173 3197 3202
subst 3172 3173 3136 3193 3203
= 3042 64
refl 724
law 3206
subst 3205 558 771 3145 3207
subst 3129 2324 3136 3204 3208
subst 3129 3136 3130 3171 3209
subst 3129 3130 163 3135 3210
mp 725 3128 3211
intro 3212
mp 3127 956 3213
intro 3214
gen 3215
mp 450 956 3216
intro 3217
dne 3218
intro 3219
gen 3220
gen 3221
gen 3222
mp 732 3122 3223
intro 3224
= 458 127
imp 3226 89
all 3227
imp 3228 89
= 2674 17
spec 3227 59 956
* 455 69
= 3232 1
* 921 5
= 3234 1
= 3234 64
refl 2673
law 3237
subst 3236 489 127 956 3238
subst 3235 338 17 956 3239
= 1 3234
* 455 70
= 2884 3242
* 918 1
* 747 59
= 3244 3245
all 3246
spec 86 142 956
spec 3247 5 3248
spec 3243 1 3249
subst 3241 2673 2674 3250 3238
subst 3233 2673 17 3240 3251
mp 3230 3231 3252
intro 3253
mp 3229 956 3254
intro 3255
gen 3256
mp 419 956 3257
intro 3258
dne 3259
mp 2053 956 3260
intro 3261
gen 3262
mp 419 956 3263
intro 3264
dne 3265
intro 3266
intro 3267
gen 3268
gen 3269
gen 3270
mp 723 3225 3271
intro 3272
imp 529 395
all 3274
imp 3275 89
imp 255 3276
imp 3277 89
imp 3278 89
imp 394 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 1065 3284
= 25 142
imp 3286 89
all 3287
imp 3288 89
imp 3289 712
all 3290
spec 715 5 956
spec 3291 5 3292
spec 3285 1 3293
spec 107 5 956
mp 1055 3294 3295
gen 3296
gen 3297
mp 718 3273 3298
intro 3299
= 25 294
imp 3301 89
all 3302
imp 3303 89
imp 3304 712
all 3305
all 3306
imp 715 3307
all 3308
= 25 0
imp 3310 89
all 3311
imp 3312 89
imp 3313 712
all 3314
all 3315
ind 715
imp 390 272
all 3318
imp 3319 89
imp 92 3320
imp 3321 89
imp 3322 89
imp 255 3323
imp 3324 89
spec 710 1 956
= 70 17
imp 3327 89
all 3328
imp 3329 89
imp 390 390
imp 255 3331
all 3332
imp 3333 89
imp 3330 3334
imp 3335 89
imp 3336 89
imp 451 3337
imp 3338 89
spec 270 5 956
mp 3313 3340 956
subst 357 5 0 3341 2250
spec 280 1 956
subst 3339 0 5 3342 3343
mp 3325 3326 3344
intro 3345
intro 3346
gen 3347
gen 3348
mp 3316 3317 3349
imp 331 258
= 339 17
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 316 3356
imp 3357 89
imp 337 3358
imp 3359 89
imp 3351 3360
imp 3361 89
imp 3362 89
all 3363
spec 382 1 956
spec 381 5 3365
imp 699 89
all 3367
imp 3368 89
imp 546 89
all 3370
= 8 142
imp 3372 89
all 3373
imp 3374 89
= 25 455
imp 3376 89
all 3377
imp 3378 89
imp 3379 712
= 25 747
imp 3381 89
all 3382
imp 3383 89
imp 3384 712
all 3385
spec 3386 1 956
spec 3380 17 3387
= 7 589
imp 3389 89
all 3390
imp 3391 89
spec 385 1 956
spec 384 127 3393
= 128 589
imp 3395 89
all 3396
imp 3397 89
= 143 5
imp 3399 89
all 3400
imp 3401 89
imp 3402 201
imp 679 3403
= 611 17
imp 3405 89
all 3406
imp 3407 89
= 611 5
imp 3409 89
all 3410
imp 3411 89
imp 123 3412
imp 3408 3413
all 3414
spec 140 208 956
spec 3415 17 3416
spec 3404 294 3417
mp 3359 956 956
intro 3419
intro 3420
mp 3361 956 3421
intro 3422
dne 3423
= 0 17
imp 3425 89
= 2 127
imp 3427 89
all 3428
imp 3429 89
imp 2200 286
imp 112 3431
spec 225 0 956
spec 3432 17 3433
spec 112 17 956
mp 3430 3434 3435
refl 0
law 3437
subst 206 0 17 956 3438
mp 331 956 3439
intro 3440
mp 3426 3436 3441
mp 337 3424 3442
mp 316 956 956
intro 3444
intro 3445
mp 3357 3443 3446
intro 3447
dne 3448
mp 316 3418 3449
mp 3398 3450 956
mp 3392 3394 3451
mp 3375 3388 3452
imp 751 530
all 3454
imp 3455 89
imp 394 3456
imp 3457 89
imp 3458 89
imp 529 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
spec 3462 1 956
imp 2941 2109
= 282 455
imp 3467 89
all 3468
imp 3469 89
+ 458 127
= 3471 142
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 615 3476
imp 3477 89
imp 3470 3478
imp 3479 89
imp 3466 3480
imp 3481 89
imp 751 255
imp 394 3483
all 3484
imp 3485 89
imp 529 3486
imp 3487 89
imp 3488 89
imp 390 3489
imp 3490 89
imp 3491 3461
imp 3482 3492
imp 2945 2071
= 282 747
imp 3495 89
all 3496
imp 3497 89
= 184 747
imp 3499 89
all 3500
imp 3501 89
+ 912 17
= 3503 455
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3498 3510
imp 3511 89
imp 3494 3512
imp 3513 89
imp 2903 255
imp 390 3515
all 3516
imp 3517 89
imp 751 3518
imp 3519 89
imp 3520 89
imp 255 3521
imp 3522 89
imp 2903 3483
all 3524
imp 3525 89
imp 529 3526
imp 3527 89
imp 3528 89
imp 751 3529
imp 3530 89
imp 3523 3531
imp 3514 3532
all 3533
= 747 0
imp 3535 670
= 282 891
imp 3537 89
all 3538
imp 3539 89
= 184 891
imp 3541 89
all 3542
imp 3543 89
+ 919 17
= 3545 127
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3540 3552
imp 3553 89
imp 3536 3554
imp 3555 89
imp 2907 255
imp 390 3557
all 3558
imp 3559 89
imp 2903 3560
imp 3561 89
imp 3562 89
imp 255 3563
imp 3564 89
imp 2907 404
all 3566
imp 3567 89
imp 390 3568
imp 3569 89
imp 3570 89
imp 2903 3571
imp 3572 89
imp 3565 3573
imp 3556 3574
all 3575
all 3576
spec 704 127 956
spec 3577 17 3578
spec 3534 5 3579
spec 3493 1 3580
mp 691 3581 956
mp 546 3582 956
mp 699 3465 3583
intro 3584
mp 3464 956 3585
intro 3586
gen 3587
mp 3371 3453 3588
intro 3589
dne 3590
mp 3369 956 3591
intro 3592
gen 3593
mp 3364 3366 3594
intro 3595
dne 3596
mp 712 956 3597
intro 3598
subst 3339 0 5 2998 3343
mp 3325 3326 3600
intro 3601
mp 712 956 3602
intro 3603
mp 2728 3599 3604
intro 3605
dne 3606
intro 3607
gen 3608
gen 3609
intro 3610
gen 3611
mp 3309 3350 3612
mp 716 3300 3613
intro 3614
imp 529 3483
all 3616
imp 3617 89
imp 529 3618
imp 3619 89
imp 3620 89
imp 394 3621
imp 3622 89
imp 3623 3461
imp 751 395
all 3625
imp 3626 89
imp 255 3627
imp 3628 89
imp 3629 89
imp 529 3630
imp 3631 89
imp 390 3483
all 3633
imp 3634 89
imp 529 3635
imp 3636 89
imp 3637 89
imp 255 3638
imp 3639 89
imp 3632 3640
all 3641
spec 415 17 956
spec 3642 127 3643
spec 3624 1 3644
+ 142 458
= 467 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
+ 142 918
+ 455 912
= 3654 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3491 3623
imp 3662 3663
+ 455 911
+ 127 919
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 529 3515
all 3674
imp 3675 89
imp 751 3676
imp 3677 89
imp 3678 89
imp 394 3679
imp 3680 89
imp 3681 3523
imp 3673 3682
all 3683
+ 142 1310
* 908 1
+ 127 3686
= 3685 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 394 3557
all 3695
imp 3696 89
imp 2903 3697
imp 3698 89
imp 3699 89
imp 390 3700
imp 3701 89
imp 3702 3565
imp 3694 3703
all 3704
all 3705
spec 551 127 956
spec 3706 5 3707
spec 3684 17 3708
spec 3664 1 3709
imp 2941 332
+ 458 5
= 3712 142
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 625 3717
imp 3718 89
imp 3470 3719
imp 3720 89
imp 3711 3721
imp 3722 89
+ 17 918
= 3724 3655
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3723 3731
imp 356 2039
= 367 455
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 366 3738
imp 3739 89
imp 362 3740
imp 3741 89
imp 3733 3742
imp 3743 89
+ 747 338
= 439 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3744 3752
all 3753
spec 667 17 956
spec 3754 127 3755
spec 3732 5 3756
mp 691 3757 956
mp 3653 3710 3758
mp 546 3759 956
mp 538 3645 3760
intro 3761
intro 3762
gen 3763
gen 3764
gen 3765
gen 3766
mp 705 3615 3767
intro 3768
imp 331 206
+ 163 1
= 3771 142
imp 3772 89
imp 557 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 337 3778
imp 3779 89
imp 3770 3780
imp 3781 89
imp 3782 89
all 3783
= 317 455
imp 3785 89
imp 316 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 362 3791
imp 3792 89
imp 576 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
spec 584 17 956
spec 3798 5 3799
+ 455 491
= 490 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
spec 3806 1 956
+ 5 70
* 17 0
+ 127 3811
= 3810 3812
spec 659 0 956
= 439 1
+ 163 17
= 3816 1
* 127 0
+ 142 3818
= 1 3819
= 3819 1
+ 127 0
add0 127
law 3823
= 3819 143
mul0 17
law 3826
refl 3812
law 3828
subst 3825 3811 0 3827 3829
subst 3821 3822 127 3824 3830
subst 3820 3812 127 3831 3829
imp 331 2048
= 184 127
imp 3834 89
all 3835
imp 3836 89
+ 338 17
= 3838 142
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3837 3843
imp 3844 89
imp 337 3845
imp 3846 89
imp 3833 3847
imp 3848 89
imp 669 356
= 162 455
imp 3851 89
imp 625 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 675 3857
imp 3858 89
imp 3850 3859
imp 3860 89
imp 669 2039
+ 491 5
= 3863 455
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 557 3868
imp 3869 89
imp 675 3870
imp 3871 89
imp 3862 3872
imp 3873 89
imp 3874 3772
imp 3861 3875
imp 2941 356
= 7 747
imp 3878 89
all 3879
imp 3880 89
+ 921 1
= 3882 747
imp 3883 89
imp 3881 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3470 3889
imp 3890 89
imp 3877 3891
imp 3892 89
imp 2941 2062
= 3712 747
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 625 3899
imp 3900 89
imp 3470 3901
imp 3902 89
imp 3894 3903
imp 3904 89
imp 3905 627
imp 3893 3906
all 3907
= 559 891
imp 3909 89
imp 557 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 337 3915
imp 3916 89
imp 553 3917
imp 3918 89
= 1 747
imp 331 3920
= 339 891
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 316 3926
imp 3927 89
imp 337 3928
imp 3929 89
imp 3921 3930
imp 3931 89
= 317 747
imp 3932 3933
imp 3919 3934
all 3935
all 3936
spec 655 127 956
spec 3937 17 3938
spec 3908 1 3939
spec 3876 5 3940
mp 3782 3941 956
mp 3849 3942 956
subst 3817 127 3812 3832 3943
+ 2089 5
= 1 3816
= 3816 42
refl 367
law 3948
subst 3947 70 2089 2626 3949
subst 3946 367 3945 3950 3949
+ 5 2089
= 25 42
spec 15 5 956
spec 3953 2089 3954
= 439 25
refl 3810
law 3957
subst 3956 70 2089 2626 3958
subst 3815 3952 3945 3955 3959
subst 3815 3945 367 3951 3960
subst 3815 367 3812 3944 3961
mp 3813 3814 3962
intro 3963
mp 661 3809 3964
intro 3965
mp 3808 956 3966
intro 3967
gen 3968
mp 3784 3800 3969
intro 3970
dne 3971
intro 3972
gen 3973
gen 3974
gen 3975
mp 668 3769 3976
intro 3977
imp 669 331
+ 616 1
= 3980 455
imp 3981 89
imp 625 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 675 3987
imp 3988 89
imp 3979 3989
imp 3990 89
imp 3874 563
imp 3991 3992
imp 675 3993
imp 3905 630
imp 3893 3995
imp 3470 3996
all 3997
imp 3933 89
imp 316 3999
imp 4000 89
imp 3932 4001
imp 3919 4002
imp 337 4003
all 4004
all 4005
spec 649 127 956
spec 4006 17 4007
spec 3998 5 4008
spec 3994 1 4009
mp 337 4010 3442
mp 570 4011 956
mp 350 4012 956
mp 318 956 956
intro 4014
intro 4015
mp 320 4013 4016
intro 4017
dne 4018
mp 318 956 4019
intro 4020
+ 558 5
= 4022 1
mp 333 956 956
intro 4024
intro 4025
mp 349 956 4026
intro 4027
dne 4028
mp 331 4029 956
spec 3 1 956
= 4022 13
= 558 1
* 0 5
spec 49 5 956
= 558 2089
subst 4036 17 0 956 2515
subst 4033 4034 0 4035 4037
refl 317
law 4039
subst 4032 69 0 4038 4040
subst 4023 2 1 4031 4041
subst 4023 1 127 4030 4042
mp 318 956 4043
intro 4044
mp 733 4021 4045
intro 4046
dne 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
mp 656 3978 4054
intro 4055
mp 567 956 956
intro 4057
intro 4058
mp 569 956 4059
intro 4060
dne 4061
mp 337 4062 956
= 4022 142
imp 4064 89
imp 679 4065
imp 4066 89
= 680 455
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 679 4072
imp 4073 89
imp 615 4069
imp 4075 89
+ 894 1
= 4077 747
imp 4078 89
imp 3881 4079
imp 4080 89
imp 2286 869
= 184 455
imp 4083 89
all 4084
imp 4085 89
+ 616 5
= 4087 455
imp 4088 89
imp 4086 4089
imp 4090 89
= 611 747
imp 4092 89
all 4093
imp 4094 89
+ 894 17
= 4096 747
imp 4097 89
imp 4095 4098
imp 4099 89
+ 456 1
= 4101 747
imp 4102 89
imp 3881 4103
imp 4104 89
imp 2229 633
imp 4106 89
imp 4105 4107
imp 4100 4108
= 590 891
imp 4110 89
all 4111
imp 4112 89
+ 1286 127
= 4114 891
imp 4115 89
imp 4113 4116
imp 4117 89
= 7 891
imp 4119 89
all 4120
imp 4121 89
+ 918 1
= 4123 891
imp 4124 89
imp 4122 4125
imp 4126 89
= 455 5
imp 2286 89
imp 4128 4129
imp 4130 89
imp 4127 4131
imp 4118 4132
all 4133
= 611 908
imp 4135 89
all 4136
imp 4137 89
+ 892 17
= 4139 908
imp 4140 89
imp 4138 4141
imp 4142 89
= 7 908
imp 4144 89
all 4145
imp 4146 89
+ 911 1
= 4148 908
imp 4149 89
imp 4147 4150
imp 4151 89
= 747 5
imp 4153 633
imp 4154 89
imp 4152 4155
imp 4143 4156
all 4157
all 4158
= 611 1120
imp 4160 89
all 4161
imp 4162 89
+ 1298 17
= 4164 1120
imp 4165 89
imp 4163 4166
imp 4167 89
= 7 1120
imp 4169 89
all 4170
imp 4171 89
+ 1310 1
= 4173 1120
imp 4174 89
imp 4172 4175
imp 4176 89
imp 4177 635
imp 4168 4178
all 4179
all 4180
all 4181
= 617 1125
imp 4183 89
imp 615 4184
imp 4185 89
= 626 1125
imp 4187 89
imp 625 4188
imp 4189 89
imp 4190 635
imp 4186 4191
all 4192
all 4193
all 4194
all 4195
spec 642 455 956
spec 4196 142 4197
spec 4182 127 4198
spec 4159 5 4199
spec 4134 1 4200
spec 4109 17 4201
mp 4091 4202 956
mp 4076 4203 956
mp 670 956 956
intro 4205
intro 4206
mp 4082 4204 4207
intro 4208
dne 4209
subst 4081 5 17 4210 956
intro 4211
mp 615 956 956
mp 4068 4213 956
intro 4214
mp 4076 4212 4215
mp 621 956 4216
intro 4217
gen 4218
mp 4070 956 4219
intro 4220
dne 4221
intro 4222
mp 4071 956 956
intro 4224
intro 4225
mp 4073 956 4226
intro 4227
dne 4228
mp 4071 4223 4229
intro 4230
mp 679 956 956
intro 4232
intro 4233
mp 4073 956 4234
intro 4235
dne 4236
mp 679 4231 4237
intro 4238
imp 669 2071
imp 675 4074
imp 4241 89
imp 4240 4242
mp 4241 956 956
intro 4244
intro 4245
mp 4243 956 4246
intro 4247
dne 4248
mp 675 4249 956
mp 4074 4239 4250
intro 4251
mp 560 956 956
intro 4253
intro 4254
mp 562 956 4255
intro 4256
dne 4257
mp 560 4252 4258
intro 4259
mp 557 956 956
intro 4261
intro 4262
mp 562 956 4263
intro 4264
dne 4265
mp 557 4260 4266
intro 4267
mp 563 4268 956
mp 4067 956 4269
intro 4270
gen 4271
mp 565 4063 4272
intro 4273
dne 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
mp 650 4056 4282
intro 4283
= 455 208
imp 4285 89
all 4286
spec 287 142 956
= 282 294
imp 4289 89
all 4290
imp 4291 89
= 282 589
imp 4293 89
all 4294
imp 4295 89
= 590 5
imp 4297 89
all 4298
imp 4299 89
imp 4300 286
imp 4296 4301
spec 1087 183 1088
spec 4302 142 4303
imp 112 292
spec 190 0 956
spec 4305 17 4306
mp 3430 4307 3435
mp 4292 4304 4308
intro 4213
intro 4310
mp 620 956 4311
intro 4312
dne 4313
mp 615 4309 4314
mp 3470 4288 4315
= 142 17
imp 631 89
imp 4317 4318
imp 4319 89
= 590 6
imp 4321 89
all 4322
imp 4323 89
* 208 142
+ 4325 127
= 4326 747
imp 4327 89
imp 4324 4328
imp 4329 89
* 208 17
+ 4331 5
= 4332 747
imp 4333 89
imp 188 4334
imp 4335 89
= 128 455
imp 4337 89
all 4338
imp 4339 89
+ 455 1
= 4341 127
imp 4342 89
all 4343
imp 4344 89
+ 747 1
= 4346 5
imp 4347 89
all 4348
imp 4349 89
= 8 747
imp 4351 89
all 4352
imp 4353 89
= 455 1
imp 4354 4355
imp 4350 4356
spec 229 142 956
spec 4357 17 4358
= 611 183
imp 4360 89
all 4361
imp 4362 89
* 6 127
+ 4364 17
= 4365 891
+ 58 142
= 4367 891
imp 4368 3375
imp 4366 4369
imp 4363 4370
= 590 294
imp 4372 89
all 4373
imp 4374 89
* 183 5
+ 4376 127
= 4377 908
* 183 1
+ 4379 455
= 4380 908
imp 4381 219
imp 4378 4382
imp 4375 4383
all 4384
+ 591 1
= 4386 589
imp 4387 89
all 4388
imp 4389 89
* 294 5
+ 4391 142
= 4392 1120
+ 299 17
= 4394 1120
imp 4395 219
imp 4393 4396
imp 4390 4397
all 4398
all 4399
= 597 1125
= 600 1125
imp 4402 219
imp 4401 4403
imp 595 4404
all 4405
all 4406
all 4407
= 597 1141
= 600 1141
imp 4410 219
imp 4409 4411
imp 595 4412
all 4413
all 4414
all 4415
all 4416
spec 609 747 956
spec 4417 1 4418
spec 4408 5 4419
spec 4400 127 4420
spec 4385 17 4421
spec 4371 142 4422
mp 188 4423 956
mp 4333 4424 956
mp 4327 4425 956
mp 4345 4359 4426
= 4386 183
imp 4428 89
all 4429
imp 4430 89
* 6 455
+ 4432 142
= 4433 891
+ 58 17
= 4435 891
imp 4436 4354
imp 4434 4437
imp 4431 4438
s 747
+ 4440 1
= 4441 294
imp 4442 89
all 4443
imp 4444 89
+ 4376 455
= 4446 908
+ 4379 127
= 4448 908
imp 4449 219
imp 4447 4450
imp 4445 4451
all 4452
s 891
+ 4454 1
= 4455 589
imp 4456 89
all 4457
imp 4458 89
+ 4391 747
= 4460 1120
imp 4461 4396
imp 4459 4462
all 4463
all 4464
spec 4408 127 4419
spec 4465 5 4466
spec 4453 142 4467
spec 4439 17 4468
mp 4324 4469 956
mp 4327 4470 956
mp 4333 4471 956
mp 4340 4427 4472
mp 4317 956 4473
+ 4325 5
= 4326 4475
+ 1 142
= 4477 42
imp 4478 4317
+ 1 455
= 4480 13
imp 4481 4128
all 4482
spec 46 127 956
spec 4483 5 4484
spec 4479 4325 4485
= 4433 1
= 891 1
= 4365 4435
refl 142
law 4490
subst 2062 142 17 4473 4491
refl 4332
law 4493
subst 4489 17 142 4492 4494
= 1 4365
subst 4496 4332 747 956 4494
subst 4488 4332 4475 4495 4497
subst 4487 747 4475 4498 956
mp 4476 4486 4499
mp 631 4474 4500
intro 4501
intro 4502
mp 4333 956 956
intro 4504
intro 4505
mp 4335 956 4506
intro 4507
dne 4508
mp 4333 4503 4509
intro 4510
mp 188 956 956
intro 4512
intro 4513
mp 4335 956 4514
intro 4515
dne 4516
mp 188 4511 4517
intro 4518
+ 2247 17
= 4520 891
imp 4521 89
imp 3412 4522
imp 4523 89
subst 4524 455 208 956 956
mp 4336 4519 4525
intro 4526
mp 4327 956 956
intro 4528
intro 4529
mp 4329 956 4530
intro 4531
dne 4532
mp 4327 4527 4533
intro 4534
mp 4324 956 956
intro 4536
intro 4537
mp 4329 956 4538
intro 4539
dne 4540
mp 4324 4535 4541
intro 4542
= 4386 5
imp 4544 89
all 4545
imp 4546 89
+ 2253 142
= 4548 891
imp 4549 89
imp 4547 4550
imp 4551 89
subst 4552 455 208 956 956
mp 4330 4543 4553
mp 4320 956 4554
intro 4555
gen 4556
mp 4287 4316 4557
intro 4558
dne 4559
intro 4560
intro 4561
gen 4562
gen 4563
gen 4564
gen 4565
gen 4566
gen 4567
mp 643 4284 4568
intro 4569
* 591 17
+ 4571 142
s 4572
+ 4573 1
= 4574 4572
imp 4575 89
all 4576
imp 4577 89
spec 196 597 956
* 591 5
+ 4580 127
+ 4581 1
= 4582 4572
imp 4583 89
all 4584
imp 4585 89
= 4574 4581
imp 4587 89
all 4588
imp 4589 89
* 4440 127
+ 4591 455
s 4592
+ 4593 1
* 4440 17
+ 4595 142
= 4594 4596
imp 4597 89
all 4598
imp 4599 89
+ 4596 1
= 4601 5
imp 4602 89
all 4603
imp 4604 89
= 4594 5
imp 4606 89
all 4607
imp 4608 89
imp 4605 4609
imp 4600 4610
* 4454 142
+ 4612 747
s 4613
+ 4614 1
= 4615 17
imp 4616 89
all 4617
imp 4618 89
= 4615 5
imp 4620 89
all 4621
imp 4622 89
imp 123 4623
imp 4619 4624
all 4625
s 597
spec 140 4627 956
spec 4626 600 4628
spec 4611 597 4629
+ 4571 591
+ 4631 1
= 4632 4581
imp 4633 89
all 4634
imp 4635 89
= 4574 4631
imp 4637 89
all 4638
imp 4639 89
+ 4591 4440
= 4594 4641
imp 4642 89
all 4643
imp 4644 89
+ 4641 1
= 4646 5
imp 4647 89
all 4648
imp 4649 89
imp 4650 4609
imp 4645 4651
+ 596 589
spec 4626 4653 4628
spec 4652 600 4654
+ 4571 589
+ 4656 1
= 4657 4631
imp 4658 89
all 4659
imp 4660 89
= 4574 4656
imp 4662 89
all 4663
imp 4664 89
+ 4591 591
= 4594 4666
imp 4667 89
all 4668
imp 4669 89
+ 4666 1
= 4671 5
imp 4672 89
all 4673
imp 4674 89
imp 4675 4609
imp 4670 4676
+ 596 294
spec 4626 4678 4628
spec 4677 4653 4679
= 4627 4678
= 4573 1
imp 4682 4609
spec 125 4627 956
spec 4683 4678 4684
= 1 4656
addS 596 127
law 4687
refl 4678
law 4689
subst 4686 4678 4627 4688 4690
mp 4681 4685 4691
mp 4665 4680 4692
+ 4571 1
= 4694 4571
imp 4695 89
all 4696
imp 4697 89
+ 4591 1
= 4699 4591
imp 4700 89
all 4701
imp 4702 89
+ 4591 5
= 4671 4704
imp 4705 89
all 4706
imp 4707 89
imp 4547 4708
imp 4703 4709
+ 4612 1
= 4711 4612
imp 4712 89
all 4713
imp 4714 89
+ 4612 17
+ 4716 1
+ 4612 5
= 4717 4718
imp 4719 89
all 4720
imp 4721 89
imp 123 4722
imp 4715 4723
all 4724
s 908
* 4726 455
+ 4727 1
= 4728 127
imp 4729 89
all 4730
imp 4731 89
+ 4727 17
+ 4733 1
= 4734 150
imp 4735 89
all 4736
imp 4737 89
imp 123 4738
imp 4732 4739
all 4740
all 4741
spec 159 596 956
spec 4742 596 4743
spec 4725 294 4744
spec 4710 589 4745
spec 107 596 956
mp 4698 4746 4747
mp 595 4748 956
mp 4661 4693 4749
mp 4640 4655 4750
+ 4580 1
= 4752 4581
imp 4753 89
all 4754
imp 4755 89
= 4632 4580
imp 4757 89
all 4758
imp 4759 89
= 4646 4595
imp 4761 89
all 4762
imp 4763 89
+ 4595 1
= 4765 5
imp 4766 89
all 4767
imp 4768 89
imp 4769 4650
imp 4764 4770
+ 4612 4454
+ 4772 1
= 4773 17
imp 4774 89
all 4775
imp 4776 89
= 4773 5
imp 4778 89
all 4779
imp 4780 89
imp 123 4781
imp 4777 4782
all 4783
spec 140 4653 956
spec 4784 599 4785
spec 4771 600 4786
* 591 183
+ 4788 1
= 4789 4580
imp 4790 89
all 4791
imp 4792 89
= 4632 4788
imp 4794 89
all 4795
imp 4796 89
* 4440 294
= 4646 4798
imp 4799 89
all 4800
imp 4801 89
+ 4798 1
= 4803 5
imp 4804 89
all 4805
imp 4806 89
imp 4807 4650
imp 4802 4808
* 589 6
spec 4784 4810 4785
spec 4809 599 4811
= 4653 4810
= 4631 1
imp 4814 4650
spec 125 4653 956
spec 4815 4810 4816
= 1 4788
mulS 589 5
law 4819
refl 4810
law 4821
subst 4818 4810 4653 4820 4822
mp 4813 4817 4823
mp 4797 4812 4824
= 4386 591
imp 4826 89
all 4827
imp 4828 89
= 4441 4440
imp 4830 89
all 4831
imp 4832 89
* 4440 5
= 4803 4834
imp 4835 89
all 4836
imp 4837 89
imp 3412 4838
imp 4833 4839
= 4455 4454
imp 4841 89
all 4842
imp 4843 89
* 4454 17
+ 4845 1
* 4454 5
= 4846 4847
imp 4848 89
all 4849
imp 4850 89
imp 123 4851
imp 4844 4852
all 4853
+ 4726 1
= 4855 127
imp 4856 89
all 4857
imp 4858 89
* 4726 17
+ 4860 1
= 4861 163
imp 4862 89
all 4863
imp 4864 89
imp 123 4865
imp 4859 4866
all 4867
all 4868
spec 172 589 956
spec 4869 589 4870
spec 4854 6 4871
spec 4840 1 4872
spec 107 589 956
mp 4829 4873 4874
mp 201 4875 956
mp 4793 4825 4876
mp 4760 4787 4877
= 600 600
spec 4754 17 956
refl 600
law 4881
mp 4879 4880 4882
intro 4883
mp 4756 4878 4884
mp 4636 4751 4885
mp 4590 4630 4886
= 600 597
= 4581 1
imp 4889 4605
spec 125 600 956
spec 4890 597 4891
= 1 4572
refl 597
law 4894
subst 4893 597 455 956 4895
subst 4889 455 597 4896 956
mp 4888 4892 4897
mp 4586 4887 4898
mp 4578 4579 4899
intro 4900
imp 219 89
spec 587 1 956
spec 586 5 4903
mp 4902 4904 956
mp 201 4901 4905
intro 4906
dne 4907
intro 4908
intro 4909
intro 4910
gen 4911
gen 4912
gen 4913
gen 4914
gen 4915
gen 4916
mp 610 4570 4917
intro 4918
imp 258 89
spec 225 1 956
spec 224 5 4921
imp 136 89
= 8 127
imp 4924 89
all 4925
imp 4926 89
imp 4923 4927
spec 221 5 956
spec 4928 1 4929
mp 215 4930 956
mp 219 4922 4931
imp 632 136
spec 125 5 956
spec 4933 1 4934
subst 258 1 5 956 2289
mp 119 4935 4936
mp 123 956 4937
intro 4938
mp 4920 4932 4939
intro 4940
gen 4941
gen 4942
mp 588 4919 4943
intro 4944
= 317 142
imp 4946 89
imp 316 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 286 4955
spec 329 5 956
spec 4956 1 4957
spec 3432 1 3433
spec 112 1 956
mp 112 4959 4960
subst 206 0 1 956 3438
mp 206 956 4962
intro 4963
mp 2200 4961 4964
mp 286 4958 4965
imp 3784 89
imp 669 206
imp 630 89
all 4969
imp 4970 89
imp 675 4971
imp 4972 89
imp 4968 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
spec 4976 5 956
imp 563 3991
imp 630 3893
all 4981
imp 4001 3919
all 4983
all 4984
spec 574 127 956
spec 4985 17 4986
spec 4982 5 4987
spec 4980 1 4988
mp 321 4989 956
mp 570 4979 4990
intro 4991
mp 4978 956 4992
intro 4993
gen 4994
mp 323 956 4995
intro 4996
dne 4997
mp 4967 956 4998
intro 4999
gen 5000
mp 326 4966 5001
intro 5002
dne 5003
mp 583 956 5004
intro 5005
= 0 0
imp 206 5007
* 5 0
+ 5009 1
= 5010 17
imp 5011 89
imp 366 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 286 5017
imp 5018 89
imp 5008 5019
imp 5020 89
spec 581 0 956
intro 3438
mp 5008 956 5023
spec 2201 1 2202
mp 286 5025 956
subst 258 1 0 956 2289
mp 2199 5026 5027
intro 5028
dne 5029
intro 5030
mp 5018 5024 5031
intro 5032
mp 5021 5022 5033
intro 5034
mp 583 956 5035
intro 5036
mp 207 5006 5037
intro 5038
dne 5039
gen 5040
gen 5041
mp 585 4945 5042
intro 5043
spec 2201 17 2202
= 282 183
imp 5046 89
all 5047
imp 5048 89
imp 201 286
imp 5049 5050
spec 1087 208 1088
spec 5051 17 5052
spec 4305 1 4306
mp 112 5054 4960
mp 292 5053 5055
mp 320 956 3446
intro 5057
dne 5058
mp 316 5056 5059
mp 337 5045 5060
refl 17
law 5062
subst 332 17 0 956 5063
mp 3425 5061 5064
intro 5065
dne 5066
intro 5067
mp 553 956 5068
spec 564 1 956
mp 321 5070 956
intro 5071
intro 5072
mp 567 5069 5073
intro 5074
intro 5075
gen 5076
gen 5077
gen 5078
gen 5079
mp 575 5044 5080
intro 5081
+ 127 69
+ 0 70
= 5083 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
spec 453 1 956
spec 452 5 5092
+ 142 69
= 5094 5084
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
+ 142 70
= 5083 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
+ 142 163
+ 455 338
= 5110 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
+ 455 163
+ 17 338
= 5119 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 5110 5120
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5127 5134
imp 5118 5135
+ 455 489
= 5137 501
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
= 5137 492
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 499 5151
imp 5144 5152
all 5153
spec 487 1 956
spec 486 5 5155
spec 5154 17 5156
spec 5136 0 5157
+ 127 70
= 5094 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
= 439 5111
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5127 5173
spec 511 1 956
spec 510 17 5175
spec 5174 5 5176
= 70 455
imp 5178 89
all 5179
imp 5180 89
+ 455 918
+ 17 912
= 5182 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 5127
imp 5181 5191
= 338 747
imp 5193 89
all 5194
imp 5195 89
+ 127 911
+ 17 919
= 5197 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 499
imp 5196 5206
all 5207
spec 521 1 956
spec 520 127 5209
spec 5208 17 5210
spec 5192 5 5211
mp 535 956 956
intro 5213
intro 5214
mp 537 956 5215
intro 5216
dne 5217
mp 394 956 956
intro 5219
intro 5220
mp 534 5218 5221
intro 5222
dne 5223
mp 394 5212 5224
mp 466 5225 956
mp 5166 5177 5226
mp 5109 5158 5227
spec 524 1 956
spec 523 17 5229
mp 390 956 956
intro 5231
intro 5232
mp 537 956 5233
intro 5234
dne 5235
mp 390 5230 5236
mp 5101 5228 5237
mp 5091 5093 5238
mp 255 956 5239
mp 394 956 5224
imp 751 390
imp 529 5242
all 5243
imp 5244 89
imp 5181 5245
imp 5246 89
imp 5247 89
imp 2640 5248
mp 5247 956 956
intro 5250
intro 5251
mp 5249 956 5252
intro 5253
dne 5254
mp 5244 956 956
intro 5256
intro 5257
mp 5246 5255 5258
intro 5259
dne 5260
spec 5243 1 5261
+ 455 69
= 5263 5084
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
spec 452 127 5092
= 5263 5102
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
+ 747 163
= 5279 5111
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
= 5279 5120
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5127 5293
imp 5286 5294
+ 891 489
= 5296 501
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
= 5296 492
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 499 5310
imp 5303 5311
all 5312
spec 486 127 5155
spec 5313 17 5314
spec 5295 0 5315
+ 455 70
= 5094 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
spec 5174 127 5176
= 70 747
imp 5326 89
all 5327
imp 5328 89
= 3665 5198
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 5127
imp 5329 5337
= 338 891
imp 5339 89
all 5340
imp 5341 89
+ 127 1310
+ 17 3686
= 5343 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 499
imp 5342 5352
all 5353
spec 520 142 5209
spec 5354 17 5355
spec 5338 127 5356
mp 529 5357 956
+ 142 912
= 5182 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
+ 747 911
= 5367 5198
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
+ 17 911
+ 747 919
= 5375 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5374 5383
+ 17 1310
= 5385 3687
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5351 5392
all 5393
spec 511 142 956
spec 5394 127 5395
spec 5384 17 5396
mp 5366 5397 956
mp 3662 5358 5398
mp 5324 5325 5399
mp 5278 5316 5400
mp 390 5230 956
mp 5101 5401 5402
mp 5270 5271 5403
mp 394 5262 5404
mp 529 5405 956
intro 5406
intro 5407
gen 5408
mp 540 5241 5409
intro 5410
mp 543 5240 5411
intro 5412
intro 5413
intro 5414
gen 5415
gen 5416
gen 5417
gen 5418
mp 552 5082 5419
intro 5420
+ 0 491
= 490 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
+ 17 3818
= 5430 440
imp 5431 89
all 5432
imp 5433 89
spec 5427 0 956
+ 5 3811
= 5436 5084
spec 5432 1 956
= 5430 1
= 163 1
+ 0 163
= 1 5441
= 5441 1
+ 0 2089
spec 3 2089 956
= 5441 2
refl 5084
law 5447
subst 5446 70 2089 2626 5448
subst 5443 5444 2089 5445 5449
subst 5442 5084 2089 5450 5448
subst 5440 2089 5084 5451 2626
subst 2625 70 5 956 2628
subst 632 70 5084 5452 5453
+ 5 0
add0 5
law 5456
= 5430 25
refl 5436
law 5459
subst 5458 3811 0 3827 5460
subst 5439 5455 5 5457 5461
subst 5439 5 5084 5454 5462
mp 5437 5438 5463
intro 5464
mp 5434 5435 5465
intro 5466
mp 5429 956 5467
intro 5468
gen 5469
mp 450 956 5470
intro 5471
dne 5472
intro 5473
gen 5474
gen 5475
mp 525 5421 5476
intro 5477
+ 127 912
= 3654 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
+ 142 919
= 3665 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
+ 747 1310
+ 455 3686
= 5495 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
* 891 558
+ 455 5504
= 5505 5487
imp 5506 89
all 5507
imp 5508 89
spec 5501 69 956
* 747 69
+ 142 5511
* 747 70
+ 127 5513
= 5512 5514
spec 5507 70 956
= 5505 1
* 898 5
+ 142 5518
* 897 17
+ 455 5520
= 5521 1
+ 455 898
= 5523 1
= 3654 1
+ 127 2890
* 897 5
+ 142 5527
= 5528 1
* 17 747
* 1 5530
+ 5531 127
* 891 163
+ 142 5533
= 1 5534
= 5534 1
+ 127 5531
= 143 4477
spec 15 127 956
spec 5538 5531 5539
= 5534 143
= 5533 1
* 747 2089
* 891 2775
= 5544 1
* 1 898
* 5 897
= 5547 59
* 1 891
= 919 5549
spec 66 747 956
spec 5550 17 5551
refl 5546
law 5553
subst 5548 898 5530 5552 5554
* 1 747
* 5556 17
* 5 891
* 5558 1
* 5 919
= 5559 5560
spec 85 747 3153
spec 5561 17 5562
* 912 17
* 911 127
= 5565 2247
spec 5550 1 5551
refl 5564
law 5568
subst 5566 912 5556 5567 5569
= 1 5565
* 911 1
* 891 59
= 5572 5573
* 1310 1
* 908 59
= 5575 5576
all 5577
spec 86 747 956
spec 5578 1 5579
spec 5574 17 5580
subst 5571 5564 5543 5581 5569
subst 5545 5564 5557 5570 5582
subst 5545 5557 5546 5563 5583
subst 5545 5546 5531 5555 5584
= 5533 919
refl 5513
law 5587
subst 5586 70 2089 2626 5588
subst 5542 5543 5531 5585 5589
refl 5514
law 5591
subst 5541 5513 5531 5590 5592
subst 5536 5537 5532 5540 5593
subst 5535 5514 5532 5594 5592
= 5528 143
= 5527 1
* 5530 1
* 127 891
* 5599 5
= 5600 1
* 17 5556
* 127 5558
= 5603 1
* 2089 747
spec 3178 747 3179
* 70 747
* 163 891
= 5608 5549
refl 5607
law 5610
subst 5609 70 2089 2626 5611
= 1 5608
spec 2357 747 3189
subst 5613 5607 5602 5614 5611
subst 5604 5607 5605 5612 5615
subst 5604 5605 5531 5606 5616
* 17 912
* 127 911
= 5619 338
refl 5618
law 5621
subst 5620 912 5556 5567 5622
* 5599 1
* 127 919
= 5624 5625
spec 3187 747 3188
spec 5626 1 5627
subst 5601 5618 5602 5623 5628
subst 5601 5602 5531 5617 5629
= 5527 64
refl 2890
law 5632
subst 5631 898 5530 5552 5633
subst 5597 5598 5531 5630 5634
refl 5526
law 5636
subst 5596 2890 5531 5635 5637
subst 5529 5537 5532 5540 5638
subst 5529 5532 5514 5595 5639
+ 142 64
= 3654 5641
= 1 897
refl 898
law 5644
subst 5643 898 455 956 5645
refl 459
law 5647
subst 5642 455 898 5646 5648
subst 5525 5526 5514 5640 5649
subst 5524 459 5514 5650 956
+ 455 2089
= 5521 5652
refl 5519
law 5654
subst 5653 898 455 956 5655
subst 5522 457 5514 5651 5656
* 5 5530
+ 5658 142
= 1 5521
+ 142 5658
= 4341 4480
spec 15 142 956
spec 5662 5658 5663
= 5521 4341
= 5520 1
* 5530 5
* 5599 17
= 5668 1
* 5 747
* 17 5670
* 17 891
* 127 5672
= 5673 1
* 2086 747
spec 2371 747 2372
* 69 747
* 558 891
= 5678 5549
refl 5677
law 5680
subst 5679 69 2086 2508 5681
= 1 5678
= 724 3130
spec 3187 5 3188
spec 5684 747 5685
subst 5683 5677 5671 5686 5681
subst 5674 5677 5675 5682 5687
subst 5674 5675 5658 5676 5688
* 17 918
* 127 904
= 5691 338
spec 5550 5 5551
refl 5690
law 5694
subst 5692 918 5670 5693 5695
spec 5626 5 5627
subst 5669 5690 5671 5696 5697
subst 5669 5671 5658 5689 5698
= 5520 2089
refl 5518
law 5701
subst 5700 898 5530 5552 5702
subst 5666 5667 5658 5699 5703
subst 5665 5518 5658 5704 5655
subst 5522 5661 5659 5664 5705
subst 5660 5519 5659 5706 5655
= 5505 4341
= 5504 1
* 747 2086
* 891 771
= 5711 1
* 5 898
* 17 897
= 5714 70
refl 5713
law 5716
subst 5715 898 5530 5552 5717
* 5670 17
* 5672 1
* 17 919
= 5720 5721
spec 2358 747 2359
spec 5722 17 5723
* 918 17
* 904 127
= 5726 2247
refl 5725
law 5728
subst 5727 918 5670 5693 5729
= 1 5726
* 904 1
* 891 70
= 5732 5733
spec 5578 5 5579
spec 5734 17 5735
subst 5731 5725 5710 5736 5729
subst 5712 5725 5719 5730 5737
subst 5712 5719 5713 5724 5738
subst 5712 5713 5658 5718 5739
= 5504 919
refl 5511
law 5742
subst 5741 69 2086 2508 5743
subst 5709 5710 5658 5740 5744
refl 5512
law 5746
subst 5708 5511 5658 5745 5747
subst 5517 5661 5659 5664 5748
subst 5517 5659 5519 5707 5749
subst 5517 5519 5514 5657 5750
mp 5515 5516 5751
intro 5752
mp 5509 5510 5753
intro 5754
mp 5503 956 5755
intro 5756
gen 5757
mp 462 956 5758
intro 5759
dne 5760
mp 5494 956 5761
intro 5762
gen 5763
mp 465 956 5764
intro 5765
dne 5766
mp 5486 956 5767
intro 5768
gen 5769
mp 515 956 5770
intro 5771
dne 5772
intro 5773
intro 5774
gen 5775
gen 5776
gen 5777
gen 5778
mp 522 5478 5779
intro 5780
spec 3660 1 956
= 492 490
spec 3648 5 956
+ 142 921
= 1 5785
refl 490
law 5787
subst 5786 490 492 956 5788
mp 5783 5784 5789
intro 5790
mp 3650 5782 5791
intro 5792
mp 3662 956 5793
intro 5794
gen 5795
mp 495 956 5796
intro 5797
dne 5798
mp 3653 956 5799
intro 5800
gen 5801
mp 498 956 5802
intro 5803
dne 5804
intro 5805
gen 5806
gen 5807
gen 5808
mp 512 5781 5809
intro 5810
= 5182 5479
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
= 5367 5487
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
+ 891 1310
= 5826 5496
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
* 1120 5
+ 908 5834
+ 747 1249
= 5835 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
* 908 148
+ 891 5844
= 5845 5496
imp 5846 89
all 5847
imp 5848 89
spec 5841 150 956
* 891 150
+ 747 5851
* 891 25
+ 142 5853
= 5852 5854
spec 5847 25 956
= 5845 1
+ 747 897
+ 5858 911
+ 891 1292
+ 5860 1304
= 5861 1
+ 455 904
+ 5863 911
+ 747 1298
+ 5865 1304
= 5866 1
+ 3665 904
+ 747 1304
+ 5869 1298
= 5870 1
+ 5487 904
+ 455 1310
+ 5873 1298
= 5874 1
+ 5672 142
+ 5549 5876
* 908 150
+ 455 5878
= 1 5879
= 5879 1
+ 5549 5672
+ 142 5882
* 5 908
* 127 908
+ 5884 5885
+ 455 5886
= 5887 1
+ 142 5672
+ 5549 5889
+ 455 5885
+ 5884 5891
+ 5884 1
= 5892 5893
spec 5662 5672 5663
refl 5890
law 5896
subst 5894 5889 5876 5895 5897
+ 455 5893
+ 5884 4341
= 5899 5900
+ 747 8
+ 5 4346
= 5902 5903
all 5904
spec 34 142 956
spec 5905 5549 5906
spec 5901 5672 5907
subst 5888 5890 5877 5898 5908
= 5879 4341
= 5878 1
* 891 42
+ 5 127
* 908 5913
= 5914 1
+ 919 904
+ 1310 1298
= 5917 1
+ 5549 904
+ 5884 1298
= 5920 5893
* 1 908
= 3686 5922
spec 66 891 956
spec 5923 17 5924
refl 5919
law 5926
subst 5921 904 5672 5925 5927
+ 1 1298
= 5917 5929
spec 5923 1 5924
refl 5916
law 5932
subst 5930 919 5549 5931 5933
subst 5918 5919 5882 5928 5934
* 908 8
+ 1310 3686
= 5936 5937
* 1120 8
+ 5834 1249
= 5939 5940
all 5941
spec 74 891 956
spec 5942 1 5943
spec 5938 17 5944
subst 5915 5916 5882 5935 5945
= 5878 3686
+ 1 127
= 128 5948
spec 15 17 956
spec 5949 1 5950
refl 5853
law 5952
subst 5947 25 42 5951 5953
subst 5911 5912 5882 5946 5954
refl 5854
law 5956
subst 5910 5853 5882 5955 5957
subst 5881 5883 5877 5909 5958
subst 5880 5854 5877 5959 5957
+ 5549 142
+ 5961 5672
+ 5884 455
+ 5963 5885
= 5964 1
+ 5963 1
= 5966 5900
* 17 1120
+ 5968 5
+ 5969 1
+ 5968 8
= 5970 5971
all 5972
spec 23 5549 956
spec 5973 142 5974
spec 5967 5672 5975
subst 5965 5890 5877 5898 5976
+ 5961 904
+ 5963 1298
= 5979 5966
refl 5978
law 5981
subst 5980 904 5672 5925 5982
= 5874 5929
= 5873 1
+ 142 5549
spec 5662 5549 5663
= 5873 4341
refl 5487
law 5989
subst 5988 919 5549 5931 5990
subst 5985 5986 5961 5987 5991
refl 5872
law 5993
subst 5984 5487 5961 5992 5994
subst 5875 5978 5962 5983 5995
subst 5875 5962 5877 5977 5996
subst 5875 5877 5854 5960 5997
= 5870 5929
refl 5868
law 6000
subst 5999 3665 5487 956 6001
subst 5871 5872 5854 5998 6002
+ 5672 455
+ 5558 6004
= 1 5870
+ 5558 455
+ 6007 5672
* 17 908
+ 6009 747
+ 6010 5885
= 6011 1
+ 455 5672
+ 5558 6013
+ 747 5885
+ 6009 6015
+ 6009 1
= 6016 6017
+ 1 747
= 4346 6019
spec 15 455 956
spec 6020 5672 6021
refl 6014
law 6023
subst 6018 6013 6004 6022 6024
+ 6010 1
+ 6009 4346
= 6026 6027
* 127 1120
+ 6029 5
+ 6030 1
+ 6029 8
= 6031 6032
all 6033
spec 23 5558 956
spec 6034 455 6035
spec 6028 5672 6036
subst 6012 6014 6005 6025 6037
+ 6007 904
+ 6010 1298
= 6040 6026
refl 6039
law 6042
subst 6041 904 5672 5925 6043
= 5869 1
+ 455 5558
spec 6020 5558 6021
= 5869 4346
spec 5923 5 5924
refl 3665
law 6050
subst 6048 911 5558 6049 6051
subst 6045 6046 6007 6047 6052
subst 5999 3665 6007 6053 6001
subst 5871 6039 6008 6044 6054
subst 5871 6008 6005 6038 6055
subst 6006 5868 6005 6056 6001
+ 6004 5558
+ 5885 747
+ 6059 6009
= 6060 1
+ 5672 6007
+ 5885 6017
+ 5885 1
+ 6009 6064
= 6063 6065
* 142 1120
+ 6067 8
+ 6067 1
+ 5 6069
= 6068 6070
all 6071
spec 34 5672 956
spec 6072 5558 6073
spec 6066 455 6074
+ 5672 6046
+ 747 6009
+ 5885 6077
= 6078 6064
refl 6076
law 6080
subst 6079 6046 6007 6047 6081
+ 6059 1
+ 5885 4346
= 6083 6084
+ 6067 5
+ 6086 1
= 6087 6068
all 6088
spec 23 5672 956
spec 6089 455 6090
spec 6085 5558 6091
subst 6061 6076 6062 6082 6092
subst 6061 6062 6005 6075 6093
+ 6004 911
+ 6059 1304
= 6096 6083
refl 6095
law 6098
subst 6097 911 5558 6049 6099
+ 1 1304
= 5866 6101
= 5865 1
= 5865 4346
refl 5863
law 6105
subst 6104 904 5672 5925 6106
subst 6103 6013 6004 6022 6107
refl 5864
law 6109
subst 6102 5863 6004 6108 6110
subst 5867 6095 6058 6100 6111
subst 5867 6058 6005 6094 6112
subst 5867 6005 5868 6057 6113
subst 5867 5868 5854 6003 6114
= 5861 6101
refl 5859
law 6117
subst 6116 5858 5863 956 6118
subst 5862 5864 5854 6115 6119
+ 5599 747
+ 5558 6121
= 1 5861
+ 6121 5558
* 142 908
+ 6125 891
+ 6126 6009
= 6127 1
+ 5558 747
+ 5599 6129
+ 6125 6017
+ 6125 1
+ 6009 6132
= 6131 6133
* 455 1120
+ 6135 8
+ 6135 1
+ 5 6137
= 6136 6138
all 6139
spec 34 5599 956
spec 6140 5558 6141
spec 6134 747 6142
+ 747 5558
+ 5599 6144
+ 891 6009
+ 6125 6146
= 6147 6132
+ 891 1
+ 1 891
= 6149 6150
spec 15 747 956
spec 6151 5558 6152
refl 6145
law 6154
subst 6148 6144 6129 6153 6155
+ 6126 1
+ 6125 6149
= 6157 6158
+ 6135 5
+ 6160 1
= 6161 6136
all 6162
spec 23 5599 956
spec 6163 747 6164
spec 6159 5558 6165
subst 6128 6145 6130 6156 6166
subst 6128 6130 6122 6143 6167
+ 6121 911
+ 6126 1304
= 6170 6157
refl 6169
law 6172
subst 6171 911 5558 6049 6173
= 5860 1
+ 747 5599
spec 6151 5599 6152
= 5860 6149
spec 5923 127 5924
refl 5858
law 6180
subst 6178 897 5599 6179 6181
subst 6175 6176 6121 6177 6182
subst 6116 5858 6121 6183 6118
subst 5862 6169 6124 6174 6184
subst 5862 6124 6122 6168 6185
subst 6123 5859 6122 6186 6118
+ 5558 5599
+ 747 6188
+ 6009 6125
+ 891 6190
= 6191 1
+ 5558 6176
+ 891 6125
+ 6009 6194
= 6195 6017
refl 6193
law 6197
subst 6196 6176 6121 6177 6198
+ 891 6017
+ 6009 6149
= 6200 6201
+ 908 8
+ 908 1
+ 5 6204
= 6203 6205
all 6206
spec 34 747 956
spec 6207 5558 6208
spec 6202 5599 6209
subst 6192 6193 6122 6199 6210
= 5845 6149
= 5844 1
* 891 5913
+ 17 142
* 908 6215
= 6216 1
+ 911 897
+ 1304 1292
= 6219 1
+ 5558 897
+ 6009 1292
= 6222 6017
refl 6221
law 6224
subst 6223 897 5599 6179 6225
+ 1 1292
= 6219 6227
refl 6218
law 6229
subst 6228 911 5558 6049 6230
subst 6220 6221 6188 6226 6231
* 908 25
+ 1304 3686
= 6233 6234
spec 5942 5 5943
spec 6235 127 6236
subst 6217 6218 6188 6232 6237
= 5844 3686
spec 5538 5 5539
refl 5851
law 6241
subst 6239 150 5913 6240 6242
subst 6213 6214 6188 6238 6243
refl 5852
law 6245
subst 6212 5851 6188 6244 6246
subst 5857 6189 6122 6211 6247
subst 5857 6122 5859 6187 6248
subst 5857 5859 5854 6120 6249
mp 5855 5856 6250
intro 6251
mp 5849 5850 6252
intro 6253
mp 5843 956 6254
intro 6255
gen 6256
mp 5490 956 6257
intro 6258
dne 6259
mp 5833 956 6260
intro 6261
gen 6262
mp 5493 956 6263
intro 6264
dne 6265
mp 5825 956 6266
intro 6267
gen 6268
mp 462 956 6269
intro 6270
dne 6271
mp 5818 956 6272
intro 6273
gen 6274
mp 465 956 6275
intro 6276
dne 6277
intro 6278
intro 6279
gen 6280
gen 6281
gen 6282
gen 6283
mp 488 5811 6284
intro 6285
+ 127 161
= 491 6287
imp 6288 89
all 6289
imp 6290 89
= 491 161
imp 6292 89
all 6293
imp 6294 89
+ 142 5
= 458 6296
imp 6297 89
all 6298
imp 6299 89
= 458 142
imp 6301 89
all 6302
imp 6303 89
imp 6300 6304
imp 2151 6305
= 912 5
imp 6307 89
all 6308
imp 6309 89
= 912 18
imp 6311 89
all 6312
imp 6313 89
= 912 17
imp 6315 89
all 6316
imp 6317 89
imp 6314 6318
imp 6310 6319
all 6320
spec 437 127 956
spec 6321 17 6322
spec 6306 163 6323
= 163 163
spec 6293 5 956
refl 163
law 6327
mp 6325 6326 6328
intro 6329
mp 6295 6324 6330
= 338 439
spec 6289 1 956
= 489 1
= 1 6287
refl 439
law 6336
subst 6335 439 440 956 6337
+ 0 489
= 1 6339
= 6339 1
+ 0 2247
spec 3 2247 956
= 6339 2
refl 440
law 6345
subst 6344 338 2247 3159 6346
subst 6341 6342 2247 6343 6347
subst 6340 440 2247 6348 6346
subst 6334 2247 440 6349 3159
subst 6334 440 439 6338 6350
mp 6332 6333 6351
intro 6352
mp 6291 6331 6353
mp 516 956 6354
intro 6355
gen 6356
mp 443 956 6357
intro 6358
dne 6359
mp 420 956 6360
intro 6361
gen 6362
mp 446 956 6363
intro 6364
dne 6365
intro 6366
gen 6367
gen 6368
mp 454 6286 6369
intro 6370
+ 5 17
= 338 6372
imp 6373 89
all 6374
imp 6375 89
= 491 18
imp 6377 89
all 6378
imp 6379 89
imp 6380 2135
imp 2053 6381
= 458 18
imp 6383 89
all 6384
imp 6385 89
imp 6386 2151
imp 2076 6387
all 6388
spec 432 17 956
spec 6389 1 6390
spec 6382 5 6391
mp 428 6392 956
spec 3953 1 3954
subst 2135 8 13 6394 956
mp 6376 6393 6395
intro 6396
intro 6397
gen 6398
gen 6399
gen 6400
mp 438 6371 6401
intro 6402
= 491 933
imp 6404 89
all 6405
+ 1201 1
= 6407 142
imp 6408 89
all 6409
imp 6410 89
spec 102 142 956
subst 6310 0 17 5064 6412
intro 6413
= 128 0
imp 6415 89
all 6416
imp 6417 89
spec 270 17 956
+ 127 142
+ 6420 1
+ 0 142
= 6421 6422
imp 6423 89
all 6424
imp 6425 89
+ 6296 1
= 6427 1330
imp 6428 89
all 6429
imp 6430 89
= 143 0
imp 6432 89
all 6433
imp 6434 89
imp 6431 6435
+ 455 5
+ 6437 1
= 6438 18
imp 6439 89
all 6440
imp 6441 89
= 4341 17
imp 6443 89
all 6444
imp 6445 89
imp 6442 6446
all 6447
spec 181 17 956
spec 6448 0 6449
spec 6436 127 6450
= 6407 6422
imp 6452 89
all 6453
imp 6454 89
= 6421 1201
imp 6456 89
all 6457
imp 6458 89
+ 142 455
+ 6460 1
= 6461 928
imp 6462 89
all 6463
imp 6464 89
+ 928 1
= 6466 5
imp 6467 89
all 6468
imp 6469 89
= 6461 5
imp 6471 89
all 6472
imp 6473 89
imp 6470 6474
imp 6465 6475
+ 0 127
+ 455 747
+ 6478 1
= 6479 17
imp 6480 89
all 6481
imp 6482 89
= 6479 5
imp 6484 89
all 6485
imp 6486 89
imp 123 6487
imp 6483 6488
all 6489
+ 17 127
spec 140 6491 956
spec 6490 933 6492
spec 6476 6477 6493
= 6491 933
= 6420 1
imp 6496 6474
spec 125 6491 956
spec 6497 933 6498
= 1 1201
spec 5538 17 5539
refl 933
law 6502
subst 6500 933 6491 6501 6503
mp 6495 6499 6504
mp 6459 6494 6505
= 143 6422
imp 6507 89
all 6508
imp 6509 89
= 6466 455
imp 6511 89
all 6512
imp 6513 89
= 4341 5
imp 6515 89
all 6516
imp 6517 89
imp 6518 6470
imp 6514 6519
+ 1155 1
= 6521 17
imp 6522 89
all 6523
imp 6524 89
= 6521 5
imp 6526 89
all 6527
imp 6528 89
imp 123 6529
imp 6525 6530
all 6531
spec 140 933 956
spec 6532 127 6533
spec 6520 6477 6534
mp 6411 6535 956
= 127 6477
= 142 1
imp 6538 6518
spec 125 127 956
spec 6539 6477 6540
= 1 6422
spec 3 127 956
refl 6477
law 6544
subst 6542 6477 127 6543 6545
mp 6537 6541 6546
mp 6510 6536 6547
mp 6455 6506 6548
mp 6426 6451 6549
mp 6418 6419 6550
mp 331 6414 6551
intro 6552
= 4101 142
imp 6554 89
all 6555
imp 6556 89
= 6407 456
imp 6558 89
all 6559
imp 6560 89
= 6466 898
imp 6562 89
all 6563
imp 6564 89
+ 898 1
= 6566 5
imp 6567 89
all 6568
imp 6569 89
imp 6570 6470
imp 6565 6571
spec 6532 491 6533
spec 6572 127 6573
= 933 491
= 1201 1
imp 6576 6470
spec 125 933 956
spec 6577 491 6578
= 1 456
refl 491
law 6581
subst 6580 491 933 956 6582
mp 6575 6579 6583
mp 6561 6574 6584
= 3882 142
imp 6586 89
all 6587
imp 6588 89
= 4101 921
imp 6590 89
all 6591
imp 6592 89
= 6566 903
imp 6594 89
all 6595
imp 6596 89
+ 903 1
= 6598 5
imp 6599 89
all 6600
imp 6601 89
imp 6602 6570
imp 6597 6603
+ 897 1
= 6605 17
imp 6606 89
all 6607
imp 6608 89
= 6605 5
imp 6610 89
all 6611
imp 6612 89
imp 123 6613
imp 6609 6614
all 6615
spec 140 491 956
spec 6616 489 6617
spec 6604 127 6618
= 4341 455
imp 6620 89
all 6621
imp 6622 89
= 4346 747
imp 6624 89
all 6625
imp 6626 89
= 6566 918
imp 6628 89
all 6629
imp 6630 89
imp 123 6631
imp 6627 6632
= 6149 891
imp 6634 89
all 6635
imp 6636 89
+ 904 1
= 6638 911
imp 6639 89
all 6640
imp 6641 89
imp 123 6642
imp 6637 6643
all 6644
= 6204 127
imp 6646 89
all 6647
imp 6648 89
+ 1304 1
= 6650 163
imp 6651 89
all 6652
imp 6653 89
imp 123 6654
imp 6649 6655
all 6656
all 6657
spec 172 142 956
spec 6658 142 6659
spec 6645 1 6660
spec 6633 5 6661
spec 107 142 956
mp 6623 6662 6663
mp 219 6664 4931
mp 6593 6619 6665
= 489 127
= 921 1
imp 6668 6602
spec 125 489 956
spec 6669 127 6670
mp 6667 6671 956
mp 6589 6666 6672
mp 6557 6585 6673
mp 6411 6553 6674
mp 3229 956 6675
intro 6676
= 912 142
imp 6678 89
all 6679
imp 6680 89
spec 6679 1 956
= 3646 1201
+ 1 918
= 6684 4477
= 918 142
imp 6685 6686
+ 1 904
= 6688 13
= 904 5
imp 6689 6690
all 6691
spec 46 458 956
spec 6692 127 6693
spec 6687 142 6694
= 5182 1
+ 921 458
+ 903 918
= 6698 1
* 455 25
* 747 150
= 6701 1
= 6701 912
refl 6700
law 6704
subst 6703 25 5 956 6705
subst 6702 456 1201 956 6706
= 1 6701
* 747 128
+ 903 912
= 6709 6710
* 891 8
+ 911 919
= 6712 6713
all 6714
spec 74 455 956
spec 6715 17 6716
spec 6711 1 6717
subst 6708 6700 6697 6718 6705
subst 6699 6700 1201 6707 6719
= 5182 6684
= 1 903
refl 921
law 6723
subst 6722 921 142 956 6724
refl 3646
law 6726
subst 6721 142 921 6725 6727
subst 6696 6697 1201 6720 6728
mp 6683 6695 6729
mp 3226 6682 6730
intro 6731
mp 6681 956 6732
intro 6733
gen 6734
mp 122 956 6735
intro 6736
dne 6737
mp 3229 956 6738
intro 6739
mp 215 6677 6740
intro 6741
dne 6742
mp 3229 956 6743
intro 6744
gen 6745
mp 6406 956 6746
intro 6747
dne 6748
mp 2053 956 6749
intro 6750
gen 6751
mp 419 956 6752
intro 6753
dne 6754
intro 6755
intro 6756
gen 6757
gen 6758
gen 6759
mp 433 6403 6760
intro 6761
mp 400 956 956
intro 6763
intro 6764
mp 402 956 6765
intro 6766
dne 6767
mp 255 956 956
intro 6769
intro 6770
mp 399 6768 6771
intro 6772
dne 6773
mp 255 956 6774
mp 402 956 5233
intro 6776
dne 6777
mp 390 956 6778
imp 394 390
imp 529 6780
all 6781
imp 6782 89
imp 2520 6783
imp 6784 89
imp 6785 89
imp 2640 6786
mp 6785 956 956
intro 6788
intro 6789
mp 6787 956 6790
intro 6791
dne 6792
mp 6782 956 956
intro 6794
intro 6795
mp 6784 6793 6796
intro 6797
dne 6798
spec 6781 1 6799
mp 394 6800 956
mp 390 6801 956
intro 6802
intro 6803
gen 6804
mp 406 6779 6805
intro 6806
mp 409 6775 6807
intro 6808
intro 6809
gen 6810
gen 6811
gen 6812
mp 416 6762 6813
intro 6814
+ 17 51
+ 6816 1
+ 5 51
= 6817 6818
imp 6819 89
all 6820
imp 6821 89
= 6427 18
imp 6823 89
all 6824
imp 6825 89
= 143 17
imp 6827 89
all 6828
imp 6829 89
imp 6826 6830
all 6831
spec 181 5 956
spec 6832 1 6833
spec 179 51 6834
= 184 6818
imp 6836 89
all 6837
imp 6838 89
= 6817 183
imp 6840 89
all 6841
imp 6842 89
+ 127 51
+ 6844 1
= 6845 294
imp 6846 89
all 6847
imp 6848 89
= 6845 5
imp 6850 89
all 6851
imp 6852 89
imp 3412 6853
imp 6849 6854
+ 1 51
+ 142 51
+ 6857 1
= 6858 17
imp 6859 89
all 6860
imp 6861 89
= 6858 5
imp 6863 89
all 6864
imp 6865 89
imp 123 6866
imp 6862 6867
all 6868
spec 140 6818 956
spec 6869 6 6870
spec 6855 6856 6871
= 6818 6
= 6816 1
imp 6874 6853
spec 125 6818 956
spec 6875 6 6876
+ 51 5
= 1 183
= 183 1
spec 3953 51 3954
= 1 6816
s 5455
+ 17 0
s 6884
= 6885 208
refl 6883
law 6887
subst 6886 5455 5 5457 6888
addS 5 0
law 6890
subst 6874 6883 6 6889 6891
refl 6818
law 6893
subst 6882 6818 6 6892 6894
subst 6880 6818 6878 6881 6895
refl 6
law 6897
subst 6879 6 6878 6896 6898
subst 6874 6878 6 6899 6881
mp 6873 6877 6900
mp 6843 6872 6901
= 7 6818
imp 6903 89
all 6904
imp 6905 89
imp 201 3412
imp 4363 6907
= 590 17
imp 6909 89
all 6910
imp 6911 89
imp 123 4300
imp 6912 6913
all 6914
spec 140 6 956
spec 6915 208 6916
spec 6908 6856 6917
mp 188 6918 956
= 208 6856
= 6 1
imp 6921 201
spec 125 208 956
spec 6922 6856 6923
= 1 6818
spec 15 1 956
spec 14 51 6926
refl 6856
law 6928
subst 6925 6856 282 6927 6929
= 6818 1
+ 1 0
s 6932
= 6883 208
add0 1
law 6935
refl 6933
law 6937
subst 6934 6932 1 6936 6938
addS 1 0
law 6940
subst 6931 6933 208 6939 6941
subst 6925 6856 208 6942 6929
subst 6921 6856 282 6927 6943
subst 6921 282 6856 6930 6944
mp 6920 6924 6945
mp 6906 6919 6946
mp 6839 6902 6947
mp 6822 6835 6948
intro 6949
gen 6950
gen 6951
mp 386 6815 6952
intro 6953
imp 350 89
all 6955
imp 6956 89
imp 3874 89
all 6958
imp 6959 89
spec 6958 1 956
imp 563 3874
imp 630 3905
all 6963
imp 4001 3932
all 6965
all 6966
spec 354 127 956
spec 6967 17 6968
spec 6964 5 6969
spec 6962 1 6970
mp 321 6971 956
mp 350 6961 6972
intro 6973
mp 6960 956 6974
intro 6975
gen 6976
mp 323 956 6977
intro 6978
dne 6979
mp 6957 956 6980
intro 6981
gen 6982
mp 326 4966 6983
intro 6984
dne 6985
mp 381 956 6986
intro 6987
= 5 5
imp 206 6989
+ 59 17
= 6991 17
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 201 6996
imp 6997 89
imp 286 6998
imp 6999 89
imp 6990 7000
imp 7001 89
spec 379 5 956
intro 2250
mp 6990 956 7004
mp 6999 7005 5031
intro 7006
mp 7002 7003 7007
intro 7008
mp 381 956 7009
intro 7010
mp 207 6988 7011
intro 7012
dne 7013
gen 7014
gen 7015
mp 383 6954 7016
intro 7017
mp 333 956 5068
mp 316 956 5059
spec 341 5 956
mp 320 956 4016
intro 7022
dne 7023
mp 318 7021 7024
intro 7025
mp 343 7020 7026
intro 7027
intro 7028
mp 347 7019 7029
intro 7030
intro 7031
gen 7032
gen 7033
gen 7034
gen 7035
mp 355 7018 7036
intro 7037
spec 287 1 956
mp 286 7039 956
imp 3778 89
all 7041
imp 7042 89
imp 3791 89
all 7044
imp 7045 89
subst 357 5 208 956 2250
= 7 183
imp 7048 89
all 7049
imp 7050 89
+ 4379 5
= 7052 142
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7051 7057
imp 7058 89
imp 7059 89
all 7060
spec 311 1 956
spec 310 17 7062
+ 4391 1
= 7064 455
imp 7065 89
imp 3392 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
= 7 591
imp 7075 89
all 7076
imp 7077 89
+ 596 1
= 7079 747
imp 7080 89
imp 7078 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
spec 7087 1 956
= 184 294
imp 7091 89
all 7092
imp 7093 89
imp 7094 7054
imp 7095 89
spec 7069 5 956
mp 7094 956 956
mp 7053 7098 956
intro 7099
mp 7096 7097 7100
intro 7101
mp 7071 7090 7102
intro 7103
mp 7089 956 7104
intro 7105
gen 7106
mp 7055 956 7107
intro 7108
dne 7109
intro 7110
mp 7056 956 956
intro 7112
intro 7113
mp 7058 956 7114
intro 7115
dne 7116
mp 7056 7111 7117
intro 7118
mp 7051 956 956
intro 7120
intro 7121
mp 7058 956 7122
intro 7123
dne 7124
mp 7051 7119 7125
intro 7126
mp 7059 7127 956
mp 7074 956 7128
intro 7129
gen 7130
mp 7061 7063 7131
intro 7132
dne 7133
subst 7046 208 5 7047 7134
mp 7043 956 7135
intro 7136
gen 7137
mp 211 7040 7138
intro 7139
dne 7140
intro 7141
gen 7142
gen 7143
mp 330 7038 7144
intro 7145
= 300 183
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 298 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 310 7156
all 7157
= 7052 0
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7051 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
ind 310
+ 58 0
= 7170 0
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 292 7175
imp 7176 89
spec 7166 0 956
spec 292 1 956
mp 292 956 7179
* 208 0
+ 7181 0
= 7182 0
spec 7172 0 956
* 6 0
+ 7185 0
= 7186 1
mul0 208
law 7188
add0 7181
law 7190
subst 7187 7181 0 7189 7191
mp 7183 7184 7192
intro 7193
mp 7174 7180 7194
intro 7195
mp 7177 7178 7196
intro 7197
mp 7168 7169 7198
+ 599 5
= 7200 294
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 3392 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
mp 304 956 956
intro 7211
intro 7212
mp 306 956 7213
intro 7214
dne 7215
* 591 1
+ 7217 5
= 7218 589
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7078 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
= 6 294
imp 7229 89
s 183
+ 7231 1
= 7232 589
imp 7233 89
all 7234
imp 7235 89
+ 599 183
= 7237 294
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
spec 7226 6 956
= 184 589
imp 7246 89
all 7247
imp 7248 89
imp 6880 89
s 294
+ 7251 1
= 7252 5
imp 7253 89
all 7254
imp 7255 89
imp 7250 7256
imp 3412 7257
spec 225 6 956
spec 7258 294 7259
mp 7249 7260 956
mp 7230 7261 956
mp 7236 956 7262
+ 299 6
= 7264 183
spec 7239 1 956
+ 596 183
= 7267 1
s 300
+ 596 17
s 7270
= 7271 208
refl 7269
law 7273
subst 7272 300 17 956 7274
addS 299 5
law 7276
subst 7268 7269 183 7275 7277
mp 7265 7266 7278
intro 7279
mp 7241 7263 7280
intro 7281
mp 7244 7245 7282
intro 7283
mp 7228 956 7284
intro 7285
+ 599 0
= 7287 294
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 4296 7292
imp 7293 89
spec 7226 0 956
spec 292 127 956
mp 4296 956 7296
* 294 208
+ 7298 0
= 7299 183
spec 7289 208 956
+ 4810 0
= 7302 1
+ 299 294
= 4653 1
+ 64 1
+ 64 183
= 7306 7307
= 1 589
subst 6879 6 294 956 6898
refl 294
law 7311
subst 7309 294 6 7310 7312
+ 58 6
refl 7314
law 7315
subst 7308 6 294 7313 7316
subst 7305 7264 183 7278 7317
mulS 294 1
law 7319
add0 7298
law 7321
subst 7303 7298 7304 7320 7322
subst 7303 7304 183 7318 7323
mp 7300 7301 7324
intro 7325
mp 7291 7297 7326
intro 7327
mp 7294 7295 7328
intro 7329
mp 7228 956 7330
intro 7331
mp 7230 7286 7332
intro 7333
dne 7334
mp 7228 956 7335
intro 7336
gen 7337
mp 303 7216 7338
intro 7339
dne 7340
intro 7341
mp 298 956 956
intro 7343
intro 7344
mp 306 956 7345
intro 7346
dne 7347
mp 298 7342 7348
mp 7210 956 7349
intro 7350
gen 7351
mp 309 956 7352
intro 7353
dne 7354
intro 7355
gen 7356
mp 7158 7199 7357
gen 7358
mp 312 7146 7359
intro 7360
gen 5055
mp 293 7361 7362
intro 7363
spec 213 1 956
mp 207 7365 5029
intro 7366
gen 7367
mp 288 7364 7368
intro 7369
mp 102 956 3004
spec 92 1 956
mp 92 956 7372
intro 956
intro 7374
gen 7375
mp 274 7373 7376
intro 7377
mp 277 7371 7378
intro 7379
gen 7380
mp 281 7370 7381
intro 7382
spec 229 1 956
spec 228 0 7384
mp 269 7385 956
mp 112 7386 4960
intro 7387
gen 7388
mp 271 7383 7389
intro 7390
mp 251 956 956
intro 7392
intro 7393
mp 263 956 7394
intro 7395
dne 7396
intro 7397
gen 7398
mp 266 7391 7399
intro 7400
imp 132 89
= 236 235
= 128 142
imp 7404 89
all 7405
imp 7406 89
= 235 2223
imp 7408 2109
imp 7407 7409
= 2223 236
imp 7411 631
imp 6830 7412
all 7413
spec 241 5 956
spec 7414 17 7415
spec 7410 1 7416
imp 3402 89
imp 7418 3375
spec 221 17 956
spec 7419 5 7420
mp 7402 7421 956
mp 709 7417 7422
* 127 6
= 1 7424
refl 235
law 7426
subst 7425 235 236 956 7427
mp 7403 7423 7428
subst 357 5 17 7429 2250
mp 37 956 7430
intro 7431
= 2223 235
= 127 17
imp 7433 7434
imp 147 7435
imp 6446 2230
all 7437
spec 241 17 956
spec 7438 5 7439
spec 7436 1 7440
mp 132 7441 956
mp 237 7442 956
mp 37 956 7443
intro 7444
mp 7402 7432 7445
intro 7446
dne 7447
intro 7448
gen 7449
gen 7450
gen 7451
mp 245 7401 7452
intro 7453
* 1 6
= 7455 0
= 142 143
+ 142 0
= 1 7458
refl 3822
law 7460
subst 7459 3822 127 3824 7461
subst 7457 0 1 5027 7462
subst 6538 128 17 956 7463
intro 7464
= 7306 0
+ 2086 1
= 7467 0
imp 7468 206
spec 233 64 956
spec 7469 1 7470
+ 2086 5
= 7472 1
* 5 183
= 1 7474
mulS 1 5
law 7476
refl 7455
law 7478
subst 7475 7455 7306 7477 7479
subst 7473 7455 0 956 7480
mp 7466 7471 7481
mp 206 7465 7482
intro 7483
+ 7424 7455
+ 7424 0
= 7485 7486
+ 1 7474
= 7488 6932
= 7474 0
imp 7489 7490
* 17 294
+ 1 7492
= 7493 13
= 7492 5
imp 7494 7495
all 7496
spec 46 7455 956
spec 7497 0 7498
spec 7491 7424 7499
* 142 183
+ 7501 7474
= 7502 1
* 128 6
* 6296 183
= 7505 1
* 17 6
* 127 183
= 7508 1
+ 7501 0
= 1 7510
add0 7424
law 7512
refl 7486
law 7514
subst 7511 7486 7424 7513 7515
= 1 7501
refl 7424
law 7518
subst 7517 7424 7507 956 7519
subst 7509 7424 7486 7516 7520
* 1 183
= 7505 7522
refl 7504
law 7524
subst 7523 128 17 956 7525
subst 7506 7507 7486 7521 7526
+ 2775 127
+ 64 7528
+ 1 7529
= 1 7505
* 5948 6878
+ 5 142
+ 51 17
* 7533 7534
= 7535 1
+ 1 64
+ 7537 7528
+ 5 2086
+ 7539 1
+ 5 7467
= 7540 7541
spec 23 1 956
spec 22 64 7543
spec 7542 7528 7544
* 1 6878
* 127 6878
+ 7546 7547
* 5 7534
* 142 7534
+ 7549 7550
= 7551 1
+ 7537 7547
+ 7539 7550
= 7554 7540
= 7550 1
+ 127 2775
spec 5538 2775 5539
+ 1036 163
+ 2571 161
= 7560 1
+ 127 163
+ 142 161
= 7563 143
refl 7562
law 7565
subst 7564 163 2775 3065 7566
+ 1 161
= 7560 7568
refl 7559
law 7570
subst 7569 1036 127 2291 7571
subst 7561 7562 7557 7567 7572
* 142 282
+ 2571 491
= 7574 7575
* 455 8
+ 456 458
= 7577 7578
all 7579
spec 74 127 956
spec 7580 51 7581
spec 7576 5 7582
subst 7556 7559 7557 7573 7583
subst 7556 7557 7528 7558 7584
refl 7553
law 7586
subst 7555 7547 7528 7585 7587
+ 1 7550
= 7551 7589
= 7549 1
+ 52 64
+ 985 2086
+ 1 2086
= 7593 7594
refl 7592
law 7596
subst 7595 52 1 1014 7597
* 5 282
+ 985 59
= 7599 7600
spec 74 1 956
spec 73 51 7602
spec 7601 5 7603
subst 7591 7592 7537 7598 7604
refl 7548
law 7606
subst 7590 7546 7537 7605 7607
subst 7552 7553 7538 7588 7608
* 7533 1
+ 59 491
= 7610 7611
spec 80 1 956
spec 79 127 7613
spec 7612 6878 7614
subst 7536 7548 7538 7609 7615
subst 7536 7538 7530 7545 7616
* 5948 6
* 7533 183
= 7619 7610
refl 7618
law 7621
subst 7620 6 6878 6896 7622
spec 5538 1 5539
subst 7523 128 5948 7624 7525
subst 7506 7618 7532 7623 7625
subst 7506 7532 7530 7617 7626
subst 7531 7504 7530 7627 7525
+ 7528 7537
+ 766 142
+ 7630 7539
= 7631 1
+ 64 127
+ 1 7633
+ 2775 7634
+ 2086 142
+ 5 7636
+ 766 7637
= 7638 1
+ 2775 7633
+ 1 7640
+ 766 7636
+ 5 7642
= 7643 8
+ 766 7467
+ 766 1
+ 2086 7646
= 7645 7647
+ 2236 8
+ 2236 1
+ 5 7650
= 7649 7651
all 7652
spec 34 2775 956
spec 7653 64 7654
spec 7648 127 7655
refl 7641
law 7657
subst 7644 7640 7529 7656 7658
+ 766 8
+ 5 7646
= 7660 7661
spec 7653 1 7654
spec 7662 7633 7663
subst 7639 7641 7530 7659 7664
+ 127 7537
+ 2775 7666
+ 142 7539
+ 766 7668
= 7669 7646
= 7668 1
+ 127 64
+ 1 7672
+ 142 2086
+ 5 7674
= 7675 8
spec 5538 64 5539
refl 7673
law 7678
subst 7676 7672 7633 7677 7679
+ 142 8
+ 5 143
= 7681 7682
+ 455 8
+ 5 4341
= 7684 7685
all 7686
spec 34 127 956
spec 7687 1 7688
spec 7683 64 7689
subst 7671 7673 7634 7680 7690
refl 7667
law 7692
subst 7670 7666 7634 7691 7693
+ 7630 1
+ 766 143
= 7695 7696
+ 2236 5
+ 7698 1
= 7699 7649
all 7700
spec 23 2775 956
spec 7701 127 7702
spec 7697 7537 7703
subst 7632 7667 7635 7694 7704
subst 7632 7635 7530 7665 7705
+ 7528 7455
+ 7630 7474
= 7708 7695
= 7474 1
= 7474 59
subst 7711 6 6878 6896 7479
subst 7710 7546 7537 7605 7712
refl 7707
law 7714
subst 7709 7455 7537 7713 7715
= 7502 7488
= 7501 1
= 7501 491
subst 7719 6 6878 6896 7519
subst 7718 7547 7528 7585 7720
refl 7485
law 7722
subst 7717 7424 7528 7721 7723
subst 7503 7707 7629 7716 7724
subst 7503 7629 7530 7706 7725
subst 7503 7530 7504 7628 7726
subst 7503 7504 7486 7527 7727
mp 7487 7500 7728
mp 7456 7484 7729
mp 7434 956 7730
intro 7731
gen 7732
mp 131 956 7733
intro 7734
dne 7735
intro 7736
intro 7737
gen 7738
gen 7739
gen 7740
mp 242 7454 7741
intro 7742
+ 5 208
= 7744 0
= 208 0
imp 7745 7746
imp 232 7747
all 7748
= 6932 0
imp 7750 5007
ind 232
mp 7751 7752 5023
= 9 0
nz 8
law 7755
s 18
= 7757 1
+ 17 6
= 1 7759
addS 5 1
law 7761
refl 7744
law 7763
subst 7760 7744 9 7762 7764
subst 7758 7744 0 956 7765
mp 7754 7756 7766
intro 7767
dne 7768
intro 7769
intro 7770
gen 7771
mp 7749 7753 7772
gen 7773
mp 234 7743 7774
intro 7775
= 184 17
imp 7777 89
all 7778
imp 7779 89
spec 196 5 956
spec 6915 1 6916
spec 3414 5 7782
imp 633 3412
imp 136 7784
spec 225 5 956
spec 7785 1 7786
mp 123 7787 956
mp 202 7788 956
mp 201 7783 7789
mp 219 7790 956
mp 7780 7781 7791
intro 7792
dne 7793
intro 7794
intro 7795
gen 7796
gen 7797
mp 230 7776 7798
intro 7799
mp 207 7365 956
= 590 127
imp 7802 89
all 7803
imp 7804 89
spec 7803 1 956
+ 589 5
= 7807 1
= 1 148
refl 150
law 7810
subst 7809 150 17 956 7811
subst 332 17 150 7812 5063
= 7807 143
+ 51 5948
+ 127 208
+ 142 6
= 1 7817
= 7817 1
+ 127 282
+ 142 6878
= 7821 1
+ 51 128
+ 51 6296
= 7824 282
refl 7823
law 7826
subst 7825 128 5948 7624 7827
+ 142 282
+ 51 143
= 7829 7830
spec 7687 51 7688
spec 7831 1 7832
subst 7822 7823 7815 7828 7833
= 7817 143
refl 7816
law 7836
subst 7835 208 282 6944 7837
subst 7819 7820 7815 7834 7838
subst 7818 7816 7815 7839 7837
+ 51 127
+ 7841 1
+ 51 142
+ 7843 5
= 7844 1
+ 7843 1
= 7846 7830
+ 6878 1
+ 51 8
= 7848 7849
all 7850
spec 23 51 956
spec 7851 127 7852
spec 7847 1 7853
subst 7845 7823 7815 7828 7854
= 7807 13
= 589 1
spec 5538 51 5539
= 1 6857
= 6857 1
s 3822
s 7458
= 7862 208
refl 7861
law 7864
subst 7863 3822 127 3824 7865
addS 127 0
law 7867
subst 7860 7861 294 7866 7868
refl 6844
law 7870
subst 7859 6844 294 7869 7871
subst 7857 6844 7841 7858 7872
refl 611
law 7874
subst 7856 294 7841 7873 7875
subst 7808 7842 7815 7855 7876
subst 7808 7815 7816 7840 7877
subst 7814 208 5 7047 7878
subst 7808 150 17 7813 7879
mp 3405 7806 7880
intro 7881
mp 7805 956 7882
intro 7883
gen 7884
mp 211 7801 7885
intro 7886
dne 7887
mp 3408 956 7888
intro 7889
= 127 128
= 1 3822
add0 17
law 7893
refl 6884
law 7895
subst 7892 6884 17 7894 7896
subst 7891 0 1 5027 7897
subst 2286 25 5 956 7898
mp 37 956 7899
intro 7900
dne 7901
mp 3408 956 7902
intro 7903
mp 207 7890 7904
intro 7905
dne 7906
mp 3408 956 7907
intro 7908
gen 7909
mp 122 956 7910
intro 7911
dne 7912
intro 7913
intro 7914
gen 7915
gen 7916
mp 226 7800 7917
intro 7918
imp 201 89
= 8 183
imp 7921 89
all 7922
imp 7923 89
imp 7920 7924
all 7925
imp 221 7926
all 7927
imp 112 89
imp 7929 269
all 7930
ind 221
mp 112 956 4960
intro 7933
dne 7934
intro 7935
gen 7936
mp 7931 7932 7937
= 8 589
imp 7939 89
all 7940
imp 7941 89
spec 190 1 956
spec 189 17 7943
spec 7419 1 956
imp 3402 4324
spec 190 17 956
spec 7946 1 7947
mp 136 7948 956
subst 4300 208 5 7047 7949
mp 3408 956 7950
intro 7951
mp 4923 7945 7952
mp 4927 7944 7953
subst 7942 208 5 7047 7954
mp 3304 956 7955
intro 7956
gen 7957
mp 211 7801 7958
intro 7959
dne 7960
mp 7924 956 7961
intro 7962
= 8 294
imp 7964 89
all 7965
imp 7966 89
spec 112 6 956
subst 7967 0 1 5027 7968
mp 7924 956 7969
intro 7970
mp 207 7963 7971
intro 7972
dne 7973
intro 7974
gen 7975
intro 7976
gen 7977
mp 7928 7938 7978
mp 222 7919 7979
intro 7980
imp 7746 89
= 6 208
imp 7983 89
all 7984
imp 7985 89
imp 7982 7986
imp 213 7987
all 7988
imp 5007 89
= 0 208
imp 7991 89
all 7992
imp 7993 89
imp 7990 7994
ind 213
mp 5007 956 3438
intro 7997
dne 7998
intro 7999
mp 7995 7996 8000
= 208 208
spec 7984 1 956
refl 208
law 8004
mp 8002 8003 8005
intro 8006
intro 8007
intro 8008
gen 8009
mp 7989 8001 8010
mp 214 7981 8011
intro 8012
mp 201 7783 956
spec 124 5 1011
subst 357 5 1 956 2250
mp 258 8015 8016
mp 219 8014 8017
mp 7780 7781 8018
intro 8019
intro 8020
gen 8021
gen 8022
mp 205 8013 8023
intro 8024
nz 1
law 8026
= 7744 5455
+ 1 6
= 8029 6932
= 6 0
imp 8030 8031
+ 1 183
= 8033 13
= 183 5
imp 8034 8035
all 8036
spec 46 208 956
spec 8037 0 8038
spec 8032 5 8039
= 7759 1
+ 183 5
= 8042 1
= 1 6884
refl 5455
law 8045
subst 8044 5455 5 5457 8046
subst 8043 5 5455 8047 956
+ 51 13
= 1 8042
+ 7534 5
= 8051 1
+ 51 18
= 8053 282
refl 7849
law 8055
subst 8054 8 13 6394 8056
+ 7534 1
+ 51 25
= 8058 8059
spec 7851 5 7852
spec 8060 1 8061
subst 8052 7849 8049 8057 8062
= 8042 13
refl 7
law 8065
subst 8064 6 6878 6896 8066
subst 8043 7848 8049 8063 8067
subst 8050 7 8049 8068 8066
+ 5 282
+ 17 6878
= 8071 1
+ 17 282
= 8073 8059
+ 127 8
+ 5 128
= 8075 8076
all 8077
spec 34 5 956
spec 8078 51 8079
spec 8074 1 8080
subst 8072 7849 8049 8057 8081
= 7759 25
subst 8083 208 282 6944 7764
subst 8041 8070 8049 8082 8084
subst 8041 8049 7 8069 8085
subst 8041 7 5455 8048 8086
mp 8028 8040 8087
mp 7746 8027 8088
mp 89 956 8089
intro 8090
gen 8091
mp 194 956 8092
intro 8093
dne 8094
intro 8095
gen 8096
mp 197 8025 8097
intro 8098
spec 4361 1 956
+ 294 5
= 8101 208
= 1 150
refl 25
law 8104
subst 8103 25 5 956 8105
subst 357 5 25 8106 2250
= 8101 1
+ 51 42
s 25
s 150
= 1 8111
= 8111 1
+ 42 51
+ 5913 51
= 8115 1
+ 1 7534
= 8070 7849
spec 34 1 956
spec 33 51 8119
spec 8118 17 8120
+ 1 6816
+ 5 6844
= 8123 8
spec 5949 51 5950
refl 8122
law 8126
subst 8124 6816 7534 8125 8127
+ 5913 1
= 8129 8076
spec 22 17 7543
spec 8130 51 8131
subst 8116 8122 8117 8128 8132
subst 8116 8117 8109 8121 8133
s 42
= 1 8115
+ 42 0
s 8137
+ 5913 0
s 8139
= 8140 208
add0 42
law 8142
refl 8138
law 8144
subst 8141 8137 42 8143 8145
addS 42 0
law 8147
subst 8116 8138 8135 8146 8148
refl 8114
law 8150
subst 8136 8114 8135 8149 8151
= 8111 208
refl 8110
law 8154
subst 8153 25 42 5951 8155
subst 8113 8135 8114 8152 8156
subst 8113 8114 8109 8134 8157
subst 8112 8110 8109 8158 8155
+ 7841 5
= 8160 1
+ 51 150
= 8162 282
refl 8059
law 8164
subst 8163 25 42 5951 8165
= 7842 7823
spec 7851 17 7852
spec 8167 1 8168
subst 8161 8059 8109 8166 8169
= 8101 13
= 294 1
= 1 6844
= 6844 1
= 7861 208
refl 6885
law 8176
subst 8175 6884 17 7894 8177
addS 17 0
law 8179
subst 8174 6885 183 8178 8180
refl 6816
law 8182
subst 8173 6816 183 8181 8183
subst 8172 6816 7534 8125 8184
refl 184
law 8186
subst 8171 183 7534 8185 8187
subst 8108 8058 8109 8170 8188
subst 8108 8109 8110 8159 8189
subst 8102 25 5 8107 8190
mp 185 8100 8191
intro 8192
mp 4363 956 8193
intro 8194
gen 8195
mp 122 956 8196
intro 8197
dne 8198
intro 8199
gen 8200
gen 8201
mp 191 8099 8202
intro 8203
spec 145 1 956
+ 128 5
= 8206 18
= 6427 128
= 6296 127
imp 8208 8209
+ 455 17
+ 8211 1
= 8212 8
= 8211 5
imp 8213 8214
all 8215
spec 40 128 956
spec 8216 17 8217
spec 8210 5 8218
+ 6296 17
= 8220 1
+ 1 5913
+ 148 5
= 1 8223
= 8223 1
+ 6215 5
= 8226 1
+ 5 5948
spec 8078 1 8079
spec 32 127 8229
+ 17 6296
= 8231 25
refl 8076
law 8233
subst 8232 128 5948 7624 8234
+ 6215 1
+ 17 143
= 8236 8237
= 174 8075
all 8239
spec 23 5 956
spec 8240 127 8241
spec 8238 1 8242
subst 8227 8076 8228 8235 8243
subst 8227 8228 8222 8230 8244
= 8223 13
refl 174
law 8247
subst 8246 150 5913 6240 8248
subst 8225 8129 8222 8245 8249
subst 8224 174 8222 8250 8248
+ 5948 5
+ 7533 17
= 8253 1
+ 1 150
+ 5 148
= 8256 8
refl 8255
law 8258
subst 8257 150 5913 6240 8259
+ 7533 1
= 8261 7682
spec 22 127 7543
spec 8262 5 8263
subst 8254 8255 8222 8260 8264
= 8220 42
refl 8206
law 8267
subst 8266 128 5948 7624 8268
subst 8221 8252 8222 8265 8269
subst 8221 8222 174 8251 8270
subst 8221 174 18 956 8271
mp 8207 8219 8272
mp 129 8205 8273
intro 8274
mp 147 956 8275
intro 8276
gen 8277
mp 177 956 8278
intro 8279
dne 8280
intro 8281
gen 8282
gen 8283
gen 8284
mp 182 8204 8285
intro 8286
+ 914 1
= 8288 161
imp 8289 89
all 8290
imp 8291 89
+ 1306 1
= 8293 914
imp 8294 89
all 8295
imp 8296 89
+ 2775 491
+ 914 8298
= 8299 161
spec 8295 8298 956
+ 766 64
+ 1306 8302
= 8303 2247
+ 747 17
= 1 8305
refl 6437
law 8307
subst 8306 6437 142 956 8308
subst 2062 142 6437 8309 4491
* 8305 5
+ 766 8311
+ 1306 8312
* 8305 1
= 8313 8314
= 1 6296
refl 128
law 8317
subst 8316 128 17 956 8318
subst 332 17 128 8319 5063
= 8313 1
+ 2775 2236
+ 2253 8322
+ 64 8323
* 6437 128
* 8305 6296
= 1 8326
= 8326 1
+ 5 455
* 8329 5948
+ 17 747
* 8331 7533
= 8332 1
+ 64 2775
+ 2253 2236
+ 8334 8335
+ 2086 766
+ 5670 2743
+ 8337 8338
= 8339 1
+ 2775 8335
+ 64 8341
+ 766 8338
+ 2086 8343
= 8344 7467
+ 5670 1
+ 766 8346
+ 5670 7646
= 8347 8348
spec 7653 2253 7654
spec 8349 2236 8350
refl 8342
law 8352
subst 8345 8341 8323 8351 8353
+ 8337 1
= 8355 7647
+ 771 5
+ 8357 1
+ 771 8
= 8358 8359
all 8360
spec 23 64 956
spec 8361 2775 8362
spec 8356 8335 8363
subst 8340 8342 8324 8354 8364
* 5 5948
* 455 5948
+ 8366 8367
* 17 7533
* 747 7533
+ 8369 8370
= 8371 1
+ 8334 8367
+ 8337 8370
= 8374 8355
= 8370 1
+ 458 914
+ 918 1306
= 8378 1
+ 2253 914
+ 5670 1306
= 8381 8346
= 912 5556
spec 66 455 956
spec 8383 127 8384
refl 8380
law 8386
subst 8382 914 2236 8385 8387
+ 1 1306
= 8378 8389
spec 8383 1 8384
refl 8377
law 8392
subst 8390 458 2253 8391 8393
subst 8379 8380 8335 8388 8394
* 747 8
+ 918 912
= 8396 8397
spec 6715 1 6716
spec 8398 127 8399
subst 8376 8377 8335 8395 8400
refl 8373
law 8402
subst 8375 8367 8335 8401 8403
+ 1 8370
= 8371 8405
= 8369 1
+ 59 2775
+ 69 766
+ 1 766
= 8409 8410
refl 8408
law 8412
subst 8411 59 64 2092 8413
* 127 8
+ 163 338
= 8415 8416
all 8417
spec 74 5 956
spec 8418 1 8419
spec 72 127 8420
subst 8407 8408 8334 8414 8421
refl 8368
law 8423
subst 8406 8366 8334 8422 8424
subst 8372 8373 8336 8404 8425
* 8331 1
+ 70 912
= 8427 8428
* 150 1
+ 338 59
= 8430 8431
all 8432
spec 80 5 956
spec 8433 455 8434
spec 8429 5948 8435
subst 8333 8368 8336 8426 8436
subst 8333 8336 8324 8365 8437
* 8329 128
* 8331 6296
= 8440 8427
refl 8439
law 8442
subst 8441 128 5948 7624 8443
* 1 6296
= 8326 8445
spec 6020 5 6021
refl 8325
law 8448
subst 8446 6437 8329 8447 8449
subst 8328 8439 8330 8444 8450
subst 8328 8330 8324 8438 8451
subst 8327 8325 8324 8452 8449
+ 2253 2775
+ 64 8454
+ 2236 8455
+ 5670 766
+ 2086 8457
+ 2743 8458
= 8459 1
+ 2236 8454
+ 64 8461
+ 2743 8457
+ 2086 8463
= 8464 7467
= 8463 1
+ 2236 2775
+ 2253 8467
+ 2743 766
+ 5670 8469
= 8470 8346
+ 2743 1
+ 1 2743
= 8472 8473
spec 15 2236 956
spec 8474 2775 8475
refl 8468
law 8477
subst 8471 8467 8322 8476 8478
+ 2743 8346
+ 5670 8472
= 8480 8481
+ 2842 8
+ 2842 1
+ 5 8484
= 8483 8485
all 8486
spec 34 2236 956
spec 8487 2253 8488
spec 8482 2775 8489
subst 8466 8468 8323 8479 8490
refl 8462
law 8492
subst 8465 8461 8323 8491 8493
+ 2743 7467
+ 2086 8472
= 8495 8496
spec 8487 64 8488
spec 8497 8454 8498
subst 8460 8462 8324 8494 8499
* 6437 1
+ 2775 8501
+ 2236 8502
+ 2743 8312
= 8504 8472
= 8312 1
+ 64 2253
+ 2775 8507
+ 2086 5670
+ 766 8509
= 8510 1
+ 2775 2253
+ 64 8512
+ 766 5670
+ 2086 8514
= 8515 7467
= 7646 8410
spec 15 2775 956
spec 8517 2253 8518
refl 8513
law 8520
subst 8516 8512 8454 8519 8521
spec 7648 2253 7655
subst 8511 8513 8455 8522 8523
= 8312 7646
= 8311 1
* 8329 1
* 8331 5
= 8528 1
+ 59 458
+ 69 918
= 8531 1
+ 64 458
+ 2086 918
= 8534 7467
refl 8533
law 8536
subst 8535 458 2253 8391 8537
= 8531 6684
refl 8530
law 8540
subst 8539 59 64 2092 8541
subst 8532 8533 8507 8538 8542
spec 8429 1 8435
subst 8529 8530 8507 8543 8544
= 8311 64
refl 8501
law 8547
subst 8546 6437 8329 8447 8548
subst 8526 8527 8507 8545 8549
refl 8502
law 8551
subst 8525 8501 8507 8550 8552
subst 8506 8508 8455 8524 8553
refl 8503
law 8555
subst 8505 8502 8455 8554 8556
+ 1 8312
= 8313 8558
+ 914 8502
refl 8560
law 8561
subst 8559 914 2236 8385 8562
subst 8321 8503 8456 8557 8563
subst 8321 8456 8324 8500 8564
subst 8321 8324 8325 8453 8565
subst 8315 128 17 8320 8566
subst 8304 6437 142 8310 8567
mp 8300 8301 8568
intro 8569
mp 8297 956 8570
intro 8571
gen 8572
mp 131 956 8573
intro 8574
dne 8575
mp 8292 956 8576
intro 8577
gen 8578
mp 146 956 8579
intro 8580
dne 8581
intro 8582
intro 8583
gen 8584
gen 8585
gen 8586
gen 8587
mp 173 8287 8588
intro 8589
+ 455 127
+ 8591 1
= 8592 148
imp 8593 89
all 8594
imp 8595 89
+ 1547 1
= 8597 8591
imp 8598 89
all 8599
imp 8600 89
+ 8591 8
= 8602 148
spec 8599 8 956
+ 1547 18
= 8605 5948
+ 8305 1
= 8605 8607
= 8605 1
+ 127 455
+ 5 8610
+ 1 8611
+ 6437 128
+ 8305 6296
= 1 8614
= 8614 1
+ 8329 5948
+ 8331 7533
= 8618 1
+ 1 8610
+ 5 8620
spec 32 8610 8229
+ 455 5948
+ 5 8623
+ 747 7533
+ 17 8625
= 8626 25
= 8625 1
+ 1 8591
+ 5 1547
= 8630 8
spec 6020 127 6021
refl 8629
law 8633
subst 8631 8591 8610 8632 8634
+ 891 8
+ 5 6149
= 8636 8637
all 8638
spec 34 455 956
spec 8639 1 8640
spec 5904 127 8641
subst 8628 8629 8620 8635 8642
refl 8624
law 8644
subst 8627 8623 8620 8643 8645
+ 8331 1
+ 17 4346
= 8647 8648
spec 8240 455 8241
spec 8649 5948 8650
subst 8619 8624 8621 8646 8651
subst 8619 8621 8612 8622 8652
+ 8329 128
+ 8331 6296
= 8655 8647
refl 8654
law 8657
subst 8656 128 5948 7624 8658
+ 1 6296
= 8614 8660
refl 8613
law 8662
subst 8661 6437 8329 8447 8663
subst 8616 8654 8617 8659 8664
subst 8616 8617 8612 8653 8665
subst 8615 8613 8612 8666 8663
+ 8610 13
+ 142 747
+ 8669 6372
= 8670 1
+ 1 8329
+ 127 8672
+ 5 8331
+ 142 8674
= 8675 1
+ 127 8329
+ 1 8677
+ 142 8331
+ 5 8679
= 8680 8
+ 142 25
= 8682 8237
spec 7687 5 7688
spec 8683 455 8684
refl 8678
law 8686
subst 8681 8677 8611 8685 8687
spec 7683 8329 7689
subst 8676 8678 8612 8688 8689
+ 455 13
+ 127 8691
+ 747 6372
+ 142 8693
= 8694 143
= 8693 1
+ 1 6437
+ 5 8305
= 8698 8
refl 8697
law 8700
subst 8699 6437 8329 8447 8701
spec 5904 5 8641
subst 8696 8697 8672 8702 8703
refl 8692
law 8705
subst 8695 8691 8672 8704 8706
+ 8669 1
+ 142 4346
= 8708 8709
= 6438 7684
all 8711
spec 23 127 956
spec 8712 455 8713
spec 8710 13 8714
subst 8671 8692 8673 8707 8715
subst 8671 8673 8612 8690 8716
+ 8610 8
+ 8669 18
= 8719 8708
refl 8718
law 8721
subst 8720 8 13 6394 8722
+ 1 18
= 8605 8724
refl 8602
law 8726
subst 8725 8591 8610 8632 8727
subst 8609 8718 8668 8723 8728
subst 8609 8668 8612 8717 8729
subst 8609 8612 8613 8667 8730
subst 8608 128 17 8320 8731
subst 8606 6437 142 8310 8732
mp 8603 8604 8733
intro 8734
mp 8601 956 8735
intro 8736
gen 8737
mp 131 956 8738
intro 8739
dne 8740
mp 8596 956 8741
intro 8742
gen 8743
mp 146 956 8744
intro 8745
dne 8746
intro 8747
intro 8748
gen 8749
gen 8750
gen 8751
gen 8752
mp 160 8590 8753
intro 8754
= 7681 17
spec 4343 8 956
+ 455 18
= 8758 1
= 8758 13
= 1 8211
refl 6296
law 8762
subst 8761 6296 127 956 8763
subst 2039 127 6296 8764 2215
+ 1 7533
+ 8211 5
= 1 8767
= 8767 1
+ 17 455
+ 8770 5
= 8771 1
+ 5 4477
spec 32 142 8229
+ 17 6437
= 8775 25
spec 5662 1 5663
refl 7682
law 8778
subst 8776 143 4477 8777 8779
+ 8770 1
+ 17 4341
= 8781 8782
spec 8240 142 8241
spec 8783 1 8784
subst 8772 7682 8773 8780 8785
subst 8772 8773 8766 8774 8786
= 8767 13
spec 5662 5 5663
refl 6427
law 8790
subst 8788 6296 7533 8789 8791
subst 8769 8261 8766 8787 8792
subst 8768 6427 8766 8793 8791
+ 142 13
+ 455 6372
= 8796 1
+ 5 8211
= 8798 8
refl 8660
law 8800
subst 8799 6296 7533 8789 8801
spec 5905 1 5906
spec 7686 5 8803
subst 8797 8660 8766 8802 8804
= 8758 4341
refl 7681
law 8807
subst 8806 8 13 6394 8808
subst 8759 8795 8766 8805 8809
subst 8759 8766 6427 8794 8810
subst 8760 6296 127 8765 8811
subst 8759 128 17 8320 8812
mp 8756 8757 8813
intro 8814
mp 4345 956 8815
intro 8816
gen 8817
mp 131 956 8818
intro 8819
dne 8820
mp 6830 956 8821
intro 8822
gen 8823
mp 131 956 8824
intro 8825
dne 8826
intro 8827
intro 8828
gen 8829
gen 8830
gen 8831
mp 141 8755 8832
intro 8833
= 5455 1
spec 121 0 956
= 6884 1
subst 8837 5 1 956 5457
mp 8835 8836 8838
intro 8839
intro 8840
gen 8841
gen 8842
mp 126 8834 8843
intro 8844
= 6856 208
spec 115 51 956
= 1 6
subst 8848 208 282 6944 8005
subst 6931 282 208 8849 6927
mp 8846 8847 8850
intro 8851
gen 8852
mp 118 8845 8853
intro 8854
spec 110 1 956
mp 3 8856 4031
intro 8857
gen 8858
mp 113 8855 8859
intro 8860
= 6932 1
spec 105 0 956
mp 8862 8863 6936
intro 8864
gen 8865
mp 108 8861 8866
intro 8867
* 1 0
= 8869 0
spec 100 0 956
mul0 1
law 8872
mp 8870 8871 8873
intro 8874
gen 8875
mp 103 8868 8876
intro 8877
spec 95 1 956
spec 56 1 956
mp 56 8879 8880
intro 8881
gen 8882
mp 98 8878 8883
intro 8884
spec 90 51 956
mp 53 8886 1014
intro 8887
gen 8888
mp 93 8885 8889
intro 8890
* 69 208
* 17 236
= 8892 8893
imp 84 8894
all 8895
* 59 0
* 5 8869
= 8897 8898
ind 84
* 69 0
= 8901 1
= 3811 70
= 1 5009
refl 8869
law 8905
subst 8904 8869 0 8873 8906
refl 5009
law 8908
subst 8903 0 8869 8907 8909
= 1 3811
mul0 5
law 8912
subst 8911 5009 0 8913 8909
subst 2199 5009 8898 8910 8914
mul0 59
law 8916
subst 8902 0 8898 8915 8917
mp 8899 8900 8918
* 558 6
= 8920 1
+ 82 69
* 558 5
+ 8923 558
= 8924 1
+ 83 69
* 127 69
+ 8927 558
= 8928 1
+ 59 5
* 17 8930
+ 69 17
* 127 8932
= 8933 338
= 1 7507
mulS 5 1
law 8936
refl 236
law 8938
subst 8935 236 8930 8937 8939
refl 8931
law 8941
subst 8934 8930 236 8940 8942
= 1 8933
* 127 317
+ 8927 338
= 8945 8946
* 142 8
+ 489 491
= 8948 8949
all 8950
spec 74 17 956
spec 8951 59 8952
spec 8947 5 8953
subst 8944 8931 8926 8954 8942
subst 8929 8931 8893 8943 8955
+ 1 558
= 8924 8957
refl 8922
law 8959
subst 8958 82 83 956 8960
subst 8925 8926 8893 8956 8961
mulS 69 1
law 8963
subst 8921 8922 8893 8962 8964
intro 8965
gen 8966
mp 8896 8919 8967
gen 8968
gen 8969
mp 87 8891 8970
intro 8971
* 933 5
= 8973 1
* 1 18
* 5 933
= 8976 1
+ 2089 64
+ 2775 2086
= 8979 1
+ 70 64
+ 163 2086
= 8982 3771
spec 66 1 956
spec 65 5 8984
refl 8981
law 8986
subst 8983 64 59 8985 8987
= 8979 7594
spec 65 17 8984
refl 8978
law 8991
subst 8989 2089 70 8990 8992
subst 8980 8981 77 8988 8993
* 5 128
+ 2775 59
= 8995 8996
spec 73 17 7602
spec 8997 5 8998
subst 8977 8978 77 8994 8999
* 933 1
* 1 933
= 9001 9002
spec 66 18 956
spec 9003 1 9004
subst 8974 8975 77 9000 9005
gen 9006
gen 9007
gen 9008
mp 81 8972 9009
intro 9010
* 17 7744
+ 69 235
= 9012 9013
imp 72 9014
all 9015
* 5 6932
+ 59 5009
= 9017 9018
ind 72
* 17 5455
= 9021 1
= 69 1
+ 59 0
+ 69 0
= 9025 317
refl 9024
law 9027
subst 9026 0 5009 8914 9028
= 1 9025
add0 59
law 9031
subst 9030 9024 59 9032 9028
subst 9023 9024 9018 9029 9033
= 9021 70
refl 9017
law 9036
subst 9035 6932 1 6936 9037
subst 9022 59 9018 9034 9038
mp 9019 9020 9039
* 127 7759
= 9041 1
* 17 9
* 127 7757
= 9044 1
+ 68 17
* 127 18
+ 9047 127
= 9048 1
+ 71 17
+ 558 163
+ 9051 127
= 9052 1
+ 70 17
+ 69 9054
+ 163 127
+ 558 9056
= 9057 559
mulS 17 1
law 9059
subst 7425 235 9054 9060 7427
refl 9055
law 9062
subst 9058 9054 235 9061 9063
+ 9051 1
+ 558 3771
= 9065 9066
+ 4087 1
+ 616 8
= 9068 9069
all 9070
spec 23 69 956
spec 9071 70 9072
spec 9067 17 9073
subst 9053 9055 9013 9064 9074
= 9048 5948
refl 9046
law 9077
subst 9076 68 71 956 9078
subst 9049 9050 9013 9075 9079
mulS 17 8
law 9081
subst 9045 9046 9013 9080 9082
= 9041 338
refl 9012
law 9085
subst 9084 7744 9 7762 9086
subst 9042 9043 9013 9083 9087
intro 9088
gen 9089
mp 9016 9040 9090
gen 9091
gen 9092
mp 75 9011 9093
intro 9094
* 208 5
= 236 9096
imp 65 9097
all 9098
= 8869 48
ind 65
= 5009 1
= 1 4034
spec 49 1 956
refl 48
law 9105
subst 9103 48 0 9104 9106
subst 9102 0 48 9107 8873
mp 9100 9101 9108
= 7507 1
= 8932 1
+ 64 5
* 6 17
= 1 9113
spec 62 1 956
spec 61 5 9115
refl 9096
law 9117
subst 9114 9096 9112 9116 9118
= 8932 42
refl 8930
law 9121
subst 9120 59 64 956 9122
subst 9111 9112 9096 9119 9123
subst 9110 8930 9096 9124 8937
intro 9125
gen 9126
mp 9099 9109 9127
gen 9128
mp 67 9095 9129
intro 9130
* 6 208
+ 236 208
= 9132 9133
imp 61 9134
all 9135
+ 8869 0
= 7181 9137
ind 61
= 7185 1
+ 5009 0
= 1 9141
add0 8869
law 9143
refl 9137
law 9145
subst 9142 9137 8869 9144 9146
subst 2199 8869 9137 9147 8907
subst 9140 0 9137 9148 7189
mp 9138 9139 9149
* 183 6
= 9151 1
+ 4376 183
= 9153 1
+ 60 6
+ 69 5
+ 9156 183
= 9157 1
+ 60 5
s 9159
+ 9156 17
s 9161
= 9162 1
+ 8930 1
s 9164
+ 8932 5
s 9166
= 9167 1
+ 8930 208
+ 8932 6
= 9170 8029
refl 9169
law 9172
subst 9171 8930 236 8940 9173
= 1 9170
addS 8930 1
law 9176
subst 9175 9169 9165 9177 9173
subst 9168 9169 9133 9174 9178
= 9162 208
+ 9156 1
+ 317 5
= 9181 9182
+ 4022 1
+ 559 5
= 9184 9185
all 9186
spec 29 59 956
spec 9187 1 9188
spec 9183 5 9189
refl 9160
law 9191
subst 9180 9159 9164 9190 9192
subst 9163 9165 9133 9179 9193
addS 60 5
law 9195
subst 9158 9160 9133 9194 9196
= 9153 8033
subst 9198 58 60 956 7316
subst 9154 9155 9133 9197 9199
mulS 6 1
law 9201
subst 9152 7314 9133 9200 9202
intro 9203
gen 9204
mp 9136 9150 9205
gen 9206
mp 63 9131 9207
intro 9208
= 2221 208
imp 56 9210
all 9211
* 51 0
= 9213 0
ind 56
mul0 51
law 9216
mp 9214 9215 9217
* 51 6
= 9219 1
+ 55 51
* 51 5
+ 9222 51
= 9223 1
+ 55 0
s 9225
+ 9222 0
s 9227
= 9228 1
s 55
s 9222
= 9231 208
refl 9230
law 9233
subst 9232 55 1 956 9234
= 9228 208
add0 55
law 9237
refl 9226
law 9239
subst 9236 9225 55 9238 9240
subst 9229 9230 208 9235 9241
addS 55 0
law 9243
subst 9224 9226 208 9242 9244
mulS 51 1
law 9246
subst 9220 9221 208 9245 9247
intro 9248
gen 9249
mp 9212 9218 9250
mp 57 9209 9251
intro 9252
= 985 1
+ 8869 1
+ 5009 5
= 9256 1
= 9256 13
refl 9255
law 9259
subst 9258 8869 0 8873 9260
subst 9257 2 1 4031 9261
mulS 1 0
law 9263
subst 9254 9255 1 9262 9264
gen 9265
mp 54 9253 9266
intro 9267
* 0 208
= 9269 0
imp 49 9270
all 9271
ind 49
mp 1281 9273 1226
* 0 6
= 9275 1
+ 48 0
+ 4034 0
= 9278 1
add0 48
law 9280
subst 9279 48 0 956 9281
mulS 0 1
law 9283
subst 9276 9277 0 9282 9284
intro 9285
gen 9286
mp 9272 9274 9287
mp 50 9268 9288
intro 9289
= 128 25
imp 9291 7434
= 143 8
imp 9293 2229
all 9294
spec 40 17 956
spec 9295 5 9296
spec 9292 1 9297
= 150 1
= 5913 1
spec 14 5 6926
subst 9300 13 8 9301 956
subst 9299 42 8 9302 5951
mp 36 9298 9303
intro 9304
gen 9305
gen 9306
gen 9307
mp 47 9290 9308
intro 9309
+ 17 208
= 9311 7744
imp 9312 37
imp 38 9313
all 9314
= 5455 6932
imp 9316 119
ind 38
subst 8837 6932 1 6936 956
subst 632 5455 1 9319 8047
intro 9320
mp 9317 9318 9321
= 8110 9
inj 25 8
law 9324
+ 127 6
= 9326 1
subst 9327 7744 9 7762 956
= 1 9326
addS 17 1
law 9330
refl 9311
law 9332
subst 9329 9311 8110 9331 9333
subst 8113 9311 9 9328 9334
mp 9323 9325 9335
mp 36 956 9336
intro 9337
intro 9338
gen 9339
mp 9315 9322 9340
gen 9341
gen 9342
mp 41 9310 9343
intro 9344
+ 127 18
= 9346 1
+ 933 5
= 9348 1
+ 6372 1
+ 6491 1
+ 17 128
= 9351 9352
spec 8240 17 8241
spec 9353 1 9354
= 9348 13
spec 5949 5 5950
refl 19
law 9358
subst 9356 18 6372 9357 9359
subst 9349 9350 31 9355 9360
= 1 9348
+ 933 1
+ 127 25
= 9363 9364
= 6427 7681
all 9366
spec 23 17 956
spec 9367 5 9368
spec 9365 1 9369
subst 9362 19 20 9370 9359
subst 9347 19 31 9361 9371
gen 9372
gen 9373
gen 9374
mp 35 9345 9375
intro 9376
+ 17 13
+ 150 17
= 1 9379
spec 9367 1 9368
spec 8239 5 9381
refl 26
law 9383
subst 9380 26 9378 9382 9384
= 9346 128
refl 20
law 9387
subst 9386 8 13 6394 9388
subst 9347 9378 26 9385 9389
subst 9349 20 26 9390 9370
gen 9391
gen 9392
gen 9393
mp 30 9377 9394
intro 9395
+ 18 208
+ 17 7744
= 9397 9398
imp 21 9399
all 9400
+ 8 0
+ 5 6932
= 9402 9403
ind 21
+ 18 0
= 9406 1
= 18 25
= 1 5455
refl 6932
law 9410
subst 9409 6932 1 6936 9411
refl 8
law 9413
subst 9408 1 6932 9412 9414
add0 8
law 9416
subst 9407 8 9403 9415 9417
mp 9404 9405 9418
+ 933 6
= 9420 1
s 19
s 9348
= 9423 1
s 20
s 9346
= 9426 1
+ 17 9
+ 127 7757
= 9429 128
refl 9428
law 9431
subst 9430 9 7744 7765 9432
= 1 9429
addS 17 8
law 9435
subst 9434 9428 9425 9436 9432
subst 9427 9428 9398 9433 9437
= 9423 208
refl 9422
law 9440
subst 9439 19 20 956 9441
subst 9424 9425 9398 9438 9442
addS 18 1
law 9444
subst 9421 9422 9398 9443 9445
intro 9446
gen 9447
mp 9401 9419 9448
gen 9449
gen 9450
mp 24 9396 9451
intro 9452
+ 208 5
= 7744 9454
imp 14 9455
all 9456
= 6932 2
ind 14
= 1 1330
refl 2
law 9461
subst 9460 2 1 4031 9462
subst 8835 1 2 9463 6936
mp 9458 9459 9464
s 13
+ 6 17
= 1 9467
spec 11 1 956
spec 10 5 9469
refl 9454
law 9471
subst 9468 9454 9466 9470 9472
= 7757 208
refl 9
law 9475
subst 9474 8 13 956 9476
subst 7758 9466 9454 9473 9477
subst 8041 9 9454 9478 7762
intro 9479
gen 9480
mp 9457 9465 9481
gen 9482
mp 16 9453 9483
intro 9484
+ 6 208
s 7744
= 9486 9487
imp 10 9488
all 9489
+ 208 0
= 9491 6933
ind 10
+ 6 0
= 9494 1
subst 7983 1 6932 9412 8005
add0 208
law 9497
subst 9495 208 6933 9496 9498
mp 9492 9493 9499
+ 183 6
= 9501 1
s 7
s 8042
= 9504 1
s 9
s 7757
= 9507 208
refl 9506
law 9509
subst 9508 9 7744 7765 9510
= 9504 208
refl 9503
law 9513
subst 9512 7 9 956 9514
subst 9505 9506 9487 9511 9515
addS 6 1
law 9517
subst 9502 9503 9487 9516 9518
intro 9519
gen 9520
mp 9490 9500 9521
gen 9522
mp 12 9485 9523
intro 9524
+ 0 208
= 9526 208
imp 3 9527
all 9528
= 1209 0
ind 3
mp 9530 9531 1230
+ 0 6
= 9533 1
s 2
s 1330
= 9536 208
refl 9535
law 9538
subst 9537 2 1 956 9539
addS 0 1
law 9541
subst 9534 9535 208 9540 9542
intro 9543
gen 9544
mp 9529 9532 9545
mp 4 9525 9546"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) → ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + n10)) → ((((((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11))) = ((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) * (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → ((∀ n12 : Nat, ((((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) + n12) = (((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11)))) → False)) → False)) → False)) → False))))))))))))))))))))) → (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((((n0 * n0) = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((((n1 * n5) + (n2 * n6)) + ((n4 * n7) + (n3 * n8))) + 0) = ((((n2 * n5) + (n1 * n6)) + ((n3 * n7) + (n4 * n8))) + n0)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + 0) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + 0)) → ((((((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4))) = (Nat.succ 0)) → False) → ((((n5 + n6) * (n5 + n6)) + ((n7 + n8) * (n7 + n8))) = (Nat.succ 0))))))))))))))))) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) + (n2 * n2)) = n0) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) → ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + n10)) → (((((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11))) = ((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) * (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → (∃ n12 : Nat, (((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) + n12) = (((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11))))))))))))))))))))))))))) → (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((((((n0 * n0) = (Nat.succ 0)) → False) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → ((((((n1 * n5) + (n2 * n6)) + ((n4 * n7) + (n3 * n8))) + 0) = ((((n2 * n5) + (n1 * n6)) + ((n3 * n7) + (n4 * n8))) + n0)) → ((((((n1 * n7) + (n2 * n8)) + ((n3 * n5) + (n4 * n6))) + 0) = ((((n2 * n7) + (n1 * n8)) + ((n4 * n5) + (n3 * n6))) + 0)) → ((((((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4))) = (Nat.succ 0)) → False) → ((((n5 + n6) * (n5 + n6)) + ((n7 + n8) * (n7 + n8))) = (Nat.succ 0)))))))))))))))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, (((n1 * n1) + (n2 * n2)) = n0))))))) :=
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
