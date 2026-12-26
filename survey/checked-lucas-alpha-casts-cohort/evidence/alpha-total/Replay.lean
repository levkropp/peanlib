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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
s 2
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
* 1 32
s 103
= 4 104
imp 105 9
all 106
imp 107 9
* 3 104
+ 109 1
= 39 110
imp 111 9
all 112
imp 113 9
imp 114 9
imp 108 115
imp 116 9
+ 1 3
= 118 7
imp 119 9
all 120
imp 121 9
+ 14 0
= 13 123
imp 124 9
all 125
imp 126 9
imp 127 9
imp 122 128
imp 129 9
v n5
s 131
+ 132 3
v n11
* 2 134
s 135
= 133 136
imp 137 9
all 138
imp 139 9
+ 75 3
v n8
* 132 142
s 143
= 141 144
imp 145 9
all 146
imp 147 9
v n9
* 3 144
+ 150 39
= 149 151
imp 152 9
all 153
imp 154 9
imp 155 9
imp 148 156
imp 157 9
* 132 25
s 159
= 74 160
imp 161 9
all 162
imp 163 9
v n7
* 3 160
+ 166 32
= 165 167
imp 168 9
all 169
imp 170 9
imp 171 9
imp 164 172
imp 173 9
s 132
* 175 142
s 176
= 24 177
imp 178 9
all 179
imp 180 9
* 3 177
+ 182 13
= 149 183
imp 184 9
all 185
imp 186 9
imp 187 9
imp 181 188
imp 189 9
* 175 25
s 191
= 31 192
imp 193 9
all 194
imp 195 9
* 3 192
+ 197 5
= 165 198
imp 199 9
all 200
imp 201 9
imp 202 9
imp 196 203
imp 204 9
* 49 13
= 5 206
= 3 32
imp 208 9
imp 207 209
imp 210 9
imp 205 211
imp 190 212
imp 174 213
imp 158 214
imp 140 215
all 216
all 217
all 218
all 219
all 220
* 2 25
s 222
s 223
* 224 32
s 225
= 118 226
imp 227 9
all 228
imp 229 9
* 3 226
+ 231 0
= 39 232
imp 233 9
all 234
imp 235 9
imp 236 9
imp 230 237
imp 238 9
* 224 5
s 240
= 133 241
imp 242 9
all 243
imp 244 9
* 3 241
+ 246 131
= 13 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 245 252
imp 253 9
imp 254 9
imp 239 255
imp 256 9
imp 257 9
imp 221 258
imp 259 9
imp 260 9
imp 130 261
imp 262 9
imp 263 9
imp 117 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 278 9
imp 102 279
imp 280 9
imp 281 9
all 282
imp 283 9
all 284"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 51 112
s 894
= 217 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 51
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
= 289 219
imp 909 89
all 910
imp 911 89
+ 224 0
= 17 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 912 918
imp 919 89
+ 620 1
v n12
= 921 922
imp 923 89
all 924
imp 925 89
* 620 747
s 927
= 619 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 127
= 780 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
* 620 569
s 942
= 722 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 112
= 576 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
s 620
* 957 747
s 958
= 169 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 17
= 780 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
* 957 569
s 973
= 7 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 5
= 576 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
s 216
* 988 17
= 5 989
= 1 112
imp 991 89
imp 990 992
imp 993 89
imp 987 994
imp 972 995
imp 956 996
imp 941 997
imp 926 998
all 999
all 1000
all 1001
all 1002
all 1003
+ 846 1
s 576
* 1006 112
s 1007
= 1005 1008
imp 1009 89
all 1010
imp 1011 89
* 1 1008
+ 1013 569
= 127 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1012 1019
imp 1020 89
* 1006 5
s 1022
= 921 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 252
= 17 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
imp 1036 89
imp 1021 1037
imp 1038 89
imp 1039 89
imp 1004 1040
imp 1041 89
imp 1042 89
imp 920 1043
imp 1044 89
imp 1045 89
imp 908 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
s 922
= 921 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 998
all 1066
all 1067
all 1068
all 1069
all 1070
* 988 252
s 1072
+ 1073 1
s 1006
* 1075 112
s 1076
= 1074 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 1072
= 127 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
* 1075 5
s 1091
= 1005 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 569
= 17 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
imp 1105 89
imp 1090 1106
imp 1107 89
imp 1108 89
imp 1071 1109
imp 1110 89
imp 1111 89
imp 920 1112
imp 1113 89
imp 1114 89
imp 908 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1060 1129
all 1130
all 1131
all 1132
imp 1060 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
* 5 569
s 1141
+ 1142 1
= 1143 258
imp 1144 89
all 1145
imp 1146 89
+ 263 1141
= 127 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 251 1155
imp 236 1156
all 1157
all 1158
= 722 219
imp 1160 89
all 1161
imp 1162 89
+ 224 112
= 17 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1163 1169
imp 1170 89
imp 1171 89
imp 1159 1172
imp 1173 89
imp 1174 89
imp 232 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
= 1 51
imp 1183 1184
all 1185
all 1186
= 722 859
imp 1188 89
all 1189
imp 1190 89
+ 864 112
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 1199 89
imp 853 1200
imp 1201 89
imp 1202 89
imp 232 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 169 576
imp 1212 89
all 1213
imp 1214 89
* 5 747
s 1216
+ 1217 1
= 1218 258
imp 1219 89
all 1220
imp 1221 89
+ 263 1216
= 127 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 251 1230
imp 1215 1231
all 1232
all 1233
* 620 5
s 1235
= 722 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 112
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1234 1250
imp 1251 89
imp 1252 89
imp 232 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
* 1 112
= 5 1262
imp 1263 89
imp 1261 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1211 1269
all 1270
all 1271
all 1272
v n10
= 169 1274
imp 1275 89
all 1276
imp 1277 89
* 5 988
s 1279
+ 1280 1
= 1281 258
imp 1282 89
all 1283
imp 1284 89
+ 263 1279
= 127 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1285 1291
imp 1292 89
imp 251 1293
imp 1278 1294
all 1295
all 1296
+ 1006 1
s 747
* 1299 5
s 1300
= 1298 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 576
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
imp 1297 1315
imp 1316 89
imp 1317 89
imp 232 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
v n11
* 216 1327
s 1328
= 921 1329
imp 1330 89
all 1331
imp 1332 89
v n14
* 620 1334
s 1335
= 619 1336
imp 1337 89
all 1338
imp 1339 89
v n15
* 1 1336
+ 1342 127
= 1341 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1340 1348
imp 1349 89
* 620 922
s 1351
= 722 1352
imp 1353 89
all 1354
imp 1355 89
v n13
* 1 1352
+ 1358 112
= 1357 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1356 1364
imp 1365 89
* 957 1334
s 1367
= 169 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 17
= 1341 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
* 957 922
s 1382
= 7 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 5
= 1357 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 994
imp 1381 1397
imp 1366 1398
imp 1350 1399
imp 1333 1400
all 1401
all 1402
all 1403
all 1404
all 1405
* 216 569
s 1407
* 1408 780
s 1409
= 619 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 127
= 1274 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
* 1408 576
s 1424
= 722 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 112
= 747 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
s 1408
* 1439 780
s 1440
= 169 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 17
= 1274 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
* 1439 576
s 1455
= 7 1456
imp 1457 89
all 1458
imp 1459 89
* 1 1456
+ 1461 5
= 747 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
= 112 127
= 17 0
= 5 0
= 1 127
imp 1473 89
imp 1472 1474
imp 1475 89
imp 1476 89
imp 1471 1477
imp 1478 89
imp 1479 89
imp 1470 1480
imp 1481 89
imp 1469 1482
imp 1454 1483
imp 1438 1484
imp 1423 1485
imp 1406 1486
imp 1326 1487
all 1488
all 1489
all 1490
all 1491
all 1492
all 1493
imp 920 1494
imp 908 1495
all 1496
all 1497
all 1498
all 1499
imp 740 1294
all 1501
all 1502
imp 1503 834
imp 1504 89
imp 1505 89
imp 232 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
hyp
spec 892 988 1518
spec 1517 1 1519
imp 1215 1294
all 1521
all 1522
imp 1523 1250
imp 1524 89
imp 1525 89
imp 232 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
* 216 922
s 1535
= 921 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 998
all 1541
all 1542
all 1543
all 1544
all 1545
* 216 576
s 1547
s 1548
* 1549 112
s 1550
= 289 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 0
= 127 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
* 1549 5
s 1565
= 921 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 252
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1564 1580
imp 1581 89
imp 1582 89
imp 1546 1583
imp 1584 89
imp 1585 89
imp 920 1586
imp 1587 89
imp 1588 89
imp 908 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1534 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
* 216 1357
s 1610
= 921 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 998
all 1616
all 1617
all 1618
all 1619
all 1620
* 216 747
s 1622
s 1623
* 1624 112
s 1625
= 1005 1626
imp 1627 89
all 1628
imp 1629 89
* 1 1626
+ 1631 569
= 127 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1630 1637
imp 1638 89
* 1624 5
s 1640
= 921 1641
imp 1642 89
all 1643
imp 1644 89
* 1 1641
+ 1646 252
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1645 1652
imp 1653 89
imp 1654 89
imp 1639 1655
imp 1656 89
imp 1657 89
imp 1621 1658
imp 1659 89
imp 1660 89
imp 920 1661
imp 1662 89
imp 1663 89
imp 908 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
* 216 5
s 1684
spec 1139 1685 1518
= 169 747
imp 1687 89
all 1688
imp 1689 89
imp 1690 1294
all 1691
all 1692
* 846 5
s 1694
= 722 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 112
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 89
imp 1693 1709
imp 1710 89
imp 1711 89
imp 232 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 289 1626
imp 1721 89
all 1722
imp 1723 89
+ 1631 0
= 127 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 1732 1655
imp 1733 89
imp 1734 89
imp 1621 1735
imp 1736 89
imp 1737 89
imp 920 1738
imp 1739 89
imp 1740 89
imp 908 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1720 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
= 169 780
imp 1762 89
all 1763
imp 1764 89
imp 1765 1294
all 1766
all 1767
= 722 1023
imp 1769 89
all 1770
imp 1771 89
+ 1028 112
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 89
imp 1768 1781
imp 1782 89
imp 1783 89
imp 232 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
* 216 1334
s 1793
= 921 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 998
all 1799
all 1800
all 1801
all 1802
all 1803
* 216 780
s 1805
s 1806
* 1807 112
s 1808
= 289 1809
imp 1810 89
all 1811
imp 1812 89
* 1 1809
+ 1814 0
= 127 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1813 1820
imp 1821 89
* 1807 5
s 1823
= 921 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 252
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1837 89
imp 1822 1838
imp 1839 89
imp 1840 89
imp 1804 1841
imp 1842 89
imp 1843 89
imp 920 1844
imp 1845 89
imp 1846 89
imp 908 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1792 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
= 722 1301
imp 1868 89
all 1869
imp 1870 89
+ 1306 112
= 17 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1871 1877
imp 1878 89
imp 1879 89
imp 1297 1880
imp 1881 89
imp 1882 89
imp 232 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
* 216 1341
s 1892
= 921 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 998
all 1898
all 1899
all 1900
all 1901
all 1902
* 216 1274
s 1904
s 1905
* 1906 112
s 1907
= 289 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 0
= 127 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
* 1906 5
s 1922
= 921 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 252
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1921 1937
imp 1938 89
imp 1939 89
imp 1903 1940
imp 1941 89
imp 1942 89
imp 920 1943
imp 1944 89
imp 1945 89
imp 908 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1891 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
= 169 1327
imp 1967 89
all 1968
imp 1969 89
imp 1970 1294
all 1971
all 1972
s 780
* 1974 5
s 1975
= 722 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 112
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1973 1990
imp 1991 89
imp 1992 89
imp 232 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
v n16
* 216 2002
s 2003
= 921 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 998
all 2009
all 2010
all 2011
all 2012
all 2013
s 1329
* 2015 112
s 2016
= 289 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 0
= 127 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
* 2015 5
s 2031
= 921 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 252
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 89
imp 2030 2046
imp 2047 89
imp 2048 89
imp 2014 2049
imp 2050 89
imp 2051 89
imp 920 2052
imp 2053 89
imp 2054 89
imp 908 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2001 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 169 922
imp 2076 89
all 2077
imp 2078 89
imp 2079 1294
all 2080
all 2081
s 1274
* 2083 5
s 2084
= 722 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 112
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
imp 2098 89
imp 2082 2099
imp 2100 89
imp 2101 89
imp 232 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
v n17
* 216 2111
s 2112
= 921 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 998
all 2118
all 2119
all 2120
all 2121
all 2122
s 1536
* 2124 112
s 2125
= 289 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 0
= 127 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
* 2124 5
s 2140
= 921 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 252
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
imp 2154 89
imp 2139 2155
imp 2156 89
imp 2157 89
imp 2123 2158
imp 2159 89
imp 2160 89
imp 920 2161
imp 2162 89
imp 2163 89
imp 908 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2110 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
= 169 1357
imp 2185 89
all 2186
imp 2187 89
imp 2188 1294
all 2189
all 2190
s 1327
* 2192 5
s 2193
= 722 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 112
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
imp 2207 89
imp 2191 2208
imp 2209 89
imp 2210 89
imp 232 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
v n18
* 216 2220
s 2221
= 921 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 998
all 2227
all 2228
all 2229
all 2230
all 2231
s 1611
* 2233 112
s 2234
= 289 2235
imp 2236 89
all 2237
imp 2238 89
* 1 2235
+ 2240 0
= 127 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2239 2246
imp 2247 89
* 2233 5
s 2249
= 921 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 252
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
imp 2263 89
imp 2248 2264
imp 2265 89
imp 2266 89
imp 2232 2267
imp 2268 89
imp 2269 89
imp 920 2270
imp 2271 89
imp 2272 89
imp 908 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2219 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
* 1806 127
s 2294
= 7 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 5
= 252 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2308 89
all 2309
= 7 438
imp 2311 89
all 2312
imp 2313 89
* 1 438
+ 2315 5
= 569 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 576 244
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 242 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
all 2336
spec 393 112 1518
spec 2337 17 2338
spec 2326 1547 2339
= 169 1334
imp 2341 89
all 2342
imp 2343 89
imp 2344 1294
all 2345
all 2346
* 1061 5
s 2348
= 722 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 112
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
imp 2362 89
imp 2347 2363
imp 2364 89
imp 2365 89
imp 232 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
v n19
* 216 2375
s 2376
= 921 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 998
all 2382
all 2383
all 2384
all 2385
all 2386
s 1794
* 2388 112
s 2389
= 289 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 0
= 127 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
* 2388 5
s 2404
= 921 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 252
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
imp 2418 89
imp 2403 2419
imp 2420 89
imp 2421 89
imp 2387 2422
imp 2423 89
imp 2424 89
imp 920 2425
imp 2426 89
imp 2427 89
imp 908 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2374 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
* 1905 112
s 2449
= 7 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 5
= 127 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 89
all 2464
imp 804 89
all 2466
imp 2467 89
= 569 244
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 242 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
all 2478
spec 393 17 1518
spec 2479 5 2480
spec 2468 1622 2481
= 169 1341
imp 2483 89
all 2484
imp 2485 89
imp 2486 1294
all 2487
all 2488
s 1357
* 2490 5
s 2491
= 722 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 112
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 2489 2506
imp 2507 89
imp 2508 89
imp 232 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
v n20
* 216 2518
s 2519
= 921 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 998
all 2525
all 2526
all 2527
all 2528
all 2529
s 1893
* 2531 112
s 2532
= 289 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 0
= 127 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
* 2531 5
s 2547
= 921 2548
imp 2549 89
all 2550
imp 2551 89
* 1 2548
+ 2553 252
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2561 89
imp 2546 2562
imp 2563 89
imp 2564 89
imp 2530 2565
imp 2566 89
imp 2567 89
imp 920 2568
imp 2569 89
imp 2570 89
imp 908 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2517 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 5 747
= 576 0
= 569 747
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
imp 191 2598
imp 2599 89
imp 2600 89
imp 2592 2601
imp 2602 89
+ 2192 1
= 2604 2349
imp 2605 89
all 2606
imp 2607 89
+ 2354 1327
= 17 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 2616 89
imp 2347 2617
imp 2618 89
imp 2619 89
imp 232 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
+ 2490 1
= 2629 2405
imp 2630 89
all 2631
imp 2632 89
+ 2410 1357
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2641 89
imp 2403 2642
imp 2643 89
imp 2644 89
imp 2387 2645
imp 2646 89
imp 2647 89
imp 920 2648
imp 2649 89
imp 2650 89
imp 908 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2628 2666
imp 2667 89
spec 2589 747 1518
mp 2628 1518 1518
= 780 901
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 899 2675
imp 2676 89
= 1334 934
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 932 2682
imp 2683 89
= 1334 965
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 963 2689
imp 2690 89
imp 2691 995
imp 956 2692
imp 2684 2693
imp 2226 2694
all 2695
all 2696
all 2697
all 2698
all 2699
= 780 2241
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2239 2705
imp 2706 89
+ 1061 1
= 2708 2250
imp 2709 89
all 2710
imp 2711 89
+ 2255 922
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 2707 2721
imp 2722 89
imp 2723 89
imp 2700 2724
imp 2725 89
imp 2726 89
imp 920 2727
imp 2728 89
imp 2729 89
imp 2677 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
spec 2663 252 1518
* 51 576
s 2743
= 217 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 51
= 747 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
= 619 1352
imp 2758 89
all 2759
imp 2760 89
+ 1358 127
= 1357 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
= 169 1383
imp 2770 89
all 2771
imp 2772 89
+ 1388 17
= 1357 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
imp 2781 995
imp 956 2782
imp 2769 2783
imp 2117 2784
all 2785
all 2786
all 2787
all 2788
all 2789
* 2124 576
s 2791
= 289 2792
imp 2793 89
all 2794
imp 2795 89
* 1 2792
+ 2797 0
= 747 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2796 2803
imp 2804 89
= 2604 2141
imp 2806 89
all 2807
imp 2808 89
+ 2146 1327
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
imp 2817 89
imp 2805 2818
imp 2819 89
imp 2820 89
imp 2790 2821
imp 2822 89
imp 2823 89
imp 920 2824
imp 2825 89
imp 2826 89
imp 2757 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
spec 2739 127 1518
* 51 569
s 2837
= 217 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 51
= 576 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
= 252 913
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 912 2856
imp 2857 89
* 620 1327
s 2859
= 619 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 127
= 922 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
= 1274 949
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 947 2878
imp 2879 89
* 957 1327
s 2881
= 169 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 17
= 922 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
= 1274 980
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 978 2900
imp 2901 89
imp 2902 994
imp 2895 2903
imp 2880 2904
imp 2873 2905
imp 2008 2906
all 2907
all 2908
all 2909
all 2910
all 2911
* 2015 569
s 2913
= 289 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 0
= 576 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
+ 2083 1
= 2928 2032
imp 2929 89
all 2930
imp 2931 89
+ 2037 1274
= 252 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
imp 2927 2941
imp 2942 89
imp 2943 89
imp 2912 2944
imp 2945 89
imp 2946 89
imp 2858 2947
imp 2948 89
imp 2949 89
imp 2851 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
spec 2833 112 1518
* 51 252
s 2957
= 217 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 51
= 569 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
= 289 895
imp 2972 89
all 2973
imp 2974 89
+ 900 0
= 127 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
* 620 1274
s 2984
= 619 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 127
= 1327 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
= 722 928
imp 2999 89
all 3000
imp 3001 89
+ 933 112
= 780 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
* 957 1274
s 3011
= 169 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 17
= 1327 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
= 7 959
imp 3026 89
all 3027
imp 3028 89
+ 964 5
= 780 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 994
imp 3025 3038
imp 3010 3039
imp 2998 3040
imp 1897 3041
all 3042
all 3043
all 3044
all 3045
all 3046
* 1906 252
s 3048
= 289 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 0
= 569 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
+ 1974 1
= 3063 1908
imp 3064 89
all 3065
imp 3066 89
+ 1913 780
= 127 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
imp 3075 89
imp 3062 3076
imp 3077 89
imp 3078 89
imp 3047 3079
imp 3080 89
imp 3081 89
imp 2983 3082
imp 3083 89
imp 3084 89
imp 2971 3085
imp 3086 89
spec 2953 17 1518
mp 2971 1518 1518
mp 2983 1518 1518
mp 3047 1518 1518
= 7 2914
imp 3092 89
all 3093
imp 3094 89
+ 2919 5
= 576 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
subst 3103 576 0 1518 1518
mp 3062 1518 3104
* 2015 127
s 3106
= 7 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 5
= 252 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
subst 3120 569 747 1518 1518
mp 3075 3105 3121
intro 3122
mp 3078 3091 3123
intro 3124
mp 3081 3090 3125
intro 3126
mp 3084 3089 3127
intro 3128
mp 3087 3088 3129
intro 3130
mp 2955 2956 3131
intro 3132
mp 2835 2836 3133
intro 3134
mp 2741 2742 3135
intro 3136
mp 2665 2670 3137
intro 3138
mp 2668 2669 3139
intro 3140
intro 3141
mp 2594 1518 1518
intro 3143
intro 3144
mp 2596 1518 3145
intro 3146
dne 3147
mp 2594 3142 3148
intro 3149
mp 2593 1518 1518
intro 3151
intro 3152
mp 2596 1518 3153
intro 3154
dne 3155
mp 2593 3150 3156
intro 3157
mp 2597 1518 1518
intro 3159
intro 3160
mp 2599 1518 3161
intro 3162
dne 3163
mp 2597 3158 3164
intro 3165
mp 191 1518 1518
intro 3167
intro 3168
mp 2599 1518 3169
intro 3170
dne 3171
mp 191 3166 3172
intro 3173
mp 2600 1518 1518
intro 3175
intro 3176
mp 2602 1518 3177
intro 3178
dne 3179
mp 2600 3174 3180
intro 3181
mp 2592 1518 1518
intro 3183
intro 3184
mp 2602 1518 3185
intro 3186
dne 3187
mp 2592 3182 3188
intro 3189
= 1298 1908
imp 3191 89
all 3192
imp 3193 89
+ 1913 576
= 127 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
+ 1299 1
= 3203 3049
imp 3204 89
all 3205
imp 3206 89
+ 3054 747
= 569 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
* 1905 252
s 3216
= 169 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 17
= 569 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
= 2708 2492
imp 3231 89
all 3232
imp 3233 89
+ 2497 922
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 2489 3243
imp 3244 89
imp 3245 89
imp 232 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
* 620 780
s 3255
= 722 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 112
= 1274 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
* 957 780
s 3270
= 7 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 5
= 1274 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 3284 994
imp 2895 3285
imp 3269 3286
imp 2873 3287
imp 2008 3288
all 3289
all 3290
all 3291
all 3292
all 3293
* 1329 569
s 3295
= 722 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 112
= 576 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
* 1329 127
s 3310
= 169 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 17
= 252 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
= 3063 2914
imp 3325 89
all 3326
imp 3327 89
+ 2919 780
= 576 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
= 17 780
= 747 0
= 1 780
imp 3339 89
imp 3338 3340
imp 3341 89
imp 3342 89
imp 1472 3343
imp 3344 89
imp 3345 89
imp 3337 3346
imp 3347 89
imp 3120 3348
imp 3336 3349
imp 3324 3350
imp 3309 3351
imp 3294 3352
imp 3254 3353
= 169 2002
imp 3355 89
all 3356
imp 3357 89
imp 3358 1294
all 3359
all 3360
s 1334
* 3362 5
s 3363
= 2629 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 1357
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
imp 3377 89
imp 3361 3378
imp 3379 89
imp 3380 89
imp 232 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
= 722 2985
imp 3390 89
all 3391
imp 3392 89
+ 2990 112
= 1327 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
= 7 3012
imp 3402 89
all 3403
imp 3404 89
+ 3017 5
= 1327 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 994
imp 2781 3414
imp 3401 3415
imp 2769 3416
imp 2117 3417
all 3418
all 3419
all 3420
all 3421
all 3422
* 1536 576
s 3424
= 619 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 127
= 747 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
* 1536 252
s 3439
= 722 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 112
= 569 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
= 169 2792
imp 3454 89
all 3455
imp 3456 89
+ 2797 17
= 747 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
* 2124 252
s 3466
= 7 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 5
= 569 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
= 112 1274
= 1 1274
imp 3482 89
imp 1472 3483
imp 3484 89
imp 3485 89
imp 1471 3486
imp 3487 89
imp 3488 89
imp 3481 3489
imp 3490 89
imp 3480 3491
imp 3465 3492
imp 3453 3493
imp 3438 3494
imp 3423 3495
imp 3389 3496
all 3497
= 169 2111
imp 3499 89
all 3500
imp 3501 89
imp 3502 1294
all 3503
all 3504
+ 3362 1
s 1341
* 3507 5
s 3508
= 3506 3509
imp 3510 89
all 3511
imp 3512 89
* 1 3509
+ 3514 1334
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3513 3520
imp 3521 89
imp 3522 89
imp 3505 3523
imp 3524 89
imp 3525 89
imp 232 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
* 620 1357
s 3535
= 619 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 127
= 1334 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
= 722 2860
imp 3550 89
all 3551
imp 3552 89
+ 2865 112
= 922 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
* 957 1357
s 3562
= 169 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 17
= 1334 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
= 7 2882
imp 3577 89
all 3578
imp 3579 89
+ 2887 5
= 922 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 994
imp 3576 3589
imp 3561 3590
imp 3549 3591
imp 2226 3592
all 3593
all 3594
all 3595
all 3596
all 3597
* 1611 747
s 3599
= 921 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 252
= 780 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
* 1611 569
s 3614
= 722 3615
imp 3616 89
all 3617
imp 3618 89
* 1 3615
+ 3620 112
= 576 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
* 2233 747
s 3629
= 169 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 17
= 780 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
* 2233 569
s 3644
= 7 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 5
= 576 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
= 127 1327
= 1 1327
imp 3660 89
imp 1472 3661
imp 3662 89
imp 3663 89
imp 1471 3664
imp 3665 89
imp 3666 89
imp 3659 3667
imp 3668 89
imp 3658 3669
imp 3643 3670
imp 3628 3671
imp 3613 3672
imp 3598 3673
imp 3534 3674
all 3675
all 3676
= 169 2220
imp 3678 89
all 3679
imp 3680 89
imp 3681 1294
all 3682
all 3683
+ 3507 1
s 2002
* 3686 5
s 3687
= 3685 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 1341
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 89
imp 3684 3702
imp 3703 89
imp 3704 89
imp 232 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 2381 1400
all 3714
all 3715
all 3716
all 3717
all 3718
* 1794 780
s 3720
= 619 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 127
= 1274 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
* 1794 576
s 3735
= 722 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 112
= 747 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
* 2388 780
s 3750
= 169 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 17
= 1274 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
* 2388 576
s 3765
= 7 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 5
= 747 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
= 112 922
= 1 922
imp 3781 89
imp 1472 3782
imp 3783 89
imp 3784 89
imp 1471 3785
imp 3786 89
imp 3787 89
imp 3780 3788
imp 3789 89
imp 3779 3790
imp 3764 3791
imp 3749 3792
imp 3734 3793
imp 3719 3794
imp 3713 3795
all 3796
all 3797
all 3798
= 169 2375
imp 3800 89
all 3801
imp 3802 89
imp 3803 1294
all 3804
all 3805
s 2111
* 3807 5
s 3808
= 1298 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 576
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3806 3823
imp 3824 89
imp 3825 89
imp 232 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
* 620 1341
s 3835
= 619 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 127
= 2002 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
= 722 3536
imp 3850 89
all 3851
imp 3852 89
+ 3541 112
= 1334 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
* 957 1341
s 3862
= 169 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 17
= 2002 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
= 7 3563
imp 3877 89
all 3878
imp 3879 89
+ 3568 5
= 1334 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 994
imp 3876 3889
imp 3861 3890
imp 3849 3891
imp 2524 3892
all 3893
all 3894
all 3895
all 3896
all 3897
* 1893 1274
s 3899
= 619 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 127
= 1327 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
* 1893 747
s 3914
= 722 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 112
= 780 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
* 2531 1274
s 3929
= 169 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 17
= 1327 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
* 2531 747
s 3944
= 7 3945
imp 3946 89
all 3947
imp 3948 89
* 1 3945
+ 3950 5
= 780 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3958 1482
imp 3943 3959
imp 3928 3960
imp 3913 3961
imp 3898 3962
imp 3834 3963
all 3964
all 3965
all 3966
all 3967
* 620 2002
s 3969
= 619 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 127
= 2111 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
= 722 1336
imp 3984 89
all 3985
imp 3986 89
+ 1342 112
= 1341 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
* 957 2002
s 3996
= 169 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 17
= 2111 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
= 7 1368
imp 4011 89
all 4012
imp 4013 89
+ 1373 5
= 1341 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 994
imp 4010 4023
imp 3995 4024
imp 3983 4025
imp 1333 4026
all 4027
all 4028
all 4029
all 4030
all 4031
* 1408 1327
s 4033
= 619 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 127
= 922 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
= 722 1410
imp 4048 89
all 4049
imp 4050 89
+ 1415 112
= 1274 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
* 1439 1327
s 4060
= 169 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 17
= 922 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
= 7 1441
imp 4075 89
all 4076
imp 4077 89
+ 1446 5
= 1274 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 1482
imp 4074 4087
imp 4059 4088
imp 4047 4089
imp 4032 4090
imp 1326 4091
all 4092
all 4093
all 4094
all 4095
all 4096
* 620 2111
s 4098
= 619 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 127
= 2220 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
= 2002 1359
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 1356 4117
imp 4118 89
* 957 2111
s 4120
= 169 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 17
= 2220 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
= 2002 1389
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 1387 4139
imp 4140 89
imp 4141 994
imp 4134 4142
imp 4119 4143
imp 4112 4144
imp 1333 4145
all 4146
all 4147
all 4148
all 4149
all 4150
* 1408 922
s 4152
= 619 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 127
= 1357 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
= 1327 1431
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 1429 4171
imp 4172 89
* 1439 922
s 4174
= 169 4175
imp 4176 89
all 4177
imp 4178 89
* 1 4175
+ 4180 17
= 1357 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
= 1327 1462
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 1460 4193
imp 4194 89
imp 4195 1482
imp 4188 4196
imp 4173 4197
imp 4166 4198
imp 4151 4199
imp 1326 4200
all 4201
all 4202
all 4203
all 4204
all 4205
all 4206
imp 2858 4207
imp 2851 4208
* 620 2220
s 4210
= 619 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 127
= 2375 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
* 957 2220
s 4225
= 169 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 17
= 2375 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 1397
imp 1366 4240
imp 4224 4241
imp 1333 4242
all 4243
all 4244
all 4245
all 4246
all 4247
* 1408 1357
s 4249
= 619 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 127
= 1334 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
* 1439 1357
s 4264
= 169 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 17
= 1334 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 1483
imp 1438 4279
imp 4263 4280
imp 4248 4281
imp 1326 4282
all 4283
all 4284
all 4285
all 4286
all 4287
all 4288
imp 920 4289
imp 2757 4290
all 4291
= 2518 1343
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 1340 4297
imp 4298 89
= 2518 1374
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 1372 4304
imp 4305 89
imp 4306 1397
imp 1366 4307
imp 4299 4308
imp 1333 4309
all 4310
all 4311
all 4312
all 4313
all 4314
= 1341 1416
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 1414 4320
imp 4321 89
= 1341 1447
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 1445 4327
imp 4328 89
imp 4329 1483
imp 1438 4330
imp 4322 4331
imp 4315 4332
imp 1326 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
imp 920 4340
imp 2677 4341
all 4342
all 4343
spec 1499 252 1518
spec 4344 127 4345
spec 4292 112 4346
spec 4209 17 4347
mp 2971 4348 1518
mp 2983 4349 1518
spec 4097 780 4350
spec 3968 747 4351
spec 3799 5 4352
spec 3677 1 4353
spec 3498 576 4354
spec 3354 569 4355
mp 2628 4356 1518
mp 3047 4357 1518
mp 3230 4358 1518
mp 2463 4359 1518
mp 3215 4360 1518
mp 3202 4361 1518
mp 2603 3190 4362
mp 2591 1518 4363
intro 4364
gen 4365
mp 2465 2482 4366
intro 4367
dne 4368
mp 2448 1518 4369
intro 4370
gen 4371
mp 2310 2340 4372
intro 4373
dne 4374
intro 4375
mp 1654 1518 1518
intro 4377
intro 4378
mp 1656 1518 4379
intro 4380
dne 4381
mp 1654 4376 4382
intro 4383
mp 1639 1518 1518
intro 4385
intro 4386
mp 1656 1518 4387
intro 4388
dne 4389
mp 1639 4384 4390
intro 4391
mp 1657 1518 1518
intro 4393
intro 4394
mp 1659 1518 4395
intro 4396
dne 4397
mp 1657 4392 4398
intro 4399
mp 1621 1518 1518
intro 4401
intro 4402
mp 1659 1518 4403
intro 4404
dne 4405
mp 1621 4400 4406
intro 4407
mp 1660 1518 1518
intro 4409
intro 4410
mp 1662 1518 4411
intro 4412
dne 4413
mp 1660 4408 4414
intro 4415
mp 920 1518 1518
intro 4417
intro 4418
mp 1662 1518 4419
intro 4420
dne 4421
mp 920 4416 4422
intro 4423
mp 1663 1518 1518
intro 4425
intro 4426
mp 1665 1518 4427
intro 4428
dne 4429
mp 1663 4424 4430
intro 4431
mp 908 1518 1518
intro 4433
intro 4434
mp 1665 1518 4435
intro 4436
dne 4437
mp 908 4432 4438
intro 4439
mp 1666 4440 1518
mp 2293 1518 4441
intro 4442
gen 4443
mp 1668 1518 4444
intro 4445
dne 4446
mp 2184 1518 4447
intro 4448
gen 4449
mp 1671 1518 4450
intro 4451
dne 4452
mp 2075 1518 4453
intro 4454
gen 4455
mp 1674 1518 4456
intro 4457
dne 4458
mp 1966 1518 4459
intro 4460
gen 4461
mp 1677 1518 4462
intro 4463
dne 4464
mp 1867 1518 4465
intro 4466
gen 4467
mp 1680 1518 4468
intro 4469
dne 4470
mp 1761 1518 4471
intro 4472
gen 4473
mp 1683 1686 4474
intro 4475
dne 4476
mp 1609 1518 4477
intro 4478
gen 4479
mp 1516 1520 4480
intro 4481
dne 4482
gen 4483
intro 4484
= 169 2083
imp 4486 89
all 4487
imp 4488 89
imp 4489 1294
all 4490
all 4491
s 1299
* 4493 5
s 4494
= 1298 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 576
= 17 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
imp 4508 89
imp 4492 4509
imp 4510 89
imp 4511 89
imp 232 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
* 216 2192
s 4521
= 921 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 1400
all 4527
all 4528
all 4529
all 4530
all 4531
* 216 846
s 4533
* 4534 780
s 4535
= 619 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 127
= 1274 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
* 4534 576
s 4550
= 722 4551
imp 4552 89
all 4553
imp 4554 89
* 1 4551
+ 4556 112
= 747 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4555 4562
imp 4563 89
s 4534
* 4565 780
s 4566
= 169 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 17
= 1274 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
* 4565 576
s 4581
= 7 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 5
= 747 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 1482
imp 4580 4596
imp 4564 4597
imp 4549 4598
imp 4532 4599
imp 4520 4600
all 4601
all 4602
all 4603
all 4604
all 4605
imp 1493 4606
all 4607
imp 236 1294
all 4609
all 4610
= 1298 219
imp 4612 89
all 4613
imp 4614 89
+ 224 576
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 89
imp 4611 4624
imp 4625 89
imp 4626 89
imp 232 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
* 216 0
s 4636
= 921 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 3592
all 4642
all 4643
all 4644
all 4645
all 4646
* 4637 747
s 4648
= 619 4649
imp 4650 89
all 4651
imp 4652 89
* 1 4649
+ 4654 127
= 780 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
* 4637 569
s 4663
= 722 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 112
= 576 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
s 4637
* 4678 747
s 4679
= 169 4680
imp 4681 89
all 4682
imp 4683 89
* 1 4680
+ 4685 17
= 780 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
* 4678 569
s 4694
= 7 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 5
= 576 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
imp 4708 1482
imp 4693 4709
imp 4677 4710
imp 4662 4711
imp 4647 4712
imp 4635 4713
all 4714
all 4715
all 4716
all 4717
all 4718
ind 1493
= 112 51
= 127 51
= 127 1
= 1 252
refl 127
law 4725
subst 4724 127 51 1518 4726
subst 4723 51 127 4727 1518
mp 1470 1518 4728
mp 1471 1518 1518
= 17 1
* 988 112
= 4732 1
* 988 0
= 4734 1
+ 51 51
+ 51 4736
* 4737 0
mul0 4737
law 4739
* 1 0
= 4734 4741
= 988 1
+ 4736 51
+ 4736 1
+ 51 289
= 4745 4746
+ 51 5
+ 4748 1
+ 51 8
= 4749 4750
all 4751
spec 23 51 1518
spec 4752 51 4753
spec 4747 51 4754
s 4736
= 1 4744
= 4744 1
+ 4736 0
s 4759
= 4760 193
add0 4736
law 4762
refl 4760
law 4764
subst 4761 4759 4736 4763 4765
addS 4736 0
law 4767
subst 4758 4760 4756 4766 4768
refl 4744
law 4770
subst 4757 4744 4756 4769 4771
= 988 193
= 1 4736
= 4736 1
+ 51 0
s 4776
= 4777 193
add0 51
law 4779
refl 4777
law 4781
subst 4778 4776 51 4780 4782
addS 51 0
law 4784
subst 4775 4777 216 4783 4785
refl 4736
law 4787
subst 4774 4736 216 4786 4788
refl 988
law 4790
subst 4773 216 4736 4789 4791
subst 4743 4756 4744 4772 4792
subst 4743 4744 4737 4755 4793
refl 4734
law 4795
subst 4742 988 4737 4794 4796
subst 4735 4738 0 4740 4797
* 988 1
= 4732 4799
refl 989
law 4801
subst 4800 17 0 1518 4802
subst 4733 4734 0 4798 4803
subst 4731 989 0 4804 1518
mp 1472 1518 4805
subst 104 112 127 4728 1518
mp 1473 4806 4807
intro 4808
mp 1476 4730 4809
intro 4810
mp 1479 4729 4811
intro 4812
intro 4813
mp 991 1518 1518
intro 4815
intro 4816
mp 993 1518 4817
intro 4818
dne 4819
mp 991 4814 4820
intro 4821
mp 990 1518 1518
intro 4823
intro 4824
mp 993 1518 4825
intro 4826
dne 4827
mp 990 4822 4828
intro 4829
= 7 1408
imp 4831 89
all 4832
imp 4833 89
* 1 1408
+ 4835 5
= 576 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
= 169 1623
imp 4844 89
all 4845
imp 4846 89
* 1 1623
+ 4848 17
= 780 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
= 722 2838
imp 4857 89
all 4858
imp 4859 89
+ 2843 112
= 576 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
* 51 747
s 4869
= 619 4870
imp 4871 89
all 4872
imp 4873 89
* 1 4870
+ 4875 127
= 780 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4874 4881
imp 4882 89
= 289 4637
imp 4884 89
all 4885
imp 4886 89
* 51 780
s 4888
= 921 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 252
= 1274 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
= 619 2744
imp 4903 89
all 4904
imp 4905 89
+ 2749 127
= 747 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4906 4912
imp 4913 89
= 722 1806
imp 4915 89
all 4916
imp 4917 89
* 1 1806
+ 4919 112
= 1274 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
= 7 1548
imp 4928 89
all 4929
imp 4930 89
* 1 1548
+ 4932 5
= 747 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4931 4938
imp 4939 89
= 17 4732
imp 4941 1474
imp 4942 89
imp 4940 4943
imp 4927 4944
imp 4914 4945
imp 4902 4946
imp 4887 4947
* 51 1274
s 4949
= 1005 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 569
= 1327 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
= 921 4870
imp 4964 89
all 4965
imp 4966 89
+ 4875 252
= 780 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
= 169 1905
imp 4976 89
all 4977
imp 4978 89
* 1 1905
+ 4980 17
= 1327 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
= 7 1623
imp 4989 89
all 4990
imp 4991 89
+ 4848 5
= 780 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
* 988 127
= 5 5001
imp 4724 89
imp 5002 5003
imp 5004 89
imp 5000 5005
imp 4988 5006
imp 4975 5007
imp 4963 5008
imp 4887 5009
all 5010
* 51 1327
s 5012
= 1298 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 576
= 922 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
= 722 4889
imp 5027 89
all 5028
imp 5029 89
+ 4894 112
= 1274 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
= 169 1329
imp 5039 89
all 5040
imp 5041 89
* 1 1329
+ 5043 17
= 922 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 7 1806
imp 5052 89
all 5053
imp 5054 89
+ 4919 5
= 1274 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
= 1 569
imp 5064 89
imp 990 5065
imp 5066 89
imp 5063 5067
imp 5051 5068
imp 5038 5069
imp 5026 5070
imp 4887 5071
all 5072
all 5073
* 51 922
s 5075
= 619 5076
imp 5077 89
all 5078
imp 5079 89
* 1 5076
+ 5081 127
= 1357 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5080 5087
imp 5088 89
= 722 4950
imp 5090 89
all 5091
imp 5092 89
+ 4955 112
= 1327 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
= 169 1536
imp 5102 89
all 5103
imp 5104 89
* 1 1536
+ 5106 17
= 1357 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
= 7 1905
imp 5115 89
all 5116
imp 5117 89
+ 4980 5
= 1327 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 994
imp 5114 5127
imp 5101 5128
imp 5089 5129
imp 4887 5130
all 5131
all 5132
all 5133
spec 4646 0 1518
spec 5134 112 5135
spec 5074 17 5136
spec 5011 5 5137
spec 4948 1 5138
= 1 4637
= 4637 193
= 4636 1
* 4736 0
mul0 4736
law 5144
= 4636 4741
refl 4636
law 5147
subst 5146 216 4736 4789 5148
subst 5142 5143 0 5145 5149
refl 4637
law 5151
subst 5141 4636 0 5150 5152
subst 5140 4637 51 5153 5152
spec 92 51 1518
subst 302 51 4637 5154 5155
mp 4887 5139 5156
* 6 780
s 5158
= 921 5159
imp 5160 89
all 5161
imp 5162 89
* 1 5159
+ 5164 252
= 1274 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5163 5170
imp 5171 89
subst 5172 4636 0 5150 1518
mp 4883 5157 5173
* 6 576
s 5175
= 619 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 127
= 747 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
subst 5189 4636 0 5150 1518
mp 4868 5174 5190
= 722 5159
imp 5192 89
all 5193
imp 5194 89
+ 5164 112
= 1274 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
subst 5203 4637 51 5153 1518
mp 4856 5191 5204
= 169 5176
imp 5206 89
all 5207
imp 5208 89
+ 5181 17
= 747 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
subst 5217 4637 51 5153 1518
mp 4843 5205 5218
mp 994 4830 5219
intro 5220
imp 4611 1172
imp 5222 89
imp 5223 89
imp 232 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 1184
spec 1186 988 1518
spec 5233 127 5234
mp 4635 5235 1518
mp 4722 5221 5236
intro 5237
= 289 2838
imp 5239 89
all 5240
imp 5241 89
+ 2843 0
= 576 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
= 7 2744
imp 5251 89
all 5252
imp 5253 89
+ 2749 5
= 747 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
= 112 1
imp 5262 5263
imp 4914 5264
= 169 4870
imp 5266 89
all 5267
imp 5268 89
+ 4875 17
= 780 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
= 7 4870
imp 5278 89
all 5279
imp 5280 89
+ 4875 5
= 780 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 104
imp 5277 5290
all 5291
* 356 780
s 5293
= 169 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 17
= 1274 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 7 5294
imp 5308 89
all 5309
imp 5310 89
+ 5299 5
= 1274 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 104
imp 5307 5320
all 5321
all 5322
= 1327 519
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 517 5328
imp 5329 89
= 1327 674
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 673 5335
imp 5336 89
imp 5337 104
imp 5330 5338
all 5339
all 5340
all 5341
spec 687 569 1518
spec 5342 252 5343
spec 5323 0 5344
spec 5292 17 5345
spec 5265 0 5346
mp 4868 5347 5190
mp 5250 5348 1518
mp 1471 5238 5349
intro 5350
= 217 4870
imp 5352 89
all 5353
imp 5354 89
+ 4875 51
= 780 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
= 7 4889
imp 5364 89
all 5365
imp 5366 89
+ 4894 5
= 1274 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 4723
imp 4902 5376
= 169 4950
imp 5378 89
all 5379
imp 5380 89
+ 4955 17
= 1327 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
= 7 4950
imp 5390 89
all 5391
imp 5392 89
+ 4955 5
= 1327 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 104
imp 5389 5402
all 5403
* 356 1327
s 5405
= 169 5406
imp 5407 89
all 5408
imp 5409 89
* 1 5406
+ 5411 17
= 922 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5410 5417
imp 5418 89
= 7 5406
imp 5420 89
all 5421
imp 5422 89
+ 5411 5
= 922 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 104
imp 5419 5432
all 5433
all 5434
= 1357 519
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 517 5440
imp 5441 89
= 1357 674
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 673 5447
imp 5448 89
imp 5449 104
imp 5442 5450
all 5451
all 5452
all 5453
spec 687 747 1518
spec 5454 576 5455
spec 5435 0 5456
spec 5404 112 5457
spec 5377 51 5458
mp 4883 5459 5173
mp 5363 5460 1518
mp 4721 5351 5461
intro 5462
intro 5463
intro 5464
intro 5465
intro 5466
intro 5467
gen 5468
gen 5469
gen 5470
gen 5471
gen 5472
mp 4719 4720 5473
* 1 988
= 252 5475
imp 5476 89
imp 2001 5477
imp 5478 89
imp 5479 89
all 5480
= 169 2192
imp 5482 89
all 5483
imp 5484 89
imp 5485 1294
all 5486
all 5487
s 1974
* 5489 5
s 5490
= 722 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 112
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
imp 5504 89
imp 5488 5505
imp 5506 89
imp 5507 89
imp 232 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 5 5475
imp 5517 89
imp 2110 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5516 5523
imp 850 1294
all 5525
all 5526
imp 5527 1200
imp 5528 89
imp 5529 89
imp 232 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 1534 5518
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5538 5543
all 5544
spec 1272 988 1518
spec 5545 252 5546
spec 5524 127 5547
mp 4520 5548 1518
= 127 252
= 112 0
= 5 252
imp 5552 89
imp 1471 5553
imp 5554 89
imp 5555 89
imp 5551 5556
imp 5557 89
imp 5558 89
imp 5550 5559
imp 5560 89
* 1623 1327
s 5562
= 7 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 5
= 922 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
imp 5576 89
all 5577
* 168 922
s 5579
= 7 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 5
= 1357 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 1334 244
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 242 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
all 5606
spec 393 1274 1518
spec 5607 780 5608
spec 5596 1407 5609
= 252 569
= 127 0
= 17 569
imp 5613 89
imp 5551 5614
imp 5615 89
imp 5616 89
imp 5612 5617
imp 5618 89
imp 5619 89
imp 5611 5620
imp 5621 89
* 1806 1274
s 5623
= 7 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 5
= 1327 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
imp 5637 89
all 5638
* 168 1327
s 5640
= 7 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 5
= 922 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 1357 244
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 242 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
all 5667
spec 393 780 1518
spec 5668 747 5669
spec 5657 1547 5670
= 569 576
= 252 0
= 112 576
imp 5674 89
imp 5612 5675
imp 5676 89
imp 5677 89
imp 5673 5678
imp 5679 89
imp 5680 89
imp 5672 5681
imp 5682 89
* 1906 1357
s 5684
= 7 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 5
= 1334 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5698 89
all 5699
* 168 1334
s 5701
= 7 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 5
= 1341 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
= 2002 244
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 242 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
all 5728
spec 393 922 1518
spec 5729 1327 5730
spec 5718 1623 5731
= 576 747
= 569 0
= 127 747
imp 5735 89
imp 5673 5736
imp 5737 89
imp 5738 89
imp 5734 5739
imp 5740 89
imp 5741 89
imp 5733 5742
imp 5743 89
* 2015 922
s 5745
= 7 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 5
= 1357 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
imp 5759 89
all 5760
* 168 1357
s 5762
= 7 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 5
= 1334 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
= 1341 244
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 242 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
all 5789
spec 393 1327 1518
spec 5790 1274 5791
spec 5779 1806 5792
= 747 780
= 252 780
imp 5795 89
imp 5734 5796
imp 5797 89
imp 5798 89
imp 2593 5799
imp 5800 89
imp 5801 89
imp 5794 5802
imp 5803 89
= 747 4799
= 576 5
imp 5806 89
imp 5805 5807
imp 5808 89
* 988 576
= 569 5810
= 252 747
imp 5812 89
imp 5811 5813
imp 5814 89
= 780 1
* 988 5
= 5817 1
= 1072 1
* 127 988
refl 780
law 5821
subst 3482 780 5820 1518 5822
+ 127 127
+ 127 5824
* 252 988
= 1 5826
= 5826 1
* 127 4737
* 252 4737
= 5830 1
* 127 51
* 127 4736
+ 5832 5833
* 252 51
* 252 4736
+ 5835 5836
= 5837 1
+ 127 5833
+ 252 5836
+ 252 1
= 5840 5841
= 5836 1
+ 5832 5832
+ 5835 5835
= 5845 1
+ 127 5832
+ 252 5835
= 5848 5841
spec 53 127 1518
refl 5847
law 5851
subst 5849 5832 127 5850 5852
+ 1 5835
= 5845 5854
refl 5844
law 5856
subst 5855 5832 127 5850 5857
subst 5846 5847 5824 5853 5858
* 252 289
* 252 1
+ 5835 5861
= 5860 5862
* 569 8
* 569 5
* 569 1
+ 5865 5866
= 5864 5867
all 5868
spec 74 127 1518
spec 5869 51 5870
spec 5863 51 5871
subst 5843 5844 5824 5859 5872
refl 5839
law 5874
subst 5842 5833 5824 5873 5875
+ 1 5836
= 5837 5877
refl 5834
law 5879
subst 5878 5832 127 5850 5880
subst 5838 5839 5825 5876 5881
spec 5863 4736 5871
subst 5831 5834 5825 5882 5883
= 5826 5861
refl 5820
law 5886
subst 5885 988 4737 4794 5887
subst 5828 5829 5825 5884 5888
subst 5827 5820 5825 5889 5887
* 4737 127
* 4737 252
= 5892 1
* 51 127
* 4736 127
+ 5894 5895
* 4736 252
+ 2957 5897
= 5898 1
+ 127 5895
+ 252 5897
= 5901 5841
= 5897 1
+ 5894 5894
+ 2957 2957
= 5905 1
+ 127 5894
+ 252 2957
= 5908 5841
spec 56 127 1518
refl 5907
law 5911
subst 5909 5894 127 5910 5912
+ 1 2957
= 5905 5914
refl 5904
law 5916
subst 5915 5894 127 5910 5917
subst 5906 5907 5824 5913 5918
* 4736 1
+ 55 55
= 5920 5921
* 4748 1
+ 55 59
= 5923 5924
all 5925
spec 80 51 1518
spec 5926 51 5927
spec 5922 127 5928
subst 5903 5904 5824 5919 5929
refl 5900
law 5931
subst 5902 5895 5824 5930 5932
+ 1 5897
= 5898 5934
refl 5896
law 5936
subst 5935 5894 127 5910 5937
subst 5899 5900 5825 5933 5938
* 4737 1
+ 55 5920
= 5940 5941
spec 5926 4736 5927
spec 5942 127 5943
subst 5893 5896 5825 5939 5944
* 1 252
= 1072 5946
refl 5001
law 5948
subst 5947 988 4737 4794 5949
subst 5819 5891 5825 5945 5950
subst 5819 5825 5820 5890 5951
subst 5819 5820 780 5823 5952
= 5817 4799
refl 4799
law 5955
subst 5954 1 127 1518 5956
subst 5818 5001 780 5953 5957
subst 5816 4799 780 5958 1518
mp 5794 1518 5959
= 747 1
subst 5961 5 0 1518 1518
mp 2593 1518 5962
= 576 1
* 988 747
= 5965 1
= 5965 4799
refl 5810
law 5968
subst 5967 576 0 5962 5969
subst 5966 4734 0 4798 5970
subst 5964 5810 0 5971 1518
mp 5734 1518 5972
= 569 1
subst 5974 747 780 5959 1518
mp 5795 5973 5975
intro 5976
mp 5798 5963 5977
intro 5978
mp 5801 5960 5979
intro 5980
intro 5981
mp 5812 1518 1518
intro 5983
intro 5984
mp 5814 1518 5985
intro 5986
dne 5987
mp 5812 5982 5988
intro 5989
mp 5811 1518 1518
intro 5991
intro 5992
mp 5814 1518 5993
intro 5994
dne 5995
mp 5811 5990 5996
intro 5997
s 4522
* 5999 922
s 6000
= 1005 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 569
= 1357 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
* 5999 1334
s 6015
= 1298 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 576
= 1341 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
* 4522 922
s 6030
= 3203 6031
imp 6032 89
all 6033
imp 6034 89
* 1 6031
+ 6036 747
= 1357 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6035 6042
imp 6043 89
* 4522 1334
s 6045
= 3063 6046
imp 6047 89
all 6048
imp 6049 89
* 1 6046
+ 6051 780
= 1341 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6050 6057
imp 6058 89
+ 4522 1
= 6060 4522
imp 6061 89
all 6062
imp 6063 89
* 216 1061
s 6065
+ 6066 1
= 6067 6066
imp 6068 89
all 6069
imp 6070 89
* 6066 1341
s 6072
= 2928 6073
imp 6074 89
all 6075
imp 6076 89
* 1 6073
+ 6078 1274
= 2002 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6077 6084
imp 6085 89
* 6066 1357
s 6087
= 3063 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 780
= 1334 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
s 6066
* 6102 1341
s 6103
= 3203 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 747
= 2002 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
* 6102 1357
s 6118
= 7 6119
imp 6120 89
all 6121
imp 6122 89
* 1 6119
+ 6124 5
= 1334 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6123 6130
imp 6131 89
= 576 5965
imp 6133 3340
imp 6134 89
imp 6132 6135
imp 6117 6136
imp 6101 6137
imp 6086 6138
imp 6071 6139
* 216 2490
s 6141
+ 6142 1
= 6143 6142
imp 6144 89
all 6145
imp 6146 89
* 6142 2002
s 6148
= 2604 6149
imp 6150 89
all 6151
imp 6152 89
* 1 6149
+ 6154 1327
= 2111 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6153 6160
imp 6161 89
* 6142 1334
s 6163
= 2928 6164
imp 6165 89
all 6166
imp 6167 89
* 1 6164
+ 6169 1274
= 1341 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
s 6142
* 6178 2002
s 6179
= 169 6180
imp 6181 89
all 6182
imp 6183 89
* 1 6180
+ 6185 17
= 2111 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6184 6191
imp 6192 89
* 6178 1334
s 6194
= 7 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 5
= 1341 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
* 988 780
= 5 6209
imp 6210 3483
imp 6211 89
imp 6208 6212
imp 6193 6213
imp 6177 6214
imp 6162 6215
imp 6147 6216
all 6217
* 216 3362
s 6219
+ 6220 1
= 6221 6220
imp 6222 89
all 6223
imp 6224 89
* 6220 2111
s 6226
= 2708 6227
imp 6228 89
all 6229
imp 6230 89
* 1 6227
+ 6232 922
= 2220 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6231 6238
imp 6239 89
* 6220 1341
s 6241
= 722 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 112
= 2002 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
s 6220
* 6256 2111
s 6257
= 169 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 17
= 2220 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
* 6256 1341
s 6272
= 7 6273
imp 6274 89
all 6275
imp 6276 89
* 1 6273
+ 6278 5
= 2002 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
imp 990 3661
imp 6287 89
imp 6286 6288
imp 6271 6289
imp 6255 6290
imp 6240 6291
imp 6225 6292
all 6293
all 6294
* 216 3507
s 6296
+ 6297 1
= 6298 6297
imp 6299 89
all 6300
imp 6301 89
* 6297 2220
s 6303
= 619 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 127
= 2375 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
* 6297 2002
s 6318
= 722 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 112
= 2111 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
s 6297
* 6333 2220
s 6334
= 169 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 17
= 2375 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
* 6333 2002
s 6349
= 7 6350
imp 6351 89
all 6352
imp 6353 89
* 1 6350
+ 6355 5
= 2111 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6354 6361
imp 6362 89
imp 6363 994
imp 6348 6364
imp 6332 6365
imp 6317 6366
imp 6302 6367
all 6368
all 6369
all 6370
* 216 3686
s 6372
= 921 6373
imp 6374 89
all 6375
imp 6376 89
* 620 2375
s 6378
= 619 6379
imp 6380 89
all 6381
imp 6382 89
* 1 6379
+ 6384 127
= 2518 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6383 6390
imp 6391 89
= 722 4099
imp 6393 89
all 6394
imp 6395 89
+ 4104 112
= 2220 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
* 957 2375
s 6405
= 169 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 17
= 2518 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
= 7 4121
imp 6420 89
all 6421
imp 6422 89
+ 4126 5
= 2220 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6431 994
imp 6419 6432
imp 6404 6433
imp 6392 6434
imp 6377 6435
all 6436
all 6437
all 6438
all 6439
* 216 2083
spec 6440 6441 1518
spec 6371 747 6442
spec 6295 576 6443
spec 6218 569 6444
spec 6140 252 6445
s 6441
+ 6447 0
= 6448 6447
spec 6062 0 1518
+ 4522 0
= 6451 1
+ 1274 1274
+ 51 6453
+ 51 6454
+ 51 6455
= 1 4522
= 4522 1
+ 6455 51
+ 1327 1327
+ 51 6460
+ 51 6461
+ 6462 51
= 6463 1
+ 6454 51
+ 51 6465
+ 6461 51
+ 51 6467
= 6468 289
= 6467 1
+ 6453 51
+ 51 6471
+ 6460 51
+ 51 6473
= 6474 289
= 6473 1
+ 51 1274
+ 1274 6477
+ 1327 289
+ 1327 1
+ 51 6480
= 6479 6481
+ 922 8
+ 922 1
+ 5 6484
= 6483 6485
all 6486
spec 34 1274 1518
spec 6487 51 6488
spec 6482 1274 6489
+ 1274 51
+ 1274 6491
+ 1327 51
+ 1327 6493
= 6494 6480
+ 1 1327
= 6480 6496
spec 15 1274 1518
spec 6497 51 6498
refl 6492
law 6500
subst 6495 6491 6477 6499 6501
+ 6460 1
+ 1327 6480
= 6503 6504
+ 922 5
+ 6506 1
= 6507 6483
all 6508
spec 23 1274 1518
spec 6509 1274 6510
spec 6505 51 6511
subst 6476 6492 6478 6502 6512
subst 6476 6478 6454 6490 6513
refl 6472
law 6515
subst 6475 6471 6454 6514 6516
+ 6461 1
+ 51 6503
= 6518 6519
spec 4752 6453 4753
spec 6520 51 6521
subst 6470 6472 6455 6517 6522
refl 6466
law 6524
subst 6469 6465 6455 6523 6525
+ 6462 1
+ 51 6518
= 6527 6528
spec 4752 6454 4753
spec 6529 51 6530
subst 6464 6466 6456 6526 6531
s 6455
= 1 6463
+ 6455 0
s 6535
+ 6462 0
s 6537
= 6538 193
add0 6455
law 6540
refl 6536
law 6542
subst 6539 6535 6455 6541 6543
addS 6455 0
law 6545
subst 6464 6536 6533 6544 6546
refl 6459
law 6548
subst 6534 6459 6533 6547 6549
= 4522 193
= 4521 1
* 4736 6477
+ 51 1327
* 4736 6554
= 6555 1
+ 6477 6477
+ 6554 6554
= 6558 1
+ 51 6478
+ 1327 6554
+ 51 6561
= 6562 289
refl 6560
law 6564
subst 6563 6478 6454 6490 6565
+ 6554 1
= 6567 6481
spec 4752 1274 4753
spec 6568 6477 6569
subst 6559 6560 6455 6566 6570
* 51 6477
+ 6572 6572
* 51 6554
+ 6574 6574
= 6575 1
+ 6477 6572
+ 6554 6574
= 6578 6567
= 6574 1
* 51 51
+ 6581 4949
+ 6581 5012
= 6583 1
+ 51 4949
+ 51 5012
= 6586 289
spec 56 1274 1518
refl 6585
law 6589
subst 6587 4949 1274 6588 6590
+ 1 5012
= 6583 6592
spec 56 51 1518
refl 6582
law 6595
subst 6593 6581 51 6594 6596
subst 6584 6585 6477 6591 6597
* 51 289
+ 6581 55
= 6599 6600
* 51 8
+ 218 55
= 6602 6603
all 6604
spec 74 51 1518
spec 6605 51 6606
spec 6601 1274 6607
subst 6580 6582 6477 6598 6608
refl 6577
law 6610
subst 6579 6572 6477 6609 6611
+ 1 6574
= 6575 6613
refl 6573
law 6615
subst 6614 6572 6477 6609 6616
subst 6576 6577 6557 6612 6617
spec 5922 6477 5928
subst 6556 6573 6557 6618 6619
subst 6556 6557 6455 6571 6620
* 4736 2083
* 4736 2192
= 6623 5920
= 2192 1
= 1 6493
= 6493 1
+ 1274 0
s 6628
+ 1327 0
s 6630
= 6631 193
add0 1274
law 6633
refl 6629
law 6635
subst 6632 6628 1274 6634 6636
addS 1274 0
law 6638
subst 6627 6629 2083 6637 6639
refl 6491
law 6641
subst 6626 6491 2083 6640 6642
subst 6625 6491 6477 6499 6643
refl 6622
law 6645
subst 6624 2083 6477 6644 6646
* 1 2192
= 4521 6648
refl 6441
law 6650
subst 6649 216 4736 4789 6651
subst 6552 6622 6553 6647 6652
subst 6552 6553 6455 6621 6653
refl 6447
law 6655
subst 6551 6441 6455 6654 6656
subst 6458 6533 6459 6550 6657
subst 6458 6459 6456 6532 6658
subst 6457 6447 6456 6659 6656
+ 6456 0
add0 6456
law 6662
+ 1 0
= 6451 6664
refl 6448
law 6666
subst 6665 6447 6456 6659 6667
subst 6452 6661 6456 6663 6668
subst 6452 6456 6447 6660 6669
mp 6449 6450 6670
intro 6671
mp 6064 6446 6672
mp 6059 6673 1518
mp 6044 6674 1518
mp 6029 6675 1518
mp 6014 6676 1518
mp 5815 5998 6677
intro 6678
mp 5806 1518 1518
intro 6680
intro 6681
mp 5808 1518 6682
intro 6683
dne 6684
mp 5806 6679 6685
intro 6686
mp 5805 1518 1518
intro 6688
intro 6689
mp 5808 1518 6690
intro 6691
dne 6692
mp 5805 6687 6693
intro 6694
s 2015
* 6696 922
s 6697
= 3203 6698
imp 6699 89
all 6700
imp 6701 89
* 1 6698
+ 6703 747
= 1357 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
* 6696 1334
s 6712
= 3063 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 780
= 1341 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
* 2015 1334
s 6727
= 169 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 17
= 1341 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
+ 2015 1
= 6742 4522
imp 6743 89
all 6744
imp 6745 89
+ 2124 1
= 6747 6066
imp 6748 89
all 6749
imp 6750 89
* 2124 1341
s 6752
= 722 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 112
= 2002 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
* 2124 1357
s 6767
= 169 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 17
= 1334 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
s 2124
* 6782 1341
s 6783
= 2928 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 1274
= 2002 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
* 6782 1357
s 6798
= 7 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 5
= 1334 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
= 780 5817
= 1 17
imp 6814 89
imp 6813 6815
imp 6816 89
imp 6812 6817
imp 6797 6818
imp 6781 6819
imp 6766 6820
imp 6751 6821
+ 2233 1
= 6823 6142
imp 6824 89
all 6825
imp 6826 89
* 2233 2002
s 6828
= 619 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 127
= 2111 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
* 2233 1334
s 6843
= 722 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 112
= 1341 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
s 2233
* 6858 2002
s 6859
= 169 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 17
= 2111 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
* 6858 1334
s 6874
= 7 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 5
= 1341 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
imp 6888 994
imp 6873 6889
imp 6857 6890
imp 6842 6891
imp 6827 6892
all 6893
+ 2388 1
= 6895 6220
imp 6896 89
all 6897
imp 6898 89
* 2388 2111
s 6900
= 921 6901
imp 6902 89
all 6903
imp 6904 89
* 1 6901
+ 6906 252
= 2220 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6905 6912
imp 6913 89
* 2388 1341
s 6915
= 722 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 112
= 2002 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
s 2388
* 6930 2111
s 6931
= 169 6932
imp 6933 89
all 6934
imp 6935 89
* 1 6932
+ 6937 17
= 2220 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6936 6943
imp 6944 89
* 6930 1341
s 6946
= 7 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 5
= 2002 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
imp 990 1474
imp 6961 89
imp 6960 6962
imp 6945 6963
imp 6929 6964
imp 6914 6965
imp 6899 6966
all 6967
all 6968
+ 2531 1
= 6970 6297
imp 6971 89
all 6972
imp 6973 89
* 2531 2220
s 6975
= 619 6976
imp 6977 89
all 6978
imp 6979 89
* 1 6976
+ 6981 127
= 2375 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6980 6987
imp 6988 89
* 2531 2002
s 6990
= 722 6991
imp 6992 89
all 6993
imp 6994 89
* 1 6991
+ 6996 112
= 2111 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6995 7002
imp 7003 89
s 2531
* 7005 2220
s 7006
= 169 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 17
= 2375 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
* 7005 2002
s 7021
= 7 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 5
= 2111 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
imp 7035 994
imp 7020 7036
imp 7004 7037
imp 6989 7038
imp 6974 7039
all 7040
all 7041
all 7042
spec 6440 1905 1518
spec 7043 5 7044
spec 6969 1 7045
spec 6894 747 7046
spec 6822 576 7047
+ 1906 51
= 7049 6447
spec 6744 51 1518
+ 2015 51
= 7052 1
+ 1 51
= 7052 7054
= 2015 1
s 6454
= 1 6467
+ 6454 0
s 7059
+ 6461 0
s 7061
= 7062 193
add0 6454
law 7064
refl 7060
law 7066
subst 7063 7059 6454 7065 7067
addS 6454 0
law 7069
subst 6470 7060 7057 7068 7070
refl 6465
law 7072
subst 7058 6465 7057 7071 7073
= 2015 193
= 1329 1
s 6453
= 1 6473
+ 6453 0
s 7079
+ 6460 0
s 7081
= 7082 193
add0 6453
law 7084
refl 7080
law 7086
subst 7083 7079 6453 7085 7087
addS 6453 0
law 7089
subst 6476 7080 7077 7088 7090
refl 6471
law 7092
subst 7078 6471 7077 7091 7093
= 1329 193
= 1328 1
* 4736 1274
* 4736 1327
= 7098 1
+ 4949 4949
+ 5012 5012
= 7101 1
+ 1274 4949
+ 1327 5012
= 7104 6480
refl 7103
law 7106
subst 7105 4949 1274 6588 7107
= 7101 6592
refl 7100
law 7110
subst 7109 4949 1274 6588 7111
subst 7102 7103 6453 7108 7112
spec 5922 1274 5928
subst 7099 7100 6453 7113 7114
* 1 1327
= 1328 7116
refl 1904
law 7118
subst 7117 216 4736 4789 7119
subst 7096 7097 6453 7115 7120
refl 1905
law 7122
subst 7095 1904 6453 7121 7123
subst 7076 7077 6471 7094 7124
subst 7076 6471 6454 6514 7125
refl 1906
law 7127
subst 7075 1905 6454 7126 7128
subst 7056 7057 6465 7074 7129
subst 7056 6465 6455 6523 7130
refl 7049
law 7132
subst 7055 1906 6455 7131 7133
subst 7053 6459 6456 6532 7134
subst 7053 6456 6447 6660 7135
mp 7050 7051 7136
intro 7137
mp 6746 7048 7138
mp 6741 7139 1518
mp 5759 7140 1518
* 6 1341
s 7142
= 2928 7143
imp 7144 89
all 7145
imp 7146 89
* 1 7143
+ 7148 1274
= 2002 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7147 7154
imp 7155 89
= 1 2015
subst 7157 1906 6455 7131 7128
subst 6552 6455 1906 7158 6654
subst 7156 6441 1906 7159 1518
mp 6726 7141 7160
* 6 1357
s 7162
= 3063 7163
imp 7164 89
all 7165
imp 7166 89
* 1 7163
+ 7168 780
= 1334 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7167 7174
imp 7175 89
subst 7176 6441 1906 7159 1518
mp 6711 7161 7177
mp 5809 6695 7178
intro 7179
mp 1473 1518 1518
intro 7181
intro 7182
mp 1475 1518 7183
intro 7184
dne 7185
mp 1473 7180 7186
intro 7187
mp 1472 1518 1518
intro 7189
intro 7190
mp 1475 1518 7191
intro 7192
dne 7193
mp 1472 7188 7194
intro 7195
mp 1476 1518 1518
intro 7197
intro 7198
mp 1478 1518 7199
intro 7200
dne 7201
mp 1476 7196 7202
intro 7203
intro 4730
intro 7205
mp 1478 1518 7206
intro 7207
dne 7208
mp 1471 7204 7209
intro 7210
mp 1479 1518 1518
intro 7212
intro 7213
mp 1481 1518 7214
intro 7215
dne 7216
mp 1479 7211 7217
intro 7218
mp 1470 1518 1518
intro 7220
intro 7221
mp 1481 1518 7222
intro 7223
dne 7224
mp 1470 7219 7225
intro 7226
* 1329 922
s 7228
= 722 7229
imp 7230 89
all 7231
imp 7232 89
* 1 7229
+ 7234 112
= 1357 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7233 7240
imp 7241 89
* 1329 1334
s 7243
= 619 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 127
= 1341 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
imp 2008 6435
all 7258
all 7259
all 7260
all 7261
all 7262
= 1298 2492
imp 7264 89
all 7265
imp 7266 89
+ 2497 576
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
imp 7275 89
imp 2489 7276
imp 7277 89
imp 7278 89
imp 232 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
= 3203 3364
imp 7288 89
all 7289
imp 7290 89
+ 3369 747
= 17 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 89
imp 3361 7300
imp 7301 89
imp 7302 89
imp 232 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
* 620 2518
s 7312
= 619 7313
imp 7314 89
all 7315
imp 7316 89
v n21
* 1 7313
+ 7319 127
= 7318 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7317 7325
imp 7326 89
= 722 4211
imp 7328 89
all 7329
imp 7330 89
+ 4216 112
= 2375 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
* 957 2518
s 7340
= 169 7341
imp 7342 89
all 7343
imp 7344 89
* 1 7341
+ 7346 17
= 7318 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7345 7352
imp 7353 89
= 7 4226
imp 7355 89
all 7356
imp 7357 89
+ 4231 5
= 2375 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 7366 994
imp 7354 7367
imp 7339 7368
imp 7327 7369
imp 2117 7370
all 7371
all 7372
all 7373
all 7374
all 7375
* 1536 1341
s 7377
= 921 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 252
= 2002 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
* 1536 1357
s 7392
= 619 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 127
= 1334 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
= 7 6768
imp 7407 89
all 7408
imp 7409 89
+ 6773 5
= 1334 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
imp 1471 5003
imp 7419 89
imp 7420 89
imp 5551 7421
imp 7422 89
imp 7423 89
imp 5550 7424
imp 7425 89
imp 7418 7426
imp 6766 7427
imp 7406 7428
imp 7391 7429
imp 7376 7430
imp 7311 7431
= 3063 3509
imp 7433 89
all 7434
imp 7435 89
+ 3514 780
= 17 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 89
imp 3505 7445
imp 7446 89
imp 7447 89
imp 232 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
* 620 7318
s 7457
= 619 7458
imp 7459 89
all 7460
imp 7461 89
v n22
* 1 7458
+ 7464 127
= 7463 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7462 7470
imp 7471 89
= 722 6379
imp 7473 89
all 7474
imp 7475 89
+ 6384 112
= 2518 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
* 957 7318
s 7485
= 169 7486
imp 7487 89
all 7488
imp 7489 89
* 1 7486
+ 7491 17
= 7463 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7490 7497
imp 7498 89
= 7 6406
imp 7500 89
all 7501
imp 7502 89
+ 6411 5
= 2518 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 994
imp 7499 7512
imp 7484 7513
imp 7472 7514
imp 2226 7515
all 7516
all 7517
all 7518
all 7519
all 7520
* 1611 2002
s 7522
= 1005 7523
imp 7524 89
all 7525
imp 7526 89
* 1 7523
+ 7528 569
= 2111 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7527 7534
imp 7535 89
* 1611 1334
s 7537
= 921 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 252
= 1341 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
= 169 6829
imp 7552 89
all 7553
imp 7554 89
+ 6834 17
= 2111 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
= 7 6844
imp 7564 89
all 7565
imp 7566 89
+ 6849 5
= 1341 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7567 7573
imp 7574 89
imp 1472 5065
imp 7576 89
imp 7577 89
imp 5612 7578
imp 7579 89
imp 7580 89
imp 5611 7581
imp 7582 89
imp 7575 7583
imp 7563 7584
imp 7551 7585
imp 7536 7586
imp 7521 7587
imp 7456 7588
all 7589
= 2928 3688
imp 7591 89
all 7592
imp 7593 89
+ 3693 1274
= 17 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7602 89
imp 3684 7603
imp 7604 89
imp 7605 89
imp 232 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
* 620 7463
s 7615
= 619 7616
imp 7617 89
all 7618
imp 7619 89
v n23
* 1 7616
+ 7622 127
= 7621 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7620 7628
imp 7629 89
= 722 7313
imp 7631 89
all 7632
imp 7633 89
+ 7319 112
= 7318 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7634 7640
imp 7641 89
* 957 7463
s 7643
= 169 7644
imp 7645 89
all 7646
imp 7647 89
* 1 7644
+ 7649 17
= 7621 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7648 7655
imp 7656 89
= 7 7341
imp 7658 89
all 7659
imp 7660 89
+ 7346 5
= 7318 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7661 7667
imp 7668 89
imp 7669 994
imp 7657 7670
imp 7642 7671
imp 7630 7672
imp 2381 7673
all 7674
all 7675
all 7676
all 7677
all 7678
* 1794 2111
s 7680
= 1298 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 576
= 2220 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
* 1794 1341
s 7695
= 722 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 112
= 2002 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
= 169 6901
imp 7710 89
all 7711
imp 7712 89
+ 6906 17
= 2220 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
= 7 6916
imp 7722 89
all 7723
imp 7724 89
+ 6921 5
= 2002 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
= 1 576
imp 7734 89
imp 1472 7735
imp 7736 89
imp 7737 89
imp 1471 7738
imp 7739 89
imp 7740 89
imp 5672 7741
imp 7742 89
imp 7733 7743
imp 7721 7744
imp 7709 7745
imp 7694 7746
imp 7679 7747
imp 7614 7748
all 7749
all 7750
= 2604 3809
imp 7752 89
all 7753
imp 7754 89
+ 3814 1327
= 17 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7755 7761
imp 7762 89
imp 7763 89
imp 3806 7764
imp 7765 89
imp 7766 89
imp 232 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
* 620 7621
s 7776
= 619 7777
imp 7778 89
all 7779
imp 7780 89
v n24
* 1 7777
+ 7783 127
= 7782 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7781 7789
imp 7790 89
= 722 7458
imp 7792 89
all 7793
imp 7794 89
+ 7464 112
= 7463 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
* 957 7621
s 7804
= 169 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 17
= 7782 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
= 7 7486
imp 7819 89
all 7820
imp 7821 89
+ 7491 5
= 7463 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7822 7828
imp 7829 89
imp 7830 994
imp 7818 7831
imp 7803 7832
imp 7791 7833
imp 2524 7834
all 7835
all 7836
all 7837
all 7838
all 7839
* 1893 2220
s 7841
= 619 7842
imp 7843 89
all 7844
imp 7845 89
* 1 7842
+ 7847 127
= 2375 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7846 7853
imp 7854 89
* 1893 2002
s 7856
= 722 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 112
= 2111 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
= 169 6976
imp 7871 89
all 7872
imp 7873 89
+ 6981 17
= 2375 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
= 7 6991
imp 7883 89
all 7884
imp 7885 89
+ 6996 5
= 2111 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
= 112 747
= 1 747
imp 7896 89
imp 1472 7897
imp 7898 89
imp 7899 89
imp 1471 7900
imp 7901 89
imp 7902 89
imp 7895 7903
imp 7904 89
imp 7894 7905
imp 7882 7906
imp 7870 7907
imp 7855 7908
imp 7840 7909
imp 7775 7910
all 7911
all 7912
all 7913
= 169 2518
imp 7915 89
all 7916
imp 7917 89
imp 7918 1294
all 7919
all 7920
s 2220
* 7922 5
s 7923
= 1298 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 576
= 17 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
imp 7937 89
imp 7921 7938
imp 7939 89
imp 7940 89
imp 232 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
* 216 7318
s 7950
= 921 7951
imp 7952 89
all 7953
imp 7954 89
* 620 7782
s 7956
= 619 7957
imp 7958 89
all 7959
imp 7960 89
v n25
* 1 7957
+ 7963 127
= 7962 7964
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 7961 7969
imp 7970 89
= 722 7616
imp 7972 89
all 7973
imp 7974 89
+ 7622 112
= 7621 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
* 957 7782
s 7984
= 169 7985
imp 7986 89
all 7987
imp 7988 89
* 1 7985
+ 7990 17
= 7962 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7989 7996
imp 7997 89
= 7 7644
imp 7999 89
all 8000
imp 8001 89
+ 7649 5
= 7621 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8002 8008
imp 8009 89
imp 8010 994
imp 7998 8011
imp 7983 8012
imp 7971 8013
imp 7955 8014
all 8015
all 8016
all 8017
all 8018
all 8019
* 2004 2375
s 8021
= 619 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 127
= 2518 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
* 2004 2111
s 8036
= 722 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 112
= 2220 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
s 2004
* 8051 2375
s 8052
= 169 8053
imp 8054 89
all 8055
imp 8056 89
* 1 8053
+ 8058 17
= 2518 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8057 8064
imp 8065 89
* 8051 2111
s 8067
= 7 8068
imp 8069 89
all 8070
imp 8071 89
* 1 8068
+ 8073 5
= 2220 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8072 8079
imp 8080 89
imp 8081 1482
imp 8066 8082
imp 8050 8083
imp 8035 8084
imp 8020 8085
imp 7949 8086
all 8087
all 8088
all 8089
all 8090
spec 8091 127 1518
spec 7914 112 8092
spec 7751 17 8093
spec 7590 5 8094
spec 7432 1 8095
mp 7287 8096 1518
* 216 3807
s 8098
= 1005 8099
imp 8100 89
all 8101
imp 8102 89
* 846 2518
s 8104
= 921 8105
imp 8106 89
all 8107
imp 8108 89
* 1 8105
+ 8110 252
= 7318 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8109 8116
imp 8117 89
* 846 2220
s 8119
= 619 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 127
= 2375 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
s 846
* 8134 2518
s 8135
= 722 8136
imp 8137 89
all 8138
imp 8139 89
* 1 8136
+ 8141 112
= 7318 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 8140 8147
imp 8148 89
* 8134 2220
s 8150
= 7 8151
imp 8152 89
all 8153
imp 8154 89
* 1 8151
+ 8156 5
= 2375 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8155 8162
imp 8163 89
imp 8164 4943
imp 8149 8165
imp 8133 8166
imp 8118 8167
imp 8103 8168
* 216 7922
s 8170
= 1298 8171
imp 8172 89
all 8173
imp 8174 89
* 1006 7318
s 8176
= 1005 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 569
= 7463 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
* 1006 2375
s 8191
= 921 8192
imp 8193 89
all 8194
imp 8195 89
* 1 8192
+ 8197 252
= 2518 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
* 1075 7318
s 8206
= 169 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 17
= 7463 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
* 1075 2375
s 8221
= 7 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 5
= 2518 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
imp 8235 5005
imp 8220 8236
imp 8205 8237
imp 8190 8238
imp 8175 8239
all 8240
s 2375
* 216 8242
s 8243
= 3203 8244
imp 8245 89
all 8246
imp 8247 89
* 1299 7463
s 8249
= 1298 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 576
= 7621 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
* 1299 2518
s 8264
= 722 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 112
= 7318 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
* 4493 7463
s 8279
= 169 8280
imp 8281 89
all 8282
imp 8283 89
* 1 8280
+ 8285 17
= 7621 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8284 8291
imp 8292 89
* 4493 2518
s 8294
= 7 8295
imp 8296 89
all 8297
imp 8298 89
* 1 8295
+ 8300 5
= 7318 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8299 8306
imp 8307 89
imp 8308 5067
imp 8293 8309
imp 8278 8310
imp 8263 8311
imp 8248 8312
all 8313
all 8314
s 2518
* 216 8316
s 8317
= 3063 8318
imp 8319 89
all 8320
imp 8321 89
* 1974 7621
s 8323
= 619 8324
imp 8325 89
all 8326
imp 8327 89
* 1 8324
+ 8329 127
= 7782 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8328 8335
imp 8336 89
* 1974 7318
s 8338
= 722 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 112
= 7463 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
* 5489 7621
s 8353
= 169 8354
imp 8355 89
all 8356
imp 8357 89
* 1 8354
+ 8359 17
= 7782 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8358 8365
imp 8366 89
* 5489 7318
s 8368
= 7 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 5
= 7463 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
imp 8382 994
imp 8367 8383
imp 8352 8384
imp 8337 8385
imp 8322 8386
all 8387
all 8388
all 8389
s 7318
* 216 8391
s 8392
= 921 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 8014
all 8398
all 8399
all 8400
all 8401
spec 8402 127 1518
spec 8390 112 8403
spec 8315 17 8404
spec 8241 5 8405
spec 8169 1 8406
+ 2004 1
= 8408 6373
imp 8409 89
all 8410
imp 8411 89
= 1005 2113
imp 8413 89
all 8414
imp 8415 89
+ 2113 1
= 8417 5
imp 8418 89
all 8419
imp 8420 89
= 1005 5
imp 8422 89
all 8423
imp 8424 89
imp 8421 8425
imp 8416 8426
= 1298 17
imp 8428 89
all 8429
imp 8430 89
= 1298 5
imp 8432 89
all 8433
imp 8434 89
imp 108 8435
imp 8431 8436
all 8437
spec 125 618 1518
spec 8438 1893 8439
spec 8427 6297 8440
mp 2008 8441 1518
+ 1893 216
= 8443 6297
spec 8410 216 1518
+ 2004 216
= 8446 1
+ 1341 1341
+ 51 8448
+ 51 8449
+ 51 8450
= 1 6373
= 6373 1
+ 8450 51
+ 2002 2002
+ 51 8455
+ 51 8456
+ 8457 51
= 8458 1
+ 8449 51
+ 51 8460
+ 8456 51
+ 51 8462
= 8463 289
= 8462 1
+ 8448 51
+ 51 8466
+ 8455 51
+ 51 8468
= 8469 289
= 8468 1
+ 51 1341
+ 1341 8472
+ 2002 289
+ 2002 1
+ 51 8475
= 8474 8476
+ 2111 8
+ 2111 1
+ 5 8479
= 8478 8480
all 8481
spec 34 1341 1518
spec 8482 51 8483
spec 8477 1341 8484
+ 1341 51
+ 1341 8486
+ 2002 51
+ 2002 8488
= 8489 8475
+ 1 2002
= 8475 8491
spec 15 1341 1518
spec 8492 51 8493
refl 8487
law 8495
subst 8490 8486 8472 8494 8496
+ 8455 1
+ 2002 8475
= 8498 8499
+ 2111 5
+ 8501 1
= 8502 8478
all 8503
spec 23 1341 1518
spec 8504 1341 8505
spec 8500 51 8506
subst 8471 8487 8473 8497 8507
subst 8471 8473 8449 8485 8508
refl 8467
law 8510
subst 8470 8466 8449 8509 8511
+ 8456 1
+ 51 8498
= 8513 8514
spec 4752 8448 4753
spec 8515 51 8516
subst 8465 8467 8450 8512 8517
refl 8461
law 8519
subst 8464 8460 8450 8518 8520
+ 8457 1
+ 51 8513
= 8522 8523
spec 4752 8449 4753
spec 8524 51 8525
subst 8459 8461 8451 8521 8526
s 8450
= 1 8458
+ 8450 0
s 8530
+ 8457 0
s 8532
= 8533 193
add0 8450
law 8535
refl 8531
law 8537
subst 8534 8530 8450 8536 8538
addS 8450 0
law 8540
subst 8459 8531 8528 8539 8541
refl 8454
law 8543
subst 8529 8454 8528 8542 8544
= 6373 193
= 6372 1
* 4736 8472
+ 51 2002
* 4736 8549
= 8550 1
+ 8472 8472
+ 8549 8549
= 8553 1
+ 51 8473
+ 2002 8549
+ 51 8556
= 8557 289
refl 8555
law 8559
subst 8558 8473 8449 8485 8560
+ 8549 1
= 8562 8476
spec 4752 1341 4753
spec 8563 8472 8564
subst 8554 8555 8450 8561 8565
* 51 8472
+ 8567 8567
* 51 8549
+ 8569 8569
= 8570 1
+ 8472 8567
+ 8549 8569
= 8573 8562
= 8569 1
* 51 1341
+ 6581 8576
* 51 2002
+ 6581 8578
= 8579 1
+ 51 8576
+ 51 8578
= 8582 289
spec 56 1341 1518
refl 8581
law 8585
subst 8583 8576 1341 8584 8586
+ 1 8578
= 8579 8588
refl 8577
law 8590
subst 8589 6581 51 6594 8591
subst 8580 8581 8472 8587 8592
spec 6601 1341 6607
subst 8575 8577 8472 8593 8594
refl 8572
law 8596
subst 8574 8567 8472 8595 8597
+ 1 8569
= 8570 8599
refl 8568
law 8601
subst 8600 8567 8472 8595 8602
subst 8571 8572 8552 8598 8603
spec 5922 8472 5928
subst 8551 8568 8552 8604 8605
subst 8551 8552 8450 8566 8606
* 4736 3507
* 4736 3686
= 8609 5920
= 3686 1
= 1 8488
= 8488 1
+ 1341 0
s 8614
+ 2002 0
s 8616
= 8617 193
add0 1341
law 8619
refl 8615
law 8621
subst 8618 8614 1341 8620 8622
addS 1341 0
law 8624
subst 8613 8615 3507 8623 8625
refl 8486
law 8627
subst 8612 8486 3507 8626 8628
subst 8611 8486 8472 8494 8629
refl 8608
law 8631
subst 8610 3507 8472 8630 8632
* 1 3686
= 6372 8634
refl 6296
law 8636
subst 8635 216 4736 4789 8637
subst 8547 8608 8548 8633 8638
subst 8547 8548 8450 8607 8639
refl 6297
law 8641
subst 8546 6296 8450 8640 8642
subst 8453 8528 8454 8545 8643
subst 8453 8454 8451 8527 8644
subst 8452 6297 8451 8645 8642
+ 8449 4736
+ 8456 4736
= 8648 1
+ 8448 4736
+ 51 8650
+ 8455 4736
+ 51 8652
= 8653 289
= 8652 1
+ 51 8472
+ 1341 8656
+ 51 8549
+ 2002 8658
= 8659 1
spec 8477 8472 8484
subst 8660 8555 8450 8561 8661
+ 1341 4736
+ 1341 8663
+ 2002 4736
+ 2002 8665
= 8666 8475
= 8665 1
+ 51 8486
+ 51 8488
= 8670 289
refl 8669
law 8672
subst 8671 8486 8472 8494 8673
spec 8477 51 8484
subst 8668 8669 8656 8674 8675
refl 8664
law 8677
subst 8667 8663 8656 8676 8678
spec 8500 4736 8506
subst 8655 8664 8657 8679 8680
subst 8655 8657 8450 8662 8681
refl 8651
law 8683
subst 8654 8650 8450 8682 8684
spec 8515 4736 8516
subst 8649 8651 8451 8685 8686
+ 8449 216
+ 8456 216
= 8689 8513
refl 8688
law 8691
subst 8690 216 4736 4789 8692
+ 1 216
= 8446 8694
= 2004 1
s 8448
= 1 8468
+ 8448 0
s 8699
+ 8455 0
s 8701
= 8702 193
add0 8448
law 8704
refl 8700
law 8706
subst 8703 8699 8448 8705 8707
addS 8448 0
law 8709
subst 8471 8700 8697 8708 8710
refl 8466
law 8712
subst 8698 8466 8697 8711 8713
= 2004 193
= 2003 1
* 4736 1341
* 4736 2002
= 8718 1
+ 8576 8576
+ 8578 8578
= 8721 1
+ 1341 8576
+ 2002 8578
= 8724 8475
refl 8723
law 8726
subst 8725 8576 1341 8584 8727
= 8721 8588
refl 8720
law 8730
subst 8729 8576 1341 8584 8731
subst 8722 8723 8448 8728 8732
spec 5922 1341 5928
subst 8719 8720 8448 8733 8734
* 1 2002
= 2003 8736
refl 1892
law 8738
subst 8737 216 4736 4789 8739
subst 8716 8717 8448 8735 8740
refl 1893
law 8742
subst 8715 1892 8448 8741 8743
subst 8696 8697 8466 8714 8744
subst 8696 8466 8449 8509 8745
refl 8443
law 8747
subst 8695 1893 8449 8746 8748
subst 8447 8688 8647 8693 8749
subst 8447 8647 8451 8687 8750
subst 8447 8451 6297 8646 8751
mp 8444 8445 8752
intro 8753
mp 8412 8442 8754
mp 6377 8407 8755
mp 6392 8756 1518
mp 6404 8757 1518
mp 6419 8758 1518
mp 6431 8759 1518
intro 8760
intro 8761
intro 8762
intro 8763
intro 8764
gen 8765
gen 8766
gen 8767
gen 8768
gen 8769
mp 7263 8097 8770
mp 7257 8771 1518
mp 7242 8772 1518
mp 6741 8773 1518
mp 5759 8774 1518
mp 1482 7227 8775
mp 5804 1518 8776
intro 8777
gen 8778
mp 5761 5793 8779
intro 8780
dne 8781
mp 5744 1518 8782
intro 8783
gen 8784
mp 5700 5732 8785
intro 8786
dne 8787
mp 5683 1518 8788
intro 8789
gen 8790
mp 5639 5671 8791
intro 8792
dne 8793
mp 5622 1518 8794
intro 8795
gen 8796
mp 5578 5610 8797
intro 8798
dne 8799
intro 8800
mp 5476 1518 1518
intro 8802
intro 8803
mp 5478 1518 8804
intro 8805
dne 8806
mp 5476 8801 8807
intro 8808
mp 2001 1518 1518
intro 8810
intro 8811
mp 5478 1518 8812
intro 8813
dne 8814
mp 2001 8809 8815
intro 8816
mp 5479 8817 1518
mp 5561 1518 8818
intro 8819
gen 8820
mp 5481 5549 8821
intro 8822
dne 8823
intro 8824
intro 8825
intro 8826
intro 8827
intro 8828
intro 8829
gen 8830
gen 8831
gen 8832
gen 8833
gen 8834
intro 8835
gen 8836
mp 4608 5474 8837
intro 8838
intro 8839
gen 8840
gen 8841
gen 8842
gen 8843
mp 1500 4485 8844
intro 8845
* 5 780
s 8847
+ 8848 1
= 8849 258
imp 8850 89
all 8851
imp 8852 89
+ 263 8847
= 127 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8853 8859
imp 8860 89
imp 251 8861
imp 1690 8862
all 8863
all 8864
imp 8865 1709
imp 8866 89
imp 8867 89
imp 232 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
* 1 127
= 17 8877
imp 8878 89
imp 8876 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
* 5 1274
s 8885
+ 8886 1
= 8887 258
imp 8888 89
all 8889
imp 8890 89
+ 263 8885
= 127 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
imp 251 8899
imp 1765 8900
all 8901
all 8902
imp 8903 1781
imp 8904 89
imp 8905 89
imp 232 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
= 112 5946
imp 8915 89
imp 8914 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
* 620 17
s 8922
= 7 8923
imp 8924 89
all 8925
imp 8926 89
* 1 8923
+ 8928 5
= 112 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8927 8934
imp 8935 89
imp 8936 89
all 8937
= 252 244
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
imp 242 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
all 8948
spec 393 5 1518
spec 8949 1 8950
spec 391 112 8951
* 5 1327
s 8953
+ 8954 1
= 8955 258
imp 8956 89
all 8957
imp 8958 89
+ 263 8953
= 127 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8959 8965
imp 8966 89
imp 251 8967
imp 1278 8968
all 8969
all 8970
imp 8971 1880
imp 8972 89
imp 8973 89
imp 232 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
* 1 569
= 127 8983
imp 8984 89
imp 8982 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
spec 8988 1 1518
= 127 225
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 223 8996
imp 8997 89
= 569 8854
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8853 9003
imp 9004 89
imp 2475 9005
imp 1690 9006
all 9007
all 9008
= 169 1695
imp 9010 89
all 9011
imp 9012 89
+ 1700 17
= 127 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
imp 9021 89
imp 9009 9022
imp 9023 89
imp 9024 89
imp 8998 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
spec 8912 17 1518
* 51 17
s 9032
= 217 9033
imp 9034 89
all 9035
imp 9036 89
* 1 9033
+ 9038 51
= 112 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9037 9044
imp 9045 89
* 256 127
s 9047
= 1218 9048
imp 9049 89
all 9050
imp 9051 89
* 1 9048
+ 9053 1216
= 252 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9052 9059
imp 9060 89
imp 804 9061
imp 1215 9062
all 9063
all 9064
imp 9065 8937
imp 9066 89
imp 9067 89
imp 9046 9068
imp 9069 89
spec 9028 5 1518
mp 9046 1518 1518
= 169 1006
imp 9073 89
all 9074
imp 9075 89
= 722 1299
imp 9077 89
all 9078
imp 9079 89
= 7 441
imp 9081 89
all 9082
imp 9083 89
* 1 441
+ 9085 5
= 569 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9084 9091
imp 9092 89
s 356
* 9094 252
s 9095
= 8849 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 8847
= 569 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9093 9109
imp 9080 9110
= 169 1974
imp 9112 89
all 9113
imp 9114 89
* 256 569
s 9116
= 8887 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 8885
= 576 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
imp 585 9130
imp 9115 9131
all 9132
spec 9133 5 1518
spec 9111 1 9134
+ 576 1
= 9136 1006
imp 9137 89
all 9138
imp 9139 89
= 722 747
imp 9141 89
all 9142
imp 9143 89
+ 747 1
= 9145 5
imp 9146 89
all 9147
imp 9148 89
= 722 5
imp 9150 89
all 9151
imp 9152 89
imp 9149 9153
imp 9144 9154
= 619 17
imp 9156 89
all 9157
imp 9158 89
= 619 5
imp 9160 89
all 9161
imp 9162 89
imp 108 9163
imp 9159 9164
all 9165
spec 125 6 1518
spec 9166 569 9167
spec 9155 846 9168
mp 1215 9169 1518
spec 102 569 1518
mp 9140 9170 9171
mp 9076 9135 9172
mp 804 9173 1518
intro 9174
intro 9175
gen 9176
gen 9177
mp 9065 1518 9178
mp 8936 9179 1518
intro 9180
mp 9067 9072 9181
intro 9182
mp 9070 9071 9183
intro 9184
mp 9030 9031 9185
intro 9186
mp 8914 1518 9187
* 957 17
s 9189
= 1143 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 1141
= 112 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
= 619 9190
imp 9204 89
all 9205
imp 9206 89
+ 9195 127
= 112 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9207 9213
imp 9214 89
* 8134 112
s 9216
= 921 9217
imp 9218 89
all 9219
imp 9220 89
* 1 9217
+ 9222 252
= 127 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9221 9228
imp 9229 89
= 7 9217
imp 9231 89
all 9232
imp 9233 89
+ 9222 5
= 127 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
imp 9242 4723
imp 9230 9243
* 1075 127
s 9245
= 169 9246
imp 9247 89
all 9248
imp 9249 89
* 1 9246
+ 9251 17
= 252 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
= 7 9246
imp 9260 89
all 9261
imp 9262 89
+ 9251 5
= 252 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9263 9269
imp 9270 89
imp 9271 104
imp 9259 9272
all 9273
= 169 441
imp 9275 89
all 9276
imp 9277 89
+ 9085 17
= 569 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9278 9284
imp 9285 89
imp 9093 104
imp 9286 9287
all 9288
all 9289
= 576 519
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 517 9295
imp 9296 89
= 576 674
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 673 9302
imp 9303 89
imp 9304 104
imp 9297 9305
all 9306
all 9307
all 9308
spec 687 17 1518
spec 9309 5 9310
spec 9290 618 9311
spec 9274 112 9312
spec 9244 5946 9313
mp 9215 9314 1518
= 921 620
imp 9316 89
all 9317
imp 9318 89
= 1005 846
imp 9320 89
all 9321
imp 9322 89
* 846 112
s 9324
= 7 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 5
= 127 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
= 817 9217
imp 9339 89
all 9340
imp 9341 89
+ 9222 815
= 127 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
imp 9338 9350
imp 9323 9351
imp 9076 9062
all 9353
spec 9354 127 1518
spec 9352 1 9355
spec 92 618 1518
mp 9319 9356 9357
mp 8936 9358 1518
mp 9203 9315 9359
mp 8915 9188 9360
intro 9361
mp 8918 8991 9362
intro 9363
mp 8990 1518 9364
intro 9365
gen 9366
mp 8938 8952 9367
intro 9368
dne 9369
intro 9370
mp 1199 1518 1518
intro 9372
intro 9373
mp 1201 1518 9374
intro 9375
dne 9376
mp 1199 9371 9377
intro 9378
mp 853 1518 1518
intro 9380
intro 9381
mp 1201 1518 9382
intro 9383
dne 9384
mp 853 9379 9385
intro 9386
mp 1202 1518 1518
intro 9388
intro 9389
mp 1204 1518 9390
intro 9391
dne 9392
mp 1202 9387 9393
intro 9394
mp 232 1518 1518
intro 9396
intro 9397
mp 1204 1518 9398
intro 9399
dne 9400
mp 232 9395 9401
intro 9402
mp 1205 9403 1518
mp 8921 1518 9404
intro 9405
gen 9406
mp 1207 1518 9407
intro 9408
dne 9409
mp 8884 1518 9410
intro 9411
gen 9412
mp 1210 1518 9413
intro 9414
dne 9415
intro 9416
gen 9417
gen 9418
gen 9419
mp 1273 8846 9420
intro 9421
= 5 51
= 17 51
= 619 9033
imp 9425 89
all 9426
imp 9427 89
+ 9038 127
= 112 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
= 7 9033
imp 9437 89
all 9438
imp 9439 89
+ 9038 5
= 112 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9440 9446
imp 9447 89
imp 9448 5263
imp 9436 9449
= 169 895
imp 9451 89
all 9452
imp 9453 89
+ 900 17
= 127 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9454 9460
imp 9461 89
= 7 895
imp 9463 89
all 9464
imp 9465 89
+ 900 5
= 127 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 9474 104
imp 9462 9475
all 9476
= 569 519
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 517 9482
imp 9483 89
= 569 674
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 673 9489
imp 9490 89
imp 9491 104
imp 9484 9492
all 9493
all 9494
all 9495
spec 687 5 1518
spec 9496 1 9497
spec 685 0 9498
spec 9477 17 9499
spec 9450 51 9500
mp 1171 9501 1518
mp 232 9502 1518
intro 9503
mp 1171 1518 1518
intro 9505
intro 9506
mp 1173 1518 9507
intro 9508
dne 9509
mp 1171 9504 9510
intro 9511
mp 1159 1518 1518
intro 9513
intro 9514
mp 1173 1518 9515
intro 9516
dne 9517
mp 1159 9512 9518
intro 9519
mp 1174 1518 1518
intro 9521
intro 9522
mp 1176 1518 9523
intro 9524
dne 9525
mp 1174 9520 9526
intro 9527
mp 1176 1518 9398
intro 9529
dne 9530
mp 232 9528 9531
intro 9532
mp 1177 9533 1518
mp 9424 1518 9534
intro 9535
gen 9536
mp 1179 1518 9537
intro 9538
dne 9539
mp 9423 1518 9540
intro 9541
gen 9542
mp 1182 1518 9543
intro 9544
dne 9545
intro 9546
gen 9547
gen 9548
mp 1187 9422 9549
intro 9550
= 1005 1077
imp 9552 89
all 9553
imp 9554 89
+ 1082 569
= 127 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9555 9561
imp 9562 89
= 921 1092
imp 9564 89
all 9565
imp 9566 89
+ 1097 252
= 17 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
imp 9575 89
imp 9563 9576
imp 9577 89
imp 9578 89
imp 1071 9579
imp 9580 89
imp 9581 89
imp 920 9582
imp 9583 89
imp 9584 89
imp 908 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 1139 9605
all 9606
= 921 0
imp 9608 89
all 9609
imp 9610 89
imp 9611 998
all 9612
all 9613
all 9614
all 9615
all 9616
= 1005 895
imp 9618 89
all 9619
imp 9620 89
+ 900 569
= 127 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
= 921 219
imp 9630 89
all 9631
imp 9632 89
+ 224 252
= 17 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9633 9639
imp 9640 89
imp 9641 89
imp 9629 9642
imp 9643 89
imp 9644 89
imp 9617 9645
imp 9646 89
imp 9647 89
imp 920 9648
imp 9649 89
imp 9650 89
imp 908 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
ind 1139
imp 908 9642
imp 9673 89
imp 9674 89
imp 9617 9675
imp 9676 89
imp 9677 89
imp 920 9678
imp 9679 89
imp 9680 89
imp 908 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
spec 9669 51 1518
imp 920 89
imp 908 9700
imp 9701 89
imp 9702 89
imp 9617 9703
imp 9704 89
imp 9705 89
imp 920 9706
imp 9707 89
imp 9708 89
imp 908 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
spec 9696 0 1518
= 51 901
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 899 9729
imp 9730 89
= 51 934
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 932 9736
imp 9737 89
= 51 965
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 963 9743
imp 9744 89
imp 9745 995
imp 956 9746
imp 9738 9747
imp 9611 9748
all 9749
all 9750
all 9751
all 9752
all 9753
imp 9731 9700
imp 9755 89
imp 9756 89
imp 9754 9757
imp 9758 89
imp 9759 89
imp 920 9760
imp 9761 89
imp 9762 89
imp 9731 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
spec 9721 51 1518
s 6581
= 217 9776
imp 9777 89
all 9778
imp 9779 89
* 1 9776
+ 9781 51
= 51 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9780 9787
imp 9788 89
* 620 51
s 9790
= 619 9791
imp 9792 89
all 9793
imp 9794 89
* 1 9791
+ 9796 127
= 51 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
* 957 51
s 9805
= 169 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 17
= 51 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
imp 9819 995
imp 956 9820
imp 9804 9821
imp 9611 9822
all 9823
all 9824
all 9825
all 9826
all 9827
imp 9789 9700
imp 9829 89
imp 9830 89
imp 9828 9831
imp 9832 89
imp 9833 89
imp 920 9834
imp 9835 89
imp 9836 89
imp 9789 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
spec 9772 51 1518
= 0 913
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 912 9851
imp 9852 89
= 0 949
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 947 9858
imp 9859 89
= 0 980
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 978 9865
imp 9866 89
imp 9867 994
imp 9819 9868
imp 9860 9869
imp 9804 9870
imp 9611 9871
all 9872
all 9873
all 9874
all 9875
all 9876
imp 9853 89
imp 9789 9878
imp 9879 89
imp 9880 89
imp 9877 9881
imp 9882 89
imp 9883 89
imp 9853 9884
imp 9885 89
imp 9886 89
imp 9789 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
spec 9843 0 1518
= 289 9776
imp 9894 89
all 9895
imp 9896 89
+ 9781 0
= 0 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9897 9903
imp 9904 89
= 722 9791
imp 9906 89
all 9907
imp 9908 89
+ 9796 112
= 0 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9909 9915
imp 9916 89
= 7 9806
imp 9918 89
all 9919
imp 9920 89
+ 9811 5
= 0 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9921 9927
imp 9928 89
imp 9929 994
imp 9819 9930
imp 9917 9931
imp 9804 9932
imp 9611 9933
all 9934
all 9935
all 9936
all 9937
all 9938
imp 9905 89
imp 9789 9940
imp 9941 89
imp 9942 89
imp 9939 9943
imp 9944 89
imp 9945 89
imp 9905 9946
imp 9947 89
imp 9948 89
imp 9789 9949
imp 9950 89
spec 9890 51 1518
+ 216 0
= 9953 9776
spec 9778 0 1518
= 9953 1
= 1 9776
= 9776 1
= 9776 193
refl 9776
law 9960
subst 9959 6581 51 6594 9961
subst 9958 216 4736 4789 9962
subst 9957 9776 4736 9963 9961
= 9953 6664
refl 9953
law 9966
subst 9965 216 4736 4789 9967
subst 9956 4759 4736 4763 9968
subst 9956 4736 9776 9964 9969
mp 9954 9955 9970
intro 9971
mp 9780 1518 9972
* 0 9776
+ 9974 51
= 51 9975
spec 9784 0 1518
= 1 9975
= 9975 1
+ 0 51
spec 3 51 1518
= 9975 7054
= 9974 1
* 0 4736
spec 49 4736 1518
= 9974 48
refl 9974
law 9987
subst 9986 9776 4736 9963 9988
subst 9983 9984 0 9985 9989
refl 9975
law 9991
subst 9982 9974 0 9990 9992
subst 9979 9980 51 9981 9993
subst 9978 9975 51 9994 9992
mp 9976 9977 9995
intro 9996
mp 9786 9973 9997
intro 9998
mp 9789 1518 9999
= 4736 9776
spec 9895 51 1518
mp 10001 10002 9964
intro 10003
mp 9897 1518 10004
+ 9974 0
= 0 10006
spec 9900 0 1518
= 1 10006
= 10006 1
+ 0 0
add0 0
law 10012
= 10006 6664
refl 10006
law 10015
subst 10014 9974 0 9990 10016
subst 10010 10011 0 10013 10017
subst 10009 10006 0 10018 10016
mp 10007 10008 10019
intro 10020
mp 9902 10005 10021
intro 10022
mp 9905 1518 10023
= 921 252
imp 10025 89
all 10026
imp 10027 89
spec 181 127 1518
= 2 252
imp 10030 89
all 10031
imp 10032 89
= 1005 0
imp 10034 89
all 10035
imp 10036 89
imp 97 8425
imp 10037 10038
spec 8438 0 8439
spec 10039 127 10040
mp 9611 10041 1518
spec 97 127 1518
mp 10033 10042 10043
mp 10028 10029 10044
intro 10045
dne 10046
intro 10047
intro 10048
intro 10049
intro 10050
intro 10051
gen 10052
gen 10053
gen 10054
gen 10055
gen 10056
mp 9939 1518 10057
mp 9905 10000 10023
intro 10059
mp 9942 10058 10060
intro 10061
mp 9945 10024 10062
intro 10063
mp 9948 10000 10064
intro 10065
mp 9951 9952 10066
intro 10067
mp 9892 9893 10068
intro 10069
mp 9845 9846 10070
intro 10071
mp 9774 9775 10072
intro 10073
mp 9723 9724 10074
intro 10075
mp 9698 9699 10076
intro 10077
mp 9671 9672 10078
= 921 2490
imp 10080 89
all 10081
imp 10082 89
imp 10083 998
all 10084
all 10085
all 10086
all 10087
all 10088
* 4493 112
s 10090
= 1005 10091
imp 10092 89
all 10093
imp 10094 89
* 1 10091
+ 10096 569
= 127 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10095 10102
imp 10103 89
= 921 4495
imp 10105 89
all 10106
imp 10107 89
+ 4500 252
= 17 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
imp 10116 89
imp 10104 10117
imp 10118 89
imp 10119 89
imp 10089 10120
imp 10121 89
imp 10122 89
imp 920 10123
imp 10124 89
imp 10125 89
imp 908 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
= 921 3362
imp 10147 89
all 10148
imp 10149 89
imp 10150 998
all 10151
all 10152
all 10153
all 10154
all 10155
* 5489 112
s 10157
= 1005 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 569
= 127 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
= 921 5491
imp 10172 89
all 10173
imp 10174 89
+ 5496 252
= 17 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10175 10181
imp 10182 89
imp 10183 89
imp 10171 10184
imp 10185 89
imp 10186 89
imp 10156 10187
imp 10188 89
imp 10189 89
imp 920 10190
imp 10191 89
imp 10192 89
imp 908 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
* 988 569
s 10214
+ 10215 1
= 10216 10091
imp 10217 89
all 10218
imp 10219 89
+ 10096 10214
= 127 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
imp 10228 10117
imp 10229 89
imp 10230 89
imp 10089 10231
imp 10232 89
imp 10233 89
imp 920 10234
imp 10235 89
imp 10236 89
imp 908 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
spec 10211 4799 1518
spec 10252 5 1518
= 921 1357
imp 10257 89
all 10258
imp 10259 89
imp 10260 998
all 10261
all 10262
all 10263
all 10264
all 10265
* 1299 112
s 10267
= 1298 10268
imp 10269 89
all 10270
imp 10271 89
* 1 10268
+ 10273 576
= 127 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10272 10279
imp 10280 89
= 921 1301
imp 10282 89
all 10283
imp 10284 89
+ 1306 252
= 17 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10285 10291
imp 10292 89
imp 10293 89
imp 10281 10294
imp 10295 89
imp 10296 89
imp 10266 10297
imp 10298 89
imp 10299 89
imp 920 10300
imp 10301 89
imp 10302 89
imp 908 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
= 1074 10091
imp 10318 89
all 10319
imp 10320 89
+ 10096 1072
= 127 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10321 10327
imp 10328 89
imp 10329 4509
imp 10330 89
imp 10331 89
imp 10089 10332
imp 10333 89
imp 10334 89
imp 920 10335
imp 10336 89
imp 10337 89
imp 908 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10317 10352
= 921 1334
imp 10354 89
all 10355
imp 10356 89
imp 10357 998
all 10358
all 10359
all 10360
all 10361
all 10362
* 1974 112
s 10364
= 1005 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 569
= 127 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
= 921 1976
imp 10379 89
all 10380
imp 10381 89
+ 1981 252
= 17 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10382 10388
imp 10389 89
imp 10390 89
imp 10378 10391
imp 10392 89
imp 10393 89
imp 10363 10394
imp 10395 89
imp 10396 89
imp 920 10397
imp 10398 89
imp 10399 89
imp 908 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
= 1074 10158
imp 10415 89
all 10416
imp 10417 89
+ 10163 1072
= 127 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10418 10424
imp 10425 89
= 1005 5491
imp 10427 89
all 10428
imp 10429 89
+ 5496 569
= 17 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10430 10436
imp 10437 89
imp 10438 89
imp 10426 10439
imp 10440 89
imp 10441 89
imp 10156 10442
imp 10443 89
imp 10444 89
imp 920 10445
imp 10446 89
imp 10447 89
imp 908 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10414 10462
all 10463
spec 1132 17 1518
spec 10464 5 10465
spec 10353 1 10466
mp 1060 10467 1518
mp 1129 10256 10468
intro 10469
mp 10254 10255 10470
intro 10471
mp 10213 1518 10472
intro 10473
gen 10474
mp 1135 1518 10475
intro 10476
dne 10477
mp 10146 1518 10478
intro 10479
gen 10480
mp 1138 1518 10481
intro 10482
dne 10483
intro 10484
gen 10485
mp 9607 10079 10486
mp 1140 9551 10487
intro 10488
imp 10228 4509
imp 10490 89
imp 10491 89
imp 10089 10492
imp 10493 89
imp 10494 89
imp 920 10495
imp 10496 89
imp 10497 89
imp 908 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
s 5810
+ 10513 1
= 10514 10158
imp 10515 89
all 10516
imp 10517 89
+ 10163 5810
= 127 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
= 3203 5491
imp 10527 89
all 10528
imp 10529 89
+ 5496 747
= 17 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
imp 10538 89
imp 10526 10539
imp 10540 89
imp 10541 89
imp 10156 10542
imp 10543 89
imp 10544 89
imp 920 10545
imp 10546 89
imp 10547 89
imp 908 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
= 921 3507
imp 10563 89
all 10564
imp 10565 89
imp 10566 998
all 10567
all 10568
all 10569
all 10570
all 10571
s 5965
+ 10573 1
s 2083
* 10575 112
s 10576
= 10574 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 5965
= 127 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
* 10575 5
s 10591
= 3063 10592
imp 10593 89
all 10594
imp 10595 89
* 1 10592
+ 10597 780
= 17 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10596 10603
imp 10604 89
imp 10605 89
imp 10590 10606
imp 10607 89
imp 10608 89
imp 10572 10609
imp 10610 89
imp 10611 89
imp 920 10612
imp 10613 89
imp 10614 89
imp 908 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
= 921 3686
imp 10630 89
all 10631
imp 10632 89
imp 10633 998
all 10634
all 10635
all 10636
all 10637
all 10638
s 6209
+ 10640 1
s 2192
* 10642 112
s 10643
= 10641 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 6209
= 127 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
* 10642 5
s 10658
= 2928 10659
imp 10660 89
all 10661
imp 10662 89
* 1 10659
+ 10664 1274
= 17 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10663 10670
imp 10671 89
imp 10672 89
imp 10657 10673
imp 10674 89
imp 10675 89
imp 10639 10676
imp 10677 89
imp 10678 89
imp 920 10679
imp 10680 89
imp 10681 89
imp 908 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
= 10514 5491
imp 10697 89
all 10698
imp 10699 89
+ 5496 5810
= 17 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10700 10706
imp 10707 89
imp 5485 757
all 10709
all 10710
imp 10711 89
imp 10708 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
= 722 10592
imp 10720 89
all 10721
imp 10722 89
+ 10597 112
= 17 10724
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 10723 10729
imp 10730 89
= 169 1061
imp 10732 89
all 10733
imp 10734 89
imp 789 251
imp 10735 10736
all 10737
all 10738
imp 10739 89
imp 10731 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
* 168 780
s 10749
= 7 10750
imp 10751 89
all 10752
imp 10753 89
* 1 10750
+ 10755 5
= 1274 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10754 10761
imp 10762 89
imp 10763 251
imp 740 10764
all 10765
all 10766
imp 10767 89
imp 736 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
all 10776
= 1327 749
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 746 10782
imp 10783 89
imp 10784 251
imp 740 10785
all 10786
all 10787
imp 10788 89
imp 736 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
all 10797
all 10798
spec 772 112 1518
spec 10799 17 10800
spec 10777 846 10801
spec 10748 5001 10802
= 921 3807
imp 10804 89
all 10805
imp 10806 89
imp 10807 998
all 10808
all 10809
all 10810
all 10811
all 10812
* 988 1274
s 10814
+ 10815 1
s 1061
* 10817 112
s 10818
= 10816 10819
imp 10820 89
all 10821
imp 10822 89
* 1 10819
+ 10824 10814
= 127 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10823 10830
imp 10831 89
* 10817 5
s 10833
= 2604 10834
imp 10835 89
all 10836
imp 10837 89
* 1 10834
+ 10839 1327
= 17 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10838 10845
imp 10846 89
imp 10847 89
imp 10832 10848
imp 10849 89
imp 10850 89
imp 10813 10851
imp 10852 89
imp 10853 89
imp 920 10854
imp 10855 89
imp 10856 89
imp 908 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
= 921 7922
imp 10872 89
all 10873
imp 10874 89
imp 10875 998
all 10876
all 10877
all 10878
all 10879
all 10880
* 988 1327
s 10882
+ 10883 1
s 2490
* 10885 112
s 10886
= 10884 10887
imp 10888 89
all 10889
imp 10890 89
* 1 10887
+ 10892 10882
= 127 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
* 10885 5
s 10901
= 2708 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 922
= 17 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
imp 10915 89
imp 10900 10916
imp 10917 89
imp 10918 89
imp 10881 10919
imp 10920 89
imp 10921 89
imp 920 10922
imp 10923 89
imp 10924 89
imp 908 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
= 169 2490
imp 10940 89
all 10941
imp 10942 89
imp 10943 757
all 10944
all 10945
imp 10946 89
imp 10672 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
= 722 10834
imp 10955 89
all 10956
imp 10957 89
+ 10839 112
= 17 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10958 10964
imp 10965 89
= 169 3362
imp 10967 89
all 10968
imp 10969 89
imp 10970 10736
all 10971
all 10972
imp 10973 89
imp 10966 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
spec 10777 1299 10801
spec 10982 576 10983
= 921 8242
imp 10985 89
all 10986
imp 10987 89
imp 10988 998
all 10989
all 10990
all 10991
all 10992
all 10993
* 988 922
s 10995
+ 10996 1
s 3362
* 10998 112
s 10999
= 10997 11000
imp 11001 89
all 11002
imp 11003 89
* 1 11000
+ 11005 10995
= 127 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
* 10998 5
s 11014
= 2629 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 1357
= 17 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
imp 11028 89
imp 11013 11029
imp 11030 89
imp 11031 89
imp 10994 11032
imp 11033 89
imp 11034 89
imp 920 11035
imp 11036 89
imp 11037 89
imp 908 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
= 921 8316
imp 11053 89
all 11054
imp 11055 89
imp 11056 998
all 11057
all 11058
all 11059
all 11060
all 11061
* 988 1357
s 11063
+ 11064 1
s 3507
* 11066 112
s 11067
= 11065 11068
imp 11069 89
all 11070
imp 11071 89
* 1 11068
+ 11073 11063
= 127 11074
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11072 11079
imp 11080 89
* 11066 5
s 11082
= 3506 11083
imp 11084 89
all 11085
imp 11086 89
* 1 11083
+ 11088 1334
= 17 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11087 11094
imp 11095 89
imp 11096 89
imp 11081 11097
imp 11098 89
imp 11099 89
imp 11062 11100
imp 11101 89
imp 11102 89
imp 920 11103
imp 11104 89
imp 11105 89
imp 908 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
= 576 901
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 899 11125
imp 11126 89
= 922 934
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 932 11132
imp 11133 89
= 922 965
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 963 11139
imp 11140 89
imp 11141 995
imp 956 11142
imp 11134 11143
imp 10988 11144
all 11145
all 11146
all 11147
all 11148
all 11149
= 576 11006
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11004 11155
imp 11156 89
imp 11157 11029
imp 11158 89
imp 11159 89
imp 11150 11160
imp 11161 89
imp 11162 89
imp 920 11163
imp 11164 89
imp 11165 89
imp 11127 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
spec 11118 112 1518
imp 3025 995
imp 956 11179
imp 2998 11180
imp 10875 11181
all 11182
all 11183
all 11184
all 11185
all 11186
* 10885 252
s 11188
= 10884 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 10882
= 569 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
imp 11202 10916
imp 11203 89
imp 11204 89
imp 11187 11205
imp 11206 89
imp 11207 89
imp 920 11208
imp 11209 89
imp 11210 89
imp 2971 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
spec 11175 17 1518
s 5894
= 217 11221
imp 11222 89
all 11223
imp 11224 89
* 1 11221
+ 11226 51
= 252 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11225 11232
imp 11233 89
= 112 913
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 912 11239
imp 11240 89
= 619 3256
imp 11242 89
all 11243
imp 11244 89
+ 3261 127
= 1274 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
= 747 949
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 947 11258
imp 11259 89
= 169 3271
imp 11261 89
all 11262
imp 11263 89
+ 3276 17
= 1274 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11264 11270
imp 11271 89
= 747 980
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 978 11277
imp 11278 89
imp 11279 994
imp 11272 11280
imp 11260 11281
imp 11253 11282
imp 10807 11283
all 11284
all 11285
all 11286
all 11287
all 11288
* 10817 127
s 11290
= 10816 11291
imp 11292 89
all 11293
imp 11294 89
* 1 11291
+ 11296 10814
= 252 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11295 11302
imp 11303 89
= 112 10840
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 10838 11309
imp 11310 89
imp 11311 89
imp 11304 11312
imp 11313 89
imp 11314 89
imp 11289 11315
imp 11316 89
imp 11317 89
imp 11241 11318
imp 11319 89
imp 11320 89
imp 11234 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
spec 11217 5 1518
spec 11324 1 1518
= 289 2192
imp 11329 89
all 11330
imp 11331 89
= 289 1061
imp 11333 89
all 11334
imp 11335 89
= 7 11221
imp 11337 89
all 11338
imp 11339 89
+ 11226 5
= 252 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11340 11346
imp 11347 89
imp 5289 11348
imp 11336 11349
imp 10763 2323
imp 10943 11351
all 11352
spec 11353 0 1518
spec 11350 51 11354
spec 293 1274 1518
mp 11332 11355 11356
mp 2757 11357 1518
mp 908 1518 11358
= 289 2958
imp 11360 89
all 11361
imp 11362 89
+ 2963 0
= 569 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11363 11369
imp 11370 89
= 7 2838
imp 11372 89
all 11373
imp 11374 89
+ 2843 5
= 576 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 11383 9448
imp 11336 11384
spec 10945 0 1518
spec 11385 0 11386
mp 11332 11387 11356
mp 11371 11388 1518
mp 920 1518 11389
= 127 1341
imp 11391 89
= 921 2002
imp 11393 89
all 11394
imp 11395 89
= 1005 2111
imp 11397 89
all 11398
imp 11399 89
* 846 1357
s 11401
= 921 11402
imp 11403 89
all 11404
imp 11405 89
* 1 11402
+ 11407 252
= 1334 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11406 11413
imp 11414 89
* 846 1327
s 11416
= 619 11417
imp 11418 89
all 11419
imp 11420 89
* 1 11417
+ 11422 127
= 922 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11421 11428
imp 11429 89
* 8134 1357
s 11431
= 722 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 112
= 1334 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
* 8134 1327
s 11446
= 7 11447
imp 11448 89
all 11449
imp 11450 89
* 1 11447
+ 11452 5
= 922 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11451 11458
imp 11459 89
imp 11460 4943
imp 11445 11461
imp 11430 11462
imp 11415 11463
imp 11400 11464
= 1298 2220
imp 11466 89
all 11467
imp 11468 89
* 1006 1334
s 11470
= 1005 11471
imp 11472 89
all 11473
imp 11474 89
* 1 11471
+ 11476 569
= 1341 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11475 11482
imp 11483 89
* 1006 922
s 11485
= 921 11486
imp 11487 89
all 11488
imp 11489 89
* 1 11486
+ 11491 252
= 1357 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11490 11497
imp 11498 89
* 1075 1334
s 11500
= 169 11501
imp 11502 89
all 11503
imp 11504 89
* 1 11501
+ 11506 17
= 1341 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11505 11512
imp 11513 89
* 1075 922
s 11515
= 7 11516
imp 11517 89
all 11518
imp 11519 89
* 1 11516
+ 11521 5
= 1357 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11520 11527
imp 11528 89
imp 11529 5005
imp 11514 11530
imp 11499 11531
imp 11484 11532
imp 11469 11533
all 11534
= 3203 2375
imp 11536 89
all 11537
imp 11538 89
* 1299 1341
s 11540
= 1298 11541
imp 11542 89
all 11543
imp 11544 89
* 1 11541
+ 11546 576
= 2002 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11545 11552
imp 11553 89
* 1299 1357
s 11555
= 722 11556
imp 11557 89
all 11558
imp 11559 89
* 1 11556
+ 11561 112
= 1334 11562
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 11560 11567
imp 11568 89
* 4493 1341
s 11570
= 169 11571
imp 11572 89
all 11573
imp 11574 89
* 1 11571
+ 11576 17
= 2002 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11575 11582
imp 11583 89
* 4493 1357
s 11585
= 7 11586
imp 11587 89
all 11588
imp 11589 89
* 1 11586
+ 11591 5
= 1334 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11590 11597
imp 11598 89
imp 11599 5067
imp 11584 11600
imp 11569 11601
imp 11554 11602
imp 11539 11603
all 11604
all 11605
= 3063 2518
imp 11607 89
all 11608
imp 11609 89
* 1974 2002
s 11611
= 619 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 127
= 2111 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
* 1974 1334
s 11626
= 722 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 112
= 1341 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
* 5489 2002
s 11641
= 169 11642
imp 11643 89
all 11644
imp 11645 89
* 1 11642
+ 11647 17
= 2111 11648
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 11646 11653
imp 11654 89
* 5489 1334
s 11656
= 7 11657
imp 11658 89
all 11659
imp 11660 89
* 1 11657
+ 11662 5
= 1341 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11661 11668
imp 11669 89
imp 11670 994
imp 11655 11671
imp 11640 11672
imp 11625 11673
imp 11610 11674
all 11675
all 11676
all 11677
= 921 7318
imp 11679 89
all 11680
imp 11681 89
= 722 3836
imp 11683 89
all 11684
imp 11685 89
+ 3841 112
= 2002 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 11686 11692
imp 11693 89
= 7 3863
imp 11695 89
all 11696
imp 11697 89
+ 3868 5
= 2002 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11698 11704
imp 11705 89
imp 11706 994
imp 4134 11707
imp 11694 11708
imp 4112 11709
imp 11682 11710
all 11711
all 11712
all 11713
all 11714
spec 11715 127 1518
spec 11678 112 11716
spec 11606 17 11717
spec 11535 5 11718
spec 11465 1 11719
mp 11396 11720 1518
= 169 7922
imp 11722 89
all 11723
imp 11724 89
* 168 1274
s 11726
= 7 11727
imp 11728 89
all 11729
imp 11730 89
* 1 11727
+ 11732 5
= 1327 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11731 11738
imp 11739 89
imp 5715 11740
imp 11725 11741
all 11742
all 11743
= 169 8242
imp 11745 89
all 11746
imp 11747 89
* 168 1341
s 11749
= 7 11750
imp 11751 89
all 11752
imp 11753 89
* 1 11750
+ 11755 5
= 2002 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11754 11761
imp 11762 89
imp 11763 5654
imp 11748 11764
all 11765
all 11766
= 1005 3807
imp 11768 89
all 11769
imp 11770 89
* 846 780
s 11772
= 7 11773
imp 11774 89
all 11775
imp 11776 89
* 1 11773
+ 11778 5
= 1274 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11777 11784
imp 11785 89
= 7 11402
imp 11787 89
all 11788
imp 11789 89
+ 11407 5
= 1334 11791
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11790 11796
imp 11797 89
imp 11786 11798
imp 11771 11799
imp 11767 11800
= 169 8316
imp 11802 89
all 11803
imp 11804 89
* 168 2002
s 11806
= 7 11807
imp 11808 89
all 11809
imp 11810 89
* 1 11807
+ 11812 5
= 2111 11813
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 11811 11818
imp 11819 89
imp 11820 5593
imp 11805 11821
all 11822
all 11823
imp 11740 5715
imp 11725 11825
imp 11824 11826
all 11827
* 168 2111
s 11829
= 7 11830
imp 11831 89
all 11832
imp 11833 89
* 1 11830
+ 11835 5
= 2220 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11834 11841
imp 11842 89
imp 11843 5776
imp 568 11844
all 11845
all 11846
imp 5654 11763
imp 797 11848
imp 11847 11849
all 11850
all 11851
* 168 2220
s 11853
= 7 11854
imp 11855 89
all 11856
imp 11857 89
* 1 11854
+ 11859 5
= 2375 11860
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11858 11865
imp 11866 89
= 1341 578
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 575 11872
imp 11873 89
imp 11867 11874
imp 568 11875
all 11876
all 11877
= 1357 700
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 698 11883
imp 11884 89
imp 11885 11820
imp 797 11886
imp 11878 11887
all 11888
all 11889
all 11890
* 168 2375
s 11892
= 7 11893
imp 11894 89
all 11895
imp 11896 89
* 1 11893
+ 11898 5
= 2518 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11897 11904
imp 11905 89
imp 11906 585
imp 568 11907
all 11908
all 11909
imp 804 11843
imp 797 11911
imp 11910 11912
all 11913
all 11914
all 11915
all 11916
= 7318 782
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 779 11922
imp 11923 89
imp 11924 585
imp 568 11925
all 11926
all 11927
= 2375 578
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 575 11933
imp 11934 89
imp 804 11935
imp 797 11936
imp 11928 11937
all 11938
all 11939
all 11940
all 11941
all 11942
spec 813 922 1518
spec 11943 1327 11944
spec 11917 747 11945
spec 11891 576 11946
spec 11852 3507 11947
spec 11828 127 11948
spec 11801 112 11949
mp 11744 11950 1518
= 8475 3686
imp 11952 89
all 11953
imp 11954 89
= 8479 5
imp 11956 89
all 11957
imp 11958 89
imp 11959 8425
imp 11400 11960
spec 8438 1341 8439
spec 11961 3507 11962
mp 11396 11963 1518
spec 102 1341 1518
mp 11955 11964 11965
mp 10633 11951 11966
mp 941 11967 1518
mp 2769 11721 11968
imp 5593 789
imp 11725 11970
all 11971
all 11972
imp 5776 10763
imp 11748 11974
all 11975
all 11976
* 846 576
s 11978
= 7 11979
imp 11980 89
all 11981
imp 11982 89
* 1 11979
+ 11984 5
= 747 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11983 11990
imp 11991 89
= 7 11417
imp 11993 89
all 11994
imp 11995 89
+ 11422 5
= 922 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11996 12002
imp 12003 89
imp 11992 12004
imp 11771 12005
imp 11977 12006
imp 11805 11741
all 12008
all 12009
imp 789 5593
imp 11725 12011
imp 12010 12012
all 12013
imp 568 11764
all 12015
all 12016
imp 10763 5776
imp 797 12018
imp 12017 12019
all 12020
all 12021
= 1357 578
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 575 12027
imp 12028 89
imp 11820 12029
imp 568 12030
all 12031
all 12032
= 1327 700
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 698 12038
imp 12039 89
imp 12040 5715
imp 797 12041
imp 12033 12042
all 12043
all 12044
all 12045
imp 11843 585
imp 568 12047
all 12048
all 12049
imp 804 11763
imp 797 12051
imp 12050 12052
all 12053
all 12054
all 12055
all 12056
= 2375 782
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 779 12062
imp 12063 89
imp 12064 585
imp 568 12065
all 12066
all 12067
= 2111 578
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
imp 575 12073
imp 12074 89
imp 804 12075
imp 797 12076
imp 12068 12077
all 12078
all 12079
all 12080
all 12081
all 12082
spec 813 1274 1518
spec 12083 780 12084
spec 12057 569 12085
spec 12046 252 12086
spec 12022 3507 12087
spec 12014 127 12088
spec 12007 17 12089
mp 11973 12090 1518
mp 10633 12091 11966
mp 956 12092 1518
mp 3401 11969 12093
+ 957 1
= 12095 3686
imp 12096 89
all 12097
imp 12098 89
+ 8134 1
= 12100 3807
imp 12101 89
all 12102
imp 12103 89
* 8134 780
s 12105
= 7 12106
imp 12107 89
all 12108
imp 12109 89
* 1 12106
+ 12111 5
= 1274 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12110 12117
imp 12118 89
= 7 11432
imp 12120 89
all 12121
imp 12122 89
+ 11437 5
= 1334 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12123 12129
imp 12130 89
imp 12119 12131
imp 12104 12132
imp 11767 12133
spec 11828 618 11948
spec 12134 5 12135
mp 11744 12136 1518
= 12100 6
imp 12138 89
all 12139
imp 12140 89
imp 8425 12141
spec 175 618 1518
spec 12142 1341 12143
mp 11396 12144 1518
mp 12099 12137 12145
mp 972 12146 1518
mp 2781 12094 12147
* 8134 576
s 12149
= 7 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 5
= 747 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
imp 12163 11460
imp 12104 12164
imp 11977 12165
spec 12014 618 12088
spec 12166 1 12167
mp 11973 12168 1518
mp 12099 12169 12145
mp 987 12170 1518
mp 3413 12148 12171
intro 12172
= 5841 2002
imp 12174 89
all 12175
imp 12176 89
+ 569 1
= 12178 5
imp 12179 89
all 12180
imp 12181 89
= 252 1
imp 12183 89
imp 12184 8425
imp 12182 12185
spec 210 127 1518
spec 12186 1341 12187
= 1005 6
imp 12189 89
all 12190
imp 12191 89
imp 12192 12182
spec 325 127 1518
spec 12193 1341 12194
mp 10633 12195 1518
mp 12177 12188 12196
mp 11392 12197 1518
mp 11396 12173 12198
mp 994 1518 12199
intro 12200
= 1 5
= 3685 974
imp 12203 89
all 12204
imp 12205 89
+ 979 1341
= 576 12207
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 12206 12212
imp 12213 89
= 169 12150
imp 12215 89
all 12216
imp 12217 89
+ 12155 17
= 747 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12218 12224
imp 12225 89
imp 12163 104
imp 12226 12227
* 1075 747
s 12229
= 169 12230
imp 12231 89
all 12232
imp 12233 89
* 1 12230
+ 12235 17
= 780 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12234 12241
imp 12242 89
= 7 12230
imp 12244 89
all 12245
imp 12246 89
+ 12235 5
= 780 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12247 12253
imp 12254 89
imp 12255 104
imp 12243 12256
all 12257
spec 5323 618 5344
spec 12258 1 12259
spec 12228 1334 12260
mp 987 12261 1518
+ 3686 1
s 6
* 12264 576
s 12265
= 12263 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 2002
= 747 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
subst 4724 127 1341 1518 4726
subst 12279 1341 127 12280 1518
mp 12214 12262 12281
refl 1
law 12283
subst 12202 1 1334 12282 12284
= 1 4732
= 1341 127
imp 12287 89
imp 12286 12288
imp 12289 89
* 988 1334
s 12291
+ 12292 1
= 12293 959
imp 12294 89
all 12295
imp 12296 89
+ 964 12291
= 780 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12297 12303
imp 12304 89
= 722 12106
imp 12306 89
all 12307
imp 12308 89
+ 12111 112
= 1274 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
imp 12119 4731
imp 12317 12318
* 1075 1274
s 12320
= 169 12321
imp 12322 89
all 12323
imp 12324 89
* 1 12321
+ 12326 17
= 1327 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12325 12332
imp 12333 89
= 7 12321
imp 12335 89
all 12336
imp 12337 89
+ 12326 5
= 1327 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12338 12344
imp 12345 89
imp 12346 104
imp 12334 12347
all 12348
spec 5435 618 5456
spec 12349 5 12350
spec 12319 11063 12351
mp 972 12352 1518
* 988 1341
s 12354
+ 12355 1
* 12264 780
s 12357
= 12356 12358
imp 12359 89
all 12360
imp 12361 89
* 1 12358
+ 12363 12354
= 1274 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12362 12369
imp 12370 89
subst 12371 1341 127 12280 1518
mp 12305 12353 12372
refl 5
law 12374
subst 6814 5 11063 12373 12375
= 12291 4799
imp 12377 12288
imp 12378 89
= 3506 943
imp 12380 89
all 12381
imp 12382 89
+ 948 1334
= 576 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12383 12389
imp 12390 89
= 619 11979
imp 12392 89
all 12393
imp 12394 89
+ 11984 127
= 747 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12395 12401
imp 12402 89
imp 11992 5263
imp 12403 12404
* 1006 747
s 12406
= 169 12407
imp 12408 89
all 12409
imp 12410 89
* 1 12407
+ 12412 17
= 780 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12411 12418
imp 12419 89
= 7 12407
imp 12421 89
all 12422
imp 12423 89
+ 12412 5
= 780 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
imp 12432 104
imp 12420 12433
all 12434
spec 5323 127 5344
spec 12435 17 12436
spec 12405 1357 12437
mp 956 12438 1518
= 3685 5176
imp 12440 89
all 12441
imp 12442 89
+ 5181 1341
= 747 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12443 12449
imp 12450 89
* 3686 1274
s 12452
= 3506 12453
imp 12454 89
all 12455
imp 12456 89
* 1 12453
+ 12458 1334
= 1327 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12457 12464
imp 12465 89
= 12263 3686
imp 12467 89
all 12468
imp 12469 89
+ 3807 1
= 12471 3807
imp 12472 89
all 12473
imp 12474 89
* 3807 1327
s 12476
= 7 12477
imp 12478 89
all 12479
imp 12480 89
* 1 12477
+ 12482 5
= 922 12483
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 12481 12488
imp 12489 89
* 3807 576
s 12491
= 7 12492
imp 12493 89
all 12494
imp 12495 89
* 1 12492
+ 12497 5
= 747 12498
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 12496 12503
imp 12504 89
imp 12490 12505
imp 12475 12506
spec 11972 1341 1518
spec 12507 1357 12508
spec 92 3507 1518
mp 12470 12509 12510
mp 12466 12511 1518
subst 12451 1341 127 12280 12512
mp 12391 12439 12513
refl 17
law 12515
subst 991 17 1357 12514 12516
= 12291 12291
= 1341 1
imp 12519 89
imp 12518 12520
imp 12521 89
= 3685 928
imp 12523 89
all 12524
imp 12525 89
+ 933 1341
= 780 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12526 12532
imp 12533 89
= 921 11773
imp 12535 89
all 12536
imp 12537 89
+ 11778 252
= 1274 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12538 12544
imp 12545 89
imp 11786 4723
imp 12546 12547
* 1006 1274
s 12549
= 169 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 17
= 1327 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
= 7 12550
imp 12564 89
all 12565
imp 12566 89
+ 12555 5
= 1327 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12567 12573
imp 12574 89
imp 12575 104
imp 12563 12576
all 12577
spec 5435 127 5456
spec 12578 112 12579
spec 12548 1334 12580
mp 941 12581 1518
= 12263 5159
imp 12583 89
all 12584
imp 12585 89
+ 5164 2002
= 1274 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12586 12592
imp 12593 89
* 3686 922
s 12595
= 3685 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 1341
= 1357 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
* 3807 1357
s 12610
= 7 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 5
= 1334 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
* 3807 780
s 12625
= 7 12626
imp 12627 89
all 12628
imp 12629 89
* 1 12626
+ 12631 5
= 1274 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12630 12637
imp 12638 89
imp 12624 12639
imp 12475 12640
spec 11743 1341 1518
spec 12641 1334 12642
mp 12470 12643 12510
mp 12609 12644 1518
subst 12594 1341 127 12280 12645
mp 12534 12582 12646
refl 112
law 12648
subst 1473 112 1334 12647 12649
= 1334 1334
= 11063 11063
refl 11063
law 12653
mp 12652 1518 12654
refl 1334
law 12656
mp 12651 12655 12657
intro 12658
subst 12522 1334 112 12650 12659
subst 12379 1357 17 12517 12660
subst 12290 11063 5 12376 12661
subst 4943 1334 1 12285 12662
mp 994 1518 12663
intro 12664
mp 11392 12201 12665
intro 12666
dne 12667
intro 12668
intro 12669
intro 12670
intro 12671
intro 12672
gen 12673
gen 12674
gen 12675
gen 12676
gen 12677
mp 10639 1518 12678
mp 10657 1518 1518
mp 10672 12680 1518
intro 12681
mp 10675 12679 12682
intro 12683
mp 10678 11390 12684
intro 12685
mp 10681 11359 12686
intro 12687
mp 10684 11328 12688
intro 12689
mp 11326 11327 12690
intro 12691
mp 11219 11220 12692
intro 12693
mp 11177 11178 12694
intro 12695
intro 12696
mp 10946 1518 1518
intro 12698
intro 12699
mp 10948 1518 12700
intro 12701
dne 12702
mp 10946 12697 12703
intro 12704
mp 10672 1518 1518
intro 12706
intro 12707
mp 10948 1518 12708
intro 12709
dne 12710
mp 10672 12705 12711
intro 12712
mp 10949 12713 1518
mp 11120 1518 12714
intro 12715
gen 12716
mp 10951 1518 12717
intro 12718
dne 12719
mp 11052 1518 12720
intro 12721
gen 12722
mp 10954 10984 12723
intro 12724
dne 12725
intro 12726
mp 10711 1518 1518
intro 12728
intro 12729
mp 10713 1518 12730
intro 12731
dne 12732
mp 10711 12727 12733
intro 12734
mp 10708 1518 1518
intro 12736
intro 12737
mp 10713 1518 12738
intro 12739
dne 12740
mp 10708 12735 12741
intro 12742
mp 10714 12743 1518
mp 10939 1518 12744
intro 12745
gen 12746
mp 10716 1518 12747
intro 12748
dne 12749
mp 10871 1518 12750
intro 12751
gen 12752
mp 10719 10803 12753
intro 12754
dne 12755
intro 12756
mp 1036 1518 1518
intro 12758
intro 12759
mp 1038 1518 12760
intro 12761
dne 12762
mp 1036 12757 12763
intro 12764
mp 1021 1518 1518
intro 12766
intro 12767
mp 1038 1518 12768
intro 12769
dne 12770
mp 1021 12765 12771
intro 12772
mp 1039 1518 1518
intro 12774
intro 12775
mp 1041 1518 12776
intro 12777
dne 12778
mp 1039 12773 12779
intro 12780
mp 1004 1518 1518
intro 12782
intro 12783
mp 1041 1518 12784
intro 12785
dne 12786
mp 1004 12781 12787
intro 12788
mp 1042 1518 1518
intro 12790
intro 12791
mp 1044 1518 12792
intro 12793
dne 12794
mp 1042 12789 12795
intro 12796
mp 1044 1518 4419
intro 12798
dne 12799
mp 920 12797 12800
intro 12801
mp 1045 1518 1518
intro 12803
intro 12804
mp 1047 1518 12805
intro 12806
dne 12807
mp 1045 12802 12808
intro 12809
mp 1047 1518 4435
intro 12811
dne 12812
mp 908 12810 12813
intro 12814
mp 1048 12815 1518
mp 10696 1518 12816
intro 12817
gen 12818
mp 1050 1518 12819
intro 12820
dne 12821
mp 10629 1518 12822
intro 12823
gen 12824
mp 1053 1518 12825
intro 12826
dne 12827
mp 10562 1518 12828
intro 12829
gen 12830
mp 1056 1518 12831
intro 12832
dne 12833
mp 10512 1518 12834
intro 12835
gen 12836
mp 1059 1518 12837
intro 12838
dne 12839
intro 12840
gen 12841
gen 12842
gen 12843
mp 1133 10489 12844
intro 12845
imp 1211 89
all 12847
imp 12848 89
imp 891 12849
all 12850
imp 1183 89
all 12852
imp 12853 89
ind 891
spec 12852 51 1518
spec 287 1 1518
mp 287 12856 12857
intro 12858
mp 12854 12855 12859
imp 9076 1231
all 12861
all 12862
* 957 5
s 12864
= 722 12865
imp 12866 89
all 12867
imp 12868 89
* 1 12865
+ 12870 112
= 17 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12869 12876
imp 12877 89
imp 12878 89
imp 12863 12879
imp 12880 89
imp 12881 89
imp 232 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
* 1 17
spec 12891 12894 1518
* 112 569
s 12896
+ 12897 1
= 12898 12865
imp 12899 89
all 12900
imp 12901 89
+ 12870 12896
= 17 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 12902 12908
imp 12909 89
imp 12910 89
imp 12863 12911
imp 12912 89
imp 12913 89
imp 232 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 1261 12922
imp 740 8862
all 12924
all 12925
imp 12926 834
imp 12927 89
imp 12928 89
imp 232 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 850 8862
all 12938
all 12939
* 112 576
s 12941
+ 12942 1
= 12943 859
imp 12944 89
all 12945
imp 12946 89
+ 864 12941
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 12955 89
imp 12940 12956
imp 12957 89
imp 12958 89
imp 232 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12937 12967
all 12968
spec 887 17 1518
spec 12969 5 12970
spec 12923 1 12971
mp 845 12972 1518
mp 884 12895 12973
intro 12974
mp 12893 1518 12975
intro 12976
gen 12977
mp 890 1518 12978
intro 12979
dne 12980
intro 12981
gen 12982
mp 12851 12860 12983
gen 12984
mp 893 12846 12985
intro 12986
* 127 569
s 12988
+ 12989 1
= 12990 12865
imp 12991 89
all 12992
imp 12993 89
+ 12870 12988
= 17 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 12994 13000
imp 13001 89
imp 13002 89
imp 12863 13003
imp 13004 89
imp 13005 89
imp 232 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
= 169 1299
imp 13015 89
all 13016
imp 13017 89
imp 13018 8862
all 13019
all 13020
* 252 576
s 13022
+ 13023 1
* 8134 5
s 13025
= 13024 13026
imp 13027 89
all 13028
imp 13029 89
* 1 13026
+ 13031 13022
= 17 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13030 13037
imp 13038 89
imp 13039 89
imp 13021 13040
imp 13041 89
imp 13042 89
imp 232 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 2323 251
imp 13018 13052
all 13053
all 13054
imp 13055 89
imp 13039 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
= 722 1092
imp 13064 89
all 13065
imp 13066 89
+ 1097 112
= 17 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13067 13073
imp 13074 89
imp 585 251
imp 9115 13076
all 13077
all 13078
imp 13079 89
imp 13075 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
* 17 127
= 780 749
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 746 13094
imp 13095 89
imp 13096 251
imp 740 13097
all 13098
all 13099
imp 13100 89
imp 736 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
all 13109
all 13110
spec 772 5 1518
spec 13111 1 13112
spec 770 356 13113
spec 13088 13089 13114
imp 9115 8900
all 13116
all 13117
* 569 747
s 13119
+ 13120 1
= 13121 1092
imp 13122 89
all 13123
imp 13124 89
+ 1097 13119
= 17 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13125 13131
imp 13132 89
imp 13133 89
imp 13118 13134
imp 13135 89
imp 13136 89
imp 232 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 4489 8968
all 13146
all 13147
* 576 780
s 13149
+ 13150 1
= 13151 4495
imp 13152 89
all 13153
imp 13154 89
+ 4500 13149
= 17 13156
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13155 13161
imp 13162 89
imp 13163 89
imp 13148 13164
imp 13165 89
imp 13166 89
imp 232 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
= 112 225
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 223 13180
imp 13181 89
= 252 8892
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 8891 13187
imp 13188 89
imp 8945 13189
imp 9115 13190
all 13191
all 13192
= 112 13126
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
imp 13125 13198
imp 13199 89
imp 13200 89
imp 13193 13201
imp 13202 89
imp 13203 89
imp 13182 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
spec 13173 5 1518
spec 13207 1 1518
= 289 846
imp 13212 89
all 13213
imp 13214 89
= 289 1006
imp 13216 89
all 13217
imp 13218 89
imp 11348 9448
imp 13219 13220
spec 13054 0 1518
spec 13221 51 13222
spec 293 252 1518
mp 13215 13223 13224
mp 908 13225 1518
mp 232 1518 13226
= 5 576
imp 13228 89
* 256 252
s 13230
= 8849 13231
imp 13232 89
all 13233
imp 13234 89
* 1 13231
+ 13236 8847
= 569 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13235 13242
imp 13243 89
+ 256 1
= 13245 1299
imp 13246 89
all 13247
imp 13248 89
+ 9094 1
= 13250 1974
imp 13251 89
all 13252
imp 13253 89
* 9094 569
s 13255
= 7 13256
imp 13257 89
all 13258
imp 13259 89
* 1 13256
+ 13261 5
= 576 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13260 13267
imp 13268 89
* 9094 127
s 13270
= 7 13271
imp 13272 89
all 13273
imp 13274 89
* 1 13271
+ 13276 5
= 252 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13275 13282
imp 13283 89
imp 13269 13284
imp 13254 13285
* 1 747
imp 756 2323
imp 4489 13288
all 13289
spec 13290 6 1518
spec 13286 13287 13291
= 13250 6
imp 13293 89
all 13294
imp 13295 89
imp 9153 13296
spec 175 6 1518
spec 13297 576 13298
mp 1690 13299 1518
mp 13249 13292 13300
= 722 780
imp 13302 89
all 13303
imp 13304 89
* 356 569
s 13306
= 7 13307
imp 13308 89
all 13309
imp 13310 89
* 1 13307
+ 13312 5
= 576 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13311 13318
imp 13319 89
= 8887 13256
imp 13321 89
all 13322
imp 13323 89
+ 13261 8885
= 576 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13324 13330
imp 13331 89
imp 13320 13332
imp 13305 13333
* 256 576
s 13335
= 8955 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 8953
= 747 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
imp 756 13349
imp 1278 13350
all 13351
spec 13352 5 1518
spec 13334 1 13353
mp 1690 13354 1518
all 13290
imp 5485 790
all 13357
all 13358
= 722 1974
imp 13360 89
all 13361
imp 13362 89
imp 681 13320
imp 13363 13364
imp 13359 13365
imp 10763 756
imp 10735 13367
all 13368
all 13369
imp 2323 756
imp 4489 13371
imp 13370 13372
all 13373
imp 11740 789
imp 568 13375
all 13376
all 13377
imp 585 789
imp 797 13379
imp 13378 13380
all 13381
all 13382
= 1274 578
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
imp 575 13388
imp 13389 89
imp 5654 13390
imp 568 13391
all 13392
all 13393
= 747 700
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 698 13399
imp 13400 89
imp 13401 10763
imp 797 13402
imp 13394 13403
all 13404
all 13405
all 13406
imp 5593 585
imp 568 13408
all 13409
all 13410
imp 804 11740
imp 797 13412
imp 13411 13413
all 13414
all 13415
all 13416
all 13417
= 1334 782
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 779 13423
imp 13424 89
imp 13425 585
imp 568 13426
all 13427
all 13428
= 922 578
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 575 13434
imp 13435 89
imp 804 13436
imp 797 13437
imp 13429 13438
all 13439
all 13440
all 13441
all 13442
all 13443
spec 813 252 1518
spec 13444 127 13445
spec 13418 112 13446
spec 13407 17 13447
spec 13383 1006 13448
spec 13374 5 13449
spec 13366 1 13450
mp 13356 13451 1518
mp 13018 13452 1518
mp 251 13453 1518
mp 2323 13355 13454
mp 13244 13301 13455
intro 13456
= 25 747
imp 13458 89
all 13459
imp 13460 89
imp 4731 89
imp 13462 9153
imp 121 13463
spec 210 5 1518
spec 13464 576 13465
= 722 6
imp 13467 89
all 13468
imp 13469 89
imp 13470 121
spec 325 5 1518
spec 13471 576 13472
mp 13018 13473 1518
mp 13461 13466 13474
mp 13229 13475 1518
mp 1690 13457 13476
mp 8861 1518 13477
intro 13478
* 17 1274
s 13480
+ 13481 1
* 12264 127
s 13483
= 13482 13484
imp 13485 89
all 13486
imp 13487 89
* 1 13484
+ 13489 13480
= 252 13490
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13488 13495
imp 13496 89
subst 6814 5 576 1518 12375
* 5489 127
s 13499
= 8887 13500
imp 13501 89
all 13502
imp 13503 89
* 1 13500
+ 13505 8885
= 252 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13504 13511
imp 13512 89
= 7 10268
imp 13514 89
all 13515
imp 13516 89
+ 10273 5
= 127 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 13517 13523
imp 13524 89
* 1974 127
s 13526
= 3203 13527
imp 13528 89
all 13529
imp 13530 89
* 1 13527
+ 13532 747
= 252 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13531 13538
imp 13539 89
= 7 13527
imp 13541 89
all 13542
imp 13543 89
+ 13532 5
= 252 13545
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
imp 13544 13550
imp 13551 89
imp 13552 5964
imp 13540 13553
* 2083 252
s 13555
= 169 13556
imp 13557 89
all 13558
imp 13559 89
* 1 13556
+ 13561 17
= 569 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13560 13567
imp 13568 89
= 7 13556
imp 13570 89
all 13571
imp 13572 89
+ 13561 5
= 569 13574
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 13573 13579
imp 13580 89
imp 13581 104
imp 13569 13582
all 13583
= 169 13307
imp 13585 89
all 13586
imp 13587 89
+ 13312 17
= 576 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13588 13594
imp 13595 89
imp 13320 104
imp 13596 13597
all 13598
all 13599
= 747 519
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 517 13605
imp 13606 89
= 747 674
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 673 13612
imp 13613 89
imp 13614 104
imp 13607 13615
all 13616
all 13617
all 13618
spec 687 112 1518
spec 13619 17 13620
spec 13600 576 13621
spec 13584 569 13622
spec 13554 1 13623
* 1299 252
s 13625
= 1298 13626
imp 13627 89
all 13628
imp 13629 89
* 1 13626
+ 13631 576
= 569 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13630 13637
imp 13638 89
= 3203 1299
imp 13640 89
all 13641
imp 13642 89
= 3063 1974
imp 13644 89
all 13645
imp 13646 89
* 1974 569
s 13648
= 7 13649
imp 13650 89
all 13651
imp 13652 89
* 1 13649
+ 13654 5
= 576 13655
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 13653 13660
imp 13661 89
imp 13662 13552
imp 13647 13663
spec 13290 576 1518
spec 13664 569 13665
spec 92 1006 1518
mp 13643 13666 13667
mp 13639 13668 1518
mp 10281 13624 13669
= 169 482
imp 13671 89
all 13672
imp 13673 89
* 1 482
+ 13675 17
= 252 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13674 13681
imp 13682 89
subst 13683 5 576 1518 1518
mp 13525 13670 13684
subst 13513 569 1 13685 1518
subst 13497 576 5 13498 13686
mp 8861 1518 13687
intro 13688
mp 13229 13479 13689
intro 13690
dne 13691
intro 13692
intro 13693
gen 13694
gen 13695
mp 13021 1518 13696
mp 13039 13697 1518
intro 13698
mp 13042 13227 13699
intro 13700
mp 13045 13211 13701
intro 13702
mp 13209 13210 13703
intro 13704
intro 13705
mp 13055 1518 1518
intro 13707
intro 13708
mp 13057 1518 13709
intro 13710
dne 13711
mp 13055 13706 13712
intro 13713
mp 13039 1518 1518
intro 13715
intro 13716
mp 13057 1518 13717
intro 13718
dne 13719
mp 13039 13714 13720
intro 13721
mp 13058 13722 1518
mp 13175 1518 13723
intro 13724
gen 13725
mp 13060 1518 13726
intro 13727
dne 13728
mp 13145 1518 13729
intro 13730
gen 13731
mp 13063 13115 13732
intro 13733
dne 13734
intro 13735
mp 736 1518 1518
intro 13737
intro 13738
mp 835 1518 13739
intro 13740
dne 13741
mp 736 13736 13742
intro 13743
mp 833 1518 1518
intro 13745
intro 13746
mp 835 1518 13747
intro 13748
dne 13749
mp 833 13744 13750
intro 13751
mp 836 1518 1518
intro 13753
intro 13754
mp 838 1518 13755
intro 13756
dne 13757
mp 836 13752 13758
intro 13759
mp 838 1518 9398
intro 13761
dne 13762
mp 232 13760 13763
intro 13764
mp 839 13765 1518
mp 13051 1518 13766
intro 13767
gen 13768
mp 841 1518 13769
intro 13770
dne 13771
mp 13014 1518 13772
intro 13773
gen 13774
mp 844 1518 13775
intro 13776
dne 13777
intro 13778
gen 13779
gen 13780
gen 13781
mp 888 12987 13782
intro 13783
* 356 576
s 13785
= 7 13786
imp 13787 89
all 13788
imp 13789 89
* 1 13786
+ 13791 5
= 747 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13790 13797
imp 13798 89
imp 13799 89
all 13800
imp 789 89
all 13802
imp 13803 89
= 1274 244
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 242 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
all 13814
spec 393 569 1518
spec 13815 252 13816
spec 13804 5 13817
= 169 13786
imp 13819 89
all 13820
imp 13821 89
+ 13791 17
= 747 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
* 618 747
s 13831
= 7 13832
imp 13833 89
all 13834
imp 13835 89
* 1 13832
+ 13837 5
= 780 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13836 13843
imp 13844 89
* 618 569
s 13846
= 169 13847
imp 13848 89
all 13849
imp 13850 89
* 1 13847
+ 13852 17
= 576 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
= 7 13847
imp 13861 89
all 13862
imp 13863 89
+ 13852 5
= 576 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13864 13870
imp 13871 89
imp 13872 104
imp 13860 13873
* 620 576
s 13875
= 169 13876
imp 13877 89
all 13878
imp 13879 89
* 1 13876
+ 13881 17
= 747 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13880 13887
imp 13888 89
= 7 13876
imp 13890 89
all 13891
imp 13892 89
+ 13881 5
= 747 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13901 104
imp 13889 13902
all 13903
* 356 747
s 13905
= 169 13906
imp 13907 89
all 13908
imp 13909 89
* 1 13906
+ 13911 17
= 780 13912
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13910 13917
imp 13918 89
= 7 13906
imp 13920 89
all 13921
imp 13922 89
+ 13911 5
= 780 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 104
imp 13919 13932
all 13933
all 13934
= 1274 519
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 517 13940
imp 13941 89
= 1274 674
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 673 13947
imp 13948 89
imp 13949 104
imp 13942 13950
all 13951
all 13952
all 13953
spec 687 252 1518
spec 13954 127 13955
spec 13935 17 13956
spec 13904 1 13957
spec 13874 5 13958
= 722 127
imp 13960 89
all 13961
imp 13962 89
= 619 252
imp 13964 89
all 13965
imp 13966 89
imp 13845 13872
imp 13967 13968
imp 740 13367
all 13970
spec 13971 17 1518
spec 13969 1 13972
mp 13963 13973 1518
mp 13799 13974 1518
mp 9093 13959 13975
mp 9286 13976 1518
subst 13845 1 5 13977 1518
mp 13830 1518 13978
intro 13979
gen 13980
mp 13801 13818 13981
intro 13982
dne 13983
intro 13984
intro 13985
intro 13986
gen 13987
gen 13988
gen 13989
gen 13990
gen 13991
gen 13992
gen 13993
mp 814 13784 13994
intro 13995
imp 421 341
imp 302 13997
all 13998
+ 252 17
+ 14000 1
= 14001 5
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13999 14006
imp 14007 89
imp 14008 89
imp 302 14009
imp 14010 89
imp 14011 89
all 14012
+ 569 112
+ 14014 1
= 14015 5
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 344 14020
imp 14021 89
imp 14022 89
imp 302 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
spec 354 113 1518
spec 14028 5 14029
= 619 1236
imp 14031 89
all 14032
imp 14033 89
+ 1241 127
= 17 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14034 14040
imp 14041 89
imp 1215 10736
all 14043
all 14044
imp 14045 89
imp 14042 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 756 707
imp 740 14055
all 14056
all 14057
imp 14058 89
all 14059
= 5841 5
imp 14061 89
all 14062
imp 14063 89
= 8 252
imp 14065 89
all 14066
imp 14067 89
imp 14068 341
imp 302 14069
all 14070
imp 789 707
imp 1215 14072
all 14073
all 14074
imp 14075 89
all 14076
imp 14077 89
imp 12182 14078
imp 14071 14079
imp 302 14080
= 9136 5
imp 14082 89
all 14083
imp 14084 89
imp 10763 707
imp 568 14086
all 14087
all 14088
imp 14089 89
all 14090
imp 14091 89
imp 14085 14092
imp 344 14093
imp 302 14094
all 14095
= 1327 578
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 575 14101
imp 14102 89
imp 14103 707
imp 568 14104
all 14105
all 14106
imp 14107 89
all 14108
imp 14109 89
imp 9149 14110
imp 344 14111
imp 302 14112
all 14113
all 14114
spec 720 127 1518
spec 14115 112 14116
spec 14096 17 14117
spec 14081 1 14118
mp 302 14119 1518
mp 13999 14120 1518
= 5841 14000
imp 14122 89
all 14123
imp 14124 89
= 12178 14014
imp 14126 89
all 14127
imp 14128 89
imp 14019 12182
imp 14129 14130
= 9136 17
imp 14132 89
all 14133
imp 14134 89
imp 108 14085
imp 14135 14136
all 14137
+ 127 5
spec 125 127 1518
spec 14138 14139 14140
spec 14131 1 14141
= 14139 14139
spec 14123 5 1518
refl 14139
law 14145
mp 14143 14144 14146
intro 14147
mp 14125 14142 14148
mp 14005 14149 1518
mp 14064 14121 14150
= 921 1695
imp 14152 89
all 14153
imp 14154 89
+ 1700 252
= 17 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14155 14161
imp 14162 89
imp 1690 10764
all 14164
all 14165
imp 14166 89
imp 14163 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
* 620 112
s 14176
= 619 14177
imp 14178 89
all 14179
imp 14180 89
* 1 14177
+ 14182 127
= 5 14183
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 14181 14188
imp 14189 89
= 127 2316
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 2314 14195
imp 14196 89
= 112 2316
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 2314 14202
imp 14203 89
imp 14197 14204
imp 1215 14205
all 14206
all 14207
imp 14208 89
imp 14190 14209
imp 14210 89
imp 14211 89
all 14212
imp 14068 473
imp 302 14214
all 14215
= 8 569
imp 14217 89
all 14218
imp 14219 89
imp 14220 554
imp 302 14221
all 14222
* 846 127
s 14224
= 169 14225
imp 14226 89
all 14227
imp 14228 89
* 1 14225
+ 14230 17
= 5 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
imp 14229 14236
imp 14237 89
= 252 578
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 575 14243
imp 14244 89
imp 14245 592
imp 1690 14246
all 14247
all 14248
imp 14249 89
imp 14238 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 337 14255
imp 14223 14256
imp 550 14257
imp 337 425
imp 302 14259
all 14260
= 5 9279
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 9278 14266
imp 14267 89
= 569 749
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 746 14273
imp 14274 89
= 112 749
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 746 14280
imp 14281 89
imp 14275 14282
imp 568 14283
all 14284
all 14285
imp 14286 89
imp 14268 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 421 14292
imp 14261 14293
imp 417 14294
all 14295
spec 608 1 1518
spec 607 5 14297
spec 14296 112 14298
spec 14258 17 14299
mp 298 14300 1518
mp 14216 14301 1518
= 14015 17
imp 14303 89
all 14304
imp 14305 89
= 113 14014
imp 14307 89
all 14308
imp 14309 89
+ 576 127
= 128 14311
imp 14312 89
all 14313
imp 14314 89
+ 14311 1
= 14316 5
imp 14317 89
all 14318
imp 14319 89
imp 14320 692
imp 14315 14321
= 5841 17
imp 14323 89
all 14324
imp 14325 89
imp 108 14064
imp 14326 14327
all 14328
spec 125 17 1518
spec 14329 14000 14330
spec 14322 5 14331
+ 17 252
= 14333 14000
spec 14308 252 1518
+ 1 112
= 113 14336
spec 15 17 1518
spec 14337 252 14338
mp 14334 14335 14339
intro 14340
mp 14310 14332 14341
mp 14306 14342 1518
mp 117 14302 14343
= 1005 1023
imp 14345 89
all 14346
imp 14347 89
+ 1028 569
= 17 14349
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 14348 14354
imp 14355 89
imp 11740 251
imp 1765 14357
all 14358
all 14359
imp 14360 89
imp 14356 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
spec 14367 1 1518
imp 789 14204
imp 1215 14371
all 14372
all 14373
imp 14374 89
imp 14190 14375
imp 14376 89
spec 14170 17 1518
mp 14190 1518 1518
= 252 13313
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 13311 14384
imp 14385 89
= 127 13313
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 13311 14391
imp 14392 89
imp 14386 14393
imp 9144 14394
= 252 749
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 746 14400
imp 14401 89
imp 14275 14402
imp 1765 14403
all 14404
spec 14405 5 1518
spec 14395 1 14406
mp 1215 14407 1518
imp 5319 14386
imp 9144 14409
imp 11740 14275
imp 1765 14411
all 14412
spec 14413 5 1518
spec 14410 1 14414
mp 1215 14415 1518
mp 789 14416 1518
mp 14197 14408 14417
intro 14418
intro 14419
gen 14420
gen 14421
mp 14374 14379 14422
intro 14423
mp 14377 14378 14424
intro 14425
mp 14172 14370 14426
intro 14427
intro 14428
mp 14208 1518 1518
intro 14430
intro 14431
mp 14210 1518 14432
intro 14433
dne 14434
mp 14208 14429 14435
intro 14436
intro 14379
intro 14438
mp 14210 1518 14439
intro 14440
dne 14441
mp 14190 14437 14442
intro 14443
mp 14211 14444 1518
mp 14369 1518 14445
intro 14446
gen 14447
mp 14213 14344 14448
intro 14449
dne 14450
mp 14175 1518 14451
intro 14452
gen 14453
mp 14060 14151 14454
intro 14455
dne 14456
intro 14457
mp 14005 1518 1518
intro 14459
intro 14460
mp 14007 1518 14461
intro 14462
dne 14463
mp 14005 14458 14464
intro 14465
mp 13999 1518 1518
intro 14467
intro 14468
mp 14007 1518 14469
intro 14470
dne 14471
mp 13999 14466 14472
intro 14473
mp 14008 1518 1518
intro 14475
intro 14476
mp 14010 1518 14477
intro 14478
dne 14479
mp 14008 14474 14480
intro 14481
mp 302 1518 1518
intro 14483
intro 14484
mp 14010 1518 14485
intro 14486
dne 14487
mp 302 14482 14488
intro 14489
mp 14011 14490 1518
mp 14054 1518 14491
intro 14492
gen 14493
mp 14013 14030 14494
intro 14495
dne 14496
gen 14497
gen 14498
gen 14499
gen 14500
mp 773 13996 14501
intro 14502
= 169 127
imp 14504 89
all 14505
imp 14506 89
imp 756 14204
imp 14507 14508
all 14509
all 14510
imp 14511 89
all 14512
imp 14513 89
imp 337 14514
all 14515
= 25 17
imp 14517 89
all 14518
imp 14519 89
spec 14515 5 1518
spec 92 5 1518
mp 14520 14521 14522
intro 14523
= 169 618
imp 14525 89
all 14526
imp 14527 89
imp 14528 14508
all 14529
all 14530
imp 14531 89
all 14532
imp 14533 89
imp 480 14534
imp 14515 14535
all 14536
= 2 17
imp 14538 89
all 14539
imp 14540 89
imp 236 708
all 14542
all 14543
imp 14544 89
all 14545
imp 14546 89
imp 14541 14547
ind 14515
= 0 244
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 242 14554
imp 14555 89
imp 2323 14556
imp 236 14557
all 14558
all 14559
spec 14545 0 1518
= 169 17
imp 14562 89
all 14563
imp 14564 89
spec 181 5 1518
= 722 0
imp 14567 89
all 14568
imp 14569 89
imp 97 9153
imp 14570 14571
spec 9166 0 9167
spec 14572 5 14573
mp 236 14574 1518
spec 97 5 1518
mp 14541 14575 14576
mp 14565 14566 14577
intro 14578
dne 14579
intro 14580
intro 14581
gen 14582
gen 14583
mp 14560 14561 14584
intro 14585
intro 14586
mp 14548 14549 14587
mp 337 1518 1518
= 169 620
imp 14590 89
all 14591
imp 14592 89
imp 789 592
imp 14593 14594
all 14595
all 14596
imp 14597 89
all 14598
imp 14599 89
imp 13320 89
all 14601
imp 756 89
all 14603
imp 14604 89
= 780 244
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 242 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
all 14615
spec 393 252 1518
spec 14616 127 14617
spec 14605 5 14618
imp 10763 14282
imp 850 14620
all 14621
all 14622
imp 14623 89
all 14624
imp 14625 89
* 618 252
s 14627
= 169 14628
imp 14629 89
all 14630
imp 14631 89
* 1 14628
+ 14633 17
= 5 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14632 14639
imp 14640 89
imp 14402 14282
imp 740 14642
all 14643
all 14644
imp 14645 89
imp 14641 14646
imp 14647 89
imp 14648 89
all 14649
= 289 252
imp 14651 89
all 14652
imp 14653 89
= 59 569
imp 14655 89
all 14656
imp 14657 89
imp 14068 14658
imp 302 14659
all 14660
= 169 943
imp 14662 89
all 14663
imp 14664 89
+ 948 17
= 5 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14665 14671
imp 14672 89
= 569 782
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 779 14678
imp 14679 89
= 112 782
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 779 14685
imp 14686 89
imp 14680 14687
imp 1215 14688
all 14689
all 14690
imp 14691 89
imp 14673 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14068 14697
imp 14661 14698
imp 14654 14699
= 289 569
imp 14701 89
all 14702
imp 14703 89
= 59 576
imp 14705 89
all 14706
imp 14707 89
imp 337 14708
imp 302 14709
all 14710
= 5 13823
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 13822 14716
imp 14717 89
= 576 10756
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 10754 14723
imp 14724 89
= 112 10756
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 10754 14730
imp 14731 89
imp 14725 14732
imp 568 14733
all 14734
all 14735
imp 14736 89
imp 14718 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14220 14742
imp 14711 14743
imp 14704 14744
all 14745
= 747 578
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 575 14751
imp 14752 89
imp 14753 592
imp 568 14754
all 14755
all 14756
imp 14757 89
imp 564 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 337 14763
imp 557 14764
imp 550 14765
all 14766
all 14767
spec 608 5 1518
spec 14768 112 14769
spec 14746 17 14770
spec 14700 1 14771
mp 417 14772 1518
= 8 576
imp 14774 89
all 14775
imp 14776 89
imp 14777 14658
imp 302 14778
spec 14779 1 1518
mp 302 14780 1518
= 128 569
imp 14782 89
all 14783
imp 14784 89
= 25 252
imp 14786 89
all 14787
imp 14788 89
imp 14064 108
imp 14789 14790
spec 125 1 1518
spec 124 112 14792
spec 14791 252 14793
mp 421 14794 1518
mp 14785 14795 1518
mp 14220 14781 14796
intro 14797
intro 14798
gen 14799
mp 428 14773 14800
= 9136 127
imp 14802 89
all 14803
imp 14804 89
imp 9149 108
imp 13461 14806
spec 124 569 14792
spec 14807 112 14808
* 618 576
s 14810
= 7 14811
imp 14812 89
all 14813
imp 14814 89
* 1 14811
+ 14816 5
= 747 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14815 14822
imp 14823 89
= 8 747
imp 14825 89
all 14826
imp 14827 89
imp 14824 14828
= 8 780
imp 14830 89
all 14831
imp 14832 89
imp 789 14833
all 14834
= 8 1274
imp 14836 89
all 14837
imp 14838 89
imp 13811 14839
all 14840
all 14841
spec 613 569 1518
spec 14842 252 14843
spec 14835 17 14844
spec 14829 1 14845
mp 13320 14846 1518
mp 14777 14809 14847
mp 14805 14848 1518
mp 421 14801 14849
imp 11740 14687
imp 9076 14851
all 14852
all 14853
imp 14854 89
all 14855
imp 14856 89
spec 14855 1 1518
= 722 576
imp 14859 89
all 14860
imp 14861 89
= 569 13924
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 13923 14867
imp 14868 89
= 127 13924
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
imp 13923 14874
imp 14875 89
imp 14869 14876
imp 14862 14877
= 252 10756
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 10754 14883
imp 14884 89
imp 14725 14885
imp 1690 14886
all 14887
spec 14888 5 1518
spec 14878 1 14889
mp 740 14890 1518
* 356 1274
s 14892
= 7 14893
imp 14894 89
all 14895
imp 14896 89
* 1 14893
+ 14898 5
= 1327 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14897 14904
imp 14905 89
imp 14906 14869
imp 14862 14907
imp 5654 14725
imp 1690 14909
all 14910
spec 14911 5 1518
spec 14908 1 14912
mp 740 14913 1518
mp 10763 14914 1518
mp 14402 14891 14915
intro 14916
= 25 569
imp 14918 89
all 14919
imp 14920 89
spec 13464 252 13465
spec 13471 252 13472
mp 850 14923 1518
mp 14921 14922 14924
mp 5553 14925 1518
mp 740 14917 14926
mp 14282 1518 14927
intro 14928
* 6 747
s 14930
= 169 14931
imp 14932 89
all 14933
imp 14934 89
* 1 14931
+ 14936 17
= 127 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 14935 14942
imp 14943 89
subst 6814 5 252 1518 12375
= 127 12425
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 12424 14950
imp 14951 89
= 619 11773
imp 14953 89
all 14954
imp 14955 89
+ 11778 127
= 1274 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14956 14962
imp 14963 89
= 921 12550
imp 14965 89
all 14966
imp 14967 89
+ 12555 252
= 1327 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14968 14974
imp 14975 89
imp 12575 4723
imp 14976 14977
* 1299 1327
s 14979
= 169 14980
imp 14981 89
all 14982
imp 14983 89
* 1 14980
+ 14985 17
= 922 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14984 14991
imp 14992 89
= 7 14980
imp 14994 89
all 14995
imp 14996 89
+ 14985 5
= 922 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14997 15003
imp 15004 89
imp 15005 104
imp 14993 15006
all 15007
* 356 922
s 15009
= 169 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 17
= 1357 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
= 7 15010
imp 15024 89
all 15025
imp 15026 89
+ 15015 5
= 1357 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 15027 15033
imp 15034 89
imp 15035 104
imp 15023 15036
all 15037
all 15038
= 1334 519
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 517 15044
imp 15045 89
= 1334 674
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 673 15051
imp 15052 89
imp 15053 104
imp 15046 15054
all 15055
all 15056
all 15057
spec 687 780 1518
spec 15058 747 15059
spec 15039 252 15060
spec 15008 112 15061
spec 14978 1 15062
mp 14964 15063 1518
mp 11786 15064 1518
subst 14952 112 1 15065 1518
intro 15066
* 6 1274
s 15068
= 169 15069
imp 15070 89
all 15071
imp 15072 89
* 1 15069
+ 15074 17
= 1327 15075
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 15073 15080
imp 15081 89
refl 252
law 15083
subst 5064 252 5 14945 15084
subst 15082 5 252 15085 1518
mp 11786 15067 15086
subst 14944 252 5 14945 15087
mp 14282 1518 15088
intro 15089
mp 5553 14929 15090
intro 15091
dne 15092
intro 15093
intro 15094
gen 15095
gen 15096
mp 14623 14858 15097
intro 15098
intro 15099
mp 14645 1518 1518
intro 15101
intro 15102
mp 14647 1518 15103
intro 15104
dne 15105
mp 14645 15100 15106
intro 15107
mp 14641 1518 1518
intro 15109
intro 15110
mp 14647 1518 15111
intro 15112
dne 15113
mp 14641 15108 15114
intro 15115
mp 14648 15116 1518
mp 14857 1518 15117
intro 15118
gen 15119
mp 14650 14850 15120
intro 15121
dne 15122
mp 14626 1518 15123
intro 15124
gen 15125
mp 14602 14619 15126
intro 15127
dne 15128
mp 14600 1518 15129
intro 15130
gen 15131
mp 14513 14589 15132
intro 15133
dne 15134
intro 15135
= 25 168
imp 15137 89
all 15138
imp 15139 89
imp 186 108
imp 15140 15141
spec 124 193 14792
spec 15142 17 15143
spec 102 1 1518
mp 102 15144 15145
mp 480 15146 1518
mp 337 15136 15147
intro 15148
intro 15149
gen 15150
mp 14537 14588 15151
mp 14516 14524 15152
intro 15153
intro 15154
intro 15155
gen 15156
gen 15157
gen 15158
gen 15159
mp 721 14503 15160
intro 15161
+ 527 5
= 15163 252
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 673 15168
imp 15169 89
+ 527 17
= 15171 252
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 517 15176
imp 15177 89
= 722 14628
imp 15179 89
all 15180
imp 15181 89
* 14628 1
+ 15183 112
= 15184 569
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
imp 15182 15189
imp 15190 89
= 7 14628
imp 15192 89
all 15193
imp 15194 89
+ 15183 5
= 15196 569
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 15195 15201
imp 15202 89
imp 15203 4731
imp 15191 15204
* 943 1
+ 15206 17
= 15207 576
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 14665 15212
imp 15213 89
= 7 943
imp 15215 89
all 15216
imp 15217 89
+ 15206 5
= 15219 576
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15218 15224
imp 15225 89
imp 15226 104
imp 15214 15227
all 15228
= 644 747
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 643 15234
imp 15235 89
= 362 747
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 360 15241
imp 15242 89
imp 15243 104
imp 15236 15244
all 15245
all 15246
spec 663 127 1518
spec 15247 237 15248
spec 15229 5 15249
spec 15205 1 15250
+ 14633 5
= 569 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15195 15257
imp 15258 89
imp 15259 15203
* 571 1
+ 15261 5
= 15262 576
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 575 15267
imp 15268 89
imp 585 15269
all 15270
= 747 244
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 242 15276
imp 15277 89
= 376 747
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 242 15283
imp 15284 89
imp 15278 15285
all 15286
all 15287
spec 668 127 1518
spec 15288 112 15289
spec 15271 17 15290
spec 15260 5 15291
mp 526 15292 1518
mp 15178 15251 15293
spec 15260 1 15291
mp 681 15295 1518
mp 15170 15294 15296
intro 15297
intro 15298
gen 15299
gen 15300
gen 15301
gen 15302
gen 15303
mp 688 15162 15304
intro 15305
mp 242 1518 1518
intro 15307
intro 15308
mp 250 1518 15309
intro 15310
dne 15311
mp 242 1518 15312
mp 248 1518 1518
intro 15314
intro 15315
mp 250 1518 15316
intro 15317
dne 15318
spec 15173 1 1518
* 485 5
+ 15321 17
= 15322 1
subst 4724 127 244 1518 4726
= 15322 42
= 527 518
spec 66 238 1518
spec 15326 1 15327
refl 376
law 15329
subst 15325 375 243 15328 15330
subst 15323 244 127 15324 15331
mp 377 15320 15332
intro 15333
mp 15175 1518 15334
intro 15335
gen 15336
mp 247 15319 15337
intro 15338
dne 15339
mp 380 15313 15340
intro 15341
intro 15342
gen 15343
gen 15344
gen 15345
gen 15346
mp 669 15306 15347
intro 15348
imp 630 89
all 15350
= 112 17
+ 625 17
= 626 15353
+ 1 127
= 15355 14336
= 127 112
imp 15356 15357
+ 1 252
= 15359 13
= 252 5
imp 15360 15361
all 15362
spec 46 112 1518
spec 15363 17 15364
spec 15358 625 15365
+ 8922 127
= 15367 1
* 620 1
+ 15369 112
+ 8922 112
= 15370 15371
imp 337 4731
imp 121 15373
spec 214 5 1518
spec 15374 1 15375
= 722 620
imp 15377 89
all 15378
imp 15379 89
= 619 846
imp 15381 89
all 15382
imp 15383 89
+ 1235 112
= 15385 569
+ 15369 127
= 15387 569
imp 15388 204
imp 15386 15389
imp 15384 15390
= 921 1006
imp 15392 89
all 15393
imp 15394 89
+ 1694 127
= 15396 576
* 846 1
+ 15398 252
= 15399 576
imp 15400 204
imp 15397 15401
imp 15395 15402
all 15403
= 1005 1299
imp 15405 89
all 15406
imp 15407 89
+ 1022 252
= 15409 747
* 1006 1
+ 15411 17
= 15412 747
imp 15413 204
imp 15410 15414
imp 15408 15415
all 15416
all 15417
= 619 1974
imp 15419 89
all 15420
imp 15421 89
+ 1300 112
= 15423 780
* 1299 1
+ 15425 17
= 15426 780
imp 15427 204
imp 15424 15428
imp 15422 15429
all 15430
all 15431
all 15432
= 626 1274
= 629 1274
imp 15435 204
imp 15434 15436
imp 624 15437
all 15438
all 15439
all 15440
all 15441
spec 638 252 1518
spec 15442 127 15443
spec 15433 17 15444
spec 15418 112 15445
spec 15404 1 15446
spec 15391 5 15447
mp 15380 15448 1518
mp 630 15449 1518
mp 627 15450 1518
mp 108 15376 15451
= 921 846
imp 15453 89
all 15454
imp 15455 89
= 15367 569
= 15370 569
imp 15458 337
imp 15457 15459
imp 15456 15460
= 1005 1006
imp 15462 89
all 15463
imp 15464 89
+ 1694 252
= 15466 576
+ 15398 127
= 15468 576
imp 15469 204
imp 15467 15470
imp 15465 15471
all 15472
= 1298 1299
imp 15474 89
all 15475
imp 15476 89
+ 1022 569
= 15478 747
imp 15479 15414
imp 15477 15480
all 15481
all 15482
spec 15433 112 15444
spec 15483 17 15484
spec 15473 5 15485
spec 15461 1 15486
mp 624 15487 1518
mp 627 15488 1518
mp 630 15489 1518
mp 204 15452 15490
subst 6814 5 1 15491 12375
subst 12202 1 5 15492 12284
refl 15353
law 15494
subst 15372 5 1 15493 15495
= 1 15385
refl 629
law 15498
subst 15497 629 252 1518 15499
subst 5974 629 15353 15496 15500
subst 15368 252 15353 15501 1518
mp 15354 15366 15502
mp 15352 1518 15503
intro 15504
gen 15505
mp 15351 1518 15506
intro 15507
dne 15508
mp 37 1518 15509
intro 15510
gen 15511
mp 647 1518 15512
intro 15513
dne 15514
intro 15515
mp 655 1518 1518
intro 15517
intro 15518
mp 657 1518 15519
intro 15520
dne 15521
mp 655 15516 15522
intro 15523
mp 360 1518 1518
intro 15525
intro 15526
mp 657 1518 15527
intro 15528
dne 15529
mp 360 15524 15530
intro 15531
mp 658 15532 1518
intro 15533
mp 648 1518 1518
intro 15535
intro 15536
mp 650 1518 15537
intro 15538
dne 15539
mp 648 15534 15540
intro 15541
mp 643 1518 1518
intro 15543
intro 15544
mp 650 1518 15545
intro 15546
dne 15547
mp 643 15542 15548
intro 15549
mp 651 15550 1518
intro 15551
intro 15552
gen 15553
gen 15554
gen 15555
gen 15556
mp 664 15349 15557
intro 15558
s 15367
+ 15560 1
= 15561 15367
imp 15562 89
all 15563
imp 15564 89
spec 181 626 1518
+ 15385 1
= 15567 15367
imp 15568 89
all 15569
imp 15570 89
= 15561 15385
imp 15572 89
all 15573
imp 15574 89
+ 9324 252
s 15576
+ 15577 1
* 846 17
+ 15579 127
= 15578 15580
imp 15581 89
all 15582
imp 15583 89
+ 15580 1
= 15585 5
imp 15586 89
all 15587
imp 15588 89
= 15578 5
imp 15590 89
all 15591
imp 15592 89
imp 15589 15593
imp 15584 15594
* 1006 127
+ 15596 569
s 15597
+ 15598 1
= 15599 17
imp 15600 89
all 15601
imp 15602 89
= 15599 5
imp 15604 89
all 15605
imp 15606 89
imp 108 15607
imp 15603 15608
all 15609
s 626
spec 125 15611 1518
spec 15610 629 15612
spec 15595 626 15613
+ 8922 620
+ 15615 1
= 15616 15385
imp 15617 89
all 15618
imp 15619 89
= 15561 15615
imp 15621 89
all 15622
imp 15623 89
+ 9324 846
= 15578 15625
imp 15626 89
all 15627
imp 15628 89
+ 15625 1
= 15630 5
imp 15631 89
all 15632
imp 15633 89
imp 15634 15593
imp 15629 15635
+ 625 618
spec 15610 15637 15612
spec 15636 629 15638
+ 8922 618
+ 15640 1
= 15641 15615
imp 15642 89
all 15643
imp 15644 89
= 15561 15640
imp 15646 89
all 15647
imp 15648 89
+ 9324 620
= 15578 15650
imp 15651 89
all 15652
imp 15653 89
+ 15650 1
= 15655 5
imp 15656 89
all 15657
imp 15658 89
imp 15659 15593
imp 15654 15660
+ 625 356
spec 15610 15662 15612
spec 15661 15637 15663
= 15611 15662
= 15560 1
imp 15666 15593
spec 110 15611 1518
spec 15667 15662 15668
= 1 15640
addS 625 112
law 15671
refl 15662
law 15673
subst 15670 15662 15611 15672 15674
mp 15665 15669 15675
mp 15649 15664 15676
+ 8922 1
= 15678 8922
imp 15679 89
all 15680
imp 15681 89
+ 9324 1
= 15683 9324
imp 15684 89
all 15685
imp 15686 89
= 921 5
imp 15688 89
all 15689
imp 15690 89
+ 9324 5
= 15655 15692
imp 15693 89
all 15694
imp 15695 89
imp 15691 15696
imp 15687 15697
+ 15596 1
= 15699 15596
imp 15700 89
all 15701
imp 15702 89
+ 15596 17
+ 15704 1
+ 15596 5
= 15705 15706
imp 15707 89
all 15708
imp 15709 89
imp 108 15710
imp 15703 15711
all 15712
+ 13625 1
= 15714 112
imp 15715 89
all 15716
imp 15717 89
+ 13625 17
+ 15719 1
= 15720 135
imp 15721 89
all 15722
imp 15723 89
imp 108 15724
imp 15718 15725
all 15726
all 15727
spec 144 625 1518
spec 15728 625 15729
spec 15713 356 15730
spec 15698 618 15731
spec 92 625 1518
mp 15682 15732 15733
mp 624 15734 1518
mp 15645 15677 15735
mp 15624 15639 15736
+ 1235 1
= 15738 15385
imp 15739 89
all 15740
imp 15741 89
= 15616 1235
imp 15743 89
all 15744
imp 15745 89
= 15630 15579
imp 15747 89
all 15748
imp 15749 89
+ 15579 1
= 15751 5
imp 15752 89
all 15753
imp 15754 89
imp 15755 15634
imp 15750 15756
+ 15596 1006
+ 15758 1
= 15759 17
imp 15760 89
all 15761
imp 15762 89
= 15759 5
imp 15764 89
all 15765
imp 15766 89
imp 108 15767
imp 15763 15768
all 15769
spec 125 15637 1518
spec 15770 628 15771
spec 15757 629 15772
* 620 168
+ 15774 1
= 15775 1235
imp 15776 89
all 15777
imp 15778 89
= 15616 15774
imp 15780 89
all 15781
imp 15782 89
* 846 356
= 15630 15784
imp 15785 89
all 15786
imp 15787 89
+ 15784 1
= 15789 5
imp 15790 89
all 15791
imp 15792 89
imp 15793 15634
imp 15788 15794
* 618 6
spec 15770 15796 15771
spec 15795 628 15797
= 15637 15796
= 15615 1
imp 15800 15634
spec 110 15637 1518
spec 15801 15796 15802
= 1 15774
mulS 618 5
law 15805
refl 15796
law 15807
subst 15804 15796 15637 15806 15808
mp 15799 15803 15809
mp 15783 15798 15810
= 15789 1694
imp 15812 89
all 15813
imp 15814 89
imp 9153 15815
imp 9323 15816
= 1298 1006
imp 15818 89
all 15819
imp 15820 89
* 1006 17
+ 15822 1
= 15823 1022
imp 15824 89
all 15825
imp 15826 89
imp 108 15827
imp 15821 15828
all 15829
= 3203 112
imp 15831 89
all 15832
imp 15833 89
* 1299 17
+ 15835 1
= 15836 148
imp 15837 89
all 15838
imp 15839 89
imp 108 15840
imp 15834 15841
all 15842
all 15843
spec 157 618 1518
spec 15844 618 15845
spec 15830 6 15846
spec 15817 1 15847
mp 9319 15848 9357
mp 186 15849 1518
mp 15779 15811 15850
mp 15746 15773 15851
= 629 629
spec 15740 17 1518
mp 15853 15854 15499
intro 15855
mp 15742 15852 15856
mp 15620 15737 15857
mp 15575 15614 15858
= 629 626
= 15385 1
imp 15861 15589
spec 110 629 1518
spec 15862 626 15863
= 1 15367
refl 626
law 15866
subst 15865 626 252 1518 15867
subst 15861 252 626 15868 1518
mp 15860 15864 15869
mp 15571 15859 15870
mp 15565 15566 15871
intro 15872
imp 204 89
spec 616 1 1518
spec 615 5 15875
mp 15874 15876 1518
mp 186 15873 15877
intro 15878
dne 15879
intro 15880
intro 15881
intro 15882
gen 15883
gen 15884
gen 15885
gen 15886
gen 15887
gen 15888
mp 639 15559 15889
intro 15890
imp 12202 89
spec 210 1 1518
spec 209 5 15893
imp 345 337
spec 206 5 1518
spec 15895 1 15896
mp 200 15897 1518
mp 204 15894 15898
imp 4731 121
spec 110 5 1518
spec 15900 1 15901
subst 12202 1 5 1518 12284
mp 104 15902 15903
mp 108 1518 15904
intro 15905
mp 15892 15899 15906
intro 15907
gen 15908
gen 15909
mp 617 15891 15910
intro 15911
+ 5 243
= 15913 127
spec 14787 243 1518
* 5 485
+ 17 15916
= 15917 1
= 25 42
spec 15 5 1518
spec 15919 243 15920
subst 15918 244 127 15324 15921
mp 15914 15915 15922
intro 15923
mp 14789 1518 15924
intro 15925
gen 15926
mp 247 15319 15927
intro 15928
dne 15929
intro 15930
gen 15931
gen 15932
gen 15933
gen 15934
mp 614 15912 15935
intro 15936
= 7 127
imp 15938 89
all 15939
imp 15940 89
* 6 252
s 15942
* 15943 1
* 14628 17
s 15945
= 15944 15946
imp 15947 89
all 15948
imp 15949 89
imp 15941 15950
all 15951
imp 15952 89
all 15953
imp 204 425
imp 302 15955
all 15956
* 6 569
s 15958
* 15959 1
* 13307 17
s 15961
= 15960 15962
imp 15963 89
all 15964
imp 15965 89
imp 480 15966
all 15967
imp 15968 89
all 15969
imp 15970 89
imp 15957 15971
imp 417 15972
spec 499 17 1518
spec 15973 5 15974
mp 550 15975 1518
mp 557 15976 1518
+ 14633 112
= 5 15978
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15182 15983
imp 15984 89
imp 756 14282
imp 740 15986
all 15987
all 15988
imp 15989 89
imp 15985 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
s 15321
* 484 252
+ 15997 17
* 15996 15998
+ 252 15999
= 16000 519
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 517 16005
imp 16006 89
* 943 112
s 16008
* 942 576
+ 16010 127
* 16009 16011
+ 576 16012
= 16013 578
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 575 16018
imp 16019 89
imp 585 16020
imp 568 16021
all 16022
all 16023
imp 16024 89
imp 16007 16025
imp 16026 89
s 375
* 237 127
+ 16029 5
* 16028 16030
+ 127 16031
spec 15993 16032 1518
= 25 484
imp 16034 89
all 16035
imp 16036 89
imp 121 13470
spec 175 5 1518
spec 16038 237 16039
= 128 484
imp 16041 89
all 16042
imp 16043 89
= 25 127
imp 16045 89
all 16046
imp 16047 89
= 113 252
imp 16049 89
all 16050
imp 16051 89
imp 14064 121
imp 16052 16053
= 128 17
imp 16055 89
all 16056
imp 16057 89
imp 108 692
imp 16058 16059
all 16060
spec 125 5 1518
spec 16061 112 16062
spec 16054 237 16063
mp 16048 16064 1518
+ 5894 1
= 16066 484
imp 16067 89
all 16068
imp 16069 89
= 128 5894
imp 16071 89
all 16072
imp 16073 89
= 5841 2957
imp 16075 89
all 16076
imp 16077 89
+ 2957 1
= 16079 5
imp 16080 89
all 16081
imp 16082 89
imp 16083 14064
imp 16078 16084
= 12178 17
imp 16086 89
all 16087
imp 16088 89
imp 108 12182
imp 16089 16090
all 16091
spec 125 112 1518
spec 16092 894 16093
spec 16085 237 16094
= 112 894
imp 4723 14064
spec 110 112 1518
spec 16097 894 16098
= 1 5894
spec 56 112 1518
refl 894
law 16102
subst 16100 894 112 16101 16103
mp 16096 16099 16104
mp 16074 16095 16105
= 128 127
imp 16107 89
all 16108
imp 16109 89
= 289 356
imp 16111 89
all 16112
imp 16113 89
= 289 618
imp 16115 89
all 16116
imp 16117 89
= 16079 625
imp 16119 89
all 16120
imp 16121 89
imp 14064 16122
imp 16118 16123
= 289 620
imp 16125 89
all 16126
imp 16127 89
+ 9032 1
= 16129 1235
imp 16130 89
all 16131
imp 16132 89
imp 108 16133
imp 16128 16134
all 16135
= 16129 148
imp 16137 89
all 16138
imp 16139 89
imp 108 16140
imp 550 16141
all 16142
all 16143
spec 157 51 1518
spec 16144 168 16145
spec 16136 112 16146
spec 16124 112 16147
spec 293 17 1518
mp 16114 16148 16149
spec 92 112 1518
mp 16110 16150 16151
mp 16070 16106 16152
mp 16044 16065 16153
mp 16037 16040 16154
mp 517 1518 16155
* 1 16030
+ 16157 127
* 16158 238
+ 16159 5
= 16032 16160
spec 16002 16158 1518
s 527
* 16163 15998
+ 252 16164
* 1 15998
+ 16166 252
* 16167 485
+ 16168 17
= 16165 16169
s 15183
* 14627 569
+ 16172 5
* 16171 16173
+ 569 16174
* 1 16173
+ 16176 569
* 16177 14628
+ 16178 5
= 16175 16179
all 16180
s 15206
* 942 17
+ 16183 5
* 16182 16184
+ 17 16185
* 1 16184
+ 16187 17
* 16188 943
+ 16189 5
= 16186 16190
all 16191
all 16192
spec 512 237 1518
spec 16193 127 16194
spec 16181 5 16195
spec 16170 1 16196
mp 16161 16162 16197
intro 16198
mp 16004 16156 16199
intro 16200
mp 16007 1518 16201
= 15261 16012
imp 16203 89
all 16204
imp 16205 89
* 13786 1
= 16207 5
imp 16208 89
all 16209
imp 16210 89
+ 747 5
= 16212 13823
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 13822 16217
imp 16218 89
imp 16211 16219
imp 13830 16220
+ 16172 112
* 15946 16222
= 169 13832
imp 16224 89
all 16225
imp 16226 89
+ 13837 17
= 780 16228
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 16227 16233
imp 16234 89
* 13832 1
= 16236 5
imp 16237 89
all 16238
imp 16239 89
+ 780 5
= 16241 16228
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16227 16246
imp 16247 89
imp 16240 16248
imp 16235 16249
all 16250
* 5294 1
= 16252 5
imp 16253 89
all 16254
imp 16255 89
+ 1274 5
= 16257 5300
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
imp 5298 16262
imp 16263 89
imp 16256 16264
imp 5307 16265
all 16266
all 16267
+ 1327 5
= 16269 519
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 517 16274
imp 16275 89
imp 531 16276
imp 5330 16277
all 16278
all 16279
all 16280
spec 545 569 1518
spec 16281 252 16282
spec 16268 5 16283
spec 16251 1 16284
spec 16221 16223 16285
mp 585 16286 1518
= 15261 16009
imp 16288 89
all 16289
imp 16290 89
* 11979 127
s 16292
= 16207 16293
imp 16294 89
all 16295
imp 16296 89
* 16293 5
= 16207 16298
imp 16299 89
all 16300
imp 16301 89
imp 16297 16302
= 16236 17
imp 16304 89
all 16305
imp 16306 89
= 16236 69
imp 16308 89
all 16309
imp 16310 89
imp 16307 16311
all 16312
spec 322 15943 1518
spec 16313 15946 16314
spec 16303 16222 16315
= 7 569
imp 16317 89
all 16318
imp 16319 89
* 5176 1
= 16321 16293
imp 16322 89
all 16323
imp 16324 89
imp 16320 16325
spec 16326 5 1518
mp 568 16327 1518
mp 16291 16316 16328
mp 16206 16287 16329
intro 16330
intro 16331
gen 16332
gen 16333
mp 16024 16202 16334
intro 16335
mp 16027 16033 16336
intro 16337
mp 15995 1518 16338
intro 16339
gen 16340
mp 15954 15977 16341
intro 16342
dne 16343
intro 16344
intro 16345
intro 16346
gen 16347
gen 16348
gen 16349
gen 16350
mp 609 15937 16351
intro 16352
mp 517 1518 1518
intro 16354
intro 16355
mp 525 1518 16356
intro 16357
dne 16358
mp 517 1518 16359
mp 523 1518 1518
intro 16361
intro 16362
mp 525 1518 16363
intro 16364
dne 16365
+ 569 17
= 16367 15978
imp 16368 89
all 16369
imp 16370 89
= 15183 17
imp 16372 89
all 16373
+ 576 112
+ 948 127
= 16375 16376
imp 16377 89
all 16378
imp 16379 89
* 8 14628
+ 16381 112
= 16367 16382
spec 16378 8 1518
* 18 943
+ 16385 127
= 14336 16386
* 5 14628
+ 16388 112
refl 569
law 16390
subst 7734 569 16389 1518 16391
* 17 943
+ 16393 127
+ 16394 1
= 16395 16386
* 943 5
= 1 16397
refl 15183
law 16399
subst 16398 15183 17 1518 16400
subst 991 17 15183 16401 12516
+ 16394 16397
= 16403 1
* 127 252
* 1 16405
* 5 16405
+ 253 112
+ 16407 16408
+ 5 16409
+ 5946 16410
+ 16406 16411
+ 1 16412
= 1 16386
= 16386 1
+ 16407 253
+ 5 16416
+ 5946 16417
+ 16406 16418
+ 1 16419
+ 16420 112
* 252 569
* 5 16422
* 17 16422
* 17 569
+ 16424 16425
+ 17 16426
+ 1141 16427
+ 16423 16428
+ 5 16429
+ 16430 127
= 16431 1
+ 16419 112
+ 1 16433
+ 16429 127
+ 5 16435
= 16436 8
= 16435 1
+ 16418 112
+ 16406 16439
+ 16428 127
+ 16423 16441
+ 16423 1
= 16442 16443
= 16441 1
+ 16417 112
+ 5946 16446
+ 16427 127
+ 1141 16448
+ 1141 1
= 16449 16450
= 16448 1
+ 16416 112
+ 5 16453
+ 16426 127
+ 17 16455
= 16456 25
+ 16426 1
+ 16425 1
+ 16424 16459
= 16458 16460
* 569 576
* 112 16462
+ 16463 5
+ 16464 1
+ 16463 8
= 16465 16466
all 16467
spec 23 16407 1518
spec 16468 253 16469
spec 16461 112 16470
refl 16454
law 16472
subst 16457 16453 16409 16471 16473
+ 16427 1
+ 17 16458
= 16475 16476
+ 112 8
= 159 16478
all 16479
spec 23 5 1518
spec 16480 16416 16481
spec 16477 112 16482
subst 16452 16454 16410 16474 16483
refl 16447
law 16485
subst 16451 16446 16410 16484 16486
+ 16428 1
+ 1141 16475
= 16488 16489
* 17 576
+ 16491 5
+ 16492 1
+ 16491 8
= 16493 16494
all 16495
spec 23 5946 1518
spec 16496 16417 16497
spec 16490 112 16498
subst 16445 16447 16411 16487 16499
refl 16440
law 16501
subst 16444 16439 16411 16500 16502
+ 16429 1
+ 16423 16488
= 16504 16505
* 17 16462
+ 16507 5
+ 16508 1
+ 16507 8
= 16509 16510
all 16511
spec 23 16406 1518
spec 16512 16418 16513
spec 16506 112 16514
subst 16438 16440 16412 16503 16515
refl 16434
law 16517
subst 16437 16433 16412 16516 16518
+ 16430 1
+ 5 16504
= 16520 16521
spec 23 1 1518
spec 22 16419 16523
spec 16522 112 16524
subst 16432 16434 16413 16519 16525
= 16386 15355
= 16385 1
+ 16405 252
+ 51 16529
* 13 16530
+ 5 17
+ 16422 569
+ 51 16533
* 16532 16534
= 16535 1
+ 16406 5946
+ 1 16537
+ 16538 16417
+ 16423 1141
+ 5 16540
+ 16541 16427
= 16542 1
+ 16537 16417
+ 1 16544
+ 16540 16427
+ 5 16546
= 16547 8
+ 16540 1
+ 16423 16450
= 16549 16550
spec 16512 5946 16513
spec 16551 16417 16552
refl 16545
law 16554
subst 16548 16544 16419 16553 16555
+ 16541 1
+ 5 16549
= 16557 16558
spec 22 16537 16523
spec 16559 16417 16560
subst 16543 16545 16420 16556 16561
* 1 16530
* 5 16530
+ 16563 16564
* 5 16534
* 17 16534
+ 16566 16567
= 16568 1
+ 16538 16564
+ 16541 16567
= 16571 16557
= 16567 1
* 5 51
* 5 16529
+ 16574 16575
* 17 51
* 17 16533
+ 16577 16578
= 16579 1
+ 5 16575
+ 17 16578
= 16582 25
+ 16422 1
* 17 16584
+ 16424 70
= 16585 16586
* 112 8
+ 148 311
= 16588 16589
all 16590
spec 74 5 1518
spec 16591 16405 16592
spec 16587 252 16593
refl 16581
law 16595
subst 16583 16575 16416 16594 16596
+ 1 16578
= 16579 16598
spec 53 5 1518
refl 16576
law 16601
subst 16599 16574 5 16600 16602
subst 16580 16581 16417 16597 16603
* 17 289
+ 16577 70
= 16605 16606
spec 16591 51 16592
spec 16607 16529 16608
subst 16573 16576 16417 16604 16609
refl 16570
law 16611
subst 16572 16564 16417 16610 16612
+ 1 16567
= 16568 16614
= 16566 1
* 1 16529
+ 52 16617
* 5 16533
+ 16574 16619
= 16620 1
+ 1 16617
+ 5 16619
= 16623 8
* 5 16584
+ 16423 59
= 16625 16626
spec 74 1 1518
spec 73 16405 16628
spec 16627 252 16629
refl 16622
law 16631
subst 16624 16617 16537 16630 16632
+ 1 16619
= 16620 16634
spec 53 1 1518
refl 16618
law 16637
subst 16635 52 1 16636 16638
subst 16621 16622 16538 16633 16639
* 5 289
+ 16574 59
= 16641 16642
spec 73 51 16628
spec 16643 16529 16644
subst 16616 16618 16538 16640 16645
refl 16565
law 16647
subst 16615 16563 16538 16646 16648
subst 16569 16570 16539 16613 16649
* 16532 1
+ 59 70
= 16651 16652
spec 80 1 1518
spec 79 5 16654
spec 16653 16530 16655
subst 16536 16565 16539 16650 16656
subst 16536 16539 16420 16562 16657
* 13 14628
* 16532 943
= 16660 16651
= 943 1
+ 16529 51
+ 16533 51
= 16664 1
+ 51 252
+ 16405 16666
+ 16422 289
+ 51 16584
= 16668 16669
+ 16462 8
+ 16462 1
+ 5 16672
= 16671 16673
all 16674
spec 34 16405 1518
spec 16675 51 16676
spec 16670 252 16677
+ 252 51
+ 16405 16679
+ 569 51
+ 16422 16681
= 16682 16584
+ 1 569
= 12178 16684
spec 15 252 1518
spec 16685 51 16686
refl 16680
law 16688
subst 16683 16679 16666 16687 16689
+ 16533 1
+ 16422 12178
= 16691 16692
+ 16462 5
+ 16694 1
= 16695 16671
all 16696
spec 23 16405 1518
spec 16697 252 16698
spec 16693 51 16699
subst 16665 16680 16667 16690 16700
subst 16665 16667 16530 16678 16701
s 16529
= 1 16664
+ 16529 0
s 16705
+ 16533 0
s 16707
= 16708 193
add0 16529
law 16710
refl 16706
law 16712
subst 16709 16705 16529 16711 16713
addS 16529 0
law 16715
subst 16665 16706 16703 16714 16716
refl 16663
law 16718
subst 16704 16663 16703 16717 16719
= 943 193
= 942 1
+ 51 127
* 16723 252
* 16666 569
= 16725 1
+ 252 16405
spec 16685 16405 16686
+ 2957 16405
+ 2837 16422
+ 1 16422
= 16730 16731
spec 56 252 1518
refl 16729
law 16734
subst 16732 2957 252 16733 16735
* 16666 1
+ 55 5861
= 16737 16738
spec 5926 127 5927
spec 16739 252 16740
subst 16726 16729 16727 16736 16741
subst 16726 16727 16529 16728 16742
= 942 8983
= 620 1
+ 127 51
= 5841 15359
spec 15 127 1518
spec 16747 51 16748
= 1 16679
= 16679 1
+ 127 0
s 16752
+ 252 0
s 16754
= 16755 193
add0 127
law 16757
refl 16753
law 16759
subst 16756 16752 127 16758 16760
addS 127 0
law 16762
subst 16751 16753 618 16761 16763
refl 16746
law 16765
subst 16750 16746 618 16764 16766
subst 16745 16746 16723 16749 16767
refl 14627
law 16769
subst 16744 618 16723 16768 16770
subst 16722 16724 16529 16743 16771
refl 14628
law 16773
subst 16721 14627 16529 16772 16774
subst 16662 16703 16663 16720 16775
subst 16662 16663 16530 16702 16776
refl 16659
law 16778
subst 16661 14628 16530 16777 16779
= 16385 948
spec 15919 1 15920
refl 16381
law 16783
subst 16781 8 13 16782 16784
subst 16528 16659 16531 16780 16785
subst 16528 16531 16420 16658 16786
refl 16382
law 16788
subst 16527 16381 16420 16787 16789
subst 16415 16421 16413 16526 16790
subst 16414 16382 16413 16791 16789
+ 16410 16538
+ 16425 127
+ 16424 16794
+ 17 16795
+ 16796 16541
= 16797 1
+ 5946 16409
+ 16406 16799
+ 1 16800
+ 5 16801
+ 1141 16795
+ 16423 16803
+ 5 16804
+ 17 16805
= 16806 1
+ 5 16800
+ 1 16808
+ 17 16804
+ 5 16810
= 16811 8
= 16810 1
+ 5 16799
+ 16406 16814
+ 17 16803
+ 16423 16816
= 16817 16443
+ 17 16450
+ 1141 25
= 16819 16820
+ 5 113
= 16478 16822
all 16823
spec 34 5 1518
spec 16824 5946 16825
spec 16821 16409 16826
refl 16815
law 16828
subst 16818 16814 16411 16827 16829
+ 17 16443
+ 16423 25
= 16831 16832
spec 16824 16406 16825
spec 16833 16799 16834
subst 16813 16815 16412 16830 16835
refl 16809
law 16837
subst 16812 16808 16412 16836 16838
spec 16824 1 16825
spec 32 16800 16840
subst 16807 16809 16413 16839 16841
+ 16409 16538
+ 5 16843
+ 16795 16541
+ 17 16845
= 16846 25
= 16845 1
+ 5946 16408
+ 16406 16849
+ 1 16850
+ 16407 16851
+ 1141 16794
+ 16423 16853
+ 5 16854
+ 16424 16855
= 16856 1
+ 16407 16850
+ 1 16858
+ 16424 16854
+ 5 16860
= 16861 8
= 16860 1
+ 16407 16849
+ 16406 16864
+ 16424 16853
+ 16423 16866
= 16867 16443
+ 16424 16450
+ 16424 1
+ 1141 16870
= 16869 16871
+ 16463 1
+ 5 16873
= 16466 16874
all 16875
spec 34 16407 1518
spec 16876 5946 16877
spec 16872 16408 16878
refl 16865
law 16880
subst 16868 16864 16799 16879 16881
+ 16424 16443
+ 16423 16870
= 16883 16884
spec 16876 16406 16877
spec 16885 16849 16886
subst 16863 16865 16800 16882 16887
refl 16859
law 16889
subst 16862 16858 16800 16888 16890
+ 16424 8
+ 5 16870
= 16892 16893
spec 16876 1 16877
spec 16894 16850 16895
subst 16857 16859 16801 16891 16896
+ 16408 16538
+ 16407 16898
+ 16794 16541
+ 16424 16900
= 16901 16870
= 16900 1
+ 5946 112
+ 16406 16904
+ 1 16905
+ 253 16906
+ 1141 127
+ 16423 16908
+ 5 16909
+ 16425 16910
= 16911 1
+ 253 16905
+ 1 16913
+ 16425 16909
+ 5 16915
= 16916 8
= 16915 1
+ 253 16904
+ 16406 16919
+ 16425 16908
+ 16423 16921
= 16922 16443
+ 16425 16450
+ 1141 16459
= 16924 16925
+ 12941 8
+ 12941 1
+ 5 16928
= 16927 16929
all 16930
spec 34 253 1518
spec 16931 5946 16932
spec 16926 112 16933
refl 16920
law 16935
subst 16923 16919 16849 16934 16936
+ 16425 16443
+ 16423 16459
= 16938 16939
spec 16931 16406 16932
spec 16940 16904 16941
subst 16918 16920 16850 16937 16942
refl 16914
law 16944
subst 16917 16913 16850 16943 16945
+ 16425 8
+ 5 16459
= 16947 16948
spec 16931 1 16932
spec 16949 16905 16950
subst 16912 16914 16851 16946 16951
+ 112 16538
+ 253 16953
+ 127 16541
+ 16425 16955
= 16956 16459
= 16955 1
+ 112 16537
+ 1 16959
+ 127 16540
+ 5 16961
= 16962 8
= 16961 1
+ 112 5946
+ 16406 16965
+ 127 1141
+ 16423 16967
= 16968 16443
= 128 15355
spec 15 112 1518
spec 16970 5946 16971
refl 16966
law 16973
subst 16969 16965 16904 16972 16974
+ 127 16443
+ 16423 128
= 16976 16977
+ 252 8
+ 5 5841
= 16979 16980
all 16981
spec 34 112 1518
spec 16982 16406 16983
spec 16978 5946 16984
subst 16964 16966 16905 16975 16985
refl 16960
law 16987
subst 16963 16959 16905 16986 16988
+ 127 8
+ 5 128
= 16990 16991
spec 16982 1 16983
spec 16992 16537 16993
subst 16958 16960 16906 16989 16994
refl 16954
law 16996
subst 16957 16953 16906 16995 16997
+ 16794 1
+ 16425 128
= 16999 17000
+ 12941 5
+ 17002 1
= 17003 16927
all 17004
spec 23 253 1518
spec 17005 112 17006
spec 17001 16538 17007
subst 16903 16954 16907 16998 17008
subst 16903 16907 16851 16952 17009
refl 16899
law 17011
subst 16902 16898 16851 17010 17012
+ 16795 1
+ 16424 16999
= 17014 17015
spec 16468 16408 16469
spec 17016 16538 17017
subst 16848 16899 16852 17013 17018
subst 16848 16852 16801 16897 17019
refl 16844
law 17021
subst 16847 16843 16801 17020 17022
+ 16796 1
+ 17 17014
= 17024 17025
spec 16480 16409 16481
spec 17026 16538 17027
subst 16798 16844 16802 17023 17028
subst 16798 16802 16413 16842 17029
+ 16410 15183
+ 16796 16397
= 17032 17024
= 16397 1
* 16530 1
* 16534 5
= 17036 1
* 16529 1
+ 55 17038
* 16533 5
+ 218 17040
= 17041 1
+ 1 17038
+ 5 17040
= 17044 8
= 17040 1
* 16405 1
+ 17047 5861
* 16422 5
+ 17049 5865
= 17050 1
+ 16406 5861
+ 16423 5865
= 17053 16443
= 5866 8983
spec 66 252 1518
spec 17055 1 17056
refl 17052
law 17058
subst 17054 5861 5946 17057 17059
+ 1 5865
= 17050 17061
= 17049 1
* 127 5946
* 252 1141
= 17065 1
* 8877 252
* 253 1
* 5 5861
= 17068 17069
spec 86 1 1518
spec 85 127 17071
spec 17070 252 17072
* 127 1
* 17074 252
* 252 5
* 17076 569
= 17077 8983
= 5861 5946
spec 66 127 1518
spec 17079 1 17080
refl 17075
law 17082
subst 17078 17074 8877 17081 17083
= 1 17077
* 17076 1
* 252 59
= 17086 17087
* 5865 1
* 569 59
= 17089 17090
all 17091
spec 86 127 1518
spec 17092 1 17093
spec 17088 252 17094
subst 17085 17075 17064 17095 17083
subst 17066 17075 17067 17084 17096
subst 17066 17067 16406 17073 17097
* 127 5861
* 252 5865
= 17100 5861
refl 17099
law 17102
subst 17101 5861 5946 17057 17103
* 16422 1
* 252 5866
= 17105 17106
spec 17092 252 17093
spec 17107 1 17108
subst 17063 17099 17064 17104 17109
subst 17063 17064 16406 17098 17110
refl 17048
law 17112
subst 17062 17047 16406 17111 17113
subst 17051 17052 16537 17060 17114
* 16533 1
+ 17105 5866
= 17116 17117
* 16694 1
* 16462 1
+ 17120 59
= 17119 17121
all 17122
spec 80 16405 1518
spec 17123 252 17124
spec 17118 1 17125
subst 17046 17048 16537 17115 17126
refl 17043
law 17128
subst 17045 17038 16537 17127 17129
+ 1 17040
= 17041 17131
spec 56 1 1518
refl 17039
law 17134
subst 17132 55 1 17133 17135
subst 17042 17043 16538 17130 17136
* 16534 1
+ 55 17116
= 17138 17139
spec 5926 16529 5927
spec 17140 1 17141
subst 17037 17039 16538 17137 17142
= 16397 64
subst 17144 14628 16530 16777 16400
subst 17034 17035 16538 17143 17145
refl 17031
law 17147
subst 17033 15183 16538 17146 17148
+ 1 16397
= 16403 17150
= 16394 1
= 16394 15355
= 16393 1
= 16393 70
refl 16388
law 17156
subst 17155 14628 16530 16777 17157
subst 17154 16564 16417 16610 17158
refl 16389
law 17160
subst 17153 16388 16417 17159 17161
subst 17152 16446 16410 16484 17162
+ 16389 15183
refl 17164
law 17165
subst 17151 16389 16410 17163 17166
subst 16404 17031 16793 17149 17167
subst 16404 16793 16413 17030 17168
subst 16404 16413 16382 16792 17169
subst 16396 15183 17 16402 17170
subst 16387 16389 569 16392 17171
mp 16383 16384 17172
intro 17173
mp 16380 1518 17174
intro 17175
gen 17176
mp 16374 1518 17177
intro 17178
dne 17179
mp 16371 1518 17180
intro 17181
gen 17182
mp 522 16366 17183
intro 17184
dne 17185
mp 536 16360 17186
intro 17187
intro 17188
intro 17189
gen 17190
gen 17191
gen 17192
gen 17193
gen 17194
mp 546 16353 17195
intro 17196
* 127 112
+ 17198 17
* 723 17199
+ 112 17200
= 17201 1
* 5 112
* 1 17203
* 17 112
* 1 17205
* 112 112
* 17 17207
* 1 17208
+ 17 17205
+ 5 17210
+ 17209 17211
+ 17206 17212
+ 17204 17213
+ 64 17214
* 5 17199
+ 17216 112
* 17217 618
+ 17218 17
= 1 17219
= 17219 1
+ 17209 17210
+ 17206 17222
+ 17204 17223
+ 64 17224
+ 17225 5
* 5 17
* 5 13089
* 112 127
* 5 17229
* 127 127
* 112 17231
* 5 17232
+ 112 17229
+ 17233 17234
+ 17230 17235
+ 17228 17236
+ 17227 17237
+ 17238 17
= 17239 1
+ 17224 5
+ 64 17241
+ 17237 17
+ 17227 17243
+ 17227 1
= 17244 17245
= 17243 1
+ 17223 5
+ 17204 17248
+ 17236 17
+ 17228 17250
+ 17228 1
= 17251 17252
= 17250 1
+ 17222 5
+ 17206 17255
+ 17235 17
+ 17230 17257
+ 17230 1
= 17258 17259
= 17257 1
+ 17210 5
+ 17209 17262
+ 17234 17
+ 17233 17264
+ 17233 1
= 17265 17266
= 17264 1
+ 5 17205
+ 17 17269
+ 112 25
+ 17 113
= 17271 17272
all 16992
spec 34 17 1518
spec 17274 5 17275
spec 17273 17205 17276
+ 17205 5
+ 17 17278
+ 17229 17
+ 112 17280
= 17281 113
+ 17229 1
+ 1 17229
= 17283 17284
spec 15 17205 1518
spec 17285 5 17286
refl 17279
law 17288
subst 17282 17278 17269 17287 17289
+ 17234 1
+ 112 17283
= 17291 17292
+ 14139 1
= 17294 16990
all 17295
spec 23 17 1518
spec 17296 17205 17297
spec 17293 5 17298
subst 17268 17279 17270 17290 17299
subst 17268 17270 17211 17277 17300
refl 17263
law 17302
subst 17267 17262 17211 17301 17303
+ 17235 1
+ 17233 17291
= 17305 17306
* 252 252
* 127 17308
* 17 17309
+ 17310 5
+ 17311 1
+ 17310 8
= 17312 17313
all 17314
spec 23 17209 1518
spec 17315 17210 17316
spec 17307 5 17317
subst 17261 17263 17212 17304 17318
refl 17256
law 17320
subst 17260 17255 17212 17319 17321
+ 17236 1
+ 17230 17305
= 17323 17324
* 17 16405
+ 17326 5
+ 17327 1
+ 17326 8
= 17328 17329
all 17330
spec 23 17206 1518
spec 17331 17222 17332
spec 17325 5 17333
subst 17254 17256 17213 17322 17334
refl 17249
law 17336
subst 17253 17248 17213 17335 17337
+ 17237 1
+ 17228 17323
= 17339 17340
* 17 854
+ 17342 5
+ 17343 1
+ 17342 8
= 17344 17345
all 17346
spec 23 17204 1518
spec 17347 17223 17348
spec 17341 5 17349
subst 17247 17249 17214 17338 17350
refl 17242
law 17352
subst 17246 17241 17214 17351 17353
+ 17238 1
+ 17227 17339
= 17355 17356
+ 17278 1
+ 17205 8
= 17358 17359
all 17360
spec 23 64 1518
spec 17361 17224 17362
spec 17357 5 17363
subst 17240 17242 17215 17354 17364
= 17219 42
= 17218 1
+ 17206 17
+ 64 17368
+ 51 112
* 17369 17370
+ 17230 112
+ 17227 17372
* 17373 16723
= 17374 1
+ 64 17204
+ 17376 17223
+ 17227 17228
+ 17378 1
+ 17227 17252
= 17379 17380
spec 17361 17204 17362
spec 17381 17223 17382
* 64 17370
* 17368 17370
+ 17384 17385
* 17227 16723
* 17372 16723
+ 17387 17388
= 17389 1
+ 17376 17385
+ 17378 17388
= 17392 17379
= 17388 1
+ 17206 17209
+ 17395 17210
+ 17230 17233
+ 17397 1
+ 17230 17266
= 17398 17399
spec 17331 17209 17332
spec 17400 17210 17401
* 17206 17370
* 17 17370
+ 17403 17404
* 17230 16723
* 112 16723
+ 17406 17407
= 17408 1
+ 17395 17404
+ 17397 17407
= 17411 17398
= 17407 1
+ 16577 17205
* 112 51
+ 17415 17229
= 17416 17284
spec 53 17 1518
refl 17414
law 17419
subst 17417 16577 17 17418 17420
* 112 289
+ 17415 311
= 17422 17423
* 127 8
* 127 5
+ 17426 17074
= 17425 17427
all 17428
spec 74 17 1518
spec 17429 51 17430
spec 17424 112 17431
subst 17413 17414 17210 17421 17432
refl 17410
law 17434
subst 17412 17404 17210 17433 17435
+ 1 17407
= 17408 17437
= 17406 1
* 17206 51
* 17206 112
+ 17440 17441
* 17230 51
* 17230 127
+ 17443 17444
= 17445 1
+ 17206 17441
+ 17230 17444
= 17448 17259
= 17444 1
* 17205 112
* 1 17451
* 17229 127
* 5 17453
= 17454 59
* 17229 1
* 112 17074
= 17456 17457
* 17426 1
* 127 59
= 17459 17460
all 17461
spec 86 17 1518
spec 17462 112 17463
spec 17458 112 17464
refl 17452
law 17466
subst 17455 17451 17208 17465 17467
* 17230 1
* 5 17456
= 17469 17470
spec 85 17205 17071
spec 17471 112 17472
subst 17450 17452 17209 17468 17473
refl 17447
law 17475
subst 17449 17441 17209 17474 17476
+ 1 17444
= 17445 17478
spec 53 17206 1518
refl 17442
law 17481
subst 17479 17440 17206 17480 17482
subst 17446 17447 17395 17477 17483
* 17230 289
+ 17443 17469
= 17485 17486
* 17326 8
* 17326 5
* 17326 1
+ 17489 17490
= 17488 17491
all 17492
spec 74 17206 1518
spec 17493 51 17494
spec 17487 112 17495
subst 17439 17442 17395 17484 17496
refl 17405
law 17498
subst 17438 17403 17395 17497 17499
subst 17409 17410 17396 17436 17500
* 17372 1
+ 17469 311
= 17502 17503
* 17327 1
+ 17490 59
= 17505 17506
all 17507
spec 80 17206 1518
spec 17508 17 17509
spec 17504 17370 17510
subst 17394 17405 17396 17501 17511
subst 17394 17396 17223 17402 17512
refl 17391
law 17514
subst 17393 17385 17223 17513 17515
+ 1 17388
= 17389 17517
= 17387 1
* 64 51
* 64 112
+ 17520 17521
* 17227 51
* 17227 127
+ 17523 17524
= 17525 1
+ 64 17521
+ 17227 17524
= 17528 17245
* 17227 1
* 5 70
= 17530 17531
spec 85 5 17071
spec 17532 112 17533
refl 17527
law 17535
subst 17529 17521 17204 17534 17536
+ 1 17524
= 17525 17538
spec 53 64 1518
refl 17522
law 17541
subst 17539 17520 64 17540 17542
subst 17526 17527 17376 17537 17543
* 17227 289
+ 17523 17530
= 17545 17546
* 17205 8
* 17205 5
* 17205 1
+ 17549 17550
= 17548 17551
all 17552
spec 74 64 1518
spec 17553 51 17554
spec 17547 112 17555
subst 17519 17522 17376 17544 17556
refl 17386
law 17558
subst 17518 17384 17376 17557 17559
subst 17390 17391 17377 17516 17560
* 17373 1
+ 17530 17502
= 17562 17563
* 17278 1
+ 17550 59
= 17565 17566
all 17567
spec 80 64 1518
spec 17568 17368 17569
spec 17564 17370 17570
subst 17375 17386 17377 17561 17571
subst 17375 17377 17225 17383 17572
* 17369 356
* 17373 618
= 17575 17562
= 618 1
+ 112 51
spec 16970 51 16971
= 1 16746
= 16746 1
+ 112 0
s 17582
= 16753 193
add0 112
law 17585
refl 17583
law 17587
subst 17584 17582 112 17586 17588
addS 112 0
law 17590
subst 17581 17583 356 17589 17591
refl 17578
law 17593
subst 17580 17578 356 17592 17594
subst 17577 17578 17370 17579 17595
refl 17574
law 17597
subst 17576 356 17370 17596 17598
* 1 618
= 17218 17600
= 17217 1
+ 64 17206
+ 17603 17
+ 17227 17230
+ 17605 1
+ 17227 17259
= 17606 17607
spec 17361 17206 17362
spec 17608 17 17609
= 17217 14336
= 17216 1
* 1 17269
* 5 25
+ 17227 59
= 17614 17615
spec 73 5 16628
spec 17616 17205 17617
= 17216 59
= 17199 1
= 17199 42
= 17074 8877
spec 66 112 1518
spec 17622 17 17623
refl 502
law 17625
subst 17621 406 17205 17624 17626
subst 17620 17278 17269 17287 17627
refl 505
law 17629
subst 17619 502 17269 17628 17630
subst 17612 17613 17603 17618 17631
refl 506
law 17633
subst 17611 505 17603 17632 17634
subst 17602 17604 17369 17610 17635
refl 507
law 17637
subst 17601 506 17369 17636 17638
subst 17367 17574 17371 17599 17639
subst 17367 17371 17225 17573 17640
refl 508
law 17642
subst 17366 507 17225 17641 17643
subst 17221 17226 17215 17365 17644
subst 17220 508 17215 17645 17643
+ 17209 17269
+ 17206 17647
+ 17204 17648
+ 64 17649
+ 17 17650
+ 17 17229
+ 17233 17652
+ 17230 17653
+ 17228 17654
+ 17227 17655
+ 112 17656
= 17657 1
+ 17 17649
+ 64 17659
+ 112 17655
+ 17227 17661
= 17662 17245
= 17661 1
+ 17 17648
+ 17204 17665
+ 112 17654
+ 17228 17667
= 17668 17252
= 17667 1
+ 17 17647
+ 17206 17671
+ 112 17653
+ 17230 17673
= 17674 17259
= 17673 1
+ 17209 17270
+ 112 17652
+ 17233 17678
= 17679 17266
refl 17677
law 17681
subst 17680 17270 17211 17277 17682
+ 112 17266
+ 17233 113
= 17684 17685
spec 17274 17209 17275
spec 17686 17269 17687
subst 17676 17677 17212 17683 17688
refl 17672
law 17690
subst 17675 17671 17212 17689 17691
+ 112 17259
+ 17230 113
= 17693 17694
spec 17274 17206 17275
spec 17695 17647 17696
subst 17670 17672 17213 17692 17697
refl 17666
law 17699
subst 17669 17665 17213 17698 17700
+ 112 17252
+ 17228 113
= 17702 17703
spec 17274 17204 17275
spec 17704 17648 17705
subst 17664 17666 17214 17701 17706
refl 17660
law 17708
subst 17663 17659 17214 17707 17709
+ 112 17245
+ 17227 113
= 17711 17712
spec 17274 64 17275
spec 17713 17649 17714
subst 17658 17660 17215 17710 17715
= 17201 113
= 17200 1
+ 1 1262
+ 51 17719
* 17720 17269
* 5 127
+ 5 17722
+ 51 17723
* 17724 17652
= 17725 1
+ 17204 17395
+ 64 17727
+ 17269 17728
+ 17228 17397
+ 17227 17730
+ 17652 17731
= 17732 1
+ 17209 17205
+ 17206 17734
+ 17204 17735
+ 64 17736
+ 5 17737
+ 17233 17229
+ 17230 17739
+ 17228 17740
+ 17227 17741
+ 17 17742
= 17743 1
+ 5 17736
+ 64 17745
+ 17 17741
+ 17227 17747
= 17748 17245
= 17747 1
+ 5 17735
+ 17204 17751
+ 17 17740
+ 17228 17753
= 17754 17252
= 17753 1
+ 5 17734
+ 17206 17757
+ 17 17739
+ 17230 17759
= 17760 17259
+ 17 17266
+ 17233 25
= 17762 17763
spec 16824 17209 16825
spec 17764 17205 17765
refl 17758
law 17767
subst 17761 17757 17647 17766 17768
+ 17 17259
+ 17230 25
= 17770 17771
spec 16824 17206 16825
spec 17772 17734 17773
subst 17756 17758 17648 17769 17774
refl 17752
law 17776
subst 17755 17751 17648 17775 17777
+ 17 17252
+ 17228 25
= 17779 17780
spec 16824 17204 16825
spec 17781 17735 17782
subst 17750 17752 17649 17778 17783
refl 17746
law 17785
subst 17749 17745 17649 17784 17786
+ 17 17245
+ 17227 25
= 17788 17789
spec 16824 64 16825
spec 17790 17736 17791
subst 17744 17746 17650 17787 17792
+ 17205 17728
+ 5 17794
+ 17229 17731
+ 17 17796
= 17797 25
= 17796 1
+ 17205 17727
+ 64 17800
+ 17229 17730
+ 17227 17802
= 17803 17245
= 17802 1
+ 17205 17395
+ 17204 17806
+ 17229 17397
+ 17228 17808
= 17809 17252
= 17808 1
+ 17205 17209
+ 17206 17812
+ 17229 17233
+ 17230 17814
= 17815 17259
spec 17285 17209 17286
refl 17813
law 17818
subst 17816 17812 17734 17817 17819
+ 17229 17259
+ 17230 17283
= 17821 17822
+ 16405 8
+ 16405 1
+ 5 17825
= 17824 17826
all 17827
spec 34 17205 1518
spec 17828 17206 17829
spec 17823 17209 17830
subst 17811 17813 17735 17820 17831
refl 17807
law 17833
subst 17810 17806 17735 17832 17834
+ 17229 17252
+ 17228 17283
= 17836 17837
spec 17828 17204 17829
spec 17838 17395 17839
subst 17805 17807 17736 17835 17840
refl 17801
law 17842
subst 17804 17800 17736 17841 17843
+ 17229 17245
+ 17227 17283
= 17845 17846
spec 17828 64 17829
spec 17847 17727 17848
subst 17799 17801 17737 17844 17849
refl 17795
law 17851
subst 17798 17794 17737 17850 17852
+ 17652 1
+ 17 17283
= 17854 17855
spec 16480 17205 16481
spec 17856 17728 17857
subst 17733 17795 17738 17853 17858
subst 17733 17738 17650 17793 17859
* 51 17269
* 17719 17269
+ 17861 17862
* 51 17652
* 17723 17652
+ 17864 17865
= 17866 1
+ 17269 17862
+ 17652 17865
= 17869 17854
= 17865 1
+ 17204 17209
+ 17603 17872
+ 17228 17233
+ 17605 17874
= 17875 1
+ 17206 17872
+ 64 17877
+ 17230 17874
+ 17227 17879
= 17880 17245
+ 17230 17252
+ 17228 17259
= 17882 17883
+ 17326 1
+ 5 17885
= 17329 17886
all 17887
spec 34 17206 1518
spec 17888 17204 17889
spec 17884 17209 17890
refl 17878
law 17892
subst 17881 17877 17727 17891 17893
spec 17608 17872 17609
subst 17876 17878 17728 17894 17895
* 1262 17269
+ 17613 17897
* 5 17652
* 17722 17652
+ 17899 17900
= 17901 1
+ 17603 17897
+ 17605 17900
= 17904 17606
= 17900 1
* 1262 5
* 1262 17205
+ 17907 17908
* 17722 17
* 17722 17229
+ 17910 17911
= 17912 1
+ 17204 17908
+ 17228 17911
= 17915 17252
= 17911 1
* 112 17205
* 1 17918
* 127 17229
* 5 17920
= 17921 59
= 17920 1
* 406 112
* 17198 127
= 17925 8877
refl 17924
law 17927
subst 17926 406 17205 17624 17928
= 1 17925
* 17198 1
* 127 311
= 17931 17932
all 17088
spec 86 112 1518
spec 17934 17 17935
spec 17933 112 17936
subst 17930 17924 17918 17937 17928
subst 17923 17924 17451 17929 17938
subst 17923 17451 17208 17465 17939
refl 17919
law 17941
subst 17922 17918 17208 17940 17942
* 17722 1
* 5 17074
= 17944 17945
spec 85 112 17071
spec 17946 17205 17947
subst 17917 17919 17209 17943 17948
refl 17914
law 17950
subst 17916 17908 17209 17949 17951
+ 1 17911
= 17912 17953
= 17910 1
* 1 148
* 5 146
= 17957 59
spec 17622 5 17623
refl 17956
law 17960
subst 17958 148 17203 17959 17961
spec 17946 5 17947
subst 17955 17956 17204 17962 17963
refl 17909
law 17965
subst 17954 17907 17204 17964 17966
subst 17913 17914 17872 17952 17967
* 17722 25
+ 17910 17944
= 17969 17970
* 17 252
* 17972 8
* 17972 5
* 17972 1
+ 17974 17975
= 17973 17976
all 17977
spec 74 1262 1518
spec 17978 5 17979
spec 17971 17205 17980
subst 17906 17909 17872 17968 17981
refl 17903
law 17983
subst 17905 17897 17872 17982 17984
+ 1 17900
= 17901 17986
refl 17898
law 17988
subst 17987 17613 17603 17618 17989
subst 17902 17903 17873 17985 17990
* 17723 1
+ 59 17944
= 17992 17993
spec 79 1262 16654
spec 17994 17269 17995
subst 17871 17898 17873 17991 17996
subst 17871 17873 17728 17896 17997
refl 17868
law 17999
subst 17870 17862 17728 17998 18000
+ 1 17865
= 17866 18002
= 17864 1
* 51 17205
+ 218 18005
* 51 17229
+ 9032 18007
= 18008 1
+ 5 18005
+ 17 18007
= 18011 25
spec 56 17205 1518
refl 18010
law 18014
subst 18012 18005 17205 18013 18015
+ 1 18007
= 18008 18017
spec 56 5 1518
refl 18006
law 18020
subst 18018 218 5 18019 18021
subst 18009 18010 17269 18016 18022
* 51 25
+ 9032 55
= 18024 18025
spec 6605 5 6606
spec 18026 17205 18027
subst 18004 18006 17269 18023 18028
refl 17863
law 18030
subst 18003 17861 17269 18029 18031
subst 17867 17868 17729 18001 18032
* 17724 1
+ 55 17992
= 18034 18035
spec 5926 17719 5927
spec 18036 17269 18037
subst 17726 17863 17729 18033 18038
subst 17726 17729 17650 17860 18039
* 17720 502
* 17724 17199
= 18042 18034
refl 18041
law 18044
subst 18043 502 17269 17628 18045
* 1 17199
= 17200 18047
= 723 1
+ 17719 51
+ 17723 51
= 18051 1
+ 51 1262
+ 1 18053
+ 5 289
= 18055 4750
spec 34 1 1518
spec 33 51 18057
spec 18056 1262 18058
+ 1262 51
+ 1 18060
+ 17722 51
+ 5 18062
= 18063 8
+ 17722 1
+ 1 17722
= 18065 18066
spec 15 1262 1518
spec 18067 51 18068
refl 18061
law 18070
subst 18064 18060 18053 18069 18071
+ 17723 1
+ 5 18065
= 18073 18074
spec 22 1262 16523
spec 18075 51 18076
subst 18052 18061 18054 18072 18077
subst 18052 18054 17720 18059 18078
s 17719
= 1 18051
+ 17719 0
s 18082
+ 17723 0
s 18084
= 18085 193
add0 17719
law 18087
refl 18083
law 18089
subst 18086 18082 17719 18088 18090
addS 17719 0
law 18092
subst 18052 18083 18080 18091 18093
refl 18050
law 18095
subst 18081 18050 18080 18094 18096
= 723 193
= 625 1
* 17370 1
* 16723 5
= 18101 1
+ 55 311
+ 218 17426
= 18104 1
+ 1 311
+ 5 17426
= 18107 8
spec 17622 1 17623
refl 18106
law 18110
subst 18108 311 1262 18109 18111
+ 1 17426
= 18104 18113
refl 18103
law 18115
subst 18114 55 1 17133 18116
subst 18105 18106 17719 18112 18117
* 16723 1
+ 55 17074
= 18119 18120
spec 5926 112 5927
spec 18121 1 18122
subst 18102 18103 17719 18118 18123
= 625 64
refl 361
law 18126
subst 18125 356 17370 17596 18127
subst 18099 18100 17719 18124 18128
refl 501
law 18130
subst 18098 361 17719 18129 18131
subst 18049 18080 18050 18097 18132
subst 18049 18050 17720 18079 18133
refl 503
law 18135
subst 18048 501 17720 18134 18136
subst 17718 18041 17721 18046 18137
subst 17718 17721 17650 18040 18138
refl 504
law 18140
subst 17717 503 17650 18139 18141
subst 17202 17651 17215 17716 18142
subst 17202 17215 508 17646 18143
gen 18144
gen 18145
gen 18146
gen 18147
mp 513 17197 18148
intro 18149
imp 480 15950
all 18151
imp 18152 89
all 18153
imp 18154 89
imp 204 18155
all 18156
spec 18156 1 1518
spec 92 1 1518
mp 92 18158 18159
intro 18160
imp 360 15950
all 18162
imp 18163 89
all 18164
imp 18165 89
imp 436 18166
imp 18156 18167
all 18168
= 7 0
imp 18170 89
all 18171
imp 18172 89
imp 18173 491
all 18174
imp 18175 89
all 18176
imp 18177 89
imp 97 18178
ind 18156
* 6 112
s 18181
* 18182 1
* 238 0
s 18184
= 18183 18185
imp 18186 89
all 18187
imp 18188 89
imp 18173 18189
all 18190
spec 18176 0 1518
spec 181 1 1518
imp 97 186
imp 236 18194
= 722 17
imp 18196 89
all 18197
imp 18198 89
imp 108 9153
imp 18199 18200
all 18201
spec 125 193 1518
spec 18202 0 18203
spec 18195 1 18204
mp 18173 18205 1518
spec 97 1 1518
mp 97 18206 18207
mp 180 18193 18208
intro 18209
dne 18210
intro 18211
gen 18212
mp 18191 18192 18213
intro 18214
intro 18215
mp 18179 18180 18216
spec 15142 5 15143
mp 102 18218 15145
mp 436 18219 1518
mp 204 1518 18220
= 7 618
imp 18222 89
all 18223
imp 18224 89
* 943 17
s 18226
= 15960 18227
imp 18228 89
all 18229
imp 18230 89
imp 18225 18231
all 18232
imp 18233 89
all 18234
imp 18235 89
* 441 5
= 18237 16171
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
all 18242
= 113 112
imp 18244 89
all 18245
imp 18246 89
* 571 5
= 18248 16182
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 15941 18255
imp 16110 18256
imp 14661 18257
imp 14654 18258
imp 14220 14708
imp 302 18260
all 18261
* 742 5
s 16207
= 18263 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 436 18271
imp 14789 18272
imp 18262 18273
imp 14704 18274
all 18275
= 289 576
imp 18277 89
all 18278
imp 18279 89
= 59 747
imp 18281 89
all 18282
imp 18283 89
imp 421 18284
imp 302 18285
all 18286
* 775 5
* 13906 1
s 18289
= 18288 18290
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 436 18297
imp 432 18298
imp 18287 18299
imp 18280 18300
all 18301
all 18302
spec 457 112 1518
spec 18303 17 18304
spec 18276 17 18305
spec 18259 5 18306
mp 417 18307 1518
mp 428 18308 1518
spec 92 17 1518
mp 18247 18309 18310
mp 797 18311 1518
= 7 620
imp 18313 89
all 18314
imp 18315 89
* 11979 17
s 18317
= 16321 18318
imp 18319 89
all 18320
imp 18321 89
imp 18316 18322
all 18323
imp 18324 89
all 18325
imp 18326 89
= 7 846
imp 18328 89
all 18329
imp 18330 89
* 14931 1
* 12407 17
s 18333
= 18332 18334
imp 18335 89
all 18336
imp 18337 89
imp 18331 18338
all 18339
imp 18340 89
all 18341
imp 18342 89
* 127 18318
+ 18344 17
* 11979 18345
s 18346
= 16321 18347
imp 18348 89
all 18349
imp 18350 89
imp 18316 18351
all 18352
* 17 16171
+ 18354 1
spec 18341 18355 1518
* 775 1
= 18357 5
imp 18358 89
all 18359
imp 18360 89
s 16397
* 16009 18362
* 112 18362
+ 18364 5
* 943 18365
s 18366
= 1 18347
* 11979 1
s 18369
* 127 18370
+ 18371 1
* 11979 18372
s 18373
* 16293 18370
= 18374 18375
* 12407 1
s 18377
* 5 18378
+ 18379 1
* 12407 18380
s 18381
* 12407 5
s 18383
* 18384 18378
= 18382 18385
all 18386
spec 468 943 1518
spec 18387 112 18388
spec 18376 5 18389
refl 18367
law 18391
subst 18368 18367 18363 18390 18392
* 16293 18318
= 16321 18394
imp 18395 89
all 18396
imp 18397 89
* 12407 252
s 18399
= 18357 18400
imp 18401 89
all 18402
imp 18403 89
* 18400 5
= 18357 18405
imp 18406 89
all 18407
imp 18408 89
imp 18404 18409
= 16252 17
imp 18411 89
all 18412
imp 18413 89
= 16252 69
imp 18415 89
all 18416
imp 18417 89
imp 18414 18418
all 18419
* 193 569
s 18421
spec 322 18422 1518
spec 18420 16009 18423
spec 18410 18362 18424
= 7 252
imp 18426 89
all 18427
imp 18428 89
= 18332 18400
imp 18430 89
all 18431
imp 18432 89
imp 16320 18433
spec 18434 1 1518
spec 209 127 15893
spec 325 1 1518
spec 324 127 18437
mp 18316 18438 1518
mp 14068 18436 18439
mp 1474 18440 1518
mp 18429 18435 18441
mp 16325 18425 18442
mp 18398 1518 18443
intro 18444
* 12407 112
s 18446
* 18400 18447
= 18332 18448
imp 18449 89
all 18450
imp 18451 89
subst 12202 1 127 1518 12284
* 846 747
s 18454
* 18455 1
= 18456 5
imp 18457 89
all 18458
imp 18459 89
* 18362 16009
= 1 18394
* 16293 1
* 1 16293
= 18463 18464
spec 66 16009 1518
spec 18465 18362 18466
refl 18363
law 18468
subst 18462 18363 18461 18467 18469
* 13876 1
= 18471 18318
imp 18472 89
all 18473
imp 18474 89
= 18456 18447
imp 18476 89
all 18477
imp 18478 89
* 18447 5
= 18456 18480
imp 18481 89
all 18482
imp 18483 89
imp 18479 18484
* 1006 780
s 18486
* 18487 1
= 18488 17
imp 18489 89
all 18490
imp 18491 89
= 18488 69
imp 18493 89
all 18494
imp 18495 89
imp 18492 18496
all 18497
spec 322 13847 1518
spec 18498 18362 18499
spec 18485 16009 18500
* 13847 17
= 18502 18362
spec 18473 17 1518
mp 18503 18504 1518
intro 18505
mp 18475 18501 18506
subst 18460 18461 18363 18470 18507
subst 18452 127 1 18453 18508
mp 18398 1518 18509
intro 18510
mp 1474 18445 18511
intro 18512
dne 18513
subst 18361 18363 18367 18393 18514
intro 18515
gen 18516
mp 18353 18356 18517
intro 18518
mp 18343 1518 18519
intro 18520
gen 18521
mp 18240 1518 18522
intro 18523
dne 18524
mp 18327 1518 18525
intro 18526
gen 18527
mp 18243 18312 18528
intro 18529
dne 18530
mp 18236 1518 18531
intro 18532
gen 18533
mp 18154 18221 18534
intro 18535
dne 18536
intro 18537
intro 18538
gen 18539
mp 18169 18217 18540
mp 18157 18161 18541
intro 18542
intro 18543
gen 18544
gen 18545
mp 500 18150 18546
intro 18547
s 148
* 17 18549
+ 18550 5
* 112 18551
s 18552
= 18553 1
* 17 17
* 5 18555
* 1 18556
+ 12894 17227
+ 18557 18558
+ 51 18559
s 406
* 18561 18549
= 1 18562
= 18562 1
+ 51 17227
+ 51 12894
* 18565 18566
+ 51 17205
+ 51 17203
* 18568 18569
= 18570 1
+ 18557 17227
+ 18566 18572
* 5 17208
+ 18574 17205
+ 18569 18575
= 18576 1
+ 12894 18572
+ 51 18578
+ 17203 18575
+ 51 18580
= 18581 289
+ 18574 1
+ 17203 18583
+ 17203 1
+ 18574 18585
= 18584 18586
+ 13089 8
+ 13089 1
+ 5 18589
= 18588 18590
all 18591
spec 34 12894 1518
spec 18592 18557 18593
spec 18587 17227 18594
refl 18579
law 18596
subst 18582 18578 18559 18595 18597
+ 18569 1
+ 51 18585
= 18599 18600
spec 4752 12894 4753
spec 18601 18572 18602
subst 18577 18579 18560 18598 18603
* 51 18566
* 17227 18566
+ 18605 18606
* 51 18569
* 17205 18569
+ 18608 18609
= 18610 1
+ 18566 18606
+ 18569 18609
= 18613 18599
= 18609 1
+ 17227 18557
+ 17205 1
+ 1 17205
= 18617 18618
spec 15 17227 1518
spec 18619 18557 18620
* 17227 12894
+ 17523 18622
* 17205 51
* 17205 17203
+ 18624 18625
= 18626 1
+ 17227 18622
+ 17205 18625
= 18629 18617
= 18625 1
* 1 18555
* 5 18632
* 5 17207
* 17 18634
= 18635 1
* 64 18555
spec 17532 18555 17533
* 59 18555
* 69 17207
* 1 17207
= 18640 18641
= 70 12894
spec 66 5 1518
spec 18643 1 18644
refl 18639
law 18646
subst 18642 59 64 18645 18647
= 1 18640
* 148 1
* 112 59
= 18650 18651
all 18652
spec 86 5 1518
spec 18653 1 18654
spec 84 18555 18655
subst 18649 18639 18633 18656 18647
subst 18636 18639 18637 18648 18657
subst 18636 18637 18557 18638 18658
* 17 12894
* 5 18660
* 112 17203
* 17 18662
= 18663 70
= 18662 1
* 12894 17
* 17203 1
* 5 311
= 18667 18668
spec 85 17 17071
spec 18669 17 18670
* 70 17
* 148 112
= 18673 1262
= 311 1262
spec 66 17 1518
spec 18675 1 18676
refl 18672
law 18678
subst 18674 70 12894 18677 18679
= 1 18673
spec 17462 1 17463
spec 18652 17 18682
subst 18681 18672 18660 18683 18679
subst 18665 18672 18666 18680 18684
subst 18665 18666 18632 18671 18685
refl 18661
law 18687
subst 18664 18660 18632 18686 18688
* 17 311
= 17550 18690
spec 18653 17 18654
spec 18691 12894 18692
subst 18631 18661 18633 18689 18693
subst 18631 18633 18557 18659 18694
refl 18628
law 18696
subst 18630 18622 18557 18695 18697
+ 1 18625
= 18626 18699
spec 53 17227 1518
refl 18623
law 18702
subst 18700 17523 17227 18701 18703
subst 18627 18628 18616 18698 18704
* 17205 289
+ 18624 17550
= 18706 18707
* 17229 8
* 17229 5
+ 18710 17456
= 18709 18711
all 18712
spec 74 17227 1518
spec 18713 51 18714
spec 18708 12894 18715
subst 18615 18623 18616 18705 18716
subst 18615 18616 18572 18621 18717
refl 18612
law 18719
subst 18614 18606 18572 18718 18720
+ 1 18609
= 18610 18722
= 18608 1
* 51 12894
+ 6581 18725
* 51 17203
+ 6581 18727
= 18728 1
+ 51 18725
+ 51 18727
= 18731 289
spec 56 12894 1518
refl 18730
law 18734
subst 18732 18725 12894 18733 18735
+ 1 18727
= 18728 18737
refl 18726
law 18739
subst 18738 6581 51 6594 18740
subst 18729 18730 18566 18736 18741
spec 6601 12894 6607
subst 18724 18726 18566 18742 18743
refl 18607
law 18745
subst 18723 18605 18566 18744 18746
subst 18611 18612 18573 18721 18747
* 18568 1
+ 55 17550
= 18749 18750
spec 5926 17227 5927
spec 18751 18566 18752
subst 18571 18607 18573 18748 18753
subst 18571 18573 18560 18604 18754
* 18565 459
* 18568 18549
= 18757 18749
= 18549 1
+ 12894 51
+ 1 17203
= 18585 18761
spec 15 12894 1518
spec 18762 51 18763
s 12894
+ 17203 51
= 1 18766
= 18766 1
+ 12894 0
s 18769
+ 17203 0
s 18771
= 18772 193
add0 12894
law 18774
refl 18770
law 18776
subst 18773 18769 12894 18775 18777
addS 12894 0
law 18779
subst 18768 18770 18765 18778 18780
refl 18760
law 18782
subst 18767 18760 18765 18781 18783
= 18549 193
refl 459
law 18786
subst 18785 70 12894 18677 18787
subst 18759 18765 18760 18784 18788
subst 18759 18760 18566 18764 18789
refl 18756
law 18791
subst 18758 459 18566 18790 18792
* 1 18549
= 18562 18794
= 18561 1
+ 17227 51
spec 18619 51 18620
s 17227
+ 17205 51
= 1 18800
= 18800 1
+ 17227 0
s 18803
+ 17205 0
s 18805
= 18806 193
add0 17227
law 18808
refl 18804
law 18810
subst 18807 18803 17227 18809 18811
addS 17227 0
law 18813
subst 18802 18804 18799 18812 18814
refl 18797
law 18816
subst 18801 18797 18799 18815 18817
= 18561 193
spec 18675 5 18676
refl 464
law 18821
subst 18819 69 17227 18820 18822
subst 18796 18799 18797 18818 18823
subst 18796 18797 18565 18798 18824
refl 465
law 18826
subst 18795 464 18565 18825 18827
subst 18564 18756 18567 18793 18828
subst 18564 18567 18560 18755 18829
subst 18563 465 18560 18830 18827
+ 18559 51
+ 17203 17205
+ 18574 18833
+ 18834 51
= 18835 1
+ 51 18558
+ 18557 18837
+ 18574 289
+ 51 18583
= 18839 18840
* 17 17232
+ 18842 8
+ 18842 1
+ 5 18844
= 18843 18845
all 18846
spec 34 18557 1518
spec 18847 51 18848
spec 18841 18558 18849
+ 18558 51
+ 18557 18851
+ 18833 51
+ 18574 18853
= 18854 18583
= 18853 1
+ 12894 18565
+ 17203 289
= 18858 18600
spec 18592 51 18593
spec 18859 17227 18860
+ 12894 18797
+ 17203 18800
= 18863 18585
refl 18862
law 18865
subst 18864 18797 18565 18798 18866
+ 18833 1
+ 17203 18617
= 18868 18869
+ 13089 5
+ 18871 1
= 18872 18588
all 18873
spec 23 12894 1518
spec 18874 17227 18875
spec 18870 51 18876
subst 18856 18862 18857 18867 18877
subst 18856 18857 18837 18861 18878
refl 18852
law 18880
subst 18855 18851 18837 18879 18881
+ 18834 1
+ 18574 18868
= 18883 18884
+ 18842 5
+ 18886 1
= 18887 18843
all 18888
spec 23 18557 1518
spec 18889 18558 18890
spec 18885 51 18891
subst 18836 18852 18838 18882 18892
subst 18836 18838 18560 18850 18893
s 18559
= 1 18835
+ 18559 0
s 18897
+ 18834 0
s 18899
= 18900 193
add0 18559
law 18902
refl 18898
law 18904
subst 18901 18897 18559 18903 18905
addS 18559 0
law 18907
subst 18836 18898 18895 18906 18908
refl 18832
law 18910
subst 18896 18832 18895 18909 18911
= 18553 193
= 18552 1
* 1 17227
+ 18915 5
+ 1 18916
* 17 18917
* 5 17205
+ 18919 17
+ 5 18920
* 112 18921
= 18922 1
* 17 18916
+ 70 18924
* 112 18920
+ 148 18926
= 18927 1
+ 12894 18924
+ 17203 18926
= 18930 18585
= 18926 1
* 17 18915
+ 18933 69
* 112 18919
+ 18935 406
= 18936 1
+ 18557 69
+ 18574 406
= 18939 18583
refl 18938
law 18941
subst 18940 69 17227 18820 18942
+ 1 406
= 18936 18944
= 18935 1
* 17 17227
* 1 18947
* 5 17918
= 18949 59
= 17918 1
* 17227 17
spec 18691 17 18692
* 69 17
= 17924 1262
refl 18954
law 18956
subst 18955 69 17227 18820 18957
= 1 17924
* 406 1
* 112 70
= 18960 18961
spec 17462 5 17463
spec 18962 17 18963
subst 18959 18954 18947 18964 18957
subst 18951 18954 18952 18958 18965
subst 18951 18952 18556 18953 18966
refl 18948
law 18968
subst 18950 18947 18556 18967 18969
* 12894 17227
spec 18669 17227 18670
* 70 17227
* 148 17205
= 18974 17206
refl 18973
law 18976
subst 18975 70 12894 18677 18977
= 1 18974
spec 18652 17227 18682
subst 18979 18973 18933 18980 18977
subst 18946 18973 18971 18978 18981
subst 18946 18971 18948 18972 18982
subst 18946 18948 18557 18970 18983
refl 18934
law 18985
subst 18945 18933 18557 18984 18986
subst 18937 18938 18572 18943 18987
+ 18919 1
* 112 18989
+ 18935 311
= 18990 18991
spec 17429 18915 17430
spec 18992 5 18993
subst 18932 18934 18572 18988 18994
refl 18929
law 18996
subst 18931 18924 18572 18995 18997
+ 1 18926
= 18927 18999
refl 18925
law 19001
subst 19000 70 12894 18677 19002
subst 18928 18929 18578 18998 19003
spec 17429 1 17430
spec 16590 18916 19005
subst 18923 18925 18578 19004 19006
subst 18923 18578 18559 18595 19007
= 18552 311
= 18551 1
+ 18916 1
+ 18920 5
= 19012 1
+ 18915 13
+ 18919 8
+ 5 18989
= 19015 19016
* 17 17229
+ 19018 8
+ 19018 1
+ 5 19020
= 19019 19021
all 19022
spec 34 18915 1518
spec 19023 1 19024
spec 19017 5 19025
+ 18915 8
+ 18919 18
= 19028 18989
refl 19027
law 19030
subst 19029 8 13 16782 19031
+ 18920 1
+ 18919 25
= 19033 19034
+ 19018 5
+ 19036 1
= 19037 19019
all 19038
spec 23 18915 1518
spec 19039 5 19040
spec 19035 1 19041
subst 19013 19027 19014 19032 19042
subst 19013 19014 18917 19026 19043
= 18551 13
= 18550 1
* 5 18566
* 17 18569
= 19048 1
+ 5 18915
spec 15919 18915 15920
* 5 12894
+ 16574 19052
* 17 17203
+ 16577 19054
= 19055 1
+ 5 19052
+ 17 19054
= 19058 25
= 19054 1
* 64 17
spec 17532 17 17533
* 59 17
* 69 112
= 19064 1262
refl 19063
law 19066
subst 19065 59 64 18645 19067
= 1 19064
spec 84 17 18655
subst 19069 19063 19052 19070 19067
subst 19060 19063 19061 19068 19071
subst 19060 19061 18915 19062 19072
refl 19057
law 19074
subst 19059 19052 18915 19073 19075
+ 1 19054
= 19055 19077
refl 19053
law 19079
subst 19078 16574 5 16600 19080
subst 19056 19057 19050 19076 19081
spec 16607 12894 16608
subst 19049 19053 19050 19082 19083
subst 19049 19050 18916 19051 19084
= 18550 70
refl 460
law 19087
subst 19086 459 18566 18790 19088
subst 19046 19047 18916 19085 19089
refl 461
law 19091
subst 19045 460 18916 19090 19092
subst 19010 19011 18917 19044 19093
refl 462
law 19095
subst 19009 461 18917 19094 19096
subst 18914 18918 18559 19008 19097
refl 463
law 19099
subst 18913 462 18559 19098 19100
subst 18554 18895 18832 18912 19101
subst 18554 18832 18560 18894 19102
subst 18554 18560 465 18831 19103
gen 19104
gen 19105
gen 19106
mp 469 18548 19107
intro 19108
* 13307 5
* 13847 1
s 19111
= 19110 19112
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
= 58 252
imp 19120 89
all 19121
spec 14660 193 1518
spec 293 1 1518
mp 293 19123 19124
= 113 127
imp 19126 89
all 19127
imp 19128 89
imp 692 186
imp 14507 19130
spec 18202 17 18203
spec 19131 112 19132
+ 193 5
= 19134 17
spec 478 5 1518
+ 6 17
= 19137 1
+ 51 13
+ 168 5
= 1 19140
= 19140 1
+ 51 17
+ 19143 5
= 19144 1
+ 51 18
= 19146 289
refl 4750
law 19148
subst 19147 8 13 16782 19149
+ 19143 1
+ 51 25
= 19151 19152
spec 4752 5 4753
spec 19153 1 19154
subst 19145 4750 19139 19150 19155
= 19140 13
= 168 1
+ 5 51
spec 15919 51 15920
+ 17 51
= 1 19161
= 19161 1
+ 5 0
s 19164
+ 17 0
s 19166
= 19167 193
add0 5
law 19169
refl 19165
law 19171
subst 19168 19164 5 19170 19172
addS 5 0
law 19174
subst 19163 19165 6 19173 19175
refl 19159
law 19177
subst 19162 19159 6 19176 19178
subst 19158 19159 4748 19160 19179
refl 7
law 19181
subst 19157 6 4748 19180 19182
subst 19142 4749 19139 19156 19183
subst 19141 7 19139 19184 19182
+ 289 5
spec 4752 1 4753
spec 4751 5 19187
= 19137 42
= 6 1
spec 15 1 1518
spec 14 51 19191
= 1 19159
= 19159 1
s 6664
= 19165 193
add0 1
law 19197
refl 19195
law 19199
subst 19196 6664 1 19198 19200
addS 1 0
law 19202
subst 19194 19195 193 19201 19203
refl 7054
law 19205
subst 19193 7054 193 19204 19206
subst 19190 7054 289 19192 19207
refl 19134
law 19209
subst 19189 193 289 19208 19210
subst 19138 19186 19139 19188 19211
subst 19138 19139 7 19185 19212
subst 19138 7 17 1518 19213
mp 19135 19136 19214
intro 19215
mp 480 19133 19216
mp 19129 19217 1518
mp 15941 19125 19218
* 14811 5
s 18471
= 19220 19221
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
* 13307 1
* 13306 13306
* 13306 19230
s 19231
= 19229 19232
imp 19233 89
all 19234
= 289 13306
imp 19236 89
all 19237
imp 19238 89
spec 404 437 1518
= 289 625
imp 19241 89
all 19242
imp 19243 89
imp 302 19244
imp 16118 19245
spec 309 168 1518
spec 19246 252 19247
mp 16114 19248 16149
mp 14704 19249 1518
mp 19239 19240 19250
* 928 5
s 18456
= 19252 19253
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
* 618 17
* 618 14810
* 19261 19262
+ 19263 5
* 14811 19264
= 19265 19221
imp 19266 89
all 19267
imp 19268 89
* 356 5
* 356 13306
* 19270 19271
+ 19272 1
spec 19258 19273 1518
* 13307 19273
* 13847 19272
s 19276
= 19275 19277
spec 19267 19272 1518
= 19265 1
* 13307 19272
+ 19281 19229
* 14811 19263
+ 19283 19220
= 19284 1
+ 19281 19232
* 14810 14810
* 14810 19287
s 19288
+ 19283 19289
= 19290 1
* 570 19272
s 19292
+ 19281 19293
* 13785 19263
s 19295
+ 19283 19296
= 19297 1
+ 13307 570
* 19299 19272
s 19300
+ 14811 13785
* 19302 19263
s 19303
* 1 19263
s 19305
= 19304 19306
= 1 13876
= 13876 1
+ 356 168
* 19310 569
s 19311
+ 618 356
* 19313 576
s 19314
= 19315 1
+ 13306 570
s 19317
= 1 19302
+ 14811 1
+ 14810 1
s 19321
= 19320 19322
spec 11 13306 1518
spec 19323 570 19324
refl 19299
law 19326
subst 19319 19299 19318 19325 19327
= 19315 193
* 19313 1
+ 628 361
= 19330 19331
+ 620 5
* 19333 1
+ 15369 59
= 19334 19335
all 19336
spec 80 356 1518
spec 19337 168 19338
spec 19332 569 19339
refl 19312
law 19341
subst 19329 19311 19317 19340 19342
subst 19316 19318 19299 19328 19343
* 1 576
s 19345
= 13876 19346
+ 356 17
s 19348
= 1 19313
addS 356 17
law 19351
refl 19310
law 19353
subst 19350 19310 19349 19352 19354
= 620 193
+ 618 112
= 1 19357
refl 19348
law 19359
subst 19358 19348 127 1518 19360
refl 618
law 19362
subst 19356 127 19348 19361 19363
subst 16745 19349 19310 19355 19364
refl 13847
law 19366
subst 19347 618 19310 19365 19367
subst 19309 19312 19299 19344 19368
subst 19308 13847 19299 19369 19367
refl 19301
law 19371
subst 19307 19299 13847 19370 19372
+ 19281 19292
s 19374
+ 19283 19295
s 19376
= 19377 193
= 1 19303
* 19302 1
* 14811 1
* 13785 1
+ 19381 19382
= 19380 19383
+ 928 5
* 19385 1
* 928 1
+ 19387 59
= 19386 19388
all 19389
spec 80 13307 1518
spec 19390 570 19391
spec 19384 19272 19392
refl 19300
law 19394
subst 19379 19300 19374 19393 19395
refl 19375
law 19397
subst 19378 19374 19300 19396 19398
addS 19281 19292
law 19400
subst 19298 19375 19301 19399 19401
subst 19298 19301 19277 19373 19402
+ 19283 193
= 19290 19404
= 1 19295
= 19295 1
* 168 19270
* 569 19271
* 19408 19409
* 576 19262
* 1 19411
= 19412 19288
* 356 19261
= 1 19414
= 19414 1
* 168 5
* 356 19417
* 356 17
* 618 19419
= 19420 628
refl 19418
law 19422
subst 19421 19417 569 1518 19423
+ 18919 17203
+ 17227 19425
+ 5 19426
= 1 19420
= 19420 1
+ 5 17227
* 17370 19430
* 16723 17210
= 19432 1
+ 19430 19425
+ 17210 1
+ 17 18617
= 19435 19436
spec 16480 17227 16481
spec 19437 19425 19438
* 51 19430
* 112 19430
+ 19440 19441
* 51 17210
* 127 17210
+ 19443 19444
= 19445 1
+ 19430 19441
+ 17210 19444
= 19448 19435
= 19444 1
+ 17203 18919
+ 1 13089
= 18589 19452
spec 15 17203 1518
spec 19453 18919 19454
* 112 17227
+ 148 19456
* 127 17205
+ 146 19458
= 19459 1
+ 17203 19456
+ 13089 19458
= 19462 18589
= 19458 1
* 5 406
* 17 17198
= 19466 70
refl 19465
law 19468
subst 19467 406 17205 17624 19469
* 17203 17
* 13089 1
* 17 17074
= 19472 19473
spec 18653 112 18654
spec 19474 17 19475
* 148 17
* 146 112
= 19478 1262
refl 19477
law 19480
subst 19479 148 17203 17959 19481
= 1 19478
* 146 1
* 127 70
= 19484 19485
spec 17934 5 17935
spec 19486 17 19487
subst 19483 19477 19456 19488 19481
subst 19464 19477 19471 19482 19489
subst 19464 19471 19465 19476 19490
subst 19464 19465 18919 19470 19491
refl 19461
law 19493
subst 19463 19456 18919 19492 19494
+ 1 19458
= 19459 19496
refl 19457
law 19498
subst 19497 148 17203 17959 19499
subst 19460 19461 19451 19495 19500
* 127 25
+ 146 17074
= 19502 19503
* 252 8
+ 17076 5861
= 19505 19506
all 19507
spec 74 112 1518
spec 19508 5 19509
spec 19504 17227 19510
subst 19450 19457 19451 19501 19511
subst 19450 19451 19425 19455 19512
refl 19447
law 19514
subst 19449 19441 19425 19513 19515
+ 1 19444
= 19445 19517
= 19443 1
* 51 17227
+ 218 19520
+ 9032 18005
= 19522 1
+ 5 19520
+ 17 18005
= 19525 25
spec 56 17227 1518
refl 19524
law 19528
subst 19526 19520 17227 19527 19529
+ 1 18005
= 19522 19531
refl 19521
law 19533
subst 19532 218 5 18019 19534
subst 19523 19524 19430 19530 19535
spec 18026 17227 18027
subst 19519 19521 19430 19536 19537
refl 19442
law 19539
subst 19518 19440 19430 19538 19540
subst 19446 19447 19434 19516 19541
spec 18121 19430 18122
subst 19433 19442 19434 19542 19543
subst 19433 19434 19427 19439 19544
* 17370 19417
* 16723 19419
= 19547 18119
= 19419 1
* 19143 5
* 17370 17
= 19551 1
+ 218 69
+ 9032 406
= 19554 1
+ 5 69
+ 17 406
= 19557 25
refl 19556
law 19559
subst 19558 69 17227 18820 19560
= 19554 18944
refl 19553
law 19563
subst 19562 218 5 18019 19564
subst 19555 19556 19430 19561 19565
= 18100 18103
spec 5926 17 5927
spec 19567 5 19568
subst 19552 19553 19430 19566 19569
= 19419 12894
= 356 1
spec 14337 51 14338
= 1 17578
= 17578 1
= 17583 193
add0 17
law 19577
refl 19167
law 19579
subst 19576 19166 17 19578 19580
addS 17 0
law 19582
subst 19575 19167 168 19581 19583
refl 19161
law 19585
subst 19574 19161 168 19584 19586
subst 19572 19161 19143 19573 19587
refl 19417
law 19589
subst 19571 168 19143 19588 19590
subst 19549 19550 19430 19570 19591
refl 19546
law 19593
subst 19548 19417 19430 19592 19594
* 1 19419
= 19420 19596
subst 19597 356 17370 17596 19423
subst 19429 19546 19431 19595 19598
subst 19429 19431 19427 19545 19599
subst 19428 19418 19427 19600 19423
+ 5 17203
* 19143 19602
+ 17 13089
* 17370 19604
= 19605 1
+ 17227 18919
+ 19602 19607
+ 17205 19018
+ 19604 19609
= 19610 1
+ 17203 19607
+ 5 19612
+ 13089 19609
+ 17 19614
= 19615 25
= 19614 1
+ 17227 19451
+ 13089 19018
+ 17205 19619
= 19620 18617
refl 19618
law 19622
subst 19621 19451 19425 19455 19623
+ 13089 18617
+ 17205 18589
= 19625 19626
+ 854 8
+ 854 1
+ 5 19629
= 19628 19630
all 19631
spec 34 17203 1518
spec 19632 17227 19633
spec 19627 18919 19634
subst 19617 19618 19426 19624 19635
refl 19613
law 19637
subst 19616 19612 19426 19636 19638
+ 19604 1
+ 17 18589
= 19640 19641
spec 16480 17203 16481
spec 19642 19607 19643
subst 19611 19613 19427 19639 19644
* 51 19602
* 17 19602
+ 19646 19647
* 51 19604
* 112 19604
+ 19649 19650
= 19651 1
+ 19602 19647
+ 19604 19650
= 19654 19640
= 19650 1
+ 69 19054
* 112 13089
+ 406 19658
= 19659 1
+ 17227 19054
+ 17205 19658
= 19662 18617
= 19658 1
* 17227 112
spec 18691 112 18692
* 406 127
= 19667 8877
refl 19064
law 19669
subst 19668 69 17227 18820 19670
= 1 19667
spec 18962 112 18963
subst 19672 19064 19054 19673 19670
subst 19664 19064 19665 19671 19674
subst 19664 19665 18919 19666 19675
refl 19661
law 19677
subst 19663 19054 18919 19676 19678
+ 1 19658
= 19659 19680
refl 19657
law 19682
subst 19681 69 17227 18820 19683
subst 19660 19661 19607 19679 19684
* 112 25
+ 406 311
= 19686 19687
spec 17429 5 17430
spec 19688 17203 19689
subst 19656 19657 19607 19685 19690
refl 19653
law 19692
subst 19655 19647 19607 19691 19693
+ 1 19650
= 19651 19695
= 19649 1
+ 218 18727
* 51 13089
+ 9032 19699
= 19700 1
+ 5 18727
+ 17 19699
= 19703 25
spec 56 17203 1518
refl 19702
law 19706
subst 19704 18727 17203 19705 19707
+ 1 19699
= 19700 19709
refl 19698
law 19711
subst 19710 218 5 18019 19712
subst 19701 19702 19602 19708 19713
spec 18026 17203 18027
subst 19697 19698 19602 19714 19715
refl 19648
law 19717
subst 19696 19646 19602 19716 19718
subst 19652 19653 19608 19694 19719
spec 19567 19602 19568
subst 19606 19648 19608 19720 19721
subst 19606 19608 19427 19645 19722
* 19143 19270
* 17370 19261
= 19725 18100
= 19261 1
* 17370 5
* 16723 17
= 19729 1
+ 218 148
+ 9032 146
= 19732 1
+ 5 148
+ 17 146
= 19735 25
refl 19734
law 19737
subst 19736 148 17203 17959 19738
+ 1 146
= 19732 19740
refl 19731
law 19742
subst 19741 218 5 18019 19743
subst 19733 19734 19602 19739 19744
spec 18121 5 18122
subst 19730 19731 19602 19745 19746
= 19261 12894
refl 19270
law 19749
subst 19748 356 17370 17596 19750
subst 19727 19728 19602 19747 19751
refl 19724
law 19753
subst 19726 19270 19602 19752 19754
* 1 19261
= 19414 19756
refl 19408
law 19758
subst 19757 168 19143 19588 19759
subst 19416 19724 19603 19755 19760
subst 19416 19603 19427 19723 19761
subst 19416 19427 19418 19601 19762
subst 19416 19418 13306 19424 19763
subst 19415 19408 13306 19764 19759
* 14810 1
= 19766 19288
= 1 19411
= 19411 1
* 569 356
* 19770 13306
* 576 618
* 19772 14810
* 1 14810
= 19773 19774
* 576 1
= 19776 19345
spec 66 569 1518
spec 19777 356 19778
refl 19771
law 19780
subst 19775 19770 13306 19779 19781
= 1 19773
* 19772 1
* 576 628
= 19784 19785
* 747 5
* 19787 1
* 747 59
= 19788 19789
all 19790
spec 86 569 1518
spec 19791 356 19792
spec 19786 13306 19793
subst 19783 19771 19409 19794 19781
subst 19769 19771 19230 19782 19795
refl 19409
law 19797
subst 19768 19409 19230 19796 19798
refl 19231
law 19800
subst 19767 19230 19409 19799 19801
subst 19413 13306 19408 19765 19802
* 19261 1
* 13785 19804
* 19414 19776
= 19805 19806
* 13831 59
* 747 1
* 625 19809
= 19808 19810
all 19811
* 8922 59
* 1235 70
= 19813 19814
all 19815
all 19816
spec 412 168 1518
spec 19817 569 19818
spec 19812 19270 19819
spec 19807 19271 19820
subst 19407 19410 19231 19803 19821
refl 19292
law 19823
subst 19406 19292 19231 19822 19824
refl 19286
law 19826
subst 19405 19231 19292 19825 19827
subst 19291 19294 19277 19403 19828
+ 19283 1
= 19284 19830
refl 19282
law 19832
subst 19831 19229 19232 1518 19833
subst 19285 19286 19277 19829 19834
+ 19263 1
* 14811 19836
+ 19283 19381
= 19837 19838
* 928 8
+ 19252 19387
= 19840 19841
all 19842
spec 74 13307 1518
spec 19843 19272 19844
spec 19839 1 19845
subst 19280 19282 19277 19835 19846
mp 19278 19279 19847
intro 19848
mp 19269 19274 19849
intro 19850
mp 19260 1518 19851
intro 19852
gen 19853
mp 19235 19251 19854
intro 19855
dne 19856
mp 19228 1518 19857
intro 19858
gen 19859
mp 19122 19219 19860
intro 19861
dne 19862
mp 19119 1518 19863
intro 19864
gen 19865
mp 435 1518 19866
intro 19867
dne 19868
intro 19869
intro 19870
intro 19871
intro 19872
gen 19873
gen 19874
gen 19875
gen 19876
mp 458 19109 19877
intro 19878
* 17198 69
= 19880 1
* 112 83
* 112 69
* 127 19883
= 19884 1
* 112 17531
* 146 148
= 1 19887
spec 19486 70 19487
refl 408
law 19890
subst 19888 408 19886 19889 19891
= 19884 17074
= 19883 1
* 17 148
= 1 19895
= 19895 1
= 19895 70
refl 17531
law 19899
subst 19898 70 12894 18677 19900
subst 19897 19052 18915 19073 19901
subst 19896 17531 18915 19902 19900
* 17 64
= 19456 1
* 1 69
= 19465 59
refl 19906
law 19908
subst 19907 69 17227 18820 19909
* 12894 5
spec 18669 5 18670
* 70 5
= 19477 12894
refl 19913
law 19915
subst 19914 70 12894 18677 19916
= 1 19477
spec 18652 5 18682
subst 19918 19913 19904 19919 19916
subst 19905 19913 19911 19917 19920
subst 19905 19911 19906 19912 19921
subst 19905 19906 18915 19910 19922
= 19883 311
refl 83
law 19925
subst 19924 59 64 18645 19926
subst 19894 19904 18915 19923 19927
subst 19894 18915 17531 19903 19928
refl 19882
law 19930
subst 19893 83 17531 19929 19931
subst 19885 19886 408 19892 19932
spec 17933 59 17936
subst 19881 19882 408 19933 19934
gen 19935
gen 19936
gen 19937
gen 19938
mp 413 19879 19939
intro 19940
spec 395 1 1518
mp 302 19942 1518
* 168 1
* 17 18555
s 19945
= 19944 19946
imp 19947 89
all 19948
imp 19949 89
s 59
* 6 19951
= 19952 399
spec 19948 19951 1518
s 64
* 193 19955
* 1 1
* 1 19957
s 19958
= 19956 19959
subst 6814 5 193 1518 12375
* 6 5
s 19962
* 12264 19963
= 19964 1
+ 19957 19958
+ 19957 19966
+ 19957 19967
+ 1 19968
+ 1 19969
+ 1 19970
+ 51 19971
+ 51 19972
* 193 193
* 193 19974
s 19975
* 6 6
* 6 19977
s 19978
= 1 19979
= 19979 1
+ 19972 51
+ 397 398
+ 397 19983
+ 397 19984
+ 5 19985
+ 5 19986
+ 5 19987
+ 51 19988
+ 19989 51
= 19990 1
+ 19971 51
+ 51 19992
+ 19988 51
+ 51 19994
= 19995 289
= 19994 1
+ 51 19970
+ 1 19998
spec 18056 19970 18058
+ 19970 51
+ 1 20001
+ 19987 51
+ 5 20003
= 20004 8
= 20003 1
+ 51 19969
+ 1 20007
spec 18056 19969 18058
+ 19969 51
+ 1 20010
+ 19986 51
+ 5 20012
= 20013 8
= 20012 1
+ 51 19968
+ 1 20016
spec 18056 19968 18058
+ 19968 51
+ 1 20019
+ 19985 51
+ 5 20021
= 20022 8
= 20021 1
+ 51 19967
+ 19957 20025
+ 397 289
+ 397 1
+ 51 20028
= 20027 20029
+ 18555 8
+ 18555 1
+ 5 20032
= 20031 20033
all 20034
spec 34 19957 1518
spec 20035 51 20036
spec 20030 19967 20037
+ 19967 51
+ 19957 20039
+ 19984 51
+ 397 20041
= 20042 20028
= 20041 1
+ 51 19966
+ 19957 20045
spec 20030 19966 20037
+ 19966 51
+ 19957 20048
+ 19983 51
+ 397 20050
= 20051 20028
= 20050 1
+ 51 19958
+ 19957 20054
spec 20030 19958 20037
+ 19958 51
+ 19957 20057
+ 398 51
+ 397 20059
= 20060 20028
+ 398 1
+ 1 398
= 20062 20063
spec 15 19958 1518
spec 20064 51 20065
refl 20058
law 20067
subst 20061 20057 20054 20066 20068
+ 19983 1
+ 397 20062
= 20070 20071
+ 18555 5
+ 20073 1
= 20074 20031
all 20075
spec 23 19957 1518
spec 20076 19958 20077
spec 20072 51 20078
subst 20053 20058 20055 20069 20079
subst 20053 20055 20045 20056 20080
refl 20049
law 20082
subst 20052 20048 20045 20081 20083
+ 19984 1
+ 397 20070
= 20085 20086
spec 20076 19966 20077
spec 20087 51 20088
subst 20044 20049 20046 20084 20089
subst 20044 20046 20025 20047 20090
refl 20040
law 20092
subst 20043 20039 20025 20091 20093
+ 19985 1
+ 397 20085
= 20095 20096
spec 20076 19967 20077
spec 20097 51 20098
subst 20024 20040 20026 20094 20099
subst 20024 20026 20016 20038 20100
refl 20020
law 20102
subst 20023 20019 20016 20101 20103
+ 19986 1
+ 5 20095
= 20105 20106
spec 22 19968 16523
spec 20107 51 20108
subst 20015 20020 20017 20104 20109
subst 20015 20017 20007 20018 20110
refl 20011
law 20112
subst 20014 20010 20007 20111 20113
+ 19987 1
+ 5 20105
= 20115 20116
spec 22 19969 16523
spec 20117 51 20118
subst 20006 20011 20008 20114 20119
subst 20006 20008 19998 20009 20120
refl 20002
law 20122
subst 20005 20001 19998 20121 20123
+ 19988 1
+ 5 20115
= 20125 20126
spec 22 19970 16523
spec 20127 51 20128
subst 19997 20002 19999 20124 20129
subst 19997 19999 19972 20000 20130
refl 19993
law 20132
subst 19996 19992 19972 20131 20133
+ 19989 1
+ 51 20125
= 20135 20136
spec 4752 19971 4753
spec 20137 51 20138
subst 19991 19993 19973 20134 20139
s 19972
= 1 19990
+ 19972 0
s 20143
+ 19989 0
s 20145
= 20146 193
add0 19972
law 20148
refl 20144
law 20150
subst 20147 20143 19972 20149 20151
addS 19972 0
law 20153
subst 19991 20144 20141 20152 20154
refl 19982
law 20156
subst 20142 19982 20141 20155 20157
= 19979 193
= 19978 1
+ 1 19957
+ 1 20161
+ 51 20162
* 289 20163
+ 5 397
+ 5 20165
+ 51 20166
* 4748 20167
= 20168 1
+ 1 19967
+ 20163 20170
+ 5 19984
+ 20167 20172
= 20173 1
+ 20162 20170
+ 51 20175
+ 20166 20172
+ 51 20177
= 20178 289
= 20177 1
+ 20161 20170
+ 1 20181
+ 20165 20172
+ 5 20183
= 20184 8
= 20183 1
+ 19957 20170
+ 1 20187
+ 397 20172
+ 5 20189
= 20190 8
+ 397 8
+ 5 20028
= 20192 20193
spec 20035 1 20036
spec 20194 19967 20195
refl 20188
law 20197
subst 20191 20187 19969 20196 20198
+ 20165 1
= 20200 20193
spec 22 19957 16523
spec 20201 20170 20202
subst 20186 20188 19970 20199 20203
refl 20182
law 20205
subst 20185 20181 19970 20204 20206
+ 20166 1
+ 5 20200
= 20208 20209
spec 22 20161 16523
spec 20210 20170 20211
subst 20180 20182 19971 20207 20212
refl 20176
law 20214
subst 20179 20175 19971 20213 20215
+ 20167 1
+ 51 20208
= 20217 20218
spec 4752 20162 4753
spec 20219 20170 20220
subst 20174 20176 19972 20216 20221
* 51 20163
* 1 20163
+ 20223 20224
* 51 20167
* 5 20167
+ 20226 20227
= 20228 1
+ 20163 20224
+ 20167 20227
= 20231 20217
= 20227 1
* 1 20162
+ 52 20234
* 5 20166
+ 16574 20236
= 20237 1
+ 1 20234
+ 5 20236
= 20240 8
= 20236 1
* 1 20161
+ 19957 20243
* 5 20165
+ 397 20245
= 20246 20028
* 5 8
+ 397 59
= 20248 20249
spec 73 1 16628
spec 20250 19957 20251
refl 20244
law 20253
subst 20247 20243 19966 20252 20254
spec 20250 20161 20251
subst 20242 20244 19967 20255 20256
refl 20239
law 20258
subst 20241 20234 19967 20257 20259
+ 1 20236
= 20237 20261
refl 20235
law 20263
subst 20262 52 1 16636 20264
subst 20238 20239 20170 20260 20265
spec 16643 20162 16644
subst 20233 20235 20170 20266 20267
refl 20230
law 20269
subst 20232 20224 20170 20268 20270
+ 1 20227
= 20228 20272
= 20226 1
* 51 20162
+ 6581 20275
* 51 20166
+ 6581 20277
= 20278 1
+ 51 20275
+ 51 20277
= 20281 289
= 20277 1
* 51 20161
+ 55 20284
* 51 20165
+ 218 20286
= 20287 1
+ 1 20284
+ 5 20286
= 20290 8
= 20286 1
* 51 19957
+ 55 20293
* 51 397
+ 218 20295
= 20296 1
+ 1 20293
+ 5 20295
= 20299 8
spec 56 19957 1518
refl 20298
law 20302
subst 20300 20293 19957 20301 20303
+ 1 20295
= 20296 20305
refl 20294
law 20307
subst 20306 55 1 17133 20308
subst 20297 20298 20161 20304 20309
spec 6605 1 6606
spec 6604 19957 20311
subst 20292 20294 20161 20310 20312
refl 20289
law 20314
subst 20291 20284 20161 20313 20315
+ 1 20286
= 20287 20317
refl 20285
law 20319
subst 20318 55 1 17133 20320
subst 20288 20289 20162 20316 20321
spec 6604 20161 20311
subst 20283 20285 20162 20322 20323
refl 20280
law 20325
subst 20282 20275 20162 20324 20326
+ 1 20277
= 20278 20328
refl 20276
law 20330
subst 20329 6581 51 6594 20331
subst 20279 20280 20163 20327 20332
spec 6601 20162 6607
subst 20274 20276 20163 20333 20334
refl 20225
law 20336
subst 20273 20223 20163 20335 20337
subst 20229 20230 20171 20271 20338
spec 5926 1 5927
spec 5925 20163 20340
subst 20169 20225 20171 20339 20341
subst 20169 20171 19972 20222 20342
* 289 19974
* 4748 19977
= 20345 5923
= 19977 1
* 289 289
* 4748 4748
= 20349 1
+ 289 20161
spec 4751 20161 19187
* 1 289
+ 6599 20353
* 51 4748
* 5 4748
+ 20355 20356
= 20357 1
+ 289 20353
+ 4748 20356
= 20360 4749
= 20356 1
+ 52 19957
+ 16574 397
+ 1 397
= 20364 20365
refl 20363
law 20367
subst 20366 52 1 16636 20368
spec 16643 1 16644
subst 20362 20363 20161 20369 20370
refl 20359
law 20372
subst 20361 20353 20161 20371 20373
+ 1 20356
= 20357 20375
= 20355 1
+ 6581 218
= 20378 1
+ 51 55
+ 51 218
= 20381 289
refl 20380
law 20383
subst 20382 55 1 17133 20384
+ 1 218
= 20378 20386
refl 6600
law 20388
subst 20387 6581 51 6594 20389
subst 20379 20380 289 20385 20390
spec 6601 1 6607
subst 20377 6600 289 20391 20392
refl 20354
law 20394
subst 20376 6599 289 20393 20395
subst 20358 20359 20351 20374 20396
spec 5925 289 20340
subst 20350 20354 20351 20397 20398
subst 20350 20351 20163 20352 20399
* 289 193
* 4748 6
= 20402 5923
refl 20401
law 20404
subst 20403 193 289 19208 20405
* 1 6
= 19977 20407
refl 19974
law 20409
subst 20408 193 289 19208 20410
subst 20347 20401 20348 20406 20411
subst 20347 20348 20163 20400 20412
refl 20344
law 20414
subst 20346 19974 20163 20413 20415
* 1 19977
= 19978 20417
refl 19975
law 20419
subst 20418 193 289 19208 20420
subst 20160 20344 20164 20416 20421
subst 20160 20164 19972 20343 20422
refl 19976
law 20424
subst 20159 19975 19972 20423 20425
subst 19981 20141 19982 20158 20426
subst 19981 19982 19973 20140 20427
subst 19980 19976 19973 20428 20425
+ 51 20161
* 4746 20430
+ 51 4748
+ 51 20165
* 20432 20433
= 20434 1
+ 1 20170
+ 51 20436
+ 20430 20437
+ 5 20172
+ 51 20439
+ 20433 20440
= 20441 1
+ 20161 20437
+ 51 20443
+ 20165 20440
+ 51 20445
= 20446 289
= 20445 1
+ 19957 20437
+ 1 20449
+ 397 20440
+ 5 20451
= 20452 8
= 20451 1
+ 19957 20436
+ 51 20455
+ 397 20439
+ 51 20457
= 20458 289
= 20457 1
spec 20194 20170 20195
subst 20460 20188 19970 20199 20461
refl 20456
law 20463
subst 20459 20455 19970 20462 20464
spec 20030 20436 20037
subst 20454 20456 19998 20465 20466
refl 20450
law 20468
subst 20453 20449 19998 20467 20469
spec 20201 20437 20202
subst 20448 20450 19999 20470 20471
subst 20448 19999 19972 20000 20472
refl 20444
law 20474
subst 20447 20443 19972 20473 20475
+ 20433 1
+ 51 20200
= 20477 20478
spec 4752 20161 4753
spec 20479 20437 20480
subst 20442 20444 19973 20476 20481
* 51 20430
* 289 20430
+ 20483 20484
* 51 20433
* 4748 20433
+ 20486 20487
= 20488 1
+ 20430 20484
+ 20433 20487
= 20491 20477
= 20487 1
+ 1 19966
+ 20430 20494
+ 5 19983
+ 20433 20496
= 20497 1
+ 20161 20494
+ 51 20499
+ 20165 20496
+ 51 20501
= 20502 289
= 20501 1
+ 19957 20494
+ 1 20505
+ 397 20496
+ 5 20507
= 20508 8
spec 20194 19966 20195
refl 20506
law 20511
subst 20509 20505 20170 20510 20512
spec 20201 20494 20202
subst 20504 20506 20436 20513 20514
refl 20500
law 20516
subst 20503 20499 20436 20515 20517
spec 20479 20494 20480
subst 20498 20500 20437 20518 20519
* 1 20430
+ 20483 20521
* 5 20433
+ 20486 20523
= 20524 1
+ 20430 20521
+ 20433 20523
= 20527 20477
= 20523 1
+ 52 20243
+ 16574 20245
= 20531 1
+ 1 20243
+ 5 20245
= 20534 8
refl 20533
law 20536
subst 20535 20243 19966 20252 20537
+ 1 20245
= 20531 20539
refl 20530
law 20541
subst 20540 52 1 16636 20542
subst 20532 20533 20494 20538 20543
spec 16643 20161 16644
subst 20529 20530 20494 20544 20545
refl 20526
law 20547
subst 20528 20521 20494 20546 20548
+ 1 20523
= 20524 20550
= 20486 1
+ 6581 20284
+ 6581 20286
= 20554 1
+ 51 20284
+ 51 20286
= 20557 289
refl 20556
law 20559
subst 20558 20284 20161 20313 20560
= 20554 20317
refl 20553
law 20563
subst 20562 6581 51 6594 20564
subst 20555 20556 20430 20561 20565
spec 6601 20161 6607
subst 20552 20553 20430 20566 20567
refl 20522
law 20569
subst 20551 20483 20430 20568 20570
subst 20525 20526 20495 20549 20571
spec 5925 20430 20340
subst 20493 20522 20495 20572 20573
subst 20493 20495 20437 20520 20574
refl 20490
law 20576
subst 20492 20484 20437 20575 20577
+ 1 20487
= 20488 20579
refl 20485
law 20581
subst 20580 20483 20430 20568 20582
subst 20489 20490 20438 20578 20583
* 20432 1
+ 55 5923
= 20585 20586
spec 5926 289 5927
spec 20587 20430 20588
subst 20435 20485 20438 20584 20589
subst 20435 20438 19973 20482 20590
* 193 1
s 20592
* 4746 20593
* 20432 19963
= 20595 20585
= 19963 1
+ 20161 51
+ 20165 51
= 20599 1
+ 51 19957
+ 1 20601
spec 18056 19957 18058
+ 19957 51
+ 1 20604
+ 397 51
+ 5 20606
= 20607 8
= 20028 20365
spec 15 19957 1518
spec 20609 51 20610
refl 20605
law 20612
subst 20608 20604 20601 20611 20613
spec 20201 51 20202
subst 20600 20605 20602 20614 20615
subst 20600 20602 20430 20603 20616
s 20161
= 1 20599
+ 20161 0
s 20620
+ 20165 0
s 20622
= 20623 193
add0 20161
law 20625
refl 20621
law 20627
subst 20624 20620 20161 20626 20628
addS 20161 0
law 20630
subst 20600 20621 20618 20629 20631
refl 20598
law 20633
subst 20619 20598 20618 20632 20634
= 19963 193
= 19962 1
* 289 1
* 4748 5
= 20639 1
+ 55 19957
+ 218 397
= 20642 20365
refl 20641
law 20644
subst 20643 55 1 17133 20645
spec 5925 1 20340
subst 20640 20641 20161 20646 20647
= 19962 64
refl 20592
law 20650
subst 20649 193 289 19208 20651
subst 20637 20638 20161 20648 20652
refl 20593
law 20654
subst 20636 20592 20161 20653 20655
subst 20597 20618 20598 20635 20656
subst 20597 20598 20430 20617 20657
refl 20594
law 20659
subst 20596 20593 20430 20658 20660
* 1 19963
= 19964 20662
s 193
= 12264 1
+ 289 51
+ 4748 51
= 20667 1
+ 51 7054
+ 51 19159
= 20670 289
refl 20669
law 20672
subst 20671 7054 289 19192 20673
spec 4751 51 19187
subst 20668 20669 4746 20674 20675
s 289
= 1 20667
+ 289 0
s 20679
+ 4748 0
s 20681
= 20682 193
add0 289
law 20684
refl 20680
law 20686
subst 20683 20679 289 20685 20687
addS 289 0
law 20689
subst 20668 20680 20677 20688 20690
refl 20666
law 20692
subst 20678 20666 20677 20691 20693
= 12264 193
refl 20664
law 20696
subst 20695 193 289 19208 20697
subst 20665 20677 20666 20694 20698
subst 20665 20666 4746 20676 20699
* 20664 20593
refl 20701
law 20702
subst 20663 20664 4746 20700 20703
subst 19965 20594 20431 20661 20704
subst 19965 20431 19973 20591 20705
subst 19965 19973 19976 20429 20706
subst 19960 193 5 19961 20707
mp 19953 19954 20708
intro 20709
mp 19950 1518 20710
intro 20711
gen 20712
mp 196 19943 20713
intro 20714
dne 20715
intro 20716
gen 20717
mp 405 19941 20718
intro 20719
spec 198 1 1518
= 0 1
imp 20722 89
imp 302 20723
spec 189 0 1518
spec 20724 1 20725
mp 302 20726 1518
subst 12202 1 0 1518 12284
mp 20722 20727 20728
intro 20729
mp 192 20721 20730
intro 20731
gen 20732
mp 396 20720 20733
intro 20734
imp 383 89
all 20736
= 15163 17
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 673 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
* 193 5
spec 373 20748 1518
spec 20747 17 20749
imp 681 89
all 20751
imp 20752 89
spec 20751 1 1518
imp 15170 681
* 438 1
+ 20756 5
= 20757 569
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 2314 20762
imp 20763 89
imp 20764 2323
all 20765
= 376 576
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 242 20771
imp 20772 89
imp 20773 2333
all 20774
all 20775
spec 387 112 1518
spec 20776 17 20777
spec 20766 5 20778
spec 20755 1 20779
mp 383 20780 1518
mp 251 20754 20781
intro 20782
mp 20753 1518 20783
intro 20784
gen 20785
mp 20737 20750 20786
intro 20787
dne 20788
gen 20789
gen 20790
gen 20791
mp 394 20735 20792
intro 20793
mp 382 1518 15309
intro 20795
dne 20796
mp 242 1518 20797
mp 380 1518 1518
intro 20799
intro 20800
mp 382 1518 20801
intro 20802
dne 20803
spec 521 1 1518
= 1 15322
subst 20806 376 127 1518 15330
subst 12183 376 244 15331 20807
mp 245 20805 20808
intro 20809
mp 523 1518 20810
intro 20811
gen 20812
mp 379 20804 20813
intro 20814
dne 20815
mp 248 20798 20816
intro 20817
intro 20818
gen 20819
gen 20820
gen 20821
gen 20822
mp 388 20794 20823
intro 20824
= 362 168
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
imp 360 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 372 20835
all 20836
= 7 168
imp 20838 89
all 20839
imp 20840 89
+ 19944 5
= 20842 0
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20841 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
ind 372
+ 58 0
= 20854 0
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 293 20859
imp 20860 89
spec 20850 0 1518
mp 293 1518 19124
* 193 0
+ 20864 0
= 20865 0
spec 20856 0 1518
* 6 0
+ 20868 0
= 20869 1
mul0 193
law 20871
add0 20864
law 20873
subst 20870 20864 0 20872 20874
mp 20866 20867 20875
intro 20876
mp 20858 20863 20877
intro 20878
mp 20861 20862 20879
intro 20880
mp 20852 20853 20881
+ 628 5
= 20883 356
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
imp 18225 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
mp 366 1518 1518
intro 20894
intro 20895
mp 368 1518 20896
intro 20897
dne 20898
+ 15369 5
= 20900 618
imp 20901 89
all 20902
imp 20903 89
imp 20904 89
imp 18316 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
= 6 356
imp 20911 89
= 13245 618
imp 20913 89
all 20914
imp 20915 89
+ 628 168
= 20917 356
imp 20918 89
all 20919
imp 20920 89
imp 20921 89
imp 20916 20922
imp 20923 89
spec 20908 6 1518
imp 19158 89
= 13250 5
imp 20927 89
all 20928
imp 20929 89
imp 20926 20930
imp 9153 20931
spec 210 6 1518
spec 20932 356 20933
mp 14528 20934 1518
mp 20912 20935 1518
mp 20916 1518 20936
+ 361 6
= 20938 168
spec 20919 1 1518
+ 625 168
= 20941 1
s 362
s 15353
= 20944 193
refl 20943
law 20946
subst 20945 362 17 1518 20947
addS 361 5
law 20949
subst 20942 20943 168 20948 20950
mp 20939 20940 20951
intro 20952
mp 20921 20937 20953
intro 20954
mp 20924 20925 20955
intro 20956
mp 20910 1518 20957
intro 20958
+ 628 0
= 20960 356
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
imp 16118 20965
imp 20966 89
spec 20908 0 1518
spec 293 112 1518
mp 16118 1518 20969
* 356 193
+ 20971 0
= 20972 168
spec 20962 193 1518
+ 15796 0
= 20975 1
+ 361 356
= 15637 1
+ 64 1
+ 64 168
= 20979 20980
= 1 618
= 1 168
refl 6
law 20984
subst 20983 6 356 1518 20985
refl 356
law 20987
subst 20982 356 6 20986 20988
+ 58 6
refl 20990
law 20991
subst 20981 6 356 20989 20992
subst 20978 20938 168 20951 20993
mulS 356 1
law 20995
add0 20971
law 20997
subst 20976 20971 20977 20996 20998
subst 20976 20977 168 20994 20999
mp 20973 20974 21000
intro 21001
mp 20964 20970 21002
intro 21003
mp 20967 20968 21004
intro 21005
mp 20910 1518 21006
intro 21007
mp 20912 20959 21008
intro 21009
dne 21010
mp 20910 1518 21011
intro 21012
gen 21013
mp 365 20899 21014
intro 21015
dne 21016
intro 21017
mp 368 1518 15527
intro 21019
dne 21020
mp 360 21018 21021
mp 20893 1518 21022
intro 21023
gen 21024
mp 371 1518 21025
intro 21026
dne 21027
intro 21028
gen 21029
mp 20837 20882 21030
gen 21031
mp 374 20825 21032
intro 21033
= 8 356
imp 21035 89
all 21036
imp 21037 89
imp 21038 341
imp 302 21039
all 21040
imp 21041 345
imp 21042 89
imp 21043 89
imp 302 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 353 21049
all 21050
= 8 0
imp 21052 89
all 21053
imp 21054 89
imp 21055 341
imp 302 21056
all 21057
imp 21058 200
imp 21059 89
imp 21060 89
imp 302 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
ind 353
= 59 168
imp 21068 89
all 21069
imp 21070 89
imp 21055 21071
imp 302 21072
all 21073
imp 102 89
imp 21074 21075
imp 21076 89
imp 21077 89
imp 293 21078
imp 21079 89
spec 21064 193 1518
= 289 0
imp 21082 89
all 21083
imp 21084 89
spec 181 0 1518
imp 108 302
imp 298 21087
all 21088
spec 125 51 1518
spec 21089 1 21090
spec 21088 0 21091
mp 302 21092 1518
mp 21055 21093 1518
mp 21085 21086 21094
intro 21095
dne 21096
intro 21097
intro 21098
gen 21099
mp 21074 1518 21100
mp 102 21101 15145
intro 21102
mp 21077 20863 21103
intro 21104
mp 21080 21081 21105
intro 21106
mp 21066 21067 21107
= 8 618
imp 21109 89
all 21110
imp 21111 89
imp 21112 341
imp 302 21113
all 21114
imp 692 89
imp 21115 21116
imp 21117 89
imp 21118 89
imp 302 21119
imp 21120 89
imp 21121 89
all 21122
imp 21123 89
* 5 168
= 289 21125
imp 21126 89
all 21127
imp 21128 89
* 17 356
= 59 21130
imp 21131 89
all 21132
imp 21133 89
imp 21038 21134
imp 302 21135
all 21136
= 113 21125
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 21137 21142
imp 21143 89
imp 21144 89
imp 21129 21145
imp 21146 89
spec 21122 20407 1518
= 289 168
imp 21149 89
all 21150
imp 21151 89
spec 309 1 1518
spec 308 6 21153
mp 302 21154 1518
spec 293 5 1518
mp 21152 21155 21156
mp 21129 1518 21157
imp 20983 89
= 70 112
imp 21160 89
all 21161
imp 21162 89
= 70 148
imp 21164 89
all 21165
imp 21166 89
imp 21163 21167
spec 322 1 1518
spec 321 5 21169
spec 21168 168 21170
imp 421 473
imp 302 21172
spec 21173 1 1518
mp 302 21174 1518
spec 324 17 18437
spec 209 168 15893
mp 21038 21177 1518
mp 21159 21178 1518
mp 360 21176 21179
mp 337 21175 21180
mp 341 21171 21181
mp 21134 1518 21182
intro 21183
= 64 21125
spec 21132 5 1518
= 12894 21130
subst 12202 1 168 1518 12284
* 1 356
= 361 21189
spec 66 168 1518
spec 21190 5 21191
subst 21187 168 1 21188 21192
mp 21185 21186 21193
intro 21194
mp 21134 1518 21195
intro 21196
mp 21159 21184 21197
intro 21198
dne 21199
intro 21200
intro 21201
gen 21202
mp 21137 1518 21203
= 8 21125
imp 21205 89
all 21206
imp 21207 89
spec 14329 1 14330
spec 16060 20407 21209
mp 121 21210 1518
spec 332 1 1518
spec 331 6 21212
mp 21152 21213 21156
mp 21208 21211 21214
mp 21141 21204 21215
intro 21216
mp 21144 21158 21217
intro 21218
mp 21147 21148 21219
intro 21220
intro 21221
mp 121 1518 1518
intro 21223
intro 21224
mp 346 1518 21225
intro 21226
dne 21227
mp 121 21222 21228
intro 21229
mp 344 1518 1518
intro 21231
intro 21232
mp 346 1518 21233
intro 21234
dne 21235
mp 344 21230 21236
intro 21237
mp 347 1518 1518
intro 21239
intro 21240
mp 349 1518 21241
intro 21242
dne 21243
mp 347 21238 21244
intro 21245
mp 349 1518 14485
intro 21247
dne 21248
mp 302 21246 21249
intro 21250
mp 350 21251 1518
mp 21124 1518 21252
intro 21253
gen 21254
mp 352 1518 21255
intro 21256
dne 21257
intro 21258
gen 21259
mp 21051 21108 21260
gen 21261
mp 355 21034 21262
intro 21263
+ 16577 1
= 21265 69
imp 21266 89
all 21267
imp 21268 89
= 25 16577
imp 21270 89
all 21271
imp 21272 89
= 113 17415
imp 21274 89
all 21275
imp 21276 89
+ 17415 1
= 21278 5
imp 21279 89
all 21280
imp 21281 89
imp 21282 121
imp 21277 21283
spec 16061 16574 16062
spec 21284 59 21285
= 5 16574
spec 15900 16574 15901
= 1 16577
refl 16574
law 21290
subst 21289 16574 5 16600 21291
mp 21287 21288 21292
mp 21273 21286 21293
= 21278 148
imp 21295 89
all 21296
imp 21297 89
imp 302 21298
imp 18247 21299
= 147 17426
imp 21301 89
all 21302
imp 21303 89
imp 108 21304
imp 16110 21305
all 21306
= 5841 112
imp 21308 89
all 21309
imp 21310 89
* 252 17
+ 21312 1
= 21313 148
imp 21314 89
all 21315
imp 21316 89
imp 108 21317
imp 21311 21318
all 21319
all 21320
spec 157 5 1518
spec 21321 5 21322
spec 21307 51 21323
spec 21300 1 21324
mp 14520 21325 14522
mp 302 21326 1518
mp 21269 21294 21327
intro 21328
gen 21329
gen 21330
mp 333 21264 21331
intro 21332
+ 19161 1
= 21334 19159
imp 21335 89
all 21336
imp 21337 89
= 17294 18
imp 21339 89
all 21340
imp 21341 89
imp 21342 16058
all 21343
spec 166 5 1518
spec 21344 1 21345
spec 164 51 21346
= 169 19159
imp 21348 89
all 21349
imp 21350 89
= 21334 168
imp 21352 89
all 21353
imp 21354 89
+ 17578 1
= 21356 356
imp 21357 89
all 21358
imp 21359 89
= 21356 5
imp 21361 89
all 21362
imp 21363 89
imp 9153 21364
imp 21360 21365
+ 16746 1
= 21367 17
imp 21368 89
all 21369
imp 21370 89
= 21367 5
imp 21372 89
all 21373
imp 21374 89
imp 108 21375
imp 21371 21376
all 21377
spec 125 19159 1518
spec 21378 6 21379
spec 21366 7054 21380
= 19159 6
imp 19163 21364
spec 110 19159 1518
spec 21383 6 21384
subst 20983 6 4748 19180 20985
subst 19163 4748 6 21386 19160
mp 21382 21385 21387
mp 21355 21381 21388
= 7 19159
imp 21390 89
all 21391
imp 21392 89
= 722 168
imp 21394 89
all 21395
imp 21396 89
imp 186 9153
imp 21397 21398
spec 9166 193 9167
spec 21399 7054 21400
mp 173 21401 1518
= 193 7054
imp 19190 186
spec 110 193 1518
spec 21404 7054 21405
subst 19193 7054 289 19192 19206
subst 19190 289 7054 21407 19208
mp 21403 21406 21408
mp 21393 21402 21409
mp 21351 21389 21410
mp 21338 21347 21411
intro 21412
gen 21413
gen 21414
mp 326 21333 21415
intro 21416
= 17074 406
imp 21418 89
all 21419
imp 21420 89
* 112 64
= 21422 69
spec 21419 64 1518
* 127 17227
= 21425 1
* 311 5
* 17426 17
= 21428 12894
refl 21427
law 21430
subst 21429 311 17 1518 21431
= 1 21428
spec 17934 1 17935
spec 17461 5 21434
subst 21433 21427 21422 21435 21431
subst 21426 21427 69 21432 21436
mp 21423 21424 21437
intro 21438
mp 21421 1518 21439
intro 21440
gen 21441
mp 314 1518 21442
intro 21443
dne 21444
intro 21445
gen 21446
gen 21447
gen 21448
mp 323 21417 21449
intro 21450
+ 6581 1
= 21452 69
imp 21453 89
all 21454
imp 21455 89
= 289 6581
imp 21457 89
all 21458
imp 21459 89
= 21452 5
imp 21461 89
all 21462
imp 21463 89
imp 21464 302
imp 21460 21465
spec 21089 6581 21090
spec 21466 59 21467
= 51 6581
= 51 1
imp 21470 302
spec 110 51 1518
spec 21471 6581 21472
= 1 6581
refl 6581
law 21475
subst 21474 6581 51 6594 21476
mp 21469 21473 21477
mp 21460 21468 21478
= 21452 148
imp 21480 89
all 21481
imp 21482 89
imp 302 21483
imp 550 21484
= 16129 17426
imp 21486 89
all 21487
imp 21488 89
imp 108 21489
imp 417 21490
all 21491
spec 16144 5 16145
spec 21492 51 21493
spec 21485 1 21494
mp 298 21495 1518
mp 302 21496 1518
mp 21456 21479 21497
intro 21498
intro 21499
gen 21500
gen 21501
mp 310 21451 21502
intro 21503
imp 97 293
spec 175 0 1518
spec 21505 1 21506
mp 97 21507 18207
gen 21508
mp 294 21504 21509
intro 21510
= 51 225
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 223 21516
imp 21517 89
= 51 244
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 242 21523
imp 21524 89
s 17722
+ 21526 1
= 21527 258
imp 21528 89
all 21529
imp 21530 89
+ 263 17722
= 51 21532
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
imp 21531 21537
imp 21538 89
imp 21525 21539
imp 236 21540
all 21541
all 21542
imp 21518 89
imp 21543 21544
imp 21545 89
imp 21546 89
imp 21518 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
spec 285 51 1518
* 168 51
s 21554
= 7 21555
imp 21556 89
all 21557
imp 21558 89
* 1 21555
+ 21560 5
= 51 21561
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
imp 21559 21566
imp 21567 89
s 17203
+ 21569 1
* 256 51
s 21571
= 21570 21572
imp 21573 89
all 21574
imp 21575 89
* 1 21572
+ 21577 17203
= 51 21578
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
imp 21576 21583
imp 21584 89
imp 21568 21585
imp 236 21586
all 21587
all 21588
imp 9789 89
imp 21589 21590
imp 21591 89
imp 21592 89
imp 9789 21593
imp 21594 89
spec 21550 51 1518
mp 21589 1518 14584
mp 9789 21597 9999
intro 21598
mp 21592 10000 21599
intro 21600
mp 21595 21596 21601
intro 21602
mp 21552 21553 21603
intro 21604
gen 21605
mp 288 21511 21606
intro 21607
spec 9166 1 9167
spec 18201 5 21609
spec 13464 1 13465
mp 108 21611 1518
mp 187 21612 1518
mp 186 21610 21613
mp 204 21614 1518
mp 14565 14566 21615
intro 21616
dne 21617
intro 21618
intro 21619
gen 21620
gen 21621
mp 215 21608 21622
intro 21623
mp 192 20721 1518
= 619 112
imp 21626 89
all 21627
imp 21628 89
spec 21627 1 1518
+ 618 5
= 21631 1
= 1 133
refl 135
law 21634
subst 21633 135 17 1518 21635
subst 991 17 135 21636 12516
= 21631 128
+ 51 14336
+ 112 193
+ 127 6
= 1 21641
= 21641 1
+ 112 289
+ 127 4748
= 21645 1
+ 51 113
+ 51 14139
= 21648 289
spec 16970 1 16971
refl 21647
law 21651
subst 21649 113 14336 21650 21652
+ 127 289
+ 51 128
= 21654 21655
spec 16982 51 16983
spec 21656 1 21657
subst 21646 21647 21639 21653 21658
= 21641 128
refl 21640
law 21661
subst 21660 193 289 19208 21662
subst 21643 21644 21639 21659 21663
subst 21642 21640 21639 21664 21662
+ 17370 1
+ 16723 5
= 21667 1
+ 16723 1
= 21669 21655
spec 4752 112 4753
spec 21670 1 21671
subst 21668 21647 21639 21653 21672
= 21631 13
refl 722
law 21675
subst 21674 356 17370 17596 21676
subst 21632 21666 21639 21673 21677
subst 21632 21639 21640 21665 21678
subst 21638 193 5 19961 21679
subst 21632 135 17 21637 21680
mp 18196 21630 21681
intro 21682
mp 21629 1518 21683
intro 21684
gen 21685
mp 196 21625 21686
intro 21687
dne 21688
mp 18199 1518 21689
intro 21690
= 112 113
= 1 17582
refl 19166
law 21694
subst 21693 19166 17 19578 21695
subst 21692 0 1 20728 21696
subst 5263 25 5 1518 21697
mp 37 1518 21698
intro 21699
dne 21700
mp 18199 1518 21701
intro 21702
mp 192 21691 21703
intro 21704
dne 21705
mp 18199 1518 21706
intro 21707
gen 21708
mp 107 1518 21709
intro 21710
dne 21711
intro 21712
intro 21713
gen 21714
gen 21715
mp 211 21624 21716
intro 21717
imp 186 89
= 8 168
imp 21720 89
all 21721
imp 21722 89
imp 21719 21723
all 21724
imp 206 21725
all 21726
imp 97 89
imp 21728 21055
all 21729
ind 206
mp 97 1518 18207
intro 21732
dne 21733
intro 21734
gen 21735
mp 21730 21731 21736
= 25 356
imp 21738 89
all 21739
imp 21740 89
spec 175 1 1518
spec 174 17 21742
imp 21116 421
spec 21744 1 1518
= 619 6
imp 21746 89
all 21747
imp 21748 89
imp 692 21749
spec 175 17 1518
spec 21750 1 21751
mp 121 21752 1518
subst 9163 193 5 19961 21753
mp 18199 1518 21754
intro 21755
mp 345 21745 21756
mp 337 21743 21757
subst 21112 193 5 19961 21758
mp 21741 1518 21759
intro 21760
gen 21761
mp 196 21625 21762
intro 21763
dne 21764
mp 21723 1518 21765
intro 21766
spec 97 6 1518
subst 21038 0 1 20728 21768
mp 21723 1518 21769
intro 21770
mp 192 21767 21771
intro 21772
dne 21773
intro 21774
gen 21775
intro 21776
gen 21777
mp 21727 21737 21778
mp 207 21718 21779
intro 21780
= 193 0
imp 21782 89
= 6 193
imp 21784 89
all 21785
imp 21786 89
imp 21783 21787
imp 198 21788
all 21789
= 0 0
imp 21791 89
= 0 193
imp 21793 89
all 21794
imp 21795 89
imp 21792 21796
ind 198
refl 0
law 21799
mp 21791 1518 21800
intro 21801
dne 21802
intro 21803
mp 21797 21798 21804
= 193 193
spec 21785 1 1518
refl 193
law 21808
mp 21806 21807 21809
intro 21810
intro 21811
intro 21812
gen 21813
mp 21790 21805 21814
mp 199 21781 21815
intro 21816
mp 186 21610 1518
spec 110 1 1518
spec 109 5 21819
subst 6814 5 1 1518 12375
mp 12202 21820 21821
mp 204 21818 21822
mp 14565 14566 21823
intro 21824
intro 21825
gen 21826
gen 21827
mp 190 21817 21828
intro 21829
nz 1
law 21831
+ 5 193
= 21833 19164
+ 1 6
= 21835 6664
= 6 0
imp 21836 21837
+ 1 168
= 21839 13
= 168 5
imp 21840 21841
all 21842
spec 46 193 1518
spec 21843 0 21844
spec 21838 5 21845
+ 17 6
= 21847 1
= 1 19166
refl 19164
law 21850
subst 21849 19164 5 19170 21851
subst 19142 5 19164 21852 1518
+ 17 4748
= 21854 1
+ 17 289
= 21856 19152
spec 16824 51 16825
spec 21857 1 21858
subst 21855 4750 19139 19150 21859
= 21847 25
refl 21833
law 21862
subst 21861 193 289 19208 21863
subst 21848 18055 19139 21860 21864
subst 21848 19139 7 19185 21865
subst 21848 7 19164 21853 21866
mp 21834 21846 21867
mp 21782 21832 21868
mp 89 1518 21869
intro 21870
gen 21871
mp 179 1518 21872
intro 21873
dne 21874
intro 21875
gen 21876
mp 182 21830 21877
intro 21878
spec 21395 1 1518
+ 356 5
= 21881 193
= 1 135
refl 25
law 21884
subst 21883 25 5 1518 21885
subst 6814 5 25 21886 12375
= 21881 1
+ 51 42
s 25
s 135
= 1 21891
= 21891 1
+ 42 51
+ 5 112
+ 21895 51
= 21896 1
+ 1 19143
spec 18056 17 18058
+ 1 19161
+ 5 17578
= 21901 8
refl 21900
law 21903
subst 21902 19161 19143 19573 21904
+ 21895 1
= 21906 16822
spec 22 17 16523
spec 21907 51 21908
subst 21897 21900 21898 21905 21909
subst 21897 21898 21889 21899 21910
s 42
= 1 21896
+ 42 0
s 21914
+ 21895 0
s 21916
= 21917 193
add0 42
law 21919
refl 21915
law 21921
subst 21918 21914 42 21920 21922
addS 42 0
law 21924
subst 21897 21915 21912 21923 21925
refl 21894
law 21927
subst 21913 21894 21912 21926 21928
= 21891 193
spec 14337 1 14338
refl 21890
law 21932
subst 21930 25 42 21931 21933
subst 21893 21912 21894 21929 21934
subst 21893 21894 21889 21911 21935
subst 21892 21890 21889 21936 21933
+ 17370 5
= 21938 1
+ 51 135
= 21940 289
refl 19152
law 21942
subst 21941 25 42 21931 21943
= 21666 21647
spec 4752 17 4753
spec 21945 1 21946
subst 21939 19152 21889 21944 21947
= 21881 13
refl 169
law 21950
subst 21949 168 19143 19588 21951
subst 21888 19151 21889 21948 21952
subst 21888 21889 21890 21937 21953
subst 21882 25 5 21887 21954
mp 170 21880 21955
intro 21956
mp 21397 1518 21957
intro 21958
gen 21959
mp 107 1518 21960
intro 21961
dne 21962
intro 21963
gen 21964
gen 21965
mp 176 21879 21966
intro 21967
spec 130 1 1518
+ 113 5
= 21970 18
= 17294 113
= 14139 112
imp 21972 21973
= 14001 8
= 14000 5
imp 21975 21976
all 21977
spec 40 113 1518
spec 21978 17 21979
spec 21974 5 21980
+ 14139 17
= 21982 1
+ 1 21895
+ 133 5
= 1 21985
= 21985 1
+ 17 127
+ 21988 5
= 21989 1
+ 5 14336
spec 32 112 16840
+ 17 14139
= 21993 25
refl 16822
law 21995
subst 21994 113 14336 21650 21996
+ 21988 1
+ 17 128
= 21998 21999
spec 16480 112 16481
spec 22000 1 22001
subst 21990 16822 21991 21997 22002
subst 21990 21991 21984 21992 22003
= 21985 13
spec 16970 5 16971
refl 159
law 22007
subst 22005 135 21895 22006 22008
subst 21987 21906 21984 22004 22009
subst 21986 159 21984 22010 22008
+ 14336 5
+ 5 127
+ 22013 17
= 22014 1
+ 1 135
+ 5 133
= 22017 8
refl 22016
law 22019
subst 22018 135 21895 22006 22020
+ 22013 1
= 22022 16991
spec 22 112 16523
spec 22023 5 22024
subst 22015 22016 21984 22021 22025
= 21982 42
refl 21970
law 22028
subst 22027 113 14336 21650 22029
subst 21983 22012 21984 22026 22030
subst 21983 21984 159 22011 22031
subst 21983 159 18 1518 22032
mp 21971 21981 22033
mp 114 21969 22034
intro 22035
mp 132 1518 22036
intro 22037
gen 22038
mp 162 1518 22039
intro 22040
dne 22041
intro 22042
gen 22043
gen 22044
gen 22045
mp 167 21968 22046
intro 22047
* 252 112
+ 22049 1
= 22050 146
imp 22051 89
all 22052
imp 22053 89
* 569 127
+ 22055 1
= 22056 22049
imp 22057 89
all 22058
imp 22059 89
+ 17203 17074
+ 22049 22061
= 22062 146
spec 22058 22061 1518
+ 13089 64
+ 22055 22065
= 22066 1262
= 1 16367
refl 532
law 22069
subst 22068 532 127 1518 22070
subst 4724 127 532 22071 4726
* 16367 5
+ 13089 22073
+ 22055 22074
* 16367 1
= 22075 22076
= 1 14139
refl 113
law 22079
subst 22078 113 17 1518 22080
subst 991 17 113 22081 12516
= 22075 1
+ 17203 854
+ 5946 22084
+ 64 22085
* 532 113
* 16367 14139
= 1 22088
= 22088 1
+ 5 252
* 22091 14336
+ 17 569
* 22093 22013
= 22094 1
+ 64 17203
+ 5946 854
+ 22096 22097
+ 17227 13089
+ 1141 12988
+ 22099 22100
= 22101 1
+ 17203 22097
+ 64 22103
+ 13089 22100
+ 17227 22105
= 22106 17245
+ 13089 16450
+ 1141 18589
= 22108 22109
spec 19632 5946 19633
spec 22110 854 22111
refl 22104
law 22113
subst 22107 22103 22085 22112 22114
+ 22099 1
+ 17227 18589
= 22116 22117
spec 17361 17203 17362
spec 22118 22097 22119
subst 22102 22104 22086 22115 22120
* 5 14336
* 252 14336
+ 22122 22123
* 17 22013
* 569 22013
+ 22125 22126
= 22127 1
+ 22096 22123
+ 22099 22126
= 22130 22116
= 22126 1
+ 5861 22049
+ 5865 22055
= 22134 1
+ 5946 22049
+ 1141 22055
= 22137 16450
spec 17055 112 17056
refl 22136
law 22140
subst 22138 22049 854 22139 22141
+ 1 22055
= 22134 22143
refl 22133
law 22145
subst 22144 5861 5946 17057 22146
subst 22135 22136 22097 22142 22147
* 576 8
* 576 5
+ 22150 19776
= 22149 22151
all 22152
spec 74 252 1518
spec 22153 1 22154
spec 5868 112 22155
subst 22132 22133 22097 22148 22156
refl 22129
law 22158
subst 22131 22123 22097 22157 22159
+ 1 22126
= 22127 22161
= 22125 1
+ 59 17203
+ 69 13089
= 22165 19452
refl 22164
law 22167
subst 22166 59 64 18645 22168
spec 16591 1 16592
spec 72 112 22170
subst 22163 22164 22096 22169 22171
refl 22124
law 22173
subst 22162 22122 22096 22172 22174
subst 22128 22129 22098 22160 22175
* 22093 1
+ 70 5866
= 22177 22178
* 135 1
+ 311 59
= 22180 22181
all 22182
spec 80 5 1518
spec 22183 252 22184
spec 22179 14336 22185
subst 22095 22124 22098 22176 22186
subst 22095 22098 22086 22121 22187
* 22091 113
* 22093 14139
= 22190 22177
refl 22189
law 22192
subst 22191 113 14336 21650 22193
* 1 14139
= 22088 22195
spec 16685 5 16686
refl 22087
law 22198
subst 22196 532 22091 22197 22199
subst 22090 22189 22092 22194 22200
subst 22090 22092 22086 22188 22201
subst 22089 22087 22086 22202 22199
+ 5946 17203
+ 64 22204
+ 854 22205
+ 1141 13089
+ 17227 22207
+ 12988 22208
= 22209 1
+ 854 22204
+ 64 22211
+ 12988 22207
+ 17227 22213
= 22214 17245
= 22213 1
+ 854 17203
+ 5946 22217
+ 12988 13089
+ 1141 22219
= 22220 16450
+ 12988 1
+ 1 12988
= 22222 22223
spec 15 854 1518
spec 22224 17203 22225
refl 22218
law 22227
subst 22221 22217 22084 22226 22228
+ 12988 16450
+ 1141 22222
= 22230 22231
+ 13022 8
+ 13022 1
+ 5 22234
= 22233 22235
all 22236
spec 34 854 1518
spec 22237 5946 22238
spec 22232 17203 22239
subst 22216 22218 22085 22229 22240
refl 22212
law 22242
subst 22215 22211 22085 22241 22243
+ 12988 17245
+ 17227 22222
= 22245 22246
spec 22237 64 22238
spec 22247 22204 22248
subst 22210 22212 22086 22244 22249
* 532 1
+ 17203 22251
+ 854 22252
+ 12988 22074
= 22254 22222
= 22074 1
+ 64 5946
+ 17203 22257
+ 17227 1141
+ 13089 22259
= 22260 1
+ 17203 5946
+ 64 22262
+ 13089 1141
+ 17227 22264
= 22265 17245
spec 19453 5946 19454
refl 22263
law 22268
subst 22266 22262 22204 22267 22269
+ 13089 17245
= 22271 22117
spec 19632 64 19633
spec 22272 5946 22273
subst 22261 22263 22205 22270 22274
= 22074 18589
= 22073 1
* 22091 1
* 22093 5
= 22279 1
+ 59 5861
+ 69 5865
= 22282 1
+ 64 5861
+ 17227 5865
= 22285 17245
refl 22284
law 22287
subst 22286 5861 5946 17057 22288
= 22282 17061
refl 22281
law 22291
subst 22290 59 64 18645 22292
subst 22283 22284 22257 22289 22293
spec 22179 1 22185
subst 22280 22281 22257 22294 22295
= 22073 64
refl 22251
law 22298
subst 22297 532 22091 22197 22299
subst 22277 22278 22257 22296 22300
refl 22252
law 22302
subst 22276 22251 22257 22301 22303
subst 22256 22258 22205 22275 22304
refl 22253
law 22306
subst 22255 22252 22205 22305 22307
+ 1 22074
= 22075 22309
+ 22049 22252
refl 22311
law 22312
subst 22310 22049 854 22139 22313
subst 22083 22253 22206 22308 22314
subst 22083 22206 22086 22250 22315
subst 22083 22086 22087 22203 22316
subst 22077 113 17 22082 22317
subst 22067 532 127 22072 22318
mp 22063 22064 22319
intro 22320
mp 22060 1518 22321
intro 22322
gen 22323
mp 116 1518 22324
intro 22325
dne 22326
mp 22054 1518 22327
intro 22328
gen 22329
mp 131 1518 22330
intro 22331
dne 22332
intro 22333
intro 22334
gen 22335
gen 22336
gen 22337
gen 22338
mp 158 22048 22339
intro 22340
+ 252 112
+ 22342 1
= 22343 133
imp 22344 89
all 22345
imp 22346 89
+ 569 127
+ 22348 1
= 22349 22342
imp 22350 89
all 22351
imp 22352 89
+ 22342 8
= 22354 133
spec 22351 8 1518
+ 22348 18
= 22357 14336
+ 16367 1
= 22357 22359
= 22357 1
+ 112 252
+ 5 22362
+ 1 22363
+ 532 113
+ 16367 14139
= 1 22366
= 22366 1
+ 22091 14336
+ 22093 22013
= 22370 1
+ 1 22362
+ 5 22372
spec 32 22362 16840
+ 252 14336
+ 5 22375
+ 569 22013
+ 17 22377
= 22378 25
= 22377 1
+ 1 22342
+ 5 22348
= 22382 8
spec 16685 112 16686
refl 22381
law 22385
subst 22383 22342 22362 22384 22386
+ 569 8
+ 5 12178
= 22388 22389
+ 576 8
+ 5 9136
= 22391 22392
all 22393
spec 34 252 1518
spec 22394 1 22395
spec 22390 112 22396
subst 22380 22381 22372 22387 22397
refl 22376
law 22399
subst 22379 22375 22372 22398 22400
+ 22093 1
+ 17 12178
= 22402 22403
spec 16480 252 16481
spec 22404 14336 22405
subst 22371 22376 22373 22401 22406
subst 22371 22373 22364 22374 22407
+ 22091 113
+ 22093 14139
= 22410 22402
refl 22409
law 22412
subst 22411 113 14336 21650 22413
+ 1 14139
= 22366 22415
refl 22365
law 22417
subst 22416 532 22091 22197 22418
subst 22368 22409 22369 22414 22419
subst 22368 22369 22364 22408 22420
subst 22367 22365 22364 22421 22418
+ 22362 13
+ 127 569
+ 22424 16532
= 22425 1
+ 1 22091
+ 112 22427
+ 5 22093
+ 127 22429
= 22430 1
+ 112 22091
+ 1 22432
+ 127 22093
+ 5 22434
= 22435 8
+ 127 25
= 22437 21999
spec 16982 5 16983
spec 22438 252 22439
refl 22433
law 22441
subst 22436 22432 22363 22440 22442
spec 16992 22091 16993
subst 22431 22433 22364 22443 22444
+ 252 13
+ 112 22446
+ 569 16532
+ 127 22448
= 22449 128
= 22448 1
+ 1 532
+ 5 16367
= 22453 8
refl 22452
law 22455
subst 22454 532 22091 22197 22456
spec 22390 5 22396
subst 22451 22452 22427 22457 22458
refl 22447
law 22460
subst 22450 22446 22427 22459 22461
+ 22424 1
+ 127 12178
= 22463 22464
+ 532 1
= 22466 16979
all 22467
spec 23 112 1518
spec 22468 252 22469
spec 22465 13 22470
subst 22426 22447 22428 22462 22471
subst 22426 22428 22364 22445 22472
+ 22362 8
+ 22424 18
= 22475 22463
refl 22474
law 22477
subst 22476 8 13 16782 22478
+ 1 18
= 22357 22480
refl 22354
law 22482
subst 22481 22342 22362 22384 22483
subst 22361 22474 22423 22479 22484
subst 22361 22423 22364 22473 22485
subst 22361 22364 22365 22422 22486
subst 22360 113 17 22082 22487
subst 22358 532 127 22072 22488
mp 22355 22356 22489
intro 22490
mp 22353 1518 22491
intro 22492
gen 22493
mp 116 1518 22494
intro 22495
dne 22496
mp 22347 1518 22497
intro 22498
gen 22499
mp 131 1518 22500
intro 22501
dne 22502
intro 22503
intro 22504
gen 22505
gen 22506
gen 22507
gen 22508
mp 145 22341 22509
intro 22510
= 16990 17
spec 21309 8 1518
+ 252 18
= 22514 1
= 22514 13
= 1 14000
subst 22517 14139 112 1518 14146
subst 1473 112 14139 22518 12649
+ 1 22013
+ 14000 5
= 1 22521
= 22521 1
+ 14333 5
= 22524 1
+ 5 15355
spec 32 127 16840
+ 17 532
= 22528 25
spec 16747 1 16748
refl 16991
law 22531
subst 22529 128 15355 22530 22532
+ 14333 1
+ 17 5841
= 22534 22535
spec 16480 127 16481
spec 22536 1 22537
subst 22525 16991 22526 22533 22538
subst 22525 22526 22520 22527 22539
= 22521 13
spec 16747 5 16748
refl 17294
law 22543
subst 22541 14139 22013 22542 22544
subst 22523 22022 22520 22540 22545
subst 22522 17294 22520 22546 22544
+ 127 13
+ 252 16532
= 22549 1
+ 5 14000
= 22551 8
refl 22415
law 22553
subst 22552 14139 22013 22542 22554
all 22390
spec 34 127 1518
spec 22556 1 22557
spec 16981 5 22558
subst 22550 22415 22520 22555 22559
= 22514 5841
refl 16990
law 22562
subst 22561 8 13 16782 22563
subst 22515 22548 22520 22560 22564
subst 22515 22520 17294 22547 22565
subst 22516 14139 112 22519 22566
subst 22515 113 17 22082 22567
mp 22512 22513 22568
intro 22569
mp 21311 1518 22570
intro 22571
gen 22572
mp 116 1518 22573
intro 22574
dne 22575
mp 16058 1518 22576
intro 22577
gen 22578
mp 116 1518 22579
intro 22580
dne 22581
intro 22582
intro 22583
gen 22584
gen 22585
gen 22586
mp 126 22511 22587
intro 22588
= 19164 1
spec 106 0 1518
= 19166 1
subst 22592 5 1 1518 19170
mp 22590 22591 22593
intro 22594
intro 22595
gen 22596
gen 22597
mp 111 22589 22598
intro 22599
= 7054 193
spec 100 51 1518
= 1 6
subst 22603 193 289 19208 21809
subst 19194 289 193 22604 19192
mp 22601 22602 22605
intro 22606
gen 22607
mp 103 22600 22608
intro 22609
spec 95 1 1518
spec 3 1 1518
mp 3 22611 22612
intro 22613
gen 22614
mp 98 22610 22615
intro 22616
= 6664 1
spec 90 0 1518
mp 22618 22619 19198
intro 22620
gen 22621
mp 93 22617 22622
intro 22623
* 69 193
* 5 193
* 17 22626
= 22625 22627
imp 84 22628
all 22629
* 59 0
* 5 4741
= 22631 22632
ind 84
* 69 0
= 22635 1
* 5 0
* 17 0
= 22638 70
= 1 22637
mul0 1
law 22641
refl 4741
law 22643
subst 22640 4741 0 22642 22644
refl 22637
law 22646
subst 22639 0 4741 22645 22647
= 1 22638
mul0 5
law 22650
subst 22649 22637 0 22651 22647
subst 20722 22637 22632 22648 22652
mul0 59
law 22654
subst 22636 0 22632 22653 22655
mp 22633 22634 22656
* 406 6
= 22658 1
+ 82 69
* 406 5
+ 22661 406
= 22662 1
+ 83 69
+ 19883 406
= 22665 1
+ 59 5
* 17 22667
+ 69 17
* 112 22669
= 22670 311
* 17 6
= 1 22672
mulS 5 1
law 22674
refl 22626
law 22676
subst 22673 22626 22667 22675 22677
refl 22668
law 22679
subst 22671 22667 22626 22678 22680
= 1 22670
+ 69 1
* 112 22683
+ 19883 311
= 22684 22685
spec 17429 59 17430
spec 22686 5 22687
subst 22682 22668 22664 22688 22680
subst 22666 22668 22627 22681 22689
= 22662 18944
refl 22660
law 22692
subst 22691 82 83 1518 22693
subst 22663 22664 22627 22690 22694
mulS 69 1
law 22696
subst 22659 22660 22627 22695 22697
intro 22698
gen 22699
mp 22630 22657 22700
gen 22701
gen 22702
mp 87 22624 22703
intro 22704
+ 112 17
* 22706 5
= 22707 1
* 1 18
* 5 22706
= 22710 1
+ 12894 64
+ 17203 17227
= 22713 1
+ 70 64
+ 148 17227
+ 148 1
= 22716 22717
spec 66 1 1518
spec 65 5 22719
refl 22715
law 22721
subst 22718 64 59 22720 22722
+ 1 17227
= 22713 22724
spec 65 17 22719
refl 22712
law 22727
subst 22725 12894 70 22726 22728
subst 22714 22715 77 22723 22729
* 5 113
+ 17203 59
= 22731 22732
spec 73 17 16628
spec 22733 5 22734
subst 22711 22712 77 22730 22735
* 22706 1
* 1 22706
= 22737 22738
spec 66 18 1518
spec 22739 1 22740
subst 22708 22709 77 22736 22741
gen 22742
gen 22743
gen 22744
mp 81 22705 22745
intro 22746
* 17 21833
* 17 193
+ 69 22749
= 22748 22750
imp 72 22751
all 22752
* 5 6664
+ 59 22637
= 22754 22755
ind 72
* 17 19164
= 22758 1
= 69 1
+ 59 0
+ 69 0
= 22762 22683
refl 22761
law 22764
subst 22763 0 22637 22652 22765
= 1 22762
add0 59
law 22768
subst 22767 22761 59 22769 22765
subst 22760 22761 22755 22766 22770
= 22758 70
refl 22754
law 22773
subst 22772 6664 1 19198 22774
subst 22759 59 22755 22771 22775
mp 22756 22757 22776
* 112 21847
= 22778 1
* 17 9
s 18
* 112 22781
= 22782 1
+ 68 17
* 112 18
+ 22785 112
= 22786 1
+ 71 17
+ 406 148
+ 22789 112
= 22790 1
+ 70 17
+ 69 22792
+ 148 112
+ 406 22794
+ 406 1
= 22795 22796
* 112 6
= 1 22798
mulS 17 1
law 22800
refl 22749
law 22802
subst 22799 22749 22792 22801 22803
refl 22793
law 22805
subst 22797 22792 22749 22804 22806
+ 22789 1
+ 406 22717
= 22808 22809
+ 17198 5
+ 22811 1
+ 17198 8
= 22812 22813
all 22814
spec 23 69 1518
spec 22815 70 22816
spec 22810 17 22817
subst 22791 22793 22750 22807 22818
= 22786 14336
refl 22784
law 22821
subst 22820 68 71 1518 22822
subst 22787 22788 22750 22819 22823
mulS 17 8
law 22825
subst 22783 22784 22750 22824 22826
= 22778 311
addS 5 1
law 22829
refl 22748
law 22831
subst 22828 21833 9 22830 22832
subst 22779 22780 22750 22827 22833
intro 22834
gen 22835
mp 22753 22777 22836
gen 22837
gen 22838
mp 75 22747 22839
intro 22840
= 22626 20748
imp 65 22842
all 22843
= 4741 48
ind 65
= 22637 1
* 0 5
= 1 22848
spec 49 1 1518
refl 48
law 22851
subst 22849 48 0 22850 22852
subst 22847 0 48 22853 22642
mp 22845 22846 22854
= 22672 1
= 22669 1
+ 64 5
* 6 17
= 1 22859
spec 62 1 1518
spec 61 5 22861
refl 20748
law 22863
subst 22860 20748 22858 22862 22864
= 22669 42
refl 22667
law 22867
subst 22866 59 64 1518 22868
subst 22857 22858 20748 22865 22869
subst 22856 22667 20748 22870 22675
intro 22871
gen 22872
mp 22844 22855 22873
gen 22874
mp 67 22841 22875
intro 22876
* 6 193
+ 22626 193
= 22878 22879
imp 61 22880
all 22881
+ 4741 0
= 20864 22883
ind 61
= 20868 1
+ 22637 0
= 1 22887
add0 4741
law 22889
refl 22883
law 22891
subst 22888 22883 4741 22890 22892
subst 20722 4741 22883 22893 22645
subst 22886 0 22883 22894 20872
mp 22884 22885 22895
* 168 6
= 22897 1
+ 19417 168
= 22899 1
+ 60 6
+ 69 5
+ 22902 168
= 22903 1
+ 60 5
s 22905
+ 22902 17
s 22907
= 22908 1
+ 22667 1
s 22910
+ 22669 5
s 22912
= 22913 1
+ 22667 193
+ 22669 6
= 22916 21835
refl 22915
law 22918
subst 22917 22667 22626 22678 22919
= 1 22916
addS 22667 1
law 22922
subst 22921 22915 22911 22923 22919
subst 22914 22915 22879 22920 22924
= 22908 193
+ 22902 1
+ 22683 5
= 22927 22928
+ 502 1
+ 22796 5
= 22930 22931
all 22932
spec 29 59 1518
spec 22933 1 22934
spec 22929 5 22935
refl 22906
law 22937
subst 22926 22905 22910 22936 22938
subst 22909 22911 22879 22925 22939
addS 60 5
law 22941
subst 22904 22906 22879 22940 22942
= 22899 21839
subst 22944 58 60 1518 20992
subst 22900 22901 22879 22943 22945
mulS 6 1
law 22947
subst 22898 20990 22879 22946 22948
intro 22949
gen 22950
mp 22882 22896 22951
gen 22952
mp 63 22877 22953
intro 22954
* 51 193
= 22956 193
imp 56 22957
all 22958
* 51 0
= 22960 0
ind 56
mul0 51
law 22963
mp 22961 22962 22964
* 51 6
= 22966 1
+ 55 51
+ 218 51
= 22969 1
+ 55 0
s 22971
+ 218 0
s 22973
= 22974 1
s 55
= 219 193
refl 22976
law 22978
subst 22977 55 1 1518 22979
= 22974 193
add0 55
law 22982
refl 22972
law 22984
subst 22981 22971 55 22983 22985
subst 22975 22976 193 22980 22986
addS 55 0
law 22988
subst 22970 22972 193 22987 22989
mulS 51 1
law 22991
subst 22967 22968 193 22990 22992
intro 22993
gen 22994
mp 22959 22965 22995
mp 57 22955 22996
intro 22997
= 16574 1
+ 4741 1
+ 22637 5
= 23001 1
= 23001 13
refl 23000
law 23004
subst 23003 4741 0 22642 23005
subst 23002 2 1 22612 23006
mulS 1 0
law 23008
subst 22999 23000 1 23007 23009
gen 23010
mp 54 22998 23011
intro 23012
* 0 193
= 23014 0
imp 49 23015
all 23016
* 0 0
= 23018 0
ind 49
mul0 0
law 23021
mp 23019 23020 23022
* 0 6
= 23024 1
+ 48 0
+ 22848 0
= 23027 1
add0 48
law 23029
subst 23028 48 0 1518 23030
mulS 0 1
law 23032
subst 23025 23026 0 23031 23033
intro 23034
gen 23035
mp 23017 23023 23036
mp 50 23013 23037
intro 23038
= 113 25
imp 23040 15352
= 128 8
= 127 5
imp 23042 23043
all 23044
spec 40 17 1518
spec 23045 5 23046
spec 23041 1 23047
= 135 1
= 21895 1
spec 14 5 19191
subst 23050 13 8 23051 1518
subst 23049 42 8 23052 21931
mp 36 23048 23053
intro 23054
gen 23055
gen 23056
gen 23057
mp 47 23039 23058
intro 23059
+ 17 193
= 23061 21833
imp 23062 37
imp 38 23063
all 23064
= 19164 6664
imp 23066 104
ind 38
subst 22592 6664 1 19198 1518
subst 4731 19164 1 23069 21852
intro 23070
mp 23067 23068 23071
= 21890 9
inj 25 8
law 23074
+ 112 6
= 23076 1
subst 23077 21833 9 22830 1518
= 1 23076
addS 17 1
law 23080
refl 23061
law 23082
subst 23079 23061 21890 23081 23083
subst 21893 23061 9 23078 23084
mp 23073 23075 23085
mp 36 1518 23086
intro 23087
intro 23088
gen 23089
mp 23065 23072 23090
gen 23091
gen 23092
mp 41 23060 23093
intro 23094
+ 112 18
= 23096 1
+ 22706 5
= 23098 1
+ 16532 1
+ 17 112
+ 23101 1
= 23102 17272
spec 16480 17 16481
spec 23103 1 23104
= 23098 13
spec 14337 5 14338
refl 19
law 23108
subst 23106 18 16532 23107 23109
subst 23099 23100 31 23105 23110
= 1 23098
+ 22706 1
= 23113 17271
spec 17296 5 17297
spec 23114 1 23115
subst 23112 19 20 23116 23109
subst 23097 19 31 23111 23117
gen 23118
gen 23119
gen 23120
mp 35 23095 23121
intro 23122
+ 17 13
+ 135 17
= 1 23125
spec 17296 1 17297
spec 16479 5 23127
refl 26
law 23129
subst 23126 26 23124 23128 23130
= 23096 113
refl 20
law 23133
subst 23132 8 13 16782 23134
subst 23097 23124 26 23131 23135
subst 23099 20 26 23136 23116
gen 23137
gen 23138
gen 23139
mp 30 23123 23140
intro 23141
+ 18 193
+ 17 21833
= 23143 23144
imp 21 23145
all 23146
+ 8 0
+ 5 6664
= 23148 23149
ind 21
+ 18 0
= 23152 1
= 18 25
= 1 19164
refl 6664
law 23156
subst 23155 6664 1 19198 23157
refl 8
law 23159
subst 23154 1 6664 23158 23160
add0 8
law 23162
subst 23153 8 23149 23161 23163
mp 23150 23151 23164
+ 22706 6
= 23166 1
s 19
s 23098
= 23169 1
s 20
s 23096
= 23172 1
+ 17 9
+ 112 22781
= 23175 113
= 1 21847
subst 23177 21833 9 22830 21863
refl 23174
law 23179
subst 23176 9 21833 23178 23180
= 1 23175
addS 17 8
law 23183
subst 23182 23174 23171 23184 23180
subst 23173 23174 23144 23181 23185
= 23169 193
refl 23168
law 23188
subst 23187 19 20 1518 23189
subst 23170 23171 23144 23186 23190
addS 18 1
law 23192
subst 23167 23168 23144 23191 23193
intro 23194
gen 23195
mp 23147 23165 23196
gen 23197
gen 23198
mp 24 23142 23199
intro 23200
= 21833 19134
imp 14 23202
all 23203
= 6664 2
ind 14
+ 0 5
= 1 23207
refl 2
law 23209
subst 23208 2 1 22612 23210
subst 22590 1 2 23211 19198
mp 23205 23206 23212
= 22781 1
s 13
= 1 19137
spec 11 1 1518
spec 10 5 23217
subst 23216 19134 23215 23218 19210
= 22781 193
refl 9
law 23221
subst 23220 8 13 1518 23222
subst 23214 23215 19134 23219 23223
subst 21848 9 19134 23224 22830
intro 23225
gen 23226
mp 23204 23213 23227
gen 23228
mp 16 23201 23229
intro 23230
+ 6 193
s 21833
= 23232 23233
imp 10 23234
all 23235
+ 193 0
= 23237 19195
ind 10
+ 6 0
= 23240 1
subst 21784 1 6664 23158 21809
add0 193
law 23243
subst 23241 193 19195 23242 23244
mp 23238 23239 23245
+ 168 6
= 23247 1
s 7
s 19140
= 23250 1
s 9
s 22781
= 23253 193
refl 23252
law 23255
subst 23254 9 21833 23178 23256
= 23250 193
refl 23249
law 23259
subst 23258 7 9 1518 23260
subst 23251 23252 23233 23257 23261
addS 6 1
law 23263
subst 23248 23249 23233 23262 23264
intro 23265
gen 23266
mp 23236 23246 23267
gen 23268
mp 12 23231 23269
intro 23270
+ 0 193
= 23272 193
imp 3 23273
all 23274
= 10011 0
ind 3
mp 23276 23277 10013
+ 0 6
= 23279 1
s 2
s 23207
= 23282 193
refl 23281
law 23284
subst 23283 2 1 1518 23285
addS 0 1
law 23287
subst 23280 23281 193 23286 23288
intro 23289
gen 23290
mp 23275 23278 23291
mp 4 23271 23292"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)) → False)) → False) → False)) → False) → (((n9 = ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) → ((n10 = n7) → False)) → False))))))))))) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)))) → ((n9 = ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) ∧ (n10 = n7)))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n3))) + 0)))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n5))) + n1))))))))))))))) :=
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
