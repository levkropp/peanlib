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
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
v n5
s 41
+ 42 3
= 43 0
imp 44 9
all 45
imp 46 9
s 13
+ 48 3
v n8
* 42 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n9
* 3 52
+ 58 13
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 5
+ 67 3
v n6
* 42 69
s 70
= 68 71
imp 72 9
all 73
imp 74 9
v n7
* 3 71
+ 77 5
= 76 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 75 83
imp 84 9
s 31
+ 86 3
s 42
* 88 50
s 89
= 87 90
imp 91 9
all 92
imp 93 9
* 3 90
+ 95 31
= 57 96
imp 97 9
all 98
imp 99 9
imp 100 9
imp 94 101
imp 102 9
s 24
+ 104 3
* 88 69
s 106
= 105 107
imp 108 9
all 109
imp 110 9
* 3 107
+ 112 24
= 76 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 111 118
imp 119 9
v n12
= 87 121
imp 122 9
all 123
imp 124 9
= 105 121
imp 126 9
all 127
imp 128 9
imp 129 9
imp 125 130
imp 131 9
* 121 41
s 2
v n11
* 134 135
* 136 13
+ 133 137
v n13
* 139 24
+ 138 140
* 139 3
+ 5 142
= 141 143
imp 144 9
all 145
imp 146 9
imp 147 9
all 148
imp 149 9
* 135 41
* 121 13
+ 151 152
+ 153 140
+ 31 142
= 154 155
imp 156 9
all 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
imp 150 163
imp 164 9
imp 165 9
imp 132 166
imp 167 9
imp 120 168
imp 103 169
imp 85 170
imp 66 171
imp 47 172
all 173
all 174
all 175
all 176
all 177
imp 40 9
imp 22 179
imp 180 9
imp 181 9
imp 178 182
imp 183 9
imp 184 9
imp 40 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 196 9
all 197
imp 198 9
imp 199 9
all 200
imp 201 9
all 202
all 203
all 204
v n14
= 43 206
imp 207 9
all 208
imp 209 9
v n17
= 87 211
imp 212 9
all 213
imp 214 9
= 105 211
imp 216 9
all 217
imp 218 9
imp 219 9
imp 215 220
imp 221 9
* 211 41
v n16
* 134 224
* 225 13
+ 223 226
v n18
* 228 24
+ 227 229
* 228 3
+ 5 231
= 230 232
imp 233 9
all 234
imp 235 9
imp 236 9
all 237
imp 238 9
* 224 41
* 211 13
+ 240 241
+ 242 229
+ 31 231
= 243 244
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
imp 239 252
imp 253 9
imp 254 9
imp 222 255
imp 256 9
imp 120 257
imp 103 258
imp 85 259
imp 66 260
imp 210 261
all 262
all 263
all 264
all 265
all 266
s 50
+ 268 3
s 57
* 270 5
s 271
= 269 272
imp 273 9
all 274
imp 275 9
* 3 272
+ 277 50
= 13 278
imp 279 9
all 280
imp 281 9
imp 282 9
imp 276 283
imp 284 9
s 76
+ 286 3
* 270 24
s 288
= 287 289
imp 290 9
all 291
imp 292 9
* 3 289
+ 294 76
= 31 295
imp 296 9
all 297
imp 298 9
imp 299 9
imp 293 300
imp 301 9
imp 302 9
imp 285 303
imp 304 9
imp 305 9
imp 267 306
imp 307 9
imp 308 9
imp 40 309
imp 310 9
imp 311 9
imp 22 312
imp 313 9
imp 314 9
all 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
= 87 50
imp 327 9
all 328
imp 329 9
= 105 50
imp 331 9
all 332
imp 333 9
imp 334 9
imp 330 335
imp 336 9
* 50 41
* 134 76
* 339 13
+ 338 340
* 57 24
+ 341 342
* 57 3
+ 5 344
= 343 345
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
* 76 41
* 50 13
+ 353 354
+ 355 342
+ 31 344
= 356 357
imp 358 9
all 359
imp 360 9
imp 361 9
all 362
imp 363 9
imp 364 9
imp 352 365
imp 366 9
s 206
= 43 368
imp 369 9
all 370
imp 371 9
imp 372 261
all 373
all 374
all 375
all 376
all 377
s 69
+ 379 3
s 270
* 381 5
s 382
= 380 383
imp 384 9
all 385
imp 386 9
* 3 383
+ 388 69
= 13 389
imp 390 9
all 391
imp 392 9
imp 393 9
imp 387 394
imp 395 9
* 381 24
s 397
= 43 398
imp 399 9
all 400
imp 401 9
* 3 398
+ 403 41
= 31 404
imp 405 9
all 406
imp 407 9
imp 408 9
imp 402 409
imp 410 9
imp 411 9
imp 396 412
imp 413 9
imp 414 9
imp 378 415
imp 416 9
imp 417 9
imp 40 418
imp 419 9
imp 420 9
imp 22 421
imp 422 9
imp 423 9
all 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 429 9
all 430
imp 431 9
imp 432 9
all 433
imp 434 9
imp 367 435
imp 337 436
imp 326 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
= 87 206
imp 447 9
all 448
imp 449 9
= 105 206
imp 451 9
all 452
imp 453 9
imp 454 9
imp 450 455
imp 456 9
* 206 41
* 134 139
* 459 13
+ 458 460
v n15
* 462 24
+ 461 463
* 462 3
+ 5 465
= 464 466
imp 467 9
all 468
imp 469 9
imp 470 9
all 471
imp 472 9
* 139 41
* 206 13
+ 474 475
+ 476 463
+ 31 465
= 477 478
imp 479 9
all 480
imp 481 9
imp 482 9
all 483
imp 484 9
imp 485 9
imp 473 486
imp 487 9
imp 488 9
imp 457 489
imp 490 9
imp 120 491
imp 103 492
imp 85 493
imp 66 494
imp 47 495
all 496
all 497
all 498
all 499
all 500
= 380 7
imp 502 9
all 503
imp 504 9
+ 14 69
= 13 506
imp 507 9
all 508
imp 509 9
imp 510 9
imp 505 511
imp 512 9
= 43 26
imp 514 9
all 515
imp 516 9
+ 32 41
= 31 518
imp 519 9
all 520
imp 521 9
imp 522 9
imp 517 523
imp 524 9
imp 525 9
imp 513 526
imp 527 9
imp 528 9
imp 501 529
imp 530 9
imp 531 9
imp 40 532
imp 533 9
imp 534 9
imp 22 535
imp 536 9
imp 537 9
all 538
imp 539 9
imp 540 9
all 541
imp 542 9
imp 543 9
all 544
imp 545 9
imp 546 9
all 547
imp 548 9
= 24 1
= 3 0
imp 551 9
imp 550 552
imp 553 9
imp 549 554
all 555
all 556
all 557
all 558
all 559
s 121
= 43 561
imp 562 9
all 563
imp 564 9
= 87 462
imp 566 9
all 567
imp 568 9
= 105 462
imp 570 9
all 571
imp 572 9
imp 573 9
imp 569 574
imp 575 9
* 462 41
* 134 206
* 578 13
+ 577 579
* 224 24
+ 580 581
* 224 3
+ 5 583
= 582 584
imp 585 9
all 586
imp 587 9
imp 588 9
all 589
imp 590 9
* 462 13
+ 458 592
+ 593 581
+ 31 583
= 594 595
imp 596 9
all 597
imp 598 9
imp 599 9
all 600
imp 601 9
imp 602 9
imp 591 603
imp 604 9
imp 605 9
imp 576 606
imp 607 9
imp 120 608
imp 103 609
imp 85 610
imp 66 611
imp 565 612
all 613
all 614
all 615
all 616
all 617
s 286
* 619 5
s 620
= 380 621
imp 622 9
all 623
imp 624 9
* 3 621
+ 626 69
= 13 627
imp 628 9
all 629
imp 630 9
imp 631 9
imp 625 632
imp 633 9
* 619 24
s 635
= 43 636
imp 637 9
all 638
imp 639 9
* 3 636
+ 641 41
= 31 642
imp 643 9
all 644
imp 645 9
imp 646 9
imp 640 647
imp 648 9
imp 649 9
imp 634 650
imp 651 9
imp 652 9
imp 618 653
imp 654 9
imp 655 9
imp 40 656
imp 657 9
imp 658 9
imp 22 659
imp 660 9
imp 661 9
all 662
imp 663 9
imp 664 9
all 665
imp 666 9
imp 667 9
all 668
imp 669 9
imp 670 9
all 671
imp 672 9
= 380 272
imp 674 9
all 675
imp 676 9
+ 277 69
= 13 678
imp 679 9
all 680
imp 681 9
imp 682 9
imp 677 683
imp 684 9
= 43 289
imp 686 9
all 687
imp 688 9
+ 294 41
= 31 690
imp 691 9
all 692
imp 693 9
imp 694 9
imp 689 695
imp 696 9
imp 697 9
imp 685 698
imp 699 9
imp 700 9
imp 267 701
imp 702 9
imp 703 9
imp 40 704
imp 705 9
imp 706 9
imp 22 707
imp 708 9
imp 709 9
all 710
imp 711 9
imp 712 9
all 713
imp 714 9
imp 715 9
all 716
imp 717 9
imp 718 9
all 719
imp 720 9
= 49 50
imp 722 9
all 723
imp 724 9
= 68 50
imp 726 9
all 727
imp 728 9
imp 729 9
imp 725 730
imp 731 9
* 50 5
* 339 31
+ 733 734
+ 735 342
+ 41 344
= 736 737
imp 738 9
all 739
imp 740 9
imp 741 9
all 742
imp 743 9
* 76 5
* 50 31
+ 745 746
+ 747 342
+ 13 344
= 748 749
imp 750 9
all 751
imp 752 9
imp 753 9
all 754
imp 755 9
imp 756 9
imp 744 757
imp 758 9
imp 759 9
imp 732 760
imp 761 9
imp 762 9
imp 721 763
imp 764 9
imp 765 9
all 766
imp 767 9
imp 768 9
all 769
imp 770 9
imp 673 771
all 772
all 773
all 774
all 775
all 776
all 777
= 23 5
imp 779 9
all 780
imp 781 9
= 43 121
imp 783 9
all 784
imp 785 9
imp 786 612
all 787
all 788
all 789
all 790
all 791
* 286 5
s 793
= 380 794
imp 795 9
all 796
imp 797 9
* 3 794
+ 799 69
= 13 800
imp 801 9
all 802
imp 803 9
imp 804 9
imp 798 805
imp 806 9
* 286 24
s 808
= 43 809
imp 810 9
all 811
imp 812 9
* 3 809
+ 814 41
= 31 815
imp 816 9
all 817
imp 818 9
imp 819 9
imp 813 820
imp 821 9
imp 822 9
imp 807 823
imp 824 9
imp 825 9
imp 792 826
imp 827 9
imp 828 9
imp 40 829
imp 830 9
imp 831 9
imp 22 832
imp 833 9
imp 834 9
all 835
imp 836 9
imp 837 9
all 838
imp 839 9
imp 840 9
all 841
imp 842 9
imp 843 9
all 844
imp 845 9
imp 846 9
all 847
imp 848 9
imp 849 9
all 850
imp 851 9
all 852
imp 782 853
all 854
all 855
all 856
= 5 24
= 31 3
imp 859 9
imp 858 860
imp 861 9
imp 721 862
imp 326 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
imp 367 9
imp 337 873
imp 874 9
imp 435 875
imp 326 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
= 4 69
imp 886 9
all 887
imp 888 9
= 87 69
imp 890 9
all 891
imp 892 9
= 105 69
imp 894 9
all 895
imp 896 9
imp 897 9
imp 893 898
imp 899 9
imp 846 900
imp 889 901
all 902
all 903
all 904
all 905
all 906
all 907
v n20
= 87 909
imp 910 9
all 911
imp 912 9
= 105 909
imp 914 9
all 915
imp 916 9
imp 917 9
imp 913 918
imp 919 9
* 909 41
v n19
* 134 922
* 923 13
+ 921 924
v n21
* 926 24
+ 925 927
* 926 3
+ 5 929
= 928 930
imp 931 9
all 932
imp 933 9
imp 934 9
all 935
imp 936 9
* 922 41
* 909 13
+ 938 939
+ 940 927
+ 31 929
= 941 942
imp 943 9
all 944
imp 945 9
imp 946 9
all 947
imp 948 9
imp 949 9
imp 937 950
imp 951 9
imp 952 9
imp 920 953
imp 954 9
imp 120 955
imp 103 956
imp 85 957
imp 66 958
imp 210 959
all 960
all 961
all 962
all 963
all 964
imp 965 306
imp 966 9
imp 967 9
imp 40 968
imp 969 9
imp 970 9
imp 22 971
imp 972 9
imp 973 9
all 974
imp 975 9
imp 976 9
all 977
imp 978 9
imp 979 9
all 980
imp 981 9
imp 982 9
all 983
imp 984 9
+ 211 206
= 43 986
imp 987 9
all 988
imp 989 9
imp 990 959
all 991
all 992
all 993
all 994
all 995
+ 121 57
s 997
* 998 5
s 999
= 380 1000
imp 1001 9
all 1002
imp 1003 9
* 3 1000
+ 1005 69
= 13 1006
imp 1007 9
all 1008
imp 1009 9
imp 1010 9
imp 1004 1011
imp 1012 9
* 998 24
s 1014
= 43 1015
imp 1016 9
all 1017
imp 1018 9
* 3 1015
+ 1020 41
= 31 1021
imp 1022 9
all 1023
imp 1024 9
imp 1025 9
imp 1019 1026
imp 1027 9
imp 1028 9
imp 1013 1029
imp 1030 9
imp 1031 9
imp 996 1032
imp 1033 9
imp 1034 9
imp 40 1035
imp 1036 9
imp 1037 9
imp 22 1038
imp 1039 9
imp 1040 9
all 1041
imp 1042 9
imp 1043 9
all 1044
imp 1045 9
imp 1046 9
all 1047
imp 1048 9
imp 1049 9
all 1050
imp 1051 9
* 76 13
* 134 1053
+ 338 1054
* 121 24
+ 1055 1056
* 121 3
+ 5 1058
= 1057 1059
imp 1060 9
all 1061
imp 1062 9
imp 1063 9
all 1064
imp 1065 9
+ 354 353
+ 1067 1056
+ 31 1058
= 1068 1069
imp 1070 9
all 1071
imp 1072 9
imp 1073 9
all 1074
imp 1075 9
imp 1076 9
imp 1066 1077
imp 1078 9
imp 1052 1079
imp 985 1080
all 1081
all 1082
all 1083
all 1084
all 1085
imp 846 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
imp 1093 9
imp 908 1094
imp 1095 9
imp 1096 9
imp 885 1097
imp 1098 9
imp 1099 9
imp 872 1100
imp 1101 9
imp 1102 9
imp 857 1103
imp 1104 9
imp 1105 9
imp 778 1106
imp 1107 9
imp 1108 9
imp 560 1109
imp 1110 9
imp 1111 9
imp 446 1112
imp 1113 9
imp 1114 9
imp 205 1115
imp 1116 9
= 23 41
imp 1118 9
all 1119
imp 1120 9
= 4 26
imp 1122 9
all 1123
imp 1124 9
+ 32 1
= 31 1126
imp 1127 9
all 1128
imp 1129 9
imp 1130 9
imp 1125 1131
imp 1132 9
* 86 5
s 1134
= 105 1135
imp 1136 9
all 1137
imp 1138 9
* 3 1135
+ 1140 24
= 13 1141
imp 1142 9
all 1143
imp 1144 9
imp 1145 9
imp 1139 1146
imp 1147 9
* 24 134
s 1149
+ 1150 3
s 86
* 1152 5
s 1153
= 1151 1154
imp 1155 9
all 1156
imp 1157 9
* 3 1154
+ 1159 1149
= 13 1160
imp 1161 9
all 1162
imp 1163 9
imp 1164 9
imp 1158 1165
imp 1166 9
imp 1148 1167
imp 330 1168
all 1169
all 1170
* 379 24
s 1172
= 43 1173
imp 1174 9
all 1175
imp 1176 9
* 3 1173
+ 1178 41
= 31 1179
imp 1180 9
all 1181
imp 1182 9
imp 1183 9
imp 1177 1184
imp 1185 9
imp 1186 9
imp 1171 1187
imp 1188 9
imp 1189 9
imp 1133 1190
imp 1191 9
imp 1192 9
all 1193
imp 1194 9
imp 1195 9
all 1196
imp 1197 9
* 2 139
s 1199
= 43 1200
imp 1201 9
all 1202
imp 1203 9
* 0 41
* 134 1
* 1206 13
+ 1205 1207
+ 1208 463
= 1209 466
imp 1210 9
all 1211
imp 1212 9
imp 1213 9
all 1214
imp 1215 9
* 1 41
* 0 13
+ 1217 1218
+ 1219 463
= 1220 478
imp 1221 9
all 1222
imp 1223 9
imp 1224 9
all 1225
imp 1226 9
imp 1227 9
imp 1216 1228
imp 1229 9
imp 1230 9
imp 457 1231
imp 1232 9
imp 120 1233
imp 103 1234
imp 85 1235
imp 66 1236
imp 1204 1237
all 1238
all 1239
all 1240
all 1241
all 1242
* 2 50
s 1244
s 1245
* 1246 5
s 1247
= 380 1248
imp 1249 9
all 1250
imp 1251 9
* 3 1248
+ 1253 69
= 13 1254
imp 1255 9
all 1256
imp 1257 9
imp 1258 9
imp 1252 1259
imp 1260 9
* 1246 24
s 1262
= 43 1263
imp 1264 9
all 1265
imp 1266 9
* 3 1263
+ 1268 41
= 31 1269
imp 1270 9
all 1271
imp 1272 9
imp 1273 9
imp 1267 1274
imp 1275 9
imp 1276 9
imp 1261 1277
imp 1278 9
imp 1279 9
imp 1243 1280
imp 1281 9
imp 1282 9
imp 40 1283
imp 1284 9
imp 1285 9
imp 22 1286
imp 1287 9
imp 1288 9
all 1289
imp 1290 9
imp 1291 9
all 1292
imp 1293 9
imp 1294 9
all 1295
imp 1296 9
imp 1297 9
all 1298
imp 1299 9
* 69 24
+ 5 1301
* 69 3
+ 0 1303
= 1302 1304
imp 1305 9
all 1306
imp 1307 9
imp 1308 9
all 1309
imp 1310 9
+ 31 1301
+ 13 1303
= 1312 1313
imp 1314 9
all 1315
imp 1316 9
imp 1317 9
all 1318
imp 1319 9
imp 1320 9
imp 1311 1321
imp 1322 9
imp 1300 1323
imp 1198 1324
imp 1121 1325
all 1326
all 1327
all 1328
all 1329
all 1330
= 23 24
imp 1332 9
all 1333
imp 1334 9
v n10
= 87 1336
imp 1337 9
all 1338
imp 1339 9
* 24 2
s 1341
+ 1342 3
= 1343 1154
imp 1344 9
all 1345
imp 1346 9
+ 1159 1341
= 13 1348
imp 1349 9
all 1350
imp 1351 9
imp 1352 9
imp 1347 1353
imp 1354 9
imp 1148 1355
imp 1340 1356
all 1357
all 1358
* 268 24
s 1360
= 287 1361
imp 1362 9
all 1363
imp 1364 9
* 3 1361
+ 1366 76
= 31 1367
imp 1368 9
all 1369
imp 1370 9
imp 1371 9
imp 1365 1372
imp 1373 9
imp 1374 9
imp 1359 1375
imp 1376 9
imp 1377 9
imp 1133 1378
imp 1379 9
imp 1380 9
all 1381
imp 1382 9
imp 1383 9
all 1384
imp 1385 9
* 2 462
= 43 1387
imp 1388 9
all 1389
imp 1390 9
= 87 224
imp 1392 9
all 1393
imp 1394 9
= 105 224
imp 1396 9
all 1397
imp 1398 9
imp 1399 9
imp 1395 1400
imp 1401 9
+ 1217 1207
* 211 24
+ 1403 1404
* 211 3
+ 5 1406
= 1405 1407
imp 1408 9
all 1409
imp 1410 9
imp 1411 9
all 1412
imp 1413 9
* 1 13
+ 1217 1415
+ 1416 1404
+ 31 1406
= 1417 1418
imp 1419 9
all 1420
imp 1421 9
imp 1422 9
all 1423
imp 1424 9
imp 1425 9
imp 1414 1426
imp 1427 9
imp 1428 9
imp 1402 1429
imp 1430 9
imp 120 1431
imp 103 1432
imp 85 1433
imp 66 1434
imp 1391 1435
all 1436
all 1437
all 1438
all 1439
all 1440
* 2 1336
s 1442
* 1443 5
s 1444
= 269 1445
imp 1446 9
all 1447
imp 1448 9
* 3 1445
+ 1450 50
= 13 1451
imp 1452 9
all 1453
imp 1454 9
imp 1455 9
imp 1449 1456
imp 1457 9
* 1443 24
s 1459
= 287 1460
imp 1461 9
all 1462
imp 1463 9
* 3 1460
+ 1465 76
= 31 1466
imp 1467 9
all 1468
imp 1469 9
imp 1470 9
imp 1464 1471
imp 1472 9
imp 1473 9
imp 1458 1474
imp 1475 9
imp 1476 9
imp 1441 1477
imp 1478 9
imp 1479 9
imp 40 1480
imp 1481 9
imp 1482 9
imp 22 1483
imp 1484 9
imp 1485 9
all 1486
imp 1487 9
imp 1488 9
all 1489
imp 1490 9
imp 1491 9
all 1492
imp 1493 9
imp 1494 9
all 1495
imp 1496 9
= 43 462
imp 1498 9
all 1499
imp 1500 9
* 2 41
+ 1502 1207
+ 1503 1404
= 1504 1407
imp 1505 9
all 1506
imp 1507 9
imp 1508 9
all 1509
imp 1510 9
* 2 13
+ 1217 1512
+ 1513 1404
= 1514 1418
imp 1515 9
all 1516
imp 1517 9
imp 1518 9
all 1519
imp 1520 9
imp 1521 9
imp 1511 1522
imp 1523 9
imp 1524 9
imp 1402 1525
imp 1526 9
imp 120 1527
imp 103 1528
imp 85 1529
imp 66 1530
imp 1501 1531
all 1532
all 1533
all 1534
all 1535
all 1536
s 1336
* 1538 5
s 1539
= 380 1540
imp 1541 9
all 1542
imp 1543 9
* 3 1540
+ 1545 69
= 13 1546
imp 1547 9
all 1548
imp 1549 9
imp 1550 9
imp 1544 1551
imp 1552 9
* 1538 24
s 1554
= 43 1555
imp 1556 9
all 1557
imp 1558 9
* 3 1555
+ 1560 41
= 31 1561
imp 1562 9
all 1563
imp 1564 9
imp 1565 9
imp 1559 1566
imp 1567 9
imp 1568 9
imp 1553 1569
imp 1570 9
imp 1571 9
imp 1537 1572
imp 1573 9
imp 1574 9
imp 40 1575
imp 1576 9
imp 1577 9
imp 22 1578
imp 1579 9
imp 1580 9
all 1581
imp 1582 9
imp 1583 9
all 1584
imp 1585 9
imp 1586 9
all 1587
imp 1588 9
imp 1589 9
all 1590
imp 1591 9
* 50 24
+ 41 1593
* 69 5
* 50 3
+ 1595 1596
= 1594 1597
imp 1598 9
all 1599
imp 1600 9
imp 1601 9
all 1602
imp 1603 9
+ 13 1593
* 69 31
+ 1606 1596
= 1605 1607
imp 1608 9
all 1609
imp 1610 9
imp 1611 9
all 1612
imp 1613 9
imp 1614 9
imp 1604 1615
imp 1616 9
imp 1592 1617
imp 1497 1618
imp 1386 1619
all 1620
all 1621
all 1622
all 1623
all 1624
all 1625
imp 1335 1626
all 1627
imp 1628 9
imp 1331 1629
imp 1630 9
= 87 76
imp 1632 9
all 1633
imp 1634 9
imp 1635 1356
all 1636
all 1637
* 42 24
s 1639
= 49 1640
imp 1641 9
all 1642
imp 1643 9
* 3 1640
+ 1645 13
= 31 1646
imp 1647 9
all 1648
imp 1649 9
imp 1650 9
imp 1644 1651
imp 1652 9
imp 1653 9
imp 1638 1654
imp 1655 9
imp 1656 9
imp 1133 1657
imp 1658 9
imp 1659 9
all 1660
imp 1661 9
imp 1662 9
all 1663
imp 1664 9
+ 5 1
s 134
* 1667 24
= 1666 1668
+ 3 1
* 2 24
= 1670 1671
+ 1667 3
= 1673 13
imp 1674 9
all 1675
imp 1676 9
= 2 0
imp 1678 551
= 23 2
imp 1680 9
all 1681
imp 1682 9
= 105 2
imp 1684 9
all 1685
imp 1686 9
+ 1671 3
= 1688 13
imp 1689 9
imp 1687 1690
imp 1691 9
imp 1692 9
all 1693
imp 1694 9
imp 1683 1695
imp 1696 9
imp 1679 1697
imp 1698 9
* 2 3
+ 1700 1
= 24 1701
imp 1702 9
all 1703
imp 1704 9
s 1667
s 1706
s 1707
s 1708
= 1709 0
= 1708 5
imp 1710 1711
= 23 1709
imp 1713 9
all 1714
imp 1715 9
+ 1709 3
= 1717 1709
imp 1718 9
all 1719
imp 1720 9
* 1709 3
+ 1722 1708
= 1723 13
imp 1724 9
all 1725
imp 1726 9
imp 1727 9
imp 1721 1728
imp 1729 9
imp 1716 1730
imp 1731 9
imp 1712 1732
imp 1733 9
imp 1734 9
imp 1705 1735
imp 1736 9
imp 1737 9
imp 1699 1738
imp 1739 9
imp 1740 9
imp 1677 1741
imp 1742 9
imp 1672 1743
imp 1669 1744
imp 1665 1745
imp 782 1746
all 1747
all 1748
all 1749
all 1750
= 4 5
imp 1752 9
all 1753
imp 1754 9
* 24 3
= 1756 13
imp 1757 9
all 1758
imp 1759 9
= 3 1
imp 1761 9
= 3 5
imp 1762 1763
imp 1760 1764
all 1765
imp 1766 9
imp 1755 1767
imp 1768 9
= 1673 5
imp 1770 9
all 1771
imp 1772 9
s 379
= 87 1774
imp 1775 9
all 1776
imp 1777 9
imp 1778 1356
all 1779
all 1780
s 48
s 1782
* 1783 24
s 1784
= 68 1785
imp 1786 9
all 1787
imp 1788 9
* 3 1785
+ 1790 5
= 31 1791
imp 1792 9
all 1793
imp 1794 9
imp 1795 9
imp 1789 1796
imp 1797 9
imp 1798 9
imp 1781 1799
imp 1800 9
imp 1801 9
imp 1133 1802
imp 1803 9
imp 1804 9
all 1805
imp 1806 9
imp 1807 9
all 1808
imp 1809 9
+ 31 1
= 1811 3
= 134 0
= 1 31
imp 1813 1814
= 23 134
imp 1816 9
all 1817
imp 1818 9
= 4 134
imp 1820 9
all 1821
imp 1822 9
* 134 3
+ 1824 1
= 1825 5
imp 1826 9
all 1827
imp 1828 9
imp 1829 9
imp 1823 1830
imp 1831 9
imp 1819 1832
imp 1833 9
imp 1815 1834
imp 1835 9
imp 1812 1836
imp 1810 1837
imp 1773 1838
imp 1769 1839
all 1840
all 1841
all 1842
imp 1843 9
imp 1751 1844
imp 1845 9
= 4 41
imp 1847 9
all 1848
imp 1849 9
= 1756 69
imp 1851 9
all 1852
imp 1853 9
= 3 41
imp 1762 1855
imp 1854 1856
all 1857
imp 1858 9
imp 1850 1859
imp 1860 9
= 1673 41
imp 1862 9
all 1863
imp 1864 9
= 5 0
imp 1678 1866
+ 1512 3
= 1868 41
imp 1869 9
imp 1687 1870
imp 1871 9
imp 1872 9
all 1873
imp 1874 9
imp 1683 1875
imp 1876 9
imp 1867 1877
imp 1878 9
= 13 1701
imp 1880 9
all 1881
imp 1882 9
= 1708 13
imp 1710 1884
= 1723 41
imp 1886 9
all 1887
imp 1888 9
imp 1889 9
imp 1721 1890
imp 1891 9
imp 1716 1892
imp 1893 9
imp 1885 1894
imp 1895 9
= 1 13
imp 1813 1897
= 1825 41
imp 1899 9
all 1900
imp 1901 9
imp 1902 9
imp 1823 1903
imp 1904 9
imp 1819 1905
imp 1906 9
imp 1898 1907
imp 1908 9
+ 1 31
= 1910 13
imp 1121 1911
+ 41 3
= 1913 1
imp 1914 9
all 1915
imp 1916 9
= 31 0
imp 1917 1918
imp 1919 9
imp 1912 1920
imp 1921 9
imp 330 1356
all 1923
all 1924
= 49 1173
imp 1926 9
all 1927
imp 1928 9
+ 1178 13
= 31 1930
imp 1931 9
all 1932
imp 1933 9
imp 1934 9
imp 1929 1935
imp 1936 9
imp 1937 9
imp 1925 1938
imp 1939 9
imp 1940 9
imp 1133 1941
imp 1942 9
imp 1943 9
all 1944
imp 1945 9
imp 1946 9
all 1947
imp 1948 9
= 68 1173
imp 1950 9
all 1951
imp 1952 9
+ 1178 5
= 31 1954
imp 1955 9
all 1956
imp 1957 9
imp 1958 9
imp 1953 1959
imp 1960 9
imp 1961 9
imp 1171 1962
imp 1963 9
imp 1964 9
imp 1133 1965
imp 1966 9
imp 1967 9
all 1968
imp 1969 9
imp 1970 9
all 1971
imp 1972 9
+ 1 1303
= 1302 1974
imp 1975 9
all 1976
imp 1977 9
imp 1978 9
all 1979
imp 1980 9
imp 1981 1321
imp 1982 9
imp 1973 1983
imp 1949 1984
imp 1922 1985
imp 1909 1986
imp 1896 1987
imp 1883 1988
imp 1879 1989
imp 1865 1990
imp 1861 1991
all 1992
all 1993
all 1994
all 1995
all 1996
= 4 42
imp 1998 9
all 1999
imp 2000 9
= 1756 379
imp 2002 9
all 2003
imp 2004 9
= 3 42
imp 1762 2006
imp 2005 2007
all 2008
imp 2009 9
imp 2001 2010
imp 2011 9
= 87 368
imp 2013 9
all 2014
imp 2015 9
= 105 368
imp 2017 9
all 2018
imp 2019 9
imp 2020 9
imp 2016 2021
imp 2022 9
s 462
* 2024 24
+ 1403 2025
* 2024 3
+ 5 2027
= 2026 2028
imp 2029 9
all 2030
imp 2031 9
imp 2032 9
all 2033
imp 2034 9
+ 1416 2025
+ 31 2027
= 2036 2037
imp 2038 9
all 2039
imp 2040 9
imp 2041 9
all 2042
imp 2043 9
imp 2044 9
imp 2035 2045
imp 2046 9
imp 2047 9
imp 2023 2048
imp 2049 9
imp 120 2050
imp 103 2051
imp 85 2052
imp 66 2053
imp 372 2054
all 2055
all 2056
all 2057
all 2058
all 2059
= 269 383
imp 2061 9
all 2062
imp 2063 9
+ 388 50
= 13 2065
imp 2066 9
all 2067
imp 2068 9
imp 2069 9
imp 2064 2070
imp 2071 9
= 287 398
imp 2073 9
all 2074
imp 2075 9
+ 403 76
= 31 2077
imp 2078 9
all 2079
imp 2080 9
imp 2081 9
imp 2076 2082
imp 2083 9
imp 2084 9
imp 2072 2085
imp 2086 9
imp 2087 9
imp 2060 2088
imp 2089 9
imp 2090 9
imp 40 2091
imp 2092 9
imp 2093 9
imp 22 2094
imp 2095 9
imp 2096 9
all 2097
imp 2098 9
imp 2099 9
all 2100
imp 2101 9
imp 2102 9
all 2103
imp 2104 9
imp 2105 9
all 2106
imp 2107 9
+ 1208 2025
= 2109 2028
imp 2110 9
all 2111
imp 2112 9
imp 2113 9
all 2114
imp 2115 9
+ 1219 2025
= 2117 2037
imp 2118 9
all 2119
imp 2120 9
imp 2121 9
all 2122
imp 2123 9
imp 2124 9
imp 2116 2125
imp 2126 9
imp 2127 9
imp 2023 2128
imp 2129 9
imp 120 2130
imp 103 2131
imp 85 2132
imp 66 2133
imp 372 2134
all 2135
all 2136
all 2137
all 2138
all 2139
imp 2140 415
imp 2141 9
imp 2142 9
imp 40 2143
imp 2144 9
imp 2145 9
imp 22 2146
imp 2147 9
imp 2148 9
all 2149
imp 2150 9
imp 2151 9
all 2152
imp 2153 9
imp 2154 9
all 2155
imp 2156 9
imp 2157 9
all 2158
imp 2159 9
+ 41 1172
+ 1 5
* 379 3
+ 2162 2163
= 2161 2164
imp 2165 9
all 2166
imp 2167 9
imp 2168 9
all 2169
imp 2170 9
+ 13 1172
+ 0 31
+ 2173 2163
= 2172 2174
imp 2175 9
all 2176
imp 2177 9
imp 2178 9
all 2179
imp 2180 9
imp 2181 9
imp 2171 2182
imp 2183 9
imp 2160 2184
imp 2108 2185
imp 2012 2186
all 2187
all 2188
all 2189
all 2190
all 2191
= 87 139
imp 2193 9
all 2194
imp 2195 9
= 105 139
imp 2197 9
all 2198
imp 2199 9
imp 2200 9
imp 2196 2201
imp 2202 9
* 206 24
+ 1503 2204
* 206 3
+ 5 2206
= 2205 2207
imp 2208 9
all 2209
imp 2210 9
imp 2211 9
all 2212
imp 2213 9
+ 1513 2204
+ 31 2206
= 2215 2216
imp 2217 9
all 2218
imp 2219 9
imp 2220 9
all 2221
imp 2222 9
imp 2223 9
imp 2214 2224
imp 2225 9
imp 2226 9
imp 2203 2227
imp 2228 9
imp 120 2229
imp 103 2230
imp 85 2231
imp 66 2232
imp 786 2233
all 2234
all 2235
all 2236
all 2237
all 2238
imp 2239 826
imp 2240 9
imp 2241 9
imp 40 2242
imp 2243 9
imp 2244 9
imp 22 2245
imp 2246 9
imp 2247 9
all 2248
imp 2249 9
imp 2250 9
all 2251
imp 2252 9
imp 2253 9
all 2254
imp 2255 9
imp 2256 9
all 2257
imp 2258 9
* 134 13
+ 1502 2260
+ 2261 2204
= 2262 2207
imp 2263 9
all 2264
imp 2265 9
imp 2266 9
all 2267
imp 2268 9
+ 41 1512
+ 2270 2204
= 2271 2216
imp 2272 9
all 2273
imp 2274 9
imp 2275 9
all 2276
imp 2277 9
imp 2278 9
imp 2269 2279
imp 2280 9
imp 2281 9
imp 2203 2282
imp 2283 9
imp 120 2284
imp 103 2285
imp 85 2286
imp 66 2287
imp 786 2288
all 2289
all 2290
all 2291
all 2292
all 2293
imp 2294 826
imp 2295 9
imp 2296 9
imp 40 2297
imp 2298 9
imp 2299 9
imp 22 2300
imp 2301 9
imp 2302 9
all 2303
imp 2304 9
imp 2305 9
all 2306
imp 2307 9
imp 2308 9
all 2309
imp 2310 9
imp 2311 9
all 2312
imp 2313 9
imp 2259 2314
all 2315
all 2316
all 2317
all 2318
= 4 13
imp 2320 9
all 2321
imp 2322 9
= 87 13
imp 2324 9
all 2325
imp 2326 9
= 105 13
imp 2328 9
all 2329
imp 2330 9
imp 2331 9
imp 2327 2332
imp 2333 9
imp 2314 2334
imp 2323 2335
all 2336
all 2337
all 2338
all 2339
= 87 228
imp 2341 9
all 2342
imp 2343 9
= 105 228
imp 2345 9
all 2346
imp 2347 9
imp 2348 9
imp 2344 2349
imp 2350 9
* 922 24
+ 2261 2352
* 922 3
+ 5 2354
= 2353 2355
imp 2356 9
all 2357
imp 2358 9
imp 2359 9
all 2360
imp 2361 9
+ 2270 2352
+ 31 2354
= 2363 2364
imp 2365 9
all 2366
imp 2367 9
imp 2368 9
all 2369
imp 2370 9
imp 2371 9
imp 2362 2372
imp 2373 9
imp 2374 9
imp 2351 2375
imp 2376 9
imp 120 2377
imp 103 2378
imp 85 2379
imp 66 2380
imp 210 2381
all 2382
all 2383
all 2384
all 2385
all 2386
imp 2387 306
imp 2388 9
imp 2389 9
imp 40 2390
imp 2391 9
imp 2392 9
imp 22 2393
imp 2394 9
imp 2395 9
all 2396
imp 2397 9
imp 2398 9
all 2399
imp 2400 9
imp 2401 9
all 2402
imp 2403 9
imp 2404 9
all 2405
imp 2406 9
imp 990 2381
all 2408
all 2409
all 2410
all 2411
all 2412
imp 2413 1032
imp 2414 9
imp 2415 9
imp 40 2416
imp 2417 9
imp 2418 9
imp 22 2419
imp 2420 9
imp 2421 9
all 2422
imp 2423 9
imp 2424 9
all 2425
imp 2426 9
imp 2427 9
all 2428
imp 2429 9
imp 2430 9
all 2431
imp 2432 9
* 1336 24
+ 1055 2434
* 1336 3
+ 5 2436
= 2435 2437
imp 2438 9
all 2439
imp 2440 9
imp 2441 9
all 2442
imp 2443 9
+ 1067 2434
+ 31 2436
= 2445 2446
imp 2447 9
all 2448
imp 2449 9
imp 2450 9
all 2451
imp 2452 9
imp 2453 9
imp 2444 2454
imp 2455 9
imp 2433 2456
imp 2407 2457
all 2458
all 2459
all 2460
all 2461
all 2462
imp 2314 2463
all 2464
all 2465
all 2466
all 2467
* 5 5
* 41 24
+ 2469 2470
* 31 31
* 134 2472
+ 1 2473
* 41 3
+ 2474 2475
= 2471 2476
imp 2477 9
all 2478
imp 2479 9
imp 2480 9
all 2481
imp 2482 9
imp 2314 2483
all 2484
all 2485
all 2486
all 2487
= 4 31
imp 2489 9
all 2490
imp 2491 9
+ 2261 1404
= 2493 1407
imp 2494 9
all 2495
imp 2496 9
imp 2497 9
all 2498
imp 2499 9
+ 2270 1404
= 2501 1418
imp 2502 9
all 2503
imp 2504 9
imp 2505 9
all 2506
imp 2507 9
imp 2508 9
imp 2500 2509
imp 2510 9
imp 2511 9
imp 1402 2512
imp 2513 9
imp 120 2514
imp 103 2515
imp 85 2516
imp 66 2517
imp 210 2518
all 2519
all 2520
all 2521
all 2522
all 2523
imp 2524 306
imp 2525 9
imp 2526 9
imp 40 2527
imp 2528 9
imp 2529 9
imp 22 2530
imp 2531 9
imp 2532 9
all 2533
imp 2534 9
imp 2535 9
all 2536
imp 2537 9
imp 2538 9
all 2539
imp 2540 9
imp 2541 9
all 2542
imp 2543 9
+ 206 462
= 43 2545
imp 2546 9
all 2547
imp 2548 9
imp 2549 2518
all 2550
all 2551
all 2552
all 2553
all 2554
+ 57 1336
s 2556
* 2557 5
s 2558
= 269 2559
imp 2560 9
all 2561
imp 2562 9
* 3 2559
+ 2564 50
= 13 2565
imp 2566 9
all 2567
imp 2568 9
imp 2569 9
imp 2563 2570
imp 2571 9
* 2557 24
s 2573
= 287 2574
imp 2575 9
all 2576
imp 2577 9
* 3 2574
+ 2579 76
= 31 2580
imp 2581 9
all 2582
imp 2583 9
imp 2584 9
imp 2578 2585
imp 2586 9
imp 2587 9
imp 2572 2588
imp 2589 9
imp 2590 9
imp 2555 2591
imp 2592 9
imp 2593 9
imp 40 2594
imp 2595 9
imp 2596 9
imp 22 2597
imp 2598 9
imp 2599 9
all 2600
imp 2601 9
imp 2602 9
all 2603
imp 2604 9
imp 2605 9
all 2606
imp 2607 9
imp 2608 9
all 2609
imp 2610 9
imp 1501 2518
all 2612
all 2613
all 2614
all 2615
all 2616
imp 2617 1572
imp 2618 9
imp 2619 9
imp 40 2620
imp 2621 9
imp 2622 9
imp 22 2623
imp 2624 9
imp 2625 9
all 2626
imp 2627 9
imp 2628 9
all 2629
imp 2630 9
imp 2631 9
all 2632
imp 2633 9
imp 2634 9
all 2635
imp 2636 9
imp 2637 554
imp 2611 2638
imp 2544 2639
all 2640
all 2641
all 2642
all 2643
all 2644
imp 2492 2645
all 2646
all 2647
= 4 76
imp 2649 9
all 2650
imp 2651 9
= 4 1540
imp 2653 9
all 2654
imp 2655 9
+ 1545 1
= 13 2657
imp 2658 9
all 2659
imp 2660 9
imp 2661 9
imp 2656 2662
imp 2663 9
= 23 1555
imp 2665 9
all 2666
imp 2667 9
+ 1560 0
= 31 2669
imp 2670 9
all 2671
imp 2672 9
imp 2673 9
imp 2668 2674
imp 2675 9
imp 2676 9
imp 2664 2677
imp 2678 9
imp 2679 9
imp 2617 2680
imp 2681 9
imp 2682 9
imp 40 2683
imp 2684 9
imp 2685 9
imp 22 2686
imp 2687 9
imp 2688 9
all 2689
imp 2690 9
imp 2691 9
all 2692
imp 2693 9
imp 2694 9
all 2695
imp 2696 9
imp 2697 9
all 2698
imp 2699 9
= 380 2559
imp 2701 9
all 2702
imp 2703 9
+ 2564 69
= 13 2705
imp 2706 9
all 2707
imp 2708 9
imp 2709 9
imp 2704 2710
imp 2711 9
= 43 2574
imp 2713 9
all 2714
imp 2715 9
+ 2579 41
= 31 2717
imp 2718 9
all 2719
imp 2720 9
imp 2721 9
imp 2716 2722
imp 2723 9
imp 2724 9
imp 2712 2725
imp 2726 9
imp 2727 9
imp 2555 2728
imp 2729 9
imp 2730 9
imp 40 2731
imp 2732 9
imp 2733 9
imp 22 2734
imp 2735 9
imp 2736 9
all 2737
imp 2738 9
imp 2739 9
all 2740
imp 2741 9
imp 2742 9
all 2743
imp 2744 9
imp 2745 9
all 2746
imp 2747 9
imp 2748 862
imp 2544 2749
imp 2700 2750
imp 2652 2751
all 2752
all 2753
all 2754
all 2755
all 2756
all 2757
all 2758
imp 2759 9
imp 2648 2760
imp 2761 9
imp 2762 9
imp 2488 2763
imp 2764 9
imp 2765 9
imp 2468 2766
imp 2767 9
imp 2768 9
imp 2340 2769
imp 2770 9
= 41 0
= 31 1667
imp 2772 2773
= 23 69
imp 2775 9
all 2776
imp 2777 9
= 68 69
imp 2779 9
all 2780
imp 2781 9
+ 1303 5
= 2783 1667
imp 2784 9
all 2785
imp 2786 9
imp 2787 9
imp 2782 2788
imp 2789 9
imp 2778 2790
imp 2791 9
imp 2774 2792
imp 2793 9
= 68 26
imp 2795 9
all 2796
imp 2797 9
+ 32 5
= 31 2799
imp 2800 9
all 2801
imp 2802 9
imp 2803 9
imp 2798 2804
imp 2805 9
= 87 0
imp 2807 9
all 2808
imp 2809 9
= 50 0
* 24 24
+ 2812 76
= 3 2813
imp 2811 2814
= 23 57
imp 2816 9
all 2817
imp 2818 9
= 105 57
imp 2820 9
all 2821
imp 2822 9
+ 344 24
+ 2472 50
= 2824 2825
imp 2826 9
all 2827
imp 2828 9
imp 2829 9
imp 2823 2830
imp 2831 9
imp 2819 2832
imp 2833 9
imp 2815 2834
imp 2835 9
s 67
* 2837 13
s 2838
= 105 2839
imp 2840 9
all 2841
imp 2842 9
* 3 2839
+ 2844 24
= 41 2845
imp 2846 9
all 2847
imp 2848 9
imp 2849 9
imp 2843 2850
imp 2851 9
imp 2852 9
imp 2836 2853
imp 2854 9
imp 2855 9
all 2856
imp 2857 9
imp 1148 2858
imp 2810 2859
all 2860
all 2861
= 49 26
imp 2863 9
all 2864
imp 2865 9
+ 32 13
= 31 2867
imp 2868 9
all 2869
imp 2870 9
imp 2871 9
imp 2866 2872
imp 2873 9
imp 2874 9
imp 2862 2875
imp 2876 9
imp 2877 9
imp 2806 2878
imp 2879 9
imp 2880 9
imp 2794 2881
imp 2882 9
imp 2883 9
all 2884
imp 2885 9
imp 2886 9
all 2887
imp 2888 9
imp 2889 9
all 2890
imp 2891 9
= 3 1667
imp 1918 2893
= 105 5
imp 2895 9
all 2896
imp 2897 9
* 5 3
+ 2899 24
= 2900 1667
imp 2901 9
all 2902
imp 2903 9
imp 2904 9
imp 2898 2905
imp 2906 9
imp 782 2907
imp 2908 9
imp 2894 2909
imp 2910 9
imp 2892 2911
all 2912
all 2913
all 2914
= 69 0
imp 2916 2773
= 23 76
imp 2918 9
all 2919
imp 2920 9
= 68 76
imp 2922 9
all 2923
imp 2924 9
* 76 3
+ 2926 5
= 2927 1667
imp 2928 9
all 2929
imp 2930 9
imp 2931 9
imp 2925 2932
imp 2933 9
imp 2921 2934
imp 2935 9
imp 2917 2936
imp 2937 9
= 87 286
imp 2939 9
all 2940
imp 2941 9
= 57 0
+ 2812 50
= 3 2944
imp 2943 2945
= 23 1336
imp 2947 9
all 2948
imp 2949 9
= 105 1336
imp 2951 9
all 2952
imp 2953 9
+ 2436 24
+ 2472 57
= 2955 2956
imp 2957 9
all 2958
imp 2959 9
imp 2960 9
imp 2954 2961
imp 2962 9
imp 2950 2963
imp 2964 9
imp 2946 2965
imp 2966 9
imp 2967 2853
imp 2968 9
imp 2969 9
all 2970
imp 2971 9
imp 1148 2972
imp 2942 2973
all 2974
all 2975
* 88 24
s 2977
= 49 2978
imp 2979 9
all 2980
imp 2981 9
* 3 2978
+ 2983 13
= 31 2984
imp 2985 9
all 2986
imp 2987 9
imp 2988 9
imp 2982 2989
imp 2990 9
imp 2991 9
imp 2976 2992
imp 2993 9
imp 2994 9
imp 2806 2995
imp 2996 9
imp 2997 9
imp 2938 2998
imp 2999 9
imp 3000 9
all 3001
imp 3002 9
imp 3003 9
all 3004
imp 3005 9
imp 3006 9
all 3007
imp 3008 9
= 76 0
imp 3010 2773
= 23 50
imp 3012 9
all 3013
imp 3014 9
+ 1596 5
= 3016 1667
imp 3017 9
all 3018
imp 3019 9
imp 3020 9
imp 729 3021
imp 3022 9
imp 3015 3023
imp 3024 9
imp 3011 3025
imp 3026 9
= 1336 0
+ 2812 57
= 3 3029
imp 3028 3030
= 23 135
imp 3032 9
all 3033
imp 3034 9
= 105 135
imp 3036 9
all 3037
imp 3038 9
* 135 3
+ 3040 24
+ 2472 1336
= 3041 3042
imp 3043 9
all 3044
imp 3045 9
imp 3046 9
imp 3039 3047
imp 3048 9
imp 3035 3049
imp 3050 9
imp 3031 3051
imp 3052 9
imp 3053 2853
imp 3054 9
imp 3055 9
all 3056
imp 3057 9
imp 1148 3058
imp 330 3059
all 3060
all 3061
imp 3062 1938
imp 3063 9
imp 3064 9
imp 2806 3065
imp 3066 9
imp 3067 9
imp 3027 3068
imp 3069 9
imp 3070 9
all 3071
imp 3072 9
imp 3073 9
all 3074
imp 3075 9
imp 3076 9
all 3077
imp 3078 9
= 13 0
* 3 3
+ 3081 5
= 24 3082
imp 3080 3083
= 87 41
imp 3085 9
all 3086
imp 3087 9
+ 2475 31
+ 2812 13
= 3089 3090
imp 3091 9
all 3092
imp 3093 9
imp 3094 9
imp 3088 3095
imp 3096 9
imp 1121 3097
imp 3098 9
imp 3084 3099
imp 3100 9
imp 3101 9
imp 3079 3102
imp 3103 9
imp 3104 9
all 3105
imp 3106 9
imp 3009 3107
all 3108
all 3109
all 3110
all 3111
= 2475 13
imp 3113 9
all 3114
imp 3115 9
+ 2 31
= 3117 5
imp 2323 3118
+ 13 3
= 3120 2
imp 3121 9
all 3122
imp 3123 9
imp 3124 1918
imp 3125 9
imp 3119 3126
imp 3127 9
+ 2812 31
= 3 3129
imp 1866 3130
= 23 13
imp 3132 9
all 3133
imp 3134 9
* 13 3
+ 3136 24
+ 2472 5
= 3137 3138
imp 3139 9
all 3140
imp 3141 9
imp 3142 9
imp 2331 3143
imp 3144 9
imp 3135 3145
imp 3146 9
imp 3131 3147
imp 3148 9
+ 31 2
+ 3150 1301
+ 2469 1303
= 3151 3152
imp 3153 9
all 3154
imp 3155 9
imp 3156 9
all 3157
imp 3158 9
imp 3149 3159
imp 3128 3160
imp 2323 3161
imp 3116 3162
all 3163
all 3164
all 3165
all 3166
all 3167
* 41 41
+ 3169 1301
* 13 13
* 134 3171
+ 1 3172
+ 3173 1303
= 3170 3174
imp 3175 9
all 3176
imp 3177 9
imp 3178 9
all 3179
imp 3180 9
+ 3169 3172
+ 3182 1301
+ 5 1303
= 3183 3184
imp 3185 9
all 3186
imp 3187 9
imp 3188 9
all 3189
imp 3190 9
* 41 13
* 13 41
+ 3192 3193
+ 3194 1301
+ 31 1303
= 3195 3196
imp 3197 9
all 3198
imp 3199 9
imp 3200 9
all 3201
imp 3202 9
imp 3203 9
imp 3191 3204
imp 3205 9
* 2 5
+ 3207 2
+ 3208 1301
* 1502 1502
+ 3210 1303
= 3209 3211
imp 3212 9
all 3213
imp 3214 9
imp 3215 9
all 3216
imp 3217 9
imp 3206 3218
imp 3181 3219
all 3220
all 3221
all 3222
all 3223
all 3224
= 2899 31
imp 3226 9
all 3227
imp 3228 9
= 4 24
imp 2492 3230
+ 31 3
= 3232 2
imp 3233 9
all 3234
imp 3235 9
imp 3236 551
imp 3237 9
imp 3231 3238
imp 3239 9
= 87 57
imp 3241 9
all 3242
imp 3243 9
imp 3244 1356
all 3245
all 3246
= 380 809
imp 3248 9
all 3249
imp 3250 9
+ 814 69
= 31 3252
imp 3253 9
all 3254
imp 3255 9
imp 3256 9
imp 3251 3257
imp 3258 9
imp 3259 9
imp 3247 3260
imp 3261 9
imp 3262 9
imp 1133 3263
imp 3264 9
imp 3265 9
all 3266
imp 3267 9
imp 3268 9
all 3269
imp 3270 9
imp 2943 2773
= 68 1336
imp 3273 9
all 3274
imp 3275 9
+ 2436 5
= 3277 1667
imp 3278 9
all 3279
imp 3280 9
imp 3281 9
imp 3276 3282
imp 3283 9
imp 2950 3284
imp 3285 9
imp 3272 3286
imp 3287 9
= 121 0
+ 2812 135
= 3 3290
imp 3289 3291
= 23 139
imp 3293 9
all 3294
imp 3295 9
+ 142 24
+ 2472 121
= 3297 3298
imp 3299 9
all 3300
imp 3301 9
imp 3302 9
imp 2200 3303
imp 3304 9
imp 3296 3305
imp 3306 9
imp 3292 3307
imp 3308 9
imp 3309 2853
imp 3310 9
imp 3311 9
all 3312
imp 3313 9
imp 1148 3314
imp 1340 3315
all 3316
all 3317
= 380 1361
imp 3319 9
all 3320
imp 3321 9
+ 1366 69
= 31 3323
imp 3324 9
all 3325
imp 3326 9
imp 3327 9
imp 3322 3328
imp 3329 9
imp 3330 9
imp 3318 3331
imp 3332 9
imp 3333 9
imp 2806 3334
imp 3335 9
imp 3336 9
imp 3288 3337
imp 3338 9
imp 3339 9
all 3340
imp 3341 9
imp 3342 9
all 3343
imp 3344 9
imp 3345 9
all 3346
imp 3347 9
= 43 139
imp 3349 9
all 3350
imp 3351 9
+ 2261 229
= 3353 232
imp 3354 9
all 3355
imp 3356 9
imp 3357 9
all 3358
imp 3359 9
+ 2270 229
= 3361 244
imp 3362 9
all 3363
imp 3364 9
imp 3365 9
all 3366
imp 3367 9
imp 3368 9
imp 3360 3369
imp 3370 9
imp 3371 9
imp 222 3372
imp 3373 9
imp 120 3374
imp 103 3375
imp 85 3376
imp 66 3377
imp 3352 3378
all 3379
all 3380
all 3381
all 3382
all 3383
* 268 5
s 3385
= 380 3386
imp 3387 9
all 3388
imp 3389 9
* 3 3386
+ 3391 69
= 13 3392
imp 3393 9
all 3394
imp 3395 9
imp 3396 9
imp 3390 3397
imp 3398 9
= 43 1361
imp 3400 9
all 3401
imp 3402 9
+ 1366 41
= 31 3404
imp 3405 9
all 3406
imp 3407 9
imp 3408 9
imp 3403 3409
imp 3410 9
imp 3411 9
imp 3399 3412
imp 3413 9
imp 3414 9
imp 3384 3415
imp 3416 9
imp 3417 9
imp 40 3418
imp 3419 9
imp 3420 9
imp 22 3421
imp 3422 9
imp 3423 9
all 3424
imp 3425 9
imp 3426 9
all 3427
imp 3428 9
imp 3429 9
all 3430
imp 3431 9
imp 3432 9
all 3433
imp 3434 9
+ 13 342
+ 3207 344
= 3436 3437
imp 3438 9
all 3439
imp 3440 9
imp 3441 9
all 3442
imp 3443 9
imp 3435 3444
imp 3348 3445
imp 3271 3446
all 3447
all 3448
all 3449
all 3450
all 3451
imp 3240 3452
imp 2492 3453
imp 3229 3454
imp 1755 3455
all 3456
all 3457
all 3458
imp 3459 9
imp 3225 3460
imp 3461 9
imp 3462 9
imp 3168 3463
imp 3464 9
imp 3465 9
imp 3112 3466
imp 3467 9
imp 3468 9
imp 2915 3469
imp 3470 9
s 1538
= 87 3472
imp 3473 9
all 3474
imp 3475 9
imp 3476 1356
all 3477
all 3478
s 268
s 3480
* 3481 24
s 3482
= 380 3483
imp 3484 9
all 3485
imp 3486 9
* 3 3483
+ 3488 69
= 31 3489
imp 3490 9
all 3491
imp 3492 9
imp 3493 9
imp 3487 3494
imp 3495 9
imp 3496 9
imp 3479 3497
imp 3498 9
imp 3499 9
imp 1133 3500
imp 3501 9
imp 3502 9
all 3503
imp 3504 9
imp 3505 9
all 3506
imp 3507 9
= 1811 5
+ 2 24
= 3510 31
imp 1755 3511
+ 5 3
= 3513 2
imp 3514 9
all 3515
imp 3516 9
= 24 0
imp 3517 3518
imp 3519 9
imp 3512 3520
imp 3521 9
= 87 135
imp 3523 9
all 3524
imp 3525 9
imp 3526 2859
all 3527
all 3528
= 49 289
imp 3530 9
all 3531
imp 3532 9
+ 294 13
= 31 3534
imp 3535 9
all 3536
imp 3537 9
imp 3538 9
imp 3533 3539
imp 3540 9
imp 3541 9
imp 3529 3542
imp 3543 9
imp 3544 9
imp 2806 3545
imp 3546 9
imp 3547 9
imp 2794 3548
imp 3549 9
imp 3550 9
all 3551
imp 3552 9
imp 3553 9
all 3554
imp 3555 9
imp 3556 9
all 3557
imp 3558 9
imp 3559 551
imp 1769 3560
imp 3522 3561
imp 3509 3562
imp 3508 3563
imp 1386 3564
imp 2778 3565
all 3566
all 3567
all 3568
all 3569
all 3570
all 3571
imp 3471 3572
imp 2771 3573
imp 2319 3574
imp 2192 3575
imp 1997 3576
imp 1846 3577
imp 1631 3578
imp 1117 3579"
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
= 246 17
imp 253 89
all 254
imp 255 89
= 246 69
imp 257 89
all 258
imp 259 89
imp 250 260
imp 256 261
all 262
all 263
= 246 6
imp 265 89
all 266
imp 267 89
all 268
= 25 69
imp 270 89
all 271
imp 272 89
imp 250 273
all 274
all 275
= 70 5
imp 277 89
all 278
imp 279 89
imp 207 123
imp 280 281
all 282
all 283
s 51
+ 285 1
* 51 5
s 287
= 286 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 51
= 17 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
= 184 0
imp 302 89
all 303
imp 304 89
* 183 127
s 306
= 7 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 5
= 142 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
v n5
* 5 321
s 322
+ 323 1
s 183
* 325 127
s 326
= 324 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 322
= 142 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
imp 320 340
imp 305 341
all 342
all 343
imp 301 89
imp 344 345
imp 346 89
imp 347 89
imp 301 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
* 127 1
= 358 17
imp 359 89
all 360
imp 361 89
= 358 69
imp 363 89
all 364
imp 365 89
imp 362 366
all 367
all 368
all 369
imp 188 123
all 371
all 372
= 8 127
imp 374 89
all 375
imp 376 89
= 59 17
imp 378 89
all 379
imp 380 89
imp 377 381
imp 250 382
all 383
imp 136 89
imp 384 385
imp 386 89
imp 387 89
imp 250 388
imp 389 89
imp 390 89
all 391
imp 392 89
all 393
all 394
s 127
= 7 396
imp 397 89
all 398
imp 399 89
* 396 1
+ 401 5
= 402 17
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
imp 409 89
all 410
imp 411 89
all 412
all 413
* 307 1
+ 415 5
= 416 142
imp 417 89
all 418
imp 419 89
imp 420 89
imp 311 421
imp 422 89
imp 423 320
all 424
all 425
all 426
all 427
imp 320 89
all 429
imp 430 89
all 431
all 432
all 433
* 5 5
* 5 435
s 436
= 58 437
imp 438 89
all 439
imp 440 89
imp 250 441
all 442
* 127 17
* 444 59
* 163 70
= 445 446
all 447
all 448
all 449
all 450
= 246 142
imp 452 89
all 453
imp 454 89
= 8 142
imp 456 89
all 457
imp 458 89
= 59 321
imp 460 89
all 461
imp 462 89
imp 459 463
imp 250 464
all 465
= 25 127
imp 467 89
all 468
imp 469 89
= 7 17
imp 471 89
all 472
imp 473 89
* 183 321
s 475
* 476 5
* 396 321
s 478
* 479 1
s 480
= 477 481
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 474 488
imp 470 489
imp 466 490
imp 455 491
all 492
all 493
all 494
all 495
s 70
* 5 497
+ 498 1
* 17 499
s 500
s 69
* 502 497
= 501 503
all 504
all 505
all 506
= 59 127
imp 508 89
all 509
imp 510 89
imp 219 511
imp 250 512
all 513
= 7 127
imp 515 89
all 516
imp 517 89
* 6 142
s 519
* 520 1
* 396 142
s 522
* 523 17
s 524
= 521 525
imp 526 89
all 527
imp 528 89
imp 518 529
all 530
imp 531 89
all 532
imp 533 89
imp 514 534
imp 256 535
all 536
all 537
s 401
+ 444 5
* 539 540
+ 17 541
* 1 540
+ 543 17
* 544 396
+ 545 5
= 542 546
all 547
all 548
all 549
all 550
= 184 523
imp 552 89
all 553
imp 554 89
* 1 523
+ 556 17
= 321 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 555 562
imp 563 89
* 523 1
= 565 5
imp 566 89
all 567
imp 568 89
+ 321 5
= 570 557
imp 571 89
all 572
imp 573 89
imp 574 89
imp 555 575
imp 576 89
imp 569 577
imp 564 578
all 579
all 580
all 581
all 582
all 583
= 246 127
imp 585 89
all 586
imp 587 89
= 59 142
imp 589 89
all 590
imp 591 89
imp 377 592
imp 250 593
all 594
= 5 557
imp 596 89
all 597
imp 598 89
imp 599 89
imp 555 600
imp 601 89
= 184 321
imp 603 89
all 604
imp 605 89
v n6
* 183 607
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n7
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
= 127 616
imp 624 89
all 625
imp 626 89
imp 627 89
imp 613 628
imp 629 89
imp 623 630
imp 606 631
all 632
all 633
imp 634 89
imp 602 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 377 640
imp 595 641
imp 588 642
all 643
all 644
all 645
all 646
imp 320 459
all 648
all 649
all 650
all 651
imp 215 474
all 653
all 654
s 142
+ 656 1
s 321
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 127
= 664 321
* 656 1
+ 666 17
= 667 321
imp 668 219
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
= 184 396
imp 678 89
all 679
imp 680 89
+ 401 17
= 682 142
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
= 402 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 400 694
imp 695 89
imp 696 119
imp 689 697
all 698
all 699
all 700
all 701
imp 320 423
all 703
all 704
all 705
all 706
= 7 523
imp 708 89
all 709
imp 710 89
+ 556 5
= 321 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
imp 719 119
imp 564 720
all 721
all 722
all 723
all 724
all 725
= 143 5
imp 727 89
all 728
imp 729 89
* 183 142
s 731
= 7 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 5
= 127 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 623 745
imp 606 746
all 747
all 748
imp 749 89
all 750
imp 751 89
imp 730 752
imp 384 753
imp 250 754
all 755
all 756
all 757
all 758
+ 396 1
s 663
= 760 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 127
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
= 184 607
imp 775 89
all 776
imp 777 89
* 183 614
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n8
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 320
imp 778 795
all 796
all 797
imp 798 89
imp 774 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
all 807
all 808
all 809
all 810
* 183 785
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n9
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 623
imp 606 828
all 829
all 830
= 184 127
imp 832 89
all 833
imp 834 89
= 321 738
imp 836 89
all 837
imp 838 89
imp 839 89
imp 736 840
imp 841 89
imp 842 623
imp 835 843
imp 831 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
* 5 614
s 853
+ 854 1
= 855 327
imp 856 89
all 857
imp 858 89
+ 332 853
= 142 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 859 865
imp 866 89
imp 320 867
imp 778 868
all 869
all 870
imp 774 89
imp 871 872
imp 873 89
imp 874 89
imp 301 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
s 607
= 184 884
imp 885 89
all 886
imp 887 89
imp 888 868
all 889
all 890
* 127 321
s 892
+ 893 1
s 656
* 895 5
s 896
= 894 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 892
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
imp 910 89
imp 891 911
imp 912 89
imp 913 89
imp 301 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 883 922
all 923
all 924
all 925
imp 883 89
all 927
imp 928 89
all 929
all 930
* 5 607
s 932
+ 933 1
= 934 327
imp 935 89
all 936
imp 937 89
+ 332 932
= 142 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 938 944
imp 945 89
imp 320 946
imp 305 947
all 948
all 949
= 760 288
imp 951 89
all 952
imp 953 89
+ 293 127
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 962 89
imp 950 963
imp 964 89
imp 965 89
imp 301 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
= 1 51
imp 974 975
all 976
all 977
= 760 897
imp 979 89
all 980
imp 981 89
+ 902 127
= 17 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 982 988
imp 989 89
imp 990 89
imp 891 991
imp 992 89
imp 993 89
imp 301 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
= 184 614
imp 1003 89
all 1004
imp 1005 89
* 5 785
s 1007
+ 1008 1
= 1009 327
imp 1010 89
all 1011
imp 1012 89
+ 332 1007
= 142 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
imp 320 1021
imp 1006 1022
all 1023
all 1024
* 658 5
s 1026
= 760 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 127
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1025 1041
imp 1042 89
imp 1043 89
imp 301 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
* 1 127
= 5 1053
imp 1054 89
imp 1052 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1002 1060
all 1061
all 1062
all 1063
= 657 1027
imp 1065 89
all 1066
imp 1067 89
+ 1032 142
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 1025 1077
imp 1078 89
imp 1079 89
imp 301 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1052 119
imp 1088 1089
all 1090
all 1091
all 1092
all 1093
* 5 818
s 1095
+ 1096 1
= 1097 327
imp 1098 89
all 1099
imp 1100 89
+ 332 1095
= 142 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 320 1109
imp 778 1110
all 1111
all 1112
imp 1113 872
imp 1114 89
imp 1115 89
imp 301 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
+ 785 607
= 184 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 1110
all 1130
all 1131
* 321 127
s 1133
+ 1134 1
+ 607 142
s 1136
* 1137 5
s 1138
= 1135 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 1133
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1152 89
imp 1132 1153
imp 1154 89
imp 1155 89
imp 301 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1124 1164
all 1165
all 1166
imp 883 1167
all 1168
all 1169
all 1170
= 184 785
imp 1172 89
all 1173
imp 1174 89
imp 1175 1110
all 1176
all 1177
* 884 5
s 1179
= 657 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 142
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 89
imp 1178 1194
imp 1195 89
imp 1196 89
imp 301 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1006 1110
all 1206
all 1207
imp 1208 1041
imp 1209 89
imp 1210 89
imp 301 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 280
imp 1205 1220
imp 147 1221
all 1222
all 1223
all 1224
all 1225
all 1226
imp 883 250
all 1228
all 1229
imp 250 1230
all 1231
= 246 321
imp 1233 89
all 1234
imp 1235 89
imp 1219 123
imp 1205 1237
imp 147 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
imp 470 216
imp 132 206
imp 1247 89
imp 1246 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
* 321 5
+ 142 1256
* 321 1
+ 127 1258
= 1257 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
+ 127 1256
+ 17 1258
= 1267 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
= 1257 1268
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1275 1282
imp 1266 1283
all 1284
all 1285
all 1286
all 1287
+ 148 1256
+ 127 17
+ 1290 1258
= 1289 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1266 1298
all 1299
all 1300
all 1301
all 1302
+ 17 142
+ 1304 1256
+ 17 127
+ 1306 1258
= 1305 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1266 1314
all 1315
all 1316
all 1317
all 1318
* 607 5
+ 321 1320
* 607 1
+ 142 1322
= 1321 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
+ 127 1320
+ 17 1322
= 1331 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
+ 321 127
+ 1340 1320
+ 148 1322
= 1341 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1339 1349
imp 1330 1350
all 1351
all 1352
all 1353
all 1354
all 1355
+ 17 163
+ 17 358
= 1357 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
all 1365
all 1366
* 142 5
+ 127 1368
* 142 1
+ 17 1370
= 1369 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
+ 17 1368
+ 127 1370
= 1379 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1378 1387
all 1388
all 1389
all 1390
+ 161 1256
+ 444 1258
= 1392 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1266 1400
all 1401
all 1402
all 1403
all 1404
* 17 142
+ 1406 1256
* 17 127
+ 1408 1258
= 1407 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1266 1416
all 1417
all 1418
all 1419
all 1420
+ 1133 1320
+ 161 1322
= 1422 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1339 1430
imp 1330 1431
all 1432
all 1433
all 1434
all 1435
all 1436
imp 231 89
all 1438
imp 1439 89
imp 1440 206
all 1441
= 358 18
imp 1443 89
all 1444
imp 1445 89
= 358 5
imp 1447 89
all 1448
imp 1449 89
imp 1446 1450
imp 362 1451
all 1452
all 1453
all 1454
imp 1446 362
imp 1450 1456
all 1457
all 1458
all 1459
+ 0 358
= 1357 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 280
all 1469
all 1470
imp 1314 1266
all 1472
all 1473
all 1474
all 1475
imp 280 1468
all 1477
all 1478
+ 1290 1370
= 1369 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 1450
imp 1450 1487
imp 1489 89
imp 1488 1490
imp 1491 89
all 1492
all 1493
all 1494
+ 1306 1
= 1496 5
imp 1497 89
all 1498
imp 1499 89
imp 201 1500
imp 1378 1501
all 1502
all 1503
all 1504
+ 5 127
= 184 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 123
imp 1378 1511
all 1512
all 1513
all 1514
imp 518 119
imp 835 1516
imp 1378 1517
all 1518
all 1519
all 1520
imp 381 381
imp 102 1522
all 1523
imp 1524 89
imp 92 1525
imp 1526 89
imp 1527 89
imp 102 1528
imp 1529 89
all 1530
+ 69 1
= 1532 127
imp 1533 89
imp 518 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 250 1542
all 1543
all 1544
= 17 0
= 1 127
imp 1546 1547
+ 358 5
= 1549 142
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 518 1554
imp 1555 89
imp 588 1556
imp 1557 89
imp 1548 1558
imp 1559 89
imp 1536 1560
all 1561
all 1562
all 1563
all 1564
= 5 0
= 1 17
imp 1566 1567
+ 70 5
= 1569 127
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 474 1574
imp 1575 89
imp 256 1576
imp 1577 89
imp 1568 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
all 1583
all 1584
imp 511 381
imp 592 1586
all 1587
imp 1588 89
imp 381 1589
imp 1590 89
imp 1591 89
imp 511 1592
imp 1593 89
imp 592 381
imp 511 1595
all 1596
imp 1597 89
imp 511 1598
imp 1599 89
imp 1600 89
imp 381 1601
imp 1602 89
imp 1594 1603
all 1604
all 1605
all 1606
= 1370 127
imp 1608 89
all 1609
imp 1610 89
imp 1378 1275
imp 1611 1612
all 1613
all 1614
all 1615
all 1616
imp 463 381
imp 592 1618
all 1619
imp 1620 89
imp 592 1621
imp 1622 89
imp 1623 89
imp 511 1624
imp 1625 89
imp 511 1618
all 1627
imp 1628 89
imp 592 1629
imp 1630 89
imp 1631 89
imp 381 1632
imp 1633 89
imp 1626 1634
imp 1266 1635
all 1636
all 1637
all 1638
all 1639
imp 1546 1566
= 7 142
imp 1642 89
all 1643
imp 1644 89
+ 444 1
= 1646 142
imp 1647 89
imp 1645 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 588 1653
imp 1654 89
imp 1641 1655
imp 1656 89
imp 1536 1657
all 1658
all 1659
all 1660
all 1661
imp 1566 206
imp 256 1539
imp 1664 89
imp 1663 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
all 1670
all 1671
= 760 321
imp 1673 89
all 1674
imp 1675 89
* 142 127
+ 1677 17
= 1678 321
imp 1679 89
imp 1676 1680
imp 1681 89
= 7 321
imp 1683 89
all 1684
imp 1685 89
+ 1368 1
= 1687 321
imp 1688 89
imp 1686 1689
imp 1690 89
= 127 5
= 17 1
imp 1693 89
imp 1692 1694
imp 1695 89
imp 1691 1696
imp 1682 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
imp 1560 1536
imp 1657 1705
imp 588 1706
all 1707
all 1708
all 1709
all 1710
imp 1560 1533
imp 1657 1712
all 1713
all 1714
all 1715
all 1716
+ 142 358
= 1357 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1580 1725
all 1726
all 1727
all 1728
= 127 0
= 5 17
imp 1730 1731
= 184 142
imp 1733 89
all 1734
imp 1735 89
+ 1370 17
= 1737 127
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1736 1742
imp 1743 89
imp 455 1744
imp 1745 89
imp 1732 1746
imp 1747 89
imp 463 1595
all 1749
imp 1750 89
imp 511 1751
imp 1752 89
imp 1753 89
imp 592 1754
imp 1755 89
imp 1634 1756
imp 1748 1757
all 1758
all 1759
all 1760
all 1761
imp 1594 89
all 1763
imp 1764 89
imp 470 1765
all 1766
all 1767
all 1768
all 1765
all 1770
imp 280 1450
imp 362 1772
all 1773
all 1774
all 1775
* 444 1
= 1777 163
imp 1778 89
all 1779
imp 1780 89
imp 280 1781
all 1782
all 1783
all 1784
imp 1546 89
imp 1781 280
imp 1786 1787
all 1788
all 1789
all 1790
= 358 321
imp 1792 89
all 1793
imp 1794 89
= 358 142
imp 1796 89
all 1797
imp 1798 89
= 59 607
imp 1800 89
all 1801
imp 1802 89
imp 463 592
imp 1803 1804
all 1805
imp 1806 89
imp 1799 1807
imp 1808 89
imp 1809 89
imp 1795 1810
imp 1811 89
* 17 321
= 59 1813
imp 1814 89
all 1815
imp 1816 89
= 59 1406
imp 1818 89
all 1819
imp 1820 89
= 59 1408
imp 1822 89
all 1823
imp 1824 89
imp 1821 1825
imp 1817 1826
imp 1812 1827
all 1828
all 1829
all 1830
all 1831
all 1832
imp 119 280
all 1834
all 1835
imp 381 975
imp 511 1837
all 1838
= 55 17
imp 1840 89
all 1841
imp 1842 89
= 59 51
imp 1844 89
all 1845
imp 1846 89
imp 381 1847
imp 511 1848
all 1849
imp 1850 89
imp 97 1851
imp 1852 89
imp 1853 89
imp 1843 1854
imp 1855 89
imp 1839 1856
all 1857
all 1858
imp 511 975
imp 381 1860
all 1861
= 59 444
imp 1863 89
all 1864
imp 1865 89
imp 1866 511
imp 511 1866
imp 1868 89
imp 1867 1869
imp 1870 89
imp 1862 1871
all 1872
all 1873
all 1874
imp 592 975
imp 381 1876
all 1877
imp 1866 381
imp 381 1866
imp 1880 89
imp 1879 1881
imp 1882 89
imp 1878 1883
all 1884
all 1885
all 1886
= 286 127
imp 1888 89
all 1889
imp 1890 89
imp 975 89
imp 1892 1547
imp 592 1893
all 1894
imp 1895 89
imp 1891 1896
imp 1897 89
imp 362 89
imp 1899 1450
imp 366 1900
imp 1900 366
imp 1902 89
imp 1901 1903
imp 1904 89
imp 1898 1905
all 1906
all 1907
all 1908
* 285 321
= 1910 208
imp 1911 89
all 1912
= 246 1910
imp 1914 89
all 1915
imp 1916 89
* 285 142
hyp
spec 251 1918 1919
= 246 285
imp 1921 89
all 1922
imp 1923 89
* 285 5
= 246 1925
imp 1926 89
all 1927
imp 1928 89
imp 250 1929
imp 1924 1930
spec 263 285 1919
spec 1931 142 1932
spec 268 51 1919
mp 1924 1933 1934
v n10
= 184 1936
imp 1937 89
all 1938
imp 1939 89
* 5 285
s 1941
+ 1942 1
= 1943 327
imp 1944 89
all 1945
imp 1946 89
+ 332 1941
= 142 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 320 1955
imp 1940 1956
all 1957
all 1958
s 614
+ 1960 1
s 785
* 1962 5
s 1963
= 1961 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 614
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
imp 1977 89
imp 1959 1978
imp 1979 89
imp 1980 89
imp 301 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 305 1956
all 1990
all 1991
imp 1992 345
imp 1993 89
imp 1994 89
imp 301 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
= 2 607
imp 2004 89
all 2005
imp 2006 89
= 2 614
imp 2008 89
all 2009
imp 2010 89
v n11
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1956
all 2017
all 2018
s 818
* 2020 5
s 2021
= 760 2022
imp 2023 89
all 2024
imp 2025 89
* 1 2022
+ 2027 127
= 17 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2026 2033
imp 2034 89
imp 2035 89
imp 2019 2036
imp 2037 89
imp 2038 89
imp 301 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 250
imp 2003 2048
imp 2011 2049
imp 1924 2050
= 2 785
imp 2052 89
all 2053
imp 2054 89
= 657 288
imp 2056 89
all 2057
imp 2058 89
+ 293 142
= 17 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 2067 89
imp 1992 2068
imp 2069 89
imp 2070 89
imp 301 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
v n12
= 184 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 1956
all 2085
all 2086
s 1936
* 2088 5
s 2089
= 760 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 89
imp 2087 2104
imp 2105 89
imp 2106 89
imp 301 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 123
imp 2079 2116
imp 2055 2117
imp 1924 2118
all 2119
= 2 127
imp 2121 89
all 2122
imp 2123 89
imp 1006 1956
all 2125
all 2126
imp 2127 1041
imp 2128 89
imp 2129 89
imp 301 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 123
imp 2079 2139
imp 2124 2140
imp 1924 2141
all 2142
all 2143
imp 1175 1956
all 2145
all 2146
imp 2147 1194
imp 2148 89
imp 2149 89
imp 301 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 2139
imp 147 2159
imp 1924 2160
all 2161
all 2162
all 2163
spec 1244 285 1919
spec 2164 0 2165
spec 2144 321 2166
spec 2120 51 2167
spec 2051 142 2168
mp 1924 2169 1934
spec 112 321 1919
mp 2007 2170 2171
spec 356 285 1919
mp 2003 2172 2173
mp 1989 2174 1919
mp 1236 1935 2175
mp 1917 1920 2176
s 285
s 2178
+ 2179 1
= 2180 142
imp 2181 89
all 2182
imp 2183 89
= 285 0
imp 2185 206
= 7 285
imp 2187 89
all 2188
imp 2189 89
+ 1925 1
= 2191 142
imp 2192 89
imp 2190 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 1924 2198
imp 2199 89
imp 2186 2200
imp 2201 89
* 285 1
+ 2203 51
= 5 2204
imp 2205 89
all 2206
imp 2207 89
s 2179
s 2209
s 2210
s 2211
= 2212 0
= 2211 127
imp 2213 2214
= 246 2212
imp 2216 89
all 2217
imp 2218 89
+ 2212 1
= 2220 2212
imp 2221 89
all 2222
imp 2223 89
* 2212 1
+ 2225 2211
= 2226 142
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2219 2233
imp 2234 89
imp 2215 2235
imp 2236 89
imp 2237 89
imp 2208 2238
imp 2239 89
imp 2240 89
imp 2202 2241
imp 2242 89
imp 2243 89
imp 2184 2244
imp 2245 89
imp 1236 452
+ 321 1
= 2248 51
imp 2249 89
all 2250
imp 2251 89
imp 2252 206
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 89
all 2257
= 25 607
imp 2259 89
all 2260
imp 2261 89
= 8 321
imp 2262 2263
+ 607 1
= 2265 17
imp 2266 89
all 2267
imp 2268 89
imp 2269 206
imp 2270 89
imp 2264 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
spec 1254 127 1919
spec 2276 51 2277
s 1925
= 142 2279
= 2178 0
= 51 142
imp 2281 2282
= 246 2178
imp 2284 89
all 2285
imp 2286 89
= 286 2178
imp 2288 89
all 2289
imp 2290 89
* 2178 1
+ 2292 51
= 2293 321
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2287 2300
imp 2301 89
imp 2283 2302
imp 2303 89
imp 2138 89
all 2305
imp 778 1956
all 2307
all 2308
imp 2309 872
imp 2310 89
imp 2311 89
imp 301 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
spec 930 285 1919
spec 2323 5 2324
* 5 2178
s 2326
+ 2327 1
= 2328 327
imp 2329 89
all 2330
imp 2331 89
+ 332 2326
= 142 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 320 2340
imp 1175 2341
all 2342
all 2343
= 760 1180
imp 2345 89
all 2346
imp 2347 89
+ 1185 127
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2348 2354
imp 2355 89
imp 2356 89
imp 2344 2357
imp 2358 89
imp 2359 89
imp 301 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 778 2341
all 2371
all 2372
imp 2373 872
imp 2374 89
imp 2375 89
imp 301 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
spec 930 2178 1919
spec 2387 17 2388
= 142 0
* 785 5
+ 127 2391
* 785 1
+ 51 2393
= 2392 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
+ 17 2391
+ 142 2393
= 2402 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2401 2411
imp 2412 89
* 51 127
s 2414
= 286 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 51
= 142 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
= 246 288
imp 2429 89
all 2430
imp 2431 89
+ 293 0
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
+ 658 1
v n18
= 2441 2442
imp 2443 89
all 2444
imp 2445 89
* 658 785
s 2447
= 657 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 142
= 818 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
* 658 607
s 2462
= 760 2463
imp 2464 89
all 2465
imp 2466 89
* 1 2463
+ 2468 127
= 614 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2467 2474
imp 2475 89
s 658
* 2477 785
s 2478
= 184 2479
imp 2480 89
all 2481
imp 2482 89
* 1 2479
+ 2484 17
= 818 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2483 2490
imp 2491 89
* 2477 607
s 2493
= 7 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 5
= 614 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
= 184 2442
imp 2508 89
all 2509
imp 2510 89
= 7 2442
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2511 2516
imp 2517 89
* 0 321
* 2178 51
* 2520 142
+ 2519 2521
v n19
* 2523 5
+ 2522 2524
* 2523 1
+ 127 2526
= 2525 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
* 51 321
* 0 142
+ 2535 2536
+ 2537 2524
+ 17 2526
= 2538 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2534 2547
imp 2548 89
imp 2549 89
imp 2518 2550
imp 2551 89
imp 2507 2552
imp 2492 2553
imp 2476 2554
imp 2461 2555
imp 2446 2556
all 2557
all 2558
all 2559
all 2560
all 2561
+ 884 1
v n13
s 2564
* 2565 127
s 2566
= 2563 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 607
= 142 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
* 2565 5
s 2581
= 2441 2582
imp 2583 89
all 2584
imp 2585 89
* 1 2582
+ 2587 321
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2586 2593
imp 2594 89
imp 2595 89
imp 2580 2596
imp 2597 89
imp 2598 89
imp 2562 2599
imp 2600 89
imp 2601 89
imp 2440 2602
imp 2603 89
imp 2604 89
imp 2428 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
= 2441 2080
imp 2625 89
all 2626
imp 2627 89
= 184 2523
imp 2629 89
all 2630
imp 2631 89
= 7 2523
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2632 2637
imp 2638 89
v n20
* 2640 5
+ 2522 2641
* 2640 1
+ 127 2643
= 2642 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
+ 2537 2641
+ 17 2643
= 2652 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2651 2661
imp 2662 89
imp 2663 89
imp 2639 2664
imp 2665 89
imp 2507 2666
imp 2492 2667
imp 2476 2668
imp 2461 2669
imp 2628 2670
all 2671
all 2672
all 2673
all 2674
all 2675
* 1960 127
s 2677
= 2563 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 607
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
* 1960 5
s 2692
= 2441 2693
imp 2694 89
all 2695
imp 2696 89
* 1 2693
+ 2698 321
= 17 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2697 2704
imp 2705 89
imp 2706 89
imp 2691 2707
imp 2708 89
imp 2709 89
imp 2676 2710
imp 2711 89
imp 2712 89
imp 2440 2713
imp 2714 89
imp 2715 89
imp 2428 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
= 246 614
imp 2737 89
all 2738
imp 2739 89
= 246 785
imp 2741 89
all 2742
imp 2743 89
= 184 2640
imp 2745 89
all 2746
imp 2747 89
= 7 2640
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2748 2753
imp 2754 89
v n14
* 2178 2756
* 2757 142
+ 2519 2758
v n21
* 2760 5
+ 2759 2761
* 2760 1
+ 127 2763
= 2762 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
* 2756 321
+ 2772 2536
+ 2773 2761
+ 17 2763
= 2774 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2771 2783
imp 2784 89
imp 2785 89
imp 2755 2786
imp 2787 89
imp 2507 2788
imp 2492 2789
imp 2476 2790
imp 2461 2791
imp 2628 2792
all 2793
all 2794
all 2795
all 2796
all 2797
imp 2798 2710
imp 2799 89
imp 2800 89
imp 2440 2801
imp 2802 89
imp 2803 89
imp 2428 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
all 2824
imp 2744 2825
= 246 818
imp 2827 89
all 2828
imp 2829 89
= 184 2760
imp 2831 89
all 2832
imp 2833 89
= 7 2760
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2834 2839
imp 2840 89
v n15
* 2842 321
+ 2843 2758
v n22
* 2845 5
+ 2844 2846
* 2845 1
+ 127 2848
= 2847 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
* 2842 142
+ 2772 2857
+ 2858 2846
+ 17 2848
= 2859 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2856 2868
imp 2869 89
imp 2870 89
imp 2841 2871
imp 2872 89
imp 2507 2873
imp 2492 2874
imp 2476 2875
imp 2461 2876
imp 2628 2877
all 2878
all 2879
all 2880
all 2881
all 2882
imp 2883 2710
imp 2884 89
imp 2885 89
imp 2440 2886
imp 2887 89
imp 2888 89
imp 2428 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
all 2909
imp 2830 2910
all 2911
= 184 2842
imp 2913 89
all 2914
imp 2915 89
= 7 2842
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2916 2921
imp 2922 89
v n16
* 2924 5
+ 2844 2925
* 2924 1
+ 127 2927
= 2926 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
+ 2858 2925
+ 17 2927
= 2936 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2935 2945
imp 2946 89
imp 2947 89
imp 2923 2948
imp 2949 89
imp 2507 2950
imp 2492 2951
imp 2476 2952
imp 2461 2953
imp 2628 2954
all 2955
all 2956
all 2957
all 2958
all 2959
imp 2960 2710
imp 2961 89
imp 2962 89
imp 2440 2963
imp 2964 89
imp 2965 89
imp 2428 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
all 2986
imp 588 2987
all 2988
all 2989
all 2990
= 2441 2756
imp 2992 89
all 2993
imp 2994 89
v n17
= 184 2996
imp 2997 89
all 2998
imp 2999 89
= 7 2996
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 3000 3005
imp 3006 89
* 2996 321
* 2178 2924
* 3009 142
+ 3008 3010
* 2442 5
+ 3011 3012
* 2442 1
+ 127 3014
= 3013 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
* 2924 321
* 2996 142
+ 3023 3024
+ 3025 3012
+ 17 3014
= 3026 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3022 3035
imp 3036 89
imp 3037 89
imp 3007 3038
imp 3039 89
imp 2507 3040
imp 2492 3041
imp 2476 3042
imp 2461 3043
imp 2995 3044
all 3045
all 3046
all 3047
all 3048
all 3049
+ 1962 1
* 2020 127
s 3052
= 3051 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 785
= 142 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
= 1961 2022
imp 3067 89
all 3068
imp 3069 89
+ 2027 614
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
imp 3066 3079
imp 3080 89
imp 3081 89
imp 3050 3082
imp 3083 89
imp 3084 89
imp 2440 3085
imp 3086 89
imp 3087 89
imp 2428 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
= 2563 3053
imp 3103 89
all 3104
imp 3105 89
+ 3058 607
= 142 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
= 2441 2022
imp 3115 89
all 3116
imp 3117 89
+ 2027 321
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 3114 3127
imp 3128 89
imp 3129 89
imp 3050 3130
imp 3131 89
imp 3132 89
imp 2440 3133
imp 3134 89
imp 3135 89
imp 2428 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 1696
imp 3102 3151
all 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
s 2756
= 2441 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 3044
all 3166
all 3167
all 3168
all 3169
all 3170
s 2020
* 3172 127
s 3173
= 2563 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 607
= 142 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
* 3172 5
s 3188
= 2441 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 321
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 89
imp 3187 3203
imp 3204 89
imp 3205 89
imp 3171 3206
imp 3207 89
imp 3208 89
imp 2440 3209
imp 3210 89
imp 3211 89
imp 2428 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 7 785
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 1175 3231
imp 3232 89
* 785 321
* 2178 614
* 3235 142
+ 3234 3236
* 818 5
+ 3237 3238
* 818 1
+ 127 3240
= 3239 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
* 614 321
* 785 142
+ 3249 3250
+ 3251 3238
+ 17 3240
= 3252 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3248 3261
imp 3262 89
imp 3263 89
imp 3233 3264
imp 3265 89
imp 3226 3266
imp 3102 3267
all 3268
all 3269
all 3270
all 3271
all 3272
all 3273
all 3274
all 3275
= 286 607
imp 3277 89
all 3278
imp 3279 89
= 7 607
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 778 3285
imp 3286 89
imp 2980 3287
imp 3280 3288
all 3289
all 3290
all 3291
all 3292
all 3293
all 3294
* 2640 321
* 2178 2523
* 3297 142
+ 3296 3298
+ 3299 2761
= 3300 2764
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
* 2523 321
* 2640 142
+ 3308 3309
+ 3310 2761
= 3311 2775
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3307 3319
imp 3320 89
imp 3321 89
imp 2755 3322
imp 3323 89
imp 2507 3324
imp 2492 3325
imp 2476 3326
imp 2461 3327
imp 2995 3328
all 3329
all 3330
all 3331
all 3332
all 3333
imp 3334 3082
imp 3335 89
imp 3336 89
imp 2440 3337
imp 3338 89
imp 3339 89
imp 2428 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
+ 2996 2756
= 2441 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 3328
all 3360
all 3361
all 3362
all 3363
all 3364
+ 2080 818
s 3366
* 3367 127
s 3368
= 2563 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 607
= 142 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
* 3367 5
s 3383
= 2441 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 321
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
imp 3382 3398
imp 3399 89
imp 3400 89
imp 3365 3401
imp 3402 89
imp 3403 89
imp 2440 3404
imp 3405 89
imp 3406 89
imp 2428 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
* 614 142
* 2178 3422
+ 3234 3423
* 2080 5
+ 3424 3425
* 2080 1
+ 127 3427
= 3426 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
+ 3250 3249
+ 3436 3425
+ 17 3427
= 3437 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3435 3446
imp 3447 89
imp 3421 3448
imp 3354 3449
all 3450
all 3451
all 3452
all 3453
all 3454
imp 2980 3455
all 3456
all 3457
all 3458
all 3459
all 3460
all 3461
imp 3462 89
imp 3295 3463
imp 3464 89
imp 3465 89
imp 3276 3466
imp 3467 89
imp 3468 89
imp 3160 3469
imp 3470 89
imp 3471 89
imp 2991 3472
s 2080
= 2441 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 2954
all 3479
all 3480
all 3481
all 3482
all 3483
s 1960
* 3485 127
s 3486
= 2563 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 607
= 142 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
* 3485 5
s 3501
= 2441 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 321
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3515 89
imp 3500 3516
imp 3517 89
imp 3518 89
imp 3484 3519
imp 3520 89
imp 3521 89
imp 2440 3522
imp 3523 89
imp 3524 89
imp 2428 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
= 657 785
imp 3540 89
all 3541
imp 3542 89
= 760 785
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3543 3548
imp 3549 89
* 785 127
* 3235 17
+ 3551 3552
+ 3553 3238
+ 321 3240
= 3554 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
* 614 127
* 785 17
+ 3563 3564
+ 3565 3238
+ 142 3240
= 3566 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3562 3575
imp 3576 89
imp 3577 89
imp 3550 3578
imp 3579 89
imp 3580 89
imp 3150 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3539 3589
all 3590
all 3591
all 3592
all 3593
all 3594
all 3595
imp 3473 89
imp 3597 89
imp 3596 3598
= 2441 0
imp 3600 89
all 3601
imp 3602 89
= 184 2756
imp 3604 89
all 3605
imp 3606 89
= 7 2756
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3607 3612
imp 3613 89
* 2178 2564
* 3615 142
+ 2772 3616
* 2842 5
+ 3617 3618
* 2842 1
+ 127 3620
= 3619 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
* 2564 321
* 2756 142
+ 3629 3630
+ 3631 3618
+ 17 3620
= 3632 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3628 3641
imp 3642 89
imp 3643 89
imp 3614 3644
imp 3645 89
imp 2507 3646
imp 2492 3647
imp 2476 3648
imp 2461 3649
imp 3603 3650
all 3651
all 3652
all 3653
all 3654
all 3655
= 2563 2415
imp 3657 89
all 3658
imp 3659 89
+ 2420 607
= 142 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
= 2441 288
imp 3669 89
all 3670
imp 3671 89
+ 293 321
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3680 89
imp 3668 3681
imp 3682 89
imp 3683 89
imp 3656 3684
imp 3685 89
imp 3686 89
imp 2440 3687
imp 3688 89
imp 3689 89
imp 2428 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 5 51
imp 3705 207
imp 3706 89
imp 3704 3707
all 3708
all 3709
all 3710
all 3711
all 3712
imp 3599 89
imp 3714 89
imp 3713 3715
imp 3263 3226
imp 3233 3717
imp 3102 3718
all 3719
all 3720
all 3721
all 3722
all 3723
all 3724
all 3725
all 3726
imp 3716 89
imp 3728 89
imp 3727 3729
= 7 2080
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 2084 3735
imp 3736 89
* 2080 321
* 2178 2012
* 3739 142
+ 3738 3740
* 2564 5
+ 3741 3742
* 2564 1
+ 127 3744
= 3743 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
* 2012 321
* 2080 142
+ 3753 3754
+ 3755 3742
+ 17 3744
= 3756 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3752 3765
imp 3766 89
imp 3767 89
imp 3737 3768
imp 3769 89
imp 2507 3770
imp 2492 3771
imp 2476 3772
imp 2461 3773
imp 3603 3774
all 3775
all 3776
all 3777
all 3778
all 3779
imp 2440 89
imp 2428 3781
imp 3782 89
imp 3783 89
imp 3780 3784
imp 3785 89
imp 3786 89
imp 2440 3787
imp 3788 89
imp 3789 89
imp 2428 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
all 3804
all 3805
all 3806
imp 3730 89
imp 3808 89
imp 3807 3809
mp 3808 1919 1919
intro 3811
intro 3812
mp 3810 1919 3813
intro 3814
dne 3815
mp 3728 1919 1919
intro 3817
intro 3818
mp 3730 3816 3819
intro 3820
dne 3821
mp 3714 1919 1919
intro 3823
intro 3824
mp 3716 3822 3825
intro 3826
dne 3827
mp 3597 1919 1919
intro 3829
intro 3830
mp 3599 3828 3831
intro 3832
dne 3833
mp 2991 1919 1919
intro 3835
intro 3836
mp 3473 3834 3837
intro 3838
dne 3839
spec 2990 607 3840
spec 2912 0 3841
spec 2826 51 3842
+ 2178 1
= 3844 614
imp 3845 89
all 3846
imp 3847 89
= 3844 5
imp 3849 89
all 3850
imp 3851 89
imp 3852 250
imp 2287 3853
imp 123 250
imp 256 3855
all 3856
spec 140 51 1919
spec 3857 2178 3858
spec 3854 607 3859
+ 51 285
= 3861 2178
spec 2285 285 1919
= 3861 1
+ 51 51
+ 51 3865
= 1 2178
= 2178 1
+ 3865 51
+ 3865 1
+ 51 246
= 3870 3871
+ 51 5
+ 3873 1
+ 51 8
= 3874 3875
all 3876
spec 23 51 1919
spec 3877 51 3878
spec 3872 51 3879
s 3865
= 1 3869
= 3869 1
+ 3865 0
s 3884
= 3885 208
add0 3865
law 3887
refl 3885
law 3889
subst 3886 3884 3865 3888 3890
addS 3865 0
law 3892
subst 3883 3885 3881 3891 3893
refl 3869
law 3895
subst 3882 3869 3881 3894 3896
= 2178 208
= 1 3865
= 3865 1
+ 51 0
s 3901
= 3902 208
add0 51
law 3904
refl 3902
law 3906
subst 3903 3901 51 3905 3907
addS 51 0
law 3909
subst 3900 3902 285 3908 3910
refl 3865
law 3912
subst 3899 3865 285 3911 3913
refl 2178
law 3915
subst 3898 285 3865 3914 3916
subst 3868 3881 3869 3897 3917
subst 3868 3869 3866 3880 3918
subst 3867 2178 3866 3919 3916
= 3861 246
refl 3861
law 3922
subst 3921 285 3865 3914 3923
subst 3864 3866 2178 3920 3924
mp 3862 3863 3925
intro 3926
mp 2287 3860 3927
= 2180 614
imp 3929 89
all 3930
imp 3931 89
= 3844 2179
imp 3933 89
all 3934
imp 3935 89
= 2180 5
imp 3937 89
all 3938
imp 3939 89
imp 3940 3852
imp 3936 3941
= 3844 17
imp 3943 89
all 3944
imp 3945 89
imp 123 3852
imp 3946 3947
all 3948
spec 140 2178 1919
spec 3949 2179 3950
spec 3942 607 3951
spec 117 2178 1919
mp 3936 3952 3953
mp 3932 3954 1919
mp 3848 3928 3955
mp 2740 3843 3956
spec 2736 607 3957
= 321 0
= 607 0
* 1936 5
+ 127 3961
* 1936 1
+ 0 3963
= 3962 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
+ 17 3961
+ 142 3963
= 3972 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3971 3981
imp 3982 89
= 2441 2640
imp 3984 89
all 3985
imp 3986 89
+ 2535 2521
+ 3988 2761
= 3989 2764
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
* 51 142
+ 2535 3997
+ 3998 2761
= 3999 2775
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 3996 4007
imp 4008 89
imp 4009 89
imp 2755 4010
imp 4011 89
imp 2507 4012
imp 2492 4013
imp 2476 4014
imp 2461 4015
imp 3987 4016
all 4017
all 4018
all 4019
all 4020
all 4021
s 2842
* 4023 127
s 4024
= 2563 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 607
= 142 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
* 4023 5
s 4039
= 2441 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 321
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4038 4054
imp 4055 89
imp 4056 89
imp 4022 4057
imp 4058 89
imp 4059 89
imp 2440 4060
imp 4061 89
imp 4062 89
imp 2428 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
+ 3988 2846
= 4083 2849
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
+ 3998 2846
= 4091 2860
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4090 4099
imp 4100 89
imp 4101 89
imp 2841 4102
imp 4103 89
imp 2507 4104
imp 2492 4105
imp 2476 4106
imp 2461 4107
imp 2628 4108
all 4109
all 4110
all 4111
all 4112
all 4113
imp 4114 2710
imp 4115 89
imp 4116 89
imp 2440 4117
imp 4118 89
imp 4119 89
imp 2428 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
= 246 1936
imp 4141 89
all 4142
imp 4143 89
= 184 2845
imp 4145 89
all 4146
imp 4147 89
= 7 2845
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4148 4153
imp 4154 89
+ 2535 2758
v n23
* 4157 5
+ 4156 4158
* 4157 1
+ 127 4160
= 4159 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
+ 2772 3997
+ 4169 4158
+ 17 4160
= 4170 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4168 4179
imp 4180 89
imp 4181 89
imp 4155 4182
imp 4183 89
imp 2507 4184
imp 2492 4185
imp 2476 4186
imp 2461 4187
imp 2628 4188
all 4189
all 4190
all 4191
all 4192
all 4193
imp 4194 2710
imp 4195 89
imp 4196 89
imp 2440 4197
imp 4198 89
imp 4199 89
imp 2428 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
all 4220
imp 4144 4221
= 246 2012
imp 4223 89
all 4224
imp 4225 89
= 184 4157
imp 4227 89
all 4228
imp 4229 89
= 7 4157
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4230 4235
imp 4236 89
v n24
* 4238 5
+ 2844 4239
* 4238 1
+ 127 4241
= 4240 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
+ 2858 4239
+ 17 4241
= 4250 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4249 4259
imp 4260 89
imp 4261 89
imp 4237 4262
imp 4263 89
imp 2507 4264
imp 2492 4265
imp 2476 4266
imp 2461 4267
imp 2628 4268
all 4269
all 4270
all 4271
all 4272
all 4273
imp 4274 2710
imp 4275 89
imp 4276 89
imp 2440 4277
imp 4278 89
imp 4279 89
imp 2428 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
all 4300
imp 4226 4301
all 4302
spec 2990 785 3840
spec 4303 51 4304
spec 4222 51 4305
= 3844 818
imp 4307 89
all 4308
imp 4309 89
spec 3854 785 3859
mp 2287 4311 3927
= 2180 818
imp 4313 89
all 4314
imp 4315 89
spec 3942 785 3951
mp 3936 4317 3953
mp 4316 4318 1919
mp 4310 4312 4319
mp 2830 4306 4320
spec 4140 785 4321
= 614 0
= 785 0
+ 127 3425
+ 51 3427
= 4325 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
+ 17 3425
+ 785 3427
= 4334 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
s 2845
= 2441 4343
imp 4344 89
all 4345
imp 4346 89
+ 3988 4158
= 4348 4161
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
+ 3998 4158
= 4356 4171
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4355 4364
imp 4365 89
imp 4366 89
imp 4155 4367
imp 4368 89
imp 2507 4369
imp 2492 4370
imp 2476 4371
imp 2461 4372
imp 4347 4373
all 4374
all 4375
all 4376
all 4377
all 4378
s 2996
s 4380
* 4381 127
s 4382
= 2563 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 607
= 142 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
* 4381 5
s 4397
= 2441 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 321
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
imp 4411 89
imp 4396 4412
imp 4413 89
imp 4414 89
imp 4379 4415
imp 4416 89
imp 4417 89
imp 2440 4418
imp 4419 89
imp 4420 89
imp 2428 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
+ 3988 4239
= 4441 4242
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
+ 3998 4239
= 4449 4251
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4448 4457
imp 4458 89
imp 4459 89
imp 4237 4460
imp 4461 89
imp 2507 4462
imp 2492 4463
imp 2476 4464
imp 2461 4465
imp 2628 4466
all 4467
all 4468
all 4469
all 4470
all 4471
imp 4472 2710
imp 4473 89
imp 4474 89
imp 2440 4475
imp 4476 89
imp 4477 89
imp 2428 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 246 2080
imp 4499 89
all 4500
imp 4501 89
= 184 4238
imp 4503 89
all 4504
imp 4505 89
= 7 4238
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4506 4511
imp 4512 89
v n25
* 4514 5
+ 4156 4515
* 4514 1
+ 127 4517
= 4516 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
+ 4169 4515
+ 17 4517
= 4526 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4525 4535
imp 4536 89
imp 4537 89
imp 4513 4538
imp 4539 89
imp 2507 4540
imp 2492 4541
imp 2476 4542
imp 2461 4543
imp 2628 4544
all 4545
all 4546
all 4547
all 4548
all 4549
imp 4550 2710
imp 4551 89
imp 4552 89
imp 2440 4553
imp 4554 89
imp 4555 89
imp 2428 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
all 4576
imp 4502 4577
= 246 2564
imp 4579 89
all 4580
imp 4581 89
= 184 4514
imp 4583 89
all 4584
imp 4585 89
= 7 4514
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4586 4591
imp 4592 89
v n26
* 4594 5
+ 2844 4595
* 4594 1
+ 127 4597
= 4596 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
+ 2858 4595
+ 17 4597
= 4606 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4605 4615
imp 4616 89
imp 4617 89
imp 4593 4618
imp 4619 89
imp 2507 4620
imp 2492 4621
imp 2476 4622
imp 2461 4623
imp 2628 4624
all 4625
all 4626
all 4627
all 4628
all 4629
imp 4630 2710
imp 4631 89
imp 4632 89
imp 2440 4633
imp 4634 89
imp 4635 89
imp 2428 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
all 4656
imp 4582 4657
all 4658
spec 2990 1936 3840
spec 4659 51 4660
spec 4578 51 4661
= 3844 2012
imp 4663 89
all 4664
imp 4665 89
spec 3854 1936 3859
mp 2287 4667 3927
= 2180 2012
imp 4669 89
all 4670
imp 4671 89
spec 3942 1936 3951
mp 3936 4673 3953
mp 4672 4674 1919
mp 4666 4668 4675
mp 4226 4662 4676
spec 4498 2088 4677
= 818 0
= 1936 0
+ 127 285
* 2756 5
+ 4681 4682
* 2756 1
+ 0 4684
= 4683 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
* 285 4594
= 2441 4693
imp 4694 89
all 4695
imp 4696 89
+ 1910 2521
+ 4698 4515
= 4699 4518
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
+ 2535 1918
+ 4707 4515
= 4708 4527
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4706 4716
imp 4717 89
imp 4718 89
imp 4513 4719
imp 4720 89
imp 2507 4721
imp 2492 4722
imp 2476 4723
imp 2461 4724
imp 4697 4725
all 4726
all 4727
all 4728
all 4729
all 4730
* 285 2760
s 4732
* 4733 127
s 4734
= 2563 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 607
= 142 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
* 4733 5
s 4749
= 2441 4750
imp 4751 89
all 4752
imp 4753 89
* 1 4750
+ 4755 321
= 17 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
imp 4763 89
imp 4748 4764
imp 4765 89
imp 4766 89
imp 4731 4767
imp 4768 89
imp 4769 89
imp 2440 4770
imp 4771 89
imp 4772 89
imp 2428 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
+ 4698 4595
= 4793 4598
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
+ 4707 4595
= 4801 4607
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4800 4809
imp 4810 89
imp 4811 89
imp 4593 4812
imp 4813 89
imp 2507 4814
imp 2492 4815
imp 2476 4816
imp 2461 4817
imp 2628 4818
all 4819
all 4820
all 4821
all 4822
all 4823
imp 4824 2710
imp 4825 89
imp 4826 89
imp 2440 4827
imp 4828 89
imp 4829 89
imp 2428 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
* 285 2756
= 246 2756
imp 4852 89
all 4853
imp 4854 89
= 184 4594
imp 4856 89
all 4857
imp 4858 89
= 7 4594
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4859 4864
imp 4865 89
+ 1910 2758
v n27
* 4868 5
+ 4867 4869
* 4868 1
+ 127 4871
= 4870 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
+ 2772 1918
+ 4880 4869
+ 17 4871
= 4881 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4879 4890
imp 4891 89
imp 4892 89
imp 4866 4893
imp 4894 89
imp 2507 4895
imp 2492 4896
imp 2476 4897
imp 2461 4898
imp 2628 4899
all 4900
all 4901
all 4902
all 4903
all 4904
imp 4905 2710
imp 4906 89
imp 4907 89
imp 2440 4908
imp 4909 89
imp 4910 89
imp 2428 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
all 4931
imp 4855 4932
= 246 2842
imp 4934 89
all 4935
imp 4936 89
= 184 4868
imp 4938 89
all 4939
imp 4940 89
= 7 4868
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4941 4946
imp 4947 89
v n28
* 4949 5
+ 2844 4950
* 4949 1
+ 127 4952
= 4951 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
+ 2858 4950
+ 17 4952
= 4961 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4960 4970
imp 4971 89
imp 4972 89
imp 4948 4973
imp 4974 89
imp 2507 4975
imp 2492 4976
imp 2476 4977
imp 2461 4978
imp 2628 4979
all 4980
all 4981
all 4982
all 4983
all 4984
imp 4985 2710
imp 4986 89
imp 4987 89
imp 2440 4988
imp 4989 89
imp 4990 89
imp 2428 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
all 5011
imp 4937 5012
all 5013
spec 2990 2080 3840
spec 5014 285 5015
spec 4933 51 5016
= 3844 2564
imp 5018 89
all 5019
imp 5020 89
spec 3854 2080 3859
mp 2287 5022 3927
= 2180 2564
imp 5024 89
all 5025
imp 5026 89
spec 3942 2080 3951
mp 3936 5028 3953
mp 5027 5029 1919
mp 5021 5023 5030
mp 4582 5017 5031
spec 4850 4851 5032
= 2012 0
= 2080 0
* 285 127
+ 5036 285
+ 5037 2925
+ 0 2927
= 5038 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
= 2441 4949
imp 5047 89
all 5048
imp 5049 89
+ 4698 4869
= 5051 4872
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
+ 4707 4869
= 5059 4882
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5058 5067
imp 5068 89
imp 5069 89
imp 4866 5070
imp 5071 89
imp 2507 5072
imp 2492 5073
imp 2476 5074
imp 2461 5075
imp 5050 5076
all 5077
all 5078
all 5079
all 5080
all 5081
s 4157
* 5083 127
s 5084
= 2563 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 607
= 142 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
* 5083 5
s 5099
= 2441 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 321
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
imp 5113 89
imp 5098 5114
imp 5115 89
imp 5116 89
imp 5082 5117
imp 5118 89
imp 5119 89
imp 2440 5120
imp 5121 89
imp 5122 89
imp 2428 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
+ 4698 4950
= 5143 4953
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
+ 4707 4950
= 5151 4962
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5150 5159
imp 5160 89
imp 5161 89
imp 4948 5162
imp 5163 89
imp 2507 5164
imp 2492 5165
imp 2476 5166
imp 2461 5167
imp 2628 5168
all 5169
all 5170
all 5171
all 5172
all 5173
imp 5174 2710
imp 5175 89
imp 5176 89
imp 2440 5177
imp 5178 89
imp 5179 89
imp 2428 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
= 246 2924
imp 5201 89
all 5202
imp 5203 89
= 184 4949
imp 5205 89
all 5206
imp 5207 89
= 7 4949
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5208 5213
imp 5214 89
v n29
* 5216 5
+ 4867 5217
* 5216 1
+ 127 5219
= 5218 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
+ 4880 5217
+ 17 5219
= 5228 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5227 5237
imp 5238 89
imp 5239 89
imp 5215 5240
imp 5241 89
imp 2507 5242
imp 2492 5243
imp 2476 5244
imp 2461 5245
imp 2628 5246
all 5247
all 5248
all 5249
all 5250
all 5251
imp 5252 2710
imp 5253 89
imp 5254 89
imp 2440 5255
imp 5256 89
imp 5257 89
imp 2428 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
all 5278
imp 5204 5279
= 246 2996
imp 5281 89
all 5282
imp 5283 89
= 184 5216
imp 5285 89
all 5286
imp 5287 89
= 7 5216
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5288 5293
imp 5294 89
v n30
* 5296 5
+ 2844 5297
* 5296 1
+ 127 5299
= 5298 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
+ 2858 5297
+ 17 5299
= 5308 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5307 5317
imp 5318 89
imp 5319 89
imp 5295 5320
imp 5321 89
imp 2507 5322
imp 2492 5323
imp 2476 5324
imp 2461 5325
imp 2628 5326
all 5327
all 5328
all 5329
all 5330
all 5331
imp 5332 2710
imp 5333 89
imp 5334 89
imp 2440 5335
imp 5336 89
imp 5337 89
imp 2428 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
all 5358
imp 5284 5359
all 5360
spec 2990 2756 3840
spec 5361 285 5362
spec 5280 51 5363
= 3844 2842
imp 5365 89
all 5366
imp 5367 89
spec 3854 2756 3859
mp 2287 5369 3927
= 2180 2842
imp 5371 89
all 5372
imp 5373 89
spec 3942 2756 3951
mp 3936 5375 3953
mp 5374 5376 1919
mp 5368 5370 5377
mp 4937 5364 5378
spec 5200 2924 5379
= 2564 0
= 2756 0
* 2178 142
+ 1910 5383
+ 5384 4869
= 5385 4872
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
+ 321 1918
+ 5393 4869
= 5394 4882
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5392 5402
imp 5403 89
imp 5404 89
imp 4866 5405
imp 5406 89
imp 2507 5407
imp 2492 5408
imp 2476 5409
imp 2461 5410
imp 5050 5411
all 5412
all 5413
all 5414
all 5415
all 5416
imp 5417 5117
imp 5418 89
imp 5419 89
imp 2440 5420
imp 5421 89
imp 5422 89
imp 2428 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
+ 4023 1
= 5438 2996
imp 5439 89
all 5440
imp 5441 89
+ 2924 3012
+ 0 3014
= 5443 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
+ 2996 2524
= 5452 2539
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
s 2924
+ 5460 1
= 5461 2442
imp 5462 89
all 5463
imp 5464 89
= 2842 1
imp 2515 5466
imp 5465 5467
imp 5459 5468
+ 127 2641
= 5470 2653
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 2636 119
imp 2632 5478
imp 5477 5479
all 5480
spec 1520 2924 1919
spec 5481 2756 5482
spec 5469 0 5483
+ 5036 3012
= 5485 5444
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
+ 5036 3014
= 5443 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
+ 1918 2526
= 5452 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
+ 1918 2524
= 5509 2539
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 5459
imp 5508 5517
+ 2442 2641
= 5519 2644
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
= 5519 2653
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5477 5533
imp 5526 5534
all 5535
+ 142 2761
= 5537 2764
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
+ 127 2761
= 5545 2775
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
= 5537 2775
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5552 5559
imp 5544 5560
all 5561
all 5562
spec 1287 2924 1919
spec 5563 2756 5564
spec 5536 1925 5565
spec 5518 0 5566
= 2523 0
= 17 2179
imp 5568 5569
= 246 2640
imp 5571 89
all 5572
imp 5573 89
= 760 2640
imp 5575 89
all 5576
imp 5577 89
+ 2643 127
= 5579 2179
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
imp 5574 5586
imp 5587 89
imp 5570 5588
imp 5589 89
= 2845 0
+ 435 2760
= 1 5592
imp 5591 5593
= 246 4157
imp 5595 89
all 5596
imp 5597 89
+ 4160 5
* 17 17
+ 5600 2845
= 5599 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 4234 5606
imp 5607 89
imp 5598 5608
imp 5609 89
imp 5594 5610
imp 5611 89
s 396
* 5613 142
s 5614
= 7 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 5
= 321 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
imp 5628 89
imp 5612 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 320 5634
imp 4586 5635
all 5636
all 5637
s 2442
+ 5639 1
= 5640 5100
imp 5641 89
all 5642
imp 5643 89
+ 5105 2442
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5644 5650
imp 5651 89
imp 5652 89
imp 5638 5653
imp 5654 89
imp 5655 89
imp 962 5656
imp 5657 89
imp 5658 89
imp 5590 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 4506 1956
all 5671
all 5672
s 2760
+ 5674 1
* 4343 5
s 5676
= 5675 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 2760
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 89
imp 5673 5691
imp 5692 89
imp 5693 89
imp 301 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 4586 1956
all 5703
all 5704
+ 4343 1
= 5706 5100
imp 5707 89
all 5708
imp 5709 89
+ 5105 2845
= 17 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5710 5716
imp 5717 89
imp 5718 89
imp 5705 5719
imp 5720 89
imp 5721 89
imp 301 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
= 2640 0
imp 5731 5569
= 246 2760
imp 5733 89
all 5734
imp 5735 89
= 760 2760
imp 5737 89
all 5738
imp 5739 89
+ 2763 127
= 5741 2179
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
imp 5736 5748
imp 5749 89
imp 5732 5750
imp 5751 89
= 4157 0
+ 435 2845
= 1 5754
imp 5753 5755
= 246 4238
imp 5757 89
all 5758
imp 5759 89
+ 4241 5
+ 5600 4157
= 5761 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 4510 5767
imp 5768 89
imp 5760 5769
imp 5770 89
imp 5756 5771
imp 5772 89
imp 5773 5629
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 320 5778
imp 4859 5779
all 5780
all 5781
s 2523
+ 5783 1
s 4238
* 5785 5
s 5786
= 5784 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 2523
= 17 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 89
imp 5782 5801
imp 5802 89
imp 5803 89
imp 962 5804
imp 5805 89
imp 5806 89
imp 5752 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
= 2441 5216
imp 5819 89
all 5820
imp 5821 89
+ 5384 4950
= 5823 4953
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
+ 5393 4950
= 5831 4962
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5830 5839
imp 5840 89
imp 5841 89
imp 4948 5842
imp 5843 89
imp 2507 5844
imp 2492 5845
imp 2476 5846
imp 2461 5847
imp 5822 5848
all 5849
all 5850
all 5851
all 5852
all 5853
* 5785 127
s 5855
= 1961 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 614
= 142 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
= 2441 5787
imp 5870 89
all 5871
imp 5872 89
+ 5792 321
= 17 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 89
imp 5869 5882
imp 5883 89
imp 5884 89
imp 5854 5885
imp 5886 89
imp 5887 89
imp 2440 5888
imp 5889 89
imp 5890 89
imp 2428 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 5508
imp 5818 5906
imp 5730 5907
imp 4859 1956
all 5909
all 5910
+ 5083 1
= 5912 5787
imp 5913 89
all 5914
imp 5915 89
+ 5792 4157
= 17 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 89
imp 5911 5925
imp 5926 89
imp 5927 89
imp 301 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
= 2760 0
imp 5937 5569
= 246 2845
imp 5939 89
all 5940
imp 5941 89
= 760 2845
imp 5943 89
all 5944
imp 5945 89
+ 2848 127
= 5947 2179
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5946 5952
imp 5953 89
imp 5942 5954
imp 5955 89
imp 5938 5956
imp 5957 89
= 4238 0
+ 435 4157
= 1 5960
imp 5959 5961
= 246 4514
imp 5963 89
all 5964
imp 5965 89
+ 4517 5
+ 5600 4238
= 5967 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 4590 5973
imp 5974 89
imp 5966 5975
imp 5976 89
imp 5962 5977
imp 5978 89
imp 5979 5629
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 320 5984
imp 4941 5985
all 5986
all 5987
s 2640
+ 5989 1
s 4514
* 5991 5
s 5992
= 5990 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 2640
= 17 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
imp 6006 89
imp 5988 6007
imp 6008 89
imp 6009 89
imp 962 6010
imp 6011 89
imp 6012 89
imp 5958 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 2441 5296
imp 6025 89
all 6026
imp 6027 89
+ 5384 5217
= 6029 5220
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
+ 5393 5217
= 6037 5229
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6036 6045
imp 6046 89
imp 6047 89
imp 5215 6048
imp 6049 89
imp 2507 6050
imp 2492 6051
imp 2476 6052
imp 2461 6053
imp 6028 6054
all 6055
all 6056
all 6057
all 6058
all 6059
* 5991 127
s 6061
= 2563 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 607
= 142 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
= 2441 5993
imp 6076 89
all 6077
imp 6078 89
+ 5998 321
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 89
imp 6075 6088
imp 6089 89
imp 6090 89
imp 6060 6091
imp 6092 89
imp 6093 89
imp 2440 6094
imp 6095 89
imp 6096 89
imp 2428 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
+ 5036 2643
= 5519 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6111 6119
imp 6024 6120
imp 5936 6121
all 6122
imp 4941 1956
all 6124
all 6125
+ 5785 1
= 6127 5993
imp 6128 89
all 6129
imp 6130 89
+ 5998 4238
= 17 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6131 6137
imp 6138 89
imp 6139 89
imp 6126 6140
imp 6141 89
imp 6142 89
imp 301 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 5591 5569
= 760 4157
imp 6153 89
all 6154
imp 6155 89
+ 4160 127
= 6157 2179
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
imp 5598 6164
imp 6165 89
imp 6152 6166
imp 6167 89
= 4514 0
+ 435 4238
= 1 6170
imp 6169 6171
= 246 4594
imp 6173 89
all 6174
imp 6175 89
+ 4597 5
+ 5600 4514
= 6177 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 4863 6183
imp 6184 89
imp 6176 6185
imp 6186 89
imp 6172 6187
imp 6188 89
imp 6189 5629
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 320 6194
imp 5208 6195
all 6196
all 6197
s 4594
* 6199 5
s 6200
= 2563 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 607
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
imp 6214 89
imp 6198 6215
imp 6216 89
imp 6217 89
imp 962 6218
imp 6219 89
imp 6220 89
imp 6168 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
v n31
= 2441 6233
imp 6234 89
all 6235
imp 6236 89
+ 5384 5297
= 6238 5300
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
+ 5393 5297
= 6246 5309
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6245 6254
imp 6255 89
imp 6256 89
imp 5295 6257
imp 6258 89
imp 2507 6259
imp 2492 6260
imp 2476 6261
imp 2461 6262
imp 6237 6263
all 6264
all 6265
all 6266
all 6267
all 6268
* 6199 127
s 6270
= 2563 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 607
= 142 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
= 2441 6201
imp 6285 89
all 6286
imp 6287 89
+ 6206 321
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 6284 6297
imp 6298 89
imp 6299 89
imp 6269 6300
imp 6301 89
imp 6302 89
imp 2440 6303
imp 6304 89
imp 6305 89
imp 2428 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
+ 5036 2763
= 5537 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6320 6328
imp 6232 6329
imp 6151 6330
all 6331
all 6332
imp 5208 1956
all 6334
all 6335
imp 6336 6215
imp 6337 89
imp 6338 89
imp 301 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 5753 5569
= 760 4238
imp 6349 89
all 6350
imp 6351 89
+ 4241 127
= 6353 2179
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6352 6358
imp 6359 89
imp 5760 6360
imp 6361 89
imp 6348 6362
imp 6363 89
= 4594 0
+ 435 4514
= 1 6366
imp 6365 6367
= 246 4868
imp 6369 89
all 6370
imp 6371 89
+ 4871 5
+ 5600 4594
= 6373 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 4945 6379
imp 6380 89
imp 6372 6381
imp 6382 89
imp 6368 6383
imp 6384 89
imp 6385 5629
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 320 6390
imp 5288 6391
all 6392
all 6393
s 4868
* 6395 5
s 6396
= 2563 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 607
= 17 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
imp 6410 89
imp 6394 6411
imp 6412 89
imp 6413 89
imp 962 6414
imp 6415 89
imp 6416 89
imp 6364 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
= 2441 2564
imp 6429 89
all 6430
imp 6431 89
= 184 5296
imp 6433 89
all 6434
imp 6435 89
= 7 5296
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6436 6441
imp 6442 89
* 6233 5
+ 5384 6444
* 6233 1
+ 127 6446
= 6445 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
+ 5393 6444
+ 17 6446
= 6455 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6454 6464
imp 6465 89
imp 6466 89
imp 6443 6467
imp 6468 89
imp 2507 6469
imp 2492 6470
imp 2476 6471
imp 2461 6472
imp 6432 6473
all 6474
all 6475
all 6476
all 6477
all 6478
* 1962 127
s 6480
= 2563 6481
imp 6482 89
all 6483
imp 6484 89
* 1 6481
+ 6486 607
= 142 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6485 6492
imp 6493 89
= 2441 1964
imp 6495 89
all 6496
imp 6497 89
+ 1969 321
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 6506 89
imp 6494 6507
imp 6508 89
imp 6509 89
imp 6479 6510
imp 6511 89
imp 6512 89
imp 2440 6513
imp 6514 89
imp 6515 89
imp 2428 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
+ 142 2846
+ 5036 2848
= 6531 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6530 6539
imp 6428 6540
imp 6347 6541
all 6542
all 6543
all 6544
= 184 818
imp 6546 89
all 6547
imp 6548 89
imp 6549 1956
all 6550
all 6551
= 2563 2693
imp 6553 89
all 6554
imp 6555 89
+ 2698 607
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
imp 6552 6565
imp 6566 89
imp 6567 89
imp 301 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 5959 5569
= 760 4514
imp 6578 89
all 6579
imp 6580 89
+ 4517 127
= 6582 2179
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
imp 5966 6589
imp 6590 89
imp 6577 6591
imp 6592 89
= 4868 0
+ 435 4594
= 1 6595
imp 6594 6596
= 246 4949
imp 6598 89
all 6599
imp 6600 89
+ 4952 5
+ 5600 4868
= 6602 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 5212 6608
imp 6609 89
imp 6601 6610
imp 6611 89
imp 6597 6612
imp 6613 89
imp 6614 5629
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 320 6619
imp 1940 6620
all 6621
all 6622
= 2563 1964
imp 6624 89
all 6625
imp 6626 89
+ 1969 607
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
imp 6635 89
imp 6623 6636
imp 6637 89
imp 6638 89
imp 962 6639
imp 6640 89
imp 6641 89
imp 6593 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
= 184 6233
imp 6654 89
all 6655
imp 6656 89
= 7 6233
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6657 6662
imp 6663 89
v n32
* 6665 5
+ 5384 6666
* 6665 1
+ 127 6668
= 6667 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
+ 5393 6666
+ 17 6668
= 6677 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6676 6686
imp 6687 89
imp 6688 89
imp 6664 6689
imp 6690 89
imp 2507 6691
imp 2492 6692
imp 2476 6693
imp 2461 6694
imp 6432 6695
all 6696
all 6697
all 6698
all 6699
all 6700
imp 6701 6510
imp 6702 89
imp 6703 89
imp 2440 6704
imp 6705 89
imp 6706 89
imp 2428 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
+ 142 4158
+ 5036 4160
= 6722 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6721 6730
imp 6653 6731
imp 6576 6732
all 6733
all 6734
all 6735
all 6736
= 286 2996
imp 6738 89
all 6739
imp 6740 89
+ 285 2842
= 6742 2924
imp 6741 6743
+ 2996 1
= 6745 285
imp 6746 89
all 6747
imp 6748 89
= 2842 0
imp 6749 6750
imp 6751 89
imp 6744 6752
imp 6753 89
* 2996 1
= 6755 2996
imp 6756 89
all 6757
imp 6758 89
= 286 2442
imp 6760 89
all 6761
imp 6762 89
= 3014 2442
imp 6764 89
all 6765
imp 6766 89
imp 6763 6738
+ 2442 1
= 6769 285
imp 6770 89
all 6771
imp 6772 89
imp 6773 206
imp 6774 89
imp 6768 6775
imp 6776 89
imp 6169 5569
= 760 4594
imp 6779 89
all 6780
imp 6781 89
+ 4597 127
= 6783 2179
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6176 6790
imp 6791 89
imp 6778 6792
imp 6793 89
= 4949 0
+ 435 2012
= 1 6796
imp 6795 6797
= 246 5216
imp 6799 89
all 6800
imp 6801 89
+ 5219 5
+ 5600 2080
= 6803 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 5292 6809
imp 6810 89
imp 6802 6811
imp 6812 89
imp 6798 6813
imp 6814 89
imp 6815 5629
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 320 6820
imp 1940 6821
all 6822
all 6823
imp 6824 6636
imp 6825 89
imp 6826 89
imp 962 6827
imp 6828 89
imp 6829 89
imp 6794 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
= 184 6665
imp 6842 89
all 6843
imp 6844 89
= 7 6665
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6845 6850
imp 6851 89
v n33
* 6853 5
+ 5384 6854
* 6853 1
+ 127 6856
= 6855 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
+ 5393 6854
+ 17 6856
= 6865 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6864 6874
imp 6875 89
imp 6876 89
imp 6852 6877
imp 6878 89
imp 2507 6879
imp 2492 6880
imp 2476 6881
imp 2461 6882
imp 6432 6883
all 6884
all 6885
all 6886
all 6887
all 6888
imp 6889 6510
imp 6890 89
imp 6891 89
imp 2440 6892
imp 6893 89
imp 6894 89
imp 2428 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
+ 142 4239
+ 5036 4241
= 6910 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6909 6918
imp 6841 6919
imp 6576 6920
all 6921
all 6922
all 6923
all 6924
all 6925
imp 6777 6926
imp 6763 6927
imp 6767 6928
imp 6763 6929
= 286 2523
imp 6931 89
all 6932
imp 6933 89
= 2526 17
imp 6935 89
all 6936
imp 6937 89
= 286 17
imp 6939 89
all 6940
imp 6941 89
= 286 5
imp 6942 6943
= 25 285
imp 6945 89
all 6946
imp 6947 89
imp 6948 206
imp 6949 89
imp 6944 6950
imp 6951 89
imp 4679 5569
= 760 1936
imp 6954 89
all 6955
imp 6956 89
+ 3963 127
= 6958 2179
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6957 6963
imp 6964 89
imp 4144 6965
imp 6966 89
imp 6953 6967
imp 6968 89
imp 5035 6797
= 7 2564
imp 6971 89
all 6972
imp 6973 89
+ 3744 5
= 6975 6804
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 4582 6982
imp 6983 89
imp 6970 6984
imp 6985 89
imp 6986 5629
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 320 6991
imp 1940 6992
all 6993
all 6994
imp 6995 6636
imp 6996 89
imp 6997 89
imp 962 6998
imp 6999 89
imp 7000 89
imp 6969 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
= 184 6853
imp 7013 89
all 7014
imp 7015 89
= 7 6853
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7016 7021
imp 7022 89
v n34
* 7024 5
+ 5384 7025
* 7024 1
+ 127 7027
= 7026 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
+ 5393 7025
+ 17 7027
= 7036 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7035 7045
imp 7046 89
imp 7047 89
imp 7023 7048
imp 7049 89
imp 2507 7050
imp 2492 7051
imp 2476 7052
imp 2461 7053
imp 6432 7054
all 7055
all 7056
all 7057
all 7058
all 7059
imp 7060 6510
imp 7061 89
imp 7062 89
imp 2440 7063
imp 7064 89
imp 7065 89
imp 2428 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
+ 142 4515
+ 5036 4517
= 7081 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7080 7089
imp 7012 7090
imp 6576 7091
all 7092
all 7093
all 7094
all 7095
all 7096
imp 6952 7097
imp 6942 7098
imp 6938 7099
imp 6934 7100
all 7101
+ 5384 3012
= 7103 3015
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
+ 5393 3012
= 7111 3027
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7110 7119
imp 7120 89
imp 7121 89
imp 3007 7122
imp 7123 89
imp 2507 7124
imp 2492 7125
imp 2476 7126
imp 2461 7127
imp 6432 7128
all 7129
all 7130
all 7131
all 7132
all 7133
imp 7134 6510
imp 7135 89
imp 7136 89
imp 2440 7137
imp 7138 89
imp 7139 89
imp 2428 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
+ 142 3238
+ 5036 3240
= 7155 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7154 7163
imp 7012 7164
imp 6576 7165
all 7166
all 7167
all 7168
all 7169
all 7170
imp 6952 7171
imp 6942 7172
imp 362 7173
imp 1891 7174
all 7175
all 7176
* 321 321
+ 7178 1320
* 142 142
* 2178 7180
+ 51 7181
+ 7182 1322
= 7179 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
+ 7178 7181
+ 7191 1320
+ 127 1322
= 7192 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
* 321 142
* 142 321
+ 7201 7202
+ 7203 1320
= 7204 1332
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7200 7212
imp 7213 89
+ 5037 1320
* 1910 1910
+ 7216 1322
= 7215 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7214 7224
imp 7190 7225
all 7226
all 7227
all 7228
all 7229
all 7230
all 7177
imp 7232 89
imp 7231 7233
= 1258 142
imp 7235 89
all 7236
imp 7237 89
= 286 142
imp 7239 89
all 7240
imp 7241 89
+ 285 17
= 7243 127
imp 7242 7244
= 143 285
imp 7246 89
all 7247
imp 7248 89
imp 7249 1546
imp 7250 89
imp 7245 7251
imp 7252 89
+ 435 17
= 1 7254
imp 1730 7255
+ 1370 5
+ 5600 127
= 7257 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 1645 7263
imp 7264 89
imp 455 7265
imp 7266 89
imp 7256 7267
imp 7268 89
+ 17 285
+ 7270 1320
* 127 127
+ 7272 1322
= 7271 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7269 7280
imp 7253 7281
imp 7242 7282
imp 7238 7283
all 7284
all 7285
all 7286
all 7287
all 7288
imp 7234 89
imp 7290 89
imp 7289 7291
imp 3960 5569
= 760 614
imp 7294 89
all 7295
imp 7296 89
* 614 1
+ 7298 127
= 7299 2179
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
imp 2740 7306
imp 7307 89
imp 7293 7308
imp 7309 89
= 184 1960
imp 7311 89
all 7312
imp 7313 89
+ 435 785
= 1 7315
imp 4679 7316
= 7 1936
imp 7318 89
all 7319
imp 7320 89
+ 3963 5
+ 5600 818
= 7322 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
imp 4144 7330
imp 7331 89
imp 7317 7332
imp 7333 89
imp 7334 5629
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 320 7339
imp 7314 7340
all 7341
all 7342
* 2477 5
s 7344
= 657 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 142
= 17 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
imp 7358 89
imp 7343 7359
imp 7360 89
imp 7361 89
imp 962 7362
imp 7363 89
imp 7364 89
imp 7310 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 4323 5569
+ 2393 127
= 7378 2179
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 3547 7383
imp 7384 89
imp 2744 7385
imp 7386 89
imp 7377 7387
imp 7388 89
+ 435 818
= 1 7390
imp 4680 7391
= 7 2012
imp 7393 89
all 7394
imp 7395 89
* 2012 1
+ 7397 5
+ 5600 1936
= 7398 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7396 7404
imp 7405 89
imp 4226 7406
imp 7407 89
imp 7392 7408
imp 7409 89
imp 7410 5629
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 320 7415
imp 1175 7416
all 7417
all 7418
imp 7419 1194
imp 7420 89
imp 7421 89
imp 962 7422
imp 7423 89
imp 7424 89
imp 7389 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
* 1 1
+ 7437 127
= 5 7438
imp 2390 7439
+ 1258 17
+ 435 142
= 7441 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 606 7447
imp 7448 89
imp 1236 7449
imp 7450 89
imp 7440 7451
imp 7452 89
imp 7453 89
imp 7436 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7376 7459
all 7460
all 7461
all 7462
all 7463
imp 7292 89
imp 7465 89
imp 7464 7466
imp 3959 5569
= 246 607
imp 7469 89
all 7470
imp 7471 89
= 760 607
imp 7473 89
all 7474
imp 7475 89
+ 1322 127
= 7477 2179
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
imp 7472 7484
imp 7485 89
imp 7468 7486
imp 7487 89
+ 435 614
= 1 7489
imp 4324 7490
= 7 818
imp 7492 89
all 7493
imp 7494 89
+ 3240 5
+ 5600 785
= 7496 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
imp 2830 7504
imp 7505 89
imp 7491 7506
imp 7507 89
imp 7508 5629
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 320 7513
imp 305 7514
all 7515
all 7516
imp 7517 2068
imp 7518 89
imp 7519 89
imp 962 7520
imp 7521 89
imp 7522 89
imp 7488 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
= 1 2179
imp 1546 7535
= 1549 2179
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 518 7541
imp 7542 89
imp 588 7543
imp 7544 89
imp 7536 7545
imp 7546 89
imp 7534 7547
all 7548
all 7549
all 7550
imp 7467 89
imp 7552 89
imp 7551 7553
mp 7552 1919 1919
intro 7555
intro 7556
mp 7554 1919 7557
intro 7558
dne 7559
mp 7465 1919 1919
intro 7561
intro 7562
mp 7467 7560 7563
intro 7564
dne 7565
mp 7290 1919 1919
intro 7567
intro 7568
mp 7292 7566 7569
intro 7570
dne 7571
mp 7232 1919 1919
intro 7573
intro 7574
mp 7234 7572 7575
intro 7576
dne 7577
spec 7177 2924 7578
spec 7102 2924 7579
spec 6930 2842 7580
= 2180 2996
imp 7582 89
all 7583
imp 7584 89
= 286 2179
imp 7586 89
all 7587
imp 7588 89
imp 6943 89
all 7590
imp 7591 89
imp 3940 7592
imp 7589 7593
imp 123 7592
imp 6942 7595
all 7596
spec 140 285 1919
spec 7597 2179 7598
spec 7594 2924 7599
= 286 6
imp 7601 89
all 7602
imp 7603 89
imp 250 7604
spec 190 51 1919
spec 7605 2178 7606
mp 2287 7607 3927
mp 7589 7600 7608
mp 7585 7609 1919
mp 6741 7581 7610
spec 92 2924 1919
mp 6759 7611 7612
mp 6741 7613 7610
mp 6754 7614 1919
spec 6737 2523 7615
spec 6545 2442 7616
spec 6333 2756 7617
spec 6123 5 7618
spec 5908 1 7619
mp 5702 7620 1919
mp 5670 7621 1919
mp 5437 7622 1919
mp 5500 5567 7623
* 285 17
= 6755 7625
imp 7626 89
all 7627
imp 7628 89
= 3014 5
imp 7630 89
all 7631
imp 7632 89
+ 17 2524
+ 0 2526
= 7634 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7633 7642
spec 1478 2924 1919
spec 7643 1925 7644
imp 7629 89
* 7625 7625
= 6755 7647
imp 7648 89
all 7649
imp 7650 89
imp 7646 7629
imp 7651 7652
imp 7652 7651
imp 7654 89
imp 7653 7655
= 59 2442
imp 7657 89
all 7658
imp 7659 89
= 1 2996
imp 1892 7661
imp 7660 7662
all 7663
imp 7664 89
imp 6741 7665
imp 7666 89
= 59 2523
imp 7668 89
all 7669
imp 7670 89
= 1 2442
imp 1892 7672
imp 7671 7673
all 7674
imp 7675 89
imp 6763 7676
imp 7677 89
* 5036 5
= 3014 7679
imp 7680 89
all 7681
imp 7682 89
= 3014 5036
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7688 7633
imp 7683 7689
imp 7689 7683
imp 7691 89
imp 7690 7692
imp 7693 89
imp 7678 7694
= 59 2640
imp 7696 89
all 7697
imp 7698 89
= 1 2523
imp 1892 7700
imp 7699 7701
all 7702
imp 7703 89
imp 6934 7704
imp 7705 89
= 2526 69
imp 7707 89
all 7708
imp 7709 89
imp 6938 89
= 2526 5
imp 7712 89
all 7713
imp 7714 89
imp 7711 7715
imp 7710 7716
imp 7716 7710
imp 7718 89
imp 7717 7719
imp 7720 89
imp 7706 7721
all 7722
spec 1908 2924 1919
spec 7723 1925 7724
spec 7695 1925 7725
mp 7667 7726 1919
mp 7653 1919 1919
intro 7728
intro 7729
mp 7656 7727 7730
intro 7731
dne 7732
* 5036 5036
+ 7734 3012
= 7735 5444
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7642 7633
* 1925 1925
spec 1470 2924 1919
spec 7743 7744 7745
+ 1910 285
+ 7747 3012
= 7748 5444
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
+ 7747 3014
= 7735 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
* 1918 1918
+ 7764 2524
* 285 607
+ 7766 285
+ 7767 2526
= 7765 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
+ 7767 2524
= 7776 2539
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
= 7765 2539
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7783 7790
imp 7775 7791
+ 7216 2641
= 7793 2644
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
= 7793 2653
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 5477 7807
imp 7800 7808
all 7809
spec 5563 7744 5564
spec 7810 5037 7811
spec 7792 0 7812
+ 7734 3014
= 7748 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
= 7634 7768
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7783 7828
+ 17 2641
= 7830 2644
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 5477 7837
all 7838
spec 1390 2924 1919
spec 7839 5037 7840
spec 7829 7744 7841
* 2178 5600
+ 7272 7843
+ 7844 3012
+ 321 3014
= 7845 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
+ 444 1408
+ 7854 3012
+ 142 3014
= 7855 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7853 7864
imp 7865 89
+ 7272 3012
+ 51 7843
+ 7868 3014
= 7867 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
+ 7180 2524
* 2178 7272
+ 51 7878
+ 7879 2526
= 7877 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
+ 7180 7878
+ 7888 2524
+ 607 2526
= 7889 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
* 127 142
+ 1677 7898
+ 7899 2524
= 7900 2539
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7897 7908
imp 7909 89
+ 7764 2526
= 7776 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7910 7918
imp 7887 7919
+ 7178 2641
+ 7182 2643
= 7921 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
+ 7191 2641
= 7930 2644
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
+ 7203 2641
= 7938 2653
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7937 7946
imp 7947 89
+ 5037 2641
+ 7216 2643
= 7949 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7948 7957
imp 7929 7958
all 7959
* 607 607
+ 7961 2761
+ 7182 2763
= 7962 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
+ 7961 7181
+ 7971 2761
= 7972 2764
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
* 607 142
* 142 607
+ 7980 7981
+ 7982 2761
= 7983 2775
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7979 7991
imp 7992 89
+ 5037 2761
* 7766 7766
+ 7995 2763
= 7994 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 7993 8003
imp 7970 8004
all 8005
all 8006
+ 7178 2846
+ 7182 2848
= 8008 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
+ 7191 2846
= 8017 2849
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
+ 7203 2846
= 8025 2860
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8024 8033
imp 8034 89
+ 5037 2846
+ 7216 2848
= 8036 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8035 8044
imp 8016 8045
all 8046
all 8047
all 8048
mp 7231 1919 1919
intro 8050
intro 8051
mp 7234 7572 8052
intro 8053
dne 8054
spec 7230 2924 8055
spec 8049 5 8056
spec 8007 1 8057
spec 7960 127 8058
spec 7920 17 8059
+ 7868 2526
= 7877 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 5905 8068
+ 7272 2641
+ 7868 2643
= 8070 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 6111 8078
all 8079
imp 2628 6263
all 8081
all 8082
all 8083
all 8084
all 8085
imp 8086 2710
imp 8087 89
imp 8088 89
imp 2440 8089
imp 8090 89
imp 8091 89
imp 2428 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
+ 7272 2761
+ 7868 2763
= 8107 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8106 8115
all 8116
all 8117
= 184 2564
imp 8119 89
all 8120
imp 8121 89
imp 6974 89
imp 8122 8123
imp 8124 89
+ 5384 4682
+ 127 4684
= 8126 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
+ 5393 4682
+ 17 4684
= 8135 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8134 8144
imp 8145 89
imp 8146 89
imp 8125 8147
imp 8148 89
imp 2507 8149
imp 2492 8150
imp 2476 8151
imp 2461 8152
imp 2628 8153
all 8154
all 8155
all 8156
all 8157
all 8158
imp 8159 2710
imp 8160 89
imp 8161 89
imp 2440 8162
imp 8163 89
imp 8164 89
imp 2428 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
+ 7272 1256
+ 7868 1258
= 8180 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8179 8188
all 8189
all 8190
all 8191
all 8192
= 184 2924
imp 8194 89
all 8195
imp 8196 89
= 7 2924
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8197 8202
imp 8203 89
* 2996 5
+ 5384 8205
+ 127 6755
= 8206 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
+ 5393 8205
+ 17 6755
= 8215 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8214 8224
imp 8225 89
imp 8226 89
imp 8204 8227
imp 8228 89
imp 2507 8229
imp 2492 8230
imp 2476 8231
imp 2461 8232
imp 2995 8233
all 8234
all 8235
all 8236
all 8237
all 8238
imp 8239 3082
imp 8240 89
imp 8241 89
imp 2440 8242
imp 8243 89
imp 8244 89
imp 2428 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
+ 2756 2842
= 2441 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 8233
all 8265
all 8266
all 8267
all 8268
all 8269
+ 818 1936
s 8271
* 8272 127
s 8273
= 3051 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 785
= 142 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
* 8272 5
s 8288
= 1961 8289
imp 8290 89
all 8291
imp 8292 89
* 1 8289
+ 8294 614
= 17 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8293 8300
imp 8301 89
imp 8302 89
imp 8287 8303
imp 8304 89
imp 8305 89
imp 8270 8306
imp 8307 89
imp 8308 89
imp 2440 8309
imp 8310 89
imp 8311 89
imp 2428 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
= 2441 2842
imp 8327 89
all 8328
imp 8329 89
imp 8330 8233
all 8331
all 8332
all 8333
all 8334
all 8335
* 2088 127
s 8337
= 2563 8338
imp 8339 89
all 8340
imp 8341 89
* 1 8338
+ 8343 607
= 142 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8342 8349
imp 8350 89
= 2441 2090
imp 8352 89
all 8353
imp 8354 89
+ 2095 321
= 17 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8355 8361
imp 8362 89
imp 8363 89
imp 8351 8364
imp 8365 89
imp 8366 89
imp 8336 8367
imp 8368 89
imp 8369 89
imp 2440 8370
imp 8371 89
imp 8372 89
imp 2428 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 3707
imp 8326 8388
imp 8259 8389
all 8390
all 8391
all 8392
all 8393
all 8394
imp 6942 8395
all 8396
all 8397
= 286 614
imp 8399 89
all 8400
imp 8401 89
= 286 8338
imp 8403 89
all 8404
imp 8405 89
+ 8343 51
= 142 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8406 8412
imp 8413 89
= 246 2090
imp 8415 89
all 8416
imp 8417 89
+ 2095 0
= 17 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8418 8424
imp 8425 89
imp 8426 89
imp 8414 8427
imp 8428 89
imp 8429 89
imp 8336 8430
imp 8431 89
imp 8432 89
imp 2440 8433
imp 8434 89
imp 8435 89
imp 2428 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
= 2563 8274
imp 8451 89
all 8452
imp 8453 89
+ 8279 607
= 142 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
= 2441 8289
imp 8463 89
all 8464
imp 8465 89
+ 8294 321
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8466 8472
imp 8473 89
imp 8474 89
imp 8462 8475
imp 8476 89
imp 8477 89
imp 8270 8478
imp 8479 89
imp 8480 89
imp 2440 8481
imp 8482 89
imp 8483 89
imp 2428 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 1696
imp 8259 8499
imp 8450 8500
imp 8402 8501
all 8502
all 8503
all 8504
all 8505
all 8506
all 8507
all 8508
imp 8509 89
imp 8398 8510
imp 8511 89
imp 8512 89
imp 8193 8513
+ 5384 2524
= 8515 2527
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
+ 5393 2524
= 8523 2539
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8522 8531
imp 8532 89
imp 8533 89
imp 2518 8534
imp 8535 89
imp 2507 8536
imp 2492 8537
imp 2476 8538
imp 2461 8539
imp 2995 8540
all 8541
all 8542
all 8543
all 8544
all 8545
imp 8546 3082
imp 8547 89
imp 8548 89
imp 2440 8549
imp 8550 89
imp 8551 89
imp 2428 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 3359 8540
all 8567
all 8568
all 8569
all 8570
all 8571
imp 8572 3401
imp 8573 89
imp 8574 89
imp 2440 8575
imp 8576 89
imp 8577 89
imp 2428 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
+ 3424 3961
+ 127 3963
= 8593 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
+ 3436 3961
+ 17 3963
= 8602 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8601 8611
imp 8612 89
imp 8592 8613
imp 8566 8614
all 8615
all 8616
all 8617
all 8618
all 8619
imp 8179 8620
all 8621
all 8622
all 8623
all 8624
imp 8514 89
imp 8626 89
imp 8625 8627
imp 1645 89
imp 1736 8629
imp 8630 89
imp 8179 8631
imp 7242 8632
all 8633
all 8634
all 8635
all 8636
imp 8628 89
imp 8638 89
imp 8637 8639
mp 8638 1919 1919
intro 8641
intro 8642
mp 8640 1919 8643
intro 8644
dne 8645
mp 8626 1919 1919
intro 8647
intro 8648
mp 8628 8646 8649
intro 8650
dne 8651
mp 8193 1919 1919
intro 8653
intro 8654
mp 8514 8652 8655
intro 8656
dne 8657
spec 8192 2924 8658
spec 8118 2442 8659
spec 8080 5 8660
spec 8069 1 8661
mp 5437 8662 1919
mp 7876 8060 8663
+ 4949 4949
= 2441 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 5076
all 8670
all 8671
all 8672
all 8673
all 8674
+ 4157 4157
s 8676
* 8677 127
s 8678
= 3051 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 785
= 142 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
* 8677 5
s 8693
= 1961 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 614
= 17 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 89
imp 8692 8708
imp 8709 89
imp 8710 89
imp 8675 8711
imp 8712 89
imp 8713 89
imp 2440 8714
imp 8715 89
imp 8716 89
imp 2428 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 5822 5168
all 8732
all 8733
all 8734
all 8735
all 8736
= 2563 5787
imp 8738 89
all 8739
imp 8740 89
+ 5792 607
= 17 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8741 8747
imp 8748 89
imp 8749 89
imp 5869 8750
imp 8751 89
imp 8752 89
imp 8737 8753
imp 8754 89
imp 8755 89
imp 2440 8756
imp 8757 89
imp 8758 89
imp 2428 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
+ 5216 5216
= 2441 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 5168
all 8779
all 8780
all 8781
all 8782
all 8783
+ 2020 1
+ 4238 4238
s 8786
* 8787 127
s 8788
= 8785 8789
imp 8790 89
all 8791
imp 8792 89
* 1 8789
+ 8794 818
= 142 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8793 8800
imp 8801 89
* 8787 5
s 8803
= 2441 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 321
= 17 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
imp 8817 89
imp 8802 8818
imp 8819 89
imp 8820 89
imp 8784 8821
imp 8822 89
imp 8823 89
imp 2440 8824
imp 8825 89
imp 8826 89
imp 2428 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 7910
imp 8773 8842
+ 4698 5217
= 8844 5220
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
+ 4707 5217
= 8852 5229
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8851 8860
imp 8861 89
imp 8862 89
imp 5215 8863
imp 8864 89
imp 2507 8865
imp 2492 8866
imp 2476 8867
imp 2461 8868
imp 6028 8869
all 8870
all 8871
all 8872
all 8873
all 8874
= 3051 6062
imp 8876 89
all 8877
imp 8878 89
+ 6067 785
= 142 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 8879 8885
imp 8886 89
= 1961 5993
imp 8888 89
all 8889
imp 8890 89
+ 5998 614
= 17 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
imp 8899 89
imp 8887 8900
imp 8901 89
imp 8902 89
imp 8875 8903
imp 8904 89
imp 8905 89
imp 2440 8906
imp 8907 89
imp 8908 89
imp 2428 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
+ 5296 5296
= 2441 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 8869
all 8929
all 8930
all 8931
all 8932
all 8933
+ 4514 4514
s 8935
* 8936 127
s 8937
= 2563 8938
imp 8939 89
all 8940
imp 8941 89
* 1 8938
+ 8943 607
= 142 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8942 8949
imp 8950 89
* 8936 5
s 8952
= 2441 8953
imp 8954 89
all 8955
imp 8956 89
* 1 8953
+ 8958 321
= 17 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8957 8964
imp 8965 89
imp 8966 89
imp 8951 8967
imp 8968 89
imp 8969 89
imp 8934 8970
imp 8971 89
imp 8972 89
imp 2440 8973
imp 8974 89
imp 8975 89
imp 2428 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 7948
imp 8923 8991
all 8992
+ 4698 5297
= 8994 5300
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
+ 4707 5297
= 9002 5309
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9001 9010
imp 9011 89
imp 9012 89
imp 5295 9013
imp 9014 89
imp 2507 9015
imp 2492 9016
imp 2476 9017
imp 2461 9018
imp 6237 9019
all 9020
all 9021
all 9022
all 9023
all 9024
= 8785 6271
imp 9026 89
all 9027
imp 9028 89
+ 6276 818
= 142 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9029 9035
imp 9036 89
= 1961 6201
imp 9038 89
all 9039
imp 9040 89
+ 6206 614
= 17 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9041 9047
imp 9048 89
imp 9049 89
imp 9037 9050
imp 9051 89
imp 9052 89
imp 9025 9053
imp 9054 89
imp 9055 89
imp 2440 9056
imp 9057 89
imp 9058 89
imp 2428 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
+ 6233 6233
= 2441 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 9019
all 9079
all 9080
all 9081
all 9082
all 9083
+ 4594 4594
s 9085
* 9086 127
s 9087
= 2563 9088
imp 9089 89
all 9090
imp 9091 89
* 1 9088
+ 9093 607
= 142 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9092 9099
imp 9100 89
* 9086 5
s 9102
= 2441 9103
imp 9104 89
all 9105
imp 9106 89
* 1 9103
+ 9108 321
= 17 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9107 9114
imp 9115 89
imp 9116 89
imp 9101 9117
imp 9118 89
imp 9119 89
imp 9084 9120
imp 9121 89
imp 9122 89
imp 2440 9123
imp 9124 89
imp 9125 89
imp 2428 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
* 2178 7201
+ 7961 9141
+ 9142 2761
= 9143 2764
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
* 321 607
+ 7980 9151
+ 9152 2761
= 9153 2775
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9150 9161
imp 9162 89
imp 9140 9163
imp 9073 9164
all 9165
all 9166
= 2441 6665
imp 9168 89
all 9169
imp 9170 89
+ 4698 6444
= 9172 6447
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
+ 4707 6444
= 9180 6456
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9179 9188
imp 9189 89
imp 9190 89
imp 6443 9191
imp 9192 89
imp 2507 9193
imp 2492 9194
imp 2476 9195
imp 2461 9196
imp 9171 9197
all 9198
all 9199
all 9200
all 9201
all 9202
* 6395 127
s 9204
= 3051 9205
imp 9206 89
all 9207
imp 9208 89
* 1 9205
+ 9210 785
= 142 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9209 9216
imp 9217 89
= 1961 6397
imp 9219 89
all 9220
imp 9221 89
+ 6402 614
= 17 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9222 9228
imp 9229 89
imp 9230 89
imp 9218 9231
imp 9232 89
imp 9233 89
imp 9203 9234
imp 9235 89
imp 9236 89
imp 2440 9237
imp 9238 89
imp 9239 89
imp 2428 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
+ 6665 6665
= 2441 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 9197
all 9260
all 9261
all 9262
all 9263
all 9264
+ 4868 4868
s 9266
* 9267 127
s 9268
= 2563 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 607
= 142 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
* 9267 5
s 9283
= 2441 9284
imp 9285 89
all 9286
imp 9287 89
* 1 9284
+ 9289 321
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9288 9295
imp 9296 89
imp 9297 89
imp 9282 9298
imp 9299 89
imp 9300 89
imp 9265 9301
imp 9302 89
imp 9303 89
imp 2440 9304
imp 9305 89
imp 9306 89
imp 2428 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
* 2178 7980
+ 3249 9322
+ 9323 2846
= 9324 2849
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
* 607 321
+ 3422 9332
+ 9333 2846
= 9334 2860
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9331 9342
imp 9343 89
imp 9321 9344
imp 9254 9345
all 9346
all 9347
all 9348
+ 4698 6666
= 9350 6669
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
+ 4707 6666
= 9358 6678
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9357 9366
imp 9367 89
imp 9368 89
imp 6664 9369
imp 9370 89
imp 2507 9371
imp 2492 9372
imp 2476 9373
imp 2461 9374
imp 2995 9375
all 9376
all 9377
all 9378
all 9379
all 9380
imp 9381 3082
imp 9382 89
imp 9383 89
imp 2440 9384
imp 9385 89
imp 9386 89
imp 2428 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
+ 6853 2756
= 2441 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 9375
all 9407
all 9408
all 9409
all 9410
all 9411
+ 4949 818
s 9413
* 9414 127
s 9415
= 2563 9416
imp 9417 89
all 9418
imp 9419 89
* 1 9416
+ 9421 607
= 142 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9420 9427
imp 9428 89
* 9414 5
s 9430
= 2441 9431
imp 9432 89
all 9433
imp 9434 89
* 1 9431
+ 9436 321
= 17 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9435 9442
imp 9443 89
imp 9444 89
imp 9429 9445
imp 9446 89
imp 9447 89
imp 9412 9448
imp 9449 89
imp 9450 89
imp 2440 9451
imp 9452 89
imp 9453 89
imp 2428 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
+ 3424 4158
= 9469 4161
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
+ 3436 4158
= 9477 4171
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9476 9485
imp 9486 89
imp 9468 9487
imp 9401 9488
all 9489
all 9490
all 9491
all 9492
imp 8737 5885
imp 9494 89
imp 9495 89
imp 2440 9496
imp 9497 89
imp 9498 89
imp 2428 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
+ 4698 6854
= 9514 6857
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
+ 4707 6854
= 9522 6866
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9521 9530
imp 9531 89
imp 9532 89
imp 6852 9533
imp 9534 89
imp 2507 9535
imp 2492 9536
imp 2476 9537
imp 2461 9538
imp 2995 9539
all 9540
all 9541
all 9542
all 9543
all 9544
imp 9545 3082
imp 9546 89
imp 9547 89
imp 2440 9548
imp 9549 89
imp 9550 89
imp 2428 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
+ 7024 2756
= 2441 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 9539
all 9571
all 9572
all 9573
all 9574
all 9575
+ 5216 818
s 9577
* 9578 127
s 9579
= 2563 9580
imp 9581 89
all 9582
imp 9583 89
* 1 9580
+ 9585 607
= 142 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 9584 9591
imp 9592 89
* 9578 5
s 9594
= 2441 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 321
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
imp 9608 89
imp 9593 9609
imp 9610 89
imp 9611 89
imp 9576 9612
imp 9613 89
imp 9614 89
imp 2440 9615
imp 9616 89
imp 9617 89
imp 2428 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
* 818 321
+ 9633 3423
+ 9634 4239
= 9635 4242
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
* 818 142
+ 9643 3249
+ 9644 4239
= 9645 4251
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9642 9653
imp 9654 89
imp 9632 9655
imp 9565 9656
all 9657
all 9658
all 9659
all 9660
all 9661
imp 9513 9662
imp 8875 6091
imp 9664 89
imp 9665 89
imp 2440 9666
imp 9667 89
imp 9668 89
imp 2428 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
+ 4698 7025
= 9684 7028
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
+ 4707 7025
= 9692 7037
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 9691 9700
imp 9701 89
imp 9702 89
imp 7023 9703
imp 9704 89
imp 2507 9705
imp 2492 9706
imp 2476 9707
imp 2461 9708
imp 2995 9709
all 9710
all 9711
all 9712
all 9713
all 9714
imp 9715 3082
imp 9716 89
imp 9717 89
imp 2440 9718
imp 9719 89
imp 9720 89
imp 2428 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
v n35
+ 9736 2756
= 2441 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 9709
all 9742
all 9743
all 9744
all 9745
all 9746
+ 5296 818
s 9748
* 9749 127
s 9750
= 2563 9751
imp 9752 89
all 9753
imp 9754 89
* 1 9751
+ 9756 607
= 142 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 9755 9762
imp 9763 89
* 9749 5
s 9765
= 2441 9766
imp 9767 89
all 9768
imp 9769 89
* 1 9766
+ 9771 321
= 17 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9770 9777
imp 9778 89
imp 9779 89
imp 9764 9780
imp 9781 89
imp 9782 89
imp 9747 9783
imp 9784 89
imp 9785 89
imp 2440 9786
imp 9787 89
imp 9788 89
imp 2428 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
+ 3424 4515
= 9804 4518
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
+ 3436 4515
= 9812 4527
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9811 9820
imp 9821 89
imp 9803 9822
imp 9735 9823
all 9824
all 9825
all 9826
all 9827
all 9828
imp 9683 9829
all 9830
imp 2628 9019
all 9832
all 9833
all 9834
all 9835
all 9836
imp 9837 2710
imp 9838 89
imp 9839 89
imp 2440 9840
imp 9841 89
imp 9842 89
imp 2428 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
= 184 7024
imp 9858 89
all 9859
imp 9860 89
= 7 7024
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
imp 9861 9866
imp 9867 89
* 9736 5
+ 4698 9869
* 9736 1
+ 127 9871
= 9870 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
+ 4707 9869
+ 17 9871
= 9880 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 9879 9889
imp 9890 89
imp 9891 89
imp 9868 9892
imp 9893 89
imp 2507 9894
imp 2492 9895
imp 2476 9896
imp 2461 9897
imp 2995 9898
all 9899
all 9900
all 9901
all 9902
all 9903
imp 9904 3082
imp 9905 89
imp 9906 89
imp 2440 9907
imp 9908 89
imp 9909 89
imp 2428 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 3359 9898
all 9925
all 9926
all 9927
all 9928
all 9929
imp 9930 3401
imp 9931 89
imp 9932 89
imp 2440 9933
imp 9934 89
imp 9935 89
imp 2428 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
+ 3424 4595
= 9951 4598
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
+ 3436 4595
= 9959 4607
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9958 9967
imp 9968 89
imp 9950 9969
imp 9924 9970
all 9971
all 9972
all 9973
all 9974
all 9975
imp 9857 9976
all 9977
all 9978
+ 4867 6444
= 9980 6447
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
+ 4880 6444
= 9988 6456
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9987 9996
imp 9997 89
imp 9998 89
imp 6443 9999
imp 10000 89
imp 2507 10001
imp 2492 10002
imp 2476 10003
imp 2461 10004
imp 2628 10005
all 10006
all 10007
all 10008
all 10009
all 10010
imp 10011 2710
imp 10012 89
imp 10013 89
imp 2440 10014
imp 10015 89
imp 10016 89
imp 2428 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
= 184 9736
imp 10032 89
all 10033
imp 10034 89
= 7 9736
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10035 10040
imp 10041 89
+ 1910 3298
v n36
* 10044 5
+ 10043 10045
* 10044 1
+ 127 10047
= 10046 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
+ 3308 1918
+ 10056 10045
+ 17 10047
= 10057 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10055 10066
imp 10067 89
imp 10068 89
imp 10042 10069
imp 10070 89
imp 2507 10071
imp 2492 10072
imp 2476 10073
imp 2461 10074
imp 2995 10075
all 10076
all 10077
all 10078
all 10079
all 10080
imp 10081 3082
imp 10082 89
imp 10083 89
imp 2440 10084
imp 10085 89
imp 10086 89
imp 2428 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 3359 10075
all 10102
all 10103
all 10104
all 10105
all 10106
imp 10107 3401
imp 10108 89
imp 10109 89
imp 2440 10110
imp 10111 89
imp 10112 89
imp 2428 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
+ 3424 4869
= 10128 4872
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
+ 3436 4869
= 10136 4882
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10135 10144
imp 10145 89
imp 10127 10146
imp 10101 10147
all 10148
all 10149
all 10150
all 10151
all 10152
imp 10031 10153
all 10154
all 10155
all 10156
+ 2844 6666
= 10158 6669
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
+ 2858 6666
= 10166 6678
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10165 10174
imp 10175 89
imp 10176 89
imp 6664 10177
imp 10178 89
imp 2507 10179
imp 2492 10180
imp 2476 10181
imp 2461 10182
imp 2628 10183
all 10184
all 10185
all 10186
all 10187
all 10188
imp 10189 2710
imp 10190 89
imp 10191 89
imp 2440 10192
imp 10193 89
imp 10194 89
imp 2428 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
= 184 10044
imp 10210 89
all 10211
imp 10212 89
= 7 10044
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10213 10218
imp 10219 89
v n37
* 10221 5
+ 3299 10222
* 10221 1
+ 127 10224
= 10223 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
+ 3310 10222
+ 17 10224
= 10233 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10232 10242
imp 10243 89
imp 10244 89
imp 10220 10245
imp 10246 89
imp 2507 10247
imp 2492 10248
imp 2476 10249
imp 2461 10250
imp 2995 10251
all 10252
all 10253
all 10254
all 10255
all 10256
imp 10257 3082
imp 10258 89
imp 10259 89
imp 2440 10260
imp 10261 89
imp 10262 89
imp 2428 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 3359 10251
all 10278
all 10279
all 10280
all 10281
all 10282
imp 10283 3401
imp 10284 89
imp 10285 89
imp 2440 10286
imp 10287 89
imp 10288 89
imp 2428 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
+ 3424 4950
= 10304 4953
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
+ 3436 4950
= 10312 4962
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10311 10320
imp 10321 89
imp 10303 10322
imp 10277 10323
all 10324
all 10325
all 10326
all 10327
all 10328
imp 10209 10329
all 10330
all 10331
all 10332
all 10333
mp 3471 1919 1919
intro 10335
intro 10336
mp 3473 3834 10337
intro 10338
dne 10339
mp 3468 1919 1919
intro 10341
intro 10342
mp 3470 10340 10343
intro 10344
dne 10345
mp 3465 1919 1919
intro 10347
intro 10348
mp 3467 10346 10349
intro 10350
dne 10351
mp 3462 1919 1919
intro 10353
intro 10354
mp 3464 10352 10355
intro 10356
dne 10357
spec 3461 2924 10358
spec 10334 285 10359
spec 10157 51 10360
spec 9979 2442 10361
spec 9831 5 10362
spec 9663 1 10363
mp 5137 10364 1919
spec 9493 2442 10365
spec 9349 5 10366
spec 9167 1 10367
spec 8993 127 10368
spec 8843 17 10369
mp 5137 10370 1919
= 2441 1936
imp 10372 89
all 10373
imp 10374 89
imp 10375 5168
all 10376
all 10377
all 10378
all 10379
all 10380
* 658 127
s 10382
= 8785 10383
imp 10384 89
all 10385
imp 10386 89
* 1 10383
+ 10388 818
= 142 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10387 10394
imp 10395 89
= 3051 1027
imp 10397 89
all 10398
imp 10399 89
+ 1032 785
= 17 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10400 10406
imp 10407 89
imp 10408 89
imp 10396 10409
imp 10410 89
imp 10411 89
imp 10381 10412
imp 10413 89
imp 10414 89
imp 2440 10415
imp 10416 89
imp 10417 89
imp 2428 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
* 285 2442
+ 2442 2442
* 285 2523
= 10435 1
* 3865 2442
* 3865 2523
= 10438 1
* 51 2442
+ 10440 10440
* 51 2523
+ 10442 10442
= 10443 1
+ 2442 10440
+ 2523 10442
+ 2523 1
= 10446 10447
spec 56 2442 1919
refl 10445
law 10450
subst 10448 10440 2442 10449 10451
+ 1 10442
= 10443 10453
refl 10441
law 10455
subst 10454 10440 2442 10449 10456
subst 10444 10445 10434 10452 10457
* 3865 1
+ 55 55
= 10459 10460
* 3873 1
+ 55 59
= 10462 10463
all 10464
spec 80 51 1919
spec 10465 51 10466
spec 10461 2442 10467
subst 10439 10441 10434 10458 10468
* 1 2523
= 10435 10470
refl 10433
law 10472
subst 10471 285 3865 3914 10473
subst 10436 10437 10434 10469 10474
subst 10432 10433 10434 10475 1919
mp 8731 10371 10476
mp 7866 8664 10477
mp 7821 7842 10478
mp 7763 7813 10479
mp 7755 10480 1919
mp 7742 7746 10481
mp 7651 7733 10482
mp 7646 10483 1919
mp 7629 1919 10484
intro 10485
mp 7629 1919 1919
intro 10487
mp 7646 10486 10488
intro 10489
dne 10490
mp 7629 7645 10491
mp 5492 7624 10492
mp 5451 5484 10493
= 2640 208
imp 10495 89
all 10496
spec 251 2523 1919
mp 5574 10498 1919
imp 1006 5985
all 10500
all 10501
imp 10502 1077
imp 10503 89
imp 10504 89
imp 962 10505
imp 10506 89
imp 10507 89
imp 5958 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
= 2442 0
+ 7437 2996
= 2924 10521
imp 10520 10522
= 246 2523
imp 10524 89
all 10525
imp 10526 89
+ 4380 1
= 10528 2523
imp 10529 89
all 10530
imp 10531 89
+ 2526 2996
+ 435 2442
= 10533 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10532 10539
imp 10540 89
imp 10527 10541
imp 10542 89
imp 10523 10543
imp 10544 89
imp 10545 89
imp 10519 10546
imp 10547 89
imp 10548 89
all 10549
imp 888 5779
all 10551
all 10552
= 5784 897
imp 10554 89
all 10555
imp 10556 89
+ 902 2523
= 17 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 10565 89
imp 10553 10566
imp 10567 89
imp 10568 89
imp 962 10569
imp 10570 89
imp 10571 89
imp 5752 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 7314 5985
all 10584
all 10585
imp 10586 7359
imp 10587 89
imp 10588 89
imp 962 10589
imp 10590 89
imp 10591 89
imp 5958 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 1175 6195
all 10604
all 10605
imp 10606 1194
imp 10607 89
imp 10608 89
imp 962 10609
imp 10610 89
imp 10611 89
imp 6168 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
+ 7437 2442
= 5 10624
imp 5568 10625
+ 2643 17
+ 435 2523
= 10627 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 2748 10633
imp 10634 89
imp 5574 10635
imp 10636 89
imp 10626 10637
imp 10638 89
imp 10639 89
imp 10623 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10603 10645
imp 7314 6195
all 10647
all 10648
imp 10649 7359
imp 10650 89
imp 10651 89
imp 962 10652
imp 10653 89
imp 10654 89
imp 6168 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 1175 6391
all 10667
all 10668
imp 10669 1194
imp 10670 89
imp 10671 89
imp 962 10672
imp 10673 89
imp 10674 89
imp 6364 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
+ 7437 2523
= 5 10687
imp 5731 10688
+ 2763 17
+ 435 2640
= 10690 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 2834 10696
imp 10697 89
imp 5736 10698
imp 10699 89
imp 10689 10700
imp 10701 89
imp 10702 89
imp 10686 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10666 10708
all 10709
imp 6365 7316
= 6373 7323
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 4945 10716
imp 10717 89
imp 6372 10718
imp 10719 89
imp 10711 10720
imp 10721 89
imp 10722 5629
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 320 10727
imp 7314 10728
all 10729
all 10730
imp 10731 7359
imp 10732 89
imp 10733 89
imp 962 10734
imp 10735 89
imp 10736 89
imp 6364 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 6594 7391
= 6602 7399
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 5212 10754
imp 10755 89
imp 6601 10756
imp 10757 89
imp 10749 10758
imp 10759 89
imp 10760 5629
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 320 10765
imp 1175 10766
all 10767
all 10768
imp 10769 1194
imp 10770 89
imp 10771 89
imp 962 10772
imp 10773 89
imp 10774 89
imp 6593 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 5937 7439
+ 2848 17
= 10788 7442
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 4148 10793
imp 10794 89
imp 5942 10795
imp 10796 89
imp 10787 10797
imp 10798 89
imp 10799 89
imp 10786 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10748 10805
all 10806
all 10807
mp 7464 1919 1919
intro 10809
intro 10810
mp 7467 7560 10811
intro 10812
dne 10813
spec 7463 2996 10814
spec 10808 2924 10815
spec 10710 1 10816
spec 10646 2842 10817
imp 778 5985
all 10819
all 10820
= 5990 761
imp 10822 89
all 10823
imp 10824 89
+ 766 2640
= 17 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 10825 10831
imp 10832 89
imp 10833 89
imp 10821 10834
imp 10835 89
imp 10836 89
imp 962 10837
imp 10838 89
imp 10839 89
imp 5958 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
subst 10851 2640 208 1919 1919
mp 10583 10818 10852
mp 10545 1919 1919
intro 10854
intro 10855
mp 10547 1919 10856
intro 10857
dne 10858
mp 10542 1919 1919
intro 10860
intro 10861
mp 10544 10859 10862
intro 10863
dne 10864
= 3844 2523
imp 10866 89
all 10867
imp 10868 89
spec 3854 2442 3859
mp 2287 10870 3927
= 2180 2523
imp 10872 89
all 10873
imp 10874 89
spec 3942 2442 3951
mp 3936 10876 3953
mp 10875 10877 1919
mp 10869 10871 10878
mp 10527 10865 10879
mp 10532 1919 1919
intro 10881
intro 10882
mp 10540 10880 10883
intro 10884
dne 10885
mp 10532 1919 10886
intro 10887
gen 10888
mp 10550 10853 10889
intro 10890
dne 10891
mp 5465 1919 10892
intro 10893
gen 10894
mp 10497 10499 10895
intro 10896
dne 10897
mp 5442 10494 10898
= 3844 2996
imp 10900 89
all 10901
imp 10902 89
spec 3854 2924 3859
mp 2287 10904 3927
spec 3942 2924 3951
mp 3936 10906 3953
mp 7585 10907 1919
mp 10903 10905 10908
mp 5284 10899 10909
intro 10910
imp 9513 5905
imp 9683 6111
all 10913
imp 9857 8106
all 10915
all 10916
+ 4698 4682
= 10918 8127
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
+ 4707 4682
= 10926 8136
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10925 10934
imp 10935 89
imp 10936 89
imp 8125 10937
imp 10938 89
imp 2507 10939
imp 2492 10940
imp 2476 10941
imp 2461 10942
imp 2628 10943
all 10944
all 10945
all 10946
all 10947
all 10948
imp 10949 2710
imp 10950 89
imp 10951 89
imp 2440 10952
imp 10953 89
imp 10954 89
imp 2428 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 8179
all 10970
all 10971
all 10972
spec 10973 2924 1919
spec 10917 2442 10974
spec 10914 5 10975
spec 10912 1 10976
mp 5137 10977 1919
mp 5437 10911 10978
mp 5382 1919 10979
intro 10980
gen 10981
mp 5139 1919 10982
intro 10983
dne 10984
mp 5381 1919 10985
intro 10986
gen 10987
mp 5142 5380 10988
intro 10989
dne 10990
intro 10991
+ 321 285
+ 10993 2925
= 10994 5039
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
+ 10993 2927
= 5038 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
+ 1918 285
+ 11010 8205
+ 607 285
+ 11012 6755
= 11011 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
+ 11012 8205
= 11021 8216
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
= 11011 8216
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11028 11035
imp 11020 11036
= 7748 3015
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
+ 127 3012
= 11045 3027
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
= 7748 3027
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11052 11059
imp 11044 11060
all 11061
+ 142 2524
= 11063 2527
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
+ 127 2524
= 11071 2539
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
= 11063 2539
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 11078 11085
imp 11070 11086
all 11087
all 11088
+ 1925 285
spec 1287 2756 1919
spec 11089 11090 11091
spec 11062 4681 11092
spec 11037 0 11093
+ 285 2925
+ 285 2927
= 11095 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
+ 5036 2925
+ 321 2927
= 11104 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
+ 1918 8205
+ 607 6755
= 11113 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
+ 285 8205
= 11122 8216
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
+ 607 17
+ 11130 6755
= 11011 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11129 11138
imp 11121 11139
+ 1910 3012
+ 614 3014
= 11141 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
+ 1910 127
+ 11150 3012
+ 614 17
+ 11152 3014
= 11151 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11052 11160
imp 11149 11161
all 11162
+ 7766 2524
+ 142 2526
= 11164 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
+ 7766 127
+ 11173 2524
+ 148 2526
= 11174 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11078 11182
imp 11172 11183
all 11184
all 11185
+ 321 2641
+ 142 2643
= 11187 11188
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
+ 1340 2641
+ 148 2643
= 11196 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 5477 11204
imp 11195 11205
all 11206
all 11207
all 11208
spec 1355 2756 1919
spec 11209 1925 11210
spec 11186 127 11211
spec 11163 285 11212
spec 11140 285 11213
+ 321 2925
+ 5036 2927
= 11215 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
+ 607 8205
= 11224 8216
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
+ 17 8205
= 11232 11114
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11231 11239
+ 17 3012
= 11241 3015
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11052 11248
all 11249
spec 1390 2756 1919
spec 11250 127 11251
spec 11240 1925 11252
* 2012 285
* 11254 127
+ 11255 2925
= 11256 11216
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
+ 11255 2927
= 11215 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
* 2080 285
* 11272 142
+ 11273 6755
= 11224 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
+ 11273 8205
= 11282 8216
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 11231
imp 11281 11290
+ 614 3012
= 11292 3015
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
= 11292 3027
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11052 11306
imp 11299 11307
all 11308
* 818 285
* 11310 5
spec 11089 127 11091
spec 11309 11311 11312
spec 11291 1925 11313
+ 142 2925
* 11254 17
+ 11316 2927
= 11315 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11271 11325
* 285 4693
= 2441 11327
imp 11328 89
all 11329
imp 11330 89
+ 3988 4515
= 11332 4518
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
+ 3998 4515
= 11340 4527
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11339 11348
imp 11349 89
imp 11350 89
imp 4513 11351
imp 11352 89
imp 2507 11353
imp 2492 11354
imp 2476 11355
imp 2461 11356
imp 11331 11357
all 11358
all 11359
all 11360
all 11361
all 11362
* 285 4732
s 11364
* 11365 127
s 11366
= 3051 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 785
= 142 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
* 11365 5
s 11381
= 1961 11382
imp 11383 89
all 11384
imp 11385 89
* 1 11382
+ 11387 614
= 17 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11386 11393
imp 11394 89
imp 11395 89
imp 11380 11396
imp 11397 89
imp 11398 89
imp 11363 11399
imp 11400 89
imp 11401 89
imp 2440 11402
imp 11403 89
imp 11404 89
imp 2428 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
= 184 4732
imp 11420 89
all 11421
imp 11422 89
imp 11423 1956
all 11424
all 11425
s 11272
+ 11427 1
s 10435
* 11429 5
s 11430
= 11428 11431
imp 11432 89
all 11433
imp 11434 89
* 1 11431
+ 11436 11272
= 17 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11435 11442
imp 11443 89
imp 11444 89
imp 11426 11445
imp 11446 89
imp 11447 89
imp 301 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
* 285 2845
= 184 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 1956
all 11462
all 11463
* 2564 285
s 11465
+ 11466 1
* 285 2640
s 11468
* 11469 5
s 11470
= 11467 11471
imp 11472 89
all 11473
imp 11474 89
* 1 11471
+ 11476 11465
= 17 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11475 11482
imp 11483 89
imp 11484 89
imp 11464 11485
imp 11486 89
imp 11487 89
imp 301 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
* 285 4868
* 285 11497
= 2441 11498
imp 11499 89
all 11500
imp 11501 89
+ 3988 4595
= 11503 4598
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
+ 3998 4595
= 11511 4607
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11510 11519
imp 11520 89
imp 11521 89
imp 4593 11522
imp 11523 89
imp 2507 11524
imp 2492 11525
imp 2476 11526
imp 2461 11527
imp 11502 11528
all 11529
all 11530
all 11531
all 11532
all 11533
* 285 11457
s 11535
* 11536 127
s 11537
= 8785 11538
imp 11539 89
all 11540
imp 11541 89
* 1 11538
+ 11543 818
= 142 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11542 11549
imp 11550 89
* 11536 5
s 11552
= 3051 11553
imp 11554 89
all 11555
imp 11556 89
* 1 11553
+ 11558 785
= 17 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11557 11564
imp 11565 89
imp 11566 89
imp 11551 11567
imp 11568 89
imp 11569 89
imp 11534 11570
imp 11571 89
imp 11572 89
imp 2440 11573
imp 11574 89
imp 11575 89
imp 2428 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
= 2441 11497
imp 11591 89
all 11592
imp 11593 89
imp 11594 4818
all 11595
all 11596
all 11597
all 11598
all 11599
s 11457
* 11601 127
s 11602
= 1961 11603
imp 11604 89
all 11605
imp 11606 89
* 1 11603
+ 11608 614
= 142 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11607 11614
imp 11615 89
* 11601 5
s 11617
= 2441 11618
imp 11619 89
all 11620
imp 11621 89
* 1 11618
+ 11623 321
= 17 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11622 11629
imp 11630 89
imp 11631 89
imp 11616 11632
imp 11633 89
imp 11634 89
imp 11600 11635
imp 11636 89
imp 11637 89
imp 2440 11638
imp 11639 89
imp 11640 89
imp 2428 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
+ 321 8205
* 11272 17
+ 11657 6755
= 11656 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11281 11666
imp 11667 89
imp 11655 11668
imp 11590 11669
imp 11496 11670
* 285 4157
= 184 11672
imp 11673 89
all 11674
imp 11675 89
imp 11676 1956
all 11677
all 11678
* 2756 285
s 11680
+ 11681 1
= 11682 4750
imp 11683 89
all 11684
imp 11685 89
+ 4755 11680
= 17 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 11686 11692
imp 11693 89
imp 11694 89
imp 11679 11695
imp 11696 89
imp 11697 89
imp 301 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
* 285 4949
* 285 11707
= 2441 11708
imp 11709 89
all 11710
imp 11711 89
+ 3988 4869
= 11713 4872
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
+ 3998 4869
= 11721 4882
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11720 11729
imp 11730 89
imp 11731 89
imp 4866 11732
imp 11733 89
imp 2507 11734
imp 2492 11735
imp 2476 11736
imp 2461 11737
imp 11712 11738
all 11739
all 11740
all 11741
all 11742
all 11743
+ 2088 1
* 285 11672
s 11746
* 11747 127
s 11748
= 11745 11749
imp 11750 89
all 11751
imp 11752 89
* 1 11749
+ 11754 1936
= 142 11755
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 11753 11760
imp 11761 89
* 11747 5
s 11763
= 8785 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 818
= 17 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
imp 11777 89
imp 11762 11778
imp 11779 89
imp 11780 89
imp 11744 11781
imp 11782 89
imp 11783 89
imp 2440 11784
imp 11785 89
imp 11786 89
imp 2428 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
= 2441 11707
imp 11802 89
all 11803
imp 11804 89
imp 11805 5076
all 11806
all 11807
all 11808
all 11809
all 11810
s 11672
* 11812 127
s 11813
= 2563 11814
imp 11815 89
all 11816
imp 11817 89
* 1 11814
+ 11819 607
= 142 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11818 11825
imp 11826 89
* 11812 5
s 11828
= 2441 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 321
= 17 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11842 89
imp 11827 11843
imp 11844 89
imp 11845 89
imp 11811 11846
imp 11847 89
imp 11848 89
imp 2440 11849
imp 11850 89
imp 11851 89
imp 2428 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
* 11465 127
+ 11867 3014
= 11292 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
+ 607 3012
* 11465 17
+ 11877 3014
= 11876 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11875 11886
imp 11887 89
imp 11866 11888
imp 11801 11889
imp 11706 11890
all 11891
* 285 4238
= 184 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 1956
all 11898
all 11899
* 2842 285
s 11901
+ 11902 1
= 11903 11618
imp 11904 89
all 11905
imp 11906 89
+ 11623 11901
= 17 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11907 11913
imp 11914 89
imp 11915 89
imp 11900 11916
imp 11917 89
imp 11918 89
imp 301 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
* 285 5216
* 285 11928
= 2441 11929
imp 11930 89
all 11931
imp 11932 89
+ 3988 4950
= 11934 4953
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
+ 3998 4950
= 11942 4962
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11941 11950
imp 11951 89
imp 11952 89
imp 4948 11953
imp 11954 89
imp 2507 11955
imp 2492 11956
imp 2476 11957
imp 2461 11958
imp 11933 11959
all 11960
all 11961
all 11962
all 11963
all 11964
s 2012
+ 11966 1
* 285 11893
s 11968
* 11969 127
s 11970
= 11967 11971
imp 11972 89
all 11973
imp 11974 89
* 1 11971
+ 11976 2012
= 142 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11975 11982
imp 11983 89
* 11969 5
s 11985
= 1961 11986
imp 11987 89
all 11988
imp 11989 89
* 1 11986
+ 11991 614
= 17 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11990 11997
imp 11998 89
imp 11999 89
imp 11984 12000
imp 12001 89
imp 12002 89
imp 11965 12003
imp 12004 89
imp 12005 89
imp 2440 12006
imp 12007 89
imp 12008 89
imp 2428 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
= 2441 11928
imp 12024 89
all 12025
imp 12026 89
imp 12027 5168
all 12028
all 12029
all 12030
all 12031
all 12032
s 11893
* 12034 127
s 12035
= 2563 12036
imp 12037 89
all 12038
imp 12039 89
* 1 12036
+ 12041 607
= 142 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12040 12047
imp 12048 89
* 12034 5
s 12050
= 2441 12051
imp 12052 89
all 12053
imp 12054 89
* 1 12051
+ 12056 321
= 17 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12055 12062
imp 12063 89
imp 12064 89
imp 12049 12065
imp 12066 89
imp 12067 89
imp 12033 12068
imp 12069 89
imp 12070 89
imp 2440 12071
imp 12072 89
imp 12073 89
imp 2428 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
+ 785 2524
* 11680 127
+ 12090 2526
= 12089 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
* 11680 17
+ 12099 2526
= 11063 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 12098 12108
imp 12109 89
imp 12088 12110
imp 12023 12111
imp 11927 12112
all 12113
all 12114
* 285 4514
= 184 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 1956
all 12121
all 12122
* 2924 285
s 12124
+ 12125 1
= 12126 11829
imp 12127 89
all 12128
imp 12129 89
+ 11834 12124
= 17 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12130 12136
imp 12137 89
imp 12138 89
imp 12123 12139
imp 12140 89
imp 12141 89
imp 301 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
* 285 5296
* 285 12151
= 2441 12152
imp 12153 89
all 12154
imp 12155 89
+ 3988 5217
= 12157 5220
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
+ 3998 5217
= 12165 5229
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12164 12173
imp 12174 89
imp 12175 89
imp 5215 12176
imp 12177 89
imp 2507 12178
imp 2492 12179
imp 2476 12180
imp 2461 12181
imp 12156 12182
all 12183
all 12184
all 12185
all 12186
all 12187
* 285 12116
s 12189
* 12190 127
s 12191
= 3051 12192
imp 12193 89
all 12194
imp 12195 89
* 1 12192
+ 12197 785
= 142 12198
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 12196 12203
imp 12204 89
* 12190 5
s 12206
= 1961 12207
imp 12208 89
all 12209
imp 12210 89
* 1 12207
+ 12212 614
= 17 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12211 12218
imp 12219 89
imp 12220 89
imp 12205 12221
imp 12222 89
imp 12223 89
imp 12188 12224
imp 12225 89
imp 12226 89
imp 2440 12227
imp 12228 89
imp 12229 89
imp 2428 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
= 2441 12151
imp 12245 89
all 12246
imp 12247 89
imp 12248 8869
all 12249
all 12250
all 12251
all 12252
all 12253
s 12116
* 12255 127
s 12256
= 2563 12257
imp 12258 89
all 12259
imp 12260 89
* 1 12257
+ 12262 607
= 142 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12261 12268
imp 12269 89
* 12255 5
s 12271
= 2441 12272
imp 12273 89
all 12274
imp 12275 89
* 1 12272
+ 12277 321
= 17 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12276 12283
imp 12284 89
imp 12285 89
imp 12270 12286
imp 12287 89
imp 12288 89
imp 12254 12289
imp 12290 89
imp 12291 89
imp 2440 12292
imp 12293 89
imp 12294 89
imp 2428 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
* 11901 127
+ 12310 2643
= 11187 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
+ 142 2641
* 11901 17
+ 12320 2643
= 12319 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12318 12329
imp 12330 89
imp 12309 12331
imp 12244 12332
imp 12150 12333
all 12334
all 12335
all 12336
= 184 4693
imp 12338 89
all 12339
imp 12340 89
imp 12341 1956
all 12342
all 12343
= 1961 12051
imp 12345 89
all 12346
imp 12347 89
+ 12056 614
= 17 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12356 89
imp 12344 12357
imp 12358 89
imp 12359 89
imp 301 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
* 285 6233
* 285 12369
= 2441 12370
imp 12371 89
all 12372
imp 12373 89
+ 3988 5297
= 12375 5300
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
+ 3998 5297
= 12383 5309
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12382 12391
imp 12392 89
imp 12393 89
imp 5295 12394
imp 12395 89
imp 2507 12396
imp 2492 12397
imp 2476 12398
imp 2461 12399
imp 12374 12400
all 12401
all 12402
all 12403
all 12404
all 12405
s 11327
* 12407 127
s 12408
= 3051 12409
imp 12410 89
all 12411
imp 12412 89
* 1 12409
+ 12414 785
= 142 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12413 12420
imp 12421 89
* 12407 5
s 12423
= 1961 12424
imp 12425 89
all 12426
imp 12427 89
* 1 12424
+ 12429 614
= 17 12430
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
imp 12428 12435
imp 12436 89
imp 12437 89
imp 12422 12438
imp 12439 89
imp 12440 89
imp 12406 12441
imp 12442 89
imp 12443 89
imp 2440 12444
imp 12445 89
imp 12446 89
imp 2428 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
= 2441 12369
imp 12462 89
all 12463
imp 12464 89
imp 12465 9019
all 12466
all 12467
all 12468
all 12469
all 12470
s 4693
* 12472 127
s 12473
= 2563 12474
imp 12475 89
all 12476
imp 12477 89
* 1 12474
+ 12479 607
= 142 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12478 12485
imp 12486 89
* 12472 5
s 12488
= 2441 12489
imp 12490 89
all 12491
imp 12492 89
* 1 12489
+ 12494 321
= 17 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12493 12500
imp 12501 89
imp 12502 89
imp 12487 12503
imp 12504 89
imp 12505 89
imp 12471 12506
imp 12507 89
imp 12508 89
imp 2440 12509
imp 12510 89
imp 12511 89
imp 2428 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
+ 321 2761
* 607 127
+ 12528 2763
= 12527 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
* 607 17
+ 12537 2763
= 5537 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12536 12546
imp 12547 89
imp 12526 12548
imp 12461 12549
imp 12368 12550
all 12551
all 12552
all 12553
all 12554
* 285 2842
= 2441 12556
imp 12557 89
all 12558
imp 12559 89
+ 3988 6444
= 12561 6447
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
+ 3998 6444
= 12569 6456
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12568 12577
imp 12578 89
imp 12579 89
imp 6443 12580
imp 12581 89
imp 2507 12582
imp 2492 12583
imp 2476 12584
imp 2461 12585
imp 12560 12586
all 12587
all 12588
all 12589
all 12590
all 12591
* 285 1936
s 12593
* 12594 127
s 12595
= 3051 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 785
= 142 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
* 12594 5
s 12610
= 1961 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 614
= 17 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
imp 12624 89
imp 12609 12625
imp 12626 89
imp 12627 89
imp 12592 12628
imp 12629 89
imp 12630 89
imp 2440 12631
imp 12632 89
imp 12633 89
imp 2428 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 8330 9197
all 12649
all 12650
all 12651
all 12652
all 12653
imp 12654 8367
imp 12655 89
imp 12656 89
imp 2440 12657
imp 12658 89
imp 12659 89
imp 2428 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
+ 321 2846
+ 12528 2848
= 12675 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
+ 12537 2848
= 6531 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12683 12692
imp 12693 89
imp 12674 12694
imp 12648 12695
imp 1989 12696
all 12697
all 12698
all 12699
all 12700
all 12701
* 285 2924
+ 3988 8205
= 12704 8207
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
+ 3998 8205
= 12712 8216
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12711 12720
imp 12721 89
imp 12722 89
imp 8204 12723
imp 12724 89
imp 2507 12725
imp 2492 12726
imp 2476 12727
imp 2461 12728
imp 12560 12729
all 12730
all 12731
all 12732
all 12733
all 12734
imp 12735 12628
imp 12736 89
imp 12737 89
imp 2440 12738
imp 12739 89
imp 12740 89
imp 2428 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
+ 4698 8205
= 12756 8207
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
+ 4707 8205
= 12764 8216
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12763 12772
imp 12773 89
imp 12774 89
imp 8204 12775
imp 12776 89
imp 2507 12777
imp 2492 12778
imp 2476 12779
imp 2461 12780
imp 8330 12781
all 12782
all 12783
all 12784
all 12785
all 12786
imp 12787 8367
imp 12788 89
imp 12789 89
imp 2440 12790
imp 12791 89
imp 12792 89
imp 2428 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
+ 321 2391
+ 12528 2393
= 12808 12809
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
+ 142 2391
+ 12537 2393
= 12817 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12816 12826
imp 12827 89
imp 12807 12828
imp 12755 12829
imp 1989 12830
all 12831
all 12832
all 12833
all 12834
all 12835
all 12836
imp 250 12837
= 2441 1180
imp 12839 89
all 12840
imp 12841 89
+ 1185 321
= 17 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12842 12848
imp 12849 89
imp 12850 89
imp 2344 12851
imp 12852 89
imp 12853 89
imp 301 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
* 285 2564
s 12863
= 2441 12864
imp 12865 89
all 12866
imp 12867 89
+ 2522 3618
= 12869 3621
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
+ 2537 3618
= 12877 3633
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12876 12885
imp 12886 89
imp 12887 89
imp 3614 12888
imp 12889 89
imp 2507 12890
imp 2492 12891
imp 2476 12892
imp 2461 12893
imp 12868 12894
all 12895
all 12896
all 12897
all 12898
all 12899
* 285 785
s 12901
s 12902
* 12903 127
s 12904
= 2563 12905
imp 12906 89
all 12907
imp 12908 89
* 1 12905
+ 12910 607
= 142 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 12909 12916
imp 12917 89
* 12903 5
s 12919
= 2441 12920
imp 12921 89
all 12922
imp 12923 89
* 1 12920
+ 12925 321
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12924 12931
imp 12932 89
imp 12933 89
imp 12918 12934
imp 12935 89
imp 12936 89
imp 12900 12937
imp 12938 89
imp 12939 89
imp 2440 12940
imp 12941 89
imp 12942 89
imp 2428 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
+ 0 1322
= 1331 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
+ 17 1320
= 12966 1323
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12965 12974
imp 12975 89
imp 12957 12976
imp 12862 12977
imp 1236 12978
all 12979
all 12980
all 12981
all 12982
all 12983
all 12838
imp 12985 89
imp 12984 12986
mp 12985 1919 1919
intro 12988
intro 12989
mp 12987 1919 12990
intro 12991
dne 12992
spec 12838 2756 12993
mp 4937 12994 5378
spec 12702 12703 12995
spec 12555 11310 12996
spec 12337 127 12997
spec 12115 17 12998
spec 11892 5 12999
spec 11671 1 13000
imp 606 1956
all 13002
all 13003
* 396 5
s 13005
= 11467 13006
imp 13007 89
all 13008
imp 13009 89
* 1 13006
+ 13011 11465
= 17 13012
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 13010 13017
imp 13018 89
imp 13019 89
imp 13004 13020
imp 13021 89
imp 13022 89
imp 301 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
* 285 2996
= 1 13032
refl 12703
law 13034
subst 13033 12703 11966 1919 13035
imp 8197 1956
all 13037
all 13038
+ 3474 1
* 3161 5
s 13041
= 13040 13042
imp 13043 89
all 13044
imp 13045 89
* 1 13042
+ 13047 2080
= 17 13048
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13046 13053
imp 13054 89
imp 13055 89
imp 13039 13056
imp 13057 89
imp 13058 89
imp 301 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 3000 1956
all 13068
all 13069
= 760 4040
imp 13071 89
all 13072
imp 13073 89
+ 4045 127
= 17 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13074 13080
imp 13081 89
imp 13082 89
imp 13070 13083
imp 13084 89
imp 13085 89
imp 301 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
= 184 4380
imp 13095 89
all 13096
imp 13097 89
imp 13098 1956
all 13099
all 13100
* 127 285
s 13102
+ 13103 1
s 4023
* 13105 5
s 13106
= 13104 13107
imp 13108 89
all 13109
imp 13110 89
* 1 13107
+ 13112 13102
= 17 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13111 13118
imp 13119 89
imp 13120 89
imp 13101 13121
imp 13122 89
imp 13123 89
imp 301 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13094 13132
imp 888 1956
all 13134
all 13135
= 13104 897
imp 13137 89
all 13138
imp 13139 89
+ 902 13102
= 17 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
imp 13148 89
imp 13136 13149
imp 13150 89
imp 13151 89
imp 301 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 2320 13160
all 13161
spec 925 285 1919
spec 13162 2012 13163
spec 13133 818 13164
mp 13067 13165 1919
subst 13031 11966 12703 13036 13166
mp 11456 13001 13167
imp 10375 11528
all 13169
all 13170
all 13171
all 13172
all 13173
imp 13174 10412
imp 13175 89
imp 13176 89
imp 2440 13177
imp 13178 89
imp 13179 89
imp 2428 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
* 285 12703
= 4023 1
+ 2756 51
+ 2842 51
= 13198 1
* 2179 2924
* 2179 2996
= 13201 1
+ 2924 2924
+ 2924 13203
+ 2924 13204
* 285 13032
= 1 13206
= 13206 1
* 3865 13203
+ 2996 2996
* 3865 13210
= 13211 1
+ 13203 13203
+ 13210 1
+ 2996 6745
= 13214 13215
+ 2442 5
+ 13217 1
+ 2442 8
= 13218 13219
all 13220
spec 23 2924 1919
spec 13221 2924 13222
spec 13216 13203 13223
* 51 13203
+ 13225 13225
* 51 13210
+ 13227 13227
= 13228 1
+ 13203 13225
+ 13210 13227
= 13231 13214
= 13227 1
* 51 2924
+ 13234 13234
* 51 2996
+ 13236 13236
= 13237 1
+ 2924 13234
+ 2996 13236
= 13240 6745
spec 56 2924 1919
refl 13239
law 13243
subst 13241 13234 2924 13242 13244
+ 1 13236
= 13237 13246
refl 13235
law 13248
subst 13247 13234 2924 13242 13249
subst 13238 13239 13203 13245 13250
* 51 6745
+ 13236 55
= 13252 13253
* 51 8
+ 287 55
= 13255 13256
all 13257
spec 74 51 1919
spec 13258 2924 13259
spec 13254 2924 13260
subst 13233 13235 13203 13251 13261
refl 13230
law 13263
subst 13232 13225 13203 13262 13264
+ 1 13227
= 13228 13266
refl 13226
law 13268
subst 13267 13225 13203 13262 13269
subst 13229 13230 13213 13265 13270
spec 10461 13203 10467
subst 13212 13226 13213 13271 13272
subst 13212 13213 13205 13224 13273
* 3865 12703
* 3865 13032
= 13276 10459
= 13032 1
* 3865 2924
* 3865 2996
= 13280 1
spec 10461 2924 10467
subst 13281 13235 13203 13251 13282
* 1 2996
= 13032 13284
subst 13285 285 3865 3914 13035
subst 13278 13279 13203 13283 13286
refl 13275
law 13288
subst 13277 12703 13203 13287 13289
* 1 13032
= 13206 13291
refl 13195
law 13293
subst 13292 285 3865 3914 13294
subst 13208 13275 13209 13290 13295
subst 13208 13209 13205 13274 13296
subst 13207 13195 13205 13297 13294
+ 51 3866
* 13299 2924
* 13299 2996
= 13301 1
* 3866 2924
+ 13234 13303
* 3866 2996
+ 13236 13305
= 13306 1
+ 2924 13303
+ 2996 13305
= 13309 6745
= 13305 1
+ 13234 13279
+ 13236 13280
= 13313 1
+ 2924 13279
+ 2996 13280
= 13316 6745
refl 13315
law 13318
subst 13317 13279 13203 13283 13319
+ 1 13280
= 13313 13321
refl 13312
law 13323
subst 13322 13234 2924 13242 13324
subst 13314 13315 13204 13320 13325
* 3866 1
+ 55 10459
= 13327 13328
spec 10465 3865 10466
spec 13329 2924 13330
subst 13311 13312 13204 13326 13331
refl 13308
law 13333
subst 13310 13303 13204 13332 13334
+ 1 13305
= 13306 13336
refl 13304
law 13338
subst 13337 13234 2924 13242 13339
subst 13307 13308 13205 13335 13340
* 13299 1
+ 55 13327
= 13342 13343
spec 10465 3866 10466
spec 13344 2924 13345
subst 13302 13304 13205 13341 13346
= 13201 13284
= 2179 1
+ 3866 51
= 13350 1
+ 51 3869
= 13352 246
refl 13352
law 13354
subst 13353 3869 3866 3880 13355
+ 3866 1
+ 51 3870
= 13357 13358
spec 3877 3865 3878
spec 13359 51 13360
subst 13351 13352 13299 13356 13361
s 3866
= 1 13350
+ 3866 0
s 13365
= 13366 208
add0 3866
law 13368
refl 13366
law 13370
subst 13367 13365 3866 13369 13371
addS 3866 0
law 13373
subst 13351 13366 13363 13372 13374
refl 13350
law 13376
subst 13364 13350 13363 13375 13377
= 2179 208
refl 2179
law 13380
subst 13379 2178 3866 3919 13381
subst 13349 13363 13350 13378 13382
subst 13349 13350 13299 13362 13383
refl 13200
law 13385
subst 13348 2179 13299 13384 13386
subst 13202 13300 13205 13347 13387
subst 13202 13205 13195 13298 13388
= 2924 1
* 12124 285
* 2996 285
* 13392 285
= 13393 1
= 1 13201
subst 13395 13200 13205 13388 13386
* 13203 3865
* 13210 3865
= 13398 1
* 2924 3865
+ 13400 13400
* 2996 3865
+ 13402 13402
= 13403 1
+ 13203 13400
+ 13210 13402
= 13406 13214
= 13402 1
* 2924 51
+ 13409 13409
* 2996 51
+ 13411 13411
= 13412 1
+ 2924 13409
+ 2996 13411
= 13415 6745
spec 53 2924 1919
refl 13414
law 13418
subst 13416 13409 2924 13417 13419
+ 1 13411
= 13412 13421
refl 13410
law 13423
subst 13422 13409 2924 13417 13424
subst 13413 13414 13203 13420 13425
* 2996 246
+ 13411 6755
= 13427 13428
* 2442 8
+ 3012 3014
= 13430 13431
all 13432
spec 74 2924 1919
spec 13433 51 13434
spec 13429 51 13435
subst 13408 13410 13203 13426 13436
refl 13405
law 13438
subst 13407 13400 13203 13437 13439
+ 1 13402
= 13403 13441
refl 13401
law 13443
subst 13442 13400 13203 13437 13444
subst 13404 13405 13213 13440 13445
* 13210 1
+ 6755 6755
= 13447 13448
* 13217 1
+ 3014 59
= 13450 13451
all 13452
spec 80 2924 1919
spec 13453 2924 13454
spec 13449 3865 13455
subst 13399 13401 13213 13446 13456
subst 13399 13213 13205 13224 13457
* 13203 285
* 13210 285
= 13460 13447
refl 13459
law 13462
subst 13461 285 3865 3914 13463
* 1 285
= 13393 13465
= 13392 1
= 13392 6755
refl 12124
law 13469
subst 13468 285 3865 3914 13470
subst 13467 13400 13203 13437 13471
refl 13391
law 13473
subst 13466 12124 13203 13472 13474
subst 13394 13459 13397 13464 13475
subst 13394 13397 13205 13458 13476
subst 13394 13205 13200 13396 13477
s 4343
= 184 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 1956
all 13484
all 13485
* 2523 285
* 13487 285
s 13488
+ 13489 1
s 5989
s 13491
* 13492 5
s 13493
= 13490 13494
imp 13495 89
all 13496
imp 13497 89
* 1 13494
+ 13499 13488
= 17 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13498 13505
imp 13506 89
imp 13507 89
imp 13486 13508
imp 13509 89
imp 13510 89
imp 301 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
= 5640 13494
imp 13520 89
all 13521
imp 13522 89
+ 13499 2442
= 17 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13523 13529
imp 13530 89
imp 13531 89
imp 13486 13532
imp 13533 89
imp 13534 89
imp 301 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
s 5083
= 184 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 1956
all 13549
all 13550
s 5674
s 13552
* 13553 5
s 13554
= 5784 13555
imp 13556 89
all 13557
imp 13558 89
* 1 13555
+ 13560 2523
= 17 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
imp 13568 89
imp 13551 13569
imp 13570 89
imp 13571 89
imp 301 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
= 760 13555
imp 13581 89
all 13582
imp 13583 89
+ 13560 127
= 17 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13584 13590
imp 13591 89
imp 13592 89
imp 13551 13593
imp 13594 89
imp 13595 89
imp 301 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 13390
imp 13580 13605
s 5785
= 184 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 1956
all 13612
all 13613
s 13479
* 13615 5
s 13616
= 657 13617
imp 13618 89
all 13619
imp 13620 89
* 1 13617
+ 13622 142
= 17 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13621 13628
imp 13629 89
imp 13630 89
imp 13614 13631
imp 13632 89
imp 13633 89
imp 301 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
= 760 13617
imp 13643 89
all 13644
imp 13645 89
+ 13622 127
= 17 13647
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
imp 13646 13652
imp 13653 89
imp 13654 89
imp 13614 13655
imp 13656 89
imp 13657 89
imp 301 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 119
imp 13642 13667
all 13668
imp 2127 1077
imp 13670 89
imp 13671 89
imp 301 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 2138 119
imp 13680 13681
all 13682
all 13683
spec 1093 285 1919
spec 13684 4381 13685
spec 13669 2842 13686
spec 13606 13391 13687
mp 13543 13688 1919
= 184 4343
imp 13690 89
all 13691
imp 13692 89
imp 13693 1956
all 13694
all 13695
s 13487
+ 13697 1
* 13491 5
s 13699
= 13698 13700
imp 13701 89
all 13702
imp 13703 89
* 1 13700
+ 13705 13487
= 17 13706
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13704 13711
imp 13712 89
imp 13713 89
imp 13696 13714
imp 13715 89
imp 13716 89
imp 301 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
= 184 5083
imp 13726 89
all 13727
imp 13728 89
imp 13729 1956
all 13730
all 13731
* 13552 5
s 13733
= 760 13734
imp 13735 89
all 13736
imp 13737 89
* 1 13734
+ 13739 127
= 17 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13738 13745
imp 13746 89
imp 13747 89
imp 13732 13748
imp 13749 89
imp 13750 89
imp 301 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
= 13104 13555
imp 13760 89
all 13761
imp 13762 89
+ 13560 13102
= 17 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13763 13769
imp 13770 89
imp 13771 89
imp 13551 13772
imp 13773 89
imp 13774 89
imp 301 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13759 13783
spec 13162 4380 13163
spec 13784 12124 13785
imp 4148 1956
all 13787
all 13788
* 5989 5
s 13790
= 5784 13791
imp 13792 89
all 13793
imp 13794 89
* 1 13791
+ 13796 2523
= 17 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13795 13802
imp 13803 89
imp 13804 89
imp 13789 13805
imp 13806 89
imp 13807 89
imp 301 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 4230 1956
all 13817
all 13818
* 5674 5
s 13820
= 760 13821
imp 13822 89
all 13823
imp 13824 89
* 1 13821
+ 13826 127
= 17 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13825 13832
imp 13833 89
imp 13834 89
imp 13819 13835
imp 13836 89
imp 13837 89
imp 301 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
= 13104 13734
imp 13847 89
all 13848
imp 13849 89
+ 13739 13102
= 17 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13850 13856
imp 13857 89
imp 13858 89
imp 13732 13859
imp 13860 89
imp 13861 89
imp 301 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13846 13870
spec 13162 2996 13163
spec 13871 2924 13872
mp 13816 13873 1919
mp 13725 13786 13874
mp 13519 13689 13875
subst 13390 13391 13200 13478 13876
subst 13199 2842 13200 13877 1919
subst 13199 13200 13195 13389 13878
+ 51 2756
= 1 13198
+ 2842 1
+ 1 2842
= 13882 13883
spec 15 2756 1919
spec 13884 51 13885
refl 13197
law 13887
subst 13881 13197 13880 13886 13888
+ 2756 0
s 13890
+ 2842 0
s 13892
= 13893 208
add0 2756
law 13895
refl 13891
law 13897
subst 13894 13890 2756 13896 13898
addS 2756 0
law 13900
subst 13199 13891 3161 13899 13901
subst 13881 13197 3161 13902 13888
subst 13196 13197 13880 13886 13903
subst 13196 13880 13197 13889 13904
subst 13196 13197 13195 13879 13905
subst 13194 3161 13195 13906 1919
mp 11419 13168 13907
mp 4787 13908 1919
mp 11271 1919 1919
intro 13910
intro 13911
mp 11326 13909 13912
intro 13913
dne 13914
mp 11271 11314 13915
* 17 285
= 13917 1
+ 5 5
= 1 7625
= 7625 1
* 3865 5
* 3865 17
= 13923 1
+ 287 287
* 51 17
+ 13926 13926
= 13927 1
+ 5 287
+ 17 13926
= 13930 25
spec 56 5 1919
refl 13929
law 13933
subst 13931 287 5 13932 13934
+ 1 13926
= 13927 13936
refl 13925
law 13938
subst 13937 287 5 13932 13939
subst 13928 13929 13919 13935 13940
spec 10461 5 10467
subst 13924 13925 13919 13941 13942
* 1 17
= 7625 13944
refl 1925
law 13946
subst 13945 285 3865 3914 13947
subst 13921 13922 13919 13943 13948
subst 13920 1925 13919 13949 13947
* 5 3865
* 17 3865
= 13952 1
* 5 51
+ 13954 13954
* 17 51
+ 13956 13956
= 13957 1
+ 5 13954
+ 17 13956
= 13960 25
spec 53 5 1919
refl 13959
law 13963
subst 13961 13954 5 13962 13964
+ 1 13956
= 13957 13966
refl 13955
law 13968
subst 13967 13954 5 13962 13969
subst 13958 13959 13919 13965 13970
* 17 246
+ 13956 70
= 13972 13973
* 127 8
+ 163 358
= 13975 13976
all 13977
spec 74 5 1919
spec 13978 51 13979
spec 13974 51 13980
subst 13953 13955 13919 13971 13981
= 13917 70
refl 1941
law 13984
subst 13983 285 3865 3914 13985
subst 13918 13951 13919 13982 13986
subst 13918 13919 1925 13950 13987
* 142 285
+ 13989 6755
= 11232 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
* 5 11310
* 1936 285
* 17 13999
= 14000 1
+ 1095 1095
* 13999 17
= 1 14003
= 14003 1
+ 818 818
* 14006 5
+ 1936 1936
* 14008 17
= 14009 1
+ 3238 3238
* 1936 17
+ 14012 14012
= 14013 1
+ 1095 3238
* 17 1936
+ 14016 14012
+ 14016 1
= 14017 14018
* 1 1936
= 3963 14020
spec 66 818 1919
spec 14021 5 14022
refl 14015
law 14024
subst 14019 3238 1095 14023 14025
+ 1 14012
= 14013 14027
refl 14011
law 14029
subst 14028 3238 1095 14023 14030
subst 14014 14015 14002 14026 14031
* 14008 1
+ 3963 3963
= 14033 14034
+ 2012 5
* 14036 1
+ 7397 59
= 14037 14038
all 14039
spec 80 818 1919
spec 14040 818 14041
spec 14035 5 14042
subst 14010 14011 14002 14032 14043
= 14003 13944
= 13999 1
* 818 3865
* 1936 3865
= 14048 1
* 818 51
+ 14050 14050
* 1936 51
+ 14052 14052
= 14053 1
+ 818 14050
+ 1936 14052
+ 1936 1
= 14056 14057
spec 53 818 1919
refl 14055
law 14060
subst 14058 14050 818 14059 14061
+ 1 14052
= 14053 14063
refl 14051
law 14065
subst 14064 14050 818 14059 14066
subst 14054 14055 14006 14062 14067
* 1936 246
+ 14052 3963
= 14069 14070
* 2012 8
* 2012 5
+ 14073 7397
= 14072 14074
all 14075
spec 74 818 1919
spec 14076 51 14077
spec 14071 51 14078
subst 14049 14051 14006 14068 14079
= 13999 3963
refl 11310
law 14082
subst 14081 285 3865 3914 14083
subst 14046 14047 14006 14080 14084
refl 11311
law 14086
subst 14045 11310 14006 14085 14087
subst 14005 14007 14002 14044 14088
subst 14004 11311 14002 14089 14087
* 5 14006
* 17 14057
+ 14016 70
= 14092 14093
spec 13978 818 13979
spec 14094 818 14095
= 14000 70
refl 13998
law 14098
subst 14097 11310 14006 14085 14099
subst 14001 14091 14002 14096 14100
subst 14001 14002 11311 14090 14101
+ 11254 2925
= 14103 11096
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
+ 127 2925
= 14111 2928
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
+ 142 8205
+ 142 6755
= 14119 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
+ 11272 8205
= 14128 8216
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
* 142 11272
+ 14136 8205
+ 161 6755
= 14137 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14135 14145
imp 14127 14146
+ 321 3012
= 14148 7846
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
+ 1133 3012
* 321 17
+ 14157 3014
= 14156 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 11052 14165
imp 14155 14166
all 14167
+ 607 2524
= 14169 11165
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
+ 12528 2524
+ 161 2526
= 14177 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 11078 14185
imp 14176 14186
all 14187
all 14188
+ 1133 2641
+ 161 2643
= 14190 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 5477 14198
imp 11195 14199
all 14200
all 14201
all 14202
spec 1436 2756 1919
spec 14203 5 14204
spec 14189 5 14205
spec 14168 11310 14206
spec 14147 285 14207
= 11232 8216
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
spec 1366 2756 1919
spec 14215 5 14216
mp 14118 14208 14217
* 285 51
= 14219 1
= 1 285
refl 285
law 14222
subst 14221 285 3865 3914 14223
* 3865 51
= 14225 1
* 51 51
+ 14227 14227
= 14228 1
+ 51 14227
= 14230 246
spec 56 51 1919
refl 14230
law 14233
subst 14231 14227 51 14232 14234
+ 1 14227
= 14228 14236
refl 14228
law 14238
subst 14237 14227 51 14232 14239
subst 14229 14230 3865 14235 14240
spec 10461 51 10467
subst 14226 14228 3865 14241 14242
= 14219 52
refl 14219
law 14245
subst 14244 285 3865 3914 14246
subst 14220 14225 3865 14243 14247
subst 14220 3865 285 14224 14248
+ 14219 6755
= 11232 14250
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
* 285 818
= 12593 1
= 1 13999
subst 14260 11310 14006 14085 14083
* 3865 818
* 3865 1936
= 14263 1
* 51 818
+ 14265 14265
* 51 1936
+ 14267 14267
= 14268 1
+ 818 14265
+ 1936 14267
= 14271 14057
spec 56 818 1919
refl 14270
law 14274
subst 14272 14265 818 14273 14275
+ 1 14267
= 14268 14277
refl 14266
law 14279
subst 14278 14265 818 14273 14280
subst 14269 14270 14006 14276 14281
spec 10461 818 10467
subst 14264 14266 14006 14282 14283
= 12593 14020
refl 14258
law 14286
subst 14285 285 3865 3914 14287
subst 14259 14262 14006 14284 14288
subst 14259 14006 11310 14261 14289
+ 2012 2925
+ 51 2927
= 14291 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
+ 285 6755
= 11122 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
+ 2080 8205
= 14308 8216
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
* 285 2080
+ 14316 8205
+ 7625 6755
= 14317 14318
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14315 14325
imp 14307 14326
+ 285 3012
+ 285 3014
= 14328 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
+ 7625 3014
= 5485 14337
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 11052 14344
imp 14336 14345
all 14346
+ 285 2524
= 14348 11165
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
+ 5036 2524
= 14356 14178
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 11078 14363
imp 14355 14364
all 14365
all 14366
spec 14203 285 14204
spec 14367 285 14368
spec 14347 818 14369
spec 14327 51 14370
spec 14215 285 14216
mp 11103 14371 14372
mp 14299 14373 1919
subst 14257 14258 11310 14290 14374
subst 14135 14219 285 14249 14375
mp 14110 14218 14376
subst 13997 13998 11311 14102 14377
subst 11289 1941 1925 13988 14378
mp 11263 13916 14379
mp 11223 11253 14380
mp 11112 11214 14381
mp 11103 14382 14372
mp 11009 11094 14383
mp 11001 14384 1919
mp 5046 10992 14385
mp 5035 1919 14386
intro 14387
gen 14388
mp 4789 1919 14389
intro 14390
dne 14391
mp 5034 1919 14392
intro 14393
gen 14394
mp 4792 5033 14395
intro 14396
dne 14397
intro 14398
* 2178 1936
+ 51 14400
+ 14401 285
+ 14402 4682
= 14403 4685
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
+ 14402 4684
= 4683 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
+ 142 285
+ 14419 3618
+ 51 3739
+ 14421 285
+ 14422 3620
= 14420 14423
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
+ 14422 3618
= 14431 3633
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
= 14420 3633
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14438 14445
imp 14430 14446
= 10994 2928
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
= 14111 2937
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
= 10994 2937
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14461 14468
imp 14454 14469
all 14470
* 2178 785
+ 51 14472
+ 14473 285
= 14119 8207
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
+ 127 8205
= 14482 8216
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
= 14119 8216
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14489 14496
imp 14481 14497
all 14498
all 14499
+ 5 285
spec 1287 2080 1919
spec 14500 14501 14502
spec 14471 14474 14503
spec 14447 0 14504
+ 285 4682
+ 285 4684
= 14506 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
+ 127 4682
+ 14401 4684
= 14515 14516
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
+ 142 3618
+ 14421 3620
= 14524 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
+ 285 3618
= 14533 3633
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
+ 14421 17
+ 14541 3620
= 14420 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14540 14549
imp 14532 14550
* 2178 2080
+ 51 14552
+ 14553 2927
= 11215 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
+ 1340 2925
+ 14553 17
+ 14563 2927
= 14562 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14461 14571
imp 14561 14572
all 14573
= 11224 14120
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
+ 607 127
+ 14582 8205
+ 148 6755
= 14583 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14489 14591
imp 14581 14592
all 14593
all 14594
= 14148 7856
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
+ 1340 3012
+ 148 3014
= 14603 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 11052 14611
imp 14602 14612
all 14613
all 14614
all 14615
spec 1355 2080 1919
spec 14616 5 14617
spec 14595 14473 14618
spec 14574 285 14619
spec 14551 285 14620
+ 3988 4682
= 14622 14516
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
+ 3988 4684
= 14515 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
* 51 607
* 2520 321
+ 14638 14639
+ 14640 3620
= 14524 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
+ 14640 3618
= 14649 3633
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
= 14524 3633
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14656 14663
imp 14648 14664
= 11215 2928
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
= 11215 2937
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14461 14679
imp 14672 14680
all 14681
* 2520 17
+ 2414 14683
spec 14500 5 14502
spec 14682 14684 14685
spec 14665 14473 14686
= 14622 8127
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
+ 17 3618
= 14695 14641
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14656 14702
+ 17 2925
= 14704 2928
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14461 14711
all 14712
spec 1390 2080 1919
spec 14713 14684 14714
spec 14703 5 14715
+ 3998 4682
= 14717 8136
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14694 14725
imp 14726 89
imp 14727 89
imp 8125 14728
= 2441 2845
imp 14730 89
all 14731
imp 14732 89
imp 14733 4373
all 14734
all 14735
all 14736
all 14737
all 14738
* 4380 127
s 14740
= 3051 14741
imp 14742 89
all 14743
imp 14744 89
* 1 14741
+ 14746 785
= 142 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14745 14752
imp 14753 89
* 4380 5
s 14755
= 1961 14756
imp 14757 89
all 14758
imp 14759 89
* 1 14756
+ 14761 614
= 17 14762
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 14760 14767
imp 14768 89
imp 14769 89
imp 14754 14770
imp 14771 89
imp 14772 89
imp 14739 14773
imp 14774 89
imp 14775 89
imp 2440 14776
imp 14777 89
imp 14778 89
imp 2428 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
= 2441 4157
imp 14794 89
all 14795
imp 14796 89
imp 14797 4466
all 14798
all 14799
all 14800
all 14801
all 14802
* 5639 127
s 14804
= 8785 14805
imp 14806 89
all 14807
imp 14808 89
* 1 14805
+ 14810 818
= 142 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14809 14816
imp 14817 89
* 5639 5
s 14819
= 3051 14820
imp 14821 89
all 14822
imp 14823 89
* 1 14820
+ 14825 785
= 17 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14824 14831
imp 14832 89
imp 14833 89
imp 14818 14834
imp 14835 89
imp 14836 89
imp 14803 14837
imp 14838 89
imp 14839 89
imp 2440 14840
imp 14841 89
imp 14842 89
imp 2428 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
= 2441 5083
imp 14858 89
all 14859
imp 14860 89
imp 14861 4466
all 14862
all 14863
all 14864
all 14865
all 14866
s 5639
* 14868 127
s 14869
= 1961 14870
imp 14871 89
all 14872
imp 14873 89
* 1 14870
+ 14875 614
= 142 14876
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 14874 14881
imp 14882 89
* 14868 5
s 14884
= 2441 14885
imp 14886 89
all 14887
imp 14888 89
* 1 14885
+ 14890 321
= 17 14891
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 14889 14896
imp 14897 89
imp 14898 89
imp 14883 14899
imp 14900 89
imp 14901 89
imp 14867 14902
imp 14903 89
imp 14904 89
imp 2440 14905
imp 14906 89
imp 14907 89
imp 2428 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
= 760 2756
imp 14923 89
all 14924
imp 14925 89
imp 14926 3612
imp 14927 89
+ 142 3620
= 14649 14929
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
+ 14638 2535
+ 14937 3618
= 14938 3633
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14936 14946
imp 14947 89
imp 14948 89
imp 14928 14949
imp 14950 89
imp 14922 14951
imp 14857 14952
= 2441 4238
imp 14954 89
all 14955
imp 14956 89
imp 14957 11357
all 14958
all 14959
all 14960
all 14961
all 14962
* 5783 127
s 14964
= 11745 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 1936
= 142 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
* 5783 5
s 14979
= 8785 14980
imp 14981 89
all 14982
imp 14983 89
* 1 14980
+ 14985 818
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14984 14991
imp 14992 89
imp 14993 89
imp 14978 14994
imp 14995 89
imp 14996 89
imp 14963 14997
imp 14998 89
imp 14999 89
imp 2440 15000
imp 15001 89
imp 15002 89
imp 2428 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
= 2441 5785
imp 15018 89
all 15019
imp 15020 89
imp 15021 11357
all 15022
all 15023
all 15024
all 15025
all 15026
s 5783
* 15028 127
s 15029
= 2563 15030
imp 15031 89
all 15032
imp 15033 89
* 1 15030
+ 15035 607
= 142 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15034 15041
imp 15042 89
* 15028 5
s 15044
= 2441 15045
imp 15046 89
all 15047
imp 15048 89
* 1 15045
+ 15050 321
= 17 15051
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
imp 15049 15056
imp 15057 89
imp 15058 89
imp 15043 15059
imp 15060 89
imp 15061 89
imp 15027 15062
imp 15063 89
imp 15064 89
imp 2440 15065
imp 15066 89
imp 15067 89
imp 2428 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
* 51 614
* 2520 607
+ 15083 15084
+ 15085 2925
= 15086 2928
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
+ 15083 14638
+ 15094 2925
= 15095 2937
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 15093 15103
imp 15104 89
imp 15105 89
imp 2923 15106
imp 15107 89
imp 15082 15108
imp 15017 15109
all 15110
= 2441 4514
imp 15112 89
all 15113
imp 15114 89
imp 15115 11528
all 15116
all 15117
all 15118
all 15119
all 15120
* 5989 127
s 15122
= 11967 15123
imp 15124 89
all 15125
imp 15126 89
* 1 15123
+ 15128 2012
= 142 15129
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 15127 15134
imp 15135 89
= 1961 13791
imp 15137 89
all 15138
imp 15139 89
+ 13796 614
= 17 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15140 15146
imp 15147 89
imp 15148 89
imp 15136 15149
imp 15150 89
imp 15151 89
imp 15121 15152
imp 15153 89
imp 15154 89
imp 2440 15155
imp 15156 89
imp 15157 89
imp 2428 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
= 2441 5991
imp 15173 89
all 15174
imp 15175 89
imp 15176 11528
all 15177
all 15178
all 15179
all 15180
all 15181
* 13491 127
s 15183
= 2563 15184
imp 15185 89
all 15186
imp 15187 89
* 1 15184
+ 15189 607
= 142 15190
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
imp 15188 15195
imp 15196 89
= 2441 13700
imp 15198 89
all 15199
imp 15200 89
+ 13705 321
= 17 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15201 15207
imp 15208 89
imp 15209 89
imp 15197 15210
imp 15211 89
imp 15212 89
imp 15182 15213
imp 15214 89
imp 15215 89
imp 2440 15216
imp 15217 89
imp 15218 89
imp 2428 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
* 51 785
+ 15234 2521
+ 15235 8205
= 15236 8207
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
+ 15234 3997
+ 15244 8205
= 15245 8216
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15243 15253
imp 15254 89
imp 15255 89
imp 8204 15256
imp 15257 89
imp 15233 15258
imp 15172 15259
all 15260
all 15261
= 2441 4594
imp 15263 89
all 15264
imp 15265 89
imp 15266 11738
all 15267
all 15268
all 15269
all 15270
all 15271
* 5674 127
s 15273
= 3051 15274
imp 15275 89
all 15276
imp 15277 89
* 1 15274
+ 15279 785
= 142 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15278 15285
imp 15286 89
= 1961 13821
imp 15288 89
all 15289
imp 15290 89
+ 13826 614
= 17 15292
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 15291 15297
imp 15298 89
imp 15299 89
imp 15287 15300
imp 15301 89
imp 15302 89
imp 15272 15303
imp 15304 89
imp 15305 89
imp 2440 15306
imp 15307 89
imp 15308 89
imp 2428 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
= 2441 6199
imp 15324 89
all 15325
imp 15326 89
imp 15327 11738
all 15328
all 15329
all 15330
all 15331
all 15332
* 13552 127
s 15334
= 2563 15335
imp 15336 89
all 15337
imp 15338 89
* 1 15335
+ 15340 607
= 142 15341
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 15339 15346
imp 15347 89
= 2441 13734
imp 15349 89
all 15350
imp 15351 89
+ 13739 321
= 17 15353
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15352 15358
imp 15359 89
imp 15360 89
imp 15348 15361
imp 15362 89
imp 15363 89
imp 15333 15364
imp 15365 89
imp 15366 89
imp 2440 15367
imp 15368 89
imp 15369 89
imp 2428 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
+ 3988 3012
= 15385 3015
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
+ 3998 3012
= 15393 3027
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
imp 15392 15401
imp 15402 89
imp 15403 89
imp 3007 15404
imp 15405 89
imp 15384 15406
imp 15323 15407
all 15408
all 15409
all 15410
imp 2995 11959
all 15412
all 15413
all 15414
all 15415
all 15416
imp 15417 3082
imp 15418 89
imp 15419 89
imp 2440 15420
imp 15421 89
imp 15422 89
imp 2428 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 3165 11959
all 15438
all 15439
all 15440
all 15441
all 15442
imp 15443 3206
imp 15444 89
imp 15445 89
imp 2440 15446
imp 15447 89
imp 15448 89
imp 2428 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
+ 3988 2524
= 15464 2527
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
+ 3998 2524
= 15472 2539
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
imp 15471 15480
imp 15481 89
imp 15482 89
imp 2518 15483
imp 15484 89
imp 15463 15485
imp 15437 15486
all 15487
all 15488
all 15489
all 15490
+ 2535 3010
+ 15492 5217
= 15493 5220
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
+ 3023 3997
+ 15501 5217
= 15502 5229
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 15500 15510
imp 15511 89
imp 15512 89
imp 5215 15513
imp 15514 89
imp 2507 15515
imp 2492 15516
imp 2476 15517
imp 2461 15518
imp 2995 15519
all 15520
all 15521
all 15522
all 15523
all 15524
imp 15525 3082
imp 15526 89
imp 15527 89
imp 2440 15528
imp 15529 89
imp 15530 89
imp 2428 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 3165 15519
all 15546
all 15547
all 15548
all 15549
all 15550
imp 15551 3206
imp 15552 89
imp 15553 89
imp 2440 15554
imp 15555 89
imp 15556 89
imp 2428 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
+ 2535 3236
+ 15572 2641
= 15573 2644
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
+ 3249 3997
+ 15581 2641
= 15582 2653
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15580 15590
imp 15591 89
imp 15592 89
imp 2639 15593
imp 15594 89
imp 15571 15595
imp 15545 15596
all 15597
all 15598
all 15599
all 15600
all 15601
+ 3011 5297
= 15603 5300
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
+ 3025 5297
= 15611 5309
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 15610 15619
imp 15620 89
imp 15621 89
imp 5295 15622
imp 15623 89
imp 2507 15624
imp 2492 15625
imp 2476 15626
imp 2461 15627
imp 2995 15628
all 15629
all 15630
all 15631
all 15632
all 15633
imp 15634 3082
imp 15635 89
imp 15636 89
imp 2440 15637
imp 15638 89
imp 15639 89
imp 2428 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 3165 15628
all 15655
all 15656
all 15657
all 15658
all 15659
imp 15660 3206
imp 15661 89
imp 15662 89
imp 2440 15663
imp 15664 89
imp 15665 89
imp 2428 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
+ 3237 2761
= 15681 2764
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
+ 3251 2761
= 15689 2775
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 15688 15697
imp 15698 89
imp 15699 89
imp 2755 15700
imp 15701 89
imp 15680 15702
imp 15654 15703
all 15704
all 15705
all 15706
all 15707
all 15708
all 15709
mp 3276 1919 1919
intro 15711
intro 15712
mp 3467 10346 15713
intro 15714
dne 15715
spec 3275 2080 15716
spec 15710 51 15717
spec 15602 51 15718
spec 15491 2080 15719
spec 15411 127 15720
spec 15262 17 15721
spec 15111 5 15722
spec 14953 1 15723
mp 14793 15724 1919
mp 4435 15725 1919
mp 14727 1919 1919
intro 15727
intro 15728
mp 14729 15726 15729
intro 15730
dne 15731
mp 14694 1919 1919
intro 15733
intro 15734
mp 14726 15732 15735
intro 15736
dne 15737
mp 14694 14716 15738
mp 14637 14687 15739
* 2520 785
+ 14227 15741
* 2520 818
+ 14227 15743
= 15744 1
+ 785 785
+ 785 15746
+ 51 15747
* 2178 818
+ 51 15749
= 1 15750
= 15750 246
= 15749 1
* 3866 785
* 3866 818
= 15755 1
* 3865 785
+ 15234 15757
+ 14265 14262
= 15759 1
+ 785 15757
+ 818 14262
+ 818 1
= 15762 15763
= 14262 1
+ 15234 15234
= 14266 1
+ 785 15234
= 14270 15763
spec 56 785 1919
refl 15768
law 15771
subst 15769 15234 785 15770 15772
+ 1 14265
= 14266 15774
refl 15766
law 15776
subst 15775 15234 785 15770 15777
subst 15767 15768 15746 15773 15778
spec 10461 785 10467
subst 15765 15766 15746 15779 15780
refl 15761
law 15782
subst 15764 15757 15746 15781 15783
+ 1 14262
= 15759 15785
refl 15758
law 15787
subst 15786 15234 785 15770 15788
subst 15760 15761 15747 15784 15789
spec 13329 785 13330
subst 15756 15758 15747 15790 15791
* 1 818
= 15749 15793
refl 14472
law 15795
subst 15794 2178 3866 3919 15796
subst 15753 15754 15747 15792 15797
refl 14473
law 15799
subst 15752 14472 15747 15798 15800
subst 15751 14473 15748 15801 15800
+ 51 15741
+ 51 15743
= 15804 246
= 15743 1
= 15743 15793
= 2520 1
* 3866 51
= 15809 1
+ 14227 14225
= 15811 1
+ 51 14225
= 15813 246
refl 15813
law 15815
subst 15814 14225 3865 14243 15816
+ 1 14225
= 15811 15818
refl 15811
law 15820
subst 15819 14227 51 14232 15821
subst 15812 15813 3866 15817 15822
spec 13329 51 13330
subst 15810 15811 3866 15823 15824
= 2520 52
refl 2520
law 15827
subst 15826 2178 3866 3919 15828
subst 15808 15809 3866 15825 15829
refl 15741
law 15831
subst 15807 2520 3866 15830 15832
subst 15806 15754 15747 15792 15833
refl 15803
law 15835
subst 15805 15741 15747 15834 15836
+ 1 15743
= 15744 15838
refl 15742
law 15840
subst 15839 14227 51 14232 15841
subst 15745 15803 15748 15837 15842
subst 15745 15748 14473 15802 15843
* 2520 2012
+ 14227 15845
+ 15846 3620
= 14695 15847
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
refl 14684
law 15855
+ 2521 4682
* 2520 1936
+ 15858 4684
= 15857 15859
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
+ 2535 4682
+ 14227 4684
= 15867 15868
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
+ 14638 3618
+ 14227 3620
= 15876 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
+ 14639 3618
= 15885 3633
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
+ 14227 17
+ 15893 3620
= 14649 15894
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15892 15901
imp 15884 15902
+ 15083 2925
+ 14227 2927
= 15904 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
+ 15083 127
+ 15913 2925
+ 15893 2927
= 15914 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 14461 15922
imp 15912 15923
all 15924
+ 15234 8205
= 15926 14120
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
+ 15234 127
+ 15934 8205
= 15935 14584
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 14489 15942
imp 15933 15943
all 15944
all 15945
spec 14616 2414 14617
spec 15946 14227 15947
spec 15925 14683 15948
spec 15903 15741 15949
+ 321 4682
+ 51 4684
= 15951 15952
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
+ 51 4682
= 15960 15952
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
+ 51 3618
+ 51 3620
= 15968 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
+ 607 3618
= 15977 3633
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
+ 13926 3620
= 15876 15985
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15984 15992
imp 15976 15993
+ 51 2925
= 15995 14292
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
+ 2414 2925
+ 13926 2927
= 16003 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 14461 16011
imp 16002 16012
all 16013
+ 51 8205
= 16015 14120
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
+ 2414 8205
= 16023 14138
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 14489 16030
imp 16022 16031
all 16032
all 16033
+ 161 3014
= 14156 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 11052 16042
imp 14602 16043
all 16044
all 16045
all 16046
spec 1436 2080 1919
spec 16047 51 16048
spec 16034 51 16049
spec 16014 127 16050
spec 15994 51 16051
= 14695 3633
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
spec 1366 2080 1919
spec 16059 51 16060
mp 15967 16052 16061
mp 15959 16062 1919
mp 15875 15950 16063
+ 142 4682
+ 1936 4684
= 16065 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
+ 2520 4682
+ 2520 4684
= 16074 16075
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
+ 2520 3618
+ 2520 3620
= 16083 16084
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
+ 321 3618
= 16092 3633
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
+ 14683 3620
= 15885 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 16099 16107
imp 16091 16108
+ 2520 2925
+ 2520 2927
= 16110 16111
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
* 2520 127
+ 16119 2925
+ 14683 2927
= 16120 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 14461 16128
imp 16118 16129
all 16130
+ 2520 8205
= 16132 14120
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
+ 16119 8205
= 16140 14138
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 14489 16147
imp 16139 16148
all 16149
all 16150
spec 16047 2520 16048
spec 16151 2520 16152
spec 16131 17 16153
spec 16109 785 16154
spec 16059 2520 16060
mp 16082 16155 16156
mp 16073 16157 1919
mp 15866 16064 16158
subst 15854 14684 14684 15856 16159
subst 14656 15742 14473 15844 16160
mp 14629 15740 16161
mp 14523 14621 16162
spec 16059 285 16060
mp 14514 16163 16164
mp 14418 14505 16165
refl 0
law 16167
+ 0 3620
= 14695 16169
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
+ 15750 285
= 1 16177
= 16177 1
+ 14472 2178
+ 15749 2178
= 16181 1
* 2178 1962
* 2178 2020
= 16184 2292
= 2020 1
+ 51 785
= 16187 2080
imp 4582 16188
+ 2564 1
= 16190 51
imp 16191 89
all 16192
imp 16193 89
imp 16194 4324
imp 16195 89
imp 16189 16196
mp 16189 1919 1919
intro 16198
intro 16199
mp 16197 1919 16200
intro 16201
dne 16202
mp 4582 16203 5031
+ 785 51
+ 1 818
= 15763 16206
spec 15 785 1919
spec 16207 51 16208
+ 818 51
= 1 16210
= 16210 1
+ 785 0
s 16213
+ 818 0
s 16215
= 16216 208
add0 785
law 16218
refl 16214
law 16220
subst 16217 16213 785 16219 16221
addS 785 0
law 16223
subst 16212 16214 1962 16222 16224
refl 16205
law 16226
subst 16211 16205 1962 16225 16227
subst 16186 16205 16187 16209 16228
subst 16186 16187 2080 16204 16229
refl 16183
law 16231
subst 16185 1962 2080 16230 16232
+ 51 15748
+ 51 16234
= 1 16184
= 16184 1
* 3866 16187
+ 51 818
* 3866 16239
= 16240 1
+ 51 15746
+ 51 16242
+ 16187 16243
+ 51 14006
+ 51 16245
+ 16239 16246
= 16247 1
+ 785 16243
+ 51 16249
+ 818 16246
+ 51 16251
= 16252 246
= 16251 1
+ 785 16242
+ 51 16255
+ 818 16245
+ 51 16257
= 16258 246
+ 818 246
+ 51 15763
= 16260 16261
+ 1936 8
+ 5 14057
= 16263 16264
all 16265
spec 34 785 1919
spec 16266 51 16267
spec 16262 15746 16268
refl 16256
law 16270
subst 16259 16255 15748 16269 16271
spec 16262 16242 16268
subst 16254 16256 16234 16272 16273
refl 16250
law 16275
subst 16253 16249 16234 16274 16276
+ 16239 1
= 16278 16261
spec 3877 785 3878
spec 16279 16243 16280
subst 16248 16250 16235 16277 16281
* 51 16187
* 3865 16187
+ 16283 16284
* 51 16239
* 3865 16239
+ 16286 16287
= 16288 1
+ 16187 16284
+ 16239 16287
= 16291 16278
= 16287 1
+ 16187 16187
+ 16239 16239
= 16295 1
+ 785 16187
+ 51 16297
+ 818 16239
+ 51 16299
= 16300 246
spec 16262 785 16268
refl 16298
law 16303
subst 16301 16297 16242 16302 16304
spec 16279 16187 16280
subst 16296 16298 16243 16305 16306
+ 16283 16283
+ 16286 16286
= 16309 1
+ 16187 16283
+ 16239 16286
= 16312 16278
= 16286 1
+ 14227 15234
+ 14227 14265
= 16316 1
+ 51 15234
+ 51 14265
= 16319 246
refl 16318
law 16321
subst 16320 15234 785 15770 16322
= 16316 15774
refl 16315
law 16325
subst 16324 14227 51 14232 16326
subst 16317 16318 16187 16323 16327
* 51 246
+ 14227 55
= 16329 16330
spec 13258 51 13259
spec 16331 785 16332
subst 16314 16315 16187 16328 16333
refl 16311
law 16335
subst 16313 16283 16187 16334 16336
+ 1 16286
= 16309 16338
refl 16308
law 16340
subst 16339 16283 16187 16334 16341
subst 16310 16311 16294 16337 16342
spec 10461 16187 10467
subst 16293 16308 16294 16343 16344
subst 16293 16294 16243 16307 16345
refl 16290
law 16347
subst 16292 16284 16243 16346 16348
+ 1 16287
= 16288 16350
refl 16285
law 16352
subst 16351 16283 16187 16334 16353
subst 16289 16290 16244 16349 16354
spec 13329 16187 13330
subst 16241 16285 16244 16355 16356
subst 16241 16244 16235 16282 16357
* 3866 1962
* 3866 2020
= 16360 13327
refl 16359
law 16362
subst 16361 1962 16187 16229 16363
* 1 2020
= 16184 16365
subst 16366 2178 3866 3919 16232
subst 16237 16359 16238 16364 16367
subst 16237 16238 16235 16358 16368
subst 16236 16183 16235 16369 16232
+ 15747 3866
+ 818 14006
+ 16372 3866
= 16373 1
+ 51 16243
+ 785 16375
+ 51 16246
+ 818 16377
= 16378 1
spec 16262 16243 16268
subst 16379 16250 16235 16277 16380
+ 15746 3866
+ 785 16382
+ 14006 3866
+ 818 16384
= 16385 15763
= 16384 1
+ 51 16187
+ 51 16388
+ 785 16389
+ 51 16239
+ 51 16391
+ 818 16392
= 16393 1
+ 785 16388
+ 51 16395
+ 818 16391
+ 51 16397
= 16398 246
= 16397 1
spec 16262 16187 16268
subst 16400 16298 16243 16305 16401
refl 16396
law 16403
subst 16399 16395 16243 16402 16404
spec 16262 16388 16268
subst 16394 16396 16375 16405 16406
+ 785 3866
+ 785 16408
+ 818 3866
+ 818 16410
= 16411 15763
= 16410 1
+ 785 3865
+ 51 16414
+ 818 3865
+ 51 16416
= 16417 246
= 16416 1
+ 51 16205
+ 51 16210
= 16421 246
refl 16420
law 16423
subst 16422 16205 16187 16209 16424
spec 16262 51 16268
subst 16419 16420 16388 16425 16426
refl 16415
law 16428
subst 16418 16414 16388 16427 16429
spec 16262 3865 16268
subst 16413 16415 16389 16430 16431
refl 16409
law 16433
subst 16412 16408 16389 16432 16434
+ 14006 1
+ 818 15763
= 16436 16437
+ 1936 5
+ 16439 1
= 16440 16263
all 16441
spec 23 785 1919
spec 16442 785 16443
spec 16438 3866 16444
subst 16387 16409 16390 16435 16445
subst 16387 16390 16375 16407 16446
refl 16383
law 16448
subst 16386 16382 16375 16447 16449
+ 16372 1
+ 818 16436
= 16451 16452
spec 16442 15746 16443
spec 16453 3866 16454
subst 16374 16383 16376 16450 16455
subst 16374 16376 16235 16381 16456
+ 15747 2178
+ 16372 2178
= 16459 16451
refl 16458
law 16461
subst 16460 2178 3866 3919 16462
+ 1 2178
= 16181 16464
refl 16180
law 16466
subst 16465 14472 15747 15798 16467
subst 16182 16458 16371 16463 16468
subst 16182 16371 16235 16457 16469
subst 16182 16235 16183 16370 16470
subst 16182 16183 14552 16233 16471
= 1 16181
subst 16473 16180 16235 16470 16467
+ 15748 3865
+ 51 16372
+ 16476 3865
= 16477 1
+ 15747 3865
+ 51 16479
+ 16372 3865
+ 51 16481
= 16482 246
= 16481 1
+ 15746 3865
+ 785 16485
+ 14006 3865
+ 818 16487
= 16488 15763
= 16487 1
+ 785 16414
+ 818 16416
= 16492 15763
refl 16491
law 16494
subst 16493 16414 16388 16427 16495
spec 16438 3865 16444
subst 16490 16491 16395 16496 16497
subst 16490 16395 16243 16402 16498
refl 16486
law 16500
subst 16489 16485 16243 16499 16501
spec 16453 3865 16454
subst 16484 16486 16249 16502 16503
subst 16484 16249 16234 16274 16504
refl 16480
law 16506
subst 16483 16479 16234 16505 16507
+ 16476 1
+ 51 16451
= 16509 16510
spec 3877 15747 3878
spec 16511 3865 16512
subst 16478 16480 16235 16508 16513
+ 15748 285
+ 16476 285
= 16516 16509
refl 16515
law 16518
subst 16517 285 3865 3914 16519
+ 1 285
= 16177 16521
refl 14474
law 16523
subst 16522 14473 15748 15801 16524
subst 16179 16515 16475 16520 16525
subst 16179 16475 16235 16514 16526
subst 16179 16235 16180 16474 16527
subst 16179 16180 14552 16472 16528
subst 16178 14474 14552 16529 16524
* 2564 0
+ 3615 16531
+ 0 3744
= 16532 16533
imp 16534 89
all 16535
imp 16536 89
+ 2757 4682
= 16538 4685
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
spec 16543 0 1919
* 2080 0
+ 14552 16545
* 2080 2178
+ 0 16547
= 16546 16548
spec 16535 2178 1919
= 16532 1
+ 2080 2080
+ 2080 16552
* 2564 2178
+ 0 16554
= 1 16555
= 16555 1
+ 0 16553
spec 3 16553 1919
= 16555 2
= 16554 1
* 2080 3866
* 2564 3866
= 16563 1
* 2080 51
* 2080 3865
+ 16565 16566
* 2564 51
* 2564 3865
+ 16568 16569
= 16570 1
+ 2080 16566
+ 2564 16569
= 16573 16190
= 16569 1
+ 16565 16565
+ 16568 16568
= 16577 1
+ 2080 16565
+ 2564 16568
= 16580 16190
spec 53 2080 1919
refl 16579
law 16583
subst 16581 16565 2080 16582 16584
+ 1 16568
= 16577 16586
refl 16576
law 16588
subst 16587 16565 2080 16582 16589
subst 16578 16579 16552 16585 16590
* 2564 246
+ 16568 3744
= 16592 16593
* 2756 8
+ 4682 4684
= 16595 16596
all 16597
spec 74 2080 1919
spec 16598 51 16599
spec 16594 51 16600
subst 16575 16576 16552 16591 16601
refl 16572
law 16603
subst 16574 16566 16552 16602 16604
+ 1 16569
= 16570 16606
refl 16567
law 16608
subst 16607 16565 2080 16582 16609
subst 16571 16572 16553 16605 16610
spec 16594 3865 16600
subst 16564 16567 16553 16611 16612
= 16554 3744
refl 16547
law 16615
subst 16614 2178 3866 3919 16616
subst 16561 16562 16553 16613 16617
refl 16548
law 16619
subst 16560 16547 16553 16618 16620
subst 16557 16558 16553 16559 16621
subst 16556 16548 16553 16622 16620
+ 16553 0
add0 16553
law 16625
+ 16553 16545
+ 2564 2564
+ 2564 16628
+ 16629 16531
+ 16629 1
= 16630 16631
mul0 2080
law 16633
refl 16627
law 16635
subst 16632 16545 0 16634 16636
+ 1 16531
= 16532 16638
= 3615 1
* 3866 2080
* 3866 2564
= 16642 1
* 51 2080
* 3865 2080
+ 16644 16645
* 51 2564
* 3865 2564
+ 16647 16648
= 16649 1
+ 2080 16645
+ 2564 16648
= 16652 16190
= 16648 1
+ 16644 16644
+ 16647 16647
= 16656 1
+ 2080 16644
+ 2564 16647
= 16659 16190
spec 56 2080 1919
refl 16658
law 16662
subst 16660 16644 2080 16661 16663
+ 1 16647
= 16656 16665
refl 16655
law 16667
subst 16666 16644 2080 16661 16668
subst 16657 16658 16552 16664 16669
spec 10461 2080 10467
subst 16654 16655 16552 16670 16671
refl 16651
law 16673
subst 16653 16645 16552 16672 16674
+ 1 16648
= 16649 16676
refl 16646
law 16678
subst 16677 16644 2080 16661 16679
subst 16650 16651 16553 16675 16680
spec 13329 2080 13330
subst 16643 16646 16553 16681 16682
* 1 2564
= 3615 16684
refl 14552
law 16686
subst 16685 2178 3866 3919 16687
subst 16640 16641 16553 16683 16688
refl 16546
law 16690
subst 16639 14552 16553 16689 16691
subst 16551 16627 16624 16637 16692
subst 16551 16624 16553 16626 16693
subst 16551 16553 16548 16623 16694
mp 16549 16550 16695
intro 16696
mp 16537 16544 16697
intro 16698
subst 16176 14552 14474 16530 16699
subst 14438 0 0 16168 16700
mp 14410 16166 16701
mp 4692 14399 16702
mp 4680 1919 16703
intro 16704
gen 16705
mp 4437 1919 16706
intro 16707
dne 16708
mp 4679 1919 16709
intro 16710
gen 16711
mp 4440 4678 16712
intro 16713
dne 16714
intro 16715
+ 0 142
+ 16717 3425
= 16718 4335
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
+ 16717 3427
= 4334 16726
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
+ 127 3742
+ 0 321
+ 16735 3744
= 16734 16736
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
+ 16735 3742
= 16744 3757
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
= 16734 3757
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16751 16758
imp 16743 16759
= 16065 8127
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
= 14515 8136
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
= 16065 8136
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16774 16781
imp 16767 16782
all 16783
+ 0 17
= 14524 3621
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
+ 127 3618
= 16793 3633
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16800 14663
imp 16792 16801
all 16802
all 16803
spec 1287 1936 1919
spec 16804 1 16805
spec 16784 16785 16806
spec 16760 607 16807
+ 51 321
+ 16809 3427
= 4325 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16733 89
imp 16817 16818
+ 142 69
+ 51 607
+ 16821 70
= 16820 16822
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
+ 127 69
+ 16735 70
= 16830 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 16829 16839
imp 16840 89
= 1960 1
= 16821 1936
imp 4226 16843
+ 2012 1
= 16845 51
imp 16846 89
all 16847
imp 16848 89
imp 16849 3960
imp 16850 89
imp 16844 16851
mp 16844 1919 1919
intro 16853
intro 16854
mp 16852 1919 16855
intro 16856
dne 16857
mp 4226 16858 4676
+ 607 51
+ 614 1
+ 1 614
= 16861 16862
spec 15 607 1919
spec 16863 51 16864
+ 614 51
= 1 16866
= 16866 1
+ 607 0
s 16869
+ 614 0
s 16871
= 16872 208
add0 607
law 16874
refl 16870
law 16876
subst 16873 16869 607 16875 16877
addS 607 0
law 16879
subst 16868 16870 884 16878 16880
refl 16860
law 16882
subst 16867 16860 884 16881 16883
subst 16842 16860 16821 16865 16884
subst 16842 16821 1936 16859 16885
= 2441 5460
imp 16887 89
all 16888
imp 16889 89
= 184 5460
imp 16891 89
all 16892
imp 16893 89
= 7 5460
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16894 16899
imp 16900 89
+ 2522 14755
* 4380 1
+ 127 16903
= 16902 16904
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
+ 2537 14755
+ 17 16903
= 16912 16913
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16911 16921
imp 16922 89
imp 16923 89
imp 16901 16924
imp 16925 89
imp 2507 16926
imp 2492 16927
imp 2476 16928
imp 2461 16929
imp 16890 16930
all 16931
all 16932
all 16933
all 16934
all 16935
s 11966
* 16937 127
s 16938
= 3051 16939
imp 16940 89
all 16941
imp 16942 89
* 1 16939
+ 16944 785
= 142 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16943 16950
imp 16951 89
* 16937 5
s 16953
= 1961 16954
imp 16955 89
all 16956
imp 16957 89
* 1 16954
+ 16959 614
= 17 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16958 16965
imp 16966 89
imp 16967 89
imp 16952 16968
imp 16969 89
imp 16970 89
imp 16936 16971
imp 16972 89
imp 16973 89
imp 2440 16974
imp 16975 89
imp 16976 89
imp 2428 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
+ 3988 14755
= 16992 16904
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
+ 3998 14755
= 17000 16913
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 16999 17008
imp 17009 89
imp 17010 89
imp 16901 17011
imp 17012 89
imp 2507 17013
imp 2492 17014
imp 2476 17015
imp 2461 17016
imp 16890 17017
all 17018
all 17019
all 17020
all 17021
all 17022
= 2563 16939
imp 17024 89
all 17025
imp 17026 89
+ 16944 607
= 142 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
= 2441 16954
imp 17036 89
all 17037
imp 17038 89
+ 16959 321
= 17 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17039 17045
imp 17046 89
imp 17047 89
imp 17035 17048
imp 17049 89
imp 17050 89
imp 17023 17051
imp 17052 89
imp 17053 89
imp 2440 17054
imp 17055 89
imp 17056 89
imp 2428 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
= 286 1960
imp 17072 89
all 17073
imp 17074 89
= 59 1962
imp 17076 89
all 17077
imp 17078 89
= 1 1960
imp 1892 17080
imp 17079 17081
all 17082
imp 17083 89
imp 17075 17084
imp 17085 89
= 286 1962
imp 17087 89
all 17088
imp 17089 89
= 59 2020
imp 17091 89
all 17092
imp 17093 89
= 1 1962
imp 1892 17095
imp 17094 17096
all 17097
imp 17098 89
imp 17090 17099
imp 17100 89
= 2441 4380
imp 17102 89
all 17103
imp 17104 89
= 7 4380
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
imp 13098 17110
imp 17111 89
+ 3988 14819
* 5639 1
+ 127 17114
= 17113 17115
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
+ 3998 14819
+ 17 17114
= 17123 17124
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
imp 17122 17132
imp 17133 89
imp 17134 89
imp 17112 17135
imp 17136 89
imp 2507 17137
imp 2492 17138
imp 2476 17139
imp 2461 17140
imp 17105 17141
all 17142
all 17143
all 17144
all 17145
all 17146
s 3474
* 17148 127
s 17149
= 1961 17150
imp 17151 89
all 17152
imp 17153 89
* 1 17150
+ 17155 614
= 142 17156
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
imp 17154 17161
imp 17162 89
* 17148 5
s 17164
= 2563 17165
imp 17166 89
all 17167
imp 17168 89
* 1 17165
+ 17170 607
= 17 17171
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
imp 17169 17176
imp 17177 89
imp 17178 89
imp 17163 17179
imp 17180 89
imp 17181 89
imp 17147 17182
imp 17183 89
imp 17184 89
imp 2440 17185
imp 17186 89
imp 17187 89
imp 2428 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
+ 2522 14819
= 17203 17115
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
+ 2537 14819
= 17211 17124
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17210 17219
imp 17220 89
imp 17221 89
imp 17112 17222
imp 17223 89
imp 2507 17224
imp 2492 17225
imp 2476 17226
imp 2461 17227
imp 17105 17228
all 17229
all 17230
all 17231
all 17232
all 17233
= 8785 17150
imp 17235 89
all 17236
imp 17237 89
+ 17155 818
= 142 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17238 17244
imp 17245 89
= 2441 17165
imp 17247 89
all 17248
imp 17249 89
+ 17170 321
= 17 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17250 17256
imp 17257 89
imp 17258 89
imp 17246 17259
imp 17260 89
imp 17261 89
imp 17234 17262
imp 17263 89
imp 17264 89
imp 2440 17265
imp 17266 89
imp 17267 89
imp 2428 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
+ 142 2021
* 2020 1
+ 16821 17284
= 17283 17285
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
+ 127 2021
+ 16785 17284
= 17293 17294
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
imp 17292 17302
imp 17303 89
imp 17282 17304
imp 17202 17305
imp 17101 17306
= 286 2020
imp 17308 89
all 17309
imp 17310 89
= 59 2088
imp 17312 89
all 17313
imp 17314 89
= 1 2020
imp 1892 17316
imp 17315 17317
all 17318
imp 17319 89
imp 17311 17320
imp 17321 89
= 2441 5639
imp 17323 89
all 17324
imp 17325 89
= 184 5639
imp 17327 89
all 17328
imp 17329 89
= 7 5639
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
imp 17330 17335
imp 17336 89
+ 3988 14979
* 5783 1
+ 127 17339
= 17338 17340
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
+ 3998 14979
+ 17 17339
= 17348 17349
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17347 17357
imp 17358 89
imp 17359 89
imp 17337 17360
imp 17361 89
imp 2507 17362
imp 2492 17363
imp 2476 17364
imp 2461 17365
imp 17326 17366
all 17367
all 17368
all 17369
all 17370
all 17371
s 2565
* 17373 127
s 17374
= 3051 17375
imp 17376 89
all 17377
imp 17378 89
* 1 17375
+ 17380 785
= 142 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17379 17386
imp 17387 89
* 17373 5
s 17389
= 1961 17390
imp 17391 89
all 17392
imp 17393 89
* 1 17390
+ 17395 614
= 17 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17394 17401
imp 17402 89
imp 17403 89
imp 17388 17404
imp 17405 89
imp 17406 89
imp 17372 17407
imp 17408 89
imp 17409 89
imp 2440 17410
imp 17411 89
imp 17412 89
imp 2428 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
+ 2522 14979
= 17428 17340
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
+ 2537 14979
= 17436 17349
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 17435 17444
imp 17445 89
imp 17446 89
imp 17337 17447
imp 17448 89
imp 2507 17449
imp 2492 17450
imp 2476 17451
imp 2461 17452
imp 17326 17453
all 17454
all 17455
all 17456
all 17457
all 17458
= 2563 17375
imp 17460 89
all 17461
imp 17462 89
+ 17380 607
= 142 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 17463 17469
imp 17470 89
= 2441 17390
imp 17472 89
all 17473
imp 17474 89
+ 17395 321
= 17 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17475 17481
imp 17482 89
imp 17483 89
imp 17471 17484
imp 17485 89
imp 17486 89
imp 17459 17487
imp 17488 89
imp 17489 89
imp 2440 17490
imp 17491 89
imp 17492 89
imp 2428 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
+ 321 2089
+ 51 127
* 2088 1
+ 17509 17510
= 17508 17511
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
+ 142 2089
+ 16785 17510
= 17519 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17518 17528
imp 17529 89
imp 17507 17530
imp 17427 17531
imp 17322 17532
all 17533
= 286 2088
imp 17535 89
all 17536
imp 17537 89
= 59 11966
imp 17539 89
all 17540
imp 17541 89
= 1 2088
imp 1892 17543
imp 17542 17544
all 17545
imp 17546 89
imp 17538 17547
imp 17548 89
= 2441 5783
imp 17550 89
all 17551
imp 17552 89
= 184 5783
imp 17554 89
all 17555
imp 17556 89
= 7 5783
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 17557 17562
imp 17563 89
+ 3988 13790
* 5989 1
+ 127 17566
= 17565 17567
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
+ 3998 13790
+ 17 17566
= 17575 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
imp 17574 17584
imp 17585 89
imp 17586 89
imp 17564 17587
imp 17588 89
imp 2507 17589
imp 2492 17590
imp 2476 17591
imp 2461 17592
imp 17553 17593
all 17594
all 17595
all 17596
all 17597
all 17598
s 3161
* 17600 127
s 17601
= 8785 17602
imp 17603 89
all 17604
imp 17605 89
* 1 17602
+ 17607 818
= 142 17608
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 17606 17613
imp 17614 89
* 17600 5
s 17616
= 1961 17617
imp 17618 89
all 17619
imp 17620 89
* 1 17617
+ 17622 614
= 17 17623
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 17621 17628
imp 17629 89
imp 17630 89
imp 17615 17631
imp 17632 89
imp 17633 89
imp 17599 17634
imp 17635 89
imp 17636 89
imp 2440 17637
imp 17638 89
imp 17639 89
imp 2428 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
+ 2522 13790
= 17655 17567
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
+ 2537 13790
= 17663 17576
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17662 17671
imp 17672 89
imp 17673 89
imp 17564 17674
imp 17675 89
imp 2507 17676
imp 2492 17677
imp 2476 17678
imp 2461 17679
imp 17553 17680
all 17681
all 17682
all 17683
all 17684
all 17685
= 2563 17602
imp 17687 89
all 17688
imp 17689 89
+ 17607 607
= 142 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17690 17696
imp 17697 89
= 2441 17617
imp 17699 89
all 17700
imp 17701 89
+ 17622 321
= 17 17703
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 17702 17708
imp 17709 89
imp 17710 89
imp 17698 17711
imp 17712 89
imp 17713 89
imp 17686 17714
imp 17715 89
imp 17716 89
imp 2440 17717
imp 17718 89
imp 17719 89
imp 2428 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
* 11966 5
+ 607 17735
* 11966 1
+ 17509 17737
= 17736 17738
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
+ 142 17735
+ 16785 17737
= 17746 17747
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17745 17755
imp 17756 89
imp 17734 17757
imp 17654 17758
imp 17549 17759
all 17760
all 17761
= 286 11966
imp 17763 89
all 17764
imp 17765 89
= 59 3474
imp 17767 89
all 17768
imp 17769 89
= 1 11966
imp 1892 17771
imp 17770 17772
all 17773
imp 17774 89
imp 17766 17775
imp 17776 89
= 2441 5989
imp 17778 89
all 17779
imp 17780 89
= 184 5989
imp 17782 89
all 17783
imp 17784 89
= 7 5989
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 17785 17790
imp 17791 89
+ 3988 13820
* 5674 1
+ 127 17794
= 17793 17795
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
+ 3998 13820
+ 17 17794
= 17803 17804
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17802 17812
imp 17813 89
imp 17814 89
imp 17792 17815
imp 17816 89
imp 2507 17817
imp 2492 17818
imp 2476 17819
imp 2461 17820
imp 17781 17821
all 17822
all 17823
all 17824
all 17825
all 17826
* 13105 127
s 17828
= 3051 17829
imp 17830 89
all 17831
imp 17832 89
* 1 17829
+ 17834 785
= 142 17835
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
imp 17833 17840
imp 17841 89
= 1961 13107
imp 17843 89
all 17844
imp 17845 89
+ 13112 614
= 17 17847
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17846 17852
imp 17853 89
imp 17854 89
imp 17842 17855
imp 17856 89
imp 17857 89
imp 17827 17858
imp 17859 89
imp 17860 89
imp 2440 17861
imp 17862 89
imp 17863 89
imp 2428 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
+ 2522 13820
= 17879 17795
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
+ 2537 13820
= 17887 17804
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
imp 17886 17895
imp 17896 89
imp 17897 89
imp 17792 17898
imp 17899 89
imp 2507 17900
imp 2492 17901
imp 2476 17902
imp 2461 17903
imp 17781 17904
all 17905
all 17906
all 17907
all 17908
all 17909
= 2563 17829
imp 17911 89
all 17912
imp 17913 89
+ 17834 607
= 142 17915
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
imp 17914 17920
imp 17921 89
= 2441 13107
imp 17923 89
all 17924
imp 17925 89
+ 13112 321
= 17 17927
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 17926 17932
imp 17933 89
imp 17934 89
imp 17922 17935
imp 17936 89
imp 17937 89
imp 17910 17938
imp 17939 89
imp 17940 89
imp 2440 17941
imp 17942 89
imp 17943 89
imp 2428 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
* 3474 5
+ 321 17959
* 3474 1
+ 17509 17961
= 17960 17962
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
+ 142 17959
+ 16785 17961
= 17970 17971
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17969 17979
imp 17980 89
imp 17958 17981
imp 17878 17982
imp 17777 17983
all 17984
all 17985
all 17986
= 286 658
imp 17988 89
all 17989
imp 17990 89
= 59 884
imp 17992 89
all 17993
imp 17994 89
= 1 658
imp 1892 17996
imp 17995 17997
all 17998
imp 17999 89
imp 17991 18000
imp 18001 89
= 184 3161
imp 18003 89
all 18004
imp 18005 89
= 7 3161
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 18006 18011
imp 18012 89
+ 3988 4039
* 4023 1
+ 127 18015
= 18014 18016
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
+ 3998 4039
+ 17 18015
= 18024 18025
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18023 18033
imp 18034 89
imp 18035 89
imp 18013 18036
imp 18037 89
imp 2507 18038
imp 2492 18039
imp 2476 18040
imp 2461 18041
imp 3165 18042
all 18043
all 18044
all 18045
all 18046
all 18047
= 3051 3174
imp 18049 89
all 18050
imp 18051 89
+ 3179 785
= 142 18053
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 18052 18058
imp 18059 89
= 1961 3189
imp 18061 89
all 18062
imp 18063 89
+ 3194 614
= 17 18065
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
imp 18064 18070
imp 18071 89
imp 18072 89
imp 18060 18073
imp 18074 89
imp 18075 89
imp 18048 18076
imp 18077 89
imp 18078 89
imp 2440 18079
imp 18080 89
imp 18081 89
imp 2428 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
+ 2522 4039
= 18097 18016
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
+ 2537 4039
= 18105 18025
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
imp 18104 18113
imp 18114 89
imp 18115 89
imp 18013 18116
imp 18117 89
imp 2507 18118
imp 2492 18119
imp 2476 18120
imp 2461 18121
imp 3165 18122
all 18123
all 18124
all 18125
all 18126
all 18127
imp 18128 3206
imp 18129 89
imp 18130 89
imp 2440 18131
imp 18132 89
imp 18133 89
imp 2428 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
+ 321 1179
* 884 1
+ 17509 18150
= 18149 18151
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
+ 142 1179
+ 16785 18150
= 18159 18160
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
imp 18158 18168
imp 18169 89
imp 18148 18170
imp 18096 18171
imp 18002 18172
all 18173
all 18174
all 18175
all 18176
spec 18177 607 1919
spec 17987 5 18178
spec 17762 1 18179
spec 17534 127 18180
spec 17307 17 18181
= 1 5
imp 1892 18183
imp 381 18184
all 18185
imp 18186 89
imp 7592 18187
imp 18188 89
refl 884
law 18190
subst 17080 884 1936 16886 18191
subst 18189 1936 884 18192 1919
mp 17086 18182 18193
imp 7321 89
imp 1940 18195
imp 18196 89
+ 3988 14073
+ 127 7397
= 18198 18199
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
+ 3998 14073
+ 17 7397
= 18207 18208
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18206 18216
imp 18217 89
imp 18218 89
imp 18197 18219
imp 18220 89
imp 2507 18221
imp 2492 18222
imp 2476 18223
imp 2461 18224
imp 10375 18225
all 18226
all 18227
all 18228
all 18229
all 18230
= 1961 10383
imp 18232 89
all 18233
imp 18234 89
+ 10388 614
= 142 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 18235 18241
imp 18242 89
= 2563 1027
imp 18244 89
all 18245
imp 18246 89
+ 1032 607
= 17 18248
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
imp 18247 18253
imp 18254 89
imp 18255 89
imp 18243 18256
imp 18257 89
imp 18258 89
imp 18231 18259
imp 18260 89
imp 18261 89
imp 2440 18262
imp 18263 89
imp 18264 89
imp 2428 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
subst 18279 1936 884 18192 1919
mp 17071 18194 18280
+ 2522 14073
= 18282 18199
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
+ 2537 14073
= 18290 18208
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18289 18298
imp 18299 89
imp 18300 89
imp 18197 18301
imp 18302 89
imp 2507 18303
imp 2492 18304
imp 2476 18305
imp 2461 18306
imp 10375 18307
all 18308
all 18309
all 18310
all 18311
all 18312
imp 18313 10412
imp 18314 89
imp 18315 89
imp 2440 18316
imp 18317 89
imp 18318 89
imp 2428 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
subst 18333 1936 884 18192 1919
mp 16991 18281 18334
subst 16841 884 1936 16886 18335
mp 16733 1919 1919
intro 18337
intro 18338
mp 16819 18336 18339
intro 18340
dne 18341
mp 16733 16808 18342
+ 142 3425
= 18344 4335
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
+ 142 3427
= 16718 18352
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
+ 321 3744
= 16744 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
+ 321 3742
= 18368 3757
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 16751
imp 18367 18376
+ 0 607
+ 18378 4682
= 18379 8127
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
= 18379 8136
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 16774 18393
imp 18386 18394
all 18395
spec 16804 16785 16805
spec 18396 17 18397
spec 18377 607 18398
refl 17
law 18400
+ 17 3742
= 18402 18360
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
+ 0 127
= 1 18410
spec 3 17 1919
refl 16785
law 18413
subst 18411 16785 17 18412 18414
= 18402 3757
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
spec 1366 1936 1919
spec 18422 17 18423
subst 18409 17 16785 18415 18424
subst 16751 17 17 18401 18425
mp 18359 18399 18426
+ 607 3425
= 18428 4335
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
+ 607 3427
= 18344 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
+ 614 3744
= 18368 18444
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
+ 614 3742
= 18452 3757
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18459 18375
imp 18451 18460
+ 607 4682
= 18462 8127
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
= 18462 8136
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 16774 18476
imp 18469 18477
all 18478
spec 16804 17 16805
spec 18479 142 18480
spec 18461 607 18481
mp 18443 18482 1919
mp 18435 18483 1919
mp 18351 18427 18484
mp 16725 18343 18485
mp 4342 16716 18486
intro 18487
+ 16809 3425
= 18489 4326
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
+ 142 3742
+ 16821 3744
= 18497 18498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
+ 16821 3742
= 18506 3757
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
= 18497 3757
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18513 18520
imp 18505 18521
= 15951 8127
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
= 15951 8136
imp 18530 89
all 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
imp 16774 18536
imp 18529 18537
all 18538
spec 16804 5 16805
spec 18539 17509 18540
spec 18522 51 18541
mp 16817 1919 1919
intro 18543
intro 18544
mp 16819 18336 18545
intro 18546
dne 18547
mp 16817 18542 18548
+ 3901 3744
= 18402 18550
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
refl 17509
law 18558
+ 321 3425
+ 0 3427
= 18560 18561
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
+ 51 3425
= 18569 4326
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
+ 51 3742
+ 51 3744
= 18577 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
+ 607 3742
= 18586 3757
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
+ 51 17
+ 18594 3744
= 18506 18595
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18593 18602
imp 18585 18603
+ 17509 4682
+ 18594 4684
= 18605 18606
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 16774 18613
imp 15967 18614
all 18615
= 15968 14929
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
+ 17509 3618
+ 148 3620
= 18624 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 16800 18632
imp 18623 18633
all 18634
all 18635
+ 142 2927
= 11215 18637
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
+ 148 2927
= 14562 18645
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 14461 18652
imp 18644 18653
all 18654
all 18655
all 18656
spec 1355 1936 1919
spec 18657 51 18658
spec 18636 51 18659
spec 18616 127 18660
spec 18604 0 18661
spec 18422 51 18423
mp 18576 18662 18663
mp 18568 18664 1919
subst 18557 17509 17509 18559 18665
subst 18513 3901 51 3905 18666
mp 18496 18549 18667
mp 4333 18488 18668
mp 4324 1919 18669
intro 18670
gen 18671
mp 4079 1919 18672
intro 18673
dne 18674
mp 4323 1919 18675
intro 18676
gen 18677
mp 4082 4322 18678
intro 18679
dne 18680
intro 18681
mp 3980 1919 1919
intro 18683
intro 18684
mp 3982 1919 18685
intro 18686
dne 18687
mp 3980 18682 18688
intro 18689
mp 3971 1919 1919
intro 18691
intro 18692
mp 3982 1919 18693
intro 18694
dne 18695
mp 3971 18690 18696
intro 18697
s 12556
= 2441 18699
imp 18700 89
all 18701
imp 18702 89
imp 18703 2556
all 18704
all 18705
all 18706
all 18707
all 18708
s 12594
* 18710 127
s 18711
= 2563 18712
imp 18713 89
all 18714
imp 18715 89
* 1 18712
+ 18717 607
= 142 18718
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
imp 18716 18723
imp 18724 89
* 18710 5
s 18726
= 2441 18727
imp 18728 89
all 18729
imp 18730 89
* 1 18727
+ 18732 321
= 17 18733
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
imp 18731 18738
imp 18739 89
imp 18740 89
imp 18725 18741
imp 18742 89
imp 18743 89
imp 18709 18744
imp 18745 89
imp 18746 89
imp 2440 18747
imp 18748 89
imp 18749 89
imp 2428 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 1940 2341
all 18765
all 18766
imp 18767 6507
imp 18768 89
imp 18769 89
imp 301 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 2016 2341
all 18779
all 18780
= 2563 2022
imp 18782 89
all 18783
imp 18784 89
+ 2027 607
= 17 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18785 18791
imp 18792 89
imp 18793 89
imp 18781 18794
imp 18795 89
imp 18796 89
imp 301 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
s 12703
= 2441 18806
imp 18807 89
all 18808
imp 18809 89
imp 18810 2670
all 18811
all 18812
all 18813
all 18814
all 18815
* 285 2012
s 18817
s 18818
* 18819 127
s 18820
= 1961 18821
imp 18822 89
all 18823
imp 18824 89
* 1 18821
+ 18826 614
= 142 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 18825 18832
imp 18833 89
* 18819 5
s 18835
= 2441 18836
imp 18837 89
all 18838
imp 18839 89
* 1 18836
+ 18841 321
= 17 18842
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 18840 18847
imp 18848 89
imp 18849 89
imp 18834 18850
imp 18851 89
imp 18852 89
imp 18816 18853
imp 18854 89
imp 18855 89
imp 2440 18856
imp 18857 89
imp 18858 89
imp 2428 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
+ 142 14073
+ 0 7397
= 18874 18875
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
+ 17 14073
+ 321 7397
= 18883 18884
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
imp 18882 18892
imp 18893 89
imp 18873 18894
imp 18805 18895
imp 4144 18896
imp 2084 2341
all 18898
all 18899
= 1961 2090
imp 18901 89
all 18902
imp 18903 89
+ 2095 614
= 17 18905
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
imp 18904 18910
imp 18911 89
imp 18912 89
imp 18900 18913
imp 18914 89
imp 18915 89
imp 301 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
s 13032
= 2441 18925
imp 18926 89
all 18927
imp 18928 89
+ 2522 2761
= 18930 2764
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
+ 2537 2761
= 18938 2775
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 18937 18946
imp 18947 89
imp 18948 89
imp 2755 18949
imp 18950 89
imp 2507 18951
imp 2492 18952
imp 2476 18953
imp 2461 18954
imp 18929 18955
all 18956
all 18957
all 18958
all 18959
all 18960
s 14316
s 18962
* 18963 127
s 18964
= 2563 18965
imp 18966 89
all 18967
imp 18968 89
* 1 18965
+ 18970 607
= 142 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18969 18976
imp 18977 89
* 18963 5
s 18979
= 2441 18980
imp 18981 89
all 18982
imp 18983 89
* 1 18980
+ 18985 321
= 17 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18984 18991
imp 18992 89
imp 18993 89
imp 18978 18994
imp 18995 89
imp 18996 89
imp 18961 18997
imp 18998 89
imp 18999 89
imp 2440 19000
imp 19001 89
imp 19002 89
imp 2428 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
= 4325 18561
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
= 4334 18436
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 19024 19032
imp 19033 89
imp 19017 19034
imp 18924 19035
imp 4226 19036
all 19037
imp 8122 2341
all 19039
all 19040
s 17735
= 2441 19042
imp 19043 89
all 19044
imp 19045 89
* 1 19042
+ 19047 321
= 17 19048
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 19046 19053
imp 19054 89
imp 19055 89
imp 19041 19056
imp 19057 89
imp 19058 89
imp 301 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
s 10433
= 2441 19068
imp 19069 89
all 19070
imp 19071 89
+ 2522 2846
= 19073 2849
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
+ 2537 2846
= 19081 2860
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
imp 19080 19089
imp 19090 89
imp 19091 89
imp 2841 19092
imp 19093 89
imp 2507 19094
imp 2492 19095
imp 2476 19096
imp 2461 19097
imp 19072 19098
all 19099
all 19100
all 19101
all 19102
all 19103
s 12864
* 19105 127
s 19106
= 2563 19107
imp 19108 89
all 19109
imp 19110 89
* 1 19107
+ 19112 607
= 142 19113
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 19111 19118
imp 19119 89
* 19105 5
s 19121
= 2441 19122
imp 19123 89
all 19124
imp 19125 89
* 1 19122
+ 19127 321
= 17 19128
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
imp 19126 19133
imp 19134 89
imp 19135 89
imp 19120 19136
imp 19137 89
imp 19138 89
imp 19104 19139
imp 19140 89
imp 19141 89
imp 2440 19142
imp 19143 89
imp 19144 89
imp 2428 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
= 16734 16533
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
+ 142 3744
= 18402 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 19166 19175
imp 19176 89
imp 19159 19177
imp 19067 19178
imp 4502 19179
all 19180
all 19181
+ 2522 4158
= 19183 4161
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
+ 2537 4158
= 19191 4171
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
imp 19190 19199
imp 19200 89
imp 19201 89
imp 4155 19202
imp 19203 89
imp 2507 19204
imp 2492 19205
imp 2476 19206
imp 2461 19207
imp 12868 19208
all 19209
all 19210
all 19211
all 19212
all 19213
imp 19214 12937
imp 19215 89
imp 19216 89
imp 2440 19217
imp 19218 89
imp 19219 89
imp 2428 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
all 19232
imp 19233 89
= 14515 4685
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
+ 17 4682
+ 142 4684
= 19242 19243
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
imp 19241 19251
imp 19252 89
imp 19234 19253
imp 12862 19254
imp 4582 19255
all 19256
all 19257
all 19258
mp 12984 1919 1919
intro 19260
intro 19261
mp 12987 1919 19262
intro 19263
dne 19264
spec 12983 785 19265
spec 19259 321 19266
spec 19182 17 19267
spec 19038 5 19268
spec 18897 1 19269
mp 2830 19270 4320
mp 18778 19271 1919
imp 10375 2670
all 19273
all 19274
all 19275
all 19276
all 19277
imp 19278 18259
imp 19279 89
imp 19280 89
imp 2440 19281
imp 19282 89
imp 19283 89
imp 2428 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
s 1910
subst 19298 785 19299 1919 1919
mp 18764 19272 19300
mp 3983 18698 19301
mp 3960 1919 19302
intro 19303
gen 19304
mp 2621 1919 19305
intro 19306
dne 19307
mp 3959 1919 19308
intro 19309
gen 19310
mp 2624 3958 19311
intro 19312
dne 19313
intro 19314
mp 2410 1919 1919
intro 19316
intro 19317
mp 2412 1919 19318
intro 19319
dne 19320
mp 2410 19315 19321
intro 19322
mp 2401 1919 1919
intro 19324
intro 19325
mp 2412 1919 19326
intro 19327
dne 19328
mp 2401 19323 19329
intro 19330
= 18594 607
imp 2740 19332
= 16861 51
imp 19334 89
all 19335
imp 19336 89
imp 19337 1546
imp 19338 89
imp 19333 19339
imp 19340 89
= 51 607
imp 2281 19342
= 2293 614
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
imp 2291 19348
imp 19349 89
imp 2287 19350
imp 19351 89
imp 19343 19352
imp 19353 89
= 2211 607
imp 2213 19355
= 2226 614
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 2224 19361
imp 19362 89
imp 2219 19363
imp 19364 89
imp 19356 19365
imp 19366 89
= 142 2204
imp 19368 89
all 19369
imp 19370 89
imp 2185 1730
+ 1918 1
= 19373 614
imp 19374 89
imp 2190 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 1924 19380
imp 19381 89
imp 19372 19382
imp 19383 89
= 59 785
imp 19385 89
all 19386
imp 19387 89
= 1 614
imp 1892 19389
imp 19388 19390
all 19391
imp 19392 89
imp 8402 19393
imp 19394 89
= 286 785
imp 19396 89
all 19397
imp 19398 89
= 59 818
imp 19400 89
all 19401
imp 19402 89
= 1 785
imp 1892 19404
imp 19403 19405
all 19406
imp 19407 89
imp 19399 19408
imp 19409 89
= 2180 785
imp 19411 89
all 19412
imp 19413 89
imp 2185 2390
+ 1910 1
= 19416 785
imp 19417 89
imp 2190 19418
imp 19419 89
imp 19420 89
all 19421
imp 19422 89
imp 1924 19423
imp 19424 89
imp 19415 19425
imp 19426 89
= 321 2204
imp 19428 89
all 19429
imp 19430 89
= 2211 614
imp 2213 19432
= 2226 785
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
imp 2224 19438
imp 19439 89
imp 2219 19440
imp 19441 89
imp 19433 19442
imp 19443 89
= 51 614
imp 2281 19445
= 2293 785
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
imp 2291 19451
imp 19452 89
imp 2287 19453
imp 19454 89
imp 19446 19455
imp 19456 89
= 17509 614
imp 2744 19458
+ 785 1
= 19460 51
imp 19461 89
all 19462
imp 19463 89
imp 19464 1730
imp 19465 89
imp 19459 19466
imp 19467 89
imp 6552 2707
imp 19469 89
imp 19470 89
imp 301 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 6549 2341
all 19480
all 19481
= 760 2693
imp 19483 89
all 19484
imp 19485 89
+ 2698 127
= 17 19487
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 19486 19492
imp 19493 89
imp 19494 89
imp 19482 19495
imp 19496 89
imp 19497 89
imp 301 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
+ 51 3240
= 7155 19507
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
+ 17 3238
= 19515 3555
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 19514 19523
imp 19524 89
imp 19506 19525
imp 19479 19526
imp 19468 19527
imp 19457 19528
imp 19444 19529
imp 19431 19530
imp 19427 19531
imp 19414 19532
imp 19410 19533
= 286 818
imp 19535 89
all 19536
imp 19537 89
= 59 1936
imp 19539 89
all 19540
imp 19541 89
= 1 818
imp 1892 19543
imp 19542 19544
all 19545
imp 19546 89
imp 19538 19547
imp 19548 89
imp 2185 3959
+ 7766 1
= 19551 818
imp 19552 89
imp 2190 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 1924 19558
imp 19559 89
imp 19550 19560
imp 19561 89
= 607 2204
imp 19563 89
all 19564
imp 19565 89
= 2211 785
imp 2213 19567
= 2226 818
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 2224 19573
imp 19574 89
imp 2219 19575
imp 19576 89
imp 19568 19577
imp 19578 89
= 51 785
imp 2281 19580
= 2293 818
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 2291 19586
imp 19587 89
imp 2287 19588
imp 19589 89
imp 19581 19590
imp 19591 89
+ 51 142
= 19593 785
imp 2830 19594
= 15763 51
imp 19596 89
all 19597
imp 19598 89
imp 19599 2390
imp 19600 89
imp 19595 19601
imp 19602 89
= 657 1964
imp 19604 89
all 19605
imp 19606 89
+ 1969 142
= 17 19608
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 19607 19613
imp 19614 89
imp 19615 89
imp 1959 19616
imp 19617 89
imp 19618 89
imp 301 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
= 760 1964
imp 19628 89
all 19629
imp 19630 89
+ 1969 127
= 17 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19631 19637
imp 19638 89
imp 19639 89
imp 18767 19640
imp 19641 89
imp 19642 89
imp 301 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
+ 51 3963
= 3962 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
+ 607 3963
= 3972 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 19659 19668
imp 19669 89
imp 19651 19670
imp 19627 19671
imp 19603 19672
imp 19592 19673
imp 19579 19674
imp 19566 19675
imp 19562 19676
imp 4316 19677
imp 19549 19678
all 19679
= 286 1936
imp 19681 89
all 19682
imp 19683 89
= 59 2012
imp 19685 89
all 19686
imp 19687 89
= 1 1936
imp 1892 19689
imp 19688 19690
all 19691
imp 19692 89
imp 19684 19693
imp 19694 89
= 2180 1936
imp 19696 89
all 19697
imp 19698 89
imp 2185 3960
* 285 614
+ 19701 1
= 19702 1936
imp 19703 89
imp 2190 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 1924 19709
imp 19710 89
imp 19700 19711
imp 19712 89
= 614 2204
imp 19714 89
all 19715
imp 19716 89
= 2211 818
imp 2213 19718
= 2226 1936
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
imp 2224 19724
imp 19725 89
imp 2219 19726
imp 19727 89
imp 19719 19728
imp 19729 89
= 51 818
imp 2281 19731
= 2293 1936
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 2291 19737
imp 19738 89
imp 2287 19739
imp 19740 89
imp 19732 19741
imp 19742 89
= 18594 818
imp 4144 19744
= 14057 51
imp 19746 89
all 19747
imp 19748 89
imp 19749 1546
imp 19750 89
imp 19745 19751
imp 19752 89
= 657 2022
imp 19754 89
all 19755
imp 19756 89
+ 2027 142
= 17 19758
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19757 19763
imp 19764 89
imp 19765 89
imp 2019 19766
imp 19767 89
imp 19768 89
imp 301 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 18781 2036
imp 19778 89
imp 19779 89
imp 301 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
+ 127 14073
+ 51 7397
= 19789 19790
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
+ 142 7397
= 18883 19798
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 19797 19806
imp 19807 89
imp 19788 19808
imp 19777 19809
imp 19753 19810
imp 19743 19811
imp 19730 19812
imp 19717 19813
imp 19713 19814
imp 19699 19815
imp 19695 19816
all 19817
all 19818
= 286 2012
imp 19820 89
all 19821
imp 19822 89
= 59 2080
imp 19824 89
all 19825
imp 19826 89
= 1 2012
imp 1892 19828
imp 19827 19829
all 19830
imp 19831 89
imp 19823 19832
imp 19833 89
= 19373 2012
imp 19835 89
imp 2190 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 1924 19841
imp 19842 89
imp 19372 19843
imp 19844 89
= 2211 1936
imp 2213 19846
= 2226 2012
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 2224 19852
imp 19853 89
imp 2219 19854
imp 19855 89
imp 19847 19856
imp 19857 89
= 51 1936
imp 2281 19859
= 2293 2012
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 2291 19865
imp 19866 89
imp 2287 19867
imp 19868 89
imp 19860 19869
imp 19870 89
= 18594 1936
imp 4226 19872
imp 16849 1546
imp 19874 89
imp 19873 19875
imp 19876 89
= 4334 18352
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 4333 19885
imp 19886 89
imp 2368 19887
imp 2158 19888
imp 19877 19889
imp 19871 19890
imp 19858 19891
imp 19371 19892
imp 19845 19893
imp 4672 19894
imp 19834 19895
all 19896
all 19897
all 19898
= 286 321
imp 19900 89
all 19901
imp 19902 89
= 1 321
imp 1892 19904
imp 1803 19905
all 19906
imp 19907 89
imp 19903 19908
imp 19909 89
= 2180 321
imp 19911 89
all 19912
imp 19913 89
= 19373 321
imp 19915 89
imp 2190 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 1924 19921
imp 19922 89
imp 19372 19923
imp 19924 89
= 2211 142
imp 2213 19926
= 2226 321
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 2224 19932
imp 19933 89
imp 2219 19934
imp 19935 89
imp 19927 19936
imp 19937 89
= 18594 142
imp 1236 19939
imp 2252 1546
imp 19941 89
imp 19940 19942
imp 19943 89
+ 51 1322
= 1331 19945
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
imp 19952 12974
imp 19953 89
imp 2368 19954
imp 2158 19955
imp 19944 19956
imp 2304 19957
imp 19938 19958
imp 19371 19959
imp 19925 19960
imp 19914 19961
imp 19910 19962
all 19963
all 19964
all 19965
all 19966
spec 19967 607 1919
spec 19899 127 19968
spec 19819 17 19969
spec 19680 5 19970
spec 19534 1 19971
mp 19395 19972 1919
mp 3932 19973 1919
mp 19384 19974 1919
mp 19371 19975 1919
mp 19367 19976 1919
mp 19354 19977 1919
mp 19341 19978 1919
mp 2158 19979 1919
mp 2368 19980 1919
mp 2413 19331 19981
mp 2390 1919 19982
intro 19983
gen 19984
mp 2370 2389 19985
intro 19986
dne 19987
mp 1730 1919 19988
intro 19989
gen 19990
mp 2306 2325 19991
intro 19992
dne 19993
intro 19994
+ 142 51
= 19996 321
= 184 17148
imp 19998 89
all 19999
imp 20000 89
imp 20001 1956
all 20002
all 20003
s 2088
s 20005
* 20006 5
s 20007
= 3051 20008
imp 20009 89
all 20010
imp 20011 89
* 1 20008
+ 20013 785
= 17 20014
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 20012 20019
imp 20020 89
imp 20021 89
imp 20004 20022
imp 20023 89
imp 20024 89
imp 301 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
= 59 614
imp 20034 89
all 20035
imp 20036 89
= 1 607
imp 1892 20038
imp 20037 20039
all 20040
imp 20041 89
imp 3280 20042
imp 20043 89
= 2180 607
imp 20045 89
all 20046
imp 20047 89
= 184 17373
imp 20049 89
all 20050
imp 20051 89
imp 20052 1956
all 20053
all 20054
s 16937
* 20056 5
s 20057
= 760 20058
imp 20059 89
all 20060
imp 20061 89
* 1 20058
+ 20063 127
= 17 20064
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 20062 20069
imp 20070 89
imp 20071 89
imp 20055 20072
imp 20073 89
imp 20074 89
imp 301 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
+ 321 51
= 20084 1
= 51 321
imp 2281 20086
= 2293 607
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
imp 2291 20092
imp 20093 89
imp 2287 20094
imp 20095 89
imp 20087 20096
imp 20097 89
imp 20085 20098
imp 20083 20099
imp 20048 20100
imp 20044 20101
s 884
= 184 20103
imp 20104 89
all 20105
imp 20106 89
imp 20107 1956
all 20108
all 20109
s 895
* 20111 5
s 20112
= 760 20113
imp 20114 89
all 20115
imp 20116 89
* 1 20113
+ 20118 127
= 17 20119
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
imp 20117 20124
imp 20125 89
imp 20126 89
imp 20110 20127
imp 20128 89
imp 20129 89
imp 301 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
= 16860 1
imp 20139 19354
imp 20138 20140
imp 3932 20141
imp 19395 20142
all 20143
= 2180 127
imp 20145 89
all 20146
imp 20147 89
+ 17 51
= 20149 1
= 51 17
imp 2281 20151
= 2293 127
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
imp 2291 20157
imp 20158 89
imp 2287 20159
imp 20160 89
imp 20152 20161
imp 20162 89
imp 20150 20163
imp 20138 20164
imp 20148 20165
imp 1898 20166
all 20167
all 20168
+ 127 51
* 2179 5
= 20170 20171
+ 1 51
= 20173 1925
imp 20174 2246
imp 20172 20175
imp 13680 20176
imp 588 20177
all 20178
all 20179
all 20180
all 20181
all 20169
imp 20183 89
imp 20182 20184
mp 20183 1919 1919
intro 20186
intro 20187
mp 20185 1919 20188
intro 20189
dne 20190
spec 20169 142 20191
spec 20144 614 20192
spec 20102 321 20193
mp 19910 20194 1919
mp 19914 20195 1919
mp 20033 20196 1919
mp 19997 20197 1919
mp 2304 19995 20198
intro 20199
+ 2279 51
= 19996 20201
s 7625
+ 20203 1
= 2248 20204
= 321 20203
imp 20205 20206
= 2265 8
= 607 5
imp 20208 20209
all 20210
spec 40 142 1919
spec 20211 2279 20212
spec 20207 51 20213
* 2179 607
* 2179 614
= 20216 1
* 285 7766
* 285 19701
= 20219 1
+ 5 51
* 285 20221
* 285 20149
= 20223 1
+ 51 13919
+ 51 20225
+ 20203 51
= 1 20227
= 20227 1
+ 20225 51
+ 17 17
+ 51 20231
+ 20232 51
= 20233 1
+ 13919 51
+ 51 20235
+ 20231 51
+ 51 20237
= 20238 246
= 20237 1
+ 5 3873
+ 17 246
+ 51 25
= 20242 20243
+ 127 8
+ 5 128
= 20245 20246
all 20247
spec 34 5 1919
spec 20248 51 20249
spec 20244 5 20250
+ 5 20221
+ 17 20149
= 20253 25
= 25 42
spec 15 5 1919
spec 20255 51 20256
refl 20252
law 20258
subst 20254 20221 3873 20257 20259
+ 20231 1
+ 17 25
= 20261 20262
= 174 20245
all 20264
spec 23 5 1919
spec 20265 5 20266
spec 20263 51 20267
subst 20240 20252 20241 20260 20268
subst 20240 20241 20225 20251 20269
refl 20236
law 20271
subst 20239 20235 20225 20270 20272
+ 20232 1
+ 51 20261
= 20274 20275
spec 3877 13919 3878
spec 20276 51 20277
subst 20234 20236 20226 20273 20278
= 20227 20173
= 20203 1
s 13919
= 1 20237
+ 13919 0
s 20284
+ 20231 0
s 20286
= 20287 208
add0 13919
law 20289
refl 20285
law 20291
subst 20288 20284 13919 20290 20292
addS 13919 0
law 20294
subst 20240 20285 20282 20293 20295
refl 20235
law 20297
subst 20283 20235 20282 20296 20298
= 20203 208
refl 2279
law 20301
subst 20300 1925 13919 13949 20302
subst 20281 20282 20235 20299 20303
subst 20281 20235 20225 20270 20304
refl 20201
law 20306
subst 20280 2279 20225 20305 20307
subst 20229 20230 20226 20279 20308
subst 20228 20201 20226 20309 20307
* 3865 3873
* 3865 18594
= 20312 1
+ 3873 3873
+ 18594 18594
= 20315 1
+ 51 20241
+ 17 18594
+ 51 20318
= 20319 246
refl 20317
law 20321
subst 20320 20241 20225 20251 20322
+ 18594 1
= 20324 20243
spec 3877 5 3878
spec 20325 3873 20326
subst 20316 20317 20226 20323 20327
* 51 3873
+ 20329 20329
* 51 18594
+ 20331 20331
= 20332 1
+ 3873 20329
+ 18594 20331
= 20335 20324
= 20331 1
+ 14227 287
+ 14227 13926
= 20339 1
+ 51 287
+ 51 13926
= 20342 246
refl 20341
law 20344
subst 20343 287 5 13932 20345
= 20339 13936
refl 20338
law 20348
subst 20347 14227 51 14232 20349
subst 20340 20341 3873 20346 20350
spec 16331 5 16332
subst 20337 20338 3873 20351 20352
refl 20334
law 20354
subst 20336 20329 3873 20353 20355
+ 1 20331
= 20332 20357
refl 20330
law 20359
subst 20358 20329 3873 20353 20360
subst 20333 20334 20314 20356 20361
spec 10461 3873 10467
subst 20313 20330 20314 20362 20363
subst 20313 20314 20226 20328 20364
* 3865 20221
* 3865 20149
= 20367 10459
refl 20366
law 20369
subst 20368 20221 3873 20257 20370
* 1 20149
= 20223 20372
refl 20222
law 20374
subst 20373 285 3865 3914 20375
subst 20224 20366 20311 20371 20376
subst 20224 20311 20226 20365 20377
subst 20224 20226 20201 20310 20378
= 20219 2203
= 1 20149
= 1 19701
refl 7766
law 20383
subst 20382 7766 6 1919 20384
= 1 183
= 183 1
+ 5 0
s 20388
+ 17 0
s 20390
= 20391 208
add0 5
law 20393
refl 20389
law 20395
subst 20392 20388 5 20394 20396
addS 5 0
law 20398
subst 20150 20389 6 20397 20399
refl 20221
law 20401
subst 20381 20221 6 20400 20402
subst 20387 20221 3873 20257 20403
refl 6
law 20405
subst 20386 6 3873 20404 20406
subst 20150 3873 6 20407 20257
subst 20150 6 7766 20385 20408
subst 20381 20221 7766 20409 20402
refl 20218
law 20411
subst 20380 7766 20221 20410 20412
subst 20220 20222 20201 20379 20413
+ 607 607
+ 607 20415
+ 607 20416
= 1 20219
* 3865 20415
+ 614 614
* 3865 20420
= 20421 1
+ 20415 20415
+ 20420 1
+ 614 16861
= 20424 20425
+ 785 5
+ 20427 1
+ 785 8
= 20428 20429
all 20430
spec 23 607 1919
spec 20431 607 20432
spec 20426 20415 20433
* 51 20415
+ 20435 20435
* 51 20420
+ 20437 20437
= 20438 1
+ 20415 20435
+ 20420 20437
= 20441 20424
= 20437 1
+ 14638 14638
+ 15083 15083
= 20445 1
+ 607 14638
+ 614 15083
= 20448 16861
spec 56 607 1919
refl 20447
law 20451
subst 20449 14638 607 20450 20452
+ 1 15083
= 20445 20454
refl 20444
law 20456
subst 20455 14638 607 20450 20457
subst 20446 20447 20415 20453 20458
* 51 16861
+ 15083 55
= 20460 20461
spec 13258 607 13259
spec 20462 607 20463
subst 20443 20444 20415 20459 20464
refl 20440
law 20466
subst 20442 20435 20415 20465 20467
+ 1 20437
= 20438 20469
refl 20436
law 20471
subst 20470 20435 20415 20465 20472
subst 20439 20440 20423 20468 20473
spec 10461 20415 10467
subst 20422 20436 20423 20474 20475
subst 20422 20423 20417 20434 20476
* 3865 7766
* 3865 19701
= 20479 10459
= 19701 1
* 3865 607
* 3865 614
= 20483 1
spec 10461 607 10467
subst 20484 20444 20415 20459 20485
* 1 614
= 19701 20487
subst 20488 285 3865 3914 20384
subst 20481 20482 20415 20486 20489
refl 20478
law 20491
subst 20480 7766 20415 20490 20492
* 1 19701
= 20219 20494
subst 20495 285 3865 3914 20412
subst 20220 20478 20419 20493 20496
subst 20220 20419 20417 20477 20497
subst 20418 20218 20417 20498 20412
* 13299 607
* 13299 614
= 20501 1
* 3866 607
+ 14638 20503
* 3866 614
+ 15083 20505
= 20506 1
+ 607 20503
+ 614 20505
= 20509 16861
= 20505 1
+ 14638 20482
+ 15083 20483
= 20513 1
+ 607 20482
+ 614 20483
= 20516 16861
refl 20515
law 20518
subst 20517 20482 20415 20486 20519
+ 1 20483
= 20513 20521
refl 20512
law 20523
subst 20522 14638 607 20450 20524
subst 20514 20515 20416 20520 20525
spec 13329 607 13330
subst 20511 20512 20416 20526 20527
refl 20508
law 20529
subst 20510 20503 20416 20528 20530
+ 1 20505
= 20506 20532
refl 20504
law 20534
subst 20533 14638 607 20450 20535
subst 20507 20508 20417 20531 20536
spec 13344 607 13345
subst 20502 20504 20417 20537 20538
= 20216 20487
refl 20215
law 20541
subst 20540 2179 13299 13384 20542
subst 20217 20500 20417 20539 20543
subst 20217 20417 20218 20499 20544
subst 20217 20218 20201 20414 20545
= 607 1
* 607 285
* 20548 285
* 614 285
* 20550 285
= 20551 1
= 1 20216
subst 20553 20215 20417 20544 20542
* 20415 3865
* 20420 3865
= 20556 1
* 607 3865
+ 20558 20558
* 614 3865
+ 20560 20560
= 20561 1
+ 20415 20558
+ 20420 20560
= 20564 20424
= 20560 1
* 607 51
+ 20567 20567
* 614 51
+ 20569 20569
= 20570 1
+ 607 20567
+ 614 20569
= 20573 16861
spec 53 607 1919
refl 20572
law 20576
subst 20574 20567 607 20575 20577
+ 1 20569
= 20570 20579
refl 20568
law 20581
subst 20580 20567 607 20575 20582
subst 20571 20572 20415 20578 20583
* 614 246
+ 20569 7298
= 20585 20586
* 785 8
+ 2391 2393
= 20588 20589
all 20590
spec 74 607 1919
spec 20591 51 20592
spec 20587 51 20593
subst 20566 20568 20415 20584 20594
refl 20563
law 20596
subst 20565 20558 20415 20595 20597
+ 1 20560
= 20561 20599
refl 20559
law 20601
subst 20600 20558 20415 20595 20602
subst 20562 20563 20423 20598 20603
* 20420 1
+ 7298 7298
= 20605 20606
* 20427 1
+ 2393 59
= 20608 20609
all 20610
spec 80 607 1919
spec 20611 607 20612
spec 20607 3865 20613
subst 20557 20559 20423 20604 20614
subst 20557 20423 20417 20434 20615
* 20415 285
* 20420 285
= 20618 20605
refl 20617
law 20620
subst 20619 285 3865 3914 20621
= 20551 13465
= 20550 1
= 20550 7298
refl 20548
law 20626
subst 20625 285 3865 3914 20627
subst 20624 20558 20415 20595 20628
refl 20549
law 20630
subst 20623 20548 20415 20629 20631
subst 20552 20617 20555 20622 20632
subst 20552 20555 20417 20616 20633
subst 20552 20417 20215 20554 20634
* 11310 285
s 20636
+ 20637 1
= 20638 20008
imp 20639 89
all 20640
imp 20641 89
+ 20013 20636
= 17 20643
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 20642 20648
imp 20649 89
imp 20650 89
imp 20004 20651
imp 20652 89
imp 20653 89
imp 301 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
= 8785 20058
imp 20663 89
all 20664
imp 20665 89
+ 20063 818
= 17 20667
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
imp 20666 20672
imp 20673 89
imp 20674 89
imp 20055 20675
imp 20676 89
imp 20677 89
imp 301 20678
imp 20679 89
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
imp 20083 20547
imp 20686 20687
= 184 17600
imp 20689 89
all 20690
imp 20691 89
imp 20692 1956
all 20693
all 20694
s 17148
* 20696 5
s 20697
= 657 20698
imp 20699 89
all 20700
imp 20701 89
* 1 20698
+ 20703 142
= 17 20704
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
imp 20702 20709
imp 20710 89
imp 20711 89
imp 20695 20712
imp 20713 89
imp 20714 89
imp 301 20715
imp 20716 89
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
= 760 20698
imp 20724 89
all 20725
imp 20726 89
+ 20703 127
= 17 20728
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
imp 20727 20733
imp 20734 89
imp 20735 89
imp 20695 20736
imp 20737 89
imp 20738 89
imp 301 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 119
imp 20723 20748
all 20749
spec 13684 3485 13685
spec 20750 321 20751
spec 20688 20549 20752
mp 20033 20753 1919
= 184 3474
imp 20755 89
all 20756
imp 20757 89
imp 20758 1956
all 20759
all 20760
s 11310
+ 20762 1
* 20005 5
s 20764
= 20763 20765
imp 20766 89
all 20767
imp 20768 89
* 1 20765
+ 20770 11310
= 17 20771
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
imp 20769 20776
imp 20777 89
imp 20778 89
imp 20761 20779
imp 20780 89
imp 20781 89
imp 301 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
= 184 2565
imp 20791 89
all 20792
imp 20793 89
imp 20794 1956
all 20795
all 20796
= 760 16954
imp 20798 89
all 20799
imp 20800 89
+ 16959 127
= 17 20802
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20801 20807
imp 20808 89
imp 20809 89
imp 20797 20810
imp 20811 89
imp 20812 89
imp 301 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
= 13104 20058
imp 20822 89
all 20823
imp 20824 89
+ 20063 13102
= 17 20826
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 20825 20831
imp 20832 89
imp 20833 89
imp 20055 20834
imp 20835 89
imp 20836 89
imp 301 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20821 20845
spec 13162 1960 13163
spec 20846 20548 20847
= 8785 2090
imp 20849 89
all 20850
imp 20851 89
+ 2095 818
= 17 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 20852 20858
imp 20859 89
imp 20860 89
imp 2087 20861
imp 20862 89
imp 20863 89
imp 301 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 8122 1956
all 20873
all 20874
= 760 19042
imp 20876 89
all 20877
imp 20878 89
+ 19047 127
= 17 20880
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
imp 20879 20885
imp 20886 89
imp 20887 89
imp 20875 20888
imp 20889 89
imp 20890 89
imp 301 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
= 13104 16954
imp 20900 89
all 20901
imp 20902 89
+ 16959 13102
= 17 20904
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 20903 20909
imp 20910 89
imp 20911 89
imp 20797 20912
imp 20913 89
imp 20914 89
imp 301 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20899 20923
spec 13162 614 13163
spec 20924 607 20925
mp 20872 20926 1919
mp 20790 20848 20927
mp 20662 20754 20928
subst 20547 20549 20215 20635 20929
subst 20085 321 20215 20930 1919
subst 20085 20215 20201 20546 20931
mp 20202 20214 20932
mp 2280 20200 20933
mp 1546 1919 20934
intro 20935
gen 20936
mp 2258 2278 20937
intro 20938
dne 20939
intro 20940
mp 2237 1919 1919
intro 20942
intro 20943
mp 2239 1919 20944
intro 20945
dne 20946
mp 2237 20941 20947
intro 20948
mp 2208 1919 1919
intro 20950
intro 20951
mp 2239 1919 20952
intro 20953
dne 20954
mp 2208 20949 20955
intro 20956
mp 2240 1919 1919
intro 20958
intro 20959
mp 2242 1919 20960
intro 20961
dne 20962
mp 2240 20957 20963
intro 20964
mp 2202 1919 1919
intro 20966
intro 20967
mp 2242 1919 20968
intro 20969
dne 20970
mp 2202 20965 20971
intro 20972
mp 2243 1919 1919
intro 20974
intro 20975
mp 2245 1919 20976
intro 20977
dne 20978
mp 2243 20973 20979
intro 20980
mp 2184 1919 1919
intro 20982
intro 20983
mp 2245 1919 20984
intro 20985
dne 20986
mp 2184 20981 20987
intro 20988
= 20173 1910
* 2179 321
= 20170 20991
= 3051 2022
imp 20993 89
all 20994
imp 20995 89
+ 2027 785
= 17 20997
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
imp 20996 21002
imp 21003 89
imp 21004 89
imp 2019 21005
imp 21006 89
imp 21007 89
imp 301 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
= 19996 20215
= 20173 7766
= 2191 321
imp 21019 89
imp 2190 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 1924 21025
imp 21026 89
imp 2186 21027
imp 21028 89
imp 19938 89
imp 2208 21030
imp 21031 89
imp 21032 89
imp 21029 21033
imp 21034 89
imp 21035 89
imp 19914 21036
imp 21037 89
imp 21018 21038
imp 21017 21039
imp 20872 21040
imp 2744 21041
= 657 19042
imp 21043 89
all 21044
imp 21045 89
+ 19047 142
= 17 21047
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
imp 21046 21052
imp 21053 89
imp 21054 89
imp 20875 21055
imp 21056 89
imp 21057 89
imp 301 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
= 20084 20171
= 2191 607
imp 21068 89
imp 2190 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 1924 21074
imp 21075 89
imp 2186 21076
imp 21077 89
= 2211 321
imp 2213 21079
= 2226 607
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
imp 2224 21085
imp 21086 89
imp 2219 21087
imp 21088 89
imp 21080 21089
imp 21090 89
imp 21091 89
imp 2208 21092
imp 21093 89
imp 21094 89
imp 21078 21095
imp 21096 89
imp 21097 89
imp 20048 21098
imp 21099 89
imp 20174 21100
imp 21067 21101
imp 21066 21102
imp 2830 21103
all 21104
= 16860 20171
= 2191 614
imp 21107 89
imp 2190 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 1924 21113
imp 21114 89
imp 2186 21115
imp 21116 89
imp 19367 89
imp 2208 21118
imp 21119 89
imp 21120 89
imp 21117 21121
imp 21122 89
imp 21123 89
imp 3932 21124
imp 21125 89
imp 20174 21126
imp 21106 21127
imp 13680 21128
imp 588 21129
all 21130
all 21131
mp 20182 1919 1919
intro 21133
intro 21134
mp 20185 1919 21135
intro 21136
dne 21137
spec 20181 127 21138
spec 21132 607 21139
spec 21105 321 21140
spec 21042 1 21141
mp 2740 21142 1919
mp 21016 21143 1919
= 19996 1
= 321 1
* 321 285
* 21147 285
= 20549 1
+ 321 321
+ 321 21150
+ 321 21151
= 1 20215
= 20215 1
* 13299 321
= 20500 1
* 3866 321
+ 2535 21157
= 20504 1
+ 321 21157
= 20508 2265
= 20503 1
* 3865 321
+ 2535 21163
= 20512 1
+ 321 21163
= 20515 2265
= 20482 1
+ 2535 2535
= 20444 1
+ 321 2535
= 20447 2265
spec 56 321 1919
refl 21171
law 21174
subst 21172 2535 321 21173 21175
+ 1 14638
= 20444 21177
refl 21169
law 21179
subst 21178 2535 321 21173 21180
subst 21170 21171 21150 21176 21181
spec 10461 321 10467
subst 21168 21169 21150 21182 21183
refl 21166
law 21185
subst 21167 21163 21150 21184 21186
+ 1 20482
= 20512 21188
refl 21164
law 21190
subst 21189 2535 321 21173 21191
subst 21165 21166 21151 21187 21192
spec 13329 321 13330
subst 21162 21164 21151 21193 21194
refl 21160
law 21196
subst 21161 21157 21151 21195 21197
+ 1 20503
= 20504 21199
refl 21158
law 21201
subst 21200 2535 321 21173 21202
subst 21159 21160 21152 21198 21203
spec 13344 321 13345
subst 21156 21158 21152 21204 21205
* 1 607
= 20215 21207
refl 20991
law 21209
subst 21208 2179 13299 13384 21210
subst 21154 21155 21152 21206 21211
subst 21153 20991 21152 21212 21210
* 21150 3865
= 20555 1
+ 21150 21150
+ 20415 1
+ 607 2265
= 21217 21218
+ 614 5
+ 21220 1
+ 614 8
= 21221 21222
all 21223
spec 23 321 1919
spec 21224 321 21225
spec 21219 21150 21226
* 321 3865
+ 21228 21228
= 20559 1
+ 21150 21228
= 20563 21217
= 20558 1
* 321 51
+ 21234 21234
= 20568 1
+ 321 21234
= 20572 2265
spec 53 321 1919
refl 21237
law 21240
subst 21238 21234 321 21239 21241
+ 1 20567
= 20568 21243
refl 21235
law 21245
subst 21244 21234 321 21239 21246
subst 21236 21237 21150 21242 21247
* 607 246
+ 20567 1322
= 21249 21250
* 614 8
* 614 5
+ 21253 7298
= 21252 21254
all 21255
spec 74 321 1919
spec 21256 51 21257
spec 21251 51 21258
subst 21233 21235 21150 21248 21259
refl 21231
law 21261
subst 21232 21228 21150 21260 21262
+ 1 20558
= 20559 21264
refl 21229
law 21266
subst 21265 21228 21150 21260 21267
subst 21230 21231 21216 21263 21268
* 20415 1
+ 1322 1322
= 21270 21271
* 21220 1
+ 7298 59
= 21273 21274
all 21275
spec 80 321 1919
spec 21276 321 21277
spec 21272 3865 21278
subst 21215 21229 21216 21269 21279
subst 21215 21216 21152 21227 21280
* 21150 285
= 20617 21270
refl 21282
law 21284
subst 21283 285 3865 3914 21285
= 20549 13465
= 20548 1
= 20548 1322
refl 21147
law 21290
subst 21289 285 3865 3914 21291
subst 21288 21228 21150 21260 21292
refl 21148
law 21294
subst 21287 21147 21150 21293 21295
subst 21149 21282 21214 21286 21296
subst 21149 21214 21152 21281 21297
subst 21149 21152 20991 21213 21298
= 184 16937
imp 21300 89
all 21301
imp 21302 89
imp 21303 1956
all 21304
all 21305
* 785 285
* 21307 285
s 21308
+ 21309 1
s 3172
* 21311 5
s 21312
= 21310 21313
imp 21314 89
all 21315
imp 21316 89
* 1 21313
+ 21318 21308
= 17 21319
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
imp 21317 21324
imp 21325 89
imp 21326 89
imp 21306 21327
imp 21328 89
imp 21329 89
imp 301 21330
imp 21331 89
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
= 1961 21313
imp 21339 89
all 21340
imp 21341 89
+ 21318 614
= 17 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 21342 21348
imp 21349 89
imp 21350 89
imp 21306 21351
imp 21352 89
imp 21353 89
imp 301 21354
imp 21355 89
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
= 760 20008
imp 21363 89
all 21364
imp 21365 89
+ 20013 127
= 17 21367
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
imp 21366 21372
imp 21373 89
imp 21374 89
imp 20004 21375
imp 21376 89
imp 21377 89
imp 301 21378
imp 21379 89
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 21386 21146
imp 20033 21387
= 657 20058
imp 21389 89
all 21390
imp 21391 89
+ 20063 142
= 17 21393
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 21392 21398
imp 21399 89
imp 21400 89
imp 20055 21401
imp 21402 89
imp 21403 89
imp 301 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 20083 119
imp 21412 21413
all 21414
spec 13684 20103 13685
spec 21415 142 21416
spec 21388 21148 21417
mp 21362 21418 1919
= 184 11966
imp 21420 89
all 21421
imp 21422 89
imp 21423 1956
all 21424
all 21425
s 21307
+ 21427 1
= 21428 3189
imp 21429 89
all 21430
imp 21431 89
+ 3194 21307
= 17 21433
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
imp 21432 21438
imp 21439 89
imp 21440 89
imp 21426 21441
imp 21442 89
imp 21443 89
imp 301 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
= 760 20765
imp 21453 89
all 21454
imp 21455 89
+ 20770 127
= 17 21457
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
imp 21456 21462
imp 21463 89
imp 21464 89
imp 20761 21465
imp 21466 89
imp 21467 89
imp 301 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
= 13104 20008
imp 21477 89
all 21478
imp 21479 89
+ 20013 13102
= 17 21481
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 21480 21486
imp 21487 89
imp 21488 89
imp 20004 21489
imp 21490 89
imp 21491 89
imp 301 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21476 21500
spec 13162 884 13163
spec 21501 21147 21502
= 13104 20765
imp 21504 89
all 21505
imp 21506 89
+ 20770 13102
= 17 21508
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 21507 21513
imp 21514 89
imp 21515 89
imp 20761 21516
imp 21517 89
imp 21518 89
imp 301 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 2115 21527
spec 13162 607 13163
spec 21528 321 21529
mp 21016 21530 1919
mp 21452 21503 21531
mp 21338 21419 21532
subst 21146 21148 20991 21299 21533
subst 21145 142 20991 21534 1919
mp 20992 21144 21535
= 20221 1
= 1 7766
refl 1910
law 21539
subst 21538 1910 208 1919 21540
= 1 6
= 6 1
spec 15 1 1919
spec 14 51 21544
= 1 20221
+ 1 0
s 21547
= 20389 208
add0 1
law 21550
refl 21548
law 21552
subst 21549 21547 1 21551 21553
addS 1 0
law 21555
subst 21537 21548 208 21554 21556
refl 20173
law 21558
subst 21546 20173 208 21557 21559
subst 21543 20173 246 21545 21560
refl 208
law 21562
subst 21542 208 246 21561 21563
subst 21537 246 208 21564 21545
subst 21537 208 1910 21541 21565
mp 20990 21536 21566
mp 2246 20989 21567
mp 1566 1919 21568
intro 21569
gen 21570
mp 1913 2177 21571
intro 21572
dne 21573
intro 21574
intro 21575
intro 21576
intro 21577
intro 21578
intro 21579
intro 21580
gen 21581
gen 21582
gen 21583
gen 21584
gen 21585
gen 21586
intro 21587
intro 21588
intro 21589
intro 21590
intro 21591
intro 21592
intro 21593
intro 21594
intro 21595
imp 366 1450
imp 1450 366
imp 21598 89
imp 21597 21599
imp 592 1860
all 21601
imp 463 975
imp 381 21603
all 21604
= 59 161
imp 21606 89
all 21607
imp 21608 89
imp 21609 381
imp 381 21609
imp 21611 89
imp 21610 21612
imp 21613 89
imp 21605 21614
all 21615
spec 1886 5 1919
spec 21616 1 21617
spec 1884 17 21618
= 1 142
imp 1892 21620
imp 463 21621
all 21622
imp 21623 89
imp 7242 21624
mp 21623 1919 1919
intro 21626
intro 21627
mp 21625 1919 21628
intro 21629
dne 21630
spec 21622 1 21631
mp 592 21632 1919
mp 1892 21633 1919
subst 592 1 127 21634 1919
mp 1611 1919 21635
intro 21636
dne 21637
intro 21638
intro 21639
gen 21640
mp 21602 21619 21641
mp 21597 1919 1919
intro 21643
intro 21644
mp 21600 21642 21645
intro 21646
dne 21647
mp 366 21648 1919
intro 21649
intro 21650
mp 1901 1919 21651
= 1370 5
imp 21653 89
all 21654
imp 21655 89
= 1 69
= 70 13944
spec 66 5 1919
spec 21658 1 21659
refl 59
law 21661
subst 21657 59 64 21660 21662
= 1370 17
imp 21664 89
all 21665
imp 21666 89
= 1370 69
imp 21668 89
all 21669
imp 21670 89
imp 21667 21671
= 1258 17
imp 21673 89
all 21674
imp 21675 89
= 1258 69
imp 21677 89
all 21678
imp 21679 89
imp 21676 21680
all 21681
spec 369 17 1919
spec 21682 1 21683
spec 21672 5 21684
mp 1899 1919 1919
mp 1450 21685 21686
subst 21656 64 59 21663 21687
mp 366 1919 21688
intro 21689
= 1370 163
imp 21691 89
all 21692
imp 21693 89
imp 1611 21694
spec 21682 5 21683
spec 21695 1 21696
mp 362 21697 1919
mp 366 1919 21698
intro 21699
mp 1899 21690 21700
intro 21701
dne 21702
intro 21703
mp 1902 21652 21704
intro 21705
intro 21706
gen 21707
gen 21708
gen 21709
mp 1909 21596 21710
intro 21711
imp 1825 381
imp 381 1825
imp 21714 89
imp 21713 21715
= 59 7898
imp 21717 89
all 21718
imp 21719 89
imp 21720 511
imp 511 21720
imp 21722 89
imp 21721 21723
imp 21724 89
imp 21605 21725
imp 21609 592
imp 592 21609
imp 21728 89
imp 21727 21729
imp 21730 89
imp 1862 21731
all 21732
spec 1874 5 1919
spec 21733 17 21734
spec 21726 1 21735
mp 1878 21736 1919
mp 21713 1919 1919
intro 21738
intro 21739
mp 21716 21737 21740
intro 21741
dne 21742
* 5 17
= 358 1053
spec 66 17 1919
spec 21745 5 21746
subst 280 69 21744 21747 1919
mp 1825 21743 21748
intro 21749
mp 1879 1919 21750
= 1 444
refl 69
law 21753
subst 21752 69 21744 21747 21754
= 70 127
imp 21756 89
all 21757
imp 21758 89
= 70 163
imp 21760 89
all 21761
imp 21762 89
imp 21759 21763
spec 369 1 1919
spec 368 5 21765
spec 21764 17 21766
mp 381 21767 1919
subst 280 21744 69 21755 21768
intro 21769
mp 1880 21751 21770
intro 21771
intro 21772
gen 21773
gen 21774
gen 21775
mp 1887 21712 21776
intro 21777
spec 53 17 1919
= 59 163
imp 21780 89
all 21781
imp 21782 89
imp 511 1847
imp 381 21784
all 21785
imp 21786 89
imp 1843 21787
imp 21788 89
imp 21789 89
imp 97 21790
imp 21791 89
= 55 127
imp 21793 89
all 21794
imp 21795 89
imp 592 1847
imp 511 21797
all 21798
imp 21799 89
imp 21796 21800
imp 21801 89
imp 21802 89
imp 1843 21803
imp 21804 89
= 59 1677
imp 21806 89
all 21807
imp 21808 89
* 142 51
= 59 21810
imp 21811 89
all 21812
imp 21813 89
imp 21809 21814
imp 21609 21815
imp 21805 21816
= 55 142
imp 21818 89
all 21819
imp 21820 89
imp 463 1847
imp 592 21822
all 21823
imp 21824 89
imp 21821 21825
imp 21826 89
imp 21827 89
imp 21796 21828
imp 21829 89
= 59 13956
imp 21831 89
all 21832
imp 21833 89
imp 1821 21834
imp 1825 21835
imp 21830 21836
all 21837
imp 1803 592
imp 463 21839
all 21840
imp 21841 89
imp 1795 21842
imp 21843 89
imp 21844 89
imp 1799 21845
imp 21846 89
imp 1817 1825
imp 1821 21848
imp 21847 21849
all 21850
all 21851
spec 1832 1 1919
spec 1831 5 21853
spec 21852 51 21854
spec 21838 17 21855
spec 21817 1 21856
spec 1858 1 1919
spec 1857 5 21858
mp 1862 21859 1919
mp 21792 21857 21860
= 13944 70
spec 21781 17 1919
= 1 163
spec 21745 1 21746
refl 70
law 21866
subst 21864 70 13944 21865 21867
mp 21862 21863 21868
intro 21869
mp 21783 21861 21870
mp 1866 21871 1919
subst 280 13956 17 21779 21872
intro 21873
mp 1867 1919 21874
= 70 142
imp 21876 89
all 21877
imp 21878 89
= 70 1368
imp 21880 89
all 21881
imp 21882 89
imp 21879 21883
spec 368 17 21765
spec 21884 5 21885
mp 511 21886 1919
intro 21887
mp 1868 21875 21888
intro 21889
intro 21890
gen 21891
gen 21892
gen 21893
mp 1875 21778 21894
intro 21895
spec 97 5 1919
mp 1843 1919 21897
spec 97 1 1919
mp 97 1919 21899
spec 1835 1 1919
spec 1834 51 21901
spec 21601 1 1919
mp 511 21903 1919
mp 381 21904 1919
mp 975 21902 21905
intro 21906
intro 21907
gen 21908
mp 1850 21900 21909
intro 21910
mp 1853 21898 21911
intro 21912
intro 21913
gen 21914
gen 21915
mp 1859 21896 21916
intro 21917
spec 92 5 1919
subst 1450 5 1 1919 21919
intro 21920
gen 21921
gen 21922
mp 1836 21918 21923
intro 21924
imp 1566 89
* 127 607
= 59 21927
imp 21928 89
all 21929
imp 21930 89
= 59 892
imp 21932 89
all 21933
imp 21934 89
* 142 614
= 59 21936
imp 21937 89
all 21938
imp 21939 89
= 59 7981
imp 21941 89
all 21942
imp 21943 89
imp 21944 381
imp 21940 21945
all 21946
imp 21947 89
imp 21935 21948
imp 21949 89
imp 21950 89
imp 21931 21951
imp 21952 89
imp 21953 89
all 21954
* 321 785
= 59 21956
imp 21957 89
all 21958
imp 21959 89
imp 21960 1586
all 21961
imp 21962 89
imp 381 21963
imp 21964 89
imp 21965 89
imp 21940 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
* 5 127
* 5 142
spec 1770 21973 1919
spec 21971 21972 21974
= 70 7898
imp 21976 89
all 21977
imp 21978 89
= 358 892
imp 21980 89
all 21981
imp 21982 89
= 358 21927
imp 21984 89
all 21985
imp 21986 89
mp 21950 1919 1919
intro 21988
intro 21989
mp 21952 1919 21990
intro 21991
dne 21992
mp 21947 1919 1919
intro 21994
intro 21995
mp 21949 21993 21996
intro 21997
dne 21998
spec 21946 17 21999
= 1813 1813
spec 21985 321 1919
refl 1813
law 22003
mp 22001 22002 22004
intro 22005
mp 21987 22000 22006
= 1406 1406
spec 21981 142 1919
refl 1406
law 22010
mp 22008 22009 22011
intro 22012
mp 21983 22007 22013
= 358 7202
imp 22015 89
all 22016
imp 22017 89
= 70 7202
imp 22019 89
all 22020
imp 22021 89
imp 1450 21656
imp 1611 22023
= 1258 5
imp 22025 89
all 22026
imp 22027 89
imp 280 22028
imp 21676 22029
all 22030
spec 1775 17 1919
spec 22031 5 22032
spec 22024 7898 22033
= 358 7981
imp 22035 89
all 22036
imp 22037 89
= 358 21936
imp 22039 89
all 22040
imp 22041 89
* 321 614
= 59 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 511
imp 21960 22048
= 70 7981
imp 22050 89
all 22051
imp 22052 89
all 22049
imp 22054 89
imp 22053 22055
= 70 21936
imp 22057 89
all 22058
imp 22059 89
imp 22056 89
imp 22061 89
imp 22060 22062
mp 22061 1919 1919
intro 22064
intro 22065
mp 22063 1919 22066
intro 22067
dne 22068
mp 22054 1919 1919
intro 22070
intro 22071
mp 22056 22069 22072
intro 22073
dne 22074
spec 22049 17 22075
mp 22042 22076 1919
mp 22038 22077 1919
mp 362 22034 22078
= 59 9151
imp 22080 89
all 22081
imp 22082 89
* 14157 1
= 22084 1256
imp 22085 89
all 22086
imp 22087 89
imp 280 22088
* 12537 1
= 22090 1320
imp 22091 89
all 22092
imp 22093 89
imp 280 22094
all 22095
spec 1784 127 1919
spec 22096 1 22097
spec 22089 142 22098
imp 20037 1803
imp 19388 22100
= 1258 607
imp 22102 89
all 22103
imp 22104 89
all 22101
imp 22106 89
imp 22105 22107
= 1258 614
imp 22109 89
all 22110
imp 22111 89
imp 22108 89
imp 22113 89
imp 22112 22114
mp 22113 1919 1919
intro 22116
intro 22117
mp 22115 1919 22118
intro 22119
dne 22120
mp 22106 1919 1919
intro 22122
intro 22123
mp 22108 22121 22124
intro 22125
dne 22126
spec 22101 1 22127
* 1368 1
= 22129 21936
imp 22130 89
all 22131
imp 22132 89
imp 1730 89
imp 2390 89
imp 22088 280
imp 22135 22136
imp 3959 89
imp 22094 280
imp 22138 22139
all 22140
spec 1790 127 1919
spec 22141 1 22142
spec 22137 607 22143
mp 22134 22144 1919
= 1 1368
refl 358
law 22147
subst 22146 358 5 1919 22148
mp 22060 1919 1919
intro 22150
intro 22151
mp 22063 1919 22152
intro 22153
dne 22154
subst 21960 5 358 22149 22155
mp 22133 22145 22156
mp 20037 22128 22157
= 22129 7981
imp 22159 89
all 22160
imp 22161 89
spec 22137 321 22143
mp 22134 22163 1919
mp 22053 1919 1919
intro 22165
intro 22166
mp 22056 22069 22167
intro 22168
dne 22169
subst 22047 5 358 22149 22170
mp 22162 22164 22171
mp 1803 22158 22172
mp 463 22099 22173
subst 22083 358 5 1919 22174
mp 22022 22079 22175
mp 22018 1919 22176
intro 22177
gen 22178
mp 1449 22014 22179
intro 22180
dne 22181
mp 21979 1919 22182
intro 22183
gen 22184
mp 21955 21975 22185
intro 22186
dne 22187
mp 1825 1919 22188
intro 22189
= 1 1408
= 1053 0
refl 5
law 22193
subst 1567 5 0 1919 22194
spec 49 17 1919
subst 22192 0 5 22195 22196
refl 21744
law 22198
subst 22191 21744 0 22197 22199
spec 102 1 1919
subst 280 0 21744 22200 22201
mp 1825 1919 22202
intro 22203
mp 21926 22190 22204
intro 22205
dne 22206
intro 22207
intro 22208
intro 22209
gen 22210
gen 22211
gen 22212
gen 22213
gen 22214
mp 1833 21925 22215
intro 22216
spec 360 1 1919
= 142 208
imp 22219 89
all 22220
spec 213 127 1919
mp 22134 22222 1919
= 163 17
* 163 208
= 22225 235
* 161 208
* 127 208
= 22227 22228
= 161 127
imp 22229 22230
* 1133 208
= 22232 236
= 1133 5
imp 22233 22234
all 22235
spec 244 163 1919
spec 22236 17 22237
spec 22231 1 22238
* 161 1
= 22240 358
* 161 321
= 22242 1
* 1677 5
* 7201 17
= 22245 1
* 1 321
= 1258 22247
spec 66 142 1919
spec 22248 17 22249
subst 22246 161 1406 22250 1919
* 5 7898
= 1 22245
* 7898 5
* 7202 17
= 22255 1
* 127 21973
* 142 1813
= 22258 1
* 21972 142
* 1406 1
* 17 1370
= 22261 22262
* 163 1
* 127 59
= 22264 22265
all 22266
spec 86 5 1919
spec 22267 127 22268
spec 22263 142 22269
* 163 142
= 22242 22247
* 1 142
= 1370 22273
spec 66 127 1919
spec 22274 5 22275
refl 22271
law 22277
subst 22272 163 21972 22276 22278
= 1 22242
* 142 70
= 22240 22281
* 1256 1
* 321 59
= 22283 22284
all 22285
spec 86 127 1919
spec 22286 5 22287
spec 22282 142 22288
subst 22280 22271 22257 22289 22278
subst 22259 22271 22260 22279 22290
subst 22259 22260 22252 22270 22291
* 127 1368
* 142 14157
= 22294 1370
spec 22248 5 22249
refl 22293
law 22297
subst 22295 1368 21973 22296 22298
* 7202 1
* 142 1258
= 22300 22301
spec 22286 142 22287
spec 22302 5 22303
subst 22256 22293 22257 22299 22304
subst 22256 22257 22252 22292 22305
= 22245 13944
spec 22248 127 22249
refl 22244
law 22309
subst 22307 1677 7898 22308 22310
subst 22246 22254 22252 22306 22311
subst 22253 22244 22252 22312 22310
subst 22243 22260 22252 22270 22279
subst 22243 22252 22244 22313 22314
subst 22243 22244 1406 22251 22315
subst 22241 142 208 1919 22316
mp 22226 22239 22317
mp 22224 1919 22318
intro 22319
gen 22320
mp 22221 22223 22321
intro 22322
dne 22323
mp 277 22218 22324
intro 22325
mp 362 1919 22326
intro 22327
gen 22328
mp 1780 1919 22329
intro 22330
dne 22331
intro 22332
intro 22333
gen 22334
gen 22335
gen 22336
mp 1791 22217 22337
intro 22338
* 1677 1
= 22340 161
imp 22341 89
all 22342
imp 22343 89
spec 22342 1 1919
= 22244 1
* 127 70
* 142 163
= 22348 1370
refl 22347
law 22350
subst 22349 70 5 1919 22351
* 1 1408
= 1 22348
= 22348 1
* 127 13944
* 142 21972
= 22357 1
* 1 444
* 5 1677
= 22360 59
spec 22274 17 22275
refl 22359
law 22363
subst 22361 444 1408 22362 22364
* 1053 17
* 21973 1
* 5 1370
= 22367 22368
spec 86 1 1919
spec 85 127 22370
spec 22369 17 22371
* 358 17
* 1368 127
= 22374 1053
spec 22274 1 22275
refl 22373
law 22377
subst 22375 358 1053 22376 22378
= 1 22374
* 142 59
= 22129 22381
spec 22286 1 22287
spec 22382 17 22383
subst 22380 22373 22356 22384 22378
subst 22358 22373 22366 22379 22385
subst 22358 22366 22359 22372 22386
subst 22358 22359 22353 22365 22387
subst 22349 70 13944 21865 22351
subst 22355 22356 22353 22388 22389
subst 22354 22347 22353 22390 22351
* 1408 1
= 22254 1
* 17 1053
= 22257 1
* 13944 127
* 21972 1
* 5 358
= 22397 22398
spec 85 17 22370
spec 22399 127 22400
* 70 127
= 22271 22273
refl 22402
law 22404
subst 22403 70 13944 21865 22405
= 1 22271
all 22382
spec 86 17 1919
spec 22408 1 22409
spec 22266 127 22410
subst 22407 22402 22394 22411 22405
subst 22395 22402 22396 22406 22412
subst 22395 22396 22353 22401 22413
* 17 358
= 22293 358
refl 22415
law 22417
subst 22416 358 1053 22376 22418
* 7898 1
* 127 1370
= 22420 22421
spec 22408 127 22409
spec 22422 1 22423
subst 22393 22415 22394 22419 22424
subst 22393 22394 22353 22414 22425
= 22244 64
refl 1777
law 22428
subst 22427 444 1408 22362 22429
subst 22346 22392 22353 22426 22430
subst 22346 22353 22347 22391 22431
subst 22346 22347 163 22352 22432
mp 1778 22345 22433
intro 22434
mp 22344 1919 22435
intro 22436
gen 22437
mp 279 1919 22438
intro 22439
dne 22440
intro 22441
gen 22442
gen 22443
gen 22444
mp 1785 22339 22445
intro 22446
= 1258 127
imp 22448 89
all 22449
imp 22450 89
= 22381 17
spec 22449 59 1919
* 321 69
= 22454 1
* 14157 5
= 22456 1
= 22456 64
refl 22129
law 22459
subst 22458 1368 127 1919 22460
subst 22457 358 17 1919 22461
= 1 22456
* 321 70
= 22084 22464
* 1320 1
* 607 59
= 22466 22467
all 22468
spec 86 142 1919
spec 22469 5 22470
spec 22465 1 22471
subst 22463 22129 22381 22472 22460
subst 22455 22129 17 22462 22473
mp 22452 22453 22474
intro 22475
mp 22451 1919 22476
intro 22477
gen 22478
mp 361 1919 22479
intro 22480
dne 22481
mp 21667 1919 22482
intro 22483
gen 22484
mp 361 1919 22485
intro 22486
dne 22487
intro 22488
intro 22489
gen 22490
gen 22491
gen 22492
mp 1776 22447 22493
intro 22494
= 25 17
imp 22496 89
all 22497
imp 22498 89
= 128 127
imp 22500 89
all 22501
imp 22502 89
imp 463 1586
all 22504
imp 22505 89
imp 381 22506
imp 22507 89
imp 22508 89
imp 592 22509
imp 22510 89
imp 22511 89
all 22512
imp 22513 89
imp 22503 22514
= 25 142
imp 22516 89
all 22517
imp 22518 89
imp 22519 1765
all 22520
spec 1768 5 1919
spec 22521 5 22522
spec 22515 1 22523
spec 107 5 1919
mp 22499 22524 22525
gen 22526
gen 22527
mp 1771 22495 22528
intro 22529
= 25 396
imp 22531 89
all 22532
imp 22533 89
imp 22534 1765
all 22535
all 22536
imp 1768 22537
all 22538
= 25 0
imp 22540 89
all 22541
imp 22542 89
imp 22543 1765
all 22544
all 22545
ind 1768
imp 511 1522
all 22548
imp 22549 89
imp 92 22550
imp 22551 89
imp 22552 89
imp 381 22553
imp 22554 89
spec 1763 1 1919
= 70 17
imp 22557 89
all 22558
imp 22559 89
imp 511 511
imp 381 22561
all 22562
imp 22563 89
imp 22560 22564
imp 22565 89
imp 22566 89
imp 280 22567
imp 22568 89
spec 1441 5 1919
mp 22543 22570 1919
subst 1567 5 0 22571 22194
spec 1530 1 1919
subst 22569 0 5 22572 22573
mp 22555 22556 22574
intro 22575
intro 22576
gen 22577
gen 22578
mp 22546 22547 22579
imp 1546 18183
= 1549 17
imp 22582 89
all 22583
imp 22584 89
imp 22585 89
imp 518 22586
imp 22587 89
imp 588 22588
imp 22589 89
imp 22581 22590
imp 22591 89
imp 22592 89
all 22593
spec 1584 1 1919
spec 1583 5 22595
imp 1756 89
all 22597
imp 22598 89
imp 1634 89
all 22600
= 25 321
imp 22602 89
all 22603
imp 22604 89
imp 22605 1765
imp 2262 1765
all 22607
spec 22608 1 1919
spec 22606 17 22609
= 7 656
imp 22611 89
all 22612
imp 22613 89
spec 372 1 1919
spec 371 127 22615
= 128 656
imp 22617 89
all 22618
imp 22619 89
imp 730 201
imp 1736 22621
= 760 17
imp 22623 89
all 22624
imp 22625 89
= 760 5
imp 22627 89
all 22628
imp 22629 89
imp 123 22630
imp 22626 22631
all 22632
spec 140 208 1919
spec 22633 17 22634
spec 22622 396 22635
mp 22589 1919 1919
intro 22637
intro 22638
mp 22591 1919 22639
intro 22640
dne 22641
= 0 17
imp 22643 89
= 0 1
imp 22645 89
imp 22646 250
imp 112 22647
spec 225 0 1919
spec 22648 17 22649
spec 112 17 1919
mp 2124 22650 22651
subst 206 0 17 1919 16168
mp 1546 1919 22653
intro 22654
mp 22644 22652 22655
mp 588 22642 22656
mp 518 1919 1919
intro 22658
intro 22659
mp 22587 22657 22660
intro 22661
dne 22662
mp 518 22636 22663
mp 22620 22664 1919
mp 22614 22616 22665
mp 459 22610 22666
imp 1803 1618
all 22668
imp 22669 89
imp 592 22670
imp 22671 89
imp 22672 89
imp 463 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
spec 22676 1 1919
= 17 127
imp 2390 22680
+ 1258 127
= 22682 142
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 1676 22687
imp 22688 89
imp 1236 22689
imp 22690 89
imp 22681 22691
imp 22692 89
imp 1803 381
imp 592 22694
all 22695
imp 22696 89
imp 463 22697
imp 22698 89
imp 22699 89
imp 511 22700
imp 22701 89
imp 22702 22675
imp 22693 22703
= 5 142
imp 3959 22705
+ 1322 17
= 22707 321
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 778 22712
imp 22713 89
imp 7472 22714
imp 22715 89
imp 22706 22716
imp 22717 89
imp 20037 381
imp 511 22719
all 22720
imp 22721 89
imp 1803 22722
imp 22723 89
imp 22724 89
imp 381 22725
imp 22726 89
imp 20037 22694
all 22728
imp 22729 89
imp 463 22730
imp 22731 89
imp 22732 89
imp 1803 22733
imp 22734 89
imp 22727 22735
imp 22718 22736
all 22737
imp 3960 1731
+ 7298 17
= 22740 127
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
imp 1006 22745
imp 22746 89
imp 2740 22747
imp 22748 89
imp 22739 22749
imp 22750 89
imp 19388 381
imp 511 22752
all 22753
imp 22754 89
imp 20037 22755
imp 22756 89
imp 22757 89
imp 381 22758
imp 22759 89
imp 19388 1595
all 22761
imp 22762 89
imp 511 22763
imp 22764 89
imp 22765 89
imp 20037 22766
imp 22767 89
imp 22760 22768
imp 22751 22769
all 22770
all 22771
spec 1761 127 1919
spec 22772 17 22773
spec 22738 5 22774
spec 22704 1 22775
mp 1748 22776 1919
mp 1634 22777 1919
mp 1756 22679 22778
intro 22779
mp 22678 1919 22780
intro 22781
gen 22782
mp 22601 22667 22783
intro 22784
dne 22785
mp 22599 1919 22786
intro 22787
gen 22788
mp 22594 22596 22789
intro 22790
dne 22791
mp 1765 1919 22792
intro 22793
subst 22569 0 5 22195 22573
mp 22555 22556 22795
intro 22796
mp 1765 1919 22797
intro 22798
mp 21926 22794 22799
intro 22800
dne 22801
intro 22802
gen 22803
gen 22804
intro 22805
gen 22806
mp 22539 22580 22807
mp 1769 22530 22808
intro 22809
imp 463 22694
all 22811
imp 22812 89
imp 463 22813
imp 22814 89
imp 22815 89
imp 592 22816
imp 22817 89
imp 22818 22675
imp 1803 1586
all 22820
imp 22821 89
imp 381 22822
imp 22823 89
imp 22824 89
imp 463 22825
imp 22826 89
imp 511 22694
all 22828
imp 22829 89
imp 463 22830
imp 22831 89
imp 22832 89
imp 381 22833
imp 22834 89
imp 22827 22835
all 22836
spec 1606 17 1919
spec 22837 127 22838
spec 22819 1 22839
+ 142 1258
= 1267 22841
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
all 22846
imp 22847 89
+ 142 1320
+ 321 1322
= 22849 22850
imp 22851 89
all 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22702 22818
imp 22857 22858
+ 321 21253
+ 127 7298
= 22860 22861
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 463 22719
all 22869
imp 22870 89
imp 1803 22871
imp 22872 89
imp 22873 89
imp 592 22874
imp 22875 89
imp 22876 22727
imp 22868 22877
all 22878
+ 127 2393
= 12817 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
all 22885
imp 22886 89
imp 592 22752
all 22888
imp 22889 89
imp 20037 22890
imp 22891 89
imp 22892 89
imp 511 22893
imp 22894 89
imp 22895 22760
imp 22887 22896
all 22897
all 22898
spec 1639 127 1919
spec 22899 5 22900
spec 22879 17 22901
spec 22859 1 22902
imp 2390 1547
+ 1258 5
= 22905 142
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
imp 1686 22910
imp 22911 89
imp 1236 22912
imp 22913 89
imp 22904 22914
imp 22915 89
= 12966 22850
imp 22917 89
all 22918
imp 22919 89
imp 22920 89
all 22921
imp 22922 89
imp 22916 22923
imp 1566 21620
= 1569 321
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
imp 474 22930
imp 22931 89
imp 256 22932
imp 22933 89
imp 22925 22934
imp 22935 89
+ 607 358
= 1357 22937
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22936 22944
all 22945
spec 1728 17 1919
spec 22946 127 22947
spec 22924 5 22948
mp 1748 22949 1919
mp 22848 22903 22950
mp 1634 22951 1919
mp 1626 22840 22952
intro 22953
intro 22954
gen 22955
gen 22956
gen 22957
gen 22958
mp 1762 22810 22959
intro 22960
imp 1546 206
+ 163 1
= 22963 142
imp 22964 89
imp 1645 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 588 22970
imp 22971 89
imp 22962 22972
imp 22973 89
imp 22974 89
all 22975
= 1532 321
imp 22977 89
imp 518 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 256 22983
imp 22984 89
imp 1663 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
spec 1671 17 1919
spec 22990 5 22991
+ 321 1370
= 1369 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
spec 22998 1 1919
+ 5 70
* 17 0
+ 127 23003
= 23002 23004
spec 1720 0 1919
= 1357 1
+ 163 17
= 23008 1
* 127 0
+ 142 23010
= 1 23011
= 23011 1
+ 127 0
add0 127
law 23015
= 23011 143
mul0 17
law 23018
refl 23004
law 23020
subst 23017 23003 0 23019 23021
subst 23013 23014 127 23016 23022
subst 23012 23004 127 23023 23021
= 5 127
imp 1546 23025
+ 358 17
= 23027 142
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
imp 835 23032
imp 23033 89
imp 588 23034
imp 23035 89
imp 23026 23036
imp 23037 89
imp 1730 1566
= 162 321
imp 23040 89
imp 1686 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 455 23046
imp 23047 89
imp 23039 23048
imp 23049 89
imp 1730 21620
= 7257 321
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 1645 23056
imp 23057 89
imp 455 23058
imp 23059 89
imp 23051 23060
imp 23061 89
imp 23062 22964
imp 23050 23063
imp 2390 1566
+ 14157 1
= 23066 607
imp 23067 89
imp 3284 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
imp 1236 23073
imp 23074 89
imp 23065 23075
imp 23076 89
imp 2390 19904
= 22905 607
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
imp 1686 23083
imp 23084 89
imp 1236 23085
imp 23086 89
imp 23078 23087
imp 23088 89
imp 23089 1688
imp 23077 23090
all 23091
= 1646 614
imp 23093 89
imp 1645 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 588 23099
imp 23100 89
imp 1641 23101
imp 23102 89
imp 1546 20038
= 1549 614
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
imp 518 23109
imp 23110 89
imp 588 23111
imp 23112 89
imp 23104 23113
imp 23114 89
= 1532 607
imp 23115 23116
imp 23103 23117
all 23118
all 23119
spec 1716 127 1919
spec 23120 17 23121
spec 23092 1 23122
spec 23064 5 23123
mp 22974 23124 1919
mp 23038 23125 1919
subst 23009 127 23004 23024 23126
+ 13944 5
= 1 23008
= 23008 42
refl 1569
law 23131
subst 23130 70 13944 21865 23132
subst 23129 1569 23128 23133 23132
+ 5 13944
spec 20255 13944 20256
= 1357 25
refl 23002
law 23138
subst 23137 70 13944 21865 23139
subst 23007 23135 23128 23136 23140
subst 23007 23128 1569 23134 23141
subst 23007 1569 23004 23127 23142
mp 23005 23006 23143
intro 23144
mp 1722 23001 23145
intro 23146
mp 23000 1919 23147
intro 23148
gen 23149
mp 22976 22992 23150
intro 23151
dne 23152
intro 23153
gen 23154
gen 23155
gen 23156
mp 1729 22961 23157
intro 23158
imp 1730 1546
+ 1677 1
= 23161 321
imp 23162 89
imp 1686 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 455 23168
imp 23169 89
imp 23160 23170
imp 23171 89
imp 23062 1650
imp 23172 23173
imp 455 23174
imp 23089 1691
imp 23077 23176
imp 1236 23177
all 23178
imp 23116 89
imp 518 23180
imp 23181 89
imp 23115 23182
imp 23103 23183
imp 588 23184
all 23185
all 23186
spec 1710 127 1919
spec 23187 17 23188
spec 23179 5 23189
spec 23175 1 23190
mp 588 23191 22656
mp 1657 23192 1919
mp 1560 23193 1919
mp 1533 1919 1919
intro 23195
intro 23196
mp 1535 23194 23197
intro 23198
dne 23199
mp 1533 1919 23200
intro 23201
= 540 1
mp 1548 1919 1919
intro 23204
intro 23205
mp 1559 1919 23206
intro 23207
dne 23208
mp 1546 23209 1919
spec 3 1 1919
= 540 13
= 444 1
* 0 5
spec 49 5 1919
= 444 13944
subst 23216 17 0 1919 21754
subst 23213 23214 0 23215 23217
refl 1532
law 23219
subst 23212 69 0 23218 23220
subst 23203 2 1 23211 23221
subst 23203 1 127 23210 23222
mp 1533 1919 23223
intro 23224
mp 1786 23202 23225
intro 23226
dne 23227
intro 23228
intro 23229
gen 23230
gen 23231
gen 23232
gen 23233
mp 1717 23159 23234
intro 23235
mp 1654 1919 1919
intro 23237
intro 23238
mp 1656 1919 23239
intro 23240
dne 23241
mp 588 23242 1919
= 540 142
imp 23244 89
imp 1736 23245
imp 23246 89
= 1737 321
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 1736 23252
imp 23253 89
imp 1676 23249
imp 23255 89
+ 7201 1
= 23257 607
imp 23258 89
imp 3284 23259
imp 23260 89
= 127 1
imp 1731 89
imp 23262 23263
+ 1677 5
= 23265 321
imp 23266 89
imp 606 23267
imp 23268 89
+ 7201 17
= 23270 607
imp 23271 89
imp 7476 23272
imp 23273 89
+ 1256 1
= 23275 607
imp 23276 89
imp 3284 23277
imp 23278 89
= 142 5
imp 23280 1694
imp 23281 89
imp 23279 23282
imp 23274 23283
= 657 614
imp 23285 89
all 23286
imp 23287 89
+ 9332 127
= 23289 614
imp 23290 89
imp 23288 23291
imp 23292 89
= 7 614
imp 23294 89
all 23295
imp 23296 89
+ 1320 1
= 23298 614
imp 23299 89
imp 23297 23300
imp 23301 89
= 321 5
imp 23262 89
imp 23303 23304
imp 23305 89
imp 23302 23306
imp 23293 23307
all 23308
* 614 607
+ 23310 17
= 23311 785
imp 23312 89
imp 3547 23313
imp 23314 89
+ 21253 1
= 23316 785
imp 23317 89
imp 3230 23318
imp 23319 89
imp 20209 1694
imp 23321 89
imp 23320 23322
imp 23315 23323
all 23324
all 23325
= 760 818
imp 23327 89
all 23328
imp 23329 89
+ 3551 17
= 23331 818
imp 23332 89
imp 23330 23333
imp 23334 89
+ 2391 1
= 23336 818
imp 23337 89
imp 7495 23338
imp 23339 89
imp 23340 1696
imp 23335 23341
all 23342
all 23343
all 23344
= 1678 1936
imp 23346 89
imp 1676 23347
imp 23348 89
= 1687 1936
imp 23350 89
imp 1686 23351
imp 23352 89
imp 23353 1696
imp 23349 23354
all 23355
all 23356
all 23357
all 23358
spec 1703 321 1919
spec 23359 142 23360
spec 23345 127 23361
spec 23326 5 23362
spec 23309 1 23363
spec 23284 17 23364
mp 23269 23365 1919
mp 23256 23366 1919
mp 1731 1919 1919
intro 23368
intro 23369
mp 23264 23367 23370
intro 23371
dne 23372
subst 23261 5 17 23373 1919
intro 23374
mp 1676 1919 1919
mp 23248 23376 1919
intro 23377
mp 23256 23375 23378
mp 1682 1919 23379
intro 23380
gen 23381
mp 23250 1919 23382
intro 23383
dne 23384
intro 23385
mp 23251 1919 1919
intro 23387
intro 23388
mp 23253 1919 23389
intro 23390
dne 23391
mp 23251 23386 23392
intro 23393
mp 1736 1919 1919
intro 23395
intro 23396
mp 23253 1919 23397
intro 23398
dne 23399
mp 1736 23394 23400
intro 23401
imp 1730 22705
imp 455 23254
imp 23404 89
imp 23403 23405
mp 23404 1919 1919
intro 23407
intro 23408
mp 23406 1919 23409
intro 23410
dne 23411
mp 455 23412 1919
mp 23254 23402 23413
intro 23414
mp 1647 1919 1919
intro 23416
intro 23417
mp 1649 1919 23418
intro 23419
dne 23420
mp 1647 23415 23421
intro 23422
mp 1645 1919 1919
intro 23424
intro 23425
mp 1649 1919 23426
intro 23427
dne 23428
mp 1645 23423 23429
intro 23430
mp 1650 23431 1919
mp 23247 1919 23432
intro 23433
gen 23434
mp 1652 23243 23435
intro 23436
dne 23437
intro 23438
intro 23439
intro 23440
gen 23441
gen 23442
gen 23443
gen 23444
mp 1711 23236 23445
intro 23446
= 321 208
imp 23448 89
all 23449
spec 251 142 1919
= 246 396
imp 23452 89
all 23453
imp 23454 89
= 246 656
imp 23456 89
all 23457
imp 23458 89
= 657 5
imp 23460 89
all 23461
imp 23462 89
imp 23463 250
imp 23459 23464
spec 3857 183 3858
spec 23465 142 23466
imp 112 268
spec 190 0 1919
spec 23468 17 23469
mp 2124 23470 22651
mp 23455 23467 23471
intro 23376
intro 23473
mp 1681 1919 23474
intro 23475
dne 23476
mp 1676 23472 23477
mp 1236 23451 23478
= 142 17
imp 1692 89
imp 23480 23481
imp 23482 89
= 657 6
imp 23484 89
all 23485
imp 23486 89
* 208 142
+ 23488 127
= 23489 607
imp 23490 89
imp 23487 23491
imp 23492 89
* 208 17
+ 23494 5
= 23495 607
imp 23496 89
imp 188 23497
imp 23498 89
= 128 321
imp 23500 89
all 23501
imp 23502 89
= 2248 127
imp 23504 89
all 23505
imp 23506 89
= 2265 5
imp 23508 89
all 23509
imp 23510 89
= 8 607
imp 23512 89
all 23513
imp 23514 89
imp 23515 21146
imp 23511 23516
spec 229 142 1919
spec 23517 17 23518
= 760 183
imp 23520 89
all 23521
imp 23522 89
* 6 127
+ 23524 17
= 23525 614
+ 58 142
= 23527 614
imp 23528 459
imp 23526 23529
imp 23523 23530
= 657 396
imp 23532 89
all 23533
imp 23534 89
* 183 5
+ 23536 127
= 23537 785
* 183 1
+ 23539 321
= 23540 785
imp 23541 219
imp 23538 23542
imp 23535 23543
all 23544
= 2441 656
imp 23546 89
all 23547
imp 23548 89
+ 13005 142
= 23550 818
= 682 818
imp 23552 219
imp 23551 23553
imp 23549 23554
all 23555
all 23556
= 664 1936
= 667 1936
imp 23559 219
imp 23558 23560
imp 662 23561
all 23562
all 23563
all 23564
= 664 2012
= 667 2012
imp 23567 219
imp 23566 23568
imp 662 23569
all 23570
all 23571
all 23572
all 23573
spec 676 607 1919
spec 23574 1 23575
spec 23565 5 23576
spec 23557 127 23577
spec 23545 17 23578
spec 23531 142 23579
mp 188 23580 1919
mp 23496 23581 1919
mp 23490 23582 1919
mp 23507 23519 23583
= 2441 183
imp 23585 89
all 23586
imp 23587 89
* 6 321
+ 23589 142
= 23590 614
+ 58 17
= 23592 614
imp 23593 23515
imp 23591 23594
imp 23588 23595
= 2563 396
imp 23597 89
all 23598
imp 23599 89
+ 23536 321
= 23601 785
+ 23539 127
= 23603 785
imp 23604 219
imp 23602 23605
imp 23600 23606
all 23607
= 1961 656
imp 23609 89
all 23610
imp 23611 89
+ 13005 607
= 23613 818
imp 23614 23553
imp 23612 23615
all 23616
all 23617
spec 23565 127 23576
spec 23618 5 23619
spec 23608 142 23620
spec 23596 17 23621
mp 23487 23622 1919
mp 23490 23623 1919
mp 23496 23624 1919
mp 23503 23584 23625
mp 23480 1919 23626
+ 23488 5
= 23489 23628
+ 1 142
= 23630 42
imp 23631 23480
+ 1 321
= 23633 13
imp 23634 23303
all 23635
spec 46 127 1919
spec 23636 5 23637
spec 23632 23488 23638
= 23590 1
= 614 1
= 23525 23592
refl 142
law 23643
subst 19904 142 17 23626 23644
refl 23495
law 23646
subst 23642 17 142 23645 23647
= 1 23525
subst 23649 23495 607 1919 23647
subst 23641 23495 23628 23648 23650
subst 23640 607 23628 23651 1919
mp 23629 23639 23652
mp 1692 23627 23653
intro 23654
intro 23655
mp 23496 1919 1919
intro 23657
intro 23658
mp 23498 1919 23659
intro 23660
dne 23661
mp 23496 23656 23662
intro 23663
mp 188 1919 1919
intro 23665
intro 23666
mp 23498 1919 23667
intro 23668
dne 23669
mp 188 23664 23670
intro 23671
+ 1053 17
= 23673 614
imp 23674 89
imp 22630 23675
imp 23676 89
subst 23677 321 208 1919 1919
mp 23499 23672 23678
intro 23679
mp 23490 1919 1919
intro 23681
intro 23682
mp 23492 1919 23683
intro 23684
dne 23685
mp 23490 23680 23686
intro 23687
mp 23487 1919 1919
intro 23689
intro 23690
mp 23492 1919 23691
intro 23692
dne 23693
mp 23487 23688 23694
intro 23695
= 2441 5
imp 23697 89
all 23698
imp 23699 89
+ 22247 142
= 23701 614
imp 23702 89
imp 23700 23703
imp 23704 89
subst 23705 321 208 1919 1919
mp 23493 23696 23706
mp 23483 1919 23707
intro 23708
gen 23709
mp 23450 23479 23710
intro 23711
dne 23712
intro 23713
intro 23714
gen 23715
gen 23716
gen 23717
gen 23718
gen 23719
gen 23720
mp 1704 23447 23721
intro 23722
= 1532 142
imp 23724 89
imp 518 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 250 23733
spec 1544 5 1919
spec 23734 1 23735
spec 22648 1 22649
spec 112 1 1919
mp 112 23737 23738
subst 206 0 1 1919 16168
mp 206 1919 23740
intro 23741
mp 22646 23739 23742
mp 250 23736 23743
imp 22976 89
imp 1730 206
imp 1691 89
all 23747
imp 23748 89
imp 455 23749
imp 23750 89
imp 23746 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
spec 23754 5 1919
imp 1650 23172
imp 1691 23077
all 23759
imp 23182 23103
all 23761
all 23762
spec 1661 127 1919
spec 23763 17 23764
spec 23760 5 23765
spec 23758 1 23766
mp 1536 23767 1919
mp 1657 23757 23768
intro 23769
mp 23756 1919 23770
intro 23771
gen 23772
mp 1538 1919 23773
intro 23774
dne 23775
mp 23745 1919 23776
intro 23777
gen 23778
mp 1541 23744 23779
intro 23780
dne 23781
mp 1670 1919 23782
intro 23783
= 0 0
imp 206 23785
* 5 0
+ 23787 1
= 23788 17
imp 23789 89
imp 474 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 250 23795
imp 23796 89
imp 23786 23797
imp 23798 89
spec 1668 0 1919
intro 16168
mp 23786 1919 23801
imp 250 22646
spec 204 0 1919
spec 23803 1 23804
mp 250 23805 1919
refl 1
law 23807
subst 18183 1 0 1919 23808
mp 22645 23806 23809
intro 23810
dne 23811
intro 23812
mp 23796 23802 23813
intro 23814
mp 23799 23800 23815
intro 23816
mp 1670 1919 23817
intro 23818
mp 207 23784 23819
intro 23820
dne 23821
gen 23822
gen 23823
mp 1672 23723 23824
intro 23825
spec 23803 17 23804
= 246 183
imp 23828 89
all 23829
imp 23830 89
imp 201 250
imp 23831 23832
spec 3857 208 3858
spec 23833 17 23834
spec 23468 1 23469
mp 112 23836 23738
mp 268 23835 23837
mp 1535 1919 22660
intro 23839
dne 23840
mp 518 23838 23841
mp 588 23827 23842
subst 1547 17 0 1919 18401
mp 22643 23843 23844
intro 23845
dne 23846
intro 23847
mp 1641 1919 23848
spec 1651 1 1919
mp 1536 23850 1919
intro 23851
intro 23852
mp 1654 23849 23853
intro 23854
intro 23855
gen 23856
gen 23857
gen 23858
gen 23859
mp 1662 23826 23860
intro 23861
+ 0 70
= 16830 23863
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
spec 1470 1 1919
spec 1469 5 23871
= 16820 23863
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
all 23877
imp 23878 89
+ 142 70
= 16830 23880
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
+ 142 163
+ 321 358
= 23888 23889
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
+ 321 163
= 23897 1358
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
= 23888 1358
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
all 23909
imp 23910 89
imp 23904 23911
imp 23896 23912
+ 321 1368
= 23914 1380
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
= 23914 1371
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 1378 23928
imp 23921 23929
all 23930
spec 1287 1 1919
spec 1286 5 23932
spec 23931 17 23933
spec 23913 0 23934
+ 127 70
= 16820 23936
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
= 1357 23889
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 23904 23950
spec 1390 1 1919
spec 1389 17 23952
spec 23951 5 23953
= 70 321
imp 23955 89
all 23956
imp 23957 89
= 1321 1332
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 23904
imp 23958 23966
= 358 607
imp 23968 89
all 23969
imp 23970 89
+ 127 21253
+ 17 7298
= 23972 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
imp 23980 1378
imp 23971 23981
all 23982
spec 1616 1 1919
spec 1615 127 23984
spec 23983 17 23985
spec 23967 5 23986
mp 1623 1919 1919
intro 23988
intro 23989
mp 1625 1919 23990
intro 23991
dne 23992
mp 592 1919 1919
intro 23994
intro 23995
mp 1622 23993 23996
intro 23997
dne 23998
mp 592 23987 23999
mp 1266 24000 1919
mp 23943 23954 24001
mp 23887 23935 24002
spec 1478 1 1919
spec 1477 17 24004
mp 511 1919 1919
intro 24006
intro 24007
mp 1625 1919 24008
intro 24009
dne 24010
mp 511 24005 24011
mp 23879 24003 24012
mp 23870 23872 24013
mp 381 1919 24014
mp 592 1919 23999
imp 1803 511
imp 463 24017
all 24018
imp 24019 89
imp 23958 24020
imp 24021 89
imp 24022 89
imp 21879 24023
mp 24022 1919 1919
intro 24025
intro 24026
mp 24024 1919 24027
intro 24028
dne 24029
mp 24019 1919 1919
intro 24031
intro 24032
mp 24021 24030 24033
intro 24034
dne 24035
spec 24018 1 24036
+ 321 69
= 24038 23863
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
spec 1469 127 23871
= 24038 23880
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
+ 607 163
= 24054 23889
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
all 24059
imp 24060 89
= 24054 1358
imp 24062 89
all 24063
imp 24064 89
imp 24065 89
all 24066
imp 24067 89
imp 23904 24068
imp 24061 24069
+ 614 1368
= 24071 1380
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
= 24071 1371
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
imp 1378 24085
imp 24078 24086
all 24087
spec 1286 127 23932
spec 24088 17 24089
spec 24070 0 24090
+ 321 70
= 16820 24092
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
spec 23951 127 23953
= 70 607
imp 24101 89
all 24102
imp 24103 89
= 22860 23973
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
all 24109
imp 24110 89
imp 24111 23904
imp 24104 24112
= 358 614
imp 24114 89
all 24115
imp 24116 89
+ 17 2393
= 2392 24118
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 24125 1378
imp 24117 24126
all 24127
spec 1615 142 23984
spec 24128 17 24129
spec 24113 127 24130
mp 463 24131 1919
+ 607 21253
= 24133 23973
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
+ 17 21253
+ 607 7298
= 24141 24142
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 24140 24149
= 2402 22880
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
all 24155
imp 24156 89
imp 24125 24157
all 24158
spec 1390 142 1919
spec 24159 127 24160
spec 24150 17 24161
mp 1330 24162 1919
mp 22857 24132 24163
mp 24099 24100 24164
mp 24053 24091 24165
mp 511 24005 1919
mp 23879 24166 24167
mp 24045 24046 24168
mp 592 24037 24169
mp 463 24170 1919
intro 24171
intro 24172
gen 24173
mp 1628 24016 24174
intro 24175
mp 1631 24015 24176
intro 24177
intro 24178
intro 24179
gen 24180
gen 24181
gen 24182
gen 24183
mp 1640 23862 24184
intro 24185
= 22849 7193
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
+ 142 7298
= 22860 24194
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
+ 607 2391
+ 321 2393
= 24202 24203
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
all 24208
imp 24209 89
* 614 444
+ 321 24211
= 24212 24194
imp 24213 89
all 24214
imp 24215 89
spec 24208 69 1919
* 607 69
+ 142 24218
* 607 70
+ 127 24220
= 24219 24221
spec 24214 70 1919
= 24212 1
* 12537 5
+ 142 24225
* 3563 17
+ 321 24227
= 24228 1
+ 321 12537
= 24230 1
= 22849 1
+ 127 22090
* 3563 5
+ 142 24234
= 24235 1
* 17 607
* 1 24237
+ 24238 127
* 614 163
+ 142 24240
= 1 24241
= 24241 1
+ 127 24238
= 143 23630
spec 15 127 1919
spec 24245 24238 24246
= 24241 143
= 24240 1
* 607 13944
* 614 21972
= 24251 1
* 1 12537
* 5 3563
= 24254 59
= 7298 20487
spec 66 607 1919
spec 24256 17 24257
refl 24253
law 24259
subst 24255 12537 24237 24258 24260
* 21207 17
* 853 1
* 5 7298
= 24263 24264
spec 85 607 22370
spec 24265 17 24266
* 1322 17
* 21253 127
= 24269 1053
spec 24256 1 24257
refl 24268
law 24272
subst 24270 1322 21207 24271 24273
= 1 24269
* 21253 1
* 614 59
= 24276 24277
* 2391 1
* 785 59
= 24279 24280
all 24281
spec 86 607 1919
spec 24282 1 24283
spec 24278 17 24284
subst 24275 24268 24250 24285 24273
subst 24252 24268 24262 24274 24286
subst 24252 24262 24253 24267 24287
subst 24252 24253 24238 24261 24288
= 24240 7298
refl 24220
law 24291
subst 24290 70 13944 21865 24292
subst 24249 24250 24238 24289 24293
refl 24221
law 24295
subst 24248 24220 24238 24294 24296
subst 24243 24244 24239 24247 24297
subst 24242 24221 24239 24298 24296
= 24235 143
= 24234 1
* 24237 1
* 127 614
* 24303 5
= 24304 1
* 17 21207
* 127 853
= 24307 1
* 13944 607
spec 22399 607 22400
* 70 607
* 163 614
= 24312 20487
refl 24311
law 24314
subst 24313 70 13944 21865 24315
= 1 24312
spec 22266 607 22410
subst 24317 24311 24306 24318 24315
subst 24308 24311 24309 24316 24319
subst 24308 24309 24238 24310 24320
* 17 1322
* 127 21253
= 24323 358
refl 24322
law 24325
subst 24324 1322 21207 24271 24326
* 24303 1
* 127 7298
= 24328 24329
spec 22408 607 22409
spec 24330 1 24331
subst 24305 24322 24306 24327 24332
subst 24305 24306 24238 24321 24333
= 24234 64
refl 22090
law 24336
subst 24335 12537 24237 24258 24337
subst 24301 24302 24238 24334 24338
refl 24233
law 24340
subst 24300 22090 24238 24339 24341
subst 24236 24244 24239 24247 24342
subst 24236 24239 24221 24299 24343
+ 142 64
= 22849 24345
= 1 3563
refl 12537
law 24348
subst 24347 12537 321 1919 24349
refl 1259
law 24351
subst 24346 321 12537 24350 24352
subst 24232 24233 24221 24344 24353
subst 24231 1259 24221 24354 1919
+ 321 13944
= 24228 24356
refl 24226
law 24358
subst 24357 12537 321 1919 24359
subst 24229 1257 24221 24355 24360
* 5 24237
+ 24362 142
= 1 24228
+ 142 24362
= 2248 23633
spec 15 142 1919
spec 24366 24362 24367
= 24228 2248
= 24227 1
* 24237 5
* 24303 17
= 24372 1
* 17 932
* 17 614
* 127 24375
= 24376 1
* 21744 607
= 22392 22415
spec 22267 17 22268
spec 24379 607 24380
* 69 607
* 444 614
= 24383 20487
refl 24382
law 24385
subst 24384 69 21744 21747 24386
= 1 24383
= 1777 22347
spec 22408 5 22409
spec 24389 607 24390
subst 24388 24382 24374 24391 24386
subst 24377 24382 24378 24387 24392
subst 24377 24378 24362 24381 24393
* 17 1320
* 614 17
* 127 24396
= 24397 358
spec 24256 5 24257
refl 24395
law 24400
subst 24398 1320 932 24399 24401
spec 24330 5 24331
subst 24373 24395 24374 24402 24403
subst 24373 24374 24362 24394 24404
= 24227 13944
refl 24225
law 24407
subst 24406 12537 24237 24258 24408
subst 24370 24371 24362 24405 24409
subst 24369 24225 24362 24410 24359
subst 24229 24365 24363 24368 24411
subst 24364 24226 24363 24412 24359
= 24212 2248
= 24211 1
* 607 21744
* 614 1408
= 24417 1
* 5 12537
* 17 3563
= 24420 70
refl 24419
law 24422
subst 24421 12537 24237 24258 24423
* 932 17
* 24375 1
* 17 7298
= 24426 24427
spec 22267 607 22268
spec 24428 17 24429
* 1320 17
* 24396 127
= 24432 1053
refl 24431
law 24434
subst 24433 1320 932 24399 24435
= 1 24432
* 24396 1
* 614 70
= 24438 24439
spec 24282 5 24283
spec 24440 17 24441
subst 24437 24431 24416 24442 24435
subst 24418 24431 24425 24436 24443
subst 24418 24425 24419 24430 24444
subst 24418 24419 24362 24424 24445
= 24211 7298
refl 24218
law 24448
subst 24447 69 21744 21747 24449
subst 24415 24416 24362 24446 24450
refl 24219
law 24452
subst 24414 24218 24362 24451 24453
subst 24224 24365 24363 24368 24454
subst 24224 24363 24226 24413 24455
subst 24224 24226 24221 24361 24456
mp 24222 24223 24457
intro 24458
mp 24216 24217 24459
intro 24460
mp 24210 1919 24461
intro 24462
gen 24463
mp 1262 1919 24464
intro 24465
dne 24466
mp 24201 1919 24467
intro 24468
gen 24469
mp 1265 1919 24470
intro 24471
dne 24472
mp 24193 1919 24473
intro 24474
gen 24475
mp 1610 1919 24476
intro 24477
dne 24478
intro 24479
intro 24480
gen 24481
gen 24482
gen 24483
gen 24484
mp 1617 24186 24485
intro 24486
mp 1591 1919 1919
intro 24488
intro 24489
mp 1593 1919 24490
intro 24491
dne 24492
mp 381 1919 1919
intro 24494
intro 24495
mp 1590 24493 24496
intro 24497
dne 24498
mp 381 1919 24499
mp 1593 1919 24008
intro 24501
dne 24502
mp 511 1919 24503
imp 592 511
imp 463 24505
all 24506
imp 24507 89
imp 21759 24508
imp 24509 89
imp 24510 89
imp 21879 24511
mp 24510 1919 1919
intro 24513
intro 24514
mp 24512 1919 24515
intro 24516
dne 24517
mp 24507 1919 1919
intro 24519
intro 24520
mp 24509 24518 24521
intro 24522
dne 24523
spec 24506 1 24524
mp 592 24525 1919
mp 511 24526 1919
intro 24527
intro 24528
gen 24529
mp 1597 24504 24530
intro 24531
mp 1600 24500 24532
intro 24533
intro 24534
gen 24535
gen 24536
gen 24537
mp 1607 24487 24538
intro 24539
imp 1560 89
all 24541
imp 24542 89
imp 23062 89
all 24544
imp 24545 89
spec 24544 1 1919
imp 1650 23062
imp 1691 23089
all 24549
imp 23182 23115
all 24551
all 24552
spec 1564 127 1919
spec 24553 17 24554
spec 24550 5 24555
spec 24548 1 24556
mp 1536 24557 1919
mp 1560 24547 24558
intro 24559
mp 24546 1919 24560
intro 24561
gen 24562
mp 1538 1919 24563
intro 24564
dne 24565
mp 24543 1919 24566
intro 24567
gen 24568
mp 1541 23744 24569
intro 24570
dne 24571
mp 1583 1919 24572
intro 24573
= 5 5
imp 206 24575
+ 59 17
= 24577 17
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
imp 201 24582
imp 24583 89
imp 250 24584
imp 24585 89
imp 24576 24586
imp 24587 89
spec 1581 5 1919
intro 22194
mp 24576 1919 24590
mp 24585 24591 23813
intro 24592
mp 24588 24589 24593
intro 24594
mp 1583 1919 24595
intro 24596
mp 207 24574 24597
intro 24598
dne 24599
gen 24600
gen 24601
mp 1585 24540 24602
intro 24603
mp 1548 1919 23848
mp 518 1919 23841
spec 1551 5 1919
mp 1535 1919 23197
intro 24608
dne 24609
mp 1533 24607 24610
intro 24611
mp 1553 24606 24612
intro 24613
intro 24614
mp 1557 24605 24615
intro 24616
intro 24617
gen 24618
gen 24619
gen 24620
gen 24621
mp 1565 24604 24622
intro 24623
spec 251 1 1919
mp 250 24625 1919
imp 22970 89
all 24627
imp 24628 89
imp 22983 89
all 24630
imp 24631 89
subst 1567 5 208 1919 22194
= 7 183
imp 24634 89
all 24635
imp 24636 89
+ 23539 5
= 24638 142
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
imp 24637 24643
imp 24644 89
imp 24645 89
all 24646
spec 413 1 1919
spec 412 17 24648
+ 13005 1
= 24650 321
imp 24651 89
imp 22614 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
= 7 658
imp 24661 89
all 24662
imp 24663 89
+ 663 1
= 24665 607
imp 24666 89
imp 24664 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
spec 24673 1 1919
imp 681 24640
imp 24677 89
spec 24655 5 1919
mp 681 1919 1919
mp 24639 24680 1919
intro 24681
mp 24678 24679 24682
intro 24683
mp 24657 24676 24684
intro 24685
mp 24675 1919 24686
intro 24687
gen 24688
mp 24641 1919 24689
intro 24690
dne 24691
intro 24692
mp 24642 1919 1919
intro 24694
intro 24695
mp 24644 1919 24696
intro 24697
dne 24698
mp 24642 24693 24699
intro 24700
mp 24637 1919 1919
intro 24702
intro 24703
mp 24644 1919 24704
intro 24705
dne 24706
mp 24637 24701 24707
intro 24708
mp 24645 24709 1919
mp 24660 1919 24710
intro 24711
gen 24712
mp 24647 24649 24713
intro 24714
dne 24715
subst 24632 208 5 24633 24716
mp 24629 1919 24717
intro 24718
gen 24719
mp 211 24626 24720
intro 24721
dne 24722
intro 24723
gen 24724
gen 24725
mp 1545 24624 24726
intro 24727
mp 102 1919 22201
spec 92 1 1919
mp 92 1919 24730
intro 1919
intro 24732
gen 24733
mp 1524 24731 24734
intro 24735
mp 1527 24729 24736
intro 24737
gen 24738
mp 1531 24728 24739
intro 24740
imp 377 1693
imp 136 24742
spec 229 5 1919
spec 24743 1 24744
+ 5 142
= 760 24746
imp 24747 89
all 24748
imp 24749 89
imp 24750 136
imp 1282 24751
+ 5 321
= 184 24753
imp 24754 89
all 24755
imp 24756 89
imp 24757 123
imp 1339 24758
all 24759
spec 1514 17 1919
spec 24760 5 24761
spec 24752 1 24762
mp 1378 24763 1919
= 128 1506
imp 24765 89
all 24766
imp 24767 89
= 760 142
imp 24769 89
all 24770
imp 24771 89
imp 730 22630
imp 24772 24773
= 657 17
imp 24775 89
all 24776
imp 24777 89
imp 123 23463
imp 24778 24779
all 24780
spec 140 6 1919
spec 24781 17 24782
spec 24774 42 24783
mp 835 24784 1919
spec 24766 1 1919
+ 1 127
= 128 24787
spec 15 17 1919
spec 24788 1 24789
mp 20255 24786 24790
intro 24791
mp 24768 24785 24792
mp 1510 24764 24793
mp 123 24745 24794
= 7 1306
imp 24796 89
all 24797
imp 24798 89
= 184 24746
imp 24800 89
all 24801
imp 24802 89
imp 24803 123
imp 1275 24804
spec 24760 1 24761
spec 24805 5 24806
+ 17 1256
= 24808 22841
imp 24809 89
all 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 1282 24815
= 12966 7193
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
all 24821
imp 24822 89
imp 1339 24823
all 24824
spec 1390 17 1919
spec 24825 5 24826
spec 24816 1 24827
mp 1378 24828 1919
mp 1387 24807 24829
= 128 1306
imp 24831 89
all 24832
imp 24833 89
+ 5 17
spec 22622 24835 22635
mp 518 24836 1919
= 18 24835
spec 24832 5 1919
spec 24788 5 24789
mp 24838 24839 24840
intro 24841
mp 24834 24837 24842
mp 24799 24830 24843
mp 219 24795 24844
intro 24845
intro 24846
intro 24847
gen 24848
gen 24849
gen 24850
mp 1521 24741 24851
intro 24852
= 184 17
imp 24854 89
all 24855
imp 24856 89
spec 196 5 1919
+ 1506 1
= 24859 17
imp 24860 89
all 24861
imp 24862 89
= 760 1304
imp 24864 89
all 24865
imp 24866 89
+ 1304 1
= 24868 5
imp 24869 89
all 24870
imp 24871 89
imp 24872 22630
imp 24867 24873
spec 24781 42 24782
spec 24874 5 24875
mp 1510 24876 1919
imp 201 24872
imp 1275 24878
+ 17 321
+ 24880 1
= 24881 5
imp 24882 89
all 24883
imp 24884 89
imp 201 24885
imp 1339 24886
all 24887
spec 1504 17 1919
spec 24888 1 24889
spec 24879 5 24890
mp 1387 24891 24829
imp 385 518
spec 654 5 1919
spec 24893 1 24894
mp 215 24895 1919
mp 474 24892 24896
mp 24863 24877 24897
mp 24857 24858 24898
intro 24899
dne 24900
intro 24901
intro 24902
gen 24903
gen 24904
gen 24905
mp 1515 24853 24906
intro 24907
= 25 183
imp 24909 89
all 24910
imp 24911 89
= 128 396
imp 24913 89
all 24914
imp 24915 89
imp 22630 136
imp 24916 24917
= 143 17
imp 24919 89
all 24920
imp 24921 89
imp 123 730
imp 24922 24923
all 24924
spec 140 5 1919
spec 24925 6 24926
spec 24918 1 24927
spec 117 5 1919
mp 24912 24928 24929
mp 201 24930 1919
+ 127 142
+ 24932 1
= 24933 17
imp 24934 89
all 24935
imp 24936 89
= 174 17
imp 24938 89
all 24939
imp 24940 89
= 24933 150
imp 24942 89
all 24943
imp 24944 89
+ 142 321
+ 24946 1
= 24947 148
imp 24948 89
all 24949
imp 24950 89
= 149 5
imp 24952 89
all 24953
imp 24954 89
= 24947 5
imp 24956 89
all 24957
imp 24958 89
imp 24955 24959
imp 24951 24960
+ 321 607
+ 24962 1
= 24963 17
imp 24964 89
all 24965
imp 24966 89
= 24963 5
imp 24968 89
all 24969
imp 24970 89
imp 123 24971
imp 24967 24972
all 24973
spec 140 1306 1919
spec 24974 25 24975
spec 24961 5 24976
= 143 142
imp 24978 89
all 24979
imp 24980 89
= 2248 5
imp 24982 89
all 24983
imp 24984 89
+ 142 5
= 24947 24986
imp 24987 89
all 24988
imp 24989 89
imp 24985 24990
imp 24981 24991
= 2248 321
imp 24993 89
all 24994
imp 24995 89
+ 321 17
+ 24997 1
= 24998 570
imp 24999 89
all 25000
imp 25001 89
imp 123 25002
imp 24996 25003
all 25004
= 2265 127
imp 25006 89
all 25007
imp 25008 89
+ 11130 1
= 25010 150
imp 25011 89
all 25012
imp 25013 89
imp 123 25014
imp 25009 25015
all 25016
all 25017
spec 159 17 1919
spec 25018 17 25019
spec 25005 127 25020
spec 24992 1 25021
spec 107 17 1919
mp 22503 25022 25023
imp 207 24985
imp 22028 25025
spec 283 127 1919
spec 25026 1 25027
+ 148 1258
= 1257 25029
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 25036 21656
imp 21656 25036
imp 25038 89
imp 25037 25039
+ 24997 1322
= 1321 25041
imp 25042 89
all 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
imp 25048 22028
imp 22028 25048
imp 25050 89
imp 25049 25051
imp 25052 89
+ 1290 7298
= 23972 25054
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
= 1322 5
imp 25062 89
all 25063
imp 25064 89
imp 25061 25065
imp 25065 25061
imp 25067 89
imp 25066 25068
imp 25069 89
all 25070
spec 1494 127 1919
spec 25071 17 25072
spec 25053 1 25073
mp 25037 1919 1919
intro 25075
intro 25076
mp 25040 25074 25077
intro 25078
dne 25079
= 1 150
refl 25
law 25082
subst 25081 25 5 1919 25083
subst 23965 5 25 25084 1919
mp 25036 25080 25085
mp 21656 25028 25086
mp 207 25087 1919
mp 730 25024 25088
mp 24945 24977 25089
= 150 1
imp 25091 24955
spec 125 25 1919
spec 25092 5 25093
mp 120 25094 1919
mp 24941 25090 25095
intro 25096
imp 23463 23304
spec 204 17 1919
spec 25098 5 25099
mp 22626 25100 1919
= 23014 1
= 23014 128
refl 20390
law 25104
subst 25103 0 1 23809 25105
subst 25102 25 5 1919 25106
= 1 23014
add0 17
law 25109
subst 25108 20390 17 25110 25105
subst 23262 20390 5 25107 25111
mp 37 25101 25112
intro 25113
mp 207 25097 25114
mp 24937 1919 25115
intro 25116
gen 25117
mp 122 24931 25118
intro 25119
dne 25120
intro 25121
intro 25122
gen 25123
gen 25124
gen 25125
mp 1505 24908 25126
intro 25127
+ 0 1370
= 1379 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
all 25134
imp 25135 89
+ 0 1258
= 24808 25137
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
imp 25144 21656
spec 1470 17 1919
spec 25145 1 25146
+ 1290 1368
+ 23014 1370
= 25148 25149
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
all 25154
imp 25155 89
+ 1306 1256
+ 20390 1258
= 25157 25158
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
= 1267 25137
imp 25166 89
all 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 25165 25172
+ 1304 1320
+ 1306 1322
= 25174 25175
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
all 25180
imp 25181 89
imp 25182 24193
all 25183
+ 1304 21253
+ 1306 7298
= 25185 25186
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
all 25191
imp 25192 89
+ 142 21253
= 25194 22861
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
all 25199
imp 25200 89
imp 25193 25201
all 25202
all 25203
spec 1475 17 1919
spec 25204 1 25205
spec 25184 0 25206
spec 25173 5 25207
+ 142 127
+ 25209 1256
= 25210 1268
imp 25211 89
all 25212
imp 25213 89
imp 25214 89
all 25215
imp 25216 89
= 1 20390
refl 20388
law 25219
subst 25218 20388 5 20394 25220
refl 8
law 25222
spec 24816 8 24827
mp 1487 25224 1919
subst 24815 8 8 25223 25225
subst 25217 5 20388 25221 25226
mp 25156 25208 25227
mp 25136 25147 25228
intro 25229
mp 1488 1919 25230
= 25148 1380
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
+ 25209 1258
= 24808 25239
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
imp 25217 25246
spec 24825 8 24826
spec 25247 5 25248
+ 142 0
+ 25250 1258
= 24808 25251
imp 25252 89
all 25253
imp 25254 89
imp 25255 89
all 25256
imp 25257 89
imp 25172 25165
imp 24193 25182
all 25260
imp 25201 25193
all 25262
all 25263
spec 1318 17 1919
spec 25264 1 25265
spec 25261 0 25266
spec 25259 5 25267
imp 21656 25144
spec 1478 17 1919
spec 25269 1 25270
mp 1450 25271 1919
mp 25136 25268 25272
subst 25258 8 8 25223 25273
subst 25217 20388 5 20394 25274
mp 25238 25249 25275
intro 25276
mp 1489 25231 25277
intro 25278
gen 25279
gen 25280
gen 25281
mp 1495 25128 25282
intro 25283
= 1369 25129
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
+ 17 23010
= 25292 1461
imp 25293 89
all 25294
imp 25295 89
spec 25289 0 1919
+ 5 23003
= 25298 23863
spec 25294 1 1919
= 25292 1
= 163 1
+ 0 163
= 1 25303
= 25303 1
+ 0 13944
spec 3 13944 1919
= 25303 2
refl 23863
law 25309
subst 25308 70 13944 21865 25310
subst 25305 25306 13944 25307 25311
subst 25304 23863 13944 25312 25310
subst 25302 13944 23863 25313 21865
subst 21864 70 5 1919 21867
subst 1693 70 23863 25314 25315
= 25292 25
refl 25298
law 25318
subst 25317 23003 0 23019 25319
subst 25301 20388 5 20394 25320
subst 25301 5 23863 25316 25321
mp 25299 25300 25322
intro 25323
mp 25296 25297 25324
intro 25325
mp 25291 1919 25326
intro 25327
gen 25328
mp 279 1919 25329
intro 25330
dne 25331
intro 25332
gen 25333
gen 25334
mp 1479 25284 25335
intro 25336
+ 321 7298
= 24133 25338
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
= 24230 1323
imp 25346 89
all 25347
imp 25348 89
spec 25343 5 1919
spec 25347 1 1919
+ 17 1257
+ 17 1259
= 25352 25353
+ 1 24230
+ 1 22849
= 25355 25356
= 24230 22849
imp 25357 25358
+ 607 3563
+ 1 25360
= 25361 13
= 25360 5
imp 25362 25363
all 25364
spec 46 1257 1919
spec 25365 1259 25366
spec 25359 17 25367
+ 127 24230
= 25369 1
+ 127 321
+ 25371 12537
= 25372 1
+ 24932 1320
= 25374 1
+ 22247 1306
+ 127 22849
= 1 25377
= 25377 1
+ 22247 127
+ 17 25380
+ 932 1
+ 127 25382
+ 932 128
= 25383 25384
+ 142 8
+ 5 143
= 25386 25387
all 25388
spec 34 17 1919
spec 25389 22247 25390
spec 25385 127 25391
= 25377 128
+ 127 22247
spec 24245 22247 24246
= 22849 143
= 1322 21207
spec 66 321 1919
spec 25397 1 25398
subst 25396 1258 22247 25399 24352
subst 24232 25394 25380 25395 25400
refl 25353
law 25402
subst 25393 1259 25380 25401 25403
subst 25379 25381 25376 25392 25404
subst 25378 25353 25376 25405 25403
+ 1306 22247
+ 24932 932
= 25408 1
+ 17 25394
+ 142 932
+ 127 25411
= 25412 128
refl 25410
law 25414
subst 25413 25394 25380 25395 25415
+ 127 143
= 24933 25417
+ 24986 1
= 25419 25386
all 25420
spec 23 17 1919
spec 25421 127 25422
spec 25418 22247 25423
subst 25409 25410 25381 25416 25424
subst 25409 25381 25376 25392 25425
= 25374 24933
refl 1307
law 25428
subst 25427 1258 22247 25399 25429
subst 25375 25407 25376 25426 25430
subst 25375 25376 25353 25406 25431
subst 25373 1307 25353 25432 1919
+ 322 1304
= 1 25372
+ 1304 322
+ 25371 24237
= 25437 1
+ 322 142
+ 17 25439
+ 24237 1
+ 127 25441
+ 24237 128
= 25442 25443
spec 25389 322 25390
spec 25444 142 25445
+ 142 322
+ 17 25447
+ 321 24237
+ 127 25449
= 25450 128
spec 24366 322 24367
refl 25448
law 25453
subst 25451 25447 25439 25452 25454
+ 25371 1
+ 127 2248
= 25456 25457
spec 25421 142 25422
spec 25458 322 25459
subst 25438 25448 25440 25455 25460
subst 25438 25440 25434 25446 25461
= 25372 25456
spec 25397 5 25398
refl 1305
law 25465
subst 25463 1256 322 25464 25466
subst 25373 25436 25434 25462 25467
subst 25435 1305 25434 25468 25466
= 25369 128
= 24230 2248
refl 1257
law 25472
subst 25471 1256 322 25464 25473
subst 24231 25447 25439 25452 25474
refl 25352
law 25476
subst 25470 1257 25439 25475 25477
subst 25370 25440 25434 25446 25478
subst 25370 25434 1305 25469 25479
subst 25370 1305 25353 25433 25480
mp 25354 25368 25481
mp 1260 25351 25482
intro 25483
mp 25349 25350 25484
intro 25485
mp 25345 1919 25486
intro 25487
gen 25488
mp 1310 1919 25489
intro 25490
dne 25491
mp 1330 1919 25492
intro 25493
gen 25494
mp 1313 1919 25495
intro 25496
dne 25497
intro 25498
gen 25499
gen 25500
gen 25501
gen 25502
mp 1476 25337 25503
intro 25504
+ 127 161
= 1370 25506
imp 25507 89
all 25508
imp 25509 89
= 1370 161
imp 25511 89
all 25512
imp 25513 89
= 1258 24986
imp 25515 89
all 25516
imp 25517 89
imp 25518 7238
imp 22028 25519
= 1322 18
imp 25521 89
all 25522
imp 25523 89
= 1322 17
imp 25525 89
all 25526
imp 25527 89
imp 25524 25528
imp 25065 25529
all 25530
spec 1459 127 1919
spec 25531 17 25532
spec 25520 163 25533
= 163 163
spec 25512 5 1919
refl 163
law 25537
mp 25535 25536 25538
intro 25539
mp 25514 25534 25540
= 358 1357
spec 25508 1 1919
= 1368 1
= 1 25506
refl 1357
law 25546
subst 25545 1357 1461 1919 25547
+ 0 1368
= 1 25549
= 25549 1
+ 0 1053
spec 3 1053 1919
= 25549 2
refl 1461
law 25555
subst 25554 358 1053 22376 25556
subst 25551 25552 1053 25553 25557
subst 25550 1461 1053 25558 25556
subst 25544 1053 1461 25559 22376
subst 25544 1461 1357 25548 25560
mp 25542 25543 25561
intro 25562
mp 25510 25541 25563
mp 1611 1919 25564
intro 25565
gen 25566
mp 1464 1919 25567
intro 25568
dne 25569
mp 362 1919 25570
intro 25571
gen 25572
mp 1467 1919 25573
intro 25574
dne 25575
intro 25576
gen 25577
gen 25578
mp 1471 25505 25579
intro 25580
= 358 24835
imp 25582 89
all 25583
imp 25584 89
= 1370 18
imp 25586 89
all 25587
imp 25588 89
imp 25589 21656
imp 21667 25590
= 1258 18
imp 25592 89
all 25593
imp 25594 89
imp 25595 22028
imp 21676 25596
all 25597
spec 1454 17 1919
spec 25598 1 25599
spec 25591 5 25600
mp 1450 25601 1919
spec 20255 1 20256
subst 21656 8 13 25603 1919
mp 25585 25602 25604
intro 25605
intro 25606
gen 25607
gen 25608
gen 25609
mp 1460 25581 25610
intro 25611
= 1370 1290
imp 25613 89
all 25614
+ 25209 1
= 25616 142
imp 25617 89
all 25618
imp 25619 89
spec 102 142 1919
subst 25065 0 17 23844 25621
intro 25622
= 128 0
imp 25624 89
all 25625
imp 25626 89
spec 1441 17 1919
= 24933 16717
imp 25629 89
all 25630
imp 25631 89
+ 0 5
= 25419 25633
imp 25634 89
all 25635
imp 25636 89
= 143 0
imp 25638 89
all 25639
imp 25640 89
imp 25637 25641
+ 570 1
= 25643 18
imp 25644 89
all 25645
imp 25646 89
= 2248 17
imp 25648 89
all 25649
imp 25650 89
imp 25647 25651
all 25652
spec 181 17 1919
spec 25653 0 25654
spec 25642 127 25655
= 25616 16717
imp 25657 89
all 25658
imp 25659 89
= 24933 25209
imp 25661 89
all 25662
imp 25663 89
+ 321 142
= 24947 25665
imp 25666 89
all 25667
imp 25668 89
+ 25665 1
= 25670 5
imp 25671 89
all 25672
imp 25673 89
imp 25674 24959
imp 25669 25675
spec 24974 1290 24975
spec 25676 18410 25677
= 1306 1290
= 24932 1
imp 25680 24959
spec 125 1306 1919
spec 25681 1290 25682
= 1 25209
spec 24245 17 24246
refl 1290
law 25686
subst 25684 1290 1306 25685 25687
mp 25679 25683 25688
mp 25664 25678 25689
= 143 16717
imp 25691 89
all 25692
imp 25693 89
= 25670 321
imp 25695 89
all 25696
imp 25697 89
imp 24985 25674
imp 25698 25699
+ 607 321
+ 25701 1
= 25702 17
imp 25703 89
all 25704
imp 25705 89
= 25702 5
imp 25707 89
all 25708
imp 25709 89
imp 123 25710
imp 25706 25711
all 25712
spec 140 1290 1919
spec 25713 127 25714
spec 25700 18410 25715
mp 25620 25716 1919
= 127 18410
= 142 1
imp 25719 24985
spec 125 127 1919
spec 25720 18410 25721
= 1 16717
spec 3 127 1919
refl 18410
law 25725
subst 25723 18410 127 25724 25726
mp 25718 25722 25727
mp 25694 25717 25728
mp 25660 25690 25729
mp 25632 25656 25730
mp 25627 25628 25731
mp 1546 25623 25732
intro 25733
= 23275 142
imp 25735 89
all 25736
imp 25737 89
= 25616 1256
imp 25739 89
all 25740
imp 25741 89
= 25670 12537
imp 25743 89
all 25744
imp 25745 89
+ 12537 1
= 25747 5
imp 25748 89
all 25749
imp 25750 89
imp 25751 25674
imp 25746 25752
spec 25713 1370 25714
spec 25753 127 25754
= 1290 1370
= 25209 1
imp 25757 25674
spec 125 1290 1919
spec 25758 1370 25759
= 1 1256
refl 1370
law 25762
subst 25761 1370 1290 1919 25763
mp 25756 25760 25764
mp 25742 25755 25765
= 23066 142
imp 25767 89
all 25768
imp 25769 89
= 23275 14157
imp 25771 89
all 25772
imp 25773 89
= 25747 12528
imp 25775 89
all 25776
imp 25777 89
+ 12528 1
= 25779 5
imp 25780 89
all 25781
imp 25782 89
imp 25783 25751
imp 25778 25784
+ 3563 1
= 25786 17
imp 25787 89
all 25788
imp 25789 89
= 25786 5
imp 25791 89
all 25792
imp 25793 89
imp 123 25794
imp 25790 25795
all 25796
spec 140 1370 1919
spec 25797 1368 25798
spec 25785 127 25799
= 2265 607
imp 25801 89
all 25802
imp 25803 89
= 25747 1320
imp 25805 89
all 25806
imp 25807 89
imp 123 25808
imp 25804 25809
= 16861 614
imp 25811 89
all 25812
imp 25813 89
+ 24396 1
= 25815 21253
imp 25816 89
all 25817
imp 25818 89
imp 123 25819
imp 25814 25820
all 25821
= 19460 127
imp 25823 89
all 25824
imp 25825 89
+ 3564 1
= 25827 163
imp 25828 89
all 25829
imp 25830 89
imp 123 25831
imp 25826 25832
all 25833
all 25834
spec 172 142 1919
spec 25835 142 25836
spec 25822 1 25837
spec 25810 5 25838
spec 107 142 1919
mp 24996 25839 25840
imp 385 377
spec 221 5 1919
spec 25842 1 25843
mp 215 25844 1919
mp 219 25841 25845
mp 25774 25800 25846
= 1368 127
= 14157 1
imp 25849 25783
spec 125 1368 1919
spec 25850 127 25851
mp 25848 25852 1919
mp 25770 25847 25853
mp 25738 25766 25854
mp 25620 25734 25855
mp 22451 1919 25856
intro 25857
= 1322 142
imp 25859 89
all 25860
imp 25861 89
spec 25860 1 1919
= 22841 25209
+ 1 1320
= 25865 23630
= 1320 142
imp 25866 25867
+ 1 24396
= 25869 13
= 24396 5
imp 25870 25871
all 25872
spec 46 1258 1919
spec 25873 127 25874
spec 25868 142 25875
= 1321 1
+ 14157 1258
+ 12528 1320
= 25879 1
* 321 25
* 607 150
= 25882 1
= 25882 1322
refl 25881
law 25885
subst 25884 25 5 1919 25886
subst 25883 1256 25209 1919 25887
= 1 25882
* 607 128
+ 12528 1322
= 25890 25891
spec 21256 17 21257
spec 25892 1 25893
subst 25889 25881 25878 25894 25886
subst 25880 25881 25209 25888 25895
= 1321 25865
= 1 12528
refl 14157
law 25899
subst 25898 14157 142 1919 25900
refl 22841
law 25902
subst 25897 142 14157 25901 25903
subst 25877 25878 25209 25896 25904
mp 25864 25876 25905
mp 22448 25863 25906
intro 25907
mp 25862 1919 25908
intro 25909
gen 25910
mp 122 1919 25911
intro 25912
dne 25913
mp 22451 1919 25914
intro 25915
mp 215 25858 25916
intro 25917
dne 25918
mp 22451 1919 25919
intro 25920
gen 25921
mp 25615 1919 25922
intro 25923
dne 25924
mp 21667 1919 25925
intro 25926
gen 25927
mp 361 1919 25928
intro 25929
dne 25930
intro 25931
intro 25932
gen 25933
gen 25934
gen 25935
mp 1455 25612 25936
intro 25937
spec 229 1 1919
spec 228 0 25939
mp 1440 25940 1919
mp 112 25941 23738
intro 25942
gen 25943
mp 1442 25938 25944
intro 25945
+ 1677 1320
= 25947 1423
imp 25948 89
all 25949
imp 25950 89
imp 25951 89
all 25952
imp 25953 89
+ 1677 1322
= 1422 25955
imp 25956 89
all 25957
imp 25958 89
imp 25959 89
all 25960
imp 25961 89
+ 7980 21253
+ 7201 7298
= 25963 25964
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
+ 7201 21253
= 25972 23973
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
all 25977
imp 25978 89
= 25963 23973
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
imp 25979 25986
imp 25971 25987
+ 3249 2391
= 25989 22880
imp 25990 89
all 25991
imp 25992 89
imp 25993 89
all 25994
imp 25995 89
= 25989 24118
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
imp 24125 26003
imp 25996 26004
all 26005
= 7155 3241
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
+ 127 3238
= 26014 3253
imp 26015 89
all 26016
imp 26017 89
imp 26018 89
all 26019
imp 26020 89
= 7155 3253
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
all 26026
imp 26027 89
imp 26021 26028
imp 26013 26029
all 26030
all 26031
spec 1287 142 1919
spec 26032 163 26033
spec 26006 69 26034
spec 25988 70 26035
+ 12537 21253
+ 14157 7298
= 26037 26038
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
imp 25345 26045
+ 614 2391
= 26047 22880
imp 26048 89
all 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
+ 24396 2391
+ 444 2393
= 26055 26056
imp 26057 89
all 26058
imp 26059 89
imp 26060 89
all 26061
imp 26062 89
imp 26054 26063
all 26064
+ 161 3238
+ 444 3240
= 26066 26067
imp 26068 89
all 26069
imp 26070 89
imp 26071 89
all 26072
imp 26073 89
imp 26013 26074
all 26075
all 26076
spec 1404 142 1919
spec 26077 127 26078
spec 26065 17 26079
spec 26046 5 26080
mp 1330 26081 1919
mp 25962 26036 26082
+ 1406 21253
+ 1408 7298
= 26084 26085
imp 26086 89
all 26087
imp 26088 89
imp 26089 89
all 26090
imp 26091 89
imp 25201 26092
= 12808 22880
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
all 26098
imp 26099 89
+ 1813 2391
+ 1408 2393
= 26101 26102
imp 26103 89
all 26104
imp 26105 89
imp 26106 89
all 26107
imp 26108 89
imp 26100 26109
all 26110
+ 1406 3238
+ 1408 3240
= 26112 26113
imp 26114 89
all 26115
imp 26116 89
imp 26117 89
all 26118
imp 26119 89
imp 26013 26120
all 26121
all 26122
spec 1420 142 1919
spec 26123 5 26124
spec 26111 1 26125
spec 26093 17 26126
mp 1339 26127 1919
mp 25954 26083 26128
intro 26129
intro 26130
gen 26131
gen 26132
gen 26133
gen 26134
gen 26135
mp 1437 25946 26136
intro 26137
+ 892 1320
+ 7898 1322
= 26139 26140
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
all 26145
imp 26146 89
+ 7981 21253
+ 7202 7298
= 26148 26149
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
* 607 444
+ 892 26157
= 26158 26140
imp 26159 89
all 26160
imp 26161 89
spec 26154 69 1919
+ 1406 22454
+ 1408 22464
= 26164 26165
spec 26160 70 1919
= 26158 1
* 17 1257
* 127 24230
= 26170 1
* 17 1259
* 127 22849
= 26173 1
* 1 1813
+ 26175 1408
* 607 163
+ 7898 26177
= 1 26178
= 26178 1
+ 1408 26175
+ 7898 1
+ 1 7898
= 26182 26183
spec 15 1408 1919
spec 26184 26175 26185
= 26178 26182
= 26177 1
* 321 13944
* 607 21972
= 26190 1
* 1 14157
* 5 12528
= 26193 59
spec 25397 17 25398
refl 26192
law 26196
subst 26194 14157 1813 26195 26197
* 22247 17
* 932 1
* 5 1322
= 26200 26201
spec 85 321 22370
spec 26202 17 26203
* 1258 17
* 1320 127
= 26206 1053
refl 26205
law 26208
subst 26207 1258 22247 25399 26209
= 1 26206
all 24278
spec 86 321 1919
spec 26212 1 26213
spec 22468 17 26214
subst 26211 26205 26189 26215 26209
subst 26191 26205 26199 26210 26216
subst 26191 26199 26192 26204 26217
subst 26191 26192 26175 26198 26218
= 26177 1322
refl 22464
law 26221
subst 26220 70 13944 21865 26222
subst 26188 26189 26175 26219 26223
refl 26165
law 26225
subst 26187 22464 26175 26224 26226
subst 26180 26181 26176 26186 26227
subst 26179 26165 26176 26228 26226
* 17 25380
+ 932 142
* 127 26231
= 26232 1
* 17 22247
+ 26234 1408
* 127 932
+ 26236 7898
= 26237 26183
= 26236 1
* 13944 321
spec 22399 321 22400
* 70 321
* 163 607
= 26243 21207
refl 26242
law 26245
subst 26244 70 13944 21865 26246
= 1 26243
spec 22266 321 22410
subst 26248 26242 26234 26249 26246
subst 26239 26242 26240 26247 26250
subst 26239 26240 26175 26241 26251
refl 26235
law 26253
subst 26238 26234 26175 26252 26254
* 127 25382
+ 26236 358
= 26256 26257
* 142 8
+ 1368 1370
= 26259 26260
all 26261
spec 74 17 1919
spec 26262 22247 26263
spec 26258 127 26264
subst 26233 26235 26176 26255 26265
= 26173 358
refl 26172
law 26268
subst 26267 1259 25380 25401 26269
subst 26174 26230 26176 26266 26270
subst 26174 26176 26165 26229 26271
= 26170 358
refl 26169
law 26274
subst 26273 1257 1259 1919 26275
subst 26171 26172 26165 26272 26276
* 5 1813
+ 26278 1406
= 1 26170
* 17 25439
+ 24237 321
* 127 26282
= 26283 1
* 17 322
+ 26285 1406
* 127 24237
+ 26287 892
+ 1 892
= 26288 26289
= 26287 1
* 21744 321
spec 24379 321 24380
* 69 321
* 444 607
= 26295 21207
refl 26294
law 26297
subst 26296 69 21744 21747 26298
= 1 26295
spec 24389 321 24390
subst 26300 26294 26285 26301 26298
subst 26291 26294 26292 26299 26302
subst 26291 26292 26278 26293 26303
refl 26286
law 26305
subst 26290 26285 26278 26304 26306
* 127 25441
+ 26287 358
= 26308 26309
spec 26262 322 26263
spec 26310 142 26311
subst 26284 26286 26279 26307 26312
subst 26273 1257 25439 25475 26275
subst 26171 26281 26279 26313 26314
subst 26280 26169 26279 26315 26275
+ 1406 26278
+ 892 1
= 26318 26289
spec 15 1406 1919
spec 26319 26278 26320
= 26158 26318
= 26157 1
* 321 21744
* 607 1408
= 26325 1
* 5 14157
* 17 12528
= 26328 70
refl 26327
law 26330
subst 26329 14157 1813 26195 26331
* 322 17
= 24302 24322
spec 22267 321 22268
spec 26334 17 26335
* 1256 17
* 12537 127
= 26338 1053
refl 26337
law 26340
subst 26339 1256 322 25464 26341
= 1 26338
= 22090 24220
spec 26212 5 26213
spec 26344 17 26345
subst 26343 26337 26324 26346 26341
subst 26326 26337 26333 26342 26347
subst 26326 26333 26327 26336 26348
subst 26326 26327 26278 26332 26349
= 26157 1322
refl 22454
law 26352
subst 26351 69 21744 21747 26353
subst 26323 26324 26278 26350 26354
refl 26164
law 26356
subst 26322 22454 26278 26355 26357
subst 26168 26317 26279 26321 26358
subst 26168 26279 26169 26316 26359
subst 26168 26169 26165 26277 26360
mp 26166 26167 26361
intro 26362
mp 26162 26163 26363
intro 26364
mp 26156 1919 26365
intro 26366
gen 26367
mp 1262 1919 26368
intro 26369
dne 26370
mp 26147 1919 26371
intro 26372
gen 26373
mp 1265 1919 26374
intro 26375
dne 26376
intro 26377
gen 26378
gen 26379
gen 26380
gen 26381
mp 1421 26138 26382
intro 26383
+ 1133 26157
= 26385 25955
imp 26386 89
all 26387
imp 26388 89
spec 25969 69 1919
+ 161 22454
+ 444 22464
= 26391 26392
spec 26387 70 1919
= 26385 1
* 1257 17
* 24230 127
= 26397 1
* 1259 17
* 22849 127
= 26400 1
+ 1677 26177
= 1 26402
= 26402 1
+ 1 26177
= 26402 26405
refl 26392
law 26407
subst 26406 444 1408 22362 26408
subst 26404 26165 26181 26227 26409
subst 26404 26181 26176 26186 26410
subst 26403 26392 26176 26411 26408
* 25380 17
* 26231 127
= 26414 1
+ 26199 444
* 932 127
+ 26417 1677
= 26418 1
+ 26175 444
* 5 21927
+ 26421 1677
+ 26421 1
= 26422 26423
refl 26420
law 26425
subst 26424 444 1408 22362 26426
+ 1 1677
= 26418 26428
= 26417 1
subst 26430 26192 26175 26198 26204
refl 26416
law 26432
subst 26429 26199 26175 26431 26433
subst 26419 26420 26176 26427 26434
* 26231 1
+ 26200 1370
= 26436 26437
+ 24375 5
* 26439 1
+ 24426 59
= 26440 26441
all 26442
spec 80 22247 1919
spec 26443 127 26444
spec 26438 17 26445
subst 26415 26416 26176 26435 26446
= 26400 1053
refl 26399
law 26449
subst 26448 1259 25380 25401 26450
subst 26401 26413 26176 26447 26451
subst 26401 26176 26392 26412 26452
= 26397 1053
refl 26396
law 26455
subst 26454 1257 1259 1919 26456
subst 26398 26399 26392 26453 26457
= 1 26397
* 25439 17
* 26282 127
= 26461 1
+ 26333 161
* 24237 127
+ 26464 1133
= 26465 1
+ 26278 161
* 17 21927
+ 26468 1133
+ 26468 1
= 26469 26470
refl 26467
law 26472
subst 26471 161 1406 22250 26473
+ 1 1133
= 26465 26475
= 26464 1
subst 26477 26327 26278 26332 26336
refl 26463
law 26479
subst 26476 26333 26278 26478 26480
subst 26466 26467 26279 26474 26481
* 26282 1
+ 24302 1258
= 26483 26484
+ 24303 5
* 26486 1
+ 24328 59
= 26487 26488
all 26489
spec 80 322 1919
spec 26490 142 26491
spec 26485 17 26492
subst 26462 26463 26279 26482 26493
subst 26454 1257 25439 25475 26456
subst 26398 26460 26279 26494 26495
subst 26459 26396 26279 26496 26456
+ 1 26157
= 26385 26498
refl 26391
law 26500
subst 26499 161 1406 22250 26501
subst 26395 26164 26317 26358 26502
subst 26395 26317 26279 26321 26503
subst 26395 26279 26396 26497 26504
subst 26395 26396 26392 26458 26505
mp 26393 26394 26506
intro 26507
mp 26389 26390 26508
intro 26509
mp 25971 1919 26510
intro 26511
gen 26512
mp 1262 1919 26513
intro 26514
dne 26515
mp 25962 1919 26516
intro 26517
gen 26518
mp 1265 1919 26519
intro 26520
dne 26521
intro 26522
gen 26523
gen 26524
gen 26525
gen 26526
mp 1405 26384 26527
intro 26528
spec 22855 1 1919
= 1371 1369
spec 22843 5 1919
+ 142 14157
= 1 26533
refl 1369
law 26535
subst 26534 1369 1371 1919 26536
mp 26531 26532 26537
intro 26538
mp 22845 26530 26539
intro 26540
mp 22857 1919 26541
intro 26542
gen 26543
mp 1374 1919 26544
intro 26545
dne 26546
mp 22848 1919 26547
intro 26548
gen 26549
mp 1377 1919 26550
intro 26551
dne 26552
intro 26553
gen 26554
gen 26555
gen 26556
mp 1391 26529 26557
intro 26558
= 25298 23002
imp 26560 89
all 26561
imp 26562 89
spec 1363 0 1919
+ 1 23787
= 26565 26565
spec 26561 0 1919
refl 26565
law 26568
mp 26566 26567 26569
intro 26570
mp 26563 26564 26571
intro 26572
gen 26573
gen 26574
mp 1367 26559 26575
intro 26576
+ 25209 1320
= 26578 1342
imp 26579 89
all 26580
imp 26581 89
imp 26582 89
all 26583
imp 26584 89
+ 25209 1322
= 1341 26586
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
+ 1136 21253
+ 25665 7298
= 26594 26595
imp 26596 89
all 26597
imp 26598 89
imp 26599 89
all 26600
imp 26601 89
+ 25665 21253
= 26603 23973
imp 26604 89
all 26605
imp 26606 89
imp 26607 89
all 26608
imp 26609 89
= 26594 23973
imp 26611 89
all 26612
imp 26613 89
imp 26614 89
all 26615
imp 26616 89
imp 26610 26617
imp 26602 26618
+ 614 321
+ 26620 2391
= 26621 22880
imp 26622 89
all 26623
imp 26624 89
imp 26625 89
all 26626
imp 26627 89
= 26621 24118
imp 26629 89
all 26630
imp 26631 89
imp 26632 89
all 26633
imp 26634 89
imp 24125 26635
imp 26628 26636
all 26637
spec 26032 150 26033
spec 26638 18 26639
spec 26619 25 26640
+ 11130 21253
+ 24997 7298
= 26642 26643
imp 26644 89
all 26645
imp 26646 89
imp 26647 89
all 26648
imp 26649 89
imp 25345 26650
+ 11152 2391
+ 1290 2393
= 26652 26653
imp 26654 89
all 26655
imp 26656 89
imp 26657 89
all 26658
imp 26659 89
imp 26054 26660
all 26661
+ 148 3238
+ 1290 3240
= 26663 26664
imp 26665 89
all 26666
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
imp 26013 26671
all 26672
all 26673
spec 1302 142 1919
spec 26674 127 26675
spec 26662 17 26676
spec 26651 5 26677
mp 1330 26678 1919
mp 26593 26641 26679
+ 24880 2391
+ 1306 2393
= 26681 26682
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
all 26687
imp 26688 89
imp 26100 26689
all 26690
+ 1304 3238
+ 1306 3240
= 26692 26693
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
imp 26013 26700
all 26701
all 26702
spec 1318 142 1919
spec 26703 5 26704
spec 26691 1 26705
spec 25262 17 26706
mp 1339 26707 1919
mp 26585 26680 26708
intro 26709
intro 26710
gen 26711
gen 26712
gen 26713
gen 26714
gen 26715
mp 1356 26577 26716
intro 26717
+ 25371 1320
+ 24932 1322
= 26719 26720
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
all 26725
imp 26726 89
+ 142 607
+ 26728 21253
+ 24946 7298
= 26729 26730
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
all 26735
imp 26736 89
= 25372 26720
imp 26738 89
all 26739
imp 26740 89
spec 26735 5 1919
spec 26739 1 1919
= 1 25374
subst 26744 1307 25376 25431 25429
subst 25379 25376 1307 26745 25405
subst 25470 1257 1259 1919 25477
subst 25370 25353 1307 26746 26747
= 1 25369
subst 26749 25352 25434 25479 25477
subst 25373 25434 25352 26750 25468
subst 25373 25352 1307 26748 26751
mp 1308 26743 26752
intro 26753
mp 26741 26742 26754
intro 26755
mp 26737 1919 26756
intro 26757
gen 26758
mp 1262 1919 26759
intro 26760
dne 26761
mp 26727 1919 26762
intro 26763
gen 26764
mp 1265 1919 26765
intro 26766
dne 26767
intro 26768
gen 26769
gen 26770
gen 26771
gen 26772
mp 1319 26718 26773
intro 26774
+ 1340 12537
= 26776 26586
imp 26777 89
all 26778
imp 26779 89
spec 26600 5 1919
spec 26778 1 1919
= 26776 1
+ 1257 17
+ 24230 127
= 26785 1
+ 1259 17
+ 22849 127
= 26788 1
= 1 26578
= 26578 1
= 26578 25865
refl 1291
law 26793
subst 26792 1290 1306 25685 26794
subst 26791 1307 25407 25430 26795
subst 26791 25407 25376 25426 26796
subst 26790 1291 25376 26797 26794
+ 25380 17
+ 26231 127
= 26800 1
+ 22247 1290
+ 932 25209
= 26803 25382
refl 26802
law 26805
subst 26804 1290 1306 25685 26806
+ 26231 1
+ 932 143
= 26808 26809
+ 26439 1
+ 24375 8
= 26811 26812
all 26813
spec 23 22247 1919
spec 26814 127 26815
spec 26810 17 26816
subst 26801 26802 25376 26807 26817
= 26788 24787
refl 26787
law 26820
subst 26819 1259 25380 25401 26821
subst 26789 26799 25376 26818 26822
subst 26789 25376 1291 26798 26823
= 26785 24787
refl 26784
law 26826
subst 26825 1257 1259 1919 26827
subst 26786 26787 1291 26824 26828
= 1 26785
+ 25439 17
+ 26282 127
= 26832 1
+ 322 148
+ 24237 1340
= 26835 25441
spec 24366 17 24367
refl 26834
law 26838
subst 26836 148 1304 26837 26839
+ 26282 1
+ 24237 2248
= 26841 26842
+ 26486 1
+ 24303 8
= 26844 26845
all 26846
spec 23 322 1919
spec 26847 142 26848
spec 26843 17 26849
subst 26833 26834 25434 26840 26850
subst 26825 1257 25439 25475 26827
subst 26786 26831 25434 26851 26852
subst 26830 26784 25434 26853 26827
+ 1 12537
= 26776 26855
refl 1289
law 26857
subst 26856 148 1304 26837 26858
subst 26783 1305 25436 25467 26859
subst 26783 25436 25434 25462 26860
subst 26783 25434 26784 26854 26861
subst 26783 26784 1291 26829 26862
mp 1292 26782 26863
intro 26864
mp 26780 26781 26865
intro 26866
mp 26602 1919 26867
intro 26868
gen 26869
mp 1262 1919 26870
intro 26871
dne 26872
mp 26593 1919 26873
intro 26874
gen 26875
mp 1265 1919 26876
intro 26877
dne 26878
intro 26879
gen 26880
gen 26881
gen 26882
gen 26883
mp 1303 26775 26884
intro 26885
= 1321 7193
imp 26887 89
all 26888
imp 26889 89
imp 26890 89
all 26891
imp 26892 89
= 24133 24194
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
all 26898
imp 26899 89
= 26047 24203
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
all 26905
imp 26906 89
+ 785 3238
+ 607 3240
= 26908 26909
imp 26910 89
all 26911
imp 26912 89
imp 26913 89
all 26914
imp 26915 89
* 785 148
+ 614 26917
= 26918 24203
imp 26919 89
all 26920
imp 26921 89
spec 26914 150 1919
* 614 150
+ 607 26924
* 614 25
+ 142 26926
= 26925 26927
spec 26920 25 1919
= 26918 1
+ 25360 21253
+ 614 3250
+ 26932 3564
= 26933 1
+ 321 24396
+ 26935 21253
+ 607 3551
+ 26937 3564
= 26938 1
+ 22860 24396
+ 607 3564
+ 26941 3551
= 26942 1
+ 24194 24396
+ 12808 3551
= 26945 1
+ 24375 142
+ 20487 26947
* 785 150
+ 321 26949
= 1 26950
= 26950 1
+ 20487 24375
+ 142 26953
* 127 785
+ 1007 26955
+ 321 26956
= 26957 1
+ 142 24375
+ 20487 26959
+ 321 26955
+ 1007 26961
+ 1007 1
= 26962 26963
spec 24366 24375 24367
refl 26960
law 26966
subst 26964 26959 26947 26965 26967
+ 321 26963
+ 1007 2248
= 26969 26970
+ 607 8
+ 5 2265
= 26972 26973
all 26974
spec 34 142 1919
spec 26975 20487 26976
spec 26971 24375 26977
subst 26958 26960 26948 26968 26978
= 26950 2248
= 26949 1
* 614 42
* 785 1506
= 26983 1
+ 7298 24396
+ 2391 3551
= 26986 1
+ 20487 24396
+ 1007 3551
= 26989 26963
* 1 785
= 2393 26991
spec 66 614 1919
spec 26992 17 26993
refl 26988
law 26995
subst 26990 24396 24375 26994 26996
+ 1 3551
= 26986 26998
spec 26992 1 26993
refl 26985
law 27001
subst 26999 7298 20487 27000 27002
subst 26987 26988 26953 26997 27003
* 818 8
+ 3238 3240
= 27005 27006
all 27007
spec 74 614 1919
spec 27008 1 27009
spec 20590 17 27010
subst 26984 26985 26953 27004 27011
= 26949 2393
refl 26926
law 27014
subst 27013 25 42 24790 27015
subst 26981 26982 26953 27012 27016
refl 26927
law 27018
subst 26980 26926 26953 27017 27019
subst 26952 26954 26948 26979 27020
subst 26951 26927 26948 27021 27019
+ 20487 142
+ 27023 24375
+ 1007 321
+ 27025 26955
= 27026 1
+ 27025 1
= 27028 26970
* 17 818
+ 27030 5
+ 27031 1
+ 27030 8
= 27032 27033
all 27034
spec 23 20487 1919
spec 27035 142 27036
spec 27029 24375 27037
subst 27027 26960 26948 26968 27038
+ 27023 24396
+ 27025 3551
= 27041 27028
refl 27040
law 27043
subst 27042 24396 24375 26994 27044
= 26945 26998
= 12808 1
+ 142 20487
spec 24366 20487 24367
= 12808 2248
refl 24194
law 27051
subst 27050 7298 20487 27000 27052
subst 27047 27048 27023 27049 27053
refl 26944
law 27055
subst 27046 24194 27023 27054 27056
subst 26946 27040 27024 27045 27057
subst 26946 27024 26948 27039 27058
subst 26946 26948 26927 27022 27059
= 26942 26998
refl 26940
law 27062
subst 27061 22860 24194 1919 27063
subst 26943 26944 26927 27060 27064
+ 24375 321
+ 853 27066
= 1 26942
+ 853 321
+ 27069 24375
* 17 785
+ 27071 607
+ 27072 26955
= 27073 1
+ 321 24375
+ 853 27075
+ 607 26955
+ 27071 27077
+ 27071 1
= 27078 27079
+ 1 607
= 2265 27081
spec 15 321 1919
spec 27082 24375 27083
refl 27076
law 27085
subst 27080 27075 27066 27084 27086
+ 27072 1
+ 27071 2265
= 27088 27089
* 127 818
+ 27091 5
+ 27092 1
+ 27091 8
= 27093 27094
all 27095
spec 23 853 1919
spec 27096 321 27097
spec 27090 24375 27098
subst 27074 27076 27067 27087 27099
+ 27069 24396
+ 27072 3551
= 27102 27088
refl 27101
law 27104
subst 27103 24396 24375 26994 27105
= 26941 1
+ 321 853
spec 27082 853 27083
= 26941 2265
spec 26992 5 26993
refl 22860
law 27112
subst 27110 21253 853 27111 27113
subst 27107 27108 27069 27109 27114
subst 27061 22860 27069 27115 27063
subst 26943 27101 27070 27106 27116
subst 26943 27070 27067 27100 27117
subst 27068 26940 27067 27118 27063
+ 27066 853
+ 26955 607
+ 27121 27071
= 27122 1
+ 24375 27069
+ 26955 27079
+ 26955 1
+ 27071 27126
= 27125 27127
* 142 818
+ 27129 8
+ 27129 1
+ 5 27131
= 27130 27132
all 27133
spec 34 24375 1919
spec 27134 853 27135
spec 27128 321 27136
+ 24375 27108
+ 607 27071
+ 26955 27139
= 27140 27126
refl 27138
law 27142
subst 27141 27108 27069 27109 27143
+ 27121 1
+ 26955 2265
= 27145 27146
+ 27129 5
+ 27148 1
= 27149 27130
all 27150
spec 23 24375 1919
spec 27151 321 27152
spec 27147 853 27153
subst 27123 27138 27124 27144 27154
subst 27123 27124 27067 27137 27155
+ 27066 21253
+ 27121 3564
= 27158 27145
refl 27157
law 27160
subst 27159 21253 853 27111 27161
+ 1 3564
= 26938 27163
= 26937 1
= 26937 2265
refl 26935
law 27167
subst 27166 24396 24375 26994 27168
subst 27165 27075 27066 27084 27169
refl 26936
law 27171
subst 27164 26935 27066 27170 27172
subst 26939 27157 27120 27162 27173
subst 26939 27120 27067 27156 27174
subst 26939 27067 26940 27119 27175
subst 26939 26940 26927 27065 27176
= 26933 27163
refl 26931
law 27179
subst 27178 25360 26935 1919 27180
subst 26934 26936 26927 27177 27181
+ 24303 607
+ 853 27183
= 1 26933
+ 27183 853
* 142 785
+ 27187 614
+ 27188 27071
= 27189 1
+ 853 607
+ 24303 27191
+ 27187 27079
+ 27187 1
+ 27071 27194
= 27193 27195
* 321 818
+ 27197 8
+ 27197 1
+ 5 27199
= 27198 27200
all 27201
spec 34 24303 1919
spec 27202 853 27203
spec 27196 607 27204
+ 607 853
+ 24303 27206
+ 614 27071
+ 27187 27208
= 27209 27194
spec 16863 853 16864
refl 27207
law 27212
subst 27210 27206 27191 27211 27213
+ 27188 1
+ 27187 16861
= 27215 27216
+ 27197 5
+ 27218 1
= 27219 27198
all 27220
spec 23 24303 1919
spec 27221 607 27222
spec 27217 853 27223
subst 27190 27207 27192 27214 27224
subst 27190 27192 27184 27205 27225
+ 27183 21253
+ 27188 3564
= 27228 27215
refl 27227
law 27230
subst 27229 21253 853 27111 27231
= 26932 1
+ 607 24303
spec 16863 24303 16864
= 26932 16861
spec 26992 127 26993
refl 25360
law 27238
subst 27236 3563 24303 27237 27239
subst 27233 27234 27183 27235 27240
subst 27178 25360 27183 27241 27180
subst 26934 27227 27186 27232 27242
subst 26934 27186 27184 27226 27243
subst 27185 26931 27184 27244 27180
+ 853 24303
+ 607 27246
+ 27071 27187
+ 614 27248
= 27249 1
+ 853 27234
+ 614 27187
+ 27071 27252
= 27253 27079
refl 27251
law 27255
subst 27254 27234 27183 27235 27256
+ 614 27079
+ 27071 16861
= 27258 27259
+ 5 19460
= 20429 27261
all 27262
spec 34 607 1919
spec 27263 853 27264
spec 27260 24303 27265
subst 27250 27251 27184 27257 27266
= 26918 16861
= 26917 1
* 614 1506
* 785 1304
= 27271 1
+ 21253 3563
+ 3564 3250
= 27274 1
+ 853 3563
+ 27071 3250
= 27277 27079
refl 27276
law 27279
subst 27278 3563 24303 27237 27280
+ 1 3250
= 27274 27282
refl 27273
law 27284
subst 27283 21253 853 27111 27285
subst 27275 27276 27246 27281 27286
* 785 25
+ 3564 2393
= 27288 27289
spec 27008 5 27009
spec 27290 127 27291
subst 27272 27273 27246 27287 27292
= 26917 2393
spec 24245 5 24246
refl 26924
law 27296
subst 27294 150 1506 27295 27297
subst 27269 27270 27246 27293 27298
refl 26925
law 27300
subst 27268 26924 27246 27299 27301
subst 26930 27247 27184 27267 27302
subst 26930 27184 26931 27245 27303
subst 26930 26931 26927 27182 27304
mp 26928 26929 27305
intro 27306
mp 26922 26923 27307
intro 27308
mp 26916 1919 27309
intro 27310
gen 27311
mp 24197 1919 27312
intro 27313
dne 27314
mp 26907 1919 27315
intro 27316
gen 27317
mp 24200 1919 27318
intro 27319
dne 27320
mp 26900 1919 27321
intro 27322
gen 27323
mp 1262 1919 27324
intro 27325
dne 27326
mp 26893 1919 27327
intro 27328
gen 27329
mp 1265 1919 27330
intro 27331
dne 27332
intro 27333
intro 27334
gen 27335
gen 27336
gen 27337
gen 27338
mp 1288 26886 27339
intro 27340
= 128 142
imp 27342 89
all 27343
imp 27344 89
imp 27345 467
imp 147 206
imp 27347 89
imp 27346 27348
imp 27349 89
imp 27350 89
all 27351
imp 27352 89
spec 27351 1 1919
mp 1246 1919 24732
mp 132 1919 1919
intro 27356
dne 27357
intro 27358
mp 1247 27355 27359
intro 27360
mp 1250 27354 27361
intro 27362
mp 27353 1919 27363
intro 27364
gen 27365
mp 218 25845 27366
intro 27367
dne 27368
mp 1253 1919 27369
intro 27370
= 21547 5
imp 219 27372
imp 123 23785
imp 27374 89
imp 27373 27375
imp 27376 89
spec 1251 0 1919
= 20388 1
spec 228 5 25939
mp 219 27380 1919
mp 123 27381 1919
subst 27379 1 5 27382 21551
intro 27383
mp 27373 1919 27384
mp 27374 27385 23801
intro 27386
mp 27377 27378 27387
intro 27388
mp 1253 1919 27389
intro 27390
mp 215 27371 27391
intro 27392
dne 27393
gen 27394
gen 27395
mp 1255 27341 27396
intro 27397
imp 207 136
imp 1450 27399
spec 283 5 1919
spec 27400 1 27401
= 2248 142
imp 27403 89
all 27404
imp 27405 89
* 5 1936
s 27407
+ 27408 1
= 27409 327
imp 27410 89
all 27411
imp 27412 89
+ 332 27407
= 142 27414
imp 27415 89
all 27416
imp 27417 89
imp 27418 89
imp 27413 27419
imp 27420 89
imp 320 27421
imp 6549 27422
all 27423
all 27424
imp 27425 2707
imp 27426 89
imp 27427 89
imp 301 27428
imp 27429 89
imp 27430 89
all 27431
imp 27432 89
imp 27433 89
all 27434
imp 27435 89
imp 1175 27422
all 27437
all 27438
imp 27439 2357
imp 27440 89
imp 27441 89
imp 301 27442
imp 27443 89
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 27450 1450
imp 27436 27451
imp 27406 27452
= 2265 321
imp 27454 89
all 27455
imp 27456 89
* 5 2012
s 27458
+ 27459 1
= 27460 327
imp 27461 89
all 27462
imp 27463 89
+ 332 27458
= 142 27465
imp 27466 89
all 27467
imp 27468 89
imp 27469 89
imp 27464 27470
imp 27471 89
imp 320 27472
imp 1940 27473
all 27474
all 27475
imp 27476 19616
imp 27477 89
imp 27478 89
imp 301 27479
imp 27480 89
imp 27481 89
all 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
imp 6549 27473
all 27488
all 27489
imp 27490 19495
imp 27491 89
imp 27492 89
imp 301 27493
imp 27494 89
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
all 27499
imp 27500 89
imp 27501 280
imp 27487 27502
imp 27457 27503
all 27504
= 16861 127
imp 27506 89
all 27507
imp 27508 89
* 5 2080
s 27510
+ 27511 1
= 27512 327
imp 27513 89
all 27514
imp 27515 89
+ 332 27510
= 142 27517
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
imp 27516 27522
imp 27523 89
imp 320 27524
imp 2016 27525
all 27526
all 27527
imp 27528 19766
imp 27529 89
imp 27530 89
imp 301 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 1006 27525
all 27540
all 27541
imp 27542 1041
imp 27543 89
imp 27544 89
imp 301 27545
imp 27546 89
imp 27547 89
all 27548
imp 27549 89
imp 27550 89
all 27551
imp 27552 89
imp 27553 280
imp 27539 27554
imp 27509 27555
all 27556
all 27557
* 5 2564
s 27559
+ 27560 1
= 27561 327
imp 27562 89
all 27563
imp 27564 89
+ 332 27559
= 142 27566
imp 27567 89
all 27568
imp 27569 89
imp 27570 89
imp 27565 27571
imp 27572 89
imp 320 27573
imp 1175 27574
all 27575
all 27576
imp 27577 1194
imp 27578 89
imp 27579 89
imp 301 27580
imp 27581 89
imp 27582 89
all 27583
imp 27584 89
imp 27585 89
all 27586
imp 27587 89
imp 1006 27574
all 27589
all 27590
imp 27591 1041
imp 27592 89
imp 27593 89
imp 301 27594
imp 27595 89
imp 27596 89
all 27597
imp 27598 89
imp 27599 89
all 27600
imp 27601 89
imp 27602 280
imp 27588 27603
imp 147 27604
all 27605
all 27606
all 27607
spec 1226 142 1919
spec 27608 127 27609
spec 27558 17 27610
spec 27505 5 27611
spec 27453 1 27612
mp 147 27613 1919
mp 1205 27614 1919
mp 1219 27615 1919
mp 280 27402 27616
imp 27450 250
imp 778 27473
all 27619
all 27620
imp 27621 872
imp 27622 89
imp 27623 89
imp 301 27624
imp 27625 89
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
all 27630
imp 27631 89
imp 27632 250
all 27633
spec 1231 142 1919
mp 1236 27635 1919
spec 27634 17 27636
spec 27618 1 27637
mp 1219 27638 1919
mp 250 23805 27639
mp 22645 27640 23809
intro 27641
mp 207 27617 27642
intro 27643
intro 27644
intro 27645
intro 27646
gen 27647
gen 27648
gen 27649
gen 27650
gen 27651
mp 1245 27398 27652
intro 27653
imp 1002 250
all 27655
imp 1229 27656
all 27657
imp 974 250
all 27659
ind 1229
imp 305 868
all 27662
all 27663
imp 27664 963
imp 27665 89
imp 27666 89
imp 301 27667
imp 27668 89
imp 27669 89
all 27670
imp 27671 89
imp 27672 89
all 27673
imp 27674 89
imp 27675 975
spec 977 5 1919
spec 27676 1 27677
mp 974 27678 1919
subst 18183 1 51 27679 23808
spec 107 51 1919
subst 250 51 1 27680 27681
intro 27682
gen 27683
mp 27660 27661 27684
imp 7314 1022
all 27686
all 27687
= 760 7345
imp 27689 89
all 27690
imp 27691 89
+ 7350 127
= 17 27693
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
imp 27692 27698
imp 27699 89
imp 27700 89
imp 27688 27701
imp 27702 89
imp 27703 89
imp 301 27704
imp 27705 89
imp 27706 89
all 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
imp 1178 2357
imp 27713 89
imp 27714 89
imp 301 27715
imp 27716 89
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
= 5 22273
imp 27724 89
imp 27723 27725
imp 27726 89
imp 27727 89
all 27728
imp 27729 89
imp 27712 27730
imp 888 1110
all 27732
all 27733
imp 27734 991
imp 27735 89
imp 27736 89
imp 301 27737
imp 27738 89
imp 27739 89
all 27740
imp 27741 89
imp 27742 89
all 27743
imp 27744 89
imp 1006 27422
all 27746
all 27747
imp 27748 1041
imp 27749 89
imp 27750 89
imp 301 27751
imp 27752 89
imp 27753 89
all 27754
imp 27755 89
imp 27756 89
all 27757
imp 27758 89
= 5 22247
imp 27760 89
imp 27759 27761
imp 27762 89
imp 27763 89
all 27764
imp 27765 89
imp 27745 27766
all 27767
spec 1063 17 1919
spec 27768 5 27769
spec 27731 1 27770
mp 1002 27771 1919
mp 1054 1919 1919
intro 27773
intro 27774
mp 1056 1919 27775
intro 27776
dne 27777
subst 1567 5 1053 27778 22194
spec 263 1 1919
spec 262 127 27780
imp 27723 250
spec 27782 1 1919
mp 1052 1919 1919
intro 27784
intro 27785
mp 1056 1919 27786
intro 27787
dne 27788
mp 1052 27783 27789
mp 250 27781 27790
mp 455 27791 1919
subst 250 1053 5 27779 27792
mp 256 1919 27793
intro 27794
gen 27795
mp 1059 27772 27796
intro 27797
dne 27798
intro 27799
gen 27800
intro 27801
gen 27802
mp 27658 27685 27803
intro 27804
gen 27805
mp 1232 27654 27806
intro 27807
imp 27632 89
all 27809
imp 778 27525
all 27811
all 27812
imp 27813 872
imp 27814 89
imp 27815 89
imp 301 27816
imp 27817 89
imp 27818 89
all 27819
imp 27820 89
imp 27821 89
all 27822
imp 27823 89
imp 27824 89
all 27825
imp 27826 89
spec 930 321 1919
spec 27827 1 27828
imp 27490 2707
imp 27830 89
imp 27831 89
imp 301 27832
imp 27833 89
imp 27834 89
all 27835
imp 27836 89
imp 27837 89
all 27838
imp 27839 89
s 12528
+ 27841 1
= 27842 2693
imp 27843 89
all 27844
imp 27845 89
+ 2698 12528
= 17 27847
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
imp 27846 27852
imp 27853 89
imp 27854 89
imp 27490 27855
imp 27856 89
imp 27857 89
imp 301 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
imp 27863 89
all 27864
imp 27865 89
imp 1940 27525
all 27867
all 27868
s 3422
+ 27870 1
= 27871 1964
imp 27872 89
all 27873
imp 27874 89
+ 1969 3422
= 17 27876
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
imp 27875 27881
imp 27882 89
imp 27883 89
imp 27869 27884
imp 27885 89
imp 27886 89
imp 301 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 27892 89
all 27893
imp 27894 89
imp 27869 19640
imp 27896 89
imp 27897 89
imp 301 27898
imp 27899 89
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
all 27904
imp 27905 89
imp 27906 25544
imp 27895 27907
imp 2016 27574
all 27909
all 27910
imp 27911 19766
imp 27912 89
imp 27913 89
imp 301 27914
imp 27915 89
imp 27916 89
all 27917
imp 27918 89
imp 27919 89
all 27920
imp 27921 89
imp 27911 2036
imp 27923 89
imp 27924 89
imp 301 27925
imp 27926 89
imp 27927 89
all 27928
imp 27929 89
imp 27930 89
all 27931
imp 27932 89
imp 27933 119
imp 27922 27934
all 27935
* 5 2756
s 27937
+ 27938 1
= 27939 327
imp 27940 89
all 27941
imp 27942 89
+ 332 27937
= 142 27944
imp 27945 89
all 27946
imp 27947 89
imp 27948 89
imp 27943 27949
imp 27950 89
imp 320 27951
imp 1006 27952
all 27953
all 27954
imp 27955 1077
imp 27956 89
imp 27957 89
imp 301 27958
imp 27959 89
imp 27960 89
all 27961
imp 27962 89
imp 27963 89
all 27964
imp 27965 89
imp 27955 1041
imp 27967 89
imp 27968 89
imp 301 27969
imp 27970 89
imp 27971 89
all 27972
imp 27973 89
imp 27974 89
all 27975
imp 27976 89
imp 27977 119
imp 27966 27978
all 27979
all 27980
spec 1093 607 1919
spec 27981 142 27982
spec 27936 358 27983
spec 27908 17 27984
imp 606 27525
all 27986
all 27987
= 27871 13006
imp 27989 89
all 27990
imp 27991 89
+ 13011 3422
= 17 27993
imp 27994 89
all 27995
imp 27996 89
imp 27997 89
imp 27992 27998
imp 27999 89
imp 28000 89
imp 27988 28001
imp 28002 89
imp 28003 89
imp 301 28004
imp 28005 89
imp 28006 89
all 28007
imp 28008 89
imp 28009 89
all 28010
imp 28011 89
+ 2012 614
= 184 28013
imp 28014 89
all 28015
imp 28016 89
imp 28017 27525
all 28018
all 28019
s 3563
+ 28021 1
+ 818 321
s 28023
* 28024 5
s 28025
= 28022 28026
imp 28027 89
all 28028
imp 28029 89
* 1 28026
+ 28031 3563
= 17 28032
imp 28033 89
all 28034
imp 28035 89
imp 28036 89
imp 28030 28037
imp 28038 89
imp 28039 89
imp 28020 28040
imp 28041 89
imp 28042 89
imp 301 28043
imp 28044 89
imp 28045 89
all 28046
imp 28047 89
imp 28048 89
all 28049
imp 28050 89
imp 27553 28051
imp 778 27574
all 28053
all 28054
imp 28055 872
imp 28056 89
imp 28057 89
imp 301 28058
imp 28059 89
imp 28060 89
all 28061
imp 28062 89
imp 28063 89
all 28064
imp 28065 89
+ 2080 607
= 184 28067
imp 28068 89
all 28069
imp 28070 89
imp 28071 27574
all 28072
all 28073
s 3551
+ 28075 1
+ 1936 142
s 28077
* 28078 5
s 28079
= 28076 28080
imp 28081 89
all 28082
imp 28083 89
* 1 28080
+ 28085 3551
= 17 28086
imp 28087 89
all 28088
imp 28089 89
imp 28090 89
imp 28084 28091
imp 28092 89
imp 28093 89
imp 28074 28094
imp 28095 89
imp 28096 89
imp 301 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
all 28103
imp 28104 89
imp 28066 28105
all 28106
imp 27476 6636
imp 28108 89
imp 28109 89
imp 301 28110
imp 28111 89
imp 28112 89
all 28113
imp 28114 89
imp 28115 89
all 28116
imp 28117 89
imp 27528 2036
imp 28119 89
imp 28120 89
imp 301 28121
imp 28122 89
imp 28123 89
all 28124
imp 28125 89
imp 28126 89
all 28127
imp 28128 89
imp 778 27952
all 28130
all 28131
imp 28132 872
imp 28133 89
imp 28134 89
imp 301 28135
imp 28136 89
imp 28137 89
all 28138
imp 28139 89
imp 28140 89
all 28141
imp 28142 89
+ 2564 607
= 184 28144
imp 28145 89
all 28146
imp 28147 89
imp 28148 27952
all 28149
all 28150
+ 2012 142
s 28152
* 28153 5
s 28154
= 1135 28155
imp 28156 89
all 28157
imp 28158 89
* 1 28155
+ 28160 1133
= 17 28161
imp 28162 89
all 28163
imp 28164 89
imp 28165 89
imp 28159 28166
imp 28167 89
imp 28168 89
imp 28151 28169
imp 28170 89
imp 28171 89
imp 301 28172
imp 28173 89
imp 28174 89
all 28175
imp 28176 89
imp 28177 89
all 28178
imp 28179 89
imp 28143 28180
all 28181
all 28182
imp 28129 28183
* 5 2842
s 28185
+ 28186 1
= 28187 327
imp 28188 89
all 28189
imp 28190 89
+ 332 28185
= 142 28192
imp 28193 89
all 28194
imp 28195 89
imp 28196 89
imp 28191 28197
imp 28198 89
imp 320 28199
imp 778 28200
all 28201
all 28202
imp 28203 872
imp 28204 89
imp 28205 89
imp 301 28206
imp 28207 89
imp 28208 89
all 28209
imp 28210 89
imp 28211 89
all 28212
imp 28213 89
imp 1129 28200
all 28215
all 28216
imp 28217 1153
imp 28218 89
imp 28219 89
imp 301 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 28225 89
all 28226
imp 28227 89
imp 28214 28228
all 28229
all 28230
imp 28066 28231
all 28232
spec 1170 607 1919
spec 28233 321 28234
spec 28184 127 28235
mp 28118 28236 1919
spec 28107 5 28237
spec 28052 1 28238
mp 27632 28239 1919
subst 28012 570 142 1919 28240
mp 27866 27985 28241
mp 27840 28242 1919
= 358 358
= 1370 1368
imp 28245 89
spec 28246 1 1919
mp 28244 28247 22148
intro 28248
subst 22028 358 17 28243 28249
mp 1611 1919 28250
intro 28251
gen 28252
mp 27810 27829 28253
intro 28254
dne 28255
mp 362 1919 28256
intro 28257
gen 28258
mp 146 1919 28259
intro 28260
dne 28261
intro 28262
intro 28263
intro 28264
gen 28265
gen 28266
gen 28267
gen 28268
gen 28269
mp 1227 27808 28270
intro 28271
+ 785 884
= 184 28273
imp 28274 89
all 28275
imp 28276 89
imp 28277 1110
all 28278
all 28279
+ 607 656
s 28281
* 28282 5
s 28283
= 1135 28284
imp 28285 89
all 28286
imp 28287 89
* 1 28284
+ 28289 1133
= 17 28290
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
imp 28288 28295
imp 28296 89
imp 28297 89
imp 28280 28298
imp 28299 89
imp 28300 89
imp 301 28301
imp 28302 89
imp 28303 89
all 28304
imp 28305 89
imp 28306 89
all 28307
imp 28308 89
imp 27745 28309
all 28310
imp 1166 28311
all 28312
imp 305 1022
all 28314
all 28315
imp 28316 963
imp 28317 89
imp 28318 89
imp 301 28319
imp 28320 89
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
all 28325
imp 28326 89
= 184 16871
imp 28328 89
all 28329
imp 28330 89
imp 28331 1022
all 28332
all 28333
s 1677
+ 28335 1
+ 321 0
s 28337
* 28338 5
s 28339
= 28336 28340
imp 28341 89
all 28342
imp 28343 89
* 1 28340
+ 28345 1677
= 17 28346
imp 28347 89
all 28348
imp 28349 89
imp 28350 89
imp 28344 28351
imp 28352 89
imp 28353 89
imp 28334 28354
imp 28355 89
imp 28356 89
imp 301 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 28327 28365
all 28366
ind 1166
= 184 16213
imp 28369 89
all 28370
imp 28371 89
imp 28372 1110
all 28373
all 28374
* 16870 5
s 28376
= 760 28377
imp 28378 89
all 28379
imp 28380 89
* 1 28377
+ 28382 127
= 17 28383
imp 28384 89
all 28385
imp 28386 89
imp 28387 89
imp 28381 28388
imp 28389 89
imp 28390 89
imp 28375 28391
imp 28392 89
imp 28393 89
imp 301 28394
imp 28395 89
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
all 28400
imp 28401 89
imp 305 1110
all 28403
all 28404
imp 28405 963
imp 28406 89
imp 28407 89
imp 301 28408
imp 28409 89
imp 28410 89
all 28411
imp 28412 89
imp 28413 89
all 28414
imp 28415 89
imp 28416 975
spec 977 127 1919
spec 28417 1 28418
mp 28327 28419 1919
subst 18183 1 51 28420 23808
subst 22557 51 1 28421 13962
subst 21657 59 5 28422 21662
imp 606 1110
all 28424
all 28425
= 2441 13006
imp 28427 89
all 28428
imp 28429 89
+ 13011 321
= 17 28431
imp 28432 89
all 28433
imp 28434 89
imp 28435 89
imp 28430 28436
imp 28437 89
imp 28438 89
imp 28426 28439
imp 28440 89
imp 28441 89
imp 301 28442
imp 28443 89
imp 28444 89
all 28445
imp 28446 89
imp 28447 89
all 28448
imp 28449 89
subst 28450 17 20390 25111 1919
subst 28402 5 59 28423 28451
intro 28452
gen 28453
mp 28367 28368 28454
imp 7314 27422
all 28456
all 28457
imp 28458 27701
imp 28459 89
imp 28460 89
imp 301 28461
imp 28462 89
imp 28463 89
all 28464
imp 28465 89
imp 28466 89
all 28467
imp 28468 89
imp 1175 27473
all 28470
all 28471
imp 28472 2357
imp 28473 89
imp 28474 89
imp 301 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
imp 28480 89
all 28481
imp 28482 89
= 5 21207
imp 28484 89
imp 28483 28485
imp 28486 89
imp 28487 89
all 28488
imp 28489 89
imp 28469 28490
imp 888 27473
all 28492
all 28493
imp 28494 991
imp 28495 89
imp 28496 89
imp 301 28497
imp 28498 89
imp 28499 89
all 28500
imp 28501 89
imp 28502 89
all 28503
imp 28504 89
= 5 20487
imp 28506 89
imp 27553 28507
imp 28508 89
imp 28509 89
all 28510
imp 28511 89
imp 28505 28512
all 28513
spec 1063 142 1919
spec 28514 5 28515
spec 28491 1 28516
mp 27745 28517 1919
+ 818 1960
= 184 28519
imp 28520 89
all 28521
imp 28522 89
imp 28523 27422
all 28524
all 28525
s 7980
+ 28527 1
+ 614 658
s 28529
* 28530 5
s 28531
= 28528 28532
imp 28533 89
all 28534
imp 28535 89
* 1 28532
+ 28537 7980
= 17 28538
imp 28539 89
all 28540
imp 28541 89
imp 28542 89
imp 28536 28543
imp 28544 89
imp 28545 89
imp 28526 28546
imp 28547 89
imp 28548 89
imp 301 28549
imp 28550 89
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
+ 1936 1962
= 184 28558
imp 28559 89
all 28560
imp 28561 89
imp 28562 27473
all 28563
all 28564
s 28273
* 28566 5
s 28567
= 760 28568
imp 28569 89
all 28570
imp 28571 89
* 1 28568
+ 28573 127
= 17 28574
imp 28575 89
all 28576
imp 28577 89
imp 28578 89
imp 28572 28579
imp 28580 89
imp 28581 89
imp 28565 28582
imp 28583 89
imp 28584 89
imp 301 28585
imp 28586 89
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
all 28591
imp 28592 89
* 358 321
* 1368 607
= 28595 1
* 127 22247
* 142 932
= 28598 1370
subst 1567 5 22247 1919 22194
refl 28597
law 28601
subst 28599 22247 5 28600 28602
* 1 892
= 1 28598
= 28598 1
* 1053 321
spec 22369 321 22371
= 28595 21207
refl 28594
law 28610
subst 28609 358 1053 22376 28611
= 1 28595
spec 22382 321 22383
subst 28613 28594 28597 28614 28611
subst 28606 28594 28607 28612 28615
subst 28606 28607 28604 28608 28616
subst 28605 28597 28604 28617 28602
subst 28596 28607 28604 28608 28612
subst 28596 28604 28597 28618 28619
subst 28596 28597 163 28603 28620
imp 606 27473
all 28622
all 28623
* 3422 818
s 28625
+ 28626 1
= 28627 13006
imp 28628 89
all 28629
imp 28630 89
+ 13011 28625
= 17 28632
imp 28633 89
all 28634
imp 28635 89
imp 28636 89
imp 28631 28637
imp 28638 89
imp 28639 89
imp 28624 28640
imp 28641 89
imp 28642 89
imp 301 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
all 28649
imp 28650 89
s 148
+ 142 183
s 1340
= 28654 1
+ 51 1304
+ 321 396
= 1 28657
= 28657 1
+ 142 18594
+ 321 17509
= 28661 1
+ 51 148
+ 51 1340
= 28664 246
refl 28663
law 28666
subst 28665 148 1304 26837 28667
+ 321 246
+ 51 2248
= 28669 28670
spec 26975 51 26976
spec 28671 17 28672
subst 28662 28663 28656 28668 28673
= 28657 2248
= 396 1
spec 24788 51 24789
= 1 20170
= 20170 1
s 23014
= 28680 208
refl 20391
law 28682
subst 28681 20390 17 25110 28683
addS 17 0
law 28685
subst 28679 20391 183 28684 28686
refl 20149
law 28688
subst 28678 20149 183 28687 28689
subst 28676 20149 18594 28677 28690
refl 28653
law 28692
subst 28675 183 18594 28691 28693
subst 28659 28660 28656 28674 28694
subst 28658 28653 28656 28695 28693
+ 1304 51
+ 25371 51
= 28698 1
+ 17 19593
+ 127 246
+ 51 128
= 28701 28702
spec 25389 51 25390
spec 28703 142 28704
+ 17 19996
+ 127 20084
= 28707 128
spec 24366 51 24367
refl 28706
law 28710
subst 28708 19996 19593 28709 28711
spec 25458 51 25459
subst 28699 28706 28700 28712 28713
subst 28699 28700 28656 28705 28714
s 1304
= 1 28698
+ 1304 0
s 28718
+ 25371 0
s 28720
= 28721 208
add0 1304
law 28723
refl 28719
law 28725
subst 28722 28718 1304 28724 28726
addS 1304 0
law 28728
subst 28699 28719 28716 28727 28729
refl 28697
law 28731
subst 28717 28697 28716 28730 28732
= 28654 208
refl 28652
law 28735
subst 28734 148 1304 26837 28736
subst 28655 28716 28697 28733 28737
subst 28655 28697 28656 28715 28738
subst 28655 28656 28653 28696 28739
+ 818 614
= 184 28741
imp 28742 89
all 28743
imp 28744 89
imp 28745 27422
all 28746
all 28747
s 26620
* 28749 5
s 28750
= 27842 28751
imp 28752 89
all 28753
imp 28754 89
* 1 28751
+ 28756 12528
= 17 28757
imp 28758 89
all 28759
imp 28760 89
imp 28761 89
imp 28755 28762
imp 28763 89
imp 28764 89
imp 28748 28765
imp 28766 89
imp 28767 89
imp 301 28768
imp 28769 89
imp 28770 89
all 28771
imp 28772 89
imp 28773 89
all 28774
imp 28775 89
+ 1936 785
= 184 28777
imp 28778 89
all 28779
imp 28780 89
imp 28781 27473
all 28782
all 28783
s 1125
* 28785 5
s 28786
= 760 28787
imp 28788 89
all 28789
imp 28790 89
* 1 28787
+ 28792 127
= 17 28793
imp 28794 89
all 28795
imp 28796 89
imp 28797 89
imp 28791 28798
imp 28799 89
imp 28800 89
imp 28784 28801
imp 28802 89
imp 28803 89
imp 301 28804
imp 28805 89
imp 28806 89
all 28807
imp 28808 89
imp 28809 89
all 28810
imp 28811 89
s 28777
= 184 28813
imp 28814 89
all 28815
imp 28816 89
imp 28817 27473
all 28818
all 28819
s 27091
+ 28821 1
s 28785
* 28823 5
s 28824
= 28822 28825
imp 28826 89
all 28827
imp 28828 89
* 1 28825
+ 28830 27091
= 17 28831
imp 28832 89
all 28833
imp 28834 89
imp 28835 89
imp 28829 28836
imp 28837 89
imp 28838 89
imp 28820 28839
imp 28840 89
imp 28841 89
imp 301 28842
imp 28843 89
imp 28844 89
all 28845
imp 28846 89
imp 28847 89
all 28848
imp 28849 89
imp 28812 28850
imp 888 27525
all 28852
all 28853
* 127 1936
s 28855
+ 28856 1
= 28857 897
imp 28858 89
all 28859
imp 28860 89
+ 902 28855
= 17 28862
imp 28863 89
all 28864
imp 28865 89
imp 28866 89
imp 28861 28867
imp 28868 89
imp 28869 89
imp 28854 28870
imp 28871 89
imp 28872 89
imp 301 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
all 28879
imp 28880 89
imp 27824 28881
all 28882
spec 925 321 1919
spec 28883 148 28884
spec 28851 358 28885
= 28022 28787
imp 28887 89
all 28888
imp 28889 89
+ 28792 3563
= 17 28891
imp 28892 89
all 28893
imp 28894 89
imp 28895 89
imp 28890 28896
imp 28897 89
imp 28898 89
imp 28784 28899
imp 28900 89
imp 28901 89
imp 301 28902
imp 28903 89
imp 28904 89
all 28905
imp 28906 89
imp 28907 89
all 28908
imp 28909 89
imp 28483 28910
spec 28911 1 1919
mp 27759 28912 1919
mp 28776 28886 28913
subst 28651 28652 28653 28740 28914
subst 28593 28594 163 28621 28915
intro 28916
mp 27760 1919 1919
intro 28918
intro 28919
mp 27762 1919 28920
intro 28921
dne 28922
mp 27760 28917 28923
intro 28924
mp 27759 1919 1919
intro 28926
intro 28927
mp 27762 1919 28928
intro 28929
dne 28930
mp 27759 28925 28931
intro 28932
mp 27763 28933 1919
mp 28557 1919 28934
intro 28935
gen 28936
mp 27765 28518 28937
intro 28938
dne 28939
intro 28940
gen 28941
intro 28942
gen 28943
mp 28313 28455 28944
intro 28945
gen 28946
gen 28947
gen 28948
mp 1171 28272 28949
intro 28950
imp 27688 7359
imp 28952 89
imp 28953 89
imp 301 28954
imp 28955 89
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
all 28960
imp 28961 89
imp 27712 119
imp 28962 28963
all 28964
all 28965
imp 1092 28966
all 28967
imp 27664 2068
imp 28969 89
imp 28970 89
imp 301 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
imp 28976 89
all 28977
imp 28978 89
imp 27675 119
imp 28979 28980
all 28981
all 28982
ind 1092
imp 28327 975
spec 977 17 1919
spec 28985 1 28986
mp 27675 28987 1919
subst 18183 1 51 28988 23808
spec 28985 5 28986
mp 28979 28990 1919
subst 1693 51 1 28989 28991
intro 28992
intro 28993
gen 28994
gen 28995
mp 28983 28984 28996
= 17 22273
imp 28998 89
imp 27723 28999
imp 29000 89
imp 29001 89
all 29002
= 184 1962
imp 29004 89
all 29005
imp 29006 89
imp 29007 1110
all 29008
all 29009
* 20103 5
s 29011
= 760 29012
imp 29013 89
all 29014
imp 29015 89
* 1 29012
+ 29017 127
= 17 29018
imp 29019 89
all 29020
imp 29021 89
imp 29022 89
imp 29016 29023
imp 29024 89
imp 29025 89
imp 29010 29026
imp 29027 89
imp 29028 89
imp 301 29029
imp 29030 89
imp 29031 89
all 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 27425 19495
imp 29038 89
imp 29039 89
imp 301 29040
imp 29041 89
imp 29042 89
all 29043
imp 29044 89
imp 29045 89
all 29046
imp 29047 89
imp 29048 27761
imp 29049 89
imp 29050 89
all 29051
imp 29052 89
imp 29037 29053
imp 888 27422
all 29055
all 29056
imp 29057 991
imp 29058 89
imp 29059 89
imp 301 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
all 29066
imp 29067 89
imp 1006 27473
all 29069
all 29070
imp 29071 1041
imp 29072 89
imp 29073 89
imp 301 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
imp 29079 89
all 29080
imp 29081 89
imp 29082 28485
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 29068 29087
all 29088
spec 1063 127 1919
spec 29089 17 29090
spec 29054 5 29091
mp 28962 29092 1919
= 17 22247
imp 29094 89
imp 29048 29095
imp 29096 89
imp 29097 89
all 29098
= 657 29012
imp 29100 89
all 29101
imp 29102 89
+ 29017 142
= 17 29104
imp 29105 89
all 29106
imp 29107 89
imp 29108 89
imp 29103 29109
imp 29110 89
imp 29111 89
imp 29010 29112
imp 29113 89
imp 29114 89
imp 301 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
imp 29120 89
all 29121
imp 29122 89
= 184 2020
imp 29124 89
all 29125
imp 29126 89
imp 29127 27422
all 29128
all 29129
= 760 3502
imp 29131 89
all 29132
imp 29133 89
+ 3507 127
= 17 29135
imp 29136 89
all 29137
imp 29138 89
imp 29139 89
imp 29134 29140
imp 29141 89
imp 29142 89
imp 29130 29143
imp 29144 89
imp 29145 89
imp 301 29146
imp 29147 89
imp 29148 89
all 29149
imp 29150 89
imp 29151 89
all 29152
imp 29153 89
imp 27476 19640
imp 29155 89
imp 29156 89
imp 301 29157
imp 29158 89
imp 29159 89
all 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
imp 29165 28485
imp 29166 89
imp 29167 89
all 29168
imp 29169 89
imp 29154 29170
spec 28514 127 28515
spec 29171 5 29172
mp 29123 29173 1919
= 127 17
= 24237 1
mp 29094 1919 1919
intro 29177
intro 29178
mp 29096 1919 29179
intro 29180
dne 29181
subst 1547 17 22247 29182 18401
= 24237 21207
= 657 2693
imp 29185 89
all 29186
imp 29187 89
+ 2698 142
= 17 29189
imp 29190 89
all 29191
imp 29192 89
imp 29193 89
imp 29188 29194
imp 29195 89
imp 29196 89
imp 27425 29197
imp 29198 89
imp 29199 89
imp 301 29200
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
imp 29205 89
all 29206
imp 29207 89
imp 27476 6507
imp 29209 89
imp 29210 89
imp 301 29211
imp 29212 89
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
all 29217
imp 29218 89
imp 29165 1693
imp 29219 29220
imp 28129 119
imp 27539 29222
all 29223
spec 29224 5 1919
spec 29221 1 29225
= 127 322
imp 29227 89
imp 29208 29228
mp 29208 1919 1919
intro 29230
intro 29231
mp 29229 1919 29232
intro 29233
dne 29234
mp 29208 29226 29235
mp 29048 1919 1919
intro 29237
intro 29238
mp 29096 1919 29239
intro 29240
dne 29241
mp 29048 29236 29242
refl 322
law 29244
subst 29184 5 1 29243 29245
subst 29176 22247 17 29183 29246
mp 29227 1919 1919
intro 29248
intro 29249
mp 29229 1919 29250
intro 29251
dne 29252
subst 25719 322 17 29247 29253
mp 29175 1919 29254
intro 29255
gen 29256
mp 29099 29174 29257
intro 29258
dne 29259
mp 37 1919 29260
intro 29261
gen 29262
mp 29003 29093 29263
intro 29264
dne 29265
intro 29266
intro 29267
gen 29268
gen 29269
intro 29270
gen 29271
mp 28968 28997 29272
gen 29273
mp 1094 28951 29274
intro 29275
imp 29003 89
= 127 22247
imp 29278 89
imp 29048 29279
imp 29280 89
imp 29281 89
all 29282
imp 29283 89
* 658 17
s 29285
= 7 29286
imp 29287 89
all 29288
imp 29289 89
* 1 29286
+ 29291 5
= 127 29292
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
imp 29290 29297
imp 29298 89
imp 29299 89
all 29300
= 321 313
imp 29302 89
all 29303
imp 29304 89
imp 29305 89
imp 311 29306
imp 29307 89
imp 29308 89
all 29309
imp 29310 89
all 29311
spec 433 5 1919
spec 29312 1 29313
spec 431 127 29314
= 142 21207
imp 29316 89
imp 29165 29317
imp 29318 89
imp 29319 89
all 29320
imp 29321 89
spec 29320 1 1919
= 142 294
imp 29324 89
all 29325
imp 29326 89
imp 29327 89
imp 292 29328
imp 29329 89
= 607 313
imp 29331 89
all 29332
imp 29333 89
imp 29334 89
imp 311 29335
imp 29336 89
= 607 1102
imp 29338 89
all 29339
imp 29340 89
imp 29341 89
imp 1101 29342
imp 29343 89
imp 29337 29344
imp 1175 29345
all 29346
all 29347
= 184 1180
imp 29349 89
all 29350
imp 29351 89
+ 1185 17
= 142 29353
imp 29354 89
all 29355
imp 29356 89
imp 29357 89
imp 29352 29358
imp 29359 89
imp 29360 89
imp 29348 29361
imp 29362 89
imp 29363 89
imp 29330 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
spec 29046 17 1919
s 13926
= 286 29371
imp 29372 89
all 29373
imp 29374 89
* 1 29371
+ 29376 51
= 127 29377
imp 29378 89
all 29379
imp 29380 89
imp 29381 89
imp 29375 29382
imp 29383 89
* 325 142
s 29385
= 1009 29386
imp 29387 89
all 29388
imp 29389 89
* 1 29386
+ 29391 1007
= 321 29392
imp 29393 89
all 29394
imp 29395 89
imp 29396 89
imp 29390 29397
imp 29398 89
imp 842 29399
imp 1006 29400
all 29401
all 29402
imp 29403 29300
imp 29404 89
imp 29405 89
imp 29384 29406
imp 29407 89
spec 29367 5 1919
mp 29384 1919 1919
= 760 1962
imp 29411 89
all 29412
imp 29413 89
= 7 479
imp 29415 89
all 29416
imp 29417 89
* 1 479
+ 29419 5
= 607 29420
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
imp 29418 29425
imp 29426 89
* 5613 321
s 29428
= 1097 29429
imp 29430 89
all 29431
imp 29432 89
* 1 29429
+ 29434 1095
= 607 29435
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
imp 29433 29440
imp 29441 89
imp 29427 29442
imp 29414 29443
* 325 607
s 29445
= 27409 29446
imp 29447 89
all 29448
imp 29449 89
* 1 29446
+ 29451 27407
= 614 29452
imp 29453 89
all 29454
imp 29455 89
imp 29456 89
imp 29450 29457
imp 29458 89
imp 623 29459
imp 29127 29460
all 29461
spec 29462 5 1919
spec 29444 1 29463
= 16861 1960
imp 29465 89
all 29466
imp 29467 89
= 19460 5
imp 29469 89
all 29470
imp 29471 89
imp 29472 22630
imp 3547 29473
spec 24781 607 24782
spec 29474 884 29475
mp 1006 29476 1919
spec 117 607 1919
mp 29468 29477 29478
mp 7314 29464 29479
mp 842 29480 1919
intro 29481
intro 29482
gen 29483
gen 29484
mp 29403 1919 29485
mp 29299 29486 1919
intro 29487
mp 29405 29410 29488
intro 29489
mp 29408 29409 29490
intro 29491
mp 29369 29370 29492
intro 29493
mp 29048 1919 29494
* 2477 17
s 29496
= 934 29497
imp 29498 89
all 29499
imp 29500 89
* 1 29497
+ 29502 932
= 127 29503
imp 29504 89
all 29505
imp 29506 89
imp 29507 89
imp 29501 29508
imp 29509 89
= 657 29497
imp 29511 89
all 29512
imp 29513 89
+ 29502 142
= 127 29515
imp 29516 89
all 29517
imp 29518 89
imp 29519 89
imp 29514 29520
imp 29521 89
* 20103 127
s 29523
= 2441 29524
imp 29525 89
all 29526
imp 29527 89
* 1 29524
+ 29529 321
= 142 29530
imp 29531 89
all 29532
imp 29533 89
imp 29534 89
imp 29528 29535
imp 29536 89
= 7 29524
imp 29538 89
all 29539
imp 29540 89
+ 29529 5
= 142 29542
imp 29543 89
all 29544
imp 29545 89
imp 29546 89
imp 29541 29547
imp 29548 89
imp 29549 25719
imp 29537 29550
* 3485 142
s 29552
= 184 29553
imp 29554 89
all 29555
imp 29556 89
* 1 29553
+ 29558 17
= 321 29559
imp 29560 89
all 29561
imp 29562 89
imp 29563 89
imp 29557 29564
imp 29565 89
= 7 29553
imp 29567 89
all 29568
imp 29569 89
+ 29558 5
= 321 29571
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
imp 29570 29576
imp 29577 89
imp 29578 119
imp 29566 29579
all 29580
= 184 479
imp 29582 89
all 29583
imp 29584 89
+ 29419 17
= 607 29586
imp 29587 89
all 29588
imp 29589 89
imp 29590 89
imp 29585 29591
imp 29592 89
imp 29427 119
imp 29593 29594
all 29595
all 29596
= 614 557
imp 29598 89
all 29599
imp 29600 89
imp 29601 89
imp 555 29602
imp 29603 89
= 614 712
imp 29605 89
all 29606
imp 29607 89
imp 29608 89
imp 711 29609
imp 29610 89
imp 29611 119
imp 29604 29612
all 29613
all 29614
all 29615
spec 725 17 1919
spec 29616 5 29617
spec 29597 656 29618
spec 29581 127 29619
spec 29551 22247 29620
mp 29522 29621 1919
= 2441 658
imp 29623 89
all 29624
imp 29625 89
= 2563 884
imp 29627 89
all 29628
imp 29629 89
* 884 127
s 29631
= 7 29632
imp 29633 89
all 29634
imp 29635 89
* 1 29632
+ 29637 5
= 142 29638
imp 29639 89
all 29640
imp 29641 89
imp 29642 89
imp 29636 29643
imp 29644 89
= 855 29524
imp 29646 89
all 29647
imp 29648 89
+ 29529 853
= 142 29650
imp 29651 89
all 29652
imp 29653 89
imp 29654 89
imp 29649 29655
imp 29656 89
imp 29645 29657
imp 29630 29658
imp 7314 29400
all 29660
spec 29661 142 1919
spec 29659 1 29662
spec 107 656 1919
mp 29626 29663 29664
mp 29299 29665 1919
mp 29510 29622 29666
mp 29278 29495 29667
intro 29668
mp 29281 29323 29669
intro 29670
mp 29322 1919 29671
intro 29672
gen 29673
mp 29301 29315 29674
intro 29675
dne 29676
intro 29677
mp 990 1919 1919
intro 29679
intro 29680
mp 992 1919 29681
intro 29682
dne 29683
mp 990 29678 29684
intro 29685
mp 891 1919 1919
intro 29687
intro 29688
mp 992 1919 29689
intro 29690
dne 29691
mp 891 29686 29692
intro 29693
mp 993 1919 1919
intro 29695
intro 29696
mp 995 1919 29697
intro 29698
dne 29699
mp 993 29694 29700
intro 29701
mp 301 1919 1919
intro 29703
intro 29704
mp 995 1919 29705
intro 29706
dne 29707
mp 301 29702 29708
intro 29709
mp 996 29710 1919
mp 29284 1919 29711
intro 29712
gen 29713
mp 998 1919 29714
intro 29715
dne 29716
mp 29277 1919 29717
intro 29718
gen 29719
mp 1001 1919 29720
intro 29721
dne 29722
intro 29723
gen 29724
gen 29725
gen 29726
mp 1064 29276 29727
intro 29728
= 17 51
= 657 29371
imp 29731 89
all 29732
imp 29733 89
+ 29376 142
= 127 29735
imp 29736 89
all 29737
imp 29738 89
imp 29739 89
imp 29734 29740
imp 29741 89
= 7 29371
imp 29743 89
all 29744
imp 29745 89
+ 29376 5
= 127 29747
imp 29748 89
all 29749
imp 29750 89
imp 29751 89
imp 29746 29752
imp 29753 89
imp 29754 23262
imp 29742 29755
= 184 2415
imp 29757 89
all 29758
imp 29759 89
+ 2420 17
= 142 29761
imp 29762 89
all 29763
imp 29764 89
imp 29765 89
imp 29760 29766
imp 29767 89
= 7 2415
imp 29769 89
all 29770
imp 29771 89
+ 2420 5
= 142 29773
imp 29774 89
all 29775
imp 29776 89
imp 29777 89
imp 29772 29778
imp 29779 89
imp 29780 119
imp 29768 29781
all 29782
= 607 557
imp 29784 89
all 29785
imp 29786 89
imp 29787 89
imp 555 29788
imp 29789 89
= 607 712
imp 29791 89
all 29792
imp 29793 89
imp 29794 89
imp 711 29795
imp 29796 89
imp 29797 119
imp 29790 29798
all 29799
all 29800
all 29801
spec 725 5 1919
spec 29802 1 29803
spec 723 0 29804
spec 29783 17 29805
spec 29756 51 29806
mp 962 29807 1919
mp 301 29808 1919
intro 29809
mp 962 1919 1919
intro 29811
intro 29812
mp 964 1919 29813
intro 29814
dne 29815
mp 962 29810 29816
intro 29817
mp 950 1919 1919
intro 29819
intro 29820
mp 964 1919 29821
intro 29822
dne 29823
mp 950 29818 29824
intro 29825
mp 965 1919 1919
intro 29827
intro 29828
mp 967 1919 29829
intro 29830
dne 29831
mp 965 29826 29832
intro 29833
mp 967 1919 29705
intro 29835
dne 29836
mp 301 29834 29837
intro 29838
mp 968 29839 1919
mp 29730 1919 29840
intro 29841
gen 29842
mp 970 1919 29843
intro 29844
dne 29845
mp 3705 1919 29846
intro 29847
gen 29848
mp 973 1919 29849
intro 29850
dne 29851
intro 29852
gen 29853
gen 29854
mp 978 29729 29855
intro 29856
imp 1002 89
all 29858
imp 29859 89
imp 929 29860
all 29861
imp 974 89
all 29863
imp 29864 89
ind 929
spec 29863 51 1919
spec 356 1 1919
mp 356 29867 29868
intro 29869
mp 29865 29866 29870
imp 27712 89
all 29872
imp 29873 89
spec 29872 13944 1919
s 21927
+ 29876 1
= 29877 7345
imp 29878 89
all 29879
imp 29880 89
+ 7350 21927
= 17 29882
imp 29883 89
all 29884
imp 29885 89
imp 29886 89
imp 29881 29887
imp 29888 89
imp 29889 89
imp 27688 29890
imp 29891 89
imp 29892 89
imp 301 29893
imp 29894 89
imp 29895 89
all 29896
imp 29897 89
imp 29898 89
all 29899
imp 29900 89
imp 1052 29901
s 24303
+ 29903 1
= 29904 897
imp 29905 89
all 29906
imp 29907 89
+ 902 24303
= 17 29909
imp 29910 89
all 29911
imp 29912 89
imp 29913 89
imp 29908 29914
imp 29915 89
imp 29916 89
imp 27734 29917
imp 29918 89
imp 29919 89
imp 301 29920
imp 29921 89
imp 29922 89
all 29923
imp 29924 89
imp 29925 89
all 29926
imp 29927 89
imp 1124 29928
all 29929
spec 925 17 1919
spec 29930 5 29931
spec 29902 1 29932
mp 883 29933 1919
mp 922 29875 29934
intro 29935
mp 29874 1919 29936
intro 29937
gen 29938
mp 928 1919 29939
intro 29940
dne 29941
intro 29942
gen 29943
mp 29862 29871 29944
gen 29945
mp 931 29857 29946
intro 29947
s 7981
+ 29949 1
= 29950 7345
imp 29951 89
all 29952
imp 29953 89
+ 7350 7981
= 17 29955
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
imp 29954 29960
imp 29961 89
imp 29962 89
imp 27688 29963
imp 29964 89
imp 29965 89
imp 301 29966
imp 29967 89
imp 29968 89
all 29969
imp 29970 89
imp 29971 89
all 29972
imp 29973 89
s 22043
+ 29975 1
= 29976 29012
imp 29977 89
all 29978
imp 29979 89
+ 29017 22043
= 17 29981
imp 29982 89
all 29983
imp 29984 89
imp 29985 89
imp 29980 29986
imp 29987 89
imp 29988 89
imp 29010 29989
imp 29990 89
imp 29991 89
imp 301 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
= 7 476
imp 30001 89
all 30002
imp 30003 89
* 1 476
+ 30005 5
= 607 30006
imp 30007 89
all 30008
imp 30009 89
imp 30010 89
imp 30004 30011
imp 30012 89
imp 30013 320
imp 29007 30014
all 30015
all 30016
imp 30017 89
imp 29988 30018
imp 30019 89
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
all 30024
imp 623 320
imp 29127 30026
all 30027
all 30028
imp 30029 89
imp 29142 30030
imp 30031 89
imp 30032 89
all 30033
imp 30034 89
imp 30035 89
all 30036
imp 30037 89
= 818 787
imp 30039 89
all 30040
imp 30041 89
imp 30042 89
imp 784 30043
imp 30044 89
imp 30045 320
imp 778 30046
all 30047
all 30048
imp 30049 89
imp 774 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
imp 30055 89
all 30056
imp 30057 89
all 30058
all 30059
spec 810 5 1919
spec 30060 1 30061
spec 808 396 30062
spec 30038 1406 30063
* 607 785
s 30065
+ 30066 1
= 30067 3502
imp 30068 89
all 30069
imp 30070 89
+ 3507 30065
= 17 30072
imp 30073 89
all 30074
imp 30075 89
imp 30076 89
imp 30071 30077
imp 30078 89
imp 30079 89
imp 29130 30080
imp 30081 89
imp 30082 89
imp 301 30083
imp 30084 89
imp 30085 89
all 30086
imp 30087 89
imp 30088 89
all 30089
imp 30090 89
= 184 2088
imp 30092 89
all 30093
imp 30094 89
imp 30095 27473
all 30096
all 30097
* 614 818
s 30099
+ 30100 1
s 1962
* 30102 5
s 30103
= 30101 30104
imp 30105 89
all 30106
imp 30107 89
* 1 30104
+ 30109 30099
= 17 30110
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
imp 30108 30115
imp 30116 89
imp 30117 89
imp 30098 30118
imp 30119 89
imp 30120 89
imp 301 30121
imp 30122 89
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
all 30127
imp 30128 89
= 127 294
imp 30130 89
all 30131
imp 30132 89
imp 30133 89
imp 292 30134
imp 30135 89
= 321 27414
imp 30137 89
all 30138
imp 30139 89
imp 30140 89
imp 27413 30141
imp 30142 89
imp 29308 30143
imp 29127 30144
all 30145
all 30146
= 127 30072
imp 30148 89
all 30149
imp 30150 89
imp 30151 89
imp 30071 30152
imp 30153 89
imp 30154 89
imp 30147 30155
imp 30156 89
imp 30157 89
imp 30136 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
spec 30127 5 1919
spec 30161 1 1919
= 246 884
imp 30166 89
all 30167
imp 30168 89
= 246 1960
imp 30170 89
all 30171
imp 30172 89
s 3997
= 7 30174
imp 30175 89
all 30176
imp 30177 89
* 1 30174
+ 30179 5
= 321 30180
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
imp 30178 30185
imp 30186 89
imp 30187 29754
imp 30173 30188
spec 30016 0 1919
spec 30189 51 30190
spec 268 321 1919
mp 30169 30191 30192
mp 2428 30193 1919
mp 301 1919 30194
= 5 614
imp 30196 89
* 325 321
s 30198
= 1097 30199
imp 30200 89
all 30201
imp 30202 89
* 1 30199
+ 30204 1095
= 607 30205
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
imp 30203 30210
imp 30211 89
+ 325 1
= 30213 1962
imp 30214 89
all 30215
imp 30216 89
+ 5613 1
= 30218 2020
imp 30219 89
all 30220
imp 30221 89
* 5613 607
s 30223
= 7 30224
imp 30225 89
all 30226
imp 30227 89
* 1 30224
+ 30229 5
= 614 30230
imp 30231 89
all 30232
imp 30233 89
imp 30234 89
imp 30228 30235
imp 30236 89
imp 30237 5628
imp 30222 30238
imp 794 30013
imp 30095 30240
all 30241
spec 30242 6 1919
spec 30239 26991 30243
= 30218 6
imp 30245 89
all 30246
imp 30247 89
imp 22630 30248
spec 190 6 1919
spec 30249 614 30250
mp 1175 30251 1919
mp 30217 30244 30252
* 396 607
s 30254
= 7 30255
imp 30256 89
all 30257
imp 30258 89
* 1 30255
+ 30260 5
= 614 30261
imp 30262 89
all 30263
imp 30264 89
imp 30265 89
imp 30259 30266
imp 30267 89
= 27409 30224
imp 30269 89
all 30270
imp 30271 89
+ 30229 27407
= 614 30273
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
imp 30272 30278
imp 30279 89
imp 30268 30280
imp 23330 30281
* 325 614
s 30283
= 27460 30284
imp 30285 89
all 30286
imp 30287 89
* 1 30284
+ 30289 27458
= 785 30290
imp 30291 89
all 30292
imp 30293 89
imp 30294 89
imp 30288 30295
imp 30296 89
imp 794 30297
imp 1940 30298
all 30299
spec 30300 5 1919
spec 30282 1 30301
mp 1175 30302 1919
all 30242
imp 21423 828
all 30305
all 30306
= 760 2020
imp 30308 89
all 30309
imp 30310 89
imp 719 30268
imp 30311 30312
imp 30307 30313
* 183 818
s 30315
= 7 30316
imp 30317 89
all 30318
imp 30319 89
* 1 30316
+ 30321 5
= 1936 30322
imp 30323 89
all 30324
imp 30325 89
imp 30326 89
imp 30320 30327
imp 30328 89
imp 30329 794
imp 20758 30330
all 30331
all 30332
imp 30013 794
imp 30095 30334
imp 30333 30335
all 30336
* 183 1936
s 30338
= 7 30339
imp 30340 89
all 30341
imp 30342 89
* 1 30339
+ 30344 5
= 2012 30345
imp 30346 89
all 30347
imp 30348 89
imp 30349 89
imp 30343 30350
imp 30351 89
imp 30352 827
imp 606 30353
all 30354
all 30355
imp 623 827
imp 835 30357
imp 30356 30358
all 30359
all 30360
* 183 2012
s 30362
= 7 30363
imp 30364 89
all 30365
imp 30366 89
* 1 30363
+ 30368 5
= 2080 30369
imp 30370 89
all 30371
imp 30372 89
imp 30373 89
imp 30367 30374
imp 30375 89
= 1936 616
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
imp 613 30381
imp 30382 89
imp 30376 30383
imp 606 30384
all 30385
all 30386
= 785 738
imp 30388 89
all 30389
imp 30390 89
imp 30391 89
imp 736 30392
imp 30393 89
imp 30394 30329
imp 835 30395
imp 30387 30396
all 30397
all 30398
all 30399
* 183 2080
s 30401
= 7 30402
imp 30403 89
all 30404
imp 30405 89
* 1 30402
+ 30407 5
= 2564 30408
imp 30409 89
all 30410
imp 30411 89
imp 30412 89
imp 30406 30413
imp 30414 89
imp 30415 623
imp 606 30416
all 30417
all 30418
imp 842 30352
imp 835 30420
imp 30419 30421
all 30422
all 30423
all 30424
all 30425
= 2756 820
imp 30427 89
all 30428
imp 30429 89
imp 30430 89
imp 817 30431
imp 30432 89
imp 30433 623
imp 606 30434
all 30435
all 30436
= 2080 616
imp 30438 89
all 30439
imp 30440 89
imp 30441 89
imp 613 30442
imp 30443 89
imp 842 30444
imp 835 30445
imp 30437 30446
all 30447
all 30448
all 30449
all 30450
all 30451
spec 851 321 1919
spec 30452 142 30453
spec 30426 127 30454
spec 30400 17 30455
spec 30361 1960 30456
spec 30337 5 30457
spec 30314 1 30458
mp 30304 30459 1919
mp 29007 30460 1919
mp 320 30461 1919
mp 30013 30303 30462
mp 30212 30253 30463
intro 30464
= 25 785
imp 30466 89
all 30467
imp 30468 89
imp 1694 22630
imp 136 30470
spec 225 5 1919
spec 30471 614 30472
= 760 6
imp 30474 89
all 30475
imp 30476 89
imp 30477 136
spec 372 5 1919
spec 30478 614 30479
mp 29007 30480 1919
mp 30469 30473 30481
mp 30197 30482 1919
mp 1175 30465 30483
mp 1109 1919 30484
intro 30485
s 14016
+ 30487 1
s 6
* 30489 142
s 30490
= 30488 30491
imp 30492 89
all 30493
imp 30494 89
* 1 30491
+ 30496 14016
= 321 30497
imp 30498 89
all 30499
imp 30500 89
imp 30501 89
imp 30495 30502
imp 30503 89
subst 1567 5 614 1919 22194
* 3172 142
s 30506
= 27409 30507
imp 30508 89
all 30509
imp 30510 89
* 1 30507
+ 30512 27407
= 321 30513
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
imp 30511 30518
imp 30519 89
= 7 6481
imp 30521 89
all 30522
imp 30523 89
+ 6486 5
= 142 30525
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
imp 30524 30530
imp 30531 89
= 1961 6481
imp 30533 89
all 30534
imp 30535 89
+ 6486 614
= 142 30537
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
imp 30536 30542
imp 30543 89
* 2020 142
s 30545
= 3051 30546
imp 30547 89
all 30548
imp 30549 89
* 1 30546
+ 30551 785
= 321 30552
imp 30553 89
all 30554
imp 30555 89
imp 30556 89
imp 30550 30557
imp 30558 89
= 7 30546
imp 30560 89
all 30561
imp 30562 89
+ 30551 5
= 321 30564
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 30563 30569
imp 30570 89
imp 30571 23641
imp 30559 30572
* 2088 321
s 30574
= 184 30575
imp 30576 89
all 30577
imp 30578 89
* 1 30575
+ 30580 17
= 607 30581
imp 30582 89
all 30583
imp 30584 89
imp 30585 89
imp 30579 30586
imp 30587 89
= 7 30575
imp 30589 89
all 30590
imp 30591 89
+ 30580 5
= 607 30593
imp 30594 89
all 30595
imp 30596 89
imp 30597 89
imp 30592 30598
imp 30599 89
imp 30600 119
imp 30588 30601
all 30602
= 184 30255
imp 30604 89
all 30605
imp 30606 89
+ 30260 17
= 614 30608
imp 30609 89
all 30610
imp 30611 89
imp 30612 89
imp 30607 30613
imp 30614 89
imp 30268 119
imp 30615 30616
all 30617
all 30618
= 785 557
imp 30620 89
all 30621
imp 30622 89
imp 30623 89
imp 555 30624
imp 30625 89
= 785 712
imp 30627 89
all 30628
imp 30629 89
imp 30630 89
imp 711 30631
imp 30632 89
imp 30633 119
imp 30626 30634
all 30635
all 30636
all 30637
spec 725 127 1919
spec 30638 17 30639
spec 30619 614 30640
spec 30603 607 30641
spec 30573 1 30642
* 1962 321
s 30644
= 1961 30645
imp 30646 89
all 30647
imp 30648 89
* 1 30645
+ 30650 614
= 607 30651
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
imp 30649 30656
imp 30657 89
= 3051 1962
imp 30659 89
all 30660
imp 30661 89
= 8785 2020
imp 30663 89
all 30664
imp 30665 89
* 2020 607
s 30667
= 7 30668
imp 30669 89
all 30670
imp 30671 89
* 1 30668
+ 30673 5
= 614 30674
imp 30675 89
all 30676
imp 30677 89
imp 30678 89
imp 30672 30679
imp 30680 89
imp 30681 30571
imp 30666 30682
spec 30242 614 1919
spec 30683 607 30684
spec 107 1960 1919
mp 30662 30685 30686
mp 30658 30687 1919
mp 30544 30643 30688
= 184 520
imp 30690 89
all 30691
imp 30692 89
* 1 520
+ 30694 17
= 321 30695
imp 30696 89
all 30697
imp 30698 89
imp 30699 89
imp 30693 30700
imp 30701 89
subst 30702 5 614 1919 1919
mp 30532 30689 30703
subst 30520 607 1 30704 1919
subst 30504 614 5 30505 30705
mp 1109 1919 30706
intro 30707
mp 30197 30486 30708
intro 30709
dne 30710
intro 30711
intro 30712
gen 30713
gen 30714
mp 29010 1919 30715
mp 29988 30716 1919
intro 30717
mp 29991 30195 30718
intro 30719
mp 29994 30165 30720
intro 30721
mp 30163 30164 30722
intro 30723
intro 30724
mp 30017 1919 1919
intro 30726
intro 30727
mp 30019 1919 30728
intro 30729
dne 30730
mp 30017 30725 30731
intro 30732
mp 29988 1919 1919
intro 30734
intro 30735
mp 30019 1919 30736
intro 30737
dne 30738
mp 29988 30733 30739
intro 30740
mp 30020 30741 1919
mp 30129 1919 30742
intro 30743
gen 30744
mp 30022 1919 30745
intro 30746
dne 30747
mp 30091 1919 30748
intro 30749
gen 30750
mp 30025 30064 30751
intro 30752
dne 30753
intro 30754
mp 774 1919 1919
intro 30756
intro 30757
mp 873 1919 30758
intro 30759
dne 30760
mp 774 30755 30761
intro 30762
mp 871 1919 1919
intro 30764
intro 30765
mp 873 1919 30766
intro 30767
dne 30768
mp 871 30763 30769
intro 30770
mp 874 1919 1919
intro 30772
intro 30773
mp 876 1919 30774
intro 30775
dne 30776
mp 874 30771 30777
intro 30778
mp 876 1919 29705
intro 30780
dne 30781
mp 301 30779 30782
intro 30783
mp 877 30784 1919
mp 30000 1919 30785
intro 30786
gen 30787
mp 879 1919 30788
intro 30789
dne 30790
mp 29974 1919 30791
intro 30792
gen 30793
mp 882 1919 30794
intro 30795
dne 30796
intro 30797
gen 30798
gen 30799
gen 30800
mp 926 29948 30801
intro 30802
* 396 614
s 30804
= 7 30805
imp 30806 89
all 30807
imp 30808 89
* 1 30805
+ 30810 5
= 785 30811
imp 30812 89
all 30813
imp 30814 89
imp 30815 89
imp 30809 30816
imp 30817 89
imp 30818 89
all 30819
imp 827 89
all 30821
imp 30822 89
= 1936 313
imp 30824 89
all 30825
imp 30826 89
imp 30827 89
imp 311 30828
imp 30829 89
imp 30830 89
all 30831
imp 30832 89
all 30833
spec 433 607 1919
spec 30834 321 30835
spec 30823 5 30836
= 184 30805
imp 30838 89
all 30839
imp 30840 89
+ 30810 17
= 785 30842
imp 30843 89
all 30844
imp 30845 89
imp 30846 89
imp 30841 30847
imp 30848 89
* 656 785
s 30850
= 7 30851
imp 30852 89
all 30853
imp 30854 89
* 1 30851
+ 30856 5
= 818 30857
imp 30858 89
all 30859
imp 30860 89
imp 30861 89
imp 30855 30862
imp 30863 89
* 656 607
s 30865
= 184 30866
imp 30867 89
all 30868
imp 30869 89
* 1 30866
+ 30871 17
= 614 30872
imp 30873 89
all 30874
imp 30875 89
imp 30876 89
imp 30870 30877
imp 30878 89
= 7 30866
imp 30880 89
all 30881
imp 30882 89
+ 30871 5
= 614 30884
imp 30885 89
all 30886
imp 30887 89
imp 30888 89
imp 30883 30889
imp 30890 89
imp 30891 119
imp 30879 30892
* 658 614
s 30894
= 184 30895
imp 30896 89
all 30897
imp 30898 89
* 1 30895
+ 30900 17
= 785 30901
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
imp 30899 30906
imp 30907 89
= 7 30895
imp 30909 89
all 30910
imp 30911 89
+ 30900 5
= 785 30913
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
imp 30912 30918
imp 30919 89
imp 30920 119
imp 30908 30921
all 30922
* 396 785
s 30924
= 184 30925
imp 30926 89
all 30927
imp 30928 89
* 1 30925
+ 30930 17
= 818 30931
imp 30932 89
all 30933
imp 30934 89
imp 30935 89
imp 30929 30936
imp 30937 89
= 7 30925
imp 30939 89
all 30940
imp 30941 89
+ 30930 5
= 818 30943
imp 30944 89
all 30945
imp 30946 89
imp 30947 89
imp 30942 30948
imp 30949 89
imp 30950 119
imp 30938 30951
all 30952
all 30953
= 1936 557
imp 30955 89
all 30956
imp 30957 89
imp 30958 89
imp 555 30959
imp 30960 89
= 1936 712
imp 30962 89
all 30963
imp 30964 89
imp 30965 89
imp 711 30966
imp 30967 89
imp 30968 119
imp 30961 30969
all 30970
all 30971
all 30972
spec 725 321 1919
spec 30973 142 30974
spec 30954 17 30975
spec 30923 1 30976
spec 30893 5 30977
= 657 321
imp 30979 89
all 30980
imp 30981 89
imp 30864 30891
imp 30982 30983
imp 778 30330
all 30985
spec 30986 17 1919
spec 30984 1 30987
mp 24772 30988 1919
mp 30818 30989 1919
mp 29427 30978 30990
mp 29593 30991 1919
subst 30864 1 5 30992 1919
mp 30849 1919 30993
intro 30994
gen 30995
mp 30820 30837 30996
intro 30997
dne 30998
intro 30999
intro 31000
intro 31001
gen 31002
gen 31003
gen 31004
gen 31005
gen 31006
gen 31007
gen 31008
mp 852 30803 31009
intro 31010
imp 459 381
imp 250 31012
all 31013
= 24998 5
imp 31015 89
all 31016
imp 31017 89
imp 31018 89
imp 31014 31019
imp 31020 89
imp 31021 89
imp 250 31022
imp 31023 89
imp 31024 89
all 31025
+ 14582 1
= 31027 5
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
imp 384 31032
imp 31033 89
imp 31034 89
imp 250 31035
imp 31036 89
imp 31037 89
all 31038
imp 31039 89
spec 394 128 1919
spec 31040 5 31041
imp 827 320
imp 1006 31043
all 31044
all 31045
imp 31046 89
imp 1076 31047
imp 31048 89
imp 31049 89
all 31050
imp 31051 89
imp 31052 89
all 31053
imp 31054 89
imp 794 745
imp 778 31056
all 31057
all 31058
imp 31059 89
all 31060
imp 2263 89
all 31062
imp 31063 89
imp 31064 381
imp 250 31065
all 31066
imp 827 745
imp 1006 31068
all 31069
all 31070
imp 31071 89
all 31072
imp 31073 89
imp 23511 31074
imp 31067 31075
imp 250 31076
= 16861 5
imp 31078 89
all 31079
imp 31080 89
imp 30329 745
imp 606 31082
all 31083
all 31084
imp 31085 89
all 31086
imp 31087 89
imp 31081 31088
imp 384 31089
imp 250 31090
all 31091
= 2012 616
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
imp 613 31097
imp 31098 89
imp 31099 745
imp 606 31100
all 31101
all 31102
imp 31103 89
all 31104
imp 31105 89
imp 29472 31106
imp 384 31107
imp 250 31108
all 31109
all 31110
spec 758 142 1919
spec 31111 127 31112
spec 31092 17 31113
spec 31077 1 31114
mp 250 31115 1919
mp 31014 31116 1919
= 2248 24997
imp 31118 89
all 31119
imp 31120 89
= 2265 14582
imp 31122 89
all 31123
imp 31124 89
imp 31031 23511
imp 31125 31126
= 16861 17
imp 31128 89
all 31129
imp 31130 89
imp 123 31081
imp 31131 31132
all 31133
spec 140 142 1919
spec 31134 24986 31135
spec 31127 1 31136
= 24986 24986
spec 31119 5 1919
refl 24986
law 31140
mp 31138 31139 31141
intro 31142
mp 31121 31137 31143
mp 31018 31144 1919
mp 24985 31117 31145
imp 30329 320
imp 1175 31147
all 31148
all 31149
imp 31150 89
imp 12850 31151
imp 31152 89
imp 31153 89
all 31154
imp 31155 89
imp 31156 89
all 31157
imp 31158 89
= 657 10383
imp 31160 89
all 31161
imp 31162 89
+ 10388 142
= 5 31164
imp 31165 89
all 31166
imp 31167 89
imp 31168 89
imp 31163 31169
imp 31170 89
= 142 30006
imp 31172 89
all 31173
imp 31174 89
imp 31175 89
imp 30004 31176
imp 31177 89
= 127 30006
imp 31179 89
all 31180
imp 31181 89
imp 31182 89
imp 30004 31183
imp 31184 89
imp 31178 31185
imp 1006 31186
all 31187
all 31188
imp 31189 89
imp 31171 31190
imp 31191 89
imp 31192 89
all 31193
imp 31064 511
imp 250 31195
all 31196
imp 23515 592
imp 250 31198
all 31199
* 884 142
s 31201
= 184 31202
imp 31203 89
all 31204
imp 31205 89
* 1 31202
+ 31207 17
= 5 31208
imp 31209 89
all 31210
imp 31211 89
imp 31212 89
imp 31206 31213
imp 31214 89
= 321 616
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
imp 613 31220
imp 31221 89
imp 31222 630
imp 1175 31223
all 31224
all 31225
imp 31226 89
imp 31215 31227
imp 31228 89
imp 31229 89
all 31230
imp 31231 89
imp 377 31232
imp 31200 31233
imp 588 31234
imp 377 463
imp 250 31236
all 31237
= 5 29586
imp 31239 89
all 31240
imp 31241 89
imp 31242 89
imp 29585 31243
imp 31244 89
= 607 787
imp 31246 89
all 31247
imp 31248 89
imp 31249 89
imp 784 31250
imp 31251 89
= 127 787
imp 31253 89
all 31254
imp 31255 89
imp 31256 89
imp 784 31257
imp 31258 89
imp 31252 31259
imp 606 31260
all 31261
all 31262
imp 31263 89
imp 31245 31264
imp 31265 89
imp 31266 89
all 31267
imp 31268 89
imp 459 31269
imp 31238 31270
imp 455 31271
all 31272
spec 646 1 1919
spec 645 5 31274
spec 31273 127 31275
spec 31235 17 31276
mp 256 31277 1919
mp 31197 31278 1919
= 31027 17
imp 31280 89
all 31281
imp 31282 89
= 128 14582
imp 31284 89
all 31285
imp 31286 89
+ 614 142
= 143 31288
imp 31289 89
all 31290
imp 31291 89
+ 31288 1
= 31293 5
imp 31294 89
all 31295
imp 31296 89
imp 31297 730
imp 31292 31298
imp 123 24985
imp 25651 31300
all 31301
spec 140 17 1919
spec 31302 24997 31303
spec 31299 5 31304
= 24880 24997
spec 31285 321 1919
spec 24788 321 24789
mp 31306 31307 31308
intro 31309
mp 31287 31305 31310
mp 31283 31311 1919
mp 132 31279 31312
imp 30352 320
imp 6549 31314
all 31315
all 31316
imp 31317 89
imp 6564 31318
imp 31319 89
imp 31320 89
all 31321
imp 31322 89
imp 31323 89
all 31324
imp 31325 89
spec 31324 1 1919
imp 827 31185
imp 1006 31328
all 31329
all 31330
imp 31331 89
imp 31171 31332
imp 31333 89
spec 31154 17 1919
mp 31171 1919 1919
= 321 30261
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 30259 31341
imp 31342 89
= 142 30261
imp 31344 89
all 31345
imp 31346 89
imp 31347 89
imp 30259 31348
imp 31349 89
imp 31343 31350
imp 3547 31351
= 321 787
imp 31353 89
all 31354
imp 31355 89
imp 31356 89
imp 784 31357
imp 31358 89
imp 31252 31359
imp 6549 31360
all 31361
spec 31362 5 1919
spec 31352 1 31363
mp 1006 31364 1919
* 396 818
s 31366
= 7 31367
imp 31368 89
all 31369
imp 31370 89
* 1 31367
+ 31372 5
= 1936 31373
imp 31374 89
all 31375
imp 31376 89
imp 31377 89
imp 31371 31378
imp 31379 89
imp 31380 31343
imp 3547 31381
imp 30352 31252
imp 6549 31383
all 31384
spec 31385 5 1919
spec 31382 1 31386
mp 1006 31387 1919
mp 827 31388 1919
mp 31178 31365 31389
intro 31390
intro 31391
gen 31392
gen 31393
mp 31331 31336 31394
intro 31395
mp 31334 31335 31396
intro 31397
mp 31156 31327 31398
intro 31399
intro 31400
mp 31189 1919 1919
intro 31402
intro 31403
mp 31191 1919 31404
intro 31405
dne 31406
mp 31189 31401 31407
intro 31408
intro 31336
intro 31410
mp 31191 1919 31411
intro 31412
dne 31413
mp 31171 31409 31414
intro 31415
mp 31192 31416 1919
mp 31326 1919 31417
intro 31418
gen 31419
mp 31194 31313 31420
intro 31421
dne 31422
mp 31159 1919 31423
intro 31424
gen 31425
mp 31061 31146 31426
intro 31427
dne 31428
intro 31429
mp 31018 1919 1919
intro 31431
intro 31432
mp 31020 1919 31433
intro 31434
dne 31435
mp 31018 31430 31436
intro 31437
mp 31014 1919 1919
intro 31439
intro 31440
mp 31020 1919 31441
intro 31442
dne 31443
mp 31014 31438 31444
intro 31445
mp 31021 1919 1919
intro 31447
intro 31448
mp 31023 1919 31449
intro 31450
dne 31451
mp 31021 31446 31452
intro 31453
mp 250 1919 1919
intro 31455
intro 31456
mp 31023 1919 31457
intro 31458
dne 31459
mp 250 31454 31460
intro 31461
mp 31024 31462 1919
mp 31055 1919 31463
intro 31464
gen 31465
mp 31026 31042 31466
intro 31467
dne 31468
gen 31469
gen 31470
gen 31471
gen 31472
mp 811 31011 31473
intro 31474
imp 794 31185
imp 1736 31476
all 31477
all 31478
imp 31479 89
all 31480
imp 31481 89
imp 377 31482
all 31483
spec 31483 5 1919
mp 22499 31485 22525
intro 31486
= 184 656
imp 31488 89
all 31489
imp 31490 89
imp 31491 31476
all 31492
all 31493
imp 31494 89
all 31495
imp 31496 89
imp 518 31497
imp 31483 31498
all 31499
= 2 17
imp 31501 89
all 31502
imp 31503 89
imp 305 746
all 31505
all 31506
imp 31507 89
all 31508
imp 31509 89
imp 31504 31510
ind 31483
= 0 313
imp 31513 89
all 31514
imp 31515 89
imp 31516 89
imp 311 31517
imp 31518 89
imp 30013 31519
imp 305 31520
all 31521
all 31522
spec 31508 0 1919
= 760 0
imp 31525 89
all 31526
imp 31527 89
imp 112 22630
imp 31528 31529
spec 24781 0 24782
spec 31530 5 31531
mp 305 31532 1919
spec 112 5 1919
mp 31504 31533 31534
mp 24857 24858 31535
intro 31536
dne 31537
intro 31538
intro 31539
gen 31540
gen 31541
mp 31523 31524 31542
intro 31543
intro 31544
mp 31511 31512 31545
mp 377 1919 1919
= 184 658
imp 31548 89
all 31549
imp 31550 89
imp 827 630
imp 31551 31552
all 31553
all 31554
imp 31555 89
all 31556
imp 31557 89
imp 30268 89
all 31559
imp 794 89
all 31561
imp 31562 89
= 818 313
imp 31564 89
all 31565
imp 31566 89
imp 31567 89
imp 311 31568
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
all 31573
spec 433 321 1919
spec 31574 142 31575
spec 31563 5 31576
imp 30329 31259
imp 888 31578
all 31579
all 31580
imp 31581 89
all 31582
imp 31583 89
* 656 321
s 31585
= 184 31586
imp 31587 89
all 31588
imp 31589 89
* 1 31586
+ 31591 17
= 5 31592
imp 31593 89
all 31594
imp 31595 89
imp 31596 89
imp 31590 31597
imp 31598 89
imp 31359 31259
imp 778 31600
all 31601
all 31602
imp 31603 89
imp 31599 31604
imp 31605 89
imp 31606 89
all 31607
imp 31064 1803
imp 250 31609
all 31610
= 184 2463
imp 31612 89
all 31613
imp 31614 89
+ 2468 17
= 5 31616
imp 31617 89
all 31618
imp 31619 89
imp 31620 89
imp 31615 31621
imp 31622 89
= 607 820
imp 31624 89
all 31625
imp 31626 89
imp 31627 89
imp 817 31628
imp 31629 89
= 127 820
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
imp 817 31635
imp 31636 89
imp 31630 31637
imp 1006 31638
all 31639
all 31640
imp 31641 89
imp 31623 31642
imp 31643 89
imp 31644 89
all 31645
imp 31646 89
imp 31064 31647
imp 31611 31648
imp 1236 31649
imp 377 20037
imp 250 31651
all 31652
= 5 30842
imp 31654 89
all 31655
imp 31656 89
imp 31657 89
imp 30841 31658
imp 31659 89
= 614 30322
imp 31661 89
all 31662
imp 31663 89
imp 31664 89
imp 30320 31665
imp 31666 89
= 127 30322
imp 31668 89
all 31669
imp 31670 89
imp 31671 89
imp 30320 31672
imp 31673 89
imp 31667 31674
imp 606 31675
all 31676
all 31677
imp 31678 89
imp 31660 31679
imp 31680 89
imp 31681 89
all 31682
imp 31683 89
imp 23515 31684
imp 31653 31685
imp 7472 31686
all 31687
= 785 616
imp 31689 89
all 31690
imp 31691 89
imp 31692 89
imp 613 31693
imp 31694 89
imp 31695 630
imp 606 31696
all 31697
all 31698
imp 31699 89
imp 602 31700
imp 31701 89
imp 31702 89
all 31703
imp 31704 89
imp 377 31705
imp 595 31706
imp 588 31707
all 31708
all 31709
spec 646 5 1919
spec 31710 127 31711
spec 31688 17 31712
spec 31650 1 31713
mp 455 31714 1919
= 8 614
imp 31716 89
all 31717
imp 31718 89
imp 31719 1803
imp 250 31720
spec 31721 1 1919
mp 250 31722 1919
= 143 607
imp 31724 89
all 31725
imp 31726 89
imp 24985 123
imp 22605 31728
spec 140 1 1919
spec 139 127 31730
spec 31729 321 31731
mp 459 31732 1919
mp 31727 31733 1919
mp 23515 31723 31734
intro 31735
intro 31736
gen 31737
mp 466 31715 31738
= 16861 142
imp 31740 89
all 31741
imp 31742 89
imp 29472 123
imp 30469 31744
spec 139 607 31730
spec 31745 127 31746
* 656 614
s 31748
= 7 31749
imp 31750 89
all 31751
imp 31752 89
* 1 31749
+ 31754 5
= 785 31755
imp 31756 89
all 31757
imp 31758 89
imp 31759 89
imp 31753 31760
imp 31761 89
= 8 785
imp 31763 89
all 31764
imp 31765 89
imp 31762 31766
= 8 818
imp 31768 89
all 31769
imp 31770 89
imp 827 31771
all 31772
= 8 1936
imp 31774 89
all 31775
imp 31776 89
imp 30830 31777
all 31778
all 31779
spec 651 607 1919
spec 31780 321 31781
spec 31773 17 31782
spec 31767 1 31783
mp 30268 31784 1919
mp 31719 31747 31785
mp 31743 31786 1919
mp 459 31739 31787
imp 30352 31637
imp 7314 31789
all 31790
all 31791
imp 31792 89
all 31793
imp 31794 89
spec 31793 1 1919
= 5 321
imp 31797 89
= 607 30943
imp 31799 89
all 31800
imp 31801 89
imp 31802 89
imp 30942 31803
imp 31804 89
= 142 30943
imp 31806 89
all 31807
imp 31808 89
imp 31809 89
imp 30942 31810
imp 31811 89
imp 31805 31812
imp 7297 31813
= 321 30322
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
imp 30320 31819
imp 31820 89
imp 31667 31821
imp 1175 31822
all 31823
spec 31824 5 1919
spec 31814 1 31825
mp 778 31826 1919
* 396 1936
s 31828
= 7 31829
imp 31830 89
all 31831
imp 31832 89
* 1 31829
+ 31834 5
= 2012 31835
imp 31836 89
all 31837
imp 31838 89
imp 31839 89
imp 31833 31840
imp 31841 89
imp 31842 31805
imp 7297 31843
imp 30376 31667
imp 1175 31845
all 31846
spec 31847 5 1919
spec 31844 1 31848
mp 778 31849 1919
mp 30329 31850 1919
mp 31359 31827 31851
intro 31852
spec 30471 321 30472
spec 30478 321 30479
mp 888 31855 1919
mp 2262 31854 31856
mp 31798 31857 1919
mp 778 31853 31858
mp 31259 1919 31859
intro 31860
* 6 785
s 31862
= 184 31863
imp 31864 89
all 31865
imp 31866 89
* 1 31863
+ 31868 17
= 142 31869
imp 31870 89
all 31871
imp 31872 89
imp 31873 89
imp 31867 31874
imp 31875 89
subst 1567 5 321 1919 22194
* 884 818
s 31878
= 7 31879
imp 31880 89
all 31881
imp 31882 89
* 1 31879
+ 31884 5
= 1936 31885
imp 31886 89
all 31887
imp 31888 89
imp 31889 89
imp 31883 31890
imp 31891 89
* 1960 785
s 31893
= 7 31894
imp 31895 89
all 31896
imp 31897 89
* 1 31894
+ 31899 5
= 142 31900
imp 31901 89
all 31902
imp 31903 89
imp 31904 89
imp 31898 31905
imp 31906 89
= 657 31879
imp 31908 89
all 31909
imp 31910 89
+ 31884 142
= 1936 31912
imp 31913 89
all 31914
imp 31915 89
imp 31916 89
imp 31911 31917
imp 31918 89
* 1960 1936
s 31920
= 2441 31921
imp 31922 89
all 31923
imp 31924 89
* 1 31921
+ 31926 321
= 2012 31927
imp 31928 89
all 31929
imp 31930 89
imp 31931 89
imp 31925 31932
imp 31933 89
= 7 31921
imp 31935 89
all 31936
imp 31937 89
+ 31926 5
= 2012 31939
imp 31940 89
all 31941
imp 31942 89
imp 31943 89
imp 31938 31944
imp 31945 89
imp 31946 25719
imp 31934 31947
* 1962 2012
s 31949
= 184 31950
imp 31951 89
all 31952
imp 31953 89
* 1 31950
+ 31955 17
= 2080 31956
imp 31957 89
all 31958
imp 31959 89
imp 31960 89
imp 31954 31961
imp 31962 89
= 7 31950
imp 31964 89
all 31965
imp 31966 89
+ 31955 5
= 2080 31968
imp 31969 89
all 31970
imp 31971 89
imp 31972 89
imp 31967 31973
imp 31974 89
imp 31975 119
imp 31963 31976
all 31977
* 396 2080
s 31979
= 184 31980
imp 31981 89
all 31982
imp 31983 89
* 1 31980
+ 31985 17
= 2564 31986
imp 31987 89
all 31988
imp 31989 89
imp 31990 89
imp 31984 31991
imp 31992 89
= 7 31980
imp 31994 89
all 31995
imp 31996 89
+ 31985 5
= 2564 31998
imp 31999 89
all 32000
imp 32001 89
imp 32002 89
imp 31997 32003
imp 32004 89
imp 32005 119
imp 31993 32006
all 32007
all 32008
= 2756 557
imp 32010 89
all 32011
imp 32012 89
imp 32013 89
imp 555 32014
imp 32015 89
= 2756 712
imp 32017 89
all 32018
imp 32019 89
imp 32020 89
imp 711 32021
imp 32022 89
imp 32023 119
imp 32016 32024
all 32025
all 32026
all 32027
spec 725 818 1919
spec 32028 785 32029
spec 32009 321 32030
spec 31978 127 32031
spec 31948 1 32032
mp 31919 32033 1919
mp 31892 32034 1919
subst 31907 127 1 32035 1919
intro 32036
* 6 1936
s 32038
= 184 32039
imp 32040 89
all 32041
imp 32042 89
* 1 32039
+ 32044 17
= 2012 32045
imp 32046 89
all 32047
imp 32048 89
imp 32049 89
imp 32043 32050
imp 32051 89
refl 321
law 32053
subst 20038 321 5 31877 32054
subst 32052 5 321 32055 1919
mp 31892 32037 32056
subst 31876 321 5 31877 32057
mp 31259 1919 32058
intro 32059
mp 31798 31861 32060
intro 32061
dne 32062
intro 32063
intro 32064
gen 32065
gen 32066
mp 31581 31796 32067
intro 32068
intro 32069
mp 31603 1919 1919
intro 32071
intro 32072
mp 31605 1919 32073
intro 32074
dne 32075
mp 31603 32070 32076
intro 32077
mp 31599 1919 1919
intro 32079
intro 32080
mp 31605 1919 32081
intro 32082
dne 32083
mp 31599 32078 32084
intro 32085
mp 31606 32086 1919
mp 31795 1919 32087
intro 32088
gen 32089
mp 31608 31788 32090
intro 32091
dne 32092
mp 31584 1919 32093
intro 32094
gen 32095
mp 31560 31577 32096
intro 32097
dne 32098
mp 31558 1919 32099
intro 32100
gen 32101
mp 31481 31547 32102
intro 32103
dne 32104
intro 32105
imp 201 123
imp 24912 32107
spec 139 208 31730
spec 32108 17 32109
spec 117 1 1919
mp 117 32110 32111
mp 518 32112 1919
mp 377 32106 32113
intro 32114
intro 32115
gen 32116
mp 31500 31546 32117
mp 31484 31487 32118
intro 32119
intro 32120
intro 32121
gen 32122
gen 32123
gen 32124
gen 32125
mp 759 31475 32126
intro 32127
+ 565 5
= 32129 321
imp 32130 89
all 32131
imp 32132 89
imp 32133 89
imp 711 32134
imp 32135 89
+ 565 17
= 32137 321
imp 32138 89
all 32139
imp 32140 89
imp 32141 89
imp 555 32142
imp 32143 89
= 760 31586
imp 32145 89
all 32146
imp 32147 89
* 31586 1
+ 32149 127
= 32150 607
imp 32151 89
all 32152
imp 32153 89
imp 32154 89
imp 32148 32155
imp 32156 89
= 7 31586
imp 32158 89
all 32159
imp 32160 89
+ 32149 5
= 32162 607
imp 32163 89
all 32164
imp 32165 89
imp 32166 89
imp 32161 32167
imp 32168 89
imp 32169 1693
imp 32157 32170
* 2463 1
+ 32172 17
= 32173 614
imp 32174 89
all 32175
imp 32176 89
imp 32177 89
imp 31615 32178
imp 32179 89
= 7 2463
imp 32181 89
all 32182
imp 32183 89
+ 32172 5
= 32185 614
imp 32186 89
all 32187
imp 32188 89
imp 32189 89
imp 32184 32190
imp 32191 89
imp 32192 119
imp 32180 32193
all 32194
= 682 785
imp 32196 89
all 32197
imp 32198 89
imp 32199 89
imp 681 32200
imp 32201 89
= 402 785
imp 32203 89
all 32204
imp 32205 89
imp 32206 89
imp 400 32207
imp 32208 89
imp 32209 119
imp 32202 32210
all 32211
all 32212
spec 701 142 1919
spec 32213 306 32214
spec 32195 5 32215
spec 32171 1 32216
+ 31591 5
= 607 32218
imp 32219 89
all 32220
imp 32221 89
imp 32222 89
imp 32161 32223
imp 32224 89
imp 32225 32169
* 609 1
+ 32227 5
= 32228 614
imp 32229 89
all 32230
imp 32231 89
imp 32232 89
imp 613 32233
imp 32234 89
imp 623 32235
all 32236
= 785 313
imp 32238 89
all 32239
imp 32240 89
imp 32241 89
imp 311 32242
imp 32243 89
= 416 785
imp 32245 89
all 32246
imp 32247 89
imp 32248 89
imp 311 32249
imp 32250 89
imp 32244 32251
all 32252
all 32253
spec 706 142 1919
spec 32254 127 32255
spec 32237 17 32256
spec 32226 5 32257
mp 564 32258 1919
mp 32144 32217 32259
spec 32226 1 32257
mp 719 32261 1919
mp 32136 32260 32262
intro 32263
intro 32264
gen 32265
gen 32266
gen 32267
gen 32268
gen 32269
mp 726 32128 32270
intro 32271
mp 311 1919 1919
intro 32273
intro 32274
mp 319 1919 32275
intro 32276
dne 32277
mp 311 1919 32278
mp 317 1919 1919
intro 32280
intro 32281
mp 319 1919 32282
intro 32283
dne 32284
spec 32139 1 1919
* 523 5
+ 32287 17
= 32288 1
subst 19904 142 313 1919 23644
= 32288 42
= 565 556
spec 66 307 1919
spec 32292 1 32293
refl 416
law 32295
subst 32291 415 312 32294 32296
subst 32289 313 142 32290 32297
mp 417 32286 32298
intro 32299
mp 32141 1919 32300
intro 32301
gen 32302
mp 316 32285 32303
intro 32304
dne 32305
mp 420 32279 32306
intro 32307
intro 32308
gen 32309
gen 32310
gen 32311
gen 32312
mp 707 32272 32313
intro 32314
imp 668 89
all 32316
+ 663 17
= 664 32318
= 23630 24787
= 142 127
imp 32320 32321
spec 23636 17 23637
spec 32322 663 32323
+ 29285 142
= 32325 1
* 658 1
+ 32327 127
+ 29285 127
= 32328 32329
= 760 658
imp 32331 89
all 32332
imp 32333 89
= 657 884
imp 32335 89
all 32336
imp 32337 89
+ 1026 127
= 32339 607
+ 32327 142
= 32341 607
imp 32342 219
imp 32340 32343
imp 32338 32344
= 2441 1960
imp 32346 89
all 32347
imp 32348 89
+ 1179 142
= 32350 614
+ 18150 321
= 32352 614
imp 32353 219
imp 32351 32354
imp 32349 32355
all 32356
= 2563 1962
imp 32358 89
all 32359
imp 32360 89
+ 2692 321
= 32362 785
* 1960 1
+ 32364 17
= 32365 785
imp 32366 219
imp 32363 32367
imp 32361 32368
all 32369
all 32370
= 657 2020
imp 32372 89
all 32373
imp 32374 89
+ 1963 127
= 32376 818
* 1962 1
+ 32378 17
= 32379 818
imp 32380 219
imp 32377 32381
imp 32375 32382
all 32383
all 32384
all 32385
all 23565
spec 676 321 1919
spec 32387 142 32388
spec 32386 17 32389
spec 32371 127 32390
spec 32357 1 32391
spec 32345 5 32392
mp 32334 32393 1919
mp 668 32394 1919
mp 665 32395 1919
mp 123 24745 32396
= 2441 884
imp 32398 89
all 32399
imp 32400 89
= 32325 607
= 32328 607
imp 32403 377
imp 32402 32404
imp 32401 32405
= 2563 1960
imp 32407 89
all 32408
imp 32409 89
+ 1179 321
= 32411 614
+ 18150 142
= 32413 614
imp 32414 219
imp 32412 32415
imp 32410 32416
all 32417
= 1961 1962
imp 32419 89
all 32420
imp 32421 89
+ 2692 607
= 32423 785
imp 32424 32367
imp 32422 32425
all 32426
all 32427
spec 32386 127 32389
spec 32428 17 32429
spec 32418 5 32430
spec 32406 1 32431
mp 662 32432 1919
mp 665 32433 1919
mp 668 32434 1919
mp 219 32397 32435
subst 1567 5 1 32436 22194
subst 18183 1 5 32437 23808
refl 32318
law 32439
subst 32330 5 1 32438 32440
= 1 32339
refl 667
law 32443
subst 32442 667 321 1919 32444
subst 20547 667 32318 32441 32445
subst 32326 321 32318 32446 1919
mp 32319 32324 32447
mp 29175 1919 32448
intro 32449
gen 32450
mp 32317 1919 32451
intro 32452
dne 32453
mp 37 1919 32454
intro 32455
gen 32456
mp 685 1919 32457
intro 32458
dne 32459
intro 32460
mp 693 1919 1919
intro 32462
intro 32463
mp 695 1919 32464
intro 32465
dne 32466
mp 693 32461 32467
intro 32468
mp 400 1919 1919
intro 32470
intro 32471
mp 695 1919 32472
intro 32473
dne 32474
mp 400 32469 32475
intro 32476
mp 696 32477 1919
intro 32478
mp 686 1919 1919
intro 32480
intro 32481
mp 688 1919 32482
intro 32483
dne 32484
mp 686 32479 32485
intro 32486
intro 24680
intro 32488
mp 688 1919 32489
intro 32490
dne 32491
mp 681 32487 32492
intro 32493
mp 689 32494 1919
intro 32495
intro 32496
gen 32497
gen 32498
gen 32499
gen 32500
mp 702 32315 32501
intro 32502
s 32325
+ 32504 1
= 32505 32325
imp 32506 89
all 32507
imp 32508 89
spec 196 664 1919
+ 32339 1
= 32511 32325
imp 32512 89
all 32513
imp 32514 89
= 32505 32339
imp 32516 89
all 32517
imp 32518 89
+ 29631 321
s 32520
+ 32521 1
* 884 17
+ 32523 142
= 32522 32524
imp 32525 89
all 32526
imp 32527 89
+ 32524 1
= 32529 5
imp 32530 89
all 32531
imp 32532 89
= 32522 5
imp 32534 89
all 32535
imp 32536 89
imp 32533 32537
imp 32528 32538
* 1960 142
+ 32540 607
s 32541
+ 32542 1
= 32543 17
imp 32544 89
all 32545
imp 32546 89
= 32543 5
imp 32548 89
all 32549
imp 32550 89
imp 123 32551
imp 32547 32552
all 32553
s 664
spec 140 32555 1919
spec 32554 667 32556
spec 32539 664 32557
+ 29285 658
+ 32559 1
= 32560 32339
imp 32561 89
all 32562
imp 32563 89
= 32505 32559
imp 32565 89
all 32566
imp 32567 89
+ 29631 884
= 32522 32569
imp 32570 89
all 32571
imp 32572 89
+ 32569 1
= 32574 5
imp 32575 89
all 32576
imp 32577 89
imp 32578 32537
imp 32573 32579
+ 663 656
spec 32554 32581 32556
spec 32580 667 32582
+ 29285 656
+ 32584 1
= 32585 32559
imp 32586 89
all 32587
imp 32588 89
= 32505 32584
imp 32590 89
all 32591
imp 32592 89
+ 29631 658
= 32522 32594
imp 32595 89
all 32596
imp 32597 89
+ 32594 1
= 32599 5
imp 32600 89
all 32601
imp 32602 89
imp 32603 32537
imp 32598 32604
+ 663 396
spec 32554 32606 32556
spec 32605 32581 32607
= 32555 32606
= 32504 1
imp 32610 32537
spec 125 32555 1919
spec 32611 32606 32612
= 1 32584
addS 663 127
law 32615
refl 32606
law 32617
subst 32614 32606 32555 32616 32618
mp 32609 32613 32619
mp 32593 32608 32620
+ 29285 1
= 32622 29285
imp 32623 89
all 32624
imp 32625 89
+ 29631 1
= 32627 29631
imp 32628 89
all 32629
imp 32630 89
+ 29631 5
= 32599 32632
imp 32633 89
all 32634
imp 32635 89
imp 23700 32636
imp 32631 32637
+ 32540 1
= 32639 32540
imp 32640 89
all 32641
imp 32642 89
+ 32540 17
+ 32644 1
+ 32540 5
= 32645 32646
imp 32647 89
all 32648
imp 32649 89
imp 123 32650
imp 32643 32651
all 32652
+ 30644 1
= 32654 127
imp 32655 89
all 32656
imp 32657 89
+ 30644 17
+ 32659 1
= 32660 150
imp 32661 89
all 32662
imp 32663 89
imp 123 32664
imp 32658 32665
all 32666
all 32667
spec 159 663 1919
spec 32668 663 32669
spec 32653 396 32670
spec 32638 656 32671
spec 107 663 1919
mp 32626 32672 32673
mp 662 32674 1919
mp 32589 32621 32675
mp 32568 32583 32676
+ 1026 1
= 32678 32339
imp 32679 89
all 32680
imp 32681 89
= 32560 1026
imp 32683 89
all 32684
imp 32685 89
= 32574 32523
imp 32687 89
all 32688
imp 32689 89
+ 32523 1
= 32691 5
imp 32692 89
all 32693
imp 32694 89
imp 32695 32578
imp 32690 32696
+ 32540 1960
+ 32698 1
= 32699 17
imp 32700 89
all 32701
imp 32702 89
= 32699 5
imp 32704 89
all 32705
imp 32706 89
imp 123 32707
imp 32703 32708
all 32709
spec 140 32581 1919
spec 32710 666 32711
spec 32697 667 32712
* 658 183
+ 32714 1
= 32715 1026
imp 32716 89
all 32717
imp 32718 89
= 32560 32714
imp 32720 89
all 32721
imp 32722 89
* 884 396
= 32574 32724
imp 32725 89
all 32726
imp 32727 89
+ 32724 1
= 32729 5
imp 32730 89
all 32731
imp 32732 89
imp 32733 32578
imp 32728 32734
* 656 6
spec 32710 32736 32711
spec 32735 666 32737
= 32581 32736
= 32559 1
imp 32740 32578
spec 125 32581 1919
spec 32741 32736 32742
= 1 32714
mulS 656 5
law 32745
refl 32736
law 32747
subst 32744 32736 32581 32746 32748
mp 32739 32743 32749
mp 32723 32738 32750
= 32729 1179
imp 32752 89
all 32753
imp 32754 89
imp 22630 32755
imp 29630 32756
= 1961 1960
imp 32758 89
all 32759
imp 32760 89
* 1960 17
+ 32762 1
= 32763 2692
imp 32764 89
all 32765
imp 32766 89
imp 123 32767
imp 32761 32768
all 32769
= 3051 127
imp 32771 89
all 32772
imp 32773 89
* 1962 17
+ 32775 1
= 32776 163
imp 32777 89
all 32778
imp 32779 89
imp 123 32780
imp 32774 32781
all 32782
all 32783
spec 172 656 1919
spec 32784 656 32785
spec 32770 6 32786
spec 32757 1 32787
mp 29626 32788 29664
mp 201 32789 1919
mp 32719 32751 32790
mp 32686 32713 32791
= 667 667
spec 32680 17 1919
mp 32793 32794 32444
intro 32795
mp 32682 32792 32796
mp 32564 32677 32797
mp 32519 32558 32798
= 667 664
= 32339 1
imp 32801 32533
spec 125 667 1919
spec 32802 664 32803
= 1 32325
refl 664
law 32806
subst 32805 664 321 1919 32807
subst 32801 321 664 32808 1919
mp 32800 32804 32809
mp 32515 32799 32810
mp 32509 32510 32811
intro 32812
imp 219 89
spec 654 1 1919
spec 653 5 32815
mp 32814 32816 1919
mp 201 32813 32817
intro 32818
dne 32819
intro 32820
intro 32821
intro 32822
gen 32823
gen 32824
gen 32825
gen 32826
gen 32827
gen 32828
mp 677 32503 32829
intro 32830
imp 18183 89
spec 225 1 1919
spec 224 5 32833
mp 219 32834 25845
imp 1693 136
spec 125 5 1919
spec 32836 1 32837
subst 18183 1 5 1919 23808
mp 119 32838 32839
mp 123 1919 32840
intro 32841
mp 32832 32835 32842
intro 32843
gen 32844
gen 32845
mp 655 32831 32846
intro 32847
+ 5 312
= 32849 142
spec 22603 312 1919
* 5 523
+ 17 32852
= 32853 1
spec 20255 312 20256
subst 32854 313 142 32290 32855
mp 32850 32851 32856
intro 32857
mp 22605 1919 32858
intro 32859
gen 32860
mp 316 32285 32861
intro 32862
dne 32863
intro 32864
gen 32865
gen 32866
gen 32867
gen 32868
mp 652 32848 32869
intro 32870
s 23589
* 32872 1
* 31586 17
s 32874
= 32873 32875
imp 32876 89
all 32877
imp 32878 89
imp 1645 32879
all 32880
imp 32881 89
all 32882
imp 219 463
imp 250 32884
all 32885
* 6 607
s 32887
* 32888 1
* 30255 17
s 32890
= 32889 32891
imp 32892 89
all 32893
imp 32894 89
imp 518 32895
all 32896
imp 32897 89
all 32898
imp 32899 89
imp 32886 32900
imp 455 32901
spec 537 17 1919
spec 32902 5 32903
mp 588 32904 1919
mp 595 32905 1919
+ 31591 127
= 5 32907
imp 32908 89
all 32909
imp 32910 89
imp 32911 89
imp 32148 32912
imp 32913 89
imp 794 31259
imp 778 32915
all 32916
all 32917
imp 32918 89
imp 32914 32919
imp 32920 89
imp 32921 89
all 32922
imp 32923 89
s 32287
* 522 321
+ 32926 17
* 32925 32927
+ 321 32928
= 32929 557
imp 32930 89
all 32931
imp 32932 89
imp 32933 89
imp 555 32934
imp 32935 89
* 2463 127
s 32937
* 2462 614
+ 32939 142
* 32938 32940
+ 614 32941
= 32942 616
imp 32943 89
all 32944
imp 32945 89
imp 32946 89
imp 613 32947
imp 32948 89
imp 623 32949
imp 606 32950
all 32951
all 32952
imp 32953 89
imp 32936 32954
imp 32955 89
s 415
* 306 142
+ 32958 5
* 32957 32959
+ 142 32960
spec 32922 32961 1919
= 25 522
imp 32963 89
all 32964
imp 32965 89
imp 136 30477
spec 190 5 1919
spec 32967 306 32968
= 143 522
imp 32970 89
all 32971
imp 32972 89
imp 24985 136
imp 23503 32974
spec 24925 127 24926
spec 32975 306 32976
mp 22519 32977 1919
+ 3997 1
= 32979 522
imp 32980 89
all 32981
imp 32982 89
= 143 3997
imp 32984 89
all 32985
imp 32986 89
= 2248 2535
imp 32988 89
all 32989
imp 32990 89
+ 2535 1
= 32992 5
imp 32993 89
all 32994
imp 32995 89
imp 32996 24985
imp 32991 32997
imp 123 23511
imp 2269 32999
all 33000
spec 140 127 1919
spec 33001 2414 33002
spec 32998 306 33003
= 127 2414
spec 25720 2414 25721
= 1 3997
spec 56 127 1919
refl 2414
law 33009
subst 33007 2414 127 33008 33010
mp 33005 33006 33011
mp 32987 33004 33012
= 32992 663
imp 33014 89
all 33015
imp 33016 89
imp 24985 33017
imp 23459 33018
= 246 658
imp 33020 89
all 33021
imp 33022 89
+ 13926 1
= 33024 1026
imp 33025 89
all 33026
imp 33027 89
imp 123 33028
imp 33023 33029
all 33030
= 33024 163
imp 33032 89
all 33033
imp 33034 89
imp 123 33035
imp 588 33036
all 33037
all 33038
spec 172 51 1919
spec 33039 183 33040
spec 33031 127 33041
spec 33019 127 33042
spec 268 17 1919
mp 23455 33043 33044
spec 107 127 1919
mp 24981 33045 33046
mp 32983 33013 33047
mp 32973 32978 33048
mp 32966 32969 33049
mp 555 1919 33050
* 1 32959
+ 33052 142
* 33053 307
+ 33054 5
= 32961 33055
spec 32931 33053 1919
s 565
* 33058 32927
+ 321 33059
* 1 32927
+ 33061 321
* 33062 523
+ 33063 17
= 33060 33064
s 32149
* 31585 607
+ 33067 5
* 33066 33068
+ 607 33069
* 1 33068
+ 33071 607
* 33072 31586
+ 33073 5
= 33070 33074
all 33075
s 32172
* 2462 17
+ 33078 5
* 33077 33079
+ 17 33080
* 1 33079
+ 33082 17
* 33083 2463
+ 33084 5
= 33081 33085
all 33086
all 33087
spec 550 306 1919
spec 33088 142 33089
spec 33076 5 33090
spec 33065 1 33091
mp 33056 33057 33092
intro 33093
mp 32933 33051 33094
intro 33095
mp 32936 1919 33096
= 32227 32941
imp 33098 89
all 33099
imp 33100 89
* 30805 1
= 33102 5
imp 33103 89
all 33104
imp 33105 89
= 20427 30842
imp 33107 89
all 33108
imp 33109 89
imp 33110 89
imp 30841 33111
imp 33112 89
imp 33106 33113
imp 30849 33114
+ 33067 127
* 32875 33116
= 184 30851
imp 33118 89
all 33119
imp 33120 89
+ 30856 17
= 818 33122
imp 33123 89
all 33124
imp 33125 89
imp 33126 89
imp 33121 33127
imp 33128 89
* 30851 1
= 33130 5
imp 33131 89
all 33132
imp 33133 89
+ 818 5
= 33135 33122
imp 33136 89
all 33137
imp 33138 89
imp 33139 89
imp 33121 33140
imp 33141 89
imp 33134 33142
imp 33129 33143
all 33144
= 184 31367
imp 33146 89
all 33147
imp 33148 89
+ 31372 17
= 1936 33150
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
imp 33149 33155
imp 33156 89
* 31367 1
= 33158 5
imp 33159 89
all 33160
imp 33161 89
= 16439 33150
imp 33163 89
all 33164
imp 33165 89
imp 33166 89
imp 33149 33167
imp 33168 89
imp 33162 33169
imp 33157 33170
all 33171
all 33172
= 2012 557
imp 33174 89
all 33175
imp 33176 89
imp 33177 89
imp 555 33178
imp 33179 89
= 14036 557
imp 33181 89
all 33182
imp 33183 89
imp 33184 89
imp 555 33185
imp 33186 89
imp 569 33187
imp 33180 33188
all 33189
all 33190
all 33191
spec 583 607 1919
spec 33192 321 33193
spec 33173 5 33194
spec 33145 1 33195
spec 33115 33117 33196
mp 623 33197 1919
= 32227 32938
imp 33199 89
all 33200
imp 33201 89
* 884 614
s 33203
* 33204 142
s 33205
= 33102 33206
imp 33207 89
all 33208
imp 33209 89
* 33206 5
= 33102 33211
imp 33212 89
all 33213
imp 33214 89
imp 33210 33215
= 33130 17
imp 33217 89
all 33218
imp 33219 89
= 33130 69
imp 33221 89
all 33222
imp 33223 89
imp 33220 33224
all 33225
spec 369 32872 1919
spec 33226 32875 33227
spec 33216 33116 33228
* 6 614
s 33230
* 33231 1
= 33232 33206
imp 33233 89
all 33234
imp 33235 89
imp 3284 33236
spec 33237 5 1919
mp 606 33238 1919
mp 33202 33229 33239
mp 33101 33198 33240
intro 33241
intro 33242
gen 33243
gen 33244
mp 32953 33097 33245
intro 33246
mp 32956 32962 33247
intro 33248
mp 32924 1919 33249
intro 33250
gen 33251
mp 32883 32906 33252
intro 33253
dne 33254
intro 33255
intro 33256
intro 33257
gen 33258
gen 33259
gen 33260
gen 33261
mp 647 32871 33262
intro 33263
mp 555 1919 1919
intro 33265
intro 33266
mp 563 1919 33267
intro 33268
dne 33269
mp 555 1919 33270
mp 561 1919 1919
intro 33272
intro 33273
mp 563 1919 33274
intro 33275
dne 33276
= 11130 32907
imp 33278 89
all 33279
imp 33280 89
= 32149 17
imp 33282 89
all 33283
+ 614 127
+ 2468 142
= 33285 33286
imp 33287 89
all 33288
imp 33289 89
* 8 31586
+ 33291 127
= 11130 33292
spec 33288 8 1919
* 18 2463
+ 33295 142
= 24787 33296
* 5 31586
+ 33298 127
refl 607
law 33300
subst 19389 607 33299 1919 33301
* 17 2463
+ 33303 142
+ 33304 1
= 33305 33296
* 2463 5
= 1 33307
refl 32149
law 33309
subst 33308 32149 17 1919 33310
subst 1547 17 32149 33311 18401
+ 33304 33307
= 33313 1
* 1 7202
* 5 7202
+ 322 127
+ 33316 33317
+ 5 33318
+ 22247 33319
+ 33315 33320
+ 1 33321
= 1 33296
= 33296 1
+ 33316 322
+ 5 33325
+ 22247 33326
+ 33315 33327
+ 1 33328
+ 33329 127
* 5 9151
* 17 9151
+ 33332 24237
+ 17 33333
+ 932 33334
+ 33331 33335
+ 5 33336
+ 33337 142
= 33338 1
+ 33328 127
+ 1 33340
+ 33336 142
+ 5 33342
= 33343 8
= 33342 1
+ 33327 127
+ 33315 33346
+ 33335 142
+ 33331 33348
+ 33331 1
= 33349 33350
= 33348 1
+ 33326 127
+ 22247 33353
+ 33334 142
+ 932 33355
= 33356 25382
= 33355 1
+ 33325 127
+ 5 33359
+ 33333 142
+ 17 33361
= 33362 25
+ 33333 1
+ 33332 25441
= 33364 33365
* 607 614
* 127 33367
+ 33368 5
+ 33369 1
+ 33368 8
= 33370 33371
all 33372
spec 23 33316 1919
spec 33373 322 33374
spec 33366 127 33375
refl 33360
law 33377
subst 33363 33359 33318 33376 33378
+ 33334 1
+ 17 33364
= 33380 33381
spec 20265 33325 20266
spec 33382 127 33383
subst 33358 33360 33319 33379 33384
refl 33354
law 33386
subst 33357 33353 33319 33385 33387
+ 33335 1
+ 932 33380
= 33389 33390
spec 26814 33326 26815
spec 33391 127 33392
subst 33352 33354 33320 33388 33393
refl 33347
law 33395
subst 33351 33346 33320 33394 33396
+ 33336 1
+ 33331 33389
= 33398 33399
* 17 33367
+ 33401 5
+ 33402 1
+ 33401 8
= 33403 33404
all 33405
spec 23 33315 1919
spec 33406 33327 33407
spec 33400 127 33408
subst 33345 33347 33321 33397 33409
refl 33341
law 33411
subst 33344 33340 33321 33410 33412
+ 33337 1
+ 5 33398
= 33414 33415
spec 23 1 1919
spec 22 33328 33417
spec 33416 127 33418
subst 33339 33341 33322 33413 33419
= 33296 23630
= 33295 1
+ 7202 321
+ 51 33423
* 13 33424
+ 9151 607
+ 51 33426
* 24835 33427
= 33428 1
+ 33315 22247
+ 1 33430
+ 33431 33326
+ 33331 932
+ 5 33433
+ 33434 33334
= 33435 1
+ 33430 33326
+ 1 33437
+ 33433 33334
+ 5 33439
= 33440 8
+ 33433 1
+ 33331 25382
= 33442 33443
spec 33406 22247 33407
spec 33444 33326 33445
refl 33438
law 33447
subst 33441 33437 33328 33446 33448
+ 33434 1
+ 5 33442
= 33450 33451
spec 22 33430 33417
spec 33452 33326 33453
subst 33436 33438 33329 33449 33454
* 1 33424
* 5 33424
+ 33456 33457
* 5 33427
* 17 33427
+ 33459 33460
= 33461 1
+ 33431 33457
+ 33434 33460
= 33464 33450
= 33460 1
* 5 33423
+ 13954 33467
* 17 33426
+ 13956 33469
= 33470 1
+ 5 33467
+ 17 33469
= 33473 25
+ 9151 1
* 17 33475
+ 33332 70
= 33476 33477
spec 13978 7202 13979
spec 33478 321 33479
refl 33472
law 33481
subst 33474 33467 33325 33480 33482
+ 1 33469
= 33470 33484
refl 33468
law 33486
subst 33485 13954 5 13962 33487
subst 33471 33472 33326 33483 33488
spec 13974 33423 13980
subst 33466 33468 33326 33489 33490
refl 33463
law 33492
subst 33465 33457 33326 33491 33493
+ 1 33460
= 33461 33495
= 33459 1
* 1 33423
+ 52 33498
* 5 33426
+ 13954 33500
= 33501 1
+ 1 33498
+ 5 33500
= 33504 8
* 5 33475
+ 33331 59
= 33506 33507
spec 74 1 1919
spec 73 7202 33509
spec 33508 321 33510
refl 33503
law 33512
subst 33505 33498 33430 33511 33513
+ 1 33500
= 33501 33515
spec 53 1 1919
refl 33499
law 33518
subst 33516 52 1 33517 33519
subst 33502 33503 33431 33514 33520
* 5 246
+ 13954 59
= 33522 33523
spec 73 51 33509
spec 33524 33423 33525
subst 33497 33499 33431 33521 33526
refl 33458
law 33528
subst 33496 33456 33431 33527 33529
subst 33462 33463 33432 33494 33530
* 24835 1
+ 59 70
= 33532 33533
spec 80 1 1919
spec 79 5 33535
spec 33534 33424 33536
subst 33429 33458 33432 33531 33537
subst 33429 33432 33329 33455 33538
* 13 31586
* 24835 2463
= 33541 33532
= 2463 1
+ 33423 51
+ 33426 51
= 33545 1
+ 7202 16809
+ 9151 246
+ 51 33475
= 33548 33549
+ 33367 8
+ 33367 1
+ 5 33552
= 33551 33553
all 33554
spec 34 7202 1919
spec 33555 51 33556
spec 33550 321 33557
+ 7202 20084
+ 9151 16860
= 33560 33475
spec 27082 51 27083
refl 33559
law 33563
subst 33561 20084 16809 33562 33564
+ 33426 1
+ 9151 2265
= 33566 33567
+ 33367 5
+ 33569 1
= 33570 33551
all 33571
spec 23 7202 1919
spec 33572 321 33573
spec 33568 51 33574
subst 33546 33559 33547 33565 33575
subst 33546 33547 33424 33558 33576
s 33423
= 1 33545
+ 33423 0
s 33580
+ 33426 0
s 33582
= 33583 208
add0 33423
law 33585
refl 33581
law 33587
subst 33584 33580 33423 33586 33588
addS 33423 0
law 33590
subst 33546 33581 33578 33589 33591
refl 33544
law 33593
subst 33579 33544 33578 33592 33594
= 2463 208
= 2462 1
* 19593 321
* 16809 607
= 33599 1
+ 321 7202
spec 27082 7202 27083
+ 2535 7202
+ 14638 9151
+ 1 9151
= 33604 33605
refl 33603
law 33607
subst 33606 2535 321 21173 33608
* 16809 1
+ 55 1258
= 33610 33611
spec 10465 142 10466
spec 33612 321 33613
subst 33600 33603 33601 33609 33614
subst 33600 33601 33423 33602 33615
= 2462 21207
= 658 1
= 1 20084
s 25250
= 28338 208
add0 142
law 33622
refl 33620
law 33624
subst 33621 25250 142 33623 33625
addS 142 0
law 33627
subst 20085 33620 656 33626 33628
refl 19996
law 33630
subst 33619 19996 656 33629 33631
subst 33618 19996 19593 28709 33632
refl 31585
law 33634
subst 33617 656 19593 33633 33635
subst 33597 33598 33423 33616 33636
refl 31586
law 33638
subst 33596 31585 33423 33637 33639
subst 33543 33578 33544 33595 33640
subst 33543 33544 33424 33577 33641
refl 33540
law 33643
subst 33542 31586 33424 33642 33644
= 33295 2468
refl 33291
law 33647
subst 33646 8 13 25603 33648
subst 33422 33540 33425 33645 33649
subst 33422 33425 33329 33539 33650
refl 33292
law 33652
subst 33421 33291 33329 33651 33653
subst 33324 33330 33322 33420 33654
subst 33323 33292 33322 33655 33653
+ 33319 33431
+ 24237 142
+ 33332 33658
+ 17 33659
+ 33660 33434
= 33661 1
+ 22247 33318
+ 33315 33663
+ 1 33664
+ 5 33665
+ 932 33659
+ 33331 33667
+ 5 33668
+ 17 33669
= 33670 1
+ 5 33664
+ 1 33672
+ 17 33668
+ 5 33674
= 33675 8
= 33674 1
+ 5 33663
+ 33315 33678
+ 17 33667
+ 33331 33680
= 33681 33350
+ 17 25382
+ 932 25
= 33683 33684
spec 20248 22247 20249
spec 33685 33318 33686
refl 33679
law 33688
subst 33682 33678 33320 33687 33689
+ 17 33350
+ 33331 25
= 33691 33692
spec 20248 33315 20249
spec 33693 33663 33694
subst 33677 33679 33321 33690 33695
refl 33673
law 33697
subst 33676 33672 33321 33696 33698
spec 20248 1 20249
spec 32 33664 33700
subst 33671 33673 33322 33699 33701
+ 33318 33431
+ 5 33703
+ 33659 33434
+ 17 33705
= 33706 25
= 33705 1
+ 22247 33317
+ 33315 33709
+ 1 33710
+ 33316 33711
+ 932 33658
+ 33331 33713
+ 5 33714
+ 33332 33715
= 33716 1
+ 33316 33710
+ 1 33718
+ 33332 33714
+ 5 33720
= 33721 8
= 33720 1
+ 33316 33709
+ 33315 33724
+ 33332 33713
+ 33331 33726
= 33727 33350
+ 33332 25382
+ 33332 1
+ 932 33730
= 33729 33731
+ 33368 1
+ 5 33733
= 33371 33734
all 33735
spec 34 33316 1919
spec 33736 22247 33737
spec 33732 33317 33738
refl 33725
law 33740
subst 33728 33724 33663 33739 33741
+ 33332 33350
+ 33331 33730
= 33743 33744
spec 33736 33315 33737
spec 33745 33709 33746
subst 33723 33725 33664 33742 33747
refl 33719
law 33749
subst 33722 33718 33664 33748 33750
+ 33332 8
+ 5 33730
= 33752 33753
spec 33736 1 33737
spec 33754 33710 33755
subst 33717 33719 33665 33751 33756
+ 33317 33431
+ 33316 33758
+ 33658 33434
+ 33332 33760
= 33761 33730
= 33760 1
+ 33315 25380
+ 1 33764
+ 322 33765
+ 33331 26231
+ 5 33767
+ 24237 33768
= 33769 1
+ 322 33764
+ 1 33771
+ 24237 33767
+ 5 33773
= 33774 8
= 33773 1
+ 322 25380
+ 33315 33777
+ 24237 26231
+ 33331 33779
= 33780 33350
+ 24237 25382
+ 932 25441
= 33782 33783
+ 24303 1
+ 5 33785
= 26845 33786
all 33787
spec 34 322 1919
spec 33788 22247 33789
spec 33784 127 33790
refl 33778
law 33792
subst 33781 33777 33709 33791 33793
+ 24237 33350
+ 33331 25441
= 33795 33796
spec 33788 33315 33789
spec 33797 25380 33798
subst 33776 33778 33710 33794 33799
refl 33772
law 33801
subst 33775 33771 33710 33800 33802
+ 24237 8
+ 5 25441
= 33804 33805
spec 33788 1 33789
spec 33806 33764 33807
subst 33770 33772 33711 33803 33808
+ 127 33431
+ 322 33810
+ 142 33434
+ 24237 33812
= 33813 25441
= 33812 1
+ 127 33430
+ 1 33816
+ 142 33433
+ 5 33818
= 33819 8
= 33818 1
+ 33315 25394
+ 33331 25411
= 33823 33350
refl 33822
law 33825
subst 33824 25394 25380 25395 33826
+ 142 33350
+ 33331 143
= 33828 33829
+ 321 8
+ 5 2248
= 33831 33832
all 33833
spec 34 127 1919
spec 33834 33315 33835
spec 33830 22247 33836
subst 33821 33822 33764 33827 33837
refl 33817
law 33839
subst 33820 33816 33764 33838 33840
spec 33834 1 33835
spec 25388 33430 33842
subst 33815 33817 33765 33841 33843
refl 33811
law 33845
subst 33814 33810 33765 33844 33846
+ 33658 1
+ 24237 143
= 33848 33849
spec 26847 127 26848
spec 33850 33431 33851
subst 33763 33811 33766 33847 33852
subst 33763 33766 33711 33809 33853
refl 33759
law 33855
subst 33762 33758 33711 33854 33856
+ 33659 1
+ 33332 33848
= 33858 33859
spec 33373 33317 33374
spec 33860 33431 33861
subst 33708 33759 33712 33857 33862
subst 33708 33712 33665 33757 33863
refl 33704
law 33865
subst 33707 33703 33665 33864 33866
+ 33660 1
+ 17 33858
= 33868 33869
spec 20265 33318 20266
spec 33870 33431 33871
subst 33662 33704 33666 33867 33872
subst 33662 33666 33322 33702 33873
+ 33319 32149
+ 33660 33307
= 33876 33868
= 33307 1
* 33424 1
* 33427 5
= 33880 1
* 33423 1
+ 55 33882
* 33426 5
+ 287 33884
= 33885 1
+ 1 33882
+ 5 33884
= 33888 8
= 33884 1
+ 22300 1258
* 9151 5
+ 33892 1320
= 33893 1
+ 33315 1258
+ 33331 1320
= 33896 33350
refl 33895
law 33898
subst 33897 1258 22247 25399 33899
= 33893 25865
= 33892 1
* 142 22247
* 321 932
= 33904 1
* 22273 321
* 322 1
* 5 1258
= 33907 33908
spec 85 142 22370
spec 33909 321 33910
* 1370 321
* 1256 607
= 33913 21207
spec 22248 1 22249
refl 33912
law 33916
subst 33914 1370 22273 33915 33917
= 1 33913
spec 22469 1 22470
spec 22285 321 33920
subst 33919 33912 33903 33921 33917
subst 33905 33912 33906 33918 33922
subst 33905 33906 33315 33911 33923
* 321 1320
= 33925 1258
refl 22301
law 33927
subst 33926 1258 22247 25399 33928
* 9151 1
* 321 1322
= 33930 33931
spec 22469 321 22470
spec 33932 1 33933
subst 33902 22301 33903 33929 33934
subst 33902 33903 33315 33924 33935
refl 33891
law 33937
subst 33901 22300 33315 33936 33938
subst 33894 33895 33430 33900 33939
* 33426 1
+ 33930 1322
= 33941 33942
* 33569 1
* 33367 1
+ 33945 59
= 33944 33946
all 33947
spec 80 7202 1919
spec 33948 321 33949
spec 33943 1 33950
subst 33890 33891 33430 33940 33951
refl 33887
law 33953
subst 33889 33882 33430 33952 33954
+ 1 33884
= 33885 33956
spec 56 1 1919
refl 33883
law 33959
subst 33957 55 1 33958 33960
subst 33886 33887 33431 33955 33961
* 33427 1
+ 55 33941
= 33963 33964
spec 10465 33423 10466
spec 33965 1 33966
subst 33881 33883 33431 33962 33967
= 33307 64
subst 33969 31586 33424 33642 33310
subst 33878 33879 33431 33968 33970
refl 33875
law 33972
subst 33877 32149 33431 33971 33973
+ 1 33307
= 33313 33975
= 33304 1
= 33304 23630
= 33303 1
= 33303 70
refl 33298
law 33981
subst 33980 31586 33424 33642 33982
subst 33979 33457 33326 33491 33983
refl 33299
law 33985
subst 33978 33298 33326 33984 33986
subst 33977 33353 33319 33385 33987
+ 33299 32149
refl 33989
law 33990
subst 33976 33299 33319 33988 33991
subst 33314 33875 33657 33974 33992
subst 33314 33657 33322 33874 33993
subst 33314 33322 33292 33656 33994
subst 33306 32149 17 33312 33995
subst 33297 33299 607 33302 33996
mp 33293 33294 33997
intro 33998
mp 33290 1919 33999
intro 34000
gen 34001
mp 33284 1919 34002
intro 34003
dne 34004
mp 33281 1919 34005
intro 34006
gen 34007
mp 560 33277 34008
intro 34009
dne 34010
mp 574 33271 34011
intro 34012
intro 34013
intro 34014
gen 34015
gen 34016
gen 34017
gen 34018
gen 34019
mp 584 33264 34020
intro 34021
* 761 1678
+ 127 34023
= 34024 1
* 1 21972
* 17 7272
* 1 34027
+ 17 1408
+ 5 34029
+ 34028 34030
+ 22353 34031
+ 34026 34032
+ 64 34033
* 5 1678
+ 34035 127
* 34036 656
+ 34037 17
= 1 34038
= 34038 1
+ 34028 34029
+ 22353 34041
+ 34026 34042
+ 64 34043
+ 34044 5
* 5 1406
* 127 7180
* 5 34047
+ 127 7898
+ 34048 34049
+ 22252 34050
+ 34046 34051
+ 21744 34052
+ 34053 17
= 34054 1
+ 34043 5
+ 64 34056
+ 34052 17
+ 21744 34058
+ 21744 1
= 34059 34060
= 34058 1
+ 34042 5
+ 34026 34063
+ 34051 17
+ 34046 34065
+ 34046 1
= 34066 34067
= 34065 1
+ 34041 5
+ 22353 34070
+ 34050 17
+ 22252 34072
+ 22252 1
= 34073 34074
= 34072 1
+ 34029 5
+ 34028 34077
+ 34049 17
+ 34048 34079
+ 34048 1
= 34080 34081
= 34079 1
+ 5 1408
+ 17 34084
+ 127 25
+ 17 128
= 34086 34087
spec 25389 5 25390
spec 34088 1408 34089
+ 1408 5
+ 17 34091
+ 7898 17
+ 127 34093
= 34094 128
spec 26184 5 26185
refl 34092
law 34097
subst 34095 34091 34084 34096 34098
+ 34049 1
+ 127 26182
= 34100 34101
spec 25421 1408 25422
spec 34102 5 34103
subst 34083 34092 34085 34099 34104
subst 34083 34085 34030 34090 34105
refl 34078
law 34107
subst 34082 34077 34030 34106 34108
+ 34050 1
+ 34048 34100
= 34110 34111
* 142 7178
* 17 34113
+ 34114 5
+ 34115 1
+ 34114 8
= 34116 34117
all 34118
spec 23 34028 1919
spec 34119 34029 34120
spec 34112 5 34121
subst 34076 34078 34031 34109 34122
refl 34071
law 34124
subst 34075 34070 34031 34123 34125
+ 34051 1
+ 22252 34110
= 34127 34128
* 17 7202
+ 34130 5
+ 34131 1
+ 34130 8
= 34132 34133
all 34134
spec 23 22353 1919
spec 34135 34041 34136
spec 34129 5 34137
subst 34069 34071 34032 34126 34138
refl 34064
law 34140
subst 34068 34063 34032 34139 34141
+ 34052 1
+ 34046 34127
= 34143 34144
* 17 892
+ 34146 5
+ 34147 1
+ 34146 8
= 34148 34149
all 34150
spec 23 34026 1919
spec 34151 34042 34152
spec 34145 5 34153
subst 34062 34064 34033 34142 34154
refl 34057
law 34156
subst 34061 34056 34033 34155 34157
+ 34053 1
+ 21744 34143
= 34159 34160
+ 34091 1
+ 1408 8
= 34162 34163
all 34164
spec 23 64 1919
spec 34165 34043 34166
spec 34161 5 34167
subst 34055 34057 34034 34158 34168
= 34038 42
= 34037 1
+ 22353 17
+ 64 34172
* 34173 17509
+ 22252 127
+ 21744 34175
* 34176 19593
= 34177 1
+ 64 34026
+ 34179 34042
+ 21744 34046
+ 34181 1
+ 21744 34067
= 34182 34183
spec 34165 34026 34166
spec 34184 34042 34185
* 64 17509
* 34172 17509
+ 34187 34188
* 21744 19593
* 34175 19593
+ 34190 34191
= 34192 1
+ 34179 34188
+ 34181 34191
= 34195 34182
= 34191 1
+ 22353 34028
+ 34198 34029
+ 22252 34048
+ 34200 1
+ 22252 34081
= 34201 34202
spec 34135 34028 34136
spec 34203 34029 34204
* 22353 17509
* 17 17509
+ 34206 34207
* 22252 19593
* 127 19593
+ 34209 34210
= 34211 1
+ 34198 34207
+ 34200 34210
= 34214 34201
= 34210 1
+ 13956 1408
* 127 51
+ 34218 7898
= 34219 26183
refl 34217
law 34221
subst 34220 13956 17 21779 34222
* 127 246
+ 34218 358
= 34224 34225
spec 26262 51 26263
spec 34226 127 34227
subst 34216 34217 34029 34223 34228
refl 34213
law 34230
subst 34215 34207 34029 34229 34231
+ 1 34210
= 34211 34233
= 34209 1
* 22353 51
* 22353 127
+ 34236 34237
* 22252 51
* 22252 142
+ 34239 34240
= 34241 1
+ 22353 34237
+ 22252 34240
= 34244 34074
= 34240 1
* 1408 127
* 1 34247
* 7898 142
* 5 34249
= 34250 59
spec 22422 127 22423
refl 34248
law 34253
subst 34251 34247 34027 34252 34254
* 22252 1
* 5 22420
= 34256 34257
spec 85 1408 22370
spec 34258 127 34259
subst 34246 34248 34028 34255 34260
refl 34243
law 34262
subst 34245 34237 34028 34261 34263
+ 1 34240
= 34241 34265
spec 53 22353 1919
refl 34238
law 34268
subst 34266 34236 22353 34267 34269
subst 34242 34243 34198 34264 34270
* 22252 246
+ 34239 34256
= 34272 34273
* 34130 8
* 34130 5
* 34130 1
+ 34276 34277
= 34275 34278
all 34279
spec 74 22353 1919
spec 34280 51 34281
spec 34274 127 34282
subst 34235 34238 34198 34271 34283
refl 34208
law 34285
subst 34234 34206 34198 34284 34286
subst 34212 34213 34199 34232 34287
* 34175 1
+ 34256 358
= 34289 34290
* 34131 1
+ 34277 59
= 34292 34293
all 34294
spec 80 22353 1919
spec 34295 17 34296
spec 34291 17509 34297
subst 34197 34208 34199 34288 34298
subst 34197 34199 34042 34205 34299
refl 34194
law 34301
subst 34196 34188 34042 34300 34302
+ 1 34191
= 34192 34304
= 34190 1
* 64 51
* 64 127
+ 34307 34308
* 21744 51
* 21744 142
+ 34310 34311
= 34312 1
+ 64 34308
+ 21744 34311
= 34315 34060
* 21744 1
* 5 70
= 34317 34318
spec 85 5 22370
spec 34319 127 34320
refl 34314
law 34322
subst 34316 34308 34026 34321 34323
+ 1 34311
= 34312 34325
spec 53 64 1919
refl 34309
law 34328
subst 34326 34307 64 34327 34329
subst 34313 34314 34179 34324 34330
* 21744 246
+ 34310 34317
= 34332 34333
* 1408 8
* 1408 5
+ 34336 22392
= 34335 34337
all 34338
spec 74 64 1919
spec 34339 51 34340
spec 34334 127 34341
subst 34306 34309 34179 34331 34342
refl 34189
law 34344
subst 34305 34187 34179 34343 34345
subst 34193 34194 34180 34303 34346
* 34176 1
+ 34317 34289
= 34348 34349
* 34091 1
+ 22392 59
= 34351 34352
all 34353
spec 80 64 1919
spec 34354 34172 34355
spec 34350 17509 34356
subst 34178 34189 34180 34347 34357
subst 34178 34180 34044 34186 34358
* 34173 396
* 34176 656
= 34361 34348
= 656 1
spec 24245 51 24246
= 1 19996
= 33620 208
refl 28680
law 34367
subst 34366 23014 127 23016 34368
addS 127 0
law 34370
subst 21145 28680 396 34369 34371
refl 20170
law 34373
subst 34365 20170 396 34372 34374
subst 34363 20170 17509 34364 34375
refl 34360
law 34377
subst 34362 396 17509 34376 34378
* 1 656
= 34037 34380
= 34036 1
+ 64 22353
+ 34383 17
+ 21744 22252
+ 34385 1
+ 21744 34074
= 34386 34387
spec 34165 22353 34166
spec 34388 17 34389
= 34036 24787
= 34035 1
* 1 34084
* 5 25
+ 21744 59
= 34394 34395
spec 73 5 33509
spec 34396 1408 34397
= 34035 59
= 1678 1
= 1678 42
refl 540
law 34402
subst 34401 444 1408 22362 34403
subst 34400 34091 34084 34096 34404
refl 543
law 34406
subst 34399 540 34084 34405 34407
subst 34392 34393 34383 34398 34408
refl 544
law 34410
subst 34391 543 34383 34409 34411
subst 34382 34384 34173 34390 34412
refl 545
law 34414
subst 34381 544 34173 34413 34415
subst 34171 34360 34174 34379 34416
subst 34171 34174 34044 34359 34417
refl 546
law 34419
subst 34170 545 34044 34418 34420
subst 34040 34045 34034 34169 34421
subst 34039 546 34034 34422 34420
+ 34028 34084
+ 22353 34424
+ 34026 34425
+ 64 34426
+ 17 34427
+ 17 7898
+ 34048 34429
+ 22252 34430
+ 34046 34431
+ 21744 34432
+ 127 34433
= 34434 1
+ 17 34426
+ 64 34436
+ 127 34432
+ 21744 34438
= 34439 34060
= 34438 1
+ 17 34425
+ 34026 34442
+ 127 34431
+ 34046 34444
= 34445 34067
= 34444 1
+ 17 34424
+ 22353 34448
+ 127 34430
+ 22252 34450
= 34451 34074
= 34450 1
+ 34028 34085
+ 127 34429
+ 34048 34455
= 34456 34081
refl 34454
law 34458
subst 34457 34085 34030 34090 34459
+ 127 34081
+ 34048 128
= 34461 34462
spec 25389 34028 25390
spec 34463 34084 34464
subst 34453 34454 34031 34460 34465
refl 34449
law 34467
subst 34452 34448 34031 34466 34468
+ 127 34074
+ 22252 128
= 34470 34471
spec 25389 22353 25390
spec 34472 34424 34473
subst 34447 34449 34032 34469 34474
refl 34443
law 34476
subst 34446 34442 34032 34475 34477
+ 127 34067
+ 34046 128
= 34479 34480
spec 25389 34026 25390
spec 34481 34425 34482
subst 34441 34443 34033 34478 34483
refl 34437
law 34485
subst 34440 34436 34033 34484 34486
+ 127 34060
+ 21744 128
= 34488 34489
spec 25389 64 25390
spec 34490 34426 34491
subst 34435 34437 34034 34487 34492
= 34024 128
= 34023 1
+ 1 1053
+ 51 34496
* 34497 34084
+ 5 21973
+ 51 34499
* 34500 34429
= 34501 1
+ 34026 34198
+ 64 34503
+ 34084 34504
+ 34046 34200
+ 21744 34506
+ 34429 34507
= 34508 1
+ 34028 1408
+ 22353 34510
+ 34026 34511
+ 64 34512
+ 5 34513
+ 34048 7898
+ 22252 34515
+ 34046 34516
+ 21744 34517
+ 17 34518
= 34519 1
+ 5 34512
+ 64 34521
+ 17 34517
+ 21744 34523
= 34524 34060
= 34523 1
+ 5 34511
+ 34026 34527
+ 17 34516
+ 34046 34529
= 34530 34067
= 34529 1
+ 5 34510
+ 22353 34533
+ 17 34515
+ 22252 34535
= 34536 34074
+ 17 34081
+ 34048 25
= 34538 34539
spec 20248 34028 20249
spec 34540 1408 34541
refl 34534
law 34543
subst 34537 34533 34424 34542 34544
+ 17 34074
+ 22252 25
= 34546 34547
spec 20248 22353 20249
spec 34548 34510 34549
subst 34532 34534 34425 34545 34550
refl 34528
law 34552
subst 34531 34527 34425 34551 34553
+ 17 34067
+ 34046 25
= 34555 34556
spec 20248 34026 20249
spec 34557 34511 34558
subst 34526 34528 34426 34554 34559
refl 34522
law 34561
subst 34525 34521 34426 34560 34562
+ 17 34060
+ 21744 25
= 34564 34565
spec 20248 64 20249
spec 34566 34512 34567
subst 34520 34522 34427 34563 34568
+ 1408 34504
+ 5 34570
+ 7898 34507
+ 17 34572
= 34573 25
= 34572 1
+ 1408 34503
+ 64 34576
+ 7898 34506
+ 21744 34578
= 34579 34060
= 34578 1
+ 1408 34198
+ 34026 34582
+ 7898 34200
+ 34046 34584
= 34585 34067
= 34584 1
+ 1408 34028
+ 22353 34588
+ 7898 34048
+ 22252 34590
= 34591 34074
spec 26184 34028 26185
refl 34589
law 34594
subst 34592 34588 34510 34593 34595
+ 7898 34074
+ 22252 26182
= 34597 34598
+ 7202 8
+ 7202 1
+ 5 34601
= 34600 34602
all 34603
spec 34 1408 1919
spec 34604 22353 34605
spec 34599 34028 34606
subst 34587 34589 34511 34596 34607
refl 34583
law 34609
subst 34586 34582 34511 34608 34610
+ 7898 34067
+ 34046 26182
= 34612 34613
spec 34604 34026 34605
spec 34614 34198 34615
subst 34581 34583 34512 34611 34616
refl 34577
law 34618
subst 34580 34576 34512 34617 34619
+ 7898 34060
+ 21744 26182
= 34621 34622
spec 34604 64 34605
spec 34623 34503 34624
subst 34575 34577 34513 34620 34625
refl 34571
law 34627
subst 34574 34570 34513 34626 34628
+ 34429 1
+ 17 26182
= 34630 34631
spec 20265 1408 20266
spec 34632 34504 34633
subst 34509 34571 34514 34629 34634
subst 34509 34514 34427 34569 34635
* 51 34084
* 34496 34084
+ 34637 34638
* 51 34429
* 34499 34429
+ 34640 34641
= 34642 1
+ 34084 34638
+ 34429 34641
= 34645 34630
= 34641 1
+ 34026 34028
+ 34383 34648
+ 34046 34048
+ 34385 34650
= 34651 1
+ 22353 34648
+ 64 34653
+ 22252 34650
+ 21744 34655
= 34656 34060
+ 22252 34067
+ 34046 34074
= 34658 34659
+ 34130 1
+ 5 34661
= 34133 34662
all 34663
spec 34 22353 1919
spec 34664 34026 34665
spec 34660 34028 34666
refl 34654
law 34668
subst 34657 34653 34503 34667 34669
spec 34388 34648 34389
subst 34652 34654 34504 34670 34671
* 1053 34084
+ 34393 34673
* 5 34429
* 21973 34429
+ 34675 34676
= 34677 1
+ 34383 34673
+ 34385 34676
= 34680 34386
= 34676 1
* 1053 5
* 1053 1408
+ 34683 34684
* 21973 17
* 21973 7898
+ 34686 34687
= 34688 1
+ 34026 34684
+ 34046 34687
= 34691 34067
= 34687 1
* 127 1408
* 1 34694
* 142 7898
* 5 34696
= 34697 59
= 34696 1
* 444 127
* 1677 142
= 34701 22273
refl 34700
law 34703
subst 34702 444 1408 22362 34704
= 1 34701
* 142 358
= 22340 34707
spec 22286 17 22287
spec 34708 127 34709
subst 34706 34700 34694 34710 34704
subst 34699 34700 34247 34705 34711
subst 34699 34247 34027 34252 34712
refl 34695
law 34714
subst 34698 34694 34027 34713 34715
spec 22369 1408 22371
subst 34693 34695 34028 34716 34717
refl 34690
law 34719
subst 34692 34684 34028 34718 34720
+ 1 34687
= 34688 34722
= 34686 1
* 1 163
* 5 161
= 34726 59
refl 34725
law 34728
subst 34727 163 21972 22276 34729
spec 22369 5 22371
subst 34724 34725 34026 34730 34731
refl 34685
law 34733
subst 34723 34683 34026 34732 34734
subst 34689 34690 34648 34721 34735
* 21973 25
+ 34686 22367
= 34737 34738
* 1813 8
* 1813 5
* 1813 1
+ 34741 34742
= 34740 34743
all 34744
spec 74 1053 1919
spec 34745 5 34746
spec 34739 1408 34747
subst 34682 34685 34648 34736 34748
refl 34679
law 34750
subst 34681 34673 34648 34749 34751
+ 1 34676
= 34677 34753
refl 34674
law 34755
subst 34754 34393 34383 34398 34756
subst 34678 34679 34649 34752 34757
* 34499 1
+ 59 22367
= 34759 34760
spec 79 1053 33535
spec 34761 34084 34762
subst 34647 34674 34649 34758 34763
subst 34647 34649 34504 34672 34764
refl 34644
law 34766
subst 34646 34638 34504 34765 34767
+ 1 34641
= 34642 34769
= 34640 1
* 51 1408
+ 287 34772
* 51 7898
+ 13926 34774
= 34775 1
+ 5 34772
+ 17 34774
= 34778 25
spec 56 1408 1919
refl 34777
law 34781
subst 34779 34772 1408 34780 34782
+ 1 34774
= 34775 34784
refl 34773
law 34786
subst 34785 287 5 13932 34787
subst 34776 34777 34084 34783 34788
* 51 25
+ 13926 55
= 34790 34791
spec 13258 5 13259
spec 34792 1408 34793
subst 34771 34773 34084 34789 34794
refl 34639
law 34796
subst 34770 34637 34084 34795 34797
subst 34643 34644 34505 34768 34798
* 34500 1
+ 55 34759
= 34800 34801
spec 10465 34496 10466
spec 34802 34084 34803
subst 34502 34639 34505 34799 34804
subst 34502 34505 34427 34636 34805
* 34497 540
* 34500 1678
= 34808 34800
refl 34807
law 34810
subst 34809 540 34084 34405 34811
* 1 1678
= 34023 34813
= 761 1
+ 34496 51
+ 34499 51
= 34817 1
+ 51 1053
+ 1 34819
+ 5 246
= 34821 3875
spec 34 1 1919
spec 33 51 34823
spec 34822 1053 34824
+ 1053 51
+ 1 34826
+ 21973 51
+ 5 34828
= 34829 8
+ 21973 1
+ 1 21973
= 34831 34832
spec 15 1053 1919
spec 34833 51 34834
refl 34827
law 34836
subst 34830 34826 34819 34835 34837
+ 34499 1
+ 5 34831
= 34839 34840
spec 22 1053 33417
spec 34841 51 34842
subst 34818 34827 34820 34838 34843
subst 34818 34820 34497 34825 34844
s 34496
= 1 34817
+ 34496 0
s 34848
+ 34499 0
s 34850
= 34851 208
add0 34496
law 34853
refl 34849
law 34855
subst 34852 34848 34496 34854 34856
addS 34496 0
law 34858
subst 34818 34849 34846 34857 34859
refl 34816
law 34861
subst 34847 34816 34846 34860 34862
= 761 208
= 663 1
* 17509 1
* 19593 5
= 34867 1
+ 55 358
+ 287 1368
= 34870 1
+ 1 358
+ 5 1368
= 34873 8
refl 34872
law 34875
subst 34874 358 1053 22376 34876
+ 1 1368
= 34870 34878
refl 34869
law 34880
subst 34879 55 1 33958 34881
subst 34871 34872 34496 34877 34882
* 19593 1
+ 55 1370
= 34884 34885
spec 10465 127 10466
spec 34886 1 34887
subst 34868 34869 34496 34883 34888
= 663 64
refl 401
law 34891
subst 34890 396 17509 34376 34892
subst 34865 34866 34496 34889 34893
refl 539
law 34895
subst 34864 401 34496 34894 34896
subst 34815 34846 34816 34863 34897
subst 34815 34816 34497 34845 34898
refl 541
law 34900
subst 34814 539 34497 34899 34901
subst 34495 34807 34498 34812 34902
subst 34495 34498 34427 34806 34903
refl 542
law 34905
subst 34494 541 34427 34904 34906
subst 34025 34428 34034 34493 34907
subst 34025 34034 546 34423 34908
gen 34909
gen 34910
gen 34911
gen 34912
mp 551 34022 34913
intro 34914
imp 518 32879
all 34916
imp 34917 89
all 34918
imp 34919 89
imp 219 34920
all 34921
spec 34921 1 1919
spec 107 1 1919
mp 107 34923 34924
intro 34925
imp 400 32879
all 34927
imp 34928 89
all 34929
imp 34930 89
imp 474 34931
imp 34921 34932
all 34933
= 7 0
imp 34935 89
all 34936
imp 34937 89
imp 34938 529
all 34939
imp 34940 89
all 34941
imp 34942 89
imp 112 34943
ind 34921
s 23524
* 34946 1
* 307 0
s 34948
= 34947 34949
imp 34950 89
all 34951
imp 34952 89
imp 34938 34953
all 34954
spec 34941 0 1919
spec 196 1 1919
imp 112 201
imp 305 34958
spec 22633 0 22634
spec 34959 1 34960
mp 34938 34961 1919
mp 112 34962 23738
mp 195 34957 34963
intro 34964
dne 34965
intro 34966
gen 34967
mp 34955 34956 34968
intro 34969
intro 34970
mp 34944 34945 34971
spec 32108 5 32109
mp 117 34973 32111
mp 474 34974 1919
mp 219 1919 34975
* 2463 17
s 34977
= 32889 34978
imp 34979 89
all 34980
imp 34981 89
imp 22614 34982
all 34983
imp 34984 89
all 34985
imp 34986 89
* 479 5
= 34988 33066
imp 34989 89
all 34990
imp 34991 89
imp 34992 89
all 34993
* 609 5
= 34995 33077
imp 34996 89
all 34997
imp 34998 89
imp 34999 89
all 35000
imp 35001 89
imp 1645 35002
imp 24981 35003
imp 31611 35004
imp 1236 35005
imp 23515 20037
imp 250 35007
all 35008
* 780 5
s 33102
= 35010 35011
imp 35012 89
all 35013
imp 35014 89
imp 35015 89
all 35016
imp 35017 89
imp 474 35018
imp 22605 35019
imp 35009 35020
imp 7472 35021
all 35022
imp 459 19388
imp 250 35024
all 35025
* 813 5
* 30925 1
s 35028
= 35027 35029
imp 35030 89
all 35031
imp 35032 89
imp 35033 89
all 35034
imp 35035 89
imp 474 35036
imp 470 35037
imp 35026 35038
imp 2740 35039
all 35040
all 35041
spec 495 127 1919
spec 35042 17 35043
spec 35023 17 35044
spec 35006 5 35045
mp 455 35046 1919
mp 466 35047 1919
mp 22503 35048 25023
mp 835 35049 1919
* 33204 17
s 35051
= 33232 35052
imp 35053 89
all 35054
imp 35055 89
imp 24664 35056
all 35057
imp 35058 89
all 35059
imp 35060 89
= 7 884
imp 35062 89
all 35063
imp 35064 89
* 31863 1
* 31894 17
s 35067
= 35066 35068
imp 35069 89
all 35070
imp 35071 89
imp 35065 35072
all 35073
imp 35074 89
all 35075
imp 35076 89
* 142 35052
+ 35078 17
* 33204 35079
s 35080
= 33232 35081
imp 35082 89
all 35083
imp 35084 89
imp 24664 35085
all 35086
* 17 33066
+ 35088 1
spec 35075 35089 1919
* 813 1
= 35091 5
imp 35092 89
all 35093
imp 35094 89
s 33307
* 32938 35096
* 127 35096
+ 35098 5
* 2463 35099
s 35100
= 1 35081
* 33204 1
s 35103
* 142 35104
+ 35105 1
* 33204 35106
s 35107
* 33206 35104
= 35108 35109
* 31894 1
s 35111
* 5 35112
+ 35113 1
* 31894 35114
s 35115
* 31894 5
s 35117
* 35118 35112
= 35116 35119
all 35120
spec 506 2463 1919
spec 35121 127 35122
spec 35110 5 35123
refl 35101
law 35125
subst 35102 35101 35097 35124 35126
imp 21620 89
* 33206 35052
= 33232 35129
imp 35130 89
all 35131
imp 35132 89
* 31894 321
s 35134
= 35091 35135
imp 35136 89
all 35137
imp 35138 89
* 35135 5
= 35091 35140
imp 35141 89
all 35142
imp 35143 89
imp 35139 35144
= 33158 17
imp 35146 89
all 35147
imp 35148 89
= 33158 69
imp 35150 89
all 35151
imp 35152 89
imp 35149 35153
all 35154
* 208 607
s 35156
spec 369 35157 1919
spec 35155 32938 35158
spec 35145 35096 35159
= 35066 35135
imp 35161 89
all 35162
imp 35163 89
imp 3284 35164
spec 35165 1 1919
spec 224 142 32833
spec 371 142 22615
mp 24664 35168 1919
mp 31064 35167 35169
mp 35128 35170 1919
mp 1686 35166 35171
mp 33236 35160 35172
mp 35133 1919 35173
intro 35174
* 31894 127
s 35176
* 35135 35177
= 35066 35178
imp 35179 89
all 35180
imp 35181 89
subst 18183 1 142 1919 23808
* 884 785
s 35184
* 35185 1
= 35186 5
imp 35187 89
all 35188
imp 35189 89
* 35096 32938
= 1 35129
* 33206 1
* 1 33206
= 35193 35194
spec 66 32938 1919
spec 35195 35096 35196
refl 35097
law 35198
subst 35192 35097 35191 35197 35199
* 30895 1
= 35201 35052
imp 35202 89
all 35203
imp 35204 89
= 35186 35177
imp 35206 89
all 35207
imp 35208 89
* 35177 5
= 35186 35210
imp 35211 89
all 35212
imp 35213 89
imp 35209 35214
* 1960 818
s 35216
* 35217 1
= 35218 17
imp 35219 89
all 35220
imp 35221 89
= 35218 69
imp 35223 89
all 35224
imp 35225 89
imp 35222 35226
all 35227
spec 369 30866 1919
spec 35228 35096 35229
spec 35215 32938 35230
* 30866 17
= 35232 35096
spec 35203 17 1919
mp 35233 35234 1919
intro 35235
mp 35205 35231 35236
subst 35190 35191 35097 35200 35237
subst 35182 142 1 35183 35238
mp 35133 1919 35239
intro 35240
mp 35128 35175 35241
intro 35242
dne 35243
subst 35095 35097 35101 35127 35244
intro 35245
gen 35246
mp 35087 35090 35247
intro 35248
mp 35077 1919 35249
intro 35250
gen 35251
mp 34991 1919 35252
intro 35253
dne 35254
mp 35061 1919 35255
intro 35256
gen 35257
mp 34994 35050 35258
intro 35259
dne 35260
mp 34987 1919 35261
intro 35262
gen 35263
mp 34919 34976 35264
intro 35265
dne 35266
intro 35267
intro 35268
gen 35269
mp 34934 34972 35270
mp 34922 34926 35271
intro 35272
intro 35273
gen 35274
gen 35275
mp 538 34915 35276
intro 35277
s 163
* 17 35279
+ 35280 5
* 127 35281
s 35282
= 35283 1
* 5 5600
* 1 35285
+ 13944 21744
+ 35286 35287
+ 51 35288
s 444
* 35290 35279
= 1 35291
= 35291 1
+ 51 21744
+ 51 13944
* 35294 35295
+ 51 1408
+ 51 21972
* 35297 35298
= 35299 1
+ 35286 21744
+ 35295 35301
* 5 34027
+ 35303 1408
+ 35298 35304
= 35305 1
+ 13944 35301
+ 51 35307
+ 21972 35304
+ 51 35309
= 35310 246
+ 35303 1
+ 21972 35312
+ 21972 1
+ 35303 35314
= 35313 35315
+ 1406 8
+ 1406 1
+ 5 35318
= 35317 35319
all 35320
spec 34 13944 1919
spec 35321 35286 35322
spec 35316 21744 35323
refl 35308
law 35325
subst 35311 35307 35288 35324 35326
+ 35298 1
+ 51 35314
= 35328 35329
spec 3877 13944 3878
spec 35330 35301 35331
subst 35306 35308 35289 35327 35332
* 51 35295
* 21744 35295
+ 35334 35335
* 51 35298
* 1408 35298
+ 35337 35338
= 35339 1
+ 35295 35335
+ 35298 35338
= 35342 35328
= 35338 1
+ 21744 35286
+ 1408 1
+ 1 1408
= 35346 35347
spec 15 21744 1919
spec 35348 35286 35349
* 21744 13944
+ 34310 35351
* 1408 51
* 1408 21972
+ 35353 35354
= 35355 1
+ 21744 35351
+ 1408 35354
= 35358 35346
= 35354 1
* 1 5600
* 5 35361
* 5 7272
* 17 35363
= 35364 1
* 64 5600
spec 34319 5600 34320
* 59 5600
* 69 7272
* 1 7272
= 35369 35370
refl 35368
law 35372
subst 35371 59 64 21660 35373
= 1 35369
spec 22267 1 22268
spec 84 5600 35376
subst 35375 35368 35362 35377 35373
subst 35365 35368 35366 35374 35378
subst 35365 35366 35286 35367 35379
* 17 13944
* 5 35381
* 127 21972
* 17 35383
= 35384 70
= 35383 1
* 13944 17
spec 22399 17 22400
* 70 17
* 163 127
= 35390 1053
refl 35389
law 35392
subst 35391 70 13944 21865 35393
= 1 35390
spec 22266 17 22410
subst 35395 35389 35381 35396 35393
subst 35386 35389 35387 35394 35397
subst 35386 35387 35361 35388 35398
refl 35382
law 35400
subst 35385 35381 35361 35399 35401
spec 24379 13944 24380
subst 35360 35382 35362 35402 35403
subst 35360 35362 35286 35380 35404
refl 35357
law 35406
subst 35359 35351 35286 35405 35407
+ 1 35354
= 35355 35409
spec 53 21744 1919
refl 35352
law 35412
subst 35410 34310 21744 35411 35413
subst 35356 35357 35345 35408 35414
* 1408 246
+ 35353 22392
= 35416 35417
* 7898 8
+ 22254 22420
= 35419 35420
all 35421
spec 74 21744 1919
spec 35422 51 35423
spec 35418 13944 35424
subst 35344 35352 35345 35415 35425
subst 35344 35345 35301 35350 35426
refl 35341
law 35428
subst 35343 35335 35301 35427 35429
+ 1 35338
= 35339 35431
= 35337 1
* 51 13944
+ 14227 35434
* 51 21972
+ 14227 35436
= 35437 1
+ 51 35434
+ 51 35436
= 35440 246
spec 56 13944 1919
refl 35439
law 35443
subst 35441 35434 13944 35442 35444
+ 1 35436
= 35437 35446
refl 35435
law 35448
subst 35447 14227 51 14232 35449
subst 35438 35439 35295 35445 35450
spec 16331 13944 16332
subst 35433 35435 35295 35451 35452
refl 35336
law 35454
subst 35432 35334 35295 35453 35455
subst 35340 35341 35302 35430 35456
* 35297 1
+ 55 22392
= 35458 35459
spec 10465 21744 10466
spec 35460 35295 35461
subst 35300 35336 35302 35457 35462
subst 35300 35302 35289 35333 35463
* 35294 497
* 35297 35279
= 35466 35458
= 35279 1
+ 13944 51
+ 1 21972
= 35314 35470
spec 15 13944 1919
spec 35471 51 35472
s 13944
+ 21972 51
= 1 35475
= 35475 1
+ 13944 0
s 35478
+ 21972 0
s 35480
= 35481 208
add0 13944
law 35483
refl 35479
law 35485
subst 35482 35478 13944 35484 35486
addS 13944 0
law 35488
subst 35477 35479 35474 35487 35489
refl 35469
law 35491
subst 35476 35469 35474 35490 35492
= 35279 208
refl 497
law 35495
subst 35494 70 13944 21865 35496
subst 35468 35474 35469 35493 35497
subst 35468 35469 35295 35473 35498
refl 35465
law 35500
subst 35467 497 35295 35499 35501
* 1 35279
= 35291 35503
= 35290 1
+ 21744 51
spec 35348 51 35349
s 21744
+ 1408 51
= 1 35509
= 35509 1
+ 21744 0
s 35512
+ 1408 0
s 35514
= 35515 208
add0 21744
law 35517
refl 35513
law 35519
subst 35516 35512 21744 35518 35520
addS 21744 0
law 35522
subst 35511 35513 35508 35521 35523
refl 35506
law 35525
subst 35510 35506 35508 35524 35526
= 35290 208
refl 502
law 35529
subst 35528 69 21744 21747 35530
subst 35505 35508 35506 35527 35531
subst 35505 35506 35294 35507 35532
refl 503
law 35534
subst 35504 502 35294 35533 35535
subst 35293 35465 35296 35502 35536
subst 35293 35296 35289 35464 35537
subst 35292 503 35289 35538 35535
+ 35288 51
+ 21972 1408
+ 35303 35541
+ 35542 51
= 35543 1
+ 51 35287
+ 35286 35545
+ 35303 246
+ 51 35312
= 35547 35548
* 17 34047
+ 35550 8
+ 35550 1
+ 5 35552
= 35551 35553
all 35554
spec 34 35286 1919
spec 35555 51 35556
spec 35549 35287 35557
+ 35287 51
+ 35286 35559
+ 35541 51
+ 35303 35561
= 35562 35312
= 35561 1
+ 13944 35294
+ 21972 246
= 35566 35329
spec 35321 51 35322
spec 35567 21744 35568
+ 13944 35506
+ 21972 35509
= 35571 35314
refl 35570
law 35573
subst 35572 35506 35294 35507 35574
+ 35541 1
+ 21972 35346
= 35576 35577
+ 1406 5
+ 35579 1
= 35580 35317
all 35581
spec 23 13944 1919
spec 35582 21744 35583
spec 35578 51 35584
subst 35564 35570 35565 35575 35585
subst 35564 35565 35545 35569 35586
refl 35560
law 35588
subst 35563 35559 35545 35587 35589
+ 35542 1
+ 35303 35576
= 35591 35592
+ 35550 5
+ 35594 1
= 35595 35551
all 35596
spec 23 35286 1919
spec 35597 35287 35598
spec 35593 51 35599
subst 35544 35560 35546 35590 35600
subst 35544 35546 35289 35558 35601
s 35288
= 1 35543
+ 35288 0
s 35605
+ 35542 0
s 35607
= 35608 208
add0 35288
law 35610
refl 35606
law 35612
subst 35609 35605 35288 35611 35613
addS 35288 0
law 35615
subst 35544 35606 35603 35614 35616
refl 35540
law 35618
subst 35604 35540 35603 35617 35619
= 35283 208
= 35282 1
* 1 21744
+ 35623 5
+ 1 35624
* 17 35625
* 5 1408
+ 35627 17
+ 5 35628
* 127 35629
= 35630 1
* 17 35624
+ 70 35632
* 127 35628
+ 163 35634
= 35635 1
+ 13944 35632
+ 21972 35634
= 35638 35314
= 35634 1
* 17 35623
+ 35641 69
* 127 35627
+ 35643 444
= 35644 1
+ 35286 69
+ 35303 444
= 35647 35312
refl 35646
law 35649
subst 35648 69 21744 21747 35650
+ 1 444
= 35644 35652
= 35643 1
* 17 21744
* 1 35655
* 5 34694
= 35657 59
= 34694 1
* 21744 17
spec 24379 17 24380
* 69 17
= 34700 1053
refl 35662
law 35664
subst 35663 69 21744 21747 35665
= 1 34700
spec 24389 17 24390
subst 35667 35662 35655 35668 35665
subst 35659 35662 35660 35666 35669
subst 35659 35660 35285 35661 35670
refl 35656
law 35672
subst 35658 35655 35285 35671 35673
* 13944 21744
spec 22399 21744 22400
* 70 21744
* 163 1408
= 35678 22353
refl 35677
law 35680
subst 35679 70 13944 21865 35681
= 1 35678
spec 22266 21744 22410
subst 35683 35677 35641 35684 35681
subst 35654 35677 35675 35682 35685
subst 35654 35675 35656 35676 35686
subst 35654 35656 35286 35674 35687
refl 35642
law 35689
subst 35653 35641 35286 35688 35690
subst 35645 35646 35301 35651 35691
+ 35627 1
* 127 35693
+ 35643 358
= 35694 35695
spec 26262 35623 26263
spec 35696 5 35697
subst 35640 35642 35301 35692 35698
refl 35637
law 35700
subst 35639 35632 35301 35699 35701
+ 1 35634
= 35635 35703
refl 35633
law 35705
subst 35704 70 13944 21865 35706
subst 35636 35637 35307 35702 35707
spec 26262 1 26263
spec 13977 35624 35709
subst 35631 35633 35307 35708 35710
subst 35631 35307 35288 35324 35711
= 35282 358
= 35281 1
+ 35624 1
+ 35628 5
= 35716 1
+ 35623 13
+ 35627 8
+ 5 35693
= 35719 35720
* 17 7898
+ 35722 8
+ 35722 1
+ 5 35724
= 35723 35725
all 35726
spec 34 35623 1919
spec 35727 1 35728
spec 35721 5 35729
+ 35623 8
+ 35627 18
= 35732 35693
refl 35731
law 35734
subst 35733 8 13 25603 35735
+ 35628 1
+ 35627 25
= 35737 35738
+ 35722 5
+ 35740 1
= 35741 35723
all 35742
spec 23 35623 1919
spec 35743 5 35744
spec 35739 1 35745
subst 35717 35731 35718 35736 35746
subst 35717 35718 35625 35730 35747
= 35281 13
= 35280 1
* 5 35295
* 17 35298
= 35752 1
+ 5 35623
spec 20255 35623 20256
* 5 13944
+ 13954 35756
* 17 21972
+ 13956 35758
= 35759 1
+ 5 35756
+ 17 35758
= 35762 25
= 35758 1
* 64 17
spec 34319 17 34320
* 59 17
* 69 127
= 35768 1053
refl 35767
law 35770
subst 35769 59 64 21660 35771
= 1 35768
spec 84 17 35376
subst 35773 35767 35756 35774 35771
subst 35764 35767 35765 35772 35775
subst 35764 35765 35623 35766 35776
refl 35761
law 35778
subst 35763 35756 35623 35777 35779
+ 1 35758
= 35759 35781
refl 35757
law 35783
subst 35782 13954 5 13962 35784
subst 35760 35761 35754 35780 35785
spec 13974 13944 13980
subst 35753 35757 35754 35786 35787
subst 35753 35754 35624 35755 35788
= 35280 70
refl 498
law 35791
subst 35790 497 35295 35499 35792
subst 35750 35751 35624 35789 35793
refl 499
law 35795
subst 35749 498 35624 35794 35796
subst 35714 35715 35625 35748 35797
refl 500
law 35799
subst 35713 499 35625 35798 35800
subst 35622 35626 35288 35712 35801
refl 501
law 35803
subst 35621 500 35288 35802 35804
subst 35284 35603 35540 35620 35805
subst 35284 35540 35289 35602 35806
subst 35284 35289 503 35539 35807
gen 35808
gen 35809
gen 35810
mp 507 35278 35811
intro 35812
* 30255 5
* 30866 1
s 35815
= 35814 35816
imp 35817 89
all 35818
imp 35819 89
imp 35820 89
all 35821
imp 35822 89
= 58 321
imp 35824 89
all 35825
spec 31610 208 1919
spec 268 1 1919
mp 268 35827 35828
spec 22622 127 22635
+ 208 5
= 35831 17
spec 516 5 1919
+ 6 17
= 35834 1
+ 51 13
+ 183 5
= 1 35837
= 35837 1
+ 18594 5
= 35840 1
+ 51 18
= 35842 246
refl 3875
law 35844
subst 35843 8 13 25603 35845
spec 20325 1 20326
subst 35841 3875 35836 35846 35847
= 35837 13
refl 7
law 35850
subst 35849 6 3873 20404 35851
subst 35839 3874 35836 35848 35852
subst 35838 7 35836 35853 35851
+ 246 5
spec 3877 1 3878
spec 3876 5 35856
= 35834 42
refl 35831
law 35859
subst 35858 208 246 21561 35860
subst 35835 35855 35836 35857 35861
subst 35835 35836 7 35854 35862
subst 35835 7 17 1919 35863
mp 35832 35833 35864
intro 35865
mp 518 35830 35866
mp 27345 35867 1919
mp 1645 35829 35868
* 31749 5
s 35201
= 35870 35871
imp 35872 89
all 35873
imp 35874 89
imp 35875 89
all 35876
imp 35877 89
* 30255 1
* 30254 30254
* 30254 35880
s 35881
= 35879 35882
imp 35883 89
all 35884
= 246 30254
imp 35886 89
all 35887
imp 35888 89
spec 442 475 1919
= 246 663
imp 35891 89
all 35892
imp 35893 89
imp 250 35894
imp 23459 35895
spec 263 183 1919
spec 35896 321 35897
mp 23455 35898 33044
mp 7472 35899 1919
mp 35889 35890 35900
* 2448 5
s 35186
= 35902 35903
imp 35904 89
all 35905
imp 35906 89
imp 35907 89
all 35908
imp 35909 89
* 656 17
* 656 31748
* 35911 35912
+ 35913 5
* 31749 35914
= 35915 35871
imp 35916 89
all 35917
imp 35918 89
* 396 30254
* 13005 35920
+ 35921 1
spec 35908 35922 1919
* 30255 35922
* 30866 35921
s 35925
= 35924 35926
spec 35917 35921 1919
= 35915 1
* 30255 35921
+ 35930 35879
* 31749 35913
+ 35932 35870
= 35933 1
+ 35930 35882
* 31748 31748
* 31748 35936
s 35937
+ 35932 35938
= 35939 1
* 608 35921
s 35941
+ 35930 35942
* 30804 35913
s 35944
+ 35932 35945
= 35946 1
+ 30255 608
* 35948 35921
s 35949
+ 31749 30804
* 35951 35913
s 35952
* 1 35913
s 35954
= 35953 35955
= 1 30895
= 30895 1
+ 396 183
* 35959 607
s 35960
+ 656 396
* 35962 614
s 35963
= 35964 1
+ 30254 608
s 35966
= 1 35951
+ 31749 1
+ 31748 1
s 35970
= 35969 35971
spec 11 30254 1919
spec 35972 608 35973
refl 35948
law 35975
subst 35968 35948 35967 35974 35976
= 35964 208
* 35962 1
+ 666 401
= 35979 35980
+ 658 5
* 35982 1
+ 32327 59
= 35983 35984
all 35985
spec 80 396 1919
spec 35986 183 35987
spec 35981 607 35988
refl 35961
law 35990
subst 35978 35960 35966 35989 35991
subst 35965 35967 35948 35977 35992
s 20487
= 30895 35994
+ 396 17
s 35996
= 1 35962
addS 396 17
law 35999
refl 35959
law 36001
subst 35998 35959 35997 36000 36002
= 658 208
+ 656 127
= 1 36005
refl 35996
law 36007
subst 36006 35996 142 1919 36008
refl 656
law 36010
subst 36004 142 35996 36009 36011
subst 33618 35997 35959 36003 36012
refl 30866
law 36014
subst 35995 656 35959 36013 36015
subst 35958 35961 35948 35993 36016
subst 35957 30866 35948 36017 36015
refl 35950
law 36019
subst 35956 35948 30866 36018 36020
+ 35930 35941
s 36022
+ 35932 35944
s 36024
= 36025 208
= 1 35952
* 35951 1
* 31749 1
* 30804 1
+ 36029 36030
= 36028 36031
+ 2448 5
* 36033 1
* 2448 1
+ 36035 59
= 36034 36036
all 36037
spec 80 30255 1919
spec 36038 608 36039
spec 36032 35921 36040
refl 35949
law 36042
subst 36027 35949 36022 36041 36043
refl 36023
law 36045
subst 36026 36022 35949 36044 36046
addS 35930 35941
law 36048
subst 35947 36023 35950 36047 36049
subst 35947 35950 35926 36021 36050
+ 35932 208
= 35939 36052
= 1 35944
= 35944 1
* 183 13005
* 607 35920
* 36056 36057
* 614 35912
* 1 36059
= 36060 35937
* 396 35911
= 1 36062
= 36062 1
* 396 23536
* 396 17
* 656 36066
= 36067 666
refl 36065
law 36069
subst 36068 23536 607 1919 36070
+ 35627 21972
+ 21744 36072
+ 5 36073
= 1 36067
= 36067 1
+ 5 21744
* 17509 36077
* 19593 34029
= 36079 1
+ 36077 36072
+ 34029 1
+ 17 35346
= 36082 36083
spec 20265 21744 20266
spec 36084 36072 36085
* 51 36077
* 127 36077
+ 36087 36088
* 51 34029
* 142 34029
+ 36090 36091
= 36092 1
+ 36077 36088
+ 34029 36091
= 36095 36082
= 36091 1
+ 21972 35627
+ 1 1406
= 35318 36099
spec 15 21972 1919
spec 36100 35627 36101
* 127 21744
+ 163 36103
* 142 1408
+ 161 36105
= 36106 1
+ 21972 36103
+ 1406 36105
= 36109 35318
= 36105 1
* 5 444
* 17 1677
= 36113 70
refl 36112
law 36115
subst 36114 444 1408 22362 36116
* 21972 17
spec 22263 17 22269
* 163 17
* 161 127
= 36121 1053
refl 36120
law 36123
subst 36122 163 21972 22276 36124
= 1 36121
spec 22282 17 22288
subst 36126 36120 36103 36127 36124
subst 36111 36120 36118 36125 36128
subst 36111 36118 36112 36119 36129
subst 36111 36112 35627 36117 36130
refl 36108
law 36132
subst 36110 36103 35627 36131 36133
+ 1 36105
= 36106 36135
refl 36104
law 36137
subst 36136 163 21972 22276 36138
subst 36107 36108 36098 36134 36139
* 142 25
+ 161 1370
= 36141 36142
* 321 8
+ 1256 1258
= 36144 36145
all 36146
spec 74 127 1919
spec 36147 5 36148
spec 36143 21744 36149
subst 36097 36104 36098 36140 36150
subst 36097 36098 36072 36102 36151
refl 36094
law 36153
subst 36096 36088 36072 36152 36154
+ 1 36091
= 36092 36156
= 36090 1
* 51 21744
+ 287 36159
+ 13926 34772
= 36161 1
+ 5 36159
+ 17 34772
= 36164 25
spec 56 21744 1919
refl 36163
law 36167
subst 36165 36159 21744 36166 36168
+ 1 34772
= 36161 36170
refl 36160
law 36172
subst 36171 287 5 13932 36173
subst 36162 36163 36077 36169 36174
spec 34792 21744 34793
subst 36158 36160 36077 36175 36176
refl 36089
law 36178
subst 36157 36087 36077 36177 36179
subst 36093 36094 36081 36155 36180
spec 34886 36077 34887
subst 36080 36089 36081 36181 36182
subst 36080 36081 36074 36086 36183
* 17509 23536
* 19593 36066
= 36186 34884
= 36066 1
* 18594 5
* 17509 17
= 36190 1
+ 287 69
+ 13926 444
= 36193 1
+ 5 69
+ 17 444
= 36196 25
refl 36195
law 36198
subst 36197 69 21744 21747 36199
= 36193 35652
refl 36192
law 36202
subst 36201 287 5 13932 36203
subst 36194 36195 36077 36200 36204
= 34866 34869
spec 10465 17 10466
spec 36206 5 36207
subst 36191 36192 36077 36205 36208
= 36066 13944
refl 23536
law 36211
subst 36210 183 18594 28691 36212
subst 36188 36189 36077 36209 36213
refl 36185
law 36215
subst 36187 23536 36077 36214 36216
* 1 36066
= 36067 36218
subst 36219 396 17509 34376 36070
subst 36076 36185 36078 36217 36220
subst 36076 36078 36074 36184 36221
subst 36075 36065 36074 36222 36070
+ 5 21972
* 18594 36224
+ 17 1406
* 17509 36226
= 36227 1
+ 21744 35627
+ 36224 36229
+ 1408 35722
+ 36226 36231
= 36232 1
+ 21972 36229
+ 5 36234
+ 1406 36231
+ 17 36236
= 36237 25
= 36236 1
+ 21744 36098
+ 1406 35722
+ 1408 36241
= 36242 35346
refl 36240
law 36244
subst 36243 36098 36072 36102 36245
+ 1406 35346
+ 1408 35318
= 36247 36248
+ 892 8
+ 5 26318
= 36250 36251
all 36252
spec 34 21972 1919
spec 36253 21744 36254
spec 36249 35627 36255
subst 36239 36240 36073 36246 36256
refl 36235
law 36258
subst 36238 36234 36073 36257 36259
+ 36226 1
+ 17 35318
= 36261 36262
spec 20265 21972 20266
spec 36263 36229 36264
subst 36233 36235 36074 36260 36265
* 51 36224
* 17 36224
+ 36267 36268
* 51 36226
* 127 36226
+ 36270 36271
= 36272 1
+ 36224 36268
+ 36226 36271
= 36275 36261
= 36271 1
+ 69 35758
* 127 1406
+ 444 36279
= 36280 1
+ 21744 35758
+ 1408 36279
= 36283 35346
= 36279 1
* 21744 127
spec 24379 127 24380
* 444 142
= 36288 22273
refl 35768
law 36290
subst 36289 69 21744 21747 36291
= 1 36288
spec 24389 127 24390
subst 36293 35768 35758 36294 36291
subst 36285 35768 36286 36292 36295
subst 36285 36286 35627 36287 36296
refl 36282
law 36298
subst 36284 35758 35627 36297 36299
+ 1 36279
= 36280 36301
refl 36278
law 36303
subst 36302 69 21744 21747 36304
subst 36281 36282 36229 36300 36305
* 127 25
+ 444 358
= 36307 36308
spec 26262 5 26263
spec 36309 21972 36310
subst 36277 36278 36229 36306 36311
refl 36274
law 36313
subst 36276 36268 36229 36312 36314
+ 1 36271
= 36272 36316
= 36270 1
+ 287 35436
* 51 1406
+ 13926 36320
= 36321 1
+ 5 35436
+ 17 36320
= 36324 25
spec 56 21972 1919
refl 36323
law 36327
subst 36325 35436 21972 36326 36328
+ 1 36320
= 36321 36330
refl 36319
law 36332
subst 36331 287 5 13932 36333
subst 36322 36323 36224 36329 36334
spec 34792 21972 34793
subst 36318 36319 36224 36335 36336
refl 36269
law 36338
subst 36317 36267 36224 36337 36339
subst 36273 36274 36230 36315 36340
spec 36206 36224 36207
subst 36228 36269 36230 36341 36342
subst 36228 36230 36074 36266 36343
* 18594 13005
* 17509 35911
= 36346 34866
= 35911 1
* 17509 5
* 19593 17
= 36350 1
+ 287 163
+ 13926 161
= 36353 1
+ 5 163
+ 17 161
= 36356 25
refl 36355
law 36358
subst 36357 163 21972 22276 36359
+ 1 161
= 36353 36361
refl 36352
law 36363
subst 36362 287 5 13932 36364
subst 36354 36355 36224 36360 36365
spec 34886 5 34887
subst 36351 36352 36224 36366 36367
= 35911 13944
refl 13005
law 36370
subst 36369 396 17509 34376 36371
subst 36348 36349 36224 36368 36372
refl 36345
law 36374
subst 36347 13005 36224 36373 36375
* 1 35911
= 36062 36377
refl 36056
law 36379
subst 36378 183 18594 28691 36380
subst 36064 36345 36225 36376 36381
subst 36064 36225 36074 36344 36382
subst 36064 36074 36065 36223 36383
subst 36064 36065 30254 36071 36384
subst 36063 36056 30254 36385 36380
* 31748 1
= 36387 35937
= 1 36059
= 36059 1
* 607 396
* 36391 30254
* 614 656
* 36393 31748
* 1 31748
= 36394 36395
spec 24256 396 24257
refl 36392
law 36398
subst 36396 36391 30254 36397 36399
= 1 36394
* 36393 1
* 614 666
= 36402 36403
spec 24282 396 24283
spec 36404 30254 36405
subst 36401 36392 36057 36406 36399
subst 36390 36392 35880 36400 36407
refl 36057
law 36409
subst 36389 36057 35880 36408 36410
refl 35881
law 36412
subst 36388 35880 36057 36411 36413
subst 36061 30254 36056 36386 36414
* 35911 1
* 30804 36416
* 36062 7298
= 36417 36418
* 30850 59
* 663 2393
= 36420 36421
all 36422
* 29285 59
* 1026 70
= 36424 36425
all 36426
all 36427
spec 450 183 1919
spec 36428 607 36429
spec 36423 13005 36430
spec 36419 35920 36431
subst 36055 36058 35881 36415 36432
refl 35941
law 36434
subst 36054 35941 35881 36433 36435
refl 35935
law 36437
subst 36053 35881 35941 36436 36438
subst 35940 35943 35926 36051 36439
+ 35932 1
= 35933 36441
refl 35931
law 36443
subst 36442 35879 35882 1919 36444
subst 35934 35935 35926 36440 36445
+ 35913 1
* 31749 36447
+ 35932 36029
= 36448 36449
* 2448 8
+ 35902 36035
= 36451 36452
all 36453
spec 74 30255 1919
spec 36454 35921 36455
spec 36450 1 36456
subst 35929 35931 35926 36446 36457
mp 35927 35928 36458
intro 36459
mp 35919 35923 36460
intro 36461
mp 35910 1919 36462
intro 36463
gen 36464
mp 35885 35901 36465
intro 36466
dne 36467
mp 35878 1919 36468
intro 36469
gen 36470
mp 35826 35869 36471
intro 36472
dne 36473
mp 35823 1919 36474
intro 36475
gen 36476
mp 473 1919 36477
intro 36478
dne 36479
intro 36480
intro 36481
intro 36482
intro 36483
gen 36484
gen 36485
gen 36486
gen 36487
mp 496 35813 36488
intro 36489
* 1677 69
= 36491 1
* 127 83
* 127 69
* 142 36494
= 36495 1
* 127 34318
* 161 163
= 1 36498
spec 22282 70 22288
refl 446
law 36501
subst 36499 446 36497 36500 36502
= 36495 1370
= 36494 1
* 17 163
= 1 36506
= 36506 1
= 36506 70
refl 34318
law 36510
subst 36509 70 13944 21865 36511
subst 36508 35756 35623 35777 36512
subst 36507 34318 35623 36513 36511
* 17 64
= 36103 1
* 1 69
= 36112 59
refl 36517
law 36519
subst 36518 69 21744 21747 36520
* 13944 5
spec 22399 5 22400
* 70 5
= 36120 13944
refl 36524
law 36526
subst 36525 70 13944 21865 36527
= 1 36120
spec 22266 5 22410
subst 36529 36524 36515 36530 36527
subst 36516 36524 36522 36528 36531
subst 36516 36522 36517 36523 36532
subst 36516 36517 35623 36521 36533
= 36494 358
refl 83
law 36536
subst 36535 59 64 21660 36537
subst 36505 36515 35623 36534 36538
subst 36505 35623 34318 36514 36539
refl 36493
law 36541
subst 36504 83 34318 36540 36542
subst 36496 36497 446 36503 36543
spec 34708 59 34709
subst 36492 36493 446 36544 36545
gen 36546
gen 36547
gen 36548
gen 36549
mp 451 36490 36550
intro 36551
* 17 5600
s 36553
= 23539 36554
imp 36555 89
all 36556
imp 36557 89
s 59
* 6 36559
= 36560 437
spec 36556 36559 1919
s 64
* 208 36563
* 1 7437
s 36565
= 36564 36566
* 6 5
s 36568
* 30489 36569
= 36570 1
+ 7437 36565
+ 7437 36572
+ 7437 36573
+ 1 36574
+ 1 36575
+ 1 36576
+ 51 36577
+ 51 36578
* 208 208
* 208 36580
s 36581
* 6 6
* 6 36583
s 36584
= 1 36585
= 36585 1
+ 36578 51
+ 435 436
+ 435 36589
+ 435 36590
+ 5 36591
+ 5 36592
+ 5 36593
+ 51 36594
+ 36595 51
= 36596 1
+ 36577 51
+ 51 36598
+ 36594 51
+ 51 36600
= 36601 246
= 36600 1
+ 51 36576
+ 1 36604
spec 34822 36576 34824
+ 36576 51
+ 1 36607
+ 36593 51
+ 5 36609
= 36610 8
= 36609 1
+ 51 36575
+ 1 36613
spec 34822 36575 34824
+ 36575 51
+ 1 36616
+ 36592 51
+ 5 36618
= 36619 8
= 36618 1
+ 51 36574
+ 1 36622
spec 34822 36574 34824
+ 36574 51
+ 1 36625
+ 36591 51
+ 5 36627
= 36628 8
= 36627 1
+ 51 36573
+ 7437 36631
+ 435 246
+ 435 1
+ 51 36634
= 36633 36635
+ 5600 8
+ 5600 1
+ 5 36638
= 36637 36639
all 36640
spec 34 7437 1919
spec 36641 51 36642
spec 36636 36573 36643
+ 36573 51
+ 7437 36645
+ 36590 51
+ 435 36647
= 36648 36634
= 36647 1
+ 51 36572
+ 7437 36651
spec 36636 36572 36643
+ 36572 51
+ 7437 36654
+ 36589 51
+ 435 36656
= 36657 36634
= 36656 1
+ 51 36565
+ 7437 36660
spec 36636 36565 36643
+ 36565 51
+ 7437 36663
+ 436 51
+ 435 36665
= 36666 36634
+ 436 1
+ 1 436
= 36668 36669
spec 15 36565 1919
spec 36670 51 36671
refl 36664
law 36673
subst 36667 36663 36660 36672 36674
+ 36589 1
+ 435 36668
= 36676 36677
+ 5600 5
+ 36679 1
= 36680 36637
all 36681
spec 23 7437 1919
spec 36682 36565 36683
spec 36678 51 36684
subst 36659 36664 36661 36675 36685
subst 36659 36661 36651 36662 36686
refl 36655
law 36688
subst 36658 36654 36651 36687 36689
+ 36590 1
+ 435 36676
= 36691 36692
spec 36682 36572 36683
spec 36693 51 36694
subst 36650 36655 36652 36690 36695
subst 36650 36652 36631 36653 36696
refl 36646
law 36698
subst 36649 36645 36631 36697 36699
+ 36591 1
+ 435 36691
= 36701 36702
spec 36682 36573 36683
spec 36703 51 36704
subst 36630 36646 36632 36700 36705
subst 36630 36632 36622 36644 36706
refl 36626
law 36708
subst 36629 36625 36622 36707 36709
+ 36592 1
+ 5 36701
= 36711 36712
spec 22 36574 33417
spec 36713 51 36714
subst 36621 36626 36623 36710 36715
subst 36621 36623 36613 36624 36716
refl 36617
law 36718
subst 36620 36616 36613 36717 36719
+ 36593 1
+ 5 36711
= 36721 36722
spec 22 36575 33417
spec 36723 51 36724
subst 36612 36617 36614 36720 36725
subst 36612 36614 36604 36615 36726
refl 36608
law 36728
subst 36611 36607 36604 36727 36729
+ 36594 1
+ 5 36721
= 36731 36732
spec 22 36576 33417
spec 36733 51 36734
subst 36603 36608 36605 36730 36735
subst 36603 36605 36578 36606 36736
refl 36599
law 36738
subst 36602 36598 36578 36737 36739
+ 36595 1
+ 51 36731
= 36741 36742
spec 3877 36577 3878
spec 36743 51 36744
subst 36597 36599 36579 36740 36745
s 36578
= 1 36596
+ 36578 0
s 36749
+ 36595 0
s 36751
= 36752 208
add0 36578
law 36754
refl 36750
law 36756
subst 36753 36749 36578 36755 36757
addS 36578 0
law 36759
subst 36597 36750 36747 36758 36760
refl 36588
law 36762
subst 36748 36588 36747 36761 36763
= 36585 208
= 36584 1
+ 1 7437
+ 1 36767
+ 51 36768
* 246 36769
+ 5 435
+ 5 36771
+ 51 36772
* 3873 36773
= 36774 1
+ 1 36573
+ 36769 36776
+ 5 36590
+ 36773 36778
= 36779 1
+ 36768 36776
+ 51 36781
+ 36772 36778
+ 51 36783
= 36784 246
= 36783 1
+ 36767 36776
+ 1 36787
+ 36771 36778
+ 5 36789
= 36790 8
= 36789 1
+ 7437 36776
+ 1 36793
+ 435 36778
+ 5 36795
= 36796 8
+ 435 8
+ 5 36634
= 36798 36799
spec 36641 1 36642
spec 36800 36573 36801
refl 36794
law 36803
subst 36797 36793 36575 36802 36804
+ 36771 1
= 36806 36799
spec 22 7437 33417
spec 36807 36776 36808
subst 36792 36794 36576 36805 36809
refl 36788
law 36811
subst 36791 36787 36576 36810 36812
+ 36772 1
+ 5 36806
= 36814 36815
spec 22 36767 33417
spec 36816 36776 36817
subst 36786 36788 36577 36813 36818
refl 36782
law 36820
subst 36785 36781 36577 36819 36821
+ 36773 1
+ 51 36814
= 36823 36824
spec 3877 36768 3878
spec 36825 36776 36826
subst 36780 36782 36578 36822 36827
* 51 36769
* 1 36769
+ 36829 36830
* 51 36773
* 5 36773
+ 36832 36833
= 36834 1
+ 36769 36830
+ 36773 36833
= 36837 36823
= 36833 1
* 1 36768
+ 52 36840
* 5 36772
+ 13954 36842
= 36843 1
+ 1 36840
+ 5 36842
= 36846 8
= 36842 1
* 1 36767
+ 7437 36849
* 5 36771
+ 435 36851
= 36852 36634
* 5 8
+ 435 59
= 36854 36855
spec 73 1 33509
spec 36856 7437 36857
refl 36850
law 36859
subst 36853 36849 36572 36858 36860
spec 36856 36767 36857
subst 36848 36850 36573 36861 36862
refl 36845
law 36864
subst 36847 36840 36573 36863 36865
+ 1 36842
= 36843 36867
refl 36841
law 36869
subst 36868 52 1 33517 36870
subst 36844 36845 36776 36866 36871
spec 33524 36768 33525
subst 36839 36841 36776 36872 36873
refl 36836
law 36875
subst 36838 36830 36776 36874 36876
+ 1 36833
= 36834 36878
= 36832 1
* 51 36768
+ 14227 36881
* 51 36772
+ 14227 36883
= 36884 1
+ 51 36881
+ 51 36883
= 36887 246
= 36883 1
* 51 36767
+ 55 36890
* 51 36771
+ 287 36892
= 36893 1
+ 1 36890
+ 5 36892
= 36896 8
= 36892 1
* 51 7437
+ 55 36899
* 51 435
+ 287 36901
= 36902 1
+ 1 36899
+ 5 36901
= 36905 8
spec 56 7437 1919
refl 36904
law 36908
subst 36906 36899 7437 36907 36909
+ 1 36901
= 36902 36911
refl 36900
law 36913
subst 36912 55 1 33958 36914
subst 36903 36904 36767 36910 36915
spec 13258 1 13259
spec 13257 7437 36917
subst 36898 36900 36767 36916 36918
refl 36895
law 36920
subst 36897 36890 36767 36919 36921
+ 1 36892
= 36893 36923
refl 36891
law 36925
subst 36924 55 1 33958 36926
subst 36894 36895 36768 36922 36927
spec 13257 36767 36917
subst 36889 36891 36768 36928 36929
refl 36886
law 36931
subst 36888 36881 36768 36930 36932
+ 1 36883
= 36884 36934
refl 36882
law 36936
subst 36935 14227 51 14232 36937
subst 36885 36886 36769 36933 36938
spec 16331 36768 16332
subst 36880 36882 36769 36939 36940
refl 36831
law 36942
subst 36879 36829 36769 36941 36943
subst 36835 36836 36777 36877 36944
spec 10465 1 10466
spec 10464 36769 36946
subst 36775 36831 36777 36945 36947
subst 36775 36777 36578 36828 36948
* 246 36580
* 3873 36583
= 36951 10462
= 36583 1
* 246 246
* 3873 3873
= 36955 1
+ 246 36767
spec 3876 36767 35856
* 1 246
+ 16329 36959
* 5 3873
+ 20329 36961
= 36962 1
+ 246 36959
+ 3873 36961
= 36965 3874
= 36961 1
+ 52 7437
+ 13954 435
+ 1 435
= 36969 36970
refl 36968
law 36972
subst 36971 52 1 33517 36973
spec 33524 1 33525
subst 36967 36968 36767 36974 36975
refl 36964
law 36977
subst 36966 36959 36767 36976 36978
+ 1 36961
= 36962 36980
= 20329 1
= 20338 1
+ 51 55
= 20341 246
refl 36984
law 36986
subst 36985 55 1 33958 36987
+ 1 287
= 20338 36989
refl 16330
law 36991
subst 36990 14227 51 14232 36992
subst 36983 36984 246 36988 36993
spec 16331 1 16332
subst 36982 16330 246 36994 36995
refl 36960
law 36997
subst 36981 16329 246 36996 36998
subst 36963 36964 36957 36979 36999
spec 10464 246 36946
subst 36956 36960 36957 37000 37001
subst 36956 36957 36769 36958 37002
* 246 208
* 3873 6
= 37005 10462
refl 37004
law 37007
subst 37006 208 246 21561 37008
* 1 6
= 36583 37010
refl 36580
law 37012
subst 37011 208 246 21561 37013
subst 36953 37004 36954 37009 37014
subst 36953 36954 36769 37003 37015
refl 36950
law 37017
subst 36952 36580 36769 37016 37018
* 1 36583
= 36584 37020
refl 36581
law 37022
subst 37021 208 246 21561 37023
subst 36766 36950 36770 37019 37024
subst 36766 36770 36578 36949 37025
refl 36582
law 37027
subst 36765 36581 36578 37026 37028
subst 36587 36747 36588 36764 37029
subst 36587 36588 36579 36746 37030
subst 36586 36582 36579 37031 37028
+ 51 36767
* 3871 37033
+ 51 3873
+ 51 36771
* 37035 37036
= 37037 1
+ 1 36776
+ 51 37039
+ 37033 37040
+ 5 36778
+ 51 37042
+ 37036 37043
= 37044 1
+ 36767 37040
+ 51 37046
+ 36771 37043
+ 51 37048
= 37049 246
= 37048 1
+ 7437 37040
+ 1 37052
+ 435 37043
+ 5 37054
= 37055 8
= 37054 1
+ 7437 37039
+ 51 37058
+ 435 37042
+ 51 37060
= 37061 246
= 37060 1
spec 36800 36776 36801
subst 37063 36794 36576 36805 37064
refl 37059
law 37066
subst 37062 37058 36576 37065 37067
spec 36636 37039 36643
subst 37057 37059 36604 37068 37069
refl 37053
law 37071
subst 37056 37052 36604 37070 37072
spec 36807 37040 36808
subst 37051 37053 36605 37073 37074
subst 37051 36605 36578 36606 37075
refl 37047
law 37077
subst 37050 37046 36578 37076 37078
+ 37036 1
+ 51 36806
= 37080 37081
spec 3877 36767 3878
spec 37082 37040 37083
subst 37045 37047 36579 37079 37084
* 51 37033
* 246 37033
+ 37086 37087
* 51 37036
* 3873 37036
+ 37089 37090
= 37091 1
+ 37033 37087
+ 37036 37090
= 37094 37080
= 37090 1
+ 1 36572
+ 37033 37097
+ 5 36589
+ 37036 37099
= 37100 1
+ 36767 37097
+ 51 37102
+ 36771 37099
+ 51 37104
= 37105 246
= 37104 1
+ 7437 37097
+ 1 37108
+ 435 37099
+ 5 37110
= 37111 8
spec 36800 36572 36801
refl 37109
law 37114
subst 37112 37108 36776 37113 37115
spec 36807 37097 36808
subst 37107 37109 37039 37116 37117
refl 37103
law 37119
subst 37106 37102 37039 37118 37120
spec 37082 37097 37083
subst 37101 37103 37040 37121 37122
* 1 37033
+ 37086 37124
* 5 37036
+ 37089 37126
= 37127 1
+ 37033 37124
+ 37036 37126
= 37130 37080
= 37126 1
+ 52 36849
+ 13954 36851
= 37134 1
+ 1 36849
+ 5 36851
= 37137 8
refl 37136
law 37139
subst 37138 36849 36572 36858 37140
+ 1 36851
= 37134 37142
refl 37133
law 37144
subst 37143 52 1 33517 37145
subst 37135 37136 37097 37141 37146
spec 33524 36767 33525
subst 37132 37133 37097 37147 37148
refl 37129
law 37150
subst 37131 37124 37097 37149 37151
+ 1 37126
= 37127 37153
= 37089 1
+ 14227 36890
+ 14227 36892
= 37157 1
+ 51 36890
+ 51 36892
= 37160 246
refl 37159
law 37162
subst 37161 36890 36767 36919 37163
= 37157 36923
refl 37156
law 37166
subst 37165 14227 51 14232 37167
subst 37158 37159 37033 37164 37168
spec 16331 36767 16332
subst 37155 37156 37033 37169 37170
refl 37125
law 37172
subst 37154 37086 37033 37171 37173
subst 37128 37129 37098 37152 37174
spec 10464 37033 36946
subst 37096 37125 37098 37175 37176
subst 37096 37098 37040 37123 37177
refl 37093
law 37179
subst 37095 37087 37040 37178 37180
+ 1 37090
= 37091 37182
refl 37088
law 37184
subst 37183 37086 37033 37171 37185
subst 37092 37093 37041 37181 37186
* 37035 1
+ 55 10462
= 37188 37189
spec 10465 246 10466
spec 37190 37033 37191
subst 37038 37088 37041 37187 37192
subst 37038 37041 36579 37085 37193
* 208 1
s 37195
* 3871 37196
* 37035 36569
= 37198 37188
= 36569 1
+ 36767 51
+ 36771 51
= 37202 1
+ 51 7437
+ 1 37204
spec 34822 7437 34824
+ 7437 51
+ 1 37207
+ 435 51
+ 5 37209
= 37210 8
= 36634 36970
spec 15 7437 1919
spec 37212 51 37213
refl 37208
law 37215
subst 37211 37207 37204 37214 37216
spec 36807 51 36808
subst 37203 37208 37205 37217 37218
subst 37203 37205 37033 37206 37219
s 36767
= 1 37202
+ 36767 0
s 37223
+ 36771 0
s 37225
= 37226 208
add0 36767
law 37228
refl 37224
law 37230
subst 37227 37223 36767 37229 37231
addS 36767 0
law 37233
subst 37203 37224 37221 37232 37234
refl 37201
law 37236
subst 37222 37201 37221 37235 37237
= 36569 208
= 36568 1
* 246 1
* 3873 5
= 37242 1
+ 55 7437
+ 287 435
= 37245 36970
refl 37244
law 37247
subst 37246 55 1 33958 37248
spec 10464 1 36946
subst 37243 37244 36767 37249 37250
= 36568 64
refl 37195
law 37253
subst 37252 208 246 21561 37254
subst 37240 37241 36767 37251 37255
refl 37196
law 37257
subst 37239 37195 36767 37256 37258
subst 37200 37221 37201 37238 37259
subst 37200 37201 37033 37220 37260
refl 37197
law 37262
subst 37199 37196 37033 37261 37263
* 1 36569
= 36570 37265
s 208
= 30489 1
+ 246 51
+ 3873 51
= 37270 1
+ 51 20173
+ 51 20221
= 37273 246
refl 37272
law 37275
subst 37274 20173 246 21545 37276
spec 3876 51 35856
subst 37271 37272 3871 37277 37278
s 246
= 1 37270
+ 246 0
s 37282
+ 3873 0
s 37284
= 37285 208
add0 246
law 37287
refl 37283
law 37289
subst 37286 37282 246 37288 37290
addS 246 0
law 37292
subst 37271 37283 37280 37291 37293
refl 37269
law 37295
subst 37281 37269 37280 37294 37296
= 30489 208
refl 37267
law 37299
subst 37298 208 246 21561 37300
subst 37268 37280 37269 37297 37301
subst 37268 37269 3871 37279 37302
* 37267 37196
refl 37304
law 37305
subst 37266 37267 3871 37303 37306
subst 36571 37197 37034 37264 37307
subst 36571 37034 36579 37194 37308
subst 36571 36579 36582 37032 37309
subst 36567 208 5 24633 37310
mp 36561 36562 37311
intro 37312
mp 36558 1919 37313
intro 37314
gen 37315
mp 211 24626 37316
intro 37317
dne 37318
intro 37319
gen 37320
mp 443 36552 37321
intro 37322
imp 423 89
all 37324
= 32129 17
imp 37326 89
all 37327
imp 37328 89
imp 37329 89
imp 711 37330
imp 37331 89
imp 37332 89
all 37333
imp 37334 89
* 208 5
spec 413 37336 1919
spec 37335 17 37337
imp 719 89
all 37339
imp 37340 89
spec 37339 1 1919
imp 32136 719
* 476 1
+ 37344 5
= 37345 607
imp 37346 89
all 37347
imp 37348 89
imp 37349 89
imp 30004 37350
imp 37351 89
imp 37352 30013
all 37353
= 416 614
imp 37355 89
all 37356
imp 37357 89
imp 37358 89
imp 311 37359
imp 37360 89
= 614 313
imp 37362 89
all 37363
imp 37364 89
imp 37365 89
imp 311 37366
imp 37367 89
imp 37361 37368
all 37369
all 37370
spec 427 127 1919
spec 37371 17 37372
spec 37354 5 37373
spec 37343 1 37374
mp 423 37375 1919
mp 320 37342 37376
intro 37377
mp 37341 1919 37378
intro 37379
gen 37380
mp 37325 37338 37381
intro 37382
dne 37383
gen 37384
gen 37385
gen 37386
mp 434 37323 37387
intro 37388
mp 422 1919 32275
intro 37390
dne 37391
mp 311 1919 37392
mp 420 1919 1919
intro 37394
intro 37395
mp 422 1919 37396
intro 37397
dne 37398
spec 559 1 1919
= 1 32288
subst 37401 416 142 1919 32296
subst 21146 416 313 32297 37402
mp 314 37400 37403
intro 37404
mp 561 1919 37405
intro 37406
gen 37407
mp 419 37399 37408
intro 37409
dne 37410
mp 317 37393 37411
intro 37412
intro 37413
gen 37414
gen 37415
gen 37416
gen 37417
mp 428 37389 37418
intro 37419
= 402 183
imp 37421 89
all 37422
imp 37423 89
imp 37424 89
imp 400 37425
imp 37426 89
imp 37427 89
all 37428
imp 37429 89
imp 412 37430
all 37431
= 24638 0
imp 37433 89
all 37434
imp 37435 89
imp 37436 89
imp 24637 37437
imp 37438 89
imp 37439 89
all 37440
imp 37441 89
ind 412
+ 58 0
= 37444 0
imp 37445 89
all 37446
imp 37447 89
imp 37448 89
imp 268 37449
imp 37450 89
spec 37440 0 1919
mp 268 1919 35828
* 208 0
+ 37454 0
= 37455 0
spec 37446 0 1919
* 6 0
+ 37458 0
= 37459 1
mul0 208
law 37461
add0 37454
law 37463
subst 37460 37454 0 37462 37464
mp 37456 37457 37465
intro 37466
mp 37448 37453 37467
intro 37468
mp 37451 37452 37469
intro 37470
mp 37442 37443 37471
+ 666 5
= 37473 396
imp 37474 89
all 37475
imp 37476 89
imp 37477 89
imp 22614 37478
imp 37479 89
imp 37480 89
all 37481
imp 37482 89
mp 406 1919 1919
intro 37484
intro 37485
mp 408 1919 37486
intro 37487
dne 37488
+ 32327 5
= 37490 656
imp 37491 89
all 37492
imp 37493 89
imp 37494 89
imp 24664 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
= 6 396
imp 37501 89
= 30213 656
imp 37503 89
all 37504
imp 37505 89
+ 666 183
= 37507 396
imp 37508 89
all 37509
imp 37510 89
imp 37511 89
imp 37506 37512
imp 37513 89
spec 37498 6 1919
imp 20387 89
= 30218 5
imp 37517 89
all 37518
imp 37519 89
imp 37516 37520
imp 22630 37521
spec 225 6 1919
spec 37522 396 37523
mp 31491 37524 1919
mp 37502 37525 1919
mp 37506 1919 37526
+ 401 6
= 37528 183
spec 37509 1 1919
+ 663 183
= 37531 1
s 402
s 32318
= 37534 208
refl 37533
law 37536
subst 37535 402 17 1919 37537
addS 401 5
law 37539
subst 37532 37533 183 37538 37540
mp 37529 37530 37541
intro 37542
mp 37511 37527 37543
intro 37544
mp 37514 37515 37545
intro 37546
mp 37500 1919 37547
intro 37548
+ 666 0
= 37550 396
imp 37551 89
all 37552
imp 37553 89
imp 37554 89
imp 23459 37555
imp 37556 89
spec 37498 0 1919
spec 268 127 1919
mp 23459 1919 37559
* 396 208
+ 37561 0
= 37562 183
spec 37552 208 1919
+ 32736 0
= 37565 1
+ 401 396
= 32581 1
+ 64 1
+ 64 183
= 37569 37570
= 1 656
subst 20386 6 396 1919 20406
refl 396
law 37574
subst 37572 396 6 37573 37575
+ 58 6
refl 37577
law 37578
subst 37571 6 396 37576 37579
subst 37568 37528 183 37541 37580
mulS 396 1
law 37582
add0 37561
law 37584
subst 37566 37561 37567 37583 37585
subst 37566 37567 183 37581 37586
mp 37563 37564 37587
intro 37588
mp 37554 37560 37589
intro 37590
mp 37557 37558 37591
intro 37592
mp 37500 1919 37593
intro 37594
mp 37502 37549 37595
intro 37596
dne 37597
mp 37500 1919 37598
intro 37599
gen 37600
mp 405 37489 37601
intro 37602
dne 37603
intro 37604
mp 408 1919 32472
intro 37606
dne 37607
mp 400 37605 37608
mp 37483 1919 37609
intro 37610
gen 37611
mp 411 1919 37612
intro 37613
dne 37614
intro 37615
gen 37616
mp 37432 37472 37617
gen 37618
mp 414 37420 37619
intro 37620
= 8 396
imp 37622 89
all 37623
imp 37624 89
imp 37625 381
imp 250 37626
all 37627
imp 37628 385
imp 37629 89
imp 37630 89
imp 250 37631
imp 37632 89
imp 37633 89
all 37634
imp 37635 89
imp 393 37636
all 37637
imp 1440 381
imp 250 37639
all 37640
imp 37641 215
imp 37642 89
imp 37643 89
imp 250 37644
imp 37645 89
imp 37646 89
all 37647
imp 37648 89
ind 393
= 59 183
imp 37651 89
all 37652
imp 37653 89
imp 1440 37654
imp 250 37655
all 37656
imp 117 89
imp 37657 37658
imp 37659 89
imp 37660 89
imp 268 37661
imp 37662 89
spec 37647 208 1919
= 246 0
imp 37665 89
all 37666
imp 37667 89
spec 196 0 1919
spec 3857 1 3858
spec 3856 0 37670
mp 250 37671 1919
mp 1440 37672 1919
mp 37668 37669 37673
intro 37674
dne 37675
intro 37676
intro 37677
gen 37678
mp 37657 1919 37679
mp 117 37680 32111
intro 37681
mp 37660 37453 37682
intro 37683
mp 37663 37664 37684
intro 37685
mp 37649 37650 37686
= 8 656
imp 37688 89
all 37689
imp 37690 89
imp 37691 381
imp 250 37692
all 37693
imp 730 89
imp 37694 37695
imp 37696 89
imp 37697 89
imp 250 37698
imp 37699 89
imp 37700 89
all 37701
imp 37702 89
* 5 183
= 246 37704
imp 37705 89
all 37706
imp 37707 89
* 17 396
= 59 37709
imp 37710 89
all 37711
imp 37712 89
imp 37625 37713
imp 250 37714
all 37715
= 128 37704
imp 37717 89
all 37718
imp 37719 89
imp 37720 89
imp 37716 37721
imp 37722 89
imp 37723 89
imp 37708 37724
imp 37725 89
spec 37701 37010 1919
spec 262 6 27780
mp 250 37728 1919
spec 268 5 1919
mp 23831 37729 37730
mp 37708 1919 37731
imp 20386 89
spec 21764 183 21766
imp 459 511
imp 250 37735
spec 37736 1 1919
mp 250 37737 1919
spec 371 17 22615
spec 224 183 32833
mp 37625 37740 1919
mp 37733 37741 1919
mp 400 37739 37742
mp 377 37738 37743
mp 381 37734 37744
mp 37713 1919 37745
intro 37746
= 64 37704
spec 37711 5 1919
= 13944 37709
subst 18183 1 183 1919 23808
* 1 396
= 401 37752
spec 66 183 1919
spec 37753 5 37754
subst 37750 183 1 37751 37755
mp 37748 37749 37756
intro 37757
mp 37713 1919 37758
intro 37759
mp 37733 37747 37760
intro 37761
dne 37762
intro 37763
intro 37764
gen 37765
mp 37716 1919 37766
= 8 37704
imp 37768 89
all 37769
imp 37770 89
spec 31302 1 31303
spec 24924 37010 37772
mp 136 37773 1919
spec 275 1 1919
spec 274 6 37775
mp 23831 37776 37730
mp 37771 37774 37777
mp 37720 37767 37778
intro 37779
mp 37723 37732 37780
intro 37781
mp 37726 37727 37782
intro 37783
intro 37784
mp 136 1919 1919
intro 37786
intro 37787
mp 386 1919 37788
intro 37789
dne 37790
mp 136 37785 37791
intro 37792
mp 384 1919 1919
intro 37794
intro 37795
mp 386 1919 37796
intro 37797
dne 37798
mp 384 37793 37799
intro 37800
mp 387 1919 1919
intro 37802
intro 37803
mp 389 1919 37804
intro 37805
dne 37806
mp 387 37801 37807
intro 37808
mp 389 1919 31457
intro 37810
dne 37811
mp 250 37809 37812
intro 37813
mp 390 37814 1919
mp 37703 1919 37815
intro 37816
gen 37817
mp 392 1919 37818
intro 37819
dne 37820
intro 37821
gen 37822
mp 37638 37687 37823
gen 37824
mp 395 37621 37825
intro 37826
+ 20149 1
= 37828 20221
imp 37829 89
all 37830
imp 37831 89
= 25419 18
imp 37833 89
all 37834
imp 37835 89
imp 37836 24922
all 37837
spec 181 5 1919
spec 37838 1 37839
spec 179 51 37840
= 184 20221
imp 37842 89
all 37843
imp 37844 89
= 37828 183
imp 37846 89
all 37847
imp 37848 89
+ 20170 1
= 37850 396
imp 37851 89
all 37852
imp 37853 89
= 37850 5
imp 37855 89
all 37856
imp 37857 89
imp 22630 37858
imp 37854 37859
+ 19996 1
= 37861 17
imp 37862 89
all 37863
imp 37864 89
= 37861 5
imp 37866 89
all 37867
imp 37868 89
imp 123 37869
imp 37865 37870
all 37871
spec 140 20221 1919
spec 37872 6 37873
spec 37860 20173 37874
= 20221 6
imp 20150 37858
spec 125 20221 1919
spec 37877 6 37878
mp 37876 37879 20408
mp 37849 37875 37880
= 7 20221
imp 37882 89
all 37883
imp 37884 89
imp 201 22630
imp 23523 37886
spec 24781 208 24782
spec 37887 20173 37888
mp 188 37889 1919
= 208 20173
imp 21543 201
spec 125 208 1919
spec 37892 20173 37893
subst 21546 20173 246 21545 21559
subst 21543 246 20173 37895 21561
mp 37891 37894 37896
mp 37885 37890 37897
mp 37845 37881 37898
mp 37832 37841 37899
intro 37900
gen 37901
gen 37902
mp 373 37827 37903
intro 37904
= 1370 444
imp 37906 89
all 37907
imp 37908 89
* 127 64
= 37910 69
spec 37907 64 1919
* 142 21744
= 37913 1
* 358 5
* 1368 17
= 37916 13944
refl 37915
law 37918
subst 37917 358 17 1919 37919
= 1 37916
spec 22382 5 22383
subst 37921 37915 37910 37922 37919
subst 37914 37915 69 37920 37923
mp 37911 37912 37924
intro 37925
mp 37909 1919 37926
intro 37927
gen 37928
mp 361 1919 37929
intro 37930
dne 37931
intro 37932
gen 37933
gen 37934
gen 37935
mp 370 37905 37936
intro 37937
= 51 294
imp 37939 89
all 37940
imp 37941 89
imp 37942 89
imp 292 37943
imp 37944 89
= 51 313
imp 37946 89
all 37947
imp 37948 89
imp 37949 89
imp 311 37950
imp 37951 89
s 21973
+ 37953 1
= 37954 327
imp 37955 89
all 37956
imp 37957 89
+ 332 21973
= 51 37959
imp 37960 89
all 37961
imp 37962 89
imp 37963 89
imp 37958 37964
imp 37965 89
imp 37952 37966
imp 305 37967
all 37968
all 37969
imp 37945 89
imp 37970 37971
imp 37972 89
imp 37973 89
imp 37945 37974
imp 37975 89
imp 37976 89
all 37977
imp 37978 89
spec 354 51 1919
s 14227
= 286 37981
imp 37982 89
all 37983
imp 37984 89
* 1 37981
+ 37986 51
= 51 37987
imp 37988 89
all 37989
imp 37990 89
imp 37991 89
imp 37985 37992
imp 37993 89
* 183 51
s 37995
= 7 37996
imp 37997 89
all 37998
imp 37999 89
* 1 37996
+ 38001 5
= 51 38002
imp 38003 89
all 38004
imp 38005 89
imp 38006 89
imp 38000 38007
imp 38008 89
s 21972
+ 38010 1
* 325 51
s 38012
= 38011 38013
imp 38014 89
all 38015
imp 38016 89
* 1 38013
+ 38018 21972
= 51 38019
imp 38020 89
all 38021
imp 38022 89
imp 38023 89
imp 38017 38024
imp 38025 89
imp 38009 38026
imp 305 38027
all 38028
all 38029
imp 37994 89
imp 38030 38031
imp 38032 89
imp 38033 89
imp 37994 38034
imp 38035 89
spec 37977 51 1919
+ 285 0
= 38038 37981
spec 37983 0 1919
= 38038 1
= 1 37981
= 37981 1
= 37981 208
refl 37981
law 38045
subst 38044 14227 51 14232 38046
subst 38043 285 3865 3914 38047
subst 38042 37981 3865 38048 38046
= 38038 21547
refl 38038
law 38051
subst 38050 285 3865 3914 38052
subst 38041 3884 3865 3888 38053
subst 38041 3865 37981 38049 38054
mp 38039 38040 38055
intro 38056
mp 37985 1919 38057
* 0 37981
+ 38059 51
= 51 38060
spec 37989 0 1919
= 1 38060
= 38060 1
+ 0 51
spec 3 51 1919
= 38060 20173
= 38059 1
* 0 3865
spec 49 3865 1919
= 38059 48
refl 38059
law 38072
subst 38071 37981 3865 38048 38073
subst 38068 38069 0 38070 38074
refl 38060
law 38076
subst 38067 38059 0 38075 38077
subst 38064 38065 51 38066 38078
subst 38063 38060 51 38079 38077
mp 38061 38062 38080
intro 38081
mp 37991 38058 38082
intro 38083
mp 37994 1919 38084
mp 38030 1919 31542
mp 37994 38086 38084
intro 38087
mp 38033 38085 38088
intro 38089
mp 38036 38037 38090
intro 38091
mp 37979 37980 38092
intro 38093
gen 38094
mp 357 37938 38095
intro 38096
= 22963 17
imp 38098 89
all 38099
imp 38100 89
= 128 163
imp 38102 89
all 38103
imp 38104 89
= 143 161
imp 38106 89
all 38107
imp 38108 89
= 162 5
imp 38110 89
all 38111
imp 38112 89
imp 38113 730
imp 38109 38114
spec 31302 70 31303
spec 38115 5 38116
= 143 1368
imp 38118 89
all 38119
imp 38120 89
imp 250 38121
spec 275 17 1919
spec 38122 1 38123
mp 250 38124 23743
mp 38105 38117 38125
imp 25302 38113
spec 125 70 1919
spec 38127 5 38128
mp 277 38129 1919
mp 38101 38126 38130
intro 38131
= 163 358
subst 38133 1 0 1919 21867
subst 25302 23003 0 23019 38134
subst 1693 70 0 38135 25315
mp 1566 1919 38136
intro 38137
mp 207 38132 38138
mp 132 1919 38139
intro 38140
gen 38141
mp 279 1919 38142
intro 38143
dne 38144
intro 38145
intro 38146
gen 38147
gen 38148
mp 284 38097 38149
intro 38150
+ 13956 1
= 38152 69
imp 38153 89
all 38154
imp 38155 89
= 25 13956
imp 38157 89
all 38158
imp 38159 89
= 128 34218
imp 38161 89
all 38162
imp 38163 89
+ 34218 1
= 38165 5
imp 38166 89
all 38167
imp 38168 89
imp 38169 136
imp 38164 38170
spec 24925 13954 24926
spec 38171 59 38172
= 5 13954
spec 32836 13954 32837
= 1 13956
refl 13954
law 38177
subst 38176 13954 5 13962 38178
mp 38174 38175 38179
mp 38160 38173 38180
= 38165 163
imp 38182 89
all 38183
imp 38184 89
imp 250 38185
imp 22503 38186
= 162 1368
imp 38188 89
all 38189
imp 38190 89
imp 123 38191
imp 24981 38192
all 38193
= 23066 163
imp 38195 89
all 38196
imp 38197 89
imp 123 38198
imp 23507 38199
all 38200
all 38201
spec 172 5 1919
spec 38202 5 38203
spec 38194 51 38204
spec 38187 1 38205
mp 22499 38206 22525
mp 250 38207 1919
mp 38156 38181 38208
intro 38209
gen 38210
gen 38211
mp 276 38151 38212
intro 38213
gen 23837
mp 269 38214 38215
intro 38216
+ 14227 1
= 38218 69
imp 38219 89
all 38220
imp 38221 89
= 246 14227
imp 38223 89
all 38224
imp 38225 89
= 38218 5
imp 38227 89
all 38228
imp 38229 89
imp 38230 250
imp 38226 38231
spec 3857 14227 3858
spec 38232 59 38233
= 51 14227
= 51 1
imp 38236 250
spec 125 51 1919
spec 38237 14227 38238
= 1 14227
refl 14227
law 38241
subst 38240 14227 51 14232 38242
mp 38235 38239 38243
mp 38226 38234 38244
= 38218 163
imp 38246 89
all 38247
imp 38248 89
imp 250 38249
imp 588 38250
= 33024 1368
imp 38252 89
all 38253
imp 38254 89
imp 123 38255
imp 455 38256
all 38257
spec 33039 5 33040
spec 38258 51 38259
spec 38251 1 38260
mp 256 38261 1919
mp 250 38262 1919
mp 38222 38245 38263
intro 38264
intro 38265
gen 38266
gen 38267
mp 264 38217 38268
intro 38269
spec 213 1 1919
mp 207 38271 23811
intro 38272
gen 38273
mp 252 38270 38274
intro 38275
imp 132 89
= 236 235
= 235 22228
imp 38279 22680
imp 27345 38280
= 22228 236
imp 38282 1692
imp 24922 38283
all 38284
spec 241 5 1919
spec 38285 17 38286
spec 38281 1 38287
imp 37695 459
spec 221 17 1919
spec 38289 5 38290
mp 38277 38291 1919
mp 470 38288 38292
* 127 6
= 1 38294
refl 235
law 38296
subst 38295 235 236 1919 38297
mp 38278 38293 38298
subst 1567 5 17 38299 22194
mp 37 1919 38300
intro 38301
= 22228 235
imp 38303 29175
imp 147 38304
* 142 208
= 38306 236
imp 38307 23280
imp 25651 38308
all 38309
spec 241 17 1919
spec 38310 5 38311
spec 38305 1 38312
mp 132 38313 1919
mp 237 38314 1919
mp 37 1919 38315
intro 38316
mp 38277 38302 38317
intro 38318
dne 38319
intro 38320
gen 38321
gen 38322
gen 38323
mp 245 38276 38324
intro 38325
= 37010 0
= 142 143
= 1 25250
refl 23014
law 38330
subst 38329 23014 127 23016 38331
subst 38328 0 1 23809 38332
subst 25719 128 17 1919 38333
intro 38334
= 37569 0
= 34060 0
imp 38337 206
spec 233 64 1919
spec 38338 1 38339
+ 21744 5
= 38341 1
= 1 37704
mulS 1 5
law 38344
refl 37010
law 38346
subst 38343 37010 37569 38345 38347
subst 38342 37010 0 1919 38348
mp 38336 38340 38349
mp 206 38335 38350
intro 38351
+ 38294 37010
+ 38294 0
= 38353 38354
+ 1 37704
= 38356 21547
= 37704 0
imp 38357 38358
+ 1 37709
= 38360 13
= 37709 5
imp 38361 38362
all 38363
spec 46 37010 1919
spec 38364 0 38365
spec 38359 38294 38366
* 142 183
+ 38368 37704
= 38369 1
* 128 6
* 24986 183
= 38372 1
* 17 6
* 127 183
= 38375 1
+ 38368 0
= 1 38377
add0 38294
law 38379
refl 38354
law 38381
subst 38378 38354 38294 38380 38382
= 1 38368
refl 38294
law 38385
subst 38384 38294 38374 1919 38386
subst 38376 38294 38354 38383 38387
* 1 183
= 38372 38389
refl 38371
law 38391
subst 38390 128 17 1919 38392
subst 38373 38374 38354 38388 38393
+ 21972 127
+ 64 38395
+ 1 38396
= 1 38372
* 24787 3873
* 24746 18594
= 38400 1
+ 1 64
+ 38402 38395
+ 36077 1
+ 5 34060
= 38404 38405
spec 22 64 33417
spec 38406 38395 38407
* 1 3873
* 127 3873
+ 38409 38410
* 5 18594
* 142 18594
+ 38412 38413
= 38414 1
+ 38402 38410
+ 36077 38413
= 38417 38404
= 38413 1
+ 127 21972
spec 24245 21972 24246
+ 34218 163
+ 21810 161
= 38423 1
+ 127 163
+ 142 161
= 38426 143
refl 38425
law 38428
subst 38427 163 21972 22276 38429
= 38423 36361
spec 53 127 1919
refl 38422
law 38433
subst 38431 34218 127 38432 38434
subst 38424 38425 38420 38430 38435
* 142 246
+ 21810 1370
= 38437 38438
spec 36147 51 36148
spec 38439 5 38440
subst 38419 38422 38420 38436 38441
subst 38419 38420 38395 38421 38442
refl 38416
law 38444
subst 38418 38410 38395 38443 38445
+ 1 38413
= 38414 38447
= 38412 1
+ 52 64
+ 13954 21744
+ 1 21744
= 38451 38452
refl 38450
law 38454
subst 38453 52 1 33517 38455
spec 33524 5 33525
subst 38449 38450 38402 38456 38457
refl 38411
law 38459
subst 38448 38409 38402 38458 38460
subst 38415 38416 38403 38446 38461
* 24746 1
+ 59 1370
= 38463 38464
spec 79 127 33535
spec 38465 3873 38466
subst 38401 38411 38403 38462 38467
subst 38401 38403 38397 38408 38468
* 24787 6
* 24746 183
= 38471 38463
refl 38470
law 38473
subst 38472 6 3873 20404 38474
spec 24245 1 24246
subst 38390 128 24787 38476 38392
subst 38373 38470 38399 38475 38477
subst 38373 38399 38397 38469 38478
subst 38398 38371 38397 38479 38392
+ 38395 38402
+ 1406 142
+ 38482 36077
= 38483 1
+ 64 127
+ 1 38485
+ 21972 38486
+ 21744 142
+ 5 38488
+ 1406 38489
= 38490 1
+ 21972 38485
+ 1 38492
+ 1406 38488
+ 5 38494
= 38495 8
+ 1406 34060
+ 21744 35318
= 38497 38498
spec 36253 64 36254
spec 38499 127 38500
refl 38493
law 38502
subst 38496 38492 38396 38501 38503
spec 36253 1 36254
spec 35320 38485 38505
subst 38491 38493 38397 38504 38506
+ 127 38402
+ 21972 38508
+ 142 36077
+ 1406 38510
= 38511 35318
= 38510 1
+ 127 64
+ 1 38514
+ 142 21744
+ 5 38516
= 38517 8
spec 24245 64 24246
refl 38515
law 38520
subst 38518 38514 38485 38519 38521
spec 25388 64 33842
subst 38513 38515 38486 38522 38523
refl 38509
law 38525
subst 38512 38508 38486 38524 38526
+ 38482 1
+ 1406 143
= 38528 38529
+ 892 5
+ 38531 1
= 38532 36250
all 38533
spec 23 21972 1919
spec 38534 127 38535
spec 38530 38402 38536
subst 38484 38509 38487 38527 38537
subst 38484 38487 38397 38507 38538
+ 38395 37010
+ 38482 37704
= 38541 38528
= 37704 1
= 37704 59
subst 38544 6 3873 20404 38347
subst 38543 38409 38402 38458 38545
refl 38540
law 38547
subst 38542 37010 38402 38546 38548
= 38369 38356
= 38368 1
= 38368 1370
subst 38552 6 3873 20404 38386
subst 38551 38410 38395 38443 38553
refl 38353
law 38555
subst 38550 38294 38395 38554 38556
subst 38370 38540 38481 38549 38557
subst 38370 38481 38397 38539 38558
subst 38370 38397 38371 38480 38559
subst 38370 38371 38354 38394 38560
mp 38355 38367 38561
mp 38327 38352 38562
mp 29175 1919 38563
intro 38564
gen 38565
mp 131 1919 38566
intro 38567
dne 38568
intro 38569
intro 38570
gen 38571
gen 38572
gen 38573
mp 242 38326 38574
intro 38575
+ 5 208
= 38577 0
= 208 0
imp 38578 38579
imp 232 38580
all 38581
= 21547 0
imp 38583 23785
ind 232
mp 38584 38585 23801
= 9 0
nz 8
law 38588
s 18
= 38590 1
+ 17 6
= 1 38592
addS 5 1
law 38594
refl 38577
law 38596
subst 38593 38577 9 38595 38597
subst 38591 38577 0 1919 38598
mp 38587 38589 38599
intro 38600
dne 38601
intro 38602
intro 38603
gen 38604
mp 38582 38586 38605
gen 38606
mp 234 38576 38607
intro 38608
spec 24781 1 24782
spec 22632 5 38610
spec 30471 1 30472
mp 123 38612 1919
mp 202 38613 1919
mp 201 38611 38614
mp 219 38615 1919
mp 24857 24858 38616
intro 38617
dne 38618
intro 38619
intro 38620
gen 38621
gen 38622
mp 230 38609 38623
intro 38624
mp 207 38271 1919
= 657 127
imp 38627 89
all 38628
imp 38629 89
spec 38628 1 1919
+ 656 5
= 38632 1
= 1 148
refl 150
law 38635
subst 38634 150 17 1919 38636
subst 1547 17 150 38637 18401
= 38632 143
+ 51 24787
+ 127 208
+ 142 6
= 1 38642
= 38642 1
+ 142 3873
= 38645 1
+ 51 24986
= 38647 246
refl 28702
law 38649
subst 38648 128 24787 38476 38650
+ 142 246
+ 51 143
= 38652 38653
spec 33834 51 33835
spec 38654 1 38655
subst 38646 28702 38640 38651 38656
= 38642 143
refl 38641
law 38659
subst 38658 208 246 21561 38660
subst 38644 28701 38640 38657 38661
subst 38643 38641 38640 38662 38660
+ 17509 1
+ 19593 5
= 38665 1
+ 19593 1
= 38667 38653
spec 3877 127 3878
spec 38668 1 38669
subst 38666 28702 38640 38651 38670
= 38632 13
refl 760
law 38673
subst 38672 396 17509 34376 38674
subst 38633 38664 38640 38671 38675
subst 38633 38640 38641 38663 38676
subst 38639 208 5 24633 38677
subst 38633 150 17 38638 38678
mp 22623 38631 38679
intro 38680
mp 38630 1919 38681
intro 38682
gen 38683
mp 211 38626 38684
intro 38685
dne 38686
mp 22626 1919 38687
intro 38688
= 127 128
subst 38690 0 1 23809 25111
subst 23262 25 5 1919 38691
mp 37 1919 38692
intro 38693
dne 38694
mp 22626 1919 38695
intro 38696
mp 207 38689 38697
intro 38698
dne 38699
mp 22626 1919 38700
intro 38701
gen 38702
mp 122 1919 38703
intro 38704
dne 38705
intro 38706
intro 38707
gen 38708
gen 38709
mp 226 38625 38710
intro 38711
imp 201 89
= 8 183
imp 38714 89
all 38715
imp 38716 89
imp 38713 38717
all 38718
imp 221 38719
all 38720
imp 112 89
imp 38722 1440
all 38723
ind 221
mp 112 1919 23738
intro 38726
dne 38727
intro 38728
gen 38729
mp 38724 38725 38730
spec 190 1 1919
spec 189 17 38732
spec 38289 1 1919
imp 730 23487
spec 190 17 1919
spec 38735 1 38736
mp 136 38737 1919
subst 23463 208 5 24633 38738
mp 22626 1919 38739
intro 38740
mp 385 38734 38741
mp 377 38733 38742
subst 37691 208 5 24633 38743
mp 22534 1919 38744
intro 38745
gen 38746
mp 211 38626 38747
intro 38748
dne 38749
mp 38717 1919 38750
intro 38751
spec 112 6 1919
subst 37625 0 1 23809 38753
mp 38717 1919 38754
intro 38755
mp 207 38752 38756
intro 38757
dne 38758
intro 38759
gen 38760
intro 38761
gen 38762
mp 38721 38731 38763
mp 222 38712 38764
intro 38765
imp 38579 89
= 6 208
imp 38768 89
all 38769
imp 38770 89
imp 38767 38771
imp 213 38772
all 38773
imp 23785 89
= 0 208
imp 38776 89
all 38777
imp 38778 89
imp 38775 38779
ind 213
mp 23785 1919 16168
intro 38782
dne 38783
intro 38784
mp 38780 38781 38785
= 208 208
spec 38769 1 1919
mp 38787 38788 21563
intro 38789
intro 38790
intro 38791
gen 38792
mp 38774 38786 38793
mp 214 38766 38794
intro 38795
mp 201 38611 1919
spec 125 1 1919
spec 124 5 38798
subst 1567 5 1 1919 22194
mp 18183 38799 38800
mp 219 38797 38801
mp 24857 24858 38802
intro 38803
intro 38804
gen 38805
gen 38806
mp 205 38796 38807
intro 38808
nz 1
law 38810
= 38577 20388
+ 1 6
= 38813 21547
= 6 0
imp 38814 38815
+ 1 183
= 38817 13
= 183 5
imp 38818 38819
all 38820
spec 46 208 1919
spec 38821 0 38822
spec 38816 5 38823
= 38592 1
subst 35839 5 20388 25221 1919
+ 17 3873
= 38827 1
spec 20244 1 20250
subst 38828 3875 35836 35846 38829
= 38592 25
subst 38831 208 246 21561 38597
subst 38825 34821 35836 38830 38832
subst 38825 35836 7 35854 38833
subst 38825 7 20388 38826 38834
mp 38812 38824 38835
mp 38579 38811 38836
mp 89 1919 38837
intro 38838
gen 38839
mp 194 1919 38840
intro 38841
dne 38842
intro 38843
gen 38844
mp 197 38809 38845
intro 38846
spec 23521 1 1919
+ 396 5
= 38849 208
subst 1567 5 25 25084 22194
= 38849 1
+ 51 42
s 25
s 150
= 1 38855
= 38855 1
+ 42 51
+ 1506 51
= 38859 1
+ 1 18594
spec 34822 17 34824
+ 1 20149
+ 5 20170
= 38864 8
refl 38863
law 38866
subst 38865 20149 18594 28677 38867
= 24859 20246
spec 22 17 33417
spec 38869 51 38870
subst 38860 38863 38861 38868 38871
subst 38860 38861 38853 38862 38872
s 42
= 1 38859
+ 42 0
s 38876
+ 1506 0
s 38878
= 38879 208
add0 42
law 38881
refl 38877
law 38883
subst 38880 38876 42 38882 38884
addS 42 0
law 38886
subst 38860 38877 38874 38885 38887
refl 38858
law 38889
subst 38875 38858 38874 38888 38890
= 38855 208
refl 38854
law 38893
subst 38892 25 42 24790 38894
subst 38857 38874 38858 38891 38895
subst 38857 38858 38853 38873 38896
subst 38856 38854 38853 38897 38894
+ 17509 5
= 38899 1
+ 51 150
= 38901 246
refl 20243
law 38903
subst 38902 25 42 24790 38904
= 38664 28702
spec 3877 17 3878
spec 38906 1 38907
subst 38900 20243 38853 38905 38908
= 38849 13
refl 184
law 38911
subst 38910 183 18594 28691 38912
subst 38852 20324 38853 38909 38913
subst 38852 38853 38854 38898 38914
subst 38850 25 5 38851 38915
mp 185 38848 38916
intro 38917
mp 23523 1919 38918
intro 38919
gen 38920
mp 122 1919 38921
intro 38922
dne 38923
intro 38924
gen 38925
gen 38926
mp 191 38847 38927
intro 38928
spec 145 1 1919
+ 128 5
= 38931 18
= 25419 128
= 24986 127
imp 38933 38934
= 24998 8
= 24997 5
imp 38936 38937
all 38938
spec 40 128 1919
spec 38939 17 38940
spec 38935 5 38941
+ 24986 17
= 38943 1
+ 1 1506
+ 148 5
= 1 38946
= 38946 1
+ 1304 5
= 38949 1
+ 5 24787
spec 32 127 33700
+ 17 24986
= 38953 25
refl 20246
law 38955
subst 38954 128 24787 38476 38956
+ 17 143
= 24868 38958
spec 20265 127 20266
spec 38959 1 38960
subst 38950 20246 38951 38957 38961
subst 38950 38951 38945 38952 38962
= 38946 13
refl 174
law 38965
subst 38964 150 1506 27295 38966
subst 38948 24859 38945 38963 38967
subst 38947 174 38945 38968 38966
+ 24787 5
+ 24746 17
= 38971 1
+ 1 150
+ 5 148
= 38974 8
refl 38973
law 38976
subst 38975 150 1506 27295 38977
+ 24746 1
= 38979 25387
spec 22 127 33417
spec 38980 5 38981
subst 38972 38973 38945 38978 38982
= 38943 42
refl 38931
law 38985
subst 38984 128 24787 38476 38986
subst 38944 38970 38945 38983 38987
subst 38944 38945 174 38969 38988
subst 38944 174 18 1919 38989
mp 38932 38942 38990
mp 129 38930 38991
intro 38992
mp 147 1919 38993
intro 38994
gen 38995
mp 177 1919 38996
intro 38997
dne 38998
intro 38999
gen 39000
gen 39001
gen 39002
mp 182 38929 39003
intro 39004
+ 1133 1
= 39006 161
imp 39007 89
all 39008
imp 39009 89
+ 7980 1
= 39011 1133
imp 39012 89
all 39013
imp 39014 89
+ 21972 1370
+ 1133 39016
= 39017 161
spec 39013 39016 1919
+ 1406 64
+ 7980 39020
= 39021 1053
= 1 11130
refl 570
law 39024
subst 39023 570 142 1919 39025
subst 19904 142 570 39026 23644
* 11130 5
+ 1406 39028
+ 7980 39029
* 11130 1
= 39030 39031
= 1 24986
refl 128
law 39034
subst 39033 128 17 1919 39035
subst 1547 17 128 39036 18401
= 39030 1
+ 21972 892
+ 22247 39039
+ 64 39040
* 570 128
* 11130 24986
= 1 39043
= 39043 1
* 24753 24787
+ 17 607
* 39047 24746
= 39048 1
+ 64 21972
+ 22247 892
+ 39050 39051
+ 21744 1406
+ 932 7981
+ 39053 39054
= 39055 1
+ 21972 39051
+ 64 39057
+ 1406 39054
+ 21744 39059
= 39060 34060
+ 1406 25382
+ 932 35318
= 39062 39063
spec 36253 22247 36254
spec 39064 892 39065
refl 39058
law 39067
subst 39061 39057 39040 39066 39068
+ 39053 1
= 39070 38498
spec 34165 21972 34166
spec 39071 39051 39072
subst 39056 39058 39041 39069 39073
* 5 24787
* 321 24787
+ 39075 39076
* 17 24746
* 607 24746
+ 39078 39079
= 39080 1
+ 39050 39076
+ 39053 39079
= 39083 39070
= 39079 1
+ 1258 1133
+ 1320 7980
= 39087 1
+ 22247 1133
+ 932 7980
= 39090 25382
spec 25397 127 25398
refl 39089
law 39093
subst 39091 1133 892 39092 39094
+ 1 7980
= 39087 39096
refl 39086
law 39098
subst 39097 1258 22247 25399 39099
subst 39088 39089 39051 39095 39100
* 607 8
+ 1320 1322
= 39102 39103
spec 21256 1 21257
spec 39104 127 39105
subst 39085 39086 39051 39101 39106
refl 39082
law 39108
subst 39084 39076 39051 39107 39109
+ 1 39079
= 39080 39111
= 39078 1
+ 59 21972
+ 69 1406
= 39115 36099
refl 39114
law 39117
subst 39116 59 64 21660 39118
spec 13978 1 13979
spec 72 127 39120
subst 39113 39114 39050 39119 39121
refl 39077
law 39123
subst 39112 39075 39050 39122 39124
subst 39081 39082 39052 39110 39125
* 39047 1
+ 70 1322
= 39127 39128
* 150 1
+ 358 59
= 39130 39131
all 39132
spec 80 5 1919
spec 39133 321 39134
spec 39129 24787 39135
subst 39049 39077 39052 39126 39136
subst 39049 39052 39041 39074 39137
* 24753 128
* 39047 24986
= 39140 39127
refl 39139
law 39142
subst 39141 128 24787 38476 39143
* 1 24986
= 39043 39145
spec 27082 5 27083
refl 39042
law 39148
subst 39146 570 24753 39147 39149
subst 39045 39139 39046 39144 39150
subst 39045 39046 39041 39138 39151
subst 39044 39042 39041 39152 39149
+ 22247 21972
+ 64 39154
+ 892 39155
+ 932 1406
+ 21744 39157
+ 7981 39158
= 39159 1
+ 892 39154
+ 64 39161
+ 7981 39157
+ 21744 39163
= 39164 34060
= 39163 1
+ 892 21972
+ 22247 39167
+ 7981 1406
+ 932 39169
= 39170 25382
+ 7981 1
+ 1 7981
= 39172 39173
spec 15 892 1919
spec 39174 21972 39175
refl 39168
law 39177
subst 39171 39167 39039 39176 39178
+ 7981 25382
+ 932 39172
= 39180 39181
+ 22043 8
+ 22043 1
+ 5 39184
= 39183 39185
all 39186
spec 34 892 1919
spec 39187 22247 39188
spec 39182 21972 39189
subst 39166 39168 39040 39179 39190
refl 39162
law 39192
subst 39165 39161 39040 39191 39193
+ 7981 34060
+ 21744 39172
= 39195 39196
spec 39187 64 39188
spec 39197 39154 39198
subst 39160 39162 39041 39194 39199
* 570 1
+ 21972 39201
+ 892 39202
+ 7981 39029
= 39204 39172
= 39029 1
+ 64 22247
+ 21972 39207
+ 21744 932
+ 1406 39209
= 39210 1
+ 21972 22247
+ 64 39212
+ 1406 932
+ 21744 39214
= 39215 34060
spec 36100 22247 36101
refl 39213
law 39218
subst 39216 39212 39154 39217 39219
spec 38499 22247 38500
subst 39211 39213 39155 39220 39221
= 39029 35318
= 39028 1
* 24753 1
* 39047 5
= 39226 1
+ 59 1258
+ 69 1320
= 39229 1
+ 64 1258
+ 21744 1320
= 39232 34060
refl 39231
law 39234
subst 39233 1258 22247 25399 39235
= 39229 25865
refl 39228
law 39238
subst 39237 59 64 21660 39239
subst 39230 39231 39207 39236 39240
spec 39129 1 39135
subst 39227 39228 39207 39241 39242
= 39028 64
refl 39201
law 39245
subst 39244 570 24753 39147 39246
subst 39224 39225 39207 39243 39247
refl 39202
law 39249
subst 39223 39201 39207 39248 39250
subst 39206 39208 39155 39222 39251
refl 39203
law 39253
subst 39205 39202 39155 39252 39254
+ 1 39029
= 39030 39256
+ 1133 39202
refl 39258
law 39259
subst 39257 1133 892 39092 39260
subst 39038 39203 39156 39255 39261
subst 39038 39156 39041 39200 39262
subst 39038 39041 39042 39153 39263
subst 39032 128 17 39037 39264
subst 39022 570 142 39027 39265
mp 39018 39019 39266
intro 39267
mp 39015 1919 39268
intro 39269
gen 39270
mp 131 1919 39271
intro 39272
dne 39273
mp 39010 1919 39274
intro 39275
gen 39276
mp 146 1919 39277
intro 39278
dne 39279
intro 39280
intro 39281
gen 39282
gen 39283
gen 39284
gen 39285
mp 173 39005 39286
intro 39287
+ 1340 1
= 39289 148
imp 39290 89
all 39291
imp 39292 89
+ 1136 1
= 39294 1340
imp 39295 89
all 39296
imp 39297 89
+ 1340 8
= 39299 148
spec 39296 8 1919
+ 1136 18
= 39302 24787
= 39302 25010
= 39302 1
+ 5 25371
+ 1 39306
+ 570 128
+ 11130 24986
= 1 39309
= 39309 1
+ 24753 24787
+ 39047 24746
= 39313 1
+ 1 25371
+ 5 39315
spec 32 25371 33700
+ 321 24787
+ 5 39318
+ 607 24746
+ 17 39320
= 39321 25
= 39320 1
+ 1 1340
+ 5 1136
= 39325 8
spec 27082 127 27083
refl 39324
law 39328
subst 39326 1340 25371 39327 39329
+ 5 16861
= 21222 39331
all 39332
spec 34 321 1919
spec 39333 1 39334
spec 26974 127 39335
subst 39323 39324 39315 39330 39336
refl 39319
law 39338
subst 39322 39318 39315 39337 39339
+ 39047 1
+ 17 2265
= 39341 39342
spec 20265 321 20266
spec 39343 24787 39344
subst 39314 39319 39316 39340 39345
subst 39314 39316 39307 39317 39346
+ 24753 128
+ 39047 24986
= 39349 39341
refl 39348
law 39351
subst 39350 128 24787 38476 39352
+ 1 24986
= 39309 39354
refl 39308
law 39356
subst 39355 570 24753 39147 39357
subst 39311 39348 39312 39353 39358
subst 39311 39312 39307 39347 39359
subst 39310 39308 39307 39360 39357
+ 25371 13
+ 26728 24835
= 39363 1
+ 1 24753
+ 127 39365
+ 5 39047
+ 142 39367
= 39368 1
+ 127 24753
+ 1 39370
+ 142 39047
+ 5 39372
= 39373 8
+ 142 25
= 39375 38958
spec 33834 5 33835
spec 39376 321 39377
refl 39371
law 39379
subst 39374 39370 39306 39378 39380
spec 25388 24753 33842
subst 39369 39371 39307 39381 39382
+ 321 13
+ 127 39384
+ 607 24835
+ 142 39386
= 39387 143
= 39386 1
+ 1 570
+ 5 11130
= 39391 8
refl 39390
law 39393
subst 39392 570 24753 39147 39394
spec 26974 5 39335
subst 39389 39390 39365 39395 39396
refl 39385
law 39398
subst 39388 39384 39365 39397 39399
+ 26728 1
+ 142 2265
= 39401 39402
= 25643 33831
all 39404
spec 23 127 1919
spec 39405 321 39406
spec 39403 13 39407
subst 39364 39385 39366 39400 39408
subst 39364 39366 39307 39383 39409
+ 25371 8
+ 26728 18
= 39412 39401
refl 39411
law 39414
subst 39413 8 13 25603 39415
+ 1 18
= 39302 39417
refl 39299
law 39419
subst 39418 1340 25371 39327 39420
subst 39305 39411 39362 39416 39421
subst 39305 39362 39307 39410 39422
subst 39305 39307 39308 39361 39423
subst 39304 128 17 39037 39424
subst 39303 570 142 39027 39425
mp 39300 39301 39426
intro 39427
mp 39298 1919 39428
intro 39429
gen 39430
mp 131 1919 39431
intro 39432
dne 39433
mp 39293 1919 39434
intro 39435
gen 39436
mp 146 1919 39437
intro 39438
dne 39439
intro 39440
intro 39441
gen 39442
gen 39443
gen 39444
gen 39445
mp 160 39288 39446
intro 39447
= 25386 17
spec 23505 8 1919
+ 321 18
= 39451 1
= 39451 13
= 1 24997
subst 39454 24986 127 1919 31141
refl 127
law 39456
subst 21620 127 24986 39455 39457
+ 1 24746
+ 24997 5
= 1 39460
= 39460 1
+ 24880 5
= 39463 1
+ 5 23630
spec 32 142 33700
+ 17 570
= 39467 25
spec 24366 1 24367
refl 25387
law 39470
subst 39468 143 23630 39469 39471
+ 17 2248
= 24881 39473
spec 20265 142 20266
spec 39474 1 39475
subst 39464 25387 39465 39472 39476
subst 39464 39465 39459 39466 39477
= 39460 13
spec 24366 5 24367
refl 25419
law 39481
subst 39479 24986 24746 39480 39482
subst 39462 38979 39459 39478 39483
subst 39461 25419 39459 39484 39482
+ 142 13
+ 321 24835
= 39487 1
+ 5 24997
= 39489 8
refl 39354
law 39491
subst 39490 24986 24746 39480 39492
spec 26975 1 26976
spec 33833 5 39494
subst 39488 39354 39459 39493 39495
= 39451 2248
refl 25386
law 39498
subst 39497 8 13 25603 39499
subst 39452 39486 39459 39496 39500
subst 39452 39459 25419 39485 39501
subst 39453 24986 127 39458 39502
subst 39452 128 17 39037 39503
mp 39449 39450 39504
intro 39505
mp 23507 1919 39506
intro 39507
gen 39508
mp 131 1919 39509
intro 39510
dne 39511
mp 24922 1919 39512
intro 39513
gen 39514
mp 131 1919 39515
intro 39516
dne 39517
intro 39518
intro 39519
gen 39520
gen 39521
gen 39522
mp 141 39448 39523
intro 39524
spec 121 0 1919
= 20390 1
subst 39527 5 1 1919 20394
mp 27379 39526 39528
intro 39529
intro 39530
gen 39531
gen 39532
mp 126 39525 39533
intro 39534
= 20173 208
spec 115 51 1919
mp 39536 39537 21565
intro 39538
gen 39539
mp 118 39535 39540
intro 39541
spec 110 1 1919
mp 3 39543 23211
intro 39544
gen 39545
mp 113 39542 39546
intro 39547
= 21547 1
spec 105 0 1919
mp 39549 39550 21551
intro 39551
gen 39552
mp 108 39548 39553
intro 39554
* 1 0
= 39556 0
spec 100 0 1919
mul0 1
law 39559
mp 39557 39558 39560
intro 39561
gen 39562
mp 103 39555 39563
intro 39564
spec 95 1 1919
mp 56 39566 33958
intro 39567
gen 39568
mp 98 39565 39569
intro 39570
spec 90 51 1919
mp 53 39572 33517
intro 39573
gen 39574
mp 93 39571 39575
intro 39576
* 69 208
* 17 236
= 39578 39579
imp 84 39580
all 39581
* 59 0
* 5 39556
= 39583 39584
ind 84
* 69 0
= 39587 1
= 23003 70
= 1 23787
refl 39556
law 39591
subst 39590 39556 0 39560 39592
refl 23787
law 39594
subst 39589 0 39556 39593 39595
= 1 23003
mul0 5
law 39598
subst 39597 23787 0 39599 39595
subst 22645 23787 39584 39596 39600
mul0 59
law 39602
subst 39588 0 39584 39601 39603
mp 39585 39586 39604
* 444 6
= 39606 1
+ 82 69
* 444 5
+ 39609 444
= 39610 1
+ 83 69
+ 36494 444
= 39613 1
+ 59 5
* 17 39615
+ 69 17
* 127 39617
= 39618 358
= 1 38374
mulS 5 1
law 39621
refl 236
law 39623
subst 39620 236 39615 39622 39624
refl 39616
law 39626
subst 39619 39615 236 39625 39627
= 1 39618
* 127 1532
+ 36494 358
= 39630 39631
spec 26262 59 26263
spec 39632 5 39633
subst 39629 39616 39612 39634 39627
subst 39614 39616 39579 39628 39635
= 39610 35652
refl 39608
law 39638
subst 39637 82 83 1919 39639
subst 39611 39612 39579 39636 39640
mulS 69 1
law 39642
subst 39607 39608 39579 39641 39643
intro 39644
gen 39645
mp 39582 39605 39646
gen 39647
gen 39648
mp 87 39577 39649
intro 39650
* 1290 5
= 39652 1
* 1 18
* 5 1290
= 39655 1
+ 13944 64
+ 21972 21744
= 39658 1
+ 70 64
+ 163 21744
= 39661 22963
spec 66 1 1919
spec 65 5 39663
refl 39660
law 39665
subst 39662 64 59 39664 39666
= 39658 38452
spec 65 17 39663
refl 39657
law 39670
subst 39668 13944 70 39669 39671
subst 39659 39660 77 39667 39672
* 5 128
+ 21972 59
= 39674 39675
spec 73 17 33509
spec 39676 5 39677
subst 39656 39657 77 39673 39678
* 1290 1
* 1 1290
= 39680 39681
spec 66 18 1919
spec 39682 1 39683
subst 39653 39654 77 39679 39684
gen 39685
gen 39686
gen 39687
mp 81 39651 39688
intro 39689
* 17 38577
+ 69 235
= 39691 39692
imp 72 39693
all 39694
* 5 21547
+ 59 23787
= 39696 39697
ind 72
* 17 20388
= 39700 1
= 69 1
+ 59 0
+ 69 0
= 39704 1532
refl 39703
law 39706
subst 39705 0 23787 39600 39707
= 1 39704
add0 59
law 39710
subst 39709 39703 59 39711 39707
subst 39702 39703 39697 39708 39712
= 39700 70
refl 39696
law 39715
subst 39714 21547 1 21551 39716
subst 39701 59 39697 39713 39717
mp 39698 39699 39718
* 127 38592
= 39720 1
* 17 9
* 127 38590
= 39723 1
+ 68 17
* 127 18
+ 39726 127
= 39727 1
+ 71 17
+ 444 163
+ 39730 127
= 39731 1
+ 70 17
+ 69 39733
+ 163 127
+ 444 39735
= 39736 1646
mulS 17 1
law 39738
subst 38295 235 39733 39739 38297
refl 39734
law 39741
subst 39737 39733 235 39740 39742
+ 39730 1
+ 444 22963
= 39744 39745
+ 23265 1
+ 1677 8
= 39747 39748
all 39749
spec 23 69 1919
spec 39750 70 39751
spec 39746 17 39752
subst 39732 39734 39692 39743 39753
= 39727 24787
refl 39725
law 39756
subst 39755 68 71 1919 39757
subst 39728 39729 39692 39754 39758
mulS 17 8
law 39760
subst 39724 39725 39692 39759 39761
= 39720 358
refl 39691
law 39764
subst 39763 38577 9 38595 39765
subst 39721 39722 39692 39762 39766
intro 39767
gen 39768
mp 39695 39719 39769
gen 39770
gen 39771
mp 75 39690 39772
intro 39773
= 236 37336
imp 65 39775
all 39776
= 39556 48
ind 65
= 23787 1
= 1 23214
spec 49 1 1919
refl 48
law 39783
subst 39781 48 0 39782 39784
subst 39780 0 48 39785 39560
mp 39778 39779 39786
= 38374 1
= 39617 1
+ 64 5
* 6 17
= 1 39791
spec 62 1 1919
spec 61 5 39793
refl 37336
law 39795
subst 39792 37336 39790 39794 39796
= 39617 42
refl 39615
law 39799
subst 39798 59 64 1919 39800
subst 39789 39790 37336 39797 39801
subst 39788 39615 37336 39802 39622
intro 39803
gen 39804
mp 39777 39787 39805
gen 39806
mp 67 39774 39807
intro 39808
* 6 208
+ 236 208
= 39810 39811
imp 61 39812
all 39813
+ 39556 0
= 37454 39815
ind 61
= 37458 1
+ 23787 0
= 1 39819
add0 39556
law 39821
refl 39815
law 39823
subst 39820 39815 39556 39822 39824
subst 22645 39556 39815 39825 39593
subst 39818 0 39815 39826 37462
mp 39816 39817 39827
* 183 6
= 39829 1
+ 23536 183
= 39831 1
+ 60 6
+ 69 5
+ 39834 183
= 39835 1
+ 60 5
s 39837
+ 39834 17
s 39839
= 39840 1
+ 39615 1
s 39842
+ 39617 5
s 39844
= 39845 1
+ 39615 208
+ 39617 6
= 39848 38813
refl 39847
law 39850
subst 39849 39615 236 39625 39851
= 1 39848
addS 39615 1
law 39854
subst 39853 39847 39843 39855 39851
subst 39846 39847 39811 39852 39856
= 39840 208
+ 39834 1
+ 1532 5
= 39859 39860
+ 540 1
+ 1646 5
= 39862 39863
all 39864
spec 29 59 1919
spec 39865 1 39866
spec 39861 5 39867
refl 39838
law 39869
subst 39858 39837 39842 39868 39870
subst 39841 39843 39811 39857 39871
addS 60 5
law 39873
subst 39836 39838 39811 39872 39874
= 39831 38817
subst 39876 58 60 1919 37579
subst 39832 39833 39811 39875 39877
mulS 6 1
law 39879
subst 39830 37577 39811 39878 39880
intro 39881
gen 39882
mp 39814 39828 39883
gen 39884
mp 63 39809 39885
intro 39886
* 51 208
= 39888 208
imp 56 39889
all 39890
* 51 0
= 39892 0
ind 56
mul0 51
law 39895
mp 39893 39894 39896
* 51 6
= 39898 1
+ 55 51
+ 287 51
= 39901 1
+ 55 0
s 39903
+ 287 0
s 39905
= 39906 1
s 55
= 288 208
refl 39908
law 39910
subst 39909 55 1 1919 39911
= 39906 208
add0 55
law 39914
refl 39904
law 39916
subst 39913 39903 55 39915 39917
subst 39907 39908 208 39912 39918
addS 55 0
law 39920
subst 39902 39904 208 39919 39921
mulS 51 1
law 39923
subst 39899 39900 208 39922 39924
intro 39925
gen 39926
mp 39891 39897 39927
mp 57 39887 39928
intro 39929
= 13954 1
+ 39556 1
+ 23787 5
= 39933 1
= 39933 13
refl 39932
law 39936
subst 39935 39556 0 39560 39937
subst 39934 2 1 23211 39938
mulS 1 0
law 39940
subst 39931 39932 1 39939 39941
gen 39942
mp 54 39930 39943
intro 39944
* 0 208
= 39946 0
imp 49 39947
all 39948
* 0 0
= 39950 0
ind 49
mul0 0
law 39953
mp 39951 39952 39954
* 0 6
= 39956 1
+ 48 0
+ 23214 0
= 39959 1
add0 48
law 39961
subst 39960 48 0 1919 39962
mulS 0 1
law 39964
subst 39957 39958 0 39963 39965
intro 39966
gen 39967
mp 39949 39955 39968
mp 50 39945 39969
intro 39970
= 128 25
imp 39972 29175
= 143 8
imp 39974 23280
all 39975
spec 40 17 1919
spec 39976 5 39977
spec 39973 1 39978
= 1506 1
spec 14 5 21544
subst 39980 13 8 39981 1919
subst 25091 42 8 39982 24790
mp 36 39979 39983
intro 39984
gen 39985
gen 39986
gen 39987
mp 47 39971 39988
intro 39989
+ 17 208
= 39991 38577
imp 39992 37
imp 38 39993
all 39994
= 20388 21547
imp 39996 119
ind 38
subst 39527 21547 1 21551 1919
subst 1693 20388 1 39999 25221
intro 40000
mp 39997 39998 40001
= 38854 9
inj 25 8
law 40004
+ 127 6
= 40006 1
subst 40007 38577 9 38595 1919
= 1 40006
addS 17 1
law 40010
refl 39991
law 40012
subst 40009 39991 38854 40011 40013
subst 38857 39991 9 40008 40014
mp 40003 40005 40015
mp 36 1919 40016
intro 40017
intro 40018
gen 40019
mp 39995 40002 40020
gen 40021
gen 40022
mp 41 39990 40023
intro 40024
+ 127 18
= 40026 1
+ 1290 5
= 40028 1
+ 24835 1
= 1496 34087
spec 20265 17 20266
spec 40031 1 40032
= 40028 13
refl 19
law 40035
subst 40034 18 24835 24840 40036
subst 40029 40030 31 40033 40037
= 1 40028
+ 1290 1
= 40040 34086
spec 25421 5 25422
spec 40041 1 40042
subst 40039 19 20 40043 40036
subst 40027 19 31 40038 40044
gen 40045
gen 40046
gen 40047
mp 35 40025 40048
intro 40049
+ 17 13
+ 150 17
= 1 40052
spec 25421 1 25422
spec 20264 5 40054
refl 26
law 40056
subst 40053 26 40051 40055 40057
= 40026 128
refl 20
law 40060
subst 40059 8 13 25603 40061
subst 40027 40051 26 40058 40062
subst 40029 20 26 40063 40043
gen 40064
gen 40065
gen 40066
mp 30 40050 40067
intro 40068
+ 18 208
+ 17 38577
= 40070 40071
imp 21 40072
all 40073
+ 8 0
+ 5 21547
= 40075 40076
ind 21
+ 18 0
= 40079 1
= 18 25
= 1 20388
refl 21547
law 40083
subst 40082 21547 1 21551 40084
subst 40081 1 21547 40085 25223
add0 8
law 40087
subst 40080 8 40076 40086 40088
mp 40077 40078 40089
+ 1290 6
= 40091 1
s 19
s 40028
= 40094 1
s 20
s 40026
= 40097 1
+ 17 9
+ 127 38590
= 40100 128
refl 40099
law 40102
subst 40101 9 38577 38598 40103
= 1 40100
addS 17 8
law 40106
subst 40105 40099 40096 40107 40103
subst 40098 40099 40071 40104 40108
= 40094 208
refl 40093
law 40111
subst 40110 19 20 1919 40112
subst 40095 40096 40071 40109 40113
addS 18 1
law 40115
subst 40092 40093 40071 40114 40116
intro 40117
gen 40118
mp 40074 40090 40119
gen 40120
gen 40121
mp 24 40069 40122
intro 40123
= 38577 35831
imp 14 40125
all 40126
= 21547 2
ind 14
= 1 25633
refl 2
law 40131
subst 40130 2 1 23211 40132
subst 27379 1 2 40133 21551
mp 40128 40129 40134
s 13
= 1 35834
spec 11 1 1919
spec 10 5 40138
subst 40137 35831 40136 40139 35860
= 38590 208
refl 9
law 40142
subst 40141 8 13 1919 40143
subst 38591 40136 35831 40140 40144
subst 38825 9 35831 40145 38595
intro 40146
gen 40147
mp 40127 40135 40148
gen 40149
mp 16 40124 40150
intro 40151
+ 6 208
s 38577
= 40153 40154
imp 10 40155
all 40156
+ 208 0
= 40158 21548
ind 10
+ 6 0
= 40161 1
subst 38768 1 21547 40085 21563
add0 208
law 40164
subst 40162 208 21548 40163 40165
mp 40159 40160 40166
+ 183 6
= 40168 1
s 7
s 35837
= 40171 1
s 9
s 38590
= 40174 208
refl 40173
law 40176
subst 40175 9 38577 38598 40177
= 40171 208
refl 40170
law 40180
subst 40179 7 9 1919 40181
subst 40172 40173 40154 40178 40182
addS 6 1
law 40184
subst 40169 40170 40154 40183 40185
intro 40186
gen 40187
mp 40157 40167 40188
gen 40189
mp 12 40152 40190
intro 40191
+ 0 208
= 40193 208
imp 3 40194
all 40195
+ 0 0
= 40197 0
ind 3
add0 0
law 40200
mp 40198 40199 40201
+ 0 6
= 40203 1
s 2
s 25633
= 40206 208
refl 40205
law 40208
subst 40207 2 1 1919 40209
addS 0 1
law 40211
subst 40204 40205 208 40210 40212
intro 40213
gen 40214
mp 40196 40202 40215
mp 4 40192 40216"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
