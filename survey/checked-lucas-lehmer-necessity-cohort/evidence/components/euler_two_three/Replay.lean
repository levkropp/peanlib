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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
= 11 2
imp 42 7
= 3 2
imp 44 7
= 11 3
imp 46 7
= 2 0
= 11 0
imp 48 49
+ 1 3
= 51 2
imp 52 7
all 53
imp 54 7
s 11
+ 56 3
= 57 2
imp 58 7
all 59
imp 60 7
* 2 5
+ 62 3
v n4
= 63 64
imp 65 7
imp 61 66
imp 67 7
imp 68 7
all 69
imp 70 7
imp 55 71
imp 72 7
imp 50 73
imp 74 7
= 3 0
imp 48 76
* 2 11
+ 78 3
= 79 13
imp 80 7
imp 61 81
imp 82 7
imp 83 7
all 84
imp 85 7
imp 55 86
imp 87 7
imp 77 88
imp 89 7
* 5 11
+ 3 3
= 91 92
imp 93 7
all 94
imp 95 7
* 5 5
v n6
* 98 11
+ 97 99
v n5
* 98 3
+ 101 102
= 100 103
imp 104 7
all 105
imp 106 7
imp 107 7
all 108
imp 109 7
imp 110 7
all 111
imp 112 7
* 101 11
+ 97 114
* 101 3
+ 98 116
= 115 117
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 113 127
imp 127 113
imp 129 7
imp 128 130
imp 131 7
imp 96 132
imp 132 96
imp 134 7
imp 133 135
imp 136 7
imp 137 7
imp 90 138
imp 139 7
imp 140 7
imp 75 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 47 149
imp 45 150
imp 43 151
imp 41 152
imp 26 153
all 154
all 155
* 13 11
+ 97 157
* 13 3
+ 2 159
= 158 160
imp 161 7
all 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 167 7
all 168
imp 169 7
s 2
s 171
s 172
s 173
s 174
s 175
= 176 0
= 1 3
imp 177 178
= 51 176
imp 180 7
all 181
imp 182 7
= 4 176
imp 184 7
all 185
imp 186 7
* 176 3
+ 188 1
= 189 11
imp 190 7
all 191
imp 192 7
imp 193 7
imp 187 194
imp 195 7
imp 183 196
imp 197 7
imp 179 198
imp 199 7
imp 200 7
= 175 3
imp 177 202
+ 176 3
= 204 176
imp 205 7
all 206
imp 207 7
+ 188 175
= 209 11
imp 210 7
all 211
imp 212 7
imp 213 7
imp 208 214
imp 215 7
imp 183 216
imp 217 7
imp 203 218
imp 219 7
imp 201 220
imp 170 221
imp 221 170
imp 223 7
imp 222 224
imp 225 7
imp 45 226
imp 41 227
all 228
s 13
+ 230 3
s 64
* 232 11
s 233
= 231 234
imp 235 7
all 236
imp 237 7
* 3 234
+ 239 13
= 5 240
imp 241 7
all 242
imp 243 7
imp 244 7
imp 238 245
imp 246 7
s 5
+ 248 3
= 249 98
imp 250 7
all 251
imp 252 7
v n7
* 248 254
s 255
= 57 256
imp 257 7
all 258
imp 259 7
v n8
* 3 256
+ 262 11
= 261 263
imp 264 7
all 265
imp 266 7
imp 267 7
imp 260 268
imp 269 7
* 248 13
s 271
= 57 272
imp 273 7
all 274
imp 275 7
* 3 272
+ 277 11
= 64 278
imp 279 7
all 280
imp 281 7
imp 282 7
imp 276 283
imp 284 7
imp 270 285
imp 253 286
all 287
all 288
imp 289 7
imp 247 290
imp 291 7
imp 292 7
all 293
imp 294 7
imp 295 7
all 296
imp 297 7
all 298
all 299
all 300
all 301
= 4 13
imp 303 7
all 304
imp 305 7
= 12 64
imp 307 7
all 308
imp 309 7
= 3 13
imp 19 311
imp 310 312
all 313
imp 314 7
imp 306 315
imp 316 7
* 64 11
+ 101 318
* 64 3
+ 0 320
= 319 321
imp 322 7
all 323
imp 324 7
imp 325 7
all 326
imp 327 7
imp 328 7
= 63 13
imp 330 7
imp 61 331
imp 332 7
imp 333 7
all 334
imp 335 7
imp 55 336
imp 337 7
imp 50 338
imp 339 7
* 1 11
s 341
= 4 342
imp 343 7
all 344
imp 345 7
* 3 342
+ 347 1
= 5 348
imp 349 7
all 350
imp 351 7
imp 352 7
imp 346 353
imp 354 7
* 11 261
s 356
+ 357 3
s 248
* 359 13
s 360
= 358 361
imp 362 7
all 363
imp 364 7
* 3 361
+ 366 356
= 64 367
imp 368 7
all 369
imp 370 7
imp 371 7
imp 365 372
imp 373 7
imp 285 374
imp 253 375
all 376
all 377
imp 247 7
imp 378 379
imp 380 7
imp 381 7
imp 355 382
imp 383 7
imp 384 7
all 385
imp 386 7
imp 387 7
all 388
imp 389 7
+ 5 318
+ 1 320
= 391 392
imp 393 7
all 394
imp 395 7
imp 396 7
all 397
imp 398 7
imp 127 399
imp 399 127
imp 401 7
imp 400 402
imp 403 7
imp 390 404
imp 340 405
imp 329 406
imp 317 407
all 408
all 409
all 410
all 411
= 4 64
imp 413 7
all 414
imp 415 7
= 12 101
imp 417 7
all 418
imp 419 7
= 3 64
imp 19 421
imp 420 422
all 423
imp 424 7
imp 416 425
imp 426 7
+ 98 114
+ 0 116
= 428 429
imp 430 7
all 431
imp 432 7
imp 433 7
all 434
imp 435 7
imp 436 7
= 51 64
imp 438 7
all 439
imp 440 7
+ 1 5
= 442 13
imp 441 443
+ 64 3
= 445 1
imp 446 7
all 447
imp 448 7
= 5 0
imp 449 450
imp 451 7
imp 444 452
imp 453 7
v n9
* 11 455
s 456
+ 457 3
= 458 361
imp 459 7
all 460
imp 461 7
+ 366 456
= 64 463
imp 464 7
all 465
imp 466 7
imp 467 7
imp 462 468
imp 469 7
imp 285 470
imp 253 471
all 472
all 473
imp 474 379
imp 475 7
imp 476 7
imp 355 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 7
all 483
imp 484 7
+ 5 114
+ 64 116
= 486 487
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
imp 494 7
+ 1 116
= 486 496
imp 497 7
all 498
imp 499 7
imp 500 7
all 501
imp 502 7
imp 495 503
imp 485 504
imp 75 505
imp 454 506
imp 437 507
imp 427 508
all 509
all 510
all 511
all 512
all 513
imp 514 7
imp 412 515
imp 516 7
imp 517 7
imp 302 518
imp 519 7
= 4 101
imp 521 7
all 522
imp 523 7
= 12 98
imp 525 7
all 526
imp 527 7
= 3 101
imp 19 529
imp 528 530
all 531
imp 532 7
imp 524 533
imp 534 7
+ 172 3
= 536 101
imp 537 7
all 538
imp 539 7
= 13 0
imp 48 541
* 2 64
+ 543 3
= 544 101
imp 545 7
imp 61 546
imp 547 7
imp 548 7
all 549
imp 550 7
imp 55 551
imp 552 7
imp 542 553
imp 554 7
* 2 3
+ 556 1
= 64 557
imp 558 7
all 559
imp 560 7
= 175 64
imp 177 562
= 209 101
imp 564 7
all 565
imp 566 7
imp 567 7
imp 208 568
imp 569 7
imp 183 570
imp 571 7
imp 563 572
imp 573 7
= 171 0
= 1 64
imp 575 576
= 51 171
imp 578 7
all 579
imp 580 7
= 4 171
imp 582 7
all 583
imp 584 7
* 171 3
+ 586 1
= 587 101
imp 588 7
all 589
imp 590 7
imp 591 7
imp 585 592
imp 593 7
imp 581 594
imp 595 7
imp 577 596
imp 597 7
= 51 101
imp 599 7
all 600
imp 601 7
= 442 64
imp 602 603
+ 101 3
= 605 1
imp 606 7
all 607
imp 608 7
imp 609 450
imp 610 7
imp 604 611
imp 612 7
= 249 261
imp 614 7
all 615
imp 616 7
* 11 2
s 618
+ 619 3
= 620 361
imp 621 7
all 622
imp 623 7
+ 366 618
= 64 625
imp 626 7
all 627
imp 628 7
imp 629 7
imp 624 630
imp 631 7
imp 285 632
imp 617 633
all 634
all 635
+ 232 3
s 98
* 638 11
s 639
= 637 640
imp 641 7
all 642
imp 643 7
* 3 640
+ 645 64
= 5 646
imp 647 7
all 648
imp 649 7
imp 650 7
imp 644 651
imp 652 7
imp 653 7
imp 636 654
imp 655 7
imp 656 7
imp 355 657
imp 658 7
imp 659 7
all 660
imp 661 7
imp 662 7
all 663
imp 664 7
* 11 171
s 666
+ 667 3
= 668 361
imp 669 7
all 670
imp 671 7
+ 366 666
= 64 673
imp 674 7
all 675
imp 676 7
imp 677 7
imp 672 678
imp 679 7
imp 285 680
imp 617 681
all 682
all 683
= 231 640
imp 685 7
all 686
imp 687 7
+ 645 13
= 5 689
imp 690 7
all 691
imp 692 7
imp 693 7
imp 688 694
imp 695 7
imp 696 7
imp 684 697
imp 698 7
imp 699 7
imp 355 700
imp 701 7
imp 702 7
all 703
imp 704 7
imp 705 7
all 706
imp 707 7
+ 13 99
+ 1 102
= 709 710
imp 711 7
all 712
imp 713 7
imp 714 7
all 715
imp 716 7
+ 5 99
+ 64 102
= 718 719
imp 720 7
all 721
imp 722 7
imp 723 7
all 724
imp 725 7
imp 726 7
imp 717 727
imp 728 7
imp 708 729
imp 665 730
imp 613 731
imp 598 732
imp 574 733
imp 561 734
imp 555 735
imp 540 736
imp 535 737
all 738
all 739
all 740
all 741
all 742
imp 520 743
imp 229 744
imp 156 745"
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
= 215 6
imp 235 83
all 236
imp 237 83
all 238
= 8 0
imp 240 83
all 241
imp 242 83
imp 243 190
all 244
* 111 1
= 246 17
imp 247 83
all 248
imp 249 83
= 246 18
imp 251 83
all 252
imp 253 83
= 246 5
imp 255 83
all 256
imp 257 83
imp 254 258
imp 250 259
all 260
all 261
all 262
imp 254 250
imp 258 264
all 265
all 266
all 267
+ 17 147
+ 0 246
= 269 270
imp 271 83
all 272
imp 273 83
imp 274 83
all 275
imp 276 83
imp 277 230
all 278
all 279
* 0 0
+ 281 1
= 282 0
imp 283 83
all 284
imp 285 83
* 51 51
= 215 287
imp 288 83
all 289
imp 290 83
imp 291 83
imp 286 292
imp 293 83
= 7 17
imp 295 83
all 296
imp 297 83
imp 199 298
all 299
all 300
imp 185 83
imp 302 203
all 303
all 304
* 5 5
s 306
+ 307 1
* 6 6
= 308 309
imp 310 83
all 311
imp 312 83
all 313
+ 306 1
= 315 306
imp 316 83
all 317
imp 318 83
imp 313 83
imp 319 320
imp 321 83
all 322
= 315 17
imp 324 83
all 325
imp 326 83
= 168 309
imp 328 83
all 329
imp 330 83
imp 331 83
imp 327 332
imp 333 83
s 111
= 315 335
imp 336 83
all 337
imp 338 83
s 335
+ 340 1
= 341 309
imp 342 83
all 343
imp 344 83
imp 345 83
imp 339 346
imp 347 83
imp 348 83
all 349
imp 350 83
imp 334 351
all 352
all 353
imp 334 83
all 355
imp 356 83
all 357
= 5 51
imp 359 83
s 51
+ 361 1
= 362 5
imp 363 83
all 364
imp 365 83
= 59 17
imp 367 83
all 368
imp 369 83
= 1 51
imp 371 83
= 1 5
imp 372 373
imp 370 374
all 375
imp 376 83
imp 366 377
imp 378 83
imp 379 83
imp 186 380
imp 360 381
imp 230 382
all 383
all 384
= 362 17
imp 386 83
all 387
imp 388 83
imp 185 380
imp 389 390
imp 230 391
all 392
all 393
s 126
+ 395 1
= 396 111
imp 397 83
all 398
imp 399 83
= 215 17
imp 401 83
all 402
imp 403 83
s 145
+ 405 1
= 406 147
imp 407 83
all 408
imp 409 83
imp 107 410
imp 404 411
imp 400 412
all 413
all 414
all 415
all 416
= 7 306
imp 418 83
all 419
imp 420 83
imp 366 421
all 422
imp 334 298
imp 389 424
all 425
all 426
all 424
imp 366 428
all 429
imp 373 83
imp 431 83
imp 372 432
imp 433 83
imp 434 83
imp 370 435
imp 436 83
imp 437 83
all 438
imp 439 83
imp 380 440
imp 366 441
all 442
= 48 5
imp 444 83
all 445
imp 446 83
imp 447 190
all 448
= 5 0
imp 450 83
imp 191 451
imp 230 452
all 453
all 454
imp 298 83
imp 366 456
imp 457 83
imp 458 83
imp 370 459
imp 460 83
imp 461 83
all 462
imp 463 83
imp 380 464
imp 366 465
all 466
* 17 17
+ 468 1
= 469 111
imp 470 83
all 471
imp 472 83
= 315 111
imp 474 83
all 475
imp 476 83
+ 335 1
= 478 309
imp 479 83
all 480
imp 481 83
imp 482 83
imp 477 483
imp 484 83
imp 485 107
imp 473 486
all 487
all 488
all 489
all 486
imp 370 83
imp 491 492
imp 366 493
all 494
imp 495 83
imp 366 496
imp 497 83
imp 379 498
imp 498 379
imp 500 83
imp 499 501
imp 502 83
all 503
= 59 111
imp 505 83
all 506
imp 507 83
imp 508 83
imp 203 509
imp 366 510
all 511
= 1 17
imp 372 513
imp 508 514
all 515
imp 516 83
imp 389 517
imp 518 83
imp 512 519
imp 331 520
imp 389 521
all 522
all 523
s 361
= 362 525
imp 526 83
all 527
imp 528 83
= 59 525
imp 530 83
all 531
imp 532 83
= 1 525
imp 372 534
imp 533 535
all 536
imp 537 83
imp 529 538
imp 539 83
imp 219 196
all 541
= 7 335
imp 543 83
all 544
imp 545 83
* 335 1
+ 547 5
= 548 17
imp 549 83
all 550
imp 551 83
imp 552 83
imp 546 553
imp 554 83
imp 555 83
all 556
imp 557 83
all 558
all 559
= 7 111
imp 561 83
all 562
imp 563 83
+ 69 1
= 565 111
imp 566 83
imp 564 567
imp 568 83
imp 569 83
all 570
imp 571 83
imp 572 83
all 573
imp 574 83
imp 219 575
all 576
all 577
= 17 0
imp 579 450
= 215 111
imp 581 83
all 582
imp 583 83
= 7 126
imp 585 83
all 586
imp 587 83
* 111 17
+ 589 1
= 590 126
imp 591 83
imp 588 592
imp 593 83
imp 594 83
all 595
imp 596 83
imp 584 597
imp 598 83
imp 580 599
imp 600 83
imp 569 601
all 602
all 603
all 604
all 605
imp 450 190
imp 404 572
imp 608 83
imp 607 609
imp 610 83
imp 611 83
all 612
imp 613 83
all 614
all 615
= 1 111
imp 579 617
+ 246 5
= 619 126
imp 620 83
all 621
imp 622 83
imp 623 83
imp 564 624
imp 625 83
imp 584 626
imp 627 83
imp 618 628
imp 629 83
imp 569 630
all 631
all 632
all 633
all 634
imp 450 513
+ 70 5
= 637 111
imp 638 83
all 639
imp 640 83
imp 641 83
imp 298 642
imp 643 83
imp 404 644
imp 645 83
imp 636 646
imp 647 83
imp 648 83
all 649
imp 650 83
all 651
all 652
imp 172 107
all 654
all 655
= 361 0
imp 657 373
= 215 361
imp 659 83
all 660
imp 661 83
= 7 361
imp 663 83
all 664
imp 665 83
* 361 1
+ 667 5
= 668 17
imp 669 83
all 670
imp 671 83
imp 672 83
imp 666 673
imp 674 83
imp 662 675
imp 676 83
imp 658 677
imp 678 83
imp 191 371
imp 679 680
all 681
all 682
+ 1 1
= 5 684
imp 685 83
all 686
imp 687 83
= 667 5
imp 689 83
all 690
imp 691 83
imp 688 692
imp 692 688
imp 694 83
imp 693 695
imp 696 83
all 697
* 126 5
+ 111 699
* 126 1
+ 17 701
= 700 702
imp 703 83
all 704
imp 705 83
imp 706 83
all 707
imp 708 83
+ 17 699
+ 111 701
= 710 711
imp 712 83
all 713
imp 714 83
imp 715 83
all 716
imp 717 83
imp 709 718
all 719
all 720
all 721
v n5
s 723
= 396 724
imp 725 83
all 726
imp 727 83
* 395 5
+ 729 111
= 730 723
* 395 1
+ 732 17
= 733 723
imp 734 203
imp 731 735
imp 728 736
all 737
all 738
all 739
all 740
all 741
all 742
= 478 723
imp 744 83
all 745
imp 746 83
* 126 111
+ 748 17
= 749 723
imp 750 83
imp 747 751
imp 752 83
= 7 723
imp 754 83
all 755
imp 756 83
+ 699 1
= 758 723
imp 759 83
imp 757 760
imp 761 83
= 111 5
= 17 1
imp 764 83
imp 763 765
imp 766 83
imp 762 767
imp 753 768
all 769
all 770
all 771
all 772
all 773
all 774
imp 630 569
imp 601 776
imp 584 777
all 778
all 779
all 780
all 781
imp 630 566
imp 601 783
all 784
all 785
all 786
all 787
+ 126 246
= 269 789
imp 790 83
all 791
imp 792 83
imp 793 83
all 794
imp 795 83
imp 648 796
all 797
all 798
all 799
+ 17 126
* 723 5
+ 801 802
+ 17 111
* 723 1
+ 804 805
= 803 806
imp 807 83
all 808
imp 809 83
imp 810 83
all 811
imp 812 83
+ 126 802
+ 111 805
= 814 815
imp 816 83
all 817
imp 818 83
imp 819 83
all 820
imp 821 83
imp 813 822
all 823
all 824
all 825
all 826
imp 822 813
all 828
all 829
all 830
all 831
imp 230 277
all 833
all 834
+ 111 17
+ 836 701
= 700 837
imp 838 83
all 839
imp 840 83
imp 841 83
all 842
imp 843 83
imp 844 258
imp 258 844
imp 846 83
imp 845 847
imp 848 83
all 849
all 850
all 851
+ 804 1
= 853 5
imp 854 83
all 855
imp 856 83
imp 185 857
imp 709 858
all 859
all 860
all 861
+ 5 111
= 168 863
imp 864 83
all 865
imp 866 83
imp 867 107
imp 709 868
all 869
all 870
all 871
= 168 111
imp 873 83
all 874
imp 875 83
imp 564 103
imp 876 877
imp 709 878
all 879
all 880
all 881
+ 111 802
+ 17 805
= 883 884
imp 885 83
all 886
imp 887 83
imp 888 83
all 889
imp 890 83
= 814 884
imp 892 83
all 893
imp 894 83
imp 895 83
all 896
imp 897 83
imp 891 898
imp 822 899
all 900
all 901
all 902
all 903
+ 17 246
= 269 905
imp 906 83
all 907
imp 908 83
imp 909 83
all 910
imp 911 83
all 912
all 913
* 0 5
+ 111 915
+ 17 48
= 916 917
imp 918 83
all 919
imp 920 83
imp 921 83
all 922
imp 923 83
imp 924 103
imp 103 924
imp 926 83
imp 925 927
imp 928 83
all 929
all 930
= 126 0
= 5 111
imp 932 933
= 215 723
imp 935 83
all 936
imp 937 83
= 168 723
imp 939 83
all 940
imp 941 83
+ 805 17
= 943 126
imp 944 83
all 945
imp 946 83
imp 947 83
imp 942 948
imp 949 83
imp 938 950
imp 951 83
imp 934 952
imp 953 83
imp 932 513
+ 805 5
= 956 111
imp 957 83
all 958
imp 959 83
imp 960 83
imp 757 961
imp 962 83
imp 938 963
imp 964 83
imp 955 965
imp 966 83
v n6
* 968 5
+ 723 969
* 968 1
+ 126 971
= 970 972
imp 973 83
all 974
imp 975 83
imp 976 83
all 977
imp 978 83
imp 979 103
imp 103 979
imp 981 83
imp 980 982
imp 983 83
imp 967 984
imp 954 985
all 986
all 987
all 988
all 989
all 990
imp 579 933
+ 246 17
= 993 126
imp 994 83
all 995
imp 996 83
imp 997 83
imp 876 998
imp 999 83
imp 584 1000
imp 1001 83
imp 992 1002
imp 1003 83
imp 630 103
imp 1004 1005
all 1006
all 1007
all 1008
all 1009
= 637 0
imp 1011 83
all 1012
imp 1013 83
imp 1014 83
imp 298 1015
imp 1016 83
imp 404 1017
imp 1018 83
imp 607 1019
imp 1020 83
imp 1021 190
all 1022
all 1023
= 70 111
imp 1025 83
all 1026
imp 1027 83
imp 190 1028
imp 1028 190
imp 1030 83
imp 1029 1031
imp 1032 83
imp 648 1033
all 1034
all 1035
all 1036
+ 126 69
+ 111 70
= 1038 1039
imp 1040 83
all 1041
imp 1042 83
imp 1043 83
all 1044
imp 1045 83
imp 450 617
= 637 126
imp 1048 83
all 1049
imp 1050 83
imp 1051 83
imp 298 1052
imp 1053 83
imp 404 1054
imp 1055 83
imp 1047 1056
imp 1057 83
imp 1058 513
all 1059
imp 185 1060
imp 1046 1061
all 1062
all 1063
all 1064
imp 679 190
all 1066
imp 688 1067
imp 1067 688
imp 1069 83
imp 1068 1070
imp 1071 83
all 1072
imp 688 83
imp 679 371
all 1075
imp 1074 1076
imp 1076 1074
imp 1078 83
imp 1077 1079
imp 1080 83
all 1081
* 361 5
+ 1083 51
= 667 1084
imp 1085 83
all 1086
all 1087
imp 1087 83
imp 1089 83
all 1090
= 1084 684
imp 1092 83
all 1093
imp 1094 83
imp 1095 83
all 1096
+ 667 51
= 5 1098
imp 1099 83
all 1100
imp 1101 83
imp 1074 1102
imp 1102 1074
imp 1104 83
imp 1103 1105
imp 1106 83
all 1107
imp 692 83
imp 1102 1109
all 1110
imp 579 190
+ 147 1
= 1113 126
imp 1114 83
imp 588 1115
imp 1116 83
imp 1117 83
all 1118
imp 1119 83
imp 584 1120
imp 1121 83
imp 1112 1122
imp 1123 83
imp 1124 103
imp 601 1125
all 1126
all 1127
all 1128
all 1129
+ 17 969
= 1131 972
imp 1132 83
all 1133
imp 1134 83
imp 1135 83
all 1136
imp 1137 83
+ 111 969
+ 51 971
= 1139 1140
imp 1141 83
all 1142
imp 1143 83
imp 1144 83
all 1145
imp 1146 83
hyp
v n7
* 1149 5
+ 468 1150
* 1149 1
+ 361 1152
= 1151 1153
imp 1154 83
all 1155
imp 1156 83
imp 1157 83
all 1158
imp 1159 83
imp 1160 83
all 1161
imp 1162 83
imp 1163 1147
imp 1147 1163
imp 1165 83
imp 1164 1166
* 51 5
s 1168
= 362 1169
imp 1170 83
all 1171
imp 1172 83
* 1 1169
+ 1174 51
= 17 1175
imp 1176 83
all 1177
imp 1178 83
imp 1179 83
imp 1173 1180
imp 1181 83
v n8
= 168 1183
imp 1184 83
all 1185
imp 1186 83
* 167 111
s 1188
= 7 1189
imp 1190 83
all 1191
imp 1192 83
* 1 1189
+ 1194 5
= 126 1195
imp 1196 83
all 1197
imp 1198 83
imp 1199 83
imp 1193 1200
imp 1201 83
* 5 361
s 1203
+ 1204 1
s 167
* 1206 111
s 1207
= 1205 1208
imp 1209 83
all 1210
imp 1211 83
* 1 1208
+ 1213 1203
= 126 1214
imp 1215 83
all 1216
imp 1217 83
imp 1218 83
imp 1212 1219
imp 1220 83
imp 1202 1221
imp 1187 1222
all 1223
all 1224
s 968
* 1226 5
s 1227
= 396 1228
imp 1229 83
all 1230
imp 1231 83
* 1 1228
+ 1233 126
= 17 1234
imp 1235 83
all 1236
imp 1237 83
imp 1238 83
imp 1232 1239
imp 1240 83
imp 1241 83
imp 1225 1242
imp 1243 83
imp 1244 83
imp 1182 1245
imp 1246 83
imp 1247 83
all 1248
imp 1249 83
imp 1250 83
all 1251
imp 1252 83
= 111 0
imp 657 1254
* 361 126
+ 1256 1
= 1257 723
imp 1258 83
imp 666 1259
imp 1260 83
imp 1261 83
all 1262
imp 1263 83
imp 662 1264
imp 1265 83
imp 1255 1266
imp 1267 83
+ 361 969
+ 0 971
= 1269 1270
imp 1271 83
all 1272
imp 1273 83
imp 1274 83
all 1275
imp 1276 83
imp 1277 83
= 362 723
imp 1279 83
all 1280
imp 1281 83
= 59 968
imp 1283 83
all 1284
imp 1285 83
= 1 723
imp 372 1287
imp 1286 1288
all 1289
imp 1290 83
imp 1282 1291
imp 1292 83
= 362 968
imp 1294 83
all 1295
imp 1296 83
= 59 1149
imp 1298 83
all 1299
imp 1300 83
= 1 968
imp 372 1302
imp 1301 1303
all 1304
imp 1305 83
imp 1297 1306
imp 1307 83
+ 361 1150
+ 0 1152
= 1309 1310
imp 1311 83
all 1312
imp 1313 83
imp 1314 83
all 1315
imp 1316 83
imp 1317 83
imp 657 932
* 361 723
+ 1320 1
= 1321 968
imp 1322 83
imp 666 1323
imp 1324 83
imp 1325 83
all 1326
imp 1327 83
imp 662 1328
imp 1329 83
imp 1319 1330
imp 1331 83
v n9
= 168 1333
imp 1334 83
all 1335
imp 1336 83
imp 1337 1222
all 1338
all 1339
s 1149
* 1341 5
s 1342
= 478 1343
imp 1344 83
all 1345
imp 1346 83
* 1 1343
+ 1348 111
= 17 1349
imp 1350 83
all 1351
imp 1352 83
imp 1353 83
imp 1347 1354
imp 1355 83
imp 1356 83
imp 1340 1357
imp 1358 83
imp 1359 83
imp 1182 1360
imp 1361 83
imp 1362 83
all 1363
imp 1364 83
imp 1365 83
all 1366
imp 1367 83
* 1183 5
+ 468 1369
* 1183 1
+ 361 1371
= 1370 1372
imp 1373 83
all 1374
imp 1375 83
imp 1376 83
all 1377
imp 1378 83
imp 1379 83
all 1380
imp 1381 83
+ 17 1150
+ 51 1152
= 1383 1384
imp 1385 83
all 1386
imp 1387 83
imp 1388 83
all 1389
imp 1390 83
imp 1382 1391
imp 1391 1382
imp 1393 83
imp 1392 1394
imp 1395 83
imp 1368 1396
imp 1332 1397
imp 1318 1398
imp 1308 1399
= 362 1149
imp 1401 83
all 1402
imp 1403 83
= 59 1183
imp 1405 83
all 1406
imp 1407 83
= 1 1149
imp 372 1409
imp 1408 1410
all 1411
imp 1412 83
imp 1404 1413
imp 1414 83
+ 361 1369
+ 0 1371
= 1416 1417
imp 1418 83
all 1419
imp 1420 83
imp 1421 83
all 1422
imp 1423 83
imp 1424 83
imp 657 450
* 361 17
+ 1427 1
= 1428 1149
imp 1429 83
imp 666 1430
imp 1431 83
imp 1432 83
all 1433
imp 1434 83
imp 662 1435
imp 1436 83
imp 1426 1437
imp 1438 83
= 168 968
imp 1440 83
all 1441
imp 1442 83
imp 1443 1222
all 1444
all 1445
s 729
= 478 1447
imp 1448 83
all 1449
imp 1450 83
* 1 1447
+ 1452 111
= 17 1453
imp 1454 83
all 1455
imp 1456 83
imp 1457 83
imp 1451 1458
imp 1459 83
imp 1460 83
imp 1446 1461
imp 1462 83
imp 1463 83
imp 1182 1464
imp 1465 83
imp 1466 83
all 1467
imp 1468 83
imp 1469 83
all 1470
imp 1471 83
* 1333 5
+ 468 1473
* 1333 1
+ 361 1475
= 1474 1476
imp 1477 83
all 1478
imp 1479 83
imp 1480 83
all 1481
imp 1482 83
imp 1483 83
all 1484
imp 1485 83
+ 17 1369
+ 51 1371
= 1487 1488
imp 1489 83
all 1490
imp 1491 83
imp 1492 83
all 1493
imp 1494 83
imp 1486 1495
imp 1495 1486
imp 1497 83
imp 1496 1498
imp 1499 83
imp 1472 1500
imp 1439 1501
imp 1425 1502
imp 1415 1503
all 1504
= 362 111
imp 1506 83
all 1507
imp 1508 83
= 59 126
imp 1510 83
all 1511
imp 1512 83
imp 372 617
imp 1513 1514
all 1515
imp 1516 83
imp 1509 1517
imp 1518 83
+ 361 699
+ 0 701
= 1520 1521
imp 1522 83
all 1523
imp 1524 83
imp 1525 83
all 1526
imp 1527 83
imp 1528 83
= 1428 111
imp 1530 83
imp 666 1531
imp 1532 83
imp 1533 83
all 1534
imp 1535 83
imp 662 1536
imp 1537 83
imp 1426 1538
imp 1539 83
+ 468 802
+ 361 805
= 1541 1542
imp 1543 83
all 1544
imp 1545 83
imp 1546 83
all 1547
imp 1548 83
imp 1549 83
all 1550
imp 1551 83
+ 51 701
= 710 1553
imp 1554 83
all 1555
imp 1556 83
imp 1557 83
all 1558
imp 1559 83
imp 1552 1560
imp 1560 1552
imp 1562 83
imp 1561 1563
imp 1564 83
imp 1472 1565
imp 1540 1566
imp 1529 1567
imp 1519 1568
all 1569
all 1570
+ 723 699
= 1572 1521
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
all 1577
imp 1578 83
imp 1579 83
* 5 1183
s 1581
+ 1582 1
= 1583 1208
imp 1584 83
all 1585
imp 1586 83
+ 1213 1581
= 126 1588
imp 1589 83
all 1590
imp 1591 83
imp 1592 83
imp 1587 1593
imp 1594 83
imp 1202 1595
imp 1443 1596
all 1597
all 1598
imp 1599 1461
imp 1600 83
imp 1601 83
imp 1182 1602
imp 1603 83
imp 1604 83
all 1605
imp 1606 83
imp 1607 83
all 1608
imp 1609 83
+ 968 805
= 1541 1611
imp 1612 83
all 1613
imp 1614 83
imp 1615 83
all 1616
imp 1617 83
imp 1618 83
all 1619
imp 1620 83
imp 1621 1560
imp 1560 1621
imp 1623 83
imp 1622 1624
imp 1625 83
imp 1610 1626
imp 1540 1627
imp 1580 1628
imp 1519 1629
all 1630
all 1631
all 1632
all 1633
= 362 126
imp 1635 83
all 1636
imp 1637 83
= 59 723
imp 1639 83
all 1640
imp 1641 83
= 1 126
imp 372 1643
imp 1642 1644
all 1645
imp 1646 83
imp 1638 1647
imp 1648 83
+ 968 802
+ 0 805
= 1650 1651
imp 1652 83
all 1653
imp 1654 83
imp 1655 83
all 1656
imp 1657 83
imp 1658 83
= 215 126
imp 1660 83
all 1661
imp 1662 83
+ 51 17
= 1664 111
imp 1663 1665
= 127 51
imp 1667 83
all 1668
imp 1669 83
imp 1670 579
imp 1671 83
imp 1666 1672
imp 1673 83
= 1428 126
imp 1675 83
imp 666 1676
imp 1677 83
imp 1678 83
all 1679
imp 1680 83
imp 662 1681
imp 1682 83
imp 1426 1683
imp 1684 83
* 5 1333
s 1686
+ 1687 1
= 1688 1208
imp 1689 83
all 1690
imp 1691 83
+ 1213 1686
= 126 1693
imp 1694 83
all 1695
imp 1696 83
imp 1697 83
imp 1692 1698
imp 1699 83
imp 1202 1700
imp 1443 1701
all 1702
all 1703
imp 1704 1461
imp 1705 83
imp 1706 83
imp 1182 1707
imp 1708 83
imp 1709 83
all 1710
imp 1711 83
imp 1712 83
all 1713
imp 1714 83
+ 17 802
+ 126 805
= 1716 1717
imp 1718 83
all 1719
imp 1720 83
imp 1721 83
all 1722
imp 1723 83
imp 1724 83
+ 51 805
= 1716 1726
imp 1727 83
all 1728
imp 1729 83
imp 1730 83
all 1731
imp 1732 83
imp 1725 1733
imp 1715 1734
imp 1685 1735
imp 1674 1736
imp 1659 1737
imp 1649 1738
all 1739
all 1740
all 1741
all 1742
all 1743
imp 1744 83
imp 1634 1745
* 167 1149
s 1747
= 7 1748
imp 1749 83
all 1750
imp 1751 83
* 1 1748
+ 1753 5
= 1183 1754
imp 1755 83
all 1756
imp 1757 83
imp 1758 83
imp 1752 1759
imp 1760 83
imp 1761 1202
imp 1443 1762
all 1763
all 1764
imp 1765 83
imp 1460 1766
imp 1767 83
imp 1768 83
all 1769
imp 1770 83
imp 1771 83
all 1772
imp 1773 83
all 1774
all 1775
all 1776
all 1777
imp 1746 83
imp 1779 83
imp 1778 1780
mp 1779 1148 1148
intro 1782
intro 1783
mp 1781 1148 1784
intro 1785
dne 1786
mp 1634 1148 1148
intro 1788
intro 1789
mp 1746 1787 1790
intro 1791
dne 1792
spec 1633 361 1793
spec 1571 126 1794
spec 1505 111 1795
spec 1400 5 1796
mp 1293 1797 1148
= 805 361
imp 1799 83
all 1800
imp 1801 83
+ 525 1
= 1803 361
imp 1804 83
all 1805
imp 1806 83
spec 180 361 1148
+ 723 1
= 1809 361
imp 1810 83
all 1811
imp 1812 83
= 1803 723
imp 1814 83
all 1815
imp 1816 83
= 1803 968
imp 1818 83
all 1819
imp 1820 83
+ 968 1
= 1822 5
imp 1823 83
all 1824
imp 1825 83
= 1803 5
imp 1827 83
all 1828
imp 1829 83
imp 1826 1830
imp 1821 1831
= 1803 17
imp 1833 83
all 1834
imp 1835 83
imp 107 1830
imp 1836 1837
all 1838
spec 124 525 1148
spec 1839 126 1840
spec 1832 361 1841
s 525
+ 1843 1
= 1844 723
imp 1845 83
all 1846
imp 1847 83
= 1803 1843
imp 1849 83
all 1850
imp 1851 83
= 1844 5
imp 1853 83
all 1854
imp 1855 83
imp 1856 1830
imp 1852 1857
spec 1839 1843 1840
spec 1858 126 1859
= 1803 6
imp 1861 83
all 1862
imp 1863 83
imp 366 1864
spec 174 361 1148
spec 1865 525 1866
spec 101 361 1148
mp 529 1867 1868
mp 1852 1860 1869
mp 1848 1870 1148
mp 1817 1842 1871
imp 657 83
= 971 5
imp 1874 83
all 1875
imp 1876 83
imp 191 1826
imp 1877 1878
spec 233 126 1148
spec 1879 361 1880
mp 1802 1881 1148
= 0 361
= 0 1
imp 1884 83
imp 219 1885
spec 188 0 1148
spec 1886 361 1887
spec 238 51 1148
mp 662 1888 1889
= 1 361
refl 361
law 1892
subst 1891 361 0 1148 1893
mp 1883 1890 1894
intro 1895
mp 1873 1882 1896
mp 1813 1872 1897
mp 1807 1808 1898
intro 1899
= 1383 1310
imp 1901 83
all 1902
imp 1903 83
imp 1904 83
all 1905
imp 1906 83
imp 1907 1877
spec 279 126 1148
spec 1908 361 1909
mp 1277 1910 1148
mp 1802 1900 1911
intro 1912
mp 1278 1798 1913
mp 1268 1914 1148
mp 1253 1915 1148
mp 1164 1148 1148
intro 1917
intro 1918
mp 1167 1916 1919
intro 1920
dne 1921
s 1843
s 1923
s 1924
s 1925
= 1926 0
= 51 126
imp 1927 1928
= 215 1926
imp 1930 83
all 1931
imp 1932 83
= 362 1926
imp 1934 83
all 1935
imp 1936 83
* 1926 1
+ 1938 51
= 1939 723
imp 1940 83
all 1941
imp 1942 83
imp 1943 83
imp 1937 1944
imp 1945 83
imp 1933 1946
imp 1947 83
imp 1929 1948
imp 1949 83
imp 1950 83
= 1925 126
imp 1927 1952
+ 1926 1
= 1954 1926
imp 1955 83
all 1956
imp 1957 83
+ 1938 1925
= 1959 723
imp 1960 83
all 1961
imp 1962 83
imp 1963 83
imp 1958 1964
imp 1965 83
imp 1933 1966
imp 1967 83
imp 1953 1968
imp 1969 83
imp 1951 1970
imp 1163 1971
imp 1971 1163
imp 1973 83
imp 1972 1974
= 126 361
imp 1976 83
imp 1891 83
+ 468 147
+ 361 246
= 1979 1980
imp 1981 83
all 1982
imp 1983 83
imp 1984 83
all 1985
imp 1986 83
imp 1987 83
all 1988
imp 1989 83
= 51 1
imp 1927 1991
= 1939 5
imp 1993 83
all 1994
imp 1995 83
imp 1996 83
imp 1937 1997
imp 1998 83
imp 1933 1999
imp 2000 83
imp 1992 2001
imp 2002 83
imp 2003 83
= 1925 1
imp 1927 2005
= 1959 5
imp 2007 83
all 2008
imp 2009 83
imp 2010 83
imp 1958 2011
imp 2012 83
imp 1933 2013
imp 2014 83
imp 2006 2015
imp 2016 83
imp 2004 2017
imp 1990 2018
imp 2018 1990
imp 2020 83
imp 2019 2021
imp 2022 83
imp 1978 2023
imp 379 2024
spec 2025 126 1148
mp 1293 2026 1148
= 1844 525
imp 2028 83
all 2029
imp 2030 83
spec 180 525 1148
= 1809 525
imp 2033 83
all 2034
imp 2035 83
= 1844 968
imp 2037 83
all 2038
imp 2039 83
imp 1826 1856
imp 2040 2041
= 1844 17
imp 2043 83
all 2044
imp 2045 83
imp 107 1856
imp 2046 2047
all 2048
spec 124 1843 1148
spec 2049 126 2050
spec 2042 525 2051
mp 1848 2052 1148
= 8 525
imp 2054 83
all 2055
imp 2056 83
refl 126
law 2058
subst 1287 126 361 1148 2059
subst 2057 361 126 2060 1868
mp 2036 2053 2061
mp 2031 2032 2062
intro 2063
mp 1977 2027 2064
mp 1973 1148 1148
intro 2066
intro 2067
mp 1975 2065 2068
intro 2069
dne 2070
intro 1148
mp 1971 2071 2072
mp 1163 1922 2073
mp 1147 1148 2074
imp 1138 83
= 1131 1140
imp 2077 83
all 2078
imp 2079 83
imp 2080 83
all 2081
imp 2082 83
+ 525 1152
= 1151 2084
imp 2085 83
all 2086
imp 2087 83
imp 2088 83
all 2089
imp 2090 83
imp 2091 83
all 2092
imp 2093 83
imp 657 190
+ 1083 1
= 2096 525
imp 2097 83
imp 666 2098
imp 2099 83
imp 2100 83
all 2101
imp 2102 83
imp 662 2103
imp 2104 83
imp 2095 2105
imp 2106 83
= 69 684
imp 2108 83
all 2109
imp 2110 83
+ 525 1475
= 1474 2112
imp 2113 83
all 2114
imp 2115 83
imp 2116 83
all 2117
imp 2118 83
imp 2119 83
all 2120
imp 2121 83
* 525 5
+ 468 2123
* 525 1
+ 1333 2125
= 2124 2126
imp 2127 83
all 2128
imp 2129 83
imp 2130 83
all 2131
imp 2132 83
imp 2133 83
all 2134
imp 2135 83
imp 2122 2136
imp 2136 2122
imp 2138 83
imp 2137 2139
imp 2140 83
imp 2111 2141
imp 2141 2111
imp 2143 83
imp 2142 2144
imp 2145 83
imp 2146 83
imp 2107 2147
imp 2148 83
imp 2149 83
imp 1439 2150
imp 2151 83
imp 2152 83
all 2153
imp 2154 83
imp 2155 83
all 2156
= 126 525
imp 2158 83
= 525 361
imp 2160 83
= 723 361
imp 2162 83
= 723 1
imp 2164 83
= 1428 1183
imp 2166 83
imp 666 2167
imp 2168 83
imp 2169 83
all 2170
imp 2171 83
imp 662 2172
imp 2173 83
imp 1426 2174
imp 2175 83
= 2096 111
imp 2177 83
imp 666 2178
imp 2179 83
imp 2180 83
all 2181
imp 2182 83
imp 662 2183
imp 2184 83
imp 2095 2185
imp 2186 83
v n10
* 2188 5
+ 468 2189
* 2188 1
+ 723 2191
= 2190 2192
imp 2193 83
all 2194
imp 2195 83
imp 2196 83
all 2197
imp 2198 83
imp 2199 83
all 2200
imp 2201 83
+ 2188 805
= 1541 2203
imp 2204 83
all 2205
imp 2206 83
imp 2207 83
all 2208
imp 2209 83
imp 2210 83
all 2211
imp 2212 83
imp 2202 2213
imp 2213 2202
imp 2215 83
imp 2214 2216
imp 2217 83
imp 2111 2218
imp 2218 2111
imp 2220 83
imp 2219 2221
imp 2222 83
imp 2223 83
imp 2187 2224
imp 2225 83
imp 2226 83
imp 2176 2227
imp 2228 83
imp 2229 83
all 2230
imp 2231 83
imp 2232 83
all 2233
imp 2234 83
imp 2165 2235
imp 1978 2236
imp 2163 2237
imp 379 2238
imp 1308 2239
= 5 361
imp 2241 83
+ 468 969
+ 723 971
= 2243 2244
imp 2245 83
all 2246
imp 2247 83
imp 2248 83
all 2249
imp 2250 83
imp 2251 83
all 2252
imp 2253 83
imp 2254 1621
imp 1621 2254
imp 2256 83
imp 2255 2257
imp 2258 83
imp 2111 2259
imp 2259 2111
imp 2261 83
imp 2260 2262
imp 2263 83
imp 2264 83
imp 2187 2265
imp 2266 83
imp 2267 83
imp 1685 2268
imp 2269 83
imp 2270 83
all 2271
imp 2272 83
imp 2273 83
all 2274
imp 2275 83
imp 186 2276
imp 1978 2277
imp 2242 2278
imp 379 2279
imp 519 2280
all 2281
spec 2282 126 1148
spec 2240 525 2283
mp 1293 2284 1148
mp 540 2285 1148
mp 1977 2286 2064
= 361 525
= 1803 525
imp 2289 83
all 2290
imp 2291 83
= 361 1
imp 2293 83
imp 1830 2294
spec 188 361 1148
spec 2295 525 2296
spec 91 525 1148
mp 2292 2297 2298
refl 525
law 2300
subst 534 525 361 1148 2301
mp 2288 2299 2302
intro 2303
mp 2161 2287 2304
subst 1287 126 525 1148 2059
subst 2057 525 126 2306 2298
mp 2036 2053 2307
mp 2031 2032 2308
intro 2309
mp 2159 2305 2310
= 667 968
imp 2312 83
all 2313
imp 2314 83
= 968 1098
imp 2316 83
all 2317
imp 2318 83
spec 1110 723 1148
mp 2319 2320 1148
= 968 684
imp 2322 83
all 2323
imp 2324 83
imp 2325 2315
imp 2315 2325
imp 2327 83
imp 2326 2328
spec 697 723 1148
mp 2326 1148 1148
intro 2331
intro 2332
mp 2329 2330 2333
intro 2334
dne 2335
= 69 1
= 969 1
* 723 51
spec 53 723 1148
= 969 971
= 51 0
imp 657 2342
* 361 51
+ 2344 1
= 2345 525
imp 2346 83
imp 666 2347
imp 2348 83
imp 2349 83
all 2350
imp 2351 83
imp 662 2352
imp 2353 83
imp 2343 2354
imp 2355 83
= 1428 525
imp 2357 83
imp 666 2358
imp 2359 83
imp 2360 83
all 2361
imp 2362 83
imp 662 2363
imp 2364 83
imp 1426 2365
imp 2366 83
imp 2107 103
imp 2367 2368
all 2369
= 590 525
imp 2371 83
imp 588 2372
imp 2373 83
imp 2374 83
all 2375
imp 2376 83
imp 584 2377
imp 2378 83
imp 580 2379
imp 2380 83
= 1113 525
imp 2382 83
imp 588 2383
imp 2384 83
imp 2385 83
all 2386
imp 2387 83
imp 584 2388
imp 2389 83
imp 1112 2390
imp 2391 83
imp 2392 103
imp 2381 2393
all 2394
all 2395
spec 1129 525 1148
spec 2396 361 2397
spec 2370 1 2398
spec 2369 51 2399
mp 2107 2400 1148
= 362 361
imp 2402 83
all 2403
imp 2404 83
+ 2344 51
= 2406 525
imp 2407 83
imp 2405 2408
imp 2409 83
imp 2349 2356
imp 2100 2367
all 2412
= 565 525
imp 2414 83
imp 564 2415
imp 2416 83
imp 2417 2381
all 2418
all 2419
spec 605 525 1148
spec 2420 361 2421
spec 2413 51 2422
spec 2411 51 2423
spec 91 361 1148
mp 2405 1148 2425
= 2406 1
+ 51 51
+ 51 2428
= 525 1
+ 2428 51
+ 2428 1
+ 51 215
= 2432 2433
+ 51 5
+ 2435 1
+ 51 8
= 2436 2437
all 2438
spec 23 51 1148
spec 2439 51 2440
spec 2434 51 2441
s 2428
= 1 2431
= 2431 1
+ 2428 0
s 2446
= 2447 192
add0 2428
law 2449
refl 2447
law 2451
subst 2448 2446 2428 2450 2452
addS 2428 0
law 2454
subst 2445 2447 2443 2453 2455
refl 2431
law 2457
subst 2444 2431 2443 2456 2458
= 525 192
= 1 2428
= 2428 1
+ 51 0
s 2463
= 2464 192
add0 51
law 2466
refl 2464
law 2468
subst 2465 2463 51 2467 2469
addS 51 0
law 2471
subst 2462 2464 361 2470 2472
refl 2428
law 2474
subst 2461 2428 361 2473 2475
subst 2460 361 2428 2476 2301
subst 2430 2443 2431 2459 2477
subst 2430 2431 2429 2442 2478
subst 534 525 2429 2479 2301
+ 1 51
= 2406 2481
= 2344 1
* 2428 51
= 2484 1
+ 287 287
= 2486 1
+ 51 287
= 2488 215
spec 56 51 1148
refl 2488
law 2491
subst 2489 287 51 2490 2492
+ 1 287
= 2486 2494
refl 2486
law 2496
subst 2495 287 51 2490 2497
subst 2487 2488 2428 2493 2498
* 2428 1
+ 55 55
= 2500 2501
* 2435 1
+ 55 59
= 2503 2504
all 2505
spec 80 51 1148
spec 2506 51 2507
spec 2502 51 2508
subst 2485 2486 2428 2499 2509
= 2344 52
refl 2344
law 2512
subst 2511 361 2428 2476 2513
subst 2483 2484 2428 2510 2514
refl 2406
law 2516
subst 2482 2344 2428 2515 2517
subst 2427 2431 2429 2442 2518
subst 2427 2429 525 2480 2519
mp 2407 2426 2520
intro 2521
mp 2410 2424 2522
mp 2356 2401 2523
refl 805
law 2525
subst 2341 1 51 2524 2526
subst 2338 2339 723 2340 2527
= 69 64
= 723 0
imp 657 2530
* 361 968
+ 2532 1
= 2533 1149
imp 2534 83
imp 666 2535
imp 2536 83
imp 2537 83
all 2538
imp 2539 83
imp 662 2540
imp 2541 83
imp 2531 2542
imp 2543 83
imp 657 579
* 361 111
+ 2546 1
= 2547 1183
imp 2548 83
imp 666 2549
imp 2550 83
imp 2551 83
all 2552
imp 2553 83
imp 662 2554
imp 2555 83
imp 2545 2556
imp 2557 83
= 2096 1183
imp 2559 83
imp 666 2560
imp 2561 83
imp 2562 83
all 2563
imp 2564 83
imp 662 2565
imp 2566 83
imp 2095 2567
imp 2568 83
imp 2569 764
imp 2558 2570
= 1428 1333
imp 2572 83
imp 666 2573
imp 2574 83
imp 2575 83
all 2576
imp 2577 83
imp 662 2578
imp 2579 83
imp 1426 2580
imp 2581 83
= 2096 1333
imp 2583 83
imp 666 2584
imp 2585 83
imp 2586 83
all 2587
imp 2588 83
imp 662 2589
imp 2590 83
imp 2095 2591
imp 2592 83
imp 2593 103
imp 2582 2594
all 2595
= 590 2188
imp 2597 83
imp 588 2598
imp 2599 83
imp 2600 83
all 2601
imp 2602 83
imp 584 2603
imp 2604 83
imp 580 2605
imp 2606 83
= 1113 2188
imp 2608 83
imp 588 2609
imp 2610 83
imp 2611 83
all 2612
imp 2613 83
imp 584 2614
imp 2615 83
imp 1112 2616
imp 2617 83
imp 2618 103
imp 2607 2619
all 2620
all 2621
spec 1129 968 1148
spec 2622 361 2623
spec 2596 5 2624
spec 2571 723 2625
mp 1439 2626 1148
mp 2544 2627 1148
refl 59
law 2629
subst 2529 5 723 2628 2630
subst 2337 805 723 2528 2631
mp 2143 1148 1148
intro 2633
intro 2634
mp 2145 1148 2635
intro 2636
dne 2637
+ 287 2123
+ 1183 2125
= 2639 2640
imp 2641 83
all 2642
imp 2643 83
imp 2644 83
all 2645
imp 2646 83
spec 2134 51 1148
+ 17 2125
= 2639 2649
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
refl 968
law 2657
+ 17 2123
= 2659 2126
imp 2660 83
all 2661
imp 2662 83
imp 2663 83
all 2664
imp 2665 83
= 1 287
refl 287
law 2668
subst 2667 287 51 2490 2669
= 525 0
= 51 968
imp 2671 2672
= 215 525
imp 2674 83
all 2675
imp 2676 83
+ 2125 51
= 2678 1149
imp 2679 83
all 2680
imp 2681 83
imp 2682 83
imp 529 2683
imp 2684 83
imp 2677 2685
imp 2686 83
imp 2673 2687
imp 2688 83
imp 2671 1409
= 7 525
imp 2691 83
all 2692
imp 2693 83
+ 2125 5
= 2695 1183
imp 2696 83
all 2697
imp 2698 83
imp 2699 83
imp 2694 2700
imp 2701 83
imp 2677 2702
imp 2703 83
imp 2690 2704
imp 2705 83
imp 2706 2666
= 1 1183
imp 450 2708
= 637 1333
imp 2710 83
all 2711
imp 2712 83
imp 2713 83
imp 298 2714
imp 2715 83
imp 404 2716
imp 2717 83
imp 2709 2718
imp 2719 83
+ 2188 246
= 269 2721
imp 2722 83
all 2723
imp 2724 83
imp 2725 83
all 2726
imp 2727 83
imp 2720 2728
all 2729
spec 799 968 1148
spec 2730 525 2731
spec 2707 51 2732
mp 2689 2733 1148
subst 2666 51 287 2670 2734
subst 2656 968 968 2658 2735
mp 2647 2648 2736
intro 2737
intro 2738
mp 2137 1148 2739
mp 2138 2740 2072
intro 2741
mp 2141 2638 2742
subst 688 59 723 2632 2743
mp 2325 2336 2744
mp 2315 2321 2745
intro 2746
mp 2146 1148 1148
intro 2748
intro 2749
mp 2148 1148 2750
intro 2751
dne 2752
mp 2146 2747 2753
intro 2754
mp 2107 1148 1148
intro 2756
intro 2757
mp 2148 1148 2758
intro 2759
dne 2760
mp 2107 2755 2761
intro 2762
mp 2149 1148 1148
intro 2764
intro 2765
mp 2151 1148 2766
intro 2767
dne 2768
mp 2149 2763 2769
intro 2770
mp 1439 1148 1148
intro 2772
intro 2773
mp 2151 1148 2774
intro 2775
dne 2776
mp 1439 2771 2777
intro 2778
mp 2152 2779 1148
mp 83 1148 2780
intro 2781
gen 2782
mp 2154 1148 2783
intro 2784
dne 2785
mp 83 1148 2786
intro 2787
gen 2788
mp 2157 2311 2789
intro 2790
dne 2791
intro 2792
imp 2094 2083
imp 2083 2094
imp 2795 83
imp 2794 2796
* 5 525
s 2798
+ 2799 1
= 2800 1208
imp 2801 83
all 2802
imp 2803 83
+ 1213 2798
= 126 2805
imp 2806 83
all 2807
imp 2808 83
imp 2809 83
imp 2804 2810
imp 2811 83
imp 1202 2812
imp 1187 2813
all 2814
all 2815
= 478 1228
imp 2817 83
all 2818
imp 2819 83
+ 1233 111
= 17 2821
imp 2822 83
all 2823
imp 2824 83
imp 2825 83
imp 2820 2826
imp 2827 83
imp 2828 83
imp 2816 2829
imp 2830 83
imp 2831 83
imp 1182 2832
imp 2833 83
imp 2834 83
all 2835
imp 2836 83
imp 2837 83
all 2838
imp 2839 83
+ 525 969
= 2841 1270
imp 2842 83
all 2843
imp 2844 83
imp 2845 83
all 2846
imp 2847 83
imp 2848 83
+ 525 1150
= 2850 1310
imp 2851 83
all 2852
imp 2853 83
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
imp 1337 2813
all 2859
all 2860
imp 2861 1357
imp 2862 83
imp 2863 83
imp 1182 2864
imp 2865 83
imp 2866 83
all 2867
imp 2868 83
imp 2869 83
all 2870
imp 2871 83
+ 525 1371
= 1370 2873
imp 2874 83
all 2875
imp 2876 83
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
imp 2883 1391
imp 1391 2883
imp 2885 83
imp 2884 2886
imp 2887 83
imp 2872 2888
imp 1332 2889
imp 2858 2890
imp 1308 2891
+ 525 1369
= 2893 1417
imp 2894 83
all 2895
imp 2896 83
imp 2897 83
all 2898
imp 2899 83
imp 2900 83
imp 1443 2813
all 2902
all 2903
imp 2904 1461
imp 2905 83
imp 2906 83
imp 1182 2907
imp 2908 83
imp 2909 83
all 2910
imp 2911 83
imp 2912 83
all 2913
imp 2914 83
imp 2122 1495
imp 1495 2122
imp 2917 83
imp 2916 2918
imp 2919 83
imp 2915 2920
imp 1439 2921
imp 2901 2922
imp 1415 2923
all 2924
+ 525 699
= 2926 1521
imp 2927 83
all 2928
imp 2929 83
imp 2930 83
all 2931
imp 2932 83
imp 2933 83
+ 525 805
= 1541 2935
imp 2936 83
all 2937
imp 2938 83
imp 2939 83
all 2940
imp 2941 83
imp 2942 83
all 2943
imp 2944 83
imp 2945 1560
imp 1560 2945
imp 2947 83
imp 2946 2948
imp 2949 83
imp 2915 2950
imp 1540 2951
imp 2934 2952
imp 1519 2953
all 2954
all 2955
spec 1633 525 1793
spec 2956 126 2957
spec 2925 111 2958
spec 2892 1 2959
mp 1293 2960 1148
= 805 525
imp 2962 83
all 2963
imp 2964 83
imp 2671 83
spec 1879 525 1880
mp 2965 2967 1148
= 0 525
spec 1886 525 1887
spec 238 361 1148
mp 2677 2970 2971
subst 534 525 0 1148 2301
mp 2969 2972 2973
intro 2974
mp 2966 2968 2975
mp 2036 2053 2976
mp 2031 2032 2977
intro 2978
spec 1908 525 1909
mp 2848 2980 1148
mp 2965 2979 2981
intro 2982
mp 2849 2961 2983
mp 1268 2984 1148
mp 2840 2985 1148
mp 2795 1148 1148
intro 2987
intro 2988
mp 2797 2986 2989
intro 2990
dne 2991
mp 2083 2992 1148
mp 2094 2793 2993
intro 2994
= 1664 126
imp 938 2996
= 1809 51
imp 2998 83
all 2999
imp 3000 83
imp 3001 579
imp 3002 83
imp 2997 3003
imp 3004 83
= 215 968
imp 3006 83
all 3007
imp 3008 83
+ 51 111
= 3010 723
imp 3009 3011
= 1822 51
imp 3013 83
all 3014
imp 3015 83
imp 3016 1254
imp 3017 83
imp 3012 3018
imp 3019 83
+ 723 1152
= 1383 3021
imp 3022 83
all 3023
imp 3024 83
imp 3025 83
all 3026
imp 3027 83
imp 3028 83
imp 3029 1391
imp 2872 3030
imp 1332 3031
imp 3020 3032
imp 2858 3033
imp 1308 3034
= 215 1149
imp 3036 83
all 3037
imp 3038 83
+ 51 126
= 3040 968
imp 3039 3041
+ 1149 1
= 3043 51
imp 3044 83
all 3045
imp 3046 83
imp 3047 932
imp 3048 83
imp 3042 3049
imp 3050 83
+ 968 1371
= 1487 3052
imp 3053 83
all 3054
imp 3055 83
imp 3056 83
all 3057
imp 3058 83
imp 3059 83
imp 3060 1495
imp 2915 3061
imp 1439 3062
imp 3051 3063
imp 2901 3064
imp 1415 3065
all 3066
= 362 1183
imp 3068 83
all 3069
imp 3070 83
= 59 1333
imp 3072 83
all 3073
imp 3074 83
imp 372 2708
imp 3075 3076
all 3077
imp 3078 83
imp 3071 3079
imp 3080 83
+ 525 1473
+ 0 1475
= 3082 3083
imp 3084 83
all 3085
imp 3086 83
imp 3087 83
all 3088
imp 3089 83
imp 3090 83
= 215 1183
imp 3092 83
all 3093
imp 3094 83
= 1664 1149
imp 3095 3096
+ 1183 1
= 3098 51
imp 3099 83
all 3100
imp 3101 83
imp 3102 579
imp 3103 83
imp 3097 3104
imp 3105 83
+ 17 1473
+ 126 1475
= 3107 3108
imp 3109 83
all 3110
imp 3111 83
imp 3112 83
all 3113
imp 3114 83
imp 3115 83
+ 51 1475
= 3107 3117
imp 3118 83
all 3119
imp 3120 83
imp 3121 83
all 3122
imp 3123 83
imp 3116 3124
imp 2915 3125
imp 2176 3126
imp 3106 3127
imp 3091 3128
imp 3081 3129
all 3130
all 3131
+ 525 802
= 3133 1651
imp 3134 83
all 3135
imp 3136 83
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
imp 2915 1734
imp 1685 3142
imp 1674 3143
imp 3141 3144
imp 1649 3145
all 3146
all 3147
all 3148
mp 1744 1148 1148
intro 3150
intro 3151
mp 1746 1787 3152
intro 3153
dne 3154
spec 1743 525 3155
spec 3149 126 3156
spec 3132 17 3157
spec 3067 111 3158
spec 3035 1 3159
mp 1293 3160 1148
mp 2849 3161 2983
mp 3005 3162 1148
mp 1268 3163 1148
mp 2840 3164 1148
mp 2076 3165 1148
mp 2083 2995 3166
intro 3167
dne 3168
mp 1138 1148 3169
intro 3170
mp 1138 1148 1148
intro 3172
mp 2076 3171 3173
intro 3174
dne 3175
mp 1138 2075 3176
intro 3177
intro 3178
intro 3179
intro 3180
intro 3181
intro 3182
intro 3183
intro 3184
intro 3185
intro 3186
gen 3187
gen 3188
gen 3189
gen 3190
gen 3191
intro 3192
intro 3193
intro 3194
intro 3195
imp 579 83
mp 598 1148 1148
intro 3198
intro 3199
mp 600 1148 3200
intro 3201
dne 3202
= 0 17
imp 3204 83
= 2 111
imp 3206 83
all 3207
imp 3208 83
imp 1885 219
imp 96 3210
spec 209 0 1148
spec 3211 17 3212
spec 96 17 1148
mp 3209 3213 3214
refl 0
law 3216
subst 190 0 17 1148 3217
mp 579 1148 3218
intro 3219
mp 3205 3215 3220
mp 584 3203 3221
= 146 723
imp 3223 83
imp 757 3224
imp 3225 83
imp 3226 83
all 3227
imp 1254 450
imp 3228 83
imp 1663 3230
imp 3231 83
imp 3229 3232
mp 3231 1148 1148
intro 3234
intro 3235
mp 3233 1148 3236
intro 3237
dne 3238
= 0 111
imp 3240 83
= 2 126
imp 3242 83
all 3243
imp 3244 83
spec 3211 111 3212
spec 96 111 1148
mp 3245 3246 3247
subst 190 0 111 1148 3217
mp 1254 1148 3249
intro 3250
mp 3241 3248 3251
mp 1663 3239 3252
= 111 17
imp 3254 186
+ 748 5
= 3256 723
imp 3257 83
imp 942 3258
imp 3259 83
= 478 968
imp 3261 83
all 3262
imp 3263 83
* 723 126
+ 3265 17
= 3266 968
imp 3267 83
imp 3264 3268
imp 3269 83
= 7 968
imp 3271 83
all 3272
imp 3273 83
* 723 111
+ 3275 1
= 3276 968
imp 3277 83
imp 3274 3278
imp 3279 83
= 126 111
imp 3281 765
imp 3282 83
imp 3280 3283
imp 3270 3284
= 396 1149
imp 3286 83
all 3287
imp 3288 83
* 968 723
+ 3290 111
= 3291 1149
imp 3292 83
imp 3289 3293
imp 3294 83
= 7 1149
imp 3296 83
all 3297
imp 3298 83
+ 969 1
= 3300 1149
imp 3301 83
imp 3299 3302
imp 3303 83
= 723 5
= 111 1
imp 3306 83
imp 3305 3307
imp 3308 83
imp 3304 3309
imp 3295 3310
all 3311
= 478 1183
imp 3313 83
all 3314
imp 3315 83
* 1149 968
+ 3317 17
= 3318 1183
imp 3319 83
imp 3316 3320
imp 3321 83
= 7 1183
imp 3323 83
all 3324
imp 3325 83
+ 1150 1
= 3327 1183
imp 3328 83
imp 3326 3329
imp 3330 83
= 968 5
imp 3332 765
imp 3333 83
imp 3331 3334
imp 3322 3335
all 3336
all 3337
= 478 1333
imp 3339 83
all 3340
imp 3341 83
* 1183 111
+ 3343 17
= 3344 1333
imp 3345 83
imp 3342 3346
imp 3347 83
= 7 1333
imp 3349 83
all 3350
imp 3351 83
+ 1369 1
= 3353 1333
imp 3354 83
imp 3352 3355
imp 3356 83
imp 3357 767
imp 3348 3358
all 3359
all 3360
all 3361
= 749 2188
imp 3363 83
imp 747 3364
imp 3365 83
= 758 2188
imp 3367 83
imp 757 3368
imp 3369 83
imp 3370 767
imp 3366 3371
all 3372
all 3373
all 3374
all 3375
spec 774 723 1148
spec 3376 126 3377
spec 3362 111 3378
spec 3338 5 3379
spec 3312 17 3380
spec 3285 1 3381
mp 3260 3382 1148
mp 3226 3383 1148
mp 3254 1148 1148
intro 3385
intro 3386
mp 3255 3384 3387
intro 3388
dne 3389
intro 3390
mp 3223 1148 1148
intro 3392
intro 3393
mp 3225 1148 3394
intro 3395
dne 3396
mp 3223 3391 3397
intro 3398
mp 757 1148 1148
intro 3400
intro 3401
mp 3225 1148 3402
intro 3403
dne 3404
mp 757 3399 3405
intro 3406
mp 3226 3407 1148
mp 3254 1148 3408
intro 3409
gen 3410
mp 3228 3253 3411
intro 3412
dne 3413
intro 3414
mp 591 1148 1148
intro 3416
intro 3417
mp 593 1148 3418
intro 3419
dne 3420
mp 591 3415 3421
intro 3422
mp 588 1148 1148
intro 3424
intro 3425
mp 593 1148 3426
intro 3427
dne 3428
mp 588 3423 3429
intro 3430
mp 594 3431 1148
mp 37 1148 3432
intro 3433
gen 3434
mp 596 3222 3435
intro 3436
dne 3437
mp 103 1148 3438
intro 3439
mp 1112 1148 1148
intro 3441
intro 3442
mp 1123 1148 3443
intro 3444
dne 3445
mp 579 3446 1148
refl 1
law 3448
subst 373 1 0 3447 3449
mp 580 1148 1148
intro 3451
intro 3452
mp 600 1148 3453
intro 3454
dne 3455
mp 579 3456 1148
subst 764 0 1 3450 3457
mp 103 1148 3458
intro 3459
mp 3197 3440 3460
intro 3461
dne 3462
intro 3463
intro 3464
gen 3465
gen 3466
gen 3467
gen 3468
mp 1130 3196 3469
intro 3470
spec 1107 1 1148
mp 1104 1148 1148
intro 3473
intro 3474
mp 1106 3472 3475
intro 3476
dne 3477
mp 1102 3478 1148
spec 697 1 1148
mp 694 1148 1148
intro 3481
intro 3482
mp 696 3480 3483
intro 3484
dne 3485
mp 692 3486 1148
mp 688 3479 3487
intro 3488
intro 3489
gen 3490
mp 1111 3471 3491
intro 3492
= 2096 17
imp 3494 83
imp 666 3495
imp 3496 83
imp 3497 83
all 3498
imp 3499 83
imp 662 3500
imp 3501 83
imp 2095 3502
imp 3503 83
imp 3504 83
all 3505
spec 615 1 1148
spec 614 361 3507
= 17 1098
imp 3509 83
all 3510
imp 3511 83
imp 657 513
= 668 111
imp 3514 83
all 3515
imp 3516 83
imp 3517 83
imp 666 3518
imp 3519 83
imp 662 3520
imp 3521 83
imp 3513 3522
imp 3523 83
imp 3524 83
all 3525
imp 1058 83
all 3527
imp 3528 83
spec 652 5 1148
spec 3529 361 3530
= 111 1098
imp 3532 83
all 3533
imp 3534 83
= 17 1084
spec 3533 5 1148
+ 1427 51
= 1 3538
= 3538 1
= 2547 126
imp 3541 83
imp 666 3542
imp 3543 83
imp 3544 83
all 3545
imp 3546 83
imp 662 3547
imp 3548 83
imp 2545 3549
imp 3550 83
imp 657 617
= 668 126
imp 3553 83
all 3554
imp 3555 83
imp 3556 83
imp 666 3557
imp 3558 83
imp 662 3559
imp 3560 83
imp 3552 3561
imp 3562 83
imp 3563 1530
imp 3551 3564
= 1428 723
imp 3566 83
imp 666 3567
imp 3568 83
imp 3569 83
all 3570
imp 3571 83
imp 662 3572
imp 3573 83
imp 1426 3574
imp 3575 83
imp 657 1643
= 668 723
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
imp 666 3582
imp 3583 83
imp 662 3584
imp 3585 83
imp 3577 3586
imp 3587 83
= 2096 126
imp 3588 3589
imp 3576 3590
all 3591
= 590 968
imp 3593 83
imp 588 3594
imp 3595 83
imp 3596 83
all 3597
imp 3598 83
imp 584 3599
imp 3600 83
imp 580 3601
imp 3602 83
imp 579 1287
= 619 968
imp 3605 83
all 3606
imp 3607 83
imp 3608 83
imp 564 3609
imp 3610 83
imp 584 3611
imp 3612 83
imp 3604 3613
imp 3614 83
= 565 723
imp 3615 3616
imp 3603 3617
all 3618
all 3619
spec 787 17 1148
spec 3620 361 3621
spec 3592 5 3622
spec 3565 1 3623
mp 1540 3624 1148
mp 3524 3625 1148
= 3538 1428
imp 3563 371
= 111 684
imp 3629 83
all 3630
imp 3631 83
imp 3632 83
all 3628
imp 3633 3634
imp 3634 3633
imp 3636 83
imp 3635 3637
spec 1081 17 1148
mp 3635 1148 1148
intro 3640
intro 3641
mp 3638 3639 3642
intro 3643
dne 3644
mp 3633 3645 1148
spec 3628 1 3646
mp 3524 3647 1148
subst 373 1 51 3648 3449
refl 1084
law 3650
subst 3627 51 1 3649 3651
subst 3540 2096 17 3626 3652
subst 3539 1084 17 3653 3651
mp 3536 3537 3654
intro 3655
mp 3535 1148 3656
intro 3657
gen 3658
mp 3526 3531 3659
intro 3660
dne 3661
mp 3512 1148 3662
intro 3663
gen 3664
mp 3506 3508 3665
intro 3666
dne 3667
intro 3668
mp 1103 1148 3669
= 17 684
imp 3671 83
all 3672
imp 3673 83
imp 3674 83
refl 5
law 3676
subst 513 5 1098 1148 3677
spec 1096 1 1148
subst 1074 1098 5 3678 3679
mp 3675 1148 3680
intro 3681
gen 3682
mp 1101 1148 3683
intro 3684
dne 3685
intro 3686
mp 1104 3670 3687
intro 3688
gen 3689
mp 1108 3493 3690
intro 3691
spec 1090 1 1148
imp 1095 1089
imp 1089 1095
imp 3695 83
imp 3694 3696
spec 697 1098 1148
mp 3694 1148 1148
intro 3699
intro 3700
mp 3697 3698 3701
intro 3702
dne 3703
mp 1095 3704 1148
mp 1089 3693 3705
intro 3706
gen 3707
mp 1097 3692 3708
intro 3709
= 667 3538
imp 3711 83
spec 1087 5 1148
spec 3712 1 3713
mp 1085 3714 1148
mp 83 1148 3715
intro 3716
gen 3717
mp 1087 1148 3718
intro 3719
dne 3720
intro 3721
gen 3722
mp 1091 3710 3723
intro 3724
imp 203 83
s 3538
+ 3727 1
= 3728 3538
imp 3729 83
all 3730
imp 3731 83
spec 180 1084 1148
+ 3538 1
= 3734 3538
imp 3735 83
all 3736
imp 3737 83
+ 2546 51
s 3739
+ 3740 1
= 3741 3739
imp 3742 83
all 3743
imp 3744 83
+ 3739 1
= 3746 5
imp 3747 83
all 3748
imp 3749 83
= 3741 5
imp 3751 83
all 3752
imp 3753 83
imp 3750 3754
imp 3745 3755
+ 1256 51
s 3757
+ 3758 1
= 3759 17
imp 3760 83
all 3761
imp 3762 83
= 3759 5
imp 3764 83
all 3765
imp 3766 83
imp 107 3767
imp 3763 3768
all 3769
s 1084
spec 124 3771 1148
spec 3770 1084 3772
spec 3756 1084 3773
* 361 167
+ 3775 1
= 3776 3538
imp 3777 83
all 3778
imp 3779 83
= 3728 3775
imp 3781 83
all 3782
imp 3783 83
* 361 335
= 3741 3785
imp 3786 83
all 3787
imp 3788 83
+ 3785 1
= 3790 5
imp 3791 83
all 3792
imp 3793 83
imp 3794 3754
imp 3789 3795
* 361 6
spec 3770 3797 3772
spec 3796 1084 3798
= 3771 3797
= 3727 1
imp 3801 3754
spec 109 3771 1148
spec 3802 3797 3803
+ 5 5
+ 51 3805
+ 51 3806
= 1 3775
= 3775 1
* 2428 2435
* 2428 1664
= 3811 1
+ 2435 2435
+ 1664 1664
= 3814 1
+ 5 2435
+ 51 3816
+ 17 1664
+ 51 3818
= 3819 215
+ 17 215
+ 51 25
= 3821 3822
+ 111 8
+ 5 112
= 3824 3825
all 3826
spec 34 5 1148
spec 3827 51 3828
spec 3823 5 3829
refl 3817
law 3831
subst 3820 3816 3806 3830 3832
+ 1664 1
= 3834 3822
spec 2439 5 2440
spec 3835 2435 3836
subst 3815 3817 3807 3833 3837
* 51 2435
+ 3839 3839
* 51 1664
+ 3841 3841
= 3842 1
+ 2435 3839
+ 1664 3841
= 3845 3834
= 3841 1
+ 287 1168
* 51 17
+ 287 3849
= 3850 1
+ 51 1168
+ 51 3849
= 3853 215
spec 56 5 1148
refl 3852
law 3856
subst 3854 1168 5 3855 3857
+ 1 3849
= 3850 3859
refl 3848
law 3861
subst 3860 287 51 2490 3862
subst 3851 3852 2435 3858 3863
* 51 215
+ 287 55
= 3865 3866
* 51 8
+ 1168 55
= 3868 3869
all 3870
spec 74 51 1148
spec 3871 51 3872
spec 3867 5 3873
subst 3847 3848 2435 3864 3874
refl 3844
law 3876
subst 3846 3839 2435 3875 3877
+ 1 3841
= 3842 3879
refl 3840
law 3881
subst 3880 3839 2435 3875 3882
subst 3843 3844 3813 3878 3883
spec 2502 2435 2508
subst 3812 3840 3813 3884 3885
subst 3812 3813 3807 3838 3886
* 2428 6
* 2428 167
= 3889 2500
= 167 1
+ 5 51
= 25 42
spec 15 5 1148
spec 3893 51 3894
+ 17 51
= 1 3896
= 3896 1
+ 5 0
s 3899
+ 17 0
s 3901
= 3902 192
add0 5
law 3904
refl 3900
law 3906
subst 3903 3899 5 3905 3907
addS 5 0
law 3909
subst 3898 3900 6 3908 3910
refl 3892
law 3912
subst 3897 3892 6 3911 3913
subst 3891 3892 2435 3895 3914
refl 3888
law 3916
subst 3890 6 2435 3915 3917
* 1 167
= 3775 3919
refl 3797
law 3921
subst 3920 361 2428 2476 3922
subst 3809 3888 3810 3918 3923
subst 3809 3810 3807 3887 3924
subst 3808 3797 3807 3925 3922
+ 3806 51
+ 17 17
+ 51 3928
+ 3929 51
= 3930 1
+ 3805 51
+ 51 3932
+ 3928 51
+ 51 3934
= 3935 215
= 3934 1
+ 5 3892
+ 17 3896
= 3939 25
refl 3938
law 3941
subst 3940 3892 2435 3895 3942
+ 3928 1
+ 17 25
= 3944 3945
= 158 3824
all 3947
spec 23 5 1148
spec 3948 5 3949
spec 3946 51 3950
subst 3937 3938 3816 3943 3951
subst 3937 3816 3806 3830 3952
refl 3933
law 3954
subst 3936 3932 3806 3953 3955
+ 3929 1
+ 51 3944
= 3957 3958
spec 2439 3805 2440
spec 3959 51 3960
subst 3931 3933 3807 3956 3961
s 3806
= 1 3930
+ 3806 0
s 3965
+ 3929 0
s 3967
= 3968 192
add0 3806
law 3970
refl 3966
law 3972
subst 3969 3965 3806 3971 3973
addS 3806 0
law 3975
subst 3931 3966 3963 3974 3976
refl 3927
law 3978
subst 3964 3927 3963 3977 3979
= 3727 192
= 3538 2481
= 1427 1
* 2428 5
* 2428 17
= 3985 1
+ 1168 1168
+ 3849 3849
= 3988 1
+ 5 1168
+ 17 3849
= 3991 25
refl 3990
law 3993
subst 3992 1168 5 3855 3994
= 3988 3859
refl 3987
law 3997
subst 3996 1168 5 3855 3998
subst 3989 3990 3805 3995 3999
spec 2502 5 2508
subst 3986 3987 3805 4000 4001
* 1 17
= 1427 4003
refl 1083
law 4005
subst 4004 361 2428 2476 4006
subst 3983 3984 3805 4002 4007
subst 3982 1083 3805 4008 3651
subst 3540 3932 3806 3953 4009
refl 3771
law 4011
subst 3981 1084 3806 4010 4012
subst 3801 3963 3927 3980 4013
subst 3801 3927 3807 3962 4014
subst 3801 3807 3797 3926 4015
mp 3800 3804 4016
mp 3784 3799 4017
= 2096 3538
imp 4019 83
all 4020
imp 4021 83
= 3776 1083
imp 4023 83
all 4024
imp 4025 83
= 3790 1427
imp 4027 83
all 4028
imp 4029 83
= 1428 5
imp 4031 83
all 4032
imp 4033 83
imp 4034 3794
imp 4030 4035
* 361 395
+ 4037 1
= 4038 17
imp 4039 83
all 4040
imp 4041 83
= 4038 5
imp 4043 83
all 4044
imp 4045 83
imp 107 4046
imp 4042 4047
all 4048
spec 124 3797 1148
spec 4049 667 4050
spec 4036 1084 4051
= 478 5
imp 4053 83
all 4054
imp 4055 83
= 3790 1083
imp 4057 83
all 4058
imp 4059 83
imp 4056 4060
imp 2405 4061
= 1428 1083
imp 4063 83
all 4064
imp 4065 83
imp 107 4066
imp 2405 4067
all 4068
= 1428 147
imp 4070 83
all 4071
imp 4072 83
imp 107 4073
imp 1509 4074
all 4075
all 4076
spec 156 361 1148
spec 4077 361 4078
spec 4069 6 4079
spec 4062 1 4080
mp 2405 4081 2425
spec 300 1 1148
spec 299 5 4083
mp 3726 4084 1148
mp 185 4082 4085
mp 4026 4052 4086
= 1083 1
imp 4088 4034
spec 109 667 1148
spec 4089 1084 4090
mp 1085 4091 1148
mp 4022 4087 4092
mp 3780 4018 4093
mp 3732 3774 4094
spec 91 1084 1148
mp 3738 4095 4096
mp 3732 3733 4097
mp 83 1148 4098
intro 4099
s 1427
+ 4101 1
= 4102 1427
imp 4103 83
all 4104
imp 4105 83
spec 180 1083 1148
= 1428 1427
imp 4108 83
all 4109
imp 4110 83
s 2546
+ 4112 1
= 4113 2546
imp 4114 83
all 4115
imp 4116 83
= 2547 5
imp 4118 83
all 4119
imp 4120 83
= 4113 5
imp 4122 83
all 4123
imp 4124 83
imp 4121 4125
imp 4117 4126
s 1256
+ 4128 1
= 4129 17
imp 4130 83
all 4131
imp 4132 83
= 4129 5
imp 4134 83
all 4135
imp 4136 83
imp 107 4137
imp 4133 4138
all 4139
s 1083
spec 124 4141 1148
spec 4140 1083 4142
spec 4127 1083 4143
= 2096 1427
imp 4145 83
all 4146
imp 4147 83
= 4102 1083
imp 4149 83
all 4150
imp 4151 83
= 4113 1427
imp 4153 83
all 4154
imp 4155 83
imp 4034 4125
imp 4156 4157
spec 4140 667 4142
spec 4158 1083 4159
= 4141 667
= 4101 1
imp 4162 4125
spec 109 4141 1148
spec 4163 667 4164
= 1 1083
refl 667
law 4167
subst 4166 667 1084 1148 4168
subst 3539 1084 3806 4010 3651
s 3805
= 1 3934
+ 3805 0
s 4173
+ 3928 0
s 4175
= 4176 192
add0 3805
law 4178
refl 4174
law 4180
subst 4177 4173 3805 4179 4181
addS 3805 0
law 4183
subst 3937 4174 4171 4182 4184
refl 3932
law 4186
subst 4172 3932 4171 4185 4187
= 4101 192
refl 4141
law 4190
subst 4189 1083 3805 4008 4191
subst 4162 4171 3932 4188 4192
subst 4162 3932 3806 3953 4193
subst 4162 3806 1084 4170 4194
subst 4162 1084 667 4169 4195
mp 4161 4165 4196
mp 4152 4160 4197
spec 4069 1 4079
spec 4068 5 4199
mp 2405 4200 2425
mp 203 4201 1148
mp 4148 4198 4202
mp 4106 4144 4203
spec 91 1083 1148
mp 4111 4204 4205
mp 4106 4107 4206
mp 83 1148 4207
intro 4208
mp 3726 4100 4209
intro 4210
dne 4211
intro 4212
gen 4213
gen 4214
mp 1088 3725 4215
intro 4216
imp 3524 680
spec 682 5 1148
spec 4218 1 4219
mp 679 4220 1148
= 667 17
imp 4222 83
all 4223
imp 4224 83
imp 3674 4225
imp 4225 3674
imp 4227 83
imp 4226 4228
spec 697 5 1148
mp 4227 1148 1148
intro 4231
intro 4232
mp 4229 4230 4233
intro 4234
dne 4235
imp 190 4225
imp 4225 190
imp 4238 83
imp 4237 4239
= 667 111
imp 4241 83
all 4242
imp 4243 83
imp 190 4244
imp 4244 190
imp 4246 83
imp 4245 4247
imp 4248 83
imp 3524 4249
= 70 126
imp 4251 83
all 4252
imp 4253 83
imp 190 4254
imp 4254 190
imp 4256 83
imp 4255 4257
imp 4258 83
imp 1058 4259
all 4260
spec 1036 5 1148
spec 4261 361 4262
spec 4250 1 4263
mp 679 4264 1148
mp 4237 1148 1148
intro 4266
intro 4267
mp 4240 4265 4268
intro 4269
dne 4270
mp 190 4271 1148
mp 4225 4236 4272
mp 3674 1148 4273
intro 4274
mp 191 4221 4275
intro 4276
gen 4277
intro 4278
mp 1077 1148 4279
imp 679 83
all 4281
spec 652 1 1148
spec 651 361 4283
= 0 51
= 215 51
imp 4286 83
all 4287
imp 4288 83
spec 1886 51 1887
spec 238 0 1148
mp 4289 4290 4291
imp 3524 371
spec 4293 1 1148
mp 679 4294 1148
imp 3524 190
all 4296
imp 3674 4297
imp 4297 3674
imp 4299 83
imp 4298 4300
spec 1072 5 1148
mp 4298 1148 1148
intro 4303
intro 4304
mp 4301 4302 4305
intro 4306
dne 4307
mp 3674 4308 1148
spec 4296 1 4309
mp 679 4310 1148
subst 373 1 0 4311 3449
subst 1884 1 51 4295 4312
mp 4285 4292 4313
mp 83 1148 4314
intro 4315
gen 4316
mp 4282 4284 4317
intro 4318
dne 4319
intro 4320
intro 4321
mp 1078 4280 4322
intro 4323
gen 4324
mp 1082 4217 4325
intro 4326
+ 17 1083
+ 0 667
= 4328 4329
imp 4330 83
all 4331
imp 4332 83
imp 4333 83
all 4334
imp 4335 83
+ 111 69
+ 0 70
= 4337 4338
imp 4339 83
all 4340
imp 4341 83
imp 4342 83
all 4343
imp 4344 83
imp 648 190
all 4346
imp 219 4347
imp 4345 4348
spec 1064 1 1148
spec 1063 0 4350
spec 4349 361 4351
imp 692 4336
spec 834 361 1148
spec 4353 1 4354
mp 693 1148 1148
intro 4356
intro 4357
mp 696 3480 4358
intro 4359
dne 4360
mp 688 4361 1148
mp 692 4355 4362
mp 4336 4352 4363
= 2428 361
spec 660 51 1148
subst 1891 361 2428 2476 1893
mp 4365 4366 4367
intro 4368
mp 662 4364 4369
intro 4370
mp 1068 1148 4371
imp 4336 692
spec 279 361 1148
spec 4373 1 4374
+ 111 1083
= 4376 4329
imp 4377 83
all 4378
imp 4379 83
imp 4380 83
all 4381
imp 4382 83
+ 126 1083
+ 17 667
= 4384 4385
imp 4386 83
all 4387
imp 4388 83
imp 4389 83
all 4390
imp 4391 83
spec 4296 1 1148
mp 679 4393 1148
+ 111 667
= 4328 4395
imp 4396 83
all 4397
imp 4398 83
imp 4399 83
all 4400
imp 4401 83
= 4376 4385
imp 4403 83
all 4404
imp 4405 83
imp 4406 83
all 4407
imp 4408 83
imp 4409 4402
all 4410
spec 721 361 1148
spec 4411 1 4412
spec 4410 5 4413
+ 126 667
= 4328 4415
imp 4416 83
all 4417
imp 4418 83
imp 4419 83
all 4420
imp 4421 83
imp 3524 4422
+ 723 246
= 269 4424
imp 4425 83
all 4426
imp 4427 83
imp 4428 83
all 4429
imp 4430 83
imp 1058 4431
all 4432
spec 799 5 1148
spec 4433 361 4434
spec 4423 1 4435
mp 679 4436 1148
mp 4402 4414 4437
subst 4392 1 0 4394 4438
mp 4383 1148 4439
intro 4440
gen 4441
mp 4282 4284 4442
intro 4443
dne 4444
mp 4336 4375 4445
mp 692 3486 4446
intro 4447
mp 1069 4372 4448
intro 4449
gen 4450
mp 1073 4327 4451
intro 4452
= 478 17
imp 4454 83
all 4455
imp 4456 83
= 168 126
imp 4458 83
all 4459
imp 4460 83
imp 588 103
imp 4461 4462
imp 891 4463
all 4464
spec 881 5 1148
spec 4465 1 4466
spec 879 17 4467
+ 723 147
= 4469 789
imp 4470 83
all 4471
imp 4472 83
imp 4473 83
all 4474
imp 4475 83
+ 968 701
= 700 4477
imp 4478 83
all 4479
imp 4480 83
imp 4481 83
all 4482
imp 4483 83
+ 968 699
= 4485 702
imp 4486 83
all 4487
imp 4488 83
imp 4489 83
all 4490
imp 4491 83
imp 4492 709
imp 4484 4493
+ 126 969
+ 111 971
= 4495 4496
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
all 4501
imp 4502 83
+ 17 971
= 1139 4504
imp 4505 83
all 4506
imp 4507 83
imp 4508 83
all 4509
imp 4510 83
= 4495 4504
imp 4512 83
all 4513
imp 4514 83
imp 4515 83
all 4516
imp 4517 83
imp 4511 4518
imp 4503 4519
all 4520
all 4521
spec 903 5 1148
spec 4522 1 4523
spec 901 111 4524
spec 4494 17 4525
imp 579 1643
= 619 723
imp 4528 83
all 4529
imp 4530 83
imp 4531 83
imp 564 4532
imp 4533 83
imp 584 4534
imp 4535 83
imp 4527 4536
imp 4537 83
= 710 4477
imp 4539 83
all 4540
imp 4541 83
imp 4542 83
all 4543
imp 4544 83
imp 4538 4545
imp 450 1287
= 637 968
imp 4548 83
all 4549
imp 4550 83
imp 4551 83
imp 298 4552
imp 4553 83
imp 404 4554
imp 4555 83
imp 4547 4556
imp 4557 83
+ 1149 246
= 269 4559
imp 4560 83
all 4561
imp 4562 83
imp 4563 83
all 4564
imp 4565 83
imp 4558 4566
all 4567
spec 799 111 1148
spec 4568 5 4569
spec 4546 1 4570
mp 1058 4571 1148
mp 4431 4526 4572
mp 4476 4573 1148
mp 796 4468 4574
mp 1055 1148 1148
intro 4576
intro 4577
mp 1057 1148 4578
intro 4579
dne 4580
= 215 335
imp 4582 83
all 4583
imp 4584 83
= 215 395
imp 4586 83
all 4587
imp 4588 83
= 396 5
imp 4590 83
all 4591
imp 4592 83
imp 4593 219
imp 4589 4594
imp 107 219
imp 404 4596
all 4597
spec 124 51 1148
spec 4598 167 4599
spec 4595 5 4600
imp 96 238
spec 174 0 1148
spec 4602 17 4603
mp 3209 4604 3214
mp 4585 4601 4605
mp 4457 4606 1148
mp 404 4581 4607
mp 298 1148 1148
intro 4609
intro 4610
mp 1053 4608 4611
intro 4612
dne 4613
mp 298 4575 4614
mp 4457 4615 1148
intro 4616
gen 4617
intro 4618
intro 4619
gen 4620
gen 4621
gen 4622
mp 1065 4453 4623
intro 4624
+ 126 147
= 4626 270
imp 4627 83
all 4628
imp 4629 83
imp 4630 83
all 4631
imp 4632 83
= 710 1521
imp 4634 83
all 4635
imp 4636 83
imp 4637 83
all 4638
imp 4639 83
imp 4640 258
spec 279 5 1148
spec 4641 17 4642
= 1572 702
imp 4644 83
all 4645
imp 4646 83
imp 4647 83
all 4648
imp 4649 83
= 1716 815
imp 4651 83
all 4652
imp 4653 83
imp 4654 83
all 4655
imp 4656 83
imp 891 4657
all 4658
spec 721 5 1148
spec 4659 1 4660
spec 719 17 4661
+ 723 701
= 710 4663
imp 4664 83
all 4665
imp 4666 83
imp 4667 83
all 4668
imp 4669 83
imp 630 4670
imp 450 1643
= 637 723
imp 4673 83
all 4674
imp 4675 83
imp 4676 83
imp 298 4677
imp 4678 83
imp 404 4679
imp 4680 83
imp 4672 4681
imp 4682 83
+ 968 246
= 269 4684
imp 4685 83
all 4686
imp 4687 83
imp 4688 83
all 4689
imp 4690 83
imp 4683 4691
all 4692
spec 799 17 1148
spec 4693 5 4694
spec 4671 1 4695
mp 648 4696 1148
mp 796 4662 4697
subst 4650 1 0 1148 4698
mp 4633 4643 4699
intro 4700
mp 1029 1148 4701
= 619 0
imp 4703 83
all 4704
imp 4705 83
imp 4706 83
imp 564 4707
imp 4708 83
imp 584 4709
imp 4710 83
imp 1112 4711
imp 4712 83
imp 4713 83
all 4714
imp 1021 83
all 4716
imp 4717 83
spec 652 0 1148
spec 4718 5 4719
imp 1254 190
+ 701 5
= 4722 0
imp 4723 83
all 4724
imp 4725 83
imp 4726 83
imp 588 4727
imp 4728 83
imp 1663 4729
imp 4730 83
imp 4721 4731
imp 4732 83
imp 4733 190
spec 1023 17 1148
spec 4734 1 4735
mp 4713 4736 1148
imp 1579 103
imp 103 1579
imp 4739 83
imp 4738 4740
= 17 126
imp 1254 4742
= 478 126
imp 4744 83
all 4745
imp 4746 83
+ 701 111
= 4748 723
imp 4749 83
all 4750
imp 4751 83
imp 4752 83
imp 4747 4753
imp 4754 83
imp 1663 4755
imp 4756 83
imp 4743 4757
imp 4758 83
imp 1658 764
imp 764 1658
imp 4761 83
imp 4760 4762
imp 4763 83
imp 4733 4764
imp 4759 4765
= 5 723
imp 932 4767
= 943 968
imp 4769 83
all 4770
imp 4771 83
imp 4772 83
imp 942 4773
imp 4774 83
imp 938 4775
imp 4776 83
imp 4768 4777
imp 4778 83
imp 932 190
= 956 0
imp 4781 83
all 4782
imp 4783 83
imp 4784 83
imp 757 4785
imp 4786 83
imp 938 4787
imp 4788 83
imp 4780 4789
imp 4790 83
+ 1149 969
= 4792 1270
imp 4793 83
all 4794
imp 4795 83
imp 4796 83
all 4797
imp 4798 83
imp 4799 103
imp 103 4799
imp 4801 83
imp 4800 4802
imp 4803 83
imp 4791 4804
imp 4779 4805
all 4806
= 5 968
imp 2530 4808
+ 971 17
= 4810 1149
imp 4811 83
all 4812
imp 4813 83
imp 4814 83
imp 1443 4815
imp 4816 83
imp 3009 4817
imp 4818 83
imp 4809 4819
imp 4820 83
imp 2530 513
+ 971 5
= 4823 111
imp 4824 83
all 4825
imp 4826 83
imp 4827 83
imp 3274 4828
imp 4829 83
imp 3009 4830
imp 4831 83
imp 4822 4832
imp 4833 83
+ 1183 1150
+ 126 1152
= 4835 4836
imp 4837 83
all 4838
imp 4839 83
imp 4840 83
all 4841
imp 4842 83
imp 4843 103
imp 103 4843
imp 4845 83
imp 4844 4846
imp 4847 83
imp 4834 4848
imp 4821 4849
all 4850
all 4851
= 968 0
imp 4853 933
= 168 1149
imp 4855 83
all 4856
imp 4857 83
+ 1152 17
= 4859 126
imp 4860 83
all 4861
imp 4862 83
imp 4863 83
imp 4858 4864
imp 4865 83
imp 3039 4866
imp 4867 83
imp 4854 4868
imp 4869 83
imp 4853 513
+ 1152 5
= 4872 111
imp 4873 83
all 4874
imp 4875 83
imp 4876 83
imp 3299 4877
imp 4878 83
imp 3039 4879
imp 4880 83
imp 4871 4881
imp 4882 83
+ 723 1369
+ 126 1371
= 4884 4885
imp 4886 83
all 4887
imp 4888 83
imp 4889 83
all 4890
imp 4891 83
imp 4892 103
imp 103 4892
imp 4894 83
imp 4893 4895
imp 4896 83
imp 4883 4897
imp 4870 4898
all 4899
all 4900
all 4901
spec 990 17 1148
spec 4902 111 4903
spec 4852 0 4904
spec 4807 5 4905
spec 4766 1 4906
mp 1004 4907 1148
mp 4713 4908 1148
mp 4738 1148 1148
intro 4910
intro 4911
mp 4741 4909 4912
intro 4913
dne 4914
= 246 126
imp 4916 83
all 4917
imp 4918 83
= 701 5
imp 4920 83
all 4921
imp 4922 83
= 1716 1651
imp 4924 83
all 4925
imp 4926 83
imp 4927 83
all 4928
imp 4929 83
imp 4923 4930
spec 834 17 1148
spec 4931 111 4932
mp 4919 4933 1148
mp 1579 4915 4934
subst 764 1 0 4737 4935
mp 450 1148 4936
intro 4937
gen 4938
mp 4715 4720 4939
intro 4940
dne 4941
intro 4942
mp 1030 4702 4943
intro 4944
intro 4945
gen 4946
gen 4947
gen 4948
mp 1037 4625 4949
intro 4950
= 0 0
imp 450 4952
+ 70 0
= 4954 0
imp 4955 83
all 4956
imp 4957 83
imp 4958 83
imp 404 4959
imp 4960 83
imp 404 4961
imp 4962 83
imp 4953 4963
imp 4964 83
= 993 0
imp 4966 83
all 4967
imp 4968 83
imp 4969 83
imp 876 4970
imp 4971 83
imp 584 4972
imp 4973 83
imp 580 4974
imp 4975 83
imp 4713 103
imp 4976 4977
+ 701 17
= 4979 0
imp 4980 83
all 4981
imp 4982 83
imp 4983 83
imp 4461 4984
imp 4985 83
imp 1663 4986
imp 4987 83
imp 3229 4988
imp 4989 83
imp 4733 103
imp 4990 4991
all 4992
all 4978
all 4994
spec 1009 0 1148
spec 4995 5 4996
spec 4993 1 4997
spec 4978 0 4998
mp 1021 4999 1148
intro 3217
mp 4953 1148 5001
mp 404 1148 1148
* 5 0
+ 5004 0
= 5005 0
spec 4956 0 1148
* 17 0
+ 5008 0
= 5009 1
+ 0 0
add0 0
law 5012
+ 1 0
= 5009 5014
mul0 5
law 5016
refl 5005
law 5018
subst 5015 5004 0 5017 5019
subst 5010 5011 0 5013 5020
mp 5006 5007 5021
intro 5022
mp 4958 5003 5023
intro 5024
intro 5025
mp 4962 5002 5026
intro 5027
mp 4965 5000 5028
intro 5029
gen 5030
gen 5031
mp 1024 4951 5032
intro 5033
imp 4747 995
imp 5035 83
= 4979 723
imp 5037 83
all 5038
imp 5039 83
imp 5040 83
imp 4461 5041
imp 5042 83
imp 747 5038
imp 5044 83
imp 3254 83
imp 103 5046
= 396 723
imp 5048 83
all 5049
imp 5050 83
+ 699 111
= 5052 723
imp 5053 83
imp 5051 5054
imp 5055 83
+ 724 1
= 5057 968
imp 5058 83
all 5059
imp 5060 83
* 723 17
+ 5062 126
= 5063 968
imp 5064 83
imp 5061 5065
imp 5066 83
+ 802 1
= 5068 968
imp 5069 83
imp 3274 5070
imp 5071 83
= 126 1
imp 5073 83
imp 37 5074
imp 5075 83
imp 5072 5076
imp 5067 5077
+ 1226 1
= 5079 1149
imp 5080 83
all 5081
imp 5082 83
* 968 111
+ 5084 723
= 5085 1149
imp 5086 83
imp 5083 5087
imp 5088 83
imp 763 2165
imp 5090 83
imp 3304 5091
imp 5089 5092
all 5093
* 1149 126
+ 5095 17
= 5096 1183
imp 5097 83
imp 3316 5098
imp 5099 83
= 126 5
imp 5101 765
imp 5102 83
imp 3331 5103
imp 5100 5104
all 5105
all 5106
spec 3362 5 3378
spec 5107 111 5108
spec 5094 1 5109
spec 5078 17 5110
mp 5056 5111 1148
mp 5045 5112 1148
mp 5047 5113 3387
intro 5114
dne 5115
intro 5116
mp 747 1148 1148
mp 5037 5118 1148
intro 5119
mp 5045 5117 5120
mp 3254 1148 5121
intro 5122
gen 5123
mp 5039 1148 5124
intro 5125
dne 5126
intro 5127
mp 5040 1148 1148
intro 5129
intro 5130
mp 5042 1148 5131
intro 5132
dne 5133
mp 5040 5128 5134
intro 5135
mp 4461 1148 1148
intro 5137
intro 5138
mp 5042 1148 5139
intro 5140
dne 5141
mp 4461 5136 5142
intro 5143
= 5 126
imp 1254 5145
imp 1663 5043
imp 5147 83
imp 5146 5148
mp 5147 1148 1148
intro 5150
intro 5151
mp 5149 1148 5152
intro 5153
dne 5154
mp 1663 5155 3252
mp 5043 5144 5156
intro 5157
mp 4747 1148 1148
mp 994 5159 1148
intro 5160
mp 5036 5158 5161
mp 37 1148 5162
intro 5163
gen 5164
mp 996 1148 5165
intro 5166
dne 5167
intro 5168
mp 997 1148 1148
intro 5170
intro 5171
mp 999 1148 5172
intro 5173
dne 5174
mp 997 5169 5175
intro 5176
mp 876 1148 1148
intro 5178
intro 5179
mp 999 1148 5180
intro 5181
dne 5182
mp 876 5177 5183
intro 5184
mp 1001 1148 1148
intro 5186
intro 5187
mp 1003 1148 5188
intro 5189
dne 5190
mp 584 5191 3221
mp 1000 5185 5192
mp 103 1148 5193
intro 5194
mp 618 1148 1148
intro 5196
intro 5197
mp 629 1148 5198
intro 5199
dne 5200
mp 579 5201 1148
subst 373 1 111 5202 3449
mp 992 1148 1148
intro 5204
intro 5205
mp 1003 1148 5206
intro 5207
dne 5208
mp 579 5209 1148
subst 764 111 1 5203 5210
mp 103 1148 5211
intro 5212
mp 3197 5195 5213
intro 5214
dne 5215
intro 5216
intro 5217
gen 5218
gen 5219
gen 5220
gen 5221
mp 1010 5034 5222
intro 5223
imp 932 83
+ 126 1150
+ 17 1152
= 5226 5227
imp 5228 83
all 5229
imp 5230 83
imp 5231 83
all 5232
imp 5233 83
imp 3274 764
imp 3264 5235
imp 5234 5236
+ 111 1369
+ 17 1371
= 5238 5239
imp 5240 83
all 5241
imp 5242 83
imp 5243 83
all 5244
imp 5245 83
imp 3299 103
imp 4858 5247
imp 5246 5248
all 5249
spec 881 126 1148
spec 5250 5 5251
spec 5237 1 5252
= 970 4504
imp 5254 83
all 5255
imp 5256 83
imp 5257 83
all 5258
imp 5259 83
= 1139 2244
imp 5261 83
all 5262
imp 5263 83
imp 5264 83
all 5265
imp 5266 83
+ 968 1152
= 5226 5268
imp 5269 83
all 5270
imp 5271 83
imp 5272 83
all 5273
imp 5274 83
+ 968 1150
= 5276 5227
imp 5277 83
all 5278
imp 5279 83
imp 5280 83
all 5281
imp 5282 83
imp 5283 5234
imp 5275 5284
+ 111 1371
= 4884 5286
imp 5287 83
all 5288
imp 5289 83
imp 5290 83
all 5291
imp 5292 83
= 4884 5239
imp 5294 83
all 5295
imp 5296 83
imp 5297 83
all 5298
imp 5299 83
imp 5246 5300
imp 5293 5301
all 5302
+ 126 1473
+ 111 1475
= 5304 5305
imp 5306 83
all 5307
imp 5308 83
imp 5309 83
all 5310
imp 5311 83
+ 111 1473
+ 17 1475
= 5313 5314
imp 5315 83
all 5316
imp 5317 83
imp 5318 83
all 5319
imp 5320 83
= 5304 5314
imp 5322 83
all 5323
imp 5324 83
imp 5325 83
all 5326
imp 5327 83
imp 5321 5328
imp 5312 5329
all 5330
all 5331
spec 903 126 1148
spec 5332 5 5333
spec 5303 111 5334
spec 5285 1 5335
imp 2530 1643
= 4823 723
imp 5338 83
all 5339
imp 5340 83
imp 5341 83
imp 3274 5342
imp 5343 83
imp 3009 5344
imp 5345 83
imp 5337 5346
imp 5347 83
= 1383 5268
imp 5349 83
all 5350
imp 5351 83
imp 5352 83
all 5353
imp 5354 83
imp 5348 5355
spec 4568 126 4569
spec 5356 5 5357
mp 954 5358 1148
mp 5267 5336 5359
= 5276 3021
imp 5361 83
all 5362
imp 5363 83
imp 5364 83
all 5365
imp 5366 83
+ 723 1150
= 5368 5227
imp 5369 83
all 5370
imp 5371 83
imp 5372 83
all 5373
imp 5374 83
imp 5375 5283
imp 5367 5376
+ 1149 1369
= 5378 5286
imp 5379 83
all 5380
imp 5381 83
imp 5382 83
all 5383
imp 5384 83
= 5378 5239
imp 5386 83
all 5387
imp 5388 83
imp 5389 83
all 5390
imp 5391 83
imp 5246 5392
imp 5385 5393
all 5394
spec 5332 111 5333
spec 5395 17 5396
spec 5377 1 5397
mp 979 5398 1148
+ 111 1150
= 5400 5227
imp 5401 83
all 5402
imp 5403 83
imp 5404 83
all 5405
imp 5406 83
+ 111 1152
= 1383 5408
imp 5409 83
all 5410
imp 5411 83
imp 5412 83
all 5413
imp 5414 83
imp 5407 5415
= 1487 5286
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
all 5421
imp 5422 83
imp 5246 5423
all 5424
spec 721 126 1148
spec 5425 1 5426
spec 5416 17 5427
imp 2530 617
= 4823 126
imp 5430 83
all 5431
imp 5432 83
imp 5433 83
imp 3274 5434
imp 5435 83
imp 3009 5436
imp 5437 83
imp 5429 5438
imp 5439 83
imp 5440 3028
spec 4693 126 4694
spec 5441 1 5442
mp 967 5443 1148
mp 1138 5428 5444
mp 4518 5399 5445
mp 5260 5360 5446
mp 4511 5253 5447
mp 951 1148 1148
intro 5449
intro 5450
mp 953 1148 5451
intro 5452
dne 5453
= 0 126
imp 5455 83
= 2 723
imp 5457 83
all 5458
imp 5459 83
spec 3211 126 3212
spec 96 126 1148
mp 5460 5461 5462
subst 190 0 126 1148 3217
mp 932 1148 5464
intro 5465
mp 5456 5463 5466
mp 938 5454 5467
mp 942 1148 1148
intro 5469
intro 5470
mp 949 5468 5471
intro 5472
dne 5473
mp 942 5448 5474
mp 964 1148 1148
intro 5476
intro 5477
mp 966 1148 5478
intro 5479
dne 5480
mp 938 5481 5467
mp 962 5482 3402
intro 5483
dne 5484
mp 757 5475 5485
mp 103 1148 5486
intro 5487
mp 955 1148 1148
intro 5489
intro 5490
mp 966 1148 5491
intro 5492
dne 5493
mp 932 5494 1148
subst 373 1 17 5495 3449
+ 723 915
+ 126 48
= 5497 5498
imp 5499 83
all 5500
imp 5501 83
imp 5502 83
all 5503
imp 5504 83
imp 5505 3254
imp 3254 5505
imp 5507 83
imp 5506 5508
+ 968 915
= 5510 917
imp 5511 83
all 5512
imp 5513 83
imp 5514 83
all 5515
imp 5516 83
imp 5517 5073
imp 5073 5517
imp 5519 83
imp 5518 5520
imp 5521 83
spec 930 111 1148
spec 5522 17 5523
mp 5506 1148 1148
intro 5525
intro 5526
mp 5509 5524 5527
intro 5528
dne 5529
+ 968 69
+ 723 70
= 5531 5532
imp 5533 83
all 5534
imp 5535 83
imp 5536 83
all 5537
imp 5538 83
subst 5539 126 0 1148 1148
mp 5505 5530 5540
subst 5073 17 1 5496 5541
mp 934 1148 1148
intro 5543
intro 5544
mp 953 1148 5545
intro 5546
dne 5547
mp 932 5548 1148
subst 764 111 1 5542 5549
mp 103 1148 5550
intro 5551
mp 5225 5488 5552
intro 5553
dne 5554
intro 5555
mp 980 1148 5556
= 1139 972
imp 5558 83
all 5559
imp 5560 83
imp 5561 83
all 5562
imp 5563 83
= 970 4496
imp 5565 83
all 5566
imp 5567 83
imp 5568 83
all 5569
imp 5570 83
= 5276 4836
imp 5572 83
all 5573
imp 5574 83
imp 5575 83
all 5576
imp 5577 83
imp 5234 5283
imp 5578 5579
spec 5395 5 5396
spec 5580 17 5581
= 1383 4836
imp 5583 83
all 5584
imp 5585 83
imp 5586 83
all 5587
imp 5588 83
imp 5234 5589
spec 5425 5 5426
spec 5590 111 5591
mp 5267 5592 5359
mp 5571 5582 5593
subst 513 5 1 1148 3677
subst 3028 1 5 5595 5444
mp 5564 5594 5596
intro 5597
mp 981 5557 5598
intro 5599
intro 5600
intro 5601
gen 5602
gen 5603
gen 5604
gen 5605
gen 5606
mp 991 5224 5607
intro 5608
* 0 17
+ 126 5610
= 5611 1
= 916 1
add0 17
law 5614
= 916 112
spec 49 1 1148
refl 917
law 5618
subst 5616 48 0 5617 5619
subst 5613 3901 17 5615 5620
subst 5612 917 17 5621 1148
= 1 5611
+ 111 0
add0 111
law 5625
= 5611 127
spec 49 5 1148
refl 916
law 5629
subst 5627 915 0 5628 5630
subst 5612 5624 111 5626 5631
subst 5623 916 111 5632 5630
subst 5073 916 17 5622 5633
mp 3254 1148 5634
intro 5635
gen 5636
mp 920 1148 5637
intro 5638
dne 5639
mp 37 1148 5640
intro 5641
gen 5642
mp 923 1148 5643
intro 5644
dne 5645
intro 5646
mp 925 1148 5647
+ 126 915
= 5649 917
imp 5650 83
all 5651
imp 5652 83
imp 5653 83
all 5654
imp 5655 83
+ 17 915
= 5657 917
imp 5658 83
all 5659
imp 5660 83
imp 5661 83
all 5662
imp 5663 83
spec 913 0 1148
spec 5664 5 5665
subst 5656 5 1 1148 5666
intro 5667
mp 926 5648 5668
intro 5669
gen 5670
gen 5671
mp 931 5609 5672
intro 5673
+ 5 5008
+ 5 70
= 5675 5676
imp 5677 83
all 5678
imp 5679 83
spec 910 0 1148
+ 1 5004
= 5682 5682
spec 5678 0 1148
refl 5682
law 5685
mp 5683 5684 5686
intro 5687
mp 5680 5681 5688
intro 5689
gen 5690
gen 5691
mp 914 5674 5692
intro 5693
= 5368 4836
imp 5695 83
all 5696
imp 5697 83
imp 5698 83
all 5699
+ 723 1371
= 5378 5701
imp 5702 83
all 5703
imp 5704 83
imp 5705 83
all 5706
imp 5707 83
+ 1183 1473
+ 968 1475
= 5709 5710
imp 5711 83
all 5712
imp 5713 83
imp 5714 83
all 5715
imp 5716 83
* 1183 132
+ 1149 5718
= 5719 5701
imp 5720 83
all 5721
imp 5722 83
spec 5715 134 1148
* 1149 134
+ 968 5725
* 1149 25
+ 126 5727
= 5726 5728
spec 5721 25 1148
= 5719 1
* 1149 111
+ 968 5732
+ 5733 1150
* 1183 126
+ 1149 5735
* 1183 17
+ 5736 5737
= 5738 1
* 1149 17
+ 723 5740
+ 5741 1150
+ 968 3343
+ 5743 5737
= 5744 1
+ 5368 5740
+ 968 5737
+ 5747 3343
= 5748 1
+ 4836 5740
+ 4884 3343
= 5751 1
* 1 1149
* 17 1149
+ 5754 126
+ 5753 5755
* 1183 134
+ 723 5757
= 1 5758
= 5758 1
+ 5753 5754
+ 126 5761
* 111 1183
+ 1581 5763
+ 723 5764
= 5765 1
+ 126 5754
+ 5753 5767
+ 723 5763
+ 1581 5769
+ 1581 1
= 5770 5771
+ 1 723
= 1809 5773
spec 15 126 1148
spec 5774 5754 5775
refl 5768
law 5777
subst 5772 5767 5755 5776 5778
+ 723 5771
+ 1581 1809
= 5780 5781
+ 968 8
+ 5 1822
= 5783 5784
all 5785
spec 34 126 1148
spec 5786 5753 5787
spec 5782 5754 5788
subst 5766 5768 5756 5779 5789
= 5758 1809
= 5757 1
* 1149 42
* 1183 863
= 5794 1
+ 1152 5740
+ 1369 3343
= 5797 1
+ 5753 5740
+ 1581 3343
= 5800 5771
* 1 1183
= 1371 5802
spec 66 1149 1148
spec 5803 17 5804
refl 5799
law 5806
subst 5801 5740 5754 5805 5807
+ 1 3343
= 5797 5809
spec 5803 1 5804
refl 5796
law 5812
subst 5810 1152 5753 5811 5813
subst 5798 5799 5761 5808 5814
* 1183 8
+ 1369 1371
= 5816 5817
* 1333 8
+ 1473 1475
= 5819 5820
all 5821
spec 74 1149 1148
spec 5822 1 5823
spec 5818 17 5824
subst 5795 5796 5761 5815 5825
= 5757 1371
+ 1 111
= 112 5828
spec 15 17 1148
spec 5829 1 5830
refl 5727
law 5832
subst 5827 25 42 5831 5833
subst 5792 5793 5761 5826 5834
refl 5728
law 5836
subst 5791 5727 5761 5835 5837
subst 5760 5762 5756 5790 5838
subst 5759 5728 5756 5839 5837
+ 5753 126
+ 5841 5754
+ 1581 723
+ 5843 5763
= 5844 1
+ 5843 1
= 5846 5781
* 17 1333
+ 5848 5
+ 5849 1
+ 5848 8
= 5850 5851
all 5852
spec 23 5753 1148
spec 5853 126 5854
spec 5847 5754 5855
subst 5845 5768 5756 5779 5856
+ 5841 5740
+ 5843 3343
= 5859 5846
refl 5858
law 5861
subst 5860 5740 5754 5805 5862
= 5751 5809
= 4884 1
+ 126 5753
spec 5774 5753 5775
= 4884 1809
refl 4836
law 5869
subst 5868 1152 5753 5811 5870
subst 5865 5866 5841 5867 5871
refl 5750
law 5873
subst 5864 4836 5841 5872 5874
subst 5752 5858 5842 5863 5875
subst 5752 5842 5756 5857 5876
subst 5752 5756 5728 5840 5877
= 5748 5809
refl 5746
law 5880
subst 5879 5368 4836 1148 5881
subst 5749 5750 5728 5878 5882
* 5 1149
+ 5754 723
+ 5884 5885
= 1 5748
+ 5884 723
+ 5888 5754
* 17 1183
+ 5890 968
+ 5891 5763
= 5892 1
+ 723 5754
+ 5884 5894
+ 968 5763
+ 5890 5896
+ 5890 1
= 5897 5898
+ 1 968
= 1822 5900
spec 15 723 1148
spec 5901 5754 5902
refl 5895
law 5904
subst 5899 5894 5885 5903 5905
+ 5891 1
+ 5890 1822
= 5907 5908
* 111 1333
+ 5910 5
+ 5911 1
+ 5910 8
= 5912 5913
all 5914
spec 23 5884 1148
spec 5915 723 5916
spec 5909 5754 5917
subst 5893 5895 5886 5906 5918
+ 5888 5740
+ 5891 3343
= 5921 5907
refl 5920
law 5923
subst 5922 5740 5754 5805 5924
= 5747 1
+ 723 5884
spec 5901 5884 5902
= 5747 1822
spec 5803 5 5804
refl 5368
law 5931
subst 5929 1150 5884 5930 5932
subst 5926 5927 5888 5928 5933
subst 5879 5368 5888 5934 5881
subst 5749 5920 5889 5925 5935
subst 5749 5889 5886 5919 5936
subst 5887 5746 5886 5937 5881
+ 5885 5884
+ 5763 968
+ 5940 5890
= 5941 1
+ 5754 5888
+ 5763 5898
+ 5763 1
+ 5890 5945
= 5944 5946
* 126 1333
+ 5948 8
+ 5948 1
+ 5 5950
= 5949 5951
all 5952
spec 34 5754 1148
spec 5953 5884 5954
spec 5947 723 5955
+ 5754 5927
+ 968 5890
+ 5763 5958
= 5959 5945
refl 5957
law 5961
subst 5960 5927 5888 5928 5962
+ 5940 1
+ 5763 1822
= 5964 5965
+ 5948 5
+ 5967 1
= 5968 5949
all 5969
spec 23 5754 1148
spec 5970 723 5971
spec 5966 5884 5972
subst 5942 5957 5943 5963 5973
subst 5942 5943 5886 5956 5974
+ 5885 1150
+ 5940 5737
= 5977 5964
refl 5976
law 5979
subst 5978 1150 5884 5930 5980
+ 1 5737
= 5744 5982
= 5743 1
= 5743 1822
refl 5741
law 5986
subst 5985 5740 5754 5805 5987
subst 5984 5894 5885 5903 5988
refl 5742
law 5990
subst 5983 5741 5885 5989 5991
subst 5745 5976 5939 5981 5992
subst 5745 5939 5886 5975 5993
subst 5745 5886 5746 5938 5994
subst 5745 5746 5728 5883 5995
= 5738 5982
refl 5734
law 5998
subst 5997 5733 5741 1148 5999
subst 5739 5742 5728 5996 6000
* 111 1149
+ 6002 968
+ 5884 6003
= 1 5738
+ 6003 5884
* 126 1183
+ 6007 1149
+ 6008 5890
= 6009 1
+ 5884 968
+ 6002 6011
+ 6007 5898
+ 6007 1
+ 5890 6014
= 6013 6015
* 723 1333
+ 6017 8
+ 6017 1
+ 5 6019
= 6018 6020
all 6021
spec 34 6002 1148
spec 6022 5884 6023
spec 6016 968 6024
+ 968 5884
+ 6002 6026
+ 1149 5890
+ 6007 6028
= 6029 6014
+ 1 1149
= 3043 6031
spec 15 968 1148
spec 6032 5884 6033
refl 6027
law 6035
subst 6030 6026 6011 6034 6036
+ 6008 1
+ 6007 3043
= 6038 6039
+ 6017 5
+ 6041 1
= 6042 6018
all 6043
spec 23 6002 1148
spec 6044 968 6045
spec 6040 5884 6046
subst 6010 6027 6012 6037 6047
subst 6010 6012 6004 6025 6048
+ 6003 1150
+ 6008 5737
= 6051 6038
refl 6050
law 6053
subst 6052 1150 5884 5930 6054
= 5736 1
+ 968 6002
spec 6032 6002 6033
= 5736 3043
spec 5803 111 5804
refl 5733
law 6061
subst 6059 5732 6002 6060 6062
subst 6056 6057 6003 6058 6063
subst 5997 5733 6003 6064 5999
subst 5739 6050 6006 6055 6065
subst 5739 6006 6004 6049 6066
subst 6005 5734 6004 6067 5999
+ 5884 6002
+ 968 6069
+ 5890 6007
+ 1149 6071
= 6072 1
+ 5884 6057
+ 1149 6007
+ 5890 6075
= 6076 5898
refl 6074
law 6078
subst 6077 6057 6003 6058 6079
+ 1149 5898
+ 5890 3043
= 6081 6082
+ 1183 8
+ 5 3098
= 6084 6085
all 6086
spec 34 968 1148
spec 6087 5884 6088
spec 6083 6002 6089
subst 6073 6074 6004 6080 6090
= 5719 3043
= 5718 1
* 1149 863
* 1183 801
= 6095 1
+ 1150 5732
+ 5737 5735
= 6098 1
+ 5884 5732
+ 5890 5735
= 6101 5898
refl 6100
law 6103
subst 6102 5732 6002 6060 6104
+ 1 5735
= 6098 6106
refl 6097
law 6108
subst 6107 1150 5884 5930 6109
subst 6099 6100 6069 6105 6110
* 1183 25
+ 5737 1371
= 6112 6113
spec 5822 5 5823
spec 6114 111 6115
subst 6096 6097 6069 6111 6116
= 5718 1371
+ 1 126
= 127 6119
spec 15 111 1148
spec 6120 5 6121
refl 5725
law 6123
subst 6118 134 863 6122 6124
subst 6093 6094 6069 6117 6125
refl 5726
law 6127
subst 6092 5725 6069 6126 6128
subst 5731 6070 6004 6091 6129
subst 5731 6004 5734 6068 6130
subst 5731 5734 5728 6001 6131
mp 5729 5730 6132
intro 6133
mp 5723 5724 6134
intro 6135
mp 5717 1148 6136
intro 6137
gen 6138
mp 5697 1148 6139
intro 6140
dne 6141
mp 5708 1148 6142
intro 6143
gen 6144
mp 5700 1148 6145
intro 6146
dne 6147
mp 5578 1148 6148
intro 6149
gen 6150
mp 818 1148 6151
intro 6152
dne 6153
mp 5571 1148 6154
intro 6155
gen 6156
mp 821 1148 6157
intro 6158
dne 6159
intro 6160
intro 6161
gen 6162
gen 6163
gen 6164
gen 6165
mp 904 5694 6166
intro 6167
= 8 111
imp 6169 83
all 6170
imp 6171 83
imp 6172 764
imp 120 6173
spec 213 5 1148
spec 6174 1 6175
+ 5 126
= 478 6177
imp 6178 83
all 6179
imp 6180 83
imp 6181 120
imp 898 6182
+ 5 723
= 168 6184
imp 6185 83
all 6186
imp 6187 83
imp 6188 107
imp 4511 6189
all 6190
spec 871 17 1148
spec 6191 5 6192
spec 6183 1 6193
mp 709 6194 1148
= 112 863
imp 6196 83
all 6197
imp 6198 83
= 127 5
imp 6200 83
all 6201
imp 6202 83
imp 6203 4056
imp 4747 6204
= 396 17
imp 6206 83
all 6207
imp 6208 83
imp 107 4593
imp 6209 6210
all 6211
spec 124 6 1148
spec 6212 17 6213
spec 6205 42 6214
mp 876 6215 1148
spec 6197 1 1148
mp 3893 6217 5831
intro 6218
mp 6199 6216 6219
mp 867 6195 6220
mp 107 6176 6221
= 7 804
imp 6223 83
all 6224
imp 6225 83
= 168 6177
imp 6227 83
all 6228
imp 6229 83
imp 6230 107
imp 891 6231
spec 6191 1 6192
spec 6232 5 6233
imp 898 1724
= 1131 4496
imp 6236 83
all 6237
imp 6238 83
imp 6239 83
all 6240
imp 6241 83
imp 4511 6242
all 6243
spec 721 17 1148
spec 6244 5 6245
spec 6235 1 6246
mp 709 6247 1148
mp 718 6234 6248
= 112 804
imp 6250 83
all 6251
imp 6252 83
imp 6203 185
imp 4461 6254
+ 5 17
imp 107 4056
imp 4457 6257
all 6258
spec 124 192 1148
spec 6259 17 6260
spec 6255 6256 6261
mp 564 6262 1148
= 18 6256
spec 6251 5 1148
spec 5829 5 5830
mp 6264 6265 6266
intro 6267
mp 6253 6263 6268
mp 6226 6249 6269
mp 203 6222 6270
intro 6271
intro 6272
intro 6273
gen 6274
gen 6275
gen 6276
mp 882 6168 6277
intro 6278
= 168 17
imp 6280 83
all 6281
imp 6282 83
spec 180 5 1148
+ 863 1
= 6285 17
imp 6286 83
all 6287
imp 6288 83
= 478 801
imp 6290 83
all 6291
imp 6292 83
+ 801 1
= 6294 5
imp 6295 83
all 6296
imp 6297 83
imp 6298 4056
imp 6293 6299
spec 6212 42 6213
spec 6300 5 6301
mp 867 6302 1148
imp 185 6298
imp 891 6304
+ 17 723
+ 6306 1
= 6307 5
imp 6308 83
all 6309
imp 6310 83
imp 185 6311
imp 4511 6312
all 6313
spec 861 17 1148
spec 6314 1 6315
spec 6305 5 6316
mp 718 6317 6248
imp 120 83
imp 6319 564
spec 300 5 1148
spec 6320 1 6321
mp 199 6322 1148
mp 298 6318 6323
mp 6289 6303 6324
mp 6283 6284 6325
intro 6326
dne 6327
intro 6328
intro 6329
gen 6330
gen 6331
gen 6332
mp 872 6279 6333
intro 6334
= 25 167
imp 6336 83
all 6337
imp 6338 83
= 112 335
imp 6340 83
all 6341
imp 6342 83
imp 4056 120
imp 6343 6344
= 127 17
imp 6346 83
all 6347
imp 6348 83
imp 107 6203
imp 6349 6350
all 6351
spec 124 5 1148
spec 6352 6 6353
spec 6345 1 6354
spec 101 5 1148
mp 6339 6355 6356
mp 185 6357 1148
+ 111 126
+ 6359 1
= 6360 17
imp 6361 83
all 6362
imp 6363 83
= 158 17
imp 6365 83
all 6366
imp 6367 83
= 6360 134
imp 6369 83
all 6370
imp 6371 83
+ 126 723
+ 6373 1
= 6374 132
imp 6375 83
all 6376
imp 6377 83
= 133 5
imp 6379 83
all 6380
imp 6381 83
= 6374 5
imp 6383 83
all 6384
imp 6385 83
imp 6382 6386
imp 6378 6387
+ 723 968
+ 6389 1
= 6390 17
imp 6391 83
all 6392
imp 6393 83
= 6390 5
imp 6395 83
all 6396
imp 6397 83
imp 107 6398
imp 6394 6399
all 6400
spec 124 804 1148
spec 6401 25 6402
spec 6388 5 6403
= 112 111
imp 6405 83
all 6406
imp 6407 83
= 127 126
imp 6409 83
all 6410
imp 6411 83
= 1809 5
imp 6413 83
all 6414
imp 6415 83
+ 126 5
= 6374 6417
imp 6418 83
all 6419
imp 6420 83
imp 6416 6421
imp 6412 6422
= 1809 723
imp 6424 83
all 6425
imp 6426 83
+ 723 17
+ 6428 1
+ 723 5
= 6429 6430
imp 6431 83
all 6432
imp 6433 83
imp 107 6434
imp 6427 6435
all 6436
= 1822 111
imp 6438 83
all 6439
imp 6440 83
+ 968 17
+ 6442 1
= 6443 134
imp 6444 83
all 6445
imp 6446 83
imp 107 6447
imp 6441 6448
all 6449
all 6450
spec 143 17 1148
spec 6451 17 6452
spec 6437 111 6453
spec 6423 1 6454
spec 91 17 1148
mp 6408 6455 6456
= 805 5
imp 6458 83
all 6459
imp 6460 83
imp 191 6416
imp 6461 6462
spec 233 111 1148
spec 6463 1 6464
+ 132 805
= 814 6466
imp 6467 83
all 6468
imp 6469 83
imp 6470 83
all 6471
imp 6472 83
imp 6473 4923
imp 4923 6473
imp 6475 83
imp 6474 6476
+ 6428 971
= 970 6478
imp 6479 83
all 6480
imp 6481 83
imp 6482 83
all 6483
imp 6484 83
imp 6485 6461
imp 6461 6485
imp 6487 83
imp 6486 6488
imp 6489 83
+ 836 1152
= 5400 6491
imp 6492 83
all 6493
imp 6494 83
imp 6495 83
all 6496
imp 6497 83
imp 6498 1877
imp 1877 6498
imp 6500 83
imp 6499 6501
imp 6502 83
all 6503
spec 851 111 1148
spec 6504 17 6505
spec 6490 1 6506
mp 6474 1148 1148
intro 6508
intro 6509
mp 6477 6507 6510
intro 6511
dne 6512
= 1 134
refl 25
law 6515
subst 6514 25 5 1148 6516
subst 5260 5 25 6517 1148
mp 6473 6513 6518
mp 4923 6465 6519
mp 191 6520 1148
mp 6203 6457 6521
mp 6372 6404 6522
= 134 1
imp 6524 6382
spec 109 25 1148
spec 6525 5 6526
mp 104 6527 1148
mp 6368 6523 6528
intro 6529
imp 4593 3307
spec 188 17 1148
spec 6531 5 6532
mp 4457 6533 1148
= 5624 1
= 5624 112
subst 373 1 0 1148 3449
refl 3901
law 6538
subst 6536 0 1 6537 6539
subst 6535 25 5 1148 6540
= 1 5624
subst 6542 3901 17 5615 6539
subst 3306 3901 5 6541 6543
mp 37 6534 6544
intro 6545
mp 191 6530 6546
mp 6364 1148 6547
intro 6548
gen 6549
mp 106 6358 6550
intro 6551
dne 6552
intro 6553
intro 6554
gen 6555
gen 6556
gen 6557
mp 862 6335 6558
intro 6559
imp 4930 4923
spec 279 17 1148
spec 6561 1 6562
+ 836 699
+ 5624 701
= 6564 6565
imp 6566 83
all 6567
imp 6568 83
imp 6569 83
all 6570
imp 6571 83
+ 804 802
+ 3901 805
= 6573 6574
imp 6575 83
all 6576
imp 6577 83
imp 6578 83
all 6579
imp 6580 83
= 883 1651
imp 6582 83
all 6583
imp 6584 83
imp 6585 83
all 6586
imp 6587 83
imp 6581 6588
+ 801 969
+ 804 971
= 6590 6591
imp 6592 83
all 6593
imp 6594 83
imp 6595 83
all 6596
imp 6597 83
imp 6598 4503
all 6599
+ 801 1150
+ 804 1152
= 6601 6602
imp 6603 83
all 6604
imp 6605 83
imp 6606 83
all 6607
imp 6608 83
= 5226 5408
imp 6610 83
all 6611
imp 6612 83
imp 6613 83
all 6614
imp 6615 83
imp 6609 6616
all 6617
all 6618
spec 826 17 1148
spec 6619 1 6620
spec 6600 0 6621
spec 6589 5 6622
+ 126 111
+ 6624 802
= 6625 884
imp 6626 83
all 6627
imp 6628 83
imp 6629 83
all 6630
imp 6631 83
= 1 3901
refl 3899
law 6634
subst 6633 3899 5 3905 6635
refl 8
law 6637
spec 6235 8 6246
mp 844 6639 1148
subst 1724 8 8 6638 6640
subst 6632 5 3899 6636 6641
mp 6572 6623 6642
mp 4640 6563 6643
intro 6644
mp 845 1148 6645
= 6564 711
imp 6647 83
all 6648
imp 6649 83
imp 6650 83
all 6651
imp 6652 83
+ 6624 805
= 1716 6654
imp 6655 83
all 6656
imp 6657 83
imp 6658 83
all 6659
imp 6660 83
imp 6632 6661
spec 6244 8 6245
spec 6662 5 6663
+ 126 0
+ 6665 805
= 1716 6666
imp 6667 83
all 6668
imp 6669 83
imp 6670 83
all 6671
imp 6672 83
imp 6588 6581
imp 4503 6598
all 6675
imp 6616 6609
all 6677
all 6678
spec 831 17 1148
spec 6679 1 6680
spec 6676 0 6681
spec 6674 5 6682
spec 4931 1 4932
mp 258 6684 1148
mp 4640 6683 6685
subst 6673 8 8 6638 6686
subst 6632 3899 5 3905 6687
mp 6653 6664 6688
intro 6689
mp 846 6646 6690
intro 6691
gen 6692
gen 6693
gen 6694
mp 852 6560 6695
intro 6696
= 700 1521
imp 6698 83
all 6699
imp 6700 83
imp 6701 83
all 6702
imp 6703 83
* 111 0
+ 17 6705
= 6706 270
imp 6707 83
all 6708
imp 6709 83
spec 6702 0 1148
= 5675 4338
spec 6708 1 1148
= 6706 1
= 147 1
+ 0 147
= 1 6716
= 6716 1
+ 0 4003
spec 3 4003 1148
= 6716 2
* 1 111
= 246 6722
spec 66 17 1148
spec 6723 1 6724
refl 4338
law 6726
subst 6721 70 4003 6725 6727
subst 6718 6719 4003 6720 6728
subst 6717 4338 4003 6729 6727
subst 6715 4003 4338 6730 6725
= 1 147
refl 70
law 6733
subst 6732 70 5 1148 6734
subst 764 70 4338 6731 6735
= 6706 25
mul0 17
law 6738
refl 5675
law 6740
subst 6737 5008 0 6739 6741
subst 6714 3899 5 3905 6742
subst 6714 5 4338 6736 6743
mp 6712 6713 6744
intro 6745
mp 6710 6711 6746
intro 6747
mp 6704 1148 6748
intro 6749
gen 6750
mp 229 1148 6751
intro 6752
dne 6753
intro 6754
gen 6755
gen 6756
mp 835 6697 6757
intro 6758
+ 111 723
+ 6760 969
+ 6359 971
= 6761 6762
imp 6763 83
all 6764
imp 6765 83
imp 6766 83
all 6767
imp 6768 83
+ 126 968
+ 6770 1150
+ 6373 1152
= 6771 6772
imp 6773 83
all 6774
imp 6775 83
imp 6776 83
all 6777
imp 6778 83
* 968 17
+ 6760 6780
= 6781 6762
imp 6782 83
all 6783
imp 6784 83
spec 6777 5 1148
spec 6783 1 1148
= 6781 1
+ 17 814
+ 723 6780
+ 111 6790
= 6791 1
+ 17 815
+ 111 4495
= 6794 1
* 1 723
+ 6796 804
+ 6359 969
= 1 6798
= 6798 1
+ 804 6796
* 5 968
+ 6359 6802
= 6803 1
+ 6796 111
+ 17 6805
+ 6802 1
+ 111 6807
+ 6802 112
= 6808 6809
+ 126 8
+ 5 127
= 6811 6812
all 6813
spec 34 17 1148
spec 6814 6796 6815
spec 6810 111 6816
+ 111 6796
+ 17 6818
+ 126 6802
+ 111 6820
= 6821 112
spec 6120 6796 6121
refl 6819
law 6824
subst 6822 6818 6805 6823 6825
+ 111 127
= 6360 6827
+ 6417 1
= 6829 6811
all 6830
spec 23 17 1148
spec 6831 111 6832
spec 6828 6796 6833
subst 6804 6819 6806 6826 6834
subst 6804 6806 6797 6817 6835
= 6798 6360
* 1 968
= 971 6838
spec 66 723 1148
spec 6839 1 6840
refl 806
law 6842
subst 6837 805 6796 6841 6843
subst 6800 6801 6797 6836 6844
subst 6799 806 6797 6845 6843
= 6794 112
= 4495 1
= 4495 127
refl 815
law 6850
subst 6849 805 6796 6841 6851
subst 6848 6818 6805 6823 6852
refl 6793
law 6854
subst 6847 815 6805 6853 6855
subst 6795 6806 6797 6817 6856
subst 6795 6797 806 6846 6857
= 6791 112
refl 6789
law 6860
subst 6859 814 815 1148 6861
subst 6792 6793 806 6858 6862
* 5 723
+ 6864 801
= 1 6791
+ 6864 126
+ 17 6867
* 17 968
+ 6869 1
+ 111 6870
+ 6869 112
= 6871 6872
spec 6814 6864 6815
spec 6873 126 6874
= 6790 1
+ 126 6864
spec 5774 6864 5775
= 6790 1809
spec 6839 5 6840
refl 814
law 6881
subst 6879 802 6864 6880 6882
subst 6876 6877 6867 6878 6883
subst 6859 814 6867 6884 6861
subst 6792 6868 6865 6875 6885
subst 6866 6789 6865 6886 6861
+ 801 6864
+ 6760 6869
= 6889 1
+ 17 6877
+ 723 6869
+ 111 6892
= 6893 112
refl 6891
law 6895
subst 6894 6877 6867 6878 6896
+ 6760 1
+ 111 1809
= 6898 6899
spec 6831 126 6832
spec 6900 6864 6901
subst 6890 6891 6868 6897 6902
subst 6890 6868 6865 6875 6903
= 6781 6898
refl 803
law 6906
subst 6905 802 6864 6880 6907
subst 6788 6888 6865 6904 6908
subst 6788 6865 6789 6887 6909
subst 6788 6789 806 6863 6910
mp 807 6787 6911
intro 6912
mp 6785 6786 6913
intro 6914
mp 6779 1148 6915
intro 6916
gen 6917
mp 818 1148 6918
intro 6919
dne 6920
mp 6769 1148 6921
intro 6922
gen 6923
mp 821 1148 6924
intro 6925
dne 6926
intro 6927
gen 6928
gen 6929
gen 6930
gen 6931
mp 832 6759 6932
intro 6933
= 6790 972
imp 6935 83
all 6936
imp 6937 83
spec 5365 5 1148
spec 6936 1 1148
= 6789 6793
+ 1 6790
+ 1 4495
= 6942 6943
= 6790 4495
imp 6944 6945
+ 1 5733
= 6947 13
= 5733 5
imp 6948 6949
all 6950
spec 46 814 1148
spec 6951 815 6952
spec 6946 17 6953
= 1 6794
subst 6955 6793 6797 6857 6855
subst 6800 6797 6793 6956 6845
subst 6788 806 6793 6957 1148
= 1 6781
subst 6959 803 6865 6909 6907
subst 6792 6865 803 6960 6886
subst 6792 803 6793 6958 6961
mp 6941 6954 6962
mp 816 6940 6963
intro 6964
mp 6938 6939 6965
intro 6966
mp 5367 1148 6967
intro 6968
gen 6969
mp 809 1148 6970
intro 6971
dne 6972
mp 979 1148 6973
intro 6974
gen 6975
mp 812 1148 6976
intro 6977
dne 6978
intro 6979
gen 6980
gen 6981
gen 6982
gen 6983
mp 827 6934 6984
intro 6985
imp 1124 83
all 6987
imp 3616 83
imp 564 6989
imp 6990 83
imp 6991 83
all 6992
imp 6993 83
imp 404 6994
imp 6995 83
imp 607 6996
imp 6997 83
imp 6998 83
all 6999
imp 7000 83
spec 615 17 1148
spec 7001 5 7002
= 700 4663
imp 7004 83
all 7005
imp 7006 83
imp 7007 83
all 7008
imp 7009 83
spec 7008 1 1148
+ 111 5008
= 5676 7012
spec 791 0 1148
= 269 1
+ 147 17
= 7016 1
+ 126 6705
= 1 7018
= 7018 1
= 7018 127
refl 7012
law 7022
subst 7021 5008 0 6739 7023
subst 7020 5624 111 5626 7024
subst 7019 7012 111 7025 7023
imp 3233 83
imp 1254 1643
= 4722 723
imp 7029 83
all 7030
imp 7031 83
imp 7032 83
imp 588 7033
imp 7034 83
imp 1663 7035
imp 7036 83
imp 7028 7037
imp 7038 83
imp 7039 1114
imp 7027 7040
imp 932 450
+ 5062 1
= 7043 968
imp 7044 83
imp 3274 7045
imp 7046 83
imp 7047 83
all 7048
imp 7049 83
imp 938 7050
imp 7051 83
imp 7042 7052
imp 7053 83
imp 932 1287
= 956 968
imp 7056 83
all 7057
imp 7058 83
imp 7059 83
imp 757 7060
imp 7061 83
imp 938 7062
imp 7063 83
imp 7055 7064
imp 7065 83
imp 7066 759
imp 7054 7067
all 7068
= 590 1149
imp 7070 83
imp 588 7071
imp 7072 83
imp 7073 83
all 7074
imp 7075 83
imp 584 7076
imp 7077 83
imp 580 7078
imp 7079 83
imp 579 1302
= 619 1149
imp 7082 83
all 7083
imp 7084 83
imp 7085 83
imp 564 7086
imp 7087 83
imp 584 7088
imp 7089 83
imp 7081 7090
imp 7091 83
= 565 968
imp 7092 7093
imp 7080 7094
all 7095
all 7096
spec 787 111 1148
spec 7097 17 7098
spec 7069 1 7099
spec 7041 5 7100
mp 1124 7101 1148
mp 1004 7102 1148
subst 7017 111 7012 7026 7103
+ 4003 5
= 1 7016
= 7016 42
refl 637
law 7108
subst 7107 70 4003 6725 7109
subst 7106 637 7105 7110 7109
+ 5 4003
spec 3893 4003 3894
= 269 25
refl 5676
law 7115
subst 7114 70 4003 6725 7116
subst 7015 7112 7105 7113 7117
subst 7015 7105 637 7111 7118
subst 7015 637 7012 7104 7119
mp 7013 7014 7120
intro 7121
mp 793 7011 7122
intro 7123
mp 7010 1148 7124
intro 7125
gen 7126
mp 6988 7003 7127
intro 7128
dne 7129
intro 7130
gen 7131
gen 7132
gen 7133
mp 800 6986 7134
intro 7135
imp 1254 579
+ 748 1
= 7138 723
imp 7139 83
imp 757 7140
imp 7141 83
imp 7142 83
all 7143
imp 7144 83
imp 1663 7145
imp 7146 83
imp 7137 7147
imp 7148 83
imp 7039 594
imp 7149 7150
imp 1663 7151
imp 7066 762
imp 7054 7153
imp 938 7154
all 7155
imp 7093 83
imp 564 7157
imp 7158 83
imp 7092 7159
imp 7080 7160
imp 584 7161
all 7162
all 7163
spec 781 111 1148
spec 7164 17 7165
spec 7156 5 7166
spec 7152 1 7167
mp 584 7168 3221
mp 601 7169 1148
mp 630 7170 1148
mp 566 1148 1148
intro 7172
intro 7173
mp 568 7171 7174
intro 7175
dne 7176
mp 566 1148 7177
intro 7178
+ 589 5
= 7180 1
spec 3 1 1148
= 7180 13
= 589 1
= 589 4003
refl 69
law 7186
subst 7185 17 0 1148 7187
subst 7184 915 0 5628 7188
refl 565
law 7190
subst 7183 69 0 7189 7191
subst 7181 2 1 7182 7192
subst 7181 1 111 5202 7193
mp 566 1148 7194
intro 7195
mp 3197 7179 7196
intro 7197
dne 7198
intro 7199
intro 7200
gen 7201
gen 7202
gen 7203
gen 7204
mp 788 7136 7205
intro 7206
mp 584 3203 1148
= 7180 126
imp 7209 83
imp 4461 7210
imp 7211 83
+ 3265 1
= 7213 968
imp 7214 83
imp 3274 7215
imp 7216 83
= 5 17
imp 7218 83
imp 3306 7219
imp 5072 5103
imp 3270 7221
spec 3312 1 3380
spec 7222 17 7223
mp 3260 7224 1148
mp 5045 7225 1148
mp 7218 1148 1148
intro 7227
intro 7228
mp 7220 7226 7229
intro 7230
dne 7231
subst 7217 5 17 7232 1148
intro 7233
mp 5045 7234 5120
mp 753 1148 7235
intro 7236
gen 7237
mp 5039 1148 7238
intro 7239
dne 7240
intro 7241
mp 5040 7242 5134
intro 7243
mp 4461 7244 5142
intro 7245
mp 1663 5155 1148
mp 5043 7246 7247
intro 7248
mp 591 7249 3421
intro 7250
mp 588 7251 3429
intro 7252
mp 594 7253 1148
mp 7212 1148 7254
intro 7255
gen 7256
mp 596 7208 7257
intro 7258
dne 7259
intro 7260
intro 7261
intro 7262
gen 7263
gen 7264
gen 7265
gen 7266
mp 782 7207 7267
intro 7268
= 723 192
imp 7270 83
all 7271
spec 541 126 1148
spec 4595 126 4600
mp 4585 7274 4605
intro 5118
intro 7276
mp 752 1148 7277
intro 7278
dne 7279
mp 747 7275 7280
mp 938 7273 7281
= 126 17
imp 763 83
imp 7283 7284
imp 7285 83
= 396 6
imp 7287 83
all 7288
imp 7289 83
* 192 126
+ 7291 111
= 7292 968
imp 7293 83
imp 7290 7294
imp 7295 83
* 192 17
+ 7297 5
= 7298 968
imp 7299 83
imp 172 7300
imp 7301 83
= 112 723
imp 7303 83
all 7304
imp 7305 83
= 1809 111
imp 7307 83
all 7308
imp 7309 83
= 8 968
imp 7311 83
all 7312
imp 7313 83
imp 7314 2164
imp 1826 7315
spec 213 126 1148
spec 7316 17 7317
= 478 167
imp 7319 83
all 7320
imp 7321 83
* 6 111
+ 7323 17
= 7324 1149
+ 58 126
= 7326 1149
= 8 126
imp 7328 83
all 7329
imp 7330 83
imp 7327 7331
imp 7325 7332
imp 7322 7333
= 396 335
imp 7335 83
all 7336
imp 7337 83
* 167 5
+ 7339 111
= 7340 1183
* 167 1
+ 7342 723
= 7343 1183
imp 7344 203
imp 7341 7345
imp 7338 7346
all 7347
= 5057 395
imp 7349 83
all 7350
imp 7351 83
* 335 5
+ 7353 126
= 7354 1333
+ 547 17
= 7356 1333
imp 7357 203
imp 7355 7358
imp 7352 7359
all 7360
all 7361
= 730 2188
= 733 2188
imp 7364 203
imp 7363 7365
imp 728 7366
all 7367
all 7368
all 7369
v n11
= 730 7371
= 733 7371
imp 7373 203
imp 7372 7374
imp 728 7375
all 7376
all 7377
all 7378
all 7379
spec 742 968 1148
spec 7380 1 7381
spec 7370 5 7382
spec 7362 111 7383
spec 7348 17 7384
spec 7334 126 7385
mp 172 7386 1148
mp 7299 7387 1148
mp 7293 7388 1148
mp 7310 7318 7389
= 5057 167
imp 7391 83
all 7392
imp 7393 83
* 6 723
+ 7395 126
= 7396 1149
+ 58 17
= 7398 1149
imp 7399 7314
imp 7397 7400
imp 7394 7401
= 5079 335
imp 7403 83
all 7404
imp 7405 83
+ 7339 723
= 7407 1183
+ 7342 111
= 7409 1183
imp 7410 203
imp 7408 7411
imp 7406 7412
all 7413
+ 1341 1
= 7415 395
imp 7416 83
all 7417
imp 7418 83
+ 7353 968
= 7420 1333
imp 7421 7358
imp 7419 7422
all 7423
all 7424
spec 7370 111 7382
spec 7425 5 7426
spec 7414 126 7427
spec 7402 17 7428
mp 7290 7429 1148
mp 7293 7430 1148
mp 7299 7431 1148
mp 7306 7390 7432
mp 7283 1148 7433
+ 7291 5
= 7292 7435
= 6119 42
imp 7437 7283
= 5773 13
imp 7439 3305
all 7440
spec 46 111 1148
spec 7441 5 7442
spec 7438 7291 7443
= 7396 1
= 1149 1
= 7324 7398
subst 1287 126 17 7433 2059
refl 7298
law 7449
subst 7447 17 126 7448 7450
= 1 7324
subst 7452 7298 968 1148 7450
subst 7446 7298 7435 7451 7453
subst 7445 968 7435 7454 1148
mp 7436 7444 7455
mp 763 7434 7456
intro 7457
intro 7458
mp 7299 1148 1148
intro 7460
intro 7461
mp 7301 1148 7462
intro 7463
dne 7464
mp 7299 7459 7465
intro 7466
mp 172 1148 1148
intro 7468
intro 7469
mp 7301 1148 7470
intro 7471
dne 7472
mp 172 7467 7473
intro 7474
+ 6722 17
= 7476 1149
imp 7477 83
imp 4056 7478
imp 7479 83
subst 7480 723 192 1148 1148
mp 7302 7475 7481
intro 7482
mp 7293 1148 1148
intro 7484
intro 7485
mp 7295 1148 7486
intro 7487
dne 7488
mp 7293 7483 7489
intro 7490
mp 7290 1148 1148
intro 7492
intro 7493
mp 7295 1148 7494
intro 7495
dne 7496
mp 7290 7491 7497
intro 7498
= 5057 5
imp 7500 83
all 7501
imp 7502 83
+ 6796 126
= 7504 1149
imp 7505 83
imp 7503 7506
imp 7507 83
subst 7508 723 192 1148 1148
mp 7296 7499 7509
mp 7286 1148 7510
intro 7511
gen 7512
mp 7272 7282 7513
intro 7514
dne 7515
intro 7516
intro 7517
gen 7518
gen 7519
gen 7520
gen 7521
gen 7522
gen 7523
mp 775 7269 7524
intro 7525
* 724 17
+ 7527 126
s 7528
+ 7529 1
= 7530 7528
imp 7531 83
all 7532
imp 7533 83
spec 180 730 1148
* 724 5
+ 7536 111
+ 7537 1
= 7538 7528
imp 7539 83
all 7540
imp 7541 83
= 7530 7537
imp 7543 83
all 7544
imp 7545 83
* 1226 111
+ 7547 723
s 7548
+ 7549 1
* 1226 17
+ 7551 126
= 7550 7552
imp 7553 83
all 7554
imp 7555 83
+ 7552 1
= 7557 5
imp 7558 83
all 7559
imp 7560 83
= 7550 5
imp 7562 83
all 7563
imp 7564 83
imp 7561 7565
imp 7556 7566
* 1341 126
+ 7568 968
s 7569
+ 7570 1
= 7571 17
imp 7572 83
all 7573
imp 7574 83
= 7571 5
imp 7576 83
all 7577
imp 7578 83
imp 107 7579
imp 7575 7580
all 7581
s 730
spec 124 7583 1148
spec 7582 733 7584
spec 7567 730 7585
+ 7527 724
+ 7587 1
= 7588 7537
imp 7589 83
all 7590
imp 7591 83
= 7530 7587
imp 7593 83
all 7594
imp 7595 83
+ 7547 1226
= 7550 7597
imp 7598 83
all 7599
imp 7600 83
+ 7597 1
= 7602 5
imp 7603 83
all 7604
imp 7605 83
imp 7606 7565
imp 7601 7607
+ 729 395
spec 7582 7609 7584
spec 7608 733 7610
+ 7527 395
+ 7612 1
= 7613 7587
imp 7614 83
all 7615
imp 7616 83
= 7530 7612
imp 7618 83
all 7619
imp 7620 83
+ 7547 724
= 7550 7622
imp 7623 83
all 7624
imp 7625 83
+ 7622 1
= 7627 5
imp 7628 83
all 7629
imp 7630 83
imp 7631 7565
imp 7626 7632
+ 729 335
spec 7582 7634 7584
spec 7633 7609 7635
= 7583 7634
= 7529 1
imp 7638 7565
spec 109 7583 1148
spec 7639 7634 7640
= 1 7612
addS 729 111
law 7643
refl 7634
law 7645
subst 7642 7634 7583 7644 7646
mp 7637 7641 7647
mp 7621 7636 7648
+ 7527 1
= 7650 7527
imp 7651 83
all 7652
imp 7653 83
+ 7547 1
= 7655 7547
imp 7656 83
all 7657
imp 7658 83
+ 7547 5
= 7627 7660
imp 7661 83
all 7662
imp 7663 83
imp 7503 7664
imp 7659 7665
+ 7568 1
= 7667 7568
imp 7668 83
all 7669
imp 7670 83
+ 7568 17
+ 7672 1
+ 7568 5
= 7673 7674
imp 7675 83
all 7676
imp 7677 83
imp 107 7678
imp 7671 7679
all 7680
s 1183
* 7682 723
+ 7683 1
= 7684 111
imp 7685 83
all 7686
imp 7687 83
+ 7683 17
+ 7689 1
= 7690 134
imp 7691 83
all 7692
imp 7693 83
imp 107 7694
imp 7688 7695
all 7696
all 7697
spec 143 729 1148
spec 7698 729 7699
spec 7681 335 7700
spec 7666 395 7701
spec 91 729 1148
mp 7654 7702 7703
mp 728 7704 1148
mp 7617 7649 7705
mp 7596 7611 7706
+ 7536 1
= 7708 7537
imp 7709 83
all 7710
imp 7711 83
= 7588 7536
imp 7713 83
all 7714
imp 7715 83
= 7602 7551
imp 7717 83
all 7718
imp 7719 83
+ 7551 1
= 7721 5
imp 7722 83
all 7723
imp 7724 83
imp 7725 7606
imp 7720 7726
+ 7568 1341
+ 7728 1
= 7729 17
imp 7730 83
all 7731
imp 7732 83
= 7729 5
imp 7734 83
all 7735
imp 7736 83
imp 107 7737
imp 7733 7738
all 7739
spec 124 7609 1148
spec 7740 732 7741
spec 7727 733 7742
* 724 167
+ 7744 1
= 7745 7536
imp 7746 83
all 7747
imp 7748 83
= 7588 7744
imp 7750 83
all 7751
imp 7752 83
* 1226 335
= 7602 7754
imp 7755 83
all 7756
imp 7757 83
+ 7754 1
= 7759 5
imp 7760 83
all 7761
imp 7762 83
imp 7763 7606
imp 7758 7764
* 395 6
spec 7740 7766 7741
spec 7765 732 7767
= 7609 7766
= 7587 1
imp 7770 7606
spec 109 7609 1148
spec 7771 7766 7772
= 1 7744
mulS 395 5
law 7775
refl 7766
law 7777
subst 7774 7766 7609 7776 7778
mp 7769 7773 7779
mp 7753 7768 7780
= 5057 724
imp 7782 83
all 7783
imp 7784 83
= 5079 1226
imp 7786 83
all 7787
imp 7788 83
= 7759 1227
imp 7790 83
all 7791
imp 7792 83
imp 4056 7793
imp 7789 7794
= 7415 1341
imp 7796 83
all 7797
imp 7798 83
* 1341 17
+ 7800 1
= 7801 1342
imp 7802 83
all 7803
imp 7804 83
imp 107 7805
imp 7799 7806
all 7807
+ 7682 1
= 7809 111
imp 7810 83
all 7811
imp 7812 83
* 7682 17
+ 7814 1
= 7815 147
imp 7816 83
all 7817
imp 7818 83
imp 107 7819
imp 7813 7820
all 7821
all 7822
spec 156 395 1148
spec 7823 395 7824
spec 7808 6 7825
spec 7795 1 7826
spec 91 395 1148
mp 7785 7827 7828
mp 185 7829 1148
mp 7749 7781 7830
mp 7716 7743 7831
= 733 733
spec 7710 17 1148
refl 733
law 7835
mp 7833 7834 7836
intro 7837
mp 7712 7832 7838
mp 7592 7707 7839
mp 7546 7586 7840
= 733 730
= 7537 1
imp 7843 7561
spec 109 733 1148
spec 7844 730 7845
= 1 7528
refl 730
law 7848
subst 7847 730 723 1148 7849
subst 7843 723 730 7850 1148
mp 7842 7846 7851
mp 7542 7841 7852
mp 7534 7535 7853
intro 7854
mp 185 7855 4085
intro 7856
dne 7857
intro 7858
intro 7859
intro 7860
gen 7861
gen 7862
gen 7863
gen 7864
gen 7865
gen 7866
mp 743 7526 7867
intro 7868
= 883 1717
imp 7870 83
all 7871
imp 7872 83
imp 7873 83
all 7874
imp 7875 83
= 4495 2244
imp 7877 83
all 7878
imp 7879 83
imp 7880 83
all 7881
imp 7882 83
spec 7881 1 1148
= 702 700
spec 7871 5 1148
+ 126 5062
= 1 7887
refl 700
law 7889
subst 7888 700 702 1148 7890
mp 7885 7886 7891
intro 7892
mp 7873 7884 7893
intro 7894
mp 7883 1148 7895
intro 7896
gen 7897
mp 705 1148 7898
intro 7899
dne 7900
mp 7876 1148 7901
intro 7902
gen 7903
mp 708 1148 7904
intro 7905
dne 7906
intro 7907
gen 7908
gen 7909
gen 7910
mp 722 7869 7911
intro 7912
spec 4223 1 1148
subst 513 5 684 1148 3677
= 3984 1
= 3987 1
+ 1 55
= 3990 8
spec 56 1 1148
refl 7918
law 7921
subst 7919 55 1 7920 7922
+ 1 1168
= 3987 7924
refl 2501
law 7926
subst 7925 55 1 7920 7927
subst 7917 7918 684 7923 7928
spec 2502 1 2508
subst 7916 2501 684 7929 7930
= 1083 64
subst 7932 361 2428 2476 4168
subst 4088 2500 684 7931 7933
subst 4088 684 5 7915 7934
mp 689 7914 7935
intro 7936
mp 4225 1148 7937
intro 7938
gen 7939
mp 687 1148 7940
intro 7941
dne 7942
intro 7943
mp 693 1148 7944
spec 3672 1 1148
subst 4166 667 5 1148 4168
subst 764 667 684 7934 7947
mp 685 7946 7948
intro 7949
mp 3674 1148 7950
intro 7951
gen 7952
mp 691 1148 7953
intro 7954
dne 7955
intro 7956
mp 694 7945 7957
intro 7958
gen 7959
mp 698 7913 7960
intro 7961
= 8 51
imp 7963 83
all 7964
imp 7965 83
spec 213 1 1148
spec 212 51 7967
spec 655 1 1148
spec 654 51 7969
mp 676 1148 1148
intro 7971
intro 7972
mp 678 1148 7973
intro 7974
dne 7975
mp 662 7976 1889
mp 666 1148 1148
intro 7978
intro 7979
mp 674 7977 7980
intro 7981
dne 7982
mp 666 7970 7983
mp 7966 7968 7984
spec 3211 1 3212
spec 96 1 1148
mp 96 7986 7987
subst 190 0 1 1148 3217
mp 190 1148 7989
intro 7990
mp 1885 7988 7991
mp 219 7985 7992
intro 7993
intro 7994
gen 7995
gen 7996
mp 683 7962 7997
intro 7998
+ 3896 1
= 8000 3892
imp 8001 83
all 8002
imp 8003 83
= 6829 18
imp 8005 83
all 8006
imp 8007 83
imp 8008 6349
all 8009
spec 165 5 1148
spec 8010 1 8011
spec 163 51 8012
= 168 3892
imp 8014 83
all 8015
imp 8016 83
= 8000 167
imp 8018 83
all 8019
imp 8020 83
+ 111 51
+ 8022 1
= 8023 335
imp 8024 83
all 8025
imp 8026 83
= 8023 5
imp 8028 83
all 8029
imp 8030 83
imp 4056 8031
imp 8027 8032
+ 126 51
+ 8034 1
= 8035 17
imp 8036 83
all 8037
imp 8038 83
= 8035 5
imp 8040 83
all 8041
imp 8042 83
imp 107 8043
imp 8039 8044
all 8045
spec 124 3892 1148
spec 8046 6 8047
spec 8033 2481 8048
= 3892 6
imp 3898 8031
spec 109 3892 1148
spec 8051 6 8052
= 1 167
refl 6
law 8055
subst 8054 6 2435 3915 8056
subst 3898 2435 6 8057 3895
mp 8050 8053 8058
mp 8021 8049 8059
= 7 3892
imp 8061 83
all 8062
imp 8063 83
imp 185 4056
imp 7322 8065
spec 6212 192 6213
spec 8066 2481 8067
mp 172 8068 1148
= 192 2481
= 6 1
imp 8071 185
spec 109 192 1148
spec 8072 2481 8073
= 1 3892
spec 15 1 1148
spec 14 51 8076
refl 2481
law 8078
subst 8075 2481 215 8077 8079
= 3892 1
s 5014
= 3900 192
add0 1
law 8084
refl 8082
law 8086
subst 8083 5014 1 8085 8087
addS 1 0
law 8089
subst 8081 8082 192 8088 8090
subst 8075 2481 192 8091 8079
subst 8071 2481 215 8077 8092
subst 8071 215 2481 8080 8093
mp 8070 8074 8094
mp 8064 8069 8095
mp 8017 8060 8096
mp 8004 8013 8097
intro 8098
gen 8099
gen 8100
mp 656 7999 8101
intro 8102
= 565 126
imp 8104 83
imp 564 8105
imp 8106 83
imp 8107 83
all 8108
imp 8109 83
imp 8110 83
all 8111
imp 8112 83
imp 219 8113
spec 577 5 1148
spec 8114 1 8115
mp 219 8116 7992
imp 630 83
all 8118
imp 8119 83
imp 7039 83
all 8121
imp 8122 83
spec 8121 1 1148
imp 594 7039
imp 762 7066
all 8126
imp 7159 7092
all 8128
all 8129
spec 634 111 1148
spec 8130 17 8131
spec 8127 5 8132
spec 8125 1 8133
mp 569 8134 1148
mp 630 8124 8135
intro 8136
mp 8123 1148 8137
intro 8138
gen 8139
mp 571 1148 8140
intro 8141
dne 8142
mp 8120 1148 8143
intro 8144
gen 8145
mp 574 8117 8146
intro 8147
dne 8148
mp 651 1148 8149
intro 8150
= 5 5
imp 190 8152
+ 59 17
= 8154 17
imp 8155 83
all 8156
imp 8157 83
imp 8158 83
imp 185 8159
imp 8160 83
imp 219 8161
imp 8162 83
imp 8153 8163
imp 8164 83
spec 649 5 1148
intro 3677
mp 8153 1148 8167
spec 1886 1 1887
mp 219 8169 1148
mp 1884 8170 6537
intro 8171
dne 8172
intro 8173
mp 8162 8168 8174
intro 8175
mp 8165 8166 8176
intro 8177
mp 651 1148 8178
intro 8179
mp 191 8151 8180
intro 8181
dne 8182
gen 8183
gen 8184
mp 653 8103 8185
intro 8186
spec 1886 17 1887
= 215 167
imp 8189 83
all 8190
imp 8191 83
imp 185 219
imp 8192 8193
spec 4598 192 4599
spec 8194 17 8195
spec 4602 1 4603
mp 96 8197 7987
mp 238 8196 8198
mp 564 1148 1148
intro 8200
intro 8201
mp 568 1148 8202
intro 8203
dne 8204
mp 564 8199 8205
mp 584 8188 8206
refl 17
law 8208
subst 617 17 0 1148 8209
mp 3204 8207 8210
intro 8211
dne 8212
intro 8213
mp 618 1148 8214
mp 564 1148 8205
spec 621 5 1148
mp 568 1148 7174
intro 8218
dne 8219
mp 566 8217 8220
intro 8221
mp 623 8216 8222
intro 8223
intro 8224
mp 627 8215 8225
intro 8226
intro 8227
gen 8228
gen 8229
gen 8230
gen 8231
mp 635 8187 8232
intro 8233
imp 6988 83
imp 762 83
all 8236
imp 8237 83
imp 1663 8238
imp 8239 83
imp 4721 8240
imp 8241 83
imp 8242 83
all 8243
imp 8244 83
spec 8243 5 1148
imp 594 7149
imp 762 7054
all 8248
imp 7159 7080
all 8250
all 8251
spec 605 111 1148
spec 8252 17 8253
spec 8249 5 8254
spec 8247 1 8255
mp 569 8256 1148
mp 601 8246 8257
intro 8258
mp 8245 1148 8259
intro 8260
gen 8261
mp 571 1148 8262
intro 8263
dne 8264
mp 8235 1148 8265
intro 8266
gen 8267
mp 574 8117 8268
intro 8269
dne 8270
mp 614 1148 8271
intro 8272
imp 190 4952
+ 5004 1
= 8275 17
imp 8276 83
imp 298 8277
imp 8278 83
imp 8279 83
all 8280
imp 8281 83
imp 219 8282
imp 8283 83
imp 8274 8284
imp 8285 83
spec 612 0 1148
mp 8274 1148 5001
mp 8283 8288 8174
intro 8289
mp 8286 8287 8290
intro 8291
mp 614 1148 8292
intro 8293
mp 191 8273 8294
intro 8295
dne 8296
gen 8297
gen 8298
mp 616 8234 8299
intro 8300
mp 580 1148 8214
spec 595 1 1148
mp 569 8303 1148
intro 8304
intro 8305
mp 598 8302 8306
intro 8307
intro 8308
gen 8309
gen 8310
gen 8311
gen 8312
mp 606 8301 8313
intro 8314
spec 541 1 1148
mp 219 8316 1148
imp 1120 83
all 8318
imp 8319 83
imp 6994 83
all 8321
imp 8322 83
subst 513 5 192 1148 3677
= 7 167
imp 8325 83
all 8326
imp 8327 83
+ 7342 5
= 8329 126
imp 8330 83
all 8331
imp 8332 83
imp 8333 83
imp 8328 8334
imp 8335 83
imp 8336 83
all 8337
spec 559 1 1148
spec 558 17 8339
= 7 395
imp 8341 83
all 8342
imp 8343 83
+ 7353 1
= 8345 723
imp 8346 83
imp 8344 8347
imp 8348 83
imp 8349 83
all 8350
imp 8351 83
imp 8352 83
all 8353
imp 8354 83
= 7 724
imp 8356 83
all 8357
imp 8358 83
+ 729 1
= 8360 968
imp 8361 83
imp 8359 8362
imp 8363 83
imp 8364 83
all 8365
imp 8366 83
imp 8367 83
all 8368
imp 8369 83
spec 8368 1 1148
= 168 335
imp 8372 83
all 8373
imp 8374 83
imp 8375 8331
imp 8376 83
spec 8350 5 1148
mp 8375 1148 1148
mp 8330 8379 1148
intro 8380
mp 8377 8378 8381
intro 8382
mp 8352 8371 8383
intro 8384
mp 8370 1148 8385
intro 8386
gen 8387
mp 8332 1148 8388
intro 8389
dne 8390
intro 8391
mp 8333 1148 1148
intro 8393
intro 8394
mp 8335 1148 8395
intro 8396
dne 8397
mp 8333 8392 8398
intro 8399
mp 8328 1148 1148
intro 8401
intro 8402
mp 8335 1148 8403
intro 8404
dne 8405
mp 8328 8400 8406
intro 8407
mp 8336 8408 1148
mp 8355 1148 8409
intro 8410
gen 8411
mp 8338 8340 8412
intro 8413
dne 8414
subst 8323 192 5 8324 8415
mp 8320 1148 8416
intro 8417
gen 8418
mp 195 8317 8419
intro 8420
dne 8421
intro 8422
gen 8423
gen 8424
mp 578 8315 8425
intro 8426
= 548 167
imp 8428 83
all 8429
imp 8430 83
imp 8431 83
imp 546 8432
imp 8433 83
imp 8434 83
all 8435
imp 8436 83
imp 558 8437
all 8438
= 8329 0
imp 8440 83
all 8441
imp 8442 83
imp 8443 83
imp 8328 8444
imp 8445 83
imp 8446 83
all 8447
imp 8448 83
ind 558
+ 58 0
= 8451 0
imp 8452 83
all 8453
imp 8454 83
imp 8455 83
imp 238 8456
imp 8457 83
spec 8447 0 1148
spec 238 1 1148
mp 238 1148 8460
* 192 0
+ 8462 0
= 8463 0
spec 8453 0 1148
* 6 0
+ 8466 0
= 8467 1
mul0 192
law 8469
add0 8462
law 8471
subst 8468 8462 0 8470 8472
mp 8464 8465 8473
intro 8474
mp 8455 8461 8475
intro 8476
mp 8458 8459 8477
intro 8478
mp 8449 8450 8479
+ 732 5
= 8481 335
imp 8482 83
all 8483
imp 8484 83
imp 8485 83
imp 8344 8486
imp 8487 83
imp 8488 83
all 8489
imp 8490 83
mp 552 1148 1148
intro 8492
intro 8493
mp 554 1148 8494
intro 8495
dne 8496
* 724 1
+ 8498 5
= 8499 395
imp 8500 83
all 8501
imp 8502 83
imp 8503 83
imp 8359 8504
imp 8505 83
imp 8506 83
all 8507
imp 8508 83
= 6 335
imp 8510 83
+ 1206 1
= 8512 395
imp 8513 83
all 8514
imp 8515 83
+ 732 167
= 8517 335
imp 8518 83
all 8519
imp 8520 83
imp 8521 83
imp 8516 8522
imp 8523 83
spec 8507 6 1148
= 168 395
imp 8526 83
all 8527
imp 8528 83
imp 3891 83
= 341 5
imp 8531 83
all 8532
imp 8533 83
imp 8530 8534
imp 4056 8535
spec 209 6 1148
spec 8536 335 8537
mp 8529 8538 1148
mp 8511 8539 1148
mp 8516 1148 8540
+ 547 6
= 8542 167
spec 8519 1 1148
+ 729 167
= 8545 1
s 548
+ 729 17
s 8548
= 8549 192
refl 8547
law 8551
subst 8550 548 17 1148 8552
addS 547 5
law 8554
subst 8546 8547 167 8553 8555
mp 8543 8544 8556
intro 8557
mp 8521 8541 8558
intro 8559
mp 8524 8525 8560
intro 8561
mp 8509 1148 8562
intro 8563
+ 732 0
= 8565 335
imp 8566 83
all 8567
imp 8568 83
imp 8569 83
imp 4589 8570
imp 8571 83
spec 8507 0 1148
spec 238 111 1148
mp 4589 1148 8574
* 335 192
+ 8576 0
= 8577 167
spec 8567 192 1148
+ 7766 0
= 8580 1
+ 547 335
= 7609 1
+ 64 1
+ 64 167
= 8584 8585
= 1 395
subst 8054 6 335 1148 8056
refl 335
law 8589
subst 8587 335 6 8588 8590
+ 58 6
refl 8592
law 8593
subst 8586 6 335 8591 8594
subst 8583 8542 167 8556 8595
mulS 335 1
law 8597
add0 8576
law 8599
subst 8581 8576 8582 8598 8600
subst 8581 8582 167 8596 8601
mp 8578 8579 8602
intro 8603
mp 8569 8575 8604
intro 8605
mp 8572 8573 8606
intro 8607
mp 8509 1148 8608
intro 8609
mp 8511 8564 8610
intro 8611
dne 8612
mp 8509 1148 8613
intro 8614
gen 8615
mp 551 8497 8616
intro 8617
dne 8618
intro 8619
mp 546 1148 1148
intro 8621
intro 8622
mp 554 1148 8623
intro 8624
dne 8625
mp 546 8620 8626
mp 8491 1148 8627
intro 8628
gen 8629
mp 557 1148 8630
intro 8631
dne 8632
intro 8633
gen 8634
mp 8439 8480 8635
gen 8636
mp 560 8427 8637
intro 8638
spec 197 1 1148
mp 191 8640 8172
intro 8641
gen 8642
mp 542 8639 8643
intro 8644
imp 533 83
imp 7966 8646
imp 366 8647
all 8648
* 361 361
= 1844 8650
imp 8651 83
all 8652
imp 8653 83
= 1844 309
imp 8655 83
all 8656
imp 8657 83
imp 203 8646
imp 366 8659
all 8660
imp 8661 540
imp 8658 8662
imp 529 8663
spec 523 525 1148
spec 8664 51 8665
+ 361 51
= 8667 525
spec 527 51 1148
= 8667 1
= 8667 2481
refl 8667
law 8672
subst 8671 361 2428 2476 8673
subst 8670 2431 2429 2442 8674
subst 8670 2429 525 2480 8675
mp 8668 8669 8676
intro 8677
mp 529 8666 8678
+ 1843 0
= 8680 8650
spec 8652 0 1148
= 8680 1
+ 51 2429
= 1 8650
= 8650 1
* 2428 2428
= 8687 1
+ 2428 2428
spec 2434 2428 2441
* 51 2428
+ 8691 8691
= 8692 1
+ 2428 8691
= 8694 2432
= 8691 1
spec 3867 51 3873
subst 8696 2486 2428 2499 8697
refl 8694
law 8699
subst 8695 8691 2428 8698 8700
+ 1 8691
= 8692 8702
refl 8692
law 8704
subst 8703 8691 2428 8698 8705
subst 8693 8694 8689 8701 8706
spec 2502 2428 2508
subst 8688 8692 8689 8707 8708
subst 8688 8689 8684 8690 8709
* 2428 361
= 8711 2500
refl 8711
law 8713
subst 8712 361 2428 2476 8714
* 1 361
= 8650 8716
refl 8650
law 8718
subst 8717 361 2428 2476 8719
subst 8686 8711 8687 8715 8720
subst 8686 8687 8684 8710 8721
subst 8685 8650 8684 8722 8719
+ 8684 0
add0 8684
law 8725
= 8680 5014
= 1843 1
+ 2429 51
= 8729 1
+ 51 2431
= 8731 215
refl 8731
law 8733
subst 8732 2431 2429 2442 8734
+ 2429 1
+ 51 2432
= 8736 8737
spec 2439 2428 2440
spec 8738 51 8739
subst 8730 8731 8684 8735 8740
s 2429
= 1 8729
+ 2429 0
s 8744
= 8745 192
add0 2429
law 8747
refl 8745
law 8749
subst 8746 8744 2429 8748 8750
addS 2429 0
law 8752
subst 8730 8745 8742 8751 8753
refl 8729
law 8755
subst 8743 8729 8742 8754 8756
= 1843 192
refl 1843
law 8759
subst 8758 525 2429 2479 8760
subst 8728 8742 8729 8757 8761
subst 8728 8729 8684 8741 8762
refl 8680
law 8764
subst 8727 1843 8684 8763 8765
subst 8683 8724 8684 8726 8766
subst 8683 8684 8650 8723 8767
mp 8681 8682 8768
intro 8769
mp 8654 8679 8770
= 362 51
imp 8772 83
all 8773
imp 8774 83
spec 180 51 1148
imp 107 366
imp 389 8777
all 8778
spec 124 361 1148
spec 8779 1 8780
spec 8778 51 8781
mp 366 8782 1148
mp 7966 8783 1148
mp 8775 8776 8784
intro 8785
intro 8786
intro 8787
gen 8788
mp 8649 8771 8789
mp 540 8645 8790
intro 8791
= 315 126
imp 8793 83
all 8794
imp 8795 83
= 396 309
imp 8797 83
all 8798
imp 8799 83
imp 8800 83
imp 8796 8801
imp 8802 83
imp 8803 107
all 8804
imp 8805 509
imp 366 8806
all 8807
imp 8808 83
imp 389 8809
imp 8810 83
imp 519 8811
imp 8811 519
imp 8813 83
imp 8812 8814
spec 503 5 1148
mp 8813 1148 1148
intro 8817
intro 8818
mp 8815 8816 8819
intro 8820
dne 8821
mp 389 1148 1148
imp 1513 83
imp 6172 8824
imp 366 8825
spec 8826 1 1148
mp 366 8827 1148
imp 4056 83
imp 8829 6172
spec 304 5 1148
spec 8830 1 8831
imp 8803 83
all 8833
spec 357 17 1148
= 396 126
imp 8836 83
all 8837
imp 8838 83
spec 180 111 1148
* 335 335
+ 8841 1
= 8842 126
imp 8843 83
all 8844
imp 8845 83
= 396 8841
imp 8847 83
all 8848
imp 8849 83
* 395 395
= 5057 8851
imp 8852 83
all 8853
imp 8854 83
+ 8851 1
= 8856 5
imp 8857 83
all 8858
imp 8859 83
imp 8860 7503
imp 8855 8861
= 5079 17
imp 8863 83
all 8864
imp 8865 83
= 5079 5
imp 8867 83
all 8868
imp 8869 83
imp 107 8870
imp 8866 8871
all 8872
* 167 167
spec 124 335 1148
spec 8873 8874 8875
spec 8862 111 8876
mp 8850 8877 1148
= 8842 306
imp 8879 83
all 8880
imp 8881 83
= 8856 468
imp 8883 83
all 8884
imp 8885 83
= 469 5
imp 8887 83
all 8888
imp 8889 83
imp 8890 8860
imp 8886 8891
* 724 724
+ 8893 1
= 8894 17
imp 8895 83
all 8896
imp 8897 83
= 8894 5
imp 8899 83
all 8900
imp 8901 83
imp 107 8902
imp 8898 8903
all 8904
* 1 1
spec 124 8874 1148
spec 8905 8906 8907
spec 8892 111 8908
= 8856 69
imp 8910 83
all 8911
imp 8912 83
imp 4593 8913
imp 6209 8914
= 5057 111
imp 8916 83
all 8917
imp 8918 83
= 7650 147
imp 8920 83
all 8921
imp 8922 83
imp 107 8923
imp 8919 8924
all 8925
= 5079 111
imp 8927 83
all 8928
imp 8929 83
= 7721 147
imp 8931 83
all 8932
imp 8933 83
imp 107 8934
imp 8930 8935
all 8936
all 8937
spec 156 167 1148
spec 8938 1 8939
spec 8926 167 8940
spec 8915 1 8941
imp 120 4593
imp 400 8943
= 5057 17
imp 8945 83
all 8946
imp 8947 83
imp 107 7503
imp 8948 8949
all 8950
spec 124 167 1148
spec 8951 5 8952
spec 8944 1 8953
mp 4457 8954 1148
= 315 723
imp 8956 83
all 8957
imp 8958 83
= 5057 309
imp 8960 83
all 8961
imp 8962 83
imp 8963 83
imp 8959 8964
imp 8965 83
imp 8966 120
spec 8967 1 1148
mp 8803 8968 1148
mp 107 8955 8969
mp 4056 8942 8970
mp 4056 8971 8970
mp 8882 8909 8972
mp 8796 1148 1148
intro 8974
intro 8975
mp 8802 1148 8976
intro 8977
dne 8978
mp 8796 8973 8979
mp 8846 8878 8980
mp 8839 8840 8981
mp 83 1148 8982
intro 8983
gen 8984
mp 8834 8835 8985
intro 8986
dne 8987
intro 8988
mp 302 8832 8989
mp 203 8828 8990
mp 508 8991 1148
intro 8992
intro 8993
intro 8994
gen 8995
mp 8808 8823 8996
intro 8997
mp 8811 8822 8998
intro 8999
intro 9000
intro 9001
gen 9002
gen 9003
mp 524 8792 9004
intro 9005
mp 366 1148 1148
intro 9007
intro 9008
mp 378 1148 9009
intro 9010
dne 9011
mp 366 1148 9012
imp 485 83
all 9014
spec 357 5 1148
imp 4056 380
imp 1509 9017
imp 258 9018
spec 393 5 1148
spec 9019 17 9020
mp 1028 9021 1148
mp 389 9022 1148
spec 8066 17 8067
= 478 6
imp 9025 83
all 9026
imp 9027 83
imp 120 9028
spec 174 5 1148
spec 9029 1 9030
imp 8803 120
spec 9032 1 1148
mp 485 9033 1148
mp 107 9031 9034
mp 172 9024 9035
imp 8803 588
spec 429 17 1148
mp 1509 1148 1148
intro 9039
intro 9040
mp 1518 1148 9041
intro 9042
dne 9043
mp 1509 9038 9044
spec 9037 1 9045
mp 485 9046 1148
mp 564 9036 9047
mp 876 9023 9048
mp 1519 9049 1148
mp 83 1148 9050
intro 9051
gen 9052
mp 9015 9016 9053
intro 9054
dne 9055
intro 9056
intro 9057
intro 9058
gen 9059
mp 495 9013 9060
intro 9061
intro 9062
mp 499 1148 9063
spec 466 1 1148
mp 366 9065 1148
mp 380 9066 1148
imp 8966 107
all 9068
imp 9069 8824
imp 366 9070
spec 9071 1 1148
imp 1991 83
imp 9073 366
imp 219 9074
spec 209 51 1148
spec 9075 1 9076
spec 454 1 1148
spec 453 17 9078
= 64 17
spec 506 5 1148
* 5 17
= 9082 1
= 1 69
= 70 4003
spec 66 5 1148
spec 9085 1 9086
subst 9084 59 64 9087 2630
subst 9083 59 17 1148 9088
mp 9080 9081 9089
intro 9090
mp 508 9079 9091
imp 366 219
imp 662 9093
spec 4598 361 4599
spec 9094 17 9095
spec 101 51 1148
mp 662 9096 9097
mp 1509 9098 1148
mp 584 8188 9099
mp 3204 9100 8210
intro 9101
mp 3197 9092 9102
mp 190 9103 7989
intro 9104
mp 1885 7988 9105
mp 219 9077 9106
imp 4056 765
spec 188 5 1148
spec 9108 17 9109
mp 876 9110 1148
= 70 17
subst 373 1 51 1148 3449
spec 53 5 1148
subst 9112 51 1 9113 9114
subst 9084 59 5 9115 2630
subst 764 59 17 1148 9116
mp 7218 9111 9117
intro 9118
refl 51
law 9120
subst 371 51 1 1148 9121
mp 371 9119 9122
intro 9123
mp 9073 9107 9124
mp 366 9072 9125
= 469 126
imp 9127 83
all 9128
imp 9129 83
* 111 111
+ 9131 1
= 9132 723
imp 9133 83
all 9134
imp 9135 83
imp 9136 8967
= 469 968
imp 9138 83
all 9139
imp 9140 83
= 315 968
imp 9142 83
all 9143
imp 9144 83
= 5079 309
imp 9146 83
all 9147
imp 9148 83
imp 9149 83
imp 9145 9150
imp 9151 83
imp 9152 107
imp 9141 9153
all 9154
spec 489 111 1148
spec 9155 5 9156
spec 9137 1 9157
all 592
imp 9159 83
= 469 589
imp 9161 83
all 9162
imp 9163 83
= 9132 748
imp 9165 83
all 9166
imp 9167 83
= 7138 5
imp 9169 83
all 9170
imp 9171 83
= 9132 5
imp 9173 83
all 9174
imp 9175 83
imp 9172 9176
imp 9168 9177
* 126 126
+ 9179 1
= 9180 17
imp 9181 83
all 9182
imp 9183 83
= 9180 5
imp 9185 83
all 9186
imp 9187 83
imp 107 9188
imp 9184 9189
all 9190
spec 124 306 1148
spec 9191 69 9192
spec 9178 111 9193
= 25 17
imp 9195 83
all 9196
imp 9197 83
= 25 111
imp 9199 83
all 9200
imp 9201 83
= 112 126
imp 9203 83
all 9204
imp 9205 83
= 9132 699
imp 9207 83
all 9208
imp 9209 83
imp 120 9210
imp 9206 9211
= 127 723
imp 9213 83
all 9214
imp 9215 83
= 146 802
imp 9217 83
all 9218
imp 9219 83
imp 107 9220
imp 9216 9221
all 9222
= 7043 147
imp 9224 83
all 9225
imp 9226 83
imp 107 9227
imp 7310 9228
all 9229
all 9230
spec 156 5 1148
spec 9231 17 9232
spec 9223 5 9233
spec 9212 5 9234
imp 116 83
imp 6203 83
imp 9237 7331
spec 205 17 1148
spec 9238 5 9239
mp 9236 9240 1148
mp 9202 9235 9241
spec 91 5 1148
mp 9198 9242 9243
mp 9164 9194 9244
= 69 111
imp 7184 9172
spec 109 69 1148
spec 9247 111 9248
mp 9246 9249 1148
mp 9160 9245 9250
mp 9130 9158 9251
mp 8803 9252 1148
intro 9253
gen 9254
mp 8805 9126 9255
mp 508 9256 9091
mp 83 1148 9257
intro 9258
all 9032
spec 9071 5 1148
mp 389 9261 1148
= 9132 126
imp 9263 83
all 9264
imp 9265 83
= 9180 723
imp 9267 83
all 9268
imp 9269 83
imp 8966 6203
imp 9270 9271
spec 9155 17 9156
spec 9272 1 9273
= 9132 589
imp 9275 83
all 9276
imp 9277 83
= 9180 748
imp 9279 83
all 9280
imp 9281 83
imp 9172 9188
imp 9282 9283
* 723 723
+ 9285 1
= 9286 17
imp 9287 83
all 9288
imp 9289 83
= 9286 5
imp 9291 83
all 9292
imp 9293 83
imp 107 9294
imp 9290 9295
all 9296
spec 124 468 1148
spec 9297 69 9298
spec 9284 111 9299
= 9180 699
imp 9301 83
all 9302
imp 9303 83
imp 6203 9304
imp 6412 9305
= 7043 802
imp 9307 83
all 9308
imp 9309 83
imp 107 9310
imp 6427 9311
all 9312
+ 6780 1
= 9314 147
imp 9315 83
all 9316
imp 9317 83
imp 107 9318
imp 6441 9319
all 9320
all 9321
spec 156 17 1148
spec 9322 17 9323
spec 9313 17 9324
spec 9306 5 9325
mp 6408 9326 6456
mp 116 9327 1148
mp 9278 9300 9328
mp 9160 9329 9250
mp 9266 9274 9330
mp 8803 9331 1148
intro 9332
gen 9333
mp 9260 9262 9334
mp 1028 9335 1148
mp 83 1148 9336
intro 9337
mp 199 9259 9338
intro 9339
dne 9340
mp 83 1148 9341
intro 9342
gen 9343
mp 369 1148 9344
intro 9345
dne 9346
intro 9347
mp 457 1148 4611
intro 9349
dne 9350
mp 298 9348 9351
intro 9352
mp 457 1148 9009
intro 9354
dne 9355
mp 366 9353 9356
intro 9357
mp 458 1148 1148
intro 9359
intro 9360
mp 460 1148 9361
intro 9362
dne 9363
mp 458 9358 9364
intro 9365
mp 370 1148 1148
intro 9367
intro 9368
mp 460 1148 9369
intro 9370
dne 9371
mp 370 9366 9372
intro 9373
mp 461 9374 1148
mp 83 1148 9375
intro 9376
gen 9377
mp 463 9067 9378
intro 9379
dne 9380
intro 9381
dne 9382
intro 9383
mp 495 1148 1148
intro 9385
intro 9386
mp 497 1148 9387
intro 9388
dne 9389
mp 495 9384 9390
intro 9391
mp 497 1148 9009
intro 9393
dne 9394
mp 366 9392 9395
intro 9396
mp 498 9397 1148
intro 9398
mp 500 9064 9399
intro 9400
gen 9401
mp 504 9006 9402
intro 9403
spec 304 1 1148
spec 303 5 9405
= 478 111
imp 9407 83
all 9408
imp 9409 83
spec 180 17 1148
+ 309 1
= 9412 111
imp 9413 83
all 9414
imp 9415 83
= 396 8874
imp 9417 83
all 9418
imp 9419 83
+ 8874 1
= 9421 5
imp 9422 83
all 9423
imp 9424 83
imp 9425 4593
imp 9420 9426
* 192 192
spec 8951 9428 8952
spec 9427 17 9429
mp 482 1148 1148
intro 9431
intro 9432
mp 484 1148 9433
intro 9434
dne 9435
mp 482 9430 9436
= 9412 468
imp 9438 83
all 9439
imp 9440 83
= 9421 9131
imp 9442 83
all 9443
imp 9444 83
imp 9176 9425
imp 9445 9446
= 8842 17
imp 9448 83
all 9449
imp 9450 83
= 8842 5
imp 9452 83
all 9453
imp 9454 83
imp 107 9455
imp 9451 9456
all 9457
spec 124 9428 1148
spec 9458 306 9459
spec 9447 17 9460
= 9421 147
imp 9462 83
all 9463
imp 9464 83
imp 185 9465
imp 876 9466
* 335 17
+ 9468 1
= 9469 699
imp 9470 83
all 9471
imp 9472 83
imp 107 9473
imp 4747 9474
all 9475
* 395 17
+ 9477 1
= 9478 147
imp 9479 83
all 9480
imp 9481 83
imp 107 9482
imp 400 9483
all 9484
all 9485
spec 156 192 1148
spec 9486 5 9487
spec 9476 192 9488
spec 9467 5 9489
mp 298 9490 1148
mp 298 9491 1148
mp 9441 9461 9492
mp 473 9493 1148
mp 9416 9437 9494
mp 9410 9411 9495
intro 9496
mp 456 9406 9497
intro 9498
intro 9499
gen 9500
gen 9501
gen 9502
mp 490 9404 9503
intro 9504
spec 442 1 1148
mp 366 9506 1148
mp 380 9507 1148
imp 564 83
imp 366 9509
imp 9510 83
imp 9511 83
imp 508 9512
imp 9513 83
imp 9514 83
all 9515
imp 9516 83
spec 9515 1 1148
spec 453 5 9078
mp 370 9519 1148
= 0 5
spec 1886 5 1887
spec 9094 5 9095
mp 662 9523 9097
mp 389 9524 1148
mp 404 9522 9525
subst 513 5 0 1148 3677
mp 9521 9526 9527
intro 9528
mp 451 9520 9529
mp 190 9530 7989
intro 9531
mp 1885 7988 9532
mp 219 9077 9533
mp 371 1148 9122
intro 9535
mp 9073 9534 9536
mp 366 1148 9537
spec 209 1 1148
spec 208 5 9539
spec 233 1 1148
spec 232 5 9541
mp 370 9542 1148
mp 451 9543 9529
mp 203 9540 9544
mp 431 9545 1148
mp 298 9538 9546
intro 9547
mp 458 9367 9548
intro 9549
mp 461 9518 9550
intro 9551
intro 9552
mp 431 1148 1148
intro 9554
intro 9555
mp 433 1148 9556
intro 9557
dne 9558
mp 431 9553 9559
intro 9560
mp 372 1148 1148
intro 9562
intro 9563
mp 433 1148 9564
intro 9565
dne 9566
mp 372 9561 9567
intro 9568
mp 434 1148 1148
intro 9570
intro 9571
mp 436 1148 9572
intro 9573
dne 9574
mp 434 9569 9575
intro 9576
mp 436 1148 9369
intro 9578
dne 9579
mp 370 9577 9580
intro 9581
mp 437 9582 1148
mp 9517 1148 9583
intro 9584
gen 9585
mp 439 9508 9586
intro 9587
dne 9588
intro 9589
intro 9590
gen 9591
mp 467 9505 9592
intro 9593
spec 448 1 1148
subst 370 5 0 1148 1148
mp 447 9595 9596
mp 190 1148 9597
intro 9598
intro 9599
intro 9600
gen 9601
gen 9602
mp 455 9594 9603
intro 9604
= 1 915
refl 48
law 9607
subst 9606 48 5 1148 9608
subst 764 48 0 5617 9609
mp 450 1148 9610
intro 9611
gen 9612
mp 446 1148 9613
intro 9614
dne 9615
intro 9616
gen 9617
mp 449 9605 9618
intro 9619
imp 513 83
imp 9621 83
imp 372 9622
imp 9623 83
imp 9624 83
imp 508 9625
imp 9626 83
imp 9627 83
all 9628
imp 9629 83
spec 9628 1 1148
mp 431 9562 1148
intro 9632
mp 434 9367 9633
intro 9634
mp 437 9631 9635
intro 9636
mp 9630 1148 9637
intro 9638
dne 9639
intro 9640
intro 9641
gen 9642
mp 376 9007 9643
intro 9644
mp 379 1148 9645
intro 9646
dne 9647
intro 9648
intro 9649
gen 9650
mp 443 9620 9651
intro 9652
imp 485 564
imp 1509 9654
spec 426 5 1148
spec 9655 1 9656
mp 389 9657 1148
mp 334 9658 1148
intro 9659
gen 9660
intro 9661
gen 9662
mp 430 9653 9663
intro 9664
= 469 17
imp 9666 83
all 9667
imp 9668 83
= 168 468
imp 9670 83
all 9671
imp 9672 83
= 478 9131
imp 9674 83
all 9675
imp 9676 83
imp 9176 4056
imp 9677 9678
spec 6212 306 6213
spec 9679 5 9680
spec 422 5 1148
mp 389 9682 1148
mp 9673 9681 9683
= 469 306
imp 9685 83
all 9686
imp 9687 83
= 9132 468
imp 9689 83
all 9690
imp 9691 83
imp 8890 9176
imp 9692 9693
spec 9191 8906 9192
spec 9694 5 9695
= 9132 69
imp 9697 83
all 9698
imp 9699 83
imp 120 9700
imp 116 9701
spec 9231 1 9232
spec 154 5 9703
spec 9702 1 9704
mp 107 9705 1148
mp 107 9706 1148
mp 9688 9696 9707
mp 327 1148 1148
intro 9709
intro 9710
mp 333 1148 9711
intro 9712
dne 9713
mp 327 9708 9714
mp 9669 9684 9715
mp 6283 6284 9716
intro 9717
mp 199 6322 9718
intro 9719
intro 9720
gen 9721
gen 9722
mp 427 9665 9723
intro 9724
+ 1169 1
= 9726 306
imp 9727 83
all 9728
imp 9729 83
= 7 1169
imp 9731 83
all 9732
imp 9733 83
s 3849
= 168 9735
imp 9736 83
all 9737
imp 9738 83
+ 9735 1
= 9740 5
imp 9741 83
all 9742
imp 9743 83
imp 9744 185
imp 9739 9745
s 55
spec 6259 9747 6260
spec 9746 8906 9748
= 192 9747
spec 8072 9747 8073
= 1 1169
= 1169 1
= 1169 192
refl 9747
law 9755
subst 9754 55 1 7920 9756
subst 9753 192 2481 8092 9757
subst 9753 2481 215 8077 9758
subst 9752 9747 215 9759 9756
subst 8071 215 9747 9760 8093
mp 9750 9751 9761
mp 9734 9749 9762
= 9740 468
imp 9764 83
all 9765
imp 9766 83
imp 8890 9744
imp 9767 9768
* 51 111
s 9770
+ 9771 1
= 9772 17
imp 9773 83
all 9774
imp 9775 83
= 9772 5
imp 9777 83
all 9778
imp 9779 83
imp 107 9780
imp 9776 9781
all 9782
spec 124 9747 1148
spec 9783 8906 9784
spec 9769 8906 9785
= 9740 69
imp 9787 83
all 9788
imp 9789 83
imp 107 9790
imp 404 9791
imp 389 9792
= 9740 147
imp 9794 83
all 9795
imp 9796 83
imp 107 9797
imp 404 9798
imp 1509 9799
all 9800
all 9801
spec 416 51 1148
spec 9802 1 9803
spec 9801 1 9804
spec 9793 1 9805
mp 366 9806 1148
spec 9094 1 9095
mp 662 9808 9097
mp 366 9809 1148
mp 219 9807 9810
spec 91 1 1148
mp 91 9811 9812
mp 9730 9786 9813
= 8906 8906
= 306 1
imp 9816 8890
spec 109 8906 1148
spec 9817 8906 9818
refl 8906
law 9820
mp 9815 9819 9821
mp 319 9814 9822
mp 9730 9763 9823
intro 9824
gen 9825
mp 423 9725 9826
intro 9827
= 406 9477
imp 9829 83
all 9830
imp 9831 83
s 3275
+ 9833 1
* 724 111
= 9834 9835
imp 9836 83
all 9837
imp 9838 83
+ 9835 1
= 9840 5
imp 9841 83
all 9842
imp 9843 83
= 9834 5
imp 9845 83
all 9846
imp 9847 83
imp 9844 9848
imp 9839 9849
* 968 126
s 9851
+ 9852 1
= 9853 17
imp 9854 83
all 9855
imp 9856 83
= 9853 5
imp 9858 83
all 9859
imp 9860 83
imp 107 9861
imp 9857 9862
all 9863
s 147
spec 124 9865 1148
spec 9864 7353 9866
spec 9850 70 9867
+ 145 51
+ 9869 1
= 9870 9477
imp 9871 83
all 9872
imp 9873 83
= 406 9869
imp 9875 83
all 9876
imp 9877 83
+ 3275 51
= 9834 9879
imp 9880 83
all 9881
imp 9882 83
+ 9879 1
= 9884 5
imp 9885 83
all 9886
imp 9887 83
imp 9888 9848
imp 9883 9889
+ 147 51
spec 9864 9891 9866
spec 9890 7353 9892
= 9865 9891
= 405 1
imp 9895 9848
spec 109 9865 1148
spec 9896 9891 9897
* 5 111
+ 51 9899
= 1 9869
= 9869 1
+ 9899 51
* 17 126
+ 9904 1
+ 1 9904
= 9905 9906
spec 15 9899 1148
spec 9907 51 9908
= 9869 2481
* 1 126
= 701 9911
spec 66 111 1148
spec 9912 5 9913
refl 9891
law 9915
subst 9910 147 9899 9914 9916
subst 9902 9903 9900 9909 9917
subst 9901 9891 9900 9918 9916
s 9899
+ 9904 51
= 1 9921
= 9921 1
+ 9899 0
s 9924
+ 9904 0
s 9926
= 9927 192
add0 9899
law 9929
refl 9925
law 9931
subst 9928 9924 9899 9930 9932
addS 9899 0
law 9934
subst 9923 9925 9920 9933 9935
refl 9903
law 9937
subst 9922 9903 9920 9936 9938
= 405 192
refl 9865
law 9941
subst 9940 147 9899 9914 9942
subst 9895 9920 9903 9939 9943
subst 9895 9903 9900 9909 9944
subst 9895 9900 9891 9919 9945
mp 9894 9898 9946
mp 9878 9893 9947
+ 145 17
+ 9949 1
= 9950 9477
imp 9951 83
all 9952
imp 9953 83
= 9870 9949
imp 9955 83
all 9956
imp 9957 83
+ 3275 111
= 9884 9959
imp 9960 83
all 9961
imp 9962 83
+ 9959 1
= 9964 5
imp 9965 83
all 9966
imp 9967 83
imp 9968 9888
imp 9963 9969
+ 9851 51
+ 9971 1
= 9972 17
imp 9973 83
all 9974
imp 9975 83
= 9972 5
imp 9977 83
all 9978
imp 9979 83
imp 107 9980
imp 9976 9981
all 9982
+ 147 5
spec 124 9891 1148
spec 9983 9984 9985
spec 9970 7353 9986
= 146 145
imp 9988 83
all 9989
imp 9990 83
= 3276 3275
imp 9992 83
all 9993
imp 9994 83
+ 3275 5
= 9884 9996
imp 9997 83
all 9998
imp 9999 83
imp 219 10000
imp 9995 10001
+ 9851 1
= 10003 9851
imp 10004 83
all 10005
imp 10006 83
+ 9851 17
+ 10008 1
+ 9851 5
= 10009 10010
imp 10011 83
all 10012
imp 10013 83
imp 107 10014
imp 10007 10015
all 10016
* 1149 723
+ 10018 1
= 10019 111
imp 10020 83
all 10021
imp 10022 83
+ 10018 17
+ 10024 1
= 10025 134
imp 10026 83
all 10027
imp 10028 83
imp 107 10029
imp 10023 10030
all 10031
all 10032
spec 143 147 1148
spec 10033 147 10034
spec 10017 51 10035
spec 10002 5 10036
spec 91 147 1148
mp 9991 10037 10038
mp 404 10039 1148
mp 9958 9987 10040
= 9984 7353
= 9949 1
imp 10043 9968
spec 109 9984 1148
spec 10044 7353 10045
+ 5 9899
= 1 9477
= 9477 1
* 3010 5
* 3040 17
= 10051 1
+ 1168 147
+ 3849 145
= 10054 1
+ 5 147
+ 17 145
= 10057 25
refl 10056
law 10059
subst 10058 147 9899 9914 10060
+ 1 145
= 10054 10062
refl 10053
law 10064
subst 10063 1168 5 3855 10065
subst 10055 10056 10047 10061 10066
* 3040 1
+ 55 701
= 10068 10069
spec 2506 111 2507
spec 10070 5 10071
subst 10052 10053 10047 10067 10072
= 9477 4003
= 395 1
spec 6120 51 6121
= 1 8034
= 8034 1
s 5624
s 6665
= 10080 192
refl 10079
law 10082
subst 10081 5624 111 5626 10083
addS 111 0
law 10085
subst 10078 10079 335 10084 10086
refl 8022
law 10088
subst 10077 8022 335 10087 10089
subst 10075 8022 3010 10076 10090
refl 7353
law 10092
subst 10074 335 3010 10091 10093
subst 10049 10050 10047 10073 10094
subst 10048 7353 10047 10095 10093
+ 9899 5
spec 9907 5 9908
= 9949 42
refl 9984
law 10100
subst 10099 147 9899 9914 10101
subst 10043 10097 10047 10098 10102
subst 10043 10047 7353 10096 10103
mp 10042 10046 10104
mp 9954 10041 10105
mp 9874 9948 10106
mp 9832 9868 10107
= 5057 126
imp 10109 83
all 10110
imp 10111 83
= 9840 699
imp 10113 83
all 10114
imp 10115 83
imp 120 10116
imp 10112 10117
= 5079 723
imp 10119 83
all 10120
imp 10121 83
= 7721 802
imp 10123 83
all 10124
imp 10125 83
imp 107 10126
imp 10122 10127
all 10128
= 7415 111
imp 10130 83
all 10131
imp 10132 83
= 7801 147
imp 10134 83
all 10135
imp 10136 83
imp 107 10137
imp 10133 10138
all 10139
all 10140
spec 156 335 1148
spec 10141 17 10142
spec 10129 5 10143
spec 10118 1 10144
mp 400 10145 1148
mp 107 10146 1148
mp 9482 10108 10147
intro 10148
intro 10149
intro 10150
gen 10151
gen 10152
gen 10153
gen 10154
mp 417 9828 10155
intro 10156
= 17 51
imp 10158 83
imp 765 380
imp 10159 10160
imp 258 10161
spec 384 5 1148
spec 10162 1 10163
mp 230 10164 1148
= 51 5
imp 366 9073
spec 188 51 1148
spec 10167 5 10168
mp 389 10169 1148
subst 513 5 51 1148 3677
mp 10166 10170 10171
intro 10172
mp 360 10165 10173
spec 9108 1 9109
mp 185 10175 1148
mp 186 10174 10176
intro 10177
intro 10178
intro 10179
gen 10180
gen 10181
mp 394 10157 10182
intro 10183
mp 376 1148 1148
intro 10185
intro 10186
mp 378 1148 10187
intro 10188
dne 10189
spec 375 5 10190
mp 230 10191 1148
mp 360 10192 1148
mp 103 1148 10193
intro 10194
intro 10195
intro 10196
intro 10197
gen 10198
gen 10199
mp 385 10184 10200
intro 10201
= 315 167
imp 10203 83
all 10204
imp 10205 83
= 8512 309
imp 10207 83
all 10208
imp 10209 83
imp 10210 83
imp 10206 10211
imp 10212 83
imp 10213 83
all 10214
imp 10215 83
imp 357 10216
all 10217
= 315 0
imp 10219 83
all 10220
imp 10221 83
= 215 309
imp 10223 83
all 10224
imp 10225 83
imp 10226 83
imp 10222 10227
imp 10228 83
imp 10229 83
all 10230
imp 10231 83
ind 357
spec 10230 0 1148
mp 294 10234 1148
intro 10235
mp 10232 10233 10236
= 315 395
imp 10238 83
all 10239
imp 10240 83
s 395
+ 10242 1
= 10243 309
imp 10244 83
all 10245
imp 10246 83
imp 10247 83
imp 10241 10248
imp 10249 83
imp 10250 83
all 10251
imp 10252 83
imp 485 10253
spec 353 5 1148
spec 10254 1 10255
mp 334 10256 1148
mp 351 1148 10257
intro 10258
gen 10259
mp 356 1148 10260
intro 10261
dne 10262
intro 10263
gen 10264
mp 10218 10237 10265
mp 358 10202 10266
intro 10267
= 9412 167
imp 10269 83
all 10270
imp 10271 83
s 6
* 10273 10273
= 8512 10274
imp 10275 83
all 10276
imp 10277 83
imp 10278 83
imp 10272 10279
imp 10280 83
spec 349 192 1148
* 1206 1206
= 7 10283
imp 10284 83
all 10285
imp 10286 83
imp 10287 83
imp 9425 10288
imp 10289 83
= 8 8874
imp 10291 83
all 10292
imp 10293 83
= 309 1
imp 10294 10295
imp 9425 10296
spec 213 9428 1148
spec 10297 6 10298
imp 8534 83
= 8 335
imp 10301 83
all 10302
imp 10303 83
imp 10300 10304
spec 304 6 1148
spec 10305 9428 10306
mp 10211 10307 1148
mp 10272 10299 10308
mp 331 1148 1148
intro 10310
intro 10311
mp 333 1148 10312
intro 10313
dne 10314
mp 331 10309 10315
spec 322 192 1148
subst 10290 9428 6 10316 10317
mp 10281 10282 10318
intro 10319
mp 351 1148 10320
intro 10321
spec 349 1 1148
imp 120 8890
imp 473 10324
= 9132 17
imp 10326 83
all 10327
imp 10328 83
imp 107 9176
imp 10329 10330
all 10331
spec 124 8906 1148
spec 10332 5 10333
spec 10325 6 10334
mp 327 10335 9714
mp 6339 10336 6356
mp 10206 1148 10337
mp 10210 10338 1148
intro 10339
mp 10213 10323 10340
intro 10341
mp 351 1148 10342
intro 10343
mp 10211 10322 10344
intro 10345
dne 10346
intro 10347
gen 10348
gen 10349
mp 354 10268 10350
intro 10351
spec 91 8906 1148
mp 319 1148 10353
spec 313 1 1148
mp 313 10354 10355
intro 10356
gen 10357
mp 323 10352 10358
intro 10359
s 8906
+ 10361 684
= 10362 9428
spec 311 684 1148
+ 307 3805
= 10365 1
+ 1 8906
+ 1 10367
+ 51 10368
= 1 309
* 215 215
* 2435 2435
= 10372 1
+ 215 10367
spec 2439 1 2440
spec 2438 10367 10375
* 1 215
+ 3865 10377
* 5 2435
+ 3839 10379
= 10380 1
+ 215 10377
+ 2435 10379
= 10383 2436
= 10379 1
+ 52 8906
* 5 51
+ 10387 306
+ 1 306
= 10388 10389
spec 53 1 1148
refl 10386
law 10392
subst 10390 52 1 10391 10393
* 5 215
+ 10387 59
= 10395 10396
spec 74 1 1148
spec 73 51 10398
spec 10397 1 10399
subst 10385 10386 10367 10394 10400
refl 10382
law 10402
subst 10384 10377 10367 10401 10403
+ 1 10379
= 10380 10405
= 3839 1
= 3848 1
+ 51 55
= 3852 215
refl 10409
law 10411
subst 10410 55 1 7920 10412
= 3848 7924
refl 3866
law 10415
subst 10414 287 51 2490 10416
subst 10408 10409 215 10413 10417
spec 3867 1 3873
subst 10407 3866 215 10418 10419
refl 10378
law 10421
subst 10406 3865 215 10420 10422
subst 10381 10382 10374 10404 10423
spec 2506 1 2507
spec 2505 215 10425
subst 10373 10378 10374 10424 10426
subst 10373 10374 10369 10376 10427
* 215 192
* 2435 6
= 10430 2503
refl 10429
law 10432
subst 10431 192 215 8093 10433
* 1 6
= 309 10435
refl 9428
law 10437
subst 10436 192 215 8093 10438
subst 10295 10429 10371 10434 10439
subst 10295 10371 10369 10428 10440
subst 10370 9428 10369 10441 10438
+ 51 8906
+ 10443 684
+ 51 306
+ 10445 3805
= 10446 1
+ 8906 684
+ 51 10448
+ 306 3805
+ 51 10450
= 10451 215
= 10450 1
+ 8906 1
+ 1 10454
+ 306 5
+ 5 10456
= 10457 8
= 315 10389
spec 15 8906 1148
spec 10459 1 10460
refl 10455
law 10462
subst 10458 10454 10367 10461 10463
+ 306 8
+ 5 315
= 10465 10466
+ 468 8
+ 5 469
= 10468 10469
all 10470
spec 34 8906 1148
spec 10471 1 10472
spec 10467 1 10473
subst 10453 10455 10368 10464 10474
refl 10449
law 10476
subst 10452 10448 10368 10475 10477
+ 10445 1
+ 51 315
= 10479 10480
spec 2439 8906 2440
spec 10481 684 10482
subst 10447 10449 10369 10478 10483
+ 1 3805
= 10365 10485
= 307 1
+ 8906 51
spec 10459 51 10460
+ 306 51
= 1 10490
= 10490 1
+ 8906 0
s 10493
+ 306 0
s 10495
= 10496 192
add0 8906
law 10498
refl 10494
law 10500
subst 10497 10493 8906 10499 10501
addS 8906 0
law 10503
subst 10492 10494 10361 10502 10504
refl 10488
law 10506
subst 10491 10488 10361 10505 10507
subst 10487 10488 10443 10489 10508
refl 10362
law 10510
subst 10486 10361 10443 10509 10511
subst 10366 10444 10369 10484 10512
subst 10366 10369 9428 10442 10513
mp 10363 10364 10514
intro 10515
gen 10516
mp 314 10360 10517
intro 10518
mp 185 1148 4085
intro 10520
dne 10521
intro 10522
gen 10523
gen 10524
mp 305 10519 10525
intro 10526
imp 6319 6172
spec 205 5 1148
spec 10528 1 10529
mp 199 10530 1148
mp 203 9540 10531
imp 764 120
spec 109 5 1148
spec 10533 1 10534
subst 373 1 5 1148 3449
mp 103 10535 10536
mp 107 1148 10537
intro 10538
mp 431 10532 10539
intro 10540
gen 10541
gen 10542
mp 301 10527 10543
intro 10544
+ 281 0
= 10546 0
spec 284 0 1148
= 10546 1
= 10546 5014
mul0 0
law 10551
refl 10546
law 10553
subst 10550 281 0 10552 10554
subst 10549 5011 0 5013 10555
mp 10547 10548 10556
intro 10557
mp 286 1148 10558
= 2463 287
spec 289 0 1148
= 2463 1
subst 10562 51 287 2670 2467
mp 10560 10561 10563
intro 10564
mp 291 10559 10565
intro 10566
mp 294 10545 10567
intro 10568
= 701 111
imp 10570 83
all 10571
imp 10572 83
+ 111 145
= 701 10574
imp 10575 83
all 10576
imp 10577 83
= 701 145
imp 10579 83
all 10580
imp 10581 83
= 805 6417
imp 10583 83
all 10584
imp 10585 83
= 805 126
imp 10587 83
all 10588
imp 10589 83
imp 10586 10590
imp 6461 10591
= 971 18
imp 10593 83
all 10594
imp 10595 83
= 971 17
imp 10597 83
all 10598
imp 10599 83
imp 10596 10600
imp 1877 10601
all 10602
spec 267 111 1148
spec 10603 17 10604
spec 10592 147 10605
= 147 147
spec 10580 5 1148
refl 147
law 10609
mp 10607 10608 10610
intro 10611
mp 10582 10606 10612
= 246 269
spec 10576 1 1148
= 699 1
= 1 10574
refl 269
law 10618
subst 10617 269 270 1148 10619
+ 0 699
= 1 10621
= 10621 1
+ 0 6722
spec 3 6722 1148
= 10621 2
spec 9912 1 9913
refl 270
law 10628
subst 10626 246 6722 10627 10629
subst 10623 10624 6722 10625 10630
subst 10622 270 6722 10631 10629
subst 10616 6722 270 10632 10627
subst 10616 270 269 10620 10633
mp 10614 10615 10634
intro 10635
mp 10578 10613 10636
mp 10573 1148 10637
intro 10638
gen 10639
mp 273 1148 10640
intro 10641
dne 10642
mp 250 1148 10643
intro 10644
gen 10645
mp 276 1148 10646
intro 10647
dne 10648
intro 10649
gen 10650
gen 10651
mp 280 10569 10652
intro 10653
= 246 6256
imp 10655 83
all 10656
imp 10657 83
= 701 17
imp 10659 83
all 10660
imp 10661 83
= 701 18
imp 10663 83
all 10664
imp 10665 83
imp 10666 4923
imp 10662 10667
= 805 17
imp 10669 83
all 10670
imp 10671 83
= 805 18
imp 10673 83
all 10674
imp 10675 83
imp 10676 6461
imp 10672 10677
all 10678
spec 262 17 1148
spec 10679 1 10680
spec 10668 5 10681
mp 258 10682 1148
spec 3893 1 3894
subst 4923 8 13 10684 1148
mp 10658 10683 10685
intro 10686
intro 10687
gen 10688
gen 10689
gen 10690
mp 268 10654 10691
intro 10692
= 701 836
imp 10694 83
all 10695
= 805 111
imp 10697 83
all 10698
imp 10699 83
+ 6624 1
= 10701 126
imp 10702 83
all 10703
imp 10704 83
spec 86 126 1148
subst 1877 0 17 8210 10706
intro 10707
= 112 0
imp 10709 83
all 10710
imp 10711 83
spec 244 17 1148
+ 0 126
= 6360 10714
imp 10715 83
all 10716
imp 10717 83
+ 0 5
= 6829 10719
imp 10720 83
all 10721
imp 10722 83
= 127 0
imp 10724 83
all 10725
imp 10726 83
imp 10723 10727
+ 6430 1
= 10729 18
imp 10730 83
all 10731
imp 10732 83
= 1809 17
imp 10734 83
all 10735
imp 10736 83
imp 10733 10737
all 10738
spec 165 17 1148
spec 10739 0 10740
spec 10728 111 10741
= 10701 10714
imp 10743 83
all 10744
imp 10745 83
= 6360 6624
imp 10747 83
all 10748
imp 10749 83
+ 723 126
= 6374 10751
imp 10752 83
all 10753
imp 10754 83
+ 10751 1
= 10756 5
imp 10757 83
all 10758
imp 10759 83
imp 10760 6386
imp 10755 10761
+ 0 111
spec 6401 836 6402
spec 10762 10763 10764
= 804 836
= 6359 1
imp 10767 6386
spec 109 804 1148
spec 10768 836 10769
= 1 6624
spec 6120 17 6121
refl 836
law 10773
subst 10771 836 804 10772 10774
mp 10766 10770 10775
mp 10750 10765 10776
= 127 10714
imp 10778 83
all 10779
imp 10780 83
= 10756 723
imp 10782 83
all 10783
imp 10784 83
imp 6416 10760
imp 10785 10786
+ 968 723
+ 10788 1
= 10789 17
imp 10790 83
all 10791
imp 10792 83
= 10789 5
imp 10794 83
all 10795
imp 10796 83
imp 107 10797
imp 10793 10798
all 10799
spec 124 836 1148
spec 10800 111 10801
spec 10787 10763 10802
mp 10705 10803 1148
= 111 10763
imp 5073 6416
spec 109 111 1148
spec 10806 10763 10807
= 1 10714
spec 3 111 1148
refl 10763
law 10811
subst 10809 10763 111 10810 10812
mp 10805 10808 10813
mp 10781 10804 10814
mp 10746 10777 10815
mp 10718 10742 10816
mp 10712 10713 10817
mp 579 10708 10818
intro 10819
= 5068 126
imp 10821 83
all 10822
imp 10823 83
= 10701 802
imp 10825 83
all 10826
imp 10827 83
= 10756 6780
imp 10829 83
all 10830
imp 10831 83
= 9314 5
imp 10833 83
all 10834
imp 10835 83
imp 10836 10760
imp 10832 10837
spec 10800 701 10801
spec 10838 111 10839
= 836 701
= 6624 1
imp 10842 10760
spec 109 836 1148
spec 10843 701 10844
= 1 802
refl 701
law 10847
subst 10846 701 836 1148 10848
mp 10841 10845 10849
mp 10828 10840 10850
= 7043 126
imp 10852 83
all 10853
imp 10854 83
= 5068 5062
imp 10856 83
all 10857
imp 10858 83
= 9314 5084
imp 10860 83
all 10861
imp 10862 83
+ 5084 1
= 10864 5
imp 10865 83
all 10866
imp 10867 83
imp 10868 10836
imp 10863 10869
+ 5732 1
= 10871 17
imp 10872 83
all 10873
imp 10874 83
= 10871 5
imp 10876 83
all 10877
imp 10878 83
imp 107 10879
imp 10875 10880
all 10881
spec 124 701 1148
spec 10882 699 10883
spec 10870 111 10884
= 1822 968
imp 10886 83
all 10887
imp 10888 83
= 9314 969
imp 10890 83
all 10891
imp 10892 83
imp 107 10893
imp 10889 10894
= 3043 1149
imp 10896 83
all 10897
imp 10898 83
+ 5740 1
= 10900 1150
imp 10901 83
all 10902
imp 10903 83
imp 107 10904
imp 10899 10905
all 10906
= 3098 111
imp 10908 83
all 10909
imp 10910 83
+ 5737 1
= 10912 147
imp 10913 83
all 10914
imp 10915 83
imp 107 10916
imp 10911 10917
all 10918
all 10919
spec 156 126 1148
spec 10920 126 10921
spec 10907 1 10922
spec 10895 5 10923
spec 91 126 1148
mp 6427 10924 10925
mp 203 10926 10531
mp 10859 10885 10927
= 699 111
= 5062 1
imp 10930 10868
spec 109 699 1148
spec 10931 111 10932
mp 10929 10933 1148
mp 10855 10928 10934
mp 10824 10851 10935
mp 10705 10820 10936
mp 10700 1148 10937
intro 10938
= 971 126
imp 10940 83
all 10941
imp 10942 83
spec 10941 1 1148
= 1717 6624
+ 1 969
= 10946 6119
= 969 126
imp 10947 10948
+ 1 5740
= 10950 13
= 5740 5
imp 10951 10952
all 10953
spec 46 805 1148
spec 10954 111 10955
spec 10949 126 10956
= 970 1
+ 5062 805
+ 5084 969
= 10960 1
* 723 25
* 968 134
= 10963 1
= 10963 971
refl 10962
law 10966
subst 10965 25 5 1148 10967
subst 10964 802 6624 1148 10968
= 1 10963
* 968 112
+ 5084 971
= 10971 10972
* 1149 8
+ 1150 1152
= 10974 10975
all 10976
spec 74 723 1148
spec 10977 17 10978
spec 10973 1 10979
subst 10970 10962 10959 10980 10967
subst 10961 10962 6624 10969 10981
= 970 10946
= 1 5084
refl 5062
law 10985
subst 10984 5062 126 1148 10986
refl 1717
law 10988
subst 10983 126 5062 10987 10989
subst 10958 10959 6624 10982 10990
mp 10945 10957 10991
mp 10697 10944 10992
intro 10993
mp 10943 1148 10994
intro 10995
gen 10996
mp 106 1148 10997
intro 10998
dne 10999
mp 10700 1148 11000
intro 11001
mp 199 10939 11002
intro 11003
dne 11004
mp 10700 1148 11005
intro 11006
gen 11007
mp 10696 1148 11008
intro 11009
dne 11010
mp 10662 1148 11011
intro 11012
gen 11013
mp 249 1148 11014
intro 11015
dne 11016
intro 11017
intro 11018
gen 11019
gen 11020
gen 11021
mp 263 10693 11022
intro 11023
spec 212 0 7967
mp 243 11025 1148
mp 96 11026 7987
intro 11027
gen 11028
mp 245 11024 11029
intro 11030
gen 8198
mp 239 11031 11032
intro 11033
= 1113 17
imp 11035 83
all 11036
imp 11037 83
= 112 147
imp 11039 83
all 11040
imp 11041 83
= 127 145
imp 11043 83
all 11044
imp 11045 83
= 146 5
imp 11047 83
all 11048
imp 11049 83
imp 11050 6203
imp 11046 11051
imp 107 6416
imp 10737 11053
all 11054
spec 124 17 1148
spec 11055 70 11056
spec 11052 5 11057
= 127 699
imp 11059 83
all 11060
imp 11061 83
imp 219 11062
spec 225 17 1148
spec 11063 1 11064
mp 219 11065 7992
mp 11042 11058 11066
imp 6715 11050
spec 109 70 1148
spec 11068 5 11069
mp 227 11070 1148
mp 11038 11067 11071
intro 11072
= 147 246
subst 11074 1 0 1148 6734
subst 6715 5008 0 6739 11075
subst 764 70 0 11076 6735
mp 450 1148 11077
intro 11078
mp 191 11073 11079
mp 116 1148 11080
intro 11081
gen 11082
mp 229 1148 11083
intro 11084
dne 11085
intro 11086
intro 11087
gen 11088
gen 11089
mp 234 11034 11090
intro 11091
* 17 51
+ 11093 1
= 11094 69
imp 11095 83
all 11096
imp 11097 83
= 25 11093
imp 11099 83
all 11100
imp 11101 83
* 111 51
= 112 11103
imp 11104 83
all 11105
imp 11106 83
+ 11103 1
= 11108 5
imp 11109 83
all 11110
imp 11111 83
imp 11112 120
imp 11107 11113
spec 6352 10387 6353
spec 11114 59 11115
= 5 10387
spec 10533 10387 10534
= 1 11093
refl 10387
law 11120
subst 11119 10387 5 9114 11121
mp 11117 11118 11122
mp 11102 11116 11123
= 11108 147
imp 11125 83
all 11126
imp 11127 83
imp 219 11128
imp 6408 11129
= 146 699
imp 11131 83
all 11132
imp 11133 83
imp 107 11134
imp 6412 11135
all 11136
spec 9231 5 9232
spec 11137 51 11138
spec 11130 1 11139
mp 9198 11140 9243
mp 219 11141 1148
mp 11098 11124 11142
intro 11143
gen 11144
gen 11145
mp 226 11092 11146
intro 11147
spec 6212 1 6213
spec 6258 5 11149
imp 765 4056
imp 120 11151
spec 209 5 1148
spec 11152 1 11153
mp 107 11154 1148
mp 186 11155 1148
mp 185 11150 11156
mp 203 11157 1148
mp 6283 6284 11158
intro 11159
dne 11160
intro 11161
intro 11162
gen 11163
gen 11164
mp 214 11148 11165
intro 11166
mp 191 8640 1148
spec 398 1 1148
+ 395 5
= 11170 1
= 1 132
refl 134
law 11173
subst 11172 134 17 1148 11174
subst 617 17 134 11175 8209
= 11170 127
+ 51 5828
+ 111 192
+ 126 6
= 1 11180
= 11180 1
+ 111 215
+ 126 2435
= 11184 1
+ 51 112
+ 51 6417
= 11187 215
spec 6120 1 6121
refl 11186
law 11190
subst 11188 112 5828 11189 11191
+ 126 215
+ 51 127
= 11193 11194
+ 723 8
+ 5 1809
= 11196 11197
all 11198
spec 34 111 1148
spec 11199 51 11200
spec 11195 1 11201
subst 11185 11186 11178 11192 11202
= 11180 127
refl 11179
law 11205
subst 11204 192 215 8093 11206
subst 11182 11183 11178 11203 11207
subst 11181 11179 11178 11208 11206
+ 3010 1
+ 3040 5
= 11211 1
+ 3040 1
= 11213 11194
spec 2439 111 2440
spec 11214 1 11215
subst 11212 11186 11178 11192 11216
= 11170 13
refl 478
law 11219
subst 11218 335 3010 10091 11220
subst 11171 11210 11178 11217 11221
subst 11171 11178 11179 11209 11222
subst 11177 192 5 8324 11223
subst 11171 134 17 11176 11224
mp 4454 11169 11225
intro 11226
mp 400 1148 11227
intro 11228
gen 11229
mp 195 11168 11230
intro 11231
dne 11232
mp 4457 1148 11233
intro 11234
= 111 112
subst 11236 0 1 6537 6543
subst 3306 25 5 1148 11237
mp 37 1148 11238
intro 11239
dne 11240
mp 4457 1148 11241
intro 11242
mp 191 11235 11243
intro 11244
dne 11245
mp 4457 1148 11246
intro 11247
gen 11248
mp 106 1148 11249
intro 11250
dne 11251
intro 11252
intro 11253
gen 11254
gen 11255
mp 210 11167 11256
intro 11257
= 8 167
imp 11259 83
all 11260
imp 11261 83
imp 302 11262
all 11263
imp 205 11264
all 11265
imp 96 83
imp 11267 243
all 11268
ind 205
mp 96 1148 7987
intro 11271
dne 11272
intro 11273
gen 11274
mp 11269 11270 11275
= 25 335
imp 11277 83
all 11278
imp 11279 83
= 8 395
imp 11281 83
all 11282
imp 11283 83
spec 174 1 1148
spec 173 17 11285
spec 9238 1 1148
imp 6203 7290
spec 174 17 1148
spec 11288 1 11289
mp 120 11290 1148
subst 4593 192 5 8324 11291
mp 4457 1148 11292
intro 11293
mp 6319 11287 11294
mp 6172 11286 11295
subst 11284 192 5 8324 11296
mp 11280 1148 11297
intro 11298
gen 11299
mp 195 11168 11300
intro 11301
dne 11302
mp 11262 1148 11303
intro 11304
spec 96 6 1148
subst 10304 0 1 6537 11306
mp 11262 1148 11307
intro 11308
mp 191 11305 11309
intro 11310
dne 11311
intro 11312
gen 11313
intro 11314
gen 11315
mp 11266 11276 11316
mp 206 11258 11317
intro 11318
= 192 0
imp 11320 83
= 6 192
imp 11322 83
all 11323
imp 11324 83
imp 11321 11325
imp 197 11326
all 11327
imp 4952 83
= 0 192
imp 11330 83
all 11331
imp 11332 83
imp 11329 11333
ind 197
mp 4952 1148 3217
intro 11336
dne 11337
intro 11338
mp 11334 11335 11339
= 192 192
spec 11323 1 1148
refl 192
law 11343
mp 11341 11342 11344
intro 11345
intro 11346
intro 11347
gen 11348
mp 11328 11340 11349
mp 198 11319 11350
intro 11351
mp 185 11150 1148
spec 109 1 1148
spec 108 5 11354
mp 373 11355 5595
mp 203 11353 11356
mp 6283 6284 11357
intro 11358
intro 11359
gen 11360
gen 11361
mp 189 11352 11362
intro 11363
nz 1
law 11365
+ 5 192
= 11367 3899
+ 1 6
= 11369 5014
= 6 0
imp 11370 11371
+ 1 167
= 11373 13
= 167 5
imp 11374 11375
all 11376
spec 46 192 1148
spec 11377 0 11378
spec 11372 5 11379
+ 17 6
= 11381 1
+ 167 5
= 11383 1
subst 11384 5 3899 6636 1148
+ 51 13
= 1 11383
+ 1664 5
= 11388 1
+ 51 18
= 11390 215
refl 2437
law 11392
subst 11391 8 13 10684 11393
spec 3835 1 3836
subst 11389 2437 11386 11394 11395
= 11383 13
refl 7
law 11398
subst 11397 6 2435 3915 11399
subst 11384 2436 11386 11396 11400
subst 11387 7 11386 11401 11399
+ 5 215
+ 17 2435
= 11404 1
spec 3823 1 3829
subst 11405 2437 11386 11394 11406
= 11381 25
refl 11367
law 11409
subst 11408 192 215 8093 11410
subst 11382 11403 11386 11407 11411
subst 11382 11386 7 11402 11412
subst 11382 7 3899 11385 11413
mp 11368 11380 11414
mp 11320 11366 11415
mp 83 1148 11416
intro 11417
gen 11418
mp 178 1148 11419
intro 11420
dne 11421
intro 11422
gen 11423
mp 181 11364 11424
intro 11425
spec 7320 1 1148
+ 335 5
= 11428 192
subst 513 5 25 6517 3677
= 11428 1
+ 51 42
s 25
s 134
= 1 11434
= 11434 1
+ 42 51
+ 863 51
= 11438 1
+ 1 1664
= 11403 2437
spec 34 1 1148
spec 33 51 11442
spec 11441 17 11443
+ 1 3896
+ 5 8022
= 11446 8
spec 5829 51 5830
refl 11445
law 11449
subst 11447 3896 1664 11448 11450
= 6285 3825
spec 23 1 1148
spec 22 17 11453
spec 11452 51 11454
subst 11439 11445 11440 11451 11455
subst 11439 11440 11432 11444 11456
s 42
= 1 11438
+ 42 0
s 11460
+ 863 0
s 11462
= 11463 192
add0 42
law 11465
refl 11461
law 11467
subst 11464 11460 42 11466 11468
addS 42 0
law 11470
subst 11439 11461 11458 11469 11471
refl 11437
law 11473
subst 11459 11437 11458 11472 11474
= 11434 192
refl 11433
law 11477
subst 11476 25 42 5831 11478
subst 11436 11458 11437 11475 11479
subst 11436 11437 11432 11457 11480
subst 11435 11433 11432 11481 11478
+ 3010 5
= 11483 1
+ 51 134
= 11485 215
refl 3822
law 11487
subst 11486 25 42 5831 11488
= 11210 11186
spec 2439 17 2440
spec 11490 1 11491
subst 11484 3822 11432 11489 11492
= 11428 13
= 335 1
= 1 8022
= 8022 1
= 10079 192
refl 3902
law 11499
subst 11498 3901 17 5615 11500
addS 17 0
law 11502
subst 11497 3902 167 11501 11503
refl 3896
law 11505
subst 11496 3896 167 11504 11506
subst 11495 3896 1664 11448 11507
refl 168
law 11509
subst 11494 167 1664 11508 11510
subst 11431 3834 11432 11493 11511
subst 11431 11432 11433 11482 11512
subst 11429 25 5 11430 11513
mp 169 11427 11514
intro 11515
mp 7322 1148 11516
intro 11517
gen 11518
mp 106 1148 11519
intro 11520
dne 11521
intro 11522
gen 11523
gen 11524
mp 175 11426 11525
intro 11526
spec 129 1 1148
+ 112 5
= 11529 18
= 6829 112
= 6417 111
imp 11531 11532
= 6429 8
= 6428 5
imp 11534 11535
all 11536
spec 40 112 1148
spec 11537 17 11538
spec 11533 5 11539
+ 6417 17
= 11541 1
+ 1 863
+ 132 5
= 1 11544
= 11544 1
+ 801 5
= 11547 1
+ 5 5828
spec 3827 1 3828
spec 32 111 11550
+ 17 6417
= 11552 25
refl 3825
law 11554
subst 11553 112 5828 11189 11555
+ 17 127
= 6294 11557
spec 3948 111 3949
spec 11558 1 11559
subst 11548 3825 11549 11556 11560
subst 11548 11549 11543 11551 11561
= 11544 13
refl 158
law 11564
subst 11563 134 863 6122 11565
subst 11546 6285 11543 11562 11566
subst 11545 158 11543 11567 11565
+ 5828 5
+ 6177 17
= 11570 1
+ 1 134
+ 5 132
= 11573 8
refl 11572
law 11575
subst 11574 134 863 6122 11576
+ 6177 1
= 11578 6812
spec 22 111 11453
spec 11579 5 11580
subst 11571 11572 11543 11577 11581
= 11541 42
refl 11529
law 11584
subst 11583 112 5828 11189 11585
subst 11542 11569 11543 11582 11586
subst 11542 11543 158 11568 11587
subst 11542 158 18 1148 11588
mp 11530 11540 11589
mp 113 11528 11590
intro 11591
mp 131 1148 11592
intro 11593
gen 11594
mp 161 1148 11595
intro 11596
dne 11597
intro 11598
gen 11599
gen 11600
gen 11601
mp 166 11527 11602
intro 11603
= 3276 145
imp 11605 83
all 11606
imp 11607 83
= 10003 3275
imp 11609 83
all 11610
imp 11611 83
+ 9899 701
+ 3275 11613
= 11614 145
spec 11610 11613 1148
+ 9904 64
+ 9851 11617
= 11618 6722
= 1 6442
refl 6430
law 11621
subst 11620 6430 126 1148 11622
subst 1287 126 6430 11623 2059
* 6442 5
+ 9904 11625
+ 9851 11626
* 6442 1
= 11627 11628
= 1 6417
refl 112
law 11631
subst 11630 112 17 1148 11632
subst 617 17 112 11633 8209
= 11627 1
* 111 723
+ 9899 11636
+ 6796 11637
+ 64 11638
* 6430 112
* 6442 6417
= 1 11641
= 11641 1
* 6184 5828
+ 17 968
* 11645 6177
= 11646 1
+ 64 9899
+ 6796 11636
+ 11648 11649
+ 9082 9904
* 126 968
+ 6802 11652
+ 11651 11653
= 11654 1
+ 9899 11649
+ 64 11656
+ 9904 11653
+ 9082 11658
+ 9082 1
= 11659 11660
+ 9904 6807
+ 6802 9905
= 11662 11663
+ 11636 8
+ 11636 1
+ 5 11666
= 11665 11667
all 11668
spec 34 9899 1148
spec 11669 6796 11670
spec 11664 11636 11671
refl 11657
law 11673
subst 11661 11656 11638 11672 11674
+ 11651 1
+ 9082 9905
= 11676 11677
* 17 111
+ 11679 5
+ 11680 1
+ 11679 8
= 11681 11682
all 11683
spec 23 64 1148
spec 11684 9899 11685
spec 11678 11649 11686
subst 11655 11657 11639 11675 11687
* 5 5828
* 723 5828
+ 11689 11690
* 17 6177
* 968 6177
+ 11692 11693
= 11694 1
+ 11648 11690
+ 11651 11693
= 11697 11676
= 11693 1
+ 805 3275
+ 969 9851
= 11701 1
+ 6796 3275
+ 6802 9851
= 11704 6807
spec 6839 111 6840
refl 11703
law 11707
subst 11705 3275 11636 11706 11708
+ 1 9851
= 11701 11710
refl 11700
law 11712
subst 11711 805 6796 6841 11713
subst 11702 11703 11649 11709 11714
* 968 8
+ 969 971
= 11716 11717
spec 10977 1 10978
spec 11718 111 11719
subst 11699 11700 11649 11715 11720
refl 11696
law 11722
subst 11698 11690 11649 11721 11723
+ 1 11693
= 11694 11725
= 11692 1
+ 59 9899
+ 69 9904
= 11729 9906
refl 11728
law 11731
subst 11730 59 64 9087 11732
* 111 8
+ 147 246
= 11734 11735
all 11736
spec 74 5 1148
spec 11737 1 11738
spec 72 111 11739
subst 11727 11728 11648 11733 11740
refl 11691
law 11742
subst 11726 11689 11648 11741 11743
subst 11695 11696 11650 11724 11744
* 11645 1
+ 70 971
= 11746 11747
* 134 1
+ 246 59
= 11749 11750
all 11751
spec 80 5 1148
spec 11752 723 11753
spec 11748 5828 11754
subst 11647 11691 11650 11745 11755
subst 11647 11650 11639 11688 11756
* 6184 112
* 11645 6417
= 11759 11746
refl 11758
law 11761
subst 11760 112 5828 11189 11762
* 1 6417
= 11641 11764
spec 5901 5 5902
refl 11640
law 11767
subst 11765 6430 6184 11766 11768
subst 11643 11758 11644 11763 11769
subst 11643 11644 11639 11757 11770
subst 11642 11640 11639 11771 11768
+ 6796 9899
+ 64 11773
+ 11636 11774
+ 6802 9904
+ 9082 11776
+ 11652 11777
= 11778 1
+ 11636 11773
+ 64 11780
+ 11652 11776
+ 9082 11782
= 11783 11660
= 11782 1
+ 11636 9899
+ 6796 11786
+ 11652 9904
+ 6802 11788
= 11789 6807
+ 11652 1
+ 1 11652
= 11791 11792
spec 15 11636 1148
spec 11793 9899 11794
refl 11787
law 11796
subst 11790 11786 11637 11795 11797
+ 11652 6807
+ 6802 11791
= 11799 11800
* 723 1149
+ 11802 8
+ 11802 1
+ 5 11804
= 11803 11805
all 11806
spec 34 11636 1148
spec 11807 6796 11808
spec 11801 9899 11809
subst 11785 11787 11638 11798 11810
refl 11781
law 11812
subst 11784 11780 11638 11811 11813
+ 11652 11660
+ 9082 11791
= 11815 11816
spec 11807 64 11808
spec 11817 11773 11818
subst 11779 11781 11639 11814 11819
* 6430 1
+ 9899 11821
+ 11636 11822
+ 11652 11626
= 11824 11791
= 11626 1
+ 64 6796
+ 9899 11827
+ 9082 6802
+ 9904 11829
= 11830 1
+ 9899 6796
+ 64 11832
+ 9904 6802
+ 9082 11834
= 11835 11660
spec 9907 6796 9908
refl 11833
law 11838
subst 11836 11832 11773 11837 11839
+ 9904 11660
= 11841 11677
spec 11669 64 11670
spec 11842 6796 11843
subst 11831 11833 11774 11840 11844
= 11626 9905
= 11625 1
* 6184 1
* 11645 5
= 11849 1
+ 59 805
+ 69 969
= 11852 1
+ 64 805
+ 9082 969
= 11855 11660
refl 11854
law 11857
subst 11856 805 6796 6841 11858
= 11852 10946
refl 11851
law 11861
subst 11860 59 64 9087 11862
subst 11853 11854 11827 11859 11863
spec 11748 1 11754
subst 11850 11851 11827 11864 11865
= 11625 64
refl 11821
law 11868
subst 11867 6430 6184 11766 11869
subst 11847 11848 11827 11866 11870
refl 11822
law 11872
subst 11846 11821 11827 11871 11873
subst 11826 11828 11774 11845 11874
refl 11823
law 11876
subst 11825 11822 11774 11875 11877
+ 1 11626
= 11627 11879
+ 3275 11822
refl 11881
law 11882
subst 11880 3275 11636 11706 11883
subst 11635 11823 11775 11878 11884
subst 11635 11775 11639 11820 11885
subst 11635 11639 11640 11772 11886
subst 11629 112 17 11634 11887
subst 11619 6430 126 11624 11888
mp 11615 11616 11889
intro 11890
mp 11612 1148 11891
intro 11892
gen 11893
mp 115 1148 11894
intro 11895
dne 11896
mp 11608 1148 11897
intro 11898
gen 11899
mp 130 1148 11900
intro 11901
dne 11902
intro 11903
intro 11904
gen 11905
gen 11906
gen 11907
gen 11908
mp 157 11604 11909
intro 11910
+ 723 111
+ 11912 1
= 11913 132
imp 11914 83
all 11915
imp 11916 83
+ 968 126
+ 11918 1
= 11919 11912
imp 11920 83
all 11921
imp 11922 83
+ 11912 8
= 11924 132
spec 11921 8 1148
+ 11918 18
= 11927 5828
= 11927 6443
= 11927 1
+ 5 6760
+ 1 11931
+ 6430 112
+ 6442 6417
= 1 11934
= 11934 1
+ 6184 5828
+ 11645 6177
= 11938 1
+ 1 6760
+ 5 11940
spec 32 6760 11550
+ 723 5828
+ 5 11943
+ 968 6177
+ 17 11945
= 11946 25
= 11945 1
+ 1 11912
+ 5 11918
= 11950 8
spec 5901 111 5902
refl 11949
law 11953
subst 11951 11912 6760 11952 11954
+ 1149 8
+ 5 3043
= 11956 11957
all 11958
spec 34 723 1148
spec 11959 1 11960
spec 5785 111 11961
subst 11948 11949 11940 11955 11962
refl 11944
law 11964
subst 11947 11943 11940 11963 11965
+ 11645 1
+ 17 1822
= 11967 11968
spec 3948 723 3949
spec 11969 5828 11970
subst 11939 11944 11941 11966 11971
subst 11939 11941 11932 11942 11972
+ 6184 112
+ 11645 6417
= 11975 11967
refl 11974
law 11977
subst 11976 112 5828 11189 11978
+ 1 6417
= 11934 11980
refl 11933
law 11982
subst 11981 6430 6184 11766 11983
subst 11936 11974 11937 11979 11984
subst 11936 11937 11932 11973 11985
subst 11935 11933 11932 11986 11983
+ 6760 13
+ 6770 6256
= 11989 1
+ 1 6184
+ 111 11991
+ 5 11645
+ 126 11993
= 11994 1
+ 111 6184
+ 1 11996
+ 126 11645
+ 5 11998
= 11999 8
+ 126 25
= 12001 11557
spec 11199 5 11200
spec 12002 723 12003
refl 11997
law 12005
subst 12000 11996 11931 12004 12006
spec 11199 1 11200
spec 6813 6184 12008
subst 11995 11997 11932 12007 12009
+ 723 13
+ 111 12011
+ 968 6256
+ 126 12013
= 12014 127
= 12013 1
+ 1 6430
+ 5 6442
= 12018 8
refl 12017
law 12020
subst 12019 6430 6184 11766 12021
spec 5785 5 11961
subst 12016 12017 11991 12022 12023
refl 12012
law 12025
subst 12015 12011 11991 12024 12026
+ 6770 1
+ 126 1822
= 12028 12029
= 10729 11196
all 12031
spec 23 111 1148
spec 12032 723 12033
spec 12030 13 12034
subst 11990 12012 11992 12027 12035
subst 11990 11992 11932 12010 12036
+ 6760 8
+ 6770 18
= 12039 12028
refl 12038
law 12041
subst 12040 8 13 10684 12042
+ 1 18
= 11927 12044
refl 11924
law 12046
subst 12045 11912 6760 11952 12047
subst 11930 12038 11988 12043 12048
subst 11930 11988 11932 12037 12049
subst 11930 11932 11933 11987 12050
subst 11929 112 17 11634 12051
subst 11928 6430 126 11624 12052
mp 11925 11926 12053
intro 12054
mp 11923 1148 12055
intro 12056
gen 12057
mp 115 1148 12058
intro 12059
dne 12060
mp 11917 1148 12061
intro 12062
gen 12063
mp 130 1148 12064
intro 12065
dne 12066
intro 12067
intro 12068
gen 12069
gen 12070
gen 12071
gen 12072
mp 144 11911 12073
intro 12074
= 6811 17
spec 7308 8 1148
+ 723 18
= 12078 1
= 12078 13
= 1 6428
refl 6417
law 12082
subst 12081 6417 111 1148 12083
refl 111
law 12085
subst 1643 111 6417 12084 12086
+ 1 6177
+ 6428 5
= 1 12089
= 12089 1
+ 6306 5
= 12092 1
+ 5 6119
spec 32 126 11550
+ 17 6430
= 12096 25
spec 5774 1 5775
refl 6812
law 12099
subst 12097 127 6119 12098 12100
+ 17 1809
= 6307 12102
spec 3948 126 3949
spec 12103 1 12104
subst 12093 6812 12094 12101 12105
subst 12093 12094 12088 12095 12106
= 12089 13
spec 5774 5 5775
refl 6829
law 12110
subst 12108 6417 6177 12109 12111
subst 12091 11578 12088 12107 12112
subst 12090 6829 12088 12113 12111
+ 126 13
+ 723 6256
= 12116 1
+ 5 6428
= 12118 8
refl 11980
law 12120
subst 12119 6417 6177 12109 12121
spec 5786 1 5787
spec 11198 5 12123
subst 12117 11980 12088 12122 12124
= 12078 1809
refl 6811
law 12127
subst 12126 8 13 10684 12128
subst 12079 12115 12088 12125 12129
subst 12079 12088 6829 12114 12130
subst 12080 6417 111 12087 12131
subst 12079 112 17 11634 12132
mp 12076 12077 12133
intro 12134
mp 7310 1148 12135
intro 12136
gen 12137
mp 115 1148 12138
intro 12139
dne 12140
mp 6349 1148 12141
intro 12142
gen 12143
mp 115 1148 12144
intro 12145
dne 12146
intro 12147
intro 12148
gen 12149
gen 12150
gen 12151
mp 125 12075 12152
intro 12153
= 3899 1
spec 105 0 1148
= 3901 1
subst 12157 5 1 1148 3905
mp 12155 12156 12158
intro 12159
intro 12160
gen 12161
gen 12162
mp 110 12154 12163
intro 12164
= 2481 192
spec 99 51 1148
= 1 6
subst 12168 192 215 8093 11344
subst 8081 215 192 12169 8077
mp 12166 12167 12170
intro 12171
gen 12172
mp 102 12165 12173
intro 12174
spec 94 1 1148
mp 3 12176 7182
intro 12177
gen 12178
mp 97 12175 12179
intro 12180
= 5014 1
spec 89 0 1148
mp 12182 12183 8085
intro 12184
gen 12185
mp 92 12181 12186
intro 12187
* 1 0
= 12189 0
spec 84 0 1148
mul0 1
law 12192
mp 12190 12191 12193
intro 12194
gen 12195
mp 87 12188 12196
intro 12197
* 836 5
= 12199 1
* 1 18
* 5 836
= 12202 1
+ 4003 64
+ 9899 9082
= 12205 1
+ 70 64
+ 147 9082
= 12208 1113
spec 66 1 1148
spec 65 5 12210
refl 12207
law 12212
subst 12209 64 59 12211 12213
+ 1 9082
= 12205 12215
spec 65 17 12210
refl 12204
law 12218
subst 12216 4003 70 12217 12219
subst 12206 12207 77 12214 12220
* 5 112
+ 9899 59
= 12222 12223
spec 73 17 10398
spec 12224 5 12225
subst 12203 12204 77 12221 12226
* 836 1
* 1 836
= 12228 12229
spec 66 18 1148
spec 12230 1 12231
subst 12200 12201 77 12227 12232
gen 12233
gen 12234
gen 12235
mp 81 12198 12236
intro 12237
* 17 11367
* 17 192
+ 69 12240
= 12239 12241
imp 72 12242
all 12243
* 5 5014
+ 59 5004
= 12245 12246
ind 72
* 17 3899
= 12249 1
+ 59 0
+ 69 0
= 12252 565
= 1 5008
refl 5004
law 12255
subst 12254 5004 0 5017 12256
refl 12251
law 12258
subst 12253 0 5004 12257 12259
= 1 12252
add0 59
law 12262
subst 12261 12251 59 12263 12259
subst 2337 12251 12246 12260 12264
= 12249 70
refl 12245
law 12267
subst 12266 5014 1 8085 12268
subst 12250 59 12246 12265 12269
mp 12247 12248 12270
* 111 11381
= 12272 1
* 17 9
s 18
* 111 12275
= 12276 1
+ 68 17
* 111 18
+ 12279 111
= 12280 1
+ 71 17
+ 589 147
+ 12283 111
= 12284 1
+ 70 17
+ 69 12286
+ 147 111
+ 589 12288
= 12289 590
* 111 6
= 1 12291
mulS 17 1
law 12293
refl 12240
law 12295
subst 12292 12240 12286 12294 12296
refl 12287
law 12298
subst 12290 12286 12240 12297 12299
+ 12283 1
+ 589 1113
= 12301 12302
+ 3256 1
+ 748 8
= 12304 12305
all 12306
spec 23 69 1148
spec 12307 70 12308
spec 12303 17 12309
subst 12285 12287 12241 12300 12310
= 12280 5828
refl 12278
law 12313
subst 12312 68 71 1148 12314
subst 12281 12282 12241 12311 12315
mulS 17 8
law 12317
subst 12277 12278 12241 12316 12318
= 12272 246
addS 5 1
law 12321
refl 12239
law 12323
subst 12320 11367 9 12322 12324
subst 12273 12274 12241 12319 12325
intro 12326
gen 12327
mp 12244 12271 12328
gen 12329
gen 12330
mp 75 12238 12331
intro 12332
* 5 192
* 192 5
= 12334 12335
imp 65 12336
all 12337
= 12189 48
ind 65
= 5004 1
subst 9606 48 0 5617 9608
subst 12341 0 48 12342 12193
mp 12339 12340 12343
* 17 6
= 12345 1
+ 59 5
+ 69 17
= 12348 1
+ 64 5
* 6 17
= 1 12351
spec 62 1 1148
spec 61 5 12353
refl 12335
law 12355
subst 12352 12335 12350 12354 12356
= 12348 42
refl 12347
law 12359
subst 12358 59 64 1148 12360
subst 12349 12350 12335 12357 12361
mulS 5 1
law 12363
subst 12346 12347 12335 12362 12364
intro 12365
gen 12366
mp 12338 12344 12367
gen 12368
mp 67 12333 12369
intro 12370
* 6 192
+ 12334 192
= 12372 12373
imp 61 12374
all 12375
+ 12189 0
= 8462 12377
ind 61
= 8466 1
= 1 5005
add0 12189
law 12382
refl 12377
law 12384
subst 12381 12377 12189 12383 12385
= 1 5004
refl 12189
law 12388
subst 12387 12189 0 12193 12389
subst 1884 12189 12377 12386 12390
subst 12380 0 12377 12391 8470
mp 12378 12379 12392
* 167 6
= 12394 1
+ 7339 167
= 12396 1
+ 60 6
+ 69 5
+ 12399 167
= 12400 1
+ 60 5
s 12402
+ 12399 17
s 12404
= 12405 1
+ 12347 1
s 12407
+ 12348 5
s 12409
= 12410 1
+ 12347 192
+ 12348 6
= 12413 11369
= 1 12345
refl 12334
law 12416
subst 12415 12334 12347 12364 12417
refl 12412
law 12419
subst 12414 12347 12334 12418 12420
= 1 12413
addS 12347 1
law 12423
subst 12422 12412 12408 12424 12420
subst 12411 12412 12373 12421 12425
= 12405 192
+ 12399 1
+ 565 5
= 12428 12429
+ 7180 1
+ 590 5
= 12431 12432
all 12433
spec 29 59 1148
spec 12434 1 12435
spec 12430 5 12436
refl 12403
law 12438
subst 12427 12402 12407 12437 12439
subst 12406 12408 12373 12426 12440
addS 60 5
law 12442
subst 12401 12403 12373 12441 12443
= 12396 11373
subst 12445 58 60 1148 8594
subst 12397 12398 12373 12444 12446
mulS 6 1
law 12448
subst 12395 8592 12373 12447 12449
intro 12450
gen 12451
mp 12376 12393 12452
gen 12453
mp 63 12371 12454
intro 12455
* 51 192
= 12457 192
imp 56 12458
all 12459
* 51 0
= 12461 0
ind 56
mul0 51
law 12464
mp 12462 12463 12465
* 51 6
= 12467 1
+ 55 51
+ 1168 51
= 12470 1
+ 55 0
s 12472
+ 1168 0
s 12474
= 12475 1
subst 9754 55 1 1148 9756
= 12475 192
add0 55
law 12479
refl 12473
law 12481
subst 12478 12472 55 12480 12482
subst 12476 9747 192 12477 12483
addS 55 0
law 12485
subst 12471 12473 192 12484 12486
mulS 51 1
law 12488
subst 12468 12469 192 12487 12489
intro 12490
gen 12491
mp 12460 12466 12492
mp 57 12456 12493
intro 12494
= 10387 1
+ 12189 1
+ 5004 5
= 12498 1
= 12498 13
refl 12497
law 12501
subst 12500 12189 0 12193 12502
subst 12499 2 1 7182 12503
mulS 1 0
law 12505
subst 12496 12497 1 12504 12506
gen 12507
mp 54 12495 12508
intro 12509
* 0 192
= 12511 0
imp 49 12512
all 12513
= 281 0
ind 49
mp 12515 12516 10552
* 0 6
= 12518 1
+ 48 0
+ 915 0
= 12521 1
add0 48
law 12523
subst 12522 48 0 1148 12524
mulS 0 1
law 12526
subst 12519 12520 0 12525 12527
intro 12528
gen 12529
mp 12514 12517 12530
mp 50 12510 12531
intro 12532
= 112 25
imp 12534 3254
= 127 8
imp 12536 5101
all 12537
spec 40 17 1148
spec 12538 5 12539
spec 12535 1 12540
= 863 1
spec 14 5 8076
subst 12542 13 8 12543 1148
subst 6524 42 8 12544 5831
mp 36 12541 12545
intro 12546
gen 12547
gen 12548
gen 12549
mp 47 12533 12550
intro 12551
+ 17 192
= 12553 11367
imp 12554 37
imp 38 12555
all 12556
= 3899 5014
imp 12558 103
ind 38
subst 12157 5014 1 8085 1148
subst 764 3899 1 12561 6636
intro 12562
mp 12559 12560 12563
= 11433 9
inj 25 8
law 12566
+ 111 6
= 12568 1
subst 12569 11367 9 12322 1148
= 1 12568
addS 17 1
law 12572
refl 12553
law 12574
subst 12571 12553 11433 12573 12575
subst 11436 12553 9 12570 12576
mp 12565 12567 12577
mp 36 1148 12578
intro 12579
intro 12580
gen 12581
mp 12557 12564 12582
gen 12583
gen 12584
mp 41 12552 12585
intro 12586
+ 111 18
= 12588 1
+ 836 5
= 12590 1
+ 6256 1
+ 17 112
= 853 12593
spec 3948 17 3949
spec 12594 1 12595
= 12590 13
refl 19
law 12598
subst 12597 18 6256 6266 12599
subst 12591 12592 31 12596 12600
= 1 12590
+ 836 1
+ 111 25
= 12603 12604
spec 6831 5 6832
spec 12605 1 12606
subst 12602 19 20 12607 12599
subst 12589 19 31 12601 12608
gen 12609
gen 12610
gen 12611
mp 35 12587 12612
intro 12613
+ 17 13
+ 134 17
= 1 12616
spec 6831 1 6832
spec 3947 5 12618
refl 26
law 12620
subst 12617 26 12615 12619 12621
= 12588 112
refl 20
law 12624
subst 12623 8 13 10684 12625
subst 12589 12615 26 12622 12626
subst 12591 20 26 12627 12607
gen 12628
gen 12629
gen 12630
mp 30 12614 12631
intro 12632
+ 18 192
+ 17 11367
= 12634 12635
imp 21 12636
all 12637
+ 8 0
+ 5 5014
= 12639 12640
ind 21
+ 18 0
= 12643 1
= 18 25
= 1 3899
refl 5014
law 12647
subst 12646 5014 1 8085 12648
subst 12645 1 5014 12649 6638
add0 8
law 12651
subst 12644 8 12640 12650 12652
mp 12641 12642 12653
+ 836 6
= 12655 1
s 19
s 12590
= 12658 1
s 20
s 12588
= 12661 1
+ 17 9
+ 111 12275
= 12664 112
= 1 11381
subst 12666 11367 9 12322 11410
refl 12663
law 12668
subst 12665 9 11367 12667 12669
= 1 12664
addS 17 8
law 12672
subst 12671 12663 12660 12673 12669
subst 12662 12663 12635 12670 12674
= 12658 192
refl 12657
law 12677
subst 12676 19 20 1148 12678
subst 12659 12660 12635 12675 12679
addS 18 1
law 12681
subst 12656 12657 12635 12680 12682
intro 12683
gen 12684
mp 12638 12654 12685
gen 12686
gen 12687
mp 24 12633 12688
intro 12689
+ 192 5
= 11367 12691
imp 14 12692
all 12693
= 5014 2
ind 14
= 1 10719
refl 2
law 12698
subst 12697 2 1 7182 12699
subst 12155 1 2 12700 8085
mp 12695 12696 12701
= 12275 1
s 13
+ 6 17
= 1 12705
spec 11 1 1148
spec 10 5 12707
refl 12691
law 12709
subst 12706 12691 12704 12708 12710
= 12275 192
refl 9
law 12713
subst 12712 8 13 1148 12714
subst 12703 12704 12691 12711 12715
subst 11382 9 12691 12716 12322
intro 12717
gen 12718
mp 12694 12702 12719
gen 12720
mp 16 12690 12721
intro 12722
+ 6 192
s 11367
= 12724 12725
imp 10 12726
all 12727
+ 192 0
= 12729 8082
ind 10
+ 6 0
= 12732 1
subst 11322 1 5014 12649 11344
add0 192
law 12735
subst 12733 192 8082 12734 12736
mp 12730 12731 12737
+ 167 6
= 12739 1
s 7
s 11383
= 12742 1
s 9
s 12275
= 12745 192
refl 12744
law 12747
subst 12746 9 11367 12667 12748
= 12742 192
refl 12741
law 12751
subst 12750 7 9 1148 12752
subst 12743 12744 12725 12749 12753
addS 6 1
law 12755
subst 12740 12741 12725 12754 12756
intro 12757
gen 12758
mp 12728 12738 12759
gen 12760
mp 12 12723 12761
intro 12762
+ 0 192
= 12764 192
imp 3 12765
all 12766
= 5011 0
ind 3
mp 12768 12769 5013
+ 0 6
= 12771 1
s 2
s 10719
= 12774 192
refl 12773
law 12776
subst 12775 2 1 1148 12777
addS 0 1
law 12779
subst 12772 12773 192 12778 12780
intro 12781
gen 12782
mp 12767 12770 12783
mp 4 12763 12784"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → (((((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 * n3) = (n4 + n4)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n5) = n0) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0))) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = n1) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n1))))) ∧ (((∃ n4 : Nat, ((n2 * n3) = (n4 + n4))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))))))))) ∧ ((((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))) → (∃ n4 : Nat, ((n2 * n3) = (n4 + n4)))))))))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3)))))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0))))))) ∧ (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n1) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0)))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n1 * n1) + (n0 * n2)) = ((Nat.succ (Nat.succ 0)) + (n0 * n3))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n5) = n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n5) = n0))))) → ((∃ n5 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)))) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0)) = n0))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = (n2 + (n0 * n6))))))))))))))))))))))) :=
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
